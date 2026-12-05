//! 词法分析。标识符可含 `.'，因此 `Nat.rec` 是一个 token，而 `Nat.rec.{` 会在
//! 第二个 `.` 之前断开，让 `.` `{` 成为独立 token。

use crate::ElabError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    Num(u32),
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Colon,
    ColonEq,
    Pipe,
    Dot,
    Arrow,
    Lambda,
    Forall,
    Plus,
    At,
    Semi,
    Eof,
}

impl Tok {
    pub fn describe(&self) -> String {
        match self {
            Tok::Ident(s) => format!("标识符 `{s}`"),
            Tok::Num(n) => format!("数字 `{n}`"),
            Tok::LParen => "`(`".into(),
            Tok::RParen => "`)`".into(),
            Tok::LBrace => "`{`".into(),
            Tok::RBrace => "`}`".into(),
            Tok::Comma => "`,`".into(),
            Tok::Colon => "`:`".into(),
            Tok::ColonEq => "`:=`".into(),
            Tok::Pipe => "`|`".into(),
            Tok::Dot => "`.`".into(),
            Tok::Arrow => "`→`".into(),
            Tok::Lambda => "`λ`".into(),
            Tok::Forall => "`Π`/`∀`".into(),
            Tok::Plus => "`+`".into(),
            Tok::At => "`@`".into(),
            Tok::Semi => "`;`".into(),
            Tok::Eof => "檔案結尾".into(),
        }
    }
}

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_' || c == '\''
}

fn is_ident_continue(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

pub fn lex(src: &str) -> Result<Vec<Tok>, ElabError> {
    let chars: Vec<char> = src.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        // 行注释 `-- ...`
        if c == '-' && i + 1 < chars.len() && chars[i + 1] == '-' {
            i += 2;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '-' && i + 1 < chars.len() && chars[i + 1] == '>' {
            out.push(Tok::Arrow);
            i += 2;
            continue;
        }
        // Unicode 符號必須在一般識別符之前處理：λ/Π/∀ 在 Unicode 中屬於字母。
        if c == '→' {
            out.push(Tok::Arrow);
            i += 1;
            continue;
        }
        if c == 'λ' || c == '\\' {
            out.push(Tok::Lambda);
            i += 1;
            continue;
        }
        if c == 'Π' || c == '∀' {
            out.push(Tok::Forall);
            i += 1;
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            let text: String = chars[start..i].iter().collect();
            let n: u32 = text
                .parse()
                .map_err(|_| ElabError::Lex(format!("數字過大：{text}")))?;
            out.push(Tok::Num(n));
            continue;
        }
        if is_ident_start(c) {
            let start = i;
            i += 1;
            while i < chars.len() {
                let d = chars[i];
                if is_ident_continue(d) {
                    i += 1;
                } else if d == '.' && i + 1 < chars.len() && is_ident_start(chars[i + 1]) {
                    // 只有後面接標識符起始字元時，`.` 才屬於名字的一部分
                    i += 1;
                } else {
                    break;
                }
            }
            let text: String = chars[start..i].iter().collect();
            out.push(Tok::Ident(text));
            continue;
        }
        let tok = match c {
            '(' => Tok::LParen,
            ')' => Tok::RParen,
            '{' => Tok::LBrace,
            '}' => Tok::RBrace,
            ',' => Tok::Comma,
            ':' if i + 1 < chars.len() && chars[i + 1] == '=' => {
                i += 1;
                Tok::ColonEq
            }
            ':' => Tok::Colon,
            '|' => Tok::Pipe,
            '.' => Tok::Dot,
            '+' => Tok::Plus,
            '@' => Tok::At,
            ';' => Tok::Semi,
            other => return Err(ElabError::Lex(format!("無法辨識的字元 `{other}`"))),
        };
        i += 1;
        out.push(tok);
    }
    out.push(Tok::Eof);
    Ok(out)
}
