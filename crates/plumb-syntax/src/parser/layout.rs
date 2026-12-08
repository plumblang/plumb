use std::ops::ControlFlow;

pub(super) const WIDTH: usize = 100;
const INDENT: usize = 4;

#[derive(Debug, Clone)]
pub(super) enum Doc {
    Text(String),
    Break(&'static str),
    HardLine,
    Nest(Box<Doc>),
    Concat(Vec<Doc>),
    Group {
        flat: Option<String>,
        body: Box<Doc>,
    },
}

impl From<String> for Doc {
    fn from(text: String) -> Self {
        Doc::Text(text)
    }
}

impl From<&str> for Doc {
    fn from(text: &str) -> Self {
        Doc::Text(text.into())
    }
}

impl Doc {
    pub(super) fn nest(doc: impl Into<Doc>) -> Self {
        Doc::Nest(Box::new(doc.into()))
    }

    pub(super) fn flat_text(&self) -> Option<String> {
        fn walk(doc: &Doc, out: &mut String) -> Option<()> {
            match doc {
                Doc::Text(text) => out.push_str(text),
                Doc::Break(flat) => out.push_str(flat),
                Doc::HardLine => return None,
                Doc::Nest(inner) => walk(inner, out)?,
                Doc::Concat(parts) => {
                    for part in parts {
                        walk(part, out)?;
                    }
                }
                Doc::Group {
                    flat: Some(flat), ..
                } => out.push_str(flat),
                Doc::Group { flat: None, body } => walk(body, out)?,
            }
            Some(())
        }
        let mut out = String::new();
        walk(self, &mut out).map(|()| out)
    }
}

impl From<Vec<Doc>> for Doc {
    fn from(parts: Vec<Doc>) -> Self {
        Doc::Concat(parts)
    }
}

pub(super) fn render(doc: &Doc, indent: usize) -> String {
    let mut out = String::new();
    let mut column = indent;
    let mut pending: Option<usize> = None;
    let mut stack = vec![(indent, doc)];
    while let Some((level, doc)) = stack.pop() {
        match doc {
            Doc::Text(text) if text.is_empty() => {}
            Doc::Text(text) => {
                if let Some(level) = pending.take() {
                    out.push_str(&" ".repeat(level));
                }
                out.push_str(text);
                column += width(text);
            }
            Doc::Break(_) | Doc::HardLine => {
                out.push('\n');
                pending = Some(level);
                column = level;
            }
            Doc::Nest(inner) => stack.push((level + INDENT, inner)),
            Doc::Concat(parts) => stack.extend(parts.iter().rev().map(|part| (level, part))),
            Doc::Group { flat, body } => match flat {
                Some(flat) if column + width(flat) + line_rest(&stack) <= WIDTH => {
                    if let Some(level) = pending.take() {
                        out.push_str(&" ".repeat(level));
                    }
                    out.push_str(flat);
                    column += width(flat);
                }
                _ => stack.push((level, body)),
            },
        }
    }
    out
}

fn line_rest(stack: &[(usize, &Doc)]) -> usize {
    fn walk(doc: &Doc, used: &mut usize) -> ControlFlow<()> {
        match doc {
            Doc::Text(text) => *used += width(text),
            Doc::Break(_) | Doc::HardLine => return ControlFlow::Break(()),
            Doc::Nest(inner) => walk(inner, used)?,
            Doc::Concat(parts) => {
                for part in parts {
                    walk(part, used)?;
                }
            }
            Doc::Group {
                flat: Some(flat), ..
            } => *used += width(flat),
            Doc::Group { flat: None, body } => walk(body, used)?,
        }
        ControlFlow::Continue(())
    }
    let mut used = 0;
    for (_, doc) in stack.iter().rev() {
        if walk(doc, &mut used).is_break() {
            break;
        }
    }
    used
}

fn width(text: &str) -> usize {
    text.chars().count()
}
