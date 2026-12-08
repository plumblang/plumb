//! The canonical text of a parsed module: every field the derived `Serialize` of the AST
//! visits, except source positions (`Span`) and the comment list of `Module`. Strings are
//! written with Rust escapes and every compound is delimited, so distinct modules (up to
//! layout and comments) have distinct texts.

use crate::ast::Module;
use serde::ser::{self, Serialize};
use std::fmt::{self, Write};

pub fn canonical_module(module: &Module) -> String {
    let mut out = Canonical(String::new());
    module
        .serialize(&mut out)
        .expect("the AST serializes to canonical text");
    out.0
}

struct Canonical(String);

#[derive(Debug)]
struct Error(String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

impl ser::Error for Error {
    fn custom<T: fmt::Display>(msg: T) -> Self {
        Self(msg.to_string())
    }
}

impl Canonical {
    fn push(&mut self, text: impl fmt::Display) {
        write!(self.0, "{text}").expect("writing to a String cannot fail");
    }

    fn open(&mut self, tag: &str, delimiter: char, close: char) -> Compound<'_> {
        self.push(tag);
        self.0.push(delimiter);
        Compound {
            out: self,
            first: true,
            close,
            mode: Mode::Write,
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Write,
    /// A source position: its fields are not written.
    Span,
    /// The module itself, whose `comments` field is not written.
    Module,
}

struct Compound<'a> {
    out: &'a mut Canonical,
    first: bool,
    close: char,
    mode: Mode,
}

impl Compound<'_> {
    fn element<T: Serialize + ?Sized>(
        &mut self,
        key: Option<&str>,
        value: &T,
    ) -> Result<(), Error> {
        if self.mode == Mode::Span || (self.mode == Mode::Module && key == Some("comments")) {
            return Ok(());
        }
        if !std::mem::take(&mut self.first) {
            self.out.0.push(',');
        }
        if let Some(key) = key {
            self.out.push(format_args!("{key}:"));
        }
        value.serialize(&mut *self.out)
    }

    fn close(self) -> Result<(), Error> {
        if self.mode != Mode::Span {
            self.out.0.push(self.close);
        }
        Ok(())
    }
}

macro_rules! display {
    ($($method:ident: $ty:ty),*) => {
        $(fn $method(self, v: $ty) -> Result<(), Error> {
            self.push(v);
            Ok(())
        })*
    };
}

impl<'a> ser::Serializer for &'a mut Canonical {
    type Ok = ();
    type Error = Error;
    type SerializeSeq = Compound<'a>;
    type SerializeTuple = Compound<'a>;
    type SerializeTupleStruct = Compound<'a>;
    type SerializeTupleVariant = Compound<'a>;
    type SerializeMap = Compound<'a>;
    type SerializeStruct = Compound<'a>;
    type SerializeStructVariant = Compound<'a>;

    display!(
        serialize_bool: bool, serialize_i8: i8, serialize_i16: i16, serialize_i32: i32,
        serialize_i64: i64, serialize_i128: i128, serialize_u8: u8, serialize_u16: u16,
        serialize_u32: u32, serialize_u64: u64, serialize_u128: u128
    );

    fn serialize_f32(self, v: f32) -> Result<(), Error> {
        self.push(format_args!("{v:?}"));
        Ok(())
    }

    fn serialize_f64(self, v: f64) -> Result<(), Error> {
        self.push(format_args!("{v:?}"));
        Ok(())
    }

    fn serialize_char(self, v: char) -> Result<(), Error> {
        self.push(format_args!("{v:?}"));
        Ok(())
    }

    fn serialize_str(self, v: &str) -> Result<(), Error> {
        self.push(format_args!("{v:?}"));
        Ok(())
    }

    fn serialize_bytes(self, v: &[u8]) -> Result<(), Error> {
        self.push(format_args!("{v:?}"));
        Ok(())
    }

    fn serialize_none(self) -> Result<(), Error> {
        self.0.push_str("None");
        Ok(())
    }

    fn serialize_some<T: Serialize + ?Sized>(self, value: &T) -> Result<(), Error> {
        self.serialize_newtype_struct("Some", value)
    }

    fn serialize_unit(self) -> Result<(), Error> {
        self.0.push_str("()");
        Ok(())
    }

    fn serialize_unit_struct(self, name: &'static str) -> Result<(), Error> {
        self.0.push_str(name);
        Ok(())
    }

    fn serialize_unit_variant(
        self,
        _: &'static str,
        _: u32,
        variant: &'static str,
    ) -> Result<(), Error> {
        self.0.push_str(variant);
        Ok(())
    }

    fn serialize_newtype_struct<T: Serialize + ?Sized>(
        self,
        name: &'static str,
        value: &T,
    ) -> Result<(), Error> {
        let mut compound = self.open(name, '(', ')');
        compound.element(None, value)?;
        compound.close()
    }

    fn serialize_newtype_variant<T: Serialize + ?Sized>(
        self,
        _: &'static str,
        _: u32,
        variant: &'static str,
        value: &T,
    ) -> Result<(), Error> {
        self.serialize_newtype_struct(variant, value)
    }

    fn serialize_seq(self, _: Option<usize>) -> Result<Compound<'a>, Error> {
        Ok(self.open("", '[', ']'))
    }

    fn serialize_tuple(self, _: usize) -> Result<Compound<'a>, Error> {
        Ok(self.open("", '(', ')'))
    }

    fn serialize_tuple_struct(self, name: &'static str, _: usize) -> Result<Compound<'a>, Error> {
        Ok(self.open(name, '(', ')'))
    }

    fn serialize_tuple_variant(
        self,
        _: &'static str,
        _: u32,
        variant: &'static str,
        _: usize,
    ) -> Result<Compound<'a>, Error> {
        Ok(self.open(variant, '(', ')'))
    }

    fn serialize_map(self, _: Option<usize>) -> Result<Compound<'a>, Error> {
        Ok(self.open("", '{', '}'))
    }

    fn serialize_struct(self, name: &'static str, _: usize) -> Result<Compound<'a>, Error> {
        if name == "Span" {
            self.0.push('_');
            return Ok(Compound {
                out: self,
                first: true,
                close: '}',
                mode: Mode::Span,
            });
        }
        let mut compound = self.open(name, '{', '}');
        if name == "Module" {
            compound.mode = Mode::Module;
        }
        Ok(compound)
    }

    fn serialize_struct_variant(
        self,
        _: &'static str,
        _: u32,
        variant: &'static str,
        _: usize,
    ) -> Result<Compound<'a>, Error> {
        Ok(self.open(variant, '{', '}'))
    }
}

impl ser::SerializeSeq for Compound<'_> {
    type Ok = ();
    type Error = Error;

    fn serialize_element<T: Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Error> {
        self.element(None, value)
    }

    fn end(self) -> Result<(), Error> {
        self.close()
    }
}

impl ser::SerializeTuple for Compound<'_> {
    type Ok = ();
    type Error = Error;

    fn serialize_element<T: Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Error> {
        self.element(None, value)
    }

    fn end(self) -> Result<(), Error> {
        self.close()
    }
}

impl ser::SerializeTupleStruct for Compound<'_> {
    type Ok = ();
    type Error = Error;

    fn serialize_field<T: Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Error> {
        self.element(None, value)
    }

    fn end(self) -> Result<(), Error> {
        self.close()
    }
}

impl ser::SerializeTupleVariant for Compound<'_> {
    type Ok = ();
    type Error = Error;

    fn serialize_field<T: Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Error> {
        self.element(None, value)
    }

    fn end(self) -> Result<(), Error> {
        self.close()
    }
}

impl ser::SerializeMap for Compound<'_> {
    type Ok = ();
    type Error = Error;

    fn serialize_key<T: Serialize + ?Sized>(&mut self, key: &T) -> Result<(), Error> {
        self.element(None, key)
    }

    fn serialize_value<T: Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Error> {
        self.out.0.push(':');
        value.serialize(&mut *self.out)
    }

    fn end(self) -> Result<(), Error> {
        self.close()
    }
}

impl ser::SerializeStruct for Compound<'_> {
    type Ok = ();
    type Error = Error;

    fn serialize_field<T: Serialize + ?Sized>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), Error> {
        self.element(Some(key), value)
    }

    fn end(self) -> Result<(), Error> {
        self.close()
    }
}

impl ser::SerializeStructVariant for Compound<'_> {
    type Ok = ();
    type Error = Error;

    fn serialize_field<T: Serialize + ?Sized>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), Error> {
        self.element(Some(key), value)
    }

    fn end(self) -> Result<(), Error> {
        self.close()
    }
}
