mod session;
pub use session::{CertificateMemo, CertificateSession, SpdKey};
#[doc(hidden)]
pub mod dense;
pub(crate) use dense::Lower;
pub mod small;
#[doc(hidden)]
pub mod validated;

pub use validated::{CertError, ProjectedSpdCertificate, SpdCertificate};
pub const EXACT_LDLT_MAX_N: usize = 64;
