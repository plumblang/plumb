use crate::support::fixtures::repo_root;
use plumb::runner::validate_catalogue_dir;

#[test]
fn catalogue_validates_with_locked_hashes() {
    let cat = validate_catalogue_dir(&repo_root().join("catalogue"))
        .expect("catalogue must validate cleanly");
    assert_eq!(cat.entries.len(), 4);
    assert_eq!(cat.scopes.len(), 1);
    assert_eq!(cat.axes.len(), 1);
}
