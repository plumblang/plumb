use super::*;

#[test]
fn candidate_imports_in_the_same_namespace_never_inherit_referee_authority() {
    let source = tempdir().unwrap();
    let author = source.path();
    write(
        author,
        "vendor/lab/data.plumb",
        r#"
assumption regime.checked: regime
role sample.rate: Hz
inference observed: sample.rate = 1 +- 0.1 Hz {
  conditioned on one_line requires regime.checked
}
"#,
    );
    write(
        author,
        "vendor/lab/model.plumb",
        r#"
import vendor.lab.data
theory helper {
  predict sample.rate = 1 Hz assuming regime.checked
}
"#,
    );
    write(
        author,
        "vendor/lab/other.plumb",
        "role candidate.counterfeit: Hz\n",
    );
    ok(author, &["lock"]);
    let project = tempdir().unwrap();
    let root = project.path();
    library::add(root, "lab", author, None).unwrap();
    write(root, "inputs.plumb", "import vendor.lab.data\n");
    let scope = "import inputs\nscope review { check rate_check: observed accept chi2 <= 9 }\n";
    let candidate = "import vendor.lab.model\ntheory proposed extends helper {}\naudit proposed against review\n";
    write(root, "referee.plumb", scope);
    write(root, "main.plumb", candidate);
    refuse(root, &["lock"], "vendor.lab.data");
    ok(root, &["lock", "--review-libraries"]);
    for locked in [false, true] {
        let mut args = vec!["check", "main.plumb"];
        if locked {
            args.push("--locked");
        }
        let report = ok(root, &args);
        assert!(report.contains("IncompatibleConditioning"), "{report}");
        assert!(report.contains("allow"), "{report}");
    }
    write(
        root,
        "main.plumb",
        format!("import vendor.lab.other\n{candidate}"),
    );
    ok(root, &["lock"]);
    for args in [
        &["check", "main.plumb"][..],
        &["audit", "main.plumb", "--locked"],
        &["validate", "."],
    ] {
        refuse(root, args, "P0342");
    }
    write(root, "main.plumb", candidate);
    write(
        root,
        "referee.plumb",
        scope.replace("{ check", "{ allow regime.checked check"),
    );
    refuse(root, &["lock"], "review-libraries");
    refuse(
        root,
        &["check", "main.plumb"],
        "does not match its lockfile pin",
    );
    ok(root, &["lock", "--review-libraries"]);
    let report = ok(root, &["check", "main.plumb", "--locked"]);
    assert!(report.contains("COMPARED"), "{report}");
}

#[test]
fn candidate_edits_are_live_but_vendor_modules_and_data_are_always_pinned() {
    let project = tempdir().unwrap();
    let root = project.path();
    install(root);
    let lock = read(root, WORKSPACE_LOCK);
    let rates = fs::read_to_string(root.join("rates.plumb")).unwrap();
    write(root, "rates.plumb", rates.replace("455170", "455172"));
    assert!(ok(root, &["check", "rates.plumb"]).contains("CONFLICT"));
    refuse(root, &["check", "rates.plumb", "--locked"], "rates.plumb");
    write(root, "rates.plumb", rates);

    for (name, from, to) in [
        ("vendor/decay/exponential.plumb", "1 / rate", "2 / rate"),
        ("vendor/decay/observable.plumb", "targets", "samples"),
        ("vendor/mulan/combined.csv", "2.1969803", "2.1969703"),
        ("vendor/mulan/axis.json", "sample=1", "sample=2"),
    ] {
        let original = fs::read_to_string(root.join(name)).unwrap();
        let change = original.replace(from, to);
        assert_ne!(original, change);
        assert_eq!(original.len(), change.len());
        write(root, name, change);
        for args in [
            &["check", "rates.plumb"][..],
            &["audit", "rates.plumb", "--locked"],
            &["library", "list"],
            &["lock", "--check"],
            &["validate", "."],
        ] {
            refuse(root, args, "does not match its lockfile pin");
        }
        refuse(root, &["lock"], "--review-libraries");
        assert_eq!(read(root, WORKSPACE_LOCK), lock);
        write(root, name, original);
    }
    write(root, "plain.plumb", "import vendor.mulan.lifetime\n");
    ok(root, &["check", "plain.plumb"]);
    write(
        root,
        "vendor/mulan/combined.csv",
        "id,lifetime_us\nr06_r07,2.1969804\n",
    );
    refuse(
        root,
        &["check", "plain.plumb"],
        "does not match its lockfile pin",
    );
    refuse(
        root,
        &["check", "vendor/mulan/lifetime.plumb"],
        "does not match its lockfile pin",
    );
}

#[test]
fn adding_a_library_cannot_freeze_or_refresh_an_unrelated_local_referee() {
    let project = tempdir().unwrap();
    let root = project.path();
    let original = "role lab.x\nmeasurement reading: lab.x = 1 +- 1 {}\nscope frozen { check block: reading accept chi2 <= 4 }\n";
    write(root, "referee.plumb", original);
    write(
        root,
        "proposal.plumb",
        "theory candidate { predict lab.x = 1 }\naudit candidate against frozen\n",
    );
    ok(root, &["lock"]);
    let before: Value = serde_json::from_slice(&read(root, WORKSPACE_LOCK)).unwrap();
    write(root, "referee.plumb", original.replace("<= 4", "<= 4000"));
    library::add(root, "mulan", &pilot(), None).unwrap();
    let after: Value = serde_json::from_slice(&read(root, WORKSPACE_LOCK)).unwrap();
    assert_eq!(before["modules"]["referee"], after["modules"]["referee"]);
    refuse(
        root,
        &["check", "proposal.plumb"],
        "does not match its lockfile pin",
    );
    write(root, "referee.plumb", original);
    ok(root, &["check", "proposal.plumb", "--locked"]);
}

#[test]
fn live_imports_do_not_fall_back_to_unpinned_modules() {
    let project = tempdir().unwrap();
    let root = project.path();
    write(root, "demo.plumb", "import vendor.tool.box\n");
    write(root, "vendor/tool/box.plumb", "def fake = 1\n");
    refuse(root, &["check", "demo.plumb"], "plumb library add tool");
    ok(root, &["lock"]);
    ok(root, &["check", "demo.plumb"]);
    write(root, "vendor/tool/more.plumb", "def also_fake = 2\n");
    write(root, "demo.plumb", "import vendor.tool.more\n");
    refuse(root, &["check", "demo.plumb"], "missing pin");
    refuse(root, &["lock"], "--review-libraries");
    ok(root, &["lock", "--review-libraries", "demo.plumb"]);
    ok(root, &["check", "demo.plumb", "--locked"]);
    fs::remove_file(root.join("vendor/tool/more.plumb")).unwrap();
    refuse(root, &["lock"], "needs missing library module");
    write(root, "demo.plumb", "import vendor.tool.box\n");
    refuse(root, &["lock"], "--review-libraries");
}

#[test]
fn raw_data_cannot_bypass_the_import_pin_or_the_referee_review() {
    let study = tempdir().unwrap();
    let root = study.path();
    library::add(root, "mulan", &pilot(), None).unwrap();
    write(
        root,
        "unowned.plumb",
        "artifact a: Axes from \"vendor/mulan/axis.json\"\n",
    );
    refuse(
        root,
        &["check", "unowned.plumb"],
        "Import the library module",
    );
    refuse(root, &["lock"], "Import the library module");
    fs::remove_file(root.join("unowned.plumb")).unwrap();

    // A pin missing the import edge cannot admit a package by resolving a dangling import.
    let scope = "import vendor.mulan.lifetime\nscope review { check test: mulan_lifetime accept chi2 <= 9 }\n";
    write(root, "referee.plumb", scope);
    write(
        root,
        "main.plumb",
        "theory proposed {}\naudit proposed against review\n",
    );
    library::lock_reviewed(root).unwrap();
    let mut lock: Value = serde_json::from_slice(&read(root, WORKSPACE_LOCK)).unwrap();
    lock["modules"]["referee"]["imports"] = serde_json::json!([]);
    write(root, WORKSPACE_LOCK, serde_json::to_vec(&lock).unwrap());
    for args in [
        &["check", "main.plumb"][..],
        &["check", "main.plumb", "--locked"],
        &["validate", "."],
    ] {
        refuse(root, args, "unrecorded library import");
    }
    refuse(root, &["lock"], "--review-libraries");
}

#[test]
fn a_package_cannot_initiate_an_implicit_std_data_download() {
    let project = tempdir().unwrap();
    let root = project.path();
    write(
        root,
        "vendor/lab/cmb.plumb",
        "import std.cosmology.cmb.act_dr6_spectra\n",
    );
    write(root, "proposal.plumb", "import vendor.lab.cmb\n");
    ok(root, &["lock"]);
    for args in [
        &["check", "proposal.plumb"][..],
        &["check", "vendor/lab/cmb.plumb"],
        &["validate", "."],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(root)
            .env_remove("PLUMB_OFFLINE")
            .env("PLUMB_CACHE_DIR", root.join(".cache"))
            .env("PLUMB_DATA_NO_LOCAL", "1")
            .env("PLUMB_DATA_MIRROR", "https://127.0.0.1:1")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("offline mode cannot fetch"),
            "{output:?}"
        );
    }
}

#[test]
fn discovery_searches_installed_declarations_even_without_an_import() {
    let source = tempdir().unwrap();
    let author = source.path();
    let file = "vendor/lab/time.plumb";
    let module = "role lab.frequency: Hz\nmeasurement observed: lab.frequency = 1 +- 0.1 Hz {}\n";
    write(author, file, module);
    ok(author, &["lock"]);
    let project = tempdir().unwrap();
    let root = project.path();
    library::add(root, "lab", author, None).unwrap();
    write(root, "draft.plumb", "theory trial {}");
    let args = ["discover", "draft.plumb", "--role", "lab.frequency"];
    let report = ok(root, &args);
    assert!(report.contains("vendor.lab.time::observed"), "{report}");
    write(root, file, module.replace("0.1", "0.2"));
    refuse(root, &args, "lockfile pin");
}
