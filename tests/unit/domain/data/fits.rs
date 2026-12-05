mod tests {
    use plumb::domain::data::fits::*;
    use std::collections::BTreeSet;

    #[test]
    fn malformed_primary_images() {
        let valid = include_bytes!("../../../../examples/data/synthetic_flux.fits");
        assert_eq!(&*decode(valid).unwrap().data, &[1., 2., 3., 4.]);
        let mut single = valid.to_vec();
        single[80..160].copy_from_slice(format!("{:<80}", "BITPIX  = -32").as_bytes());
        single[2880..].fill(0);
        for (i, x) in [-0.0f32, 1.5, -2.25, f32::MIN_POSITIVE].iter().enumerate() {
            single[2880 + 4 * i..2884 + 4 * i].copy_from_slice(&x.to_be_bytes());
        }
        let d = decode(&single).unwrap();
        assert_eq!(d.data[0].to_bits(), (-0.0f64).to_bits());
        assert_eq!(&d.data[1..], &[1.5, -2.25, f32::MIN_POSITIVE as f64]);
        for card in [
            "BSCALE  = 2",
            "BSCALE  = 1.0000000000000000001",
            "BITPIX  = 16",
            "XTENSION= 'IMAGE'",
            "END     = 1",
            "BLANK   = 0",
        ] {
            let mut bytes = valid.to_vec();
            bytes[400..480].copy_from_slice(format!("{:<80}", "END").as_bytes());
            bytes[320..400].copy_from_slice(format!("{card:<80}").as_bytes());
            assert!(decode(&bytes).is_err(), "{card}");
        }
        let mut nan = valid.to_vec();
        nan[2888..2896].copy_from_slice(&f64::NAN.to_be_bytes());
        assert!(decode(&nan).unwrap_err().to_string().contains("index 1"));
        assert!(decode(&valid[..3000]).is_err());
        let mut trailing = valid.to_vec();
        trailing.resize(8640, 0);
        assert!(decode(&trailing).is_err());
    }
    fn hdu(cards: &[&str], data: &[u8]) -> Vec<u8> {
        let mut bytes = Vec::new();
        for card in cards.iter().copied().chain(["END"]) {
            assert!(card.len() <= 80);
            bytes.extend(format!("{card:<80}").into_bytes());
        }
        bytes.resize(bytes.len().next_multiple_of(BLOCK), b' ');
        bytes.extend_from_slice(data);
        bytes.resize(bytes.len().next_multiple_of(BLOCK), 0);
        bytes
    }

    fn empty_primary() -> Vec<u8> {
        hdu(
            &["SIMPLE  = T", "BITPIX  = 8", "NAXIS   = 0", "EXTEND  = T"],
            &[],
        )
    }

    fn table_extension(name: &str) -> Vec<u8> {
        let mut row = Vec::new();
        row.extend(0.1f32.to_be_bytes());
        row.extend(0.1f64.to_be_bytes());
        row.extend((-123i16).to_be_bytes());
        row.extend((-456i32).to_be_bytes());
        row.extend(i64::MAX.to_be_bytes());
        row.push(255);
        row.extend(b"id   ");
        row.extend(b"object  ");
        let extname = format!("EXTNAME = '{name}'");
        hdu(
            &[
                "XTENSION= 'BINTABLE'",
                "BITPIX  = 8",
                "NAXIS   = 2",
                "NAXIS1  = 40",
                "NAXIS2  = 1",
                "PCOUNT  = 0",
                "GCOUNT  = 1",
                "TFIELDS = 8",
                &extname,
                "TTYPE1  = ' F32   ' / label",
                "TFORM1  = 'E'",
                "TTYPE2  = 'F64'",
                "TFORM2  = '1D'",
                "TTYPE3  = 'I16'",
                "TFORM3  = '1I'",
                "TTYPE4  = 'I32'",
                "TFORM4  = 'J'",
                "TTYPE5  = 'I64'",
                "TFORM5  = '1K'",
                "TTYPE6  = 'U8'",
                "TFORM6  = '1B'",
                "TTYPE7  = 'LABEL'",
                "TFORM7  = '5A'",
                "TTYPE8  = 'OBJECT'",
                "TFORM8  = '8A'",
                "TSCAL1  = 100D-2",
                "TZERO8  = -0E2",
            ],
            &row,
        )
    }

    fn set_card(bytes: &mut [u8], header: usize, key: &str, value: &str) {
        let cards = bytes[header..header + BLOCK].as_chunks_mut::<80>().0;
        let target = cards
            .iter_mut()
            .find(|card| std::str::from_utf8(&card[..8]).unwrap().trim_end() == key)
            .unwrap();
        *target = format!("{key:<8}= {value:<70}")
            .into_bytes()
            .try_into()
            .unwrap();
    }

    fn table_config() -> Config {
        Config {
            labels: vec!["LABEL".into()],
            objects: Some("OBJECT".into()),
            hdu: None,
        }
    }

    #[test]
    fn table_types_and_hdu_selection() {
        let mut bytes = empty_primary();
        bytes.extend(table_extension("O''Brien / stars"));
        let mut cfg = table_config();
        let (Data::Table(table, text), 2) = decode_with(&bytes, &cfg).unwrap() else {
            panic!("expected table")
        };
        assert_eq!(
            table.header,
            ["F32", "F64", "I16", "I32", "I64", "U8", "LABEL", "OBJECT"]
        );
        assert_eq!(
            table.rows[0],
            [
                "13421773/134217728",
                "3602879701896397/36028797018963968",
                "-123",
                "-456",
                "9223372036854775807",
                "255",
                "id",
                "object",
            ]
        );
        assert_eq!(table.labels, ["id"]);
        assert_eq!(table.objects, ["object"]);
        assert_eq!(text, BTreeSet::from(["LABEL".into(), "OBJECT".into()]));
        assert_eq!(
            decode_with(
                &bytes,
                &Config {
                    objects: None,
                    ..cfg.clone()
                }
            )
            .unwrap_err()
            .0,
            "FITS text column `OBJECT` must be pinned via `labels` or `objects`"
        );

        bytes.extend(table_extension("other"));
        assert!(
            decode_with(&bytes, &cfg)
                .unwrap_err()
                .0
                .contains("ambiguous")
        );
        for selection in [
            HduSelection::Index(2),
            HduSelection::Name("O'Brien / stars".into()),
        ] {
            cfg.hdu = Some(selection);
            assert!(matches!(
                decode_with(&bytes, &cfg),
                Ok((Data::Table(..), 2))
            ));
        }
        for selection in [
            HduSelection::Index(0),
            HduSelection::Index(4),
            HduSelection::Name("absent".into()),
        ] {
            cfg.hdu = Some(selection);
            assert!(decode_with(&bytes, &cfg).unwrap_err().0.contains("missing"));
        }
        set_card(&mut bytes, 3 * BLOCK, "EXTNAME", "'O''Brien / stars'");
        assert!(
            decode_with(&bytes, &cfg)
                .unwrap_err()
                .0
                .contains("duplicate FITS EXTNAME")
        );

        let mut bytes = hdu(
            &[
                "SIMPLE  = T",
                "BITPIX  = -32",
                "NAXIS   = 1",
                "NAXIS1  = 1",
                "EXTEND  = T",
            ],
            &1.5f32.to_be_bytes(),
        );
        bytes.extend(table_extension("other"));
        assert!(matches!(
            decode_with(&bytes, &Config::default()),
            Ok((Data::Dense(..), 1))
        ));
        assert_eq!(&*decode(&bytes).unwrap().data, &[1.5]);
        let cfg = Config {
            hdu: Some(HduSelection::Index(1)),
            ..Config::default()
        };
        assert!(matches!(
            decode_with(&bytes, &cfg),
            Ok((Data::Dense(..), 1))
        ));
        let cfg = Config {
            hdu: Some(HduSelection::Index(2)),
            ..table_config()
        };
        assert!(matches!(
            decode_with(&bytes, &cfg),
            Ok((Data::Table(..), 2))
        ));
        *bytes.last_mut().unwrap() = 1;
        assert!(decode(&bytes).unwrap_err().0.contains("padding"));
    }

    #[test]
    fn explicit_extension_can_skip_a_different_primary_image_type() {
        let mut bytes = hdu(
            &[
                "SIMPLE  = T",
                "BITPIX  = 16",
                "NAXIS   = 1",
                "NAXIS1  = 1",
                "EXTEND  = T",
                "BLANK   = -999",
            ],
            &1i16.to_be_bytes(),
        );
        bytes.extend(table_extension("stars"));
        assert!(decode(&bytes).is_err());
        let cfg = Config {
            hdu: Some(HduSelection::Name("stars".into())),
            ..table_config()
        };
        assert!(matches!(
            decode_with(&bytes, &cfg),
            Ok((Data::Table(..), 2))
        ));
    }

    #[test]
    fn refuses_malformed_binary_tables() {
        let mut valid = empty_primary();
        valid.extend(table_extension("stars"));
        for (key, value, message) in [
            ("TTYPE2", "'F32'", "duplicate FITS column name"),
            ("TTYPE2", "'   '", "empty FITS TTYPE"),
            ("TFORM2", "'2D'", "unsupported FITS TFORM"),
            ("TFORM2", "'1C'", "unsupported FITS TFORM"),
            ("TSCAL1", "1.00000000000000001", "unsupported FITS TSCAL"),
            ("TZERO8", "1E-1000", "unsupported FITS TZERO"),
            ("GCOUNT", "2", "GCOUNT"),
            ("PCOUNT", "1", "PCOUNT"),
            ("NAXIS2", "0", "non-ASCII FITS header card"),
        ] {
            let mut bytes = valid.clone();
            set_card(&mut bytes, BLOCK, key, value);
            assert!(
                decode_with(&bytes, &table_config())
                    .unwrap_err()
                    .0
                    .contains(message),
                "{key} {value}"
            );
        }
        for (card, message) in [
            ("TTYPE1  = 'duplicate'", "duplicate FITS keyword TTYPE1"),
            ("TTYPE9  = 'extra'", "extra FITS index"),
            ("TNULL1  = 0", "unsupported FITS TNULL"),
        ] {
            let mut bytes = valid.clone();
            let end = bytes[BLOCK..2 * BLOCK]
                .as_chunks::<80>()
                .0
                .iter()
                .position(|card| card.starts_with(b"END "))
                .unwrap()
                * 80
                + BLOCK;
            bytes[end..end + 80].copy_from_slice(format!("{card:<80}").as_bytes());
            bytes[end + 80..end + 160].copy_from_slice(format!("{:<80}", "END").as_bytes());
            assert!(
                decode_with(&bytes, &table_config())
                    .unwrap_err()
                    .0
                    .contains(message)
            );
        }
        for (offset, contents, message) in [
            (0, f32::INFINITY.to_be_bytes().to_vec(), "non-finite"),
            (4, f64::NAN.to_be_bytes().to_vec(), "non-finite"),
            (27, vec![0], "non-printable ASCII"),
        ] {
            let mut bytes = valid.clone();
            let start = 2 * BLOCK + offset;
            bytes[start..start + contents.len()].copy_from_slice(&contents);
            assert!(
                decode_with(&bytes, &table_config())
                    .unwrap_err()
                    .0
                    .contains(message)
            );
        }
        let mut duplicate = valid.clone();
        set_card(&mut duplicate, BLOCK, "NAXIS2", "2");
        duplicate.copy_within(2 * BLOCK..2 * BLOCK + 40, 2 * BLOCK + 40);
        let cfg = table_config();
        assert!(
            decode_with(&duplicate, &cfg)
                .unwrap_err()
                .0
                .contains("FITS row 2: duplicate row label `id`")
        );
        assert!(decode_with(&valid[..valid.len() - 1], &cfg).is_err());
        valid.push(0);
        assert!(
            decode_with(&valid, &cfg)
                .unwrap_err()
                .0
                .contains("truncated FITS header")
        );
        assert!(
            decode_with(b"version https://git-lfs.github.com/spec/v1\n", &cfg)
                .unwrap_err()
                .0
                .contains("Git LFS pointer")
        );
    }

    fn tiled(
        algorithm: &str,
        bitpix: i32,
        extra: &[&str],
        tiles: &[&[u8]],
        descriptor: &str,
    ) -> Vec<u8> {
        let word = if descriptor.contains('Q') { 8 } else { 4 };
        let int = |n: usize| (n as i64).to_be_bytes()[8 - word..].to_vec();
        let rows = format!("NAXIS2  = {}", tiles.len());
        let width = format!("NAXIS1  = {}", 2 * word);
        let heap_size = format!("PCOUNT  = {}", tiles.iter().map(|t| t.len()).sum::<usize>());
        let form = format!("TFORM1  = '{descriptor}'");
        let algorithm = format!("ZCMPTYPE= '{algorithm}'");
        let bitpix = format!("ZBITPIX = {bitpix}");
        let cards = [
            "XTENSION= 'BINTABLE'",
            "BITPIX  = 8",
            "NAXIS   = 2",
            &width,
            &rows,
            &heap_size,
            "GCOUNT  = 1",
            "TFIELDS = 1",
            "TTYPE1  = 'COMPRESSED_DATA'",
            &form,
            "ZIMAGE  = T",
            &algorithm,
            &bitpix,
        ];
        let mut table = Vec::new();
        let mut heap = Vec::new();
        for tile in tiles {
            table.extend(int(tile.len()));
            table.extend(int(heap.len()));
            heap.extend_from_slice(tile);
        }
        table.extend(heap);
        let mut fits = empty_primary();
        fits.extend(hdu(&[&cards, extra].concat(), &table));
        fits
    }

    // Independent gzip members generated by Python's gzip module from big-endian floats.
    const GZIP1: &[u8] = &[
        31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 115, 96, 128, 0, 251, 7, 16, 26, 0, 105, 90, 136, 157,
        16, 0, 0, 0,
    ];
    const GZIP2: &[u8] = &[
        31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 115, 176, 103, 120, 192, 128, 4, 0, 170, 32, 115, 244,
        16, 0, 0, 0,
    ];

    #[test]
    fn exact_lossless_tiles_and_edge_order() {
        let bytes = tiled(
            "NOCOMPRESS",
            8,
            &[
                "ZNAXIS  = 2",
                "ZNAXIS1 = 3",
                "ZNAXIS2 = 3",
                "ZTILE1  = 2",
                "ZTILE2  = 2",
            ],
            &[&[0, 1, 3, 4], &[2, 5], &[6, 7], &[8]],
            "1PB(4)",
        );
        let data = decode(&bytes).unwrap();
        assert_eq!(data.shape, [3, 3]);
        assert_eq!(&*data.data, &[0., 1., 2., 3., 4., 5., 6., 7., 8.]);
        assert!(data.exact);
        for (algorithm, compressed, quantization) in
            [("GZIP_1", GZIP1, "NO_DITHER"), ("GZIP_2", GZIP2, "NONE")]
        {
            let hdu = tiled(
                algorithm,
                -64,
                &[
                    "ZNAXIS  = 1",
                    "ZNAXIS1 = 2",
                    &format!("ZQUANTIZ= '{quantization}'"),
                ],
                &[compressed],
                "1QB",
            );
            let data = decode(&hdu).unwrap();
            assert_eq!(data.shape, [2]);
            assert_eq!(&*data.data, &[2., 0.5]);
            assert!(data.exact);
        }
        let mut rows = [0; 16].to_vec();
        rows[8..12].copy_from_slice(&2i32.to_be_bytes());
        rows.extend([0; 8]);
        rows.extend((-123i16).to_be_bytes());
        rows.extend(456i16.to_be_bytes());
        let mut file = empty_primary();
        file.extend(hdu(
            &[
                "XTENSION= 'BINTABLE'",
                "BITPIX  = 8",
                "NAXIS   = 2",
                "NAXIS1  = 16",
                "NAXIS2  = 1",
                "PCOUNT  = 12",
                "GCOUNT  = 1",
                "TFIELDS = 2",
                "THEAP   = 24",
                "TTYPE1  = 'COMPRESSED_DATA'",
                "TFORM1  = '1PB'",
                "TTYPE2  = 'UNCOMPRESSED_DATA'",
                "TFORM2  = '1PI(2)'",
                "ZIMAGE  = T",
                "ZCMPTYPE= 'NOCOMPRESS'",
                "ZBITPIX = 16",
                "ZNAXIS  = 1",
                "ZNAXIS1 = 2",
            ],
            &rows,
        ));
        assert_eq!(&*decode(&file).unwrap().data, &[-123., 456.]);
    }

    #[test]
    fn rice_widths_and_block_modes_match_cfitsio() {
        // Compressed by CFITSIO's fits_rcomp_byte, fits_rcomp_short and fits_rcomp.
        let cases: [(i32, usize, &[u8], &[f64]); 4] = [
            (
                8,
                1,
                &[248, 82, 81, 128, 73, 0],
                &[248., 249., 250., 250., 247., 255., 0., 1.],
            ),
            (
                16,
                2,
                &[
                    131, 0, 240, 0, 0, 96, 16, 0, 41, 248, 218, 73, 128, 0, 15, 175, 96, 0, 32,
                ],
                &[-32000., 32767., -32768., 12345., -32123., -32123., 0., 1.],
            ),
            (
                32,
                4,
                &[
                    0, 0, 0, 0, 208, 0, 0, 0, 7, 255, 255, 255, 240, 0, 0, 0, 23, 255, 252, 252,
                    104, 0, 10, 219, 56, 0, 0, 0, 0, 0, 7, 215, 176, 0, 0, 0, 16,
                ],
                &[
                    0.,
                    2147483647.,
                    -2147483648.,
                    12345.,
                    -32123.,
                    -32123.,
                    0.,
                    1.,
                ],
            ),
            (32, 4, &[0, 0, 0, 23, 0, 0], &[23.; 34]),
        ];
        for (bitpix, width, compressed, expected) in cases {
            let extra = [
                "ZNAXIS  = 1",
                &format!("ZNAXIS1 = {}", expected.len()),
                "ZNAME1  = 'BLOCKSIZE'",
                "ZVAL1   = 32",
                "ZNAME2  = 'BYTEPIX'",
                &format!("ZVAL2   = {width}"),
            ];
            assert_eq!(
                &*decode(&tiled("RICE_1", bitpix, &extra, &[compressed], "PB"))
                    .unwrap()
                    .data,
                expected
            );
            assert!(
                decode(&tiled(
                    "RICE_1",
                    bitpix,
                    &extra,
                    &[&compressed[..compressed.len() - 1]],
                    "PB"
                ))
                .is_err()
            );
        }
    }

    #[test]
    fn refuses_aliased_compressed_tile_descriptors() {
        let mut file = tiled(
            "GZIP_1",
            -64,
            &["ZNAXIS  = 2", "ZNAXIS1 = 2", "ZNAXIS2 = 8"],
            &[GZIP1; 8],
            "1PB",
        );
        set_card(&mut file, BLOCK, "PCOUNT", &GZIP1.len().to_string());
        let heap_end = 2 * BLOCK + 8 * 8 + GZIP1.len();
        file[heap_end..].fill(0);
        for row in file[2 * BLOCK..2 * BLOCK + 8 * 8].as_chunks_mut::<8>().0 {
            row[4..].fill(0);
        }
        let error = decode(&file).unwrap_err();
        assert_eq!(
            error.0,
            "FITS tile 2 overlaps tile 1 in the FITS heap; each tile must occupy distinct bytes"
        );
    }

    #[test]
    fn checks_heap_overlap_across_tile_columns_independently_of_row_order() {
        let mut rows = Vec::new();
        for (count, offset) in [(4i32, 0i32), (0, 0), (0, 0), (2, 3)] {
            rows.extend(count.to_be_bytes());
            rows.extend(offset.to_be_bytes());
        }
        rows.extend([0, 1, 0, 2, 0, 3, 0, 4]);
        let mut file = empty_primary();
        file.extend(hdu(
            &[
                "XTENSION= 'BINTABLE'",
                "BITPIX  = 8",
                "NAXIS   = 2",
                "NAXIS1  = 16",
                "NAXIS2  = 2",
                "PCOUNT  = 8",
                "GCOUNT  = 1",
                "TFIELDS = 2",
                "TTYPE1  = 'COMPRESSED_DATA'",
                "TFORM1  = '1PB'",
                "TTYPE2  = 'UNCOMPRESSED_DATA'",
                "TFORM2  = '1PI'",
                "ZIMAGE  = T",
                "ZCMPTYPE= 'NOCOMPRESS'",
                "ZBITPIX = 16",
                "ZNAXIS  = 2",
                "ZNAXIS1 = 2",
                "ZNAXIS2 = 2",
            ],
            &rows,
        ));
        let error = decode(&file).unwrap_err();
        assert_eq!(
            error.0,
            "FITS tile 2 overlaps tile 1 in the FITS heap; each tile must occupy distinct bytes"
        );

        file[2 * BLOCK + 28..2 * BLOCK + 32].copy_from_slice(&4i32.to_be_bytes());
        assert_eq!(&*decode(&file).unwrap().data, &[1., 2., 3., 4.]);

        file[2 * BLOCK + 4..2 * BLOCK + 8].copy_from_slice(&4i32.to_be_bytes());
        file[2 * BLOCK + 28..2 * BLOCK + 32].copy_from_slice(&0i32.to_be_bytes());
        assert_eq!(&*decode(&file).unwrap().data, &[3., 4., 1., 2.]);
    }

    #[test]
    fn accepts_highly_compressible_gzip_tiles_at_their_stored_pixel_width() {
        // gzip.compress(bytes(1 << 18), mtime=0)
        let mut mask = Vec::from([
            31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 237, 193, 49, 1, 0, 0, 0, 194, 160, 245, 79, 237,
            109, 7, 160,
        ]);
        mask.extend([0; 254]);
        mask.extend([222, 0, 34, 234, 14, 226, 0, 0, 4, 0]);

        // gzip.compress(bytes(1 << 23), mtime=0), with a 1026:1 expansion ratio.
        let mut float = Vec::from([
            31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 236, 193, 1, 1, 0, 0, 0, 128, 144, 254, 175, 238, 8,
            10,
        ]);
        float.extend([0; 4094]);
        float.extend([128, 219, 131, 3, 2, 0, 0, 0, 0, 33, 255, 95, 55, 36]);
        float.extend([0; 4033]);
        float.extend([156, 5, 69, 188, 210, 26, 0, 0, 128, 0]);

        for (bitpix, pixels, compressed) in [(8, 1 << 18, mask), (-64, 1 << 20, float)] {
            let file = tiled(
                "GZIP_1",
                bitpix,
                &["ZNAXIS  = 1", &format!("ZNAXIS1 = {pixels}")],
                &[&compressed],
                "1PB",
            );
            let data = decode(&file).unwrap();
            assert_eq!(data.shape, [pixels]);
            assert_eq!(data.data.len(), pixels);
            assert!(data.data.iter().all(|&pixel| pixel == 0.));
        }
    }

    #[test]
    fn refuses_tiled_image_dimensions_beyond_decoding_budgets() {
        for (width, message) in [
            (
                131_073,
                "tiled FITS image expands 27 compressed heap bytes to 1048584 bytes, exceeding Plumb's 2048:1 limit; store it with smaller tiles or uncompressed",
            ),
            (
                4_194_305,
                "tiled FITS tile requires 33554440 bytes, exceeding Plumb's per-tile limit of 33554432 bytes",
            ),
            (
                16_777_217,
                "tiled FITS image has 16777217 pixels, exceeding Plumb's limit of 16777216 pixels",
            ),
        ] {
            let file = tiled(
                "GZIP_1",
                -64,
                &["ZNAXIS  = 1", &format!("ZNAXIS1 = {width}")],
                &[GZIP1],
                "1PB",
            );
            let error = decode(&file).unwrap_err();
            assert_eq!(error.0, message);
        }
    }

    #[test]
    fn refuses_corrupt_tile_data_and_metadata() {
        let axis = ["ZNAXIS  = 1", "ZNAXIS1 = 2"];
        let file = |algorithm, extra: &[&str], tile: &[u8]| {
            tiled(algorithm, -64, &[&axis[..], extra].concat(), &[tile], "1PB")
        };
        for (extra, message) in [
            ("ZQUANTIZ= 'SUBTRACTIVE_DITHER_1'", "ZQUANTIZ"),
            ("ZSCALE  = 1.0000000000000001", "ZSCALE"),
            ("ZZERO   = 0.001", "ZZERO"),
            ("ZTILE1  = 1", "tile grid"),
        ] {
            assert!(
                decode(&file("GZIP_1", &[extra], GZIP1))
                    .unwrap_err()
                    .0
                    .contains(message)
            );
        }
        for algorithm in ["PLIO_1", "HCOMPRESS_1", "RICE_1"] {
            assert!(decode(&file(algorithm, &[], GZIP1)).is_err());
        }
        for (index, message) in [(GZIP1.len() - 8, "CRC32"), (GZIP1.len() - 4, "ISIZE")] {
            let mut corrupt = GZIP1.to_vec();
            corrupt[index] ^= 1;
            assert!(
                decode(&file("GZIP_1", &[], &corrupt))
                    .unwrap_err()
                    .0
                    .contains(message)
            );
        }
        assert!(decode(&file("GZIP_1", &[], &GZIP1[..18])).is_err());
        let mut corrupted = file("GZIP_1", &[], GZIP1);
        corrupted[2 * BLOCK + 4..2 * BLOCK + 8].copy_from_slice(&i32::MAX.to_be_bytes());
        assert!(
            decode(&corrupted)
                .unwrap_err()
                .0
                .contains("outside the FITS heap")
        );
        let mut truncated_descriptor = file("GZIP_1", &[], GZIP1);
        set_card(&mut truncated_descriptor, BLOCK, "TFORM1", "'1QB'");
        assert!(
            decode(&truncated_descriptor)
                .unwrap_err()
                .0
                .contains("column widths do not match NAXIS1")
        );
        let mut quantized = file("GZIP_1", &["ZQUANTIZ= 'NO_DITHER'"], GZIP1);
        set_card(&mut quantized, BLOCK, "TTYPE1", "'ZSCALE'");
        assert!(
            decode(&quantized)
                .unwrap_err()
                .0
                .contains("unsupported tile column")
        );
        let mut nonfinite = f64::INFINITY.to_be_bytes().to_vec();
        nonfinite.extend([0; 8]);
        assert!(
            decode(&file("NOCOMPRESS", &[], &nonfinite))
                .unwrap_err()
                .0
                .contains("non-finite")
        );
        assert!(
            decode(&file("NOCOMPRESS", &[], &[0; 15]))
                .unwrap_err()
                .0
                .contains("decoded size")
        );
        let mut bad_padding = file("GZIP_1", &[], GZIP1);
        *bad_padding.last_mut().unwrap() = 1;
        assert!(decode(&bad_padding).unwrap_err().0.contains("padding"));
    }
}
