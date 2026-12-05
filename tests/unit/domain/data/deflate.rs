mod tests {
    use plumb::domain::data::deflate::*;

    #[test]
    fn independently_encoded_dynamic_and_stored_blocks() {
        // gzip.compress(b"a" * 6000, mtime=0)
        let dynamic = [
            31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 237, 193, 49, 1, 0, 0, 0, 194, 160, 172, 235, 95,
            194, 16, 190, 64, 1, 0, 0, 0, 0, 0, 175, 1, 155, 223, 169, 41, 112, 23, 0, 0,
        ];
        let mut stored = vec![31, 139, 8, 0, 0, 0, 0, 0, 4, 255, 1, 16, 0, 239, 255];
        stored.extend([0; 16]);
        stored.extend([85, 75, 187, 236, 16, 0, 0, 0]);
        assert_eq!(gzip(&dynamic, 6000).unwrap(), vec![b'a'; 6000]);
        assert_eq!(gzip(&stored, 16).unwrap(), vec![0; 16]);
        let mut combined = stored.clone();
        combined.extend(dynamic);
        assert_eq!(
            gzip(&combined, 6016).unwrap(),
            [vec![0; 16], vec![b'a'; 6000]].concat()
        );
        assert!(gzip(&dynamic, 5999).unwrap_err().0.contains("tile size"));
        assert!(
            gzip(&dynamic, 6001)
                .unwrap_err()
                .0
                .contains("tile dimensions")
        );
        stored[13] = 0;
        assert!(
            gzip(&stored, 16)
                .unwrap_err()
                .0
                .contains("stored block length")
        );
    }

    #[test]
    fn refuses_reserved_dynamic_distance_counts() {
        for count in [31u16, 32] {
            let header = ((count - 1) << 5).to_le_bytes();
            let mut bits = Bits {
                rest: &header,
                byte: 0,
                remaining: 0,
            };
            assert_eq!(
                dynamic(&mut bits).unwrap_err().0,
                "invalid gzip tile: reserved distance count"
            );
        }
    }

    #[test]
    fn optional_gzip_header_and_truncated_or_trailing_data() {
        // gzip.compress(b"\x00", mtime=0), with all optional header fields added.
        let mut gzip_bytes = vec![31, 139, 8, 31, 0, 0, 0, 0, 0, 255, 2, 0, 88, 89];
        gzip_bytes.extend(b"tile\0metadata\0");
        gzip_bytes.extend((crc32(&gzip_bytes) as u16).to_le_bytes());
        gzip_bytes.extend([99, 0, 0, 141, 239, 2, 210, 1, 0, 0, 0]);
        assert_eq!(gzip(&gzip_bytes, 1).unwrap(), [0]);
        for len in 0..gzip_bytes.len() {
            assert!(gzip(&gzip_bytes[..len], 1).is_err(), "length {len}");
        }
        let mut trailing = gzip_bytes.clone();
        trailing.push(0);
        assert!(gzip(&trailing, 1).is_err());
        gzip_bytes[12] ^= 1;
        assert!(
            gzip(&gzip_bytes, 1)
                .unwrap_err()
                .0
                .contains("header CRC mismatch")
        );
    }
}
