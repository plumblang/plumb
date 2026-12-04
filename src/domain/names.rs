use std::collections::BTreeSet;

pub(crate) fn closest_names<'a>(
    query: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    limit: usize,
) -> Vec<&'a str> {
    if query.is_empty() {
        return Vec::new();
    }
    let folded = query.to_lowercase();
    let query_chars: Vec<_> = folded.chars().collect();
    let short = query.chars().count() < 3;
    let unqualified = !folded.contains('.');
    let threshold = (query_chars.len() / 3).clamp(1, 3);
    let mut ranked = BTreeSet::new();
    for candidate in candidates {
        if candidate == query {
            continue;
        }
        let spelling = candidate.to_lowercase();
        if spelling == folded {
            ranked.insert((0, 0, candidate));
            continue;
        }
        if short {
            continue;
        }
        let suffix = spelling.rsplit('.').next().unwrap_or(&spelling);
        if unqualified && suffix == folded {
            ranked.insert((1, 0, candidate));
            continue;
        }
        let distance = edit_distance(&query_chars, &spelling);
        if distance <= threshold {
            ranked.insert((2, distance, candidate));
        } else if unqualified && suffix != spelling {
            let distance = edit_distance(&query_chars, suffix);
            if distance <= threshold {
                ranked.insert((3, distance, candidate));
            }
        }
    }
    ranked
        .into_iter()
        .take(limit)
        .map(|(_, _, name)| name)
        .collect()
}

fn edit_distance(query: &[char], candidate: &str) -> usize {
    let mut previous: Vec<_> = (0..=query.len()).collect();
    let mut two_back = vec![0; previous.len()];
    let mut current = vec![0; previous.len()];
    let mut previous_letter = None;
    for (i, letter) in candidate.chars().enumerate() {
        current[0] = i + 1;
        for (j, &other) in query.iter().enumerate() {
            let mut distance = (previous[j] + usize::from(other != letter))
                .min(previous[j + 1] + 1)
                .min(current[j] + 1);
            if j > 0 && previous_letter == Some(other) && query[j - 1] == letter {
                distance = distance.min(two_back[j - 1] + 1);
            }
            current[j + 1] = distance;
        }
        std::mem::swap(&mut two_back, &mut previous);
        std::mem::swap(&mut previous, &mut current);
        previous_letter = Some(letter);
    }
    previous[query.len()]
}
