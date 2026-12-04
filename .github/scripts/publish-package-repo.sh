#!/usr/bin/env bash
set -euo pipefail

channel=$1
version=$2
case "$channel" in
    homebrew)
        repository=plumblang/homebrew-tap
        source_file=channels/homebrew/plumb.rb
        target_file=Formula/plumb.rb
        secret=HOMEBREW_TAP_TOKEN
        ;;
    scoop)
        repository=plumblang/scoop-bucket
        source_file=channels/scoop/plumb.json
        target_file=bucket/plumb.json
        secret=SCOOP_BUCKET_TOKEN
        ;;
    *) exit 1 ;;
esac

: "${GH_TOKEN:?Set the $secret repository secret}"
git -c credential.helper= -c 'credential.helper=!gh auth git-credential' \
    clone --depth 1 "https://github.com/$repository.git" distribution
if [[ -f "distribution/$target_file" ]]; then
    if [[ "$channel" == homebrew ]]; then
        current=$(sed -nE 's/^  version "([0-9.]+)"$/\1/p' "distribution/$target_file")
    else
        current=$(jq -er '.version' "distribution/$target_file")
    fi
    if [[ ! "$current" =~ ^0\.[0-9]+\.[0-9]+$ ]]; then
        echo "Could not determine the current version in $repository" >&2
        exit 1
    fi
    if [[ "$(printf '%s\n' "$version" "$current" | sort -V | tail -n 1)" != "$version" ]]; then
        echo "::notice::$repository already has Plumb $current"
        exit 0
    fi
fi
install -D -m 644 "$source_file" "distribution/$target_file"
git -C distribution add -- "$target_file"
if git -C distribution diff --cached --quiet; then
    echo "::notice::$repository already has this package"
    exit 0
fi
git -C distribution -c user.name='github-actions[bot]' \
    -c user.email='41898282+github-actions[bot]@users.noreply.github.com' \
    commit -m "Release Plumb $version"
git -C distribution -c credential.helper= -c 'credential.helper=!gh auth git-credential' push
