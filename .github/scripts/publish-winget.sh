#!/usr/bin/env bash
set -euo pipefail

: "${GH_TOKEN:?Set the WINGET_TOKEN repository secret}"
version=$1
upstream=microsoft/winget-pkgs
fork=sprajs/winget-pkgs
branch="plumb-$version"
manifest="manifests/s/sprajs/plumb/$version"

if [[ "$(gh api "repos/$fork" --jq '.parent.full_name')" != "$upstream" ]]; then
    echo "Create $fork as a fork of $upstream first." >&2
    exit 1
fi
existing_pr=$(gh api --method GET "repos/$upstream/pulls" -f head="sprajs:$branch" \
    -f state=open --jq '.[0].html_url // empty')
if [[ -n "$existing_pr" ]]; then
    echo "$existing_pr"
    exit 0
fi

gh repo sync "$fork" --source "$upstream" --branch master
git clone --filter=blob:none --depth 1 --sparse --branch master \
    "https://github.com/$fork.git" winget-source
git -C winget-source sparse-checkout set -- "$manifest"
if [[ -d "winget-source/$manifest" ]]; then
    diff -r channels/winget "winget-source/$manifest"
    echo "::notice::WinGet already carries Plumb $version"
    exit 0
fi

if [[ -n "$(git -C winget-source ls-remote --heads origin "refs/heads/$branch")" ]]; then
    git -C winget-source fetch --depth 1 origin "refs/heads/$branch"
    git -C winget-source checkout --detach FETCH_HEAD
    diff -r channels/winget "winget-source/$manifest"
else
    mkdir -p "winget-source/$manifest"
    cp channels/winget/*.yaml "winget-source/$manifest/"
    git -C winget-source add -- "$manifest"
    git -C winget-source -c user.name='github-actions[bot]' \
        -c user.email='41898282+github-actions[bot]@users.noreply.github.com' \
        commit -m "New version: sprajs.plumb version $version"
    git -C winget-source -c credential.helper= -c 'credential.helper=!gh auth git-credential' \
        push origin "HEAD:refs/heads/$branch"
fi
gh pr create --repo "$upstream" --base master --head "sprajs:$branch" \
    --title "New version: sprajs.plumb version $version" \
    --body "Plumb release https://github.com/plumblang/plumb/releases/tag/v$version"
