"""Optional network replay of the pinned keyword survey. No extraction to disk."""
from pathlib import Path
import argparse
import json
import re
import tarfile
import urllib.request

PATTERN = re.compile(
    rb"neutr(?:ix|ices)|external[ _-]?numbers?|least[ _-]?positive|smallest[ _-]?positive|"
    rb"infinitesimal|absorptive[ _-]?semiring|provenance[ _-]?semiring|lexicographic[ _-]?semiring|"
    rb"ordered[ _-]?semiring|semiring[ _-]?orders?|nonarchimedean|nonstandard[ _-]?analysis|"
    rb"hyperreal|supertropical|bipotent|dual[ _-]?numbers?|idempotent[ _-]?semiring|"
    rb"semiring[ _-]?with[ _-]?ghosts|semiring[ _-]?extension|idealization|"
    rb"trivial[ _-]?sq[ _-]?zero|Dinis|van den Berg", re.I)
EXTENSIONS = ('.lean', '.md', '.thy', '.mm', '.tex', '.ml', '.yaml')


def pins():
    table = Path(__file__).with_name('Repositories.md').read_text(encoding='utf-8-sig')
    rows = re.findall(r"^\| \[([\w.-]+/[\w.-]+)\]\(https://github.com/\1/tree/([0-9a-f]{40})\)"
                      r" \| \w+ \| ([\d,]+) files, ([\d,]+) with search terms", table, re.M)
    if len(rows) != 5:
        raise ValueError("Expected five revision pins and scan counts")
    return {repo: (sha, int(files.replace(',', '')), int(hits.replace(',', '')))
            for repo, sha, files, hits in rows}


def scan(repo, sha, show_hits):
    count = hits = 0
    url = f'https://codeload.github.com/{repo}/tar.gz/{sha}'
    with urllib.request.urlopen(url, timeout=170) as stream, tarfile.open(
            fileobj=stream, mode='r|gz', bufsize=512*1024) as archive:
        for item in archive:
            name = item.name.split('/', 1)[-1]
            if not item.isfile() or not name.lower().endswith(EXTENSIONS):
                continue
            count += 1
            with archive.extractfile(item) as file:
                matches = sorted({x.lower().decode() for x in PATTERN.findall(file.read())})
            if matches:
                hits += 1
                if show_hits:
                    print(json.dumps([repo, name, matches]))
    return count, hits


if __name__ == '__main__':
    records = pins()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', choices=[*records, 'all'], help='Archive to stream')
    parser.add_argument('--hits', action='store_true', help='Print matched paths and keywords')
    args = parser.parse_args()
    for name, (sha, count, hits) in records.items():
        if args.repo in (name, 'all'):
            actual = scan(name, sha, args.hits)
            print(name, sha, actual, flush=True)
            if actual != (count, hits):
                raise SystemExit(f'Expected {(count, hits)} for {name}')
