#!/usr/bin/env python3
"""Give every described theorem-like item of a LaTeX file a tag made from its description.

    python3 retag.py INPUT.tex > OUTPUT.tex

The new file goes to standard output. The input file is not changed.

An item is matched as (environment_name, description, old_tag):

    \\begin{lemma}[The matrix exponential]\\label{lem:exp}

with only whitespace between the description and the \\label. The \\label may be absent.
The generated tag is

    lem:the-matrix-exponential

that is: the prefix for the environment, a colon, and the description in lower case with
every run of characters other than a-z and 0-9 replaced by one hyphen (none at the ends).

Every occurrence of an old tag in the file is replaced by the generated tag: at the item, in
references, and as the stem of a part's tag (lem:exp:ode keeps its :ode). An item with a
description and no tag gets the generated tag. An item without a description is not matched.

If two matched items have the same old tag, or the same generated tag, the script prints a
message to standard error, writes no output, and exits with code 1.
"""
import re
import sys

PREFIX = {'theorem': 'thm', 'lemma': 'lem', 'definition': 'def', 'remark': 'rem',
          'example': 'ex'}

# groups: 1 environment_name, 2 description with its brackets, 3 whitespace, 4 old_tag
ITEM = (r'\\begin\{(' + '|'.join(PREFIX) + r')\}(\[[^\]]*\])'
        r'(?:(\s*)\\label\{([^}]*)\})?')


def generated_tag(environment_name, description):
    body = re.sub(r'[^a-z0-9]+', '-', description[1:-1].lower()).strip('-')
    return PREFIX[environment_name] + ':' + body


def first_repeated(tags):
    seen = set()
    for tag in tags:
        if tag in seen:
            return tag
        seen.add(tag)
    return None


def main():
    if len(sys.argv) != 2:
        sys.exit('usage: python3 retag.py INPUT.tex > OUTPUT.tex')
    with open(sys.argv[1], encoding='utf-8') as f:
        text = f.read()

    matches = list(re.finditer(ITEM, text))
    old_tags = [m.group(4) for m in matches if m.group(4)]
    new_tags = [generated_tag(m.group(1), m.group(2)) for m in matches]

    repeated = first_repeated(old_tags)
    if repeated is not None:
        sys.exit('multiply defined tag: ' + repeated)
    repeated = first_repeated(new_tags)
    if repeated is not None:
        sys.exit('same tag generated twice: ' + repeated)

    rename = {m.group(4): new for m, new in zip(matches, new_tags) if m.group(4)}

    # One substitution over the whole file: either an item, or an old tag standing elsewhere
    # as a whole tag or as the stem of a part's tag.
    pattern = ITEM
    if rename:
        stems = '|'.join(re.escape(tag) for tag in sorted(rename, key=len, reverse=True))
        pattern += r'|(?<=[{,])(' + stems + r')(?=[}:,])'          # group 5

    def replace(m):
        if m.group(1) is None:
            return rename[m.group(5)]
        return ('\\begin{' + m.group(1) + '}' + m.group(2) + (m.group(3) or '')
                + '\\label{' + generated_tag(m.group(1), m.group(2)) + '}')

    sys.stdout.write(re.sub(pattern, replace, text))


if __name__ == '__main__':
    main()
