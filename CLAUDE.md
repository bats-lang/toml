# toml

## parse-limits: parse_whole says when a document does not fit

`parse_whole` is the one parse: its type has `Whole`, `Too_many_bytes` and
`Too_many_entries`, so a caller cannot take a cut document for a whole one.
`parse`, which copied at most TOML_MAX_BUF bytes and kept at most
TOML_MAX_ENTRIES entries and returned ok with no sign that anything was left
out, was removed by bats-lang/toml#48 once bats (the one dependent) called
`parse_whole`. The test `tests/dynamic/limits` runs the limits.
