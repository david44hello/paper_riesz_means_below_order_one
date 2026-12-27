# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Drum.Paper.corollary_3_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.corollary_8_3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.corollary_A7_2` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.lemma_3_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.lemma_4_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.lemma_5_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.lemma_8_2` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.proposition_A5_1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.theorem_1_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.theorem_3_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.theorem_6_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.theorem_7_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.theorem_8_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.theorem_9_1` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.theorem_A1_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.theorem_A1_2` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Drum.Paper.theorem_A7_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
