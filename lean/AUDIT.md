# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 12.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `E6P2.appA_rule_checks` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.appA_table` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_3_1_1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_3_1_2` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_3_1_3` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_3_1_4` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_3_1_neg` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_3_2_bbw` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_3_2_graded` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_3_3_bbw` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_3_3_graded` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_5_1_bbw` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.lemma_5_1_graded` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.prop_2_1_ranks` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.prop_2_2_ranks` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.prop_3_4_gram` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.prop_3_4_irreducible_pairs` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.prop_3_4_pos_def` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.prop_4_1_koszul_acyclic` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.prop_4_1_targets` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.prop_5_3_table` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.prop_5_4_bbw` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.sec_1_K0_rank` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.sec_1_fano_index` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.sec_2_1_dual` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.sec_2_1_ranks` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.sec_2_1_root_data` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.sec_2_1_tensor_w1_w6` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.thm_1_1_1_sigma_invariant` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.thm_1_1_2_objects` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.thm_1_1_3_blocks` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `E6P2.thm_1_2_2_functor_identities` | 44 | `propext` |
