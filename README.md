# Erdős Problem #535 from the fixed-base sunflower theorem

**Credit.** The combinatorial input is OpenAI's: [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) (commit `0a7d702`) proves the Erdős–Rado sunflower conjecture with a fixed base, `OAI.Combinatorics.Sunflower.erdosRadoSunflower`: for each r ≥ 3 there is C such that every family of more than C^k sets of size k contains r sets with a common pairwise intersection. Erdős (Math. Comp. 18 (1964)) proved f₃(N) > N^(c / log log N) and asked for the matching upper bound. The auxiliary statement with Ω is from Erdős (1973), after a remark of Abbott. This repository adds a Lean 4 proof of the formal-conjectures statements from the openai/math theorem.

**Statement.** `f r N` is the largest size of a set A ⊆ {1, …, N} with no r elements of constant pairwise gcd; `Ω a` counts the prime factors of a with multiplicity. Definitions and statements are from formal-conjectures (`ErdosProblems/535.lean`, commit `80b5e12`), verbatim.

| Theorem | Statement | Axioms |
|---|---|---|
| `Erdos535.erdos_535` | for every r ≥ 3 there is c > 0 with f r N ≤ N^(c / log log N) for all large N | propext, Classical.choice, Quot.sound |
| `Erdos535.erdos_535.variants.first_open_case` | the same bound for r = 3 | propext, Classical.choice, Quot.sound |
| `Erdos535.erdos_535.variants.sunflower_strong` | for r ≥ 3 there is c_r > 0 such that a set of positive integers a with Ω a = k and no r elements with constant pairwise gcd d and quotients coprime to d has at most c_r^k elements | propext, Classical.choice, Quot.sound |

**Proof.** `Transfer.lean` derives the three statements from `FixedBase`, the statement of `erdosRadoSunflower`. A number a with Ω a = k is coded as a set of 2k labels: its primes, the digits of each exponent, and padding. r codes that form a sunflower give r numbers with constant pairwise gcd and coprime quotients, so `sunflower_strong` holds with c_r = C². For `erdos_535`, each a ≤ N splits into a √(log N)-smooth part and a rough part; the smooth parts take few values, the rough parts have few prime factors, and `sunflower_strong` bounds each class. `Solution.lean` applies `erdosRadoSunflower`.

**Files.** `Challenge.lean` (statements), `Solution.lean` (proofs), `Defs.lean` (the formal-conjectures definitions, with the text and imports of `Challenge.lean`), `Transfer.lean`, and the import closure of `OAI.Combinatorics.Sunflower.FixedBase`: `OAI/` (7,272 files from openai/math), `Lemmata/` (37 files from ZIB-IOL/lemmata) and `FixedPointTheorems/` (5 files from harfe/fixed-point-theorems-lean4). Each directory has `SHA256SUMS`, `SHA256SUMS.upstream` and its license. `OAI/PATCHES.md` lists the changes for this toolchain: module form for every file, one build option, and proof-only changes to single files. No statement changes.

**Build.** Lean v4.35.0-rc2, Mathlib `065356127b1d`:

    lake exe cache get
    lake build

**License.** Apache-2.0. `OAI/` is Apache-2.0 (`OAI/LICENSE`), `Lemmata/` is CC BY 4.0 (`Lemmata/LICENSE`), `FixedPointTheorems/` is MIT (`FixedPointTheorems/LICENSE`). The definitions and statements in `Challenge.lean` and `Defs.lean` are from formal-conjectures, Apache-2.0.
