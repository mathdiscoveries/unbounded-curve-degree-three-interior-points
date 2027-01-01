# Sources read for the tools of the proof

The written proof uses cell decomposition in o-minimal structures, Higman's lemma and the Tarski-Seidenberg
theorem. The library proves all three; Higman's lemma is in Mathlib. This file says where each was read, on
December 31, 2026.

| Key | Citation | Read | What it supports |
|---|---|---|---|
| `coste2026` | Michel Coste, *An Introduction to O-minimal Geometry*, arXiv:2611.32426v1 (notes of November 1999) | Section 1.2, the beginning of Chapter 2, Theorems 2.1, 2.9, 2.10 and 3.1 | The monotonicity theorem, uniform finiteness, cell decomposition and definable choice, and which papers they come from. |
| `powell2012` | Thomas Powell, *Applying Gödel's Dialectica Interpretation to Obtain a Constructive Proof of Higman's Lemma*, arXiv:1210.3117 | Section 1 | Higman's lemma and its source. |
| `freiburg2019` | Benjamin Bakker, Yohan Brunebarbe, Bruno Klingler and Amador Martin-Pizarro, *o-Minimal structures in Algebraic Geometry*, notes by Olivier de Gaay Fortman, https://www.math.ens.psl.eu/~odegaay/Freiburg.pdf | Theorem 1.16 | The Tarski-Seidenberg theorem. |
| `dobbinslee2023` | Michael Gene Dobbins and Seunghun Lee, *Inscribable order types*, arXiv:2206.01253v2 | Theorem 1.2 and its proof, Questions 1.5, 1.6 and 4.3 | The theorem on at most two interior points, and the three questions. |

Four works were not read. Their results are named as quoted in the works above:

- Lou van den Dries, *Tame topology and o-minimal structures*, London Mathematical Society Lecture Note Series
  248, Cambridge University Press, 1998. As quoted in Coste, Theorem 2.10. Coste writes that Chapter 2 follows
  this book closely.
- Anand Pillay and Charles Steinhorn, *Definable sets in ordered structures. I*, Transactions of the American
  Mathematical Society 295 (1986), 565-592. As quoted in Coste, Theorem 2.1.
- Julia F. Knight, Anand Pillay and Charles Steinhorn, *Definable sets in ordered structures. II*, Transactions of
  the American Mathematical Society 295 (1986), 593-605. As quoted in Coste, Theorem 2.1 and Theorem 2.10. Coste's
  bibliography gives the title as "Definable sets in o-minimal structures II".
- Graham Higman, *Ordering by divisibility in abstract algebras*, Proceedings of the London Mathematical Society 2
  (1952), 326-336. As quoted in Powell, Theorem 1.

```json
{"standard": "cited-places v1", "places": [
  {"key": "coste2026", "place": "Theorem 2.1",
   "opened": "https://arxiv.org/abs/2611.32426",
   "edition": "arXiv:2611.32426v1, 24 November 2026, PDF, p. 15",
   "words": "The main results come from [PS, KPS], and we follow [vD] rather closely. 2.1 Monotonicity Theorem. Theorem 2.1 (Monotonicity Theorem) Let f : (a, b) → R be a definable function. There exists a finite subdivision a = a0 < a1 < . . . < ak = b such that, on each interval (ai , ai+1 ), f is continuous and either constant or strictly monotone."},
  {"key": "coste2026", "place": "Theorem 2.10",
   "opened": "https://arxiv.org/abs/2611.32426",
   "edition": "arXiv:2611.32426v1, 24 November 2026, PDF, p. 19",
   "words": "Theorem 2.10 (Cell Decomposition CDCDn ) Let A1 , . . . , Ak be definable subsets of Rn . There is a cdcd of Rn such that each Ai is a union of cells."},
  {"key": "powell2012", "place": "Theorem 1",
   "opened": "https://arxiv.org/abs/1210.3117",
   "edition": "arXiv:1210.3117, EPTCS 97, 2012, PDF, p. 49",
   "words": "Theorem 1 (Higman, [9]). If (X , ≤X ) is a WQO, then so is the set (X ∗ , ≤X ∗ ) of words in X under the embeddability relation"},
  {"key": "freiburg2019", "place": "Theorem 1.16",
   "opened": "https://www.math.ens.psl.eu/~odegaay/Freiburg.pdf",
   "edition": "PDF of the notes, 16 September 2019, p. 5",
   "words": "Theorem 1.16 (Tarski-Seidenberg). If F = ∅, the structure of RF is o-minimal. Indeed, definable sets in n variables are exactly the semialgebraic sets."},
  {"key": "dobbinslee2023", "place": "Theorem 1.2",
   "opened": "https://arxiv.org/abs/2206.01253v2",
   "edition": "arXiv:2206.01253v2, 27 October 2023, PDF, p. 3",
   "words": "Theorem 1.2. Every simple order type with at most 2 interior points is inscribable."}]}
```
