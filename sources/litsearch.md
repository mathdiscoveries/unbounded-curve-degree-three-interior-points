# Prior work

What earlier work gives, and where the search looked. The searches ran on December 29, 2026 in arXiv, Google
Scholar, CORE, zbMATH, DataCite, OpenAlex, Semantic Scholar, OEIS and Stack Exchange.

## The two questions

Michael Gene Dobbins and Seunghun Lee, *Inscribable order types* (arXiv:2206.01253v2), ask both questions.

- Question 1.6: "Is d_k finite for every nonnegative integer k?" It then asks how `d_k` grows.
- Question 4.3: "Are there finitely many minimally uninscribable order types with exactly 3 interior points?"
- Question 1.5 asks whether for each `k` one algebraic curve or zero locus serves every simple order type with
  at most `k` interior points.

## What Dobbins and Lee prove

- Theorem 1.2: "Every simple order type with at most 2 interior points is inscribable." This gives
  `d_0 = d_1 = d_2 = 2`.
- Theorem 2.1: the order type `P_3`, which has three interior points, is uninscribable. With Lemma 3.1, by which
  an uninscribable order type has no realization with its extreme points on a conic, this gives `d_k >= 3` for
  `k >= 3`.
- Theorem 1.4: there are infinitely many minimally uninscribable order types. The examples `P_n` in its proof have
  a growing number of interior points.
- Theorem 2.6: no star configuration can be realized with the extreme points on a conic. These have many interior
  points.

They do not decide whether `d_3` is finite or whether there are infinitely many minimal examples with exactly
three interior points.

## Neighbouring work

- Alexander Pilz, Emo Welzl and Manuel Wettstein, *From Crossing-Free Graphs on Wheel Sets to Embracing Simplices
  and Polytopes with Few Vertices* (arXiv:1812.01595v2). The proof of Theorem 1 places the extreme points on a
  circle around the only interior point. This is the case of one interior point of Theorem 1.2 above.
- Tyler B. Hughes, *Negative Resolution of Dobbins-Lee Question 4.5* (doi:10.5281/zenodo.24692257). It gives a simple
  abstract order type with exactly three interior points that has no realization. The present question is about
  realizable order types.
- Jürgen Bokowski and Bernd Sturmfels, *An infinite family of minor-minimal nonrealizable 3-chirotopes*
  (doi:10.1007/BF01160956), compared through its review zbMATH 0645.05027. The obstructions there are to
  realizability itself.
- Stefan Felsner and Manfred Scheucher, *Arrangements of Pseudocircles: On Circularizability* (arXiv:1712.02149);
  Joseph Doolittle, Jean-Philippe Labbé, Carsten E. M. C. Lange, Rainer Sinn, Jonathan Spreer and Günter M. Ziegler,
  *Combinatorial Inscribability Obstructions for Higher-Dimensional Polytopes* (arXiv:1910.05241); Hao Chen and Arnau
  Padrol, *Scribability Problems for Polytopes* (arXiv:1508.03537). They treat arrangements of curves and polytopes,
  not order types with interior points.

## Tools

- Michel Coste, *An Introduction to O-minimal Geometry* (arXiv:2611.32426): Section 1.2 and Theorem 2.10 have
  projection and cylindrical cell decomposition. Lou van den Dries, *Tame Topology and o-minimal Structures*
  (Cambridge University Press, 1998), Chapter 3, is the standard source. The book was not opened.
- Higman's lemma on words, for finite alphabets, is proved in `proof.md`. Thomas Powell, *Applying Gödel's
  Dialectica Interpretation to Obtain a Constructive Proof of Higman's Lemma* (arXiv:1210.3117), states it as
  Theorem 1. Higman's original paper (doi:10.1112/plms/s3-2.1.326) was not opened.
- The Tarski-Seidenberg theorem: Jacek Bochnak, Michel Coste and Marie-Françoise Roy, *Real Algebraic Geometry*
  (Springer, 1998), Chapter 2. The book was not opened.

## What the searches did not find

No result in the searches logged gives a bound on the number of extreme points on curves of degree three or more,
an infinite family of minimal obstructions with exactly three interior points, or a statement about definable
families.

## Limits of the search

Printed books, theses without an index, seminar notes and talks were not searched. One Semantic Scholar query and
one zbMATH query returned nothing usable.
