# Two ZFC counterexamples to the Fubini equation for continuous valuations on dcpos

**Yuxu Chen** · Lean 4.35.0 · Mathlib v4.35.0 · [Apache-2.0](LICENSE)

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Comparison targets](comparator.json) · [Sources and AI disclosure](formalization.yaml)

## The Jones–Plotkin question

In [1989, Jones and Plotkin](https://www.cs.tufts.edu/~nr/cs257/archive/claire-jones/powerdomain.pdf#page=5)
conjectured that integration against continuous valuations on general dcpos
could depend on the order of integration. [Jones’s Theorem 3.17](https://www.cs.tufts.edu/~nr/cs257/archive/claire-jones/thesis.pdf#page=59)
establishes a Fubini theorem for the product topology. For dcpos the Scott
topology of the ordered product can be strictly finer. In 2021,
[Jia, Mislove and Zamdzhiev](https://doi.org/10.4230/LIPIcs.CALCO.2021.18)
showed that central valuations form a commutative submonad.

Both counterexamples use the same simple integrand. Let P be a dcpo and Q
the complete lattice of Scott-open subsets of P, ordered by inclusion.
Set w(p,H) equal to 1 if p belongs to H and 0 otherwise. This map is
Scott-continuous for the coordinatewise order on P × Q. For suitable
continuous probability valuations ν on P and η on Q, the iterated
Choquet integrals have different values.

| Construction | First integrate over P, then Q | First integrate over Q, then P | Lean theorem |
| --- | --- | --- | --- |
| [Circle and filters, Theorem 7.3](https://github.com/ChanYuxu/Recent-Progress-on--Domain-Theory/blob/a9000755092a1fbd2212ad1cf55f3905c0648b7e/papers/zfc-fubini-counterexamples/filter-density-paper.pdf#page=24) | 1 | 0 < q ≤ 1/64 | [`filter_density`](Solution.lean#L66) |
| [Cantor space and null ideals, Theorem 6.3](https://github.com/ChanYuxu/Recent-Progress-on--Domain-Theory/blob/a9000755092a1fbd2212ad1cf55f3905c0648b7e/papers/zfc-fubini-counterexamples/cantor-ideal-paper.pdf#page=16) | 1 | 1/4 ≤ q ≤ 1/2 | [`cantor_ideal`](Solution.lean#L84) |

The namespace is `FubiniCounterexamples`. Neither proof assumes the continuum
hypothesis. The result concerns the Scott topology of the ordered product.
Classical Fubini–Tonelli on measurable product spaces is unaffected.

## How the constructions work

In the first order of integration the inner value is ν(H). For every
threshold a with 0 ≤ a < 1 the set of opens with ν(H) > a has η-mass one.
In the reverse order the inner value is the η-mass of the opens containing
p. On the maximal points used to compute ν this value is the probability q that the random open set contains a given point.
Integrating the two strict-level profiles gives 1 and q.

* **Filter-density.** [The model](ZFCFubini/SourceModel.lean) uses filters
  on the circle with its density topology. Independent ordinary open balls
  have radii 2⁻⁽ⁿ⁺⁸⁾, indexed from zero. The [circle probability calculation](ZFCFubini/CircleProbability.lean)
  gives $q=1-\prod_{n\ge 0}(1-2\cdot 2^{-(n+8)})$. The
  [section identities](ZFCFubini/SourceSections.lean) lead to the
  [two outer integrals](ZFCFubini/MainTheorem.lean).
* **Cantor-ideal.** [The model](CantorFubini/SourceModel.lean) uses triples
  consisting of a countable compact kernel, a marked point and an ideal of
  null sets. Under fair-coin probability, [random cylinders](CantorFubini/RandomCylinders.lean)
  of length n + 2 give $q=1-\prod_{n\ge 0}(1-2^{-(n+2)})$.
  [The fair-coin measure](CantorFubini/CantorProbability.lean) is uniform on
  both Boolean values. The port proves total mass one and mass 1/2 for
  each outcome with the Lean 4.35.0 Mathlib API.
  [The second valuation](CantorFubini/SecondValuation.lean) and the
  [integral calculation](CantorFubini/Main.lean) use this law. The theorem
  uses `q_bounds` to retain the lower bound 1/4 of the revised paper.

In both cases, a family of random opens indexed by null sets defines η
through stabilization of inverse images. The proof of continuity handles
arbitrary directed unions. Sequential continuity alone would be insufficient.

## What the two declarations assert

[Challenge.lean](Challenge.lean) uses only Mathlib. The predicate
`IncidenceExample q` fixes Q, the two full Scott topologies, the membership
function, the two inner integrals and their lower semicontinuity, and both
outer values. It quantifies over P in Lean `Type`. Directed sets are
nonempty. A bottom element is optional. A probability valuation is a strict,
modular, Scott-continuous mass function on opens with total mass one.
It takes extended nonnegative real values bounded by one.

The integral uses Lebesgue integration of the masses of strict superlevel
sets over [0,1]. The interior in the definition makes it meaningful for
arbitrary functions. The sections here are indicators of Scott opens and
the outer profiles have open strict superlevel sets, so the interior has
no effect. Both projects prove `paperIntegral_eq_strictLevels`.

[Solution.lean](Solution.lean) proves the two existential statements with
the specified witnesses. The particular descriptions of P occur in the
proofs. Each proof uses its own construction and its own probability law.
The comparison covers the main counterexamples. It excludes the separate
categorical corollaries and an item-by-item verification of the full papers.

## Build and check

Install Git and Lean via elan, then run from the repository root.

```sh
lake exe cache get $(awk '/^public import Mathlib[.]/ {print $3}' Challenge.lean ZFCFubini/*.lean CantorFubini/*.lean | sort -u)
lake build
lake env leanchecker --fresh Solution
```

The two intentional `sorry` declarations in the challenge mark the comparison
targets. Their proofs live in the solution. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`. The manually triggered
[Palomar preflight](.github/workflows/palomar.yml) runs the full mechanical
verification on the selected commit. It does not register the project.

## Sources and authorship

Both PDFs have the same title and no displayed byline. Their filenames,
hashes and theorem numbers distinguish them in [formalization.yaml](formalization.yaml).
The original Lean projects in [Recent Progress in Domain Theory](https://github.com/ChanYuxu/Recent-Progress-on--Domain-Theory/tree/a9000755092a1fbd2212ad1cf55f3905c0648b7e/papers/zfc-fubini-counterexamples/lean)
were developed against earlier texts. This repository ports the modules
needed for the two named results from Lean 4.30.0-rc2 and supplies a common
comparison interface. The earlier full-text audits apply only to their
original versions.

Yuxu Chen is the formalization author and maintainer. Both PDFs credit
ChatGPT with the initial constructions and proofs. The author reports
using ChatGPT5.6 for the original Lean proofs. OpenAI Codex assisted with
the port, the common statements and proofs, checks, and documentation.
Independent human mathematical review is pending.
