# Open mathematics results

A curated collection of AI-assisted mathematical manuscripts and Lean 4 proof sources. This is a public research release, not journal peer review. A literature search did not locate an earlier proof or counterexample of the same scope for the contributions listed below; this is not a claim of absolute priority. Known portions of results are credited separately.

| Topic | Manuscript(s) | Scope and earlier work |
|---|---|---|
| Exceptional 4-uniform Turan numbers | [Paper](sidorenko-four/paper/exceptional.pdf) | Proves $T(7m+3,4m+3,4)=7m+3$ for every $m\ge1$. [Sidorenko](https://arxiv.org/abs/2009.12955) gave the upper bound and the cases $m=1,2$; the contribution is the remaining lower bound. This is not the graph homomorphism-density conjecture. |
| Integer-slope decreasing words | [Paper](integer-slope-gray/paper/integer-slopes.pdf) | Proves existence of a noncyclic 1-Gray list for every positive integer slope and every width. [Baril, Kirgizov and Vajnovszki](https://doi.org/10.1016/j.tcs.2022.06.003) settled slope 1; [He](https://doi.org/10.5281/zenodo.24700702) studied the prescribed slope-1 Gray order. The new scope here is slopes 2 and above. |
| Ulam sets in finite quotients | [Paper](ulam-quotient/paper/counterexample.pdf) | Refutes the proposed characterization for every cylinder order $n=2^e+2$ with $e\ge3$. The explicit false positive $116v_1+v_2$ is for $n=10$ ($e=3$). This concerns the specific extrapolation after Theorem 10 of [Bade, Cui, Labelle and Li](https://math.colgate.edu/~integers/u102/u102.pdf#page=28), not to the results proved there. The full text of the related Hopper Clark thesis was not accessible during the search. |
| Fibonacci-run graphs | [Hamilton cycles](fibonacci-run/paper/hamilton.pdf), [dilation](fibonacci-run/paper/dilation.pdf), [irregularity](fibonacci-run/paper/irregularity.pdf) | Proves Hamilton cycles exist exactly for $n\ge4$, $n\equiv1\pmod{3}$, with necessity already given in [Part I](https://arxiv.org/abs/2010.05518). Also gives the exact dilation of the *specified* encoding and an edge polynomial by the difference of the endpoint degrees ([Part II](https://arxiv.org/abs/2010.05521), Questions 9.1 and 10.3), not an optimal-embedding result or a degree enumerator. [He's edge count](https://doi.org/10.5281/zenodo.24700704) concerns the unweighted count. |
| CUT partition games | [Paper](cut-games/paper/period-one.pdf) | Identifies a counterexample to the unrestricted test in Open Problem 3 and classifies the period-one case. The numerical values in the counterexample already occur in the original authors' Table 1; the contribution is the inference from those values and the classification, not new numerical data. No general classification for larger periods is claimed. |
| Kimberling--Moses complementary sequences | [Complementary pairs](complementary-pairs/paper/complementary.pdf), [constant offsets](complementary-pairs/paper/constant-offsets.pdf), [other offsets](complementary-pairs/paper/offsets.pdf), [gaps and density](complementary-pairs/gaps-and-density.md) | Explicit formulas, counterexamples and classifications for stated families; see each manuscript for precise assumptions. The [original paper](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf) includes Bogdanov's special case and records numerical evidence by Dobson and Wolfgang. Previously known inputs and elementary consequences are not priority claims. |
| Three-parameter automaton endpoint merger | [Paper](automaton-endpoint-merge/paper/gap.pdf) | Exact shortest length for the endpoint merger in Zhang's Question K.4. [Zhang](https://doi.org/10.5281/zenodo.22700387) already gave the lower bound and the balanced diagonal reset threshold. The endpoint merger is not the full synchronization or reset-threshold problem. |
| Subtraction games with a shared pass | [Paper](pass-subtraction/paper/expansions.pdf) | Classifies every pass-preserving addition when adjacent moves differ by at most the minimum move \(a\). Outside the original interval, the allowed residue range is \([3a,b]\) modulo \(a+b\). [Low](https://arxiv.org/abs/2611.30147v2) already classified two-move sets and the short-interval case and gave the general translation criterion. This addresses a subfamily of Low's problem, not the unrestricted characterization or the separate reverse-mex conjectures. |

## Lean sources

Each topic directory contains its own pinned Lean toolchain, Lake configuration, and local proof sources. With [elan](https://github.com/leanprover/elan) installed, enter the topic directory and use:

~~~sh
# For projects that require Mathlib:
lake exe cache get
lake build
# For projects without a Mathlib dependency, just run:
lake build
~~~

The theorem sources are from checked development revisions. This curated export was checked for local import closure and manuscript integrity, but is not itself a claim of a new Lean rebuild or independent peer review. Third-party source notices remain with the corresponding files. Please cite the public commit and manuscript if discussing a particular result, and cite the original problem sources listed above.

