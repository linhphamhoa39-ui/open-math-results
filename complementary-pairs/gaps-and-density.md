# Gaps and density for the equation with subscripts $n$ and $2n$

Let increasing sequences $a,b$, indexed from zero, partition the positive
integers, with $b_0=1$ and $a_n=b_n+b_{2n}$. Kimberling and Moses ask for
the possible gaps between successive occurrences of $b_{3n+1}=4n+2$ and
the natural density of those occurrences. The answers to their Conjectures
18 and 19 are, respectively, $\{1,2,3,4,5\}$ and $2/5$.
[Original conjectures, JIS 24 (2021), article 21.3.3, p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=15)

## A binary recurrence

Theorem 17 of the same paper gives $a_n=4n+2+u_n$ with $u_n\in\{0,1\}$.
Removing this one element from each block $4n+1,\ldots,4n+4$ gives
$$
 b_{3n}=4n+1,\qquad b_{3n+1}=4n+3-u_n,\qquad b_{3n+2}=4n+4.
$$
Using these expressions in $a_s=b_s+b_{2s}$ at $s=3n,3n+1,3n+2$ gives
$$
 u_{3n}=0,\qquad u_{3n+1}=1-u_n,\qquad u_{3n+2}=1-u_{2n+1}.
$$
Indeed the two summands in the last case are $4n+4$ and
$8n+7-u_{2n+1}$. Thus the index set in both conjectures is
$S=\{n:u_n=1\}$. Its zero-indexed beginning is $1,5,7,10,13,14,17,\ldots$.
Listing the same positions from one gives the paper's list beginning
$2,6,8,11,14,15,18,\ldots$. Translation by one preserves gaps and density.

## Conjecture 18

The recurrence gives $u_{9m+1}=1-u_{3m}=1$ and
$u_{9m+5}=1-u_{6m+3}=1$. Successive integers congruent to $1$ or $5$
modulo $9$ differ alternately by $4$ and $5$, so every gap of $S$ is at
most five. For existence of the five gap lengths the recurrence gives the
following consecutive pairs in $S$.

| Gap | Zero-indexed consecutive positions |
|---|---|
| 1 | $13,14$ |
| 2 | $5,7$ |
| 3 | $7,10$ |
| 4 | $1,5$ |
| 5 | $68,73$ |

To check the longest pair directly, the values at indices $68,\ldots,73$
are $1,0,0,0,0,1$. This proves the exact set of gap lengths.

## Conjecture 19

Start at $n$. If the current index $j$ is zero modulo $3$, stop. If it is
$1$ modulo $3$, continue with $(j-1)/3$, and if it is $2$ modulo $3$,
continue with $(2j-1)/3$. Each continuation toggles the output. These
updates strictly decrease the index, so $u_n=1$ exactly when the number
of continuations before stopping is odd.

For fixed depth $d$ and any prescribed word of $d$ residues in $\{1,2\}$,
the original indices realizing those consecutive continuations form
one class $r\bmod 3^d$. On that class the remaining index at
$n=3^d t+r$, $0\le r<3^d$, has the form $2^e t+c$, with $e$ the number
of residues equal to $2$. To prove both statements, start with depth zero
and current index $t$. When refining a class, $t$ runs over its three
residues modulo $3$ and $2^e$ is invertible modulo $3$, so exactly one
choice produces each required next residue. Writing $t=3v+w$ then gives
the stated new coefficient $2^e$ or $2^{e+1}$. The same argument shows that
exactly one of the three refinements stops at that step.

Consequently, exactly $2^j$ classes modulo $3^{j+1}$ stop after $j$
continuations. They have density $2^j/3^{j+1}$. The union that survives
$d$ continuations has density $(2/3)^d$. At finite depth the set with
$u_n=1$ is trapped between the odd-stopping classes already found and
their union with the surviving classes. The difference in their densities
tends to zero. Thus the ordinary natural density exists and equals
$$
 \sum_{\substack{j\ge0\\j\ {\rm odd}}}\frac{2^j}{3^{j+1}}
 = \frac{2/9}{1-4/9} = \frac25.
$$

## Earlier work and verification scope

Theorem 17, the bounds of Ilya Bogdanov in 2019, and the two fixed residue
classes above have antecedents in a MathOverflow discussion. In particular,
John Blythe Dobson observed several congruence families and Wolfgang
estimated a 60/40 split numerically. The public answers in that thread give
the bounds, partial residue identities or numerical evidence. The density
proof here uses all residue depths to bound the undecided portion, and the gap
proof also supplies witnesses realizing all five gaps. Searches on 2026-12-01
using the conjecture numbers, title, OEIS identifiers and initial values did
not locate an earlier resolution. The existence of unindexed work remains
possible.
[Kimberling's original question and answers](https://mathoverflow.net/questions/336348/simple-looking-sequences-a-and-b-defined-by-a-complementary-equation) ·
[OEIS A304799](https://oeis.org/A304799) · [OEIS A304800](https://oeis.org/A304800)
