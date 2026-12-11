# Quarter-power coagulation

[Read the five-page proof note](conditional-uniqueness.pdf) · [TeX source](conditional-uniqueness.tex) · [Problem brief](https://lefttosolve.com/biology/p/smoluchowski-self-similar-uniqueness/agent.txt)

The kernel is $K(x,y)=(xy)^{1/4}$. The [formal statement candidate](https://github.com/evnsnclr/left-to-solve-biology/blob/58f416300711febc5acb239be9ec91b688db5588/Statements/smoluchowski-self-similar-uniqueness.lean) uses the normalization of [McLeod, Niethammer and Velázquez, equation (2.3)](https://arxiv.org/pdf/1103.2894#page=3). It asks for equality almost everywhere on positive sizes given equal positive mass. The theorem body contains the one placeholder required for a proposed statement.

## What the files establish

| File | Scope |
| --- | --- |
| [QuarterMoment.lean](QuarterMoment.lean) | Lean proves that any positive-mass flux profile has infinite quarter moment. The separate loss integral fails at every positive size, including the symmetric kernel of [PR 42](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/42) at equal exponents 1/4, even with a nonzero density rescaling. |
| [Bounds.lean](Bounds.lean) | Lean proofs of the scalar transform inequality, differential comparison, rational multiplier bound, Gamma lower bound and final scalar energy implication. |
| [Refute90.lean](Refute90.lean) | Lean refutes the exact proposition at [PR 90's reviewed head](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/90/commits/3db9655dfc6698e8e92a878169a7d8cd90ba4a9f). Altering a function only on negative inputs preserves all physical quantities. This is a domain error in that version. |
| [Proof note](conditional-uniqueness.pdf) | A conditional mathematical argument. If the difference in the two counts above a cutoff $r$ is $O(r^{-1/64})$ at zero, the profiles agree. The full transform and Fourier argument needs independent review and Lean formalization. |

**Open step.** With $B_f(q)=\int_0^\infty [1-(1+qx)e^{-qx}]f(x)\,dx$, the comparison needs $B_f(q)-B_g(q)=O(q^{1/64})$ at infinity. Direct estimates give $O(q^{1/2})$. Equal mass yields a signed integral cancellation. How to upgrade it to the required growth estimate is unresolved.

## Reproducing the checks

Use Lean 4.33.1 and the biology repository with its pinned dependencies available. Mathlib is at `0df444a360eaa60ab8c11dca51a86af692955474`. From the root of that repository, with `NOTE` pointing to this folder, run

```sh
lake env python3 "$NOTE/verify.py"
```

For the off-domain test, the two pending statements have the same module name. The verifier compiles them in separate temporary directories. To include the test, supply the exact [PR 90 file](https://github.com/gabriellignelli/left-to-solve-biology/blob/3db9655dfc6698e8e92a878169a7d8cd90ba4a9f/Statements/smoluchowski-self-similar-uniqueness.lean) as a local file.

```sh
lake env python3 "$NOTE/verify.py" --pr90 "$PR90_FILE"
```

The script checks statement hashes, compiler and Mathlib versions, compilation status, and the axiom lists printed by the sources. [The captured run](verification.txt) includes all three files. Each statement emits its expected placeholder warning. The auxiliary results use only `propext`, `Classical.choice` and `Quot.sound`. The script does not check unconditional uniqueness.

The biology desk recorded the quarter-power proposal as candidate 1761. These materials are for review. Only the statement file belongs in a statement submission.
