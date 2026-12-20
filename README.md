# The Henniart–Oi conjecture on Swan exponents

Wenxuan Chen · [ORCID 0009-0007-1108-7147](https://orcid.org/0009-0007-1108-7147) · [Verification runs](https://github.com/mengxing2514/henniart-oi-swan-lean/actions/workflows/verify.yml) · [Citation](CITATION.cff) · [MITNC-1.0](LICENSE)

Let $E/F$ be a finite Galois extension of nonarchimedean local fields of residue characteristic two. For every finite-dimensional complex representation $V$ of $G=\operatorname{Gal}(E/F)$, the Lean theorem [`Swan.LocalField.henniart_oi`](Swan/LocalField.lean#L127) proves

$$
\operatorname{Sw}(\operatorname{Sym}^2 V)
 - \operatorname{Sw}(\bigwedge^2 V)
 \leq \operatorname{Sw}(V).
$$

This is Conjecture 1.8, restated as Conjecture 3.1, in Guy Henniart and Masao Oi, [*On Swan exponents of symmetric and exterior square Galois representations*](https://doi.org/10.21857/yvjrdcde6y) (2024). It includes the special case of [Conjecture 3.2](https://hrcak.srce.hr/file/453160#page=11). The representation may be reducible or have a kernel. Both equal and mixed characteristic are covered. The Lean statement also applies to the automorphism group of any finite extension of local fields.

## Bounds on the gap

Write $G_i$ for the lower ramification groups and put

$$
D_F(V)=\operatorname{Sw}(V)-\operatorname{Sw}(\operatorname{Sym}^2 V)
       +\operatorname{Sw}(\bigwedge^2 V).
$$

* **Mixed characteristic.** With $v_F$ normalized by $v_F(\pi_F)=1$, [`Swan.LocalField.mixed_bound`](Swan/LocalMixed.lean#L106) gives $0\leq D_F(V)\leq 2v_F(2)\operatorname{codim}_V V^{G_1}$.
* **Strictness.** Under the standing hypothesis $G=G_1$ of [Section 3 of Henniart and Oi](https://hrcak.srce.hr/file/453160#page=11), every nontrivial irreducible orthogonal representation has $D_F(V)\geq 1$. See [Conjecture 3.14](https://hrcak.srce.hr/file/453160#page=20), [`Swan.DVR.henniart_oi_3_14`](Swan/Orthogonal.lean#L109) and the [local field statement with an invariant symmetric form](Swan/Corollaries.lean#L22). The [same lower bound](Swan/Orthogonal.lean#L81) holds for every nontrivial irreducible representation that is not symplectic under this hypothesis.

These proofs cover the inequalities of Theorem A in the accompanying manuscript and the strictness result above. The truncation argument, the sharper orthogonal gap of three in dimension greater than one, and the classifications in Theorems B and C have paper proofs.

## Reading the proof

[`Swan.swanExponent_formula`](Swan/Main.lean#L43) expresses the Swan exponent as the sum of the codimensions of $V^{G_i}$ for $i\geq 1$, weighted by $|G_i|/|G_0|$. The [lower groups](Swan/IntrinsicInvariance.lean#L22) act trivially on the ring of integers modulo the corresponding powers of the maximal ideal. The [two squares](Swan/Adams.lean#L71) are the eigenspaces of interchange on the tensor square with eigenvalues $1$ and $-1$.

For an irreducible constituent on wild inertia of dimension greater than one, [`exists_cut`](Swan/Branch.lean#L41) constructs a quadratic character at the last layer where the restriction is irreducible. Restriction to its kernel gives a representation of half the dimension. The estimate [`change_at_cut`](Swan/Corollaries.lean#L41) bounds the absolute change in the gap by the new gap under the hypotheses `LocalLaws` and `AtCut`. The [induction](Swan/Descent.lean#L47) ends with characters. The [character estimate](Swan/CharacterLaw.lean#L62) is proved using [norms in quadratic towers](Swan/CyclicTower.lean#L57), so the main theorem requires no assumption of local reciprocity.

Use `import Swan` for the main results and `import Swan.Corollaries` for the two additional statements.

## Reproduce the verification

Install [Elan](https://leanprover-community.github.io/install/) and Git. The [toolchain](lean-toolchain) pins Lean 4.36.0. The [Lake configuration](lakefile.toml) pins [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and the [manifest](lake-manifest.json) records the exact revisions of all dependencies. From the repository root, run

```sh
lake exe cache get
lake --wfail build Swan Swan.Corollaries
lake env lean -j1 -DwarningAsError=true Audit.lean
lake env lean -j1 -DwarningAsError=true AuditCorollaries.lean
```

The [verification workflow](.github/workflows/verify.yml) downloads the cache for the imported Mathlib modules and their dependencies. It builds the proofs and compares both reports with the reference files.

| Audit | Statements printed | Axiom checks | Reference output |
| --- | ---: | ---: | --- |
| [Audit.lean](Audit.lean) | 5 | 10 | [Lean-audit.txt](Lean-audit.txt) |
| [AuditCorollaries.lean](AuditCorollaries.lean) | 2 | 2 | [Corollaries-audit.txt](Corollaries-audit.txt) |

All twelve declarations report only `propext`, `Classical.choice` and `Quot.sound`. Read the statements for explicit hypotheses, which do not appear in the axiom lists.

To replay the main module and its imports from an empty environment with Lean's kernel, then replay the additional module over its imports, run

```sh
lake env leanchecker --fresh --verbose Swan
lake env leanchecker --verbose Swan.Corollaries
```

## Attribution and license

Please cite Wenxuan Chen, *The Henniart–Oi conjecture on Swan exponents: Lean formalization*, and identify the revision you used. See [CITATION.cff](CITATION.cff).

The original Lean proofs, project files and documentation are available under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). Section 2 excludes Anthropic and the other parties it defines. Lean, Mathlib and other third-party dependencies retain their respective licenses.

OpenAI Codex assisted with the mathematical arguments, the Lean proofs, verification and documentation.
