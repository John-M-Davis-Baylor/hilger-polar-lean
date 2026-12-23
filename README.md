# A Polar Representation of the Hilger Complex Plane — Lean 4 formalization

Lean 4 / Mathlib formalization of

> B. J. Jackson, J. M. Davis, D. Poulsen, *A Polar Representation of the Hilger Complex Plane*,
> International Journal of Difference Equations **15** (2020), no. 2, 419–427.

It builds on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) and
reuses the Hilger real/imaginary parts from
[`ergodic-plane-lean`](https://github.com/drspoulsen/ergodic-plane-lean) (AFTS-2026-001).

| File | Paper | Contents |
| --- | --- | --- |
| `HilgerPolar/Polar.lean` | §2, (2.1) | polar form `z_p`, level sets of `Re_h`, Jacobian |
| `HilgerPolar/Shift.lean` | (2.2) | `e_z(σ(t), t₀) = (1 + μR) e^{iωμ} e_z(t, t₀)` |
| `HilgerPolar/Inversion.lean` | (1.1), (2.3)–(2.7) | Laplace transform on `hℤ` as a delta integral; inversion, contour and real forms |
| `HilgerPolar/DiscreteInversion.lean` | (2.3)–(2.7) | the same for every discrete time scale with graininess at least `m > 0` |
| `HilgerPolar/ExamplePab.lean` | Example 2.1 | ROC boundary on `P_{a,b}`; the ROC is connected |

**Status:** all 32 audited theorems are proved: 0 `sorry`s, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).

## Build

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

- Blueprint: https://john-m-davis-baylor.github.io/hilger-polar-lean/blueprint/
- API docs: https://john-m-davis-baylor.github.io/hilger-polar-lean/docs/

Lean code: Apache-2.0. Blueprint prose: CC-BY-4.0.
