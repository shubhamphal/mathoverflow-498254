# Poles of Exponential Series with Frequencies $n^{1/d}$ (MathOverflow 498254)

Unconditional, formally verified Lean 4 disproof of Ralph Furman's conjecture in
[MathOverflow question 498254](https://mathoverflow.net/questions/498254) (*"Singularities of
exponential series $\sum a_n \exp(i \sqrt{n} z)$"*, July 2025), together with a sharp
convergence-half-plane strengthening and the contrasting positive theorem for $d = 1$, accompanied
by a standalone AMS LaTeX paper.

## Main Results

Consider an exponential series $f(z) = \sum_{n=1}^{\infty} a_n \exp(i n^{1/d} z)$ ($d \ge 1$,
$\mathrm{Im} z > 0$) admitting a meromorphic continuation to $\mathbb{C}$ whose poles lie on
finitely many closed half-rays $\mathbb{R}_{\ge 0} \cdot \omega$ ($\omega \neq 0$). Furman
conjectured that every pole $z$ satisfies $\mathrm{Im}(z^d) = 0$ (in particular when all poles
are simple). Via an elementary, contour-free decomposition
$\sum_{n=1}^{\infty} n^{-1/2} e^{-s\sqrt{n}} = 2/s + E(s)$ ($\mathrm{Re} s > 0$) with
$E : \mathbb{C} \to \mathbb{C}$ entire, we prove:

1. **`Mathoverflow498254.mathoverflow_498254`**: Disproof of the conjecture at $d = 2$ with
   $a_n = n^{-1/2} e^{-(1+i)\sqrt{n}}$, whose unique pole is a simple pole at $z_0 = 1 - i$ (on the
   single ray $\mathbb{R}_{\ge 0}(1 - i)$) with $\mathrm{Im}(z_0^2) = -2 \neq 0$.
2. **`Mathoverflow498254.mathoverflow_498254_sharp`**: Strengthened $d = 2$ single-ray
   counterexample $a_n = n^{-1/2}(1 + e^{-(1+i)\sqrt{n}})$ satisfying $|a_n| \le 2/\sqrt{n}$, exact
   open half-plane of convergence $\{\mathrm{Im} z > 0\}$ (diverging at every
   $\mathrm{Im} z < 0$), and simple poles precisely at $\{0, 1 - i\} \subset \mathbb{R}_{\ge 0}(1 - i)$.
3. **`Mathoverflow498254.mathoverflow_498254_d_eq_one`**: Positive theorem for $d = 1$, proving
   $\mathrm{Im}(z) = 0$ for every pole $z$ (of arbitrary order) when all poles lie on finitely
   many rays.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom
axioms, `0` `decide`/`native_decide`, `0` `maxHeartbeats` overrides).

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (70 lines, Mathlib imports only).
- `Solution.lean` — re-exports `Mathoverflow498254` for mechanical verification by `lake comparator`.
- `Mathoverflow498254.lean` — complete self-contained Lean 4 proof (1,648 lines).
- `paper/mathoverflow_498254.tex`, `paper/mathoverflow_498254.pdf` — standalone AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification.
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
