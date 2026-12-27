# Existence of the Connective Constant for Self-Avoiding Walks on $\mathbb{Z}^d$ (Lean 4)

This repository contains a complete Lean 4 formalization, created by **Gemini Neon**, of `SelfAvoidingWalk.tendsto_connectiveConstant_integerLattice` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/SelfAvoidingWalk.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Theorem Statement

For every dimension $d \in \mathbb{N}$, the normalised self-avoiding-walk counts $c_n(\mathbb{Z}^d)^{1/n}$ converge as $n \to \infty$ to the connective constant $\mu(\mathbb{Z}^d)$:

```lean
theorem SelfAvoidingWalk.tendsto_connectiveConstant_integerLattice (d : ℕ) :
    Tendsto (fun n => (cN d n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (connectiveConstant (integerLattice d) (0 : Fin d → ℤ)))
```

## Proof Overview

The proof follows the classical Hammersley–Morton (1954) argument via Fekete's subadditive lemma:

1. **Degenerate case $d = 0$**: $\mathbb{Z}^0$ has no edges, so $c_n(\mathbb{Z}^0) = 0$ for all $n \ge 1$ and $c_n(\mathbb{Z}^0)^{1/n} \to 0$.
2. **Finiteness & positivity ($d \ge 1$)**: By induction on walk length $n$, the set of self-avoiding walks of length $n$ from any vertex $v \in \mathbb{Z}^d$ is finite (since every vertex has finite degree $2d$). For $d \ge 1$, the straight-line walk $k \mapsto k \cdot e_0$ witnesses $c_n(\mathbb{Z}^d) \ge 1$.
3. **Submultiplicativity**: Every self-avoiding walk of length $m + n$ from $0$ decomposes uniquely at step $m$ into a length-$m$ self-avoiding prefix from $0$ to $w$ and a length-$n$ self-avoiding suffix from $w$ to $u$. Translating the suffix by $-w$ yields an injection into $\mathrm{SAW}_m(0) \times \mathrm{SAW}_n(0)$, giving $c_{m+n}(\mathbb{Z}^d) \le c_m(\mathbb{Z}^d) c_n(\mathbb{Z}^d)$.
4. **Fekete's lemma**: Taking logarithms, $n \mapsto \log c_n(\mathbb{Z}^d)$ is subadditive and non-negative, so $\frac{1}{n}\log c_n(\mathbb{Z}^d)$ converges (`Subadditive.tendsto_lim`). Exponentiating yields convergence of $c_n(\mathbb{Z}^d)^{1/n}$ to `connectiveConstant (integerLattice d) 0`.

## Credits & Attribution

- **Original mathematical result**: J. M. Hammersley and K. W. Morton, *Poor man's Monte Carlo*, J. R. Stat. Soc. B **16** (1954), 23–38 (via Fekete's subadditive lemma, 1923).
- **Upstream statement**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Wikipedia/SelfAvoidingWalk.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Toolchain**: Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
