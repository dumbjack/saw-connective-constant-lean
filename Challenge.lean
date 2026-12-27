/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Existence of the Connective Constant for Self-Avoiding Walks on $\mathbb{Z}^d$

Challenge file extracted verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/SelfAvoidingWalk.lean`, commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
-/

@[expose] public section

open Filter

open scoped Topology

namespace SelfAvoidingWalk

/--
The integer lattice graph $\mathbb{Z}^d$, whose vertices are points of $\mathbb{Z}^d$ and
whose edges connect points that differ by $\pm 1$ in exactly one coordinate.
-/
def integerLattice (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj a b := ∃ i : Fin d, (∀ j, j ≠ i → a j = b j) ∧ |a i - b i| = 1
  symm := by
    constructor
    rintro a b ⟨i, hj, hi⟩
    refine ⟨i, fun j hji => (hj j hji).symm, ?_⟩
    rw [abs_sub_comm]; exact hi
  loopless := by
    constructor
    rintro a ⟨i, _, hi⟩
    simp at hi

/--
The number of self-avoiding walks of length $n$ on a simple graph $G$, starting at vertex
$v$.  A self-avoiding walk is a walk whose vertex sequence has no repetition, modelled as a
`SimpleGraph.Walk` whose support list is `Nodup` (i.e. `IsPath`).  The count is taken over
all possible endpoint vertices.
-/
noncomputable def numSAWFrom {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) : ℕ :=
  Set.ncard {p : Σ u, G.Walk v u | p.2.IsPath ∧ p.2.length = n}

/--
The number of self-avoiding walks of length $n$ on the integer lattice $\mathbb{Z}^d$,
starting at the origin.
-/
noncomputable def cN (d n : ℕ) : ℕ :=
  numSAWFrom (integerLattice d) (0 : Fin d → ℤ) n

/--
The *connective constant* $\mu(G) = \lim_{n \to \infty} c_n^{1/n}$ of a graph `G` based at a vertex
`v`, where $c_n$ is the number of self-avoiding walks of length $n$ from `v`.  For every
vertex-transitive graph this limit exists, by the submultiplicativity $c_{m+n} \le c_m c_n$
(Hammersley and Morton, 1954, via Fekete's subadditive lemma), and is independent of the base
vertex `v`; on graphs where the normalised counts do not converge, the value is the junk default
of `limUnder`.
-/
noncomputable def connectiveConstant {V : Type*} (G : SimpleGraph V) (v : V) : ℝ :=
  limUnder atTop (fun n => (numSAWFrom G v n : ℝ) ^ (1 / (n : ℝ)))

/--
The connective constant of the integer lattice $\mathbb{Z}^d$ exists: the normalised
self-avoiding-walk counts $c_n(\mathbb{Z}^d)^{1/n}$ converge to `connectiveConstant`.  This is the
classical consequence of the submultiplicativity $c_{m+n} \le c_m c_n$ via Fekete's subadditive
lemma (Hammersley and Morton, 1954).
-/
theorem tendsto_connectiveConstant_integerLattice (d : ℕ) :
    Tendsto (fun n => (cN d n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (connectiveConstant (integerLattice d) (0 : Fin d → ℤ))) := by
  sorry

end SelfAvoidingWalk
