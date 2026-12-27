/-
Copyright 2026 洪浩淼 (Hong Haomiao). Formalized by Gemini Neon.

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

Lean 4 formalization by **Gemini Neon** of
`SelfAvoidingWalk.tendsto_connectiveConstant_integerLattice` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/SelfAvoidingWalk.lean`, commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Proof Outline
1. For $d = 0$, $\mathbb{Z}^0$ has no edges, so $c_n(\mathbb{Z}^0) = 0$ for all $n \ge 1$ and
   $c_n(\mathbb{Z}^0)^{1/n} \to 0$.
2. For $d \ge 1$, every vertex of $\mathbb{Z}^d$ has finite degree $2d$, so the set of
   self-avoiding walks of length $n$ from any vertex is finite; a straight-line walk along
   coordinate $0$ witnesses $c_n(\mathbb{Z}^d) \ge 1$.
3. Splitting any self-avoiding walk of length $m + n$ at step $m$ and translating the suffix back
   to the origin injects $\mathrm{SAW}_{m+n}(0)$ into $\mathrm{SAW}_m(0) \times \mathrm{SAW}_n(0)$,
   yielding submultiplicativity $c_{m+n}(\mathbb{Z}^d) \le c_m(\mathbb{Z}^d) c_n(\mathbb{Z}^d)$.
4. Applying Fekete's subadditive lemma (`Subadditive.tendsto_lim`) to $n \mapsto \log c_n(\mathbb{Z}^d)$
   and exponentiating yields convergence of $c_n(\mathbb{Z}^d)^{1/n}$.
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

/-! ### Auxiliary Lemmas -/

private abbrev sawSet (d : ℕ) (v : Fin d → ℤ) (n : ℕ) :
    Set (Σ u, (integerLattice d).Walk v u) :=
  {p | p.2.IsPath ∧ p.2.length = n}

private lemma integerLattice_adj_iff {d : ℕ} {a b : Fin d → ℤ} :
    (integerLattice d).Adj a b ↔ ∃ (i : Fin d) (s : ℤˣ), b = a + Pi.single i (s : ℤ) := by
  constructor
  · rintro ⟨i, hj, hi⟩
    obtain ⟨s, hs⟩ := Int.isUnit_iff_abs_eq.mpr (by rwa [abs_sub_comm] : |b i - a i| = 1)
    refine ⟨i, s, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hs]
    · simp [hji, hj j hji]
  · rintro ⟨i, s, rfl⟩
    refine ⟨i, fun j hj => by simp [hj], ?_⟩
    simpa using Int.isUnit_iff_abs_eq.mp s.isUnit

private lemma neighborSet_finite (d : ℕ) (v : Fin d → ℤ) :
    ((integerLattice d).neighborSet v).Finite := by
  have hsub : (integerLattice d).neighborSet v ⊆
      Set.range (fun p : Fin d × ℤˣ => v + Pi.single p.1 (p.2 : ℤ)) := by
    intro w hw
    obtain ⟨i, s, rfl⟩ := integerLattice_adj_iff.mp hw
    exact ⟨(i, s), rfl⟩
  exact (Set.finite_range _).subset hsub

private lemma sawSet_finite (d : ℕ) : ∀ (n : ℕ) (v : Fin d → ℤ), (sawSet d v n).Finite
  | 0, v => by
    have hsub : sawSet d v 0 ⊆ {⟨v, SimpleGraph.Walk.nil⟩} := by
      rintro ⟨u, p⟩ ⟨_, hlen⟩
      cases p with
      | nil => exact Set.mem_singleton _
      | cons _ _ => simp at hlen
    exact (Set.finite_singleton _).subset hsub
  | n + 1, v => by
    have : Finite ↑((integerLattice d).neighborSet v) := (neighborSet_finite d v).to_subtype
    have hfin : (⋃ w : (integerLattice d).neighborSet v,
        (fun r : Σ u, (integerLattice d).Walk w.1 u =>
          (⟨r.1, SimpleGraph.Walk.cons w.2 r.2⟩ : Σ u, (integerLattice d).Walk v u)) ''
          sawSet d w.1 n).Finite :=
      Set.finite_iUnion fun w => (sawSet_finite d n w.1).image _
    refine hfin.subset ?_
    rintro ⟨u, p⟩ ⟨hp, hlen⟩
    dsimp only at hp hlen
    cases p with
    | nil => simp at hlen
    | cons hadj q =>
      simp only [Set.mem_iUnion, Set.mem_image]
      refine ⟨⟨_, hadj⟩, ⟨u, q⟩, ⟨hp.of_cons, ?_⟩, rfl⟩
      simp only [SimpleGraph.Walk.length_cons] at hlen
      exact Nat.succ.inj hlen

private def subIso (d : ℕ) (w : Fin d → ℤ) :
    (integerLattice d) ≃g (integerLattice d) where
  toEquiv := Equiv.subRight w
  map_rel_iff' := by
    intro a b
    simp only [Equiv.subRight_apply, integerLattice]
    constructor <;> rintro ⟨i, hj, hi⟩ <;> refine ⟨i, ?_, ?_⟩
    · intro j hji
      have := hj j hji
      simp only [Pi.sub_apply] at this
      omega
    · simp only [Pi.sub_apply] at hi
      rwa [sub_sub_sub_cancel_right] at hi
    · intro j hji
      simp only [Pi.sub_apply, hj j hji]
    · simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
      exact hi

private def splitWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (m : ℕ) {n : ℕ} {v u : V} (p : G.Walk v u), p.length = m + n →
      Σ w, {q : G.Walk v w × G.Walk w u //
        q.1.length = m ∧ q.2.length = n ∧ q.1.append q.2 = p}
  | 0, _, v, _, p, h =>
      ⟨v, ⟨(.nil, p), rfl, by simpa using h, rfl⟩⟩
  | _ + 1, _, _, _, .nil, hlen => absurd hlen (by simp; omega)
  | m + 1, n, v, _, .cons hstep q, hlen =>
      let ⟨w, ⟨q1, q2⟩, h1, h2, happ⟩ :=
        splitWalk m q (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
      ⟨w, ⟨(.cons hstep q1, q2), by simp [h1], h2, by simp [happ]⟩⟩

private lemma cN_add_le (d m n : ℕ) : cN d (m + n) ≤ cN d m * cN d n := by
  change (sawSet d 0 (m + n)).ncard ≤ (sawSet d 0 m).ncard * (sawSet d 0 n).ncard
  rw [← Set.ncard_prod]
  let f : (Σ u, (integerLattice d).Walk 0 u) →
      (Σ w, (integerLattice d).Walk 0 w) × (Σ u', (integerLattice d).Walk 0 u') :=
    fun p =>
      if h : p.2.length = m + n then
        let s := splitWalk m p.2 h
        let w := s.1
        let p1 := s.2.1.1
        let p2 := s.2.1.2
        let p2' : (integerLattice d).Walk 0 (p.1 - w) :=
          (p2.map (subIso d w).toHom).copy (by simp [subIso, w]) (by simp [subIso])
        (⟨w, p1⟩, ⟨p.1 - w, p2'⟩)
      else
        (⟨0, .nil⟩, ⟨0, .nil⟩)
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ((sawSet_finite d m 0).prod (sawSet_finite d n 0))
  · rintro ⟨u, p⟩ ⟨hp, hlen⟩
    dsimp only at hp hlen
    simp only [f, dite_eq_left, hlen, Set.mem_prod]
    rcases hs : splitWalk m p hlen with ⟨w, ⟨p1, p2⟩, h1len, h2len, happ⟩
    rw [← happ] at hp
    refine ⟨⟨hp.of_append_left, h1len⟩, ⟨?_, ?_⟩⟩
    · dsimp only
      rw [SimpleGraph.Walk.isPath_copy]
      exact hp.of_append_right.map (subIso d w).injective
    · simp [h2len]
  · rintro ⟨u, p⟩ ⟨_, hlenp⟩ ⟨u', p'⟩ ⟨_, hlenp'⟩ hfeq
    dsimp only at hlenp hlenp'
    simp only [f, dite_eq_left, hlenp, hlenp', Prod.mk.injEq] at hfeq
    obtain ⟨h1, h2⟩ := hfeq
    revert h1 h2
    rcases splitWalk m p hlenp with ⟨w, ⟨p1, p2⟩, -, -, happ⟩
    rcases splitWalk m p' hlenp' with ⟨w', ⟨p1', p2'⟩, -, -, happ'⟩
    intro h1 h2
    have hw : w = w' := congrArg Sigma.fst h1
    subst hw
    have hu : u = u' := sub_left_inj.mp (congrArg Sigma.fst h2)
    subst hu
    have hp1 : p1 = p1' := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    have hp2 : p2 = p2' := by
      have hcopy := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      have hmap : p2.map (subIso d w).toHom = p2'.map (subIso d w).toHom := by
        have h := congrArg (fun q => q.copy (by simp [subIso] : (0 : Fin d → ℤ) = (subIso d w).toHom w)
          (by simp [subIso] : u - w = (subIso d w).toHom u)) hcopy
        simpa [SimpleGraph.Walk.copy_copy] using h
      exact SimpleGraph.Walk.map_injective_of_injective (subIso d w).injective _ _ hmap
    have hpeq : p = p' := by
      rw [← happ, ← happ', hp1, hp2]
    subst hpeq
    rfl

private lemma straightStep_adj (d : ℕ) (hd : 0 < d) (k : ℕ) :
    (integerLattice d).Adj (Pi.single ⟨0, hd⟩ (k : ℤ))
      (Pi.single ⟨0, hd⟩ ((k + 1 : ℕ) : ℤ)) := by
  refine ⟨⟨0, hd⟩, fun j hj => by simp [Pi.single_eq_of_ne hj], ?_⟩
  simp only [Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
  norm_num

private def straightWalk (d : ℕ) (hd : 0 < d) :
    ∀ (k n : ℕ), (integerLattice d).Walk (Pi.single ⟨0, hd⟩ (k : ℤ))
      (Pi.single ⟨0, hd⟩ ((k + n : ℕ) : ℤ))
  | _, 0 => .nil
  | k, n + 1 =>
    SimpleGraph.Walk.cons (straightStep_adj d hd k)
      ((straightWalk d hd (k + 1) n).copy rfl (by ring_nf))

private lemma straightWalk_length (d : ℕ) (hd : 0 < d) :
    ∀ (k n : ℕ), (straightWalk d hd k n).length = n
  | _, 0 => rfl
  | k, n + 1 => by
    simp [straightWalk, straightWalk_length d hd (k + 1) n]

private lemma straightWalk_support_ge (d : ℕ) (hd : 0 < d) :
    ∀ (k n : ℕ) {x : Fin d → ℤ}, x ∈ (straightWalk d hd k n).support → (k : ℤ) ≤ x ⟨0, hd⟩
  | k, 0, x, hx => by
    simp only [straightWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    simp
  | k, n + 1, x, hx => by
    rw [straightWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · rw [SimpleGraph.Walk.support_copy] at hx
      have hge := straightWalk_support_ge d hd (k + 1) n hx
      omega

private lemma straightWalk_isPath (d : ℕ) (hd : 0 < d) :
    ∀ (k n : ℕ), (straightWalk d hd k n).IsPath
  | _, 0 => SimpleGraph.Walk.IsPath.nil
  | k, n + 1 => by
    rw [straightWalk, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_copy]
      exact straightWalk_isPath d hd (k + 1) n
    · intro hmem
      rw [SimpleGraph.Walk.support_copy] at hmem
      have hge := straightWalk_support_ge d hd (k + 1) n hmem
      simp only [Pi.single_eq_same, Nat.cast_add, Nat.cast_one] at hge
      omega

private lemma one_le_cN (d : ℕ) (hd : 0 < d) (n : ℕ) : 1 ≤ cN d n := by
  change 1 ≤ (sawSet d 0 n).ncard
  have hne : (sawSet d 0 n).Nonempty := by
    let p : (integerLattice d).Walk (0 : Fin d → ℤ) (Pi.single ⟨0, hd⟩ (n : ℤ)) :=
      (straightWalk d hd 0 n).copy (by ext j; simp) (by simp)
    refine ⟨⟨Pi.single ⟨0, hd⟩ (n : ℤ), p⟩, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_copy]
      exact straightWalk_isPath d hd 0 n
    · simp [p, straightWalk_length]
  exact Nat.succ_le_of_lt ((Set.ncard_pos (sawSet_finite d n 0)).mpr hne)

private lemma cN_zero_eq_zero (n : ℕ) (hn : 1 ≤ n) : cN 0 n = 0 := by
  change (sawSet 0 0 n).ncard = 0
  have hemp : sawSet 0 0 n = ∅ := by
    ext ⟨u, p⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hlen⟩
    cases p with
    | nil => simp at hlen; omega
    | cons hadj _ =>
      obtain ⟨i, -, -⟩ := hadj
      exact Fin.elim0 i
  rw [hemp, Set.ncard_empty]

/-! ### Main Theorem -/

/--
The connective constant of the integer lattice $\mathbb{Z}^d$ exists: the normalised
self-avoiding-walk counts $c_n(\mathbb{Z}^d)^{1/n}$ converge to `connectiveConstant`.  This is the
classical consequence of the submultiplicativity $c_{m+n} \le c_m c_n$ via Fekete's subadditive
lemma (Hammersley and Morton, 1954).
-/
theorem tendsto_connectiveConstant_integerLattice (d : ℕ) :
    Tendsto (fun n => (cN d n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (connectiveConstant (integerLattice d) (0 : Fin d → ℤ))) := by
  suffices h : ∃ L : ℝ, Tendsto (fun n => (cN d n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) by
    obtain ⟨L, hL⟩ := h
    have heq : connectiveConstant (integerLattice d) (0 : Fin d → ℤ) = L :=
      hL.limUnder_eq
    rwa [heq]
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [cN_zero_eq_zero n hn, Nat.cast_zero, Real.zero_rpow (by positivity)]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    let u : ℕ → ℝ := fun n => Real.log (cN d n : ℝ)
    have hsub : Subadditive u := by
      intro m n
      simp only [u]
      have hm_pos : (0 : ℝ) < (cN d m : ℝ) := by
        exact_mod_cast (show 0 < cN d m by have := one_le_cN d hdpos m; omega)
      have hn_pos : (0 : ℝ) < (cN d n : ℝ) := by
        exact_mod_cast (show 0 < cN d n by have := one_le_cN d hdpos n; omega)
      have hmn_pos : (0 : ℝ) < (cN d (m + n) : ℝ) := by
        exact_mod_cast (show 0 < cN d (m + n) by have := one_le_cN d hdpos (m + n); omega)
      have hle : (cN d (m + n) : ℝ) ≤ (cN d m : ℝ) * (cN d n : ℝ) := by
        exact_mod_cast cN_add_le d m n
      calc Real.log (cN d (m + n) : ℝ)
          ≤ Real.log ((cN d m : ℝ) * (cN d n : ℝ)) := Real.log_le_log hmn_pos hle
        _ = Real.log (cN d m : ℝ) + Real.log (cN d n : ℝ) :=
            Real.log_mul hm_pos.ne' hn_pos.ne'
    have hbdd : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      have h1 : (1 : ℝ) ≤ (cN d n : ℝ) := by exact_mod_cast one_le_cN d hdpos n
      exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
    have hlim : Tendsto (fun n => u n / (n : ℝ)) atTop (𝓝 hsub.lim) :=
      hsub.tendsto_lim hbdd
    refine ⟨Real.exp hsub.lim, ?_⟩
    have hexp := (Real.continuous_exp.tendsto hsub.lim).comp hlim
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hc_pos : (0 : ℝ) < (cN d n : ℝ) := by
      exact_mod_cast (show 0 < cN d n by have := one_le_cN d hdpos n; omega)
    simp only [Function.comp_apply, u]
    rw [Real.rpow_def_of_pos hc_pos, mul_one_div]

end SelfAvoidingWalk
