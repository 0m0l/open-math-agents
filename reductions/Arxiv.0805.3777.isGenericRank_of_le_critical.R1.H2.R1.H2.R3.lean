import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Reduction of admissible strict-interior square-ended formats other than five and six slices.

Two families of configurations are resolved directly in this reduction.
First, for three slices with even square ends of size two p and p at least two, splitting each
large axis into p two-dimensional blocks with three simple tensors per block yields a complex
tangent spanning configuration of rank three p, which lifts through the finite integer grid lemma.
Second, for the four-by-four-by-four cubic format at rank seven, an explicit ternary witness with
a bit-sliced right inverse modulo three certifies surjectivity of the complex tangent map.
This leaves the non-cubic four-slice square-ended formats and the strict-interior square-ended
formats with first dimension at least seven.
-/

namespace ThreeEvenWitness

open MvPolynomial

/-- A single surjective specialization gives a polynomial whose nonvanishing guarantees
surjectivity via a fixed right inverse at that point. -/
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

/-- Separate specializations verify finitely many blocks sharing parameters, since the product
of their determinant polynomials is nonzero over the complex numbers. -/
lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

/-- Diagonal two-by-two block certificate with three points. -/
lemma diagonal_cell :
    ∃ a : Fin 3 → Fin 3 → ℂ, ∃ b c : Fin 3 → Fin 2 → ℂ,
      ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (b t j * c t k) + a t i * (v t j * c t k) +
            a t i * (b t j * w t k)) := by
  let delta : Fin 3 → Fin 3 → ℂ := fun t i => if t = i then 1 else 0
  let direction : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1]]
  have vec_two : ∀ {α : Type} (x : α) (f : Fin 2 → α),
      Matrix.vecCons x f (2 : Fin 3) = f 1 := fun _ _ => rfl
  refine ⟨delta, fun t j => (direction t j : ℂ), fun t k => (direction t k : ℂ), ?_⟩
  intro T
  let u : Fin 3 → Fin 3 → ℂ :=
    ![![T 0 0 0, T 1 0 0, T 2 0 0 - T 2 0 1], ![T 0 1 1, T 1 1 1, T 2 1 1 - T 2 1 0], ![0, 0, 0]]
  let v : Fin 3 → Fin 2 → ℂ := ![![0, T 0 1 0], ![T 1 0 1, 0], ![T 2 0 1, T 2 1 0]]
  let w : Fin 3 → Fin 2 → ℂ := ![![0, T 0 0 1], ![T 1 1 0, 0], ![0, 0]]
  refine ⟨u, v, w, ?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (disch := decide) [Fin.sum_univ_three, u, v, w, delta, direction, vec_two]

/-- Off-diagonal two-by-two block certificate verified by an explicit integer right inverse. -/
lemma off_diagonal_cell :
    ∃ a₁ a₂ : Fin 3 → Fin 3 → ℂ, ∃ b c : Fin 3 → Fin 2 → ℂ,
      ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * 0 + a₂ t i * (v t j * c t k) + a₁ t i * (b t j * w t k)) := by
  classical
  let delta : Fin 3 → Fin 3 → ℂ := fun t i => if t = i then 1 else 0
  let direction : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1]]
  let A : Fin 3 → Fin 3 → ℤ := ![![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]
  let B : Fin 3 → Fin 2 → ℤ := ![![0, 1], ![1, 0], ![1, 1]]
  let M : Matrix (Fin 3 × Fin 2 × Fin 2) (Fin 2 × Fin 3 × Fin 2) ℤ := fun ⟨i, j, k⟩ ⟨q, t, h⟩ =>
    if q = 0 then (if h = j then (if t = i then direction t k else 0) else 0)
    else (if h = k then A t i * B t j else 0)
  let entries : Array ℤ := #[
    1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1,
    0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0,
    0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0,
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, -1,
    0, 0, 0, 1, 0, 0, -1, 0, 1, -1, 0, 0,
    0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0]
  let N : Matrix (Fin 2 × Fin 3 × Fin 2) (Fin 3 × Fin 2 × Fin 2) ℤ := fun ⟨q, t, h⟩ ⟨i, j, k⟩ =>
    entries[((q.val * 3 + t.val) * 2 + h.val) * 12 + (i.val * 2 + j.val) * 2 + k.val]?.getD 0
  have exact_inverse : M * N = 1 := by
    have h : ∀ (i : Fin 3) (j k : Fin 2) (a : Fin 3) (b c : Fin 2),
        (M * N) (i, j, k) (a, b, c) =
          (1 : Matrix (Fin 3 × Fin 2 × Fin 2) (Fin 3 × Fin 2 × Fin 2) ℤ) (i, j, k) (a, b, c) := by
      decide +kernel
    exact Matrix.ext fun ⟨i, j, k⟩ ⟨a, b, c⟩ => h i j k a b c
  have hs : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨N.map (Int.castRingHom ℂ), ?_⟩
    rw [← Matrix.map_mul, exact_inverse, ← RingHom.mapMatrix_apply, map_one]
  refine ⟨fun t i => (A t i : ℂ), delta, fun t j => (B t j : ℂ),
    fun t k => (direction t k : ℂ), ?_⟩
  intro T
  obtain ⟨y, hy⟩ := hs fun z => T z.1 z.2.1 z.2.2
  refine ⟨0, fun t j => y (0, t, j), fun t k => y (1, t, k), ?_⟩
  intro i j k
  refine (congrFun hy (i, j, k)).symm.trans ?_
  change (∑ z : Fin 2 × Fin 3 × Fin 2, ((M (i, j, k) z : ℤ) : ℂ) * y z) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [M, delta, Fin.isValue, ↓reduceIte, one_ne_zero, Int.cast_ite, Int.cast_zero,
    Int.cast_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  split_ifs <;> ring

/-- Complex tangent spanning witness of rank three p for format three by two p by two p. -/
lemma spans_three_even (p : ℕ) :
    ∃ a : Fin (3 * p) → Fin 3 → ℂ, ∃ b c : Fin (3 * p) → Fin (2 * p) → ℂ,
      ∀ T : Fin 3 → Fin (2 * p) → Fin (2 * p) → ℂ, ∃ u : Fin (3 * p) → Fin 3 → ℂ,
        ∃ v w : Fin (3 * p) → Fin (2 * p) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (b t j * c t k) + a t i * (v t j * c t k) +
            a t i * (b t j * w t k)) := by
  classical
  let Param := (Fin p × Fin 3) × (Fin 3 ⊕ (Fin 2 ⊕ Fin 2))
  let Row := Fin 3 × Fin 2 × Fin 2
  let Col := Fin 3 × (Fin 3 ⊕ (Fin 2 ⊕ Fin 2))
  let af (z : Param → ℂ) (g : Fin p) (t i : Fin 3) : ℂ := z ((g, t), Sum.inl i)
  let bf (z : Param → ℂ) (g : Fin p) (t : Fin 3) (j : Fin 2) : ℂ :=
    z ((g, t), Sum.inr (Sum.inl j))
  let cf (z : Param → ℂ) (g : Fin p) (t : Fin 3) (k : Fin 2) : ℂ :=
    z ((g, t), Sum.inr (Sum.inr k))
  let matC (z : Param → ℂ) (g h : Fin p) : Matrix Row Col ℂ
    | (i, j, k), (t, Sum.inl u) =>
        if u = i then (if g = h then bf z g t j * cf z h t k else 0) else 0
    | (i, j, k), (t, Sum.inr (Sum.inl u)) => if u = j then af z h t i * cf z h t k else 0
    | (i, j, k), (t, Sum.inr (Sum.inr u)) => if u = k then af z g t i * bf z g t j else 0
  let matP (g h : Fin p) : Matrix Row Col (MvPolynomial Param ℂ)
    | (i, j, k), (t, Sum.inl u) =>
        if u = i then (if g = h then
          X ((g, t), Sum.inr (Sum.inl j)) * X ((h, t), Sum.inr (Sum.inr k)) else 0) else 0
    | (i, j, k), (t, Sum.inr (Sum.inl u)) =>
        if u = j then X ((h, t), Sum.inl i) * X ((h, t), Sum.inr (Sum.inr k)) else 0
    | (i, j, k), (t, Sum.inr (Sum.inr u)) =>
        if u = k then X ((g, t), Sum.inl i) * X ((g, t), Sum.inr (Sum.inl j)) else 0
  have action (z : Param → ℂ) (g h : Fin p) (y : Col → ℂ) (i : Fin 3) (j k : Fin 2) :
      (matC z g h).mulVec y (i, j, k) =
        ∑ t, (y (t, Sum.inl i) * (if g = h then bf z g t j * cf z h t k else 0) +
          af z h t i * (y (t, Sum.inr (Sum.inl j)) * cf z h t k) +
          af z g t i * (bf z g t j * y (t, Sum.inr (Sum.inr k)))) := by
    change (∑ q : Col, matC z g h (i, j, k) q * y q) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases he : g = h <;>
      simp only [matC, he, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ] <;>
      ring
  have cell_iff (z : Param → ℂ) (g h : Fin p) :
      (∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (if g = h then bf z g t j * cf z h t k else 0) +
            af z h t i * (v t j * cf z h t k) + af z g t i * (bf z g t j * w t k))) ↔
        Function.Surjective (matC z g h).mulVec := by
    constructor
    · intro hs T
      obtain ⟨u, v, w, ht⟩ := hs fun i j k => T (i, j, k)
      let y : Col → ℂ := fun q => q.2.elim (u q.1) (Sum.elim (v q.1) (w q.1))
      refine ⟨y, ?_⟩
      funext r
      obtain ⟨i, j, k⟩ := r
      exact (action z g h y i j k).trans (ht i j k).symm
    · intro hs T
      obtain ⟨y, hy⟩ := hs fun r => T r.1 r.2.1 r.2.2
      refine ⟨fun t i => y (t, Sum.inl i), fun t j => y (t, Sum.inr (Sum.inl j)),
        fun t k => y (t, Sum.inr (Sum.inr k)), ?_⟩
      intro i j k
      exact (congrFun hy (i, j, k)).symm.trans (action z g h y i j k)
  have eval_matrix (z : Param → ℂ) (g h : Fin p) :
      (matP g h).map (eval z) = matC z g h := by
    ext ⟨i, j, k⟩ ⟨t, u⟩
    rw [Matrix.map_apply]
    rcases u with u | u | u
    · by_cases hu : u = i <;> by_cases he : g = h <;> simp [matP, matC, bf, cf, hu, he]
    · by_cases hu : u = j <;> simp [matP, matC, af, cf, hu]
    · by_cases hu : u = k <;> simp [matP, matC, af, bf, hu]
  have separate (r : Fin p × Fin p) : ∃ z : Param → ℂ, Function.Surjective
      ((matP r.1 r.2).map (eval z)).mulVec := by
    obtain ⟨g, h⟩ := r
    by_cases he : g = h
    · subst h
      obtain ⟨aa, bb, cc, hh⟩ := diagonal_cell
      let z : Param → ℂ := fun t => t.2.elim (aa t.1.2) (Sum.elim (bb t.1.2) (cc t.1.2))
      refine ⟨z, ?_⟩
      rw [eval_matrix z g g]
      apply (cell_iff z g g).mp
      simpa only [↓reduceIte, af, bf, cf, z, Sum.elim_inl, Sum.elim_inr] using hh
    · obtain ⟨a₁, a₂, bb, cc, hh⟩ := off_diagonal_cell
      let z : Param → ℂ := fun t =>
        t.2.elim (fun i => if t.1.1 = g then a₁ t.1.2 i else a₂ t.1.2 i)
          (Sum.elim (bb t.1.2) (cc t.1.2))
      refine ⟨z, ?_⟩
      rw [eval_matrix z g h]
      apply (cell_iff z g h).mp
      simpa only [he, Ne.symm he, ↓reduceIte, af, bf, cf, z, Sum.elim_inl, Sum.elim_inr] using hh
  obtain ⟨z, _, hz⟩ := simultaneous_surjectivity
    (fun r : Fin p × Fin p => matP r.1 r.2) separate 1 one_ne_zero
  have hc : ∀ g h : Fin p,
      ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (if g = h then bf z g t j * cf z h t k else 0) +
            af z h t i * (v t j * cf z h t k) + af z g t i * (bf z g t j * w t k)) :=
    fun g h => (cell_iff z g h).mpr (by rw [← eval_matrix z g h]; exact hz (g, h))
  let pad (g : Fin p) (f : Fin 2 → ℂ) (i : Fin p × Fin 2) := if g = i.1 then f i.2 else 0
  let er : Fin (3 * p) ≃ Fin p × Fin 3 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let ei : Fin (2 * p) ≃ Fin p × Fin 2 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  refine ⟨fun t => af z (er t).1 (er t).2,
    fun t j => pad (er t).1 (bf z (er t).1 (er t).2) (ei j),
    fun t k => pad (er t).1 (cf z (er t).1 (er t).2) (ei k), ?_⟩
  intro T
  choose U V W hh using fun g h => hc g h (fun i j k => T i (ei.symm (g, j)) (ei.symm (h, k)))
  refine ⟨fun t => U (er t).1 (er t).1 (er t).2,
    fun t j => V (ei j).1 (er t).1 (er t).2 (ei j).2,
    fun t k => W (er t).1 (ei k).1 (er t).2 (ei k).2, ?_⟩
  intro i j k
  have hblk : T i j k = ∑ t : Fin p × Fin 3,
      (U t.1 t.1 t.2 i * (pad t.1 (bf z t.1 t.2) (ei j) * pad t.1 (cf z t.1 t.2) (ei k)) +
        af z t.1 t.2 i * (V (ei j).1 t.1 t.2 (ei j).2 * pad t.1 (cf z t.1 t.2) (ei k)) +
        af z t.1 t.2 i * (pad t.1 (bf z t.1 t.2) (ei j) * W t.1 (ei k).1 t.2 (ei k).2)) := by
    have h0 := hh (ei j).1 (ei k).1 i (ei j).2 (ei k).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h0
    rw [h0, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [pad, Finset.sum_add_distrib, ite_mul, mul_ite, mul_zero, zero_mul]
    by_cases he : (ei j).1 = (ei k).1
    · rw [he]
      simp
    · simp [he, Ne.symm he]
  exact hblk.trans ((er.sum_comp fun t =>
    U t.1 t.1 t.2 i * (pad t.1 (bf z t.1 t.2) (ei j) * pad t.1 (cf z t.1 t.2) (ei k)) +
      af z t.1 t.2 i * (V (ei j).1 t.1 t.2 (ei j).2 * pad t.1 (cf z t.1 t.2) (ei k)) +
      af z t.1 t.2 i * (pad t.1 (bf z t.1 t.2) (ei j) * W t.1 (ei k).1 t.2 (ei k).2)).symm)

/-- Ceiling rank formula for three-by-even-by-even formats. -/
lemma ceil_three_even (p : ℕ) (hp : 2 ≤ p) :
    3 * (2 * p) * (2 * p) ⌈/⌉ (3 + 2 * p + 2 * p - 2) = 3 * p := by
  have hd : 0 < 3 + 2 * p + 2 * p - 2 := by omega
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hd).mpr
    have hden : 3 + 2 * p + 2 * p - 2 = 4 * p + 1 := by omega
    rw [hden]
    nlinarith
  · by_contra! h
    have hsmall : 3 * (2 * p) * (2 * p) ⌈/⌉ (3 + 2 * p + 2 * p - 2) ≤ 3 * p - 1 := by omega
    have hh := (ceilDiv_le_iff_le_mul hd).mp hsmall
    have hden : 3 + 2 * p + 2 * p - 2 = 4 * p + 1 := by omega
    have hprev : 3 * p - 1 + 1 = 3 * p := by omega
    rw [hden] at hh
    nlinarith

end ThreeEvenWitness

namespace FourCubeWitness

/-- An integer matrix with a right inverse modulo three is surjective over the complex numbers. -/
lemma surjective_of_mod_three {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J I ℤ)
    (modular : A.map (Int.castRingHom (ZMod 3)) * B.map (Int.castRingHom (ZMod 3)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let product := A * B
  have image : product.map (Int.castRingHom (ZMod 3)) = 1 := by
    simpa only [product, Matrix.map_mul] using modular
  have detOne : (Int.castRingHom (ZMod 3)) product.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, image, Matrix.det_one]
  have detInt : product.det ≠ 0 := by
    intro h
    rw [h, map_zero] at detOne
    exact zero_ne_one detOne
  have detComplex : (product.map (Int.castRingHom ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr detInt
  have onto : Function.Surjective (product.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr detComplex))
  intro v
  obtain ⟨w, hw⟩ := onto v
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec w, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hw

/-- Bit-sliced balanced ternary addition matches entrywise addition modulo three. -/
lemma bitsliced_add_spec (a b c d u : ℕ) :
    let bit (w : ℕ) : ZMod 3 := if w.testBit u then 1 else 0
    let s1 := a ^^^ c
    let c1 := a &&& c
    let s2 := b ^^^ d
    let c2 := b &&& d
    let p1 := s1 ^^^ c2
    let pc := s1 &&& c2
    let m1 := s2 ^^^ c1
    let mc := s2 &&& c1
    bit (p1 ||| mc) - bit (m1 ||| pc) = (bit a - bit b) + (bit c - bit d) := by
  dsimp only
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit u <;> cases b.testBit u <;> cases c.testBit u <;> cases d.testBit u <;> decide

/-- Bit-sliced ternary scaling matches entrywise scalar multiplication modulo three. -/
lemma bitsliced_scale_spec (k p m u : ℕ) :
    let bit (w : ℕ) : ZMod 3 := if w.testBit u then 1 else 0
    let sc : ℕ × ℕ := if k % 3 = 0 then (0, 0) else if k % 3 = 1 then (p, m) else (m, p)
    bit sc.1 - bit sc.2 = (k : ZMod 3) * (bit p - bit m) := by
  dsimp only
  rw [← ZMod.natCast_mod k 3]
  have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h | h | h <;> rw [h]
  · simp
  · simp
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
    cases p.testBit u <;> cases m.testBit u <;> decide

/-- A canonical bit-sliced ternary basis vector evaluates to the Kronecker delta modulo three. -/
lemma bitsliced_unit_spec (p m r u : ℕ)
    (hp : p ^^^ (p &&& m) = 2 ^ r) (hm : m ^^^ (p &&& m) = 0) :
    (if p.testBit u then (1 : ZMod 3) else 0) - (if m.testBit u then 1 else 0) =
      if r = u then 1 else 0 := by
  have hp' := congrArg (fun w => w.testBit u) hp
  have hm' := congrArg (fun w => w.testBit u) hm
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit] at hp' hm'
  by_cases hru : r = u
  · simp only [hru, decide_true, ↓reduceIte] at hp' ⊢
    cases hpu : p.testBit u <;> cases hmu : m.testBit u <;> simp [hpu, hmu] at hp' hm' ⊢
  · simp only [hru, decide_false, ↓reduceIte] at hp' ⊢
    cases hpu : p.testBit u <;> cases hmu : m.testBit u <;> simp [hpu, hmu] at hp' hm' ⊢

/-- General bit-sliced modulo-three certification of a rank-seven four-by-four-by-four witness. -/
lemma grid_of_bitsliced_cert (xv yv zv : ℕ → ℕ → ℕ) (bp bm : ℕ → ℕ)
    (hltX : ∀ (t : Fin 7) (i : Fin 4), xv t.val i.val < 129)
    (hltY : ∀ (t : Fin 7) (j : Fin 4), yv t.val j.val < 129)
    (hltZ : ∀ (t : Fin 7) (k : Fin 4), zv t.val k.val < 129)
    (hcheck : ∀ i j k : Fin 4,
      let add3 (x y : ℕ × ℕ) : ℕ × ℕ :=
        let s1 := x.1 ^^^ y.1
        let c1 := x.1 &&& y.1
        let s2 := x.2 ^^^ y.2
        let c2 := x.2 &&& y.2
        ((s1 ^^^ c2) ||| (s2 &&& c1), (s2 ^^^ c1) ||| (s1 &&& c2))
      let scale3 (k : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
        if k % 3 = 0 then (0, 0) else if k % 3 = 1 then x else (x.2, x.1)
      let term3 (t : ℕ) : ℕ × ℕ :=
        let off := t * 12
        add3 (add3
          (scale3 (yv t j.val * zv t k.val) (bp (off + i.val), bm (off + i.val)))
          (scale3 (xv t i.val * zv t k.val) (bp (off + 4 + j.val), bm (off + 4 + j.val))))
          (scale3 (xv t i.val * yv t j.val) (bp (off + 8 + k.val), bm (off + 8 + k.val)))
      let r := add3 (add3 (add3 (add3 (add3 (add3 (term3 0) (term3 1)) (term3 2))
        (term3 3)) (term3 4)) (term3 5)) (term3 6)
      let both := r.1 &&& r.2
      r.1 ^^^ both = 2 ^ (i.val * 16 + j.val * 4 + k.val) ∧ r.2 ^^^ both = 0) :
    ∃ x : Fin 7 → Fin 4 → Fin 129, ∃ y : Fin 7 → Fin 4 → Fin 129, ∃ z : Fin 7 → Fin 4 → Fin 129,
      ∀ T : Fin 4 → Fin 4 → Fin 4 → ℂ, ∃ u : Fin 7 → Fin 4 → ℂ, ∃ v : Fin 7 → Fin 4 → ℂ,
        ∃ w : Fin 7 → Fin 4 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k)) := by
  classical
  let add3 (x y : ℕ × ℕ) : ℕ × ℕ :=
    let s1 := x.1 ^^^ y.1
    let c1 := x.1 &&& y.1
    let s2 := x.2 ^^^ y.2
    let c2 := x.2 &&& y.2
    ((s1 ^^^ c2) ||| (s2 &&& c1), (s2 ^^^ c1) ||| (s1 &&& c2))
  let scale3 (k : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
    if k % 3 = 0 then (0, 0) else if k % 3 = 1 then x else (x.2, x.1)
  let term3 (i j k t : ℕ) : ℕ × ℕ :=
    let off := t * 12
    add3 (add3
      (scale3 (yv t j * zv t k) (bp (off + i), bm (off + i)))
      (scale3 (xv t i * zv t k) (bp (off + 4 + j), bm (off + 4 + j))))
      (scale3 (xv t i * yv t j) (bp (off + 8 + k), bm (off + 8 + k)))
  let row3 (i j k : ℕ) : ℕ × ℕ :=
    add3 (add3 (add3 (add3 (add3 (add3 (term3 i j k 0) (term3 i j k 1)) (term3 i j k 2))
      (term3 i j k 3)) (term3 i j k 4)) (term3 i j k 5)) (term3 i j k 6)
  let X : Fin 7 → Fin 4 → Fin 129 := fun t i => ⟨xv t.val i.val, hltX t i⟩
  let Y : Fin 7 → Fin 4 → Fin 129 := fun t j => ⟨yv t.val j.val, hltY t j⟩
  let Z : Fin 7 → Fin 4 → Fin 129 := fun t k => ⟨zv t.val k.val, hltZ t k⟩
  let I := Fin 4 × Fin 4 × Fin 4
  let J := Fin 7 × (Fin 4 ⊕ Fin 4 ⊕ Fin 4)
  let A : Matrix I J ℤ := fun (i, j, k) (t, s) =>
    match s with
    | .inl h => if h = i then ((Y t j).val : ℤ) * ((Z t k).val : ℤ) else 0
    | .inr (.inl h) => if h = j then ((X t i).val : ℤ) * ((Z t k).val : ℤ) else 0
    | .inr (.inr h) => if h = k then ((X t i).val : ℤ) * ((Y t j).val : ℤ) else 0
  let colIdx (t : Fin 7) (s : Fin 4 ⊕ Fin 4 ⊕ Fin 4) : ℕ :=
    t.val * 12 + match s with
      | .inl h => h.val
      | .inr (.inl h) => 4 + h.val
      | .inr (.inr h) => 8 + h.val
  let rowIdx (p : I) : ℕ := p.1.val * 16 + p.2.1.val * 4 + p.2.2.val
  let B : Matrix J I ℤ := fun (t, s) q =>
    (if (bp (colIdx t s)).testBit (rowIdx q) then 1 else 0) -
      (if (bm (colIdx t s)).testBit (rowIdx q) then 1 else 0)
  have hval_add (x y : ℕ × ℕ) (u : ℕ) :
      ((if (add3 x y).1.testBit u then (1 : ZMod 3) else 0) -
        (if (add3 x y).2.testBit u then 1 else 0)) =
      ((if x.1.testBit u then (1 : ZMod 3) else 0) - (if x.2.testBit u then 1 else 0)) +
      ((if y.1.testBit u then (1 : ZMod 3) else 0) - (if y.2.testBit u then 1 else 0)) :=
    bitsliced_add_spec x.1 x.2 y.1 y.2 u
  have hval_scale (k : ℕ) (x : ℕ × ℕ) (u : ℕ) :
      ((if (scale3 k x).1.testBit u then (1 : ZMod 3) else 0) -
        (if (scale3 k x).2.testBit u then 1 else 0)) =
      (k : ZMod 3) * ((if x.1.testBit u then (1 : ZMod 3) else 0) -
        (if x.2.testBit u then 1 else 0)) :=
    bitsliced_scale_spec k x.1 x.2 u
  have hrowIdx_inj : Function.Injective rowIdx := by
    intro ⟨i1, j1, k1⟩ ⟨i2, j2, k2⟩ h
    dsimp only [rowIdx] at h
    have hi : i1.val = i2.val := by omega
    have hj : j1.val = j2.val := by omega
    have hk : k1.val = k2.val := by omega
    exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hk))
  have hmod : A.map (Int.castRingHom (ZMod 3)) * B.map (Int.castRingHom (ZMod 3)) = 1 := by
    ext ⟨i, j, k⟩ q
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum :
        (∑ p : J, (A.map (Int.castRingHom (ZMod 3))) (i, j, k) p *
          (B.map (Int.castRingHom (ZMod 3))) p q) =
        ∑ t : Fin 7,
          (((yv t.val j.val * zv t.val k.val : ℕ) : ZMod 3) *
              ((if (bp (t.val * 12 + i.val)).testBit (rowIdx q) then (1 : ZMod 3) else 0) -
                (if (bm (t.val * 12 + i.val)).testBit (rowIdx q) then 1 else 0)) +
            ((xv t.val i.val * zv t.val k.val : ℕ) : ZMod 3) *
              ((if (bp (t.val * 12 + 4 + j.val)).testBit (rowIdx q) then (1 : ZMod 3) else 0) -
                (if (bm (t.val * 12 + 4 + j.val)).testBit (rowIdx q) then 1 else 0)) +
            ((xv t.val i.val * yv t.val j.val : ℕ) : ZMod 3) *
              ((if (bp (t.val * 12 + 8 + k.val)).testBit (rowIdx q) then (1 : ZMod 3) else 0) -
                (if (bm (t.val * 12 + 8 + k.val)).testBit (rowIdx q) then 1 else 0))) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Matrix.map_apply, Int.coe_castRingHom]
      simp only [A, B, X, Y, Z, colIdx,
        Int.cast_ite, Int.cast_sub, Int.cast_one, Int.cast_zero, Int.cast_mul, Int.cast_natCast,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Nat.cast_mul, add_assoc]
    rw [hsum]
    have hterm (t : Fin 7) :
        ((if (term3 i.val j.val k.val t.val).1.testBit (rowIdx q) then (1 : ZMod 3) else 0) -
          (if (term3 i.val j.val k.val t.val).2.testBit (rowIdx q) then 1 else 0)) =
        (((yv t.val j.val * zv t.val k.val : ℕ) : ZMod 3) *
            ((if (bp (t.val * 12 + i.val)).testBit (rowIdx q) then (1 : ZMod 3) else 0) -
              (if (bm (t.val * 12 + i.val)).testBit (rowIdx q) then 1 else 0)) +
          ((xv t.val i.val * zv t.val k.val : ℕ) : ZMod 3) *
            ((if (bp (t.val * 12 + 4 + j.val)).testBit (rowIdx q) then (1 : ZMod 3) else 0) -
              (if (bm (t.val * 12 + 4 + j.val)).testBit (rowIdx q) then 1 else 0)) +
          ((xv t.val i.val * yv t.val j.val : ℕ) : ZMod 3) *
            ((if (bp (t.val * 12 + 8 + k.val)).testBit (rowIdx q) then (1 : ZMod 3) else 0) -
              (if (bm (t.val * 12 + 8 + k.val)).testBit (rowIdx q) then 1 else 0))) := by
      simp only [term3, hval_add, hval_scale]
    simp_rw [← hterm]
    rw [Fin.sum_univ_seven]
    have hrow :
        ((if (row3 i.val j.val k.val).1.testBit (rowIdx q) then (1 : ZMod 3) else 0) -
          (if (row3 i.val j.val k.val).2.testBit (rowIdx q) then 1 else 0)) =
        ((if (term3 i.val j.val k.val (0 : Fin 7).val).1.testBit (rowIdx q) then (1 : ZMod 3) else 0) -
          (if (term3 i.val j.val k.val (0 : Fin 7).val).2.testBit (rowIdx q) then 1 else 0)) +
        ((if (term3 i.val j.val k.val (1 : Fin 7).val).1.testBit (rowIdx q) then (1 : ZMod 3) else 0) -
          (if (term3 i.val j.val k.val (1 : Fin 7).val).2.testBit (rowIdx q) then 1 else 0)) +
        ((if (term3 i.val j.val k.val (2 : Fin 7).val).1.testBit (rowIdx q) then (1 : ZMod 3) else 0) -
          (if (term3 i.val j.val k.val (2 : Fin 7).val).2.testBit (rowIdx q) then 1 else 0)) +
        ((if (term3 i.val j.val k.val (3 : Fin 7).val).1.testBit (rowIdx q) then (1 : ZMod 3) else 0) -
          (if (term3 i.val j.val k.val (3 : Fin 7).val).2.testBit (rowIdx q) then 1 else 0)) +
        ((if (term3 i.val j.val k.val (4 : Fin 7).val).1.testBit (rowIdx q) then (1 : ZMod 3) else 0) -
          (if (term3 i.val j.val k.val (4 : Fin 7).val).2.testBit (rowIdx q) then 1 else 0)) +
        ((if (term3 i.val j.val k.val (5 : Fin 7).val).1.testBit (rowIdx q) then (1 : ZMod 3) else 0) -
          (if (term3 i.val j.val k.val (5 : Fin 7).val).2.testBit (rowIdx q) then 1 else 0)) +
        ((if (term3 i.val j.val k.val (6 : Fin 7).val).1.testBit (rowIdx q) then (1 : ZMod 3) else 0) -
          (if (term3 i.val j.val k.val (6 : Fin 7).val).2.testBit (rowIdx q) then 1 else 0)) := by
      simp only [row3, hval_add]
      rfl
    rw [← hrow]
    obtain ⟨hp, hm⟩ := hcheck i j k
    rw [bitsliced_unit_spec _ _ (rowIdx (i, j, k)) (rowIdx q) hp hm]
    by_cases hq : (i, j, k) = q
    · subst hq; simp
    · have hne : rowIdx (i, j, k) ≠ rowIdx q := fun h => hq (hrowIdx_inj h)
      simp [hq, hne]
  refine ⟨X, Y, Z, ?_⟩
  intro T
  obtain ⟨g, hg⟩ := surjective_of_mod_three A B hmod (fun (i, j, k) => T i j k)
  refine ⟨fun t i => g (t, .inl i), fun t j => g (t, .inr (.inl j)),
    fun t k => g (t, .inr (.inr k)), ?_⟩
  intro i j k
  have castEntry (p : Prop) [Decidable p] (m n : ℕ) :
      ((if p then (m : ℤ) * (n : ℤ) else 0 : ℤ) : ℂ) =
        if p then (m : ℂ) * (n : ℂ) else 0 := by
    by_cases hp : p <;> simp [hp]
  have complexA : A.map (Int.castRingHom ℂ) =
      (fun (i, j, k) (t, s) =>
        match s with
        | .inl h => if h = i then ((Y t j).val : ℂ) * ((Z t k).val : ℂ) else 0
        | .inr (.inl h) => if h = j then ((X t i).val : ℂ) * ((Z t k).val : ℂ) else 0
        | .inr (.inr h) => if h = k then ((X t i).val : ℂ) * ((Y t j).val : ℂ) else 0) := by
    apply Matrix.ext
    intro a b
    rcases a with ⟨i, j, k⟩
    rcases b with ⟨t, b⟩
    rcases b with h | b
    · exact castEntry _ _ _
    · rcases b with h | h <;> exact castEntry _ _ _
  have eq := congrFun hg (i, j, k)
  change (∑ q : J, (A.map (Int.castRingHom ℂ)) (i, j, k) q * g q) = T i j k at eq
  rw [complexA, Fintype.sum_prod_type] at eq
  simp [Fintype.sum_sum_type, ite_mul, Finset.sum_ite_eq'] at eq
  simpa only [mul_comm, mul_left_comm, mul_assoc, add_assoc] using eq.symm

/-- Explicit integer grid tangent witness for the four-by-four-by-four format at rank seven. -/
lemma grid_four_cube :
    ∃ x : Fin 7 → Fin 4 → Fin 129, ∃ y : Fin 7 → Fin 4 → Fin 129, ∃ z : Fin 7 → Fin 4 → Fin 129,
      ∀ T : Fin 4 → Fin 4 → Fin 4 → ℂ, ∃ u : Fin 7 → Fin 4 → ℂ, ∃ v : Fin 7 → Fin 4 → ℂ,
        ∃ w : Fin 7 → Fin 4 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k)) := by
  let xArr : Array ℕ := #[
    2, 2, 1, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 2, 0, 1, 2, 2, 2, 1, 0]
  let yArr : Array ℕ := #[
    2, 2, 0, 2, 1, 2, 0, 1, 1, 2, 1, 1, 0, 0, 2, 0, 0, 0, 2, 2, 0, 1, 2, 1, 1, 0, 0, 1]
  let zArr : Array ℕ := #[
    1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 0, 1, 1, 0, 1, 2, 2, 1, 1, 0, 2, 1, 1, 1, 1, 0, 0, 1]
  let bpArr : Array ℕ := #[
    0x904000000000814, 0xd081002600509088, 0x1006b0f4b081c0f0, 0x9a50000000008ae,
    0x4002400240020000, 0xb509bb09bb5710, 0x1904d040d04030b8, 0x0,
    0xa006000d000d002a, 0x1900600660060805, 0x9002900290020000, 0x0,
    0x94d904490447861, 0x738099469938a880, 0xa103090009182207, 0x62c99044904412c1,
    0x2004000000004002, 0x8084000000005010, 0xa00500000000520a, 0x0,
    0x2a000000000081, 0xa9500000000450a, 0x104e00000000e001, 0x0,
    0x50089044904467b0, 0x64040026000dd591, 0x1491c2f0c289a042, 0x1c0c9044904420b0,
    0x3000300030000, 0x28292029200081, 0x22415a005a00672a, 0x0,
    0x8001294b294b30b8, 0x8905604b604b30b8, 0x9002900290020000, 0x0,
    0xb509bb09bb8205, 0xb103609668000226, 0xdc4a009608009e41, 0xd0b209bb09bb0200,
    0xd02e004900108003, 0x4920406240092844, 0x0, 0x1029b9a918c000,
    0x149044092279f0, 0x1b0cb00090b08001, 0x8402b06d70a16c90, 0x0,
    0xd0009044904400b0, 0xb800bf, 0x30b84000800440b8, 0x600a9044904430b8,
    0x4010200420618001, 0x27402440812798, 0x0, 0x0,
    0x30136006a08a40b4, 0x140000808900b1, 0x0, 0x0,
    0x9002004f004f5008, 0x802e09f0092c0044, 0x8054204f208230b8, 0x8004f004f8003,
    0x4c90029002104e, 0x459044904480f7, 0x29f109f009f0a047, 0x0,
    0x8001b042b04230b8, 0xba49bd49bd8001, 0x40b829b929b98005, 0x0,
    0xa9b509bb09bb1834, 0x8190999099002a, 0x0, 0x898509bb09bb0804,
    0x3000000003000, 0x0, 0xa00100000000190a, 0x0,
    0x0, 0x0, 0x104a00000000e005, 0x0]
  let bmArr : Array ℕ := #[
    0x60b029f429f46700, 0x14d090d0a76060, 0x600100000012200a, 0x600a29f429f46701,
    0x2004200420040000, 0x790290449044a806, 0x40b329b929b98001, 0x0,
    0x40b8f9b0f9b00081, 0x20b109f009f0672a, 0x6049604960490000, 0x0,
    0x90b209bb09bb871c, 0x435209020c44578, 0x14cc220b226510b0, 0x9c1209bb09bb8018,
    0x4002000000002004, 0x5010000000008084, 0x520a00000000a005, 0x0,
    0x8100000000002a, 0x450a000000000a95, 0xe00100000000104e, 0x0,
    0xa9b509bb09bb0804, 0x8399d090d0c20864, 0xc12c0909096202b8, 0xe2b109bb09bb0200,
    0x3000300030000000, 0x308280898089002a, 0xcc20a566a5660805, 0x0,
    0x30b8d0b4d0b48001, 0x72b89bb09bb08001, 0x604d604d604d0000, 0x0,
    0x79029044904454ba, 0x4414906990d8bcd1, 0x20a0bd00b5272096, 0xd0d9044904420b0,
    0x10d004d02e3048, 0x301b99099940d721, 0x0, 0xb02cd040508720b8,
    0xd08109bb90880001, 0xe0b1004f224f1208, 0x613800908c4e922a, 0x0,
    0xbf09bb09bb2002, 0x29f4e942d000, 0x800109b64908a006, 0x80b409bb09bb8001,
    0xa02d4002401c5048, 0xc91020db202c1866, 0x0, 0x0,
    0x802809f019212042, 0xd02a49f229203046, 0x0, 0x0,
    0x6049b000b0008045, 0x50116006608300b2, 0x302099b099658005, 0x8044b000b0003048,
    0x800060496049e001, 0x30b009bb09bb5008, 0x50046006600652b8, 0x0,
    0x30b849bd49bd8001, 0x8000b042b04230b8, 0xa006d040d04050ba, 0x0,
    0x5008904490444780, 0x2a090009000081, 0x0, 0x6038904490446780,
    0x3000000000000003, 0x0, 0x190a00000000a001, 0x0,
    0x0, 0x0, 0xe00500000000104a, 0x0]
  exact grid_of_bitsliced_cert
    (fun t i => xArr[t * 4 + i]?.getD 0)
    (fun t j => yArr[t * 4 + j]?.getD 0)
    (fun t k => zArr[t * 4 + k]?.getD 0)
    (fun idx => bpArr[idx]?.getD 0)
    (fun idx => bmArr[idx]?.getD 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourCubeWitness

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3

/-- The non-cubic four-slice square-ended formats. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    let r := 4 * m * m ⌈/⌉ (4 + m + m - 2)
    let D := 2 * (4 * m * m) + 1
    ∃ x : Fin r → Fin 4 → Fin D, ∃ y : Fin r → Fin m → Fin D, ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin 4 → Fin m → Fin m → ℂ, ∃ u : Fin r → Fin 4 → ℂ, ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The strict-interior square-ended formats with first dimension at least seven. -/
def H2 : Prop :=
  ∀ a m : ℕ, 7 ≤ a → a ≤ m → m < (a - 1) * (m - 1) →
    let r := a * m * m ⌈/⌉ (a + m + m - 2)
    let D := 2 * (a * m * m) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin m → Fin D, ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1.H2 := by
  intro h4 h7 a m ha ham hm hexc h5 h6
  by_cases ha3 : a = 3
  · subst a
    have heven : m % 2 = 0 := by
      by_contra hodd
      have hm_odd : m = 2 * (m / 2) + 1 := by omega
      exact hexc (m / 2) (Prod.ext rfl (Prod.ext hm_odd hm_odd))
    obtain ⟨p, rfl⟩ : ∃ p, m = 2 * p := ⟨m / 2, by omega⟩
    have hp : 2 ≤ p := by omega
    dsimp only
    rw [ThreeEvenWitness.ceil_three_even p hp]
    exact CriticalReduction.bounded_of_witness (ThreeEvenWitness.spans_three_even p)
  · by_cases ha4 : a = 4
    · subst a
      by_cases hm4 : m = 4
      · subst m
        dsimp only
        have hr : 4 * 4 * 4 ⌈/⌉ (4 + 4 + 4 - 2) = 7 := by decide
        rw [hr]
        exact FourCubeWitness.grid_four_cube
      · exact h4 m (by omega)
    · exact h7 a m (by omega) ham hm

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3
