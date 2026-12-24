import OMAStatements.S_mo_141318
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_141318

open Polynomial

theorem orth_exists (r s : ℕ) (hs : s < r) (B : Fin s → Fin r → ℤ) :
    ∃ α : Fin r → ℤ, (∃ i : Fin r, α i ≠ 0) ∧ ∀ j : Fin s, intDot α (B j) = 0 := by
  let M : Matrix (Fin r) (Fin r) ℤ := fun j i => if h : j.val < s then B ⟨j.val, h⟩ i else 0
  have hdet : M.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (⟨r - 1, by omega⟩ : Fin r)
    intro i
    simp only [M]
    rw [dif_neg (by simp; omega)]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨v, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  · intro j
    have := congrFun hv ⟨j.val, by omega⟩
    simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply] at this
    simp only [j.isLt, dite_true, Fin.eta] at this
    unfold intDot
    rw [← this]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]

theorem avoid (r m : ℕ) (hr : 0 < r) (A : Fin m → Fin r → ℤ)
    (hA : ∀ k : Fin m, ∃ i : Fin r, A k i ≠ 0) :
    ∃ v : Fin r → ℤ, IsPrimitiveVec v ∧ ∀ k : Fin m, intDot (A k) v ≠ 0 := by
  let P : Fin m → ℤ[X] := fun k => ∑ i : Fin r, C (A k i) * X ^ (i : ℕ)
  have hcoeff : ∀ k (i : Fin r), (P k).coeff i = A k i := by
    intro k i
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  have hP : ∀ k, P k ≠ 0 := by
    intro k h
    obtain ⟨i, hi⟩ := hA k
    have := hcoeff k i
    rw [h, coeff_zero] at this
    exact hi this.symm
  have hprod : (∏ k, P k) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun k _ => hP k)
  have hN : ∃ N : ℤ, (∏ k, P k).eval N ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hprod
    apply Polynomial.eq_zero_of_infinite_isRoot
    have : {x : ℤ | (∏ k, P k).IsRoot x} = Set.univ := by
      ext x; simp [hc x]
    rw [this]
    exact Set.infinite_univ
  obtain ⟨N, hN⟩ := hN
  rw [eval_prod, Finset.prod_ne_zero_iff] at hN
  refine ⟨fun i => N ^ (i : ℕ), ⟨fun i => if i = ⟨0, hr⟩ then 1 else 0, ?_⟩, ?_⟩
  · unfold intDot
    simp
  · intro k
    have := hN k (Finset.mem_univ _)
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at this
    exact this

theorem dot_mat {r : ℕ} (α : Fin r → ℤ) (W : Fin r → Fin r → ℤ) (v : Fin r → ℤ) :
    intDot α (intMatMulVec W v) = intDot (fun i => ∑ j, α j * W j i) v := by
  unfold intDot intMatMulVec
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem part3 (G : Type) [Group G] (H : Subgroup G) (r s m : ℕ) (hs : s < r)
    (T : MaximalTorusParam G r)
    (B : Fin s → Fin r → ℤ)
    (W : Fin m → Fin r → Fin r → ℤ)
    (hW : ∀ k : Fin m, IsUnimodular (W k))
    (hfix : ∀ (v : Fin r → ℤ) (g : G),
          (∀ t : ℝ, g⁻¹ * circleSubgroup T v t * g ∈ H) →
          ∃ k : Fin m, InRationalSpan B (intMatMulVec (W k) v)) :
    ∃ v : Fin r → ℤ,
          IsPrimitiveVec v ∧
          IsFaithfulCircleAction (circleSubgroup T v) ∧
          (∀ d : (G ⧸ H) → (G ⧸ H) → ℝ, IsGInvariantMetric H d →
            ∀ (t : ℝ) (x y : G ⧸ H),
              d (circleSubgroup T v t • x) (circleSubgroup T v t • y) = d x y) ∧
          HasNoFixedPoint H (circleSubgroup T v) := by
  obtain ⟨α, ⟨i0, hi0⟩, hα⟩ := orth_exists r s hs B
  let A : Fin m → Fin r → ℤ := fun k i => ∑ j, α j * W k j i
  have hA : ∀ k : Fin m, ∃ i : Fin r, A k i ≠ 0 := by
    intro k
    by_contra hc
    push Not at hc
    obtain ⟨N, -, hN⟩ := hW k
    let e : Fin r → ℤ := fun i => if i = i0 then 1 else 0
    have h1 := dot_mat α (W k) (intMatMulVec N e)
    rw [hN e] at h1
    have h2 : intDot α e = α i0 := by unfold intDot; simp [e]
    have h3 : intDot (fun i => ∑ j, α j * W k j i) (intMatMulVec N e) = 0 := by
      unfold intDot
      apply Finset.sum_eq_zero
      intro i _
      have := hc i
      simp only [A] at this
      show (∑ j, α j * W k j i) * _ = 0
      rw [this, zero_mul]
    rw [h2, h3] at h1
    exact hi0 h1
  obtain ⟨v, ⟨u, hu⟩, hv⟩ := avoid r m (by omega) A hA
  refine ⟨v, ⟨u, hu⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    unfold circleSubgroup
    rw [← T.map_add]
    congr 1
    funext i
    simp [add_mul]
  · intro t
    unfold circleSubgroup
    rw [T.ker_eq_int]
    constructor
    · intro h
      choose z hz using h
      refine ⟨∑ i, u i * z i, ?_⟩
      have hu' : ((∑ i, u i * v i : ℤ) : ℝ) = 1 := by
        have : ∑ i, u i * v i = 1 := hu
        exact_mod_cast this
      push_cast at hu' ⊢
      calc t = t * ∑ i, (u i : ℝ) * v i := by rw [hu', mul_one]
        _ = ∑ i, (u i : ℝ) * (t * v i) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = ∑ i, (u i : ℝ) * z i := by
          apply Finset.sum_congr rfl; intro i _; rw [hz i]
    · rintro ⟨z, rfl⟩ i
      exact ⟨z * v i, by push_cast; ring⟩
  · intro d hd t x y
    exact hd _ x y
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
    by_contra hc
    push Not at hc
    have hmem : ∀ t : ℝ, g⁻¹ * circleSubgroup T v t * g ∈ H := by
      intro t
      have := hc t
      rw [MulAction.Quotient.smul_mk] at this
      have := QuotientGroup.eq.1 this.symm
      simpa [mul_assoc] using this
    obtain ⟨k, d, c, hd, hdc⟩ := hfix v g hmem
    have h1 : d * intDot α (intMatMulVec (W k) v) = 0 := by
      unfold intDot
      rw [Finset.mul_sum]
      have : ∀ i, d * (α i * intMatMulVec (W k) v i) = α i * ∑ j, c j * B j i := by
        intro i; rw [← hdc i]; ring
      simp only [this, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have := hα j
      unfold intDot at this
      calc ∑ i, α i * (c j * B j i) = c j * ∑ i, α i * B j i := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = 0 := by rw [this, mul_zero]
    have h2 : intDot α (intMatMulVec (W k) v) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hd
      · exact h
    rw [dot_mat] at h2
    exact hv k h2

/-! ### Part 4 -/

theorem hop_even (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) (k : ℕ) (h : 2 * k < 2 * n) :
    hopfRotation n t x ⟨2 * k, h⟩ =
      Real.cos (2 * Real.pi * t) * x ⟨2 * k, h⟩ -
        Real.sin (2 * Real.pi * t) * x ⟨2 * k + 1, by omega⟩ := by
  unfold hopfRotation
  rw [dif_pos (by simp)]

theorem hop_odd (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) (k : ℕ) (h : 2 * k + 1 < 2 * n) :
    hopfRotation n t x ⟨2 * k + 1, h⟩ =
      Real.sin (2 * Real.pi * t) * x ⟨2 * k, by omega⟩ +
        Real.cos (2 * Real.pi * t) * x ⟨2 * k + 1, h⟩ := by
  unfold hopfRotation
  rw [dif_neg (by simp)]
  rfl

theorem range_pair (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), g i = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

theorem fin_pair (n : ℕ) (F : Fin (2 * n) → ℝ) :
    ∑ i, F i = ∑ k : Fin n, (F ⟨2 * k, by omega⟩ + F ⟨2 * k + 1, by omega⟩) := by
  let g : ℕ → ℝ := fun i => if h : i < 2 * n then F ⟨i, h⟩ else 0
  have h1 : ∑ i, F i = ∑ i ∈ Finset.range (2 * n), g i := by
    rw [← Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_congr rfl
    intro i _
    simp [g]
  have h2 : ∑ k : Fin n, (F ⟨2 * k, by omega⟩ + F ⟨2 * k + 1, by omega⟩) =
      ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (2 * k) + g (2 * k + 1))]
    apply Finset.sum_congr rfl
    intro k _
    simp only [g]
    rw [dif_pos (by omega), dif_pos (by omega)]
  rw [h1, h2, range_pair]

theorem hop_norm (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) :
    (∑ i : Fin (2 * n), (hopfRotation n t x i) ^ 2) = ∑ i : Fin (2 * n), (x i) ^ 2 := by
  rw [fin_pair, fin_pair]
  apply Finset.sum_congr rfl
  intro k _
  rw [hop_even, hop_odd]
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  linear_combination ((x ⟨2 * k, by omega⟩) ^ 2 + (x ⟨2 * k + 1, by omega⟩) ^ 2) * this

theorem hop_sub (n : ℕ) (t : ℝ) (x y : Fin (2 * n) → ℝ) (i : Fin (2 * n)) :
    hopfRotation n t x i - hopfRotation n t y i = hopfRotation n t (x - y) i := by
  unfold hopfRotation
  split_ifs <;> simp <;> ring

theorem fin_cases2 (n : ℕ) (P : Fin (2 * n) → Prop)
    (h0 : ∀ k (h : 2 * k < 2 * n), P ⟨2 * k, h⟩)
    (h1 : ∀ k (h : 2 * k + 1 < 2 * n), P ⟨2 * k + 1, h⟩) : ∀ i, P i := by
  rintro ⟨i, hi⟩
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact h0 k hi
  · exact h1 k hi

theorem part4 (n : ℕ) (_hn : 0 < n) :
      (∀ (t : ℝ) (x y : Fin (2 * n) → ℝ),
        euclidDistSq (hopfRotation n t x) (hopfRotation n t y) = euclidDistSq x y) ∧
      (∀ (t : ℝ) (x : Fin (2 * n) → ℝ),
        (∑ i : Fin (2 * n), (hopfRotation n t x i) ^ 2) = ∑ i : Fin (2 * n), (x i) ^ 2) ∧
      (∀ (x : Fin (2 * n) → ℝ), hopfRotation n 0 x = x) ∧
      (∀ (s t : ℝ) (x : Fin (2 * n) → ℝ),
        hopfRotation n (s + t) x = hopfRotation n s (hopfRotation n t x)) ∧
      (∀ (t : ℝ) (x : Fin (2 * n) → ℝ),
        hopfRotation n (t + 1) x = hopfRotation n t x) ∧
      (∀ (x : Fin (2 * n) → ℝ) (t : ℝ),
        (∑ i : Fin (2 * n), (x i) ^ 2 = 1) →
        hopfRotation n t x = x →
        ∃ z : ℤ, t = (z : ℝ)) := by
  refine ⟨?_, hop_norm n, ?_, ?_, ?_, ?_⟩
  · intro t x y
    unfold euclidDistSq
    simp only [hop_sub]
    rw [hop_norm]
    rfl
  · intro x
    funext i
    revert i
    apply fin_cases2
    · intro k h; rw [hop_even]; simp
    · intro k h; rw [hop_odd]; simp
  · intro s t x
    funext i
    revert i
    have hc : Real.cos (2 * Real.pi * (s + t)) =
        Real.cos (2 * Real.pi * s) * Real.cos (2 * Real.pi * t) -
          Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * t) := by
      rw [mul_add, Real.cos_add]
    have hs : Real.sin (2 * Real.pi * (s + t)) =
        Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * t) +
          Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * t) := by
      rw [mul_add, Real.sin_add]
    apply fin_cases2
    · intro k h; rw [hop_even, hop_even, hop_even, hop_odd, hc, hs]; ring
    · intro k h; rw [hop_odd, hop_odd, hop_odd, hop_even, hc, hs]; ring
  · intro t x
    have hc : Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t) := by
      rw [mul_add, mul_one, Real.cos_add_two_pi]
    have hs : Real.sin (2 * Real.pi * (t + 1)) = Real.sin (2 * Real.pi * t) := by
      rw [mul_add, mul_one, Real.sin_add_two_pi]
    unfold hopfRotation
    simp only [hc, hs]
  · intro x t hx hfix
    have hex : ∃ k : Fin n, x ⟨2 * k, by omega⟩ ^ 2 + x ⟨2 * k + 1, by omega⟩ ^ 2 ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [fin_pair] at hx
      simp [hc] at hx
    obtain ⟨k, hk⟩ := hex
    have e1 := congrFun hfix ⟨2 * k, by omega⟩
    have e2 := congrFun hfix ⟨2 * k + 1, by omega⟩
    rw [hop_even] at e1
    rw [hop_odd] at e2
    set a := x ⟨2 * k, by omega⟩
    set b := x ⟨2 * k + 1, by omega⟩
    set c := Real.cos (2 * Real.pi * t)
    set s := Real.sin (2 * Real.pi * t)
    have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hk)
    have key : ((c - 1) ^ 2 + s ^ 2) * (a ^ 2 + b ^ 2) = 0 := by
      have q1 : (c - 1) * a - s * b = 0 := by linarith
      have q2 : s * a + (c - 1) * b = 0 := by linarith
      linear_combination ((c - 1) * a - s * b) * q1 + (s * a + (c - 1) * b) * q2
    have h0 : (c - 1) ^ 2 + s ^ 2 = 0 := by
      rcases mul_eq_zero.1 key with h | h
      · exact h
      · linarith
    have hc1 : c = 1 := by nlinarith [sq_nonneg (c - 1), sq_nonneg s]
    obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).1 hc1
    refine ⟨z, ?_⟩
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have : (z : ℝ) * (2 * Real.pi) = t * (2 * Real.pi) := by rw [hz]; ring
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    exact (mul_right_cancel₀ h2 this).symm

theorem part5 (n : ℕ) (freq : Fin n → ℤ) :
    ∃ x : Fin (2 * n + 1) → ℝ,
        (∑ i : Fin (2 * n + 1), (x i) ^ 2 = 1) ∧
        ∀ t : ℝ, evenSphereRotation n freq t x = x := by
  refine ⟨fun i => if i = Fin.last (2 * n) then 1 else 0, ?_, ?_⟩
  · simp
  · intro t
    funext i
    unfold evenSphereRotation
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem solution' : type_of% @main :=
  ⟨orth_exists, avoid, part3, part4, part5⟩

end OMA.S_mo_141318

theorem OMA.solution : type_of% @OMA.S_mo_141318.main := OMA.S_mo_141318.solution'
