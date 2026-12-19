import OMAStatements.S_mo_251568
import Mathlib

/-! Both directions via an eigenbasis of `Xᵀ X`: the nuclear norm is attained by the polar
factor, and a feasible block matrix bounds every pairing with a contraction. -/

open Matrix Finset
open OMA.S_mo_251568

namespace Mo251568

variable {n m : ℕ}

lemma transpose_contraction (B : Mat n m) (hB : contraction n m B) (z : Fin n → ℝ) :
    ∑ j, (∑ i, B i j * z i)^2 ≤ ∑ i, (z i)^2 := by
  set w : Fin m → ℝ := fun j => ∑ i, B i j * z i with hw
  change ∑ j, (w j)^2 ≤ _
  have e : ∑ j, (w j)^2 = ∑ i, z i * ∑ j, B i j * w j := by
    calc ∑ j, (w j)^2 = ∑ j, ∑ i, (B i j * z i) * w j := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_mul, sq]
      _ = ∑ i, ∑ j, (B i j * z i) * w j := sum_comm
      _ = _ := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
  have cs := sum_mul_sq_le_sq_mul_sq univ z (fun i => ∑ j, B i j * w j)
  rw [← e] at cs
  have h2 : (∑ j, (w j)^2)^2 ≤ (∑ i, (z i)^2) * ∑ j, (w j)^2 :=
    cs.trans (mul_le_mul_of_nonneg_left (hB w) (sum_nonneg fun _ _ => sq_nonneg _))
  rcases (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (w j)).eq_or_lt with h | h
  · rw [← h]; exact sum_nonneg fun _ _ => sq_nonneg _
  · rw [sq] at h2
    exact le_of_mul_le_mul_right h2 h

lemma backward (X : Mat n m) (U : Mat n n) (V : Mat m m) (t : ℝ) (h : blockPSD n m X U V)
    (ht : ∑ i, U i i + ∑ j, V j j ≤ 2*t) : nuclearLe n m X t := by
  intro B hB
  obtain ⟨hU, -, hq⟩ := h
  have hpsd : (Matrix.of U).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      simpa using hU j i
    · have := hq x 0
      simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero, zero_mul] at this
      simpa [dotProduct, mulVec, mul_sum, mul_assoc] using this
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin n) (Fin n) ℝ, Matrix.of U = Cᴴ * C := by
    open scoped MatrixOrder in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
  have hUC : ∀ i i', U i i' = ∑ k, C k i * C k i' := by
    intro i i'
    have := congrFun (congrFun hC i) i'
    simpa [Matrix.mul_apply] using this
  have quad : ∀ b : Fin n → ℝ, ∑ i, ∑ i', b i * U i i' * b i' = ∑ k, (∑ i, C k i * b i)^2 := by
    intro b
    calc ∑ i, ∑ i', b i * U i i' * b i'
        = ∑ i, ∑ i', ∑ k, (C k i * b i) * (C k i' * b i') := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
          rw [hUC, mul_sum, sum_mul]
          exact sum_congr rfl fun k _ => by ring
      _ = ∑ i, ∑ k, ∑ i', (C k i * b i) * (C k i' * b i') :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ i', (C k i * b i) * (C k i' * b i') := sum_comm
      _ = _ := sum_congr rfl fun k _ => by rw [sq, sum_mul_sum]
  have tr : ∑ j, ∑ i, ∑ i', B i j * U i i' * B i' j ≤ ∑ i, U i i := by
    calc ∑ j, ∑ i, ∑ i', B i j * U i i' * B i' j
        = ∑ j, ∑ k, (∑ i, C k i * B i j)^2 := sum_congr rfl fun j _ => quad _
      _ = ∑ k, ∑ j, (∑ i, B i j * C k i)^2 := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
          congr 1
          exact sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ ∑ k, ∑ i, (C k i)^2 := sum_le_sum fun k _ => transpose_contraction B hB (C k)
      _ = ∑ i, U i i := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [hUC]
          exact sum_congr rfl fun k _ => sq _
  have each : ∀ j, 0 ≤ (∑ i, ∑ i', B i j * U i i' * B i' j) - 2 * (∑ i, X i j * B i j)
      + V j j := by
    intro j
    have := hq (fun i => -B i j) (Pi.single j 1)
    have e1 : ∑ i, ∑ i', -B i j * U i i' * -B i' j = ∑ i, ∑ i', B i j * U i i' * B i' j :=
      sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
    have e2 : ∑ i, ∑ j', -B i j * X i j' * (Pi.single j 1 : Fin m → ℝ) j'
        = -∑ i, X i j * B i j := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      simp [mul_comm]
    have e3 : ∑ i, ∑ j', (Pi.single j 1 : Fin m → ℝ) i * V i j' * (Pi.single j 1 : Fin m → ℝ) j'
        = V j j := by
      rw [sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      rw [sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [e1, e2, e3] at this
    linarith
  have tot := sum_nonneg fun j (_ : j ∈ univ) => each j
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at tot
  rw [sum_comm]
  linarith

lemma forward (X : Mat n m) (t : ℝ) (h : nuclearLe n m X t) :
    ∃ (U : Mat n n) (V : Mat m m), blockPSD n m X U V ∧ ∑ i, U i i + ∑ j, V j j ≤ 2*t := by
  set M : Matrix (Fin n) (Fin m) ℝ := Matrix.of X with hMdef
  have hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  set v : Fin m → Fin m → ℝ := fun k => ⇑(hH.eigenvectorBasis k) with hv
  set ev : Fin m → ℝ := hH.eigenvalues with hev
  have orth : ∀ k l, ∑ j, v k j * v l j = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun (Unitary.coe_star_mul_self hH.eigenvectorUnitary) k) l
    simpa [Matrix.mul_apply, Matrix.one_apply, hv] using this
  have compl : ∀ j j', ∑ k, v k j * v k j' = if j = j' then 1 else 0 := by
    intro j j'
    have := congrFun (congrFun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) j) j'
    simpa [Matrix.mul_apply, Matrix.one_apply, hv] using this
  set a : Fin m → Fin n → ℝ := fun k => M *ᵥ v k with ha
  have gram : ∀ k l, ∑ i, a k i * a l i = ev l * if k = l then 1 else 0 := by
    intro k l
    have h1 : a k ⬝ᵥ a l = v k ⬝ᵥ ((Mᴴ * M) *ᵥ v l) := by
      rw [← mulVec_mulVec, dotProduct_mulVec (v k), conjTranspose_eq_transpose_of_trivial,
        vecMul_transpose]
    have h2 : (Mᴴ * M) *ᵥ v l = ev l • v l := hH.mulVec_eigenvectorBasis l
    rw [h2, dotProduct_smul, smul_eq_mul] at h1
    rw [← orth k l]
    exact h1
  have ev0 : ∀ k, 0 ≤ ev k := by
    intro k
    have := gram k k
    rw [if_pos rfl, mul_one] at this
    rw [← this]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  set σ : Fin m → ℝ := fun k => Real.sqrt (ev k) with hσ
  set u : Fin m → Fin n → ℝ := fun k i => (σ k)⁻¹ * a k i with hu
  have σ0 : ∀ k, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have σsq : ∀ k, σ k * σ k = ev k := fun k => Real.mul_self_sqrt (ev0 k)
  have au : ∀ k i, a k i = σ k * u k i := by
    intro k i
    by_cases hk : σ k = 0
    · have e0 : ev k = 0 := by rw [← σsq, hk, mul_zero]
      have := gram k k
      rw [e0, zero_mul] at this
      have z := (sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a k i)).1 this i
        (mem_univ _)
      rw [mul_self_eq_zero.1 z, hk, zero_mul]
    · simp only [hu]
      rw [mul_inv_cancel_left₀ hk]
  have uorth : ∀ k l, k ≠ l → ∑ i, u k i * u l i = 0 := by
    intro k l hkl
    have : ∑ i, u k i * u l i = (σ k)⁻¹ * (σ l)⁻¹ * ∑ i, a k i * a l i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [hu]; ring
    rw [this, gram, if_neg hkl, mul_zero, mul_zero]
  have unorm : ∀ k, ∑ i, u k i * u k i ≤ 1 ∧ σ k * ∑ i, u k i * u k i = σ k := by
    intro k
    have : ∑ i, u k i * u k i = (σ k)⁻¹ * (σ k)⁻¹ * (σ k * σ k) := by
      rw [σsq]
      have g := gram k k
      rw [if_pos rfl, mul_one] at g
      rw [← g, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [hu]; ring
    by_cases hk : σ k = 0
    · rw [this, hk]; simp
    · have one : ∑ i, u k i * u k i = 1 := by rw [this]; field_simp
      rw [one]; simp
  have Xdec : ∀ i j, X i j = ∑ k, σ k * u k i * v k j := by
    intro i j
    calc X i j = ∑ j', X i j' * ∑ k, v k j' * v k j := by
          simp [compl]
      _ = ∑ k, (∑ j', X i j' * v k j') * v k j := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_congr rfl fun j' _ => by ring
      _ = _ := by
          refine sum_congr rfl fun k _ => ?_
          rw [← au]
          rfl
  have bil : ∀ {p q : ℕ} (f : Fin m → Fin p → ℝ) (g : Fin m → Fin q → ℝ) (c : Fin m → ℝ)
      (x : Fin p → ℝ) (y : Fin q → ℝ),
      ∑ i, ∑ j, x i * (∑ k, c k * f k i * g k j) * y j
        = ∑ k, c k * (∑ i, f k i * x i) * (∑ j, g k j * y j) := by
    intro p q f g c x y
    calc ∑ i, ∑ j, x i * (∑ k, c k * f k i * g k j) * y j
        = ∑ i, ∑ j, ∑ k, c k * (f k i * x i) * (g k j * y j) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun k _ => by ring
      _ = ∑ i, ∑ k, ∑ j, c k * (f k i * x i) * (g k j * y j) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ j, c k * (f k i * x i) * (g k j * y j) := sum_comm
      _ = _ := by
          refine sum_congr rfl fun k _ => ?_
          rw [mul_assoc, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          simp only [mul_sum]
          exact sum_congr rfl fun j _ => by ring
  refine ⟨fun i i' => ∑ k, σ k * u k i * u k i', fun j j' => ∑ k, σ k * v k j * v k j',
    ⟨fun i j => sum_congr rfl fun k _ => by ring, fun i j => sum_congr rfl fun k _ => by ring,
      fun x y => ?_⟩, ?_⟩
  · have hx : ∑ i, ∑ j, x i * X i j * y j
        = ∑ k, σ k * (∑ i, u k i * x i) * (∑ j, v k j * y j) := by
      simp only [Xdec]
      exact bil u v σ x y
    rw [bil u u σ x x, bil v v σ y y, hx, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_nonneg fun k _ => ?_
    have := mul_nonneg (σ0 k) (sq_nonneg ((∑ i, u k i * x i) + ∑ j, v k j * y j))
    linear_combination this
  · have trV : ∑ j, ∑ k, σ k * v k j * v k j = ∑ k, σ k := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simp only [mul_assoc, ← mul_sum]
      rw [orth, if_pos rfl, mul_one]
    have trU : ∑ i, ∑ k, σ k * u k i * u k i = ∑ k, σ k := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simp only [mul_assoc, ← mul_sum]
      exact (unorm k).2
    set B : Mat n m := fun i j => ∑ k, u k i * v k j with hB
    have contr : contraction n m B := by
      intro y
      set c : Fin m → ℝ := fun k => ∑ j, v k j * y j with hc
      have e1 : ∀ i, ∑ j, B i j * y j = ∑ k, c k * u k i := by
        intro i
        simp only [hB, hc, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
      have e2 : ∑ i, (∑ k, c k * u k i)^2 = ∑ k, (c k)^2 * ∑ i, u k i * u k i := by
        calc ∑ i, (∑ k, c k * u k i)^2
            = ∑ i, ∑ k, ∑ l, (c k * c l) * (u k i * u l i) := by
              refine sum_congr rfl fun i _ => ?_
              rw [sq, sum_mul_sum]
              exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
          _ = ∑ k, ∑ l, (c k * c l) * ∑ i, u k i * u l i := by
              rw [sum_comm]
              refine sum_congr rfl fun k _ => ?_
              rw [sum_comm]
              exact sum_congr rfl fun l _ => (mul_sum _ _ _).symm
          _ = _ := by
              refine sum_congr rfl fun k _ => ?_
              rw [sum_eq_single k (fun l _ hl => by rw [uorth k l hl.symm, mul_zero]) (by simp),
                sq]
      have par : ∑ k, (c k)^2 = ∑ j, (y j)^2 := by
        have := bil v v (fun _ => 1) y y
        simp only [one_mul, compl] at this
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
          if_true] at this
        simp only [sq, hc]
        exact this.symm
      simp only [e1]
      rw [e2, ← par]
      exact sum_le_sum fun k _ => mul_le_of_le_one_right (sq_nonneg _) (unorm k).1
    have pair : ∑ i, ∑ j, X i j * B i j = ∑ k, σ k := by
      have : ∀ i j, X i j * B i j = ∑ k, u k i * (X i j * v k j) := by
        intro i j
        simp only [hB, mul_sum]
        exact sum_congr rfl fun k _ => by ring
      simp only [this]
      calc ∑ i, ∑ j, ∑ k, u k i * (X i j * v k j)
          = ∑ i, ∑ k, ∑ j, u k i * (X i j * v k j) := sum_congr rfl fun i _ => sum_comm
        _ = ∑ k, ∑ i, ∑ j, u k i * (X i j * v k j) := sum_comm
        _ = ∑ k, σ k := by
            refine sum_congr rfl fun k _ => ?_
            rw [← (unorm k).2, mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [← mul_sum]
            change u k i * a k i = _
            rw [au]; ring
    have := h B contr
    rw [pair] at this
    rw [trU, trV]
    linarith

end Mo251568

theorem OMA.solution : type_of% @OMA.S_mo_251568.main := by
  intro n m s t _
  constructor
  · rintro ⟨X, hm, hn⟩
    obtain ⟨U, V, h1, h2⟩ := Mo251568.forward X t hn
    exact ⟨X, U, V, hm, h1, h2⟩
  · rintro ⟨X, U, V, hm, h1, h2⟩
    exact ⟨X, hm, Mo251568.backward X U V t h1 h2⟩
