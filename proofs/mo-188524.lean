import OMAStatements.S_mo_188524
import Mathlib

-- Problem: mo-188524
-- Upstream: https://mathoverflow.net/questions/188524
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_188524
open Matrix OMA.S_mo_188524 Polynomial

noncomputable def J (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,-1,-t; 0,0,-t,-2*t^2; 2,-1/t,0,0; -1/t,1/t^2,0,0]

def H : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,0,1,0; 0,0,0,1; -1,0,0,0; 0,-1,0,0]

theorem quad {t : ℝ} (ht : Transcendental ℤ t) (a b c : ℤ)
    (h : (a : ℝ) + b*t + c*t^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hp : C a * X^0 + C b * X^1 + C c * X^2 = (0 : ℤ[X]) := by
    apply transcendental_iff_injective.mp ht
    simpa using h
  have f := fun n => congrArg (fun p : ℤ[X] => p.coeff n) hp
  exact ⟨by simpa only [coeff_add, coeff_C_mul_X_pow, coeff_zero, if_true,
    show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, if_false, add_zero] using f 0,
    by have := f 1; simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at this; norm_num at this; exact this,
    by have := f 2; simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at this; norm_num at this; exact this⟩

theorem jsq {t : ℝ} (ht : t ≠ 0) : complexStructure (J t) := by
  unfold complexStructure
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_succ, J, one_apply] <;>
    field_simp <;> ring

theorem intertwine (t : ℝ) :
    (- (J t)ᵀ) * H.map (fun z => (z : ℝ)) = H.map (fun z => (z : ℝ)) * J t := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_succ, J, H]

theorem pol {t : ℝ} (ht : t ≠ 0) : polarizable (J t) := by
  refine ⟨H, by ext i j; fin_cases i <;> fin_cases j <;> norm_num [H], ?_, ?_⟩
  · have e := intertwine t
    rw [neg_mul, neg_eq_iff_eq_neg] at e
    rw [e, neg_mul, Matrix.mul_assoc, show J t * J t = -1 from jsq ht]
    simp
  intro x hx
  have e : dotProduct x ((H.map (fun z => (z : ℝ)) * J t) *ᵥ x) =
      x 0 ^ 2 + (x 0 - x 1 / t)^2 + (x 2 + t * x 3)^2 + (t * x 3)^2 := by
    norm_num [dotProduct, mulVec, mul_apply, Fin.sum_univ_succ, H, J]
    rw [show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) from rfl]
    ring
  rw [e]
  by_contra! h
  have f : ∀ a b c d : ℝ, a^2 + b^2 + c^2 + d^2 ≤ 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d he
    have := sq_nonneg a
    have := sq_nonneg b
    have := sq_nonneg c
    have := sq_nonneg d
    constructor <;> [nlinarith; constructor <;> [nlinarith; constructor <;> nlinarith]]
  obtain ⟨a,b,c,d⟩ := f _ _ _ _ h
  simp [a, ht] at b d
  simp [d] at c
  apply hx
  funext i
  fin_cases i <;> simp [a,b,c,d]

def minor (U : Matrix (Fin 2) (Fin 4) ℤ) (i j : Fin 4) :=
  U 0 i * U 1 j - U 1 i * U 0 j

theorem vanish {t : ℝ} (ht : Transcendental ℤ t)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hk : complexStructure K)
    (U : Matrix (Fin 2) (Fin 4) ℤ)
    (hu : U.map (fun z => (z : ℝ)) * J t = K * U.map (fun z => (z : ℝ))) :
    U = 0 := by
  let V := U.map (fun z => (z : ℝ))
  have h0 := Matrix.ext_iff.mpr hk 0 0
  have h1 := Matrix.ext_iff.mpr hk 0 1
  norm_num [mul_apply, Fin.sum_univ_succ, one_apply] at h0 h1
  have hn : K 0 1 ≠ 0 := by intro h; rw [h] at h0; nlinarith
  have tr : K 1 1 = - K 0 0 := by
    apply mul_left_cancel₀ hn
    linarith
  have form (i j : Fin 4) :
      ∑ k, (minor U i k : ℝ) * J t k j =
      V 0 i * (K 1 0 * V 0 j + K 1 1 * V 1 j) -
      V 1 i * (K 0 0 * V 0 j + K 0 1 * V 1 j) := by
    have e (r : Fin 2) : ∑ k, V r k * J t k j =
        K r 0 * V 0 j + K r 1 * V 1 j := by
      simpa [mul_apply, Fin.sum_univ_succ, V] using Matrix.ext_iff.mpr hu r j
    rw [← e 1, ← e 0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [minor, V]
    ring
  have symm (i j : Fin 4) :
      ∑ k, (minor U i k : ℝ) * J t k j = ∑ k, (minor U j k : ℝ) * J t k i := by
    rw [form, form, tr]
    ring
  have p := symm 2 3
  have q := symm 0 3
  simp only [Fin.sum_univ_four,
    show J t 0 3 = -t from rfl, show J t 1 3 = -2*t^2 from rfl,
    show J t 2 3 = 0 from rfl, show J t 3 3 = 0 from rfl,
    show J t 0 2 = -1 from rfl, show J t 1 2 = -t from rfl,
    show J t 2 2 = 0 from rfl, show J t 3 2 = 0 from rfl,
    show J t 0 0 = 0 from rfl, show J t 1 0 = 0 from rfl,
    show J t 2 0 = 2 from rfl, show J t 3 0 = -1/t from rfl] at p q
  norm_num [minor] at p q
  obtain ⟨a,b,c⟩ := quad ht (-minor U 0 3) (minor U 0 2 - minor U 1 3)
    (2 * minor U 1 2) (by simp [minor]; linarith only [p])
  obtain ⟨d,_,e⟩ := quad ht (-minor U 2 3) 0 (minor U 0 1)
    (by simp [minor]; linarith only [q])
  have pl : minor U 0 1 * minor U 2 3 - minor U 0 2 * minor U 1 3 +
      minor U 0 3 * minor U 1 2 = 0 := by unfold minor; ring
  have a' : minor U 0 3 = 0 := by omega
  have b' : minor U 0 2 = minor U 1 3 := by omega
  have c' : minor U 1 2 = 0 := by omega
  have d' : minor U 2 3 = 0 := by omega
  rw [b', a', e] at pl
  have f : minor U 1 3 = 0 := by nlinarith only [pl]
  have g : minor U 0 2 = 0 := b'.trans f
  have z (i j : Fin 4) : minor U i j = 0 := by
    have flip (r s : Fin 4) : minor U r s = -minor U s r := by unfold minor; ring
    have diag (r : Fin 4) : minor U r r = 0 := by unfold minor; ring
    fin_cases i <;> fin_cases j <;> first
      | exact diag _
      | assumption
      | rw [flip, neg_eq_zero]; assumption
  have zz (i : Fin 4) : V 0 i = 0 ∧ V 1 i = 0 := by
    have r := form i i
    simp only [z, Int.cast_zero, zero_mul, Finset.sum_const_zero, tr] at r
    have w : (V 0 i)^2 + (K 0 0 * V 0 i + K 0 1 * V 1 i)^2 = 0 := by
      linear_combination K 0 1 * r + (V 0 i)^2 * h0
    have u : V 0 i = 0 := by nlinarith only [w, sq_nonneg (K 0 0 * V 0 i + K 0 1 * V 1 i)]
    simp [u, hn] at w
    exact ⟨u,w⟩
  ext i j
  have v := zz j
  simp [V] at v
  fin_cases i
  · exact v.1
  · exact v.2

end OMA.Aux_mo_188524

open Matrix OMA.S_mo_188524 OMA.Aux_mo_188524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188524.main) := by
  intro h
  let t := liouvilleNumber 2
  have ht : Transcendental ℤ t := transcendental_liouvilleNumber (by decide)
  have hn : t ≠ 0 := by
    intro e
    have := quad ht 0 1 0 (by simp [e])
    norm_num at this
  obtain ⟨K,L,hk,_,S,T,st,_,eqn,_⟩ := h (J t) (jsq hn) (pol hn)
  let X : Matrix (Fin 2) (Fin 4) ℤ := of fun i j =>
    S (.inl (.inl i)) (.inl j)
  let Y : Matrix (Fin 2) (Fin 4) ℤ := of fun i j =>
    S (.inl (.inl i)) (.inr j)
  have hx : X = 0 := by
    apply vanish ht K hk
    ext i j
    simpa [mul_apply, doubled, Fintype.sum_sum_type, X] using
      Matrix.ext_iff.mpr eqn (.inl (.inl i)) (.inl j)
  have hy : Y.map (fun z => (z : ℝ)) * (-(J t)ᵀ) = K * Y.map (fun z => (z : ℝ)) := by
    ext i j
    simpa [mul_apply, doubled, Fintype.sum_sum_type, Y] using
      Matrix.ext_iff.mpr eqn (.inl (.inl i)) (.inr j)
  have hz : Y * H = 0 := by
    apply vanish ht K hk
    change (Y * H).map (Int.castRingHom ℝ) * J t = K * (Y * H).map (Int.castRingHom ℝ)
    rw [Matrix.map_mul]
    simp only [Int.coe_castRingHom]
    rw [Matrix.mul_assoc, ← intertwine, ← Matrix.mul_assoc, hy, Matrix.mul_assoc]
  have hh : H * H = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H, mul_apply, Fin.sum_univ_succ, one_apply]
  have yy := congrArg (fun M => M * H) hz
  simp [Matrix.mul_assoc, hh] at yy
  have row (j : Fin 4 ⊕ Fin 4) : S (.inl (.inl 0)) j = 0 := by
    cases j with
    | inl j => exact Matrix.ext_iff.mpr hx 0 j
    | inr j => exact Matrix.ext_iff.mpr yy 0 j
  have bad := Matrix.ext_iff.mpr st (.inl (.inl 0)) (.inl (.inl 0))
  simp [mul_apply, row] at bad
