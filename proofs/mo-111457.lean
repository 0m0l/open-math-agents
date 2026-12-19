import OMAStatements.S_mo_111457

open OMA.S_mo_111457
open Polynomial WeierstrassCurve

namespace OMA.P_mo_111457

def W : WeierstrassCurve ℤ := ⟨1, 0, 0, 4, 1⟩
def V : WeierstrassCurve ℤ := ⟨1, 0, 0, -1, 0⟩

lemma wd : W.Δ = -4225 := by decide
lemma vd : V.Δ = 65 := by decide
lemma wc : W.c₄ = -191 := by decide

lemma minimal (A : WeierstrassCurve ℤ) (hA : A.Δ = -4225 ∨ A.Δ = 65) :
    GlobalMinimal A := by
  intro B C h
  have he := congrArg (fun Z : WeierstrassCurve ℚ => Z.Δ) h
  change (C • A.baseChange ℚ).Δ = (B.baseChange ℚ).Δ at he
  rw [variableChange_Δ] at he
  change (↑(C.u⁻¹) : ℚ) ^ 12 * (A.map (algebraMap ℤ ℚ)).Δ =
    (B.map (algebraMap ℤ ℚ)).Δ at he
  simp only [map_Δ] at he
  let r : ℚ := ↑(C.u⁻¹)
  change r ^ 12 * (A.Δ : ℚ) = (B.Δ : ℚ) at he
  have ha : (A.Δ : ℚ) ≠ 0 := by rcases hA with hA | hA <;> simp [hA]
  have hr : r ^ 12 = (B.Δ : ℚ) / (A.Δ : ℚ) := (eq_div_iff ha).2 he
  have hd := Rat.den_dvd B.Δ A.Δ
  rw [← Rat.intCast_div_eq_divInt, ← hr, Rat.den_pow] at hd
  have hn : r.den ^ 12 ∣ A.Δ.natAbs := by
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  have hab : 0 < A.Δ.natAbs ∧ A.Δ.natAbs ≤ 4225 := by
    rcases hA with hA | hA <;> norm_num [hA]
  have hle : r.den ^ 12 ≤ 4225 := (Nat.le_of_dvd hab.1 hn).trans hab.2
  have hh : r.den < 3 := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_left hh 12
    norm_num at hh'
    omega
  have hpos := r.pos
  have hden : r.den = 1 := by
    interval_cases hrd : r.den <;> first | rfl | omega | (rw [hrd] at hn; rcases hA with hA | hA <;> norm_num [hA] at hn)
  rw [← Rat.coe_int_num_of_den_eq_one hden] at he
  refine ⟨r.num ^ 12, ?_⟩
  exact_mod_cast (show (B.Δ : ℚ) = (A.Δ : ℚ) * (r.num : ℚ) ^ 12 by linarith)

noncomputable def P : ℚ[X] := C (1/4) * X ^ 2 + C 1
noncomputable def Q : ℚ[X] := X + C (1/4)
noncomputable def F : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) P /
  algebraMap ℚ[X] (RatFunc ℚ) Q

lemma qm : Q.Monic := monic_X_add_C _
lemma qn : Q ≠ 0 := qm.ne_zero

lemma cp : IsCoprime Q P := by
  refine ⟨C (4/65) - C (16/65) * X, C (64/65), ?_⟩
  unfold Q P
  calc
    _ = (C (4/65 : ℚ) - C (16/65) * C (1/4)) * X +
        (C (64/65) * C (1/4) - C (16/65)) * X^2 +
        (C (4/65) * C (1/4) + C (64/65)) := by simp only [map_one]; ring
    _ = 1 := by
      rw [← map_mul, ← map_sub, ← map_mul, ← map_sub, ← map_mul, ← map_add]
      norm_num

lemma cross : F.num * Q = P * F.denom :=
  (RatFunc.num_mul_eq_mul_denom_iff qn).2 rfl

lemma fd : F.denom = Q := by
  have h₁ : F.denom ∣ Q := RatFunc.denom_div_dvd P Q
  have h₂ : Q ∣ F.denom := cp.dvd_of_dvd_mul_left
    (cross ▸ dvd_mul_left Q F.num)
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom F) qm
    (associated_of_dvd_dvd h₁ h₂)

lemma fn : F.num = P := by
  have h := cross
  rw [fd] at h
  exact mul_right_cancel₀ qn h

lemma pd : P.natDegree = 2 := by
  rw [P, natDegree_add_C, natDegree_C_mul_X_pow _ _ (by norm_num)]

lemma qd : Q.natDegree = 1 := by simp [Q]

noncomputable def phi : CyclicIsogeny W V 2 where
  xMap := F
  multiplier := 2
  multiplier_ne_zero := by norm_num
  degree := by rw [fn, pd]
  pole_at_infinity := by rw [fn, fd, pd, qd]
  equation := by
    have hq : algebraMap ℚ[X] (RatFunc ℚ) Q ≠ 0 := RatFunc.algebraMap_ne_zero qn
    simp only [Q, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      map_div₀, map_one, map_ofNat] at hq
    unfold rationalDerivative
    rw [fn, fd]
    simp [F, P, Q, completedSquare, W, V, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_pow, map_div₀]
    norm_num at hq
    have h4 : 4 * (RatFunc.X : RatFunc ℚ) + 1 ≠ 0 := by
      intro h
      apply hq
      linear_combination h / 4
    have h4' : 1 + (RatFunc.X : RatFunc ℚ) * 4 ≠ 0 := by
      simpa [add_comm, mul_comm] using h4
    field_simp [hq, h4, h4']
    <;> ring

lemma kernel : RationalKernel phi := by
  intro x y hy hx
  change F.denom.eval₂ _ x = 0 at hx
  rw [fd] at hx
  simp [Q, map_div₀] at hx
  have he : x = -(1/4 : AlgebraicClosure ℚ) := by linear_combination hx
  have hy' : y ^ 2 = 0 := by
    rw [he] at hy
    norm_num [completedSquare, W, WeierstrassCurve.baseChange, WeierstrassCurve.map] at hy
    simp [hy]
  have hy0 : y = 0 := by simpa using hy'
  refine ⟨-1/4, 0, ?_, ?_⟩
  · simp [he, map_div₀, div_eq_mul_inv]
  · simp [hy0]

end OMA.P_mo_111457

open OMA.P_mo_111457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111457.main) := by
  intro h
  have eW : (W.baseChange ℚ).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, wd]
    norm_num
  have eV : (V.baseChange ℚ).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, vd]
    norm_num
  have hs : Semistable W := by
    intro p hp
    rw [wd, wc]
    by_contra! hh
    have hg := Int.dvd_gcd hh.1 hh.2
    norm_num at hg
    have hp' : p = 1 := by exact_mod_cast hg
    exact hp.ne_one hp'
  have hc := (h W V 2 eW eV (minimal W (Or.inl wd)) (minimal V (Or.inr vd))
    hs (by decide) phi).2 kernel
  norm_num [phi] at hc
