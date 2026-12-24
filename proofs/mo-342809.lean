import OMAStatements.S_mo_342809
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212D

lemma core {k R G : Type} [Field k] [Ring R] [Algebra k R] (h2 : (2 : k) ≠ 0)
    (S A r : R) (f : G → R) (hS : S * S = S) (hA : A * A = A) (hSA : S * A = 0) (hAS : A * S = 0)
    (hr : r * r = 1) (hrS : S * r = r * S) (hrA : A * r = r * A)
    (hfS : ∀ g, S * f g = f g * S) (hfA : ∀ g, A * f g = f g * A) :
    S * S = S ∧ A * A = A ∧ (1 - S - A) * (1 - S - A) = 1 - S - A ∧
    S * A = 0 ∧ A * S = 0 ∧ S * (1 - S - A) = 0 ∧ (1 - S - A) * S = 0 ∧
    A * (1 - S - A) = 0 ∧ (1 - S - A) * A = 0 ∧ S + A + (1 - S - A) = 1 ∧
    (∀ g, (1 - S - A) * f g = f g * (1 - S - A)) ∧
    (2 : k)⁻¹ • ((1 + r) * (1 - S - A)) + (2 : k)⁻¹ • ((1 - r) * (1 - S - A)) = 1 - S - A ∧
    (2 : k)⁻¹ • ((1 + r) * (1 - S - A)) * ((2 : k)⁻¹ • ((1 + r) * (1 - S - A))) =
      (2 : k)⁻¹ • ((1 + r) * (1 - S - A)) ∧
    (2 : k)⁻¹ • ((1 - r) * (1 - S - A)) * ((2 : k)⁻¹ • ((1 - r) * (1 - S - A))) =
      (2 : k)⁻¹ • ((1 - r) * (1 - S - A)) ∧
    (2 : k)⁻¹ • ((1 + r) * (1 - S - A)) * ((2 : k)⁻¹ • ((1 - r) * (1 - S - A))) = 0 ∧
    (2 : k)⁻¹ • ((1 - r) * (1 - S - A)) * ((2 : k)⁻¹ • ((1 + r) * (1 - S - A))) = 0 := by
  set M := 1 - S - A with hM
  have hMM : M * M = M := by
    simp only [hM, mul_sub, sub_mul, one_mul, mul_one, hS, hA, hSA, hAS]; abel
  have hMr : M * r = r * M := by
    simp only [hM, mul_sub, sub_mul, one_mul, mul_one, hrS, hrA]
  have comm : ∀ a b : R, M * a = a * M → M * b = b * M → (a * M) * (b * M) = (a * b) * M := by
    intro a b ha hb
    rw [mul_assoc, ← mul_assoc M, hb, mul_assoc, hMM, ← mul_assoc]
  have hp : (1 + r) * (1 + r) = (2 : k) • (1 + r) := by
    rw [two_smul]; simp only [add_mul, mul_add, one_mul, mul_one, hr]; abel
  have hm : (1 - r) * (1 - r) = (2 : k) • (1 - r) := by
    rw [two_smul]; simp only [sub_mul, mul_sub, one_mul, mul_one, hr]; abel
  have hpm : (1 + r) * (1 - r) = 0 := by
    simp only [add_mul, mul_sub, one_mul, mul_one, hr]; abel
  have hmp : (1 - r) * (1 + r) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, hr]; abel
  have c1 : M * (1 + r) = (1 + r) * M := by simp only [mul_add, add_mul, hMr, mul_one, one_mul]
  have c2 : M * (1 - r) = (1 - r) * M := by simp only [mul_sub, sub_mul, hMr, mul_one, one_mul]
  have h2i : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  refine ⟨hS, hA, hMM, hSA, hAS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hM, mul_sub, mul_one, hS, hSA]; abel
  · simp only [hM, sub_mul, one_mul, hS, hAS]; abel
  · simp only [hM, mul_sub, mul_one, hA, hAS]; abel
  · simp only [hM, sub_mul, one_mul, hA, hSA]; abel
  · simp only [hM]; abel
  · intro g
    simp only [hM, mul_sub, sub_mul, one_mul, mul_one, hfS, hfA]
  · rw [← smul_add, ← add_mul]
    have : (1 + r + (1 - r) : R) = (2 : k) • (1 : R) := by rw [two_smul]; abel
    rw [this, smul_mul_assoc, one_mul, smul_smul, h2i, one_smul]
  · rw [smul_mul_smul_comm, comm _ _ c1 c1, hp, smul_mul_assoc, smul_smul, mul_assoc, h2i, mul_one]
  · rw [smul_mul_smul_comm, comm _ _ c2 c2, hm, smul_mul_assoc, smul_smul, mul_assoc, h2i, mul_one]
  · rw [smul_mul_smul_comm, comm _ _ c1 c2, hpm, zero_mul, smul_zero]
  · rw [smul_mul_smul_comm, comm _ _ c2 c1, hmp, zero_mul, smul_zero]

section
variable {k W : Type} [Field k] [AddCommGroup W] [Module k W]
  (ρ : Equiv.Perm (Fin 3) →* Module.End k W)

def sg (σ : Equiv.Perm (Fin 3)) : k := ((Equiv.Perm.sign σ : ℤ) : k)

lemma sg_mul (a b : Equiv.Perm (Fin 3)) : (sg (a * b) : k) = sg a * sg b := by
  simp [sg, Equiv.Perm.sign_mul]

lemma sg_sq (a : Equiv.Perm (Fin 3)) : (sg a : k) * sg a = 1 := by
  rw [← sg_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;>
    simp [sg, Equiv.Perm.sign_mul, h]

lemma sg_sum : ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) = 0 := by
  have : ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ)) = 0 := by decide
  unfold sg
  rw [← Int.cast_sum, this, Int.cast_zero]

lemma card6 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl

lemma X_left (τ : Equiv.Perm (Fin 3)) :
    ρ τ * ∑ σ : Equiv.Perm (Fin 3), ρ σ = ∑ σ : Equiv.Perm (Fin 3), ρ σ := by
  rw [Finset.mul_sum]; simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

lemma X_right (τ : Equiv.Perm (Fin 3)) :
    (∑ σ : Equiv.Perm (Fin 3), ρ σ) * ρ τ = ∑ σ : Equiv.Perm (Fin 3), ρ σ := by
  rw [Finset.sum_mul]; simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)

lemma Y_left' (τ : Equiv.Perm (Fin 3)) :
    (sg τ : k) • (ρ τ * ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ) =
      ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ := by
  rw [Finset.mul_sum, Finset.smul_sum]
  simp_rw [mul_smul_comm, ← map_mul, smul_smul, ← sg_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

lemma Y_right' (τ : Equiv.Perm (Fin 3)) :
    (sg τ : k) • ((∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ) * ρ τ) =
      ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ := by
  rw [Finset.sum_mul, Finset.smul_sum]
  simp_rw [smul_mul_assoc, ← map_mul, smul_smul, mul_comm (sg τ : k), ← sg_mul]
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)

lemma unsmul (τ : Equiv.Perm (Fin 3)) {a b : Module.End k W} (h : (sg τ : k) • a = b) :
    a = (sg τ : k) • b := by
  rw [← h, smul_smul, sg_sq, one_smul]

lemma Y_left (τ : Equiv.Perm (Fin 3)) :
    ρ τ * ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ =
      (sg τ : k) • ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ := unsmul τ (Y_left' ρ τ)

lemma Y_right (τ : Equiv.Perm (Fin 3)) :
    (∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ) * ρ τ =
      (sg τ : k) • ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ := unsmul τ (Y_right' ρ τ)

lemma XX : (∑ σ : Equiv.Perm (Fin 3), ρ σ) * (∑ σ : Equiv.Perm (Fin 3), ρ σ) =
    (6 : k) • ∑ σ : Equiv.Perm (Fin 3), ρ σ := by
  rw [Finset.mul_sum]; simp_rw [X_right]
  rw [Finset.sum_const, card6, ← Nat.cast_smul_eq_nsmul k]; norm_num

lemma YY : (∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ) *
    (∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ) =
    (6 : k) • ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ := by
  rw [Finset.mul_sum]; simp_rw [mul_smul_comm, Y_right, smul_smul, sg_sq, one_smul]
  rw [Finset.sum_const, card6, ← Nat.cast_smul_eq_nsmul k]; norm_num

lemma XY : (∑ σ : Equiv.Perm (Fin 3), ρ σ) * (∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ) = 0 := by
  rw [Finset.mul_sum]; simp_rw [mul_smul_comm, X_right]
  rw [← Finset.sum_smul, sg_sum, zero_smul]

lemma YX : (∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ) * (∑ σ : Equiv.Perm (Fin 3), ρ σ) = 0 := by
  rw [Finset.sum_mul]; simp_rw [smul_mul_assoc, X_left]
  rw [← Finset.sum_smul, sg_sum, zero_smul]

end

theorem sol : type_of% @OMA.S_mo_342809.main := by
  intro k W _ _ _ h6 ρ
  have h2 : (2 : k) ≠ 0 := by
    intro h; apply h6; rw [show (6 : k) = 2 * 3 by norm_num, h, zero_mul]
  have h6i : (6 : k)⁻¹ * 6 = 1 := inv_mul_cancel₀ h6
  have idem : ∀ Z : Module.End k W, Z * Z = (6 : k) • Z →
      ((6 : k)⁻¹ • Z) * ((6 : k)⁻¹ • Z) = (6 : k)⁻¹ • Z := by
    intro Z hZ
    rw [smul_mul_smul_comm, hZ, smul_smul, mul_assoc, h6i, mul_one]
  have orth : ∀ Z Z' : Module.End k W, Z * Z' = 0 →
      ((6 : k)⁻¹ • Z) * ((6 : k)⁻¹ • Z') = 0 := by
    intro Z Z' hZ
    rw [smul_mul_smul_comm, hZ, smul_zero]
  have hr : ρ (Equiv.swap 0 1) * ρ (Equiv.swap 0 1) = 1 := by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have cS : ∀ τ, ((6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), ρ σ) * ρ τ =
      ρ τ * ((6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), ρ σ) := by
    intro τ; rw [smul_mul_assoc, mul_smul_comm, X_right, X_left]
  have cA : ∀ τ, ((6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ) * ρ τ =
      ρ τ * ((6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), (sg σ : k) • ρ σ) := by
    intro τ; rw [smul_mul_assoc, mul_smul_comm, Y_right, Y_left]
  exact core h2 _ _ _ (fun σ => ρ σ) (idem _ (XX ρ)) (idem _ (YY ρ)) (orth _ _ (XY ρ))
    (orth _ _ (YX ρ)) hr (cS _) (cA _) cS cA

end OMA.X212D

theorem OMA.solution : type_of% @OMA.S_mo_342809.main := OMA.X212D.sol
