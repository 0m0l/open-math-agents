import OMAStatements.S_mo_500059
import Mathlib

open OMA.S_mo_500059
open scoped Matrix

namespace OMAMo500059Proof

/-! ### Part 1: Bar-invariance of `klC w = v^{-len w} ∑_{x ≤ w} T_x` in `H(W(C_2))` -/

private lemma vPow_mul (a b : ℤ) : vPow a * vPow b = vPow (a + b) := by
  unfold vPow
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

private lemma vPow_zero : vPow 0 = (1 : LPoly) := rfl

private lemma vPow_neg_mul (a : ℤ) : vPow (-a) * vPow a = 1 := by
  rw [vPow_mul, neg_add_cancel, vPow_zero]

private lemma vPow_mul_neg (a : ℤ) : vPow a * vPow (-a) = 1 := by
  rw [vPow_mul, add_neg_cancel, vPow_zero]

private lemma barL_single (n c : ℤ) :
    barL (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single (-n) c := by
  change (AddMonoidAlgebra.mapDomainRingHom ℤ (AddEquiv.neg ℤ).toAddMonoidHom)
    (AddMonoidAlgebra.single n c) = _
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma barL_vPow (n : ℤ) : barL (vPow n) = vPow (-n) := barL_single n 1

private lemma barL_one : barL 1 = 1 := map_one barL

private lemma barL_zero : barL 0 = 0 := map_zero barL

private lemma barL_add (p q : LPoly) : barL (p + q) = barL p + barL q := map_add barL p q

private lemma barL_sub (p q : LPoly) : barL (p - q) = barL p - barL q := map_sub barL p q

private lemma barL_neg (p : LPoly) : barL (-p) = -barL p := map_neg barL p

private lemma barL_mul (p q : LPoly) : barL (p * q) = barL p * barL q := map_mul barL p q

private lemma barL_inv (p : LPoly) : barL (barL p) = p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [barL_zero]
  | add p₁ p₂ h₁ h₂ => rw [barL_add, barL_add, h₁, h₂]
  | single m a => rw [barL_single, barL_single, neg_neg]

private lemma lmulS_add (h₁ h₂ : Hecke) : lmulS (h₁ + h₂) = lmulS h₁ + lmulS h₂ := by
  funext x; unfold lmulS; simp only [Pi.add_apply]; split_ifs <;> ring

private lemma lmulS_smul (p : LPoly) (h : Hecke) : lmulS (p • h) = p • lmulS h := by
  funext x; unfold lmulS; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma lmulS_zero : lmulS 0 = 0 := by
  funext x; unfold lmulS; simp

private lemma lmulT_add (h₁ h₂ : Hecke) : lmulT (h₁ + h₂) = lmulT h₁ + lmulT h₂ := by
  funext x; unfold lmulT; simp only [Pi.add_apply]; split_ifs <;> ring

private lemma lmulT_smul (p : LPoly) (h : Hecke) : lmulT (p • h) = p • lmulT h := by
  funext x; unfold lmulT; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma lmulT_zero : lmulT 0 = 0 := by
  funext x; unfold lmulT; simp

private lemma lmulSInv_add (h₁ h₂ : Hecke) : lmulSInv (h₁ + h₂) = lmulSInv h₁ + lmulSInv h₂ := by
  funext x; unfold lmulSInv; simp only [lmulS_add, Pi.add_apply]; ring

private lemma lmulSInv_smul (p : LPoly) (h : Hecke) : lmulSInv (p • h) = p • lmulSInv h := by
  funext x; unfold lmulSInv; simp only [lmulS_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma lmulTInv_add (h₁ h₂ : Hecke) : lmulTInv (h₁ + h₂) = lmulTInv h₁ + lmulTInv h₂ := by
  funext x; unfold lmulTInv; simp only [lmulT_add, Pi.add_apply]; ring

private lemma lmulTInv_smul (p : LPoly) (h : Hecke) : lmulTInv (p • h) = p • lmulTInv h := by
  funext x; unfold lmulTInv; simp only [lmulT_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma lmulS_mulSInv (h : Hecke) : lmulS (lmulSInv h) = h := by
  funext x
  have hsq : lmulS (lmulS h) x = vPow 2 * h x + (vPow 2 - 1) * lmulS h x := by
    unfold lmulS
    fin_cases x <;> simp [mulS, wLen] <;> ring_nf
  show lmulS (vPow (-2) • lmulS h + (vPow (-2) - 1) • h) x = h x
  rw [lmulS_add, lmulS_smul, lmulS_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq]
  calc vPow (-2) * (vPow 2 * h x + (vPow 2 - 1) * lmulS h x) + (vPow (-2) - 1) * lmulS h x
      = (vPow (-2) * vPow 2) * h x + ((vPow (-2) * vPow 2 - vPow (-2)) + (vPow (-2) - 1)) * lmulS h x := by ring
    _ = h x := by rw [vPow_neg_mul]; ring

private lemma lmulT_mulTInv (h : Hecke) : lmulT (lmulTInv h) = h := by
  funext x
  have hsq : lmulT (lmulT h) x = vPow 2 * h x + (vPow 2 - 1) * lmulT h x := by
    unfold lmulT
    fin_cases x <;> simp [mulT, wLen] <;> ring_nf
  show lmulT (vPow (-2) • lmulT h + (vPow (-2) - 1) • h) x = h x
  rw [lmulT_add, lmulT_smul, lmulT_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq]
  calc vPow (-2) * (vPow 2 * h x + (vPow 2 - 1) * lmulT h x) + (vPow (-2) - 1) * lmulT h x
      = (vPow (-2) * vPow 2) * h x + ((vPow (-2) * vPow 2 - vPow (-2)) + (vPow (-2) - 1)) * lmulT h x := by ring
    _ = h x := by rw [vPow_neg_mul]; ring

private lemma lmulSInv_lmulS (h : Hecke) : lmulSInv (lmulS h) = h := by
  have hsq : lmulS (lmulS h) = vPow 2 • h + (vPow 2 - 1) • lmulS h := by
    funext x; unfold lmulS
    fin_cases x <;> simp [mulS, wLen] <;> ring_nf
  funext x; unfold lmulSInv
  rw [hsq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc vPow (-2) * (vPow 2 * h x + (vPow 2 - 1) * lmulS h x) + (vPow (-2) - 1) * lmulS h x
      = (vPow (-2) * vPow 2) * h x + ((vPow (-2) * vPow 2 - vPow (-2)) + (vPow (-2) - 1)) * lmulS h x := by ring
    _ = h x := by rw [vPow_neg_mul]; ring

private lemma lmulTInv_lmulT (h : Hecke) : lmulTInv (lmulT h) = h := by
  have hsq : lmulT (lmulT h) = vPow 2 • h + (vPow 2 - 1) • lmulT h := by
    funext x; unfold lmulT
    fin_cases x <;> simp [mulT, wLen] <;> ring_nf
  funext x; unfold lmulTInv
  rw [hsq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc vPow (-2) * (vPow 2 * h x + (vPow 2 - 1) * lmulT h x) + (vPow (-2) - 1) * lmulT h x
      = (vPow (-2) * vPow 2) * h x + ((vPow (-2) * vPow 2 - vPow (-2)) + (vPow (-2) - 1)) * lmulT h x := by ring
    _ = h x := by rw [vPow_neg_mul]; ring

private lemma braid_ST (h : Hecke) :
    lmulS (lmulT (lmulS (lmulT h))) = lmulT (lmulS (lmulT (lmulS h))) := by
  funext x
  fin_cases x <;> simp [lmulS, lmulT, mulS, mulT, wLen] <;> ring

private lemma braid_STInv (h : Hecke) :
    lmulSInv (lmulTInv (lmulSInv (lmulTInv h))) = lmulTInv (lmulSInv (lmulTInv (lmulSInv h))) := by
  have heq : lmulS (lmulT (lmulS (lmulT (lmulSInv (lmulTInv (lmulSInv (lmulTInv h))))))) =
      lmulS (lmulT (lmulS (lmulT (lmulTInv (lmulSInv (lmulTInv (lmulSInv h))))))) := by
    rw [braid_ST, lmulS_mulSInv, lmulT_mulTInv, lmulS_mulSInv, lmulT_mulTInv]
    rw [lmulT_mulTInv, lmulS_mulSInv, lmulT_mulTInv, lmulS_mulSInv]
  have h1 := congrArg lmulSInv heq
  have h2 := congrArg lmulTInv h1
  have h3 := congrArg lmulSInv h2
  have h4 := congrArg lmulTInv h3
  simpa only [lmulSInv_lmulS, lmulTInv_lmulT] using h4

private lemma barH_add (h₁ h₂ : Hecke) : barH (h₁ + h₂) = barH h₁ + barH h₂ := by
  unfold barH
  simp only [Pi.add_apply, barL_add, add_smul]
  abel

private lemma barH_sub (h₁ h₂ : Hecke) : barH (h₁ - h₂) = barH h₁ - barH h₂ := by
  have h := barH_add (h₁ - h₂) h₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma barH_smul (p : LPoly) (h : Hecke) : barH (p • h) = barL p • barH h := by
  unfold barH
  simp only [Pi.smul_apply, smul_eq_mul, barL_mul, smul_add, mul_smul]

private lemma barH_T (w : W) :
    barH (T w) =
      match w with
      | 0 => T 0
      | 1 => lmulSInv (T 0)
      | 2 => lmulTInv (T 0)
      | 3 => lmulSInv (lmulTInv (T 0))
      | 4 => lmulTInv (lmulSInv (T 0))
      | 5 => lmulSInv (lmulTInv (lmulSInv (T 0)))
      | 6 => lmulTInv (lmulSInv (lmulTInv (T 0)))
      | 7 => lmulSInv (lmulTInv (lmulSInv (lmulTInv (T 0)))) := by
  fin_cases w <;> simp [barH, T, barL_one, barL_zero]

private lemma lmulS_T (w : W) :
    lmulS (T w) =
      match w with
      | 0 => T 1
      | 1 => vPow 2 • T 0 + (vPow 2 - 1) • T 1
      | 2 => T 3
      | 3 => vPow 2 • T 2 + (vPow 2 - 1) • T 3
      | 4 => T 5
      | 5 => vPow 2 • T 4 + (vPow 2 - 1) • T 5
      | 6 => T 7
      | 7 => vPow 2 • T 6 + (vPow 2 - 1) • T 7 := by
  funext x
  fin_cases w <;> fin_cases x <;> simp [lmulS, T, mulS, wLen]

private lemma lmulT_T (w : W) :
    lmulT (T w) =
      match w with
      | 0 => T 2
      | 1 => T 4
      | 2 => vPow 2 • T 0 + (vPow 2 - 1) • T 2
      | 3 => T 6
      | 4 => vPow 2 • T 1 + (vPow 2 - 1) • T 4
      | 5 => T 7
      | 6 => vPow 2 • T 3 + (vPow 2 - 1) • T 6
      | 7 => vPow 2 • T 5 + (vPow 2 - 1) • T 7 := by
  funext x
  fin_cases w <;> fin_cases x <;> simp [lmulT, T, mulT, wLen]

private lemma barH_lmulS (h : Hecke) : barH (lmulS h) = lmulSInv (barH h) := by
  have heq : ∀ x : Hecke, x =
      x 0 • T 0 + x 1 • T 1 + x 2 • T 2 + x 3 • T 3 +
      x 4 • T 4 + x 5 • T 5 + x 6 • T 6 + x 7 • T 7 := fun x => by
    funext w; fin_cases w <;> simp [T]
  rw [heq h]
  simp only [lmulS_add, lmulS_smul, barH_add, barH_smul, lmulSInv_add, lmulSInv_smul]
  simp only [lmulS_T, barH_add, barH_smul, barH_T, barL_sub, barL_vPow, barL_one]
  -- Check each basis element w = 0..7!
  have h1 : lmulSInv (lmulSInv (T 0)) = vPow (-2) • T 0 + (vPow (-2) - 1) • lmulSInv (T 0) := by
    change vPow (-2) • lmulS (lmulSInv (T 0)) + (vPow (-2) - 1) • lmulSInv (T 0) = _
    rw [lmulS_mulSInv]
  have h3 : lmulSInv (lmulSInv (lmulTInv (T 0))) =
      vPow (-2) • lmulTInv (T 0) + (vPow (-2) - 1) • lmulSInv (lmulTInv (T 0)) := by
    change vPow (-2) • lmulS (lmulSInv (lmulTInv (T 0))) + (vPow (-2) - 1) • lmulSInv (lmulTInv (T 0)) = _
    rw [lmulS_mulSInv]
  have h5 : lmulSInv (lmulSInv (lmulTInv (lmulSInv (T 0)))) =
      vPow (-2) • lmulTInv (lmulSInv (T 0)) + (vPow (-2) - 1) • lmulSInv (lmulTInv (lmulSInv (T 0))) := by
    change vPow (-2) • lmulS (lmulSInv (lmulTInv (lmulSInv (T 0)))) + (vPow (-2) - 1) • lmulSInv (lmulTInv (lmulSInv (T 0))) = _
    rw [lmulS_mulSInv]
  have h7 : lmulSInv (lmulSInv (lmulTInv (lmulSInv (lmulTInv (T 0))))) =
      vPow (-2) • lmulTInv (lmulSInv (lmulTInv (T 0))) +
      (vPow (-2) - 1) • lmulSInv (lmulTInv (lmulSInv (lmulTInv (T 0)))) := by
    change vPow (-2) • lmulS (lmulSInv (lmulTInv (lmulSInv (lmulTInv (T 0))))) + (vPow (-2) - 1) • lmulSInv (lmulTInv (lmulSInv (lmulTInv (T 0)))) = _
    rw [lmulS_mulSInv]
  rw [h1, h3, h5, h7]

private lemma barH_lmulT (h : Hecke) : barH (lmulT h) = lmulTInv (barH h) := by
  have heq : ∀ x : Hecke, x =
      x 0 • T 0 + x 1 • T 1 + x 2 • T 2 + x 3 • T 3 +
      x 4 • T 4 + x 5 • T 5 + x 6 • T 6 + x 7 • T 7 := fun x => by
    funext w; fin_cases w <;> simp [T]
  rw [heq h]
  simp only [lmulT_add, lmulT_smul, barH_add, barH_smul, lmulTInv_add, lmulTInv_smul]
  simp only [lmulT_T, barH_add, barH_smul, barH_T, barL_sub, barL_vPow, barL_one]
  have h2 : lmulTInv (lmulTInv (T 0)) = vPow (-2) • T 0 + (vPow (-2) - 1) • lmulTInv (T 0) := by
    change vPow (-2) • lmulT (lmulTInv (T 0)) + (vPow (-2) - 1) • lmulTInv (T 0) = _
    rw [lmulT_mulTInv]
  have h4 : lmulTInv (lmulTInv (lmulSInv (T 0))) =
      vPow (-2) • lmulSInv (T 0) + (vPow (-2) - 1) • lmulTInv (lmulSInv (T 0)) := by
    change vPow (-2) • lmulT (lmulTInv (lmulSInv (T 0))) + (vPow (-2) - 1) • lmulTInv (lmulSInv (T 0)) = _
    rw [lmulT_mulTInv]
  have h6 : lmulTInv (lmulTInv (lmulSInv (lmulTInv (T 0)))) =
      vPow (-2) • lmulSInv (lmulTInv (T 0)) + (vPow (-2) - 1) • lmulTInv (lmulSInv (lmulTInv (T 0))) := by
    change vPow (-2) • lmulT (lmulTInv (lmulSInv (lmulTInv (T 0)))) + (vPow (-2) - 1) • lmulTInv (lmulSInv (lmulTInv (T 0))) = _
    rw [lmulT_mulTInv]
  have h5 : lmulTInv (lmulSInv (lmulTInv (lmulSInv (T 0)))) =
      lmulSInv (lmulTInv (lmulSInv (lmulTInv (T 0)))) := (braid_STInv (T 0)).symm
  have h7 : lmulTInv (lmulSInv (lmulTInv (lmulSInv (lmulTInv (T 0))))) =
      vPow (-2) • lmulSInv (lmulTInv (lmulSInv (T 0))) +
      (vPow (-2) - 1) • lmulSInv (lmulTInv (lmulSInv (lmulTInv (T 0)))) := by
    rw [braid_STInv]
    change vPow (-2) • lmulT (lmulTInv (lmulSInv (lmulTInv (lmulSInv (T 0))))) +
      (vPow (-2) - 1) • lmulTInv (lmulSInv (lmulTInv (lmulSInv (T 0)))) = _
    rw [lmulT_mulTInv, ← braid_STInv]
  rw [h2, h4, h5, h6, h7]

private lemma barH_Cs (h : Hecke) (hb : barH h = h) :
    barH (vPow (-1) • (h + lmulS h)) = vPow (-1) • (h + lmulS h) := by
  rw [barH_smul, barL_vPow, neg_neg, barH_add, hb, barH_lmulS, hb]
  funext x
  unfold lmulSInv
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc vPow 1 * (h x + (vPow (-2) * lmulS h x + (vPow (-2) - 1) * h x))
      = (vPow 1 * vPow (-2)) * (h x + lmulS h x) := by ring
    _ = vPow (-1) * (h x + lmulS h x) := by rw [vPow_mul]; norm_num

private lemma barH_Ct (h : Hecke) (hb : barH h = h) :
    barH (vPow (-1) • (h + lmulT h)) = vPow (-1) • (h + lmulT h) := by
  rw [barH_smul, barL_vPow, neg_neg, barH_add, hb, barH_lmulT, hb]
  funext x
  unfold lmulTInv
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc vPow 1 * (h x + (vPow (-2) * lmulT h x + (vPow (-2) - 1) * h x))
      = (vPow 1 * vPow (-2)) * (h x + lmulT h x) := by ring
    _ = vPow (-1) * (h x + lmulT h x) := by rw [vPow_mul]; norm_num

private lemma klC_hid1 :
    vPow (-3) = vPow (-1) * vPow (-2) + vPow (-1) * (vPow (-2) + (vPow 2 - 1) * vPow (-2)) - vPow (-1) := by
  have hv12 : vPow (-1) * vPow (-2) = vPow (-3) := by rw [vPow_mul]; norm_num
  have hv2m2 : vPow 2 * vPow (-2) = 1 := by rw [vPow_mul]; simp [vPow_zero]
  rw [hv12, sub_mul, one_mul, hv2m2]; ring

private lemma klC_hid2 :
    vPow (-4) = vPow (-1) * vPow (-3) + vPow (-1) * (vPow (-3) + (vPow 2 - 1) * vPow (-3)) - vPow (-2) := by
  have hv13 : vPow (-1) * vPow (-3) = vPow (-4) := by rw [vPow_mul]; norm_num
  have hv11 : vPow (-1) * vPow (-1) = vPow (-2) := by rw [vPow_mul]; norm_num
  have hv2m3 : vPow 2 * vPow (-3) = vPow (-1) := by rw [vPow_mul]; norm_num
  rw [hv13, sub_mul, one_mul, hv2m3,
    show vPow (-3) + (vPow (-1) - vPow (-3)) = vPow (-1) by ring, hv11]; ring

private lemma klC0_eq : klC 0 = T 0 := by
  funext x; fin_cases x <;> simp [klC, bruhatLE, wLen, T, vPow_zero]

private lemma klC1_eq : klC 1 = vPow (-1) • (klC 0 + lmulS (klC 0)) := by
  have hv10 : vPow (-1) * vPow 0 = vPow (-1) := by rw [vPow_mul]; norm_num
  funext x; fin_cases x <;> simp [klC, bruhatLE, wLen, lmulS, mulS, hv10]

private lemma klC2_eq : klC 2 = vPow (-1) • (klC 0 + lmulT (klC 0)) := by
  have hv10 : vPow (-1) * vPow 0 = vPow (-1) := by rw [vPow_mul]; norm_num
  funext x; fin_cases x <;> simp [klC, bruhatLE, wLen, lmulT, mulT, hv10]

private lemma klC3_eq : klC 3 = vPow (-1) • (klC 2 + lmulS (klC 2)) := by
  have hv11 : vPow (-1) * vPow (-1) = vPow (-2) := by rw [vPow_mul]; norm_num
  funext x; fin_cases x <;> simp [klC, bruhatLE, wLen, lmulS, mulS, hv11]

private lemma klC4_eq : klC 4 = vPow (-1) • (klC 1 + lmulT (klC 1)) := by
  have hv11 : vPow (-1) * vPow (-1) = vPow (-2) := by rw [vPow_mul]; norm_num
  funext x; fin_cases x <;> simp [klC, bruhatLE, wLen, lmulT, mulT, hv11]

private lemma klC5_eq : klC 5 = vPow (-1) • (klC 4 + lmulS (klC 4)) - klC 1 := by
  have hv12 : vPow (-1) * vPow (-2) = vPow (-3) := by rw [vPow_mul]; norm_num
  have hv2m2 : vPow 2 * vPow (-2) = 1 := by rw [vPow_mul]; simp [vPow_zero]
  have h1m1 : vPow (-1) * 1 = vPow (-1) := mul_one _
  funext x; fin_cases x
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv2m2, hv12, h1m1]
  · simp [klC, bruhatLE, wLen, lmulS, mulS]; exact klC_hid1
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv12]
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv12]
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv12]
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv12]
  · simp [klC, bruhatLE, wLen, lmulS, mulS]
  · simp [klC, bruhatLE, wLen, lmulS, mulS]

private lemma klC6_eq : klC 6 = vPow (-1) • (klC 3 + lmulT (klC 3)) - klC 2 := by
  have hv12 : vPow (-1) * vPow (-2) = vPow (-3) := by rw [vPow_mul]; norm_num
  have hv2m2 : vPow 2 * vPow (-2) = 1 := by rw [vPow_mul]; simp [vPow_zero]
  have h1m1 : vPow (-1) * 1 = vPow (-1) := mul_one _
  funext x; fin_cases x
  · simp [klC, bruhatLE, wLen, lmulT, mulT, hv2m2, hv12, h1m1]
  · simp [klC, bruhatLE, wLen, lmulT, mulT, hv12]
  · simp [klC, bruhatLE, wLen, lmulT, mulT]; exact klC_hid1
  · simp [klC, bruhatLE, wLen, lmulT, mulT, hv12]
  · simp [klC, bruhatLE, wLen, lmulT, mulT, hv12]
  · simp [klC, bruhatLE, wLen, lmulT, mulT]
  · simp [klC, bruhatLE, wLen, lmulT, mulT, hv12]
  · simp [klC, bruhatLE, wLen, lmulT, mulT]

private lemma klC7_eq : klC 7 = vPow (-1) • (klC 6 + lmulS (klC 6)) - klC 3 := by
  have hv13 : vPow (-1) * vPow (-3) = vPow (-4) := by rw [vPow_mul]; norm_num
  have hv11 : vPow (-1) * vPow (-1) = vPow (-2) := by rw [vPow_mul]; norm_num
  have hv2m3 : vPow 2 * vPow (-3) = vPow (-1) := by rw [vPow_mul]; norm_num
  funext x; fin_cases x
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv2m3, hv13, hv11]
  · simp [klC, bruhatLE, wLen, lmulS, mulS]; exact klC_hid2
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv2m3, hv13, hv11]
  · simp [klC, bruhatLE, wLen, lmulS, mulS]; exact klC_hid2
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv13]
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv13]
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv13]
  · simp [klC, bruhatLE, wLen, lmulS, mulS, hv13]

private lemma barH_klC0 : barH (klC 0) = klC 0 := by rw [klC0_eq]; exact barH_T 0
private lemma barH_klC1 : barH (klC 1) = klC 1 := by rw [klC1_eq]; exact barH_Cs (klC 0) barH_klC0
private lemma barH_klC2 : barH (klC 2) = klC 2 := by rw [klC2_eq]; exact barH_Ct (klC 0) barH_klC0
private lemma barH_klC3 : barH (klC 3) = klC 3 := by rw [klC3_eq]; exact barH_Cs (klC 2) barH_klC2
private lemma barH_klC4 : barH (klC 4) = klC 4 := by rw [klC4_eq]; exact barH_Ct (klC 1) barH_klC1
private lemma barH_klC5 : barH (klC 5) = klC 5 := by rw [klC5_eq, barH_sub, barH_Cs (klC 4) barH_klC4, barH_klC1]
private lemma barH_klC6 : barH (klC 6) = klC 6 := by rw [klC6_eq, barH_sub, barH_Ct (klC 3) barH_klC3, barH_klC2]
private lemma barH_klC7 : barH (klC 7) = klC 7 := by rw [klC7_eq, barH_sub, barH_Cs (klC 6) barH_klC6, barH_klC3]

private lemma barH_klC_all (w : W) : barH (klC w) = klC w :=
  match w with
  | 0 => barH_klC0
  | 1 => barH_klC1
  | 2 => barH_klC2
  | 3 => barH_klC3
  | 4 => barH_klC4
  | 5 => barH_klC5
  | 6 => barH_klC6
  | 7 => barH_klC7

/-! ### Part 2: `A_1` singularity `k[p,q,u]/(u^2 - pq) ≃ₐ[k] k[X_0, X_1]^{±1}` and `dim(m/m^2) = 3` -/

set_option maxHeartbeats 800000 in
private lemma a1_iso_and_cotangent (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    Nonempty ((MvPolynomial (Fin 3) k ⧸ A1Ideal k) ≃ₐ[k] invSubalg k) ∧
    Module.finrank k (originMax k ⧸ (originMax k • (⊤ : Submodule (MvPolynomial (Fin 3) k ⧸ A1Ideal k) (originMax k)))) = 3 := by
  let R := MvPolynomial (Fin 3) k ⧸ A1Ideal k
  let mkQ : MvPolynomial (Fin 3) k →ₐ[k] R := Ideal.Quotient.mkₐ k (A1Ideal k)
  let σ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval fun i : Fin 2 => -(MvPolynomial.X i : MvPolynomial (Fin 2) k)
  have hσ_mon : ∀ d : Fin 2 →₀ ℕ, σ (MvPolynomial.monomial d 1) =
      ((-1 : k) ^ (d 0 + d 1)) • MvPolynomial.monomial d 1 := fun d => by
    have hm : MvPolynomial.monomial d (1 : k) =
        MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul]
      refine congrArg (fun x => MvPolynomial.monomial x (1 : k)) ?_
      refine Finsupp.ext fun i => ?_; fin_cases i <;> simp
    rw [hm, map_mul, map_pow, map_pow]
    simp only [σ, MvPolynomial.aeval_X]
    rw [show (-MvPolynomial.X 0 : MvPolynomial (Fin 2) k) = -1 * MvPolynomial.X 0 by ring,
      show (-MvPolynomial.X 1 : MvPolynomial (Fin 2) k) = -1 * MvPolynomial.X 1 by ring,
      mul_pow, mul_pow]
    rw [show ((-1 : MvPolynomial (Fin 2) k) ^ d 0 * MvPolynomial.X 0 ^ d 0) *
          ((-1 : MvPolynomial (Fin 2) k) ^ d 1 * MvPolynomial.X 1 ^ d 1) =
          (-1 : MvPolynomial (Fin 2) k) ^ (d 0 + d 1) *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) by rw [pow_add]; ring]
    rw [← hm, show (-1 : MvPolynomial (Fin 2) k) ^ (d 0 + d 1) =
          algebraMap k _ ((-1 : k) ^ (d 0 + d 1)) by simp, Algebra.smul_def]
  have hinv_coeff : ∀ f : MvPolynomial (Fin 2) k,
      f ∈ invSubalg k ↔ ∀ d ∈ f.support, Even (d 0 + d 1) := fun f => by
    show σ f = f ↔ _
    constructor
    · intro h d hd
      have hcf : (σ f).coeff d = f.coeff d := congrArg (MvPolynomial.coeff d) h
      have hsc : (σ f).coeff d = (-1 : k) ^ (d 0 + d 1) * f.coeff d := by
        conv_lhs => rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single d]
        · rw [show MvPolynomial.monomial d (f.coeff d) = f.coeff d • MvPolynomial.monomial d 1 by
              simp [MvPolynomial.smul_monomial], map_smul, hσ_mon, MvPolynomial.coeff_smul,
            MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl,
            smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
        · intro d' _ hne
          rw [show MvPolynomial.monomial d' (f.coeff d') = f.coeff d' • MvPolynomial.monomial d' 1 by
              simp [MvPolynomial.smul_monomial], map_smul, hσ_mon, MvPolynomial.coeff_smul,
            MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg hne,
            smul_eq_mul, smul_eq_mul, mul_zero, mul_zero]
        · intro h'; exact (h' hd).elim
      rw [hsc] at hcf
      rcases Nat.even_or_odd (d 0 + d 1) with he | ho
      · exact he
      · rw [ho.neg_one_pow, neg_one_mul] at hcf
        have h2c : (2 : k) * f.coeff d = 0 := by linear_combination -hcf
        exact ((MvPolynomial.mem_support_iff.mp hd) ((mul_eq_zero.mp h2c).resolve_left h2)).elim
    · intro hev
      conv_lhs => rw [f.as_sum, map_sum]
      conv_rhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [show MvPolynomial.monomial d (f.coeff d) = f.coeff d • MvPolynomial.monomial d 1 by
            simp [MvPolynomial.smul_monomial], map_smul, hσ_mon,
        (hev d hd).neg_one_pow, one_smul]
  have hX0_mem : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k) ∈ invSubalg k := by
    show σ (MvPolynomial.X 0 ^ 2) = MvPolynomial.X 0 ^ 2; simp [σ]
  have hX1_mem : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) k) ∈ invSubalg k := by
    show σ (MvPolynomial.X 1 ^ 2) = MvPolynomial.X 1 ^ 2; simp [σ]
  have hX01_mem : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ invSubalg k := by
    show σ (MvPolynomial.X 0 * MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1; simp [σ]
  let φ0 : MvPolynomial (Fin 3) k →ₐ[k] invSubalg k :=
    MvPolynomial.aeval ![⟨MvPolynomial.X 0 ^ 2, hX0_mem⟩,
                        ⟨MvPolynomial.X 1 ^ 2, hX1_mem⟩,
                        ⟨MvPolynomial.X 0 * MvPolynomial.X 1, hX01_mem⟩]
  have hker : A1Ideal k ≤ RingHom.ker φ0.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ rfl
    apply Subtype.ext
    change (φ0 (MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1)).1 = 0
    simp only [φ0, map_sub, map_pow, map_mul, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_mul]
    ring
  let φ : R →ₐ[k] invSubalg k := Ideal.Quotient.liftₐ (A1Ideal k) φ0 (fun a ha => hker ha)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨f, hf⟩
    have hev := (hinv_coeff f).mp hf
    have hmon_hit : ∀ d : Fin 2 →₀ ℕ, Even (d 0 + d 1) →
        ∃ r : MvPolynomial (Fin 3) k, (φ0 r).1 = MvPolynomial.monomial d 1 := by
      intro d hd
      by_cases h0 : Even (d 0)
      · rcases h0 with ⟨a, ha⟩
        have h1 : Even (d 1) := by rcases hd with ⟨t, ht⟩; exact ⟨t - a, by omega⟩
        rcases h1 with ⟨b, hb⟩
        refine ⟨MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b, ?_⟩
        simp only [φ0, map_mul, map_pow, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Subalgebra.coe_mul, Subalgebra.coe_pow]
        rw [← pow_mul, ← pow_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, one_mul]
        refine congrArg (fun x => MvPolynomial.monomial x (1 : k)) ?_
        refine Finsupp.ext fun i => ?_; fin_cases i <;> simp [ha, hb] <;> omega
      · have ho0 : Odd (d 0) := Nat.not_even_iff_odd.mp h0
        have ho1 : Odd (d 1) := by
          rcases ho0 with ⟨a, ha⟩; rcases hd with ⟨t, ht⟩; exact ⟨t - a - 1, by omega⟩
        rcases ho0 with ⟨a, ha⟩; rcases ho1 with ⟨b, hb⟩
        refine ⟨MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2, ?_⟩
        simp only [φ0, map_mul, map_pow, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subalgebra.coe_mul, Subalgebra.coe_pow]
        rw [show (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k) ^ a * (MvPolynomial.X 1 ^ 2) ^ b *
              (MvPolynomial.X 0 * MvPolynomial.X 1) =
              MvPolynomial.X 0 ^ (2 * a + 1) * MvPolynomial.X 1 ^ (2 * b + 1) by ring]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, one_mul]
        refine congrArg (fun x => MvPolynomial.monomial x (1 : k)) ?_
        refine Finsupp.ext fun i => ?_; fin_cases i <;> simp [ha, hb]
    choose g hg using hmon_hit
    let r : MvPolynomial (Fin 3) k := ∑ d ∈ f.support.attach,
      MvPolynomial.C (f.coeff d.1) * g d.1 (hev d.1 d.2)
    refine ⟨mkQ r, Subtype.ext ?_⟩
    change (φ0 r).1 = f
    conv_rhs => rw [f.as_sum]
    simp only [r, map_sum, AddSubmonoidClass.coe_finsetSum, map_mul,
      Subalgebra.coe_mul]
    have hcoeff_coe : ∀ c : k, (φ0 (MvPolynomial.C c)).1 = MvPolynomial.C c := fun c => by simp [φ0]
    simp_rw [hcoeff_coe]
    calc ∑ x ∈ f.support.attach, MvPolynomial.C (f.coeff x.1) * (φ0 (g x.1 (hev x.1 x.2))).1
        = ∑ x ∈ f.support.attach, MvPolynomial.C (f.coeff x.1) * MvPolynomial.monomial x.1 1 :=
          Finset.sum_congr rfl fun x _ => congrArg (MvPolynomial.C (f.coeff x.1) * ·) (hg x.1 (hev x.1 x.2))
      _ = ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d 1 :=
          Finset.sum_attach f.support (fun d => MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d 1)
      _ = ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) :=
          Finset.sum_congr rfl fun d _ => by
            rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    -- Reduce r modulo (X 2 ^ 2 - X 0 * X 1) to r0(X 0, X 1) + X 2 * r1(X 0, X 1)
    have hred : ∀ p : MvPolynomial (Fin 3) k,
        ∃ (r0 r1 : MvPolynomial (Fin 2) k),
          mkQ p = mkQ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] r0 +
            MvPolynomial.X 2 * MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] r1) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        refine ⟨MvPolynomial.C c, 0, ?_⟩; simp
      | add p₁ p₂ h₁ h₂ =>
        obtain ⟨a0, a1, ha⟩ := h₁
        obtain ⟨b0, b1, hb⟩ := h₂
        refine ⟨a0 + b0, a1 + b1, ?_⟩
        rw [map_add, ha, hb]; simp [map_add]; ring
      | mul_X p i ih =>
        obtain ⟨a0, a1, ha⟩ := ih
        fin_cases i
        · refine ⟨a0 * MvPolynomial.X 0, a1 * MvPolynomial.X 0, ?_⟩
          rw [map_mul, ha]; simp [map_mul]; ring
        · refine ⟨a0 * MvPolynomial.X 1, a1 * MvPolynomial.X 1, ?_⟩
          rw [map_mul, ha]; simp [map_mul]; ring
        · refine ⟨a1 * (MvPolynomial.X 0 * MvPolynomial.X 1), a0, ?_⟩
          rw [map_mul, ha]
          have hrel : mkQ (MvPolynomial.X 2 ^ 2) = mkQ (MvPolynomial.X 0 * MvPolynomial.X 1) := by
            apply sub_eq_zero.mp
            rw [← map_sub]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          simp only [map_add, map_mul, map_one, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          calc (mkQ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] a0) +
                  mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] a1)) *
                mkQ (MvPolynomial.X 2)
              = mkQ (MvPolynomial.X 2) ^ 2 * mkQ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] a1) +
                mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] a0) := by ring
            _ = mkQ (MvPolynomial.X 0 * MvPolynomial.X 1) * mkQ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] a1) +
                mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] a0) := by
                  rw [show mkQ (MvPolynomial.X 2) ^ 2 = mkQ (MvPolynomial.X 2 ^ 2) from (map_pow _ _ _).symm, hrel]
            _ = _ := by simp [map_mul]; ring
    obtain ⟨r0, r1, hreq⟩ := hred r
    have hval : (φ0 (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] r0 +
        MvPolynomial.X 2 * MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] r1)).1 = 0 := by
      have : φ (mkQ r) = 0 := hx
      rw [hreq] at this
      exact congrArg Subtype.val this
    let ev2 : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
      MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2]
    have hval' : ev2 r0 + (MvPolynomial.X 0 * MvPolynomial.X 1) * ev2 r1 = 0 := by
      have heq_comp : ∀ q : MvPolynomial (Fin 2) k,
          (φ0 (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] q)).1 = ev2 q := fun q => by
        induction q using MvPolynomial.induction_on with
        | C c => simp [ev2]
        | add q₁ q₂ h₁ h₂ =>
          rw [map_add, map_add, Subalgebra.coe_add, map_add, h₁, h₂]
        | mul_X q i ih =>
          rw [map_mul, map_mul, Subalgebra.coe_mul, map_mul, ih]
          fin_cases i <;> simp [φ0, ev2]
      rw [map_add, Subalgebra.coe_add, map_mul, Subalgebra.coe_mul, heq_comp, heq_comp] at hval
      simpa [φ0] using hval
    have hzero_pair : r0 = 0 ∧ r1 = 0 := by
      have hcoeff_ev : ∀ (q : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ),
          (ev2 q).coeff d =
            if Even (d 0) ∧ Even (d 1) then
              q.coeff (Finsupp.single 0 (d 0 / 2) + Finsupp.single 1 (d 1 / 2))
            else 0 := fun q d => by
        conv_lhs => rw [q.as_sum, map_sum, MvPolynomial.coeff_sum]
        have hev_mon : ∀ e : Fin 2 →₀ ℕ,
            ev2 (MvPolynomial.monomial e (q.coeff e)) =
              MvPolynomial.monomial (Finsupp.single 0 (2 * e 0) + Finsupp.single 1 (2 * e 1)) (q.coeff e) := fun e => by
          have hm : MvPolynomial.monomial e (q.coeff e) =
              MvPolynomial.C (q.coeff e) * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul, one_mul, ← MvPolynomial.smul_eq_C_mul,
              MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            refine congrArg (fun x => MvPolynomial.monomial x (q.coeff e)) ?_
            refine Finsupp.ext fun i => ?_; fin_cases i <;> simp
          rw [hm, map_mul, map_mul, map_pow, map_pow]
          simp only [ev2, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, one_mul]
          rw [show (algebraMap k (MvPolynomial (Fin 2) k)) (q.coeff e) = MvPolynomial.C (q.coeff e) from rfl,
            ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        simp_rw [hev_mon, MvPolynomial.coeff_monomial]
        by_cases hev : Even (d 0) ∧ Even (d 1)
        · rw [if_pos hev]
          let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0 / 2) + Finsupp.single 1 (d 1 / 2)
          have hmatch : ∀ e : Fin 2 →₀ ℕ,
              (Finsupp.single 0 (2 * e 0) + Finsupp.single 1 (2 * e 1) = d) ↔ e = e0 := fun e => by
            constructor
            · intro h; ext i; fin_cases i
              · have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this; simp [e0]; omega
              · have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this; simp [e0]; omega
            · rintro rfl; ext i; fin_cases i
              · simp [e0]; rcases hev.1 with ⟨t, ht⟩; omega
              · simp [e0]; rcases hev.2 with ⟨t, ht⟩; omega
          simp_rw [hmatch]
          by_cases hmem : e0 ∈ q.support
          · rw [Finset.sum_eq_single e0]
            · exact if_pos rfl
            · intro e _ hne; exact if_neg hne
            · intro h'; exact (h' hmem).elim
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            refine Finset.sum_eq_zero fun e he => if_neg (fun h => by subst h; exact hmem he)
        · rw [if_neg hev]
          refine Finset.sum_eq_zero fun e _ => if_neg fun h => hev ?_
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at h0
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at h1
          exact ⟨⟨e 0, by omega⟩, ⟨e 1, by omega⟩⟩
      constructor
      · ext e
        have hd := congrArg (MvPolynomial.coeff (Finsupp.single 0 (2 * e 0) + Finsupp.single 1 (2 * e 1))) hval'
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hd
        have hc0 : (ev2 r0).coeff (Finsupp.single 0 (2 * e 0) + Finsupp.single 1 (2 * e 1)) = r0.coeff e := by
          rw [hcoeff_ev]; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
          rw [if_pos ⟨⟨e 0, by omega⟩, ⟨e 1, by omega⟩⟩]
          congr 1; ext i; fin_cases i <;> simp
        have hc1 : ((MvPolynomial.X 0 * MvPolynomial.X 1) * ev2 r1).coeff
            (Finsupp.single 0 (2 * e 0) + Finsupp.single 1 (2 * e 1)) = 0 := by
          rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
                MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
              rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul],
            MvPolynomial.coeff_monomial_mul', one_mul]
          split_ifs with hle
          · rw [hcoeff_ev, if_neg]
            rintro ⟨⟨t, ht⟩, _⟩
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) (add_tsub_cancel_of_le hle)
            simp at ht this; omega
          · rfl
        rw [hc0, hc1, add_zero] at hd; exact hd
      · ext e
        let d : Fin 2 →₀ ℕ := Finsupp.single 0 (2 * e 0 + 1) + Finsupp.single 1 (2 * e 1 + 1)
        have hd := congrArg (MvPolynomial.coeff d) hval'
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hd
        have hc0 : (ev2 r0).coeff d = 0 := by
          rw [hcoeff_ev, if_neg]; rintro ⟨⟨t, ht⟩, _⟩; simp [d] at ht; omega
        have hc1 : ((MvPolynomial.X 0 * MvPolynomial.X 1) * ev2 r1).coeff d = r1.coeff e := by
          rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
                MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
              rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul],
            MvPolynomial.coeff_monomial_mul', one_mul]
          have hle : Finsupp.single 0 1 + Finsupp.single 1 1 ≤ d := by
            intro i; fin_cases i <;> simp [d]
          rw [if_pos hle, hcoeff_ev]
          have hsub0 : ((d - (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) : Fin 2 →₀ ℕ) 0) = 2 * e 0 := by
            rw [Finsupp.tsub_apply]; simp [d]
          have hsub1 : ((d - (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) : Fin 2 →₀ ℕ) 1) = 2 * e 1 := by
            rw [Finsupp.tsub_apply]; simp [d]
          rw [hsub0, hsub1, if_pos ⟨⟨e 0, by omega⟩, ⟨e 1, by omega⟩⟩]
          congr 1; ext i; fin_cases i <;> simp
        rw [hc0, hc1, zero_add] at hd; exact hd
    change mkQ r = 0
    rw [hreq, hzero_pair.1, hzero_pair.2]; simp
  refine ⟨⟨AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩, ?_⟩
  -- Part 2b: dim_k (m / m^2) = 3!
  let m : Ideal R := originMax k
  let m2 : Submodule R m := m • ⊤
  let m2k : Submodule k m := m2.restrictScalars k
  let Q := m ⧸ m2
  have hmem_m : ∀ i : Fin 3, mkQ (MvPolynomial.X i) ∈ m := fun i =>
    Ideal.mem_map_of_mem _ (Ideal.subset_span (by fin_cases i <;> simp))
  let gen : Fin 3 → m := fun i => ⟨mkQ (MvPolynomial.X i), hmem_m i⟩
  -- Linear functional on MvPolynomial (Fin 3) k extracting linear coefficient of X i
  let linCoord (i : Fin 3) : MvPolynomial (Fin 3) k →ₗ[k] k :=
    MvPolynomial.lcoeff k (Finsupp.single i 1)
  have hlin_kill_I : ∀ i : Fin 3, ∀ f ∈ A1Ideal k, linCoord i f = 0 := by
    intro i f hf
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨q, rfl⟩ := hf
    have hcoeff : ((MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1) * q).coeff
        (Finsupp.single i 1) = 0 := by
      rw [sub_mul, MvPolynomial.coeff_sub]
      have h1 : (MvPolynomial.X 2 ^ 2 * q).coeff (Finsupp.single i 1) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · have := hle 2; fin_cases i <;> simp at this
        · rfl
      have h2' : (MvPolynomial.X 0 * MvPolynomial.X 1 * q).coeff (Finsupp.single i 1) = 0 := by
        rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) k) =
              MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul],
          MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · have h0 := hle 0; have h1' := hle 1
          fin_cases i <;> simp at h0 h1'
        · rfl
      rw [h1, h2', sub_self]
    exact hcoeff
  let linR (i : Fin 3) : R →ₗ[k] k :=
    (A1Ideal k).restrictScalars k |>.liftQ (linCoord i) (fun f hf => hlin_kill_I i f hf)
  have hlin_kill_m2 : ∀ i : Fin 3, ∀ x ∈ m ^ 2, linR i x = 0 := by
    intro i x hx
    have hI2 : ∀ f ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} :
        Ideal (MvPolynomial (Fin 3) k)) ^ 2, linCoord i f = 0 := by
      intro f hf
      rw [pow_two] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        have hconst : ∀ p ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} :
            Ideal (MvPolynomial (Fin 3) k)), p.coeff 0 = 0 := fun p hp => by
          have : Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} ≤
              RingHom.ker (MvPolynomial.eval (fun _ : Fin 3 => (0 : k))) := by
            refine Ideal.span_le.mpr ?_
            rintro _ (rfl | rfl | rfl) <;> simp [MvPolynomial.eval_X]
          have h0 : MvPolynomial.eval (fun _ : Fin 3 => (0 : k)) p = 0 := this hp
          rw [MvPolynomial.eval_zero'] at h0
          exact h0
        change (a * b).coeff (Finsupp.single i 1) = 0
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hsum : p.1 + p.2 = Finsupp.single i 1 := by
          simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hp
        have hd_cases : p.1 = 0 ∨ p.2 = 0 := by
          have htot : p.1 i + p.2 i = 1 := by
            have := congrArg (fun f : Fin 3 →₀ ℕ => f i) hsum; simp at this; exact this
          have hother : ∀ j : Fin 3, j ≠ i → p.1 j = 0 ∧ p.2 j = 0 := fun j hj => by
            have := congrArg (fun f : Fin 3 →₀ ℕ => f j) hsum
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] at this; omega
          by_cases h1 : p.1 i = 0
          · left; ext j; by_cases hji : j = i
            · subst hji; exact h1
            · exact (hother j hji).1
          · right; ext j; by_cases hji : j = i
            · subst hji; rw [Finsupp.zero_apply]; omega
            · exact (hother j hji).2
        rcases hd_cases with h | h
        · rw [h, hconst a ha, zero_mul]
        · rw [h, hconst b hb, mul_zero]
      · intro a b ha hb; rw [map_add, ha, hb, add_zero]
    have hmap : m ^ 2 = Ideal.map (Ideal.Quotient.mk (A1Ideal k))
        ((Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} :
          Ideal (MvPolynomial (Fin 3) k)) ^ 2) := by
      simp [m, originMax, Ideal.map_pow]
    rw [hmap] at hx
    have hker_le : A1Ideal k ≤ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} ^ 2 := by
      refine Ideal.span_le.mpr ?_
      rintro _ rfl
      rw [pow_two]
      refine Ideal.sub_mem _ ?_ ?_
      · rw [pow_two]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    obtain ⟨f, hf, hfeq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    rw [← hfeq]; exact hI2 f hf
  have hmem_m2 : ∀ y ∈ m2, y.1 ∈ m ^ 2 := fun y hy => by
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr a _
      change r * a.1 ∈ m ^ 2
      rw [pow_two]; exact Ideal.mul_mem_mul hr a.2
    · intro x y hx hy
      exact (m ^ 2).add_mem hx hy
  let evalMap : m →ₗ[k] (Fin 3 → k) :=
    { toFun := fun x i => linR i x.1
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  have hker_eval : m2k ≤ LinearMap.ker evalMap := fun x hx => by
    ext i; exact hlin_kill_m2 i x.1 (hmem_m2 x hx)
  let qToFin3 : Q →ₗ[k] (Fin 3 → k) := m2k.liftQ evalMap hker_eval
  have hfin3_surj : ∀ i : Fin 3, qToFin3 (Submodule.Quotient.mk (gen i)) = Pi.single i 1 := fun i => by
    ext j
    change linCoord j (MvPolynomial.X i) = (Pi.single i (1 : k) : Fin 3 → k) j
    simp [linCoord, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X']
    by_cases h : i = j
    · subst h; simp
    · simp [h, Finsupp.single_eq_single_iff]
  have hspan_Q : ∀ x : m, ∃ c : Fin 3 → k,
      Submodule.Quotient.mk (p := m2) x = ∑ i : Fin 3, c i • Submodule.Quotient.mk (p := m2) (gen i) := by
    intro ⟨x, hx⟩
    have hI_le : A1Ideal k ≤ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} ^ 2 := by
      refine Ideal.span_le.mpr ?_
      rintro _ rfl; rw [pow_two]
      exact Ideal.sub_mem _
        (by rw [pow_two]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
    obtain ⟨f, hf, hfeq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    let c : Fin 3 → k := fun i => f.coeff (Finsupp.single i 1)
    let rem : MvPolynomial (Fin 3) k := f - ∑ i : Fin 3, MvPolynomial.C (c i) * MvPolynomial.X i
    have hrem_mem : rem ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} :
        Ideal (MvPolynomial (Fin 3) k)) ^ 2 := by
      have hf0 : f.coeff 0 = 0 := by
        have : Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} ≤
            RingHom.ker (MvPolynomial.eval (fun _ : Fin 3 => (0 : k))) := by
          refine Ideal.span_le.mpr ?_; rintro _ (rfl | rfl | rfl) <;> simp [MvPolynomial.eval_X]
        have := this hf
        rw [MvPolynomial.eval_zero'] at this
        exact this
      have hdeg2 : ∀ d ∈ rem.support, 2 ≤ d 0 + d 1 + d 2 := by
        intro d hd
        by_contra hlt
        have hne : rem.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        apply hne
        have hsum_le : d 0 + d 1 + d 2 ≤ 1 := by omega
        have hcases : d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨ d = Finsupp.single 2 1 := by
          by_cases h0 : d 0 = 0
          · by_cases h1 : d 1 = 0
            · by_cases h2' : d 2 = 0
              · left; ext i; fin_cases i <;> assumption
              · right; right; right; ext i; fin_cases i <;> simp [h0, h1] <;> omega
            · right; right; left; ext i; fin_cases i <;> simp [h0] <;> omega
          · right; left; ext i; fin_cases i <;> simp <;> omega
        rcases hcases with rfl | rfl | rfl | rfl
        · simp [rem, hf0, Fin.sum_univ_three, MvPolynomial.coeff_X, Finsupp.single_ne_zero]
        · simp [rem, c, Fin.sum_univ_three, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
        · simp [rem, c, Fin.sum_univ_three, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
        · simp [rem, c, Fin.sum_univ_three, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
      rw [rem.as_sum]
      refine Ideal.sum_mem _ fun d hd => ?_
      have hge := hdeg2 d hd
      have hmon : MvPolynomial.monomial d (rem.coeff d) =
          MvPolynomial.C (rem.coeff d) * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul,
          ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        refine congrArg (fun x => MvPolynomial.monomial x (rem.coeff d)) ?_
        refine Finsupp.ext fun i => ?_; fin_cases i <;> simp
      rw [hmon, pow_two]
      refine Ideal.mul_mem_left _ _ ?_
      have hX_mem : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) k) ∈
          Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} := fun i =>
        Ideal.subset_span (by fin_cases i <;> simp)
      have hpow_mem : ∀ (i : Fin 3) (m : ℕ), 1 ≤ m → (MvPolynomial.X i : MvPolynomial (Fin 3) k) ^ m ∈
          Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} := fun i m hm => by
        rw [← Nat.sub_add_cancel hm, pow_succ]
        exact Ideal.mul_mem_left _ _ (hX_mem i)
      by_cases h0 : 1 ≤ d 0
      · rw [← Nat.sub_add_cancel h0, pow_succ', mul_assoc, mul_assoc]
        refine Ideal.mul_mem_mul (hX_mem 0) ?_
        by_cases h0' : 1 ≤ d 0 - 1
        · exact Ideal.mul_mem_right _ _ (hpow_mem 0 _ h0')
        · by_cases h1 : 1 ≤ d 1
          · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hpow_mem 1 _ h1))
          · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hpow_mem 2 _ (by omega)))
      · by_cases h1 : 1 ≤ d 1
        · rw [← Nat.sub_add_cancel h1, pow_succ',
            show (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ^ d 0 * (MvPolynomial.X 1 * MvPolynomial.X 1 ^ (d 1 - 1)) * MvPolynomial.X 2 ^ d 2 =
              MvPolynomial.X 1 * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ (d 1 - 1) * MvPolynomial.X 2 ^ d 2) by ring]
          refine Ideal.mul_mem_mul (hX_mem 1) ?_
          by_cases h1' : 1 ≤ d 1 - 1
          · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hpow_mem 1 _ h1'))
          · exact Ideal.mul_mem_left _ _ (hpow_mem 2 _ (by omega))
        · have h2' : 2 ≤ d 2 := by omega
          rw [show d 2 = (d 2 - 2) + 2 by omega, pow_add, pow_two,
            show (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ^ d 0 * MvPolynomial.X 1 ^ d 1 * (MvPolynomial.X 2 ^ (d 2 - 2) * (MvPolynomial.X 2 * MvPolynomial.X 2)) =
              MvPolynomial.X 2 * (MvPolynomial.X 2 * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ (d 2 - 2))) by ring]
          exact Ideal.mul_mem_mul (hX_mem 2) (Ideal.mul_mem_right _ _ (hX_mem 2))
    refine ⟨c, ?_⟩
    apply (Submodule.Quotient.eq m2).mpr
    have hdiff_val : (⟨x, hx⟩ - ∑ i : Fin 3, c i • gen i : m).1 = mkQ rem := by
      have : x = mkQ f := hfeq.symm
      simp only [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, gen, rem,
        map_sub, map_sum, map_mul, this]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change c i • mkQ (MvPolynomial.X i) = mkQ (MvPolynomial.C (c i)) * mkQ (MvPolynomial.X i)
      rw [← map_mul, ← MvPolynomial.smul_eq_C_mul, map_smul]
    have hmem_rem : mkQ rem ∈ m ^ 2 := by
      rw [show m ^ 2 = Ideal.map (Ideal.Quotient.mk (A1Ideal k))
        ((Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2} :
          Ideal (MvPolynomial (Fin 3) k)) ^ 2) by simp [m, originMax, Ideal.map_pow]]
      exact Ideal.mem_map_of_mem _ hrem_mem
    have hsub_in_m2 : ∀ z ∈ m * m, z ∈ m ∧ ∀ (hz : z ∈ m), (⟨z, hz⟩ : m) ∈ m2 := by
      intro z hmul
      refine Submodule.mul_induction_on hmul ?_ ?_
      · intro a ha b hb
        exact ⟨m.mul_mem_right b ha, fun _ => Submodule.smul_mem_smul ha (show (⟨b, hb⟩ : m) ∈ ⊤ from trivial)⟩
      · intro a b ha hb
        exact ⟨m.add_mem ha.1 hb.1, fun _ => m2.add_mem (ha.2 ha.1) (hb.2 hb.1)⟩
    change (⟨x, hx⟩ - ∑ i : Fin 3, c i • gen i : m) ∈ m2
    have hcast : (⟨x, hx⟩ - ∑ i : Fin 3, c i • gen i : m) =
        ⟨mkQ rem, Ideal.pow_le_self (by norm_num : 2 ≠ 0) hmem_rem⟩ := Subtype.ext hdiff_val
    rw [hcast]
    exact (hsub_in_m2 (mkQ rem) (by simpa [pow_two] using hmem_rem)).2 _
  -- Build k-linear equivalence Q ≃ₗ[k] (Fin 3 → k) via qToFin3!
  let eqQ : Q ≃ₗ[k] (Fin 3 → k) := LinearEquiv.ofBijective qToFin3 ⟨?_, ?_⟩
  · rw [eqQ.finrank_eq, Module.finrank_fin_fun]
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨c, hc⟩ := hspan_Q x
    have hcq : qToFin3 (∑ i : Fin 3, c i • Submodule.Quotient.mk (p := m2) (gen i)) = 0 := by
      rw [← hc]; exact hq
    rw [map_sum] at hcq
    simp_rw [map_smul, hfin3_surj] at hcq
    have hc0 : ∀ i : Fin 3, c i = 0 := fun i => by
      have := congrFun hcq i; simpa [Pi.single_apply] using this
    rw [hc]; exact Finset.sum_eq_zero fun i _ => by simp [hc0 i]
  · intro v
    refine ⟨∑ i : Fin 3, v i • Submodule.Quotient.mk (p := m2) (gen i), ?_⟩
    rw [map_sum]; simp_rw [map_smul, hfin3_surj]
    ext j; simp [Pi.single_apply]

end OMAMo500059Proof

theorem OMA.solution : type_of% @OMA.S_mo_500059.main := by
  refine ⟨OMAMo500059Proof.barH_klC_all, ?_, ?_, ?_, OMAMo500059Proof.a1_iso_and_cotangent⟩
  · intro w x
    refine ⟨fun hx => by fin_cases w <;> fin_cases x <;> simp_all [klC, bruhatLE], ?_, fun hf => by simp [klC, hf]⟩
    intro _ hle; refine ⟨by simp [klC, hle], ?_⟩
    fin_cases w <;> fin_cases x <;> simp_all [bruhatLE, wLen]
  · decide
  · intro k _
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ]
    · intro w
      fin_cases w <;> simp [wPerm, bruhatLE]
      all_goals try exact ⟨1, 0, Or.inl one_ne_zero, by simp, by simp⟩
      all_goals try exact ⟨0, 1, Or.inr one_ne_zero, by simp, by simp⟩
      all_goals try exact ⟨1, 0, Or.inl one_ne_zero⟩
      all_goals try exact ⟨1, one_ne_zero⟩
      all_goals (rintro ⟨a, b, hab, h1, h2⟩; simp_all)
    · intro a x y c
      constructor
      · simp [dotProduct, Matrix.mulVec, sympJ, Fin.sum_univ_four]
      · simp [sub_eq_zero]; constructor <;> intro h <;> linear_combination h
    · intro h2 a p q u
      refine ⟨?_, ?_, ?_⟩
      · simp [sub_eq_zero]; constructor <;> intro h <;> linear_combination h
      · constructor
        · rintro ⟨_, h2u, hq, hp⟩
          exact ⟨neg_eq_zero.mp hp, neg_eq_zero.mp hq, (mul_eq_zero.mp h2u).resolve_left h2⟩
        · rintro ⟨rfl, rfl, rfl⟩; simp
      · rintro ⟨rfl, rfl, rfl⟩; constructor <;> ext i <;> fin_cases i <;> simp
