import OMAStatements.S_mo_509933
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt

open OMA.S_mo_509933

theorem OMA.solution : type_of% @OMA.S_mo_509933.main := by
  intro k G A _ _ _ _ _ _ _ _ c hc
  intro e Corner Inv phi psi
  have normSum (a : A) : (∑ _ : G, c • a) = a := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      ← mul_smul, mul_comm _ c, hc, one_smul]
  have oneInv : (1 : A) ∈ Inv := by
    change ∀ g : G, g • (1 : A) = 1
    intro g
    simp
  have prodPhi (a b : A) (hb : b ∈ Inv) :
      skewMul (phi a) (phi b) = phi (a * b) := by
    change ∀ g : G, g • b = b at hb
    funext t
    change (∑ g : G, (c • a) * (g • (c • b))) = c • (a * b)
    simp only [smul_comm _ c, hb, smul_mul_smul_comm, mul_smul]
    rw [← Finset.smul_sum, normSum]
  have rightMul (x : G → A) : skewMul x e = phi (psi x) := by
    funext t
    change (∑ g : G, x g * (g • (c • (1 : A)))) = c • ∑ g : G, x g
    simp only [smul_comm _ c, smul_one, Algebra.mul_smul_comm, mul_one, Finset.smul_sum]
  have recover (x : G → A) (hx : x ∈ Corner) : phi (psi x) = x :=
    (rightMul x).symm.trans hx.2
  have constCoord (x : G → A) (hx : x ∈ Corner) (t : G) : x t = x 1 :=
    (congrFun (recover x hx) t).symm.trans (congrFun (recover x hx) 1)
  have leftSum (x : G → A) (hx : x ∈ Corner) (t : G) :
      x t = ∑ g : G, c • (g • x 1) := by
    calc
      x t = skewMul e x t := (congrFun hx.1 t).symm
      _ = ∑ g : G, c • (g • x 1) := by
        change (∑ g : G, (c • (1 : A)) * (g • x (g⁻¹ * t))) = _
        simp only [constCoord x hx ( _ ⁻¹ * t), Algebra.smul_mul_assoc, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, recover, ?_, rfl, ?_, ?_, ?_⟩
  · change skewMul (phi 1) (phi 1) = phi 1
    simpa only [one_mul] using prodPhi 1 1 oneInv
  · intro a ha
    change ∀ g : G, g • a = a at ha
    constructor
    · funext t
      change (∑ g : G, (if g = 1 then a else 0) * (g • (c • (1 : A)))) = c • a
      calc
        _ = (if (1 : G) = 1 then a else 0) * ((1 : G) • (c • (1 : A))) := by
          apply Finset.sum_eq_single 1
          · intro g _ hg
            simp [hg]
          · simp
        _ = _ := by simp [Algebra.mul_smul_comm]
    · funext t
      change (∑ g : G, (c • (1 : A)) * (g • (if g⁻¹ * t = 1 then a else 0))) = c • a
      calc
        _ = (c • (1 : A)) * (t • (if t⁻¹ * t = 1 then a else 0)) := by
          apply Finset.sum_eq_single t
          · intro g _ hg
            simp [inv_mul_eq_one, hg]
          · simp
        _ = _ := by simp [ha, Algebra.smul_mul_assoc]
  · intro a ha
    change skewMul (phi 1) (phi a) = phi a ∧ skewMul (phi a) (phi 1) = phi a
    exact ⟨by simpa only [one_mul] using prodPhi 1 a ha,
      by simpa only [mul_one] using prodPhi a 1 oneInv⟩
  · intro x hx
    change ∀ h : G, h • (∑ t : G, x t) = ∑ t : G, x t
    intro h
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [leftSum x hx t, Finset.smul_sum]
    simp only [smul_comm h c, ← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => c • (g • x 1))
  · intro a _
    exact normSum a
  · funext t
    exact smul_zero c
  · intro a b
    funext t
    exact smul_add c a b
  · intro r a
    funext t
    change c • (r • a) = r • (c • a)
    rw [← mul_smul, mul_comm c r, mul_smul]
  · intro a _ b hb
    exact prodPhi a b hb
