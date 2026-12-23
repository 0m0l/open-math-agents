import OMAStatements.S_mo_376879
import Mathlib

namespace OMA.W274

open OMA.S_mo_376879 Polynomial
open scoped TensorProduct

section gen

variable {N : Type} [AddCommGroup N] [Module ℂ N] [Module ℂ[X] N] [IsScalarTower ℂ ℂ[X] N]

theorem mulBy_apply (f : ℂ[X]) (v : N) : mulBy ℂ[X] N f v = f • v := rfl

theorem kill (hsurj : ∀ v : N, ∃ u : N, (X : ℂ[X]) • u = v) :
    ∀ (n : ℕ) (T : Module.End ℂ N), IsDiffOpLe ℂ[X] n T → mulBy ℂ[X] N X * T = 0 → T = 0 := by
  intro n
  induction n with
  | zero =>
    intro T hT hx
    have h : opComm ℂ[X] T X = 0 := hT X
    have hTx : T * mulBy ℂ[X] N X = 0 := by
      have e : opComm ℂ[X] T X = T * mulBy ℂ[X] N X - mulBy ℂ[X] N X * T := rfl
      rw [e, hx, sub_zero] at h
      exact h
    ext v
    obtain ⟨u, rfl⟩ := hsurj v
    have := LinearMap.congr_fun hTx u
    rw [Module.End.mul_apply, mulBy_apply] at this
    simpa using this
  | succ k ih =>
    intro T hT hx
    have h : IsDiffOpLe ℂ[X] k (opComm ℂ[X] T X) := hT X
    have e : opComm ℂ[X] T X = T * mulBy ℂ[X] N X := by
      show T * mulBy ℂ[X] N X - mulBy ℂ[X] N X * T = _
      rw [hx, sub_zero]
    rw [e] at h
    have hTx := ih _ h (by rw [← mul_assoc, hx, zero_mul])
    ext v
    obtain ⟨u, rfl⟩ := hsurj v
    have := LinearMap.congr_fun hTx u
    rw [Module.End.mul_apply, mulBy_apply] at this
    simpa using this

theorem no_right_inv (hsurj : ∀ v : N, ∃ u : N, (X : ℂ[X]) • u = v)
    (v0 : N) (hv0 : v0 ≠ 0) (hxv : (X : ℂ[X]) • v0 = 0) (d : diffOp ℂ[X] N) :
    toDiffOp ℂ[X] N X * d ≠ 1 := by
  intro h
  have h' : mulBy ℂ[X] N X * d.1 = 1 := congrArg Subtype.val h
  obtain ⟨n, hn⟩ := d.2
  have hxT : mulBy ℂ[X] N X * opComm ℂ[X] d.1 X = 0 := by
    show mulBy ℂ[X] N X * (d.1 * mulBy ℂ[X] N X - mulBy ℂ[X] N X * d.1) = 0
    rw [mul_sub, ← mul_assoc, h', one_mul, mul_one, sub_self]
  have hT0 : opComm ℂ[X] d.1 X = 0 := by
    cases n with
    | zero => exact hn X
    | succ k => exact kill hsurj k _ (hn X) hxT
  have hdx : d.1 * mulBy ℂ[X] N X = 1 := by
    have e : d.1 * mulBy ℂ[X] N X - mulBy ℂ[X] N X * d.1 = 0 := hT0
    rw [h'] at e
    exact sub_eq_zero.mp e
  have := LinearMap.congr_fun hdx v0
  rw [Module.End.mul_apply, mulBy_apply, hxv, map_zero] at this
  exact hv0 (by simpa using this.symm)

end gen

noncomputable def shift : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ

def N2 : Type := Module.AEval' shift
def N1 : Type := Module.AEval' (0 : ℂ →ₗ[ℂ] ℂ)

noncomputable instance : AddCommGroup N2 := inferInstanceAs (AddCommGroup (Module.AEval' shift))
noncomputable instance : Module ℂ N2 := inferInstanceAs (Module ℂ (Module.AEval' shift))
noncomputable instance : Module ℂ[X] N2 := inferInstanceAs (Module ℂ[X] (Module.AEval' shift))
instance : IsScalarTower ℂ ℂ[X] N2 :=
  inferInstanceAs (IsScalarTower ℂ ℂ[X] (Module.AEval' shift))
noncomputable instance : AddCommGroup N1 :=
  inferInstanceAs (AddCommGroup (Module.AEval' (0 : ℂ →ₗ[ℂ] ℂ)))
noncomputable instance : Module ℂ N1 :=
  inferInstanceAs (Module ℂ (Module.AEval' (0 : ℂ →ₗ[ℂ] ℂ)))
noncomputable instance : Module ℂ[X] N1 :=
  inferInstanceAs (Module ℂ[X] (Module.AEval' (0 : ℂ →ₗ[ℂ] ℂ)))
instance : IsScalarTower ℂ ℂ[X] N1 :=
  inferInstanceAs (IsScalarTower ℂ ℂ[X] (Module.AEval' (0 : ℂ →ₗ[ℂ] ℂ)))

noncomputable def of2 : (ℕ → ℂ) ≃ₗ[ℂ] N2 := Module.AEval'.of shift
noncomputable def of1 : ℂ ≃ₗ[ℂ] N1 := Module.AEval'.of (0 : ℂ →ₗ[ℂ] ℂ)

theorem X_of2 (m : ℕ → ℂ) : (X : ℂ[X]) • of2 m = of2 (shift m) :=
  Module.AEval'.X_smul_of shift m
theorem X_of1 (m : ℂ) : (X : ℂ[X]) • of1 m = of1 ((0 : ℂ →ₗ[ℂ] ℂ) m) :=
  Module.AEval'.X_smul_of (0 : ℂ →ₗ[ℂ] ℂ) m
theorem C_N1 (t : ℂ) (c : N1) : (C t : ℂ[X]) • c = t • c :=
  Module.AEval.C_smul (R := ℂ) (M := ℂ) (0 : Module.End ℂ ℂ) t c

theorem surj2 : ∀ v : N2, ∃ u : N2, (X : ℂ[X]) • u = v := by
  intro v
  refine ⟨of2 (fun n => of2.symm v (n - 1)), ?_⟩
  rw [X_of2]
  have : shift (fun n => of2.symm v (n - 1)) = of2.symm v := by
    ext n
    simp [shift, LinearMap.funLeft_apply]
  rw [this, LinearEquiv.apply_symm_apply]

noncomputable def v0 : N2 := of2 (fun n => if n = 0 then 1 else 0)

theorem v0_ne : v0 ≠ 0 := by
  intro h
  have h2 : of2.symm v0 = 0 := by rw [h, map_zero]
  have := congrFun h2 0
  simp [v0] at this

theorem X_v0 : (X : ℂ[X]) • v0 = 0 := by
  rw [v0, X_of2]
  have : shift (fun n => if n = 0 then (1 : ℂ) else 0) = 0 := by
    ext n
    simp [shift, LinearMap.funLeft_apply]
  rw [this, map_zero]

theorem X_N1 (c : N1) : (X : ℂ[X]) • c = 0 := by
  obtain ⟨c', rfl⟩ := of1.surjective c
  have h := X_of1 c'
  rw [h]
  show of1 (0 : ℂ) = 0
  exact map_zero of1

theorem smul_N1 (r : ℂ[X]) (c : N1) :
    of1.symm (r • c) = r.coeff 0 * of1.symm c := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add r]
  rw [add_smul, mul_smul, X_N1, zero_add, C_N1, map_smul, smul_eq_mul]

theorem subsing : ∀ x : N1 ⊗[ℂ[X]] N2, x = 0 := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul a b =>
    obtain ⟨u, rfl⟩ := surj2 b
    rw [← TensorProduct.smul_tmul, X_N1, TensorProduct.zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

end OMA.W274

open OMA.S_mo_376879 Polynomial in
open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376879.main) := by
  intro h
  let instR : Module ℂ[X] (diffOp ℂ[X] OMA.W274.N2) :=
    Module.compHom (diffOp ℂ[X] OMA.W274.N2) (toDiffOp ℂ[X] OMA.W274.N2).toRingHom
  have instT : IsScalarTower ℂ ℂ[X] (diffOp ℂ[X] OMA.W274.N2) := ⟨fun c r m => by
    show (toDiffOp ℂ[X] OMA.W274.N2) (c • r) * m = c • ((toDiffOp ℂ[X] OMA.W274.N2) r * m)
    rw [map_smul, smul_mul_assoc]⟩
  have instT1 : IsScalarTower ℂ (diffOp ℂ[X] OMA.W274.N1) OMA.W274.N1 := ⟨fun c d x => rfl⟩
  obtain ⟨inst, _⟩ := h ℂ[X] OMA.W274.N1 OMA.W274.N2 OMA.W274.N1 (fun r m => rfl)
    (diffOp ℂ[X] OMA.W274.N2) (fun r m => rfl)
  -- the acting ring is trivial
  have hsub : ∀ a b : OMA.W274.N1 ⊗[ℂ[X]] OMA.W274.N2, a = b := fun a b => by
    rw [OMA.W274.subsing a, OMA.W274.subsing b]
  have h10 : (1 : diffOp ℂ[X] (OMA.W274.N1 ⊗[ℂ[X]] OMA.W274.N2)) = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact hsub _ _
  have hV : ∀ v : OMA.W274.N1 ⊗[ℂ[X]] (diffOp ℂ[X] OMA.W274.N2), v = 0 := by
    intro v
    calc v = (1 : diffOp ℂ[X] (OMA.W274.N1 ⊗[ℂ[X]] OMA.W274.N2)) • v := (one_smul _ v).symm
      _ = (0 : diffOp ℂ[X] (OMA.W274.N1 ⊗[ℂ[X]] OMA.W274.N2)) • v := by rw [h10]
      _ = 0 := zero_smul _ v
  -- a functional killing the right ideal generated by X
  have hnot : (1 : diffOp ℂ[X] OMA.W274.N2) ∉
      LinearMap.range (LinearMap.mulLeft ℂ (toDiffOp ℂ[X] OMA.W274.N2 X)) := by
    rintro ⟨d, hd⟩
    exact OMA.W274.no_right_inv OMA.W274.surj2 OMA.W274.v0 OMA.W274.v0_ne OMA.W274.X_v0 d hd
  obtain ⟨lam, hlam1, hlam0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hkill : ∀ y : diffOp ℂ[X] OMA.W274.N2, lam (toDiffOp ℂ[X] OMA.W274.N2 X * y) = 0 := by
    intro y
    have : lam (toDiffOp ℂ[X] OMA.W274.N2 X * y) ∈
        (LinearMap.range (LinearMap.mulLeft ℂ (toDiffOp ℂ[X] OMA.W274.N2 X))).map lam :=
      Submodule.mem_map_of_mem ⟨y, rfl⟩
    rw [hlam0] at this
    exact (Submodule.mem_bot ℂ).mp this
  have hlamr : ∀ (r : ℂ[X]) (d : diffOp ℂ[X] OMA.W274.N2),
      lam (r • d) = r.coeff 0 * lam d := by
    intro r d
    show lam ((toDiffOp ℂ[X] OMA.W274.N2) r * d) = _
    have e : (toDiffOp ℂ[X] OMA.W274.N2) r * d
        = toDiffOp ℂ[X] OMA.W274.N2 X * (toDiffOp ℂ[X] OMA.W274.N2 r.divX * d)
          + r.coeff 0 • d := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add r]
      rw [map_add, map_mul, add_mul, mul_assoc, Polynomial.C_eq_algebraMap, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [e, map_add, hkill, zero_add, map_smul, smul_eq_mul]
  let u := OMA.W274.of1.symm
  let f : OMA.W274.N1 →+ (diffOp ℂ[X] OMA.W274.N2) →+ ℂ :=
    AddMonoidHom.mk' (fun c => AddMonoidHom.mk' (fun d => lam d * u c)
      (fun a b => by rw [map_add, add_mul]))
      (fun a b => by
        ext d
        show lam d * u (a + b) = lam d * u a + lam d * u b
        rw [map_add, mul_add])
  have hf : ∀ (r : ℂ[X]) (m : OMA.W274.N1) (n : diffOp ℂ[X] OMA.W274.N2),
      f (r • m) n = f m (r • n) := by
    intro r m n
    show lam n * u (r • m) = lam (r • n) * u m
    rw [hlamr, OMA.W274.smul_N1]
    ring
  have key := congrArg (TensorProduct.liftAddHom f hf)
    (hV ((OMA.W274.of1 1) ⊗ₜ[ℂ[X]] (1 : diffOp ℂ[X] OMA.W274.N2)))
  rw [TensorProduct.liftAddHom_tmul, map_zero] at key
  have : lam 1 * u (OMA.W274.of1 1) = 0 := key
  rw [LinearEquiv.symm_apply_apply, mul_one] at this
  exact hlam1 this
