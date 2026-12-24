import OMAStatements.S_mo_278657
import Mathlib

section Solution

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Abelian
open scoped BigOperators
open OMA.S_mo_278657

namespace Mo278657

/-! ### 1. The path algebra `QAlg = ℂ(0 ⇉ 1 ⇉ 2)` and its representation theory -/

private inductive QPath : Type
  | e0 : QPath
  | e1 : QPath
  | e2 : QPath
  | a : Fin 2 → QPath
  | b : Fin 2 → QPath
  | ba : Fin 2 → Fin 2 → QPath

private def qpathEquiv :
    QPath ≃ Fin 3 ⊕ Fin 2 ⊕ Fin 2 ⊕ (Fin 2 × Fin 2) where
  toFun
    | .e0 => Sum.inl 0
    | .e1 => Sum.inl 1
    | .e2 => Sum.inl 2
    | .a s => Sum.inr (Sum.inl s)
    | .b t => Sum.inr (Sum.inr (Sum.inl t))
    | .ba t s => Sum.inr (Sum.inr (Sum.inr (t, s)))
  invFun
    | Sum.inl 0 => .e0
    | Sum.inl 1 => .e1
    | Sum.inl 2 => .e2
    | Sum.inr (Sum.inl s) => .a s
    | Sum.inr (Sum.inr (Sum.inl t)) => .b t
    | Sum.inr (Sum.inr (Sum.inr (t, s))) => .ba t s
  left_inv p := by cases p <;> rfl
  right_inv x := by
    rcases x with i | s | t | ⟨t, s⟩
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

private instance : Fintype QPath := Fintype.ofEquiv _ qpathEquiv.symm
private instance : DecidableEq QPath := Equiv.decidableEq qpathEquiv

private def QAlg : Type := QPath → ℂ

private instance : AddCommGroup QAlg := Pi.addCommGroup
private instance : Module ℂ QAlg := Pi.module QPath (fun _ => ℂ) ℂ
private instance : FiniteDimensional ℂ QAlg := Module.Finite.pi

private def qone : QAlg
  | .e0 => 1
  | .e1 => 1
  | .e2 => 1
  | _ => 0

private def qmul (x y : QAlg) : QAlg
  | .e0 => x .e0 * y .e0
  | .e1 => x .e1 * y .e1
  | .e2 => x .e2 * y .e2
  | .a s => x .e1 * y (.a s) + x (.a s) * y .e0
  | .b t => x .e2 * y (.b t) + x (.b t) * y .e1
  | .ba t s => x .e2 * y (.ba t s) + x (.b t) * y (.a s) + x (.ba t s) * y .e0

private lemma qAlg_ext {x y : QAlg} (h : ∀ p, x p = y p) : x = y := funext h

private instance : Ring QAlg where
  __ := (inferInstance : AddCommGroup QAlg)
  one := qone
  mul := qmul
  one_mul x := qAlg_ext fun p => by
    change qmul qone x p = x p; cases p <;> simp [qmul, qone]
  mul_one x := qAlg_ext fun p => by
    change qmul x qone p = x p; cases p <;> simp [qmul, qone]
  mul_assoc x y z := qAlg_ext fun p => by
    change qmul (qmul x y) z p = qmul x (qmul y z) p
    cases p <;> simp [qmul] <;> ring
  left_distrib x y z := qAlg_ext fun p => by
    change qmul x (fun q => y q + z q) p = qmul x y p + qmul x z p
    cases p <;> simp [qmul] <;> ring
  right_distrib x y z := qAlg_ext fun p => by
    change qmul (fun q => x q + y q) z p = qmul x z p + qmul y z p
    cases p <;> simp [qmul] <;> ring
  zero_mul x := qAlg_ext fun p => by
    change qmul (fun _ => 0) x p = 0; cases p <;> simp [qmul]
  mul_zero x := qAlg_ext fun p => by
    change qmul x (fun _ => 0) p = 0; cases p <;> simp [qmul]

private lemma qmul_def (x y : QAlg) (p : QPath) : (x * y) p = qmul x y p := rfl
private lemma qone_def (p : QPath) : (1 : QAlg) p = qone p := rfl
private lemma qzero_def (p : QPath) : (0 : QAlg) p = 0 := rfl
private lemma qadd_def (x y : QAlg) (p : QPath) : (x + y) p = x p + y p := rfl
private lemma qsmul_def (c : ℂ) (x : QAlg) (p : QPath) : (c • x) p = c * x p := rfl

private instance : Algebra ℂ QAlg :=
  Algebra.ofModule
    (fun c x y => qAlg_ext fun p => by
      change qmul (fun q => c * x q) y p = c * qmul x y p
      cases p <;> simp [qmul] <;> ring)
    (fun c x y => qAlg_ext fun p => by
      change qmul x (fun q => c * y q) p = c * qmul x y p
      cases p <;> simp [qmul] <;> ring)

private instance : IsNoetherianRing QAlg :=
  isNoetherian_of_tower ℂ (inferInstance : IsNoetherian ℂ QAlg)

private def qbasis (p : QPath) : QAlg := fun q => if q = p then 1 else 0

private lemma qbasis_apply (p q : QPath) : qbasis p q = if q = p then 1 else 0 := rfl

private lemma qAlg_eq_sum (x : QAlg) : x = ∑ p : QPath, x p • qbasis p :=
  qAlg_ext fun q => by
    have hsum : ∀ (s : Finset QPath) (f : QPath → QAlg), (∑ p ∈ s, f p) q = ∑ p ∈ s, f p q :=
      fun s f => Finset.induction_on s rfl fun a s ha ih => by
        rw [Finset.sum_insert ha, Finset.sum_insert ha, qadd_def, ih]
    rw [hsum]; simp [qsmul_def, qbasis_apply]
    simpa using (Finset.sum_ite_eq Finset.univ q x).symm

private lemma qone_eq : (1 : QAlg) = qbasis .e0 + qbasis .e1 + qbasis .e2 :=
  qAlg_ext fun p => by
    change qone p = qbasis .e0 p + qbasis .e1 p + qbasis .e2 p
    cases p <;> simp [qone, qbasis_apply]

private lemma isConnected_QAlg : IsConnectedRing QAlg := by
  refine ⟨⟨⟨0, 1, fun h => zero_ne_one (congr_fun h .e0)⟩⟩, fun e hidem hcent => ?_⟩
  have hca : ∀ s, e (.a s) = 0 := fun s => by
    have := congr_fun (hcent (qbasis .e0)) (.a s)
    simpa [qmul_def, qmul, qbasis_apply] using this
  have hcb : ∀ t, e (.b t) = 0 := fun t => by
    have := congr_fun (hcent (qbasis .e1)) (.b t)
    simpa [qmul_def, qmul, qbasis_apply] using this
  have hcba : ∀ t s, e (.ba t s) = 0 := fun t s => by
    have := congr_fun (hcent (qbasis .e0)) (.ba t s)
    simpa [qmul_def, qmul, qbasis_apply] using this
  have h10 : e .e1 = e .e0 := by
    have := congr_fun (hcent (qbasis (.a 0))) (.a 0)
    simpa [qmul_def, qmul, qbasis_apply] using this
  have h21 : e .e2 = e .e1 := by
    have := congr_fun (hcent (qbasis (.b 0))) (.b 0)
    simpa [qmul_def, qmul, qbasis_apply] using this
  have he0 : e .e0 * e .e0 = e .e0 := congr_fun hidem .e0
  have h01 : e .e0 = 0 ∨ e .e0 = 1 :=
    mul_eq_zero.mp (show e .e0 * (e .e0 - 1) = 0 by linear_combination he0) |>.imp id sub_eq_zero.mp
  rcases h01 with h0 | h1
  · left; refine qAlg_ext fun p => ?_
    cases p <;> simp [qzero_def, hca, hcb, hcba, h10, h21, h0]
  · right; refine qAlg_ext fun p => ?_
    cases p <;> simp [qone_def, qone, hca, hcb, hcba, h10, h21, h1]

/-- Opposite-quiver anti-automorphism `qop : QAlg ≃+* QAlgᵐᵒᵖ` swapping `0 ↔ 2`. -/
private def qop : QAlg → QAlg := fun x p =>
  match p with
  | .e0 => x .e2
  | .e1 => x .e1
  | .e2 => x .e0
  | .a s => x (.b s)
  | .b t => x (.a t)
  | .ba t s => x (.ba s t)

private lemma qop_qop (x : QAlg) : qop (qop x) = x :=
  qAlg_ext fun p => by cases p <;> rfl

private lemma qop_one : qop 1 = 1 :=
  qAlg_ext fun p => by cases p <;> rfl

private lemma qop_add (x y : QAlg) : qop (x + y) = qop x + qop y :=
  qAlg_ext fun p => by cases p <;> rfl

private lemma qop_smul (c : ℂ) (x : QAlg) : qop (c • x) = c • qop x :=
  qAlg_ext fun p => by cases p <;> rfl

private lemma qop_mul (x y : QAlg) : qop (x * y) = qop y * qop x :=
  qAlg_ext fun p => by
    change qop (qmul x y) p = qmul (qop y) (qop x) p
    cases p <;> simp [qop, qmul] <;> ring

/-! ### 2. Quiver representations, idempotent components, and wildness -/

private structure QRep : Type 1 where
  V0 : Type
  V1 : Type
  V2 : Type
  [g0 : AddCommGroup V0]
  [g1 : AddCommGroup V1]
  [g2 : AddCommGroup V2]
  [m0 : Module ℂ V0]
  [m1 : Module ℂ V1]
  [m2 : Module ℂ V2]
  α : Fin 2 → V0 →ₗ[ℂ] V1
  β : Fin 2 → V1 →ₗ[ℂ] V2

private instance (R : QRep) : AddCommGroup R.V0 := R.g0
private instance (R : QRep) : AddCommGroup R.V1 := R.g1
private instance (R : QRep) : AddCommGroup R.V2 := R.g2
private instance (R : QRep) : Module ℂ R.V0 := R.m0
private instance (R : QRep) : Module ℂ R.V1 := R.m1
private instance (R : QRep) : Module ℂ R.V2 := R.m2

private abbrev RepCarrier (R : QRep) : Type := R.V0 × R.V1 × R.V2

private instance (R : QRep) : AddCommGroup (RepCarrier R) :=
  inferInstanceAs (AddCommGroup (R.V0 × R.V1 × R.V2))

private def repSmul (R : QRep) (x : QAlg) (v : RepCarrier R) : RepCarrier R :=
  (x .e0 • v.1,
   x .e1 • v.2.1 + x (.a 0) • R.α 0 v.1 + x (.a 1) • R.α 1 v.1,
   x .e2 • v.2.2 + x (.b 0) • R.β 0 v.2.1 + x (.b 1) • R.β 1 v.2.1 +
     x (.ba 0 0) • R.β 0 (R.α 0 v.1) + x (.ba 0 1) • R.β 0 (R.α 1 v.1) +
     x (.ba 1 0) • R.β 1 (R.α 0 v.1) + x (.ba 1 1) • R.β 1 (R.α 1 v.1))

private instance repModInst (R : QRep) : Module QAlg (RepCarrier R) where
  smul := repSmul R
  one_smul v := by
    rcases v with ⟨v0, v1, v2⟩
    change repSmul R qone (v0, v1, v2) = (v0, v1, v2)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qone]
  mul_smul x y v := by
    rcases v with ⟨v0, v1, v2⟩
    change repSmul R (qmul x y) (v0, v1, v2) = repSmul R x (repSmul R y (v0, v1, v2))
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [repSmul, qmul, mul_smul]
    · simp only [repSmul, qmul, map_add, map_smul, smul_add, add_smul, mul_smul]; abel
    · simp only [repSmul, qmul, map_add, map_smul, smul_add, add_smul, mul_smul]; abel
  smul_zero x := by
    change repSmul R x (0, 0, 0) = (0, 0, 0)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul]
  smul_add x u v := by
    rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change x .e0 • (u0 + v0) = x .e0 • u0 + x .e0 • v0; simp [smul_add]
    · change (repSmul R x (u0 + v0, u1 + v1, u2 + v2)).2.1 =
        (repSmul R x (u0, u1, u2)).2.1 + (repSmul R x (v0, v1, v2)).2.1
      simp only [repSmul, smul_add, map_add]; abel
    · change (repSmul R x (u0 + v0, u1 + v1, u2 + v2)).2.2 =
        (repSmul R x (u0, u1, u2)).2.2 + (repSmul R x (v0, v1, v2)).2.2
      simp only [repSmul, smul_add, map_add]; abel
  add_smul x y v := by
    rcases v with ⟨v0, v1, v2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (x + y) .e0 • v0 = x .e0 • v0 + y .e0 • v0; simp [qadd_def, add_smul]
    · change (repSmul R (x + y) (v0, v1, v2)).2.1 =
        (repSmul R x (v0, v1, v2)).2.1 + (repSmul R y (v0, v1, v2)).2.1
      simp only [repSmul, qadd_def, add_smul]; abel
    · change (repSmul R (x + y) (v0, v1, v2)).2.2 =
        (repSmul R x (v0, v1, v2)).2.2 + (repSmul R y (v0, v1, v2)).2.2
      simp only [repSmul, qadd_def, add_smul]; abel
  zero_smul v := by
    rcases v with ⟨v0, v1, v2⟩
    change repSmul R 0 (v0, v1, v2) = (0, 0, 0)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qzero_def]

private lemma repSmul_def (R : QRep) (x : QAlg) (v : RepCarrier R) : x • v = repSmul R x v := rfl
private lemma repAdd_def (R : QRep) (u v : RepCarrier R) :
    u + v = (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2) := rfl
private lemma repZero_def (R : QRep) : (0 : RepCarrier R) = (0, 0, 0) := rfl

private instance (R : QRep) : Module ℂ (RepCarrier R) :=
  inferInstanceAs (Module ℂ (R.V0 × R.V1 × R.V2))

private lemma repCSmul_def (R : QRep) (c : ℂ) (v : RepCarrier R) :
    c • v = (c • v.1, c • v.2.1, c • v.2.2) := rfl

private instance repSTInst (R : QRep) : IsScalarTower ℂ QAlg (RepCarrier R) :=
  ⟨fun c x v => by
    rcases v with ⟨v0, v1, v2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (c • x) .e0 • v0 = c • (x .e0 • v0); simp [qsmul_def, mul_smul]
    · change (repSmul R (c • x) (v0, v1, v2)).2.1 = c • (repSmul R x (v0, v1, v2)).2.1
      simp [repSmul, qsmul_def, smul_add, mul_smul]
    · change (repSmul R (c • x) (v0, v1, v2)).2.2 = c • (repSmul R x (v0, v1, v2)).2.2
      simp [repSmul, qsmul_def, smul_add, mul_smul]⟩

private lemma fg_of_finDim (M : Type) [AddCommGroup M] [Module QAlg M]
    [Module ℂ M] [IsScalarTower ℂ QAlg M] [FiniteDimensional ℂ M] :
    Module.Finite QAlg M := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := M)
  refine ⟨⟨s, top_unique fun m _ => ?_⟩⟩
  have hm : m ∈ Submodule.span ℂ (s : Set M) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction (fun x hx => Submodule.subset_span hx) (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun c x _ hx => ?_) hm
  rw [← one_smul QAlg x, ← smul_assoc]
  exact Submodule.smul_mem _ (c • (1 : QAlg)) hx

private instance finDim_of_fg (M : Type) [AddCommGroup M] [Module QAlg M]
    [Module.Finite QAlg M] :
    let _ : Module ℂ M := Module.compHom M (algebraMap ℂ QAlg)
    FiniteDimensional ℂ M := by
  let _ : Module ℂ M := Module.compHom M (algebraMap ℂ QAlg)
  have : IsScalarTower ℂ QAlg M :=
    ⟨fun c x m => by
      show (c • x) • m = algebraMap ℂ QAlg c • (x • m)
      rw [Algebra.smul_def, mul_smul]⟩
  exact Module.Finite.trans QAlg M

private noncomputable def repToFG (R : QRep)
    [FiniteDimensional ℂ R.V0] [FiniteDimensional ℂ R.V1] [FiniteDimensional ℂ R.V2] :
    FGModuleCat.{0} QAlg :=
  have : FiniteDimensional ℂ (RepCarrier R) :=
    inferInstanceAs (FiniteDimensional ℂ (R.V0 × R.V1 × R.V2))
  have : Module.Finite QAlg (RepCarrier R) := fg_of_finDim (RepCarrier R)
  FGModuleCat.of QAlg (RepCarrier R)

private noncomputable def mkRepHom {R S : QRep}
    [FiniteDimensional ℂ R.V0] [FiniteDimensional ℂ R.V1] [FiniteDimensional ℂ R.V2]
    [FiniteDimensional ℂ S.V0] [FiniteDimensional ℂ S.V1] [FiniteDimensional ℂ S.V2]
    (f0 : R.V0 →ₗ[ℂ] S.V0) (f1 : R.V1 →ₗ[ℂ] S.V1) (f2 : R.V2 →ₗ[ℂ] S.V2)
    (hα : ∀ s, f1.comp (R.α s) = (S.α s).comp f0)
    (hβ : ∀ t, f2.comp (R.β t) = (S.β t).comp f1) :
    repToFG R ⟶ repToFG S :=
  InducedCategory.homMk <| ModuleCat.ofHom
    { toFun := fun v => (f0 v.1, f1 v.2.1, f2 v.2.2)
      map_add' := fun u v => Prod.ext (map_add _ _ _)
        (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun x v => by
        have ha : ∀ s u, f1 (R.α s u) = S.α s (f0 u) := fun s u =>
          LinearMap.congr_fun (hα s) u
        have hb : ∀ t u, f2 (R.β t u) = S.β t (f1 u) := fun t u =>
          LinearMap.congr_fun (hβ t) u
        change (f0 (repSmul R x v).1, f1 (repSmul R x v).2.1, f2 (repSmul R x v).2.2) =
          repSmul S x (f0 v.1, f1 v.2.1, f2 v.2.2)
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [repSmul, map_add, map_smul, ha, hb] }

private lemma repHom_comm {R S : QRep}
    (φ : RepCarrier R →ₗ[QAlg] RepCarrier S) :
    (∀ v0, (φ (v0, 0, 0)).2.1 = 0 ∧ (φ (v0, 0, 0)).2.2 = 0) ∧
    (∀ v1, (φ (0, v1, 0)).1 = 0 ∧ (φ (0, v1, 0)).2.2 = 0) ∧
    (∀ v2, (φ (0, 0, v2)).1 = 0 ∧ (φ (0, 0, v2)).2.1 = 0) ∧
    (∀ s v0, (φ (0, R.α s v0, 0)).2.1 = S.α s (φ (v0, 0, 0)).1) ∧
    (∀ t v1, (φ (0, 0, R.β t v1)).2.2 = S.β t (φ (0, v1, 0)).2.1) := by
  have he0 : ∀ v0 : R.V0,
      repSmul R (qbasis .e0) (v0, 0, 0) = ((v0, 0, 0) : RepCarrier R) := fun v0 => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qbasis_apply]
  have he1 : ∀ v1 : R.V1,
      repSmul R (qbasis .e1) (0, v1, 0) = ((0, v1, 0) : RepCarrier R) := fun v1 => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qbasis_apply]
  have he2 : ∀ v2 : R.V2,
      repSmul R (qbasis .e2) (0, 0, v2) = ((0, 0, v2) : RepCarrier R) := fun v2 => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qbasis_apply]
  refine ⟨fun v0 => ?_, fun v1 => ?_, fun v2 => ?_, fun s v0 => ?_, fun t v1 => ?_⟩
  · have h : φ (repSmul R (qbasis .e0) (v0, 0, 0)) =
        repSmul S (qbasis .e0) (φ (v0, 0, 0)) := φ.map_smul (qbasis .e0) (v0, 0, 0)
    rw [he0 v0] at h
    exact ⟨by simpa [repSmul, qbasis_apply] using congr_arg (fun w => w.2.1) h,
      by simpa [repSmul, qbasis_apply] using congr_arg (fun w => w.2.2) h⟩
  · have h : φ (repSmul R (qbasis .e1) (0, v1, 0)) =
        repSmul S (qbasis .e1) (φ (0, v1, 0)) := φ.map_smul (qbasis .e1) (0, v1, 0)
    rw [he1 v1] at h
    exact ⟨by simpa [repSmul, qbasis_apply] using congr_arg Prod.fst h,
      by simpa [repSmul, qbasis_apply] using congr_arg (fun w => w.2.2) h⟩
  · have h : φ (repSmul R (qbasis .e2) (0, 0, v2)) =
        repSmul S (qbasis .e2) (φ (0, 0, v2)) := φ.map_smul (qbasis .e2) (0, 0, v2)
    rw [he2 v2] at h
    exact ⟨by simpa [repSmul, qbasis_apply] using congr_arg Prod.fst h,
      by simpa [repSmul, qbasis_apply] using congr_arg (fun w => w.2.1) h⟩
  · have ha : repSmul R (qbasis (.a s)) (v0, 0, 0) = ((0, R.α s v0, 0) : RepCarrier R) := by
      fin_cases s <;> (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qbasis_apply])
    have h : φ (repSmul R (qbasis (.a s)) (v0, 0, 0)) =
        repSmul S (qbasis (.a s)) (φ (v0, 0, 0)) := φ.map_smul (qbasis (.a s)) (v0, 0, 0)
    rw [ha] at h
    have h2 := congr_arg (fun w => w.2.1) h
    fin_cases s <;> simpa [repSmul, qbasis_apply] using h2
  · have hb : repSmul R (qbasis (.b t)) (0, v1, 0) = ((0, 0, R.β t v1) : RepCarrier R) := by
      fin_cases t <;> (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qbasis_apply])
    have h : φ (repSmul R (qbasis (.b t)) (0, v1, 0)) =
        repSmul S (qbasis (.b t)) (φ (0, v1, 0)) := φ.map_smul (qbasis (.b t)) (0, v1, 0)
    rw [hb] at h
    have h2 := congr_arg (fun w => w.2.2) h
    fin_cases t <;> simpa [repSmul, qbasis_apply] using h2

private noncomputable def wildEntry (x : QAlg) : ℕ → ℕ → FreeAlgebra ℂ (Fin 2)
  | 0, 0 => algebraMap ℂ _ (x .e0)
  | 1, 1 => algebraMap ℂ _ (x .e0)
  | 2, 2 => algebraMap ℂ _ (x .e1)
  | 3, 3 => algebraMap ℂ _ (x .e1)
  | 4, 4 => algebraMap ℂ _ (x .e1)
  | 5, 5 => algebraMap ℂ _ (x .e2)
  | 2, 0 => algebraMap ℂ _ (x (.a 0))
  | 3, 1 => algebraMap ℂ _ (x (.a 0))
  | 3, 0 => algebraMap ℂ _ (x (.a 1))
  | 4, 1 => algebraMap ℂ _ (x (.a 1))
  | 5, 2 => algebraMap ℂ _ (x (.b 0))
  | 5, 3 => algebraMap ℂ _ (x (.b 0)) * FreeAlgebra.ι ℂ 0 + algebraMap ℂ _ (x (.b 1))
  | 5, 4 => algebraMap ℂ _ (x (.b 1)) * FreeAlgebra.ι ℂ 1
  | 5, 0 => algebraMap ℂ _ (x (.ba 0 0)) + algebraMap ℂ _ (x (.ba 0 1)) * FreeAlgebra.ι ℂ 0 +
      algebraMap ℂ _ (x (.ba 1 1))
  | 5, 1 => algebraMap ℂ _ (x (.ba 0 0)) * FreeAlgebra.ι ℂ 0 + algebraMap ℂ _ (x (.ba 1 0)) +
      algebraMap ℂ _ (x (.ba 1 1)) * FreeAlgebra.ι ℂ 1
  | _, _ => 0

private noncomputable def wildMat (x : QAlg) : Matrix (Fin 6) (Fin 6) (FreeAlgebra ℂ (Fin 2)) :=
  fun i j => wildEntry x i.1 j.1

private lemma wildMat_one : wildMat 1 = 1 :=
  Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [wildMat, wildEntry, qone_def, qone]

private lemma wildAlg_mul (r s : ℂ) :
    algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) r * algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) s =
      algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) (r * s) :=
  (map_mul (algebraMap ℂ (FreeAlgebra ℂ (Fin 2))) r s).symm

private lemma wildAlg_r (r s : ℂ) (u : FreeAlgebra ℂ (Fin 2)) :
    algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) r * u * algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) s =
      algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) (r * s) * u := by
  rw [mul_assoc, ← Algebra.commutes s u, ← mul_assoc, ← map_mul]

private lemma wildAlg_l (r s : ℂ) (u : FreeAlgebra ℂ (Fin 2)) :
    algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) r * (algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) s * u) =
      algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) (r * s) * u := by
  rw [← mul_assoc, ← map_mul]

private lemma wildEntry_mul_top (x y : QAlg) (m n : ℕ) (hm : m < 5) (hn : n < 6) :
    wildEntry (x * y) m n =
      wildEntry x m 0 * wildEntry y 0 n + wildEntry x m 1 * wildEntry y 1 n +
      wildEntry x m 2 * wildEntry y 2 n + wildEntry x m 3 * wildEntry y 3 n +
      wildEntry x m 4 * wildEntry y 4 n + wildEntry x m 5 * wildEntry y 5 n := by
  interval_cases m <;> interval_cases n <;>
    simp only [wildEntry, qmul_def, qmul, mul_zero, zero_mul, add_zero, zero_add,
      map_add, mul_add, wildAlg_mul] <;> abel

private lemma wildEntry_mul_bot (x y : QAlg) (n : ℕ) (hn : n < 6) :
    wildEntry (x * y) 5 n =
      wildEntry x 5 0 * wildEntry y 0 n + wildEntry x 5 1 * wildEntry y 1 n +
      wildEntry x 5 2 * wildEntry y 2 n + wildEntry x 5 3 * wildEntry y 3 n +
      wildEntry x 5 4 * wildEntry y 4 n + wildEntry x 5 5 * wildEntry y 5 n := by
  interval_cases n <;>
    simp only [wildEntry, qmul_def, qmul, mul_zero, add_zero, zero_add,
      map_add, add_mul, mul_add, wildAlg_mul, wildAlg_r, wildAlg_l] <;> abel

private lemma wildEntry_mul (x y : QAlg) (m n : ℕ) (hm : m < 6) (hn : n < 6) :
    wildEntry (x * y) m n =
      wildEntry x m 0 * wildEntry y 0 n + wildEntry x m 1 * wildEntry y 1 n +
      wildEntry x m 2 * wildEntry y 2 n + wildEntry x m 3 * wildEntry y 3 n +
      wildEntry x m 4 * wildEntry y 4 n + wildEntry x m 5 * wildEntry y 5 n := by
  by_cases h5 : m < 5
  · exact wildEntry_mul_top x y m n h5 hn
  · have : m = 5 := by omega
    subst this; exact wildEntry_mul_bot x y n hn

private lemma wildMat_mul (x y : QAlg) : wildMat (x * y) = wildMat x * wildMat y :=
  Matrix.ext fun i j => by
    rw [Matrix.mul_apply]
    have hsum : ∀ f : Fin 6 → FreeAlgebra ℂ (Fin 2),
        ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by
      simp [Fin.sum_univ_succ]; abel
    rw [hsum]; exact wildEntry_mul x y i.1 j.1 i.2 j.2

private lemma wildMat_smul (r : ℂ) (x : QAlg) : wildMat (r • x) = r • wildMat x :=
  Matrix.ext fun i j => by
    have hsc : ∀ (a : ℂ),
        algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) (r * a) =
          r • algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) a := fun a => by
      rw [map_mul, Algebra.smul_def]
    fin_cases i <;> fin_cases j <;>
      simp only [wildMat, wildEntry, Matrix.smul_apply, qsmul_def, hsc, smul_add, smul_mul_assoc,
        smul_zero]

private noncomputable def wildRho :
    QAlg →ₐ[ℂ] Matrix (Fin 6) (Fin 6) (FreeAlgebra ℂ (Fin 2)) where
  toFun := wildMat
  map_one' := wildMat_one
  map_mul' := wildMat_mul
  map_zero' := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [wildMat, wildEntry, qzero_def]
  map_add' x y := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [wildMat, wildEntry, Matrix.add_apply, qadd_def, map_add, add_mul, add_zero] <;>

      abel
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, wildMat_smul, wildMat_one,
      ← Algebra.algebraMap_eq_smul_one]

private noncomputable def wildRep (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (FreeAlgebra ℂ (Fin 2)) V] [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) V] : QRep where
  V0 := V × V
  V1 := V × V × V
  V2 := V
  α := fun s =>
    if s = 0 then
      { toFun := fun u => (u.1, u.2, 0)
        map_add' := fun u v => by ext <;> simp
        map_smul' := fun c u => by ext <;> simp }
    else
      { toFun := fun u => (0, u.1, u.2)
        map_add' := fun u v => by ext <;> simp
        map_smul' := fun c u => by ext <;> simp }
  β := fun t =>
    if t = 0 then
      { toFun := fun w => w.1 + (FreeAlgebra.ι ℂ (0 : Fin 2)) • w.2.1
        map_add' := fun u v => by simp [smul_add]; abel
        map_smul' := fun c u => by simp [smul_add, smul_comm c] }
    else
      { toFun := fun w => w.2.1 + (FreeAlgebra.ι ℂ (1 : Fin 2)) • w.2.2
        map_add' := fun u v => by simp [smul_add]; abel
        map_smul' := fun c u => by simp [smul_add, smul_comm c] }

private noncomputable def wildEquiv (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (FreeAlgebra ℂ (Fin 2)) V] [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) V] :
    (Fin 6 → V) ≃ₗ[ℂ] RepCarrier (wildRep V) where
  toFun v := ((v 0, v 1), (v 2, v 3, v 4), v 5)
  invFun w i :=
    match i with
    | 0 => w.1.1
    | 1 => w.1.2
    | 2 => w.2.1.1
    | 3 => w.2.1.2.1
    | 4 => w.2.1.2.2
    | 5 => w.2.2
  left_inv v := funext fun i => by fin_cases i <;> rfl
  right_inv w := by rcases w with ⟨⟨a, b⟩, ⟨c, d, e⟩, f⟩; rfl
  map_add' u v := rfl
  map_smul' c v := rfl

private lemma wildEquiv_smul (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (FreeAlgebra ℂ (Fin 2)) V] [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) V]
    (x : QAlg) (v : Fin 6 → V) :
    wildEquiv V (fun i => ∑ j, (wildRho x i j) • v j) = x • wildEquiv V v := by
  have hsum : ∀ f : Fin 6 → V,
      ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by
    simp [Fin.sum_univ_succ]; abel
  have halg : ∀ (r : ℂ) (u : V), (algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) r) • u = r • u :=
    fun r u => by rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  have hmul : ∀ (r : ℂ) (g : FreeAlgebra ℂ (Fin 2)) (u : V),
      (algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) r * g) • u = r • (g • u) :=
    fun r g u => by rw [mul_smul, halg]
  have hrho : ∀ i j, wildRho x i j = wildEntry x i.1 j.1 := fun _ _ => rfl
  have hwE : ∀ u : Fin 6 → V, wildEquiv V u = ((u 0, u 1), (u 2, u 3, u 4), u 5) := fun _ => rfl
  rw [repSmul_def, hwE, hwE]
  have hα0' : (wildRep V).α 0 (v 0, v 1) = ((v 0, v 1, 0) : V × V × V) := rfl
  have hα1' : (wildRep V).α 1 (v 0, v 1) = ((0, v 0, v 1) : V × V × V) := rfl
  have hβ0b : (wildRep V).β 0 ((wildRep V).α 1 (v 0, v 1)) =
      (FreeAlgebra.ι ℂ (0 : Fin 2) • v 0 : V) := by
    change (0 : V) + FreeAlgebra.ι ℂ (0 : Fin 2) • v 0 = _; rw [zero_add]
  have hβ1a : (wildRep V).β 1 ((wildRep V).α 0 (v 0, v 1)) = (v 1 : V) := by
    change v 1 + FreeAlgebra.ι ℂ (1 : Fin 2) • (0 : V) = v 1; rw [smul_zero, add_zero]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_)
  · simp only [hrho, wildEntry, hsum, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
      show (5 : Fin 6).1 = 5 from rfl, repSmul, zero_smul, add_zero, halg]; rfl
  · simp only [hrho, wildEntry, hsum, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
      show (5 : Fin 6).1 = 5 from rfl, repSmul, zero_smul, add_zero, zero_add, halg]; rfl
  · simp only [hrho, wildEntry, hsum, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
      show (5 : Fin 6).1 = 5 from rfl, repSmul, hα0', hα1', zero_smul, add_zero, halg]
    change x (.a 0) • v 0 + x .e1 • v 2 = (x .e1 • v 2 + x (.a 0) • v 0) + x (.a 1) • (0 : V)
    rw [smul_zero, add_zero]; exact add_comm _ _
  · simp only [hrho, wildEntry, hsum, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
      show (5 : Fin 6).1 = 5 from rfl, repSmul, hα0', hα1', zero_smul, add_zero, halg]
    change (x (.a 1) • v 0 + x (.a 0) • v 1) + x .e1 • v 3 =
      (x .e1 • v 3 + x (.a 0) • v 1) + x (.a 1) • v 0
    abel_nf
  · simp only [hrho, wildEntry, hsum, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
      show (5 : Fin 6).1 = 5 from rfl, repSmul, hα0', hα1', zero_smul, add_zero, zero_add, halg]
    change x (.a 1) • v 1 + x .e1 • v 4 = (x .e1 • v 4 + x (.a 0) • (0 : V)) + x (.a 1) • v 1
    rw [smul_zero, add_zero]; exact add_comm _ _
  · have hs1 : x (.b 0) • (wildRep V).β 0 (v 2, v 3, v 4) =
        x (.b 0) • v 2 + x (.b 0) • (FreeAlgebra.ι ℂ (0 : Fin 2) • v 3) := smul_add _ _ _
    have hs2 : x (.b 1) • (wildRep V).β 1 (v 2, v 3, v 4) =
        x (.b 1) • v 3 + x (.b 1) • (FreeAlgebra.ι ℂ (1 : Fin 2) • v 4) := smul_add _ _ _
    have hs3 : x (.ba 0 0) • (wildRep V).β 0 ((wildRep V).α 0 (v 0, v 1)) =
        x (.ba 0 0) • v 0 + x (.ba 0 0) • (FreeAlgebra.ι ℂ (0 : Fin 2) • v 1) := smul_add _ _ _
    have hs4 : x (.ba 1 1) • (wildRep V).β 1 ((wildRep V).α 1 (v 0, v 1)) =
        x (.ba 1 1) • v 0 + x (.ba 1 1) • (FreeAlgebra.ι ℂ (1 : Fin 2) • v 1) := smul_add _ _ _
    simp only [hrho, wildEntry, hsum, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
      show (5 : Fin 6).1 = 5 from rfl, repSmul, hs1, hs2, hs3, hs4, hβ0b, hβ1a,
      add_smul, halg, hmul]
    have hab : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : V),
        (a0 + a1 + a2) + (a3 + a4 + a5) + a6 + (a7 + a8) + a9 + a10 =
        a10 + (a6 + a7) + (a8 + a9) + (a0 + a3) + a1 + a4 + (a2 + a5) :=
      fun _ _ _ _ _ _ _ _ _ _ _ => by abel
    exact hab _ _ _ _ _ _ _ _ _ _ _

private lemma wildRep_full_faithful {V W : Type}
    [AddCommGroup V] [Module ℂ V] [Module (FreeAlgebra ℂ (Fin 2)) V]
    [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) V]
    [AddCommGroup W] [Module ℂ W] [Module (FreeAlgebra ℂ (Fin 2)) W]
    [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) W]
    (φ : RepCarrier (wildRep V) →ₗ[QAlg] RepCarrier (wildRep W)) :
    ∃ ψ : V →ₗ[FreeAlgebra ℂ (Fin 2)] W,
      ∀ v : RepCarrier (wildRep V),
        φ v = ((ψ v.1.1, ψ v.1.2), (ψ v.2.1.1, ψ v.2.1.2.1, ψ v.2.1.2.2), ψ v.2.2) := by
  obtain ⟨hc0, hc1, hc2, hα, hβ⟩ := repHom_comm φ
  have hclin : ∀ (c : ℂ) (v : RepCarrier (wildRep V)), φ (c • v) = c • φ v := fun c v => by
    conv_lhs => rw [← one_smul QAlg v]
    rw [← smul_assoc, φ.map_smul, smul_assoc, one_smul]
  let mk0 : V → V → RepCarrier (wildRep V) := fun a b => ((a, b), (0, 0, 0), 0)
  let mk1 : V → V → V → RepCarrier (wildRep V) := fun c d e => ((0, 0), (c, d, e), 0)
  let mk2 : V → RepCarrier (wildRep V) := fun u => ((0, 0), (0, 0, 0), u)
  let ψ : V →ₗ[ℂ] W :=
    { toFun := fun u => (φ (mk2 u)).2.2
      map_add' := fun u v => by
        have h : mk2 (u + v) = mk2 u + mk2 v :=
          Prod.ext (Prod.ext (zero_add 0).symm (zero_add 0).symm)
            (Prod.ext (Prod.ext (zero_add 0).symm (Prod.ext (zero_add 0).symm (zero_add 0).symm)) rfl)
        rw [h, φ.map_add]; rfl
      map_smul' := fun c u => by
        have h : mk2 (c • u) = c • mk2 u :=
          Prod.ext (Prod.ext (smul_zero c).symm (smul_zero c).symm)
            (Prod.ext (Prod.ext (smul_zero c).symm (Prod.ext (smul_zero c).symm (smul_zero c).symm)) rfl)
        rw [h, hclin]; rfl }
  have hα0 : ∀ a b : V, (φ (mk1 a b 0)).2.1 = ((φ (mk0 a b)).1.1, (φ (mk0 a b)).1.2, 0) :=
    fun a b => hα 0 (a, b)
  have hα1 : ∀ a b : V, (φ (mk1 0 a b)).2.1 = (0, (φ (mk0 a b)).1.1, (φ (mk0 a b)).1.2) :=
    fun a b => hα 1 (a, b)
  have hβ0 : ∀ c d e : V,
      ψ (c + (FreeAlgebra.ι ℂ (0 : Fin 2)) • d) =
        (φ (mk1 c d e)).2.1.1 + (FreeAlgebra.ι ℂ (0 : Fin 2)) • (φ (mk1 c d e)).2.1.2.1 :=
    fun c d e => hβ 0 (c, d, e)
  have hβ1 : ∀ c d e : V,
      ψ (d + (FreeAlgebra.ι ℂ (1 : Fin 2)) • e) =
        (φ (mk1 c d e)).2.1.2.1 + (FreeAlgebra.ι ℂ (1 : Fin 2)) • (φ (mk1 c d e)).2.1.2.2 :=
    fun c d e => hβ 1 (c, d, e)
  have hf0 : ∀ a b : V, (φ (mk0 a b)).1 = (ψ a, ψ b) := by
    intro a b
    have hmid : ∀ u : V, (φ (mk0 u 0)).1.2 = 0 ∧ (φ (mk0 0 u)).1.1 = 0 ∧
        (φ (mk0 0 u)).1.2 = (φ (mk0 u 0)).1.1 := fun u => by
      have eq := (hα1 u 0).symm.trans (hα0 0 u)
      exact ⟨congr_arg (fun z => z.2.2) eq, (congr_arg Prod.fst eq).symm,
        (congr_arg (fun z => z.2.1) eq).symm⟩
    have hψ : ∀ u : V, (φ (mk0 u 0)).1.1 = ψ u := fun u => by
      have p := hβ0 u 0 0
      rw [hα0 u 0, (hmid u).1, smul_zero, add_zero, smul_zero, add_zero] at p
      exact p.symm
    have hadd : mk0 a b = mk0 a 0 + mk0 0 b :=
      Prod.ext (Prod.ext (add_zero a).symm (zero_add b).symm)
        (Prod.ext (Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm (add_zero 0).symm))
          (add_zero 0).symm)
    rw [hadd, φ.map_add, repAdd_def]
    exact Prod.ext (by change (φ (mk0 a 0)).1.1 + (φ (mk0 0 b)).1.1 = ψ a; simp [(hmid b).2.1, hψ a])
      (by change (φ (mk0 a 0)).1.2 + (φ (mk0 0 b)).1.2 = ψ b; simp [(hmid a).1, (hmid b).2.2, hψ b])
  have hf1 : ∀ c d e : V, (φ (mk1 c d e)).2.1 = (ψ c, ψ d, ψ e) := by
    intro c d e
    have p1 : (φ (mk1 c 0 0)).2.1 = (ψ c, 0, 0) := by rw [hα0 c 0, hf0 c 0, map_zero]
    have p2 : (φ (mk1 0 d 0)).2.1 = (0, ψ d, 0) := by rw [hα0 0 d, hf0 0 d, map_zero]
    have p3 : (φ (mk1 0 0 e)).2.1 = (0, 0, ψ e) := by rw [hα1 0 e, hf0 0 e, map_zero]
    have hadd : mk1 c d e = mk1 c 0 0 + mk1 0 d 0 + mk1 0 0 e := by
      refine Prod.ext (Prod.ext (by change (0 : V) = 0 + 0 + 0; simp)
        (by change (0 : V) = 0 + 0 + 0; simp))
        (Prod.ext (Prod.ext (by change c = c + 0 + 0; simp)
          (Prod.ext (by change d = 0 + d + 0; simp) (by change e = 0 + 0 + e; simp)))
          (by change (0 : V) = 0 + 0 + 0; simp))
    rw [hadd, φ.map_add, φ.map_add]
    exact Prod.ext (by change (φ (mk1 c 0 0)).2.1.1 + (φ (mk1 0 d 0)).2.1.1 + (φ (mk1 0 0 e)).2.1.1 = ψ c; simp [p1, p2, p3])
      (Prod.ext (by change (φ (mk1 c 0 0)).2.1.2.1 + (φ (mk1 0 d 0)).2.1.2.1 + (φ (mk1 0 0 e)).2.1.2.1 = ψ d; simp [p1, p2, p3])
        (by change (φ (mk1 c 0 0)).2.1.2.2 + (φ (mk1 0 d 0)).2.1.2.2 + (φ (mk1 0 0 e)).2.1.2.2 = ψ e; simp [p1, p2, p3]))
  have hX : ∀ u : V, ψ ((FreeAlgebra.ι ℂ (0 : Fin 2)) • u) =
      (FreeAlgebra.ι ℂ (0 : Fin 2)) • ψ u := fun u => by
    simpa [hf1 0 u 0] using hβ0 0 u 0
  have hY : ∀ u : V, ψ ((FreeAlgebra.ι ℂ (1 : Fin 2)) • u) =
      (FreeAlgebra.ι ℂ (1 : Fin 2)) • ψ u := fun u => by
    simpa [hf1 0 0 u] using hβ1 0 0 u
  have hR : ∀ (r : FreeAlgebra ℂ (Fin 2)) (u : V), ψ (r • u) = r • ψ u := fun r => by
    refine FreeAlgebra.induction ℂ (Fin 2)
      (fun c u => by
        have hc : ∀ {U : Type} [AddCommGroup U] [Module ℂ U] [Module (FreeAlgebra ℂ (Fin 2)) U]
            [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) U] (z : U),
            (algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) c) • z = c • z := fun z => by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
        rw [hc, ψ.map_smul, hc])
      (fun i u => by fin_cases i; exacts [hX u, hY u])
      (fun r1 r2 ih1 ih2 u => by rw [mul_smul, ih1, ih2, mul_smul])
      (fun r1 r2 ih1 ih2 u => by rw [add_smul, ψ.map_add, ih1, ih2, add_smul]) r
  refine ⟨{ toFun := ψ, map_add' := ψ.map_add, map_smul' := hR }, fun v => ?_⟩
  rcases v with ⟨⟨a, b⟩, ⟨c, d, e⟩, f⟩
  have hv : (((a, b), (c, d, e), f) : RepCarrier (wildRep V)) = mk0 a b + mk1 c d e + mk2 f :=
    Prod.ext (Prod.ext (by change a = a + 0 + 0; simp) (by change b = b + 0 + 0; simp))
      (Prod.ext (Prod.ext (by change c = 0 + c + 0; simp)
        (Prod.ext (by change d = 0 + d + 0; simp) (by change e = 0 + e + 0; simp)))
        (by change f = 0 + 0 + f; simp))
  rw [hv, φ.map_add, φ.map_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have e1 : (φ (mk1 c d e)).1 = 0 := (hc1 (c, d, e)).1
    have e2 : (φ (mk2 f)).1 = 0 := (hc2 f).1
    dsimp only [Prod.fst_add]; rw [hf0 a b, e1, e2]
    exact Prod.ext (by change ψ a + 0 + 0 = ψ (a + 0 + 0); simp)
      (by change ψ b + 0 + 0 = ψ (b + 0 + 0); simp)
  · have e0 : (φ (mk0 a b)).2.1 = 0 := (hc0 (a, b)).1
    have e2 : (φ (mk2 f)).2.1 = 0 := (hc2 f).2
    dsimp only [Prod.snd_add, Prod.fst_add]; rw [e0, hf1 c d e, e2]
    exact Prod.ext (by change 0 + ψ c + 0 = ψ (0 + c + 0); simp)
      (Prod.ext (by change 0 + ψ d + 0 = ψ (0 + d + 0); simp)
        (by change 0 + ψ e + 0 = ψ (0 + e + 0); simp))
  · have e0 : (φ (mk0 a b)).2.2 = 0 := (hc0 (a, b)).2
    have e1 : (φ (mk1 c d e)).2.2 = 0 := (hc1 (c, d, e)).2
    dsimp only [Prod.snd_add]; rw [e0, e1, zero_add, zero_add]
    have hzf : ∀ u : V, (0 : V) + 0 + u = u := fun u => by rw [zero_add, zero_add]
    exact congr_arg ψ (hzf f).symm

private instance wildRep_fd0 (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (FreeAlgebra ℂ (Fin 2)) V] [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ (wildRep V).V0 :=
  inferInstanceAs (FiniteDimensional ℂ (V × V))

private instance wildRep_fd1 (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (FreeAlgebra ℂ (Fin 2)) V] [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ (wildRep V).V1 :=
  inferInstanceAs (FiniteDimensional ℂ (V × V × V))

private instance wildRep_fd2 (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (FreeAlgebra ℂ (Fin 2)) V] [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ (wildRep V).V2 :=
  inferInstanceAs (FiniteDimensional ℂ V)

private noncomputable def wildTensorIso {V : Type}
    [AddCommGroup V] [Module ℂ V] [Module (FreeAlgebra ℂ (Fin 2)) V]
    [IsScalarTower ℂ (FreeAlgebra ℂ (Fin 2)) V] [FiniteDimensional ℂ V]
    {M : FGModuleCat.{0} QAlg} (hM : IsWildTensorModule ℂ wildRho V M) :
    repToFG (wildRep V) ≅ M := by
  let e : (Fin 6 → V) →+ M.obj := Classical.choose hM
  have he := Classical.choose_spec hM
  let eA : (Fin 6 → V) ≃+ M.obj := AddEquiv.ofBijective e he.1
  let d : RepCarrier (wildRep V) ≃+ M.obj := (wildEquiv V).symm.toAddEquiv.trans eA
  have hd : ∀ (a : QAlg) (w : RepCarrier (wildRep V)), d (a • w) = a • d w := fun a w => by
    obtain ⟨v, rfl⟩ := (wildEquiv V).surjective w
    rw [← wildEquiv_smul]
    simpa [d, eA] using he.2.2 a v
  let dQ : RepCarrier (wildRep V) ≃ₗ[QAlg] M.obj :=
    { d with map_smul' := hd }
  exact InducedCategory.isoMk dQ.toModuleIso

private lemma isIndecomposable_iff_idempotent {C : Type*} [Category C] [Abelian C] (X : C) :
    IsIndecomposableObj X ↔
      ¬ IsZero X ∧ ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X := by
  constructor
  · rintro ⟨hnz, hind⟩
    refine ⟨hnz, fun e he => ?_⟩
    let e2 : X ⟶ X := 𝟙 X - e
    have he12 : e ≫ e2 = 0 := by simp [e2, he]
    have he21 : e2 ≫ e = 0 := by simp [e2, he]
    have he22 : e2 ≫ e2 = e2 := by
      simp [e2, Preadditive.sub_comp, Preadditive.comp_sub, he]
    let K1 := kernel e2
    let K2 := kernel e
    let i1 : K1 ⟶ X := kernel.ι e2
    let i2 : K2 ⟶ X := kernel.ι e
    let p1 : X ⟶ K1 := kernel.lift e2 e he12
    let p2 : X ⟶ K2 := kernel.lift e e2 he21
    have hp1i1 : i1 ≫ p1 = 𝟙 K1 := by
      rw [← cancel_mono i1, Category.assoc, kernel.lift_ι, Category.id_comp]
      have hc : i1 ≫ 𝟙 X - i1 ≫ e = 0 := by
        simpa [i1, e2, Preadditive.comp_sub] using kernel.condition e2
      simpa using (sub_eq_zero.mp hc).symm
    have hp2i2 : i2 ≫ p2 = 𝟙 K2 := by
      rw [← cancel_mono i2, Category.assoc, kernel.lift_ι, Category.id_comp]
      simp [i2, e2, Preadditive.comp_sub, kernel.condition e]
    have hp1i2 : i2 ≫ p1 = 0 := by
      rw [← cancel_mono i1]; simp [p1, i1, i2, kernel.condition e]
    have hp2i1 : i1 ≫ p2 = 0 := by
      rw [← cancel_mono i2]; simp [p2, i1, i2, kernel.condition e2]
    let iso : X ≅ K1 ⊞ K2 :=
      { hom := biprod.lift p1 p2
        inv := biprod.desc i1 i2
        hom_inv_id := by simp [p1, p2, i1, i2, e2]
        inv_hom_id := by ext <;> simp [hp1i1, hp2i2, hp1i2, hp2i1] }
    rcases hind K1 K2 ⟨iso⟩ with h1 | h2
    · left
      have : p1 = 0 := h1.eq_of_tgt _ _
      simpa [p1, i1] using congr_arg (· ≫ i1) this
    · right
      have : p2 = 0 := h2.eq_of_tgt _ _
      have he20 : e2 = 0 := by simpa [p2, i2] using congr_arg (· ≫ i2) this
      exact (sub_eq_zero.mp he20).symm
  · rintro ⟨hnz, hidem⟩
    refine ⟨hnz, fun A B ⟨iso⟩ => ?_⟩
    let e : X ⟶ X := iso.hom ≫ biprod.fst ≫ biprod.inl ≫ iso.inv
    have he : e ≫ e = e := by simp [e]
    rcases hidem e he with h0 | h1
    · left
      refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
      have := congr_arg (fun f => biprod.inl ≫ iso.inv ≫ f ≫ iso.hom ≫ biprod.fst) h0
      simpa [e] using this
    · right
      refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
      have := congr_arg (fun f => biprod.inr ≫ iso.inv ≫ f ≫ iso.hom ≫ biprod.snd) h1
      simpa [e] using this.symm

private lemma isWild_QAlg : IsWildAlgebra ℂ QAlg := by
  refine ⟨6, wildRho, ?_, ?_, ?_⟩
  · intro V _ _ _ _ _
    refine ⟨repToFG (wildRep V), (wildEquiv V).toLinearMap.toAddMonoidHom,
      (wildEquiv V).bijective, fun c v => ?_, wildEquiv_smul V⟩
    change wildEquiv V (c • v) = algebraMap ℂ QAlg c • wildEquiv V v
    rw [map_smul, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  · intro V _ _ _ _ M _ hM hind
    let iso := wildTensorIso hM
    rw [isIndecomposable_iff_idempotent] at hind ⊢
    rcases hind with ⟨hnz, hidem⟩
    refine ⟨fun hz => hnz ?_, fun e he => ?_⟩
    · refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
      ext u
      have hz' : IsZero (repToFG (wildRep V)) := hz.of_iso iso
      have h0 : 𝟙 (repToFG (wildRep V)) = 0 := hz'.eq_of_src _ _
      exact congr_arg (fun w : RepCarrier (wildRep V) => w.2.2)
        (ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom h0) ((0, 0), (0, 0, 0), u))
    · let e' : repToFG (wildRep V) ⟶ repToFG (wildRep V) := iso.hom ≫ e ≫ iso.inv
      obtain ⟨ψ, hψ⟩ := wildRep_full_faithful e'.hom.hom
      have hψ2 : ModuleCat.ofHom ψ ≫ ModuleCat.ofHom ψ = ModuleCat.ofHom ψ := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
        have h1 : e' ≫ e' = e' := by
          simp only [e', Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% he]
        have h2 : (e'.hom.hom (e'.hom.hom ((0, 0), (0, 0, 0), u))).2.2 =
            (e'.hom.hom ((0, 0), (0, 0, 0), u)).2.2 :=
          congr_arg (fun w : RepCarrier (wildRep V) => w.2.2)
            (LinearMap.congr_fun
              (congr_arg (fun f : repToFG (wildRep V) ⟶ repToFG (wildRep V) => f.hom.hom) h1)
              ((0, 0), (0, 0, 0), u))
        have h3 : (e'.hom.hom ((0, 0), (0, 0, 0), u)).2.2 = ψ u :=
          congr_arg (fun w : RepCarrier (wildRep V) => w.2.2) (hψ ((0, 0), (0, 0, 0), u))
        have h4 : (e'.hom.hom (e'.hom.hom ((0, 0), (0, 0, 0), u))).2.2 =
            ψ (e'.hom.hom ((0, 0), (0, 0, 0), u)).2.2 :=
          congr_arg (fun w : RepCarrier (wildRep V) => w.2.2)
            (hψ (e'.hom.hom ((0, 0), (0, 0, 0), u)))
        change ψ (ψ u) = ψ u
        rw [← h3, ← h4, h2]
      rcases hidem (ModuleCat.ofHom ψ) hψ2 with h0 | h1
      · left
        have he' : e' = 0 := by
          apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
          have hψ0 : ∀ u, ψ u = 0 := fun u =>
            LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom h0) u
          rcases v with ⟨⟨a, b⟩, ⟨c, d, f⟩, g⟩
          have hv := hψ ((a, b), (c, d, f), g)
          dsimp only at hv
          rw [hψ0 a, hψ0 b, hψ0 c, hψ0 d, hψ0 f, hψ0 g] at hv
          exact hv
        simpa [e'] using congr_arg (fun f => iso.inv ≫ f ≫ iso.hom) he'
      · right
        have he' : e' = 𝟙 _ := by
          apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
          have hψ1 : ∀ u, ψ u = u := fun u =>
            LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom h1) u
          rcases v with ⟨⟨a, b⟩, ⟨c, d, f⟩, g⟩
          have hv := hψ ((a, b), (c, d, f), g)
          dsimp only at hv
          rw [hψ1 a, hψ1 b, hψ1 c, hψ1 d, hψ1 f, hψ1 g] at hv
          exact hv
        simpa [e'] using congr_arg (fun f => iso.inv ≫ f ≫ iso.hom) he'
  · intro V _ _ _ _ W _ _ _ _ M N _ _ hM hN ⟨hMN⟩
    let iso : repToFG (wildRep V) ≅ repToFG (wildRep W) :=
      wildTensorIso hM ≪≫ hMN ≪≫ (wildTensorIso hN).symm
    obtain ⟨ψ, hψ⟩ := wildRep_full_faithful iso.hom.hom.hom
    obtain ⟨ξ, hξ⟩ := wildRep_full_faithful iso.inv.hom.hom
    refine ⟨LinearEquiv.ofLinearMap ψ ξ (LinearMap.ext fun w => ?_) (LinearMap.ext fun v => ?_)⟩
    · have h1 := LinearMap.congr_fun
        (congr_arg (fun f : repToFG (wildRep W) ⟶ repToFG (wildRep W) => f.hom.hom) iso.inv_hom_id)
        (((0, 0), (0, 0, 0), w) : RepCarrier (wildRep W))
      have h' : (iso.hom.hom.hom (iso.inv.hom.hom ((0, 0), (0, 0, 0), w))).2.2 = w :=
        congr_arg (fun z : RepCarrier (wildRep W) => z.2.2) h1
      have ha : (iso.inv.hom.hom ((0, 0), (0, 0, 0), w)).2.2 = ξ w :=
        congr_arg (fun z : RepCarrier (wildRep V) => z.2.2) (hξ ((0, 0), (0, 0, 0), w))
      have hb : (iso.hom.hom.hom (iso.inv.hom.hom ((0, 0), (0, 0, 0), w))).2.2 =
          ψ (iso.inv.hom.hom ((0, 0), (0, 0, 0), w)).2.2 :=
        congr_arg (fun z : RepCarrier (wildRep W) => z.2.2)
          (hψ (iso.inv.hom.hom ((0, 0), (0, 0, 0), w)))
      change ψ (ξ w) = w; rw [← ha, ← hb, h']
    · have h1 := LinearMap.congr_fun
        (congr_arg (fun f : repToFG (wildRep V) ⟶ repToFG (wildRep V) => f.hom.hom) iso.hom_inv_id)
        (((0, 0), (0, 0, 0), v) : RepCarrier (wildRep V))
      have h' : (iso.inv.hom.hom (iso.hom.hom.hom ((0, 0), (0, 0, 0), v))).2.2 = v :=
        congr_arg (fun z : RepCarrier (wildRep V) => z.2.2) h1
      have ha : (iso.hom.hom.hom ((0, 0), (0, 0, 0), v)).2.2 = ψ v :=
        congr_arg (fun z : RepCarrier (wildRep W) => z.2.2) (hψ ((0, 0), (0, 0, 0), v))
      have hb : (iso.inv.hom.hom (iso.hom.hom.hom ((0, 0), (0, 0, 0), v))).2.2 =
          ξ (iso.hom.hom.hom ((0, 0), (0, 0, 0), v)).2.2 :=
        congr_arg (fun z : RepCarrier (wildRep V) => z.2.2)
          (hξ (iso.hom.hom.hom ((0, 0), (0, 0, 0), v)))
      change ξ (ψ v) = v; rw [← ha, ← hb, h']

/-! ### 3. Idempotent components, basic projectives, projective resolutions, and hereditariness -/

private def idemPath : Fin 3 → QPath
  | 0 => .e0
  | 1 => .e1
  | 2 => .e2

private lemma idemPath_mul (i j : Fin 3) :
    qbasis (idemPath i) * qbasis (idemPath j) = if i = j then qbasis (idemPath i) else 0 := by
  fin_cases i <;> fin_cases j <;>
    (refine qAlg_ext fun p => ?_;
     cases p <;> simp [idemPath, qmul_def, qzero_def, qmul, qbasis_apply])

private abbrev qModToC (M : Type*) [AddCommGroup M] [Module QAlg M] : Module ℂ M :=
  Module.compHom M (algebraMap ℂ QAlg)

private def idemComp (i : Fin 3) (M : Type*) [AddCommGroup M] [Module QAlg M] :
    @Submodule ℂ M _ _ (qModToC M) :=
  letI : Module ℂ M := qModToC M
  { carrier := {m | qbasis (idemPath i) • m = m}
    add_mem' := fun {a b} ha hb => by
      change qbasis (idemPath i) • (a + b) = a + b
      rw [smul_add, ha, hb]
    zero_mem' := smul_zero _
    smul_mem' := fun c {a} ha => by
      change qbasis (idemPath i) • (algebraMap ℂ QAlg c • a) = algebraMap ℂ QAlg c • a
      rw [← mul_smul, ← Algebra.commutes, mul_smul, ha] }

private lemma idem_proj_mem (i : Fin 3) {M : Type*} [AddCommGroup M] [Module QAlg M] (m : M) :
    qbasis (idemPath i) • m ∈ idemComp i M := by
  change qbasis (idemPath i) • (qbasis (idemPath i) • m) = qbasis (idemPath i) • m
  rw [← mul_smul, idemPath_mul, if_pos rfl]

private def modArrow0 (s : Fin 2) {M : Type*} [AddCommGroup M] [Module QAlg M]
    (x : idemComp 0 M) : idemComp 1 M :=
  ⟨qbasis (.a s) • x.1, by
    change qbasis .e1 • (qbasis (.a s) • x.1) = qbasis (.a s) • x.1
    rw [← mul_smul]
    congr 1; refine qAlg_ext fun p => ?_
    change qmul (qbasis .e1) (qbasis (.a s)) p = qbasis (.a s) p
    cases p <;> simp [qmul, qbasis_apply]⟩

private def modArrow1 (t : Fin 2) {M : Type*} [AddCommGroup M] [Module QAlg M]
    (y : idemComp 1 M) : idemComp 2 M :=
  ⟨qbasis (.b t) • y.1, by
    change qbasis .e2 • (qbasis (.b t) • y.1) = qbasis (.b t) • y.1
    rw [← mul_smul]
    congr 1; refine qAlg_ext fun p => ?_
    change qmul (qbasis .e2) (qbasis (.b t)) p = qbasis (.b t) p
    cases p <;> simp [qmul, qbasis_apply]⟩

private def projSubmod (i : Fin 3) : Submodule QAlg QAlg :=
  LinearMap.range
    ({ toFun := fun x : QAlg => x * qbasis (idemPath i)
       map_add' := fun x y => add_mul x y _
       map_smul' := fun r x => mul_assoc r x _ } : QAlg →ₗ[QAlg] QAlg)

private lemma mem_projSubmod_iff (i : Fin 3) (x : QAlg) :
    x ∈ projSubmod i ↔ x * qbasis (idemPath i) = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change (y * qbasis (idemPath i)) * qbasis (idemPath i) = y * qbasis (idemPath i)
    rw [mul_assoc, idemPath_mul, if_pos rfl]
  · exact fun h => ⟨x, h⟩

private lemma projective_projSubmod (i : Fin 3) : Module.Projective QAlg (projSubmod i) := by
  refine Module.Projective.of_split
    (projSubmod i).subtype
    { toFun := fun x => ⟨x * qbasis (idemPath i), x, rfl⟩
      map_add' := fun x y => Subtype.ext (add_mul x y _)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x _) }
    (LinearMap.ext fun x => Subtype.ext ((mem_projSubmod_iff i x.1).mp x.2))

/-- Canonical 2-term projective resolution built from `ℂ`-bases of the three vertex spaces. -/
private noncomputable abbrev basisK0 (ι0 ι1 ι2 : Type) : Type :=
  (ι0 →₀ projSubmod 0) × (ι1 →₀ projSubmod 1) × (ι2 →₀ projSubmod 2)

private noncomputable abbrev basisK1 (ι0 ι1 : Type) : Type :=
  ((Fin 2 × ι0) →₀ projSubmod 1) × ((Fin 2 × ι1) →₀ projSubmod 2)

private noncomputable instance (ι0 ι1 ι2 : Type) : AddCommGroup (basisK0 ι0 ι1 ι2) :=
  inferInstanceAs (AddCommGroup ((_ →₀ _) × (_ →₀ _) × (_ →₀ _)))

private noncomputable instance (ι0 ι1 ι2 : Type) : Module QAlg (basisK0 ι0 ι1 ι2) :=
  inferInstanceAs (Module QAlg ((_ →₀ _) × (_ →₀ _) × (_ →₀ _)))

private noncomputable instance (ι0 ι1 ι2 : Type) : Module ℂ (basisK0 ι0 ι1 ι2) :=
  inferInstanceAs (Module ℂ ((_ →₀ _) × (_ →₀ _) × (_ →₀ _)))

private noncomputable instance (ι0 ι1 ι2 : Type) : IsScalarTower ℂ QAlg (basisK0 ι0 ι1 ι2) :=
  inferInstanceAs (IsScalarTower ℂ QAlg ((_ →₀ _) × (_ →₀ _) × (_ →₀ _)))

private noncomputable instance (ι0 ι1 : Type) : AddCommGroup (basisK1 ι0 ι1) :=
  inferInstanceAs (AddCommGroup ((_ →₀ _) × (_ →₀ _)))

private noncomputable instance (ι0 ι1 : Type) : Module QAlg (basisK1 ι0 ι1) :=
  inferInstanceAs (Module QAlg ((_ →₀ _) × (_ →₀ _)))

private noncomputable instance (ι0 ι1 : Type) : Module ℂ (basisK1 ι0 ι1) :=
  inferInstanceAs (Module ℂ ((_ →₀ _) × (_ →₀ _)))

private noncomputable instance (ι0 ι1 : Type) : IsScalarTower ℂ QAlg (basisK1 ι0 ι1) :=
  inferInstanceAs (IsScalarTower ℂ QAlg ((_ →₀ _) × (_ →₀ _)))

private lemma finsupp_sum_smul_left {ι : Type} {P N : Type}
    [AddCommGroup P] [Module QAlg P] [AddCommGroup N] [Module QAlg N]
    (a : QAlg) (f : ι →₀ P) (g : ι → P →ₗ[QAlg] N) :
    (a • f).sum (fun x r => g x r) = a • f.sum (fun x r => g x r) := by
  rw [Finsupp.sum_smul_index' (fun x => (g x).map_zero), Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun x _ => (g x).map_smul a (f x)

private lemma projective_finsupp (ι : Type) {P : Type} [AddCommGroup P] [Module QAlg P]
    (hP : Module.Projective QAlg P) : Module.Projective QAlg (ι →₀ P) :=
  Module.Projective.of_lifting_property fun {E X} _ _ _ _ f g hg => by
    have hlift : ∀ idx : ι, ∃ h : P →ₗ[QAlg] E, f.comp h = g.comp (Finsupp.lsingle idx) :=
      fun idx => Module.projective_lifting_property f (g.comp (Finsupp.lsingle idx)) hg
    choose h hh using hlift
    refine ⟨{ toFun := fun u => u.sum fun idx p => h idx p
              map_add' := fun u v =>
                Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)
              map_smul' := fun a u => finsupp_sum_smul_left a u h },
      Finsupp.lhom_ext' fun idx => LinearMap.ext fun p => ?_⟩
    have hs1 : (Finsupp.single idx p).sum (fun k q => h k q) = h idx p :=
      Finsupp.sum_single_index (map_zero (h idx))
    change f ((Finsupp.single idx p).sum fun k q => h k q) = (g.comp (Finsupp.lsingle idx)) p
    rw [hs1]; exact LinearMap.congr_fun (hh idx) p

private lemma projective_basisK0 (ι0 ι1 ι2 : Type) :
    Module.Projective QAlg (basisK0 ι0 ι1 ι2) := by
  have := projective_finsupp ι0 (projective_projSubmod 0)
  have := projective_finsupp ι1 (projective_projSubmod 1)
  have := projective_finsupp ι2 (projective_projSubmod 2)
  change Module.Projective QAlg
    ((ι0 →₀ projSubmod 0) × (ι1 →₀ projSubmod 1) × (ι2 →₀ projSubmod 2))
  infer_instance

private lemma projective_basisK1 (ι0 ι1 : Type) :
    Module.Projective QAlg (basisK1 ι0 ι1) := by
  have := projective_finsupp (Fin 2 × ι0) (projective_projSubmod 1)
  have := projective_finsupp (Fin 2 × ι1) (projective_projSubmod 2)
  change Module.Projective QAlg
    ((Fin 2 × ι0 →₀ projSubmod 1) × (Fin 2 × ι1 →₀ projSubmod 2))
  infer_instance

private lemma mem_proj0 (x : QAlg) :
    x ∈ projSubmod 0 ↔
      x .e1 = 0 ∧ x .e2 = 0 ∧ (∀ t, x (.b t) = 0) := by
  rw [mem_projSubmod_iff]
  constructor
  · intro h
    refine ⟨by simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h .e1).symm,
      by simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h .e2).symm,
      fun t => by
        simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h (.b t)).symm⟩
  · rintro ⟨h1, h2, hb⟩
    refine qAlg_ext fun p => ?_
    change qmul x (qbasis .e0) p = x p
    cases p <;> simp [qmul, qbasis_apply, h1, h2, hb]

private lemma mem_proj1 (x : QAlg) :
    x ∈ projSubmod 1 ↔
      x .e0 = 0 ∧ x .e2 = 0 ∧ (∀ s, x (.a s) = 0) ∧ (∀ t s, x (.ba t s) = 0) := by
  rw [mem_projSubmod_iff]
  constructor
  · intro h
    refine ⟨by simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h .e0).symm,
      by simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h .e2).symm,
      fun s => by
        simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h (.a s)).symm,
      fun t s => by
        simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h (.ba t s)).symm⟩
  · rintro ⟨h0, h2, ha, hba⟩
    refine qAlg_ext fun p => ?_
    change qmul x (qbasis .e1) p = x p
    cases p <;> simp [qmul, qbasis_apply, h0, h2, ha, hba]

private lemma mem_proj2 (x : QAlg) :
    x ∈ projSubmod 2 ↔
      x .e0 = 0 ∧ x .e1 = 0 ∧ (∀ s, x (.a s) = 0) ∧ (∀ t, x (.b t) = 0) ∧
        (∀ t s, x (.ba t s) = 0) := by
  rw [mem_projSubmod_iff]
  constructor
  · intro h
    refine ⟨by simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h .e0).symm,
      by simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h .e1).symm,
      fun s => by
        simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h (.a s)).symm,
      fun t => by
        simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h (.b t)).symm,
      fun t s => by
        simpa [qmul_def, qmul, idemPath, qbasis_apply] using (congr_fun h (.ba t s)).symm⟩
  · rintro ⟨h0, h1, ha, hb, hba⟩
    refine qAlg_ext fun p => ?_
    change qmul x (qbasis .e2) p = x p
    cases p <;> simp [qmul, qbasis_apply, h0, h1, ha, hb, hba]

private def pIdem (i : Fin 3) : projSubmod i :=
  ⟨qbasis (idemPath i), (mem_projSubmod_iff i _).mpr (by rw [idemPath_mul, if_pos rfl])⟩

private def pMulA (s : Fin 2) : projSubmod 1 →ₗ[QAlg] projSubmod 0 where
  toFun r := ⟨r.1 * qbasis (.a s), (mem_proj0 _).mpr <| by
    refine ⟨?_, ?_, fun t => ?_⟩ <;>
      simp [qmul_def, qmul, qbasis_apply]⟩
  map_add' r1 r2 := Subtype.ext (add_mul r1.1 r2.1 _)
  map_smul' a r := Subtype.ext (mul_assoc a r.1 _)

private def pMulB (t : Fin 2) : projSubmod 2 →ₗ[QAlg] projSubmod 1 where
  toFun r := ⟨r.1 * qbasis (.b t), (mem_proj1 _).mpr <| by
    refine ⟨?_, ?_, fun s => ?_, fun t' s => ?_⟩ <;>
      simp [qmul_def, qmul, qbasis_apply]⟩
  map_add' r1 r2 := Subtype.ext (add_mul r1.1 r2.1 _)
  map_smul' a r := Subtype.ext (mul_assoc a r.1 _)

private noncomputable def basisResEps {M : Type} [AddCommGroup M] [Module QAlg M]
    {ι0 ι1 ι2 : Type}
    (b0 : @Module.Basis ι0 ℂ (idemComp 0 M) _ _ _)
    (b1 : @Module.Basis ι1 ℂ (idemComp 1 M) _ _ _)
    (b2 : @Module.Basis ι2 ℂ (idemComp 2 M) _ _ _) :
    basisK0 ι0 ι1 ι2 →ₗ[QAlg] M :=
  let g : ∀ (i : Fin 3), idemComp i M → projSubmod i →ₗ[QAlg] M := fun _ v =>
    { toFun := fun r => r.1 • v.1
      map_add' := fun r1 r2 => add_smul r1.1 r2.1 v.1
      map_smul' := fun a r => mul_smul a r.1 v.1 }
  { toFun := fun u =>
      u.1.sum (fun i r => g 0 (b0 i) r) + u.2.1.sum (fun j r => g 1 (b1 j) r) +
        u.2.2.sum (fun l r => g 2 (b2 l) r)
    map_add' := fun u v => by
      change (u.1 + v.1).sum _ + (u.2.1 + v.2.1).sum _ + (u.2.2 + v.2.2).sum _ = _
      simp only [Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)]
      abel
    map_smul' := fun a u => by
      change (a • u.1).sum _ + (a • u.2.1).sum _ + (a • u.2.2).sum _ = a • (_ + _ + _)
      rw [finsupp_sum_smul_left a u.1 (fun i => g 0 (b0 i)),
        finsupp_sum_smul_left a u.2.1 (fun j => g 1 (b1 j)),
        finsupp_sum_smul_left a u.2.2 (fun l => g 2 (b2 l)), smul_add, smul_add] }

private noncomputable def basisResD {M : Type} [AddCommGroup M] [Module QAlg M]
    {ι0 ι1 ι2 : Type}
    (b0 : @Module.Basis ι0 ℂ (idemComp 0 M) _ _ _)
    (b1 : @Module.Basis ι1 ℂ (idemComp 1 M) _ _ _)
    (b2 : @Module.Basis ι2 ℂ (idemComp 2 M) _ _ _) :
    basisK1 ι0 ι1 →ₗ[QAlg] basisK0 ι0 ι1 ι2 :=
  let dA0 : Fin 2 × ι0 → projSubmod 1 →ₗ[QAlg] (ι0 →₀ projSubmod 0) := fun p =>
    (Finsupp.lsingle p.2).comp (pMulA p.1)
  let dA1 : Fin 2 × ι0 → projSubmod 1 →ₗ[QAlg] (ι1 →₀ projSubmod 1) := fun p =>
    { toFun := fun r => (b1.repr (modArrow0 p.1 (b0 p.2))).mapRange (fun c => c • r) (zero_smul _ _)
      map_add' := fun r1 r2 => by ext j; simp [smul_add]
      map_smul' := fun a r => Finsupp.ext fun j => Subtype.ext <| by
        change (b1.repr (modArrow0 p.1 (b0 p.2)) j) • (a * r.1) =
          a * ((b1.repr (modArrow0 p.1 (b0 p.2)) j) • r.1)
        rw [Algebra.mul_smul_comm] }
  let dB1 : Fin 2 × ι1 → projSubmod 2 →ₗ[QAlg] (ι1 →₀ projSubmod 1) := fun p =>
    (Finsupp.lsingle p.2).comp (pMulB p.1)
  let dB2 : Fin 2 × ι1 → projSubmod 2 →ₗ[QAlg] (ι2 →₀ projSubmod 2) := fun p =>
    { toFun := fun r => (b2.repr (modArrow1 p.1 (b1 p.2))).mapRange (fun c => c • r) (zero_smul _ _)
      map_add' := fun r1 r2 => by ext l; simp [smul_add]
      map_smul' := fun a r => Finsupp.ext fun l => Subtype.ext <| by
        change (b2.repr (modArrow1 p.1 (b1 p.2)) l) • (a * r.1) =
          a * ((b2.repr (modArrow1 p.1 (b1 p.2)) l) • r.1)
        rw [Algebra.mul_smul_comm] }
  { toFun := fun w =>
      (w.1.sum (fun p r => dA0 p r),
       w.2.sum (fun p r => dB1 p r) - w.1.sum (fun p r => dA1 p r),
       -w.2.sum (fun p r => dB2 p r))
    map_add' := fun w1 w2 => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact Finsupp.sum_add_index' (fun p => map_zero (dA0 p)) (fun p => map_add (dA0 p))
      · have hb := Finsupp.sum_add_index' (f := w1.2) (g := w2.2) (h := fun p r => dB1 p r)
          (fun p => map_zero (dB1 p)) (fun p => map_add (dB1 p))
        have ha := Finsupp.sum_add_index' (f := w1.1) (g := w2.1) (h := fun p r => dA1 p r)
          (fun p => map_zero (dA1 p)) (fun p => map_add (dA1 p))
        change (w1.2 + w2.2).sum (fun p r => dB1 p r) - (w1.1 + w2.1).sum (fun p r => dA1 p r) =
          (w1.2.sum (fun p r => dB1 p r) - w1.1.sum (fun p r => dA1 p r)) +
          (w2.2.sum (fun p r => dB1 p r) - w2.1.sum (fun p r => dA1 p r))
        rw [hb, ha]; abel
      · have hb := Finsupp.sum_add_index' (f := w1.2) (g := w2.2) (h := fun p r => dB2 p r)
          (fun p => map_zero (dB2 p)) (fun p => map_add (dB2 p))
        change -(w1.2 + w2.2).sum (fun p r => dB2 p r) =
          -w1.2.sum (fun p r => dB2 p r) + -w2.2.sum (fun p r => dB2 p r)
        rw [hb]; abel
    map_smul' := fun a w => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (a • w.1).sum _ = a • w.1.sum _; exact finsupp_sum_smul_left a w.1 dA0
      · change (a • w.2).sum _ - (a • w.1).sum _ = a • (_ - _)
        rw [finsupp_sum_smul_left a w.2 dB1, finsupp_sum_smul_left a w.1 dA1, smul_sub]
      · change -(a • w.2).sum _ = a • (-_)
        rw [finsupp_sum_smul_left a w.2 dB2, smul_neg] }

private lemma basisRes_exact {M : Type} [AddCommGroup M] [Module QAlg M]
    {ι0 ι1 ι2 : Type}
    (b0 : @Module.Basis ι0 ℂ (idemComp 0 M) _ _ _)
    (b1 : @Module.Basis ι1 ℂ (idemComp 1 M) _ _ _)
    (b2 : @Module.Basis ι2 ℂ (idemComp 2 M) _ _ _) :
    Function.Injective (basisResD b0 b1 b2) ∧
      Function.Surjective (basisResEps b0 b1 b2) ∧
      LinearMap.range (basisResD b0 b1 b2) = LinearMap.ker (basisResEps b0 b1 b2) := by
  classical
  let _ : Module ℂ M := qModToC M
  have hcsmul : ∀ (c : ℂ) (x : QAlg) (m : M), (c • x) • m = x • (algebraMap ℂ QAlg c • m) :=
    fun c x m => by rw [Algebra.smul_def, Algebra.commutes, mul_smul]
  have hsum_app : ∀ (s : Finset (Fin 2)) (f : Fin 2 → QAlg) (p : QPath),
      (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := fun s f p =>
    Finset.induction_on s rfl fun a s ha ih => by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, qadd_def, ih]
  have hp0_decomp : ∀ r : projSubmod 0,
      r.1 = r.1 .e0 • qbasis .e0 + ∑ s : Fin 2, r.1 (.a s) • qbasis (.a s) +
        ∑ t : Fin 2, ∑ s : Fin 2, r.1 (.ba t s) • qbasis (.ba t s) := fun r => by
    obtain ⟨h1, h2, hb⟩ := (mem_proj0 r.1).mp r.2
    refine qAlg_ext fun p => ?_
    simp only [qadd_def, hsum_app, qsmul_def, qbasis_apply]
    cases p with
    | e0 => simp | e1 => simp [h1] | e2 => simp [h2]
    | a s => simp [eq_comm] | b t => simp [hb]
    | ba t s => fin_cases t <;> fin_cases s <;> simp
  have hp1_decomp : ∀ r : projSubmod 1,
      r.1 = r.1 .e1 • qbasis .e1 + ∑ t : Fin 2, r.1 (.b t) • qbasis (.b t) := fun r => by
    obtain ⟨h0, h2, ha, hba'⟩ := (mem_proj1 r.1).mp r.2
    refine qAlg_ext fun p => ?_
    simp only [qadd_def, hsum_app, qsmul_def, qbasis_apply]
    cases p <;> simp [h0, h2, ha, hba', eq_comm]
  have hp2_decomp : ∀ r : projSubmod 2, r.1 = r.1 .e2 • qbasis .e2 := fun r => by
    obtain ⟨h0, h1, ha, hb, hba'⟩ := (mem_proj2 r.1).mp r.2
    refine qAlg_ext fun p => ?_
    cases p <;> simp [qsmul_def, qbasis_apply, h0, h1, ha, hb, hba']
  have hpMulA_coeff : ∀ (s : Fin 2) (r : projSubmod 1),
      (pMulA s r).1 .e0 = 0 ∧
      (∀ s', (pMulA s r).1 (.a s') = if s' = s then r.1 .e1 else 0) ∧
      (∀ t s', (pMulA s r).1 (.ba t s') = if s' = s then r.1 (.b t) else 0) := fun s r => by
    refine ⟨?_, fun s' => ?_, fun t s' => ?_⟩ <;>
      simp [pMulA, qmul_def, qmul, qbasis_apply]
  have hpMulB_coeff : ∀ (t : Fin 2) (r : projSubmod 2),
      (pMulB t r).1 .e1 = 0 ∧
      (∀ t', (pMulB t r).1 (.b t') = if t' = t then r.1 .e2 else 0) := fun t r => by
    refine ⟨?_, fun t' => ?_⟩ <;>
      simp [pMulB, qmul_def, qmul, qbasis_apply]
  -- 1. Injectivity of `basisResD`
  have hinj : Function.Injective (basisResD b0 b1 b2) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w1, w2⟩ hw
    have hw0 : ∀ i : ι0, (w1.sum fun p r => Finsupp.single p.2 (pMulA p.1 r)) i = 0 := fun i =>
      congr_arg (fun z => z.1 i) hw
    have hw1_zero : w1 = 0 := by
      refine Finsupp.ext fun ⟨s, i⟩ => ?_
      have h0i := hw0 i
      have ha : ((w1.sum fun p r => Finsupp.single p.2 (pMulA p.1 r)) i).1 (.a s) =
          (w1 (s, i)).1 .e1 := by
        rw [Finsupp.sum, Finsupp.finsetSum_apply]
        have hval : ∀ (S : Finset (Fin 2 × ι0)) (F : Fin 2 × ι0 → projSubmod 0) (q : QPath),
            (∑ p ∈ S, F p).1 q = ∑ p ∈ S, (F p).1 q := fun S F q =>
          Finset.induction_on S rfl fun a S ha ih => by
            rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congr_arg (_ + ·) ih
        rw [hval]
        trans ∑ p ∈ w1.support, (if p = (s, i) then (w1 (s, i)).1 .e1 else 0)
        · refine Finset.sum_congr rfl fun ⟨s', i'⟩ _ => ?_
          by_cases hi : i' = i
          · subst hi; by_cases hs : s' = s
            · subst hs; simp [(hpMulA_coeff s' (w1 (s', i'))).2.1 s']
            · simp [hs, Ne.symm hs, (hpMulA_coeff s' (w1 (s', i'))).2.1 s]
          · simp [hi]; rfl
        · by_cases hm : (s, i) ∈ w1.support
          · simp [hm]
          · simp [hm, Finsupp.notMem_support_iff.mp hm]; rfl
      have hbt : ∀ t, ((w1.sum fun p r => Finsupp.single p.2 (pMulA p.1 r)) i).1 (.ba t s) =
          (w1 (s, i)).1 (.b t) := fun t => by
        rw [Finsupp.sum, Finsupp.finsetSum_apply]
        have hval : ∀ (S : Finset (Fin 2 × ι0)) (F : Fin 2 × ι0 → projSubmod 0) (q : QPath),
            (∑ p ∈ S, F p).1 q = ∑ p ∈ S, (F p).1 q := fun S F q =>
          Finset.induction_on S rfl fun a S ha ih => by
            rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congr_arg (_ + ·) ih
        rw [hval]
        trans ∑ p ∈ w1.support, (if p = (s, i) then (w1 (s, i)).1 (.b t) else 0)
        · refine Finset.sum_congr rfl fun ⟨s', i'⟩ _ => ?_
          by_cases hi : i' = i
          · subst hi; by_cases hs : s' = s
            · subst hs; simp [(hpMulA_coeff s' (w1 (s', i'))).2.2 t s']
            · simp [hs, Ne.symm hs, (hpMulA_coeff s' (w1 (s', i'))).2.2 t s]
          · simp [hi]; rfl
        · by_cases hm : (s, i) ∈ w1.support
          · simp [hm]
          · simp [hm, Finsupp.notMem_support_iff.mp hm]; rfl
      have he1 : (w1 (s, i)).1 .e1 = 0 := by rw [← ha, h0i]; rfl
      have hb' : ∀ t, (w1 (s, i)).1 (.b t) = 0 := fun t => by rw [← hbt t, h0i]; rfl
      apply Subtype.ext
      rw [hp1_decomp (w1 (s, i))]; simp [he1, hb']
    subst hw1_zero
    have hw1 : ∀ j : ι1, (w2.sum fun p r => Finsupp.single p.2 (pMulB p.1 r)) j = 0 := fun j => by
      have hj := congr_arg (fun z => z.2.1 j) hw
      change (w2.sum (fun p r => Finsupp.single p.2 (pMulB p.1 r)) -
        (0 : Fin 2 × ι0 →₀ projSubmod 1).sum _) j = 0 at hj
      rwa [Finsupp.sum_zero_index, sub_zero] at hj
    have hw2_zero : w2 = 0 := by
      refine Finsupp.ext fun ⟨t, j⟩ => ?_
      have h1j := hw1 j
      have hb' : ((w2.sum fun p r => Finsupp.single p.2 (pMulB p.1 r)) j).1 (.b t) =
          (w2 (t, j)).1 .e2 := by
        rw [Finsupp.sum, Finsupp.finsetSum_apply]
        have hval : ∀ (S : Finset (Fin 2 × ι1)) (F : Fin 2 × ι1 → projSubmod 1) (q : QPath),
            (∑ p ∈ S, F p).1 q = ∑ p ∈ S, (F p).1 q := fun S F q =>
          Finset.induction_on S rfl fun a S ha ih => by
            rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congr_arg (_ + ·) ih
        rw [hval]
        trans ∑ p ∈ w2.support, (if p = (t, j) then (w2 (t, j)).1 .e2 else 0)
        · refine Finset.sum_congr rfl fun ⟨t', j'⟩ _ => ?_
          by_cases hj : j' = j
          · subst hj; by_cases ht : t' = t
            · subst ht; simp [(hpMulB_coeff t' (w2 (t', j'))).2 t']
            · simp [ht, Ne.symm ht, (hpMulB_coeff t' (w2 (t', j'))).2 t]
          · simp [hj]; rfl
        · by_cases hm : (t, j) ∈ w2.support
          · simp [hm]
          · simp [hm, Finsupp.notMem_support_iff.mp hm]; rfl
      have he2 : (w2 (t, j)).1 .e2 = 0 := by rw [← hb', h1j]; rfl
      apply Subtype.ext
      rw [hp2_decomp (w2 (t, j))]; simp [he2]
    subst hw2_zero; rfl
  -- 2. Surjectivity of `basisResEps`
  have hsurj : Function.Surjective (basisResEps b0 b1 b2) := fun m => by
    let m0 : idemComp 0 M := ⟨qbasis .e0 • m, idem_proj_mem 0 m⟩
    let m1 : idemComp 1 M := ⟨qbasis .e1 • m, idem_proj_mem 1 m⟩
    let m2 : idemComp 2 M := ⟨qbasis .e2 • m, idem_proj_mem 2 m⟩
    let u0 : ι0 →₀ projSubmod 0 := (b0.repr m0).mapRange (fun c => c • pIdem 0) (zero_smul _ _)
    let u1 : ι1 →₀ projSubmod 1 := (b1.repr m1).mapRange (fun c => c • pIdem 1) (zero_smul _ _)
    let u2 : ι2 →₀ projSubmod 2 := (b2.repr m2).mapRange (fun c => c • pIdem 2) (zero_smul _ _)
    refine ⟨(u0, u1, u2), ?_⟩
    have hpart : ∀ (k : Fin 3) {ι : Type} (bk : Module.Basis ι ℂ (idemComp k M))
        (mk : idemComp k M),
        ((bk.repr mk).mapRange (fun c => c • pIdem k) (zero_smul _ _)).sum
          (fun i (r : projSubmod k) => r.1 • (bk i).1) = mk.1 := by
      intro k ι bk mk
      rw [@Finsupp.sum_mapRange_index ι ℂ (projSubmod k) M _ _ _
        (fun c => c • pIdem k) (zero_smul _ _) (bk.repr mk)
        (fun i r => r.1 • (bk i).1) (fun i => zero_smul QAlg (bk i).1)]
      have hrepr : (bk.repr mk).sum (fun i c => c • bk i) = mk := bk.linearCombination_repr mk
      have := congr_arg Subtype.val hrepr
      rw [Finsupp.sum, Submodule.coe_sum] at this
      rw [Finsupp.sum, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((bk.repr mk i) • qbasis (idemPath k)) • (bk i).1 =
        algebraMap ℂ QAlg (bk.repr mk i) • (bk i).1
      rw [hcsmul, ← mul_smul, ← Algebra.commutes, mul_smul, (bk i).2]
    change u0.sum (fun i r => r.1 • (b0 i).1) + u1.sum (fun j r => r.1 • (b1 j).1) +
      u2.sum (fun l r => r.1 • (b2 l).1) = m
    rw [hpart 0 b0 m0, hpart 1 b1 m1, hpart 2 b2 m2]
    simp only [m0, m1, m2, ← add_smul, ← qone_eq, one_smul]
  -- 3. `eps ∘ d = 0`
  let epsL := basisResEps b0 b1 b2
  let dL := basisResD b0 b1 b2
  have hcomp : ∀ w, epsL (dL w) = 0 := by
    have hA : ∀ (p : Fin 2 × ι0) (r : projSubmod 1),
        epsL (dL (Finsupp.single p r, 0)) = 0 := by
      rintro ⟨s, i⟩ r
      have hdA : dL (Finsupp.single (s, i) r, 0) =
          (Finsupp.single i (pMulA s r),
           -((b1.repr (modArrow0 s (b0 i))).mapRange (fun c => c • r) (zero_smul _ _)),
           0) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact Finsupp.sum_single_index (by simp)
        · change (0 : Fin 2 × ι1 →₀ _).sum _ - (Finsupp.single (s, i) r).sum _ = _
          rw [Finsupp.sum_zero_index, zero_sub]
          exact congr_arg Neg.neg (Finsupp.sum_single_index (by ext; simp))
        · change -(0 : Fin 2 × ι1 →₀ _).sum _ = 0
          rw [Finsupp.sum_zero_index, neg_zero]
      rw [hdA]
      change (Finsupp.single i (pMulA s r)).sum (fun i' r' => r'.1 • (b0 i').1) +
        (-((b1.repr (modArrow0 s (b0 i))).mapRange (fun c => c • r) (zero_smul _ _))).sum
          (fun j r' => r'.1 • (b1 j).1) +
        (0 : M) = 0
      rw [add_zero, @Finsupp.sum_single_index ι0 (projSubmod 0) M _ _ i (pMulA s r)
          (fun i' r' => r'.1 • (b0 i').1) (zero_smul _ _),
        show (-((b1.repr (modArrow0 s (b0 i))).mapRange (fun c => c • r) (zero_smul _ _))).sum
            (fun j (r' : projSubmod 1) => r'.1 • (b1 j).1) =
            ((b1.repr (modArrow0 s (b0 i))).mapRange (fun c => c • r) (zero_smul _ _)).sum
              (fun j (r' : projSubmod 1) => (-r').1 • (b1 j).1) from
          Finsupp.sum_neg_index (fun _ => zero_smul _ _),
        @Finsupp.sum_mapRange_index ι1 ℂ (projSubmod 1) M _ _ _
          (fun c => c • r) (zero_smul _ _) (b1.repr (modArrow0 s (b0 i)))
          (fun j (r' : projSubmod 1) => (-r').1 • (b1 j).1) (fun _ => by simp)]
      have hneg1 : ((b1.repr (modArrow0 s (b0 i))).sum fun j (c : ℂ) => (-(c • r)).1 • (b1 j).1) =
          -((b1.repr (modArrow0 s (b0 i))).sum fun j (c : ℂ) => (c • r.1) • (b1 j).1) := by
        simp only [Finsupp.sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          have hc : (-(b1.repr (modArrow0 s (b0 i)) j • r)).1 = -(b1.repr (modArrow0 s (b0 i)) j • r.1) := rfl
          rw [hc, neg_smul]
      rw [hneg1]
      have hrepr := congr_arg Subtype.val (b1.linearCombination_repr (modArrow0 s (b0 i)))
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hrepr
      have hsum : (b1.repr (modArrow0 s (b0 i))).sum (fun j c => (c • r.1) • (b1 j).1) =
          r.1 • (qbasis (.a s) • (b0 i).1) := by
        rw [Finsupp.sum]
        trans r.1 • ∑ j ∈ (b1.repr (modArrow0 s (b0 i))).support,
            algebraMap ℂ QAlg (b1.repr (modArrow0 s (b0 i)) j) • (b1 j).1
        · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => hcsmul _ _ _
        · exact congr_arg (r.1 • ·) hrepr
      change (r.1 * qbasis (.a s)) • (b0 i).1 +
        -(b1.repr (modArrow0 s (b0 i))).sum (fun j c => (c • r.1) • (b1 j).1) = 0
      rw [hsum, mul_smul, add_neg_cancel]
    have hB : ∀ (p : Fin 2 × ι1) (r : projSubmod 2),
        epsL (dL (0, Finsupp.single p r)) = 0 := by
      rintro ⟨t, j⟩ r
      have hdB : dL (0, Finsupp.single (t, j) r) =
          (0, Finsupp.single j (pMulB t r),
           -((b2.repr (modArrow1 t (b1 j))).mapRange (fun c => c • r) (zero_smul _ _))) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · change (Finsupp.single (t, j) r).sum _ - (0 : Fin 2 × ι0 →₀ _).sum _ = _
          rw [Finsupp.sum_zero_index, sub_zero]
          exact Finsupp.sum_single_index (by simp)
        · change -(Finsupp.single (t, j) r).sum _ = _
          exact congr_arg Neg.neg (Finsupp.sum_single_index (by ext; simp))
      rw [hdB]
      change (0 : M) +
        (Finsupp.single j (pMulB t r)).sum (fun j' r' => r'.1 • (b1 j').1) +
        (-((b2.repr (modArrow1 t (b1 j))).mapRange (fun c => c • r) (zero_smul _ _))).sum
          (fun l r' => r'.1 • (b2 l).1) = 0
      rw [zero_add, @Finsupp.sum_single_index ι1 (projSubmod 1) M _ _ j (pMulB t r)
          (fun j' r' => r'.1 • (b1 j').1) (zero_smul _ _),
        show (-((b2.repr (modArrow1 t (b1 j))).mapRange (fun c => c • r) (zero_smul _ _))).sum
            (fun l (r' : projSubmod 2) => r'.1 • (b2 l).1) =
            ((b2.repr (modArrow1 t (b1 j))).mapRange (fun c => c • r) (zero_smul _ _)).sum
              (fun l (r' : projSubmod 2) => (-r').1 • (b2 l).1) from
          Finsupp.sum_neg_index (fun _ => zero_smul _ _),
        @Finsupp.sum_mapRange_index ι2 ℂ (projSubmod 2) M _ _ _
          (fun c => c • r) (zero_smul _ _) (b2.repr (modArrow1 t (b1 j)))
          (fun l (r' : projSubmod 2) => (-r').1 • (b2 l).1) (fun _ => by simp)]
      have hneg2 : ((b2.repr (modArrow1 t (b1 j))).sum fun l (c : ℂ) => (-(c • r)).1 • (b2 l).1) =
          -((b2.repr (modArrow1 t (b1 j))).sum fun l (c : ℂ) => (c • r.1) • (b2 l).1) := by
        simp only [Finsupp.sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by
          have hc : (-(b2.repr (modArrow1 t (b1 j)) l • r)).1 = -(b2.repr (modArrow1 t (b1 j)) l • r.1) := rfl
          rw [hc, neg_smul]
      rw [hneg2]
      have hrepr := congr_arg Subtype.val (b2.linearCombination_repr (modArrow1 t (b1 j)))
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hrepr
      have hsum : (b2.repr (modArrow1 t (b1 j))).sum (fun l c => (c • r.1) • (b2 l).1) =
          r.1 • (qbasis (.b t) • (b1 j).1) := by
        rw [Finsupp.sum]
        trans r.1 • ∑ l ∈ (b2.repr (modArrow1 t (b1 j))).support,
            algebraMap ℂ QAlg (b2.repr (modArrow1 t (b1 j)) l) • (b2 l).1
        · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => hcsmul _ _ _
        · exact congr_arg (r.1 • ·) hrepr
      change (r.1 * qbasis (.b t)) • (b1 j).1 +
        -(b2.repr (modArrow1 t (b1 j))).sum (fun l c => (c • r.1) • (b2 l).1) = 0
      rw [hsum, mul_smul, add_neg_cancel]
    rintro ⟨w1, w2⟩
    have h1 : epsL (dL (w1, 0)) = 0 :=
      Finsupp.induction_linear w1 (by
          change epsL (dL 0) = 0; rw [LinearMap.map_zero, LinearMap.map_zero])
        (fun f g hf hg => by
          have : ((f + g, (0 : Fin 2 × ι1 →₀ projSubmod 2)) : basisK1 ι0 ι1) =
              (f, 0) + (g, 0) := Prod.ext rfl (add_zero 0).symm
          rw [this, LinearMap.map_add dL, LinearMap.map_add epsL, hf, hg, add_zero]) hA
    have h2 : epsL (dL (0, w2)) = 0 :=
      Finsupp.induction_linear w2 (by
          change epsL (dL 0) = 0; rw [LinearMap.map_zero, LinearMap.map_zero])
        (fun f g hf hg => by
          have : (((0 : Fin 2 × ι0 →₀ projSubmod 1), f + g) : basisK1 ι0 ι1) =
              (0, f) + (0, g) := Prod.ext (add_zero 0).symm rfl
          rw [this, LinearMap.map_add dL, LinearMap.map_add epsL, hf, hg, add_zero]) hB
    have hww0 : ((w1, 0) : basisK1 ι0 ι1) + (0, w2) = (w1, w2) :=
      Prod.ext (add_zero w1) (zero_add w2)
    rw [← hww0, LinearMap.map_add dL, LinearMap.map_add epsL, h1, h2, add_zero]
  -- 4. `ker eps ≤ range d`
  refine ⟨hinj, hsurj, le_antisymm (by rintro _ ⟨w, rfl⟩; exact hcomp w) ?_⟩
  rintro ⟨u0, u1, u2⟩ hu
  let rA : Fin 2 → projSubmod 0 → projSubmod 1 := fun s r =>
    ⟨r.1 (.a s) • qbasis .e1 + r.1 (.ba 0 s) • qbasis (.b 0) + r.1 (.ba 1 s) • qbasis (.b 1),
      (mem_proj1 _).mpr ⟨by simp [qadd_def, qsmul_def, qbasis_apply],
        by simp [qadd_def, qsmul_def, qbasis_apply],
        fun _ => by simp [qadd_def, qsmul_def, qbasis_apply],
        fun _ _ => by simp [qadd_def, qsmul_def, qbasis_apply]⟩⟩
  let w1 : Fin 2 × ι0 →₀ projSubmod 1 :=
    u0.sum fun i r => Finsupp.single (0, i) (rA 0 r) + Finsupp.single (1, i) (rA 1 r)
  have hu0_sub : ∀ i, (u0 - (basisResD b0 b1 b2 (w1, 0)).1) i = ((u0 i).1 .e0) • pIdem 0 := by
    intro i
    have hd1 : (basisResD b0 b1 b2 (w1, 0)).1 i =
        pMulA 0 (rA 0 (u0 i)) + pMulA 1 (rA 1 (u0 i)) := by
      change (w1.sum fun p r => Finsupp.single p.2 (pMulA p.1 r)) i = _
      have hrA0 : ∀ s, rA s 0 = 0 := fun s => Subtype.ext (by
        change (0 : ℂ) • _ + (0 : ℂ) • _ + (0 : ℂ) • _ = 0; simp)
      let hF : Fin 2 × ι0 → projSubmod 1 → (ι0 →₀ projSubmod 0) :=
        fun p r => Finsupp.single p.2 (pMulA p.1 r)
      have hF0 : ∀ p, hF p 0 = 0 := fun p => by simp [hF]
      have hFadd : ∀ p x y, hF p (x + y) = hF p x + hF p y :=
        fun p x y => by simp [hF, map_add, Finsupp.single_add]
      change (w1.sum hF) i = _
      rw [Finsupp.sum_sum_index hF0 hFadd]
      have hterm : ∀ (i' : ι0) (r : projSubmod 0),
          (Finsupp.single ((0 : Fin 2), i') (rA 0 r) +
            Finsupp.single ((1 : Fin 2), i') (rA 1 r)).sum hF =
          Finsupp.single i' (pMulA 0 (rA 0 r)) + Finsupp.single i' (pMulA 1 (rA 1 r)) :=
        fun i' r => by
          rw [Finsupp.sum_add_index' hF0 hFadd,
            Finsupp.sum_single_index (hF0 (0, i')), Finsupp.sum_single_index (hF0 (1, i'))]
      rw [Finsupp.sum]; simp only [hterm, Finsupp.finsetSum_apply]
      by_cases hm : i ∈ u0.support
      · rw [Finset.sum_eq_single i
          (fun i' _ hne => by simp [hne])
          (fun h => absurd hm h)]
        simp
      · rw [Finset.sum_eq_zero (fun i' hi' => by
          have hne : i' ≠ i := fun h => hm (h ▸ hi')
          simp [hne])]
        rw [Finsupp.notMem_support_iff.mp hm, hrA0, hrA0, map_zero, map_zero, add_zero]
    apply Subtype.ext
    change (u0 i).1 - ((basisResD b0 b1 b2 (w1, 0)).1 i).1 = (u0 i).1 .e0 • qbasis .e0
    rw [hd1]
    obtain ⟨h1, h2, hb⟩ := (mem_proj0 (u0 i).1).mp (u0 i).2
    refine qAlg_ext fun p => ?_
    change (u0 i).1 p - ((pMulA 0 (rA 0 (u0 i))).1 p + (pMulA 1 (rA 1 (u0 i))).1 p) =
      ((u0 i).1 .e0 • qbasis .e0) p
    cases p with
    | e0 => simp [rA, pMulA, qmul_def, qmul, qadd_def, qsmul_def, qbasis_apply]
    | e1 => simp [rA, pMulA, qmul_def, qmul, qadd_def, qsmul_def, qbasis_apply, h1]
    | e2 => simp [rA, pMulA, qmul_def, qmul, qadd_def, qsmul_def, qbasis_apply, h2]
    | a s => fin_cases s <;> simp [rA, pMulA, qmul_def, qmul, qadd_def, qsmul_def, qbasis_apply]
    | b t => fin_cases t <;> simp [rA, pMulA, qmul_def, qmul, qadd_def, qsmul_def, qbasis_apply, hb]
    | ba t s =>
        fin_cases t <;> fin_cases s <;>
          simp [rA, pMulA, qmul_def, qmul, qadd_def, qsmul_def, qbasis_apply]
  let v : basisK0 ι0 ι1 ι2 := ((u0, u1, u2) : basisK0 ι0 ι1 ι2) - basisResD b0 b1 b2 (w1, 0)
  have hv_eps : epsL v = 0 := by
    change epsL (((u0, u1, u2) : basisK0 ι0 ι1 ι2) - dL (w1, 0)) = 0
    rw [epsL.map_sub, show epsL (u0, u1, u2) = 0 from hu, hcomp (w1, 0), sub_zero]
  let rB : Fin 2 → projSubmod 1 → projSubmod 2 := fun t r =>
    ⟨r.1 (.b t) • qbasis .e2,
      (mem_proj2 _).mpr ⟨by simp [qsmul_def, qbasis_apply], by simp [qsmul_def, qbasis_apply],
        fun _ => by simp [qsmul_def, qbasis_apply], fun _ => by simp [qsmul_def, qbasis_apply],
        fun _ _ => by simp [qsmul_def, qbasis_apply]⟩⟩
  let w2 : Fin 2 × ι1 →₀ projSubmod 2 :=
    v.2.1.sum fun j r => Finsupp.single (0, j) (rB 0 r) + Finsupp.single (1, j) (rB 1 r)
  let z : basisK0 ι0 ι1 ι2 := v - dL (0, w2)
  have hz_eps : epsL z = 0 := by
    change epsL (v - dL (0, w2)) = 0
    rw [epsL.map_sub, hv_eps, hcomp (0, w2), sub_zero]
  have hz0 : ∀ i, z.1 i = ((u0 i).1 .e0) • pIdem 0 := fun i => by
    have h0' : (dL (0, w2)).1 i = 0 := by
      rfl
    exact (show z.1 i = v.1 i - (dL (0, w2)).1 i from rfl).trans
      ((by rw [h0', sub_zero] : v.1 i - (dL (0, w2)).1 i = v.1 i).trans (hu0_sub i))
  have hz1 : ∀ j, z.2.1 j = ((v.2.1 j).1 .e1) • pIdem 1 := by
    intro j
    have hd2 : (dL (0, w2)).2.1 j =
        pMulB 0 (rB 0 (v.2.1 j)) + pMulB 1 (rB 1 (v.2.1 j)) := by
      let hG : Fin 2 × ι1 → projSubmod 2 → (ι1 →₀ projSubmod 1) :=
        fun p r => Finsupp.single p.2 (pMulB p.1 r)
      have hG0 : ∀ p, hG p 0 = 0 := fun p => by simp [hG]
      have hGadd : ∀ p x y, hG p (x + y) = hG p x + hG p y :=
        fun p x y => by simp [hG, map_add, Finsupp.single_add]
      have hd2' : (dL (0, w2)).2.1 = w2.sum hG := by
        change w2.sum hG - (0 : Fin 2 × ι0 →₀ projSubmod 1).sum _ = _
        rw [Finsupp.sum_zero_index, sub_zero]
      rw [hd2']
      have hrB0 : ∀ t, rB t 0 = 0 := fun t => Subtype.ext (by
        change (0 : ℂ) • _ = 0; simp)
      rw [Finsupp.sum_sum_index hG0 hGadd]
      have hterm : ∀ (j' : ι1) (r : projSubmod 1),
          (Finsupp.single ((0 : Fin 2), j') (rB 0 r) +
            Finsupp.single ((1 : Fin 2), j') (rB 1 r)).sum hG =
          Finsupp.single j' (pMulB 0 (rB 0 r)) + Finsupp.single j' (pMulB 1 (rB 1 r)) :=
        fun j' r => by
          rw [Finsupp.sum_add_index' hG0 hGadd,
            Finsupp.sum_single_index (hG0 (0, j')), Finsupp.sum_single_index (hG0 (1, j'))]
      rw [Finsupp.sum]; simp only [hterm, Finsupp.finsetSum_apply]
      by_cases hm : j ∈ v.2.1.support
      · rw [Finset.sum_eq_single j
          (fun j' _ hne => by simp [hne])
          (fun h => absurd hm h)]
        simp
      · rw [Finset.sum_eq_zero (fun j' hj' => by
          have hne : j' ≠ j := fun h => hm (h ▸ hj')
          simp [hne])]
        rw [Finsupp.notMem_support_iff.mp hm, hrB0, hrB0, map_zero, map_zero, add_zero]
    apply Subtype.ext
    change (v.2.1 j).1 - ((basisResD b0 b1 b2 (0, w2)).2.1 j).1 = (v.2.1 j).1 .e1 • qbasis .e1
    rw [hd2]
    obtain ⟨h0, h2, ha, hba'⟩ := (mem_proj1 (v.2.1 j).1).mp (v.2.1 j).2
    refine qAlg_ext fun p => ?_
    change (v.2.1 j).1 p - ((pMulB 0 (rB 0 (v.2.1 j))).1 p + (pMulB 1 (rB 1 (v.2.1 j))).1 p) =
      ((v.2.1 j).1 .e1 • qbasis .e1) p
    cases p with
    | e0 => simp [rB, pMulB, qmul_def, qmul, qsmul_def, qbasis_apply, h0]
    | e1 => simp [rB, pMulB, qmul_def, qmul, qsmul_def, qbasis_apply]
    | e2 => simp [rB, pMulB, qmul_def, qmul, qsmul_def, qbasis_apply, h2]
    | a s => simp [rB, pMulB, qmul_def, qmul, qsmul_def, qbasis_apply, ha]
    | b t => fin_cases t <;> simp [rB, pMulB, qmul_def, qmul, qsmul_def, qbasis_apply]
    | ba t s => simp [rB, pMulB, qmul_def, qmul, qsmul_def, qbasis_apply, hba']
  have hz2 : ∀ l, z.2.2 l = ((z.2.2 l).1 .e2) • pIdem 2 := fun l =>
    Subtype.ext (hp2_decomp (z.2.2 l))
  -- Now `z` has purely idempotent coefficients, so `basisResEps z = 0` forces `z = 0`!
  have hkill : ∀ (k : Fin 3) {ι : Type} (bk : Module.Basis ι ℂ (idemComp k M))
      (f : ι →₀ projSubmod k),
      (∀ idx, f idx = ((f idx).1 (idemPath k)) • pIdem k) →
      qbasis (idemPath k) • basisResEps b0 b1 b2 z = 0 →
      f.sum (fun idx r => r.1 • (bk idx).1) = qbasis (idemPath k) • basisResEps b0 b1 b2 z →
      f = 0 := by
    intro k ι bk f hf hzero heq
    have hsum0 : ∑ idx ∈ f.support, ((f idx).1 (idemPath k)) • bk idx = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero, ← hzero, ← heq, Finsupp.sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      change algebraMap ℂ QAlg ((f idx).1 (idemPath k)) • (bk idx).1 = (f idx).1 • (bk idx).1
      conv_rhs => rw [hf idx]
      change _ = (((f idx).1 (idemPath k)) • qbasis (idemPath k)) • (bk idx).1
      rw [hcsmul, ← mul_smul, ← Algebra.commutes, mul_smul, (bk idx).2]
    have hli := linearIndependent_iff'.mp bk.linearIndependent f.support
      (fun idx => (f idx).1 (idemPath k)) hsum0
    ext idx
    rw [hf idx]
    by_cases hm : idx ∈ f.support
    · simp [hli idx hm]
    · rw [Finsupp.notMem_support_iff.mp hm]
      simp [show (0 : projSubmod k).1 (idemPath k) = 0 from rfl]
  have hidem_kill : ∀ (k k' : Fin 3) {ι : Type} (bk' : Module.Basis ι ℂ (idemComp k' M))
      (f : ι →₀ projSubmod k'),
      (∀ idx, f idx = ((f idx).1 (idemPath k')) • pIdem k') →
      qbasis (idemPath k) • f.sum (fun idx r => r.1 • (bk' idx).1) =
        if k = k' then f.sum (fun idx r => r.1 • (bk' idx).1) else 0 := by
    intro k k' ι bk' f hf
    rw [Finsupp.smul_sum]
    by_cases hk : k = k'
    · subst hk; rw [if_pos rfl, Finsupp.sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      conv_lhs => rw [hf idx]
      conv_rhs => rw [hf idx]
      change qbasis (idemPath k) • ((((f idx).1 (idemPath k)) • qbasis (idemPath k)) • (bk' idx).1) =
        (((f idx).1 (idemPath k)) • qbasis (idemPath k)) • (bk' idx).1
      rw [← mul_smul, Algebra.mul_smul_comm, idemPath_mul, if_pos rfl]
    · rw [if_neg hk]; refine Finset.sum_eq_zero fun idx _ => ?_
      rw [hf idx]
      change qbasis (idemPath k) • ((((f idx).1 (idemPath k')) • qbasis (idemPath k')) • (bk' idx).1) = 0
      rw [← mul_smul, Algebra.mul_smul_comm, idemPath_mul, if_neg hk, smul_zero, zero_smul]
  have hz0' : ∀ i, z.1 i = ((z.1 i).1 (idemPath 0)) • pIdem 0 := fun i => by
    rw [hz0 i]; apply Subtype.ext
    change (u0 i).1 .e0 • qbasis .e0 = ((u0 i).1 .e0 • qbasis .e0) .e0 • qbasis .e0
    simp [qsmul_def, qbasis_apply]
  have hz1' : ∀ j, z.2.1 j = ((z.2.1 j).1 (idemPath 1)) • pIdem 1 := fun j => by
    rw [hz1 j]; apply Subtype.ext
    change (v.2.1 j).1 .e1 • qbasis .e1 = ((v.2.1 j).1 .e1 • qbasis .e1) .e1 • qbasis .e1
    simp [qsmul_def, qbasis_apply]
  have heps_z : basisResEps b0 b1 b2 z =
      z.1.sum (fun i r => r.1 • (b0 i).1) + z.2.1.sum (fun j r => r.1 • (b1 j).1) +
        z.2.2.sum (fun l r => r.1 • (b2 l).1) := rfl
  have hz_zero : z = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine hkill 0 b0 z.1 hz0' (by rw [hz_eps, smul_zero]) ?_
      rw [heps_z, smul_add, smul_add, hidem_kill 0 0 b0 z.1 hz0', hidem_kill 0 1 b1 z.2.1 hz1',
        hidem_kill 0 2 b2 z.2.2 hz2]; simp
    · refine hkill 1 b1 z.2.1 hz1' (by rw [hz_eps, smul_zero]) ?_
      rw [heps_z, smul_add, smul_add, hidem_kill 1 0 b0 z.1 hz0', hidem_kill 1 1 b1 z.2.1 hz1',
        hidem_kill 1 2 b2 z.2.2 hz2]; simp
    · refine hkill 2 b2 z.2.2 hz2 (by rw [hz_eps, smul_zero]) ?_
      rw [heps_z, smul_add, smul_add, hidem_kill 2 0 b0 z.1 hz0', hidem_kill 2 1 b1 z.2.1 hz1',
        hidem_kill 2 2 b2 z.2.2 hz2]; simp
  refine ⟨(w1, w2), ?_⟩
  have hww : ((w1, 0) : basisK1 ι0 ι1) + ((0, w2) : basisK1 ι0 ι1) = (w1, w2) :=
    Prod.ext (add_zero w1) (zero_add w2)
  have h1 : ((u0, u1, u2) : basisK0 ι0 ι1 ι2) =
      z + dL (((w1, 0) : basisK1 ι0 ι1) + ((0, w2) : basisK1 ι0 ι1)) := by
    rw [LinearMap.map_add dL]; change ((u0, u1, u2) : basisK0 ι0 ι1 ι2) =
      (((u0, u1, u2) : basisK0 ι0 ι1 ι2) - dL (w1, 0) - dL (0, w2)) +
      (dL (w1, 0) + dL (0, w2)); abel
  rw [hz_zero, zero_add, hww] at h1
  exact h1.symm

/-- Schanuel's lemma implies every submodule of every projective `QAlg`-module is projective. -/
private lemma isHereditary_QAlg : IsHereditaryRing QAlg := by
  intro P _ _ hP N
  let Q := P ⧸ N
  let _ : Module ℂ Q := qModToC Q
  obtain ⟨ι0, ⟨b0⟩⟩ := Module.Basis.exists_basis ℂ (idemComp 0 Q)
  obtain ⟨ι1, ⟨b1⟩⟩ := Module.Basis.exists_basis ℂ (idemComp 1 Q)
  obtain ⟨ι2, ⟨b2⟩⟩ := Module.Basis.exists_basis ℂ (idemComp 2 Q)
  obtain ⟨hd_inj, heps_surj, hrange⟩ := basisRes_exact b0 b1 b2
  let K0 := basisK0 ι0 ι1 ι2
  let K1 := basisK1 ι0 ι1
  have hK0 : Module.Projective QAlg K0 := projective_basisK0 ι0 ι1 ι2
  have hK1 : Module.Projective QAlg K1 := projective_basisK1 ι0 ι1
  let eps := basisResEps b0 b1 b2
  let d := basisResD b0 b1 b2
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ eps N.mkQ_surjective
  obtain ⟨f, hf⟩ := Module.projective_lifting_property eps N.mkQ heps_surj
  let Z : Submodule QAlg (P × K0) :=
    LinearMap.ker (N.mkQ.comp (LinearMap.fst QAlg P K0) - eps.comp (LinearMap.snd QAlg P K0))
  -- Projection `Z → K0` has kernel `N` and splits via `k ↦ (g k, k)`!
  let liftK0 : K0 →ₗ[QAlg] Z :=
    LinearMap.codRestrict Z (LinearMap.prod g LinearMap.id) fun k => by
      rw [LinearMap.mem_ker]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hg k)
  let inN : N →ₗ[QAlg] Z :=
    LinearMap.codRestrict Z ((LinearMap.inl QAlg P K0).comp N.subtype) fun n => by
      rw [LinearMap.mem_ker]; simp
  let retN : Z →ₗ[QAlg] N :=
    LinearMap.codRestrict N
      (LinearMap.fst QAlg P K0 ∘ₗ Z.subtype - g ∘ₗ LinearMap.snd QAlg P K0 ∘ₗ Z.subtype)
      fun z => by
        have hz : N.mkQ z.1.1 = eps z.1.2 := sub_eq_zero.mp (LinearMap.mem_ker.mp z.2)
        rw [← Submodule.Quotient.mk_eq_zero]
        change N.mkQ (z.1.1 - g z.1.2) = 0
        rw [map_sub, hz, show N.mkQ (g z.1.2) = eps z.1.2 from LinearMap.congr_fun hg z.1.2,
          sub_self]
  have hret_in : retN.comp inN = LinearMap.id := by
    ext n; simp [retN, inN]
  -- Projection `Z → P` has kernel `K1` and splits via `p ↦ (p, f p)`!
  let liftP : P →ₗ[QAlg] Z :=
    LinearMap.codRestrict Z (LinearMap.prod LinearMap.id f) fun p => by
      rw [LinearMap.mem_ker]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hf p).symm
  let dEquiv : K1 ≃ₗ[QAlg] LinearMap.ker eps :=
    (LinearEquiv.ofInjective d hd_inj).trans (LinearEquiv.ofEq _ _ hrange)
  let inK1 : K1 →ₗ[QAlg] Z :=
    LinearMap.codRestrict Z ((LinearMap.inr QAlg P K0).comp d) fun w => by
      have hw : eps (d w) = 0 := (dEquiv w).2
      rw [LinearMap.mem_ker]; simp [hw]
  let retK1 : Z →ₗ[QAlg] K1 :=
    dEquiv.symm.toLinearMap.comp <|
      LinearMap.codRestrict (LinearMap.ker eps)
        (LinearMap.snd QAlg P K0 ∘ₗ Z.subtype - f ∘ₗ LinearMap.fst QAlg P K0 ∘ₗ Z.subtype)
        fun z => by
          have hz : N.mkQ z.1.1 = eps z.1.2 := sub_eq_zero.mp (LinearMap.mem_ker.mp z.2)
          rw [LinearMap.mem_ker]
          change eps (z.1.2 - f z.1.1) = 0
          rw [map_sub, ← hz, show eps (f z.1.1) = N.mkQ z.1.1 from LinearMap.congr_fun hf z.1.1,
            sub_self]
  let isoZP : Z ≃ₗ[QAlg] P × K1 :=
    LinearEquiv.ofLinearMap
      (LinearMap.prod (LinearMap.fst QAlg P K0 ∘ₗ Z.subtype) retK1)
      (liftP.coprod inK1)
      (LinearMap.ext fun ⟨p, w⟩ => by
        refine Prod.ext (by simp [liftP, inK1]) ?_
        apply dEquiv.injective
        apply Subtype.ext
        have hd : (dEquiv (retK1 (liftP p + inK1 w))).1 = d w := by
          change (dEquiv (dEquiv.symm _)).1 = _
          rw [dEquiv.apply_symm_apply]; simp [liftP, inK1]
        change (dEquiv (retK1 (liftP p + inK1 w))).1 = d w
        exact hd)
      (LinearMap.ext fun z => by
        apply Subtype.ext
        have hd : d (retK1 z) = z.1.2 - f z.1.1 := by
          change (dEquiv (dEquiv.symm _)).1 = _
          rw [dEquiv.apply_symm_apply]; rfl
        refine Prod.ext (by simp [liftP, inK1]) ?_
        change f z.1.1 + d (retK1 z) = z.1.2
        rw [hd, add_sub_cancel])
  have hZ : Module.Projective QAlg Z := Module.Projective.of_equiv isoZP.symm
  exact Module.Projective.of_split inN retN hret_in

private noncomputable instance finDim_QAlg_inst : FiniteDimensional ℂ QAlg :=
  Module.Finite.equiv
    { toFun := fun x : QAlg => (x : QPath → ℂ), invFun := fun x => x,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma isWildHereditary_QAlg : IsWildHereditaryAlgebra ℂ QAlg :=
  ⟨finDim_QAlg_inst, isConnected_QAlg, isHereditary_QAlg, isWild_QAlg⟩

/-! ### 4. Euler form, Auslander–Reiten formula, self-duality, and regularity in `mod QAlg` -/

noncomputable instance hasDC_QAlg : HasDerivedCategory.{1} (FGModuleCat.{0} QAlg) :=
  HasDerivedCategory.standard _

private noncomputable instance hasExt_FG : HasExt.{1} (FGModuleCat.{0} QAlg) :=
  hasExt_of_hasDerivedCategory _

private noncomputable instance : HasFiniteBiproducts (FGModuleCat.{0} QAlg) :=
  HasFiniteBiproducts.of_hasFiniteProducts

private lemma finDim_submod_QAlg (S : Submodule QAlg QAlg) : FiniteDimensional ℂ S :=
  inferInstanceAs (FiniteDimensional ℂ (S.restrictScalars ℂ))

private noncomputable instance finDim_projSubmod (i : Fin 3) :
    FiniteDimensional ℂ (projSubmod i) := finDim_submod_QAlg (projSubmod i)

private noncomputable instance finDim_finsupp_proj (ι : Type) [Fintype ι] (i : Fin 3) :
    FiniteDimensional ℂ (ι →₀ projSubmod i) := by
  classical
  exact Module.Finite.equiv (Finsupp.linearEquivFunOnFinite ℂ (projSubmod i) ι).symm

private noncomputable instance finDim_basisK0 (ι0 ι1 ι2 : Type)
    [Fintype ι0] [Fintype ι1] [Fintype ι2] :
    FiniteDimensional ℂ (basisK0 ι0 ι1 ι2) :=
  inferInstanceAs (FiniteDimensional ℂ
    ((ι0 →₀ projSubmod 0) × (ι1 →₀ projSubmod 1) × (ι2 →₀ projSubmod 2)))

private noncomputable instance finDim_basisK1 (ι0 ι1 : Type) [Fintype ι0] [Fintype ι1] :
    FiniteDimensional ℂ (basisK1 ι0 ι1) :=
  inferInstanceAs (FiniteDimensional ℂ
    ((Fin 2 × ι0 →₀ projSubmod 1) × (Fin 2 × ι1 →₀ projSubmod 2)))

private lemma exists_dual_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v : V} (hv : v ≠ 0) : ∃ ℓ : Module.Dual ℂ V, ℓ v = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).mp hall)
  exact ⟨(φ v)⁻¹ • φ, inv_mul_cancel₀ hφ⟩

private noncomputable instance fgCMod (M : FGModuleCat.{0} QAlg) : Module ℂ M.obj := qModToC M.obj

private lemma fgFinDim (M : FGModuleCat.{0} QAlg) :
    @FiniteDimensional ℂ M.obj _ _ (fgCMod M) := by
  have : Module.Finite QAlg M.obj := M.2
  exact finDim_of_fg M.obj

private noncomputable def dimVec (M : FGModuleCat.{0} QAlg) : ℤ × ℤ × ℤ :=
  letI : Module ℂ M.obj := fgCMod M
  ((Module.finrank ℂ (idemComp 0 M.obj) : ℤ),
   (Module.finrank ℂ (idemComp 1 M.obj) : ℤ),
   (Module.finrank ℂ (idemComp 2 M.obj) : ℤ))

private lemma hom_cLinear {M N : FGModuleCat.{0} QAlg} (f : M ⟶ N) :
    letI : Module ℂ M.obj := fgCMod M
    letI : Module ℂ N.obj := fgCMod N
    ∀ (c : ℂ) (m : M.obj), f.hom.hom (c • m) = c • f.hom.hom m :=
  fun c m => f.hom.hom.map_smul (algebraMap ℂ QAlg c) m

private noncomputable instance fgLinearC : Linear ℂ (FGModuleCat.{0} QAlg) where
  homModule M N :=
    { smul := fun c f => InducedCategory.homMk <| ModuleCat.ofHom
        { toFun := fun m => algebraMap ℂ QAlg c • f.hom.hom m
          map_add' := fun m1 m2 => by simp [smul_add]
          map_smul' := fun a m => by
            simp only [RingHom.id_apply, map_smul, ← mul_smul, Algebra.commutes] }
      one_smul := fun f => by
        apply InducedCategory.hom_ext; ext m; change (algebraMap ℂ QAlg 1) • f.hom.hom m = _; simp
      mul_smul := fun c1 c2 f => by
        apply InducedCategory.hom_ext; ext m
        change (algebraMap ℂ QAlg (c1 * c2)) • f.hom.hom m =
          algebraMap ℂ QAlg c1 • (algebraMap ℂ QAlg c2 • f.hom.hom m)
        rw [map_mul, mul_smul]
      smul_zero := fun c => by
        apply InducedCategory.hom_ext; ext m
        change algebraMap ℂ QAlg c • (0 : N.obj) = 0; simp
      smul_add := fun c f g => by
        apply InducedCategory.hom_ext; ext m
        exact smul_add (algebraMap ℂ QAlg c) (f.hom.hom m) (g.hom.hom m)
      add_smul := fun c1 c2 f => by
        apply InducedCategory.hom_ext; ext m
        change algebraMap ℂ QAlg (c1 + c2) • f.hom.hom m =
          algebraMap ℂ QAlg c1 • f.hom.hom m + algebraMap ℂ QAlg c2 • f.hom.hom m
        rw [map_add, add_smul]
      zero_smul := fun f => by
        apply InducedCategory.hom_ext; ext m
        change algebraMap ℂ QAlg 0 • f.hom.hom m = 0; simp }
  smul_comp M N K c f g := by
    apply InducedCategory.hom_ext; ext m
    change g.hom.hom (algebraMap ℂ QAlg c • f.hom.hom m) =
      algebraMap ℂ QAlg c • g.hom.hom (f.hom.hom m)
    exact g.hom.hom.map_smul _ _
  comp_smul M N K f c g := by apply InducedCategory.hom_ext; ext m; rfl

private lemma fg_shortExact_iff (S : ShortComplex (FGModuleCat.{0} QAlg)) :
    S.ShortExact ↔
      Function.Injective S.f.hom.hom ∧ Function.Surjective S.g.hom.hom ∧
        LinearMap.range S.f.hom.hom = LinearMap.ker S.g.hom.hom := by
  let F := forget₂ (FGModuleCat.{0} QAlg) (ModuleCat QAlg)
  have hmap : S.ShortExact ↔ (S.map F).ShortExact := by
    constructor
    · intro h
      have h1 := h.mono_f; have h2 := h.epi_g
      exact { exact := h.exact.map F, mono_f := F.map_mono S.f, epi_g := F.map_epi S.g }
    · intro h
      have hm : Mono S.f := F.mono_of_mono_map h.mono_f
      have he : Epi S.g := F.epi_of_epi_map h.epi_g
      refine { exact := ?_, mono_f := hm, epi_g := he }
      rw [ShortComplex.exact_iff_epi_kernel_lift]
      have hek : Epi (F.map (kernel.lift S.g S.f S.zero)) := by
        rw [ModuleCat.epi_iff_surjective]
        intro k
        have hgk : S.g.hom.hom ((F.map (kernel.ι S.g)).hom k) = 0 :=
          ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom (kernel.condition S.g)) k
        have hmem : (F.map (kernel.ι S.g)).hom k ∈ LinearMap.range (S.map F).f.hom := by
          rw [h.exact.moduleCat_range_eq_ker]; exact hgk
        obtain ⟨x, hx⟩ := hmem
        refine ⟨x, ?_⟩
        apply (ModuleCat.mono_iff_injective (F.map (kernel.ι S.g))).mp inferInstance
        have hcomp : F.map (kernel.lift S.g S.f S.zero) ≫ F.map (kernel.ι S.g) = F.map S.f := by
          rw [← F.map_comp, kernel.lift_ι]
        change (F.map (kernel.lift S.g S.f S.zero) ≫ F.map (kernel.ι S.g)).hom x =
          (F.map (kernel.ι S.g)).hom k
        rw [hcomp]; exact hx
      exact F.epi_of_epi_map hek
  rw [hmap]
  constructor
  · intro h
    exact ⟨(ModuleCat.mono_iff_injective _).mp h.mono_f,
      (ModuleCat.epi_iff_surjective _).mp h.epi_g,
      h.exact.moduleCat_range_eq_ker⟩
  · rintro ⟨hi, hs, hr⟩
    refine { exact := ?_, mono_f := (ModuleCat.mono_iff_injective _).mpr hi,
             epi_g := (ModuleCat.epi_iff_surjective _).mpr hs }
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hmem : y ∈ LinearMap.range S.f.hom.hom := hr.symm ▸ (show S.g.hom.hom y = 0 from hy)
    exact hmem

private lemma mk_fg_shortExact {A B C : FGModuleCat.{0} QAlg} (f : A ⟶ B) (g : B ⟶ C)
    (hi : Function.Injective f.hom.hom) (hs : Function.Surjective g.hom.hom)
    (hr : LinearMap.range f.hom.hom = LinearMap.ker g.hom.hom) :
    (ShortComplex.mk f g (by
      apply InducedCategory.hom_ext; ext x
      have hmem : f.hom.hom x ∈ LinearMap.ker g.hom.hom := hr ▸ ⟨x, rfl⟩
      exact hmem)).ShortExact :=
  (fg_shortExact_iff _).mpr ⟨hi, hs, hr⟩

private lemma dimVec_add_of_shortExact {S : ShortComplex (FGModuleCat.{0} QAlg)} (hS : S.ShortExact) :
    (dimVec S.X₂).1 = (dimVec S.X₁).1 + (dimVec S.X₃).1 ∧
    (dimVec S.X₂).2.1 = (dimVec S.X₁).2.1 + (dimVec S.X₃).2.1 ∧
    (dimVec S.X₂).2.2 = (dimVec S.X₁).2.2 + (dimVec S.X₃).2.2 := by
  obtain ⟨hi, hs, hr⟩ := (fg_shortExact_iff S).mp hS
  have hcoord : ∀ k : Fin 3,
      (letI := fgCMod S.X₂; (Module.finrank ℂ (idemComp k S.X₂.obj) : ℤ)) =
      (letI := fgCMod S.X₁; (Module.finrank ℂ (idemComp k S.X₁.obj) : ℤ)) +
      (letI := fgCMod S.X₃; (Module.finrank ℂ (idemComp k S.X₃.obj) : ℤ)) := by
    intro k
    let _ : Module ℂ S.X₁.obj := fgCMod S.X₁
    let _ : Module ℂ S.X₂.obj := fgCMod S.X₂
    let _ : Module ℂ S.X₃.obj := fgCMod S.X₃
    have : FiniteDimensional ℂ S.X₁.obj := fgFinDim S.X₁
    have : FiniteDimensional ℂ S.X₂.obj := fgFinDim S.X₂
    have : FiniteDimensional ℂ S.X₃.obj := fgFinDim S.X₃
    let fk : idemComp k S.X₁.obj →ₗ[ℂ] idemComp k S.X₂.obj :=
      { toFun := fun x => ⟨S.f.hom.hom x.1, by
          change qbasis (idemPath k) • S.f.hom.hom x.1 = S.f.hom.hom x.1
          rw [← S.f.hom.hom.map_smul, x.2]⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (hom_cLinear S.f c x.1) }
    let gk : idemComp k S.X₂.obj →ₗ[ℂ] idemComp k S.X₃.obj :=
      { toFun := fun x => ⟨S.g.hom.hom x.1, by
          change qbasis (idemPath k) • S.g.hom.hom x.1 = S.g.hom.hom x.1
          rw [← S.g.hom.hom.map_smul, x.2]⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (hom_cLinear S.g c x.1) }
    have hfki : Function.Injective fk := fun x y h =>
      Subtype.ext (hi (congr_arg Subtype.val h))
    have hgks : Function.Surjective gk := fun z => by
      obtain ⟨y, hy⟩ := hs z.1
      refine ⟨⟨qbasis (idemPath k) • y, idem_proj_mem k y⟩, Subtype.ext ?_⟩
      change S.g.hom.hom (qbasis (idemPath k) • y) = z.1
      rw [S.g.hom.hom.map_smul, hy, z.2]
    have hker : LinearMap.ker gk = LinearMap.range fk := by
      ext y; constructor
      · intro hy
        have : y.1 ∈ LinearMap.ker S.g.hom.hom := congr_arg Subtype.val hy
        rw [← hr] at this
        obtain ⟨x, hx⟩ := this
        refine ⟨⟨qbasis (idemPath k) • x, idem_proj_mem k x⟩, Subtype.ext ?_⟩
        change S.f.hom.hom (qbasis (idemPath k) • x) = y.1
        rw [S.f.hom.hom.map_smul, hx, y.2]
      · rintro ⟨x, rfl⟩
        apply Subtype.ext
        exact LinearMap.mem_ker.mp (hr ▸ ⟨x.1, rfl⟩)
    have h1 := LinearMap.finrank_range_add_finrank_ker gk
    rw [LinearMap.range_eq_top.mpr hgks, finrank_top, hker,
      LinearMap.finrank_range_of_inj hfki] at h1
    omega
  exact ⟨hcoord 0, hcoord 1, hcoord 2⟩

private lemma dimVec_of_iso {M N : FGModuleCat.{0} QAlg} (e : M ≅ N) : dimVec M = dimVec N := by
  have hcoord : ∀ k : Fin 3,
      (letI := fgCMod M; Module.finrank ℂ (idemComp k M.obj)) =
      (letI := fgCMod N; Module.finrank ℂ (idemComp k N.obj)) := fun k => by
    let _ : Module ℂ M.obj := fgCMod M
    let _ : Module ℂ N.obj := fgCMod N
    refine LinearEquiv.finrank_eq
      { toFun := fun x => ⟨e.hom.hom.hom x.1, by
          change qbasis (idemPath k) • _ = _; rw [← map_smul, x.2]⟩
        invFun := fun y => ⟨e.inv.hom.hom y.1, by
          change qbasis (idemPath k) • _ = _; rw [← map_smul, y.2]⟩
        left_inv := fun x => Subtype.ext (ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom e.hom_inv_id) x.1)
        right_inv := fun y => Subtype.ext (ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom e.inv_hom_id) y.1)
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (hom_cLinear e.hom c x.1) }
  exact Prod.ext (congr_arg Nat.cast (hcoord 0))
    (Prod.ext (congr_arg Nat.cast (hcoord 1)) (congr_arg Nat.cast (hcoord 2)))

private lemma dimVec_rep (R : QRep)
    [FiniteDimensional ℂ R.V0] [FiniteDimensional ℂ R.V1] [FiniteDimensional ℂ R.V2] :
    dimVec (repToFG R) =
      ((Module.finrank ℂ R.V0 : ℤ), (Module.finrank ℂ R.V1 : ℤ),
       (Module.finrank ℂ R.V2 : ℤ)) := by
  have hrep_csmul : ∀ (c : ℂ) (w : RepCarrier R),
      algebraMap ℂ QAlg c • w = (c • w.1, c • w.2.1, c • w.2.2) := fun c w => by
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]; rfl
  have h0 : (letI := fgCMod (repToFG R); Module.finrank ℂ (idemComp 0 (repToFG R).obj)) =
      Module.finrank ℂ R.V0 := by
    let _ := fgCMod (repToFG R)
    refine (LinearEquiv.finrank_eq (R := ℂ)
      { toFun := fun v : R.V0 => (⟨((v, 0, 0) : RepCarrier R), by
          change repSmul R (qbasis .e0) (v, 0, 0) = (v, 0, 0)
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qbasis_apply]⟩ :
          idemComp 0 (repToFG R).obj)
        invFun := fun x => x.1.1
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext <| by
          have hx : repSmul R (qbasis .e0) x.1 = x.1 := x.2
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · simpa [repSmul, qbasis_apply] using congr_arg (fun w : RepCarrier R => w.2.1) hx
          · simpa [repSmul, qbasis_apply] using congr_arg (fun w : RepCarrier R => w.2.2) hx
        map_add' := fun u v => Subtype.ext (Prod.ext rfl (Prod.ext (add_zero 0).symm (add_zero 0).symm))
        map_smul' := fun c u => Subtype.ext <| by
          change ((c • u, (0 : R.V1), (0 : R.V2)) : RepCarrier R) =
            algebraMap ℂ QAlg c • ((u, 0, 0) : RepCarrier R)
          rw [hrep_csmul]; simp }).symm
  have h1 : (letI := fgCMod (repToFG R); Module.finrank ℂ (idemComp 1 (repToFG R).obj)) =
      Module.finrank ℂ R.V1 := by
    let _ := fgCMod (repToFG R)
    refine (LinearEquiv.finrank_eq (R := ℂ)
      { toFun := fun v : R.V1 => (⟨((0, v, 0) : RepCarrier R), by
          change repSmul R (qbasis .e1) (0, v, 0) = (0, v, 0)
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qbasis_apply]⟩ :
          idemComp 1 (repToFG R).obj)
        invFun := fun x => x.1.2.1
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext <| by
          have hx : repSmul R (qbasis .e1) x.1 = x.1 := x.2
          refine Prod.ext ?_ (Prod.ext rfl ?_)
          · simpa [repSmul, qbasis_apply] using congr_arg Prod.fst hx
          · simpa [repSmul, qbasis_apply] using congr_arg (fun w : RepCarrier R => w.2.2) hx
        map_add' := fun u v => Subtype.ext (Prod.ext (add_zero 0).symm (Prod.ext rfl (add_zero 0).symm))
        map_smul' := fun c u => Subtype.ext <| by
          change (((0 : R.V0), c • u, (0 : R.V2)) : RepCarrier R) =
            algebraMap ℂ QAlg c • ((0, u, 0) : RepCarrier R)
          rw [hrep_csmul]; simp }).symm
  have h2 : (letI := fgCMod (repToFG R); Module.finrank ℂ (idemComp 2 (repToFG R).obj)) =
      Module.finrank ℂ R.V2 := by
    let _ := fgCMod (repToFG R)
    refine (LinearEquiv.finrank_eq (R := ℂ)
      { toFun := fun v : R.V2 => (⟨((0, 0, v) : RepCarrier R), by
          change repSmul R (qbasis .e2) (0, 0, v) = (0, 0, v)
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qbasis_apply]⟩ :
          idemComp 2 (repToFG R).obj)
        invFun := fun x => x.1.2.2
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext <| by
          have hx : repSmul R (qbasis .e2) x.1 = x.1 := x.2
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · simpa [repSmul, qbasis_apply] using congr_arg Prod.fst hx
          · simpa [repSmul, qbasis_apply] using congr_arg (fun w : RepCarrier R => w.2.1) hx
        map_add' := fun u v => Subtype.ext (Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm rfl))
        map_smul' := fun c u => Subtype.ext <| by
          change (((0 : R.V0), (0 : R.V1), c • u) : RepCarrier R) =
            algebraMap ℂ QAlg c • ((0, 0, u) : RepCarrier R)
          rw [hrep_csmul]; simp }).symm
  exact Prod.ext (congr_arg Nat.cast h0)
    (Prod.ext (congr_arg Nat.cast h1) (congr_arg Nat.cast h2))

private lemma isZero_iff_dimVec (M : FGModuleCat.{0} QAlg) :
    IsZero M ↔ dimVec M = (0, 0, 0) := by
  constructor
  · intro h
    have hid : (𝟙 M : M ⟶ M) = 0 := h.eq_of_src _ _
    have hf0 : ∀ k : Fin 3,
        (letI := fgCMod M; Module.finrank ℂ (idemComp k M.obj)) = 0 := fun k => by
      let _ := fgCMod M
      have : Subsingleton (idemComp k M.obj) := ⟨fun x y => Subtype.ext <| by
        have hx : x.1 = 0 := ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hid) x.1
        have hy : y.1 = 0 := ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hid) y.1
        exact hx.trans hy.symm⟩
      exact Module.finrank_zero_of_subsingleton
    simp [dimVec, hf0 0, hf0 1, hf0 2]
  · intro h
    have : FiniteDimensional ℂ M.obj := fgFinDim M
    have hk : ∀ k : Fin 3, Module.finrank ℂ (idemComp k M.obj) = 0 := by
      intro k
      fin_cases k
      · exact Int.ofNat.inj (congr_arg Prod.fst h)
      · exact Int.ofNat.inj (congr_arg (fun z => z.2.1) h)
      · exact Int.ofNat.inj (congr_arg (fun z => z.2.2) h)
    refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
    apply InducedCategory.hom_ext; ext m
    have hm : ∀ k : Fin 3, qbasis (idemPath k) • m = 0 := fun k => by
      have hbot : idemComp k M.obj = ⊥ := Submodule.finrank_eq_zero.mp (hk k)
      have hmem : qbasis (idemPath k) • m ∈ (⊥ : Submodule ℂ M.obj) := by
        rw [← hbot]; exact idem_proj_mem k m
      exact (Submodule.mem_bot ℂ).mp hmem
    change m = 0
    rw [← one_smul QAlg m, qone_eq, add_smul, add_smul,
      show qbasis .e0 • m = 0 from hm 0, show qbasis .e1 • m = 0 from hm 1,
      show qbasis .e2 • m = 0 from hm 2, add_zero, add_zero]

private lemma dimVec_nonneg (M : FGModuleCat.{0} QAlg) :
    0 ≤ (dimVec M).1 ∧ 0 ≤ (dimVec M).2.1 ∧ 0 ≤ (dimVec M).2.2 :=
  ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _⟩

private lemma dimVec_biprod (M N : FGModuleCat.{0} QAlg) :
    dimVec (M ⊞ N) =
      ((dimVec M).1 + (dimVec N).1, (dimVec M).2.1 + (dimVec N).2.1,
       (dimVec M).2.2 + (dimVec N).2.2) := by
  have h := dimVec_add_of_shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

/-- The three basic indecomposable projectives `P 0, P 1, P 2` in `FGModuleCat.{0} QAlg`. -/
private noncomputable def fgP (i : Fin 3) : FGModuleCat.{0} QAlg :=
  have : Module.Finite QAlg (projSubmod i) := fg_of_finDim (projSubmod i)
  FGModuleCat.of QAlg (projSubmod i)

private lemma projective_of_modProj {M : FGModuleCat.{0} QAlg} (hM : Module.Projective QAlg M.obj) :
    Projective M :=
  ⟨fun {E X} f e he => by
    have hsurj : Function.Surjective e.hom.hom :=
      (ModuleCat.epi_iff_surjective e.hom).mp
        ((forget₂ (FGModuleCat.{0} QAlg) (ModuleCat QAlg)).map_epi e)
    obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom hsurj
    exact ⟨InducedCategory.homMk (ModuleCat.ofHom g), by
      apply InducedCategory.hom_ext; ext m; exact LinearMap.congr_fun hg m⟩⟩

private instance projective_fgP (i : Fin 3) : Projective (fgP i) :=
  projective_of_modProj (projective_projSubmod i)

private noncomputable def homFromP (i : Fin 3) (M : FGModuleCat.{0} QAlg) :
    letI : Module ℂ M.obj := fgCMod M
    (fgP i ⟶ M) ≃ₗ[ℂ] idemComp i M.obj := by
  letI : Module ℂ M.obj := fgCMod M
  exact
    { toFun := fun f => ⟨f.hom.hom (pIdem i), by
        change qbasis (idemPath i) • f.hom.hom (pIdem i) = f.hom.hom (pIdem i)
        rw [← f.hom.hom.map_smul (qbasis (idemPath i)) (pIdem i)]
        congr 1; apply Subtype.ext
        change qbasis (idemPath i) * qbasis (idemPath i) = qbasis (idemPath i)
        rw [idemPath_mul, if_pos rfl]⟩
      invFun := fun x => InducedCategory.homMk <| ModuleCat.ofHom
        { toFun := fun r => r.1 • x.1
          map_add' := fun r1 r2 => add_smul r1.1 r2.1 x.1
          map_smul' := fun a r => mul_smul a r.1 x.1 }
      left_inv := fun f => by
        apply InducedCategory.hom_ext; ext r
        change r.1 • f.hom.hom (pIdem i) = f.hom.hom r
        rw [← f.hom.hom.map_smul r.1 (pIdem i)]
        congr 1; apply Subtype.ext
        exact (mem_projSubmod_iff i r.1).mp r.2
      right_inv := fun x => Subtype.ext x.2
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }

private lemma finrank_idem_fgP (i j : Fin 3) (S : Finset QPath)
    (hS : ∀ p ∈ S, qbasis (idemPath j) * qbasis p = qbasis p ∧
                   qbasis p * qbasis (idemPath i) = qbasis p)
    (h0 : ∀ (x : QAlg), qbasis (idemPath j) * x = x → x * qbasis (idemPath i) = x →
            ∀ q, q ∉ S → x q = 0) :
    (letI := fgCMod (fgP i); Module.finrank ℂ (idemComp j (fgP i).obj)) = S.card := by
  let _ := fgCMod (fgP i)
  have hsum_q : ∀ (T : Finset {x // x ∈ S}) (F : {x // x ∈ S} → QAlg) (q : QPath),
      (∑ b ∈ T, F b) q = ∑ b ∈ T, F b q := fun T F q =>
    Finset.induction_on T rfl fun a T ha ih => by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, qadd_def, ih]
  let eqv : idemComp j (fgP i).obj ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun x p => x.1.1 p.1
      invFun := fun f => ⟨⟨∑ p : S, f p • qbasis p.1, (mem_projSubmod_iff i _).mpr <| by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun ⟨p, hp⟩ _ => by
            rw [Algebra.smul_mul_assoc, (hS p hp).2]⟩,
        Subtype.ext <| by
          change qbasis (idemPath j) * ∑ p : S, f p • qbasis p.1 = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ⟨p, hp⟩ _ => by
            rw [Algebra.mul_smul_comm, (hS p hp).1]⟩
      left_inv := fun x => Subtype.ext <| Subtype.ext <| qAlg_ext fun q => by
        change (∑ p : S, x.1.1 p.1 • qbasis p.1) q = x.1.1 q
        simp only [hsum_q, qsmul_def, qbasis_apply, mul_ite, mul_one, mul_zero]
        by_cases hq : q ∈ S
        · rw [Finset.sum_eq_single (⟨q, hq⟩ : S)
            (fun b _ hb => if_neg fun h => hb (Subtype.ext h.symm))
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        · rw [Finset.sum_eq_zero (fun b _ => if_neg fun h : q = b.1 => hq (h.symm ▸ b.2))]
          exact (h0 x.1.1 (congr_arg Subtype.val x.2) ((mem_projSubmod_iff i x.1.1).mp x.1.2) q hq).symm
      right_inv := fun f => funext fun ⟨p, hp⟩ => by
        change (∑ b : S, f b • qbasis b.1) p = f ⟨p, hp⟩
        simp only [hsum_q, qsmul_def, qbasis_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (⟨p, hp⟩ : S)
          (fun b _ hb => if_neg fun h => hb (Subtype.ext h.symm))
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => funext fun p => by
        change (algebraMap ℂ QAlg c * x.1.1) p.1 = c * x.1.1 p.1
        rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]; rfl }
  rw [LinearEquiv.finrank_eq eqv, Module.finrank_pi, Fintype.card_coe]

private lemma dimVec_fgP :
    dimVec (fgP 0) = (1, 2, 4) ∧ dimVec (fgP 1) = (0, 1, 2) ∧ dimVec (fgP 2) = (0, 0, 1) := by
  have hne : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  have h00 := finrank_idem_fgP 0 0 {.e0}
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; constructor <;> (refine qAlg_ext fun q => by cases q <;> simp [idemPath, qmul_def, qmul, qbasis_apply]))
    (fun x hl hr q hq => by cases q <;> first
      | exact absurd (Finset.mem_singleton_self _) hq
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hl _).symm)

  have h01 := finrank_idem_fgP 0 1 {.a 0, .a 1}
    (fun p hp => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> (constructor <;> (refine qAlg_ext fun q => by cases q <;> simp [idemPath, qmul_def, qmul, qbasis_apply])))
    (fun x hl hr q hq => by cases q with
      | a s => exfalso; apply hq; fin_cases s <;> simp
      | _ => first
        | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hl _).symm
        | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hr _).symm)
  have h02 := finrank_idem_fgP 0 2 {.ba 0 0, .ba 0 1, .ba 1 0, .ba 1 1}
    (fun p hp => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> (constructor <;> (refine qAlg_ext fun q => by cases q <;> simp [idemPath, qmul_def, qmul, qbasis_apply])))
    (fun x hl hr q hq => by cases q with
      | ba t s => exfalso; apply hq; fin_cases t <;> fin_cases s <;> simp
      | _ => first
        | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hl _).symm
        | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hr _).symm)
  have h10 := finrank_idem_fgP 1 0 ∅ (fun _ h => absurd h (Finset.notMem_empty _))
    (fun x hl hr q _ => by cases q <;> first
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hl _).symm
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hr _).symm)
  have h11 := finrank_idem_fgP 1 1 {.e1}
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; constructor <;> (refine qAlg_ext fun q => by cases q <;> simp [idemPath, qmul_def, qmul, qbasis_apply]))
    (fun x hl hr q hq => by cases q <;> first
      | exact absurd (Finset.mem_singleton_self _) hq
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hl _).symm
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hr _).symm)
  have h12 := finrank_idem_fgP 1 2 {.b 0, .b 1}
    (fun p hp => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> (constructor <;> (refine qAlg_ext fun q => by cases q <;> simp [idemPath, qmul_def, qmul, qbasis_apply])))
    (fun x hl hr q hq => by cases q with
      | b t => exfalso; apply hq; fin_cases t <;> simp
      | _ => first
        | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hl _).symm
        | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hr _).symm)
  have h20 := finrank_idem_fgP 2 0 ∅ (fun _ h => absurd h (Finset.notMem_empty _))
    (fun x hl hr q _ => by cases q <;> first
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hl _).symm
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hr _).symm)
  have h21 := finrank_idem_fgP 2 1 ∅ (fun _ h => absurd h (Finset.notMem_empty _))
    (fun x hl hr q _ => by cases q <;> first
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hl _).symm
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hr _).symm)
  have h22 := finrank_idem_fgP 2 2 {.e2}
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; constructor <;> (refine qAlg_ext fun q => by cases q <;> simp [idemPath, qmul_def, qmul, qbasis_apply]))
    (fun x hl hr q hq => by cases q <;> first
      | exact absurd (Finset.mem_singleton_self _) hq
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hl _).symm
      | simpa [idemPath, qmul_def, qmul, qbasis_apply] using (congr_fun hr _).symm)
  have hc01 : ({QPath.a 0, QPath.a 1} : Finset QPath).card = 2 :=
    Finset.card_pair fun h => hne (QPath.a.inj h)
  have hc12 : ({QPath.b 0, QPath.b 1} : Finset QPath).card = 2 :=
    Finset.card_pair fun h => hne (QPath.b.inj h)
  have hc02 : ({QPath.ba 0 0, QPath.ba 0 1, QPath.ba 1 0, QPath.ba 1 1} : Finset QPath).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hne (QPath.ba.inj h).2, fun h => hne (QPath.ba.inj h).1, fun h => hne (QPath.ba.inj h).1⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hne (QPath.ba.inj h).1, fun h => hne (QPath.ba.inj h).1⟩),
        Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact fun h => hne (QPath.ba.inj h).2),
        Finset.card_singleton]
  simp only [dimVec, h00, h01, h02, h10, h11, h12, h20, h21, h22, hc01, hc12, hc02,
    Finset.card_singleton, Finset.card_empty]
  exact ⟨rfl, rfl, rfl⟩

private noncomputable instance finDim_hom_fg (M N : FGModuleCat.{0} QAlg) :
    FiniteDimensional ℂ (M ⟶ N) := by
  let _ := fgCMod M; let _ := fgCMod N
  have := fgFinDim M; have := fgFinDim N
  let bM := Module.finBasis ℂ M.obj
  let ev : (M ⟶ N) →ₗ[ℂ] (_ → N.obj) :=
    { toFun := fun φ i => φ.hom.hom (bM i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective ev fun φ ψ h => by
    apply InducedCategory.hom_ext; ext m
    conv_lhs => rw [← bM.sum_repr m]
    conv_rhs => rw [← bM.sum_repr m]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hom_cLinear φ, hom_cLinear ψ, show φ.hom.hom (bM i) = ψ.hom.hom (bM i) from congr_fun h i]

private lemma end_scalar_fgP (i : Fin 3) (f : fgP i ⟶ fgP i) :
    ∃ c : ℂ, f = c • 𝟙 (fgP i) := by
  have hfr : Module.finrank ℂ (idemComp i (fgP i).obj) = 1 := by
    obtain ⟨h0, h1, h2⟩ := dimVec_fgP
    fin_cases i
    · exact Int.ofNat.inj (congr_arg Prod.fst h0)
    · exact Int.ofNat.inj (congr_arg (fun z => z.2.1) h1)
    · exact Int.ofNat.inj (congr_arg (fun z => z.2.2) h2)
  have h1 : Module.finrank ℂ (fgP i ⟶ fgP i) = 1 :=
    (LinearEquiv.finrank_eq (homFromP i (fgP i))).trans hfr
  have hid_ne : (𝟙 (fgP i) : fgP i ⟶ fgP i) ≠ 0 := fun h => by
    have hv : (pIdem i).1 (idemPath i) = 0 := congr_arg (fun z : projSubmod i => z.1 (idemPath i))
      (LinearMap.congr_fun (congr_arg (fun g : fgP i ⟶ fgP i => g.hom.hom) h) (pIdem i))
    simp [pIdem, qbasis_apply] at hv
  have htop : Submodule.span ℂ {(𝟙 (fgP i) : fgP i ⟶ fgP i)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hid_ne, h1])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : f ∈ _)
  exact ⟨c, hc.symm⟩

private lemma hom_fgP_zero {i j : Fin 3} (hij : i < j) (f : fgP i ⟶ fgP j) : f = 0 := by
  let _ := fgCMod (fgP j)
  have hfr : Module.finrank ℂ (fgP i ⟶ fgP j) = 0 := by
    rw [LinearEquiv.finrank_eq (homFromP i (fgP j))]
    obtain ⟨h0, h1, h2⟩ := dimVec_fgP
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact Int.ofNat.inj (congr_arg Prod.fst h1)
    · exact Int.ofNat.inj (congr_arg Prod.fst h2)
    · exact Int.ofNat.inj (congr_arg (fun z => z.2.1) h2)
  have : Subsingleton (fgP i ⟶ fgP j) := Module.finrank_zero_iff.mp hfr
  exact Subsingleton.elim f 0

private noncomputable def regDecompIso :
    FGModuleCat.of QAlg QAlg ≅ fgP 0 ⊞ (fgP 1 ⊞ fgP 2) :=
  let toP : ∀ i : Fin 3, FGModuleCat.of QAlg QAlg ⟶ fgP i := fun i =>
    InducedCategory.homMk <| ModuleCat.ofHom
      { toFun := fun x => ⟨x * qbasis (idemPath i), x, rfl⟩
        map_add' := fun x y => Subtype.ext (add_mul x y _)
        map_smul' := fun a x => Subtype.ext (mul_assoc a x _) }
  let fromP : ∀ i : Fin 3, fgP i ⟶ FGModuleCat.of QAlg QAlg := fun i =>
    InducedCategory.homMk <| ModuleCat.ofHom (projSubmod i).subtype
  have hsame : ∀ i : Fin 3, fromP i ≫ toP i = 𝟙 (fgP i) := fun i => by
    apply InducedCategory.hom_ext; ext r; apply Subtype.ext
    exact (mem_projSubmod_iff i r.1).mp r.2
  have hdiff : ∀ {i j : Fin 3}, i ≠ j → fromP i ≫ toP j = 0 := fun h => by
    apply InducedCategory.hom_ext; ext r; apply Subtype.ext
    change r.1 * qbasis (idemPath _) = 0
    rw [← (mem_projSubmod_iff _ r.1).mp r.2, mul_assoc, idemPath_mul, if_neg h, mul_zero]
  { hom := biprod.lift (toP 0) (biprod.lift (toP 1) (toP 2))
    inv := biprod.desc (fromP 0) (biprod.desc (fromP 1) (fromP 2))
    hom_inv_id := by
      simp only [biprod.lift_desc]
      apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change x * qbasis .e0 + (x * qbasis .e1 + x * qbasis .e2) = x
      rw [← add_assoc, ← mul_add, ← mul_add, ← qone_eq, mul_one]
    inv_hom_id := by
      have h01 : fromP 0 ≫ toP 1 = 0 := hdiff (fun h => absurd (congr_arg Fin.val h) (by norm_num))
      have h02 : fromP 0 ≫ toP 2 = 0 := hdiff (fun h => absurd (congr_arg Fin.val h) (by norm_num))
      have h10 : fromP 1 ≫ toP 0 = 0 := hdiff (fun h => absurd (congr_arg Fin.val h) (by norm_num))
      have h12 : fromP 1 ≫ toP 2 = 0 := hdiff (fun h => absurd (congr_arg Fin.val h) (by norm_num))
      have h20 : fromP 2 ≫ toP 0 = 0 := hdiff (fun h => absurd (congr_arg Fin.val h) (by norm_num))
      have h21 : fromP 2 ≫ toP 1 = 0 := hdiff (fun h => absurd (congr_arg Fin.val h) (by norm_num))
      apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp [hsame]
        · apply biprod.hom_ext <;> simp [h01, h02]
      · apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp [h10]
          · apply biprod.hom_ext <;> simp [hsame, h12]
        · apply biprod.hom_ext
          · simp [h20]
          · apply biprod.hom_ext <;> simp [hsame, h21] }

/-- Finite biproduct projective resolution `0 → fgK1 M → fgK0 M → M → 0` in `FGModuleCat.{0} QAlg`. -/
private lemma fgProjRes (M : FGModuleCat.{0} QAlg) :
    ∃ (d0 d1 d2 : ℕ) (S : ShortComplex (FGModuleCat.{0} QAlg)),
      S.X₁ = (let _ : Module.Finite QAlg (basisK1 (Fin d0) (Fin d1)) := fg_of_finDim _
              FGModuleCat.of QAlg (basisK1 (Fin d0) (Fin d1))) ∧
      S.X₂ = (let _ : Module.Finite QAlg (basisK0 (Fin d0) (Fin d1) (Fin d2)) := fg_of_finDim _
              FGModuleCat.of QAlg (basisK0 (Fin d0) (Fin d1) (Fin d2))) ∧
      S.X₃ = M ∧
      S.ShortExact ∧ Projective S.X₁ ∧ Projective S.X₂ ∧
      dimVec M = ((d0 : ℤ), (d1 : ℤ), (d2 : ℤ)) ∧
      (∀ N : FGModuleCat.{0} QAlg,
        (Module.finrank ℂ (S.X₂ ⟶ N) : ℤ) =
          d0 * (dimVec N).1 + d1 * (dimVec N).2.1 + d2 * (dimVec N).2.2 ∧
        (Module.finrank ℂ (S.X₁ ⟶ N) : ℤ) =
          2 * d0 * (dimVec N).2.1 + 2 * d1 * (dimVec N).2.2) := by
  let _ : Module ℂ M.obj := fgCMod M
  have : FiniteDimensional ℂ M.obj := fgFinDim M
  let d0 := Module.finrank ℂ (idemComp 0 M.obj)
  let d1 := Module.finrank ℂ (idemComp 1 M.obj)
  let d2 := Module.finrank ℂ (idemComp 2 M.obj)
  let b0 := Module.finBasis ℂ (idemComp 0 M.obj)
  let b1 := Module.finBasis ℂ (idemComp 1 M.obj)
  let b2 := Module.finBasis ℂ (idemComp 2 M.obj)
  obtain ⟨hi, hs, hr⟩ := basisRes_exact b0 b1 b2
  have : Module.Finite QAlg (basisK1 (Fin d0) (Fin d1)) := fg_of_finDim _
  have : Module.Finite QAlg (basisK0 (Fin d0) (Fin d1) (Fin d2)) := fg_of_finDim _
  let X1 : FGModuleCat.{0} QAlg := FGModuleCat.of QAlg (basisK1 (Fin d0) (Fin d1))
  let X2 : FGModuleCat.{0} QAlg := FGModuleCat.of QAlg (basisK0 (Fin d0) (Fin d1) (Fin d2))
  let f : X1 ⟶ X2 := InducedCategory.homMk (ModuleCat.ofHom (basisResD b0 b1 b2))
  let g : X2 ⟶ M := InducedCategory.homMk (ModuleCat.ofHom (basisResEps b0 b1 b2))
  have hSE := mk_fg_shortExact f g hi hs hr
  have hhom_finsupp : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i : Fin 3)
      [hfi : Module.Finite QAlg (ι →₀ projSubmod i)] (N : FGModuleCat.{0} QAlg),
      Module.finrank ℂ (@FGModuleCat.of QAlg _ (ι →₀ projSubmod i) _ _ hfi ⟶ N) =
        Fintype.card ι * (letI := fgCMod N; Module.finrank ℂ (idemComp i N.obj)) := by
    intro ι _ _ i hfi N
    let _ := fgCMod N
    have : FiniteDimensional ℂ N.obj := fgFinDim N
    have : FiniteDimensional ℂ (fgP i ⟶ N) := finDim_hom_fg (fgP i) N
    let F : FGModuleCat.{0} QAlg := @FGModuleCat.of QAlg _ (ι →₀ projSubmod i) _ _ hfi
    let eqv : (F ⟶ N) ≃ₗ[ℂ] (ι → (fgP i ⟶ N)) :=
      { toFun := fun φ idx => InducedCategory.homMk <| ModuleCat.ofHom
          (φ.hom.hom.comp (Finsupp.lsingle idx))
        invFun := fun ψ => InducedCategory.homMk <| ModuleCat.ofHom
          { toFun := fun u => u.sum fun idx r => (ψ idx).hom.hom r
            map_add' := fun u v =>
              Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ => map_add _)
            map_smul' := fun a u => finsupp_sum_smul_left a u fun idx => (ψ idx).hom.hom }
        left_inv := fun φ => by
          apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
          change u.sum (fun idx r => φ.hom.hom (Finsupp.single idx r)) = φ.hom.hom u
          exact Finsupp.induction_linear u (by simp)
            (fun u1 u2 h1 h2 => by
              rw [Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by rw [Finsupp.single_add, map_add]), h1, h2, map_add])
            (fun idx r => Finsupp.sum_single_index (by simp))
        right_inv := fun ψ => funext fun idx => by
          apply InducedCategory.hom_ext; ext r
          change (Finsupp.single idx r).sum (fun k q => (ψ k).hom.hom q) = (ψ idx).hom.hom r
          exact Finsupp.sum_single_index (map_zero _)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.finrank_eq eqv, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, LinearEquiv.finrank_eq (homFromP i N)]
  have hhom_prod : ∀ (A B : Type) [AddCommGroup A] [Module QAlg A]
      [hfA : Module.Finite QAlg A] [AddCommGroup B] [Module QAlg B]
      [hfB : Module.Finite QAlg B] [hfAB : Module.Finite QAlg (A × B)]
      (N : FGModuleCat.{0} QAlg),
      Module.finrank ℂ (@FGModuleCat.of QAlg _ (A × B) _ _ hfAB ⟶ N) =
        Module.finrank ℂ (@FGModuleCat.of QAlg _ A _ _ hfA ⟶ N) +
        Module.finrank ℂ (@FGModuleCat.of QAlg _ B _ _ hfB ⟶ N) := by
    intro A B _ _ hfA _ _ hfB hfAB N
    let FA := @FGModuleCat.of QAlg _ A _ _ hfA
    let FB := @FGModuleCat.of QAlg _ B _ _ hfB
    let FAB := @FGModuleCat.of QAlg _ (A × B) _ _ hfAB
    have := finDim_hom_fg FA N; have := finDim_hom_fg FB N
    let eqv : (FAB ⟶ N) ≃ₗ[ℂ] (FA ⟶ N) × (FB ⟶ N) :=
      { toFun := fun φ =>
          (InducedCategory.homMk (ModuleCat.ofHom (φ.hom.hom.comp (LinearMap.inl QAlg A B))),
           InducedCategory.homMk (ModuleCat.ofHom (φ.hom.hom.comp (LinearMap.inr QAlg A B))))
        invFun := fun p =>
          InducedCategory.homMk (ModuleCat.ofHom (p.1.hom.hom.coprod p.2.hom.hom))
        left_inv := fun φ => by
          apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
          rintro ⟨a, b⟩
          change φ.hom.hom (a, 0) + φ.hom.hom (0, b) = φ.hom.hom (a, b)
          rw [← LinearMap.map_add]; exact congr_arg φ.hom.hom (Prod.ext (add_zero a) (zero_add b))
        right_inv := fun ⟨p1, p2⟩ => Prod.ext
          (by apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
              intro x; change p1.hom.hom x + p2.hom.hom 0 = p1.hom.hom x; simp)
          (by apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
              intro x; change p1.hom.hom 0 + p2.hom.hom x = p2.hom.hom x; simp)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.finrank_eq eqv, Module.finrank_prod]
  refine ⟨d0, d1, d2, _, rfl, rfl, rfl, hSE,
    projective_of_modProj (projective_basisK1 _ _),
    projective_of_modProj (projective_basisK0 _ _ _),
    rfl, fun N => ⟨?_, ?_⟩⟩
  · have : Module.Finite QAlg (Fin d0 →₀ projSubmod 0) := fg_of_finDim _
    have : Module.Finite QAlg (Fin d1 →₀ projSubmod 1) := fg_of_finDim _
    have : Module.Finite QAlg (Fin d2 →₀ projSubmod 2) := fg_of_finDim _
    have : Module.Finite QAlg ((Fin d1 →₀ projSubmod 1) × (Fin d2 →₀ projSubmod 2)) :=
      fg_of_finDim _
    have hX2 : Module.finrank ℂ (X2 ⟶ N) = _ := (hhom_prod (Fin d0 →₀ projSubmod 0)
      ((Fin d1 →₀ projSubmod 1) × (Fin d2 →₀ projSubmod 2)) N).trans
      (congr_arg (_ + ·) (hhom_prod (Fin d1 →₀ projSubmod 1) (Fin d2 →₀ projSubmod 2) N))
    rw [hhom_finsupp, hhom_finsupp, hhom_finsupp] at hX2
    exact (congr_arg Nat.cast hX2).trans (by simp [dimVec]; ring)
  · have : Module.Finite QAlg (Fin 2 × Fin d0 →₀ projSubmod 1) := fg_of_finDim _
    have : Module.Finite QAlg (Fin 2 × Fin d1 →₀ projSubmod 2) := fg_of_finDim _
    have hX1 : Module.finrank ℂ (X1 ⟶ N) = _ :=
      hhom_prod (Fin 2 × Fin d0 →₀ projSubmod 1) (Fin 2 × Fin d1 →₀ projSubmod 2) N
    rw [hhom_finsupp, hhom_finsupp] at hX1
    exact (congr_arg Nat.cast hX1).trans (by simp [dimVec])

/-- Hereditariness in `FGModuleCat.{0} QAlg`: `Ext^n(M, N) = 0` for all `n ≥ 2`. -/
private lemma ext_eq_zero_ge_two (M N : FGModuleCat.{0} QAlg) (n : ℕ) :
    letI := hasExt_FG
    ∀ α : Ext M N (n + 2), α = 0 := by
  let _ := hasExt_FG
  obtain ⟨_, _, _, S, _, _, hX3, hSE, hP1, hP2, _, _⟩ := fgProjRes M
  have hall : ∀ α : Ext S.X₃ N (n + 2), α = 0 := fun α => by
    have hcomp0 : (Ext.mk₀ S.g).comp α (zero_add (n + 2)) = 0 :=
      Ext.eq_zero_of_projective _
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hSE N α hcomp0 (by omega : 1 + (n + 1) = n + 2)
    rw [Ext.eq_zero_of_projective β, Ext.comp_zero] at hβ
    exact hβ.symm
  exact hX3 ▸ hall

private def eulerForm (u v : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 - 2 * u.1 * v.2.1 - 2 * u.2.1 * v.2.2

/-- Exact Ringel/projective-resolution presentation of `Ext¹(M, N)` as `coker(f* : Hom(K₀, N) →
Hom(K₁, N))`, and Euler-form formula `dim Hom(M, N) - dim Ext¹(M, N) = ⟨dim M, dim N⟩`. -/
private lemma ext1_coker_and_euler (M N : FGModuleCat.{0} QAlg) :
    letI := hasExt_FG
    FiniteDimensional ℂ (Ext M N 1) ∧
      (Module.finrank ℂ (M ⟶ N) : ℤ) - (Module.finrank ℂ (Ext M N 1) : ℤ) =
        eulerForm (dimVec M) (dimVec N) := by
  let _ := hasExt_FG
  obtain ⟨d0, d1, d2, S, _, _, hX3, hSE, hP1, hP2, hdim, hhom⟩ := fgProjRes M
  suffices FiniteDimensional ℂ (Ext S.X₃ N 1) ∧
      (Module.finrank ℂ (S.X₃ ⟶ N) : ℤ) - (Module.finrank ℂ (Ext S.X₃ N 1) : ℤ) =
        eulerForm (dimVec S.X₃) (dimVec N) by
    exact hX3 ▸ this
  rw [← hX3] at hdim
  have := finDim_hom_fg S.X₃ N
  have := finDim_hom_fg S.X₂ N
  have := finDim_hom_fg S.X₁ N
  let gStar : (S.X₃ ⟶ N) →ₗ[ℂ] (S.X₂ ⟶ N) :=
    { toFun := fun φ => S.g ≫ φ
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun c φ => by simp [Linear.comp_smul] }
  let fStar : (S.X₂ ⟶ N) →ₗ[ℂ] (S.X₁ ⟶ N) :=
    { toFun := fun φ => S.f ≫ φ
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun c φ => by simp [Linear.comp_smul] }
  let δMap : (S.X₁ ⟶ N) →ₗ[ℂ] Ext S.X₃ N 1 :=
    { toFun := fun φ => hSE.extClass.comp (Ext.mk₀ φ) (add_zero 1)
      map_add' := fun φ ψ => by rw [Ext.mk₀_add, Ext.comp_add]
      map_smul' := fun c φ => by rw [Ext.mk₀_smul, Ext.comp_smul]; rfl }
  have hg_inj : Function.Injective gStar := fun φ ψ h =>
    haveI := hSE.epi_g; (cancel_epi S.g).mp h
  have hker_f : LinearMap.ker fStar = LinearMap.range gStar := by
    ext φ; constructor
    · intro hφ
      have := hSE.epi_g
      exact ⟨hSE.exact.desc φ hφ, hSE.exact.g_desc φ hφ⟩
    · rintro ⟨ψ, rfl⟩; change (S.f ≫ S.g) ≫ ψ = 0; simp [S.zero]
  have hδ_surj : Function.Surjective δMap := fun α => by
    have h0 : (Ext.mk₀ S.g).comp α (zero_add 1) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hSE N α h0 (add_zero 1)
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (X := S.X₁) (Y := N)).2 β
    exact ⟨φ, hβ⟩
  have hker_δ : LinearMap.ker δMap = LinearMap.range fStar := by
    ext φ; constructor
    · intro hφ
      obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ hSE N (Ext.mk₀ φ) (add_zero 1) hφ
      obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective (X := S.X₂) (Y := N)).2 β
      refine ⟨ψ, (Ext.mk₀_bijective (X := S.X₁) (Y := N)).1 ?_⟩
      change Ext.mk₀ (S.f ≫ ψ) = Ext.mk₀ φ
      rw [← Ext.mk₀_comp_mk₀]; exact hβ
    · rintro ⟨ψ, rfl⟩
      change hSE.extClass.comp (Ext.mk₀ (S.f ≫ ψ)) (add_zero 1) = 0
      rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hSE.extClass_comp,
        Ext.zero_comp]
  have : FiniteDimensional ℂ (Ext S.X₃ N 1) :=
    Module.Finite.of_surjective δMap hδ_surj
  have hr1 := LinearMap.finrank_range_add_finrank_ker fStar
  rw [hker_f, LinearMap.finrank_range_of_inj hg_inj] at hr1
  have hr2 := LinearMap.finrank_range_add_finrank_ker δMap
  rw [LinearMap.range_eq_top.mpr hδ_surj, finrank_top, hker_δ] at hr2
  obtain ⟨hh2, hh1⟩ := hhom N
  refine ⟨‹_›, ?_⟩
  rw [hdim, eulerForm]
  have : (Module.finrank ℂ (S.X₃ ⟶ N) : ℤ) - (Module.finrank ℂ (Ext S.X₃ N 1) : ℤ) =
      (Module.finrank ℂ (S.X₂ ⟶ N) : ℤ) - (Module.finrank ℂ (S.X₁ ⟶ N) : ℤ) := by omega
  rw [this, hh2, hh1]; ring

private lemma ext1_zero_of_euler {M N : FGModuleCat.{0} QAlg}
    (h : (Module.finrank ℂ (M ⟶ N) : ℤ) = eulerForm (dimVec M) (dimVec N)) :
    letI := hasExt_FG
    ∀ α : Ext M N 1, α = 0 := by
  let _ := hasExt_FG
  obtain ⟨hfd, heu⟩ := ext1_coker_and_euler M N
  have hfr : Module.finrank ℂ (Ext M N 1) = 0 := by omega
  have : Subsingleton (Ext M N 1) := Module.finrank_zero_iff.mp hfr
  exact fun α => Subsingleton.elim α 0

/-- Basic indecomposable injectives `fgI i = Hom_ℂ(e_i QAlg, ℂ)` with `Hom(N, fgI i) ≃ Dual ℂ (e_i N)`.
-/
private def injSubspace (i : Fin 3) : Submodule ℂ QAlg where
  carrier := {x | qbasis (idemPath i) * x = x}
  add_mem' := fun {a b} ha hb => by
    change qbasis (idemPath i) * (a + b) = a + b; rw [mul_add, ha, hb]
  zero_mem' := mul_zero _
  smul_mem' := fun c {a} ha => by
    change qbasis (idemPath i) * (c • a) = c • a; rw [Algebra.mul_smul_comm, ha]

private abbrev injCarrier (i : Fin 3) : Type := injSubspace i →ₗ[ℂ] ℂ

private noncomputable instance injQMod (i : Fin 3) : Module QAlg (injCarrier i) where
  smul a φ :=
    { toFun := fun r => φ ⟨r.1 * a, by
        change qbasis (idemPath i) * (r.1 * a) = _; rw [← mul_assoc, r.2]⟩
      map_add' := fun r1 r2 => by
        rw [← φ.map_add]; congr 1; exact Subtype.ext (add_mul r1.1 r2.1 a)
      map_smul' := fun c r => by
        rw [← φ.map_smul]; congr 1; exact Subtype.ext (Algebra.smul_mul_assoc c r.1 a) }
  one_smul φ := LinearMap.ext fun r => congr_arg φ (Subtype.ext (mul_one r.1))
  mul_smul a b φ := LinearMap.ext fun r => congr_arg φ (Subtype.ext (mul_assoc r.1 a b).symm)
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul a b φ := LinearMap.ext fun r => by
    change φ ⟨r.1 * (a + b), _⟩ = φ ⟨r.1 * a, _⟩ + φ ⟨r.1 * b, _⟩
    rw [← φ.map_add]; congr 1; exact Subtype.ext (mul_add r.1 a b)
  zero_smul φ := LinearMap.ext fun r => by
    have h0 : (⟨r.1 * 0, by change qbasis (idemPath i) * (r.1 * 0) = r.1 * 0
                            rw [mul_zero, mul_zero]⟩ : injSubspace i) = 0 :=
      Subtype.ext (mul_zero r.1)
    exact (congr_arg φ h0).trans (map_zero φ)

private instance (i : Fin 3) : IsScalarTower ℂ QAlg (injCarrier i) :=
  ⟨fun c a φ => LinearMap.ext fun r => by
    have heq : (⟨r.1 * (c • a), by change qbasis (idemPath i) * _ = _
                                   rw [← mul_assoc, r.2]⟩ : injSubspace i) =
        c • ⟨r.1 * a, by change qbasis (idemPath i) * _ = _; rw [← mul_assoc, r.2]⟩ :=
      Subtype.ext (Algebra.mul_smul_comm c r.1 a)
    exact (congr_arg φ heq).trans (φ.map_smul c _)⟩

private noncomputable abbrev fgI (i : Fin 3) : FGModuleCat.{0} QAlg :=
  have : Module.Finite QAlg (injCarrier i) := fg_of_finDim (injCarrier i)
  FGModuleCat.of QAlg (injCarrier i)

private def iIdem (i : Fin 3) : injSubspace i :=
  ⟨qbasis (idemPath i), by change qbasis (idemPath i) * _ = _; rw [idemPath_mul, if_pos rfl]⟩

private noncomputable def homToI (i : Fin 3) (N : FGModuleCat.{0} QAlg) :
    letI : Module ℂ N.obj := fgCMod N
    (N ⟶ fgI i) ≃ₗ[ℂ] Module.Dual ℂ (idemComp i N.obj) := by
  letI : Module ℂ N.obj := fgCMod N
  exact
    { toFun := fun ψ =>
        { toFun := fun x => (ψ.hom.hom x.1) (iIdem i)
          map_add' := fun x y => by simp
          map_smul' := fun c x => by
            change (ψ.hom.hom (algebraMap ℂ QAlg c • x.1)) (iIdem i) =
              c • (ψ.hom.hom x.1) (iIdem i)
            rw [ψ.hom.hom.map_smul]
            change (ψ.hom.hom x.1) ⟨qbasis (idemPath i) * algebraMap ℂ QAlg c, _⟩ = _
            have hsc : (⟨qbasis (idemPath i) * algebraMap ℂ QAlg c,
                by change qbasis (idemPath i) * (qbasis (idemPath i) * _) = _; rw [← mul_assoc, idemPath_mul, if_pos rfl]⟩ : injSubspace i) = c • iIdem i :=
              Subtype.ext (by change qbasis (idemPath i) * algebraMap ℂ QAlg c = c • qbasis (idemPath i); rw [← Algebra.commutes, Algebra.smul_def])
            rw [hsc, map_smul] }
      invFun := fun ℓ => InducedCategory.homMk <| ModuleCat.ofHom
        { toFun := fun n =>
            { toFun := fun r => ℓ ⟨r.1 • n, by
                change qbasis (idemPath i) • (r.1 • n) = r.1 • n
                rw [← mul_smul, r.2]⟩
              map_add' := fun r1 r2 => by
                rw [← ℓ.map_add]; congr 1; exact Subtype.ext (add_smul r1.1 r2.1 n)
              map_smul' := fun c r => by
                rw [← ℓ.map_smul]; congr 1
                apply Subtype.ext
                change (c • r.1) • n = algebraMap ℂ QAlg c • (r.1 • n)
                rw [Algebra.smul_def, mul_smul] }
          map_add' := fun n1 n2 => LinearMap.ext fun r => by
            change ℓ ⟨r.1 • (n1 + n2), _⟩ = ℓ ⟨r.1 • n1, _⟩ + ℓ ⟨r.1 • n2, _⟩
            rw [← ℓ.map_add]; congr 1; exact Subtype.ext (smul_add r.1 n1 n2)
          map_smul' := fun a n => LinearMap.ext fun r => by
            change ℓ ⟨r.1 • (a • n), _⟩ = ℓ ⟨(r.1 * a) • n, _⟩
            congr 1; exact Subtype.ext (mul_smul r.1 a n).symm }
      left_inv := fun ψ => by
        apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
        intro n; apply LinearMap.ext; intro r
        change (ψ.hom.hom (r.1 • n)) (iIdem i) = (ψ.hom.hom n) r
        rw [ψ.hom.hom.map_smul]
        change (ψ.hom.hom n) ⟨qbasis (idemPath i) * r.1, _⟩ = (ψ.hom.hom n) r
        congr 1; exact Subtype.ext r.2
      right_inv := fun ℓ => LinearMap.ext fun x => by
        change ℓ ⟨qbasis (idemPath i) • x.1, _⟩ = ℓ x
        congr 1; exact Subtype.ext x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun c ψ => LinearMap.ext fun x => by
        change ((algebraMap ℂ QAlg c • ψ.hom.hom x.1) : injCarrier i) (iIdem i) =
          c * (ψ.hom.hom x.1) (iIdem i)
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]; rfl }

private lemma homToI_natural (i : Fin 3) {N N' : FGModuleCat.{0} QAlg} (α : N ⟶ N')
    (ψ : N' ⟶ fgI i) (x : idemComp i N.obj) :
    homToI i N (α ≫ ψ) x = homToI i N' ψ ⟨α.hom.hom x.1, by
      change qbasis (idemPath i) • _ = _; rw [← map_smul, x.2]⟩ := by
  dsimp [homToI]; rfl

private instance injective_fgI (i : Fin 3) : Injective (fgI i) :=
  ⟨fun {X Y} g f hf => by
    let _ := fgCMod X; let _ := fgCMod Y
    have hfinj : Function.Injective f.hom.hom :=
      (ModuleCat.mono_iff_injective f.hom).mp
        ((forget₂ (FGModuleCat.{0} QAlg) (ModuleCat QAlg)).map_mono f)
    let fi : idemComp i X.obj →ₗ[ℂ] idemComp i Y.obj :=
      { toFun := fun x => ⟨f.hom.hom x.1, by
          change qbasis (idemPath i) • _ = _; rw [← map_smul, x.2]⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (hom_cLinear f c x.1) }
    have hfi : Function.Injective fi := fun x y h => Subtype.ext (hfinj (congr_arg Subtype.val h))
    obtain ⟨ret, hret⟩ := fi.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hfi)
    refine ⟨(homToI i Y).symm ((homToI i X g).comp ret), ?_⟩
    apply (homToI i X).injective; apply LinearMap.ext; intro x
    rw [homToI_natural i f _ x, (homToI i Y).apply_symm_apply, LinearMap.comp_apply]
    exact congr_arg (homToI i X g) (LinearMap.congr_fun hret x)⟩

/-- Self-duality `opDual : (FGModuleCat.{0} QAlg)ᵒᵖ ⥤ FGModuleCat.{0} QAlg` via `Hom_ℂ(-, ℂ)` composed
with the quiver-reversing anti-involution `qop`. -/
private noncomputable abbrev dualCarrier (M : FGModuleCat.{0} QAlg) : Type :=
  @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) M.obj ℂ _ _ (fgCMod M) _

private noncomputable instance dualCarrierFinDim (M : FGModuleCat.{0} QAlg) :
    FiniteDimensional ℂ (dualCarrier M) := by
  let _ : Module ℂ M.obj := fgCMod M
  have : FiniteDimensional ℂ M.obj := fgFinDim M
  exact inferInstanceAs (FiniteDimensional ℂ (M.obj →ₗ[ℂ] ℂ))

private noncomputable instance dualCarrierQMod (M : FGModuleCat.{0} QAlg) :
    Module QAlg (dualCarrier M) :=
  letI : Module ℂ M.obj := fgCMod M
  { smul := fun a φ =>
      { toFun := fun m => φ (qop a • m)
        map_add' := fun m1 m2 => by simp [smul_add]
        map_smul' := fun c m => by
          change φ (qop a • (algebraMap ℂ QAlg c • m)) = c * φ (qop a • m)
          rw [← mul_smul, ← Algebra.commutes, mul_smul, ← smul_eq_mul, ← φ.map_smul]; rfl }
    one_smul := fun φ => LinearMap.ext fun m => by
      change φ (qop 1 • m) = φ m; rw [qop_one, one_smul]
    mul_smul := fun a b φ => LinearMap.ext fun m => by
      change φ (qop (a * b) • m) = φ (qop b • (qop a • m))
      rw [qop_mul, mul_smul]
    smul_zero := fun _ => LinearMap.ext fun _ => rfl
    smul_add := fun _ _ _ => LinearMap.ext fun _ => rfl
    add_smul := fun a b φ => LinearMap.ext fun m => by
      change φ (qop (a + b) • m) = φ (qop a • m) + φ (qop b • m)
      rw [qop_add, add_smul, map_add]
    zero_smul := fun φ => LinearMap.ext fun m => by
      change φ (qop 0 • m) = 0
      have h0 : qop 0 = 0 := qAlg_ext fun p => by cases p <;> rfl
      rw [h0, zero_smul, map_zero] }

private noncomputable instance (M : FGModuleCat.{0} QAlg) : IsScalarTower ℂ QAlg (dualCarrier M) :=
  ⟨fun c a φ => LinearMap.ext fun m => by
    let _ : Module ℂ M.obj := fgCMod M
    change φ (qop (c • a) • m) = c * φ (qop a • m)
    rw [qop_smul, Algebra.smul_def, mul_smul, ← smul_eq_mul, ← φ.map_smul]; rfl⟩

private noncomputable instance fg_dualCarrier (M : FGModuleCat.{0} QAlg) :
    Module.Finite QAlg (dualCarrier M) := fg_of_finDim (dualCarrier M)

private noncomputable def dualObj (M : FGModuleCat.{0} QAlg) : FGModuleCat.{0} QAlg :=
  FGModuleCat.of QAlg (dualCarrier M)

private noncomputable def dualMap {M N : FGModuleCat.{0} QAlg} (f : M ⟶ N) :
    dualObj N ⟶ dualObj M :=
  InducedCategory.homMk <| ModuleCat.ofHom
    { toFun := fun (φ : dualCarrier N) =>
        (letI := fgCMod M; letI := fgCMod N
         ({ toFun := fun m => φ (f.hom.hom m)
            map_add' := fun m1 m2 => by simp
            map_smul' := fun c m => by rw [hom_cLinear f, φ.map_smul]; rfl } : dualCarrier M))
      map_add' := fun _ _ => rfl
      map_smul' := fun a (φ : dualCarrier N) => LinearMap.ext fun m => by
        change φ (qop a • f.hom.hom m) = φ (f.hom.hom (qop a • m))
        rw [f.hom.hom.map_smul] }

private lemma dualMap_id (M : FGModuleCat.{0} QAlg) : dualMap (𝟙 M) = 𝟙 (dualObj M) := by
  apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
  intro (_ : dualCarrier M); exact LinearMap.ext fun _ => rfl

private lemma dualMap_comp {A B C : FGModuleCat.{0} QAlg} (f : A ⟶ B) (g : B ⟶ C) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
  intro (_ : dualCarrier C); exact LinearMap.ext fun _ => rfl

private lemma finrank_dualObj (X : FGModuleCat.{0} QAlg) :
    @Module.finrank ℂ (dualObj X).obj _ _ (fgCMod (dualObj X)) =
      @Module.finrank ℂ X.obj _ _ (fgCMod X) := by
  have : @FiniteDimensional ℂ X.obj _ _ (fgCMod X) := fgFinDim X
  let eqv : @LinearEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _
      (dualObj X).obj (dualCarrier X) _ _ (fgCMod (dualObj X)) inferInstance :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl,
      map_smul' := fun c (φ : dualCarrier X) => by
        change algebraMap ℂ QAlg c • φ = c • φ
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul] }
  exact (@LinearEquiv.finrank_eq ℂ (dualObj X).obj (dualCarrier X) _ _
    (fgCMod (dualObj X)) _ inferInstance eqv).trans
    (@Subspace.dual_finrank_eq ℂ X.obj _ _ (fgCMod X))

private noncomputable def bidualIso (M : FGModuleCat.{0} QAlg) : M ≅ dualObj (dualObj M) := by
  let ev : M ⟶ dualObj (dualObj M) := InducedCategory.homMk <| ModuleCat.ofHom
    { toFun := fun m : M.obj =>
        (letI := fgCMod (dualObj M)
         ({ toFun := fun φ : dualCarrier M => φ m, map_add' := fun _ _ => rfl,
            map_smul' := fun c (φ : dualCarrier M) => by
              change (algebraMap ℂ QAlg c • φ) m = c * φ m
              rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]; rfl } :
          dualCarrier (dualObj M)))
      map_add' := fun m1 m2 => LinearMap.ext fun φ : dualCarrier M => map_add φ m1 m2
      map_smul' := fun a m => LinearMap.ext fun φ : dualCarrier M => by
        change φ (a • m) = φ (qop (qop a) • m); rw [qop_qop] }
  have hinj : Function.Injective ev.hom.hom := by
    let _ : Module ℂ M.obj := fgCMod M
    have : FiniteDimensional ℂ M.obj := fgFinDim M
    rw [injective_iff_map_eq_zero]; intro m hm; by_contra hne
    obtain ⟨φ, hφ⟩ := exists_dual_eq_one hne
    have h0 : (show dualCarrier (dualObj M) from ev.hom.hom m) φ = 0 :=
      congr_arg (fun ψ : dualCarrier (dualObj M) => ψ φ) hm
    exact one_ne_zero (hφ.symm.trans h0)
  have hbij : Function.Bijective ev.hom.hom := by
    have hfr : @Module.finrank ℂ M.obj _ _ (fgCMod M) =
        @Module.finrank ℂ (dualObj (dualObj M)).obj _ _ (fgCMod (dualObj (dualObj M))) :=
      ((finrank_dualObj (dualObj M)).trans (finrank_dualObj M)).symm
    let evC : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) M.obj (dualObj (dualObj M)).obj _ _
        (fgCMod M) (fgCMod (dualObj (dualObj M))) :=
      { toFun := ev.hom.hom, map_add' := map_add _, map_smul' := hom_cLinear ev }
    exact ⟨hinj, (letI := fgCMod M; letI := fgCMod (dualObj (dualObj M))
      haveI := fgFinDim M; haveI := fgFinDim (dualObj (dualObj M))
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr (f := evC)).mp hinj)⟩
  exact InducedCategory.isoMk (LinearEquiv.ofBijective ev.hom.hom hbij).toModuleIso

private lemma bidual_natural {M N : FGModuleCat.{0} QAlg} (f : M ⟶ N) :
    (bidualIso M).hom ≫ dualMap (dualMap f) = f ≫ (bidualIso N).hom := by
  apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
  intro m; exact LinearMap.ext fun _ : dualCarrier N => rfl

private lemma bidual_dual_cancel (X : FGModuleCat.{0} QAlg) :
    (bidualIso (dualObj X)).hom ≫ dualMap (bidualIso X).hom = 𝟙 (dualObj X) := by
  apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
  intro (_ : dualCarrier X); exact LinearMap.ext fun _ : X.obj => rfl

private lemma dualMap_bidual_hom (X : FGModuleCat.{0} QAlg) :
    dualMap (bidualIso X).hom = (bidualIso (dualObj X)).inv := by
  rw [← cancel_epi (bidualIso (dualObj X)).hom, bidual_dual_cancel, Iso.hom_inv_id]

private lemma dualMap_bidual_inv (X : FGModuleCat.{0} QAlg) :
    dualMap (bidualIso X).inv = (bidualIso (dualObj X)).hom := by
  rw [← cancel_mono (bidualIso (dualObj X)).inv, Iso.hom_inv_id, ← dualMap_bidual_hom,
    ← dualMap_comp, Iso.hom_inv_id, dualMap_id]

private def swapVec (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (v.2.2, v.2.1, v.1)

private lemma dimVec_dual (M : FGModuleCat.{0} QAlg) : dimVec (dualObj M) = swapVec (dimVec M) := by
  have : FiniteDimensional ℂ M.obj := fgFinDim M
  have hcoord : ∀ i j : Fin 3, qop (qbasis (idemPath i)) = qbasis (idemPath j) →
      (letI := fgCMod (dualObj M); Module.finrank ℂ (idemComp i (dualObj M).obj)) =
        Module.finrank ℂ (idemComp j M.obj) := by
    intro i j hij
    rw [← Subspace.dual_finrank_eq (K := ℂ) (V := idemComp j M.obj)]
    let _ := fgCMod (dualObj M)
    refine LinearEquiv.finrank_eq
      { toFun := fun φ =>
          let φ' : dualCarrier M := φ.1
          { toFun := fun x => φ' x.1
            map_add' := fun x y => map_add φ' x.1 y.1
            map_smul' := fun c x => map_smul φ' c x.1 }
        invFun := fun ℓ =>
          ⟨{ toFun := fun m => ℓ ⟨qbasis (idemPath j) • m, idem_proj_mem j m⟩
             map_add' := fun m1 m2 => by
               rw [← ℓ.map_add]; congr 1; exact Subtype.ext (smul_add _ m1 m2)
             map_smul' := fun c m => by
               rw [← ℓ.map_smul]; congr 1; apply Subtype.ext
               change qbasis (idemPath j) • (algebraMap ℂ QAlg c • m) =
                 algebraMap ℂ QAlg c • (qbasis (idemPath j) • m)
               rw [← mul_smul, ← Algebra.commutes, mul_smul] },
           LinearMap.ext fun m => congr_arg ℓ <| Subtype.ext <| by
             change qbasis (idemPath j) • (qop (qbasis (idemPath i)) • m) =
               qbasis (idemPath j) • m
             rw [hij, ← mul_smul, idemPath_mul, if_pos rfl]⟩
        left_inv := fun φ => Subtype.ext <| LinearMap.ext fun m => by
          let φ' : dualCarrier M := φ.1
          change φ' (qbasis (idemPath j) • m) = φ' m
          rw [← hij]; exact congr_arg (fun ψ : dualCarrier M => ψ m) φ.2
        right_inv := fun ℓ => LinearMap.ext fun x => by
          change ℓ ⟨qbasis (idemPath j) • x.1, _⟩ = ℓ x
          congr 1; exact Subtype.ext x.2
        map_add' := fun _ _ => rfl
        map_smul' := fun c φ => LinearMap.ext fun x => by
          let φ' : dualCarrier M := φ.1
          change (algebraMap ℂ QAlg c • φ') x.1 = c * φ' x.1
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]; rfl }
  have h02 : qop (qbasis (idemPath 0)) = qbasis (idemPath 2) :=
    qAlg_ext fun p => by cases p <;> simp [qop, idemPath, qbasis_apply]
  have h11 : qop (qbasis (idemPath 1)) = qbasis (idemPath 1) :=
    qAlg_ext fun p => by cases p <;> simp [qop, idemPath, qbasis_apply]
  have h20 : qop (qbasis (idemPath 2)) = qbasis (idemPath 0) :=
    qAlg_ext fun p => by cases p <;> simp [qop, idemPath, qbasis_apply]
  simp [dimVec, swapVec, hcoord 0 2 h02, hcoord 1 1 h11, hcoord 2 0 h20]

private lemma dualMap_zero (M N : FGModuleCat.{0} QAlg) : dualMap (0 : M ⟶ N) = 0 := by
  apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
  intro (φ : dualCarrier N); exact LinearMap.ext fun _ => map_zero φ

private lemma dual_shortExact {S : ShortComplex (FGModuleCat.{0} QAlg)} (hS : S.ShortExact) :
    (ShortComplex.mk (dualMap S.g) (dualMap S.f) (by
      rw [← dualMap_comp, S.zero, dualMap_zero])).ShortExact := by
  obtain ⟨hi, hs, hr⟩ := (fg_shortExact_iff S).mp hS
  refine mk_fg_shortExact _ _ ?_ ?_ ?_
  · intro (φ : dualCarrier S.X₃) (ψ : dualCarrier S.X₃) h
    apply LinearMap.ext; intro z
    obtain ⟨y, rfl⟩ := hs z
    exact congr_arg (fun θ : dualCarrier S.X₂ => θ y) h
  · intro (φ : dualCarrier S.X₁)
    let _ := fgCMod S.X₁; let _ := fgCMod S.X₂
    let fC : S.X₁.obj →ₗ[ℂ] S.X₂.obj :=
      { toFun := S.f.hom.hom, map_add' := map_add _, map_smul' := hom_cLinear S.f }
    obtain ⟨ret, hret⟩ := fC.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    exact ⟨φ.comp ret, LinearMap.ext fun x => congr_arg (fun z => φ z) (LinearMap.congr_fun hret x)⟩
  · ext φ; constructor
    · rintro ⟨ψ : dualCarrier S.X₃, rfl⟩
      apply LinearMap.ext; intro x
      change ψ (S.g.hom.hom (S.f.hom.hom x)) = 0
      have hmem : S.f.hom.hom x ∈ LinearMap.ker S.g.hom.hom := hr ▸ ⟨x, rfl⟩
      rw [LinearMap.mem_ker.mp hmem, map_zero]
    · intro hφ
      let φ' : dualCarrier S.X₂ := φ
      let _ := fgCMod S.X₂; let _ := fgCMod S.X₃
      let gC : S.X₂.obj →ₗ[ℂ] S.X₃.obj :=
        { toFun := S.g.hom.hom, map_add' := map_add _, map_smul' := hom_cLinear S.g }
      obtain ⟨sec, hsec⟩ := gC.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
      refine ⟨φ'.comp sec, LinearMap.ext fun y => ?_⟩
      change φ' (sec (S.g.hom.hom y)) = φ' y
      rw [← sub_eq_zero, ← map_sub]
      have : sec (S.g.hom.hom y) - y ∈ LinearMap.ker S.g.hom.hom := by
        rw [LinearMap.mem_ker, map_sub, show S.g.hom.hom (sec (S.g.hom.hom y)) = S.g.hom.hom y
          from LinearMap.congr_fun hsec (S.g.hom.hom y), sub_self]
      rw [← hr] at this
      obtain ⟨x, hx⟩ := this
      rw [← hx]; exact congr_arg (fun θ : dualCarrier S.X₁ => θ x) hφ

private lemma dual_isSplitMono_iff {M N : FGModuleCat.{0} QAlg} (f : M ⟶ N) :
    IsSplitEpi (dualMap f) ↔ IsSplitMono f := by
  constructor
  · rintro ⟨⟨s, hs⟩⟩
    refine ⟨⟨(bidualIso N).hom ≫ dualMap s ≫ (bidualIso M).inv, ?_⟩⟩
    rw [← cancel_mono (bidualIso M).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    rw [← Category.assoc f, ← bidual_natural f, Category.assoc, ← dualMap_comp, hs,
      dualMap_id, Category.comp_id]
  · rintro ⟨⟨r, hr⟩⟩
    exact ⟨⟨dualMap r, by rw [← dualMap_comp, hr, dualMap_id]⟩⟩

private lemma dual_isSplitEpi_iff {M N : FGModuleCat.{0} QAlg} (f : M ⟶ N) :
    IsSplitMono (dualMap f) ↔ IsSplitEpi f := by
  constructor
  · rintro ⟨⟨r, hr⟩⟩
    refine ⟨⟨(bidualIso N).hom ≫ dualMap r ≫ (bidualIso M).inv, ?_⟩⟩
    rw [← cancel_mono (bidualIso N).hom]
    simp only [Category.assoc, Category.id_comp, ← bidual_natural f, Iso.inv_hom_id_assoc]
    rw [← dualMap_comp, hr, dualMap_id, Category.comp_id]
  · rintro ⟨⟨s, hs⟩⟩
    exact ⟨⟨dualMap s, by rw [← dualMap_comp, hs, dualMap_id]⟩⟩

private lemma dual_almostSplit {S : ShortComplex (FGModuleCat.{0} QAlg)}
    (hS : IsAlmostSplitSequence S) :
    IsAlmostSplitSequence (ShortComplex.mk (dualMap S.g) (dualMap S.f) (by
      rw [← dualMap_comp, S.zero, dualMap_zero])) := by
  obtain ⟨hSE, hnsp, hlas, hras⟩ := hS
  refine ⟨dual_shortExact hSE, fun h => hnsp ?_, fun U u hu => ?_, fun V v hv => ?_⟩
  · rcases h with ⟨⟨s, hs⟩⟩
    obtain ⟨⟨r, hr⟩⟩ := (dual_isSplitMono_iff S.f).mp ⟨⟨s, hs⟩⟩
    have hkill : S.f ≫ (𝟙 S.X₂ - r ≫ S.f) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]
    have := hSE.epi_g
    refine ⟨⟨hSE.exact.desc (𝟙 S.X₂ - r ≫ S.f) hkill, ?_⟩⟩
    rw [← cancel_epi S.g, ← Category.assoc, hSE.exact.g_desc, Preadditive.sub_comp,
      Category.id_comp, Category.assoc, S.zero, comp_zero, sub_zero, Category.comp_id]
  · dsimp only at u hu ⊢
    let v : dualObj U ⟶ S.X₃ := dualMap u ≫ (bidualIso S.X₃).inv
    have hnv : ¬ IsSplitEpi v := fun ⟨⟨s, hs⟩⟩ => hu <| by
      refine ⟨⟨(bidualIso U).hom ≫ dualMap s, ?_⟩⟩
      have hs' : s ≫ dualMap u = (bidualIso S.X₃).hom := by
        simpa [v] using congr_arg (· ≫ (bidualIso S.X₃).hom) hs
      rw [← Category.assoc, ← bidual_natural u, Category.assoc, ← dualMap_comp, hs',
        dualMap_bidual_hom, Iso.hom_inv_id]
    obtain ⟨v', hv'⟩ := hras (dualObj U) v hnv
    refine ⟨dualMap v' ≫ (bidualIso U).inv, ?_⟩
    rw [← Category.assoc, ← dualMap_comp, hv', dualMap_comp, dualMap_bidual_inv,
      Category.assoc, ← Category.assoc (bidualIso (dualObj S.X₃)).hom, bidual_natural u,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · dsimp only at v hv ⊢
    let u : S.X₁ ⟶ dualObj V := (bidualIso S.X₁).hom ≫ dualMap v
    have hnu : ¬ IsSplitMono u := fun ⟨⟨r, hr⟩⟩ => hv <| by
      refine ⟨⟨dualMap r ≫ (bidualIso V).inv, ?_⟩⟩
      have hr' : dualMap v ≫ r = (bidualIso S.X₁).inv := by
        simpa [u] using congr_arg ((bidualIso S.X₁).inv ≫ ·) hr
      have hnat : (bidualIso V).inv ≫ v =
          dualMap (dualMap v) ≫ (bidualIso (dualObj S.X₁)).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, bidual_natural v, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      rw [Category.assoc, hnat, ← Category.assoc, ← dualMap_comp, hr',
        dualMap_bidual_inv, Iso.hom_inv_id]
    obtain ⟨u', hu'⟩ := hlas (dualObj V) u hnu
    refine ⟨(bidualIso V).hom ≫ dualMap u', ?_⟩
    rw [Category.assoc, ← dualMap_comp, hu', dualMap_comp, ← Category.assoc,
      bidual_natural v, Category.assoc, dualMap_bidual_hom, Iso.hom_inv_id, Category.comp_id]

private lemma dual_indecomposable {M : FGModuleCat.{0} QAlg} (hM : IsIndecomposableObj M) :
    IsIndecomposableObj (dualObj M) := by
  rw [isIndecomposable_iff_idempotent] at hM ⊢
  rcases hM with ⟨hnz, hidem⟩
  refine ⟨fun hz => hnz <| (isZero_iff_dimVec M).mpr <| by
    have := (isZero_iff_dimVec (dualObj M)).mp hz; rw [dimVec_dual] at this
    exact Prod.ext (congr_arg (fun z => z.2.2) this)
      (Prod.ext (congr_arg (fun z => z.2.1) this) (congr_arg Prod.fst this)),
    fun e he => ?_⟩
  let e' : M ⟶ M := (bidualIso M).hom ≫ dualMap e ≫ (bidualIso M).inv
  have he' : e' ≫ e' = e' := by
    simp only [e', Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (dualMap e), ← dualMap_comp, he]
  have hrec : e = dualMap e' := by
    simp only [e', dualMap_comp, dualMap_bidual_hom, dualMap_bidual_inv]
    rw [bidual_natural e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rcases hidem e' he' with h0 | h1
  · left; rw [hrec, h0, dualMap_zero]
  · right; rw [hrec, h1, dualMap_id]

private lemma dual_projective_of_injective {I : FGModuleCat.{0} QAlg} (hI : Injective I) :
    Projective (dualObj I) :=
  ⟨fun {E X} f e he => by
    have hmono : Mono (dualMap e) := by
      have : Function.Injective (dualMap e).hom.hom :=
        fun (_ : dualCarrier X) (_ : dualCarrier X) h => LinearMap.ext fun x => by
          obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective e.hom).mp
            ((forget₂ (FGModuleCat.{0} QAlg) (ModuleCat QAlg)).map_epi e) x
          exact congr_arg (fun θ : dualCarrier E => θ y) h
      exact (forget₂ (FGModuleCat.{0} QAlg) (ModuleCat QAlg)).mono_of_mono_map
        ((ModuleCat.mono_iff_injective _).mpr this)
    obtain ⟨h, hh⟩ := @Injective.factors _ _ I hI _ _
      (dualMap f ≫ (bidualIso I).inv) (dualMap e) hmono
    refine ⟨dualMap h ≫ (bidualIso E).inv, ?_⟩
    have hnat : (bidualIso E).inv ≫ e = dualMap (dualMap e) ≫ (bidualIso X).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, bidual_natural e, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, hnat, ← Category.assoc, ← dualMap_comp, hh, dualMap_comp,
      dualMap_bidual_inv, Category.assoc, ← Category.assoc (bidualIso (dualObj I)).hom, bidual_natural f, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩

/-- Auslander–Reiten translation `τ M = ker(ν(f) : ν K₁(M) → ν K₀(M))` and functorial AR formula
`(N ⟶ τ M) ≃ₗ[ℂ] Dual ℂ (Ext¹(M, N))`. -/
private def coxPhi (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (3 * v.1 + 6 * v.2.1 - 4 * v.2.2, 2 * v.1 + 3 * v.2.1 - 2 * v.2.2, 2 * v.2.1 - v.2.2)

private def coxPhiInv (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-v.1 + 2 * v.2.1, -2 * v.1 + 3 * v.2.1 + 2 * v.2.2, -4 * v.1 + 6 * v.2.1 + 3 * v.2.2)

private lemma coxPhi_left_inv (v : ℤ × ℤ × ℤ) : coxPhiInv (coxPhi v) = v := by
  rcases v with ⟨a, b, c⟩; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [coxPhi, coxPhiInv] <;> ring

private lemma coxPhi_right_inv (v : ℤ × ℤ × ℤ) : coxPhi (coxPhiInv v) = v := by
  rcases v with ⟨a, b, c⟩; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [coxPhi, coxPhiInv] <;> ring

private lemma coxPhi_swap (v : ℤ × ℤ × ℤ) : swapVec (coxPhi (swapVec v)) = coxPhiInv v := by
  rcases v with ⟨a, b, c⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [swapVec, coxPhi, coxPhiInv] <;> ring

private lemma dimVec_fgI :
    dimVec (fgI 0) = (1, 0, 0) ∧ dimVec (fgI 1) = (2, 1, 0) ∧ dimVec (fgI 2) = (4, 2, 1) := by
  have hval : ∀ i j : Fin 3,
      (letI := fgCMod (fgI i); Module.finrank ℂ (idemComp j (fgI i).obj)) =
      (letI := fgCMod (fgP j); Module.finrank ℂ (idemComp i (fgP j).obj)) := by
    intro i j
    let _ := fgCMod (fgI i); let _ := fgCMod (fgP j)
    have := fgFinDim (fgP j)
    rw [← LinearEquiv.finrank_eq (homFromP j (fgI i)),
      LinearEquiv.finrank_eq (homToI i (fgP j)), Subspace.dual_finrank_eq]
  obtain ⟨h0, h1, h2⟩ := dimVec_fgP
  have p : ∀ j i : Fin 3,
      ((letI := fgCMod (fgP j); Module.finrank ℂ (idemComp i (fgP j).obj)) : ℤ) =
        match j, i with
        | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 4
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
    intro j i
    fin_cases j <;> fin_cases i
    exacts [congr_arg Prod.fst h0, congr_arg (fun z => z.2.1) h0, congr_arg (fun z => z.2.2) h0,
      congr_arg Prod.fst h1, congr_arg (fun z => z.2.1) h1, congr_arg (fun z => z.2.2) h1,
      congr_arg Prod.fst h2, congr_arg (fun z => z.2.1) h2, congr_arg (fun z => z.2.2) h2]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [dimVec, hval, p 0 0, p 0 1, p 0 2, p 1 0, p 1 1, p 1 2, p 2 0, p 2 1, p 2 2]

private noncomputable def biproductSuccIso {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] (X : C) (n : ℕ) :
    (⨁ fun _ : Fin (n + 1) => X) ≅ X ⊞ (⨁ fun _ : Fin n => X) :=
  let fn : Fin n → C := fun _ => X
  let fn1 : Fin (n + 1) → C := fun _ => X
  { hom := biprod.lift (biproduct.π fn1 0) (biproduct.lift fun j => biproduct.π fn1 j.succ)
    inv := biprod.desc (biproduct.ι fn1 0) (biproduct.desc fun j => biproduct.ι fn1 j.succ)
    hom_inv_id := by
      apply biproduct.hom_ext'; intro k; apply biproduct.hom_ext; intro j
      have hid : (biproduct.ι fn1 k ≫ 𝟙 (⨁ fn1)) ≫ biproduct.π fn1 j =
          biproduct.ι fn1 k ≫ biproduct.π fn1 j := by rw [Category.comp_id]
      refine Eq.trans ?_ hid.symm
      change (biproduct.ι fn1 k ≫
          (biprod.lift (biproduct.π fn1 0) (biproduct.lift fun i : Fin n => biproduct.π fn1 i.succ) ≫
            biprod.desc (biproduct.ι fn1 0) (biproduct.desc fun i : Fin n => biproduct.ι fn1 i.succ))) ≫
          biproduct.π fn1 j = biproduct.ι fn1 k ≫ biproduct.π fn1 j
      have hld : biprod.lift (biproduct.π fn1 0) (biproduct.lift fun i : Fin n => biproduct.π fn1 i.succ) ≫
          biprod.desc (biproduct.ι fn1 0) (biproduct.desc fun i : Fin n => biproduct.ι fn1 i.succ) =
          biproduct.π fn1 0 ≫ biproduct.ι fn1 0 +
            ∑ i : Fin n, biproduct.π fn1 i.succ ≫ biproduct.ι fn1 i.succ := by
        exact biprod.lift_desc.trans (congr_arg _ biproduct.lift_desc)
      rw [hld]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
        Preadditive.comp_sum]
      have hassoc : ∀ (a : Fin (n + 1)),
          (biproduct.ι fn1 k ≫ biproduct.π fn1 a ≫ biproduct.ι fn1 a) ≫ biproduct.π fn1 j =
            (biproduct.ι fn1 k ≫ biproduct.π fn1 a) ≫ (biproduct.ι fn1 a ≫ biproduct.π fn1 j) :=
        fun _ => by simp only [Category.assoc]
      simp only [hassoc]
      have hterm : ∀ a : Fin (n + 1),
          (biproduct.ι fn1 k ≫ biproduct.π fn1 a) ≫ (biproduct.ι fn1 a ≫ biproduct.π fn1 j) =
            if k = a then biproduct.ι fn1 k ≫ biproduct.π fn1 j else 0 := fun a => by
        by_cases h : k = a
        · subst h; rw [if_pos rfl, biproduct.ι_π_self, Category.id_comp]
        · rw [if_neg h, biproduct.ι_π_ne fn1 h, zero_comp]
      simp only [hterm]
      refine Fin.cases ?_ (fun k' => ?_) k
      · rw [if_pos rfl]
        have hz : (∑ x : Fin n, if (0 : Fin (n + 1)) = x.succ then
            biproduct.ι fn1 0 ≫ biproduct.π fn1 j else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _; exact if_neg (Fin.succ_ne_zero i).symm
        rw [hz, add_zero]
      · rw [if_neg (Fin.succ_ne_zero k')]
        have hs : (∑ x : Fin n, if k'.succ = x.succ then
            biproduct.ι fn1 k'.succ ≫ biproduct.π fn1 j else 0) =
            biproduct.ι fn1 k'.succ ≫ biproduct.π fn1 j := by
          rw [Finset.sum_eq_single k' (fun i _ hi => if_neg (fun e => hi (Fin.succ_inj.mp e).symm))
            (fun h => absurd (Finset.mem_univ _) h)]
          exact if_pos rfl
        rw [hs, zero_add]
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext
      · simp [fn1]
      · apply biproduct.hom_ext; intro j
        simp [fn1, biproduct.ι_π_ne _ (Fin.succ_ne_zero j).symm]
      · apply biproduct.hom_ext'; intro j
        simp [fn1, biproduct.ι_π_ne _ (Fin.succ_ne_zero j)]
      · apply biproduct.hom_ext'; intro k'; apply biproduct.hom_ext; intro j'
        have hrhs : biproduct.ι fn k' ≫ biprod.inr ≫ 𝟙 (X ⊞ ⨁ fn) ≫ biprod.snd ≫
            biproduct.π fn j' = biproduct.ι fn k' ≫ biproduct.π fn j' := by simp
        simp only [Category.assoc, biprod.inr_desc_assoc, biproduct.ι_desc_assoc,
          biprod.lift_snd, biproduct.lift_π]
        rw [hrhs]
        by_cases h : k' = j'
        · subst h; rw [biproduct.ι_π_self, biproduct.ι_π_self]
        · rw [biproduct.ι_π_ne fn1 (fun hs => h (Fin.succ_inj.mp hs)), biproduct.ι_π_ne fn h] }

private lemma nakayama_pair_fs (ι : Type) [Fintype ι] [DecidableEq ι] (i : Fin 3)
    [Module.Finite QAlg (ι →₀ projSubmod i)] :
    ∃ (J : FGModuleCat.{0} QAlg),
      dimVec J = ((Fintype.card ι : ℤ) * (dimVec (fgI i)).1,
                  (Fintype.card ι : ℤ) * (dimVec (fgI i)).2.1,
                  (Fintype.card ι : ℤ) * (dimVec (fgI i)).2.2) ∧
      ∃ (η : ∀ N : FGModuleCat.{0} QAlg,
          (N ⟶ J) ≃ₗ[ℂ] Module.Dual ℂ (FGModuleCat.of QAlg (ι →₀ projSubmod i) ⟶ N)),
        ∀ {N N' : FGModuleCat.{0} QAlg} (α : N ⟶ N') (ψ : N' ⟶ J)
          (u : FGModuleCat.of QAlg (ι →₀ projSubmod i) ⟶ N),
          η N (α ≫ ψ) u = η N' ψ (u ≫ α) := by
  let P : FGModuleCat.{0} QAlg := FGModuleCat.of QAlg (ι →₀ projSubmod i)
  let η0 : ∀ N : FGModuleCat.{0} QAlg, (N ⟶ fgI i) ≃ₗ[ℂ] Module.Dual ℂ (fgP i ⟶ N) :=
    fun N => (homToI i N).trans (homFromP i N).dualMap
  have hnat0 : ∀ {N N' : FGModuleCat.{0} QAlg} (α : N ⟶ N') (ψ : N' ⟶ fgI i) (u : fgP i ⟶ N),
      η0 N (α ≫ ψ) u = η0 N' ψ (u ≫ α) := fun _ _ _ => by dsimp [η0, homToI, homFromP]; rfl
  let fA : ι → FGModuleCat.{0} QAlg := fun _ => fgI i
  let fB : Fin (Fintype.card ι) → FGModuleCat.{0} QAlg := fun _ => fgI i
  let J : FGModuleCat.{0} QAlg := ⨁ fA
  have hdimJ : dimVec J = ((Fintype.card ι : ℤ) * (dimVec (fgI i)).1,
      (Fintype.card ι : ℤ) * (dimVec (fgI i)).2.1,
      (Fintype.card ι : ℤ) * (dimVec (fgI i)).2.2) := by
    have hgen : ∀ (n : ℕ),
        dimVec (⨁ fun _ : Fin n => fgI i) =
          ((n : ℤ) * (dimVec (fgI i)).1, (n : ℤ) * (dimVec (fgI i)).2.1,
           (n : ℤ) * (dimVec (fgI i)).2.2) := by
      intro n; induction n with
      | zero =>
          rw [(isZero_iff_dimVec _).mp ((Limits.IsZero.iff_id_eq_zero _).mpr
            (by apply biproduct.hom_ext; intro j; exact Fin.elim0 j))]
          simp
      | succ n ih =>
          rw [dimVec_of_iso (biproductSuccIso (fgI i) n), dimVec_biprod, ih]
          push_cast; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
    let eι := Fintype.equivFin ι
    let iso : (⨁ fA) ≅ (⨁ fB) :=
      { hom := biproduct.lift fun k => biproduct.π fA (eι.symm k)
        inv := biproduct.lift fun a => biproduct.π fB (eι a)
        hom_inv_id := by
          apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext; intro b
          simp only [Category.assoc, biproduct.lift_π, Category.id_comp]
          rw [eι.symm_apply_apply]
        inv_hom_id := by
          apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext; intro b
          simp only [Category.assoc, biproduct.lift_π, Category.id_comp]
          rw [eι.apply_symm_apply] }
    exact (dimVec_of_iso iso).trans (hgen (Fintype.card ι))
  let inIdx : ι → (fgP i ⟶ P) := fun idx =>
    InducedCategory.homMk (ModuleCat.ofHom (Finsupp.lsingle idx))
  let projHom : ∀ {N : FGModuleCat.{0} QAlg} (idx : ι) (w : fgP i ⟶ N), P ⟶ N := fun idx w =>
    InducedCategory.homMk <| ModuleCat.ofHom
      { toFun := fun z : ι →₀ projSubmod i => w.hom.hom (z idx)
        map_add' := fun z1 z2 => map_add w.hom.hom (z1 idx) (z2 idx)
        map_smul' := fun a z => map_smul w.hom.hom a (z idx) }
  have hsum_hom : ∀ {N : FGModuleCat.{0} QAlg} (u : P ⟶ N),
      (∑ idx : ι, projHom idx (inIdx idx ≫ u)) = u := by
    intro N u
    have hpt : ∀ (s : Finset ι) (g : ι → (P ⟶ N)) (z : P.obj),
        (∑ idx ∈ s, g idx).hom.hom z = ∑ idx ∈ s, (g idx).hom.hom z := by
      intro s g z; induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congr_arg (_ + ·) ih
    apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    rw [hpt]
    have hval : (∑ idx : ι, (projHom idx (inIdx idx ≫ u)).hom.hom z) =
        ∑ idx : ι, u.hom.hom (Finsupp.single idx ((show ι →₀ projSubmod i from z) idx)) := rfl
    rw [hval, ← _root_.map_sum u.hom.hom]; congr 1
    exact Finsupp.ext fun b => by
      change (∑ x : ι, Finsupp.single x ((show ι →₀ projSubmod i from z) x)) b = _
      simp
  refine ⟨J, hdimJ, fun N =>
    { toFun := fun ψ =>
        { toFun := fun u => ∑ idx : ι, η0 N (ψ ≫ biproduct.π fA idx) (inIdx idx ≫ u)
          map_add' := fun _ _ => by simp [Preadditive.comp_add, map_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ => by simp [Linear.comp_smul, map_smul, Finset.mul_sum] }
      invFun := fun L => biproduct.lift fun idx => (η0 N).symm
        { toFun := fun w => L (projHom idx w)
          map_add' := fun _ _ => by rw [← L.map_add]; congr 1
          map_smul' := fun _ _ => by rw [← L.map_smul]; congr 1 }
      left_inv := fun ψ => by
        apply biproduct.hom_ext; intro idx; simp only [biproduct.lift_π]
        apply (η0 N).injective; rw [(η0 N).apply_symm_apply]
        apply LinearMap.ext; intro w; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single idx (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)]
        · congr 1; apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
          intro r; exact congr_arg w.hom.hom (@Finsupp.single_eq_same ι (projSubmod i) _ idx r)
        · have hz : inIdx b ≫ projHom idx w = 0 := by
            apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
            intro r; change w.hom.hom (Finsupp.single b (show projSubmod i from r) idx) = 0
            rw [Finsupp.single_eq_of_ne (Ne.symm hb)]; exact map_zero w.hom.hom
          rw [hz, map_zero]
      right_inv := fun L => LinearMap.ext fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, biproduct.lift_π, (η0 N).apply_symm_apply]
        rw [← map_sum, hsum_hom]
      map_add' := fun _ _ => LinearMap.ext fun _ => by
        simp [Preadditive.add_comp, map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by
        simp [Linear.smul_comp, map_smul, Finset.mul_sum] },
    fun α ψ u => by
      simp
      exact Finset.sum_congr rfl fun idx _ => hnat0 α (ψ ≫ biproduct.π fA idx) (inIdx idx ≫ u)⟩

private noncomputable def fgProdIso (A B : Type)
    [AddCommGroup A] [Module QAlg A] [Module.Finite QAlg A]
    [AddCommGroup B] [Module QAlg B] [Module.Finite QAlg B] :
    FGModuleCat.of QAlg A ⊞ FGModuleCat.of QAlg B ≅ FGModuleCat.of QAlg (A × B) where
  hom := biprod.desc (InducedCategory.homMk (ModuleCat.ofHom (LinearMap.inl QAlg A B)))
    (InducedCategory.homMk (ModuleCat.ofHom (LinearMap.inr QAlg A B)))
  inv := biprod.lift (InducedCategory.homMk (ModuleCat.ofHom (LinearMap.fst QAlg A B)))
    (InducedCategory.homMk (ModuleCat.ofHom (LinearMap.snd QAlg A B)))
  hom_inv_id := by
    have h1 : (biprod.inl ≫ 𝟙 (FGModuleCat.of QAlg A ⊞ FGModuleCat.of QAlg B)) ≫ biprod.fst = 𝟙 _ := by simp
    have h2 : (biprod.inl ≫ 𝟙 (FGModuleCat.of QAlg A ⊞ FGModuleCat.of QAlg B)) ≫ biprod.snd = 0 := by simp
    have h3 : (biprod.inr ≫ 𝟙 (FGModuleCat.of QAlg A ⊞ FGModuleCat.of QAlg B)) ≫ biprod.fst = 0 := by simp
    have h4 : (biprod.inr ≫ 𝟙 (FGModuleCat.of QAlg A ⊞ FGModuleCat.of QAlg B)) ≫ biprod.snd = 𝟙 _ := by simp
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · rw [← Category.assoc, h1]; simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst]
      exact InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    · rw [← Category.assoc, h2]; simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd]
      exact InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    · rw [← Category.assoc, h3]; simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst]
      exact InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    · rw [← Category.assoc, h4]; simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd]
      exact InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  inv_hom_id := by
    rw [biprod.lift_desc]
    apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    rintro ⟨a, b⟩; exact Prod.ext (add_zero a) (zero_add b)

private noncomputable def homBiprodEquiv (N JA JB : FGModuleCat.{0} QAlg) :
    (N ⟶ JA ⊞ JB) ≃ₗ[ℂ] (N ⟶ JA) × (N ⟶ JB) where
  toFun ψ := (ψ ≫ biprod.fst, ψ ≫ biprod.snd)
  invFun p := biprod.lift p.1 p.2
  left_inv ψ := by apply biprod.hom_ext <;> simp
  right_inv p := Prod.ext (biprod.lift_fst ..) (biprod.lift_snd ..)
  map_add' _ _ := Prod.ext (Preadditive.add_comp ..) (Preadditive.add_comp ..)
  map_smul' _ _ := Prod.ext (Linear.smul_comp ..) (Linear.smul_comp ..)

private noncomputable def dualBiprodTo {PA PB PAB : FGModuleCat.{0} QAlg}
    (eP : PA ⊞ PB ≅ PAB) (N : FGModuleCat.{0} QAlg)
    (p : Module.Dual ℂ (PA ⟶ N) × Module.Dual ℂ (PB ⟶ N)) : Module.Dual ℂ (PAB ⟶ N) where
  toFun u := p.1 (biprod.inl ≫ eP.hom ≫ u) + p.2 (biprod.inr ≫ eP.hom ≫ u)
  map_add' _ _ := by simp only [Preadditive.comp_add, map_add]; abel
  map_smul' _ _ := by simp only [Linear.comp_smul, map_smul, RingHom.id_apply, smul_eq_mul, mul_add]

private noncomputable def dualBiprodInv {PA PB PAB : FGModuleCat.{0} QAlg}
    (eP : PA ⊞ PB ≅ PAB) (N : FGModuleCat.{0} QAlg)
    (L : Module.Dual ℂ (PAB ⟶ N)) : Module.Dual ℂ (PA ⟶ N) × Module.Dual ℂ (PB ⟶ N) :=
  ({ toFun := fun uA => L (eP.inv ≫ biprod.fst ≫ uA)
     map_add' := fun _ _ => by simp only [Preadditive.comp_add, map_add]
     map_smul' := fun _ _ => by simp only [Linear.comp_smul, map_smul, RingHom.id_apply] },
   { toFun := fun uB => L (eP.inv ≫ biprod.snd ≫ uB)
     map_add' := fun _ _ => by simp only [Preadditive.comp_add, map_add]
     map_smul' := fun _ _ => by simp only [Linear.comp_smul, map_smul, RingHom.id_apply] })

private noncomputable def dualBiprodDomEquiv {PA PB PAB : FGModuleCat.{0} QAlg}
    (eP : PA ⊞ PB ≅ PAB) (N : FGModuleCat.{0} QAlg) :
    (Module.Dual ℂ (PA ⟶ N) × Module.Dual ℂ (PB ⟶ N)) ≃ₗ[ℂ] Module.Dual ℂ (PAB ⟶ N) where
  toFun := dualBiprodTo eP N
  invFun := dualBiprodInv eP N
  left_inv p := Prod.ext
    (LinearMap.ext fun uA => by
      change p.1 (biprod.inl ≫ eP.hom ≫ eP.inv ≫ biprod.fst ≫ uA) +
        p.2 (biprod.inr ≫ eP.hom ≫ eP.inv ≫ biprod.fst ≫ uA) = p.1 uA
      rw [eP.hom_inv_id_assoc, biprod.inl_fst_assoc,
        biprod.inr_fst_assoc, zero_comp, map_zero, add_zero])
    (LinearMap.ext fun uB => by
      change p.1 (biprod.inl ≫ eP.hom ≫ eP.inv ≫ biprod.snd ≫ uB) +
        p.2 (biprod.inr ≫ eP.hom ≫ eP.inv ≫ biprod.snd ≫ uB) = p.2 uB
      rw [eP.hom_inv_id_assoc, biprod.inl_snd_assoc,
        biprod.inr_snd_assoc, zero_comp, map_zero, zero_add])
  right_inv L := LinearMap.ext fun u => by
    change L (eP.inv ≫ biprod.fst ≫ biprod.inl ≫ eP.hom ≫ u) +
      L (eP.inv ≫ biprod.snd ≫ biprod.inr ≫ eP.hom ≫ u) = L u
    rw [← map_add, ← Preadditive.comp_add, ← Category.assoc biprod.fst,
      ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total,
      Category.id_comp, eP.inv_hom_id_assoc]
  map_add' _ _ := LinearMap.ext fun _ => by
    simp only [dualBiprodTo, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
      LinearMap.add_apply]; abel
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [dualBiprodTo, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
      LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add]

private lemma nakayama_pair_prod {PA PB PAB : FGModuleCat.{0} QAlg}
    (eP : PA ⊞ PB ≅ PAB) (JA JB : FGModuleCat.{0} QAlg)
    (ηA : ∀ N, (N ⟶ JA) ≃ₗ[ℂ] Module.Dual ℂ (PA ⟶ N))
    (ηB : ∀ N, (N ⟶ JB) ≃ₗ[ℂ] Module.Dual ℂ (PB ⟶ N))
    (hnA : ∀ {N N'} (α : N ⟶ N') (ψ : N' ⟶ JA) u, ηA N (α ≫ ψ) u = ηA N' ψ (u ≫ α))
    (hnB : ∀ {N N'} (α : N ⟶ N') (ψ : N' ⟶ JB) u, ηB N (α ≫ ψ) u = ηB N' ψ (u ≫ α)) :
    ∃ (η : ∀ N, (N ⟶ JA ⊞ JB) ≃ₗ[ℂ] Module.Dual ℂ (PAB ⟶ N)),
      ∀ {N N'} (α : N ⟶ N') (ψ : N' ⟶ JA ⊞ JB) u, η N (α ≫ ψ) u = η N' ψ (u ≫ α) :=
  ⟨fun N => ((homBiprodEquiv N JA JB).trans ((ηA N).prodCongr (ηB N))).trans
     (dualBiprodDomEquiv eP N),
   fun α ψ u => by
     dsimp only [LinearEquiv.trans_apply, homBiprodEquiv, LinearEquiv.prodCongr_apply,
       dualBiprodDomEquiv, dualBiprodTo, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.map_apply]
     rw [Category.assoc α ψ, Category.assoc α ψ, hnA, hnB,
       Category.assoc, Category.assoc, Category.assoc, Category.assoc]⟩

private lemma nakayama_dim_eq (S : ShortComplex (FGModuleCat.{0} QAlg))
    (hSE : S.ShortExact) (d0 d1 d2 : ℕ)
    (hdim : dimVec S.X₃ = ((d0 : ℤ), (d1 : ℤ), (d2 : ℤ)))
    (J1 J0 : FGModuleCat.{0} QAlg)
    (η1 : ∀ N, (N ⟶ J1) ≃ₗ[ℂ] Module.Dual ℂ (S.X₁ ⟶ N))
    (η0 : ∀ N, (N ⟶ J0) ≃ₗ[ℂ] Module.Dual ℂ (S.X₂ ⟶ N))
    (νf : J1 ⟶ J0)
    (hνf : ∀ (N : FGModuleCat.{0} QAlg) (ψ : N ⟶ J1) (u : S.X₂ ⟶ N),
      η0 N (ψ ≫ νf) u = η1 N ψ (S.f ≫ u))
    (hJ1 : dimVec J1 = (4 * (d0 : ℤ) + 8 * d1, 2 * (d0 : ℤ) + 4 * d1, 2 * (d1 : ℤ)))
    (hJ0 : dimVec J0 = ((d0 : ℤ) + 2 * d1 + 4 * d2, (d1 : ℤ) + 2 * d2, (d2 : ℤ)))
    (hnoProj : ∀ φ : S.X₃ ⟶ FGModuleCat.of QAlg QAlg, φ = 0) :
    dimVec (kernel νf) = coxPhi (dimVec S.X₃) := by
  let ι : kernel νf ⟶ J1 := kernel.ι νf
  let R : FGModuleCat.{0} QAlg := FGModuleCat.of QAlg QAlg
  have hepi : Epi νf := by
    have hsurj : Function.Surjective νf.hom.hom := by
      have hcomp_surj : Function.Surjective (fun ψ : R ⟶ J1 => ψ ≫ νf) := by
        have := finDim_hom_fg S.X₂ R
        have := finDim_hom_fg S.X₁ R
        let fR : (S.X₂ ⟶ R) →ₗ[ℂ] (S.X₁ ⟶ R) :=
          { toFun := (S.f ≫ ·)
            map_add' := fun _ _ => Preadditive.comp_add ..
            map_smul' := fun _ _ => Linear.comp_smul .. }
        have hfR_inj : Function.Injective fR := by
          rw [injective_iff_map_eq_zero]
          intro u hu
          have := hSE.epi_g
          have hu' : u = S.g ≫ hSE.exact.desc u hu := (hSE.exact.g_desc u hu).symm
          rw [hu', hnoProj (hSE.exact.desc u hu), comp_zero]
        obtain ⟨ret, hret⟩ := fR.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hfR_inj)
        intro χ
        refine ⟨(η1 R).symm ((η0 R χ).comp ret), (η0 R).injective <| LinearMap.ext fun u => ?_⟩
        rw [hνf, (η1 R).apply_symm_apply, LinearMap.comp_apply]
        exact congr_arg (η0 R χ) (LinearMap.congr_fun hret u)
      intro y
      let χ : R ⟶ J0 := InducedCategory.homMk <| ModuleCat.ofHom
        { toFun := fun a => a • y
          map_add' := fun a b => add_smul a b y
          map_smul' := fun a b => mul_smul a b y }
      obtain ⟨ψ, hψ⟩ := hcomp_surj χ
      exact ⟨ψ.hom.hom 1, by simpa [χ] using ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hψ) (1 : QAlg)⟩
    exact (forget₂ (FGModuleCat.{0} QAlg) (ModuleCat QAlg)).epi_of_epi_map
      ((ModuleCat.epi_iff_surjective _).mpr hsurj)
  have hSEν : (ShortComplex.mk ι νf (kernel.condition νf)).ShortExact :=
    { mono_f := inferInstance
      epi_g := hepi
      exact := ShortComplex.exact_kernel νf }
  obtain ⟨ha1, ha2, ha3⟩ := dimVec_add_of_shortExact hSEν
  rw [hJ1] at ha1 ha2 ha3
  rw [hJ0] at ha1 ha2 ha3
  rw [hdim, coxPhi]
  refine Prod.ext (by dsimp at ha1 ⊢; omega)
    (Prod.ext (by dsimp at ha2 ⊢; omega) (by dsimp at ha3 ⊢; omega))

private lemma ext_delta_surj (S : ShortComplex (FGModuleCat.{0} QAlg))
    (hSE : S.ShortExact) (hP2 : Projective S.X₂) (N : FGModuleCat.{0} QAlg) :
    letI := hasExt_FG
    ∀ α : Ext S.X₃ N 1, ∃ φ : S.X₁ ⟶ N, hSE.extClass.comp (Ext.mk₀ φ) (add_zero 1) = α := by
  let := hasExt_FG
  intro α
  have h0 : (Ext.mk₀ S.g).comp α (zero_add 1) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hSE N α h0 (add_zero 1)
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
  exact ⟨φ, hβ⟩

private lemma ext_delta_ker (S : ShortComplex (FGModuleCat.{0} QAlg))
    (hSE : S.ShortExact) (N : FGModuleCat.{0} QAlg) (φ : S.X₁ ⟶ N) :
    letI := hasExt_FG
    hSE.extClass.comp (Ext.mk₀ φ) (add_zero 1) = 0 ↔ ∃ u : S.X₂ ⟶ N, S.f ≫ u = φ := by
  let := hasExt_FG
  constructor
  · intro hφ
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ hSE N (Ext.mk₀ φ) (add_zero 1) hφ
    obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
    exact ⟨u, (Ext.mk₀_bijective (X := _) (Y := _)).1 (by rw [← Ext.mk₀_comp_mk₀]; exact hβ)⟩
  · rintro ⟨u, rfl⟩
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hSE.extClass_comp, Ext.zero_comp]

private lemma ext_delta_eq_zero_of_sub {S : ShortComplex (FGModuleCat.{0} QAlg)}
    (hSE : S.ShortExact) {J1 J0 N : FGModuleCat.{0} QAlg}
    (η1 : (N ⟶ J1) ≃ₗ[ℂ] Module.Dual ℂ (S.X₁ ⟶ N))
    (η0 : (N ⟶ J0) ≃ₗ[ℂ] Module.Dual ℂ (S.X₂ ⟶ N))
    (νf : J1 ⟶ J0)
    (hνf : ∀ (ψ : N ⟶ J1) (u : S.X₂ ⟶ N), η0 (ψ ≫ νf) u = η1 ψ (S.f ≫ u))
    (ψ : N ⟶ kernel νf) {φ1 φ2 : S.X₁ ⟶ N}
    (h : letI := hasExt_FG
      hSE.extClass.comp (Ext.mk₀ φ1) (add_zero 1) =
        hSE.extClass.comp (Ext.mk₀ φ2) (add_zero 1)) :
    η1 (ψ ≫ kernel.ι νf) φ1 = η1 (ψ ≫ kernel.ι νf) φ2 := by
  let := hasExt_FG
  have hdiff : hSE.extClass.comp (Ext.mk₀ (φ1 - φ2)) (add_zero 1) = 0 := by
    rw [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg,
      ← sub_eq_add_neg, h, sub_self]
  obtain ⟨u, hu⟩ := (ext_delta_ker S hSE N (φ1 - φ2)).mp hdiff
  have h0 : η1 (ψ ≫ kernel.ι νf) (φ1 - φ2) = 0 := by
    rw [← hu, ← hνf, Category.assoc, kernel.condition, comp_zero, map_zero]; rfl
  exact sub_eq_zero.mp (by rwa [map_sub] at h0)

private noncomputable def nakayamaThetaTo (S : ShortComplex (FGModuleCat.{0} QAlg))
    (hSE : S.ShortExact) (hP2 : Projective S.X₂) {J1 J0 : FGModuleCat.{0} QAlg}
    (N : FGModuleCat.{0} QAlg)
    (η1 : (N ⟶ J1) ≃ₗ[ℂ] Module.Dual ℂ (S.X₁ ⟶ N))
    (η0 : (N ⟶ J0) ≃ₗ[ℂ] Module.Dual ℂ (S.X₂ ⟶ N))
    (νf : J1 ⟶ J0)
    (hνf : ∀ (ψ : N ⟶ J1) (u : S.X₂ ⟶ N), η0 (ψ ≫ νf) u = η1 ψ (S.f ≫ u))
    (ψ : N ⟶ kernel νf) :
    letI := hasExt_FG
    Module.Dual ℂ (Ext S.X₃ N 1) :=
  letI := hasExt_FG
  { toFun := fun α => η1 (ψ ≫ kernel.ι νf) (Classical.choose (ext_delta_surj S hSE hP2 N α))
    map_add' := fun α1 α2 => by
      rw [← map_add]
      refine ext_delta_eq_zero_of_sub hSE η1 η0 νf hνf ψ ?_
      rw [Ext.mk₀_add, Ext.comp_add,
        Classical.choose_spec (ext_delta_surj S hSE hP2 N (α1 + α2)),
        Classical.choose_spec (ext_delta_surj S hSE hP2 N α1),
        Classical.choose_spec (ext_delta_surj S hSE hP2 N α2)]
    map_smul' := fun c α => by
      change _ = c • _
      rw [← map_smul]
      refine ext_delta_eq_zero_of_sub hSE η1 η0 νf hνf ψ ?_
      rw [Ext.mk₀_smul, Ext.comp_smul,
        Classical.choose_spec (ext_delta_surj S hSE hP2 N (c • α)),
        Classical.choose_spec (ext_delta_surj S hSE hP2 N α)] }

private noncomputable def nakayamaThetaInv (S : ShortComplex (FGModuleCat.{0} QAlg))
    (hSE : S.ShortExact) {J1 J0 : FGModuleCat.{0} QAlg}
    (N : FGModuleCat.{0} QAlg)
    (η1 : (N ⟶ J1) ≃ₗ[ℂ] Module.Dual ℂ (S.X₁ ⟶ N))
    (η0 : (N ⟶ J0) ≃ₗ[ℂ] Module.Dual ℂ (S.X₂ ⟶ N))
    (νf : J1 ⟶ J0)
    (hνf : ∀ (ψ : N ⟶ J1) (u : S.X₂ ⟶ N), η0 (ψ ≫ νf) u = η1 ψ (S.f ≫ u)) :
    letI := hasExt_FG
    Module.Dual ℂ (Ext S.X₃ N 1) → (N ⟶ kernel νf) :=
  letI := hasExt_FG
  fun L =>
    let ψ1 : N ⟶ J1 := η1.symm
      { toFun := fun φ => L (hSE.extClass.comp (Ext.mk₀ φ) (add_zero 1))
        map_add' := fun _ _ => by rw [Ext.mk₀_add, Ext.comp_add, map_add]
        map_smul' := fun _ _ => by rw [Ext.mk₀_smul, Ext.comp_smul, map_smul]; rfl }
    kernel.lift νf ψ1 <| η0.injective <| by
      rw [map_zero]; refine LinearMap.ext fun u => ?_
      rw [hνf, η1.apply_symm_apply]
      change L (hSE.extClass.comp (Ext.mk₀ (S.f ≫ u)) (add_zero 1)) = 0
      rw [(ext_delta_ker S hSE N _).mpr ⟨u, rfl⟩, map_zero]

private noncomputable def nakayamaTheta (S : ShortComplex (FGModuleCat.{0} QAlg))
    (hSE : S.ShortExact) (hP2 : Projective S.X₂) {J1 J0 : FGModuleCat.{0} QAlg}
    (N : FGModuleCat.{0} QAlg)
    (η1 : (N ⟶ J1) ≃ₗ[ℂ] Module.Dual ℂ (S.X₁ ⟶ N))
    (η0 : (N ⟶ J0) ≃ₗ[ℂ] Module.Dual ℂ (S.X₂ ⟶ N))
    (νf : J1 ⟶ J0)
    (hνf : ∀ (ψ : N ⟶ J1) (u : S.X₂ ⟶ N), η0 (ψ ≫ νf) u = η1 ψ (S.f ≫ u)) :
    letI := hasExt_FG
    (N ⟶ kernel νf) ≃ₗ[ℂ] Module.Dual ℂ (Ext S.X₃ N 1) :=
  letI := hasExt_FG
  { toFun := nakayamaThetaTo S hSE hP2 N η1 η0 νf hνf
    invFun := nakayamaThetaInv S hSE N η1 η0 νf hνf
    left_inv := fun ψ => by
      refine (cancel_mono (kernel.ι νf)).mp ?_
      dsimp only [nakayamaThetaInv]
      rw [kernel.lift_ι]
      refine η1.injective ?_
      rw [η1.apply_symm_apply]
      exact LinearMap.ext fun φ => ext_delta_eq_zero_of_sub hSE η1 η0 νf hνf ψ
        (Classical.choose_spec (ext_delta_surj S hSE hP2 N
          (hSE.extClass.comp (Ext.mk₀ φ) (add_zero 1))))
    right_inv := fun L => LinearMap.ext fun α => by
      dsimp only [nakayamaThetaTo, nakayamaThetaInv, LinearMap.coe_mk, AddHom.coe_mk]
      rw [kernel.lift_ι, η1.apply_symm_apply]
      exact congr_arg L (Classical.choose_spec (ext_delta_surj S hSE hP2 N α))
    map_add' := fun _ _ => LinearMap.ext fun _ => by
      simp only [nakayamaThetaTo, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.add_comp,
        map_add, LinearMap.add_apply]
    map_smul' := fun _ _ => LinearMap.ext fun _ => by
      simp only [nakayamaThetaTo, LinearMap.coe_mk, AddHom.coe_mk, Linear.smul_comp,
        map_smul, LinearMap.smul_apply, RingHom.id_apply] }

private lemma nakayama_from_ses (S : ShortComplex (FGModuleCat.{0} QAlg))
    (hSE : S.ShortExact) (hP2 : Projective S.X₂) (d0 d1 d2 : ℕ)
    (hdim : dimVec S.X₃ = ((d0 : ℤ), (d1 : ℤ), (d2 : ℤ)))
    (J1 J0 : FGModuleCat.{0} QAlg)
    (η1 : ∀ N, (N ⟶ J1) ≃ₗ[ℂ] Module.Dual ℂ (S.X₁ ⟶ N))
    (η0 : ∀ N, (N ⟶ J0) ≃ₗ[ℂ] Module.Dual ℂ (S.X₂ ⟶ N))
    (hn1 : ∀ {N N'} (α : N ⟶ N') (ψ : N' ⟶ J1) (u : S.X₁ ⟶ N), η1 N (α ≫ ψ) u = η1 N' ψ (u ≫ α))
    (hn0 : ∀ {N N'} (α : N ⟶ N') (ψ : N' ⟶ J0) (u : S.X₂ ⟶ N), η0 N (α ≫ ψ) u = η0 N' ψ (u ≫ α))
    (hJ1 : dimVec J1 = (4 * (d0 : ℤ) + 8 * d1, 2 * (d0 : ℤ) + 4 * d1, 2 * (d1 : ℤ)))
    (hJ0 : dimVec J0 = ((d0 : ℤ) + 2 * d1 + 4 * d2, (d1 : ℤ) + 2 * d2, (d2 : ℤ))) :
    letI := hasExt_FG
    ∃ (tauM : FGModuleCat.{0} QAlg)
      (θ : ∀ N : FGModuleCat.{0} QAlg, (N ⟶ tauM) ≃ₗ[ℂ] Module.Dual ℂ (Ext S.X₃ N 1)),
      (∀ {N N' : FGModuleCat.{0} QAlg} (α : N ⟶ N') (ψ : N' ⟶ tauM) (ξ : Ext S.X₃ N 1),
        θ N (α ≫ ψ) ξ = θ N' ψ (ξ.comp (Ext.mk₀ α) (add_zero 1))) ∧
      ((∀ φ : S.X₃ ⟶ FGModuleCat.of QAlg QAlg, φ = 0) → dimVec tauM = coxPhi (dimVec S.X₃)) := by
  let := hasExt_FG
  let νf : J1 ⟶ J0 := (η0 J1).symm
    { toFun := fun u => η1 J1 (𝟙 J1) (S.f ≫ u)
      map_add' := fun _ _ => by simp only [Preadditive.comp_add, map_add]
      map_smul' := fun _ _ => by simp only [Linear.comp_smul, map_smul, RingHom.id_apply] }
  have hνf : ∀ (N : FGModuleCat.{0} QAlg) (ψ : N ⟶ J1) (u : S.X₂ ⟶ N),
      η0 N (ψ ≫ νf) u = η1 N ψ (S.f ≫ u) := fun N ψ u => by
    rw [hn0 ψ νf u, (η0 J1).apply_symm_apply]
    change η1 J1 (𝟙 J1) (S.f ≫ u ≫ ψ) = η1 N ψ (S.f ≫ u)
    rw [← Category.assoc, ← hn1 ψ (𝟙 J1) (S.f ≫ u), Category.comp_id]
  refine ⟨kernel νf, fun N => nakayamaTheta S hSE hP2 N (η1 N) (η0 N) νf (hνf N),
    fun {N N'} α ψ ξ => ?_,
    fun hnoProj => nakayama_dim_eq S hSE d0 d1 d2 hdim J1 J0 η1 η0 νf hνf hJ1 hJ0 hnoProj⟩
  change η1 N ((α ≫ ψ) ≫ kernel.ι νf) (Classical.choose (ext_delta_surj S hSE hP2 N ξ)) =
    η1 N' (ψ ≫ kernel.ι νf)
      (Classical.choose (ext_delta_surj S hSE hP2 N' (ξ.comp (Ext.mk₀ α) (add_zero 1))))
  rw [Category.assoc, hn1]
  refine ext_delta_eq_zero_of_sub hSE (η1 N') (η0 N') νf (hνf N') ψ ?_
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    Classical.choose_spec (ext_delta_surj S hSE hP2 N ξ),
    Classical.choose_spec (ext_delta_surj S hSE hP2 N' (ξ.comp (Ext.mk₀ α) (add_zero 1)))]

/-- Functorial Nakayama functor `ν(P) = fgI i` with `(N ⟶ ν P) ≃ₗ[ℂ] Dual ℂ (P ⟶ N)` for finite
biproducts of `fgP 0, fgP 1, fgP 2`. -/
private lemma exists_nakayama_pair (M : FGModuleCat.{0} QAlg) :
    letI := hasExt_FG
    ∃ (tauM : FGModuleCat.{0} QAlg)
      (θ : ∀ N : FGModuleCat.{0} QAlg, (N ⟶ tauM) ≃ₗ[ℂ] Module.Dual ℂ (Ext M N 1)),
      (∀ {N N' : FGModuleCat.{0} QAlg} (α : N ⟶ N') (ψ : N' ⟶ tauM) (ξ : Ext M N 1),
        θ N (α ≫ ψ) ξ = θ N' ψ (ξ.comp (Ext.mk₀ α) (add_zero 1))) ∧
      ((∀ φ : M ⟶ FGModuleCat.of QAlg QAlg, φ = 0) → dimVec tauM = coxPhi (dimVec M)) := by
  let _ := hasExt_FG
  obtain ⟨d0, d1, d2, S, hX1, hX2, rfl, hSE, hP1, hP2, hdim, _⟩ := fgProjRes M
  have : ∀ (ι : Type) [Fintype ι] (i : Fin 3), Module.Finite QAlg (ι →₀ projSubmod i) :=
    fun ι _ i => fg_of_finDim (ι →₀ projSubmod i)
  obtain ⟨J1a, hdJ1a, η1a, hn1a⟩ := nakayama_pair_fs (Fin 2 × Fin d0) 1
  obtain ⟨J1b, hdJ1b, η1b, hn1b⟩ := nakayama_pair_fs (Fin 2 × Fin d1) 2
  obtain ⟨η1', hn1'⟩ := nakayama_pair_prod (fgProdIso _ _) J1a J1b η1a η1b hn1a hn1b
  obtain ⟨J0a, hdJ0a, η0a, hn0a⟩ := nakayama_pair_fs (Fin d0) 0
  obtain ⟨J0b, hdJ0b, η0b, hn0b⟩ := nakayama_pair_fs (Fin d1) 1
  obtain ⟨J0c, hdJ0c, η0c, hn0c⟩ := nakayama_pair_fs (Fin d2) 2
  obtain ⟨η0bc, hn0bc⟩ := nakayama_pair_prod (fgProdIso _ _) J0b J0c η0b η0c hn0b hn0c
  obtain ⟨η0', hn0'⟩ := nakayama_pair_prod (fgProdIso _ _) J0a (J0b ⊞ J0c) η0a η0bc hn0a hn0bc
  let J1 : FGModuleCat.{0} QAlg := J1a ⊞ J1b
  let J0 : FGModuleCat.{0} QAlg := J0a ⊞ (J0b ⊞ J0c)
  let e1 : S.X₁ ≅ _ := eqToIso hX1
  let e2 : S.X₂ ≅ _ := eqToIso hX2
  let preEq : ∀ {P Q : FGModuleCat.{0} QAlg} (e : P ≅ Q) (N : FGModuleCat.{0} QAlg),
      (Q ⟶ N) ≃ₗ[ℂ] (P ⟶ N) := fun e N =>
    { toFun := fun u => e.hom ≫ u, invFun := fun u => e.inv ≫ u,
      left_inv := fun u => by simp, right_inv := fun u => by simp,
      map_add' := fun _ _ => Preadditive.comp_add ..,
      map_smul' := fun _ _ => by simp [Linear.comp_smul] }
  let η1 : ∀ N, (N ⟶ J1) ≃ₗ[ℂ] Module.Dual ℂ (S.X₁ ⟶ N) :=
    fun N => (η1' N).trans (preEq e1 N).symm.dualMap
  have hn1 : ∀ {N N'} (α : N ⟶ N') (ψ : N' ⟶ J1) (u : S.X₁ ⟶ N),
      η1 N (α ≫ ψ) u = η1 N' ψ (u ≫ α) := fun α ψ u => by
    change η1' _ (α ≫ ψ) (e1.inv ≫ u) = η1' _ ψ (e1.inv ≫ u ≫ α); rw [hn1', Category.assoc]
  let η0 : ∀ N, (N ⟶ J0) ≃ₗ[ℂ] Module.Dual ℂ (S.X₂ ⟶ N) :=
    fun N => (η0' N).trans (preEq e2 N).symm.dualMap
  have hn0 : ∀ {N N'} (α : N ⟶ N') (ψ : N' ⟶ J0) (u : S.X₂ ⟶ N),
      η0 N (α ≫ ψ) u = η0 N' ψ (u ≫ α) := fun α ψ u => by
    change η0' _ (α ≫ ψ) (e2.inv ≫ u) = η0' _ ψ (e2.inv ≫ u ≫ α); rw [hn0', Category.assoc]
  obtain ⟨hI0, hI1, hI2⟩ := dimVec_fgI
  have hJ1 : dimVec J1 = (4 * (d0 : ℤ) + 8 * d1, 2 * (d0 : ℤ) + 4 * d1, 2 * (d1 : ℤ)) := by
    simp only [J1, dimVec_biprod, hdJ1a, hdJ1b, hI1, hI2, Fintype.card_prod, Fintype.card_fin]
    push_cast; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  have hJ0 : dimVec J0 = ((d0 : ℤ) + 2 * d1 + 4 * d2, (d1 : ℤ) + 2 * d2, (d2 : ℤ)) := by
    simp only [J0, dimVec_biprod, hdJ0a, hdJ0b, hdJ0c, hI0, hI1, hI2, Fintype.card_fin]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  exact nakayama_from_ses S hSE hP2 d0 d1 d2 hdim J1 J0 η1 η0 hn1 hn0 hJ1 hJ0

private lemma hom_to_reg_zero_of_not_proj {M : FGModuleCat.{0} QAlg}
    (hind : IsIndecomposableObj M) (hnp : ¬ Projective M)
    (φ : M ⟶ FGModuleCat.of QAlg QAlg) : φ = 0 := by
  let imSub : Submodule QAlg QAlg := LinearMap.range φ.hom.hom
  have him_proj : Module.Projective QAlg imSub :=
    isHereditary_QAlg QAlg inferInstance imSub
  let surj : M.obj →ₗ[QAlg] imSub := LinearMap.rangeRestrict φ.hom.hom
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property surj LinearMap.id
    φ.hom.hom.surjective_rangeRestrict
  have : FiniteDimensional ℂ imSub := finDim_submod_QAlg imSub
  have : Module.Finite QAlg imSub := fg_of_finDim imSub
  let Im : FGModuleCat.{0} QAlg := FGModuleCat.of QAlg imSub
  let p : M ⟶ Im := InducedCategory.homMk (ModuleCat.ofHom surj)
  let s : Im ⟶ M := InducedCategory.homMk (ModuleCat.ofHom sec)
  have hsp : s ≫ p = 𝟙 Im := by
    apply InducedCategory.hom_ext; ext y; exact congr_arg Subtype.val (LinearMap.congr_fun hsec y)
  let e : M ⟶ M := p ≫ s
  have he : e ≫ e = e := by simp [e, ← Category.assoc, Category.assoc p s, hsp]
  rcases ((isIndecomposable_iff_idempotent M).mp hind).2 e he with h0 | h1
  · have hp0 : p = 0 := by simpa [e, hsp] using congr_arg (· ≫ p) h0
    apply InducedCategory.hom_ext; ext m
    exact congr_arg Subtype.val
      (ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hp0) m)
  · exfalso; refine hnp (projective_of_modProj ?_)
    exact Module.Projective.of_split p.hom.hom s.hom.hom
      (LinearMap.ext fun y =>
        ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom h1) y)

private lemma not_proj_of_almostSplit_right {S : ShortComplex (FGModuleCat.{0} QAlg)}
    (hS : IsAlmostSplitSequence S) : ¬ Projective S.X₃ := fun hP => by
  have := hS.1.epi_g
  exact hS.2.1 ⟨⟨Projective.factorThru (𝟙 S.X₃) S.g, Projective.factorThru_comp (𝟙 S.X₃) S.g⟩⟩

private lemma not_inj_of_almostSplit_left {S : ShortComplex (FGModuleCat.{0} QAlg)}
    (hS : IsAlmostSplitSequence S) : ¬ Injective S.X₁ := fun hI => by
  have : Mono S.f := hS.1.mono_f
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 S.X₁) S.f
  have hkill : S.f ≫ (𝟙 S.X₂ - r ≫ S.f) = 0 := by simp [Preadditive.comp_sub, ← Category.assoc, hr]
  have : Epi S.g := hS.1.epi_g
  refine hS.2.1 ⟨⟨hS.1.exact.desc (𝟙 S.X₂ - r ≫ S.f) hkill, ?_⟩⟩
  rw [← cancel_epi S.g, ← Category.assoc, hS.1.exact.g_desc, Category.comp_id,
    Preadditive.sub_comp, Category.id_comp, Category.assoc, S.zero, comp_zero, sub_zero]

private lemma extClass_ne_zero_of_not_split {S : ShortComplex (FGModuleCat.{0} QAlg)}
    (hSE : S.ShortExact) (hnsp : ¬ IsSplitEpi S.g) :
    letI := hasExt_FG
    hSE.extClass ≠ 0 := by
  let _ := hasExt_FG
  intro h0
  have hcomp : (Ext.mk₀ (𝟙 S.X₃)).comp hSE.extClass (zero_add 1) = 0 := by
    rw [h0, Ext.comp_zero]
  obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₃ S.X₃ hSE (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) hcomp
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective (X := S.X₃) (Y := S.X₂)).2 β
  refine hnsp ⟨⟨s, (Ext.mk₀_bijective (X := S.X₃) (Y := S.X₃)).1 ?_⟩⟩
  rw [← Ext.mk₀_comp_mk₀]; exact hβ

private lemma splitMono_gives_summand {A B : FGModuleCat.{0} QAlg} (f : A ⟶ B) (hf : IsSplitMono f) :
    ∃ R : FGModuleCat.{0} QAlg, Nonempty (B ≅ A ⊞ R) := by
  rcases hf with ⟨⟨r, hr⟩⟩
  refine ⟨kernel r, ⟨{
    hom := biprod.lift r (kernel.lift r (𝟙 B - r ≫ f) (by simp [Preadditive.sub_comp, hr]))
    inv := biprod.desc f (kernel.ι r)
    hom_inv_id := by simp
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext
      · simp [hr]
      · rw [← cancel_mono (kernel.ι r)]; simp [Category.assoc, Preadditive.comp_sub, reassoc_of% hr]
      · simp [kernel.condition]
      · rw [← cancel_mono (kernel.ι r)]; simp [Preadditive.comp_sub, kernel.condition_assoc] }⟩⟩

/-- For every almost split sequence `0 → L → E → M → 0` in `mod QAlg` with `L, M` indecomposable,
`dimVec L = coxPhi (dimVec M)` and `dimVec M = coxPhiInv (dimVec L)`. -/
private lemma dimVec_almostSplit {S : ShortComplex (FGModuleCat.{0} QAlg)}
    (hS : IsAlmostSplitSequence S) (hL : IsIndecomposableObj S.X₁)
    (hM : IsIndecomposableObj S.X₃) :
    dimVec S.X₁ = coxPhi (dimVec S.X₃) ∧ dimVec S.X₃ = coxPhiInv (dimVec S.X₁) := by
  let _ := hasExt_FG
  have hsummand : ∀ {T : ShortComplex (FGModuleCat.{0} QAlg)},
      IsAlmostSplitSequence T → IsIndecomposableObj T.X₃ →
      ∃ R : FGModuleCat.{0} QAlg,
        (∀ φ : R ⟶ FGModuleCat.of QAlg QAlg, φ = 0) |> fun _ =>
        (∀ i : Fin 3, ∀ ψ : fgI i ⟶ R, ψ = 0) ∧
        coxPhi (dimVec T.X₃) =
          ((dimVec T.X₁).1 + (dimVec R).1, (dimVec T.X₁).2.1 + (dimVec R).2.1,
           (dimVec T.X₁).2.2 + (dimVec R).2.2) := by
    intro T hT hT3
    obtain ⟨tauM, θ, hnat, hdtau⟩ := exists_nakayama_pair T.X₃
    have hdim_tau : dimVec tauM = coxPhi (dimVec T.X₃) :=
      hdtau (hom_to_reg_zero_of_not_proj hT3 (not_proj_of_almostSplit_right hT))
    have hξ : hT.1.extClass ≠ 0 := extClass_ne_zero_of_not_split hT.1 hT.2.1
    obtain ⟨hfd, _⟩ := ext1_coker_and_euler T.X₃ T.X₁
    obtain ⟨ℓ, hℓ⟩ := exists_dual_eq_one hξ
    let h : T.X₁ ⟶ tauM := (θ T.X₁).symm ℓ
    have hns : IsSplitMono h := by
      by_contra hns
      obtain ⟨u', hu'⟩ := hT.2.2.1 tauM h hns
      have h1 : θ T.X₁ h hT.1.extClass = 1 := by
        change ((θ T.X₁) ((θ T.X₁).symm ℓ)) hT.1.extClass = 1
        rw [(θ T.X₁).apply_symm_apply]; exact hℓ
      rw [← hu', hnat T.f u', hT.1.extClass_comp, map_zero] at h1
      exact zero_ne_one h1
    obtain ⟨R, ⟨iso⟩⟩ := splitMono_gives_summand h hns
    refine ⟨R, fun i ψ => ?_, ?_⟩
    · have h0 : ψ ≫ biprod.inr ≫ iso.inv = 0 := by
        apply (θ (fgI i)).injective; rw [map_zero]; ext α
        have : α = 0 := by
          -- `fgI i` is injective so `Ext¹(T.X₃, fgI i) = 0`!
          obtain ⟨_, _, _, P, _, _, hPX3, hPSE, _, hPX2, _, _⟩ := fgProjRes T.X₃
          have hall : ∀ α' : Ext P.X₃ (fgI i) 1, α' = 0 := fun α' => by
            have h0p : (Ext.mk₀ P.g).comp α' (zero_add 1) = 0 := Ext.eq_zero_of_projective _
            obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hPSE (fgI i) α' h0p (add_zero 1)
            obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (X := P.X₁) (Y := fgI i)).2 β
            have := hPSE.mono_f
            obtain ⟨φ', rfl⟩ := Injective.factors φ P.f
            rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
              hPSE.extClass_comp, Ext.zero_comp] at hβ
            exact hβ.symm
          exact (hPX3 ▸ hall) α
        rw [this, map_zero]; rfl
      simpa using congr_arg (· ≫ iso.hom ≫ biprod.snd) h0
    · rw [← hdim_tau, dimVec_of_iso iso, dimVec_biprod]
  obtain ⟨R, hR_noI, hR_eq⟩ := hsummand hS hM
  obtain ⟨R', _, hR'_eq⟩ := hsummand (dual_almostSplit hS) (dual_indecomposable hL)
  -- Since `Hom(fgI i, R) = 0`, `Hom(dualObj R, QAlg) = 0`, so `coxPhi (dimVec (dualObj R)) ≥ 0`,
  -- i.e. `coxPhiInv (dimVec R) ≥ 0`!
  have hR_phiInv_nonneg : 0 ≤ (coxPhiInv (dimVec R)).1 ∧ 0 ≤ (coxPhiInv (dimVec R)).2.1 ∧
      0 ≤ (coxPhiInv (dimVec R)).2.2 := by
    have hnoP : ∀ φ : dualObj R ⟶ FGModuleCat.of QAlg QAlg, φ = 0 := by
      intro φ
      -- Show `Hom(dualObj R, fgP j) = 0` for each `j` using `regDecompIso`!
      have hPj : ∀ j : Fin 3, ∀ α : dualObj R ⟶ fgP j, α = 0 := fun j α => by
        let i : Fin 3 := if j = 0 then 2 else if j = 1 then 1 else 0
        have hqij : qop (qbasis (idemPath j)) = qbasis (idemPath i) := by
          fin_cases j <;> refine qAlg_ext fun p => by
            cases p <;> simp [i, qop, idemPath, qbasis_apply]
        let γ : fgI i ⟶ dualObj (fgP j) := InducedCategory.homMk <| ModuleCat.ofHom
          { toFun := fun ψ =>
              letI := fgCMod (fgP j)
              { toFun := fun r => ψ ⟨qop r.1, by
                  change qbasis (idemPath i) * qop r.1 = qop r.1
                  rw [← hqij, ← qop_mul, (mem_projSubmod_iff j r.1).mp r.2]⟩
                map_add' := fun r1 r2 => by
                  rw [← ψ.map_add]; congr 1; exact Subtype.ext (qop_add r1.1 r2.1)
                map_smul' := fun c r => by
                  have hsc : (⟨qop ((c • r).1), by
                      change qbasis (idemPath i) * _ = _
                      rw [← hqij, ← qop_mul, (mem_projSubmod_iff j _).mp (c • r).2]⟩ : injSubspace i) =
                    c • ⟨qop r.1, by
                      change qbasis (idemPath i) * _ = _
                      rw [← hqij, ← qop_mul, (mem_projSubmod_iff j r.1).mp r.2]⟩ := by
                    apply Subtype.ext
                    change qop (algebraMap ℂ QAlg c * r.1) = c • qop r.1
                    rw [← Algebra.smul_def, qop_smul]
                  exact (congr_arg ψ hsc).trans (ψ.map_smul c _) }
            map_add' := fun _ _ => rfl
            map_smul' := fun a ψ => LinearMap.ext fun r => by
              refine congr_arg ψ (Subtype.ext ?_)
              change qop r.1 * a = qop (qop a * r.1)
              rw [qop_mul, qop_qop] }
        have hγ_surj : Function.Surjective γ.hom.hom := fun θ =>
          let θ' : dualCarrier (fgP j) := θ
          ⟨{ toFun := fun s => θ' ⟨qop s.1, (mem_projSubmod_iff j _).mpr <| by
               rw [← qop_qop (qbasis (idemPath j)), hqij, ← qop_mul, s.2]⟩
             map_add' := fun s1 s2 =>
               (congr_arg θ' (Subtype.ext (qop_add s1.1 s2.1))).trans (θ'.map_add _ _)
             map_smul' := fun c s =>
               (congr_arg θ' (Subtype.ext <| by
                 change qop (c • s.1) = algebraMap ℂ QAlg c * qop s.1
                 rw [qop_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul])).trans (θ'.map_smul c _) },
           LinearMap.ext fun r => congr_arg θ' (Subtype.ext (qop_qop r.1))⟩
        have h1 : γ ≫ dualMap α = 0 := by
          simpa using congr_arg (· ≫ (bidualIso R).hom)
            (hR_noI i (γ ≫ dualMap α ≫ (bidualIso R).inv))
        apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
        intro (f : dualCarrier R); apply Subtype.ext; refine qAlg_ext fun p => ?_
        let θp : dualCarrier (fgP j) :=
          letI := fgCMod (fgP j)
          { toFun := fun r => r.1 p
            map_add' := fun _ _ => rfl
            map_smul' := fun c r => by
              change (algebraMap ℂ QAlg c • r.1) p = c * r.1 p
              rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]; rfl }
        obtain ⟨ψ, hψ⟩ := hγ_surj θp
        have h2 : (dualMap α).hom.hom θp = 0 := by
          rw [← hψ]; exact ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom h1) ψ
        exact congr_arg (fun ζ : dualCarrier (dualObj R) => ζ f) h2
      have h0 := hPj 0 (φ ≫ regDecompIso.hom ≫ biprod.fst)
      have h1 := hPj 1 (φ ≫ regDecompIso.hom ≫ biprod.snd ≫ biprod.fst)
      have h2 := hPj 2 (φ ≫ regDecompIso.hom ≫ biprod.snd ≫ biprod.snd)
      have hφr : φ ≫ regDecompIso.hom = 0 := by
        apply biprod.hom_ext
        · simpa using h0
        · apply biprod.hom_ext
          · simpa [Category.assoc] using h1
          · simpa [Category.assoc] using h2
      simpa using congr_arg (· ≫ regDecompIso.inv) hφr
    obtain ⟨tauDR, _, _, hd⟩ := exists_nakayama_pair (dualObj R)
    have heq := hd hnoP
    rw [dimVec_dual] at heq
    have hsw : coxPhiInv (dimVec R) = swapVec (dimVec tauDR) := by
      rw [heq, coxPhi_swap]
    rw [hsw]
    obtain ⟨a, b, c⟩ := dimVec_nonneg tauDR
    exact ⟨c, b, a⟩
  -- Apply `coxPhiInv` to `hR_eq` and combine with `hR'_eq`!
  have hlin : ∀ u w : ℤ × ℤ × ℤ,
      coxPhiInv (u.1 + w.1, u.2.1 + w.2.1, u.2.2 + w.2.2) =
        ((coxPhiInv u).1 + (coxPhiInv w).1, (coxPhiInv u).2.1 + (coxPhiInv w).2.1,
         (coxPhiInv u).2.2 + (coxPhiInv w).2.2) := fun u w => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [coxPhiInv] <;> ring
  have h1 : dimVec S.X₃ =
      ((coxPhiInv (dimVec S.X₁)).1 + (coxPhiInv (dimVec R)).1,
       (coxPhiInv (dimVec S.X₁)).2.1 + (coxPhiInv (dimVec R)).2.1,
       (coxPhiInv (dimVec S.X₁)).2.2 + (coxPhiInv (dimVec R)).2.2) := by
    rw [← coxPhi_left_inv (dimVec S.X₃), hR_eq, hlin]
  have h2 : coxPhiInv (dimVec S.X₁) =
      ((dimVec S.X₃).1 + (swapVec (dimVec R')).1,
       (dimVec S.X₃).2.1 + (swapVec (dimVec R')).2.1,
       (dimVec S.X₃).2.2 + (swapVec (dimVec R')).2.2) := by
    have := congr_arg swapVec hR'_eq
    change swapVec (coxPhi (dimVec (dualObj S.X₁))) =
      swapVec ((dimVec (dualObj S.X₃)).1 + (dimVec R').1,
               (dimVec (dualObj S.X₃)).2.1 + (dimVec R').2.1,
               (dimVec (dualObj S.X₃)).2.2 + (dimVec R').2.2) at this
    rw [dimVec_dual, dimVec_dual, coxPhi_swap] at this
    exact this
  obtain ⟨r0, r1, r2⟩ := hR_phiInv_nonneg
  obtain ⟨s0, s1, s2⟩ := dimVec_nonneg R'
  have hM_eq : dimVec S.X₃ = coxPhiInv (dimVec S.X₁) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have := congr_arg Prod.fst h1; have := congr_arg Prod.fst h2
      dsimp [swapVec] at *; omega
    · have := congr_arg (fun z => z.2.1) h1; have := congr_arg (fun z => z.2.1) h2
      dsimp [swapVec] at *; omega
    · have := congr_arg (fun z => z.2.2) h1; have := congr_arg (fun z => z.2.2) h2
      dsimp [swapVec] at *; omega
  exact ⟨by rw [hM_eq, coxPhi_right_inv], hM_eq⟩

private lemma dimVec_indec_proj {P : FGModuleCat.{0} QAlg}
    (hind : IsIndecomposableObj P) (hP : Projective P) :
    dimVec P = (1, 2, 4) ∨ dimVec P = (0, 1, 2) ∨ dimVec P = (0, 0, 1) := by
  -- Every nonzero projective has a nonzero map `P ⟶ QAlg`, hence a nonzero map `P ⟶ fgP i` for some
  -- minimal `i`; take `i` maximal with `Hom(P, fgP i) ≠ 0` — actually from `fgProjRes P` split,
  -- `P` is a direct summand of `fgK0 P`, so if `e_0 P ≠ 0` take `i = 0`, else if `e_1 P ≠ 0` `i = 1`,
  -- else `i = 2`!
  obtain ⟨_, _, _, S, _, _, hSX3, hSE, _, _, _, _⟩ := fgProjRes P
  have := hSE.epi_g
  have hP3 : Projective S.X₃ := hSX3.symm ▸ hP
  have hs : ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ :=
    ⟨Projective.factorThru (𝟙 S.X₃) S.g, Projective.factorThru_comp (𝟙 S.X₃) S.g⟩
  rw [← hSX3] at hind ⊢
  obtain ⟨s, hs⟩ := hs
  -- Any nonzero `P` has `dimVec P = (d0, d1, d2) ≠ (0, 0, 0)`. Pick the smallest `i` with `di > 0`!
  have hsub : ∀ i : Fin 3,
      (∀ j : Fin 3, j < i → ∀ u : fgP j ⟶ S.X₃, u = 0) →
      (∃ u : fgP i ⟶ S.X₃, u ≠ 0) →
      Nonempty (S.X₃ ≅ fgP i) := by
    intro i hlt ⟨u, hu⟩
    -- Note `s : S.X₃ ⟶ fgK0`: extract a map `π : S.X₃ ⟶ fgP i` with `u ≫ π ≠ 0`!
    have hex_pi : ∃ π : S.X₃ ⟶ fgP i, u ≫ π ≠ 0 := by
      by_contra hall
      push Not at hall
      -- Every map `S.X₂ ⟶ fgP i` gives `u ≫ s ≫ q = 0`!
      -- Evaluate `(u ≫ s)(pIdem i)` inside `basisK0`: its `0..(i-1)`-components have coefficients in
      -- `projSubmod j` with `j < i` (`idemPath i * projSubmod j`), wait: `Hom(fgP j, fgP i) = 0` for
      -- `j < i`, while if `j > i`, any component `fgP j ⟶ S.X₃` of `S.g` is handled by taking `i`
      -- SMALLEST: `u(pIdem i) ∈ idemComp i S.X₃`, and in `basisResEps`, `idemComp j` for `j < i` is `0`!
      have hdv : ∀ j : Fin 3, j < i →
          (letI := fgCMod S.X₃; Module.finrank ℂ (idemComp j S.X₃.obj)) = 0 := fun j hj => by
        let _ := fgCMod S.X₃
        rw [← LinearEquiv.finrank_eq (homFromP j S.X₃)]
        have : Subsingleton (fgP j ⟶ S.X₃) := ⟨fun a b => (hlt j hj a).trans (hlt j hj b).symm⟩
        exact Module.finrank_zero_of_subsingleton
      -- Re-extract `S` components directly from a fresh finite resolution with `Fin dj`!
      let _ := fgCMod S.X₃; have := fgFinDim S.X₃
      let d0 := Module.finrank ℂ (idemComp 0 S.X₃.obj)
      let d1 := Module.finrank ℂ (idemComp 1 S.X₃.obj)
      let d2 := Module.finrank ℂ (idemComp 2 S.X₃.obj)
      let b0 := Module.finBasis ℂ (idemComp 0 S.X₃.obj)
      let b1 := Module.finBasis ℂ (idemComp 1 S.X₃.obj)
      let b2 := Module.finBasis ℂ (idemComp 2 S.X₃.obj)
      obtain ⟨_, heps, _⟩ := basisRes_exact b0 b1 b2
      have := fg_of_finDim (basisK0 (Fin d0) (Fin d1) (Fin d2))
      let K : FGModuleCat.{0} QAlg := FGModuleCat.of QAlg (basisK0 (Fin d0) (Fin d1) (Fin d2))
      let g' : K ⟶ S.X₃ := InducedCategory.homMk (ModuleCat.ofHom (basisResEps b0 b1 b2))
      have : Epi g' := (forget₂ (FGModuleCat.{0} QAlg) (ModuleCat QAlg)).epi_of_epi_map
        ((ModuleCat.epi_iff_surjective _).mpr heps)
      let s' : S.X₃ ⟶ K := Projective.factorThru (𝟙 S.X₃) g'
      have hs' : s' ≫ g' = 𝟙 S.X₃ := Projective.factorThru_comp (𝟙 S.X₃) g'
      have hkill : (u ≫ s' ≫ g').hom.hom (pIdem i) = 0 := by
        let z := (u ≫ s').hom.hom (pIdem i)
        change basisResEps b0 b1 b2 z = 0
        fin_cases i
        · have hz1 : ∀ k : Fin d0, z.1 k = 0 := fun k => by
            let pr : K ⟶ fgP 0 := InducedCategory.homMk <| ModuleCat.ofHom
              ((Finsupp.lapply k).comp (LinearMap.fst QAlg _ _))
            exact ConcreteCategory.congr_hom
              (congr_arg InducedCategory.Hom.hom (hall (s' ≫ pr))) (pIdem 0)
          have hz0 : z.1 = 0 := Finsupp.ext hz1
          have hz_e0 : qbasis .e0 • z = z := by
            change qbasis .e0 • (u ≫ s').hom.hom (pIdem 0) = _
            rw [← (u ≫ s').hom.hom.map_smul (qbasis .e0) (pIdem 0)]; congr 1; apply Subtype.ext
            change qbasis .e0 * qbasis .e0 = qbasis .e0
            simpa [idemPath] using idemPath_mul 0 0
          have h21 : ∀ k, z.2.1 k = 0 := fun k => by
            have := congr_arg (fun w : basisK0 _ _ _ => (w.2.1 k).1) hz_e0.symm
            obtain ⟨h0, h2, ha, hba⟩ := (mem_proj1 (z.2.1 k).1).mp (z.2.1 k).2
            apply Subtype.ext; rw [this]; refine qAlg_ext fun p => ?_
            change qmul (qbasis .e0) (z.2.1 k).1 p = 0
            cases p <;> simp [qmul, qbasis_apply, h0]
          have h22 : ∀ k, z.2.2 k = 0 := fun k => by
            have := congr_arg (fun w : basisK0 _ _ _ => (w.2.2 k).1) hz_e0.symm
            obtain ⟨h0, _, _, _, _⟩ := (mem_proj2 (z.2.2 k).1).mp (z.2.2 k).2
            apply Subtype.ext; rw [this]; refine qAlg_ext fun p => ?_
            change qmul (qbasis .e0) (z.2.2 k).1 p = 0
            cases p <;> simp [qmul, qbasis_apply, h0]
          have : z = 0 := Prod.ext hz0 (Prod.ext (Finsupp.ext h21) (Finsupp.ext h22))
          rw [this, map_zero]
        · have hd0 : d0 = 0 := hdv 0 Fin.zero_lt_one
          have hz0 : z.1 = 0 := Finsupp.ext fun k => Fin.elim0 (hd0 ▸ k)
          have hz1 : z.2.1 = 0 := Finsupp.ext fun k => by
            let pr : K ⟶ fgP 1 := InducedCategory.homMk <| ModuleCat.ofHom
              ((Finsupp.lapply k).comp ((LinearMap.fst QAlg _ _).comp (LinearMap.snd QAlg _ _)))
            exact ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom (hall (s' ≫ pr)))
              (pIdem 1)
          have hz_e1 : qbasis .e1 • z = z := by
            change qbasis .e1 • (u ≫ s').hom.hom (pIdem 1) = _
            rw [← (u ≫ s').hom.hom.map_smul (qbasis .e1) (pIdem 1)]; congr 1; apply Subtype.ext
            change qbasis .e1 * qbasis .e1 = qbasis .e1
            simpa [idemPath] using idemPath_mul 1 1
          have h22 : z.2.2 = 0 := Finsupp.ext fun k => by
            have := congr_arg (fun w : basisK0 _ _ _ => (w.2.2 k).1) hz_e1.symm
            obtain ⟨_, h1, ha, _, _⟩ := (mem_proj2 (z.2.2 k).1).mp (z.2.2 k).2
            apply Subtype.ext; rw [this]; refine qAlg_ext fun p => ?_
            change qmul (qbasis .e1) (z.2.2 k).1 p = 0
            cases p <;> simp [qmul, qbasis_apply, h1, ha]
          rw [show z = 0 from Prod.ext hz0 (Prod.ext hz1 h22), map_zero]
        · have hd0 : d0 = 0 := hdv 0 (show (0 : Fin 3) < 2 from Nat.zero_lt_two)
          have hd1 : d1 = 0 := hdv 1 (show (1 : Fin 3) < 2 from Nat.one_lt_two)
          have hz0 : z.1 = 0 := Finsupp.ext fun k => Fin.elim0 (hd0 ▸ k)
          have hz1 : z.2.1 = 0 := Finsupp.ext fun k => Fin.elim0 (hd1 ▸ k)
          have hz2 : z.2.2 = 0 := Finsupp.ext fun k => by
            let pr : K ⟶ fgP 2 := InducedCategory.homMk <| ModuleCat.ofHom
              ((Finsupp.lapply k).comp ((LinearMap.snd QAlg _ _).comp (LinearMap.snd QAlg _ _)))
            exact ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom (hall (s' ≫ pr)))
              (pIdem 2)
          rw [show z = 0 from Prod.ext hz0 (Prod.ext hz1 hz2), map_zero]
      have hkill' : u.hom.hom (pIdem i) = 0 := by
        simpa only [Category.assoc, hs', Category.comp_id] using hkill
      exact hu ((homFromP i S.X₃).injective (by rw [map_zero]; exact Subtype.ext hkill'))
    obtain ⟨π, hπ⟩ := hex_pi
    obtain ⟨c, hc⟩ := end_scalar_fgP i (u ≫ π)
    have hc0 : c ≠ 0 := fun h => hπ (by rw [hc, h, zero_smul])
    have hsplit : u ≫ (c⁻¹ • π) = 𝟙 (fgP i) := by
      rw [Linear.comp_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    obtain ⟨R, ⟨iso⟩⟩ := splitMono_gives_summand u ⟨⟨c⁻¹ • π, hsplit⟩⟩
    have hPnz : ¬ IsZero (fgP i) := fun hz => hπ (hz.eq_of_src _ _)
    have hRz : IsZero R := (hind.2 _ _ ⟨iso⟩).resolve_left hPnz
    exact ⟨iso ≪≫
      { hom := biprod.fst
        inv := biprod.inl
        hom_inv_id := by
          apply biprod.hom_ext'
          · simp
          · exact hRz.eq_of_src _ _
        inv_hom_id := by simp }⟩
  by_cases h0 : ∃ u : fgP 0 ⟶ S.X₃, u ≠ 0
  · obtain ⟨iso⟩ := hsub 0 (fun j hj => absurd hj (Fin.not_lt_zero j)) h0
    exact Or.inl ((dimVec_of_iso iso).trans dimVec_fgP.1)
  · push Not at h0
    by_cases h1 : ∃ u : fgP 1 ⟶ S.X₃, u ≠ 0
    · obtain ⟨iso⟩ := hsub 1 (fun j hj => by
        fin_cases j
        · exact h0
        · exact absurd hj (lt_irrefl _)
        · exact absurd hj (by norm_num)) h1
      exact Or.inr (Or.inl ((dimVec_of_iso iso).trans dimVec_fgP.2.1))
    · push Not at h1
      have h2 : ∃ u : fgP 2 ⟶ S.X₃, u ≠ 0 := by
        by_contra h2; push Not at h2
        refine hind.1 ((isZero_iff_dimVec S.X₃).mpr ?_)
        have hk : ∀ k : Fin 3,
            (letI := fgCMod S.X₃; Module.finrank ℂ (idemComp k S.X₃.obj)) = 0 := fun k => by
          let _ := fgCMod S.X₃
          rw [← LinearEquiv.finrank_eq (homFromP k S.X₃)]
          have hz : ∀ u : fgP k ⟶ S.X₃, u = 0 := by fin_cases k; exacts [h0, h1, h2]
          have : Subsingleton (fgP k ⟶ S.X₃) := ⟨fun a b => (hz a).trans (hz b).symm⟩
          exact Module.finrank_zero_of_subsingleton
        simp [dimVec, hk 0, hk 1, hk 2]
      obtain ⟨iso⟩ := hsub 2 (fun j hj => by
        fin_cases j
        · exact h0
        · exact h1
        · exact absurd hj (lt_irrefl _)) h2
      exact Or.inr (Or.inr ((dimVec_of_iso iso).trans dimVec_fgP.2.2))

private lemma dimVec_indec_inj {I : FGModuleCat.{0} QAlg}
    (hind : IsIndecomposableObj I) (hI : Injective I) :
    dimVec I = (4, 2, 1) ∨ dimVec I = (2, 1, 0) ∨ dimVec I = (1, 0, 0) := by
  have h := dimVec_indec_proj (dual_indecomposable hind) (dual_projective_of_injective hI)
  rw [dimVec_dual] at h
  have hsw : ∀ a b c : ℤ, swapVec (dimVec I) = (a, b, c) → dimVec I = (c, b, a) := fun a b c he =>
    Prod.ext (congr_arg (fun z => z.2.2) he)
      (Prod.ext (congr_arg (fun z => z.2.1) he) (congr_arg Prod.fst he))
  exact h.imp (hsw 1 2 4) (Or.imp (hsw 0 1 2) (hsw 0 0 1))

private lemma isIndec_of_preprojective {M : FGModuleCat.{0} QAlg} (h : IsPreprojective M) :
    IsIndecomposableObj M := by
  induction h with
  | proj _ hi _ => exact hi
  | step _ _ _ hi => exact hi

private lemma isIndec_of_preinjective {M : FGModuleCat.{0} QAlg} (h : IsPreinjective M) :
    IsIndecomposableObj M := by
  induction h with
  | inj _ hi _ => exact hi
  | step _ _ _ hi => exact hi

private lemma preprojective_neg_orbit {M : FGModuleCat.{0} QAlg} (h : IsPreprojective M) :
    ∃ n : ℕ, (coxPhi^[n + 1] (dimVec M)).1 < 0 ∨ (coxPhi^[n + 1] (dimVec M)).2.1 < 0 ∨
      (coxPhi^[n + 1] (dimVec M)).2.2 < 0 := by
  induction h with
  | proj P hPi hPp =>
      refine ⟨0, ?_⟩
      rcases dimVec_indec_proj hPi hPp with h | h | h <;> simp [h, coxPhi]
  | step S hS hX1 hM ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply,
        ← (dimVec_almostSplit hS (isIndec_of_preprojective hX1) hM).1]
      exact hn

private lemma preinjective_neg_orbit {M : FGModuleCat.{0} QAlg} (h : IsPreinjective M) :
    ∃ n : ℕ, (coxPhiInv^[n + 1] (dimVec M)).1 < 0 ∨ (coxPhiInv^[n + 1] (dimVec M)).2.1 < 0 ∨
      (coxPhiInv^[n + 1] (dimVec M)).2.2 < 0 := by
  induction h with
  | inj I hIi hIp =>
      refine ⟨0, ?_⟩
      rcases dimVec_indec_inj hIi hIp with h | h | h <;> simp [h, coxPhiInv]
  | step S hS hX3 hL ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply,
        ← (dimVec_almostSplit hS hL (isIndec_of_preinjective hX3)).2]
      exact hn

private lemma coxPhi_cone_nonneg (v : ℤ × ℤ × ℤ)
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2.2 ∧ v.2.2 < v.2.1) (n : ℕ) :
    0 ≤ (coxPhi^[n] v).1 ∧ 0 ≤ (coxPhi^[n] v).2.2 ∧ (coxPhi^[n] v).2.2 < (coxPhi^[n] v).2.1 := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      dsimp [coxPhi]; omega

private lemma coxPhiInv_cone_nonneg (v : ℤ × ℤ × ℤ)
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2.2 ∧ v.1 < v.2.1) (n : ℕ) :
    0 ≤ (coxPhiInv^[n] v).1 ∧ 0 ≤ (coxPhiInv^[n] v).2.2 ∧
      (coxPhiInv^[n] v).1 < (coxPhiInv^[n] v).2.1 := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      dsimp [coxPhiInv]; omega

private lemma isRegular_of_cones {M : FGModuleCat.{0} QAlg} (hind : IsIndecomposableObj M)
    (hp : 0 ≤ (coxPhi (dimVec M)).1 ∧ 0 ≤ (coxPhi (dimVec M)).2.2 ∧
      (coxPhi (dimVec M)).2.2 < (coxPhi (dimVec M)).2.1)
    (hi : 0 ≤ (dimVec M).1 ∧ 0 ≤ (dimVec M).2.2 ∧ (dimVec M).1 < (dimVec M).2.1) :
    IsIndecomposableRegular M := by
  refine ⟨hind, fun hP => ?_, fun hI => ?_⟩
  · obtain ⟨n, hn⟩ := preprojective_neg_orbit hP
    rw [Function.iterate_succ_apply] at hn
    have hc := coxPhi_cone_nonneg (coxPhi (dimVec M)) hp n
    omega
  · obtain ⟨n, hn⟩ := preinjective_neg_orbit hI
    have hc := coxPhiInv_cone_nonneg (dimVec M) hi (n + 1)
    omega

/-! ### 5. Bounded derived category `D^b(QAlg)` helpers for silting objects and mutations -/

private abbrev Db : Type 1 := DerivedCategory.Bounded (FGModuleCat.{0} QAlg)
private abbrev DC : Type 1 := DerivedCategory (FGModuleCat.{0} QAlg)

private noncomputable abbrev modB (M : FGModuleCat.{0} QAlg) : Db := moduleToBounded M

private noncomputable def mapB {M N : FGModuleCat.{0} QAlg} (f : M ⟶ N) : modB M ⟶ modB N :=
  ObjectProperty.homMk ((DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).map f)

private lemma mapB_id (M : FGModuleCat.{0} QAlg) : mapB (𝟙 M) = 𝟙 (modB M) := by
  ext; exact (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).map_id M

private lemma mapB_comp {A B C : FGModuleCat.{0} QAlg} (f : A ⟶ B) (g : B ⟶ C) :
    mapB (f ≫ g) = mapB f ≫ mapB g := by
  ext; exact (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).map_comp f g

private noncomputable def isoB {M N : FGModuleCat.{0} QAlg} (e : M ≅ N) : modB M ≅ modB N :=
  { hom := mapB e.hom
    inv := mapB e.inv
    hom_inv_id := by rw [← mapB_comp, e.hom_inv_id, mapB_id]
    inv_hom_id := by rw [← mapB_comp, e.inv_hom_id, mapB_id] }

private lemma mapB_zero (M N : FGModuleCat.{0} QAlg) : mapB (0 : M ⟶ N) = 0 := by
  apply ObjectProperty.hom_ext
  exact (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).map_zero M N

private lemma mapB_add {M N : FGModuleCat.{0} QAlg} (f g : M ⟶ N) :
    mapB (f + g) = mapB f + mapB g := by
  apply ObjectProperty.hom_ext
  exact (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).map_add

private noncomputable def mapBEquiv (M N : FGModuleCat.{0} QAlg) : (M ⟶ N) ≃ (modB M ⟶ modB N) where
  toFun := mapB
  invFun f := (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).preimage f.hom
  left_inv _ := (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).map_injective
    (Functor.map_preimage _ _)
  right_inv f := ObjectProperty.hom_ext _
    ((DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).map_preimage f.hom)

private lemma mapBEquiv_apply {M N : FGModuleCat.{0} QAlg} (f : M ⟶ N) :
    mapBEquiv M N f = mapB f := rfl

private noncomputable def biprodModBIso (M N : FGModuleCat.{0} QAlg) :
    modB (M ⊞ N) ≅ modB M ⊞ modB N :=
  { hom := biprod.lift (mapB biprod.fst) (mapB biprod.snd)
    inv := biprod.desc (mapB biprod.inl) (mapB biprod.inr)
    hom_inv_id := by
      rw [biprod.lift_desc, ← mapB_comp, ← mapB_comp, ← mapB_add, biprod.total, mapB_id]
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [← mapB_comp, mapB_id, mapB_zero] }

private noncomputable def dbShiftObjIso (X : Db) (n : ℤ) : (X⟦n⟧).obj ≅ (X.obj)⟦n⟧ :=
  (DerivedCategory.TStructure.t.bounded.ι.commShiftIso n).app X

private lemma hom_modB_shift_neg (M N : FGModuleCat.{0} QAlg) {n : ℤ} (hn : n < 0)
    (f : modB M ⟶ (modB N)⟦n⟧) : f = 0 := by
  apply ObjectProperty.hom_ext
  have : DerivedCategory.TStructure.t.IsLE (modB M).obj 0 := by
    change ((DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).obj M).IsLE 0; infer_instance
  have : DerivedCategory.TStructure.t.IsGE (modB N).obj 0 := by
    change ((DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).obj N).IsGE 0; infer_instance
  have : DerivedCategory.TStructure.t.IsGE (((modB N).obj)⟦n⟧) (-n) :=
    DerivedCategory.TStructure.t.isGE_shift (modB N).obj 0 n (-n) (by omega)
  have hz : f.hom ≫ (dbShiftObjIso (modB N) n).hom = 0 :=
    DerivedCategory.TStructure.t.zero _ 0 (-n) (by omega)
  simpa using congr_arg (· ≫ (dbShiftObjIso (modB N) n).inv) hz

private noncomputable def extEquivHom (M N : FGModuleCat.{0} QAlg) (k : ℕ) :
    letI := hasExt_FG
    Ext M N k ≃ (modB M ⟶ (modB N)⟦(k : ℤ)⟧) := by
  letI := hasExt_FG
  let eS := dbShiftObjIso (modB N) (k : ℤ)
  exact Ext.homEquiv.trans
    { toFun := fun f => DerivedCategory.TStructure.t.bounded.homMk (X := modB M)
        (Y := (modB N)⟦(k : ℤ)⟧) (f ≫ eS.inv)
      invFun := fun g => g.hom ≫ eS.hom
      left_inv := fun f =>
        (Category.assoc f eS.inv eS.hom).trans ((congr_arg _ eS.inv_hom_id).trans (Category.comp_id f))
      right_inv := fun g => ObjectProperty.hom_ext _
        (by change (g.hom ≫ eS.hom) ≫ eS.inv = g.hom
            rw [Category.assoc, eS.hom_inv_id, Category.comp_id]) }

private lemma hom_modB_shift_ge_two (M N : FGModuleCat.{0} QAlg) {n : ℤ} (hn : 2 ≤ n)
    (f : modB M ⟶ (modB N)⟦n⟧) : f = 0 := by
  let _ := hasExt_FG
  let k : ℕ := (n - 2).toNat
  have hnk : ((k + 2 : ℕ) : ℤ) = n := by omega
  have hall : ∀ (m : ℤ), ((k + 2 : ℕ) : ℤ) = m → ∀ g : modB M ⟶ (modB N)⟦m⟧, g = 0 := by
    rintro _ rfl g
    obtain ⟨α, rfl⟩ := (extEquivHom M N (k + 2)).surjective g
    rw [ext_eq_zero_ge_two M N k α]
    apply ObjectProperty.hom_ext
    change (0 : Ext M N (k + 2)).hom ≫ _ = 0
    rw [Ext.zero_hom]; exact zero_comp
  exact hall n hnk f

private lemma hom_modB_shift_one_zero {M N : FGModuleCat.{0} QAlg}
    (h : letI := hasExt_FG; ∀ α : Ext M N 1, α = 0)
    (f : modB M ⟶ (modB N)⟦(1 : ℤ)⟧) : f = 0 := by
  let _ := hasExt_FG
  obtain ⟨α, rfl⟩ := (extEquivHom M N (1 : ℕ)).surjective f
  rw [h α]
  apply ObjectProperty.hom_ext
  change (0 : Ext M N 1).hom ≫ _ = 0
  rw [Ext.zero_hom]; exact zero_comp

private lemma hom_modB_pos_zero {M N : FGModuleCat.{0} QAlg}
    (h : letI := hasExt_FG; ∀ α : Ext M N 1, α = 0)
    {n : ℤ} (hn : 0 < n) (f : modB M ⟶ (modB N)⟦n⟧) : f = 0 := by
  by_cases h1 : n = 1
  · subst h1; exact hom_modB_shift_one_zero h f
  · exact hom_modB_shift_ge_two M N (by omega) f

private noncomputable def sesTriangleB {S : ShortComplex (FGModuleCat.{0} QAlg)}
    (hS : S.ShortExact) : Triangle Db :=
  Triangle.mk (mapB S.f) (mapB S.g)
    (DerivedCategory.TStructure.t.bounded.homMk (X := modB S.X₃) (Y := (modB S.X₁)⟦(1 : ℤ)⟧)
      (hS.singleδ ≫ (dbShiftObjIso (modB S.X₁) 1).inv))

private lemma sesTriangleB_dist {S : ShortComplex (FGModuleCat.{0} QAlg)} (hS : S.ShortExact) :
    sesTriangleB hS ∈ distTriang Db := by
  change DerivedCategory.TStructure.t.bounded.ι.mapTriangle.obj (sesTriangleB hS) ∈ distTriang DC
  refine isomorphic_distinguished _ hS.singleTriangle_distinguished _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact ((congr_arg _ ((shiftFunctor DC (1 : ℤ)).map_id _)).trans (Category.comp_id _)).trans
      (((Category.assoc _ _ _).trans
        ((congr_arg _ (dbShiftObjIso (modB S.X₁) 1).inv_hom_id).trans (Category.comp_id _))).trans
        (Category.id_comp _).symm)

private lemma presilting_triple {A B C : Db}
    (hAA : ∀ n : ℤ, 0 < n → ∀ f : A ⟶ A⟦n⟧, f = 0)
    (hAB : ∀ n : ℤ, 0 < n → ∀ f : A ⟶ B⟦n⟧, f = 0)
    (hAC : ∀ n : ℤ, 0 < n → ∀ f : A ⟶ C⟦n⟧, f = 0)
    (hBA : ∀ n : ℤ, 0 < n → ∀ f : B ⟶ A⟦n⟧, f = 0)
    (hBB : ∀ n : ℤ, 0 < n → ∀ f : B ⟶ B⟦n⟧, f = 0)
    (hBC : ∀ n : ℤ, 0 < n → ∀ f : B ⟶ C⟦n⟧, f = 0)
    (hCA : ∀ n : ℤ, 0 < n → ∀ f : C ⟶ A⟦n⟧, f = 0)
    (hCB : ∀ n : ℤ, 0 < n → ∀ f : C ⟶ B⟦n⟧, f = 0)
    (hCC : ∀ n : ℤ, 0 < n → ∀ f : C ⟶ C⟦n⟧, f = 0)
    (n : ℤ) (hn : 0 < n) (f : A ⊞ (B ⊞ C) ⟶ (A ⊞ (B ⊞ C))⟦n⟧) : f = 0 := by
  have addBiprod : ∀ (F : Db ⥤ Db) [F.Additive] (X Y : Db), F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y :=
    fun F _ X Y =>
      { hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
        inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
        hom_inv_id := by
          rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
        inv_hom_id := by
          apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp] }
  let e1 : (A ⊞ (B ⊞ C))⟦n⟧ ≅ A⟦n⟧ ⊞ (B ⊞ C)⟦n⟧ := addBiprod (shiftFunctor Db n) A (B ⊞ C)
  let e2 : (B ⊞ C)⟦n⟧ ≅ B⟦n⟧ ⊞ C⟦n⟧ := addBiprod (shiftFunctor Db n) B C
  let e : (A ⊞ (B ⊞ C))⟦n⟧ ≅ A⟦n⟧ ⊞ (B⟦n⟧ ⊞ C⟦n⟧) := e1 ≪≫ biprod.mapIso (Iso.refl _) e2
  suffices f ≫ e.hom = 0 by simpa using congr_arg (· ≫ e.inv) this
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simpa only [zero_comp, comp_zero] using hAA n hn _
    · apply biprod.hom_ext
      · simpa only [zero_comp, comp_zero] using hAB n hn _
      · simpa only [zero_comp, comp_zero] using hAC n hn _
  · apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simpa only [zero_comp, comp_zero] using hBA n hn _
      · apply biprod.hom_ext
        · simpa only [zero_comp, comp_zero] using hBB n hn _
        · simpa only [zero_comp, comp_zero] using hBC n hn _
    · apply biprod.hom_ext
      · simpa only [zero_comp, comp_zero] using hCA n hn _
      · apply biprod.hom_ext
        · simpa only [zero_comp, comp_zero] using hCB n hn _
        · simpa only [zero_comp, comp_zero] using hCC n hn _

private lemma inThick_biprod {T X Y : Db}
    (hX : InThickClosure T X) (hY : InThickClosure T Y) :
    InThickClosure T (X ⊞ Y) := by
  have hd := binaryBiproductTriangle_distinguished X Y
  have h1 : InThickClosure T (binaryBiproductTriangle X Y).obj₁ := hX
  have h3 : InThickClosure T (binaryBiproductTriangle X Y).obj₃ := hY
  exact InThickClosure.cone (inv_rot_of_distTriang _ hd) (InThickClosure.shift h3 (-1)) h1

private lemma inThick_summand_right {T X Y : Db} (h : InThickClosure T (X ⊞ Y)) :
    InThickClosure T Y :=
  InThickClosure.summand (InThickClosure.of_iso h (biprod.braiding X Y))

private lemma inThick_trans {T U X : Db} (hU : InThickClosure T U) (hX : InThickClosure U X) :
    InThickClosure T X := by
  induction hX with
  | self => exact hU
  | zero hz => exact InThickClosure.zero hz
  | of_iso _ e ih => exact InThickClosure.of_iso ih e
  | shift _ n ih => exact InThickClosure.shift ih n
  | cone hTR _ _ ih1 ih2 => exact InThickClosure.cone hTR ih1 ih2
  | summand _ ih => exact InThickClosure.summand ih

private lemma inThick_of_triangle_1 {T : Db} {TR : Triangle Db} (hTR : TR ∈ distTriang Db)
    (h2 : InThickClosure T TR.obj₂) (h3 : InThickClosure T TR.obj₃) :
    InThickClosure T TR.obj₁ := by
  have h1s : InThickClosure T (TR.obj₁⟦(1 : ℤ)⟧) :=
    InThickClosure.cone (rot_of_distTriang _ hTR) h2 h3
  exact InThickClosure.of_iso (InThickClosure.shift h1s (-1))
    (((shiftFunctorAdd' Db 1 (-1) 0 (by omega)).app TR.obj₁).symm ≪≫
      (shiftFunctorZero Db ℤ).app TR.obj₁)

private lemma inThick_inAdd {T M E : Db} (hM : InThickClosure T M) (hE : InAdd M E) :
    InThickClosure T E := by
  rcases hE with ⟨r, R, ⟨iso⟩⟩
  have hpow : ∀ k : ℕ, InThickClosure T (⨁ fun _ : Fin k => M) := by
    intro k; induction k with
    | zero =>
        refine InThickClosure.zero ((Limits.IsZero.iff_id_eq_zero _).mpr ?_)
        apply biproduct.hom_ext; intro j; exact Fin.elim0 j
    | succ k ih =>
        exact InThickClosure.of_iso (inThick_biprod hM ih) (biproductSuccIso M _).symm
  exact InThickClosure.summand (InThickClosure.of_iso (hpow r) iso)

private lemma regBounded_generates_aux
    (hmod : ∀ M : FGModuleCat.{0} QAlg, InThickClosure (regBoundedObj QAlg) (modB M))
    (X : Db) : InThickClosure (regBoundedObj QAlg) X := by
  let R := regBoundedObj QAlg
  have hsingle : ∀ (n : ℤ) (M : FGModuleCat.{0} QAlg),
      InThickClosure R
        ⟨(DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) n).obj M,
          ⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩⟩ := fun n M => by
    let eDC : (((modB M)⟦-n⟧).obj) ≅
        (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) n).obj M :=
      dbShiftObjIso (modB M) (-n) ≪≫
        ((DerivedCategory.singleFunctors (FGModuleCat.{0} QAlg)).shiftIso (-n) n 0
          (by omega)).app M
    exact InThickClosure.of_iso (InThickClosure.shift (hmod M) (-n))
      (DerivedCategory.TStructure.t.bounded.isoMk eDC)
  have hamp : ∀ (k : ℕ) (Y : Db) (a b : ℤ),
      b - a ≤ k → DerivedCategory.TStructure.t.IsGE Y.obj a →
      DerivedCategory.TStructure.t.IsLE Y.obj b → InThickClosure R Y := by
    intro k; induction k with
    | zero =>
        intro Y a b _ _ _
        by_cases hlt : b < a
        · refine InThickClosure.zero ?_
          have hz : IsZero Y.obj :=
            (Limits.IsZero.iff_id_eq_zero _).mpr
              (DerivedCategory.TStructure.t.zero (𝟙 Y.obj) b a hlt)
          exact (Limits.IsZero.iff_id_eq_zero _).mpr
            (ObjectProperty.hom_ext _ (hz.eq_of_src _ _))
        · have hab : a = b := by omega
          subst hab
          obtain ⟨M, ⟨e⟩⟩ :=
            DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y.obj a
          exact InThickClosure.of_iso (hsingle a M)
            (DerivedCategory.TStructure.t.bounded.isoMk e.symm)
    | succ k ih =>
        intro Y a b _ hge hle
        by_cases hle' : b - a ≤ k
        · exact ih Y a b hle' hge hle
        · have := hge; have := hle
          let TR := (DerivedCategory.TStructure.t.triangleLTGE b).obj Y.obj
          have hTRd : TR ∈ distTriang DC :=
            DerivedCategory.TStructure.t.triangleLTGE_distinguished b Y.obj
          have h1ge : DerivedCategory.TStructure.t.IsGE
              ((DerivedCategory.TStructure.t.truncLT b).obj Y.obj) a := inferInstance
          have h1le : DerivedCategory.TStructure.t.IsLE
              ((DerivedCategory.TStructure.t.truncLT b).obj Y.obj) (b - 1) := inferInstance
          have h3ge : DerivedCategory.TStructure.t.IsGE
              ((DerivedCategory.TStructure.t.truncGE b).obj Y.obj) b := inferInstance
          have h3le : DerivedCategory.TStructure.t.IsLE
              ((DerivedCategory.TStructure.t.truncGE b).obj Y.obj) b := inferInstance
          let Y1 : Db := ⟨(DerivedCategory.TStructure.t.truncLT b).obj Y.obj,
            ⟨⟨a, h1ge⟩, ⟨b - 1, h1le⟩⟩⟩
          let Y3 : Db := ⟨(DerivedCategory.TStructure.t.truncGE b).obj Y.obj,
            ⟨⟨b, h3ge⟩, ⟨b, h3le⟩⟩⟩
          let TRb : Triangle Db := Triangle.mk
            (DerivedCategory.TStructure.t.bounded.homMk (X := Y1) (Y := Y) TR.mor₁)
            (DerivedCategory.TStructure.t.bounded.homMk (X := Y) (Y := Y3) TR.mor₂)
            (DerivedCategory.TStructure.t.bounded.homMk (X := Y3) (Y := Y1⟦(1 : ℤ)⟧)
              (TR.mor₃ ≫ (dbShiftObjIso Y1 1).inv))
          have hTRbd : TRb ∈ distTriang Db := by
            change DerivedCategory.TStructure.t.bounded.ι.mapTriangle.obj TRb ∈ distTriang DC
            refine isomorphic_distinguished _ hTRd _
              (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
            · exact (Category.comp_id _).trans (Category.id_comp _).symm
            · exact (Category.comp_id _).trans (Category.id_comp _).symm
            · exact ((congr_arg _ ((shiftFunctor DC (1 : ℤ)).map_id _)).trans (Category.comp_id _)).trans
                (((Category.assoc _ _ _).trans
                  ((congr_arg _ (dbShiftObjIso Y1 1).inv_hom_id).trans (Category.comp_id _))).trans
                  (Category.id_comp _).symm)
          have hY1 : InThickClosure R Y1 := ih Y1 a (b - 1) (by omega) h1ge h1le
          have hY3 : InThickClosure R Y3 := ih Y3 b b (by omega) h3ge h3le
          exact InThickClosure.cone (inv_rot_of_distTriang _ hTRbd)
            (InThickClosure.shift hY3 (-1)) hY1
  rcases X.2 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact hamp (b - a).toNat X a b (by omega) ha hb

private lemma regBounded_generates (X : Db) : InThickClosure (regBoundedObj QAlg) X := by
  let R := regBoundedObj QAlg
  have hRdecomp : InThickClosure R (modB (fgP 0) ⊞ (modB (fgP 1) ⊞ modB (fgP 2))) :=
    InThickClosure.of_iso InThickClosure.self
      (isoB regDecompIso ≪≫ biprodModBIso _ _ ≪≫
        biprod.mapIso (Iso.refl _) (biprodModBIso _ _))
  have hP : ∀ i : Fin 3, InThickClosure R (modB (fgP i)) := fun i => by
    fin_cases i
    · exact InThickClosure.summand hRdecomp
    · exact InThickClosure.summand (inThick_summand_right hRdecomp)
    · exact inThick_summand_right (inThick_summand_right hRdecomp)
  have hfs : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i : Fin 3),
      InThickClosure R (modB (let _ := fg_of_finDim (ι →₀ projSubmod i)
                              FGModuleCat.of QAlg (ι →₀ projSubmod i))) := by
    intro ι _ _ i
    have hfin : ∀ n : ℕ,
        InThickClosure R (modB (let _ := fg_of_finDim (Fin n →₀ projSubmod i)
                                FGModuleCat.of QAlg (Fin n →₀ projSubmod i))) := by
      intro n; induction n with
      | zero =>
          have := fg_of_finDim (Fin 0 →₀ projSubmod i)
          refine InThickClosure.zero ((Limits.IsZero.iff_id_eq_zero _).mpr ?_)
          rw [← mapB_id, show 𝟙 (FGModuleCat.of QAlg (Fin 0 →₀ projSubmod i)) = 0 from by
            apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
            intro f; exact Finsupp.ext fun j => Fin.elim0 j, mapB_zero]
      | succ n ih =>
          have := fg_of_finDim (Fin n →₀ projSubmod i)
          have := fg_of_finDim (Fin (n + 1) →₀ projSubmod i)
          let e : fgP i ⊞ FGModuleCat.of QAlg (Fin n →₀ projSubmod i) ≅
              FGModuleCat.of QAlg (Fin (n + 1) →₀ projSubmod i) :=
            { hom := biprod.desc
                (InducedCategory.homMk (ModuleCat.ofHom (Finsupp.lsingle 0)))
                (InducedCategory.homMk <| ModuleCat.ofHom
                  (Finsupp.lmapDomain _ _ Fin.succ))
              inv := biprod.lift
                (InducedCategory.homMk (ModuleCat.ofHom (Finsupp.lapply 0)))
                (InducedCategory.homMk <| ModuleCat.ofHom
                  { toFun := fun f => Finsupp.equivFunOnFinite.symm fun j => f j.succ
                    map_add' := fun f g => Finsupp.ext fun j => rfl
                    map_smul' := fun a f => Finsupp.ext fun j => rfl })
              hom_inv_id := by
                apply biprod.hom_ext' <;> apply biprod.hom_ext
                · have h1 : biprod.inl ≫ 𝟙 (fgP i ⊞ FGModuleCat.of QAlg (Fin n →₀ projSubmod i)) ≫
                      biprod.fst = 𝟙 (fgP i) := by simp
                  simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst]; rw [h1]
                  apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
                  intro r; exact @Finsupp.single_eq_same (Fin (n + 1)) (projSubmod i) _ 0 r
                · have h1 : biprod.inl ≫ 𝟙 (fgP i ⊞ FGModuleCat.of QAlg (Fin n →₀ projSubmod i)) ≫
                      biprod.snd = 0 := by simp
                  simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd]; rw [h1]
                  apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
                  intro r; refine Finsupp.ext fun j =>
                    @Finsupp.single_eq_of_ne (Fin (n + 1)) (projSubmod i) _ 0 j.succ r (Fin.succ_ne_zero j)
                · have h1 : biprod.inr ≫ 𝟙 (fgP i ⊞ FGModuleCat.of QAlg (Fin n →₀ projSubmod i)) ≫
                      biprod.fst = 0 := by simp
                  simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst]; rw [h1]
                  apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
                  intro f; change (Finsupp.mapDomain (Fin.succ : Fin n → Fin (n + 1)) f) 0 = 0
                  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
                · have h1 : biprod.inr ≫ 𝟙 (fgP i ⊞ FGModuleCat.of QAlg (Fin n →₀ projSubmod i)) ≫
                      biprod.snd = 𝟙 _ := by simp
                  simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd]; rw [h1]
                  apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
                  intro f; refine Finsupp.ext fun j =>
                    Finsupp.mapDomain_apply (Fin.succ_injective n) f j
              inv_hom_id := by
                simp only [biprod.lift_desc]
                apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
                intro f; refine Finsupp.ext fun k => Fin.cases ?_ (fun j => ?_) k
                · show (Finsupp.single (0 : Fin (n + 1)) (f 0)) 0 +
                    (Finsupp.mapDomain Fin.succ
                      (Finsupp.equivFunOnFinite.symm fun l : Fin n => f l.succ)) 0 = f 0
                  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
                · show (Finsupp.single (0 : Fin (n + 1)) (f 0)) j.succ +
                    (Finsupp.mapDomain Fin.succ
                      (Finsupp.equivFunOnFinite.symm fun l : Fin n => f l.succ)) j.succ = f j.succ
                  rw [Finsupp.mapDomain_apply (Fin.succ_injective n),
                    Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), zero_add]; rfl }
          exact InThickClosure.of_iso (inThick_biprod (hP i) ih)
            ((biprodModBIso _ _).symm ≪≫ isoB e)
    have := fg_of_finDim (ι →₀ projSubmod i)
    have := fg_of_finDim (Fin (Fintype.card ι) →₀ projSubmod i)
    let eι := Fintype.equivFin ι
    let e : FGModuleCat.of QAlg (Fin (Fintype.card ι) →₀ projSubmod i) ≅
        FGModuleCat.of QAlg (ι →₀ projSubmod i) :=
      InducedCategory.isoMk (Finsupp.domLCongr eι.symm).toModuleIso
    exact InThickClosure.of_iso (hfin (Fintype.card ι)) (isoB e)
  have hprod : ∀ (A B : Type) [AddCommGroup A] [Module QAlg A] [Module ℂ A]
      [IsScalarTower ℂ QAlg A] [FiniteDimensional ℂ A]
      [AddCommGroup B] [Module QAlg B] [Module ℂ B]
      [IsScalarTower ℂ QAlg B] [FiniteDimensional ℂ B],
      InThickClosure R (modB (let _ := fg_of_finDim A; FGModuleCat.of QAlg A)) →
      InThickClosure R (modB (let _ := fg_of_finDim B; FGModuleCat.of QAlg B)) →
      InThickClosure R (modB (let _ := fg_of_finDim (A × B); FGModuleCat.of QAlg (A × B))) := by
    intro A B _ _ _ _ _ _ _ _ _ _ hA hB
    have := fg_of_finDim A; have := fg_of_finDim B; have := fg_of_finDim (A × B)
    let e : FGModuleCat.of QAlg A ⊞ FGModuleCat.of QAlg B ≅ FGModuleCat.of QAlg (A × B) :=
      { hom := biprod.desc
          (InducedCategory.homMk (ModuleCat.ofHom (LinearMap.inl QAlg A B)))
          (InducedCategory.homMk (ModuleCat.ofHom (LinearMap.inr QAlg A B)))
        inv := biprod.lift
          (InducedCategory.homMk (ModuleCat.ofHom (LinearMap.fst QAlg A B)))
          (InducedCategory.homMk (ModuleCat.ofHom (LinearMap.snd QAlg A B)))
        hom_inv_id := by
          apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
            (apply InducedCategory.hom_ext; ext; simp)
        inv_hom_id := by
          simp only [biprod.lift_desc]
          apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
          rintro ⟨a, b⟩; exact Prod.ext (add_zero a) (zero_add b) }
    exact InThickClosure.of_iso (inThick_biprod hA hB) ((biprodModBIso _ _).symm ≪≫ isoB e)
  have hmod : ∀ M : FGModuleCat.{0} QAlg, InThickClosure R (modB M) := fun M => by
    obtain ⟨d0, d1, d2, S, h1, h2, h3, hSE, _, _, _, _⟩ := fgProjRes M
    rw [← h3]
    have hX1 : InThickClosure R (modB S.X₁) := by rw [h1]; exact hprod _ _ (hfs _ 1) (hfs _ 2)
    have hX2 : InThickClosure R (modB S.X₂) := by
      rw [h2]; exact hprod _ _ (hfs _ 0) (hprod _ _ (hfs _ 1) (hfs _ 2))
    exact InThickClosure.cone (sesTriangleB_dist hSE) hX1 hX2
  exact regBounded_generates_aux hmod X

/-- Upper-triangular brick triple lemma: if `End(Xi) = ℂ · 𝟙` (`Xi ≠ 0`) and `Hom(Xi, Xj) = 0` for
`i < j`, then each `Xi` is indecomposable, `X0 ⊞ (X1 ⊞ X2)` is basic, and no `Xi` lies in `add` of
the biproduct of the other two. -/
private structure UpperBrickTriple (X0 X1 X2 : Db) : Prop where
  nz0 : ¬ IsZero X0
  nz1 : ¬ IsZero X1
  nz2 : ¬ IsZero X2
  end0 : ∀ f : X0 ⟶ X0, ∃ c : ℂ, f = c • 𝟙 X0
  end1 : ∀ f : X1 ⟶ X1, ∃ c : ℂ, f = c • 𝟙 X1
  end2 : ∀ f : X2 ⟶ X2, ∃ c : ℂ, f = c • 𝟙 X2
  h01 : ∀ f : X0 ⟶ X1, f = 0
  h02 : ∀ f : X0 ⟶ X2, f = 0
  h12 : ∀ f : X1 ⟶ X2, f = 0

private noncomputable instance dbLinearC : Linear ℂ Db where
  homModule X Y :=
    { smul := fun c f => ObjectProperty.homMk (c • f.hom)
      one_smul := fun f => by ext; exact one_smul ℂ f.hom
      mul_smul := fun c1 c2 f => by ext; exact mul_smul c1 c2 f.hom
      smul_zero := fun c => by ext; exact smul_zero c
      smul_add := fun c f g => by ext; exact smul_add c f.hom g.hom
      add_smul := fun c1 c2 f => by ext; exact add_smul c1 c2 f.hom
      zero_smul := fun f => by ext; exact zero_smul ℂ f.hom }
  smul_comp _ _ _ c f g := by ext; exact Linear.smul_comp _ _ _ c f.hom g.hom
  comp_smul _ _ _ f c g := by ext; exact Linear.comp_smul _ _ _ f.hom c g.hom

private lemma indec_of_scalar_end {X : Db} (hnz : ¬ IsZero X)
    (hend : ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X) : IsIndecomposableObj X := by
  refine ⟨hnz, fun A B ⟨iso⟩ => ?_⟩
  let e : X ⟶ X := iso.hom ≫ biprod.fst ≫ biprod.inl ≫ iso.inv
  have he : e ≫ e = e := by simp [e]
  obtain ⟨c, hc⟩ := hend e
  have hid_ne : (𝟙 X : X ⟶ X) ≠ 0 := fun h => hnz ((Limits.IsZero.iff_id_eq_zero _).mpr h)
  have hceq : (c * c - c) • (𝟙 X : X ⟶ X) = 0 := by
    have he2 : e ≫ e = (c * c) • 𝟙 X := by
      rw [hc, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    rw [sub_smul, ← he2, ← hc, he, sub_self]
  have hc01 : c = 0 ∨ c = 1 := by
    rcases smul_eq_zero.mp hceq with h | h
    · exact (mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination h)).imp id sub_eq_zero.mp
    · exact absurd h hid_ne
  rcases hc01 with rfl | rfl
  · left; refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
    have h0 : e = 0 := by simp [hc]
    simpa [e] using congr_arg (fun f => biprod.inl ≫ iso.inv ≫ f ≫ iso.hom ≫ biprod.fst) h0
  · right; refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
    have h1 : e = 𝟙 X := by simp [hc]
    simpa [e] using (congr_arg (fun f => biprod.inr ≫ iso.inv ≫ f ≫ iso.hom ≫ biprod.snd) h1).symm

private lemma upperBrick_props {X0 X1 X2 : Db} (h : UpperBrickTriple X0 X1 X2) :
    IsIndecomposableObj X0 ∧ IsIndecomposableObj X1 ∧ IsIndecomposableObj X2 ∧
    IsBasicObj (X0 ⊞ (X1 ⊞ X2)) ∧
    ¬ InAdd (X1 ⊞ X2) X0 ∧ ¬ InAdd (X0 ⊞ X2) X1 ∧ ¬ InAdd (X0 ⊞ X1) X2 := by
  have hi0 := indec_of_scalar_end h.nz0 h.end0
  have hi1 := indec_of_scalar_end h.nz1 h.end1
  have hi2 := indec_of_scalar_end h.nz2 h.end2
  have hno_add : ∀ {Y A B : Db}, ¬ IsZero Y →
      (∀ u : Y ⟶ A, u = 0 ∨ ∀ v : A ⟶ Y, v = 0) →
      ((∀ u : Y ⟶ A, u = 0) ∨ (∀ v : A ⟶ Y, v = 0)) →
      ((∀ u : Y ⟶ B, u = 0) ∨ (∀ v : B ⟶ Y, v = 0)) →
      ¬ InAdd (A ⊞ B) Y := by
    intro Y A B hnz _ hA hB ⟨r, R, ⟨iso⟩⟩
    let fM : Fin r → Db := fun _ => A ⊞ B
    let ι : Y ⟶ ⨁ fM := biprod.inl ≫ iso.inv
    let π : (⨁ fM) ⟶ Y := iso.hom ≫ biprod.fst
    have hid : ι ≫ π = 𝟙 Y := by simp [ι, π]
    have hterm : ∀ j : Fin r, ι ≫ biproduct.π fM j ≫ biproduct.ι fM j ≫ π = 0 := fun j => by
      have htot : 𝟙 (A ⊞ B) = biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :=
        (biprod.total).symm
      have h1 : ι ≫ biproduct.π fM j ≫ biproduct.ι fM j ≫ π =
          (ι ≫ biproduct.π fM j) ≫ 𝟙 (A ⊞ B) ≫ (biproduct.ι fM j ≫ π) := by
        dsimp only [fM]; simp only [Category.id_comp, Category.assoc]
      rw [h1, htot, Preadditive.add_comp, Preadditive.comp_add]
      have t1 : (ι ≫ biproduct.π fM j) ≫ (biprod.fst ≫ biprod.inl) ≫ biproduct.ι fM j ≫ π = 0 :=
        hA.elim (fun hu => by
            have h0u : ι ≫ biproduct.π fM j ≫ biprod.fst = 0 := hu _
            have hz : (ι ≫ biproduct.π fM j ≫ biprod.fst) ≫
                (biprod.inl ≫ biproduct.ι fM j ≫ π) = 0 := by rw [h0u, zero_comp]
            simpa only [Category.assoc] using hz)
          (fun hv => by
            have h0v : biprod.inl ≫ biproduct.ι fM j ≫ π = 0 := hv _
            have hz : (ι ≫ biproduct.π fM j ≫ biprod.fst) ≫
                (biprod.inl ≫ biproduct.ι fM j ≫ π) = 0 := by rw [h0v, comp_zero]
            simpa only [Category.assoc] using hz)
      have t2 : (ι ≫ biproduct.π fM j) ≫ (biprod.snd ≫ biprod.inr) ≫ biproduct.ι fM j ≫ π = 0 :=
        hB.elim (fun hu => by
            have h0u : ι ≫ biproduct.π fM j ≫ biprod.snd = 0 := hu _
            have hz : (ι ≫ biproduct.π fM j ≫ biprod.snd) ≫
                (biprod.inr ≫ biproduct.ι fM j ≫ π) = 0 := by rw [h0u, zero_comp]
            simpa only [Category.assoc] using hz)
          (fun hv => by
            have h0v : biprod.inr ≫ biproduct.ι fM j ≫ π = 0 := hv _
            have hz : (ι ≫ biproduct.π fM j ≫ biprod.snd) ≫
                (biprod.inr ≫ biproduct.ι fM j ≫ π) = 0 := by rw [h0v, comp_zero]
            simpa only [Category.assoc] using hz)
      rw [t1, t2, add_zero]
    have h0 : 𝟙 Y = 0 := by
      rw [← hid, ← Category.id_comp π, ← biproduct.total]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, hterm,
        Finset.sum_const_zero]
    exact hnz ((Limits.IsZero.iff_id_eq_zero _).mpr h0)
  have hbasic : IsBasicObj (X0 ⊞ (X1 ⊞ X2)) := by
    let F : Fin 3 → Db := ![X0, X1, X2]
    refine ⟨3, F, fun i => by fin_cases i; exacts [hi0, hi1, hi2], fun i j ⟨e⟩ => ?_, ⟨?_⟩⟩
    · have hno : ∀ {A B : Db}, ¬ IsZero A → (∀ f : A ⟶ B, f = 0) → (A ≅ B) → False :=
        fun {A _} hA h0 e' => hA ((Limits.IsZero.iff_id_eq_zero A).mpr
          (by rw [← e'.hom_inv_id, h0 e'.hom, zero_comp]))
      fin_cases i <;> fin_cases j <;> try rfl
      exacts [False.elim (hno h.nz0 h.h01 e), False.elim (hno h.nz0 h.h02 e),
        False.elim (hno h.nz0 h.h01 e.symm), False.elim (hno h.nz1 h.h12 e),
        False.elim (hno h.nz0 h.h02 e.symm), False.elim (hno h.nz1 h.h12 e.symm)]
    · let gF : ∀ i : Fin 3, X0 ⊞ (X1 ⊞ X2) ⟶ F i :=
        Fin.cases biprod.fst
          (Fin.cases (biprod.snd ≫ biprod.fst)
            (Fin.cases (biprod.snd ≫ biprod.snd) fun i => Fin.elim0 i))
      have hg0 : gF 0 = biprod.fst := rfl
      have hg1 : gF 1 = biprod.snd ≫ biprod.fst := rfl
      have hg2 : gF 2 = biprod.snd ≫ biprod.snd := rfl
      exact
        { hom := biproduct.lift gF
          inv := biprod.lift (biproduct.π F 0) (biprod.lift (biproduct.π F 1) (biproduct.π F 2))
          hom_inv_id := by
            have hp0 : biproduct.lift gF ≫ biproduct.π F 0 = biprod.fst := biproduct.lift_π gF 0
            have hp1 : biproduct.lift gF ≫ biproduct.π F 1 = biprod.snd ≫ biprod.fst := biproduct.lift_π gF 1
            have hp2 : biproduct.lift gF ≫ biproduct.π F 2 = biprod.snd ≫ biprod.snd := biproduct.lift_π gF 2
            let pr : (⨁ F) ⟶ X0 ⊞ (X1 ⊞ X2) :=
              biprod.lift (biproduct.π F 0) (biprod.lift (biproduct.π F 1) (biproduct.π F 2))
            have hpr0 : pr ≫ biprod.fst = biproduct.π F 0 := biprod.lift_fst _ _
            have hpr1 : pr ≫ biprod.snd ≫ biprod.fst = biproduct.π F 1 :=
              (biprod.lift_snd_assoc _ _ _).trans (biprod.lift_fst _ _)
            have hpr2 : pr ≫ biprod.snd ≫ biprod.snd = biproduct.π F 2 :=
              (biprod.lift_snd_assoc _ _ _).trans (biprod.lift_snd _ _)
            apply biprod.hom_ext
            · change (biproduct.lift gF ≫ pr) ≫ biprod.fst = 𝟙 _ ≫ biprod.fst
              rw [Category.assoc, hpr0, Category.id_comp]; exact hp0
            · apply biprod.hom_ext
              · change ((biproduct.lift gF ≫ pr) ≫ biprod.snd) ≫ biprod.fst =
                  (𝟙 _ ≫ biprod.snd) ≫ biprod.fst
                rw [Category.assoc, Category.assoc, hpr1, Category.id_comp]; exact hp1
              · change ((biproduct.lift gF ≫ pr) ≫ biprod.snd) ≫ biprod.snd =
                  (𝟙 _ ≫ biprod.snd) ≫ biprod.snd
                rw [Category.assoc, Category.assoc, hpr2, Category.id_comp]; exact hp2
          inv_hom_id := by
            have hn01 : (0 : Fin 3) ≠ 1 := fun h => absurd (congr_arg Fin.val h) (by norm_num)
            have hn02 : (0 : Fin 3) ≠ 2 := fun h => absurd (congr_arg Fin.val h) (by norm_num)
            have hn12 : (1 : Fin 3) ≠ 2 := fun h => absurd (congr_arg Fin.val h) (by norm_num)
            apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
            have hinv : ∀ k : Fin 3,
                biprod.lift (biproduct.π F 0) (biprod.lift (biproduct.π F 1) (biproduct.π F 2)) ≫
                  gF k = biproduct.π F k := fun k => by
              fin_cases k
              · exact (congr_arg _ hg0).trans (biprod.lift_fst _ _)
              · exact (congr_arg _ hg1).trans ((biprod.lift_snd_assoc _ _ _).trans (biprod.lift_fst _ _))
              · exact (congr_arg _ hg2).trans ((biprod.lift_snd_assoc _ _ _).trans (biprod.lift_snd _ _))
            simp only [Category.assoc, biproduct.lift_π, Category.id_comp]
            exact congr_arg (biproduct.ι F i ≫ ·) (hinv j) }
  exact ⟨hi0, hi1, hi2, hbasic,
    hno_add h.nz0 (fun _ => Or.inl (h.h01 _)) (Or.inl h.h01) (Or.inl h.h02),
    hno_add h.nz1 (fun _ => Or.inr h.h01) (Or.inr h.h01) (Or.inl h.h12),
    hno_add h.nz2 (fun _ => Or.inr h.h02) (Or.inr h.h02) (Or.inr h.h12)⟩

private lemma isBasic_of_iso {U V : Db} (h : IsBasicObj U) (e : U ≅ V) : IsBasicObj V := by
  rcases h with ⟨r, X, hi, hne, ⟨iso⟩⟩
  exact ⟨r, X, hi, hne, ⟨e.symm ≪≫ iso⟩⟩

private lemma isRegularSilting_of_upperMods {M0 M1 M2 : FGModuleCat.{0} QAlg}
    (hreg0 : IsIndecomposableRegular M0) (hreg1 : IsIndecomposableRegular M1)
    (hreg2 : IsIndecomposableRegular M2)
    (hub : UpperBrickTriple (modB M0) (modB M1) (modB M2))
    (hsilt : IsBasicSilting (modB M0 ⊞ (modB M1 ⊞ modB M2))) :
    IsRegularSilting (modB M0 ⊞ (modB M1 ⊞ modB M2)) := by
  refine ⟨hsilt, fun S R ⟨iso⟩ hSi => ?_⟩
  let Tmod : FGModuleCat.{0} QAlg := M0 ⊞ (M1 ⊞ M2)
  let eT : modB Tmod ≅ modB M0 ⊞ (modB M1 ⊞ modB M2) :=
    biprodModBIso M0 (M1 ⊞ M2) ≪≫ biprod.mapIso (Iso.refl _) (biprodModBIso M1 M2)
  let iso' : modB Tmod ≅ S ⊞ R := eT ≪≫ iso
  -- `S` is a direct summand of `modB Tmod`, so `S.obj` is both `IsGE 0` and `IsLE 0`, hence `S ≅ modB N`!
  have : (modB Tmod).obj.IsGE 0 := by
    change ((DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).obj Tmod).IsGE 0
    infer_instance
  have : (modB Tmod).obj.IsLE 0 := by
    change ((DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0).obj Tmod).IsLE 0
    infer_instance
  have hSge : S.obj.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    have hTz : IsZero ((DerivedCategory.homologyFunctor _ i).obj (modB Tmod).obj) :=
      DerivedCategory.isZero_of_isGE _ 0 i hi
    refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
    have hsplit : (biprod.inl ≫ iso'.inv).hom ≫ (iso'.hom ≫ biprod.fst).hom = 𝟙 S.obj := by
      change ((biprod.inl ≫ iso'.inv) ≫ (iso'.hom ≫ biprod.fst)).hom = _; simp
    have := congr_arg ((DerivedCategory.homologyFunctor _ i).map) hsplit
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      hTz.eq_of_tgt ((DerivedCategory.homologyFunctor _ i).map
        (biprod.inl ≫ iso'.inv).hom) 0, zero_comp] at this
    exact this.symm
  have hSle : S.obj.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    have hTz : IsZero ((DerivedCategory.homologyFunctor _ i).obj (modB Tmod).obj) :=
      DerivedCategory.isZero_of_isLE _ 0 i hi
    refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
    have hsplit : (biprod.inl ≫ iso'.inv).hom ≫ (iso'.hom ≫ biprod.fst).hom = 𝟙 S.obj := by
      change ((biprod.inl ≫ iso'.inv) ≫ (iso'.hom ≫ biprod.fst)).hom = _; simp
    have := congr_arg ((DerivedCategory.homologyFunctor _ i).map) hsplit
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      hTz.eq_of_tgt ((DerivedCategory.homologyFunctor _ i).map
        (biprod.inl ≫ iso'.inv).hom) 0, zero_comp] at this
    exact this.symm
  obtain ⟨N, ⟨eSN'⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE S.obj 0
  let eSN : S ≅ modB N := DerivedCategory.TStructure.t.bounded.isoMk eSN'
  -- In `T = modB M0 ⊞ (modB M1 ⊞ modB M2)`, consider the nonzero idempotent `e = q ≫ s`!
  let s : modB N ⟶ modB M0 ⊞ (modB M1 ⊞ modB M2) := eSN.inv ≫ biprod.inl ≫ iso.inv
  let q : modB M0 ⊞ (modB M1 ⊞ modB M2) ⟶ modB N := iso.hom ≫ biprod.fst ≫ eSN.hom
  have hsq : s ≫ q = 𝟙 (modB N) := by simp [s, q]
  let e := q ≫ s
  have he2 : e ≫ e = e := by simp [e, ← Category.assoc, Category.assoc q s, hsq]
  have henz : e ≠ 0 := fun h0 => hSi.1 <| (Limits.IsZero.iff_id_eq_zero _).mpr <| by
    have : 𝟙 (modB N) = 0 := by simpa [e, hsq] using congr_arg (fun f => s ≫ f ≫ q) h0
    simpa using congr_arg (fun f => eSN.hom ≫ f ≫ eSN.inv) this
  let TB : Db := modB M0 ⊞ (modB M1 ⊞ modB M2)
  let i0 : modB M0 ⟶ TB := biprod.inl
  let i1 : modB M1 ⟶ TB := (biprod.inl : modB M1 ⟶ modB M1 ⊞ modB M2) ≫ biprod.inr
  let i2 : modB M2 ⟶ TB := (biprod.inr : modB M2 ⟶ modB M1 ⊞ modB M2) ≫ biprod.inr
  let p0 : TB ⟶ modB M0 := biprod.fst
  let p1 : TB ⟶ modB M1 := biprod.snd ≫ biprod.fst
  let p2 : TB ⟶ modB M2 := biprod.snd ≫ biprod.snd
  have htot : p0 ≫ i0 + p1 ≫ i1 + p2 ≫ i2 = 𝟙 TB := by
    have h12 : (biprod.fst : modB M1 ⊞ modB M2 ⟶ modB M1) ≫ biprod.inl +
        (biprod.snd : modB M1 ⊞ modB M2 ⟶ modB M2) ≫ biprod.inr = 𝟙 _ := biprod.total
    calc p0 ≫ i0 + p1 ≫ i1 + p2 ≫ i2
        = p0 ≫ i0 + biprod.snd ≫ ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            (biprod.inr : modB M1 ⊞ modB M2 ⟶ TB)) := by
          simp only [p1, p2, i1, i2, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
          exact add_assoc _ _ _
      _ = biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr := by
          rw [h12, Category.id_comp]
      _ = 𝟙 TB := biprod.total
  have hdiag : i0 ≫ e ≫ p0 ≠ 0 ∨ i1 ≫ e ≫ p1 ≠ 0 ∨ i2 ≫ e ≫ p2 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨d0, d1, d2⟩
    have he_p0 : i0 ≫ e = 0 := by
      calc i0 ≫ e = (i0 ≫ e) ≫ (p0 ≫ i0 + p1 ≫ i1 + p2 ≫ i2) := by rw [htot, Category.comp_id]
        _ = (i0 ≫ e ≫ p0) ≫ i0 + (i0 ≫ e ≫ p1) ≫ i1 + (i0 ≫ e ≫ p2) ≫ i2 := by
            simp only [Preadditive.comp_add, Category.assoc]
        _ = 0 := by
            rw [d0, hub.h01 (i0 ≫ e ≫ p1), hub.h02 (i0 ≫ e ≫ p2),
              zero_comp, zero_comp, zero_comp, add_zero, add_zero]
    have he_p1 : i1 ≫ e ≫ e = 0 := by
      calc i1 ≫ e ≫ e = ((i1 ≫ e) ≫ (p0 ≫ i0 + p1 ≫ i1 + p2 ≫ i2)) ≫ e := by
            rw [htot, Category.comp_id]; exact (Category.assoc i1 e e).symm
        _ = (i1 ≫ e ≫ p0) ≫ (i0 ≫ e) + (i1 ≫ e ≫ p1) ≫ (i1 ≫ e) +
            (i1 ≫ e ≫ p2) ≫ (i2 ≫ e) := by
            simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        _ = 0 := by
            rw [he_p0, d1, hub.h12 (i1 ≫ e ≫ p2),
              comp_zero, zero_comp, zero_comp, add_zero, add_zero]
    have he3 : e ≫ e ≫ e = 0 := by
      rw [← Category.id_comp (e ≫ e ≫ e), ← htot]
      have h2e3 : i2 ≫ e ≫ e ≫ e = 0 := by
        calc i2 ≫ e ≫ e ≫ e = ((i2 ≫ e) ≫ 𝟙 _) ≫ (e ≫ e) := by simp
          _ = (i2 ≫ e ≫ p0) ≫ (i0 ≫ e) ≫ e + (i2 ≫ e ≫ p1) ≫ (i1 ≫ e ≫ e) +
              (i2 ≫ e ≫ p2) ≫ (i2 ≫ e ≫ e) := by
              rw [← htot]; simp [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
          _ = 0 := by rw [he_p0, he_p1, d2, zero_comp, comp_zero, comp_zero, zero_comp, add_zero,
                        add_zero]
      have h0e3 : i0 ≫ e ≫ e ≫ e = 0 := by rw [← Category.assoc, he_p0, zero_comp]
      have h1e3 : i1 ≫ e ≫ e ≫ e = 0 := by
        rw [show i1 ≫ e ≫ e ≫ e = (i1 ≫ e ≫ e) ≫ e from by simp, he_p1, zero_comp]
      simp [Preadditive.add_comp, Category.assoc, h0e3, h1e3, h2e3]
    rw [he2, he2] at he3; exact henz he3
  have hpick : ∀ (Mk : FGModuleCat.{0} QAlg), IsIndecomposableRegular Mk →
      (∀ f : modB Mk ⟶ modB Mk, ∃ c : ℂ, f = c • 𝟙 (modB Mk)) →
      ∀ (ik : modB Mk ⟶ _) (pk : _ ⟶ modB Mk), ik ≫ e ≫ pk ≠ 0 →
      ∃ (M : FGModuleCat.{0} QAlg) (n : ℤ),
        IsIndecomposableRegular M ∧ Nonempty (S ≅ (modB M)⟦n⟧) := by
    intro Mk hregk hendk ik pk hne
    obtain ⟨c, hc⟩ := hendk (ik ≫ e ≫ pk)
    have hc0 : c ≠ 0 := fun h => hne (by rw [hc, h, zero_smul])
    let u : Mk ⟶ N := (mapBEquiv Mk N).symm (ik ≫ q)
    let v : N ⟶ Mk := (mapBEquiv N Mk).symm (c⁻¹ • (s ≫ pk))
    have huv : u ≫ v = 𝟙 Mk := (mapBEquiv Mk Mk).injective <| by
      change mapB (u ≫ v) = mapB (𝟙 Mk)
      rw [mapB_comp, mapB_id, ← mapBEquiv_apply u, ← mapBEquiv_apply v,
        (mapBEquiv Mk N).apply_symm_apply, (mapBEquiv N Mk).apply_symm_apply, Linear.comp_smul]
      have : (ik ≫ q) ≫ (s ≫ pk) = ik ≫ e ≫ pk := by simp [e]
      rw [this, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    obtain ⟨K, ⟨isoNK⟩⟩ := splitMono_gives_summand u ⟨⟨v, huv⟩⟩
    have hSn : S ≅ modB Mk ⊞ modB K := eSN ≪≫ isoB isoNK ≪≫ biprodModBIso Mk K
    have hMknz : ¬ IsZero (modB Mk) := fun hz => hne (hz.eq_of_src _ _)
    have hKz : IsZero (modB K) := (hSi.2 _ _ ⟨hSn⟩).resolve_left hMknz
    have hSMk : S ≅ modB Mk := hSn ≪≫
      { hom := biprod.fst, inv := biprod.inl
        hom_inv_id := by
          apply biprod.hom_ext'
          · simp
          · exact hKz.eq_of_src _ _
        inv_hom_id := by simp }
    exact ⟨Mk, 0, hregk, ⟨hSMk ≪≫ ((shiftFunctorZero Db ℤ).app (modB Mk)).symm⟩⟩
  rcases hdiag with h0 | h1 | h2
  · exact hpick M0 hreg0 hub.end0 i0 p0 h0
  · exact hpick M1 hreg1 hub.end1 i1 p1 h1
  · exact hpick M2 hreg2 hub.end2 i2 p2 h2

/-- Generic minimal left `add(M1 ⊞ M2)`-approximation criterion for `f : X ⟶ ⨁ (fun _ : Fin r =>
M1)` built from a `ℂ`-basis `b : Fin r → (X ⟶ M1)` when `End(M1) = ℂ · 𝟙` and every `X ⟶ M2`
factors through `f`. -/
private lemma inAdd_biproduct_left (M1 M2 : Db) (r : ℕ) :
    InAdd (M1 ⊞ M2) (⨁ fun _ : Fin r => M1) :=
  ⟨r, ⨁ fun _ : Fin r => M2, ⟨{
    hom := biprod.lift (biproduct.map fun _ => biprod.fst) (biproduct.map fun _ => biprod.snd)
    inv := biproduct.lift fun j =>
      biprod.lift (biprod.fst ≫ biproduct.π _ j) (biprod.snd ≫ biproduct.π _ j)
    hom_inv_id := by
      apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext; intro k
      by_cases h : j = k
      · subst h; apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
      · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [h]
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        (apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j;
         by_cases h : i = j <;> simp [h]) }⟩⟩

private lemma minimalLeftApprox_of_basis {X M1 M2 : Db} {r : ℕ} (b : Fin r → (X ⟶ M1))
    (hli : LinearIndependent ℂ b)
    (hspan : ∀ u : X ⟶ M1, ∃ c : Fin r → ℂ, u = ∑ j, c j • b j)
    (hend1 : ∀ φ : M1 ⟶ M1, ∃ c : ℂ, φ = c • 𝟙 M1)
    (hfac2 : ∀ u : X ⟶ M2, ∃ v : (⨁ fun _ : Fin r => M1) ⟶ M2, biproduct.lift b ≫ v = u) :
    IsMinimalLeftAddApprox (M1 ⊞ M2) (biproduct.lift b) := by
  let E : Db := ⨁ fun _ : Fin r => M1
  let f : X ⟶ E := biproduct.lift b
  have hfac1 : ∀ u : X ⟶ M1, ∃ v : E ⟶ M1, f ≫ v = u := fun u => by
    obtain ⟨c, rfl⟩ := hspan u
    refine ⟨biproduct.desc fun j => c j • 𝟙 M1, ?_⟩
    change biproduct.lift b ≫ biproduct.desc _ = _
    simp [biproduct.lift_desc, Linear.comp_smul]
  have hfacM : ∀ u : X ⟶ M1 ⊞ M2, ∃ v : E ⟶ M1 ⊞ M2, f ≫ v = u := fun u => by
    obtain ⟨v1, hv1⟩ := hfac1 (u ≫ biprod.fst)
    obtain ⟨v2, hv2⟩ := hfac2 (u ≫ biprod.snd)
    exact ⟨biprod.lift v1 v2, by apply biprod.hom_ext <;> simp [f, hv1, hv2]⟩
  refine ⟨inAdd_biproduct_left M1 M2 r, fun E' ⟨k, R, ⟨iso⟩⟩ u => ?_, fun φ hφ => ?_⟩
  · let u' : X ⟶ ⨁ fun _ : Fin k => M1 ⊞ M2 := u ≫ biprod.inl ≫ iso.inv
    have hchoose : ∀ j : Fin k, ∃ vj : E ⟶ M1 ⊞ M2, f ≫ vj = u' ≫ biproduct.π _ j :=
      fun j => hfacM _
    choose vj hvj using hchoose
    refine ⟨biproduct.lift vj ≫ iso.hom ≫ biprod.fst, ?_⟩
    have : f ≫ biproduct.lift vj = u' := by apply biproduct.hom_ext; intro j; simp [hvj]
    rw [← Category.assoc, this]; simp [u']
  · have hφ_id : φ = 𝟙 E := by
      let f1 : Fin r → Db := fun _ => M1
      apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
      have hcol : f ≫ φ ≫ biproduct.π f1 j = b j := by
        rw [← Category.assoc, hφ]; exact biproduct.lift_π b j
      have hc : ∀ k : Fin r, ∃ c : ℂ, biproduct.ι f1 k ≫ φ ≫ biproduct.π f1 j = c • 𝟙 M1 :=
        fun k => hend1 _
      choose c hc using hc
      have hsum : ∑ k : Fin r, c k • b k = b j := by
        rw [← hcol]
        conv_rhs => rw [← Category.comp_id f, ← biproduct.total]
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        refine (Finset.sum_congr rfl fun k _ => ?_).symm
        change f ≫ biproduct.π f1 k ≫ (biproduct.ι f1 k ≫ φ ≫ biproduct.π f1 j) = c k • b k
        rw [hc k, Linear.comp_smul, Category.comp_id, Linear.comp_smul,
          show f ≫ biproduct.π f1 k = b k from biproduct.lift_π b k]
      have hsum' : ∑ k : Fin r, (c k - if k = j then 1 else 0) • b k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hsum, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
      have hci : c i = if i = j then 1 else 0 :=
        sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hsum' i)
      rw [Category.assoc, show biproduct.ι f1 i ≫ φ ≫ biproduct.π f1 j = c i • 𝟙 M1 from hc i,
        hci, Category.comp_id]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hφ_id]; infer_instance

private lemma end_scalar_modB {M : FGModuleCat.{0} QAlg}
    (h1 : Module.finrank ℂ (M ⟶ M) = 1) (hnz : ¬ IsZero M) :
    ¬ IsZero (modB M) ∧ ∀ f : modB M ⟶ modB M, ∃ c : ℂ, f = c • 𝟙 (modB M) := by
  have hbnz : ¬ IsZero (modB M) := fun hz => hnz <| (Limits.IsZero.iff_id_eq_zero _).mpr <|
    (mapBEquiv M M).injective <| by
      rw [mapBEquiv_apply, mapBEquiv_apply, mapB_id, mapB_zero]; exact hz.eq_of_src _ _
  refine ⟨hbnz, fun f => ?_⟩
  let g : M ⟶ M := (mapBEquiv M M).symm f
  have hid_ne : (𝟙 M : M ⟶ M) ≠ 0 := fun h => hnz ((Limits.IsZero.iff_id_eq_zero _).mpr h)
  have htop : Submodule.span ℂ {(𝟙 M : M ⟶ M)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hid_ne, h1])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : g ∈ _)
  refine ⟨c, ?_⟩
  have hfg : f = mapB g := by
    rw [← mapBEquiv_apply]; exact ((mapBEquiv M M).apply_symm_apply f).symm
  rw [hfg, ← hc, ← mapB_id]
  exact ObjectProperty.hom_ext _
    (Functor.map_smul (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0) c (𝟙 M))

private noncomputable abbrev fgPow (M : FGModuleCat.{0} QAlg) (r : ℕ) : FGModuleCat.{0} QAlg :=
  ⨁ fun _ : Fin r => M

private noncomputable def modBPowIso (M : FGModuleCat.{0} QAlg) (r : ℕ) :
    modB (fgPow M r) ≅ ⨁ fun _ : Fin r => modB M :=
  let fM : Fin r → FGModuleCat.{0} QAlg := fun _ => M
  let fB : Fin r → Db := fun _ => modB M
  { hom := biproduct.lift (f := fB) fun j => mapB (biproduct.π fM j)
    inv := biproduct.desc (f := fB) fun j => mapB (biproduct.ι fM j)
    hom_inv_id := by
      simp only [biproduct.lift_desc, ← mapB_comp]
      have hsumB : ∀ (s : Finset (Fin r)) (g : Fin r → ((⨁ fM) ⟶ ⨁ fM)),
          ∑ j ∈ s, mapB (g j) = mapB (∑ j ∈ s, g j) := fun s g =>
        Finset.induction_on s (mapB_zero _ _).symm fun a s ha ih => by
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mapB_add]
      rw [hsumB, biproduct.total, mapB_id]
    inv_hom_id := by
      apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
      simp only [fM, fB, Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π,
        ← mapB_comp, Category.id_comp]
      by_cases h : i = j
      · subst h; rw [biproduct.ι_π_self, mapB_id, biproduct.ι_π_self]
      · rw [biproduct.ι_π_ne fM h, mapB_zero, biproduct.ι_π_ne fB h] }

private lemma dimVec_fgPow (M : FGModuleCat.{0} QAlg) (r : ℕ) :
    dimVec (fgPow M r) =
      ((r : ℤ) * (dimVec M).1, (r : ℤ) * (dimVec M).2.1, (r : ℤ) * (dimVec M).2.2) := by
  induction r with
  | zero =>
      rw [(isZero_iff_dimVec _).mp ((Limits.IsZero.iff_id_eq_zero _).mpr
        (by apply biproduct.hom_ext; intro j; exact Fin.elim0 j))]
      simp
  | succ r ih =>
      let e : fgPow M (r + 1) ≅ M ⊞ fgPow M r := biproductSuccIso M r
      rw [dimVec_of_iso e, dimVec_biprod, ih]
      push_cast; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

private lemma basis_lift_arrow {X M1 M2 Y : FGModuleCat.{0} QAlg} {r : ℕ}
    (b : Fin r → (X ⟶ M1))
    (hb_li : LinearIndependent ℂ b)
    (hb_fr : Module.finrank ℂ (X ⟶ M1) = r)
    (hSE : (ShortComplex.mk (biproduct.lift b) (cokernel.π (biproduct.lift b))
      (cokernel.condition _)).ShortExact)
    (heY : Y = cokernel (biproduct.lift b))
    (hend1 : ∀ φ : modB M1 ⟶ modB M1, ∃ c : ℂ, φ = c • 𝟙 (modB M1))
    (hfac2 : ∀ u : X ⟶ M2, ∃ v : fgPow M1 r ⟶ M2, biproduct.lift b ≫ v = u)
    (hXind : IsIndecomposableObj (modB X))
    (hnoAdd : ¬ InAdd (modB M1 ⊞ modB M2) (modB X))
    {U V : Db}
    (hUsilt : IsBasicSilting U)
    (hUiso : U ≅ modB X ⊞ (modB M1 ⊞ modB M2))
    (hViso : V ≅ modB Y ⊞ (modB M1 ⊞ modB M2))
    (hVbasic : IsBasicObj V)
    (hVpresilt : ∀ n : ℤ, 0 < n → ∀ f : V ⟶ V⟦n⟧, f = 0) :
    SiltingQuiverArrow U V := by
  subst heY
  let bB : Fin r → (modB X ⟶ modB M1) := fun j => mapB (b j)
  have hmapL : IsLinearMap ℂ (mapB (M := X) (N := M1)) :=
    { map_add := fun u v => mapB_add u v
      map_smul := fun c u => ObjectProperty.hom_ext _
        (Functor.map_smul (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0) c u) }
  let mapBLin : (X ⟶ M1) ≃ₗ[ℂ] (modB X ⟶ modB M1) :=
    { mapBEquiv X M1 with map_add' := hmapL.map_add, map_smul' := hmapL.map_smul }
  have hbB_li : LinearIndependent ℂ bB := mapBLin.toLinearMap.linearIndependent_iff
    (LinearMap.ker_eq_bot.mpr mapBLin.injective) |>.mpr hb_li
  have := finDim_hom_fg X M1
  let bas := Module.Basis.mk hb_li (by
    rw [← Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hb_li, Fintype.card_fin, hb_fr])])
  have hspan : ∀ u : modB X ⟶ modB M1, ∃ c : Fin r → ℂ, u = ∑ j, c j • bB j := fun u => by
    let u0 := mapBLin.symm u
    refine ⟨bas.repr u0, ?_⟩
    have := congr_arg mapBLin (bas.sum_repr u0).symm
    rw [mapBLin.apply_symm_apply, map_sum] at this
    exact this.trans (Finset.sum_congr rfl fun j _ => by simp [bas, bB, mapBLin, mapBEquiv])
  let eP := modBPowIso M1 r
  have hf_eq : mapB (biproduct.lift b) ≫ eP.hom = biproduct.lift bB := by
    apply biproduct.hom_ext; intro j; simp [eP, modBPowIso, bB, ← mapB_comp]
  have hfac2B : ∀ u : modB X ⟶ modB M2,
      ∃ v : (⨁ fun _ : Fin r => modB M1) ⟶ modB M2, biproduct.lift bB ≫ v = u := fun u => by
    obtain ⟨v0, hv0⟩ := hfac2 ((mapBEquiv X M2).symm u)
    refine ⟨eP.inv ≫ mapB v0, ?_⟩
    rw [← hf_eq, Category.assoc, Iso.hom_inv_id_assoc, ← mapB_comp, hv0]
    exact (mapBEquiv X M2).apply_symm_apply u
  have happrox := minimalLeftApprox_of_basis bB hbB_li hspan hend1 hfac2B
  -- Distinguished triangle `modB X ⟶ ⨁ modB M1 ⟶ modB Y ⟶ (modB X)⟦1⟧` isomorphic to `sesTriangleB hSE`!
  let TR0 := sesTriangleB hSE
  let TR1 : Triangle Db := Triangle.mk (biproduct.lift bB) (eP.inv ≫ TR0.mor₂) TR0.mor₃
  have hTR1 : TR1 ∈ distTriang Db := by
    refine isomorphic_distinguished TR0 (sesTriangleB_dist hSE) TR1
      (Triangle.isoMk TR1 TR0 (Iso.refl _) eP.symm (Iso.refl _) ?_ ?_ ?_)
    · change biproduct.lift bB ≫ eP.inv = 𝟙 _ ≫ TR0.mor₁
      rw [Category.id_comp, ← hf_eq]
      exact (Category.assoc _ _ _).trans
        ((congr_arg (TR0.mor₁ ≫ ·) eP.hom_inv_id).trans (Category.comp_id _))
    · change (eP.inv ≫ TR0.mor₂) ≫ 𝟙 _ = eP.inv ≫ TR0.mor₂; exact Category.comp_id _
    · change TR0.mor₃ ≫ (shiftFunctor Db (1 : ℤ)).map (𝟙 _) = 𝟙 _ ≫ TR0.mor₃
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  -- `thick(V) = Db` because `thick(U) ⊆ thick(V)`!
  have hVgen : ∀ Z : Db, InThickClosure V Z := fun Z => by
    have hM12 : InThickClosure V (modB M1 ⊞ modB M2) :=
      inThick_summand_right (InThickClosure.of_iso InThickClosure.self hViso)
    have hY : InThickClosure V (modB (cokernel (biproduct.lift b))) :=
      InThickClosure.summand (InThickClosure.of_iso InThickClosure.self hViso)
    have hE : InThickClosure V (⨁ fun _ : Fin r => modB M1) := inThick_inAdd hM12 happrox.1
    have hX : InThickClosure V (modB X) := inThick_of_triangle_1 hTR1 hE hY
    have hU : InThickClosure V U := InThickClosure.of_iso (inThick_biprod hX hM12) hUiso.symm
    exact inThick_trans hU (hUsilt.2.2 Z)
  have hVsilt : IsBasicSilting V := ⟨hVbasic, hVpresilt, hVgen⟩
  exact ⟨hUsilt, hVsilt, modB X, modB M1 ⊞ modB M2, _, _, _, _, _,
    hXind, hnoAdd, ⟨hUiso⟩, happrox, hTR1, ⟨hViso⟩⟩

private lemma ses_of_mono {A B : FGModuleCat.{0} QAlg} (f : A ⟶ B)
    (hinj : Function.Injective f.hom.hom) :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  haveI : Mono f := (forget₂ (FGModuleCat.{0} QAlg) (ModuleCat QAlg)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).mpr hinj)
  { mono_f := this
    epi_g := inferInstance
    exact := ShortComplex.exact_cokernel f }

/-! ### 6. Path 1 (`Λ⟦0⟧ → U₁ → U₂ → T`) and Path 2 (`T' → V₁ → V₂ → Λ⟦1⟧`) -/

private lemma exists_predecessor_regularSilting :
    ∃ (T : Db) (m : ℤ), IsRegularSilting T ∧ IsSiltingPredecessor ((regBoundedObj QAlg)⟦m⟧) T := by
  let _ := hasExt_FG
  have := finDim_hom_fg
  obtain ⟨hdP0, hdP1, hdP2⟩ := dimVec_fgP
  have hPnz : ∀ i : Fin 3, ¬ IsZero (fgP i) := fun i hz => by
    have := (isZero_iff_dimVec (fgP i)).mp hz
    fin_cases i <;> simp [hdP0, hdP1, hdP2] at this
  have hPend : ∀ i : Fin 3, ∀ f : modB (fgP i) ⟶ modB (fgP i), ∃ c : ℂ, f = c • 𝟙 _ := fun i =>
    (end_scalar_modB (by
      rw [LinearEquiv.finrank_eq (homFromP i (fgP i))]
      fin_cases i
      · exact Int.ofNat.inj (congr_arg Prod.fst hdP0)
      · exact Int.ofNat.inj (congr_arg (fun z => z.2.1) hdP1)
      · exact Int.ofNat.inj (congr_arg (fun z => z.2.2) hdP2)) (hPnz i)).2
  have hPbnz : ∀ i : Fin 3, ¬ IsZero (modB (fgP i)) := fun i hz =>
    hPnz i ((Limits.IsZero.iff_id_eq_zero _).mpr ((mapBEquiv _ _).injective
      (by rw [mapBEquiv_apply, mapBEquiv_apply, mapB_id, mapB_zero]; exact hz.eq_of_src _ _)))
  have hPhom0 : ∀ {i j : Fin 3}, i < j → ∀ f : modB (fgP i) ⟶ modB (fgP j), f = 0 :=
    fun hij f => by
      obtain ⟨g, rfl⟩ := (mapBEquiv _ _).surjective f
      rw [mapBEquiv_apply, hom_fgP_zero hij g, mapB_zero]
  -- Helper: from a short exact sequence `0 → fgP i → M^r → Y → 0` built from a `ℂ`-basis of
  -- `Hom(fgP i, M)` where `End(M) = ℂ` and `Ext¹(M, M) = 0` and `Hom(M, fgP i) = Ext¹(M, fgP i) = 0`,
  -- deduce `Hom(Y, M) = 0`, `Ext¹(Y, M) = 0`, `Hom(M, Y) ≅ ℂ^r`, `Ext¹(M, Y) = 0`, `End(Y) = ℂ`,
  -- `Ext¹(Y, Y) = 0`!
  have hstep_hom : ∀ (i : Fin 3) (M : FGModuleCat.{0} QAlg) (r : ℕ) (b : Fin r → (fgP i ⟶ M)),
      0 < r →
      LinearIndependent ℂ b →
      Module.finrank ℂ (fgP i ⟶ M) = r →
      Module.finrank ℂ (M ⟶ M) = 1 →
      ¬ IsZero M →
      (∀ α : Ext M M 1, α = 0) →
      (∀ φ : M ⟶ fgP i, φ = 0) →
      (∀ α : Ext M (fgP i) 1, α = 0) →
      Function.Injective (biproduct.lift b).hom.hom →
      let Y := cokernel (biproduct.lift b)
      (∀ φ : Y ⟶ M, φ = 0) ∧
      (∀ α : Ext Y M 1, α = 0) ∧
      (∀ α : Ext M Y 1, α = 0) ∧
      Module.finrank ℂ (Y ⟶ Y) = 1 ∧
      ¬ IsZero Y ∧
      (∀ α : Ext Y Y 1, α = 0) := by
    intro i M r b hr hbli hbfr hMend hMnz hMext hMP0 hMPext hfinj Y
    have hSE := ses_of_mono (biproduct.lift b) hfinj
    let f := biproduct.lift b
    let q := cokernel.π f
    -- 1. `f* : (M^r ⟶ M) → (fgP i ⟶ M)` is a `ℂ`-linear bijection!
    have hEndM : ∀ φ : M ⟶ M, ∃ c : ℂ, φ = c • 𝟙 M := fun φ => by
      have hid_ne : (𝟙 M : M ⟶ M) ≠ 0 := fun h => hMnz ((Limits.IsZero.iff_id_eq_zero _).mpr h)
      have htop : Submodule.span ℂ {(𝟙 M : M ⟶ M)} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hid_ne, hMend])
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : φ ∈ _)
      exact ⟨c, hc.symm⟩
    have hfstar_inj : ∀ ψ : fgPow M r ⟶ M, f ≫ ψ = 0 → ψ = 0 := fun ψ hψ => by
      have hc : ∀ j : Fin r, ∃ c : ℂ, biproduct.ι _ j ≫ ψ = c • 𝟙 M := fun j => hEndM _
      choose c hc using hc
      have hsum : ∑ j : Fin r, c j • b j = 0 := by
        rw [← hψ]
        conv_rhs => rw [← Category.comp_id f, ← biproduct.total]
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
          biproduct.lift_π_assoc, f]
        exact (Finset.sum_congr rfl fun j _ => by rw [hc j, Linear.comp_smul, Category.comp_id]).symm
      have hc0 := Fintype.linearIndependent_iff.mp hbli c hsum
      apply biproduct.hom_ext'; intro j; rw [hc j, hc0 j, zero_smul, comp_zero]
    have hYM0 : ∀ φ : Y ⟶ M, φ = 0 := fun φ => by
      have : q ≫ φ = 0 := hfstar_inj (q ≫ φ) (by rw [← Category.assoc, cokernel.condition, zero_comp])
      exact (cancel_epi q).mp (by simpa using this)
    have hYMext : ∀ α : Ext Y M 1, α = 0 := fun α => by
      have hMr_ext : ∀ β : Ext (fgPow M r) M 1, β = 0 := fun β => by
        have hzero : ∀ j : Fin r, (Ext.mk₀ (biproduct.ι _ j)).comp β (zero_add 1) = 0 :=
          fun _ => hMext _
        have : (Ext.mk₀ (𝟙 (fgPow M r))).comp β (zero_add 1) = 0 := by
          rw [← biproduct.total, Ext.mk₀_sum, Ext.sum_comp]
          exact Finset.sum_eq_zero fun j _ => by
            rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hzero j, Ext.comp_zero]
        rwa [Ext.mk₀_id_comp] at this
      obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hSE M α (hMr_ext _) (add_zero 1)
      obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
      let bas := Module.Basis.mk hbli (by
        rw [← Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hbli, Fintype.card_fin, hbfr])])
      let ψ : fgPow M r ⟶ M := biproduct.desc fun j => bas.repr u j • 𝟙 M
      have hu : f ≫ ψ = u := by
        simp only [f, ψ, biproduct.lift_desc, Linear.comp_smul, Category.comp_id]
        simpa [bas] using bas.sum_repr u
      rw [← hβ, ← hu, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
        hSE.extClass_comp, Ext.zero_comp]
    -- 2. `Ext¹(M, Y) = 0` and `(M ⟶ M^r) ≃ (M ⟶ Y)` via `(· ≫ q)`!
    have hMYext : ∀ α : Ext M Y 1, α = 0 := fun α => by
      have h2 : α.comp hSE.extClass (show 1 + 1 = 2 from rfl) = 0 := ext_eq_zero_ge_two M _ 0 _
      obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₃ M hSE α rfl h2
      have hβ0 : β = 0 := by
        have : β.comp (Ext.mk₀ (𝟙 (fgPow M r))) (add_zero 1) = 0 := by
          rw [← biproduct.total, Ext.mk₀_sum, Ext.comp_sum]
          exact Finset.sum_eq_zero fun j _ => by
            rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
              hMext (β.comp (Ext.mk₀ (biproduct.π _ j)) (add_zero 1)), Ext.zero_comp]
        rwa [Ext.comp_mk₀_id] at this
      rw [hβ0, Ext.zero_comp] at hβ; exact hβ.symm
    have hqpost_bij : Function.Bijective (fun φ : M ⟶ fgPow M r => φ ≫ q) := by
      refine ⟨fun φ1 φ2 h => sub_eq_zero.mp ?_, fun ψ => ?_⟩
      · have h0 : (φ1 - φ2) ≫ q = 0 := by rw [Preadditive.sub_comp, sub_eq_zero]; exact h
        have := hSE.mono_f
        let w := hSE.exact.lift (φ1 - φ2) h0
        have hw : w ≫ f = φ1 - φ2 := hSE.exact.lift_f (φ1 - φ2) h0
        rw [hMP0 w, zero_comp] at hw; exact hw.symm
      · have hc0 : (Ext.mk₀ ψ).comp hSE.extClass (zero_add 1) = 0 := hMPext _
        obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₃ M hSE (Ext.mk₀ ψ) (zero_add 1) hc0
        obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
        exact ⟨φ, (Ext.mk₀_bijective (X := _) (Y := _)).1 (by rw [← Ext.mk₀_comp_mk₀]; exact hβ)⟩
    -- 3. Every `φ : Y ⟶ Y` is a scalar multiple of `𝟙 Y`!
    have hEndY : ∀ φ : Y ⟶ Y, ∃ c : ℂ, φ = c • 𝟙 Y := fun φ => by
      -- For each `j : Fin r`, lift `biproduct.ι j ≫ q ≫ φ : M ⟶ Y` to `∑_l A_{j,l} ι_l : M ⟶ M^r`!
      have hlift : ∀ j : Fin r, ∃ g : M ⟶ fgPow M r, g ≫ q = biproduct.ι _ j ≫ q ≫ φ :=
        fun j => hqpost_bij.2 _
      choose g hg using hlift
      let A : fgPow M r ⟶ fgPow M r := biproduct.desc g
      have hAq : A ≫ q = q ≫ φ := by apply biproduct.hom_ext'; intro j; simp [A, hg]
      have hfAq : (f ≫ A) ≫ q = 0 := by rw [Category.assoc, hAq, ← Category.assoc,
        cokernel.condition, zero_comp]
      have := hSE.mono_f
      let α := hSE.exact.lift (f ≫ A) hfAq
      have hα : α ≫ f = f ≫ A := hSE.exact.lift_f (f ≫ A) hfAq
      obtain ⟨c, hc⟩ := end_scalar_fgP i α
      have hAc : A = c • 𝟙 (fgPow M r) := by
        apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext; intro k
        have hcol : f ≫ (A - c • 𝟙 _) ≫ biproduct.π _ k = 0 := by
          rw [← Category.assoc, Preadditive.comp_sub, ← hα, hc, Linear.smul_comp,
            Linear.comp_smul, Category.id_comp, Category.comp_id, sub_self, zero_comp]
        have hk0 := hfstar_inj ((A - c • 𝟙 _) ≫ biproduct.π _ k) hcol
        have hsub : biproduct.ι _ j ≫ (A - c • 𝟙 _) ≫ biproduct.π _ k = 0 := by
          rw [hk0, comp_zero]
        rw [Preadditive.sub_comp, Preadditive.comp_sub, sub_eq_zero] at hsub
        exact hsub
      refine ⟨c, (cancel_epi q).mp ?_⟩
      rw [← hAq, hAc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
    have hYnz : ¬ IsZero Y := fun hz => by
      -- `f ≫ q = 0` with `Y = 0` means `f` is epi, so `dimVec (fgPow M r) = dimVec (fgP i)`,
      -- impossible since `End(Y) = 0` would force `c = 0` in `A = c • 𝟙` for `A = 𝟙`:
      have hq0 : q = 0 := hz.eq_of_tgt _ _
      have := hSE.mono_f
      have h1q : 𝟙 (fgPow M r) ≫ q = 0 := by rw [Category.id_comp, hq0]
      let α := hSE.exact.lift (𝟙 (fgPow M r)) h1q
      have hα : α ≫ f = 𝟙 (fgPow M r) := hSE.exact.lift_f (𝟙 (fgPow M r)) h1q
      have h0 : biproduct.ι (fun _ : Fin r => M) ⟨0, hr⟩ = 0 := by
        rw [← Category.comp_id (biproduct.ι _ _), ← hα, ← Category.assoc,
          show biproduct.ι (fun _ : Fin r => M) ⟨0, hr⟩ ≫ α = 0 from hMP0 _, zero_comp]
      exact hMnz ((Limits.IsZero.iff_id_eq_zero _).mpr
        (by simpa [biproduct.ι_π] using congr_arg (· ≫ biproduct.π _ ⟨0, hr⟩) h0))
    have hYend1 : Module.finrank ℂ (Y ⟶ Y) = 1 := by
      have hid_ne : (𝟙 Y : Y ⟶ Y) ≠ 0 := fun h => hYnz ((Limits.IsZero.iff_id_eq_zero _).mpr h)
      have htop : Submodule.span ℂ {(𝟙 Y : Y ⟶ Y)} = ⊤ :=
        top_unique fun φ _ => by
          obtain ⟨c, rfl⟩ := hEndY φ; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
      rw [← finrank_top, ← htop, finrank_span_singleton hid_ne]
    -- 4. `Ext¹(Y, Y) = 0` by the Euler form!
    have hYYext : ∀ α : Ext Y Y 1, α = 0 := ext1_zero_of_euler <| by
      rw [hYend1]; push_cast
      obtain ⟨d1, d2, d3⟩ := dimVec_add_of_shortExact hSE
      have hdp0 := dimVec_fgPow M r; change (dimVec (fgPow M r)).1 = _ at d1; change (dimVec (fgPow M r)).2.1 = _ at d2; change (dimVec (fgPow M r)).2.2 = _ at d3; rw [hdp0] at d1 d2 d3
      have heuM : eulerForm (dimVec M) (dimVec M) = 1 := by
        obtain ⟨_, he⟩ := ext1_coker_and_euler M M
        have h0 : Module.finrank ℂ (Ext M M 1) = 0 :=
          haveI : Subsingleton (Ext M M 1) := ⟨fun a b => (hMext a).trans (hMext b).symm⟩
          Module.finrank_zero_of_subsingleton
        rw [hMend, h0] at he; simpa using he.symm
      have heuMP : eulerForm (dimVec M) (dimVec (fgP i)) = 0 := by
        obtain ⟨_, he⟩ := ext1_coker_and_euler M (fgP i)
        have h0a : Module.finrank ℂ (M ⟶ fgP i) = 0 :=
          haveI : Subsingleton (M ⟶ fgP i) := ⟨fun a b => (hMP0 a).trans (hMP0 b).symm⟩
          Module.finrank_zero_of_subsingleton
        have h0b : Module.finrank ℂ (Ext M (fgP i) 1) = 0 :=
          haveI : Subsingleton (Ext M (fgP i) 1) := ⟨fun a b => (hMPext a).trans (hMPext b).symm⟩
          Module.finrank_zero_of_subsingleton
        rw [h0a, h0b] at he; simpa using he.symm
      have heuPM : eulerForm (dimVec (fgP i)) (dimVec M) = r := by
        obtain ⟨_, he⟩ := ext1_coker_and_euler (fgP i) M
        have h0b : Module.finrank ℂ (Ext (fgP i) M 1) = 0 :=
          haveI : Subsingleton (Ext (fgP i) M 1) :=
            ⟨fun a b => (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩
          Module.finrank_zero_of_subsingleton
        rw [hbfr, h0b] at he; simpa using he.symm
      have heuPP : eulerForm (dimVec (fgP i)) (dimVec (fgP i)) = 1 := by
        fin_cases i <;> simp [eulerForm, hdP0, hdP1, hdP2]
      have hbi : eulerForm (dimVec Y) (dimVec Y) =
          (r : ℤ) ^ 2 * eulerForm (dimVec M) (dimVec M) -
          (r : ℤ) * eulerForm (dimVec M) (dimVec (fgP i)) -
          (r : ℤ) * eulerForm (dimVec (fgP i)) (dimVec M) +
          eulerForm (dimVec (fgP i)) (dimVec (fgP i)) := by
        have hY1 : (dimVec Y).1 = r * (dimVec M).1 - (dimVec (fgP i)).1 := by linarith
        have hY2 : (dimVec Y).2.1 = r * (dimVec M).2.1 - (dimVec (fgP i)).2.1 := by linarith
        have hY3 : (dimVec Y).2.2 = r * (dimVec M).2.2 - (dimVec (fgP i)).2.2 := by linarith
        simp only [eulerForm, hY1, hY2, hY3]; ring
      rw [hbi, heuM, heuMP, heuPM, heuPP]; ring
    exact ⟨hYM0, hYMext, hMYext, hYend1, hYnz, hYYext⟩
  -- Helper: injectivity of `biproduct.lift b : fgP i ⟶ M^r` when `b` is a `ℂ`-basis of `Hom(fgP i, M)`!
  -- Step 1: `b1 : Fin 2 → (fgP 1 ⟶ fgP 0)` given by `pMulA 0, pMulA 1`!
  let b1 : Fin 2 → (fgP 1 ⟶ fgP 0) := fun s => InducedCategory.homMk (ModuleCat.ofHom (pMulA s))
  have hb1_fr : Module.finrank ℂ (fgP 1 ⟶ fgP 0) = 2 := by
    rw [LinearEquiv.finrank_eq (homFromP 1 (fgP 0))]
    exact Int.ofNat.inj (congr_arg (fun z => z.2.1) hdP0)
  have hb1_li : LinearIndependent ℂ b1 := by
    rw [Fintype.linearIndependent_iff]; intro c hc s
    have h := congr_arg (fun z : projSubmod 0 => z.1 (.a s))
      (ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hc) (pIdem 1))
    rw [Fin.sum_univ_two] at h
    change (algebraMap ℂ QAlg (c 0) * (pMulA 0 (pIdem 1)).1 +
      algebraMap ℂ QAlg (c 1) * (pMulA 1 (pIdem 1)).1) (.a s) = 0 at h
    simp only [qadd_def, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul,
      qsmul_def] at h
    fin_cases s <;> simpa [pMulA, pIdem, idemPath, qmul_def, qmul, qbasis_apply] using h
  have hb1_inj : Function.Injective (biproduct.lift b1).hom.hom := by
    rw [injective_iff_map_eq_zero]; intro r hr
    have h0 : pMulA 0 r = 0 := ConcreteCategory.congr_hom
      (show (biproduct.lift b1 ≫ biproduct.π _ 0) = b1 0 from biproduct.lift_π b1 0) r |> fun h => by
      change (biproduct.π (fun _ : Fin 2 => fgP 0) 0).hom.hom ((biproduct.lift b1).hom.hom r) = _ at h
      rw [hr, map_zero] at h; exact h.symm
    obtain ⟨he0, he2, ha, hba⟩ := (mem_proj1 r.1).mp r.2
    apply Subtype.ext; refine qAlg_ext fun p => ?_
    cases p with
    | e0 => exact he0
    | e1 =>
        change r.1 .e1 = 0
        have h1 : (pMulA 0 r).1 (.a 0) = 0 := congr_arg (fun z : projSubmod 0 => z.1 (.a 0)) h0
        simpa [pMulA, qmul_def, qmul, qbasis_apply] using h1
    | e2 => exact he2
    | a s => exact ha s
    | b t =>
        change r.1 (.b t) = 0
        have h1 : (pMulA 0 r).1 (.ba t 0) = 0 := congr_arg (fun z : projSubmod 0 => z.1 (.ba t 0)) h0
        simpa [pMulA, qmul_def, qmul, qbasis_apply] using h1
    | ba t s => exact hba t s
  let Y2 : FGModuleCat.{0} QAlg := cokernel (biproduct.lift b1)
  have hSE1 := ses_of_mono (biproduct.lift b1) hb1_inj
  have hdY2 : dimVec Y2 = (2, 3, 6) := by
    obtain ⟨d1, d2, d3⟩ := dimVec_add_of_shortExact hSE1
    have hdp := dimVec_fgPow (fgP 0) 2
    change (dimVec (fgPow (fgP 0) 2)).1 = _ at d1
    change (dimVec (fgPow (fgP 0) 2)).2.1 = _ at d2
    change (dimVec (fgPow (fgP 0) 2)).2.2 = _ at d3
    rw [hdp, hdP0, hdP1] at d1 d2 d3
    exact Prod.ext (by dsimp at d1; linarith)
      (Prod.ext (by dsimp at d2; linarith) (by dsimp at d3; linarith))
  obtain ⟨hY2P0, hY2P0e, hP0Y2e, hY2end, hY2nz, hY2ext⟩ := hstep_hom 1 (fgP 0) 2 b1 (by omega)
    hb1_li hb1_fr (by
      rw [LinearEquiv.finrank_eq (homFromP 0 (fgP 0))]
      exact Int.ofNat.inj (congr_arg Prod.fst hdP0))
    (hPnz 0) (fun _ => Ext.eq_zero_of_projective _)
    (hom_fgP_zero (by omega)) (fun _ => Ext.eq_zero_of_projective _) hb1_inj
  have hY2P2 : ∀ φ : Y2 ⟶ fgP 2, φ = 0 := fun φ => (cancel_epi (cokernel.π (biproduct.lift b1))).mp <| by
    rw [comp_zero]; apply biproduct.hom_ext'; intro j; exact hom_fgP_zero (Fin.mk_lt_mk.mpr (by norm_num)) _
  have hY2P2e : ∀ α : Ext Y2 (fgP 2) 1, α = 0 := ext1_zero_of_euler <| by
    have : Subsingleton (Y2 ⟶ fgP 2) := ⟨fun a b => (hY2P2 a).trans (hY2P2 b).symm⟩
    simp [Module.finrank_zero_of_subsingleton, eulerForm, hdY2, hdP2]
  -- Step 2: `b2 : Fin 2 → (fgP 0 ⟶ Y2)` given by the two biproduct inclusions composed with `π₁`!
  let b2 : Fin 2 → (fgP 0 ⟶ Y2) := fun j => biproduct.ι (fun _ : Fin 2 => fgP 0) j ≫ cokernel.π (biproduct.lift b1)
  have hb2_fr : Module.finrank ℂ (fgP 0 ⟶ Y2) = 2 := by
    rw [LinearEquiv.finrank_eq (homFromP 0 Y2)]
    exact Int.ofNat.inj (congr_arg Prod.fst hdY2)
  have hb2_li : LinearIndependent ℂ b2 := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : (∑ j : Fin 2, c j • biproduct.ι (fun _ : Fin 2 => fgP 0) j) ≫
        cokernel.π (biproduct.lift b1) = 0 := by
      simpa [b2, Preadditive.sum_comp, Linear.smul_comp] using hc
    have := hSE1.mono_f; have hw := hSE1.exact.lift_f _ h0
    rw [hom_fgP_zero (Fin.mk_lt_mk.mpr (by norm_num)) (hSE1.exact.lift _ h0), zero_comp] at hw
    intro k
    have := congr_arg (· ≫ biproduct.π (fun _ : Fin 2 => fgP 0) k) hw.symm
    simp only [Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_π, zero_comp] at this
    have hk : c k • (𝟙 (fgP 0) : fgP 0 ⟶ fgP 0) = 0 := by
      fin_cases k <;> simpa [Fin.sum_univ_two] using this
    exact (smul_eq_zero.mp hk).resolve_right fun h => hPnz 0 ((Limits.IsZero.iff_id_eq_zero _).mpr h)
  have hb2_inj : Function.Injective (biproduct.lift b2).hom.hom := by
    rw [injective_iff_map_eq_zero]; intro r hr
    -- `b2 j r = π₁ (ι_j r) = 0` means `ι_j r = b1(u_j)` for `u_j ∈ fgP 1`!
    have hlift : ∀ j : Fin 2, ∃ u : projSubmod 1, (biproduct.lift b1).hom.hom u =
        (biproduct.ι (fun _ : Fin 2 => fgP 0) j).hom.hom r := fun j => by
      have hj : (b2 j).hom.hom r = 0 := by
        have := ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom (biproduct.lift_π b2 j)) r
        change (biproduct.π (fun _ : Fin 2 => Y2) j).hom.hom ((biproduct.lift b2).hom.hom r) = _ at this
        rw [hr, map_zero] at this; exact this.symm
      obtain ⟨_, _, hrg⟩ := (fg_shortExact_iff _).mp hSE1
      have hker : (biproduct.ι (fun _ : Fin 2 => fgP 0) j).hom.hom r ∈
          LinearMap.ker (cokernel.π (biproduct.lift b1)).hom.hom := hj
      rwa [← hrg] at hker
    obtain ⟨u0, hu0⟩ := hlift 0
    -- Project `hu0` to the two summands `0` and `1`: `pMulA 0 u0 = r` and `pMulA 1 u0 = 0`!
    have hp1 : pMulA 1 u0 = 0 := by
      have := congr_arg (biproduct.π (fun _ : Fin 2 => fgP 0) 1).hom.hom hu0
      have hrhs : (biproduct.π (fun _ : Fin 2 => fgP 0) 1).hom.hom
          ((biproduct.ι (fun _ : Fin 2 => fgP 0) 0).hom.hom r) = 0 :=
        ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom
          (biproduct.ι_π_ne (fun _ : Fin 2 => fgP 0) Fin.zero_ne_one)) r
      have hlhs : (biproduct.π (fun _ : Fin 2 => fgP 0) 1).hom.hom
          ((biproduct.lift b1).hom.hom u0) = pMulA 1 u0 :=
        ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom (biproduct.lift_π b1 1)) u0
      rw [hlhs, hrhs] at this; exact this
    have hu0_zero : u0 = 0 := by
      obtain ⟨he0, he2, ha, hba⟩ := (mem_proj1 u0.1).mp u0.2
      apply Subtype.ext; refine qAlg_ext fun p => ?_
      cases p with
      | e0 => exact he0
      | e1 =>
          change u0.1 .e1 = 0
          simpa [pMulA, qmul_def, qmul, qbasis_apply, qzero_def] using
            congr_arg (fun z : projSubmod 0 => z.1 (.a 1)) hp1
      | e2 => exact he2
      | a s => exact ha s
      | b t =>
          change u0.1 (.b t) = 0
          simpa [pMulA, qmul_def, qmul, qbasis_apply, qzero_def] using
            congr_arg (fun z : projSubmod 0 => z.1 (.ba t 1)) hp1
      | ba t s => exact hba t s
    have hp0 : pMulA 0 u0 = r := by
      have := congr_arg (biproduct.π (fun _ : Fin 2 => fgP 0) 0).hom.hom hu0
      have hrhs : (biproduct.π (fun _ : Fin 2 => fgP 0) 0).hom.hom
          ((biproduct.ι (fun _ : Fin 2 => fgP 0) 0).hom.hom r) = r :=
        ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom
          (biproduct.ι_π_self (fun _ : Fin 2 => fgP 0) 0)) r
      have hlhs : (biproduct.π (fun _ : Fin 2 => fgP 0) 0).hom.hom
          ((biproduct.lift b1).hom.hom u0) = pMulA 0 u0 :=
        ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom (biproduct.lift_π b1 0)) u0
      rwa [hlhs, hrhs] at this
    rw [← hp0, hu0_zero]; exact map_zero (pMulA 0)
  let Y1 : FGModuleCat.{0} QAlg := cokernel (biproduct.lift b2)
  have hSE2 := ses_of_mono (biproduct.lift b2) hb2_inj
  have hdY1 : dimVec Y1 = (3, 4, 8) := by
    obtain ⟨d1, d2, d3⟩ := dimVec_add_of_shortExact hSE2
    have hdp_ := dimVec_fgPow Y2 2; change (dimVec (fgPow Y2 2)).1 = _ at d1; change (dimVec (fgPow Y2 2)).2.1 = _ at d2; change (dimVec (fgPow Y2 2)).2.2 = _ at d3; rw [hdp_, hdY2, hdP0] at d1 d2 d3
    exact Prod.ext (by dsimp at d1; linarith)
      (Prod.ext (by dsimp at d2; linarith) (by dsimp at d3; linarith))
  obtain ⟨hY1Y2, hY1Y2e, hY2Y1e, hY1end, hY1nz, hY1ext⟩ := hstep_hom 0 Y2 2 b2 (by omega)
    hb2_li hb2_fr hY2end hY2nz hY2ext hY2P0 hY2P0e hb2_inj
  have hY1P2 : ∀ φ : Y1 ⟶ fgP 2, φ = 0 := fun φ => (cancel_epi (cokernel.π (biproduct.lift b2))).mp <| by
    rw [comp_zero]; apply biproduct.hom_ext'; intro j; rw [comp_zero]; exact hY2P2 _
  have hY1P2e : ∀ α : Ext Y1 (fgP 2) 1, α = 0 := ext1_zero_of_euler <| by
    have : Subsingleton (Y1 ⟶ fgP 2) := ⟨fun a b => (hY1P2 a).trans (hY1P2 b).symm⟩
    simp [Module.finrank_zero_of_subsingleton, eulerForm, hdY1, hdP2]
  -- Step 3: `b3 : Fin 6 → (fgP 2 ⟶ Y2)` = any `ℂ`-basis of `fgP 2 ⟶ Y2` (finrank 6)!
  have hb3_fr : Module.finrank ℂ (fgP 2 ⟶ Y2) = 6 := by
    rw [LinearEquiv.finrank_eq (homFromP 2 Y2)]
    exact Int.ofNat.inj (congr_arg (fun z => z.2.2) hdY2)
  let b3 : Fin 6 → (fgP 2 ⟶ Y2) := (Module.finBasisOfFinrankEq ℂ (fgP 2 ⟶ Y2) hb3_fr)
  have hb3_li : LinearIndependent ℂ b3 := (Module.finBasisOfFinrankEq ℂ (fgP 2 ⟶ Y2) hb3_fr).linearIndependent
  have hb3_inj : Function.Injective (biproduct.lift b3).hom.hom := by
    rw [injective_iff_map_eq_zero]; intro r hr
    obtain ⟨h0, h1, ha, hb, hba⟩ := (mem_proj2 r.1).mp r.2
    have hr_eq : (r : projSubmod 2) = r.1 .e2 • pIdem 2 := Subtype.ext <| qAlg_ext fun p => by
      change r.1 p = r.1 .e2 * qbasis (idemPath 2) p
      cases p <;> simp [idemPath, qbasis_apply, h0, h1, ha, hb, hba]
    have hb0_ne : b3 0 ≠ 0 := hb3_li.ne_zero 0
    have h0val : (b3 0).hom.hom r = 0 := by
      have := ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom (biproduct.lift_π b3 0)) r
      change (biproduct.π (fun _ : Fin 6 => Y2) 0).hom.hom ((biproduct.lift b3).hom.hom r) = _ at this
      rw [hr, map_zero] at this; exact this.symm
    have hre2 : r.1 .e2 = 0 := by
      have hsc : (b3 0).hom.hom r = r.1 .e2 • (b3 0).hom.hom (pIdem 2) := by
        have h1 : (r : projSubmod 2) = algebraMap ℂ QAlg (r.1 .e2) • pIdem 2 := by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]; exact hr_eq
        exact (congr_arg (b3 0).hom.hom h1).trans (hom_cLinear (b3 0) (r.1 .e2) (pIdem 2))
      rw [hsc] at h0val
      let _ := fgCMod Y2
      rcases smul_eq_zero.mp h0val with h | h
      · exact h
      · exact absurd ((homFromP 2 Y2).injective (by rw [map_zero]; exact Subtype.ext h)) hb0_ne
    exact hr_eq.trans (by rw [hre2]; exact zero_smul ℂ (pIdem 2))
  let Y3 : FGModuleCat.{0} QAlg := cokernel (biproduct.lift b3)
  have hSE3 := ses_of_mono (biproduct.lift b3) hb3_inj
  have hdY3 : dimVec Y3 = (12, 18, 35) := by
    obtain ⟨d1, d2, d3⟩ := dimVec_add_of_shortExact hSE3
    have hdp_ := dimVec_fgPow Y2 6; change (dimVec (fgPow Y2 6)).1 = _ at d1; change (dimVec (fgPow Y2 6)).2.1 = _ at d2; change (dimVec (fgPow Y2 6)).2.2 = _ at d3; rw [hdp_, hdY2, hdP2] at d1 d2 d3
    exact Prod.ext (by dsimp at d1; linarith)
      (Prod.ext (by dsimp at d2; linarith) (by dsimp at d3; linarith))
  obtain ⟨hY3Y2, hY3Y2e, hY2Y3e, hY3end, hY3nz, hY3ext⟩ := hstep_hom 2 Y2 6 b3 (by omega)
    hb3_li hb3_fr hY2end hY2nz hY2ext hY2P2 hY2P2e hb3_inj
  -- Cross Homs & Exts between `Y1` and `Y3`!
  have hY1Y3 : ∀ φ : Y1 ⟶ Y3, φ = 0 := fun φ => by
    have hc0 : (Ext.mk₀ φ).comp hSE3.extClass (zero_add 1) = 0 := hY1P2e _
    obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₃ Y1 hSE3 (Ext.mk₀ φ) (zero_add 1) hc0
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
    have hg0 : g = 0 := by apply biproduct.hom_ext; intro j; rw [zero_comp]; exact hY1Y2 _
    exact (Ext.mk₀_bijective (X := _) (Y := _)).1 (by rw [← hβ, hg0, Ext.mk₀_zero, Ext.zero_comp]; exact (Ext.mk₀_zero _ _).symm)
  have hY1Y3e : ∀ α : Ext Y1 Y3 1, α = 0 := ext1_zero_of_euler <| by
    have : Subsingleton (Y1 ⟶ Y3) := ⟨fun a b => (hY1Y3 a).trans (hY1Y3 b).symm⟩
    simp [Module.finrank_zero_of_subsingleton, eulerForm, hdY1, hdY3]
  have hfac_P2_Y1 : ∀ u : fgP 2 ⟶ Y1, ∃ v : fgPow Y2 6 ⟶ Y1, biproduct.lift b3 ≫ v = u := fun u => by
    have hc0 : (Ext.mk₀ u).comp hSE2.extClass (zero_add 1) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₃ (fgP 2) hSE2 (Ext.mk₀ u) (zero_add 1) hc0
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
    have hu_eq : u = g ≫ cokernel.π (biproduct.lift b2) :=
      (Ext.mk₀_bijective (X := _) (Y := _)).1 (by rw [← Ext.mk₀_comp_mk₀]; exact hβ.symm)
    let bas3 := Module.finBasisOfFinrankEq ℂ (fgP 2 ⟶ Y2) hb3_fr
    let lift1 : ∀ k : Fin 2, fgPow Y2 6 ⟶ Y2 := fun k =>
      biproduct.desc fun j => bas3.repr (g ≫ biproduct.π (fun _ : Fin 2 => Y2) k) j • 𝟙 Y2
    refine ⟨(biproduct.lift lift1) ≫ cokernel.π (biproduct.lift b2), ?_⟩
    rw [hu_eq, ← Category.assoc]; congr 1
    apply biproduct.hom_ext; intro k
    simp only [Category.assoc, biproduct.lift_π, lift1, biproduct.lift_desc,
      Linear.comp_smul, Category.comp_id]
    exact bas3.sum_repr (g ≫ biproduct.π (fun _ : Fin 2 => Y2) k)
  have hY3Y1e : ∀ α : Ext Y3 Y1 1, α = 0 := fun α => by
    have h0 : (Ext.mk₀ (cokernel.π (biproduct.lift b3))).comp α (zero_add 1) = 0 := by
      have : (Ext.mk₀ (𝟙 (fgPow Y2 6))).comp
          ((Ext.mk₀ (cokernel.π (biproduct.lift b3))).comp α (zero_add 1)) (zero_add 1) = 0 := by
        rw [← biproduct.total, Ext.mk₀_sum, Ext.sum_comp]
        exact Finset.sum_eq_zero fun j _ => by
          rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
            hY2Y1e ((Ext.mk₀ _).comp _ (zero_add 1)), Ext.comp_zero]
      rwa [Ext.mk₀_id_comp] at this
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hSE3 Y1 α h0 (add_zero 1)
    obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
    obtain ⟨v, rfl⟩ := hfac_P2_Y1 u
    rw [← hβ, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      hSE3.extClass_comp, Ext.zero_comp]
  -- Upper-brick triples for `U0, U1, U2, T`!
  obtain ⟨hY1bnz, hY1bend⟩ := end_scalar_modB hY1end hY1nz
  obtain ⟨hY2bnz, hY2bend⟩ := end_scalar_modB hY2end hY2nz
  obtain ⟨hY3bnz, hY3bend⟩ := end_scalar_modB hY3end hY3nz
  have hzeroB : ∀ {A B : FGModuleCat.{0} QAlg}, (∀ φ : A ⟶ B, φ = 0) → ∀ f : modB A ⟶ modB B, f = 0 :=
    fun h f => by obtain ⟨g, rfl⟩ := (mapBEquiv _ _).surjective f; rw [h g, mapBEquiv_apply, mapB_zero]
  have hub0 : UpperBrickTriple (modB (fgP 0)) (modB (fgP 1)) (modB (fgP 2)) :=
    ⟨hPbnz 0, hPbnz 1, hPbnz 2, hPend 0, hPend 1, hPend 2,
      hPhom0 (by omega), hPhom0 (by omega), hPhom0 (by omega)⟩
  have hub1 : UpperBrickTriple (modB Y2) (modB (fgP 0)) (modB (fgP 2)) :=
    ⟨hY2bnz, hPbnz 0, hPbnz 2, hY2bend, hPend 0, hPend 2,
      hzeroB hY2P0, hzeroB hY2P2, hPhom0 (by omega)⟩
  have hub2 : UpperBrickTriple (modB Y1) (modB Y2) (modB (fgP 2)) :=
    ⟨hY1bnz, hY2bnz, hPbnz 2, hY1bend, hY2bend, hPend 2,
      hzeroB hY1Y2, hzeroB hY1P2, hzeroB hY2P2⟩
  have hubT : UpperBrickTriple (modB Y1) (modB Y3) (modB Y2) :=
    ⟨hY1bnz, hY3bnz, hY2bnz, hY1bend, hY3bend, hY2bend,
      hzeroB hY1Y3, hzeroB hY1Y2, hzeroB hY3Y2⟩
  -- Assemble the 4 silting objects `U0 → U1 → U2 → T`!
  let U0 : Db := (regBoundedObj QAlg)⟦(0 : ℤ)⟧
  let U1 : Db := modB Y2 ⊞ (modB (fgP 0) ⊞ modB (fgP 2))
  let U2 : Db := modB Y1 ⊞ (modB Y2 ⊞ modB (fgP 2))
  let T : Db := modB Y1 ⊞ (modB Y3 ⊞ modB Y2)
  let eU0 : U0 ≅ modB (fgP 0) ⊞ (modB (fgP 1) ⊞ modB (fgP 2)) :=
    (shiftFunctorZero Db ℤ).app (regBoundedObj QAlg) ≪≫ isoB regDecompIso ≪≫
      biprodModBIso _ _ ≪≫ biprod.mapIso (Iso.refl _) (biprodModBIso _ _)
  let swap12 : ∀ A B C : Db, A ⊞ (B ⊞ C) ≅ B ⊞ (A ⊞ C) := fun A B C =>
    (biprod.associator A B C).symm ≪≫ biprod.mapIso (biprod.braiding A B) (Iso.refl C) ≪≫
      biprod.associator B A C
  let swap23 : ∀ A B C : Db, A ⊞ (B ⊞ C) ≅ C ⊞ (B ⊞ A) := fun A B C =>
    { hom := biprod.lift (biprod.snd ≫ biprod.snd)
        (biprod.lift (biprod.snd ≫ biprod.fst) biprod.fst)
      inv := biprod.lift (biprod.snd ≫ biprod.snd)
        (biprod.lift (biprod.snd ≫ biprod.fst) biprod.fst)
      hom_inv_id := by
        apply biprod.hom_ext
        · simp
        · apply biprod.hom_ext <;> simp
      inv_hom_id := by
        apply biprod.hom_ext
        · simp
        · apply biprod.hom_ext <;> simp }
  have hpE : ∀ i : Fin 3, ∀ N : FGModuleCat.{0} QAlg, ∀ n : ℤ, 0 < n →
      ∀ f : modB (fgP i) ⟶ (modB N)⟦n⟧, f = 0 :=
    fun _ _ _ hn => hom_modB_pos_zero (fun _ => Ext.eq_zero_of_projective _) hn
  have hU0silt : IsBasicSilting U0 :=
    ⟨isBasic_of_iso (upperBrick_props hub0).2.2.2.1 eU0.symm,
      fun n hn f => by
        have h0 := presilting_triple (hpE 0 _) (hpE 0 _) (hpE 0 _) (hpE 1 _) (hpE 1 _) (hpE 1 _)
          (hpE 2 _) (hpE 2 _) (hpE 2 _) n hn (eU0.inv ≫ f ≫ (shiftFunctor Db n).map eU0.hom)
        simpa [← Functor.map_comp] using
          congr_arg (fun g => eU0.hom ≫ g ≫ (shiftFunctor Db n).map eU0.inv) h0,
      fun Z => inThick_trans
        (InThickClosure.of_iso InThickClosure.self ((shiftFunctorZero Db ℤ).app _))
        (regBounded_generates Z)⟩
  have harr1 : SiltingQuiverArrow U0 U1 :=
    basis_lift_arrow b1 hb1_li hb1_fr hSE1 rfl (hPend 0)
      (fun u => ⟨0, by rw [hom_fgP_zero (by omega) u, comp_zero]⟩)
      (upperBrick_props hub0).2.1 (upperBrick_props hub0).2.2.2.2.2.1 hU0silt
      (eU0 ≪≫ swap12 _ _ _) (Iso.refl U1) (upperBrick_props hub1).2.2.2.1
      (presilting_triple (fun _ => hom_modB_pos_zero hY2ext) (fun _ => hom_modB_pos_zero hY2P0e)
        (fun _ => hom_modB_pos_zero hY2P2e) (hpE 0 _) (hpE 0 _) (hpE 0 _)
        (hpE 2 _) (hpE 2 _) (hpE 2 _))
  have harr2 : SiltingQuiverArrow U1 U2 :=
    basis_lift_arrow b2 hb2_li hb2_fr hSE2 rfl hY2bend
      (fun u => ⟨0, by rw [hom_fgP_zero (by omega) u, comp_zero]⟩)
      (upperBrick_props hub1).2.1 (upperBrick_props hub1).2.2.2.2.2.1 harr1.2.1
      (swap12 _ _ _) (Iso.refl U2) (upperBrick_props hub2).2.2.2.1
      (presilting_triple (fun _ => hom_modB_pos_zero hY1ext) (fun _ => hom_modB_pos_zero hY1Y2e)
        (fun _ => hom_modB_pos_zero hY1P2e) (fun _ => hom_modB_pos_zero hY2Y1e)
        (fun _ => hom_modB_pos_zero hY2ext) (fun _ => hom_modB_pos_zero hY2P2e)
        (hpE 2 _) (hpE 2 _) (hpE 2 _))
  have hnoAdd3 : ¬ InAdd (modB Y2 ⊞ modB Y1) (modB (fgP 2)) := fun ⟨r, R, ⟨iso⟩⟩ =>
    (upperBrick_props hub2).2.2.2.2.2.2
      ⟨r, R, ⟨(biproduct.mapIso fun _ => biprod.braiding (modB Y1) (modB Y2)) ≪≫ iso⟩⟩
  have harr3 : SiltingQuiverArrow U2 T :=
    basis_lift_arrow b3 hb3_li hb3_fr hSE3 rfl hY2bend hfac_P2_Y1
      (upperBrick_props hub2).2.2.1 hnoAdd3 harr2.2.1
      (swap23 _ _ _) (swap12 _ _ _ ≪≫ biprod.mapIso (Iso.refl _) (biprod.braiding _ _))
      (upperBrick_props hubT).2.2.2.1
      (presilting_triple (fun _ => hom_modB_pos_zero hY1ext) (fun _ => hom_modB_pos_zero hY1Y3e)
        (fun _ => hom_modB_pos_zero hY1Y2e) (fun _ => hom_modB_pos_zero hY3Y1e)
        (fun _ => hom_modB_pos_zero hY3ext) (fun _ => hom_modB_pos_zero hY3Y2e)
        (fun _ => hom_modB_pos_zero hY2Y1e) (fun _ => hom_modB_pos_zero hY2Y3e)
        (fun _ => hom_modB_pos_zero hY2ext))
  -- Regularity of `Y1, Y2, Y3`!
  have hind_mod : ∀ {M : FGModuleCat.{0} QAlg}, IsIndecomposableObj (modB M) → IsIndecomposableObj M :=
    fun h => ⟨fun hz => h.1 ((Limits.IsZero.iff_id_eq_zero _).mpr (by
        rw [← mapB_id, hz.eq_of_src (𝟙 _) 0, mapB_zero])),
      fun A B ⟨e⟩ => (h.2 (modB A) (modB B) ⟨isoB e ≪≫ biprodModBIso A B⟩).imp
        (fun hz => (Limits.IsZero.iff_id_eq_zero _).mpr ((mapBEquiv _ _).injective
          (by rw [mapBEquiv_apply, mapBEquiv_apply, mapB_id, mapB_zero]; exact hz.eq_of_src _ _)))
        (fun hz => (Limits.IsZero.iff_id_eq_zero _).mpr ((mapBEquiv _ _).injective
          (by rw [mapBEquiv_apply, mapBEquiv_apply, mapB_id, mapB_zero]; exact hz.eq_of_src _ _)))⟩
  have hregY1 : IsIndecomposableRegular Y1 :=
    isRegular_of_cones (hind_mod (upperBrick_props hubT).1)
      (by simp [hdY1, coxPhi]) (by simp [hdY1])
  have hregY3 : IsIndecomposableRegular Y3 :=
    isRegular_of_cones (hind_mod (upperBrick_props hubT).2.1)
      (by simp [hdY3, coxPhi]) (by simp [hdY3])
  have hregY2 : IsIndecomposableRegular Y2 :=
    isRegular_of_cones (hind_mod (upperBrick_props hubT).2.2.1)
      (by simp [hdY2, coxPhi]) (by simp [hdY2])
  exact ⟨T, 0, isRegularSilting_of_upperMods hregY1 hregY3 hregY2 hubT harr3.2.1,
    Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single harr1) harr2) harr3⟩

/-- Path 2: `T' = W₁ ⊞ (W₃ ⊞ W₂) → V₁ → V₂ → Λ⟦1⟧` with `dimVec = (1,2,0), (4,8,1), (0,1,0)`. -/
private abbrev w2Rep : QRep where
  V0 := Fin 0 → ℂ
  V1 := ℂ
  V2 := Fin 0 → ℂ
  α := fun _ => 0
  β := fun _ => 0

private abbrev w1Rep : QRep where
  V0 := ℂ
  V1 := Fin 2 → ℂ
  V2 := Fin 0 → ℂ
  α := fun s => LinearMap.single ℂ (fun _ : Fin 2 => ℂ) s
  β := fun _ => 0

private abbrev w3Rep : QRep where
  V0 := (Fin 2 × Fin 2) → ℂ
  V1 := ((Fin 2 × Fin 2) × Fin 2) → ℂ
  V2 := ℂ
  α := fun s =>
    { toFun := fun v p => if p.2 = s then v p.1 else 0
      map_add' := fun u v => funext fun p => by by_cases h : p.2 = s <;> simp [h]
      map_smul' := fun c u => funext fun p => by by_cases h : p.2 = s <;> simp [h] }
  β := fun t =>
    { toFun := fun w => ∑ s : Fin 2, w ((s, t), s)
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [mul_add] }

private lemma w123_ses_data :
    letI := hasExt_FG
    haveI : FiniteDimensional ℂ w1Rep.V0 := inferInstanceAs (FiniteDimensional ℂ ℂ)
    haveI : FiniteDimensional ℂ w1Rep.V1 := inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
    haveI : FiniteDimensional ℂ w1Rep.V2 := inferInstanceAs (FiniteDimensional ℂ (Fin 0 → ℂ))
    haveI : FiniteDimensional ℂ w2Rep.V0 := inferInstanceAs (FiniteDimensional ℂ (Fin 0 → ℂ))
    haveI : FiniteDimensional ℂ w2Rep.V1 := inferInstanceAs (FiniteDimensional ℂ ℂ)
    haveI : FiniteDimensional ℂ w2Rep.V2 := inferInstanceAs (FiniteDimensional ℂ (Fin 0 → ℂ))
    haveI : FiniteDimensional ℂ w3Rep.V0 := inferInstanceAs (FiniteDimensional ℂ ((Fin 2 × Fin 2) → ℂ))
    haveI : FiniteDimensional ℂ w3Rep.V1 := inferInstanceAs (FiniteDimensional ℂ (((Fin 2 × Fin 2) × Fin 2) → ℂ))
    haveI : FiniteDimensional ℂ w3Rep.V2 := inferInstanceAs (FiniteDimensional ℂ ℂ)
    let W1 := repToFG w1Rep
    let W2 := repToFG w2Rep
    let W3 := repToFG w3Rep
    dimVec W1 = (1, 2, 0) ∧ dimVec W2 = (0, 1, 0) ∧ dimVec W3 = (4, 8, 1) ∧
    ¬ IsZero W1 ∧ ¬ IsZero W2 ∧ ¬ IsZero W3 ∧
    Module.finrank ℂ (W1 ⟶ W1) = 1 ∧ Module.finrank ℂ (W2 ⟶ W2) = 1 ∧
    Module.finrank ℂ (W3 ⟶ W3) = 1 ∧
    (∀ φ : W1 ⟶ W2, φ = 0) ∧ (∀ φ : W1 ⟶ W3, φ = 0) ∧ (∀ φ : W3 ⟶ W2, φ = 0) ∧
    (∀ α : Ext W1 W1 1, α = 0) ∧ (∀ α : Ext W2 W2 1, α = 0) ∧ (∀ α : Ext W3 W3 1, α = 0) ∧
    (∀ α : Ext W1 W2 1, α = 0) ∧ (∀ α : Ext W1 W3 1, α = 0) ∧ (∀ α : Ext W3 W2 1, α = 0) ∧
    (∀ α : Ext W3 W1 1, α = 0) ∧ (∀ α : Ext W2 W1 1, α = 0) ∧ (∀ α : Ext W2 W3 1, α = 0) ∧
    (∃ (fA : fgP 2 ⟶ W3) (gA_i : Fin 4 → (W3 ⟶ W1)) (h0A : fA ≫ biproduct.lift gA_i = 0),
      (ShortComplex.mk fA (biproduct.lift gA_i) h0A).ShortExact ∧
      LinearIndependent ℂ gA_i ∧ Module.finrank ℂ (W3 ⟶ W1) = 4) ∧
    (∃ (fB : fgPow (fgP 2) 4 ⟶ fgP 0) (gB : fgP 0 ⟶ W1) (h0B : fB ≫ gB = 0),
      (ShortComplex.mk fB gB h0B).ShortExact) ∧
    (∃ (fC : fgPow (fgP 2) 2 ⟶ fgP 1) (gC : fgP 1 ⟶ W2) (h0C : fC ≫ gC = 0),
      (ShortComplex.mk fC gC h0C).ShortExact) := by
  let _ := hasExt_FG
  let _ : Module QAlg (RepCarrier w1Rep) := repModInst w1Rep
  let _ : Module QAlg (RepCarrier w2Rep) := repModInst w2Rep
  let _ : Module QAlg (RepCarrier w3Rep) := repModInst w3Rep
  have : IsScalarTower ℂ QAlg (RepCarrier w1Rep) := repSTInst w1Rep
  have : IsScalarTower ℂ QAlg (RepCarrier w2Rep) := repSTInst w2Rep
  have : IsScalarTower ℂ QAlg (RepCarrier w3Rep) := repSTInst w3Rep
  have : FiniteDimensional ℂ w1Rep.V0 := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have : FiniteDimensional ℂ w1Rep.V1 := inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  have : FiniteDimensional ℂ w1Rep.V2 := inferInstanceAs (FiniteDimensional ℂ (Fin 0 → ℂ))
  have : FiniteDimensional ℂ w2Rep.V0 := inferInstanceAs (FiniteDimensional ℂ (Fin 0 → ℂ))
  have : FiniteDimensional ℂ w2Rep.V1 := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have : FiniteDimensional ℂ w2Rep.V2 := inferInstanceAs (FiniteDimensional ℂ (Fin 0 → ℂ))
  have : FiniteDimensional ℂ w3Rep.V0 := inferInstanceAs (FiniteDimensional ℂ ((Fin 2 × Fin 2) → ℂ))
  have : FiniteDimensional ℂ w3Rep.V1 := inferInstanceAs (FiniteDimensional ℂ (((Fin 2 × Fin 2) × Fin 2) → ℂ))
  have : FiniteDimensional ℂ w3Rep.V2 := inferInstanceAs (FiniteDimensional ℂ ℂ)
  let W1 : FGModuleCat.{0} QAlg := repToFG w1Rep
  let W2 : FGModuleCat.{0} QAlg := repToFG w2Rep
  let W3 : FGModuleCat.{0} QAlg := repToFG w3Rep
  have hdW1 : dimVec W1 = (1, 2, 0) := by rw [dimVec_rep]; simp [w1Rep]
  have hdW2 : dimVec W2 = (0, 1, 0) := by rw [dimVec_rep]; simp [w2Rep]
  have hdW3 : dimVec W3 = (4, 8, 1) := by rw [dimVec_rep]; simp [w3Rep]
  have hW1nz : ¬ IsZero W1 := fun hz => by
    have h0 := (isZero_iff_dimVec W1).mp hz; rw [hdW1] at h0; exact absurd (congr_arg Prod.fst h0) (by norm_num)
  have hW2nz : ¬ IsZero W2 := fun hz => by
    have h0 := (isZero_iff_dimVec W2).mp hz; rw [hdW2] at h0; exact absurd (congr_arg (fun z => z.2.1) h0) (by norm_num)
  have hW3nz : ¬ IsZero W3 := fun hz => by
    have h0 := (isZero_iff_dimVec W3).mp hz; rw [hdW3] at h0; exact absurd (congr_arg (fun z => z.2.2) h0) (by norm_num)
  have hclin : ∀ {R S : QRep} (φ : RepCarrier R →ₗ[QAlg] RepCarrier S) (c : ℂ) (v : RepCarrier R),
      φ (c • v) = c • φ v := fun φ c v => by
    conv_lhs => rw [← one_smul QAlg v]
    rw [← smul_assoc, φ.map_smul, smul_assoc, one_smul]
  have hEnd1_of_scalar : ∀ {M : FGModuleCat.{0} QAlg}, ¬ IsZero M →
      (∀ φ : M ⟶ M, ∃ c : ℂ, φ = c • 𝟙 M) → Module.finrank ℂ (M ⟶ M) = 1 := fun hnz hsc => by
    have := finDim_hom_fg
    have hid : (𝟙 _ : _ ⟶ _) ≠ 0 := fun h => hnz ((Limits.IsZero.iff_id_eq_zero _).mpr h)
    have htop : Submodule.span ℂ {(𝟙 _ : _ ⟶ _)} = ⊤ :=
      top_unique fun φ _ => by obtain ⟨c, rfl⟩ := hsc φ; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    rw [← finrank_top, ← htop, finrank_span_singleton hid]
  have hW2end : Module.finrank ℂ (W2 ⟶ W2) = 1 := hEnd1_of_scalar hW2nz fun φ => by
    obtain ⟨hc0, hc1, hc2, _, _⟩ := repHom_comm φ.hom.hom
    refine ⟨(φ.hom.hom (0, 1, 0)).2.1, ?_⟩
    apply InducedCategory.hom_ext; ext ⟨v0, v1, v2⟩
    have hv0 : v0 = 0 := funext fun i => Fin.elim0 i
    have hv2 : v2 = 0 := funext fun i => Fin.elim0 i
    subst hv0; subst hv2
    have : ((0, v1, 0) : RepCarrier w2Rep) = v1 • (0, 1, 0) :=
      Prod.ext (by ext i; exact Fin.elim0 i) (Prod.ext (by simp) (by ext i; exact Fin.elim0 i))
    let f : RepCarrier w2Rep →ₗ[QAlg] RepCarrier w2Rep := φ.hom.hom
    let c : ℂ := (f (0, 1, 0)).2.1
    have hsc : f (0, v1, 0) = v1 • f (0, 1, 0) := (congr_arg f this).trans (hclin f v1 (0, 1, 0))
    have hrhs : (c • 𝟙 W2).hom.hom (0, v1, 0) = c • ((0, v1, 0) : RepCarrier w2Rep) := by
      show algebraMap ℂ QAlg c • ((0, v1, 0) : RepCarrier w2Rep) = _
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    change f (0, v1, 0) = (c • 𝟙 W2).hom.hom (0, v1, 0)
    rw [hsc, hrhs]
    exact Prod.ext (by ext i; exact Fin.elim0 i)
      (Prod.ext (show v1 * c = c * v1 by ring) (by ext i; exact Fin.elim0 i))
  have hW1end : Module.finrank ℂ (W1 ⟶ W1) = 1 := hEnd1_of_scalar hW1nz fun φ => by
    let f : RepCarrier w1Rep →ₗ[QAlg] RepCarrier w1Rep := φ.hom.hom
    obtain ⟨hc0, hc1, _, hα, _⟩ := repHom_comm f
    let c : ℂ := (f (1, 0, 0)).1
    refine ⟨c, ?_⟩
    apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    rintro ⟨v0, v1, v2⟩
    have hv2 : v2 = 0 := funext fun i => Fin.elim0 i; subst hv2
    have hsplit : ((v0, v1, 0) : RepCarrier w1Rep) =
        v0 • (1, 0, 0) + v1 0 • (0, w1Rep.α 0 1, 0) + v1 1 • (0, w1Rep.α 1 1, 0) :=
      Prod.ext (by simp) (Prod.ext (by ext s; fin_cases s <;> simp [w1Rep])
        (by ext i; exact Fin.elim0 i))
    have hsc : f (v0, v1, 0) =
        v0 • f (1, 0, 0) + v1 0 • f (0, w1Rep.α 0 1, 0) + v1 1 • f (0, w1Rep.α 1 1, 0) := by
      rw [hsplit, f.map_add, f.map_add, hclin f, hclin f, hclin f]
    have hrhs : (c • 𝟙 W1).hom.hom (v0, v1, 0) = c • ((v0, v1, 0) : RepCarrier w1Rep) := by
      show algebraMap ℂ QAlg c • ((v0, v1, 0) : RepCarrier w1Rep) = _
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    change f (v0, v1, 0) = (c • 𝟙 W1).hom.hom (v0, v1, 0); rw [hsc, hrhs]
    refine Prod.ext ?_ (Prod.ext ?_ (by ext i; exact Fin.elim0 i))
    · simp only [Prod.fst_add, Prod.smul_fst, (hc1 _).1, smul_zero, add_zero]; exact mul_comm v0 c
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, (hc0 1).1,
        hα 0 1, hα 1 1, smul_zero, zero_add]
      ext s; fin_cases s <;> simp [w1Rep, c, mul_comm]
  have hW3end : Module.finrank ℂ (W3 ⟶ W3) = 1 := hEnd1_of_scalar hW3nz fun φ => by
    let f : RepCarrier w3Rep →ₗ[QAlg] RepCarrier w3Rep := φ.hom.hom
    obtain ⟨hc0, hc1, hc2, hα, hβ⟩ := repHom_comm f
    let c : ℂ := (f (0, 0, 1)).2.2
    have hf0 : ∀ p q : Fin 2 × Fin 2,
        (f (Pi.single p 1, 0, 0)).1 q = if q = p then c else 0 := by
      intro p ⟨s, t⟩
      have hb := hβ t (w3Rep.α s (Pi.single p 1))
      rw [hα s (Pi.single p 1)] at hb
      have hrhs : w3Rep.β t (w3Rep.α s (f (Pi.single p 1, 0, 0)).1) =
          (f (Pi.single p 1, 0, 0)).1 (s, t) := by
        fin_cases s <;> simp [w3Rep, Fin.sum_univ_two]
      have hlhs : w3Rep.β t (w3Rep.α s (Pi.single p 1)) = if (s, t) = p then 1 else 0 := by
        rcases p with ⟨sp, tp⟩
        fin_cases s <;> fin_cases t <;> fin_cases sp <;> fin_cases tp <;>
          simp [w3Rep, Fin.sum_univ_two, Pi.single_apply]
      rw [hrhs, hlhs] at hb
      by_cases h : (s, t) = p
      · rw [if_pos h] at hb ⊢; exact hb.symm
      · rw [if_neg h] at hb ⊢
        have h0z : (f (0, 0, 0)).2.2 = 0 := congr_arg (fun z => z.2.2) f.map_zero
        rw [h0z] at hb; exact hb.symm
    have hf0_all : ∀ v0, (f (v0, 0, 0)).1 = c • v0 := fun v0 => by
      have hv0 : ((v0, 0, 0) : RepCarrier w3Rep) =
          ∑ p : Fin 2 × Fin 2, v0 p • ((Pi.single p 1, 0, 0) : RepCarrier w3Rep) :=
        Prod.ext (by ext q; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
          (Prod.ext (by simp [Prod.snd_sum]) (by simp [Prod.snd_sum]))
      rw [hv0, map_sum f, Prod.fst_sum]; ext q
      rw [Finset.sum_apply]
      have ht : ∀ p : Fin 2 × Fin 2,
          (f (v0 p • ((Pi.single p 1, 0, 0) : RepCarrier w3Rep))).1 q =
            if q = p then v0 p * c else 0 := fun p => by
        rw [hclin f]; change v0 p * (f (Pi.single p 1, 0, 0)).1 q = _
        rw [hf0]; by_cases h : q = p <;> simp [h]
      rw [Finset.sum_congr rfl fun p _ => ht p]; simp [mul_comm]
    have hf1_all : ∀ v1, (f (0, v1, 0)).2.1 = c • v1 := fun v1 => by
      have hv1 : ((0, v1, 0) : RepCarrier w3Rep) =
          ∑ s : Fin 2, ((0, w3Rep.α s (fun p => v1 (p, s)), 0) : RepCarrier w3Rep) :=
        Prod.ext (by simp)
          (Prod.ext (by ext ⟨p, s⟩; fin_cases s <;> simp [w3Rep, Fin.sum_univ_two])
            (by simp))
      rw [hv1, map_sum f, Prod.snd_sum, Prod.fst_sum]; ext ⟨p, s⟩
      have hs' : ∀ s' : Fin 2, (f (0, w3Rep.α s' (fun q => v1 (q, s')), 0)).2.1 =
          c • w3Rep.α s' (fun q => v1 (q, s')) := fun s' => by
        rw [hα s', hf0_all, map_smul]
      rw [Fin.sum_univ_two]; dsimp only [Pi.add_apply]; rw [hs' 0, hs' 1]
      fin_cases s <;> simp [w3Rep]
    refine ⟨c, ?_⟩
    apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    rintro ⟨v0, v1, v2⟩
    have hv : ((v0, v1, v2) : RepCarrier w3Rep) = (v0, 0, 0) + (0, v1, 0) + v2 • (0, 0, 1) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    have hsc : f (v0, v1, v2) = f (v0, 0, 0) + f (0, v1, 0) + v2 • f (0, 0, 1) := by
      rw [hv, f.map_add, f.map_add, hclin f]
    have hrhs : (c • 𝟙 W3).hom.hom (v0, v1, v2) = c • ((v0, v1, v2) : RepCarrier w3Rep) := by
      show algebraMap ℂ QAlg c • ((v0, v1, v2) : RepCarrier w3Rep) = _
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    change f (v0, v1, v2) = (c • 𝟙 W3).hom.hom (v0, v1, v2); rw [hsc, hrhs]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.smul_fst, hf0_all, (hc1 v1).1, (hc2 1).1, smul_zero, add_zero]
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        (hc0 v0).1, hf1_all, (hc2 1).2, smul_zero, zero_add, add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, (hc0 v0).2, (hc1 v1).2, zero_add]
      exact mul_comm v2 c
  have hW1W2 : ∀ φ : W1 ⟶ W2, φ = 0 := fun φ => by
    let f : RepCarrier w1Rep →ₗ[QAlg] RepCarrier w2Rep := φ.hom.hom
    obtain ⟨hc0, _, _, hα, _⟩ := repHom_comm f
    have h1 : ∀ s, (f (0, w1Rep.α s 1, 0)).2.1 = 0 := fun s =>
      (hα s 1).trans (by rw [show (f (1, 0, 0)).1 = 0 from funext fun i => Fin.elim0 i, map_zero])
    apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    rintro ⟨v0, v1, v2⟩
    have hv2 : v2 = 0 := funext fun i => Fin.elim0 i; subst hv2
    have hsp : ((v0, v1, 0) : RepCarrier w1Rep) =
        (v0, 0, 0) + v1 0 • (0, w1Rep.α 0 1, 0) + v1 1 • (0, w1Rep.α 1 1, 0) :=
      Prod.ext (by simp) (Prod.ext (by ext s; fin_cases s <;> simp [w1Rep])
        (by ext i; exact Fin.elim0 i))
    change f (v0, v1, 0) = 0
    rw [hsp, f.map_add, f.map_add, hclin f, hclin f]
    exact Prod.ext (by ext i; exact Fin.elim0 i)
      (Prod.ext (by simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
          (hc0 v0).1, h1 0, h1 1, smul_zero, add_zero]; rfl)
        (by ext i; exact Fin.elim0 i))
  have hW1W3 : ∀ φ : W1 ⟶ W3, φ = 0 := fun φ => by
    let f : RepCarrier w1Rep →ₗ[QAlg] RepCarrier w3Rep := φ.hom.hom
    obtain ⟨hc0, hc1, _, hα, hβ⟩ := repHom_comm f
    have hf0 : (f (1, 0, 0)).1 = 0 := funext fun ⟨s, t⟩ => by
      have hb := hβ t (w1Rep.α s 1)
      rw [hα s 1] at hb
      have hl : ((0, 0, w1Rep.β t (w1Rep.α s 1)) : RepCarrier w1Rep) = 0 :=
        Prod.ext rfl (Prod.ext rfl (funext fun i => Fin.elim0 i))
      rw [hl, f.map_zero] at hb
      have hbt : w3Rep.β t (w3Rep.α s (f (1, 0, 0)).1) = 0 := hb.symm
      fin_cases s
      · change (f (1, 0, 0)).1 (0, t) = 0; simp [w3Rep, Fin.sum_univ_two] at hbt; exact hbt
      · change (f (1, 0, 0)).1 (1, t) = 0; simp [w3Rep, Fin.sum_univ_two] at hbt; exact hbt
    apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    rintro ⟨v0, v1, v2⟩
    have hv2 : v2 = 0 := funext fun i => Fin.elim0 i; subst hv2
    have hsp : ((v0, v1, 0) : RepCarrier w1Rep) =
        v0 • (1, 0, 0) + v1 0 • (0, w1Rep.α 0 1, 0) + v1 1 • (0, w1Rep.α 1 1, 0) :=
      Prod.ext (by simp) (Prod.ext (by ext s; fin_cases s <;> simp [w1Rep])
        (by ext i; exact Fin.elim0 i))
    change f (v0, v1, 0) = 0
    rw [hsp, f.map_add, f.map_add, hclin f, hclin f, hclin f]
    exact Prod.ext
      (by simp only [Prod.fst_add, Prod.smul_fst, hf0, (hc1 _).1, smul_zero, add_zero]; rfl)
      (Prod.ext
        (by simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
            (hc0 1).1, hα 0 1, hα 1 1, hf0, map_zero, smul_zero, add_zero]; rfl)
        (by simp only [Prod.snd_add, Prod.smul_snd, (hc0 1).2, (hc1 _).2, smul_zero, add_zero]; rfl))
  have hW3W2 : ∀ φ : W3 ⟶ W2, φ = 0 := fun φ => by
    let f : RepCarrier w3Rep →ₗ[QAlg] RepCarrier w2Rep := φ.hom.hom
    obtain ⟨hc0, _, hc2, hα, _⟩ := repHom_comm f
    have hf0 : ∀ v0, (f (v0, 0, 0)).1 = 0 := fun _ => funext fun i => Fin.elim0 i
    have hf1 : ∀ v1, (f (0, v1, 0)).2.1 = 0 := fun v1 => by
      have hv1 : ((0, v1, 0) : RepCarrier w3Rep) =
          ∑ s : Fin 2, ((0, w3Rep.α s (fun p => v1 (p, s)), 0) : RepCarrier w3Rep) :=
        Prod.ext (by simp)
          (Prod.ext (by ext ⟨p, s⟩; fin_cases s <;> simp [w3Rep, Fin.sum_univ_two])
            (by simp))
      rw [hv1, map_sum f, Prod.snd_sum, Prod.fst_sum]
      exact Finset.sum_eq_zero fun s _ => (hα s _).trans (by rw [hf0, map_zero])
    apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
    rintro ⟨v0, v1, v2⟩
    have hsp : ((v0, v1, v2) : RepCarrier w3Rep) = (v0, 0, 0) + (0, v1, 0) + (0, 0, v2) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    change f (v0, v1, v2) = 0; rw [hsp, f.map_add, f.map_add]
    exact Prod.ext (by ext i; exact Fin.elim0 i)
      (Prod.ext (by simp only [Prod.snd_add, Prod.fst_add, (hc0 v0).1, hf1, (hc2 v2).2, add_zero]; rfl)
        (by ext i; exact Fin.elim0 i))
  -- All 9 `Ext¹(Wi, Wj) = 0`!
  have hW1e : ∀ α : Ext W1 W1 1, α = 0 := ext1_zero_of_euler (by simp [hW1end, eulerForm, hdW1])
  have hW2e : ∀ α : Ext W2 W2 1, α = 0 := ext1_zero_of_euler (by simp [hW2end, eulerForm, hdW2])
  have hW3e : ∀ α : Ext W3 W3 1, α = 0 := ext1_zero_of_euler (by simp [hW3end, eulerForm, hdW3])
  have hW1W2e : ∀ α : Ext W1 W2 1, α = 0 := ext1_zero_of_euler <| by
    have : Subsingleton (W1 ⟶ W2) := ⟨fun a b => (hW1W2 a).trans (hW1W2 b).symm⟩
    simp [Module.finrank_zero_of_subsingleton, eulerForm, hdW1, hdW2]
  have hW1W3e : ∀ α : Ext W1 W3 1, α = 0 := ext1_zero_of_euler <| by
    have : Subsingleton (W1 ⟶ W3) := ⟨fun a b => (hW1W3 a).trans (hW1W3 b).symm⟩
    simp [Module.finrank_zero_of_subsingleton, eulerForm, hdW1, hdW3]
  have hW3W2e : ∀ α : Ext W3 W2 1, α = 0 := ext1_zero_of_euler <| by
    have : Subsingleton (W3 ⟶ W2) := ⟨fun a b => (hW3W2 a).trans (hW3W2 b).symm⟩
    simp [Module.finrank_zero_of_subsingleton, eulerForm, hdW3, hdW2]
  -- SES A: `0 → fgP 2 → W3 → W1^4 → 0`!
  let idx4 : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  let gA_i : Fin 4 → (W3 ⟶ W1) := fun k =>
    mkRepHom
      { toFun := fun v0 => v0 (idx4 k), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun v1 s => v1 (idx4 k, s), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      0
      (fun s => LinearMap.ext fun v0 => funext fun s' => by
        by_cases h : s' = s
        · subst h; simp [w3Rep, w1Rep]
        · simp [w3Rep, w1Rep, h])
      (fun _ => rfl)
  have hhom_sum : ∀ {X Y : FGModuleCat.{0} QAlg} {n : ℕ} (h : Fin n → (X ⟶ Y)) (x : X.obj),
      (∑ k : Fin n, h k).hom.hom x = ∑ k : Fin n, (h k).hom.hom x := fun {X Y n} h x => by
    have hpt : ∀ (s : Finset (Fin n)), (∑ k ∈ s, h k).hom.hom x = ∑ k ∈ s, (h k).hom.hom x :=
      fun s => Finset.cons_induction (by rfl)
        (fun a s ha ih => by rw [Finset.sum_cons, Finset.sum_cons]; exact congr_arg (_ + ·) ih) s
    exact hpt Finset.univ
  have hbp_sum : ∀ {M : FGModuleCat.{0} QAlg} {n : ℕ} (w : (fgPow M n).obj),
      w = ∑ k : Fin n, (biproduct.ι (fun _ : Fin n => M) k).hom.hom
        ((biproduct.π (fun _ : Fin n => M) k).hom.hom w) := fun {M n} w => by
    have ht : (∑ k : Fin n, biproduct.π (fun _ : Fin n => M) k ≫
        biproduct.ι (fun _ : Fin n => M) k).hom.hom w = w :=
      ConcreteCategory.congr_hom
        (congr_arg InducedCategory.Hom.hom (biproduct.total (f := fun _ : Fin n => M))) w
    exact ht.symm.trans (hhom_sum _ w)
  have hbp_ext : ∀ {M : FGModuleCat.{0} QAlg} {n : ℕ} (w1 w2 : (fgPow M n).obj),
      (∀ k : Fin n, (biproduct.π (fun _ : Fin n => M) k).hom.hom w1 =
        (biproduct.π (fun _ : Fin n => M) k).hom.hom w2) → w1 = w2 := fun w1 w2 h => by
    rw [hbp_sum w1, hbp_sum w2]
    exact Finset.sum_congr rfl fun k _ => congr_arg _ (h k)
  let fA : fgP 2 ⟶ W3 := (homFromP 2 W3).symm ⟨((0 : w3Rep.V0), (0 : w3Rep.V1), (1 : ℂ)), by
    change repSmul w3Rep (qbasis .e2) (0, 0, 1) = (0, 0, 1)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [repSmul, qbasis_apply]⟩
  have hfA_app : ∀ r : (fgP 2).obj, fA.hom.hom r = ((0 : w3Rep.V0), (0 : w3Rep.V1), r.1 .e2) :=
    fun r => by
      change repSmul w3Rep r.1 (0, 0, 1) = (0, 0, r.1 .e2)
      exact Prod.ext (by simp [repSmul, map_zero])
        (Prod.ext (by simp [repSmul, map_zero]) (by simp [repSmul, map_zero]))
  have hgA_app : ∀ (k : Fin 4) (v : RepCarrier w3Rep),
      (gA_i k).hom.hom v = (v.1 (idx4 k), (fun s => v.2.1 (idx4 k, s)), 0) := fun k v =>
    Prod.ext rfl (Prod.ext rfl (funext fun i => Fin.elim0 i))
  have hfAgA : fA ≫ biproduct.lift gA_i = 0 := by
    apply biproduct.hom_ext; intro k; rw [Category.assoc, biproduct.lift_π, zero_comp]
    apply (homFromP 2 W1).injective; rw [map_zero]; apply Subtype.ext
    change (gA_i k).hom.hom (fA.hom.hom (pIdem 2)) = 0
    rw [hfA_app (pIdem 2), hgA_app]; rfl
  have hSEA : (ShortComplex.mk fA (biproduct.lift gA_i) hfAgA).ShortExact := by
    refine mk_fg_shortExact fA (biproduct.lift gA_i) ?_ ?_ ?_
    · rw [injective_iff_map_eq_zero]; intro r hr
      obtain ⟨h0, h1, ha, hb, hba⟩ := (mem_proj2 r.1).mp r.2
      have h2 : r.1 .e2 = 0 := by
        rw [hfA_app] at hr; exact congr_arg (fun z : RepCarrier w3Rep => z.2.2) hr
      apply Subtype.ext; refine qAlg_ext fun p => by
        change r.1 p = 0; cases p <;> simp [h0, h1, h2, ha, hb, hba]
    · intro w
      let u : Fin 4 → RepCarrier w1Rep := fun k => (biproduct.π (fun _ : Fin 4 => W1) k).hom.hom w
      refine ⟨(fun p => (u (idx4.symm p)).1, fun q => (u (idx4.symm q.1)).2.1 q.2, 0), ?_⟩
      refine hbp_ext _ _ fun k => ?_
      have hl := ConcreteCategory.congr_hom
        (congr_arg InducedCategory.Hom.hom (biproduct.lift_π gA_i k))
        (fun p => (u (idx4.symm p)).1, fun q => (u (idx4.symm q.1)).2.1 q.2, (0 : ℂ))
      refine hl.trans ?_
      rw [hgA_app]
      exact Prod.ext (by simp [u])
        (Prod.ext (by ext s; simp [u]) (by ext i; exact Fin.elim0 i))
    · ext ⟨v0, v1, v2⟩; constructor
      · rintro ⟨r, hr⟩
        rw [← hr]; exact ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hfAgA) r
      · intro hker
        have hk : ∀ k : Fin 4, (gA_i k).hom.hom (v0, v1, v2) = 0 := fun k => by
          have hl : (biproduct.π (fun _ : Fin 4 => W1) k).hom.hom
              ((biproduct.lift gA_i).hom.hom (v0, v1, v2)) = (gA_i k).hom.hom (v0, v1, v2) :=
            ConcreteCategory.congr_hom
              (congr_arg InducedCategory.Hom.hom (biproduct.lift_π gA_i k)) (v0, v1, v2)
          have h0 : (biproduct.lift gA_i).hom.hom (v0, v1, v2) = 0 := hker
          rw [h0, map_zero] at hl; exact hl.symm
        have hv0 : v0 = 0 := funext fun p => by
          have h1 := hk (idx4.symm p); rw [hgA_app, idx4.apply_symm_apply] at h1
          exact congr_arg Prod.fst h1
        have hv1 : v1 = 0 := funext fun ⟨p, s⟩ => by
          have h1 := hk (idx4.symm p); rw [hgA_app, idx4.apply_symm_apply] at h1
          exact congr_arg (fun z : RepCarrier w1Rep => z.2.1 s) h1
        refine ⟨v2 • pIdem 2, ?_⟩
        subst hv0; subst hv1
        rw [hfA_app (v2 • pIdem 2)]
        exact Prod.ext rfl (Prod.ext rfl (by
          change v2 * qbasis (idemPath 2) .e2 = v2; simp [idemPath, qbasis_apply]))
  have hgA_li : LinearIndependent ℂ gA_i := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    let vk : W3.obj := ((Pi.single (idx4 k) (1 : ℂ), (0 : w3Rep.V1), (0 : ℂ)) : RepCarrier w3Rep)
    have h0 : (∑ j : Fin 4, c j • gA_i j).hom.hom vk = 0 :=
      ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hc) vk
    have hev : ∀ (s : Finset (Fin 4)),
        ((∑ j ∈ s, c j • gA_i j).hom.hom vk).1 = ∑ j ∈ s, ((c j • gA_i j).hom.hom vk).1 :=
      fun s => Finset.cons_induction rfl
        (fun a s ha ih => by rw [Finset.sum_cons, Finset.sum_cons]; exact congr_arg (_ + ·) ih) s
    have h1 : (∑ j : Fin 4, ((c j • gA_i j).hom.hom vk).1) = 0 :=
      (hev Finset.univ).symm.trans (congr_arg Prod.fst h0)
    have hterm : ∀ j : Fin 4, ((c j • gA_i j).hom.hom vk).1 = if j = k then c k else 0 := fun j => by
      have hsc : ((c j • gA_i j).hom.hom vk).1 = c j * ((gA_i j).hom.hom vk).1 := by
        let w : RepCarrier w1Rep := (gA_i j).hom.hom vk
        change (algebraMap ℂ QAlg (c j) • w).1 = c j * w.1
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]; rfl
      rw [hsc, hgA_app]
      let pk : Fin 2 × Fin 2 → ℂ := Pi.single (idx4 k) 1
      change c j * pk (idx4 j) = if j = k then c k else 0
      by_cases hj : j = k
      · subst hj; simp [pk]
      · have hne : idx4 j ≠ idx4 k := fun e => hj (idx4.injective e)
        dsimp only [pk]; rw [if_neg hj, Pi.single_eq_of_ne hne, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)] at h1
    exact h1
  have hP2W1 : ∀ φ : fgP 2 ⟶ W1, φ = 0 := fun φ => by
    apply (homFromP 2 W1).injective; rw [map_zero]; apply Subtype.ext
    have hz : repSmul w1Rep (qbasis .e2) ((homFromP 2 W1) φ).1 = ((homFromP 2 W1) φ).1 :=
      ((homFromP 2 W1) φ).2
    have h0 : ((homFromP 2 W1) φ).1.1 = 0 := by
      have := (congr_arg Prod.fst hz).symm; simp [repSmul, qbasis_apply] at this; exact this
    have h1 : ((homFromP 2 W1) φ).1.2.1 = 0 := by
      have := (congr_arg (fun z : RepCarrier w1Rep => z.2.1) hz).symm
      simp [repSmul, qbasis_apply] at this; exact this
    exact Prod.ext h0 (Prod.ext h1 (funext fun i => Fin.elim0 i))
  have hgA_fr : Module.finrank ℂ (W3 ⟶ W1) = 4 := by
    have hspan : ∀ φ : W3 ⟶ W1, ∃ ψ : fgPow W1 4 ⟶ W1, biproduct.lift gA_i ≫ ψ = φ := fun φ =>
      by have := hSEA.epi_g; exact ⟨hSEA.exact.desc φ (hP2W1 _), hSEA.exact.g_desc φ (hP2W1 _)⟩
    have hEndW1 : ∀ ψ : W1 ⟶ W1, ∃ c : ℂ, ψ = c • 𝟙 W1 := fun ψ => by
      have := finDim_hom_fg W1 W1
      have hid : (𝟙 W1 : W1 ⟶ W1) ≠ 0 := fun h => hW1nz ((Limits.IsZero.iff_id_eq_zero _).mpr h)
      have htop : Submodule.span ℂ {(𝟙 W1 : W1 ⟶ W1)} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hid, hW1end])
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : ψ ∈ _)
      exact ⟨c, hc.symm⟩
    have htop : Submodule.span ℂ (Set.range gA_i) = ⊤ := top_unique fun φ _ => by
      obtain ⟨ψ, rfl⟩ := hspan φ
      have hc : ∀ k, ∃ c : ℂ, biproduct.ι _ k ≫ ψ = c • 𝟙 W1 := fun k => hEndW1 _
      choose c hc using hc
      have : biproduct.lift gA_i ≫ ψ = ∑ k : Fin 4, c k • gA_i k := by
        conv_lhs => rw [← Category.comp_id (biproduct.lift gA_i), ← biproduct.total]
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
          biproduct.lift_π_assoc]
        exact Finset.sum_congr rfl fun k _ => by rw [hc k, Linear.comp_smul, Category.comp_id]
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [← finrank_top, ← htop, finrank_span_eq_card hgA_li, Fintype.card_fin]
  have hW3W1e : ∀ α : Ext W3 W1 1, α = 0 := ext1_zero_of_euler (by simp [hgA_fr, eulerForm, hdW3, hdW1])
  -- SES B: `0 → P2^4 → P0 → W1 → 0` and SES C: `0 → P2^2 → P1 → W2 → 0`!
  let fB_i : Fin 4 → (fgP 2 ⟶ fgP 0) := fun k =>
    (homFromP 2 (fgP 0)).symm
      ⟨⟨qbasis (.ba (idx4 k).2 (idx4 k).1), (mem_proj0 _).mpr <| by
          refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [qbasis_apply]⟩,
       Subtype.ext <| qAlg_ext fun p => by
         change qmul (qbasis .e2) (qbasis (.ba _ _)) p = _
         cases p <;> simp [qmul, qbasis_apply]⟩
  have hfB_app : ∀ (j : Fin 4) (r : projSubmod 2) (p : QPath),
      ((fB_i j).hom.hom r).1 p =
        if p = QPath.ba (idx4 j).2 (idx4 j).1 then r.1 .e2 else 0 := fun j r p => by
    change qmul r.1 (qbasis (.ba (idx4 j).2 (idx4 j).1)) p = _
    cases p with
    | ba t s =>
        by_cases h : t = (idx4 j).2 ∧ s = (idx4 j).1
        · rcases h with ⟨rfl, rfl⟩; simp [qmul, qbasis_apply]
        · have hne : QPath.ba t s ≠ QPath.ba (idx4 j).2 (idx4 j).1 := fun e =>
            h ⟨(QPath.ba.inj e).1, (QPath.ba.inj e).2⟩
          rw [if_neg hne]; simp [qmul, qbasis_apply, hne]
    | _ => simp [qmul, qbasis_apply]
  have hproj0_sum : ∀ {n : ℕ} (f : Fin n → (fgP 0).obj) (p : QPath),
      (∑ j : Fin n, f j).1 p = ∑ j : Fin n, (f j).1 p := fun f p =>
    Finset.cons_induction (by rfl) (fun a s ha ih => by
      rw [Finset.sum_cons, Finset.sum_cons]; exact congr_arg (_ + ·) ih) Finset.univ
  have hproj1_sum : ∀ {n : ℕ} (f : Fin n → (fgP 1).obj) (p : QPath),
      (∑ j : Fin n, f j).1 p = ∑ j : Fin n, (f j).1 p := fun f p =>
    Finset.cons_induction (by rfl) (fun a s ha ih => by
      rw [Finset.sum_cons, Finset.sum_cons]; exact congr_arg (_ + ·) ih) Finset.univ
  let gB : fgP 0 ⟶ W1 := (homFromP 0 W1).symm ⟨(1, 0, 0), by
    change repSmul w1Rep (qbasis .e0) (1, 0, 0) = (1, 0, 0)
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => Fin.elim0 i)) <;> simp [repSmul, qbasis_apply]⟩
  have hgB_app : ∀ r : (fgP 0).obj,
      gB.hom.hom r = (r.1 .e0, (fun s => r.1 (.a s)), 0) := fun r => by
    change repSmul w1Rep r.1 (1, 0, 0) = _
    refine Prod.ext (by simp [repSmul]) (Prod.ext ?_ (funext fun i => Fin.elim0 i))
    ext s; fin_cases s <;> simp [repSmul, w1Rep]
  have hfBgB : biproduct.desc fB_i ≫ gB = 0 := by
    apply biproduct.hom_ext'; intro k; exact hP2W1 _
  have hSEB : (ShortComplex.mk (biproduct.desc fB_i) gB hfBgB).ShortExact := by
    refine mk_fg_shortExact (biproduct.desc fB_i) gB ?_ ?_ ?_
    · rw [injective_iff_map_eq_zero]; intro u hu
      have hk : ∀ k : Fin 4, ((biproduct.π (fun _ : Fin 4 => fgP 2) k).hom.hom u).1 .e2 = 0 := fun k => by
        have hsum : (∑ j : Fin 4, (fB_i j).hom.hom
            ((biproduct.π (fun _ : Fin 4 => fgP 2) j).hom.hom u)) = 0 := by
          have h1 := hu; rw [hbp_sum u, _root_.map_sum (biproduct.desc fB_i).hom.hom] at h1
          refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
          exact (ConcreteCategory.congr_hom
            (congr_arg InducedCategory.Hom.hom (biproduct.ι_desc fB_i j)) _).symm
        have hval := congr_arg (fun r : projSubmod 0 => r.1 (.ba (idx4 k).2 (idx4 k).1)) hsum
        change (∑ j : Fin 4, (fB_i j).hom.hom _).1 _ = 0 at hval
        rw [hproj0_sum] at hval
        have hfb : ∀ j : Fin 4, ((fB_i j).hom.hom ((biproduct.π (fun _ : Fin 4 => fgP 2) j).hom.hom u)).1
            (.ba (idx4 k).2 (idx4 k).1) =
            if QPath.ba (idx4 k).2 (idx4 k).1 = QPath.ba (idx4 j).2 (idx4 j).1 then
              ((biproduct.π (fun _ : Fin 4 => fgP 2) j).hom.hom u).1 .e2 else 0 :=
          fun j => hfB_app j _ _
        simp only [hfb] at hval
        rw [Finset.sum_eq_single k (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)] at hval
        · simpa using hval
        · have hne : QPath.ba (idx4 k).2 (idx4 k).1 ≠ QPath.ba (idx4 j).2 (idx4 j).1 := fun e =>
            hj (idx4.injective (Prod.ext (QPath.ba.inj e).2 (QPath.ba.inj e).1)).symm
          exact if_neg hne
      rw [hbp_sum u]; refine Finset.sum_eq_zero fun k _ => ?_
      suffices hz : (biproduct.π (fun _ : Fin 4 => fgP 2) k).hom.hom u = 0 by rw [hz, map_zero]
      obtain ⟨h0, h1, ha, hb, hba⟩ := (mem_proj2 _).mp ((biproduct.π (fun _ : Fin 4 => fgP 2) k).hom.hom u).2
      apply Subtype.ext; refine qAlg_ext fun p => by
        let uk : projSubmod 2 := (biproduct.π (fun _ : Fin 4 => fgP 2) k).hom.hom u
        change uk.1 p = 0
        cases p
        exacts [h0, h1, hk k, ha _, hb _, hba _ _]
    · rintro ⟨v0, v1, v2⟩
      have hv2 : v2 = 0 := funext fun i => Fin.elim0 i; subst hv2
      let x : QAlg := v0 • qbasis .e0 + v1 0 • qbasis (.a 0) + v1 1 • qbasis (.a 1)
      have hx : ∀ p, x p = v0 * qbasis .e0 p + v1 0 * qbasis (.a 0) p + v1 1 * qbasis (.a 1) p :=
        fun _ => rfl
      let rx : (fgP 0).obj := ⟨x, (mem_proj0 x).mpr ⟨by simp [hx, qbasis_apply],
        by simp [hx, qbasis_apply], fun _ => by simp [hx, qbasis_apply]⟩⟩
      refine ⟨rx, (hgB_app rx).trans ?_⟩
      refine Prod.ext (by change x .e0 = v0; simp [hx, qbasis_apply])
        (Prod.ext (funext fun s => by change x (.a s) = v1 s; fin_cases s <;> simp [hx, qbasis_apply])
          (funext fun i => Fin.elim0 i))
    · ext r; constructor
      · rintro ⟨u, rfl⟩
        exact ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hfBgB) u
      · intro hr
        have hr' : gB.hom.hom r = 0 := hr; rw [hgB_app] at hr'
        obtain ⟨h1, h2, hb⟩ := (mem_proj0 r.1).mp r.2
        have h0 : r.1 .e0 = 0 := congr_arg Prod.fst hr'
        have ha : ∀ s, r.1 (.a s) = 0 := fun s =>
          congr_arg (fun z : RepCarrier w1Rep => z.2.1 s) hr'
        refine ⟨∑ k : Fin 4, (biproduct.ι (fun _ : Fin 4 => fgP 2) k).hom.hom
          (r.1 (.ba (idx4 k).2 (idx4 k).1) • pIdem 2), ?_⟩
        rw [_root_.map_sum (biproduct.desc fB_i).hom.hom]
        have hterm : ∀ k : Fin 4, (biproduct.desc fB_i).hom.hom
            ((biproduct.ι (fun _ : Fin 4 => fgP 2) k).hom.hom
              (r.1 (.ba (idx4 k).2 (idx4 k).1) • pIdem 2)) =
            (fB_i k).hom.hom (r.1 (.ba (idx4 k).2 (idx4 k).1) • pIdem 2) := fun k =>
          ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom (biproduct.ι_desc fB_i k)) _
        simp only [hterm]
        apply Subtype.ext; refine qAlg_ext fun p => ?_
        rw [hproj0_sum]; simp only [hfB_app]
        have he2 : ∀ c : ℂ, (c • pIdem 2).1 .e2 = c := fun c => by
          change c * qbasis (idemPath 2) .e2 = c; simp [idemPath, qbasis_apply]
        simp only [he2]
        cases p with
        | e0 => simp [h0]
        | e1 => simp [h1]
        | e2 => simp [h2]
        | a s => simp [ha s]
        | b t => simp [hb t]
        | ba t s =>
            rw [Finset.sum_eq_single (idx4.symm (s, t)) (fun k _ hk => ?_)
              (fun h => absurd (Finset.mem_univ _) h)]
            · simp [idx4.apply_symm_apply]
            · refine if_neg fun e => hk ?_
              exact (idx4.symm_apply_eq.mpr (Prod.ext (QPath.ba.inj e).2 (QPath.ba.inj e).1)).symm
  have hP2W2 : ∀ φ : fgP 2 ⟶ W2, φ = 0 := fun φ => by
    apply (homFromP 2 W2).injective; rw [map_zero]; apply Subtype.ext
    have hz : repSmul w2Rep (qbasis .e2) ((homFromP 2 W2) φ).1 = ((homFromP 2 W2) φ).1 :=
      ((homFromP 2 W2) φ).2
    have h1 : ((homFromP 2 W2) φ).1.2.1 = 0 := by
      have := (congr_arg (fun z : RepCarrier w2Rep => z.2.1) hz).symm
      simp [repSmul, qbasis_apply] at this; exact this
    exact Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext h1 (funext fun i => Fin.elim0 i))
  let fC_i : Fin 2 → (fgP 2 ⟶ fgP 1) := fun t => InducedCategory.homMk (ModuleCat.ofHom (pMulB t))
  have hfC_app : ∀ (j : Fin 2) (r : projSubmod 2) (p : QPath),
      ((fC_i j).hom.hom r).1 p = if p = QPath.b j then r.1 .e2 else 0 := fun j r p => by
    change qmul r.1 (qbasis (.b j)) p = _
    cases p with
    | b t =>
        by_cases h : t = j
        · subst h; simp [qmul, qbasis_apply]
        · have hne : QPath.b t ≠ QPath.b j := fun e => h (QPath.b.inj e)
          rw [if_neg hne]; simp [qmul, qbasis_apply, hne]
    | _ => simp [qmul, qbasis_apply]
  let gC : fgP 1 ⟶ W2 := (homFromP 1 W2).symm ⟨(0, 1, 0), by
    change repSmul w2Rep (qbasis .e1) (0, 1, 0) = (0, 1, 0)
    exact Prod.ext (funext fun i => Fin.elim0 i)
      (Prod.ext (by simp [repSmul, qbasis_apply]) (funext fun i => Fin.elim0 i))⟩
  have hgC_app : ∀ r : (fgP 1).obj, gC.hom.hom r = (0, r.1 .e1, 0) := fun r => by
    change repSmul w2Rep r.1 (0, 1, 0) = _
    exact Prod.ext (funext fun i => Fin.elim0 i)
      (Prod.ext (by simp [repSmul]) (funext fun i => Fin.elim0 i))
  have hfCgC : biproduct.desc fC_i ≫ gC = 0 := by
    apply biproduct.hom_ext'; intro t; exact hP2W2 _
  have hSEC : (ShortComplex.mk (biproduct.desc fC_i) gC hfCgC).ShortExact := by
    refine mk_fg_shortExact (biproduct.desc fC_i) gC ?_ ?_ ?_
    · rw [injective_iff_map_eq_zero]; intro u hu
      have hk : ∀ t : Fin 2, ((biproduct.π (fun _ : Fin 2 => fgP 2) t).hom.hom u).1 .e2 = 0 := fun t => by
        have hsum : (∑ j : Fin 2, (fC_i j).hom.hom
            ((biproduct.π (fun _ : Fin 2 => fgP 2) j).hom.hom u)) = 0 := by
          have h1 := hu; rw [hbp_sum u, _root_.map_sum (biproduct.desc fC_i).hom.hom] at h1
          refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
          exact (ConcreteCategory.congr_hom
            (congr_arg InducedCategory.Hom.hom (biproduct.ι_desc fC_i j)) _).symm
        have hval := congr_arg (fun r : projSubmod 1 => r.1 (.b t)) hsum
        change (∑ j : Fin 2, (fC_i j).hom.hom _).1 _ = 0 at hval
        rw [hproj1_sum] at hval
        have hfc : ∀ j : Fin 2, ((fC_i j).hom.hom ((biproduct.π (fun _ : Fin 2 => fgP 2) j).hom.hom u)).1
            (.b t) = if QPath.b t = QPath.b j then
              ((biproduct.π (fun _ : Fin 2 => fgP 2) j).hom.hom u).1 .e2 else 0 :=
          fun j => hfC_app j _ _
        simp only [hfc] at hval
        rw [Finset.sum_eq_single t (fun j _ hj => if_neg (fun e => hj (QPath.b.inj e).symm))
          (fun h => absurd (Finset.mem_univ _) h)] at hval
        simpa using hval
      rw [hbp_sum u]; refine Finset.sum_eq_zero fun t _ => ?_
      suffices hz : (biproduct.π (fun _ : Fin 2 => fgP 2) t).hom.hom u = 0 by rw [hz, map_zero]
      obtain ⟨h0, h1, ha, hb, hba⟩ := (mem_proj2 _).mp ((biproduct.π (fun _ : Fin 2 => fgP 2) t).hom.hom u).2
      apply Subtype.ext; refine qAlg_ext fun p => by
        let ut : projSubmod 2 := (biproduct.π (fun _ : Fin 2 => fgP 2) t).hom.hom u
        change ut.1 p = 0
        cases p
        exacts [h0, h1, hk t, ha _, hb _, hba _ _]
    · rintro ⟨v0, v1, v2⟩
      have hv0 : v0 = 0 := funext fun i => Fin.elim0 i
      have hv2 : v2 = 0 := funext fun i => Fin.elim0 i
      subst hv0; subst hv2
      refine ⟨v1 • pIdem 1, ?_⟩
      let rv : (fgP 1).obj := v1 • pIdem 1
      refine (hgC_app rv).trans ?_
      exact Prod.ext (funext fun i => Fin.elim0 i)
        (Prod.ext (by change v1 * qbasis (idemPath 1) .e1 = v1; simp [idemPath, qbasis_apply])
          (funext fun i => Fin.elim0 i))
    · ext r; constructor
      · rintro ⟨u, rfl⟩
        exact ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hfCgC) u
      · intro hr
        have hr' : gC.hom.hom r = 0 := hr; rw [hgC_app] at hr'
        obtain ⟨h0, h2, ha, hba⟩ := (mem_proj1 r.1).mp r.2
        have h1 : r.1 .e1 = 0 := congr_arg (fun z : RepCarrier w2Rep => z.2.1) hr'
        refine ⟨∑ t : Fin 2, (biproduct.ι (fun _ : Fin 2 => fgP 2) t).hom.hom (r.1 (.b t) • pIdem 2), ?_⟩
        rw [_root_.map_sum (biproduct.desc fC_i).hom.hom]
        have hterm : ∀ t : Fin 2, (biproduct.desc fC_i).hom.hom
            ((biproduct.ι (fun _ : Fin 2 => fgP 2) t).hom.hom (r.1 (.b t) • pIdem 2)) =
            (fC_i t).hom.hom (r.1 (.b t) • pIdem 2) := fun t =>
          ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom (biproduct.ι_desc fC_i t)) _
        simp only [hterm]
        apply Subtype.ext; refine qAlg_ext fun p => ?_
        rw [hproj1_sum]; simp only [hfC_app]
        have he2 : ∀ c : ℂ, (c • pIdem 2).1 .e2 = c := fun c => by
          change c * qbasis (idemPath 2) .e2 = c; simp [idemPath, qbasis_apply]
        simp only [he2]
        cases p with
        | b t =>
            rw [Finset.sum_eq_single t (fun j _ hj => if_neg (fun e => hj (QPath.b.inj e).symm))
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        | _ => simp [h0, h1, h2, ha, hba]
  -- Deduce remaining two Exts: `Ext¹(W2, W1) = 0` and `Ext¹(W2, W3) = 0` from `hSEC`!
  have hW2W1e : ∀ α : Ext W2 W1 1, α = 0 := fun α => by
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hSEC W1 α (Ext.eq_zero_of_projective _) (add_zero 1)
    obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
    have hu0 : u = 0 := by
      apply biproduct.hom_ext'; intro t; rw [comp_zero]; exact hP2W1 _
    rw [← hβ, hu0, Ext.mk₀_zero, Ext.comp_zero]
  have hW2W3e : ∀ α : Ext W2 W3 1, α = 0 := fun α => by
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hSEC W3 α (Ext.eq_zero_of_projective _) (add_zero 1)
    obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
    let c : Fin 2 → ℂ := fun t => ((homFromP 2 W3) (biproduct.ι (fun _ : Fin 2 => fgP 2) t ≫ u)).1.2.2
    let v1 : w3Rep.V1 := fun q => if q = ((0, 0), 0) then c 0 else if q = ((0, 1), 0) then c 1 else 0
    let w : fgP 1 ⟶ W3 := (homFromP 1 W3).symm ⟨(0, v1, 0), by
      change repSmul w3Rep (qbasis .e1) (0, v1, 0) = (0, v1, 0)
      exact Prod.ext (by simp [repSmul, qbasis_apply])
        (Prod.ext (by simp [repSmul, qbasis_apply]) (by simp [repSmul, qbasis_apply]))⟩
    have hfw : biproduct.desc fC_i ≫ w = u := by
      apply biproduct.hom_ext'; intro t; apply (homFromP 2 W3).injective; apply Subtype.ext
      have hz : repSmul w3Rep (qbasis .e2) ((homFromP 2 W3) (biproduct.ι (fun _ : Fin 2 => fgP 2) t ≫ u)).1 = _ := ((homFromP 2 W3) (biproduct.ι (fun _ : Fin 2 => fgP 2) t ≫ u)).2
      have hu0 : ((homFromP 2 W3) (biproduct.ι (fun _ : Fin 2 => fgP 2) t ≫ u)).1.1 = 0 := by
        have := (congr_arg Prod.fst hz).symm; simp [repSmul, qbasis_apply] at this; exact this
      have hu1 : ((homFromP 2 W3) (biproduct.ι (fun _ : Fin 2 => fgP 2) t ≫ u)).1.2.1 = 0 := by
        have := (congr_arg (fun z : RepCarrier w3Rep => z.2.1) hz).symm
        simp [repSmul, qbasis_apply] at this; exact this
      have hcomp_t : (biproduct.ι (fun _ : Fin 2 => fgP 2) t ≫ biproduct.desc fC_i ≫ w) =
          fC_i t ≫ w := by rw [biproduct.ι_desc_assoc]
      rw [hcomp_t]
      change repSmul w3Rep ((fC_i t).hom.hom (pIdem 2)).1 (0, v1, 0) = _
      have he1_0 : ((fC_i t).hom.hom (pIdem 2)).1 .e1 = 0 := by simp [hfC_app]
      refine Prod.ext (by rw [hu0]; simp [repSmul, map_zero])
        (Prod.ext (by rw [hu1]; simp [repSmul, map_zero, he1_0]) ?_)
      have h22 : (repSmul w3Rep ((fC_i t).hom.hom (pIdem 2)).1 (0, v1, 0)).2.2 =
          ((fC_i t).hom.hom (pIdem 2)).1 (.b 0) • w3Rep.β 0 v1 +
          ((fC_i t).hom.hom (pIdem 2)).1 (.b 1) • w3Rep.β 1 v1 := by
        simp [repSmul, map_zero]
      rw [h22]; change _ = c t
      rw [hfC_app, hfC_app]
      have hp2e : (pIdem 2).1 .e2 = 1 := by simp [pIdem, idemPath, qbasis_apply]
      rw [hp2e]
      fin_cases t <;> simp [w3Rep, v1, Fin.sum_univ_two]
    rw [← hβ, ← hfw, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      hSEC.extClass_comp, Ext.zero_comp]
  exact ⟨hdW1, hdW2, hdW3, hW1nz, hW2nz, hW3nz, hW1end, hW2end, hW3end,
    hW1W2, hW1W3, hW3W2, hW1e, hW2e, hW3e, hW1W2e, hW1W3e, hW3W2e, hW3W1e, hW2W1e, hW2W3e,
    ⟨fA, gA_i, hfAgA, hSEA, hgA_li, hgA_fr⟩,
    ⟨_, _, hfBgB, hSEB⟩, ⟨_, _, hfCgC, hSEC⟩⟩

private lemma exists_successor_regularSilting :
    ∃ (T : Db) (m : ℤ), IsRegularSilting T ∧ IsSiltingSuccessor ((regBoundedObj QAlg)⟦m⟧) T := by
  let _ := hasExt_FG
  obtain ⟨hdP0, hdP1, hdP2⟩ := dimVec_fgP
  have : FiniteDimensional ℂ w1Rep.V0 := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have : FiniteDimensional ℂ w1Rep.V1 := inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  have : FiniteDimensional ℂ w1Rep.V2 := inferInstanceAs (FiniteDimensional ℂ (Fin 0 → ℂ))
  have : FiniteDimensional ℂ w2Rep.V0 := inferInstanceAs (FiniteDimensional ℂ (Fin 0 → ℂ))
  have : FiniteDimensional ℂ w2Rep.V1 := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have : FiniteDimensional ℂ w2Rep.V2 := inferInstanceAs (FiniteDimensional ℂ (Fin 0 → ℂ))
  have : FiniteDimensional ℂ w3Rep.V0 :=
    inferInstanceAs (FiniteDimensional ℂ ((Fin 2 × Fin 2) → ℂ))
  have : FiniteDimensional ℂ w3Rep.V1 :=
    inferInstanceAs (FiniteDimensional ℂ (((Fin 2 × Fin 2) × Fin 2) → ℂ))
  have : FiniteDimensional ℂ w3Rep.V2 := inferInstanceAs (FiniteDimensional ℂ ℂ)
  let W1 : FGModuleCat.{0} QAlg := repToFG w1Rep
  let W2 : FGModuleCat.{0} QAlg := repToFG w2Rep
  let W3 : FGModuleCat.{0} QAlg := repToFG w3Rep
  have hdW1 : dimVec W1 = (1, 2, 0) := by
    rw [dimVec_rep]; simp [w1Rep]
  have hdW2 : dimVec W2 = (0, 1, 0) := by
    rw [dimVec_rep]; simp [w2Rep]
  have hdW3 : dimVec W3 = (4, 8, 1) := by
    rw [dimVec_rep]; simp [w3Rep]
  obtain ⟨hdW1, hdW2, hdW3, hW1nz, hW2nz, hW3nz, hW1end, hW2end, hW3end,
    hW1W2, hW1W3, hW3W2, hW1e, hW2e, hW3e, hW1W2e, hW1W3e, hW3W2e, hW3W1e, hW2W1e, hW2W3e,
    ⟨fA, gA_i, _, hSEA, hgA_li, hgA_fr⟩,
    ⟨fB, gB, h0B, hSEB⟩, ⟨fC, gC, h0C, hSEC⟩⟩ := w123_ses_data
  have hP2W1 : ∀ φ : fgP 2 ⟶ W1, φ = 0 := fun φ => by
    apply (homFromP 2 W1).injective; rw [map_zero]; apply Subtype.ext
    have hz : repSmul w1Rep (qbasis .e2) ((homFromP 2 W1) φ).1 = ((homFromP 2 W1) φ).1 :=
      ((homFromP 2 W1) φ).2
    have h0 : ((homFromP 2 W1) φ).1.1 = 0 := by
      have := (congr_arg Prod.fst hz).symm; simp [repSmul, qbasis_apply] at this; exact this
    have h1 : ((homFromP 2 W1) φ).1.2.1 = 0 := by
      have := (congr_arg (fun z : RepCarrier w1Rep => z.2.1) hz).symm
      simp [repSmul, qbasis_apply] at this; exact this
    exact Prod.ext h0 (Prod.ext h1 (funext fun i => Fin.elim0 i))
  have hP2W2 : ∀ φ : fgP 2 ⟶ W2, φ = 0 := fun φ => by
    apply (homFromP 2 W2).injective; rw [map_zero]; apply Subtype.ext
    have hz : repSmul w2Rep (qbasis .e2) ((homFromP 2 W2) φ).1 = ((homFromP 2 W2) φ).1 :=
      ((homFromP 2 W2) φ).2
    have h1 : ((homFromP 2 W2) φ).1.2.1 = 0 := by
      have := (congr_arg (fun z : RepCarrier w2Rep => z.2.1) hz).symm
      simp [repSmul, qbasis_apply] at this; exact this
    exact Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext h1 (funext fun i => Fin.elim0 i))
  -- Assemble the 4 silting objects `T' → V1 → V2 → V3 = (regBoundedObj QAlg)⟦1⟧`!
  obtain ⟨hW1bnz, hW1bend⟩ := end_scalar_modB hW1end hW1nz
  obtain ⟨hW2bnz, hW2bend⟩ := end_scalar_modB hW2end hW2nz
  obtain ⟨hW3bnz, hW3bend⟩ := end_scalar_modB hW3end hW3nz
  have hPnz : ∀ i : Fin 3, ¬ IsZero (fgP i) := fun i hz => by
    fin_cases i
    · exact absurd (congr_arg Prod.fst (((isZero_iff_dimVec (fgP 0)).mp hz).symm.trans hdP0))
        (by norm_num)
    · exact absurd (congr_arg (fun z => z.2.1) (((isZero_iff_dimVec (fgP 1)).mp hz).symm.trans hdP1))
        (by norm_num)
    · exact absurd (congr_arg (fun z => z.2.2) (((isZero_iff_dimVec (fgP 2)).mp hz).symm.trans hdP2))
        (by norm_num)
  have hPbnz : ∀ i : Fin 3, ¬ IsZero (modB (fgP i)) := fun i hz =>
    hPnz i ((Limits.IsZero.iff_id_eq_zero _).mpr ((mapBEquiv _ _).injective
      (by rw [mapBEquiv_apply, mapBEquiv_apply, mapB_id, mapB_zero]; exact hz.eq_of_src _ _)))
  have hPend : ∀ i : Fin 3, ∀ f : modB (fgP i) ⟶ modB (fgP i), ∃ c : ℂ, f = c • 𝟙 _ := fun i =>
    (end_scalar_modB (by
      rw [LinearEquiv.finrank_eq (homFromP i (fgP i))]
      fin_cases i
      · exact Int.ofNat.inj (congr_arg Prod.fst hdP0)
      · exact Int.ofNat.inj (congr_arg (fun z => z.2.1) hdP1)
      · exact Int.ofNat.inj (congr_arg (fun z => z.2.2) hdP2)) (hPnz i)).2
  have hPs_nz : ∀ i : Fin 3, ¬ IsZero ((modB (fgP i))⟦(1 : ℤ)⟧) := fun i hz =>
    hPbnz i <| (Limits.IsZero.iff_id_eq_zero _).mpr <|
      (shiftFunctor Db (1 : ℤ)).map_injective
        (by rw [CategoryTheory.Functor.map_id, Functor.map_zero]; exact hz.eq_of_src _ _)
  have hPs_end : ∀ i : Fin 3, ∀ f : (modB (fgP i))⟦(1 : ℤ)⟧ ⟶ (modB (fgP i))⟦(1 : ℤ)⟧,
      ∃ c : ℂ, f = c • 𝟙 _ := fun i f => by
    obtain ⟨g, rfl⟩ := (shiftFunctor Db (1 : ℤ)).map_surjective f
    obtain ⟨c, rfl⟩ := hPend i g
    refine ⟨c, ?_⟩
    apply ObjectProperty.hom_ext
    have hmap : ∀ {X Y : Db} (α : X ⟶ Y), ((shiftFunctor Db (1 : ℤ)).map α).hom =
        (dbShiftObjIso X 1).hom ≫ (shiftFunctor DC (1 : ℤ)).map α.hom ≫ (dbShiftObjIso Y 1).inv :=
      fun {X Y} α => by
        have h : α.hom⟦(1 : ℤ)⟧' ≫ (dbShiftObjIso Y 1).inv =
            (dbShiftObjIso X 1).inv ≫ ((shiftFunctor Db (1 : ℤ)).map α).hom :=
          (DerivedCategory.TStructure.t.bounded.ι.commShiftIso (1 : ℤ)).inv.naturality α
        simpa [Category.assoc] using congr_arg ((dbShiftObjIso X 1).hom ≫ ·) h.symm
    change ((shiftFunctor Db (1 : ℤ)).map (c • 𝟙 (modB (fgP i)))).hom =
      c • 𝟙 (((modB (fgP i))⟦(1 : ℤ)⟧).obj)
    rw [hmap]
    change (dbShiftObjIso _ 1).hom ≫ (shiftFunctor DC (1 : ℤ)).map (c • 𝟙 _) ≫
      (dbShiftObjIso _ 1).inv = c • 𝟙 _
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.hom_inv_id]
  have hzeroB : ∀ {A B : FGModuleCat.{0} QAlg}, (∀ φ : A ⟶ B, φ = 0) → ∀ f : modB A ⟶ modB B, f = 0 :=
    fun h f => by obtain ⟨g, rfl⟩ := (mapBEquiv _ _).surjective f; rw [h g, mapBEquiv_apply, mapB_zero]
  have hP0W2 : ∀ φ : fgP 0 ⟶ W2, φ = 0 := fun φ => by
    apply (homFromP 0 W2).injective; rw [map_zero]; apply Subtype.ext
    have hz : repSmul w2Rep (qbasis .e0) ((homFromP 0 W2) φ).1 = ((homFromP 0 W2) φ).1 :=
      ((homFromP 0 W2) φ).2
    have h1 : ((homFromP 0 W2) φ).1.2.1 = 0 := by
      have := (congr_arg (fun z : RepCarrier w2Rep => z.2.1) hz).symm
      simp [repSmul, qbasis_apply] at this; exact this
    exact Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext h1 (funext fun i => Fin.elim0 i))
  have hPs_mod0 : ∀ i : Fin 3, ∀ M : FGModuleCat.{0} QAlg, ∀ f : (modB (fgP i))⟦(1 : ℤ)⟧ ⟶ modB M, f = 0 :=
    fun i M f => by
      let e := ((shiftFunctorAdd' Db 1 (-1) 0 (by omega)).app (modB (fgP i))).symm ≪≫
        (shiftFunctorZero Db ℤ).app (modB (fgP i))
      have h0 : e.inv ≫ (shiftFunctor Db (-1 : ℤ)).map f = 0 :=
        hom_modB_shift_neg (fgP i) M (by omega) _
      have h1 : (shiftFunctor Db (-1 : ℤ)).map f = 0 := by simpa using congr_arg (e.hom ≫ ·) h0
      exact (shiftFunctor Db (-1 : ℤ)).map_injective (by rwa [Functor.map_zero])
  have hPs_mod_pos : ∀ {i : Fin 3} {M : FGModuleCat.{0} QAlg}, (∀ φ : fgP i ⟶ M, φ = 0) →
      ∀ n : ℤ, 0 < n → ∀ f : (modB (fgP i))⟦(1 : ℤ)⟧ ⟶ (modB M)⟦n⟧, f = 0 := by
    intro i M h0 n hn f
    let e1 := ((shiftFunctorAdd' Db 1 (-1) 0 (by omega)).app (modB (fgP i))).symm ≪≫
      (shiftFunctorZero Db ℤ).app (modB (fgP i))
    let e2 := ((shiftFunctorAdd' Db n (-1) (n - 1) (by omega)).app (modB M)).symm
    let g : modB (fgP i) ⟶ (modB M)⟦n - 1⟧ :=
      e1.inv ≫ (shiftFunctor Db (-1 : ℤ)).map f ≫ e2.hom
    have hg0 : g = 0 := by
      by_cases h1 : n = 1
      · have heq : n - 1 = 0 := by omega
        let ez : (modB M)⟦n - 1⟧ ≅ modB M :=
          eqToIso (by rw [heq]) ≪≫ (shiftFunctorZero Db ℤ).app (modB M)
        have hz := hzeroB h0 (g ≫ ez.hom)
        simpa using congr_arg (· ≫ ez.inv) hz
      · exact hom_modB_pos_zero (fun _ => Ext.eq_zero_of_projective _) (by omega) g
    have : (shiftFunctor Db (-1 : ℤ)).map f = 0 := by
      simpa [g] using congr_arg (fun x => e1.hom ≫ x ≫ e2.inv) hg0
    exact (shiftFunctor Db (-1 : ℤ)).map_injective (by rwa [Functor.map_zero])
  have hmod_Ps_pos : ∀ (M : FGModuleCat.{0} QAlg) (i : Fin 3) (n : ℤ), 0 < n →
      ∀ f : modB M ⟶ ((modB (fgP i))⟦(1 : ℤ)⟧)⟦n⟧, f = 0 := fun M i n hn f => by
    let e := ((shiftFunctorAdd' Db 1 n (n + 1) (by omega)).app (modB (fgP i))).symm
    have h0 := hom_modB_shift_ge_two M (fgP i) (by omega) (f ≫ e.hom)
    simpa using congr_arg (· ≫ e.inv) h0
  have hPs_Ps_pos : ∀ (i j : Fin 3) (n : ℤ), 0 < n →
      ∀ f : (modB (fgP i))⟦(1 : ℤ)⟧ ⟶ ((modB (fgP j))⟦(1 : ℤ)⟧)⟦n⟧, f = 0 := fun i j n hn f => by
    let e := (shiftFunctorComm Db (1 : ℤ) n).app (modB (fgP j))
    obtain ⟨g, hg⟩ := (shiftFunctor Db (1 : ℤ)).map_surjective (f ≫ e.hom)
    rw [hom_modB_pos_zero (fun _ => Ext.eq_zero_of_projective _) hn g, Functor.map_zero] at hg
    simpa using congr_arg (· ≫ e.inv) hg.symm
  have hPs_Ps0 : ∀ {i j : Fin 3}, i < j →
      ∀ f : (modB (fgP i))⟦(1 : ℤ)⟧ ⟶ (modB (fgP j))⟦(1 : ℤ)⟧, f = 0 := fun hij f => by
    obtain ⟨g, rfl⟩ := (shiftFunctor Db (1 : ℤ)).map_surjective f
    rw [hzeroB (hom_fgP_zero hij) g, Functor.map_zero]
  let Tp : Db := modB W1 ⊞ (modB W3 ⊞ modB W2)
  let V1 : Db := (modB (fgP 2))⟦(1 : ℤ)⟧ ⊞ (modB W1 ⊞ modB W2)
  let V2 : Db := (modB (fgP 0))⟦(1 : ℤ)⟧ ⊞ ((modB (fgP 2))⟦(1 : ℤ)⟧ ⊞ modB W2)
  let V3 : Db := (regBoundedObj QAlg)⟦(1 : ℤ)⟧
  have hubTp : UpperBrickTriple (modB W1) (modB W3) (modB W2) :=
    ⟨hW1bnz, hW3bnz, hW2bnz, hW1bend, hW3bend, hW2bend,
      hzeroB hW1W3, hzeroB hW1W2, hzeroB hW3W2⟩
  have hubV1 : UpperBrickTriple ((modB (fgP 2))⟦(1 : ℤ)⟧) (modB W1) (modB W2) :=
    ⟨hPs_nz 2, hW1bnz, hW2bnz, hPs_end 2, hW1bend, hW2bend,
      hPs_mod0 2 W1, hPs_mod0 2 W2, hzeroB hW1W2⟩
  have hubV2 : UpperBrickTriple ((modB (fgP 0))⟦(1 : ℤ)⟧) ((modB (fgP 2))⟦(1 : ℤ)⟧) (modB W2) :=
    ⟨hPs_nz 0, hPs_nz 2, hW2bnz, hPs_end 0, hPs_end 2, hW2bend,
      hPs_Ps0 (by omega), hPs_mod0 0 W2, hPs_mod0 2 W2⟩
  have hubV3 : UpperBrickTriple ((modB (fgP 0))⟦(1 : ℤ)⟧) ((modB (fgP 1))⟦(1 : ℤ)⟧)
      ((modB (fgP 2))⟦(1 : ℤ)⟧) :=
    ⟨hPs_nz 0, hPs_nz 1, hPs_nz 2, hPs_end 0, hPs_end 1, hPs_end 2,
      hPs_Ps0 (by omega), hPs_Ps0 (by omega), hPs_Ps0 (by omega)⟩
  let eV3 : V3 ≅ (modB (fgP 0))⟦(1 : ℤ)⟧ ⊞ ((modB (fgP 1))⟦(1 : ℤ)⟧ ⊞ (modB (fgP 2))⟦(1 : ℤ)⟧) :=
    (shiftFunctor Db (1 : ℤ)).mapIso (isoB regDecompIso ≪≫ biprodModBIso _ _ ≪≫
      biprod.mapIso (Iso.refl _) (biprodModBIso _ _)) ≪≫
    (let addBip : ∀ X Y : Db, (X ⊞ Y)⟦(1 : ℤ)⟧ ≅ X⟦(1 : ℤ)⟧ ⊞ Y⟦(1 : ℤ)⟧ := fun X Y =>
       { hom := biprod.lift ((shiftFunctor Db (1 : ℤ)).map biprod.fst)
           ((shiftFunctor Db (1 : ℤ)).map biprod.snd)
         inv := biprod.desc ((shiftFunctor Db (1 : ℤ)).map biprod.inl)
           ((shiftFunctor Db (1 : ℤ)).map biprod.inr)
         hom_inv_id := by
           rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
             biprod.total, CategoryTheory.Functor.map_id]
         inv_hom_id := by
           apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
             simp [← Functor.map_comp, CategoryTheory.Functor.map_id] }
     addBip _ _ ≪≫ biprod.mapIso (Iso.refl _) (addBip _ _))
  let swap12 : ∀ A B C : Db, A ⊞ (B ⊞ C) ≅ B ⊞ (A ⊞ C) := fun A B C =>
    (biprod.associator A B C).symm ≪≫ biprod.mapIso (biprod.braiding A B) (Iso.refl C) ≪≫
      biprod.associator B A C
  let swap23 : ∀ A B C : Db, A ⊞ (B ⊞ C) ≅ C ⊞ (B ⊞ A) := fun A B C =>
    { hom := biprod.lift (biprod.snd ≫ biprod.snd)
        (biprod.lift (biprod.snd ≫ biprod.fst) biprod.fst)
      inv := biprod.lift (biprod.snd ≫ biprod.snd)
        (biprod.lift (biprod.snd ≫ biprod.fst) biprod.fst)
      hom_inv_id := by
        apply biprod.hom_ext
        · simp
        · apply biprod.hom_ext <;> simp
      inv_hom_id := by
        apply biprod.hom_ext
        · simp
        · apply biprod.hom_ext <;> simp }
  -- `V3 = (regBoundedObj QAlg)⟦1⟧` is basic silting!
  have hV3silt : IsBasicSilting V3 :=
    ⟨isBasic_of_iso (upperBrick_props hubV3).2.2.2.1 eV3.symm,
      fun n hn f => by
        have h0 := presilting_triple (hPs_Ps_pos 0 0) (hPs_Ps_pos 0 1) (hPs_Ps_pos 0 2)
          (hPs_Ps_pos 1 0) (hPs_Ps_pos 1 1) (hPs_Ps_pos 1 2)
          (hPs_Ps_pos 2 0) (hPs_Ps_pos 2 1) (hPs_Ps_pos 2 2) n hn
          (eV3.inv ≫ f ≫ (shiftFunctor Db n).map eV3.hom)
        simpa [← Functor.map_comp] using
          congr_arg (fun g => eV3.hom ≫ g ≫ (shiftFunctor Db n).map eV3.inv) h0,
      fun Z => inThick_trans
        (InThickClosure.of_iso (InThickClosure.shift InThickClosure.self (-1))
          (((shiftFunctorAdd' Db 1 (-1) 0 (by omega)).app _).symm ≪≫ (shiftFunctorZero Db ℤ).app _))
        (regBounded_generates Z)⟩
  -- Helper for twice-rotated SES `0 → P2^r → Pi → W → 0`: gives `W ⟶ (P2⟦1⟧)^r ⟶ Pi⟦1⟧ ⟶ W⟦1⟧`!
  have hmk_rot2 : ∀ {r : ℕ} {i : Fin 3} {W : FGModuleCat.{0} QAlg} {M2 : Db}
      {fS : fgPow (fgP 2) r ⟶ fgP i} {gS : fgP i ⟶ W} {h0S : fS ≫ gS = 0}
      (hSE : (ShortComplex.mk fS gS h0S).ShortExact) (hi2 : i < 2)
      (hfac2 : ∀ u : modB W ⟶ M2,
        ∃ v : (⨁ fun _ : Fin r => (modB (fgP 2))⟦(1 : ℤ)⟧) ⟶ M2,
          ((sesTriangleB hSE).mor₃ ≫
            (shiftFunctor Db (1 : ℤ)).map (modBPowIso (fgP 2) r).hom ≫
            (biproduct.lift fun j => (shiftFunctor Db (1 : ℤ)).map
              (biproduct.π (fun _ : Fin r => modB (fgP 2)) j))) ≫ v = u),
      ∃ (f : modB W ⟶ ⨁ fun _ : Fin r => (modB (fgP 2))⟦(1 : ℤ)⟧)
        (g : (⨁ fun _ : Fin r => (modB (fgP 2))⟦(1 : ℤ)⟧) ⟶ (modB (fgP i))⟦(1 : ℤ)⟧)
        (h : (modB (fgP i))⟦(1 : ℤ)⟧ ⟶ (modB W)⟦(1 : ℤ)⟧),
        IsMinimalLeftAddApprox ((modB (fgP 2))⟦(1 : ℤ)⟧ ⊞ M2) f ∧
        Triangle.mk f g h ∈ distTriang Db := by
    intro r i W M2 fS gS h0S hSE hi2 hfac2
    let S := ShortComplex.mk fS gS h0S
    let eS : (modB (fgPow (fgP 2) r))⟦(1 : ℤ)⟧ ≅ ⨁ fun _ : Fin r => (modB (fgP 2))⟦(1 : ℤ)⟧ :=
      (shiftFunctor Db (1 : ℤ)).mapIso (modBPowIso (fgP 2) r) ≪≫
      { hom := biproduct.lift fun j => (shiftFunctor Db (1 : ℤ)).map
          (biproduct.π (fun _ : Fin r => modB (fgP 2)) j)
        inv := biproduct.desc fun j => (shiftFunctor Db (1 : ℤ)).map
          (biproduct.ι (fun _ : Fin r => modB (fgP 2)) j)
        hom_inv_id := by
          rw [biproduct.lift_desc]
          simp only [← Functor.map_comp]
          rw [← Functor.map_sum, biproduct.total, CategoryTheory.Functor.map_id]
        inv_hom_id := by
          apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext; intro b
          simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π,
            ← Functor.map_comp, Category.id_comp]
          by_cases hab : a = b
          · subst hab; rw [biproduct.ι_π_self, CategoryTheory.Functor.map_id, biproduct.ι_π_self]
          · rw [biproduct.ι_π_ne _ hab, Functor.map_zero, biproduct.ι_π_ne _ hab] }
    let b : Fin r → (modB S.X₃ ⟶ (modB (fgP 2))⟦(1 : ℤ)⟧) := fun j =>
      (sesTriangleB hSE).mor₃ ≫
        (shiftFunctor Db (1 : ℤ)).map (mapB (biproduct.π (fun _ : Fin r => fgP 2) j))
    have hfeq : (sesTriangleB hSE).mor₃ ≫ eS.hom = biproduct.lift b :=
      biproduct.hom_ext _ _ fun j =>
        ((Category.assoc _ _ _).trans (congr_arg ((sesTriangleB hSE).mor₃ ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congr_arg _ (biproduct.lift_π _ j)).trans
              (((shiftFunctor Db (1 : ℤ)).map_comp _ _).symm.trans
                (congr_arg _ (biproduct.lift_π _ j))))))).trans (biproduct.lift_π b j).symm
    -- Show `b` is a `ℂ`-basis of `modB S.X₃ ⟶ (modB (fgP 2))⟦1⟧` using `hSE`'s contravariant Ext!
    have hδ_bij : ∀ (N : FGModuleCat.{0} QAlg) (α : Ext S.X₃ N 1),
        ∃ φ : fgPow (fgP 2) r ⟶ N, hSE.extClass.comp (Ext.mk₀ φ) (add_zero 1) = α := fun N α => by
      obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hSE N α (Ext.eq_zero_of_projective _) (add_zero 1)
      obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
      exact ⟨φ, hβ⟩
    have hδ_inj : ∀ φ : fgPow (fgP 2) r ⟶ fgP 2,
        hSE.extClass.comp (Ext.mk₀ φ) (add_zero 1) = 0 → φ = 0 := fun φ hφ => by
      obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ hSE (fgP 2) (Ext.mk₀ φ) (add_zero 1) hφ
      obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
      rw [hom_fgP_zero hi2 u, Ext.mk₀_zero, Ext.comp_zero] at hβ
      exact (Ext.mk₀_bijective (X := _) (Y := _)).1 (by rw [← hβ]; exact (Ext.mk₀_zero _ _).symm)
    have hbj_ext : ∀ j : Fin r,
        (extEquivHom S.X₃ (fgP 2) 1) (hSE.extClass.comp (Ext.mk₀ (biproduct.π _ j)) (add_zero 1)) =
          b j := fun j => by
      apply ObjectProperty.hom_ext
      have hnat' : (dbShiftObjIso (modB S.X₁) 1).inv ≫
          ((shiftFunctor Db (1 : ℤ)).map (mapB (biproduct.π (fun _ : Fin r => fgP 2) j))).hom =
          ((DerivedCategory.singleFunctor _ 0).map
            (biproduct.π (fun _ : Fin r => fgP 2) j))⟦(1 : ℤ)⟧' ≫
            (dbShiftObjIso (modB (fgP 2)) 1).inv :=
        ((DerivedCategory.TStructure.t.bounded.ι.commShiftIso (1 : ℤ)).inv.naturality
          (mapB (biproduct.π (fun _ : Fin r => fgP 2) j))).symm
      have hch : (hSE.extClass.comp (Ext.mk₀ (biproduct.π (fun _ : Fin r => fgP 2) j))
          (add_zero 1)).hom = hSE.singleδ ≫
            ((DerivedCategory.singleFunctor _ 0).map
              (biproduct.π (fun _ : Fin r => fgP 2) j))⟦(1 : ℤ)⟧' :=
        (Ext.comp_hom _ _ _).trans (by rw [hSE.extClass_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]; rfl)
      exact (congr_arg (· ≫ (dbShiftObjIso (modB (fgP 2)) 1).inv) hch).trans
        ((Category.assoc hSE.singleδ _ _).trans
          ((congr_arg (hSE.singleδ ≫ ·) hnat'.symm).trans (Category.assoc hSE.singleδ _ _).symm))
    have hP2_sc : ∀ ψ : fgP 2 ⟶ fgP 2, ∃ c : ℂ, ψ = c • 𝟙 (fgP 2) := end_scalar_fgP 2
    have hspan : ∀ u : modB S.X₃ ⟶ (modB (fgP 2))⟦(1 : ℤ)⟧, ∃ c : Fin r → ℂ, u = ∑ j, c j • b j :=
      fun u => by
        obtain ⟨α, rfl⟩ := (extEquivHom S.X₃ (fgP 2) 1).surjective u
        obtain ⟨φ, rfl⟩ := hδ_bij (fgP 2) α
        have hc : ∀ j, ∃ c : ℂ, biproduct.ι _ j ≫ φ = c • 𝟙 (fgP 2) := fun j => hP2_sc _
        choose c hc using hc
        have hφ : φ = ∑ j : Fin r, c j • biproduct.π (fun _ : Fin r => fgP 2) j := by
          apply biproduct.hom_ext'; intro j
          simp only [Preadditive.comp_sum, Linear.comp_smul, hc j]
          rw [Finset.sum_eq_single j
            (fun k _ hk => by rw [biproduct.ι_π_ne _ hk.symm, smul_zero])
            (fun h => absurd (Finset.mem_univ _) h), biproduct.ι_π_self]
        refine ⟨c, ?_⟩
        rw [hφ, Ext.mk₀_sum, Ext.comp_sum]
        have haddE : ∀ x y : Ext S.X₃ (fgP 2) 1,
            extEquivHom S.X₃ (fgP 2) 1 (x + y) =
              extEquivHom S.X₃ (fgP 2) 1 x + extEquivHom S.X₃ (fgP 2) 1 y := fun x y =>
          ObjectProperty.hom_ext _ ((congr_arg (· ≫ _) (Ext.add_hom x y)).trans
            (Preadditive.add_comp _ _ _ _ _ _))
        have hzeroE : extEquivHom S.X₃ (fgP 2) 1 0 = 0 :=
          ObjectProperty.hom_ext _ ((congr_arg (· ≫ _) (Ext.zero_hom S.X₃ (fgP 2) 1)).trans zero_comp)
        have hlin : ∀ (s : Finset (Fin r)) (F : Fin r → Ext S.X₃ (fgP 2) 1),
            extEquivHom S.X₃ (fgP 2) 1 (∑ j ∈ s, F j) =
              ∑ j ∈ s, extEquivHom S.X₃ (fgP 2) 1 (F j) := fun s F =>
          Finset.cons_induction hzeroE
            (fun a s ha ih => by rw [Finset.sum_cons, Finset.sum_cons, haddE, ih]) s
        rw [hlin]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Ext.mk₀_smul, Ext.comp_smul, ← hbj_ext j]
        exact ObjectProperty.hom_ext _
          ((congr_arg (· ≫ _) (Ext.smul_hom _ _)).trans (Linear.smul_comp _ _ _ _ _ _))
    have hli : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 : hSE.extClass.comp
          (Ext.mk₀ (∑ j : Fin r, c j • biproduct.π (fun _ : Fin r => fgP 2) j)) (add_zero 1) = 0 := by
        apply (extEquivHom S.X₃ (fgP 2) 1).injective
        have haddE : ∀ x y : Ext S.X₃ (fgP 2) 1,
            extEquivHom S.X₃ (fgP 2) 1 (x + y) =
              extEquivHom S.X₃ (fgP 2) 1 x + extEquivHom S.X₃ (fgP 2) 1 y := fun x y =>
          ObjectProperty.hom_ext _ ((congr_arg (· ≫ _) (Ext.add_hom x y)).trans
            (Preadditive.add_comp _ _ _ _ _ _))
        have hzeroE : extEquivHom S.X₃ (fgP 2) 1 0 = 0 :=
          ObjectProperty.hom_ext _ ((congr_arg (· ≫ _) (Ext.zero_hom S.X₃ (fgP 2) 1)).trans zero_comp)
        have hlin : ∀ (s : Finset (Fin r)) (F : Fin r → Ext S.X₃ (fgP 2) 1),
            extEquivHom S.X₃ (fgP 2) 1 (∑ j ∈ s, F j) =
              ∑ j ∈ s, extEquivHom S.X₃ (fgP 2) 1 (F j) := fun s F =>
          Finset.cons_induction hzeroE
            (fun a s ha ih => by rw [Finset.sum_cons, Finset.sum_cons, haddE, ih]) s
        rw [Ext.mk₀_sum, Ext.comp_sum, hlin, hzeroE, ← hc]
        refine Finset.sum_congr rfl fun j _ => ObjectProperty.hom_ext _ ?_
        rw [Ext.mk₀_smul, Ext.comp_smul, ← hbj_ext j]
        exact (congr_arg (· ≫ _) (Ext.smul_hom _ _)).trans (Linear.smul_comp _ _ _ _ _ _)
      have hφ0 := hδ_inj _ h0
      intro k
      have := congr_arg (biproduct.ι (fun _ : Fin r => fgP 2) k ≫ ·) hφ0
      simp only [Preadditive.comp_sum, Linear.comp_smul, comp_zero] at this
      rw [Finset.sum_eq_single k
        (fun j _ hj => by rw [biproduct.ι_π_ne _ hj.symm, smul_zero])
        (fun h => absurd (Finset.mem_univ _) h), biproduct.ι_π_self] at this
      exact (smul_eq_zero.mp this).resolve_right fun h =>
        absurd (congr_arg (fun z => z.2.2) (((isZero_iff_dimVec (fgP 2)).mp ((Limits.IsZero.iff_id_eq_zero _).mpr h)).symm.trans hdP2)) (by norm_num)
    have hfac2' : ∀ u : modB S.X₃ ⟶ M2,
        ∃ v : (⨁ fun _ : Fin r => (modB (fgP 2))⟦(1 : ℤ)⟧) ⟶ M2, biproduct.lift b ≫ v = u := by
      intro u; obtain ⟨v, hv⟩ := hfac2 u
      refine ⟨v, ?_⟩; rw [← hfeq]; exact hv
    have happrox := minimalLeftApprox_of_basis b hli hspan (hPs_end 2) hfac2'
    -- Twice-rotated triangle of `sesTriangleB hSE`:
    let TR2 := (sesTriangleB hSE).rotate.rotate
    have hTR2d : TR2 ∈ distTriang Db :=
      rot_of_distTriang _ (rot_of_distTriang _ (sesTriangleB_dist hSE))
    let TRf : Triangle Db := Triangle.mk (biproduct.lift b) (eS.inv ≫ TR2.mor₂) TR2.mor₃
    have hTRfd : TRf ∈ distTriang Db := by
      refine isomorphic_distinguished TR2 hTR2d TRf ?_
      refine Triangle.isoMk TRf TR2 (Iso.refl _) eS.symm (Iso.refl _) ?_ ?_ ?_
      · change biproduct.lift b ≫ eS.inv = 𝟙 _ ≫ (sesTriangleB hSE).mor₃
        rw [Category.id_comp, ← hfeq]
        exact (Category.assoc _ _ _).trans
          ((congr_arg (_ ≫ ·) eS.hom_inv_id).trans (Category.comp_id _))
      · change (eS.inv ≫ TR2.mor₂) ≫ 𝟙 _ = eS.inv ≫ TR2.mor₂; exact Category.comp_id _
      · change TR2.mor₃ ≫ (shiftFunctor Db (1 : ℤ)).map (𝟙 _) = 𝟙 _ ≫ TR2.mor₃
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    exact ⟨_, _, _, happrox, hTRfd⟩
  -- Build Arrow 3': `V2 → V3`!
  obtain ⟨f3', g3', h3', happ3', hTR3'⟩ := hmk_rot2 hSEC (by omega)
    (fun u : modB W2 ⟶ (modB (fgP 0))⟦(1 : ℤ)⟧ => by
      obtain ⟨α, rfl⟩ := (extEquivHom W2 (fgP 0) 1).surjective u
      obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hSEC (fgP 0) α (Ext.eq_zero_of_projective _) (add_zero 1)
      obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (X := _) (Y := _)).2 β
      let v : (⨁ fun _ : Fin 2 => (modB (fgP 2))⟦(1 : ℤ)⟧) ⟶ (modB (fgP 0))⟦(1 : ℤ)⟧ :=
        biproduct.desc fun j => (shiftFunctor Db (1 : ℤ)).map
          (mapB (biproduct.ι (fun _ : Fin 2 => fgP 2) j ≫ φ))
      have hpf : (modBPowIso (fgP 2) 2).hom ≫
          biproduct.desc (fun j => mapB (biproduct.ι (fun _ : Fin 2 => fgP 2) j ≫ φ)) =
          mapB φ := by
        have h1 : (modBPowIso (fgP 2) 2).hom ≫
            biproduct.desc (fun j => mapB (biproduct.ι (fun _ : Fin 2 => fgP 2) j ≫ φ)) =
            ∑ j : Fin 2, mapB ((biproduct.π (fun _ : Fin 2 => fgP 2) j ≫
              biproduct.ι (fun _ : Fin 2 => fgP 2) j) ≫ φ) := by
          dsimp only [modBPowIso]; rw [biproduct.lift_desc]
          exact Finset.sum_congr rfl fun j _ => by rw [← mapB_comp, Category.assoc]
        have h2 : (∑ j : Fin 2, biproduct.π (fun _ : Fin 2 => fgP 2) j ≫
            biproduct.ι (fun _ : Fin 2 => fgP 2) j) = 𝟙 _ := biproduct.total
        have h2' : biproduct.π (fun _ : Fin 2 => fgP 2) 0 ≫
              biproduct.ι (fun _ : Fin 2 => fgP 2) 0 +
            biproduct.π (fun _ : Fin 2 => fgP 2) 1 ≫
              biproduct.ι (fun _ : Fin 2 => fgP 2) 1 = 𝟙 _ := by
          exact (Fin.sum_univ_two fun j : Fin 2 => biproduct.π (fun _ : Fin 2 => fgP 2) j ≫
            biproduct.ι (fun _ : Fin 2 => fgP 2) j).symm.trans h2
        rw [h1, Fin.sum_univ_two, ← mapB_add, ← Preadditive.add_comp, h2', Category.id_comp]
      have hcomp_v : ((sesTriangleB hSEC).mor₃ ≫
          (shiftFunctor Db (1 : ℤ)).map (modBPowIso (fgP 2) 2).hom ≫
          (biproduct.lift fun j => (shiftFunctor Db (1 : ℤ)).map
            (biproduct.π (fun _ : Fin 2 => modB (fgP 2)) j))) ≫ v =
          (sesTriangleB hSEC).mor₃ ≫ (shiftFunctor Db (1 : ℤ)).map (mapB φ) := by
        simp only [Category.assoc]
        congr 1
        have hlv : (biproduct.lift fun j => (shiftFunctor Db (1 : ℤ)).map
            (biproduct.π (fun _ : Fin 2 => modB (fgP 2)) j)) ≫ v =
            (shiftFunctor Db (1 : ℤ)).map
              (biproduct.desc fun j => mapB (biproduct.ι (fun _ : Fin 2 => fgP 2) j ≫ φ)) := by
          dsimp only [v]; rw [biproduct.lift_desc, Fin.sum_univ_two, ← Functor.map_comp,
            ← Functor.map_comp, ← Functor.map_add]; congr 1
          let F2 : Fin 2 → ((⨁ fun _ : Fin 2 => modB (fgP 2)) ⟶ modB (fgP 0)) :=
            fun j => biproduct.π (fun _ : Fin 2 => modB (fgP 2)) j ≫
              mapB (biproduct.ι (fun _ : Fin 2 => fgP 2) j ≫ φ)
          refine (Fin.sum_univ_two F2).symm.trans ?_
          dsimp only [F2]
          rw [← biproduct.lift_desc]
          have hid2 : (biproduct.lift fun j : Fin 2 =>
              biproduct.π (fun _ : Fin 2 => modB (fgP 2)) j) = 𝟙 _ := by
            apply biproduct.hom_ext; intro j; simp
          rw [hid2, Category.id_comp]
        rw [hlv]
        exact ((shiftFunctor Db (1 : ℤ)).map_comp _ _).symm.trans (congr_arg _ hpf)
      refine ⟨v, hcomp_v.trans (ObjectProperty.hom_ext _ ?_)⟩
      have hnat' : (dbShiftObjIso (modB (fgPow (fgP 2) 2)) 1).inv ≫
          ((shiftFunctor Db (1 : ℤ)).map (mapB φ)).hom =
          ((DerivedCategory.singleFunctor _ 0).map φ)⟦(1 : ℤ)⟧' ≫
            (dbShiftObjIso (modB (fgP 0)) 1).inv :=
        ((DerivedCategory.TStructure.t.bounded.ι.commShiftIso (1 : ℤ)).inv.naturality
          (mapB φ)).symm
      have hch : α.hom = hSEC.singleδ ≫ ((DerivedCategory.singleFunctor _ 0).map φ)⟦(1 : ℤ)⟧' :=
        (congr_arg Ext.hom hβ.symm).trans
          ((Ext.comp_hom _ _ _).trans (by rw [hSEC.extClass_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]; rfl))
      exact ((Category.assoc hSEC.singleδ _ _).trans
        ((congr_arg (hSEC.singleδ ≫ ·) hnat').trans (Category.assoc hSEC.singleδ _ _).symm)).trans
        (congr_arg (· ≫ (dbShiftObjIso (modB (fgP 0)) 1).inv) hch.symm))
  have hV2gen : ∀ Z : Db, InThickClosure V2 Z := fun Z => by
    have hM : InThickClosure V2 ((modB (fgP 2))⟦(1 : ℤ)⟧ ⊞ (modB (fgP 0))⟦(1 : ℤ)⟧) :=
      InThickClosure.of_iso
        (inThick_summand_right (InThickClosure.of_iso InThickClosure.self (swap23 _ _ _)))
        (Iso.refl _)
    have hW2 : InThickClosure V2 (modB W2) :=
      InThickClosure.summand (InThickClosure.of_iso InThickClosure.self (swap23 _ _ _))
    have hP1s : InThickClosure V2 ((modB (fgP 1))⟦(1 : ℤ)⟧) :=
      InThickClosure.cone hTR3' hW2 (inThick_inAdd hM happ3'.1)
    have hV3 : InThickClosure V2 V3 :=
      InThickClosure.of_iso (inThick_biprod hP1s hM)
        (eV3 ≪≫ swap12 _ _ _ ≪≫ biprod.mapIso (Iso.refl _) (biprod.braiding _ _)).symm
    exact inThick_trans hV3 (hV3silt.2.2 Z)
  have hV2silt : IsBasicSilting V2 :=
    ⟨(upperBrick_props hubV2).2.2.2.1,
      presilting_triple (hPs_Ps_pos 0 0) (hPs_Ps_pos 0 2) (hPs_mod_pos hP0W2)
        (hPs_Ps_pos 2 0) (hPs_Ps_pos 2 2) (hPs_mod_pos hP2W2)
        (hmod_Ps_pos W2 0) (hmod_Ps_pos W2 2) (fun _ => hom_modB_pos_zero hW2e),
      hV2gen⟩
  have hnoAddV2 : ¬ InAdd ((modB (fgP 2))⟦(1 : ℤ)⟧ ⊞ (modB (fgP 0))⟦(1 : ℤ)⟧) (modB W2) :=
    fun ⟨r, R, ⟨iso⟩⟩ => (upperBrick_props hubV2).2.2.2.2.2.2
      ⟨r, R, ⟨(biproduct.mapIso fun _ => biprod.braiding _ _) ≪≫ iso⟩⟩
  have harr3' : SiltingQuiverArrow V2 V3 :=
    ⟨hV2silt, hV3silt, modB W2, _, _, _, f3', g3', h3',
      (upperBrick_props hubV2).2.2.1, hnoAddV2, ⟨swap23 _ _ _⟩, happ3', hTR3',
      ⟨eV3 ≪≫ swap12 _ _ _ ≪≫ biprod.mapIso (Iso.refl _) (biprod.braiding _ _)⟩⟩
  -- Build Arrow 2': `V1 → V2`!
  obtain ⟨f2', g2', h2', happ2', hTR2'⟩ := hmk_rot2 hSEB (by omega)
    (fun u : modB W1 ⟶ modB W2 => ⟨0, (comp_zero).trans (hzeroB hW1W2 u).symm⟩)
  have hV1gen : ∀ Z : Db, InThickClosure V1 Z := fun Z => by
    have hM : InThickClosure V1 ((modB (fgP 2))⟦(1 : ℤ)⟧ ⊞ modB W2) :=
      inThick_summand_right (InThickClosure.of_iso InThickClosure.self (swap12 _ _ _))
    have hW1 : InThickClosure V1 (modB W1) :=
      InThickClosure.summand (InThickClosure.of_iso InThickClosure.self (swap12 _ _ _))
    have hP0s : InThickClosure V1 ((modB (fgP 0))⟦(1 : ℤ)⟧) :=
      InThickClosure.cone hTR2' hW1 (inThick_inAdd hM happ2'.1)
    exact inThick_trans (inThick_biprod hP0s hM) (hV2silt.2.2 Z)
  have hV1silt : IsBasicSilting V1 :=
    ⟨(upperBrick_props hubV1).2.2.2.1,
      presilting_triple (hPs_Ps_pos 2 2) (hPs_mod_pos hP2W1) (hPs_mod_pos hP2W2)
        (hmod_Ps_pos W1 2) (fun _ => hom_modB_pos_zero hW1e) (fun _ => hom_modB_pos_zero hW1W2e)
        (hmod_Ps_pos W2 2) (fun _ => hom_modB_pos_zero hW2W1e) (fun _ => hom_modB_pos_zero hW2e),
      hV1gen⟩
  have harr2' : SiltingQuiverArrow V1 V2 :=
    ⟨hV1silt, hV2silt, modB W1, _, _, _, f2', g2', h2',
      (upperBrick_props hubV1).2.1, (upperBrick_props hubV1).2.2.2.2.2.1,
      ⟨swap12 _ _ _⟩, happ2', hTR2', ⟨Iso.refl V2⟩⟩
  -- Build Arrow 1': `Tp → V1` via once-rotated `sesTriangleB hSEA` (`W3 ⟶ W1^4 ⟶ P2⟦1⟧ ⟶ W3⟦1⟧`)!
  let gAB : Fin 4 → (modB W3 ⟶ modB W1) := fun k => mapB (gA_i k)
  let mapW31 : (W3 ⟶ W1) ≃ₗ[ℂ] (modB W3 ⟶ modB W1) :=
    { mapBEquiv W3 W1 with
      map_add' := fun u v => by simp [mapBEquiv_apply, mapB_add]
      map_smul' := fun c u => ObjectProperty.hom_ext _
        (Functor.map_smul (DerivedCategory.singleFunctor (FGModuleCat.{0} QAlg) 0) c u) }
  have hgAB_li : LinearIndependent ℂ gAB :=
    (mapW31.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr mapW31.injective)).mpr hgA_li
  have := finDim_hom_fg W3 W1
  let basA := Module.Basis.mk hgA_li (by
    rw [← Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hgA_li, Fintype.card_fin, hgA_fr])])
  have hspanA : ∀ u : modB W3 ⟶ modB W1, ∃ c : Fin 4 → ℂ, u = ∑ k, c k • gAB k := fun u =>
    ⟨basA.repr (mapW31.symm u), by
      have := congr_arg mapW31 (basA.sum_repr (mapW31.symm u)).symm
      rw [mapW31.apply_symm_apply, map_sum] at this
      simpa [basA, gAB, mapW31, mapBEquiv_apply] using this⟩
  have happ1' := minimalLeftApprox_of_basis gAB hgAB_li hspanA hW1bend
    (fun u : modB W3 ⟶ modB W2 => ⟨0, (comp_zero).trans (hzeroB hW3W2 u).symm⟩)
  let ePW1 := modBPowIso W1 4
  have hfA_eq : mapB (biproduct.lift gA_i) ≫ ePW1.hom = biproduct.lift gAB := by
    apply biproduct.hom_ext; intro k
    simp only [ePW1, gAB, modBPowIso, Category.assoc, biproduct.lift_π]
    rw [← mapB_comp, biproduct.lift_π]
  let TR1rot := (sesTriangleB hSEA).rotate
  let TR1' : Triangle Db := Triangle.mk (biproduct.lift gAB) (ePW1.inv ≫ TR1rot.mor₂) TR1rot.mor₃
  have hTR1' : TR1' ∈ distTriang Db := by
    refine isomorphic_distinguished TR1rot (rot_of_distTriang _ (sesTriangleB_dist hSEA)) TR1' ?_
    refine Triangle.isoMk TR1' TR1rot (Iso.refl _) ePW1.symm (Iso.refl _) ?_ ?_ ?_
    · change biproduct.lift gAB ≫ ePW1.inv = 𝟙 _ ≫ mapB (biproduct.lift gA_i)
      rw [Category.id_comp, ← hfA_eq, Category.assoc, ePW1.hom_inv_id, Category.comp_id]
    · change (ePW1.inv ≫ TR1rot.mor₂) ≫ 𝟙 _ = ePW1.inv ≫ TR1rot.mor₂; exact Category.comp_id _
    · change TR1rot.mor₃ ≫ (shiftFunctor Db (1 : ℤ)).map (𝟙 _) = 𝟙 _ ≫ TR1rot.mor₃
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  have hTpgen : ∀ Z : Db, InThickClosure Tp Z := fun Z => by
    have hM : InThickClosure Tp (modB W1 ⊞ modB W2) :=
      inThick_summand_right (InThickClosure.of_iso InThickClosure.self (swap12 _ _ _))
    have hW3 : InThickClosure Tp (modB W3) :=
      InThickClosure.summand (InThickClosure.of_iso InThickClosure.self (swap12 _ _ _))
    have hP2s : InThickClosure Tp ((modB (fgP 2))⟦(1 : ℤ)⟧) :=
      InThickClosure.cone hTR1' hW3 (inThick_inAdd hM happ1'.1)
    exact inThick_trans (inThick_biprod hP2s hM) (hV1silt.2.2 Z)
  have hTpsilt : IsBasicSilting Tp :=
    ⟨(upperBrick_props hubTp).2.2.2.1,
      presilting_triple (fun _ => hom_modB_pos_zero hW1e) (fun _ => hom_modB_pos_zero hW1W3e)
        (fun _ => hom_modB_pos_zero hW1W2e) (fun _ => hom_modB_pos_zero hW3W1e)
        (fun _ => hom_modB_pos_zero hW3e) (fun _ => hom_modB_pos_zero hW3W2e)
        (fun _ => hom_modB_pos_zero hW2W1e) (fun _ => hom_modB_pos_zero hW2W3e)
        (fun _ => hom_modB_pos_zero hW2e),
      hTpgen⟩
  have harr1' : SiltingQuiverArrow Tp V1 :=
    ⟨hTpsilt, hV1silt, modB W3, _, _, _, _, _, _,
      (upperBrick_props hubTp).2.1, (upperBrick_props hubTp).2.2.2.2.2.1,
      ⟨swap12 _ _ _⟩, happ1', hTR1', ⟨Iso.refl V1⟩⟩
  -- Regularity of `W1, W3, W2`!
  have hind_mod : ∀ {M : FGModuleCat.{0} QAlg}, IsIndecomposableObj (modB M) → IsIndecomposableObj M :=
    fun h => ⟨fun hz => h.1 ((Limits.IsZero.iff_id_eq_zero _).mpr (by
        rw [← mapB_id, hz.eq_of_src (𝟙 _) 0, mapB_zero])),
      fun A B ⟨e⟩ => (h.2 (modB A) (modB B) ⟨isoB e ≪≫ biprodModBIso A B⟩).imp
        (fun hz => (Limits.IsZero.iff_id_eq_zero _).mpr ((mapBEquiv _ _).injective
          (by rw [mapBEquiv_apply, mapBEquiv_apply, mapB_id, mapB_zero]; exact hz.eq_of_src _ _)))
        (fun hz => (Limits.IsZero.iff_id_eq_zero _).mpr ((mapBEquiv _ _).injective
          (by rw [mapBEquiv_apply, mapBEquiv_apply, mapB_id, mapB_zero]; exact hz.eq_of_src _ _)))⟩
  have hregW1 : IsIndecomposableRegular W1 :=
    isRegular_of_cones (hind_mod (upperBrick_props hubTp).1)
      (by rw [hdW1]; simp [coxPhi]) (by rw [hdW1]; simp)
  have hregW3 : IsIndecomposableRegular W3 :=
    isRegular_of_cones (hind_mod (upperBrick_props hubTp).2.1)
      (by rw [hdW3]; simp [coxPhi]) (by rw [hdW3]; simp)
  have hregW2 : IsIndecomposableRegular W2 :=
    isRegular_of_cones (hind_mod (upperBrick_props hubTp).2.2.1)
      (by rw [hdW2]; simp [coxPhi]) (by rw [hdW2]; simp)
  exact ⟨Tp, 1, isRegularSilting_of_upperMods hregW1 hregW3 hregW2 hubTp hTpsilt,
    Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single harr1') harr2') harr3'⟩

end Mo278657

end Solution

theorem OMA.solution : type_of% @OMA.S_mo_278657.main :=
  ⟨ℂ, inferInstance, inferInstance, Mo278657.QAlg, inferInstance, inferInstance, inferInstance,
    Mo278657.hasDC_QAlg, Mo278657.isWildHereditary_QAlg,
    Mo278657.exists_predecessor_regularSilting,
    Mo278657.exists_successor_regularSilting⟩
