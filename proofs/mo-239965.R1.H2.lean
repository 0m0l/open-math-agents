import OMAReductions.R_mo_239965_R1
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Agent: codex
Model: gpt-6
-/

open OMA.S_mo_239965 OMA.R_mo_239965_R1
open scoped TensorProduct BigOperators

namespace Mo239965H2

variable {R : Type} [CommRing R] {r : ℕ}

def coeffHom (A : CommRAlg R) : R →+* A.carrier where
  toFun := A.algebraMap
  map_zero' := A.map_zero
  map_one' := A.map_one
  map_add' := A.map_add
  map_mul' := A.map_mul

def ringHom {A B : CommRAlg R} (f : RAlgHom A B) : A.carrier →+* B.carrier where
  toFun := f.toFun
  map_one' := f.map_one
  map_add' := f.map_add
  map_mul' := f.map_mul
  map_zero' := by
    have h : f.toFun 0 + f.toFun 0 = f.toFun 0 + 0 := by
      rw [← f.map_add, zero_add, add_zero]
    exact add_left_cancel h

def algHom {A B : CommRAlg R} (f : RAlgHom A B) :
    letI : Algebra R A.carrier := (coeffHom A).toAlgebra
    letI : Algebra R B.carrier := (coeffHom B).toAlgebra
    A.carrier →ₐ[R] B.carrier := by
  letI : Algebra R A.carrier := (coeffHom A).toAlgebra
  letI : Algebra R B.carrier := (coeffHom B).toAlgebra
  exact { (ringHom f) with commutes' := f.commutes }

lemma eval_hom {A B : CommRAlg R} (f : RAlgHom A B)
    (c : Fin (r+1) → R) (x : A.carrier) :
    f.toFun (evalChernPoly c A x) = evalChernPoly c B (f.toFun x) := by
  unfold evalChernPoly
  rw [add_sum f.toFun f.map_add, OMA.R_mo_239965_R1.sum_fin]
  simp only [f.map_mul, f.commutes, hom_pow]

noncomputable def basisOf {c : Fin (r+1) → R} {A : CommRAlg R} {h : A.carrier}
    (ha : IsProjBundleRing R r c A h) :
    letI : Algebra R A.carrier := (coeffHom A).toAlgebra
    Module.Basis (Fin r) R A.carrier := by
  classical
  letI : Algebra R A.carrier := (coeffHom A).toAlgebra
  let L := Fintype.linearCombination R (fun i : Fin r => h ^ i.val)
  have he (a : Fin r → R) : L a = finSum (fun i => A.algebraMap (a i) * h ^ i.val) := by
    rw [OMA.R_mo_239965_R1.sum_fin]
    simp only [L, Fintype.linearCombination_apply, Algebra.smul_def]
    rfl
  have hi : Function.Injective L := by
    intro a b hab
    obtain ⟨v, _, hv⟩ := ha.basis_repr (L a)
    exact funext fun i => (hv a (he a) i).trans (hv b (hab.trans (he b)) i).symm
  have hs : Function.Surjective L := by
    intro x
    obtain ⟨a, hx, _⟩ := ha.basis_repr x
    exact ⟨a, (he a).trans hx.symm⟩
  exact (Pi.basisFun R (Fin r)).map (LinearEquiv.ofBijective L ⟨hi, hs⟩)

lemma basisOf_apply {c : Fin (r+1) → R} {A : CommRAlg R} {h : A.carrier}
    (ha : IsProjBundleRing R r c A h) (i : Fin r) :
    letI : Algebra R A.carrier := (coeffHom A).toAlgebra
    basisOf ha i = h ^ i.val := by
  classical
  letI : Algebra R A.carrier := (coeffHom A).toAlgebra
  simp only [basisOf, Module.Basis.map_apply, Pi.basisFun_apply]
  change (Fintype.linearCombination R (fun i : Fin r => h ^ i.val)) (Pi.single i 1) = h ^ i.val
  simp [Fintype.linearCombination_apply, Pi.single_apply, ite_smul]

set_option maxHeartbeats 6000000 in
theorem construct : H2 := by
  classical
  intro R _ r hr c A h t ha ht
  letI : Algebra R A.carrier := (coeffHom A).toAlgebra
  let b := basisOf ha
  have hb (i : Fin r) : b i = h ^ i.val := basisOf_apply ha i
  let B : CommRAlg R := ⟨A.carrier ⊗[R] A.carrier, inferInstance,
    algebraMap R _, map_zero _, map_one _, map_add _, map_mul _⟩
  let p : RAlgHom A B := ⟨(Algebra.TensorProduct.includeLeft : A.carrier →ₐ[R] _),
    map_one _, map_add _, map_mul _, fun a => by
      change (Algebra.TensorProduct.includeLeft : A.carrier →ₐ[R] _) (algebraMap R _ a) = _
      exact AlgHom.commutes _ _⟩
  let q : RAlgHom A B := ⟨(Algebra.TensorProduct.includeRight : A.carrier →ₐ[R] _),
    map_one _, map_add _, map_mul _, fun a => by
      change (Algebra.TensorProduct.includeRight : A.carrier →ₐ[R] _) (algebraMap R _ a) = _
      exact AlgHom.commutes _ _⟩
  let u := p.toFun h
  let v := q.toFun h
  let T : A.carrier →ₗ[R] R := {
    toFun := t
    map_add' := ht.map_add
    map_smul' := by
      intro a x
      change t (A.algebraMap a * x) = a * t x
      exact ht.map_smul a x }
  let s : (A.carrier ⊗[R] A.carrier) →ₗ[R] A.carrier :=
    (TensorProduct.rid R A.carrier).toLinearMap.comp (TensorProduct.map LinearMap.id T)
  let w : (A.carrier ⊗[R] A.carrier) →ₗ[R] A.carrier :=
    (TensorProduct.lid R A.carrier).toLinearMap.comp (TensorProduct.map T LinearMap.id)
  have hs (x y : A.carrier) : s (x ⊗ₜ[R] y) = t y • x := by
    simp [s, T]
  have hw (x y : A.carrier) : w (x ⊗ₜ[R] y) = t x • y := by
    simp [w, T]
  have hp : ∀ x, p.toFun x = (x ⊗ₜ[R] (1 : A.carrier)) := fun _ => rfl
  have hq : ∀ x, q.toFun x = ((1 : A.carrier) ⊗ₜ[R] x) := fun _ => rfl
  have huv (i j : Fin r) :
      u ^ i.val * v ^ j.val = ((h ^ i.val) ⊗ₜ[R] (h ^ j.val)) := by
    change (p.toFun h) ^ i.val * (q.toFun h) ^ j.val = _
    rw [← hom_pow, ← hom_pow, hp, hq]
    change ((h ^ i.val) ⊗ₜ[R] (1 : A.carrier)) * ((1 : A.carrier) ⊗ₜ[R] (h ^ j.val)) = _
    simp
  have hsproj (y : A.carrier) (x : B.carrier) :
      s (p.toFun y * x) = y * s x := by
    change s ((y ⊗ₜ[R] (1 : A.carrier)) * x) = y * s x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change s (((y : A.carrier) ⊗ₜ[R] (1 : A.carrier)) * (a ⊗ₜ[R] b)) = y * s (a ⊗ₜ[R] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hs, hs]
      exact (mul_smul_comm _ _ _).symm
    | add x z hx hz => simpa only [mul_add, map_add] using congrArg₂ (· + ·) hx hz
  have hwproj (y : A.carrier) (x : B.carrier) :
      w (q.toFun y * x) = y * w x := by
    change w (((1 : A.carrier) ⊗ₜ[R] y) * x) = y * w x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change w ((((1 : A.carrier) ⊗ₜ[R] y) * (a ⊗ₜ[R] b))) = y * w (a ⊗ₜ[R] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hw, hw]
      exact (mul_smul_comm _ _ _).symm
    | add x z hx hz => simpa only [mul_add, map_add] using congrArg₂ (· + ·) hx hz
  have hsPow (i : Fin r) : s (v ^ i.val) = if i.val = r-1 then 1 else 0 := by
    rw [show v ^ i.val = ((1 : A.carrier) ⊗ₜ[R] (h ^ i.val)) from
      (hom_pow q h _).symm.trans (hq _), hs, ht.push_pow]
    split_ifs <;> simp
  have hwPow (i : Fin r) : w (u ^ i.val) = if i.val = r-1 then 1 else 0 := by
    rw [show u ^ i.val = ((h ^ i.val) ⊗ₜ[R] (1 : A.carrier)) from
      (hom_pow p h _).symm.trans (hp _), hw, ht.push_pow]
    split_ifs <;> simp
  have hc1 : evalChernPoly c B u = 0 := by
    change evalChernPoly c B (p.toFun h) = 0
    rw [← eval_hom p, ha.chern_rel]
    exact (ringHom p).map_zero
  have hc2 : evalChernPoly c B v = 0 := by
    change evalChernPoly c B (q.toFun h) = 0
    rw [← eval_hom q, ha.chern_rel]
    exact (ringHom q).map_zero
  refine ⟨B, u, v, p, q, s, w, ?_, ⟨map_add s, hsproj, hsPow⟩,
    ⟨map_add w, hwproj, hwPow⟩⟩
  refine ⟨rfl, rfl, hc1, hc2, ?_, ?_⟩
  · intro S s₁ s₂ h₁ h₂
    obtain ⟨f, hf, uf⟩ := ha.univ S s₁ h₁
    obtain ⟨g, hg, ug⟩ := ha.univ S s₂ h₂
    letI : Algebra R S.carrier := (coeffHom S).toAlgebra
    let F : (A.carrier ⊗[R] A.carrier) →ₐ[R] S.carrier :=
      Algebra.TensorProduct.lift (algHom f) (algHom g) (fun _ _ => Commute.all _ _)
    let φ : RAlgHom B S := ⟨F, map_one _, map_add _, map_mul _, fun a => F.commutes a⟩
    have fp (x : A.carrier) : φ.toFun (p.toFun x) = f.toFun x := by
      change F (x ⊗ₜ[R] 1) = f.toFun x
      simp [F, algHom, ringHom, g.map_one]
    have fq (x : A.carrier) : φ.toFun (q.toFun x) = g.toFun x := by
      change F (1 ⊗ₜ[R] x) = g.toFun x
      simp [F, algHom, ringHom, f.map_one]
    refine ⟨φ, (fp h).trans hf, (fq h).trans hg, ?_⟩
    intro ψ hψ₁ hψ₂ x
    let ψ₁ : RAlgHom A S := ⟨fun x => ψ.toFun (p.toFun x),
      by rw [p.map_one, ψ.map_one],
      by intro x y; rw [p.map_add, ψ.map_add],
      by intro x y; rw [p.map_mul, ψ.map_mul],
      by intro a; rw [p.commutes, ψ.commutes]⟩
    let ψ₂ : RAlgHom A S := ⟨fun x => ψ.toFun (q.toFun x),
      by rw [q.map_one, ψ.map_one],
      by intro x y; rw [q.map_add, ψ.map_add],
      by intro x y; rw [q.map_mul, ψ.map_mul],
      by intro a; rw [q.commutes, ψ.commutes]⟩
    have e₁ (y : A.carrier) : ψ.toFun (p.toFun y) = f.toFun y :=
      uf ψ₁ hψ₁ y
    have e₂ (y : A.carrier) : ψ.toFun (q.toFun y) = g.toFun y :=
      ug ψ₂ hψ₂ y
    change ψ.toFun x = φ.toFun x
    induction x using TensorProduct.induction_on with
    | zero => exact (ringHom ψ).map_zero.trans (ringHom φ).map_zero.symm
    | tmul a b =>
      have e : (a ⊗ₜ[R] b) = p.toFun a * q.toFun b := by
        change _ = (a ⊗ₜ[R] (1 : A.carrier)) * ((1 : A.carrier) ⊗ₜ[R] b)
        simp
      rw [e, ψ.map_mul, φ.map_mul, e₁, e₂, fp, fq]
    | add x y hx hy => exact (ψ.map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans (φ.map_add _ _).symm)
  · intro x
    let d := b.tensorProduct b
    have hd (i j : Fin r) : d (i,j) = (h ^ i.val) ⊗ₜ[R] (h ^ j.val) := by
      simp only [d, Module.Basis.tensorProduct_apply, hb]
    have form (a : Fin r → Fin r → R) :
        finSum (fun i : Fin r => finSum (fun j : Fin r =>
          B.algebraMap (a i j) * u ^ i.val * v ^ j.val)) =
          ∑ ij : Fin r × Fin r, a ij.1 ij.2 • d ij := by
      simp only [OMA.R_mo_239965_R1.sum_fin, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, huv, hd]
      exact (Algebra.smul_def _ _).symm
    refine ⟨fun i j => d.repr x (i,j), ?_, ?_⟩
    · rw [form]
      exact (d.sum_repr x).symm
    · intro a he i j
      rw [form] at he
      have hh := congrArg (fun z => d.repr z (i,j)) he
      rw [Module.Basis.repr_sum_self] at hh
      exact hh.symm

end Mo239965H2

theorem OMA.solution : OMA.R_mo_239965_R1.H2 := Mo239965H2.construct
