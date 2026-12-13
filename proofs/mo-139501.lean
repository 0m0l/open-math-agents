import OMAStatements.S_mo_139501
import Mathlib

open scoped TensorProduct

namespace MO139501Proof

open OMA.S_mo_139501

section Enveloping

/-- The enveloping algebra `A ⊗_k A`. -/
abbrev Env (k A : Type) [CommRing k] [CommRing A] [Algebra k A] : Type :=
  TensorProduct k A A

/-- Wrapper carrying the `A ⊗_k A`-module structure induced by multiplication `A ⊗_k A → A`,
avoiding typeclass diamonds with the existing `k`- and `A`-module instances. -/
structure AsEnv (k A X : Type) where
  val : X

lemma AsEnv.ext {k A X : Type} {x y : AsEnv k A X} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance asEnvAddCommGroup (k A X : Type) [AddCommGroup X] : AddCommGroup (AsEnv k A X) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc a b c := AsEnv.ext (add_assoc _ _ _)
  zero_add a := AsEnv.ext (zero_add _)
  add_zero a := AsEnv.ext (add_zero _)
  nsmul_zero a := AsEnv.ext (zero_nsmul a.val)
  nsmul_succ n a := AsEnv.ext (succ_nsmul a.val n)
  zsmul_zero' a := AsEnv.ext (zero_zsmul a.val)
  zsmul_succ' n a := AsEnv.ext (by
    change (Int.ofNat n.succ • a.val) = (Int.ofNat n • a.val) + a.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n a := AsEnv.ext (by
    change (Int.negSucc n • a.val) = -(Int.ofNat n.succ • a.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  sub_eq_add_neg a b := AsEnv.ext (sub_eq_add_neg _ _)
  neg_add_cancel a := AsEnv.ext (neg_add_cancel _)
  add_comm a b := AsEnv.ext (add_comm _ _)

lemma AsEnv.val_zero {k A X : Type} [AddCommGroup X] : (0 : AsEnv k A X).val = 0 := rfl

lemma AsEnv.val_add {k A X : Type} [AddCommGroup X] (x y : AsEnv k A X) :
    (x + y).val = x.val + y.val := rfl

lemma AsEnv.val_neg {k A X : Type} [AddCommGroup X] (x : AsEnv k A X) :
    (-x).val = -x.val := rfl

lemma AsEnv.val_sub {k A X : Type} [AddCommGroup X] (x y : AsEnv k A X) :
    (x - y).val = x.val - y.val := rfl

lemma AsEnv.val_zsmul {k A X : Type} [AddCommGroup X] (z : ℤ) (x : AsEnv k A X) :
    (z • x).val = z • x.val := rfl

instance asEnvModuleA (k A X : Type) [CommRing A] [AddCommGroup X] [Module A X] :
    Module A (AsEnv k A X) where
  smul a x := ⟨a • x.val⟩
  one_smul x := AsEnv.ext (one_smul A x.val)
  mul_smul a b x := AsEnv.ext (mul_smul a b x.val)
  smul_zero a := AsEnv.ext (smul_zero a)
  smul_add a x y := AsEnv.ext (smul_add a x.val y.val)
  add_smul a b x := AsEnv.ext (add_smul a b x.val)
  zero_smul x := AsEnv.ext (zero_smul A x.val)

lemma AsEnv.val_smulA {k A X : Type} [CommRing A] [AddCommGroup X] [Module A X]
    (a : A) (x : AsEnv k A X) : (a • x).val = a • x.val := rfl

instance asEnvModuleK (k A X : Type) [CommRing k] [AddCommGroup X] [Module k X] :
    Module k (AsEnv k A X) where
  smul c x := ⟨c • x.val⟩
  one_smul x := AsEnv.ext (one_smul k x.val)
  mul_smul a b x := AsEnv.ext (mul_smul a b x.val)
  smul_zero a := AsEnv.ext (smul_zero a)
  smul_add a x y := AsEnv.ext (smul_add a x.val y.val)
  add_smul a b x := AsEnv.ext (add_smul a b x.val)
  zero_smul x := AsEnv.ext (zero_smul k x.val)

lemma AsEnv.val_smulK {k A X : Type} [CommRing k] [AddCommGroup X] [Module k X]
    (c : k) (x : AsEnv k A X) : (c • x).val = c • x.val := rfl

instance asEnvModuleEnv (k A X : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup X] [Module A X] : Module (Env k A) (AsEnv k A X) where
  smul e x := ⟨Algebra.TensorProduct.lmul' k e • x.val⟩
  one_smul x := AsEnv.ext (by
    show Algebra.TensorProduct.lmul' k 1 • x.val = x.val
    rw [map_one, one_smul])
  mul_smul e₁ e₂ x := AsEnv.ext (by
    show Algebra.TensorProduct.lmul' k (e₁ * e₂) • x.val =
      Algebra.TensorProduct.lmul' k e₁ • (Algebra.TensorProduct.lmul' k e₂ • x.val)
    rw [map_mul, mul_smul])
  smul_zero e := AsEnv.ext (by
    show Algebra.TensorProduct.lmul' k e • (0 : X) = 0
    exact smul_zero _)
  smul_add e x y := AsEnv.ext (by
    show Algebra.TensorProduct.lmul' k e • (x.val + y.val) =
      Algebra.TensorProduct.lmul' k e • x.val + Algebra.TensorProduct.lmul' k e • y.val
    exact smul_add _ _ _)
  add_smul e₁ e₂ x := AsEnv.ext (by
    show Algebra.TensorProduct.lmul' k (e₁ + e₂) • x.val =
      Algebra.TensorProduct.lmul' k e₁ • x.val + Algebra.TensorProduct.lmul' k e₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := AsEnv.ext (by
    show Algebra.TensorProduct.lmul' k 0 • x.val = 0
    rw [map_zero, zero_smul])

lemma AsEnv.val_smulEnv {k A X : Type} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup X] [Module A X] (e : Env k A) (x : AsEnv k A X) :
    (e • x).val = Algebra.TensorProduct.lmul' k e • x.val := rfl

instance asEnvSMulCommClass (k A X : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup X] [Module A X] : SMulCommClass (Env k A) A (AsEnv k A X) where
  smul_comm e a x := AsEnv.ext (by
    rw [AsEnv.val_smulEnv, AsEnv.val_smulA, AsEnv.val_smulA, AsEnv.val_smulEnv, smul_comm])

instance asEnvIsScalarTowerK (k A X : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup X] [Module A X] [Module k X] [IsScalarTower k A X] :
    IsScalarTower k (Env k A) (AsEnv k A X) where
  smul_assoc c e x := AsEnv.ext (by
    rw [AsEnv.val_smulEnv, AsEnv.val_smulK, AsEnv.val_smulEnv, map_smul, smul_assoc])

lemma asEnv_tmul_smul {k A X : Type} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup X] [Module A X] (a b : A) (x : AsEnv k A X) :
    ((a ⊗ₜ[k] b : Env k A) • x).val = (a * b) • x.val := by
  rw [AsEnv.val_smulEnv]
  simp

lemma finiteType_env (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
    [hA : Algebra.FiniteType k A] : Algebra.FiniteType k (Env k A) := by
  classical
  obtain ⟨s, hs⟩ := hA.out
  let t : Finset (Env k A) :=
    s.image (fun a : A => a ⊗ₜ[k] (1 : A)) ∪ s.image (fun b : A => (1 : A) ⊗ₜ[k] b)
  refine ⟨⟨t, ?_⟩⟩
  have hL : ∀ a : A, a ⊗ₜ[k] (1 : A) ∈ Algebra.adjoin k (t : Set (Env k A)) := by
    intro a
    have ha : a ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      refine Algebra.subset_adjoin ?_
      simp only [t, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
      exact Or.inl ⟨x, hx, rfl⟩
    · intro c
      have h1 : (algebraMap k A c) ⊗ₜ[k] (1 : A) = algebraMap k (Env k A) c := by
        rw [Algebra.TensorProduct.algebraMap_apply]
      rw [h1]
      exact Subalgebra.algebraMap_mem _ c
    · intro x y _ _ hx hy
      rw [TensorProduct.add_tmul]
      exact add_mem hx hy
    · intro x y _ _ hx hy
      have hm : (x * y) ⊗ₜ[k] (1 : A) = (x ⊗ₜ[k] (1 : A)) * (y ⊗ₜ[k] (1 : A)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [hm]
      exact mul_mem hx hy
  have hR : ∀ b : A, (1 : A) ⊗ₜ[k] b ∈ Algebra.adjoin k (t : Set (Env k A)) := by
    intro b
    have hb : b ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
    · intro x hx
      refine Algebra.subset_adjoin ?_
      simp only [t, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
      exact Or.inr ⟨x, hx, rfl⟩
    · intro c
      have h1 : (1 : A) ⊗ₜ[k] (algebraMap k A c) = algebraMap k (Env k A) c := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
        exact (Algebra.algebraMap_eq_smul_one c).symm
      rw [h1]
      exact Subalgebra.algebraMap_mem _ c
    · intro x y _ _ hx hy
      rw [TensorProduct.tmul_add]
      exact add_mem hx hy
    · intro x y _ _ hx hy
      have hm : (1 : A) ⊗ₜ[k] (x * y) = ((1 : A) ⊗ₜ[k] x) * ((1 : A) ⊗ₜ[k] y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [hm]
      exact mul_mem hx hy
  rw [eq_top_iff]
  intro x _
  refine TensorProduct.induction_on x (zero_mem _) ?_ (fun _ _ hx hy => add_mem hx hy)
  intro a b
  have hm : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hm]
  exact mul_mem (hL a) (hR b)

end Enveloping

section BarResolution

variable (k A : Type) [Field k] [CommRing A] [Algebra k A]

/-- Index type for a `k`-vector-space basis of `A`. -/
abbrev BasisIdx : Type := ↑(Module.Basis.ofVectorSpaceIndex k A)

/-- A chosen `k`-vector-space basis of `A`. -/
noncomputable abbrev basisA : Module.Basis (BasisIdx k A) k A :=
  Module.Basis.ofVectorSpace k A

/-- The `n`-th term of the free bar resolution of `A` over `A ⊗_k A`. -/
abbrev Bar (n : ℕ) : Type := (Fin n → BasisIdx k A) →₀ Env k A

/-- Canonical `k`-multilinear map sending `(a_1, ..., a_n)` to the corresponding element of `Bar n`. -/
noncomputable def mkBar : (n : ℕ) → MultilinearMap k (fun _ : Fin n => A) (Bar k A n)
  | 0 =>
    { toFun := fun _ => Finsupp.single Fin.elim0 1
      map_update_add' := fun _ p => Fin.elim0 p
      map_update_smul' := fun _ p => Fin.elim0 p }
  | n + 1 =>
    { toFun := fun a =>
        ((basisA k A).repr (a 0)).sum fun i c =>
          c • ((mkBar n (a ∘ Fin.succ)).mapDomain (Fin.cons i))
      map_update_add' := fun a p x y => by
        classical
        refine Fin.cases ?_ ?_ p
        · have hu : ∀ z : A, Function.update a 0 z ∘ Fin.succ = a ∘ Fin.succ := by
            intro z; ext j; simp [Function.update]
          simp only [Function.update_self, hu, map_add]
          exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul])
        · intro q
          have hu : ∀ z : A, Function.update a q.succ z ∘ Fin.succ =
              Function.update (a ∘ Fin.succ) q z := by
            intro z; ext j; by_cases hj : j = q
            · subst hj; simp
            · simp [Function.update, hj, Fin.succ_inj]
          have h0 : ∀ z : A, Function.update a q.succ z 0 = a 0 := fun z =>
            Function.update_of_ne (Fin.succ_ne_zero q).symm z a
          simp only [hu, h0, (mkBar n).map_update_add, Finsupp.mapDomain_add, smul_add]
          rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_add_distrib]
      map_update_smul' := fun a p c x => by
        classical
        refine Fin.cases ?_ ?_ p
        · have hu : ∀ z : A, Function.update a 0 z ∘ Fin.succ = a ∘ Fin.succ := by
            intro z; ext j; simp [Function.update]
          simp only [Function.update_self, hu, map_smul]
          rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_assoc]
        · intro q
          have hu : ∀ z : A, Function.update a q.succ z ∘ Fin.succ =
              Function.update (a ∘ Fin.succ) q z := by
            intro z; ext j; by_cases hj : j = q
            · subst hj; simp
            · simp [Function.update, hj, Fin.succ_inj]
          have h0 : ∀ z : A, Function.update a q.succ z 0 = a 0 := fun z =>
            Function.update_of_ne (Fin.succ_ne_zero q).symm z a
          simp only [hu, h0, (mkBar n).map_update_smul, Finsupp.mapDomain_smul]
          rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm] }

lemma mkBar_basis : ∀ (n : ℕ) (v : Fin n → BasisIdx k A),
    mkBar k A n (fun j => basisA k A (v j)) = Finsupp.single v 1
  | 0, v => by
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hv
    rfl
  | n + 1, v => by
    change (((basisA k A).repr (basisA k A (v 0))).sum fun i c =>
      c • ((mkBar k A n (fun j => basisA k A (v j.succ))).mapDomain (Fin.cons i))) =
      Finsupp.single v 1
    rw [Module.Basis.repr_self, Finsupp.sum_single_index (by simp), one_smul,
      mkBar_basis n (fun j => v j.succ), Finsupp.mapDomain_single]
    congr 1
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

lemma finCons_update_zero {α : Type} {n : ℕ} [DecidableEq (Fin (n + 1))]
    (x y : α) (w : Fin n → α) :
    (Fin.cons y w : Fin (n + 1) → α) =
      Function.update (Fin.cons x w : Fin (n + 1) → α) 0 y := by
  ext j
  refine Fin.cases ?_ ?_ j <;> simp

lemma finCons_update_succ {α : Type} {n : ℕ}
    [DecidableEq (Fin n)] [DecidableEq (Fin (n + 1))]
    (x : α) (w : Fin n → α) (q : Fin n) (y : α) :
    (Fin.cons x (Function.update w q y) : Fin (n + 1) → α) =
      Function.update (Fin.cons x w : Fin (n + 1) → α) q.succ y := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [Function.update, (Fin.succ_ne_zero q).symm]
  · intro r
    by_cases hr : r = q
    · subst hr; simp
    · simp [Function.update, hr, Fin.succ_inj]

lemma multilinear_ext_basis {N : Type} [AddCommGroup N] [Module k N] :
    ∀ {n : ℕ} {F G : MultilinearMap k (fun _ : Fin n => A) N},
      (∀ v : Fin n → BasisIdx k A, F (fun j => basisA k A (v j)) = G (fun j => basisA k A (v j))) →
      F = G
  | 0, F, G, h => by
    ext a
    have ha : a = fun j => basisA k A (Fin.elim0 j) := funext fun i => Fin.elim0 i
    rw [ha]
    exact h Fin.elim0
  | n + 1, F, G, h => by
    classical
    ext a
    have hlin : ∀ (H : MultilinearMap k (fun _ : Fin (n + 1) => A) N) (w : Fin n → A),
        ∀ x : A, H (Fin.cons x w) =
          ((basisA k A).repr x).sum fun i c => c • H (Fin.cons (basisA k A i) w) := by
      intro H w x
      let L : A →ₗ[k] N :=
        { toFun := fun z => H (Fin.cons z w)
          map_add' := fun z₁ z₂ => by
            rw [finCons_update_zero z₁ (z₁ + z₂) w, H.map_update_add,
              ← finCons_update_zero z₁ z₁ w, ← finCons_update_zero z₁ z₂ w]
          map_smul' := fun c z => by
            rw [finCons_update_zero z (c • z) w, H.map_update_smul,
              ← finCons_update_zero z z w]
            rfl }
      have hx : ((basisA k A).repr x).sum (fun i c => c • basisA k A i) = x := by
        simpa [Finsupp.linearCombination_apply] using (basisA k A).linearCombination_repr x
      calc H (Fin.cons x w) = L x := rfl
        _ = L (((basisA k A).repr x).sum fun i c => c • basisA k A i) := by rw [hx]
        _ = ((basisA k A).repr x).sum fun i c => c • L (basisA k A i) := by
            rw [Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun i _ => map_smul L _ _
        _ = ((basisA k A).repr x).sum fun i c => c • H (Fin.cons (basisA k A i) w) := rfl
    have ha : a = Fin.cons (a 0) (a ∘ Fin.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [ha, hlin F, hlin G]
    refine Finsupp.sum_congr fun i _ => ?_
    congr 1
    let Fi : MultilinearMap k (fun _ : Fin n => A) N :=
      { toFun := fun w => F (Fin.cons (basisA k A i) w)
        map_update_add' := fun w q x y => by
          rw [finCons_update_succ, finCons_update_succ, finCons_update_succ, F.map_update_add]
        map_update_smul' := fun w q c x => by
          rw [finCons_update_succ, finCons_update_succ, F.map_update_smul] }
    let Gi : MultilinearMap k (fun _ : Fin n => A) N :=
      { toFun := fun w => G (Fin.cons (basisA k A i) w)
        map_update_add' := fun w q x y => by
          rw [finCons_update_succ, finCons_update_succ, finCons_update_succ, G.map_update_add]
        map_update_smul' := fun w q c x => by
          rw [finCons_update_succ, finCons_update_succ, G.map_update_smul] }
    have hFG : Fi = Gi := multilinear_ext_basis fun v => by
      have hcons : (Fin.cons (basisA k A i) (fun j => basisA k A (v j)) : Fin (n + 1) → A) =
          fun j => basisA k A ((Fin.cons i v : Fin (n + 1) → BasisIdx k A) j) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      change F (Fin.cons (basisA k A i) (fun j => basisA k A (v j))) =
        G (Fin.cons (basisA k A i) (fun j => basisA k A (v j)))
      rw [hcons]
      exact h (Fin.cons i v)
    exact congrFun (congrArg DFunLike.coe hFG) (a ∘ Fin.succ)

/-- Augmentation `ε : Bar 0 →ₗ[Env k A] AsEnv k A A`. -/
noncomputable def barAug : Bar k A 0 →ₗ[Env k A] AsEnv k A A :=
  Finsupp.lsum (Env k A) fun _ =>
    LinearMap.toSpanSingleton (Env k A) (AsEnv k A A) (⟨1⟩ : AsEnv k A A)

lemma barAug_single (v : Fin 0 → BasisIdx k A) (e : Env k A) :
    barAug k A (Finsupp.single v e) = e • (⟨1⟩ : AsEnv k A A) := by
  simp [barAug]

lemma barAug_tmul_mkBar (a₀ a₁ : A) (a : Fin 0 → A) :
    barAug k A ((a₀ ⊗ₜ[k] a₁) • mkBar k A 0 a) = ⟨a₀ * a₁⟩ := by
  have h1 : (a₀ ⊗ₜ[k] a₁) • mkBar k A 0 a = Finsupp.single Fin.elim0 (a₀ ⊗ₜ[k] a₁) := by
    change (a₀ ⊗ₜ[k] a₁) • Finsupp.single Fin.elim0 (1 : Env k A) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, barAug_single]
  apply AsEnv.ext
  rw [asEnv_tmul_smul, smul_eq_mul, mul_one]

/-- Left term of the bar differential as a `k`-multilinear map. -/
noncomputable def barDiffLeft (n : ℕ) :
    MultilinearMap k (fun _ : Fin (n + 1) => A) (Bar k A n) where
  toFun a := (a 0 ⊗ₜ[k] (1 : A)) • mkBar k A n (a ∘ Fin.succ)
  map_update_add' a p x y := by
    classical
    refine Fin.cases ?_ ?_ p
    · have hu : ∀ z : A, Function.update a 0 z ∘ Fin.succ = a ∘ Fin.succ := by
        intro z; ext j; simp [Function.update]
      simp [hu, TensorProduct.add_tmul, add_smul]
    · intro q
      have hu : ∀ z : A, Function.update a q.succ z ∘ Fin.succ =
          Function.update (a ∘ Fin.succ) q z := by
        intro z; ext j; by_cases hj : j = q
        · subst hj; simp
        · simp [Function.update, hj, Fin.succ_inj]
      have h0 : ∀ z : A, Function.update a q.succ z 0 = a 0 := fun z =>
        Function.update_of_ne (Fin.succ_ne_zero q).symm z a
      simp [hu, h0, (mkBar k A n).map_update_add, smul_add]
  map_update_smul' a p c x := by
    classical
    refine Fin.cases ?_ ?_ p
    · have hu : ∀ z : A, Function.update a 0 z ∘ Fin.succ = a ∘ Fin.succ := by
        intro z; ext j; simp [Function.update]
      rw [hu, hu, Function.update_self, Function.update_self, ← TensorProduct.smul_tmul', smul_assoc]
    · intro q
      have hu : ∀ z : A, Function.update a q.succ z ∘ Fin.succ =
          Function.update (a ∘ Fin.succ) q z := by
        intro z; ext j; by_cases hj : j = q
        · subst hj; simp
        · simp [Function.update, hj, Fin.succ_inj]
      have h0 : ∀ z : A, Function.update a q.succ z 0 = a 0 := fun z =>
        Function.update_of_ne (Fin.succ_ne_zero q).symm z a
      rw [hu, hu, h0, h0, (mkBar k A n).map_update_smul, smul_comm]

/-- Inner face term `j` of the bar differential as a `k`-multilinear map. -/
noncomputable def barDiffMid (n : ℕ) (j : Fin n) :
    MultilinearMap k (fun _ : Fin (n + 1) => A) (Bar k A n) where
  toFun a := mkBar k A n (mergePair j a)
  map_update_add' a p x y := by
    classical
    by_cases hp1 : p.1 < j.1
    · let i0 : Fin n := ⟨p.1, lt_trans hp1 j.2⟩
      have hu : ∀ z : A, mergePair j (Function.update a p z) = Function.update (mergePair j a) i0 z := by
        intro z; ext i; unfold mergePair
        by_cases hi : i = i0
        · subst hi
          have hlt : i0 < j := hp1
          have hpeq : i0.castSucc = p := Fin.ext rfl
          simp [hlt, hpeq]
        · rw [Function.update_of_ne hi]
          by_cases hlt : i < j
          · have hne : i.castSucc ≠ p := fun h => hi (Fin.ext (by simpa [i0] using congrArg Fin.val h))
            simp [hlt, Function.update_of_ne hne]
          · by_cases heq : i = j
            · have hne2 : j.castSucc ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
              have hne3 : j.succ ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
              simp [heq, Function.update_of_ne hne2, Function.update_of_ne hne3]
            · have hne4 : i.succ ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this
                have : j.1 ≤ i.1 := Nat.not_lt.mp hlt; omega
              simp [hlt, heq, Function.update_of_ne hne4]
      simp [hu, (mkBar k A n).map_update_add]
    · by_cases hp2 : p = j.castSucc
      · subst hp2
        have hu : ∀ z : A, mergePair j (Function.update a j.castSucc z) =
            Function.update (mergePair j a) j (z * a j.succ) := by
          intro z; ext i; unfold mergePair
          by_cases hi : i = j
          · subst hi
            have hne : i.succ ≠ i.castSucc := fun h => by have := congrArg Fin.val h; simp at this
            simp [Function.update_of_ne hne]
          · rw [Function.update_of_ne hi]
            by_cases hlt : i < j
            · have hne : i.castSucc ≠ j.castSucc := fun h => hi (Fin.castSucc_inj.mp h)
              simp [hlt, Function.update_of_ne hne]
            · have hne4 : i.succ ≠ j.castSucc := fun h => by
                have := congrArg Fin.val h; simp at this
                have : j.1 ≤ i.1 := Nat.not_lt.mp hlt; omega
              simp [hlt, hi, Function.update_of_ne hne4]
        simp [hu, add_mul, (mkBar k A n).map_update_add]
      · by_cases hp3 : p = j.succ
        · subst hp3
          have hu : ∀ z : A, mergePair j (Function.update a j.succ z) =
              Function.update (mergePair j a) j (a j.castSucc * z) := by
            intro z; ext i; unfold mergePair
            by_cases hi : i = j
            · subst hi
              have hne : i.castSucc ≠ i.succ := fun h => by have := congrArg Fin.val h; simp at this
              simp [Function.update_of_ne hne]
            · rw [Function.update_of_ne hi]
              by_cases hlt : i < j
              · have hne : i.castSucc ≠ j.succ := fun h => by
                  have := congrArg Fin.val h; simp at this; have : i.1 < j.1 := hlt; omega
                simp [hlt, Function.update_of_ne hne]
              · simp [hlt, hi]
          simp [hu, mul_add, (mkBar k A n).map_update_add]
        · have hp4 : j.1 + 1 < p.1 := by
            have h1 : p.1 ≠ j.1 := fun h => hp2 (Fin.ext h)
            have h2 : p.1 ≠ j.1 + 1 := fun h => hp3 (Fin.ext h)
            omega
          let i0 : Fin n := ⟨p.1 - 1, by omega⟩
          have hu : ∀ z : A, mergePair j (Function.update a p z) = Function.update (mergePair j a) i0 z := by
            intro z; ext i; unfold mergePair
            by_cases hi : i = i0
            · subst hi
              have hlt : ¬ (i0 < j) := by show ¬ (p.1 - 1 < j.1); omega
              have hne : i0 ≠ j := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
              have hpeq : i0.succ = p := Fin.ext (by simp [i0]; omega)
              simp [hlt, hne, hpeq]
            · rw [Function.update_of_ne hi]
              by_cases hlt : i < j
              · have hne : i.castSucc ≠ p := fun h => by
                  have := congrArg Fin.val h; simp at this; have : i.1 < j.1 := hlt; omega
                simp [hlt, Function.update_of_ne hne]
              · by_cases heq : i = j
                · have hne2 : j.castSucc ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
                  have hne3 : j.succ ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
                  simp [heq, Function.update_of_ne hne2, Function.update_of_ne hne3]
                · have hne4 : i.succ ≠ p := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp [i0] at this ⊢; omega))
                  simp [hlt, heq, Function.update_of_ne hne4]
          simp [hu, (mkBar k A n).map_update_add]
  map_update_smul' a p c x := by
    classical
    by_cases hp1 : p.1 < j.1
    · let i0 : Fin n := ⟨p.1, lt_trans hp1 j.2⟩
      have hu : ∀ z : A, mergePair j (Function.update a p z) = Function.update (mergePair j a) i0 z := by
        intro z; ext i; unfold mergePair
        by_cases hi : i = i0
        · subst hi
          have hlt : i0 < j := hp1
          have hpeq : i0.castSucc = p := Fin.ext rfl
          simp [hlt, hpeq]
        · rw [Function.update_of_ne hi]
          by_cases hlt : i < j
          · have hne : i.castSucc ≠ p := fun h => hi (Fin.ext (by simpa [i0] using congrArg Fin.val h))
            simp [hlt, Function.update_of_ne hne]
          · by_cases heq : i = j
            · have hne2 : j.castSucc ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
              have hne3 : j.succ ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
              simp [heq, Function.update_of_ne hne2, Function.update_of_ne hne3]
            · have hne4 : i.succ ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this
                have : j.1 ≤ i.1 := Nat.not_lt.mp hlt; omega
              simp [hlt, heq, Function.update_of_ne hne4]
      simp [hu, (mkBar k A n).map_update_smul]
    · by_cases hp2 : p = j.castSucc
      · subst hp2
        have hu : ∀ z : A, mergePair j (Function.update a j.castSucc z) =
            Function.update (mergePair j a) j (z * a j.succ) := by
          intro z; ext i; unfold mergePair
          by_cases hi : i = j
          · subst hi
            have hne : i.succ ≠ i.castSucc := fun h => by have := congrArg Fin.val h; simp at this
            simp [Function.update_of_ne hne]
          · rw [Function.update_of_ne hi]
            by_cases hlt : i < j
            · have hne : i.castSucc ≠ j.castSucc := fun h => hi (Fin.castSucc_inj.mp h)
              simp [hlt, Function.update_of_ne hne]
            · have hne4 : i.succ ≠ j.castSucc := fun h => by
                have := congrArg Fin.val h; simp at this
                have : j.1 ≤ i.1 := Nat.not_lt.mp hlt; omega
              simp [hlt, hi, Function.update_of_ne hne4]
        simp [hu, (mkBar k A n).map_update_smul]
      · by_cases hp3 : p = j.succ
        · subst hp3
          have hu : ∀ z : A, mergePair j (Function.update a j.succ z) =
              Function.update (mergePair j a) j (a j.castSucc * z) := by
            intro z; ext i; unfold mergePair
            by_cases hi : i = j
            · subst hi
              have hne : i.castSucc ≠ i.succ := fun h => by have := congrArg Fin.val h; simp at this
              simp [Function.update_of_ne hne]
            · rw [Function.update_of_ne hi]
              by_cases hlt : i < j
              · have hne : i.castSucc ≠ j.succ := fun h => by
                  have := congrArg Fin.val h; simp at this; have : i.1 < j.1 := hlt; omega
                simp [hlt, Function.update_of_ne hne]
              · simp [hlt, hi]
          simp [hu, (mkBar k A n).map_update_smul]
        · have hp4 : j.1 + 1 < p.1 := by
            have h1 : p.1 ≠ j.1 := fun h => hp2 (Fin.ext h)
            have h2 : p.1 ≠ j.1 + 1 := fun h => hp3 (Fin.ext h)
            omega
          let i0 : Fin n := ⟨p.1 - 1, by omega⟩
          have hu : ∀ z : A, mergePair j (Function.update a p z) = Function.update (mergePair j a) i0 z := by
            intro z; ext i; unfold mergePair
            by_cases hi : i = i0
            · subst hi
              have hlt : ¬ (i0 < j) := by show ¬ (p.1 - 1 < j.1); omega
              have hne : i0 ≠ j := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
              have hpeq : i0.succ = p := Fin.ext (by simp [i0]; omega)
              simp [hlt, hne, hpeq]
            · rw [Function.update_of_ne hi]
              by_cases hlt : i < j
              · have hne : i.castSucc ≠ p := fun h => by
                  have := congrArg Fin.val h; simp at this; have : i.1 < j.1 := hlt; omega
                simp [hlt, Function.update_of_ne hne]
              · by_cases heq : i = j
                · have hne2 : j.castSucc ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
                  have hne3 : j.succ ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
                  simp [heq, Function.update_of_ne hne2, Function.update_of_ne hne3]
                · have hne4 : i.succ ≠ p := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp [i0] at this ⊢; omega))
                  simp [hlt, heq, Function.update_of_ne hne4]
          simp [hu, (mkBar k A n).map_update_smul]

/-- Right term of the bar differential as a `k`-multilinear map. -/
noncomputable def barDiffRight (n : ℕ) :
    MultilinearMap k (fun _ : Fin (n + 1) => A) (Bar k A n) where
  toFun a := ((1 : A) ⊗ₜ[k] a (Fin.last n)) • mkBar k A n (a ∘ Fin.castSucc)
  map_update_add' a p x y := by
    classical
    refine Fin.lastCases ?_ ?_ p
    · have hu : ∀ z : A, Function.update a (Fin.last n) z ∘ Fin.castSucc = a ∘ Fin.castSucc := by
        intro z; ext j; simp [Function.update, Fin.castSucc_ne_last]
      simp [hu, TensorProduct.tmul_add, add_smul]
    · intro q
      have hu : ∀ z : A, Function.update a q.castSucc z ∘ Fin.castSucc =
          Function.update (a ∘ Fin.castSucc) q z := by
        intro z; ext j; by_cases hj : j = q
        · subst hj; simp
        · simp [Function.update, hj, Fin.castSucc_inj]
      have hl : ∀ z : A, Function.update a q.castSucc z (Fin.last n) = a (Fin.last n) := fun z =>
        Function.update_of_ne (Fin.castSucc_ne_last q).symm z a
      simp [hu, hl, (mkBar k A n).map_update_add, smul_add]
  map_update_smul' a p c x := by
    classical
    refine Fin.lastCases ?_ ?_ p
    · have hu : ∀ z : A, Function.update a (Fin.last n) z ∘ Fin.castSucc = a ∘ Fin.castSucc := by
        intro z; ext j; simp [Function.update, Fin.castSucc_ne_last]
      rw [hu, hu, Function.update_self, Function.update_self, TensorProduct.tmul_smul, smul_assoc]
    · intro q
      have hu : ∀ z : A, Function.update a q.castSucc z ∘ Fin.castSucc =
          Function.update (a ∘ Fin.castSucc) q z := by
        intro z; ext j; by_cases hj : j = q
        · subst hj; simp
        · simp [Function.update, hj, Fin.castSucc_inj]
      have hl : ∀ z : A, Function.update a q.castSucc z (Fin.last n) = a (Fin.last n) := fun z =>
        Function.update_of_ne (Fin.castSucc_ne_last q).symm z a
      rw [hu, hu, hl, hl, (mkBar k A n).map_update_smul, smul_comm]

/-- Combined `k`-multilinear formula for `barDiff n (mkBar (n + 1) a)`. -/
noncomputable def barDiffML (n : ℕ) :
    MultilinearMap k (fun _ : Fin (n + 1) => A) (Bar k A n) :=
  barDiffLeft k A n +
    (∑ j : Fin n, ((-1 : ℤ) ^ (j.1 + 1)) • barDiffMid k A n j) +
    ((-1 : ℤ) ^ (n + 1)) • barDiffRight k A n

/-- The `n`-th bar differential `∂_n : Bar (n + 1) →ₗ[Env k A] Bar n`. -/
noncomputable def barDiff (n : ℕ) : Bar k A (n + 1) →ₗ[Env k A] Bar k A n :=
  Finsupp.lsum (Env k A) fun v =>
    LinearMap.toSpanSingleton (Env k A) (Bar k A n)
      (barDiffML k A n (fun j => basisA k A (v j)))

lemma barDiff_mkBar (n : ℕ) (a : Fin (n + 1) → A) :
    barDiff k A n (mkBar k A (n + 1) a) =
      (a 0 ⊗ₜ[k] (1 : A)) • mkBar k A n (a ∘ Fin.succ) +
        (∑ j : Fin n, ((-1 : ℤ) ^ (j.1 + 1)) • mkBar k A n (mergePair j a)) +
        ((-1 : ℤ) ^ (n + 1)) • ((1 : A) ⊗ₜ[k] a (Fin.last n)) • mkBar k A n (a ∘ Fin.castSucc) := by
  have hML : ((barDiff k A n).restrictScalars k).compMultilinearMap (mkBar k A (n + 1)) =
      barDiffML k A n := by
    refine multilinear_ext_basis k A fun v => ?_
    change barDiff k A n (mkBar k A (n + 1) (fun j => basisA k A (v j))) =
      barDiffML k A n (fun j => basisA k A (v j))
    rw [mkBar_basis, barDiff]
    simp
  have h := congrFun (congrArg DFunLike.coe hML) a
  simpa [barDiffML, barDiffLeft, barDiffMid, barDiffRight] using h

/-- `k`-linear section `s_{-1} : AsEnv k A A →ₗ[k] Bar k A 0`. -/
noncomputable def barHomotopyAug : AsEnv k A A →ₗ[k] Bar k A 0 where
  toFun a := ((1 : A) ⊗ₜ[k] a.val) • Finsupp.single Fin.elim0 (1 : Env k A)
  map_add' x y := by
    rw [AsEnv.val_add, TensorProduct.tmul_add, add_smul]
  map_smul' c x := by
    rw [AsEnv.val_smulK, TensorProduct.tmul_smul, smul_assoc]
    rfl

lemma barHomotopyAug_apply (a : AsEnv k A A) :
    barHomotopyAug k A a = ((1 : A) ⊗ₜ[k] a.val) • Finsupp.single Fin.elim0 (1 : Env k A) := rfl

/-- Helper `k`-linear map for `barHomotopy n` on a single basis index `v`. -/
noncomputable def barHomotopyElem (n : ℕ) (v : Fin n → BasisIdx k A) :
    Env k A →ₗ[k] Bar k A (n + 1) :=
  TensorProduct.lift
    { toFun := fun a₀ =>
        { toFun := fun a₁ =>
            ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons a₀ (fun j => basisA k A (v j)))
          map_add' := fun x y => by rw [TensorProduct.tmul_add, add_smul]
          map_smul' := fun c x => by rw [TensorProduct.tmul_smul, smul_assoc]; rfl }
      map_add' := fun x y => by
        apply LinearMap.ext
        intro a₁
        let w : Fin n → A := fun j => basisA k A (v j)
        change ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons (x + y) w) =
          ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons x w) +
          ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons y w)
        rw [finCons_update_zero x (x + y) w, (mkBar k A (n + 1)).map_update_add,
          ← finCons_update_zero x x w, ← finCons_update_zero x y w, smul_add]
      map_smul' := fun c x => by
        apply LinearMap.ext
        intro a₁
        let w : Fin n → A := fun j => basisA k A (v j)
        change ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons (c • x) w) =
          c • (((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons x w))
        rw [finCons_update_zero x (c • x) w, (mkBar k A (n + 1)).map_update_smul,
          ← finCons_update_zero x x w, smul_comm] }

/-- `k`-linear contracting homotopy `s_n : Bar n →ₗ[k] Bar (n + 1)`. -/
noncomputable def barHomotopy (n : ℕ) : Bar k A n →ₗ[k] Bar k A (n + 1) :=
  Finsupp.lsum k (barHomotopyElem k A n)

lemma barHomotopy_single_tmul (n : ℕ) (v : Fin n → BasisIdx k A) (a₀ a₁ : A) :
    barHomotopy k A n (Finsupp.single v (a₀ ⊗ₜ[k] a₁)) =
      ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons a₀ (fun j => basisA k A (v j))) := by
  simp [barHomotopy, barHomotopyElem]

lemma barHomotopy_tmul_mkBar (n : ℕ) (a₀ a₁ : A) (a : Fin n → A) :
    barHomotopy k A n ((a₀ ⊗ₜ[k] a₁) • mkBar k A n a) =
      ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons a₀ a) := by
  let L : Bar k A n →ₗ[k] Bar k A (n + 1) :=
    (barHomotopy k A n).comp
      { toFun := fun x => (a₀ ⊗ₜ[k] a₁) • x
        map_add' := fun x y => smul_add _ _ _
        map_smul' := fun c x => by rw [RingHom.id_apply, smul_comm] }
  let LHS : MultilinearMap k (fun _ : Fin n => A) (Bar k A (n + 1)) :=
    L.compMultilinearMap (mkBar k A n)
  let RHS : MultilinearMap k (fun _ : Fin n => A) (Bar k A (n + 1)) :=
    { toFun := fun w => ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons a₀ w)
      map_update_add' := fun w q x y => by
        rw [finCons_update_succ, finCons_update_succ, finCons_update_succ,
          (mkBar k A (n + 1)).map_update_add, smul_add]
      map_update_smul' := fun w q c x => by
        rw [finCons_update_succ, finCons_update_succ,
          (mkBar k A (n + 1)).map_update_smul, smul_comm] }
  have hEq : LHS = RHS := multilinear_ext_basis k A fun v => by
    change barHomotopy k A n ((a₀ ⊗ₜ[k] a₁) • mkBar k A n (fun j => basisA k A (v j))) =
      ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (n + 1) (Fin.cons a₀ (fun j => basisA k A (v j)))
    rw [mkBar_basis, Finsupp.smul_single, smul_eq_mul, mul_one, barHomotopy_single_tmul]
  exact congrFun (congrArg DFunLike.coe hEq) a

lemma bar_kLinear_ext {n : ℕ} {Y : Type} [AddCommGroup Y] [Module k Y]
    (F G : Bar k A n →ₗ[k] Y)
    (h : ∀ (v : Fin n → BasisIdx k A) (a₀ a₁ : A),
      F (Finsupp.single v (a₀ ⊗ₜ[k] a₁)) = G (Finsupp.single v (a₀ ⊗ₜ[k] a₁))) :
    F = G := by
  apply Finsupp.lhom_ext'
  intro v
  apply TensorProduct.ext'
  intro a₀ a₁
  exact h v a₀ a₁

lemma barAug_comp_barDiff (x : Bar k A 1) : barAug k A (barDiff k A 0 x) = 0 := by
  have h : (barAug k A).comp (barDiff k A 0) = 0 := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change barAug k A (barDiff k A 0 (Finsupp.single v 1)) = 0
    rw [← mkBar_basis k A 1 v, barDiff_mkBar]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one, neg_smul,
      one_smul, Fin.last_zero, map_add, map_neg]
    have h1 : barAug k A ((basisA k A (v 0) ⊗ₜ[k] (1 : A)) •
        mkBar k A 0 ((fun j => basisA k A (v j)) ∘ Fin.succ)) =
        ⟨basisA k A (v 0) * 1⟩ := barAug_tmul_mkBar k A _ _ _
    have h2 : barAug k A (((1 : A) ⊗ₜ[k] basisA k A (v 0)) •
        mkBar k A 0 ((fun j => basisA k A (v j)) ∘ Fin.castSucc)) =
        ⟨1 * basisA k A (v 0)⟩ := barAug_tmul_mkBar k A _ _ _
    rw [h1, h2]
    apply AsEnv.ext
    rw [AsEnv.val_add, AsEnv.val_neg, AsEnv.val_zero]
    ring
  exact congrFun (congrArg DFunLike.coe h) x

lemma bar_contract_zero (x : Bar k A 0) :
    barDiff k A 0 (barHomotopy k A 0 x) + barHomotopyAug k A (barAug k A x) = x := by
  have h : ((barDiff k A 0).restrictScalars k).comp (barHomotopy k A 0) +
      (barHomotopyAug k A).comp ((barAug k A).restrictScalars k) = LinearMap.id := by
    refine bar_kLinear_ext k A _ _ fun v a₀ a₁ => ?_
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hv
    change barDiff k A 0 (barHomotopy k A 0 (Finsupp.single Fin.elim0 (a₀ ⊗ₜ[k] a₁))) +
      barHomotopyAug k A (barAug k A (Finsupp.single Fin.elim0 (a₀ ⊗ₜ[k] a₁))) =
      Finsupp.single Fin.elim0 (a₀ ⊗ₜ[k] a₁)
    rw [barHomotopy_single_tmul, map_smul, barDiff_mkBar]
    simp only [Fin.cons_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add,
      pow_one, neg_smul, one_smul, Fin.last_zero]
    have hmk : ∀ w : Fin 0 → A, mkBar k A 0 w = Finsupp.single Fin.elim0 1 := fun _ => rfl
    rw [hmk, hmk, smul_add, smul_neg, ← mul_smul, ← mul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, one_mul, mul_comm a₁ a₀]
    have haug : barAug k A (Finsupp.single Fin.elim0 (a₀ ⊗ₜ[k] a₁)) = ⟨a₀ * a₁⟩ := by
      rw [barAug_single]
      apply AsEnv.ext
      rw [asEnv_tmul_smul, smul_eq_mul, mul_one]
    rw [haug, barHomotopyAug_apply]
    rw [add_assoc, neg_add_cancel, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact congrFun (congrArg DFunLike.coe h) x

lemma mergePair_cons_zero {m : ℕ} (a₀ : A) (a : Fin (m + 1) → A) :
    mergePair (0 : Fin (m + 1)) (Fin.cons a₀ a) = Fin.cons (a₀ * a 0) (a ∘ Fin.succ) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [mergePair]
  · intro r
    simp [mergePair]

lemma mergePair_cons_succ {m : ℕ} (j : Fin m) (a₀ : A) (a : Fin (m + 1) → A) :
    mergePair j.succ (Fin.cons a₀ a) = Fin.cons a₀ (mergePair j a) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [mergePair]
  · intro r
    simp [mergePair]

lemma bar_contract_succ (m : ℕ) (x : Bar k A (m + 1)) :
    barDiff k A (m + 1) (barHomotopy k A (m + 1) x) +
      barHomotopy k A m (barDiff k A m x) = x := by
  have h : ((barDiff k A (m + 1)).restrictScalars k).comp (barHomotopy k A (m + 1)) +
      (barHomotopy k A m).comp ((barDiff k A m).restrictScalars k) = LinearMap.id := by
    refine bar_kLinear_ext k A _ _ fun v a₀ a₁ => ?_
    let a : Fin (m + 1) → A := fun j => basisA k A (v j)
    have hsingle : Finsupp.single v (a₀ ⊗ₜ[k] a₁) = (a₀ ⊗ₜ[k] a₁) • mkBar k A (m + 1) a := by
      rw [mkBar_basis, Finsupp.smul_single, smul_eq_mul, mul_one]
    change barDiff k A (m + 1) (barHomotopy k A (m + 1) (Finsupp.single v (a₀ ⊗ₜ[k] a₁))) +
      barHomotopy k A m (barDiff k A m (Finsupp.single v (a₀ ⊗ₜ[k] a₁))) =
      Finsupp.single v (a₀ ⊗ₜ[k] a₁)
    rw [hsingle, barHomotopy_tmul_mkBar, map_smul, barDiff_mkBar, map_smul, barDiff_mkBar]
    have hcons_succ : (Fin.cons a₀ a : Fin (m + 2) → A) ∘ Fin.succ = a := by ext j; simp
    have hcons_last : (Fin.cons a₀ a : Fin (m + 2) → A) (Fin.last (m + 1)) = a (Fin.last m) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have hcons_cast : (Fin.cons a₀ a : Fin (m + 2) → A) ∘ Fin.castSucc =
        Fin.cons a₀ (a ∘ Fin.castSucc) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [hcons_succ, hcons_last, hcons_cast, Fin.cons_zero]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, mergePair_cons_zero,
      Fin.val_succ, mergePair_cons_succ]
    rw [smul_add, smul_add, smul_add, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum,
      map_add, map_add, map_sum]
    have hsmul1 : ((1 : A) ⊗ₜ[k] a₁) • (a₀ ⊗ₜ[k] (1 : A)) • mkBar k A (m + 1) a =
        (a₀ ⊗ₜ[k] a₁) • mkBar k A (m + 1) a := by
      rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have hsmul2 : (a₀ ⊗ₜ[k] a₁) • (a 0 ⊗ₜ[k] (1 : A)) • mkBar k A m (a ∘ Fin.succ) =
        ((a₀ * a 0) ⊗ₜ[k] a₁) • mkBar k A m (a ∘ Fin.succ) := by
      rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hsmul3 : ((1 : A) ⊗ₜ[k] a₁) • ((-1 : ℤ) ^ (m + 1 + 1)) •
        ((1 : A) ⊗ₜ[k] a (Fin.last m)) • mkBar k A (m + 1) (Fin.cons a₀ (a ∘ Fin.castSucc)) =
        ((-1 : ℤ) ^ (m + 1 + 1)) • ((1 : A) ⊗ₜ[k] (a₁ * a (Fin.last m))) •
          mkBar k A (m + 1) (Fin.cons a₀ (a ∘ Fin.castSucc)) := by
      rw [smul_comm ((1 : A) ⊗ₜ[k] a₁) ((-1 : ℤ) ^ (m + 1 + 1)), ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hsmul4 : (a₀ ⊗ₜ[k] a₁) • ((-1 : ℤ) ^ (m + 1)) •
        ((1 : A) ⊗ₜ[k] a (Fin.last m)) • mkBar k A m (a ∘ Fin.castSucc) =
        ((-1 : ℤ) ^ (m + 1)) • (a₀ ⊗ₜ[k] (a₁ * a (Fin.last m))) • mkBar k A m (a ∘ Fin.castSucc) := by
      rw [smul_comm (a₀ ⊗ₜ[k] a₁) ((-1 : ℤ) ^ (m + 1)), ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [hsmul1, hsmul2, hsmul3, hsmul4, barHomotopy_tmul_mkBar,
      map_zsmul, barHomotopy_tmul_mkBar]
    have hmid : ∑ j : Fin m, barHomotopy k A m
        ((a₀ ⊗ₜ[k] a₁) • ((-1 : ℤ) ^ (j.1 + 1)) • mkBar k A m (mergePair j a)) =
      ∑ j : Fin m, ((-1 : ℤ) ^ (j.1 + 1)) • ((1 : A) ⊗ₜ[k] a₁) •
        mkBar k A (m + 1) (Fin.cons a₀ (mergePair j a)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm (a₀ ⊗ₜ[k] a₁) ((-1 : ℤ) ^ (j.1 + 1)), map_zsmul, barHomotopy_tmul_mkBar]
    rw [hmid]
    have hmid_cancel : (∑ j : Fin m, ((1 : A) ⊗ₜ[k] a₁) • ((-1 : ℤ) ^ (j.1 + 1 + 1)) •
        mkBar k A (m + 1) (Fin.cons a₀ (mergePair j a))) +
      (∑ j : Fin m, ((-1 : ℤ) ^ (j.1 + 1)) • ((1 : A) ⊗ₜ[k] a₁) •
        mkBar k A (m + 1) (Fin.cons a₀ (mergePair j a))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_comm ((1 : A) ⊗ₜ[k] a₁) ((-1 : ℤ) ^ (j.1 + 1 + 1)), ← add_zsmul, pow_succ]
      simp
    have hright_cancel :
        ((-1 : ℤ) ^ (m + 1 + 1)) • ((1 : A) ⊗ₜ[k] (a₁ * a (Fin.last m))) •
          mkBar k A (m + 1) (Fin.cons a₀ (a ∘ Fin.castSucc)) +
        ((-1 : ℤ) ^ (m + 1)) • ((1 : A) ⊗ₜ[k] (a₁ * a (Fin.last m))) •
          mkBar k A (m + 1) (Fin.cons a₀ (a ∘ Fin.castSucc)) = 0 := by
      rw [← add_zsmul, pow_succ]
      simp
    rw [smul_neg]
    set X := (a₀ ⊗ₜ[k] a₁) • mkBar k A (m + 1) a
    set T0 := ((1 : A) ⊗ₜ[k] a₁) • mkBar k A (m + 1) (Fin.cons (a₀ * a 0) (a ∘ Fin.succ))
    set S1 := ∑ j : Fin m, ((1 : A) ⊗ₜ[k] a₁) • ((-1 : ℤ) ^ (j.1 + 1 + 1)) •
      mkBar k A (m + 1) (Fin.cons a₀ (mergePair j a))
    set S2 := ∑ j : Fin m, ((-1 : ℤ) ^ (j.1 + 1)) • ((1 : A) ⊗ₜ[k] a₁) •
      mkBar k A (m + 1) (Fin.cons a₀ (mergePair j a))
    set R1 := ((-1 : ℤ) ^ (m + 1 + 1)) • ((1 : A) ⊗ₜ[k] (a₁ * a (Fin.last m))) •
      mkBar k A (m + 1) (Fin.cons a₀ (a ∘ Fin.castSucc))
    set R2 := ((-1 : ℤ) ^ (m + 1)) • ((1 : A) ⊗ₜ[k] (a₁ * a (Fin.last m))) •
      mkBar k A (m + 1) (Fin.cons a₀ (a ∘ Fin.castSucc))
    calc X + (-T0 + S1) + R1 + (T0 + S2 + R2)
        = X + (-T0 + T0) + (S1 + S2) + (R1 + R2) := by abel
      _ = X + 0 + 0 + 0 := by rw [neg_add_cancel, hmid_cancel, hright_cancel]
      _ = X := by abel
  exact congrFun (congrArg DFunLike.coe h) x

lemma barDiff_comp_barDiff : ∀ (n : ℕ) (x : Bar k A (n + 2)),
    barDiff k A n (barDiff k A (n + 1) x) = 0
  | 0, x => by
    have h : (barDiff k A 0).comp (barDiff k A 1) = 0 := by
      apply Finsupp.lhom_ext'
      intro v
      apply LinearMap.ext_ring
      change barDiff k A 0 (barDiff k A 1 (Finsupp.single v 1)) = 0
      have hv : Finsupp.single v (1 : Env k A) =
          barHomotopy k A 1 ((basisA k A (v 0) ⊗ₜ[k] (1 : A)) •
            mkBar k A 1 (fun j => basisA k A (v j.succ))) := by
        rw [barHomotopy_tmul_mkBar]
        have h1 : ((1 : A) ⊗ₜ[k] (1 : A) : Env k A) = 1 := rfl
        rw [h1, one_smul]
        have hcons : (Fin.cons (basisA k A (v 0)) (fun j => basisA k A (v j.succ)) : Fin 2 → A) =
            fun j => basisA k A (v j) := by
          ext j; refine Fin.cases ?_ ?_ j <;> simp
        rw [hcons, mkBar_basis]
      rw [hv]
      set y := (basisA k A (v 0) ⊗ₜ[k] (1 : A)) • mkBar k A 1 (fun j => basisA k A (v j.succ))
      have hc1 := bar_contract_succ k A 0 y
      have hc0 := bar_contract_zero k A (barDiff k A 0 y)
      have ha0 := barAug_comp_barDiff k A y
      rw [ha0, map_zero, add_zero] at hc0
      have hsub : barDiff k A 1 (barHomotopy k A 1 y) = y - barHomotopy k A 0 (barDiff k A 0 y) :=
        eq_sub_of_add_eq hc1
      rw [hsub, map_sub, hc0, sub_self]
    exact congrFun (congrArg DFunLike.coe h) x
  | n + 1, x => by
    have ih := barDiff_comp_barDiff n
    have h : (barDiff k A (n + 1)).comp (barDiff k A (n + 2)) = 0 := by
      apply Finsupp.lhom_ext'
      intro v
      apply LinearMap.ext_ring
      change barDiff k A (n + 1) (barDiff k A (n + 2) (Finsupp.single v 1)) = 0
      have hv : Finsupp.single v (1 : Env k A) =
          barHomotopy k A (n + 2) ((basisA k A (v 0) ⊗ₜ[k] (1 : A)) •
            mkBar k A (n + 2) (fun j => basisA k A (v j.succ))) := by
        rw [barHomotopy_tmul_mkBar]
        have h1 : ((1 : A) ⊗ₜ[k] (1 : A) : Env k A) = 1 := rfl
        rw [h1, one_smul]
        have hcons : (Fin.cons (basisA k A (v 0)) (fun j => basisA k A (v j.succ)) :
            Fin (n + 3) → A) = fun j => basisA k A (v j) := by
          ext j; refine Fin.cases ?_ ?_ j <;> simp
        rw [hcons, mkBar_basis]
      rw [hv]
      set y := (basisA k A (v 0) ⊗ₜ[k] (1 : A)) •
        mkBar k A (n + 2) (fun j => basisA k A (v j.succ))
      have hc2 := bar_contract_succ k A (n + 1) y
      have hc1 := bar_contract_succ k A n (barDiff k A (n + 1) y)
      rw [ih y, map_zero, add_zero] at hc1
      have hsub : barDiff k A (n + 2) (barHomotopy k A (n + 2) y) =
          y - barHomotopy k A (n + 1) (barDiff k A (n + 1) y) :=
        eq_sub_of_add_eq hc2
      rw [hsub, map_sub, hc1, sub_self]
    exact congrFun (congrArg DFunLike.coe h) x

lemma barAug_surjective : Function.Surjective (barAug k A) := fun a =>
  ⟨barHomotopyAug k A a, by
    rw [barHomotopyAug_apply, map_smul, barAug_single, one_smul]
    apply AsEnv.ext
    rw [asEnv_tmul_smul, one_mul, smul_eq_mul, mul_one]⟩

lemma bar_exact_zero {x : Bar k A 0} (hx : barAug k A x = 0) :
    x ∈ LinearMap.range (barDiff k A 0) :=
  ⟨barHomotopy k A 0 x, by
    have h := bar_contract_zero k A x
    rw [hx, map_zero, add_zero] at h
    exact h⟩

lemma bar_exact_succ {n : ℕ} {x : Bar k A (n + 1)} (hx : barDiff k A n x = 0) :
    x ∈ LinearMap.range (barDiff k A (n + 1)) :=
  ⟨barHomotopy k A (n + 1) x, by
    have h := bar_contract_succ k A n x
    rw [hx, map_zero, add_zero] at h
    exact h⟩

end BarResolution

section BarComparison

variable (k A M : Type) [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

/-- The `A`-linear isomorphism `Hom_{A^e}(Bar n, M) ≃ₗ[A] HochschildCochain k A M n`. -/
noncomputable def barHomEquiv (n : ℕ) :
    (Bar k A n →ₗ[Env k A] AsEnv k A M) ≃ₗ[A] HochschildCochain k A M n where
  toFun Φ :=
    { toFun := fun a => (Φ (mkBar k A n a)).val
      map_update_add' := fun a p x y => by
        rw [(mkBar k A n).map_update_add, map_add, AsEnv.val_add]
      map_update_smul' := fun a p c x => by
        rw [(mkBar k A n).map_update_smul, LinearMap.map_smul_of_tower Φ c _, AsEnv.val_smulK] }
  map_add' Φ Ψ := by ext a; exact AsEnv.val_add _ _
  map_smul' r Φ := by ext a; exact AsEnv.val_smulA r _
  invFun f :=
    Finsupp.lsum (Env k A) fun v =>
      LinearMap.toSpanSingleton (Env k A) (AsEnv k A M) ⟨f (fun j => basisA k A (v j))⟩
  left_inv Φ := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, MultilinearMap.coe_mk]
    rw [mkBar_basis]
  right_inv f := by
    refine multilinear_ext_basis k A fun v => ?_
    change ((Finsupp.lsum (Env k A) fun w =>
      LinearMap.toSpanSingleton (Env k A) (AsEnv k A M) ⟨f (fun j => basisA k A (w j))⟩)
      (mkBar k A n (fun j => basisA k A (v j)))).val = f (fun j => basisA k A (v j))
    rw [mkBar_basis]
    simp

lemma barHomEquiv_comp_barDiff (n : ℕ) (Φ : Bar k A n →ₗ[Env k A] AsEnv k A M) :
    barHomEquiv k A M (n + 1) (Φ.comp (barDiff k A n)) =
      hochschildCoboundary k A M n (barHomEquiv k A M n Φ) := by
  ext a
  change (Φ (barDiff k A n (mkBar k A (n + 1) a))).val = _
  rw [barDiff_mkBar, map_add, map_add, map_smul, map_sum, map_zsmul, map_smul]
  have hval_sum : ∀ (s : Finset (Fin n)) (g : Fin n → AsEnv k A M),
      (∑ j ∈ s, g j).val = ∑ j ∈ s, (g j).val := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => exact AsEnv.val_zero
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, AsEnv.val_add, ih]
  rw [AsEnv.val_add, AsEnv.val_add, hval_sum, AsEnv.val_zsmul, asEnv_tmul_smul, asEnv_tmul_smul,
    mul_one, one_mul]
  simp only [hochschildCoboundary, LinearMap.coe_mk, AddHom.coe_mk,
    add_apply, smul_apply, sum_apply,
    hochschildLeftFace, hochschildMidFace, hochschildRightFace, MultilinearMap.coe_mk]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, AsEnv.val_zsmul]
  rfl

end BarComparison

section FiniteResolution

/-- Augmentation `pAug : (Fin 1 →₀ Env k A) →ₗ[Env k A] AsEnv k A A`. -/
noncomputable def pAug (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    (Fin 1 →₀ Env k A) →ₗ[Env k A] AsEnv k A A :=
  Finsupp.lsum (Env k A) fun _ =>
    LinearMap.toSpanSingleton (Env k A) (AsEnv k A A) (⟨1⟩ : AsEnv k A A)

lemma pAug_surjective (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    Function.Surjective (pAug k A) := fun a =>
  ⟨Finsupp.single 0 (a.val ⊗ₜ[k] (1 : A)), by
    simp only [pAug, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
    apply AsEnv.ext
    rw [asEnv_tmul_smul, mul_one, smul_eq_mul, mul_one]⟩

variable (k A : Type) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

lemma isNoetherianRing_env : IsNoetherianRing (Env k A) := by
  have : Algebra.FiniteType k (Env k A) := finiteType_env k A
  exact Algebra.FiniteType.isNoetherianRing k (Env k A)

/-- Given a finitely generated submodule `K` of `Fin r →₀ Env k A`, construct a finite free cover
`Fin r' →₀ Env k A →ₗ[Env k A] Fin r →₀ Env k A` whose range equals `K`. -/
noncomputable def nextFreeStep (r : ℕ) (K : Submodule (Env k A) (Fin r →₀ Env k A)) :
    Σ r' : ℕ, { f : (Fin r' →₀ Env k A) →ₗ[Env k A] (Fin r →₀ Env k A) // LinearMap.range f = K } := by
  have : IsNoetherianRing (Env k A) := isNoetherianRing_env k A
  have : Module.Finite (Env k A) (Fin r →₀ Env k A) := Module.Finite.finsupp
  have : IsNoetherian (Env k A) (Fin r →₀ Env k A) :=
    isNoetherian_of_isNoetherianRing_of_finite (Env k A) (Fin r →₀ Env k A)
  have hfg : K.FG := IsNoetherian.noetherian K
  let s : Finset (Fin r →₀ Env k A) := Classical.choose hfg
  have hs : Submodule.span (Env k A) (s : Set (Fin r →₀ Env k A)) = K := Classical.choose_spec hfg
  let e : Fin s.card ≃ s := s.equivFin.symm
  let f : (Fin s.card →₀ Env k A) →ₗ[Env k A] (Fin r →₀ Env k A) :=
    Finsupp.lsum (Env k A) fun i => LinearMap.toSpanSingleton (Env k A) _ (e i).1
  refine ⟨s.card, ⟨f, ?_⟩⟩
  rw [← hs]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Finsupp.lsum_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (e i).2)
  · rw [Submodule.span_le]
    intro x hx
    refine ⟨Finsupp.single (e.symm ⟨x, hx⟩) 1, ?_⟩
    simp [f]

/-- Recursive data `(r n, ker d_{n-1})` defining the finite free resolution `P_•` of `A` over `A ⊗_k A`. -/
noncomputable def freeResData :
    (n : ℕ) → Σ r : ℕ, Submodule (Env k A) (Fin r →₀ Env k A)
  | 0 => ⟨1, LinearMap.ker (pAug k A)⟩
  | n + 1 =>
    let d := nextFreeStep k A (freeResData n).1 (freeResData n).2
    ⟨d.1, LinearMap.ker d.2.1⟩

/-- Rank of the `n`-th finite free module `P_n`. -/
noncomputable def pRank (n : ℕ) : ℕ := (freeResData k A n).1

/-- The `n`-th finite free module `P_n = Fin (pRank n) →₀ Env k A`. -/
abbrev PMod (n : ℕ) : Type := Fin (pRank k A n) →₀ Env k A

/-- The `n`-th differential `pDiff n : P_{n+1} →ₗ[Env k A] P_n`. -/
noncomputable def pDiff (n : ℕ) : PMod k A (n + 1) →ₗ[Env k A] PMod k A n :=
  (nextFreeStep k A (freeResData k A n).1 (freeResData k A n).2).2.1

/-- Augmentation `pAug0 : PMod k A 0 →ₗ[Env k A] AsEnv k A A`. -/
noncomputable def pAug0 : PMod k A 0 →ₗ[Env k A] AsEnv k A A := pAug k A

lemma pAug0_surjective : Function.Surjective (pAug0 k A) := pAug_surjective k A

lemma pDiff_range_zero : LinearMap.range (pDiff k A 0) = LinearMap.ker (pAug0 k A) :=
  (nextFreeStep k A (freeResData k A 0).1 (freeResData k A 0).2).2.2

lemma pDiff_range_succ (n : ℕ) :
    LinearMap.range (pDiff k A (n + 1)) = LinearMap.ker (pDiff k A n) :=
  (nextFreeStep k A (freeResData k A (n + 1)).1 (freeResData k A (n + 1)).2).2.2

lemma mem_range_pDiff_zero {x : PMod k A 0} (hx : pAug0 k A x = 0) :
    x ∈ LinearMap.range (pDiff k A 0) := by
  rw [pDiff_range_zero]
  exact hx

lemma mem_range_pDiff_succ {n : ℕ} {x : PMod k A (n + 1)} (hx : pDiff k A n x = 0) :
    x ∈ LinearMap.range (pDiff k A (n + 1)) := by
  rw [pDiff_range_succ]
  exact hx

lemma pAug_comp_pDiff (x : PMod k A 1) : pAug0 k A (pDiff k A 0 x) = 0 := by
  have hx : pDiff k A 0 x ∈ LinearMap.ker (pAug0 k A) := by
    rw [← pDiff_range_zero]; exact ⟨x, rfl⟩
  exact hx

lemma pDiff_comp_pDiff (n : ℕ) (x : PMod k A (n + 2)) :
    pDiff k A n (pDiff k A (n + 1) x) = 0 := by
  have hx : pDiff k A (n + 1) x ∈ LinearMap.ker (pDiff k A n) := by
    rw [← pDiff_range_succ]; exact ⟨x, rfl⟩
  exact hx

/-- General lifting lemma for free modules `α →₀ R`. -/
lemma lift_finsupp {R α Y Z : Type} [CommRing R] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]
    (q : Z →ₗ[R] Y) (φ : (α →₀ R) →ₗ[R] Y)
    (h : ∀ i, φ (Finsupp.single i 1) ∈ LinearMap.range q) :
    ∃ ψ : (α →₀ R) →ₗ[R] Z, q.comp ψ = φ := by
  refine ⟨Finsupp.lsum R fun i => LinearMap.toSpanSingleton R Z (Classical.choose (h i)), ?_⟩
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  simpa using Classical.choose_spec (h i)

/-- Invariant for degree `n` of the chain map `f : Bar_• → P_•`. -/
def GoodF (n : ℕ) (f : Bar k A n →ₗ[Env k A] PMod k A n) : Prop :=
  ∀ x : Bar k A (n + 1), f (barDiff k A n x) ∈ LinearMap.range (pDiff k A n)

/-- Existence of degree 0 of `f : Bar_• → P_•`. -/
lemma exists_chainF0 :
    ∃ f : Bar k A 0 →ₗ[Env k A] PMod k A 0, (pAug0 k A).comp f = barAug k A :=
  lift_finsupp (pAug0 k A) (barAug k A) fun i => by
    obtain ⟨y, hy⟩ := pAug0_surjective k A (barAug k A (Finsupp.single i 1))
    exact ⟨y, hy⟩

/-- Existence of degree `n + 1` of `f : Bar_• → P_•` given degree `n`. -/
lemma exists_chainF_succ (n : ℕ) (fn : Bar k A n →ₗ[Env k A] PMod k A n) (hfn : GoodF k A n fn) :
    ∃ f : Bar k A (n + 1) →ₗ[Env k A] PMod k A (n + 1),
      (pDiff k A n).comp f = fn.comp (barDiff k A n) :=
  lift_finsupp (pDiff k A n) (fn.comp (barDiff k A n)) fun i => hfn (Finsupp.single i 1)

/-- Chain map `f : Bar_• → P_•` lifting `id_A`. -/
noncomputable def chainF :
    (n : ℕ) → { f : Bar k A n →ₗ[Env k A] PMod k A n // GoodF k A n f }
  | 0 =>
    ⟨Classical.choose (exists_chainF0 k A), fun x => by
      refine mem_range_pDiff_zero k A ?_
      have h0 := Classical.choose_spec (exists_chainF0 k A)
      calc pAug0 k A (Classical.choose (exists_chainF0 k A) (barDiff k A 0 x))
          = ((pAug0 k A).comp (Classical.choose (exists_chainF0 k A))) (barDiff k A 0 x) := rfl
        _ = barAug k A (barDiff k A 0 x) := by rw [h0]
        _ = 0 := barAug_comp_barDiff k A x⟩
  | n + 1 =>
    ⟨Classical.choose (exists_chainF_succ k A n (chainF n).1 (chainF n).2), fun x => by
      refine mem_range_pDiff_succ k A ?_
      have hspec := Classical.choose_spec (exists_chainF_succ k A n (chainF n).1 (chainF n).2)
      calc pDiff k A n
            (Classical.choose (exists_chainF_succ k A n (chainF n).1 (chainF n).2)
              (barDiff k A (n + 1) x))
          = ((pDiff k A n).comp
              (Classical.choose (exists_chainF_succ k A n (chainF n).1 (chainF n).2)))
              (barDiff k A (n + 1) x) := rfl
        _ = (chainF n).1 (barDiff k A n (barDiff k A (n + 1) x)) := by rw [hspec]; rfl
        _ = 0 := by rw [barDiff_comp_barDiff, map_zero]⟩

lemma chainF_comm0 : (pAug0 k A).comp (chainF k A 0).1 = barAug k A :=
  Classical.choose_spec (exists_chainF0 k A)

lemma chainF_comm (n : ℕ) :
    (pDiff k A n).comp (chainF k A (n + 1)).1 = (chainF k A n).1.comp (barDiff k A n) :=
  Classical.choose_spec (exists_chainF_succ k A n (chainF k A n).1 (chainF k A n).2)

/-- Invariant for degree `n` of the chain map `g : P_• → Bar_•`. -/
def GoodG (n : ℕ) (g : PMod k A n →ₗ[Env k A] Bar k A n) : Prop :=
  ∀ x : PMod k A (n + 1), g (pDiff k A n x) ∈ LinearMap.range (barDiff k A n)

/-- Existence of degree 0 of `g : P_• → Bar_•`. -/
lemma exists_chainG0 :
    ∃ g : PMod k A 0 →ₗ[Env k A] Bar k A 0, (barAug k A).comp g = pAug0 k A :=
  lift_finsupp (barAug k A) (pAug0 k A) fun i => by
    obtain ⟨y, hy⟩ := barAug_surjective k A (pAug0 k A (Finsupp.single i 1))
    exact ⟨y, hy⟩

/-- Existence of degree `n + 1` of `g : P_• → Bar_•` given degree `n`. -/
lemma exists_chainG_succ (n : ℕ) (gn : PMod k A n →ₗ[Env k A] Bar k A n) (hgn : GoodG k A n gn) :
    ∃ g : PMod k A (n + 1) →ₗ[Env k A] Bar k A (n + 1),
      (barDiff k A n).comp g = gn.comp (pDiff k A n) :=
  lift_finsupp (barDiff k A n) (gn.comp (pDiff k A n)) fun i => hgn (Finsupp.single i 1)

/-- Chain map `g : P_• → Bar_•` lifting `id_A`. -/
noncomputable def chainG :
    (n : ℕ) → { g : PMod k A n →ₗ[Env k A] Bar k A n // GoodG k A n g }
  | 0 =>
    ⟨Classical.choose (exists_chainG0 k A), fun x => by
      refine bar_exact_zero k A ?_
      have h0 := Classical.choose_spec (exists_chainG0 k A)
      calc barAug k A (Classical.choose (exists_chainG0 k A) (pDiff k A 0 x))
          = ((barAug k A).comp (Classical.choose (exists_chainG0 k A))) (pDiff k A 0 x) := rfl
        _ = pAug0 k A (pDiff k A 0 x) := by rw [h0]
        _ = 0 := pAug_comp_pDiff k A x⟩
  | n + 1 =>
    ⟨Classical.choose (exists_chainG_succ k A n (chainG n).1 (chainG n).2), fun x => by
      refine bar_exact_succ k A ?_
      have hspec := Classical.choose_spec (exists_chainG_succ k A n (chainG n).1 (chainG n).2)
      calc barDiff k A n
            (Classical.choose (exists_chainG_succ k A n (chainG n).1 (chainG n).2)
              (pDiff k A (n + 1) x))
          = ((barDiff k A n).comp
              (Classical.choose (exists_chainG_succ k A n (chainG n).1 (chainG n).2)))
              (pDiff k A (n + 1) x) := rfl
        _ = (chainG n).1 (pDiff k A n (pDiff k A (n + 1) x)) := by rw [hspec]; rfl
        _ = 0 := by rw [pDiff_comp_pDiff, map_zero]⟩

lemma chainG_comm0 : (barAug k A).comp (chainG k A 0).1 = pAug0 k A :=
  Classical.choose_spec (exists_chainG0 k A)

lemma chainG_comm (n : ℕ) :
    (barDiff k A n).comp (chainG k A (n + 1)).1 = (chainG k A n).1.comp (pDiff k A n) :=
  Classical.choose_spec (exists_chainG_succ k A n (chainG k A n).1 (chainG k A n).2)

/-- Invariant for degree `n` of the chain homotopy `h : Bar_n → Bar_{n+1}` between `g ∘ f` and `id`. -/
def GoodH (n : ℕ) (h : Bar k A n →ₗ[Env k A] Bar k A (n + 1)) : Prop :=
  ∀ x : Bar k A (n + 1),
    (chainG k A (n + 1)).1 ((chainF k A (n + 1)).1 x) - x - h (barDiff k A n x) ∈
      LinearMap.range (barDiff k A (n + 1))

lemma exists_chainH0 :
    ∃ h : Bar k A 0 →ₗ[Env k A] Bar k A 1,
      (barDiff k A 0).comp h = (chainG k A 0).1.comp (chainF k A 0).1 - LinearMap.id :=
  lift_finsupp (barDiff k A 0) ((chainG k A 0).1.comp (chainF k A 0).1 - LinearMap.id) fun i => by
    refine bar_exact_zero k A ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub]
    have h1 : barAug k A ((chainG k A 0).1 ((chainF k A 0).1 (Finsupp.single i 1))) =
        barAug k A (Finsupp.single i 1) := by
      calc barAug k A ((chainG k A 0).1 ((chainF k A 0).1 (Finsupp.single i 1)))
          = ((barAug k A).comp (chainG k A 0).1) ((chainF k A 0).1 (Finsupp.single i 1)) := rfl
        _ = ((pAug0 k A).comp (chainF k A 0).1) (Finsupp.single i 1) := by rw [chainG_comm0]; rfl
        _ = barAug k A (Finsupp.single i 1) := by rw [chainF_comm0]
    rw [h1, sub_self]

lemma exists_chainH_succ (n : ℕ) (hn : Bar k A n →ₗ[Env k A] Bar k A (n + 1))
    (hhn : GoodH k A n hn) :
    ∃ h : Bar k A (n + 1) →ₗ[Env k A] Bar k A (n + 2),
      (barDiff k A (n + 1)).comp h =
        (chainG k A (n + 1)).1.comp (chainF k A (n + 1)).1 - LinearMap.id -
          hn.comp (barDiff k A n) :=
  lift_finsupp (barDiff k A (n + 1))
    ((chainG k A (n + 1)).1.comp (chainF k A (n + 1)).1 - LinearMap.id - hn.comp (barDiff k A n))
    fun i => hhn (Finsupp.single i 1)

/-- Chain homotopy `h : Bar_n → Bar_{n+1}` between `g ∘ f` and `id_{Bar}`. -/
noncomputable def chainH :
    (n : ℕ) → { h : Bar k A n →ₗ[Env k A] Bar k A (n + 1) // GoodH k A n h }
  | 0 =>
    ⟨Classical.choose (exists_chainH0 k A), fun x => by
      refine bar_exact_succ k A ?_
      have hh0 := Classical.choose_spec (exists_chainH0 k A)
      rw [map_sub, map_sub]
      have hgf : barDiff k A 0 ((chainG k A 1).1 ((chainF k A 1).1 x)) =
          (chainG k A 0).1 ((chainF k A 0).1 (barDiff k A 0 x)) := by
        calc barDiff k A 0 ((chainG k A 1).1 ((chainF k A 1).1 x))
            = ((barDiff k A 0).comp (chainG k A 1).1) ((chainF k A 1).1 x) := rfl
          _ = (chainG k A 0).1 (((pDiff k A 0).comp (chainF k A 1).1) x) := by
              rw [chainG_comm]; rfl
          _ = (chainG k A 0).1 ((chainF k A 0).1 (barDiff k A 0 x)) := by
              rw [chainF_comm]; rfl
      have hdh : barDiff k A 0 (Classical.choose (exists_chainH0 k A) (barDiff k A 0 x)) =
          (chainG k A 0).1 ((chainF k A 0).1 (barDiff k A 0 x)) - barDiff k A 0 x :=
        congrFun (congrArg DFunLike.coe hh0) (barDiff k A 0 x)
      rw [hgf, hdh, sub_self]⟩
  | n + 1 =>
    ⟨Classical.choose (exists_chainH_succ k A n (chainH n).1 (chainH n).2), fun x => by
      refine bar_exact_succ k A ?_
      have hspec := Classical.choose_spec (exists_chainH_succ k A n (chainH n).1 (chainH n).2)
      rw [map_sub, map_sub]
      have hgf : barDiff k A (n + 1) ((chainG k A (n + 2)).1 ((chainF k A (n + 2)).1 x)) =
          (chainG k A (n + 1)).1 ((chainF k A (n + 1)).1 (barDiff k A (n + 1) x)) := by
        calc barDiff k A (n + 1) ((chainG k A (n + 2)).1 ((chainF k A (n + 2)).1 x))
            = ((barDiff k A (n + 1)).comp (chainG k A (n + 2)).1) ((chainF k A (n + 2)).1 x) := rfl
          _ = (chainG k A (n + 1)).1 (((pDiff k A (n + 1)).comp (chainF k A (n + 2)).1) x) := by
              rw [chainG_comm]; rfl
          _ = (chainG k A (n + 1)).1 ((chainF k A (n + 1)).1 (barDiff k A (n + 1) x)) := by
              rw [chainF_comm]; rfl
      have hdh : barDiff k A (n + 1)
          (Classical.choose (exists_chainH_succ k A n (chainH n).1 (chainH n).2)
            (barDiff k A (n + 1) x)) =
          (chainG k A (n + 1)).1 ((chainF k A (n + 1)).1 (barDiff k A (n + 1) x)) -
            barDiff k A (n + 1) x := by
        have h1 := congrFun (congrArg DFunLike.coe hspec) (barDiff k A (n + 1) x)
        change barDiff k A (n + 1)
            (Classical.choose (exists_chainH_succ k A n (chainH n).1 (chainH n).2)
              (barDiff k A (n + 1) x)) =
          (chainG k A (n + 1)).1 ((chainF k A (n + 1)).1 (barDiff k A (n + 1) x)) -
            barDiff k A (n + 1) x -
            (chainH n).1 (barDiff k A n (barDiff k A (n + 1) x)) at h1
        rw [barDiff_comp_barDiff, map_zero, sub_zero] at h1
        exact h1
      rw [hgf, hdh, sub_self]⟩

lemma chainH_comm0 :
    (barDiff k A 0).comp (chainH k A 0).1 =
      (chainG k A 0).1.comp (chainF k A 0).1 - LinearMap.id :=
  Classical.choose_spec (exists_chainH0 k A)

lemma chainH_comm (n : ℕ) :
    (barDiff k A (n + 1)).comp (chainH k A (n + 1)).1 + (chainH k A n).1.comp (barDiff k A n) =
      (chainG k A (n + 1)).1.comp (chainF k A (n + 1)).1 - LinearMap.id := by
  have hspec := Classical.choose_spec
    (exists_chainH_succ k A n (chainH k A n).1 (chainH k A n).2)
  change (barDiff k A (n + 1)).comp
      (Classical.choose (exists_chainH_succ k A n (chainH k A n).1 (chainH k A n).2)) +
      (chainH k A n).1.comp (barDiff k A n) = _
  rw [hspec]
  exact sub_add_cancel ((chainG k A (n + 1)).1.comp (chainF k A (n + 1)).1 - LinearMap.id)
    ((chainH k A n).1.comp (barDiff k A n))

end FiniteResolution

section MainProof

variable (k : Type) [Field k]
  (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [Module.Finite A M]

/-- The `A`-linear isomorphism `Hom_{A^e}(Fin r →₀ A^e, M) ≃ₗ[A] (Fin r → M)`. -/
noncomputable def freeHomEquiv (r : ℕ) :
    ((Fin r →₀ Env k A) →ₗ[Env k A] AsEnv k A M) ≃ₗ[A] (Fin r → M) where
  toFun ψ i := (ψ (Finsupp.single i 1)).val
  map_add' _ _ := by ext i; exact AsEnv.val_add _ _
  map_smul' r _ := by ext i; exact AsEnv.val_smulA r _
  invFun v := Finsupp.lsum (Env k A) fun i => LinearMap.toSpanSingleton (Env k A) (AsEnv k A M) ⟨v i⟩
  left_inv ψ := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul]
  right_inv v := by
    ext i
    simp

/-- Coboundary map on `Hom_{A^e}(P_•, M)`. -/
noncomputable def pCoboundary (n : ℕ) :
    (PMod k A n →ₗ[Env k A] AsEnv k A M) →ₗ[A] (PMod k A (n + 1) →ₗ[Env k A] AsEnv k A M) where
  toFun ψ := ψ.comp (pDiff k A n)
  map_add' _ _ := by apply LinearMap.ext; intro x; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro x; rfl

/-- Main theorem: `HH^n(A, M)` is a finitely generated `A`-module for every `n : ℕ`. -/
theorem hochschild_finite (n : ℕ) : Module.Finite A (HochschildCohomology k A M n) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite A (Fin (pRank k A n) → M) := Module.Finite.pi
  have : Module.Finite A (PMod k A n →ₗ[Env k A] AsEnv k A M) :=
    Module.Finite.equiv (freeHomEquiv k A M (pRank k A n)).symm
  have : IsNoetherian A (PMod k A n →ₗ[Env k A] AsEnv k A M) :=
    isNoetherian_of_isNoetherianRing_of_finite A _
  let ZP := LinearMap.ker (pCoboundary k A M n)
  have : Module.Finite A ZP :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ZP)
  let toZ : ZP →ₗ[A] LinearMap.ker (hochschildCoboundary k A M n) :=
    { toFun := fun ψ =>
        ⟨barHomEquiv k A M n (ψ.1.comp (chainF k A n).1), by
          rw [LinearMap.mem_ker, ← barHomEquiv_comp_barDiff]
          have hcomp : (ψ.1.comp (chainF k A n).1).comp (barDiff k A n) = 0 := by
            apply LinearMap.ext
            intro x
            have hf := chainF_comm k A n
            have hψ : ψ.1.comp (pDiff k A n) = 0 := ψ.2
            calc (ψ.1.comp (chainF k A n).1) (barDiff k A n x)
                = ψ.1 (((chainF k A n).1.comp (barDiff k A n)) x) := rfl
              _ = ψ.1 (((pDiff k A n).comp (chainF k A (n + 1)).1) x) := by rw [← hf]
              _ = (ψ.1.comp (pDiff k A n)) ((chainF k A (n + 1)).1 x) := rfl
              _ = 0 := by rw [hψ]; rfl
          rw [hcomp, map_zero]⟩
      map_add' := fun ψ₁ ψ₂ => by
        apply Subtype.ext
        change barHomEquiv k A M n ((ψ₁.1 + ψ₂.1).comp (chainF k A n).1) =
          barHomEquiv k A M n (ψ₁.1.comp (chainF k A n).1) +
            barHomEquiv k A M n (ψ₂.1.comp (chainF k A n).1)
        rw [LinearMap.add_comp, map_add]
      map_smul' := fun r ψ => by
        apply Subtype.ext
        change barHomEquiv k A M n ((r • ψ.1).comp (chainF k A n).1) =
          r • barHomEquiv k A M n (ψ.1.comp (chainF k A n).1)
        have hsm : (r • ψ.1).comp (chainF k A n).1 = r • (ψ.1.comp (chainF k A n).1) := by
          apply LinearMap.ext; intro x; rfl
        rw [hsm, map_smul] }
  let Φmap : ZP →ₗ[A] HochschildCohomology k A M n :=
    (Submodule.mkQ _).comp toZ
  refine Module.Finite.of_surjective Φmap ?_
  intro q
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let φ : Bar k A n →ₗ[Env k A] AsEnv k A M := (barHomEquiv k A M n).symm c
  have hφ : φ.comp (barDiff k A n) = 0 := by
    apply (barHomEquiv k A M (n + 1)).injective
    rw [barHomEquiv_comp_barDiff, map_zero]
    simpa [φ] using hc
  let ψ : PMod k A n →ₗ[Env k A] AsEnv k A M := φ.comp (chainG k A n).1
  have hψ : ψ ∈ ZP := by
    rw [LinearMap.mem_ker]
    change (φ.comp (chainG k A n).1).comp (pDiff k A n) = 0
    apply LinearMap.ext
    intro x
    have hg := chainG_comm k A n
    calc φ ((chainG k A n).1 (pDiff k A n x))
        = φ (((chainG k A n).1.comp (pDiff k A n)) x) := rfl
      _ = φ (((barDiff k A n).comp (chainG k A (n + 1)).1) x) := by rw [← hg]
      _ = (φ.comp (barDiff k A n)) ((chainG k A (n + 1)).1 x) := rfl
      _ = 0 := by rw [hφ]; rfl
  refine ⟨⟨ψ, hψ⟩, ?_⟩
  change Submodule.Quotient.mk (toZ ⟨ψ, hψ⟩) = Submodule.Quotient.mk ⟨c, hc⟩
  rw [Submodule.Quotient.eq]
  change (toZ ⟨ψ, hψ⟩ - ⟨c, hc⟩ : LinearMap.ker (hochschildCoboundary k A M n)).1 ∈
    hochschildCoboundaries k A M n
  have hdiff : (toZ ⟨ψ, hψ⟩ - ⟨c, hc⟩ : LinearMap.ker (hochschildCoboundary k A M n)).1 =
      barHomEquiv k A M n (φ.comp ((chainG k A n).1.comp (chainF k A n).1 - LinearMap.id)) := by
    change barHomEquiv k A M n ((φ.comp (chainG k A n).1).comp (chainF k A n).1) - c = _
    have hcφ : c = barHomEquiv k A M n φ := by simp [φ]
    rw [hcφ, ← map_sub]
    congr 1
    apply LinearMap.ext
    intro x
    simp [LinearMap.comp_apply, map_sub]
  rw [hdiff]
  cases n with
  | zero =>
    rw [← chainH_comm0 k A]
    have hzero : φ.comp ((barDiff k A 0).comp (chainH k A 0).1) = 0 := by
      apply LinearMap.ext
      intro x
      calc φ (barDiff k A 0 ((chainH k A 0).1 x))
          = (φ.comp (barDiff k A 0)) ((chainH k A 0).1 x) := rfl
        _ = 0 := by rw [hφ]; rfl
    rw [hzero, map_zero]
    exact Submodule.zero_mem _
  | succ m =>
    rw [← chainH_comm k A m]
    have hcomp : φ.comp ((barDiff k A (m + 1)).comp (chainH k A (m + 1)).1 +
        (chainH k A m).1.comp (barDiff k A m)) =
        (φ.comp (chainH k A m).1).comp (barDiff k A m) := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      have hz : φ (barDiff k A (m + 1) ((chainH k A (m + 1)).1 x)) = 0 := by
        calc φ (barDiff k A (m + 1) ((chainH k A (m + 1)).1 x))
            = (φ.comp (barDiff k A (m + 1))) ((chainH k A (m + 1)).1 x) := rfl
          _ = 0 := by rw [hφ]; rfl
      rw [hz, zero_add]
    rw [hcomp, barHomEquiv_comp_barDiff]
    exact ⟨barHomEquiv k A M m (φ.comp (chainH k A m).1), rfl⟩

end MainProof

end MO139501Proof

theorem OMA.solution : type_of% @OMA.S_mo_139501.main :=
  fun k _ A _ _ _ M _ _ _ _ _ n => MO139501Proof.hochschild_finite k A M n
