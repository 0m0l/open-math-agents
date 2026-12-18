import OMAStatements.S_mo_380306
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.LinearAlgebra.Basis.VectorSpace

open CategoryTheory CategoryTheory.Limits Coalgebra
open scoped TensorProduct

namespace OMA.P_mo_380306

open OMA.S_mo_380306

universe u v w

@[simp]
private lemma actionMap_tmul_val {k : Type u} {H : Type v} {M : Type w}
    [CommSemiring k] [Semiring H] [Algebra k H]
    [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
    (h : H) (m : M) :
    actionMap k H M (h ⊗ₜ[k] m) = h • m :=
  rfl

private lemma hom_ext {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
    {M N : YetterDrinfeld.{u, v, w} k H} {f g : YetterDrinfeld.Hom M N}
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

section Helpers

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

private lemma flat_field (k : Type u) [Field k] (A : Type*) [AddCommGroup A] [Module k A] :
    Module.Flat k A :=
  letI : Module.Free k A := Module.Free.of_divisionRing k A
  Module.Flat.of_free

private lemma lTensor_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module k M] [Module k N] (f : M →ₗ[k] N) (hf : Function.Injective f) :
    Function.Injective (f.lTensor H) := by
  have : Module.Flat k H := flat_field k H
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

private lemma lTensor_lTensor_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module k M] [Module k N] (f : M →ₗ[k] N) (hf : Function.Injective f) :
    Function.Injective ((f.lTensor H).lTensor H) :=
  lTensor_injective (f.lTensor H) (lTensor_injective f hf)

private lemma lTensor_k_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module k M] [Module k N] (f : M →ₗ[k] N) (hf : Function.Injective f) :
    Function.Injective (f.lTensor k) :=
  Module.Flat.lTensor_preserves_injective_linearMap f hf

private lemma ydLHS_natural {M N : Type w}
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
    [AddCommGroup N] [Module k N] [Module H N] [IsScalarTower k H N]
    (δM : M →ₗ[k] H ⊗[k] M) (δN : N →ₗ[k] H ⊗[k] N)
    (f : M →ₗ[H] N) (hf : (f.restrictScalars k).lTensor H ∘ₗ δM = δN ∘ₗ f.restrictScalars k) :
    (f.restrictScalars k).lTensor H ∘ₗ ydLHS k H M δM =
      ydLHS k H N δN ∘ₗ (f.restrictScalars k).lTensor H := by
  apply TensorProduct.ext'
  intro h m
  have hco : (f.restrictScalars k).lTensor H (δM m) = δN (f m) := LinearMap.congr_fun hf m
  change (f.restrictScalars k).lTensor H
      (TensorProduct.map (LinearMap.mul' k H) (actionMap k H M)
        ((TensorProduct.tensorTensorTensorComm k H H H M)
          (Coalgebra.comul (R := k) h ⊗ₜ[k] δM m))) =
    TensorProduct.map (LinearMap.mul' k H) (actionMap k H N)
      ((TensorProduct.tensorTensorTensorComm k H H H N)
        (Coalgebra.comul (R := k) h ⊗ₜ[k] δN (f m)))
  rw [← hco]
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul h1 h2 =>
    induction δM m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m1 m0 =>
      simp [TensorProduct.tensorTensorTensorComm_tmul, map_smul]

private lemma ydRHS_inner_tmul {M : Type w}
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
    (δM : M →ₗ[k] H ⊗[k] M) (h1 h2 : H) (m : M) :
    (LinearMap.rTensor M (LinearMap.mul' k H))
      ((TensorProduct.assoc k H H M).symm
        ((LinearMap.lTensor H (TensorProduct.comm k M H).toLinearMap)
          ((TensorProduct.assoc k H M H)
            ((LinearMap.rTensor H δM)
              ((LinearMap.rTensor H (actionMap k H M))
                ((TensorProduct.assoc k H M H).symm
                  ((LinearMap.lTensor H (TensorProduct.comm k H M).toLinearMap)
                    ((TensorProduct.assoc k H H M) ((h1 ⊗ₜ[k] h2) ⊗ₜ[k] m))))))))) =
      (LinearMap.rTensor M (LinearMap.mul' k H))
        ((TensorProduct.assoc k H H M).symm
          ((LinearMap.lTensor H (TensorProduct.comm k M H).toLinearMap)
            ((TensorProduct.assoc k H M H) (δM (h1 • m) ⊗ₜ[k] h2)))) :=
  rfl

private lemma ydRHS_natural {M N : Type w}
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
    [AddCommGroup N] [Module k N] [Module H N] [IsScalarTower k H N]
    (δM : M →ₗ[k] H ⊗[k] M) (δN : N →ₗ[k] H ⊗[k] N)
    (f : M →ₗ[H] N) (hf : (f.restrictScalars k).lTensor H ∘ₗ δM = δN ∘ₗ f.restrictScalars k) :
    (f.restrictScalars k).lTensor H ∘ₗ ydRHS k H M δM =
      ydRHS k H N δN ∘ₗ (f.restrictScalars k).lTensor H := by
  apply TensorProduct.ext'
  intro h m
  change (f.restrictScalars k).lTensor H
      ((LinearMap.rTensor M (LinearMap.mul' k H))
        ((TensorProduct.assoc k H H M).symm
          ((LinearMap.lTensor H (TensorProduct.comm k M H).toLinearMap)
            ((TensorProduct.assoc k H M H)
              ((LinearMap.rTensor H δM)
                ((LinearMap.rTensor H (actionMap k H M))
                  ((TensorProduct.assoc k H M H).symm
                    ((LinearMap.lTensor H (TensorProduct.comm k H M).toLinearMap)
                      ((TensorProduct.assoc k H H M)
                        (Coalgebra.comul (R := k) h ⊗ₜ[k] m)))))))))) =
    (LinearMap.rTensor N (LinearMap.mul' k H))
      ((TensorProduct.assoc k H H N).symm
        ((LinearMap.lTensor H (TensorProduct.comm k N H).toLinearMap)
          ((TensorProduct.assoc k H N H)
            ((LinearMap.rTensor H δN)
              ((LinearMap.rTensor H (actionMap k H N))
                ((TensorProduct.assoc k H N H).symm
                  ((LinearMap.lTensor H (TensorProduct.comm k H N).toLinearMap)
                    ((TensorProduct.assoc k H H N)
                      (Coalgebra.comul (R := k) h ⊗ₜ[k] f m)))))))))
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul h1 h2 =>
    rw [ydRHS_inner_tmul, ydRHS_inner_tmul]
    have hco : (f.restrictScalars k).lTensor H (δM (h1 • m)) = δN (f (h1 • m)) :=
      LinearMap.congr_fun hf (h1 • m)
    rw [f.map_smul h1 m] at hco
    rw [← hco]
    induction δM (h1 • m) using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a b =>
      change (f.restrictScalars k).lTensor H ((a * h2) ⊗ₜ[k] b) = (a * h2) ⊗ₜ[k] f b
      simp

private lemma lTensor_assoc_comm {M N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) :
    (f.lTensor H).lTensor H ∘ₗ (TensorProduct.assoc k H H M).toLinearMap =
      (TensorProduct.assoc k H H N).toLinearMap ∘ₗ
        (LinearMap.lTensor (H ⊗[k] H) f) := by
  apply TensorProduct.ext'
  intro hh m
  induction hh using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul h1 h2 => simp

private lemma lTensor_assoc_comm_apply {M N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) (z : (H ⊗[k] H) ⊗[k] M) :
    (f.lTensor H).lTensor H ((TensorProduct.assoc k H H M).toLinearMap z) =
      (TensorProduct.assoc k H H N).toLinearMap (LinearMap.lTensor (H ⊗[k] H) f z) :=
  LinearMap.congr_fun (lTensor_assoc_comm f) z

private lemma lTensor_rTensor_comul {M N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) :
    LinearMap.lTensor (H ⊗[k] H) f ∘ₗ (Coalgebra.comul (R := k)).rTensor M =
      (Coalgebra.comul (R := k)).rTensor N ∘ₗ f.lTensor H := by
  apply TensorProduct.ext'
  intro h m
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

private lemma lTensor_rTensor_comul_apply {M N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) (z : H ⊗[k] M) :
    LinearMap.lTensor (H ⊗[k] H) f ((Coalgebra.comul (R := k)).rTensor M z) =
      (Coalgebra.comul (R := k)).rTensor N (f.lTensor H z) :=
  LinearMap.congr_fun (lTensor_rTensor_comul f) z

private lemma lTensor_rTensor_counit {M N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) :
    f.lTensor k ∘ₗ (Coalgebra.counit (R := k)).rTensor M =
      (Coalgebra.counit (R := k)).rTensor N ∘ₗ f.lTensor H := by
  apply TensorProduct.ext'
  intro h m
  simp

private lemma lTensor_mk_one {M N : Type w}
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) :
    f.lTensor k ∘ₗ TensorProduct.mk k k M 1 = TensorProduct.mk k k N 1 ∘ₗ f := by
  ext m
  simp

end Helpers

section Preadditive

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

instance (M N : YetterDrinfeld.{u, v, w} k H) : Add (M ⟶ N) where
  add f g := ⟨f.toLinearMap + g.toLinearMap, by
    ext m
    have hf := LinearMap.congr_fun f.comm_coaction m
    have hg := LinearMap.congr_fun g.comm_coaction m
    change (LinearMap.lTensor H (f.toLinearMap.restrictScalars k +
        g.toLinearMap.restrictScalars k)) (M.coaction m) =
      N.coaction (f.toLinearMap m + g.toLinearMap m)
    rw [LinearMap.lTensor_add, LinearMap.add_apply, map_add]
    simpa [LinearMap.comp_apply] using congrArg₂ (· + ·) hf hg⟩

instance (M N : YetterDrinfeld.{u, v, w} k H) : Zero (M ⟶ N) where
  zero := ⟨0, by ext m; simp⟩

instance (M N : YetterDrinfeld.{u, v, w} k H) : Neg (M ⟶ N) where
  neg f := ⟨-f.toLinearMap, by
    ext m
    have hf := LinearMap.congr_fun f.comm_coaction m
    change (LinearMap.lTensor H (-(f.toLinearMap.restrictScalars k))) (M.coaction m) =
      N.coaction (-f.toLinearMap m)
    rw [LinearMap.lTensor_neg, LinearMap.neg_apply, map_neg]
    simpa [LinearMap.comp_apply] using congrArg (-·) hf⟩

instance (M N : YetterDrinfeld.{u, v, w} k H) : Sub (M ⟶ N) where
  sub f g := ⟨f.toLinearMap - g.toLinearMap, by
    ext m
    have hf := LinearMap.congr_fun f.comm_coaction m
    have hg := LinearMap.congr_fun g.comm_coaction m
    change (LinearMap.lTensor H (f.toLinearMap.restrictScalars k -
        g.toLinearMap.restrictScalars k)) (M.coaction m) =
      N.coaction (f.toLinearMap m - g.toLinearMap m)
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply, map_sub]
    simpa [LinearMap.comp_apply] using congrArg₂ (· - ·) hf hg⟩

instance (M N : YetterDrinfeld.{u, v, w} k H) : AddCommGroup (M ⟶ N) where
  add_assoc a b c := hom_ext (add_assoc a.toLinearMap b.toLinearMap c.toLinearMap)
  zero_add a := hom_ext (zero_add a.toLinearMap)
  add_zero a := hom_ext (add_zero a.toLinearMap)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := hom_ext (neg_add_cancel a.toLinearMap)
  add_comm a b := hom_ext (add_comm a.toLinearMap b.toLinearMap)
  sub_eq_add_neg a b := hom_ext (sub_eq_add_neg a.toLinearMap b.toLinearMap)

instance : Preadditive (YetterDrinfeld.{u, v, w} k H) where
  add_comp _ _ _ _ _ h := hom_ext (LinearMap.ext fun _ => map_add h.toLinearMap _ _)
  comp_add _ _ _ _ _ _ := hom_ext (LinearMap.ext fun _ => rfl)

end Preadditive

section FiniteProducts

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

private lemma punit_tensor_subsingleton (A : Type*) [AddCommGroup A] [Module k A] :
    Subsingleton (A ⊗[k] PUnit.{w + 1}) :=
  ⟨fun a b => by
    suffices ∀ x : A ⊗[k] PUnit.{w + 1}, x = 0 from (this a).trans (this b).symm
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | add x y hx hy => simp [hx, hy]
    | tmul a u => rw [Subsingleton.elim u 0, TensorProduct.tmul_zero]⟩

private def zeroObj (k : Type u) [Field k] (H : Type v) [Ring H] [HopfAlgebra k H] :
    YetterDrinfeld.{u, v, w} k H where
  carrier := PUnit
  coaction := 0
  coassoc_coaction := by ext ⟨⟩; simp
  counit_coaction := by
    ext ⟨⟩
    exact @Subsingleton.elim _ (punit_tensor_subsingleton (k := k) k) _ _
  yd_compat := by
    apply TensorProduct.ext'
    intro h ⟨⟩
    exact @Subsingleton.elim _ (punit_tensor_subsingleton (k := k) H) _ _

private lemma hasTerminal_yetterDrinfeld : HasTerminal (YetterDrinfeld.{u, v, w} k H) :=
  ⟨fun _ => HasLimit.mk
    ⟨Cone.mk (zeroObj k H) ⟨fun j => j.as.elim, fun {j} => j.as.elim⟩,
      { lift := fun _ => ⟨0, by
          ext m
          exact @Subsingleton.elim _ (punit_tensor_subsingleton (k := k) H) _ _⟩
        fac := fun _ j => j.as.elim
        uniq := fun _ _ _ => hom_ext (LinearMap.ext fun _ =>
          @Subsingleton.elim PUnit _ _ _) }⟩⟩

private def prodCoaction (M N : YetterDrinfeld.{u, v, w} k H) :
    M × N →ₗ[k] H ⊗[k] (M × N) :=
  LinearMap.coprod
    ((LinearMap.inl k M N).lTensor H ∘ₗ M.coaction)
    ((LinearMap.inr k M N).lTensor H ∘ₗ N.coaction)

private lemma inl_comm_coaction (M N : YetterDrinfeld.{u, v, w} k H) :
    ((LinearMap.inl H M N).restrictScalars k).lTensor H ∘ₗ M.coaction =
      prodCoaction M N ∘ₗ (LinearMap.inl H M N).restrictScalars k := by
  ext m
  change (LinearMap.lTensor H (LinearMap.inl k M N)) (M.coaction m) = prodCoaction M N (m, 0)
  simp [prodCoaction]

private lemma inr_comm_coaction (M N : YetterDrinfeld.{u, v, w} k H) :
    ((LinearMap.inr H M N).restrictScalars k).lTensor H ∘ₗ N.coaction =
      prodCoaction M N ∘ₗ (LinearMap.inr H M N).restrictScalars k := by
  ext n
  change (LinearMap.lTensor H (LinearMap.inr k M N)) (N.coaction n) = prodCoaction M N (0, n)
  simp [prodCoaction]

private def prodObj (M N : YetterDrinfeld.{u, v, w} k H) : YetterDrinfeld.{u, v, w} k H where
  carrier := M × N
  coaction := prodCoaction M N
  coassoc_coaction := by
    apply LinearMap.ext
    rintro ⟨m, n⟩
    have hL (X : Type w) [AddCommGroup X] [Module k X] (δX : X →ₗ[k] H ⊗[k] X)
        (i : X →ₗ[k] M × N) (hi : i.lTensor H ∘ₗ δX = prodCoaction M N ∘ₗ i)
        (hX : (TensorProduct.assoc k H H X).toLinearMap ∘ₗ
          (Coalgebra.comul (R := k)).rTensor X ∘ₗ δX = δX.lTensor H ∘ₗ δX) (x : X) :
        (TensorProduct.assoc k H H (M × N)).toLinearMap
            ((Coalgebra.comul (R := k)).rTensor (M × N) (prodCoaction M N (i x))) =
          (prodCoaction M N).lTensor H (prodCoaction M N (i x)) := by
      have hix := LinearMap.congr_fun hi x
      have hXx := LinearMap.congr_fun hX x
      simp only [LinearMap.comp_apply] at hix hXx
      calc (TensorProduct.assoc k H H (M × N)).toLinearMap
            ((Coalgebra.comul (R := k)).rTensor (M × N) (prodCoaction M N (i x)))
        _ = (TensorProduct.assoc k H H (M × N)).toLinearMap
              ((Coalgebra.comul (R := k)).rTensor (M × N) (i.lTensor H (δX x))) := by rw [← hix]
        _ = (TensorProduct.assoc k H H (M × N)).toLinearMap
              (LinearMap.lTensor (H ⊗[k] H) i ((Coalgebra.comul (R := k)).rTensor X (δX x))) := by
              rw [lTensor_rTensor_comul_apply]
        _ = (i.lTensor H).lTensor H ((TensorProduct.assoc k H H X).toLinearMap
              ((Coalgebra.comul (R := k)).rTensor X (δX x))) := by
              rw [lTensor_assoc_comm_apply]
        _ = (i.lTensor H).lTensor H (δX.lTensor H (δX x)) := by
              rw [hXx]
        _ = (prodCoaction M N).lTensor H (i.lTensor H (δX x)) := by
              rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hi, LinearMap.lTensor_comp]
              rfl
        _ = (prodCoaction M N).lTensor H (prodCoaction M N (i x)) := by rw [hix]
    have e1 := hL M M.coaction (LinearMap.inl k M N) (inl_comm_coaction M N) M.coassoc_coaction m
    have e2 := hL N N.coaction (LinearMap.inr k M N) (inr_comm_coaction M N) N.coassoc_coaction n
    have esum := congrArg₂ (· + ·) e1 e2
    simpa [LinearMap.inl_apply, LinearMap.inr_apply, ← map_add, Prod.mk_add_mk] using esum
  counit_coaction := by
    apply LinearMap.ext
    rintro ⟨m, n⟩
    have hm := LinearMap.congr_fun M.counit_coaction m
    have hn := LinearMap.congr_fun N.counit_coaction n
    have h1 := congrArg (LinearMap.lTensor k (LinearMap.inl k M N)) hm
    have h2 := congrArg (LinearMap.lTensor k (LinearMap.inr k M N)) hn
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    rw [← LinearMap.comp_apply, lTensor_rTensor_counit, LinearMap.comp_apply] at h1 h2
    have hsum := congrArg₂ (· + ·) h1 h2
    have hleft : (Coalgebra.counit (R := k)).rTensor (M × N) (prodCoaction M N (m, n)) =
        (Coalgebra.counit (R := k)).rTensor (M × N) ((LinearMap.inl k M N).lTensor H (M.coaction m)) +
          (Coalgebra.counit (R := k)).rTensor (M × N) ((LinearMap.inr k M N).lTensor H (N.coaction n)) := by
      rw [← map_add]; rfl
    have hright : (LinearMap.inl k M N).lTensor k (TensorProduct.mk k k M 1 m) +
        (LinearMap.inr k M N).lTensor k (TensorProduct.mk k k N 1 n) =
        TensorProduct.mk k k (M × N) 1 (m, n) := by
      change (1 ⊗ₜ[k] (m, (0 : N))) + (1 ⊗ₜ[k] ((0 : M), n)) = 1 ⊗ₜ[k] (m, n)
      rw [← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add]
    exact hleft.trans (hsum.trans hright)
  yd_compat := by
    apply TensorProduct.ext'
    rintro h ⟨m, n⟩
    have hL1 := LinearMap.congr_fun
      (ydLHS_natural M.coaction (prodCoaction M N) (LinearMap.inl H M N)
        (inl_comm_coaction M N)) (h ⊗ₜ m)
    have hR1 := LinearMap.congr_fun
      (ydRHS_natural M.coaction (prodCoaction M N) (LinearMap.inl H M N)
        (inl_comm_coaction M N)) (h ⊗ₜ m)
    have hL2 := LinearMap.congr_fun
      (ydLHS_natural N.coaction (prodCoaction M N) (LinearMap.inr H M N)
        (inr_comm_coaction M N)) (h ⊗ₜ n)
    have hR2 := LinearMap.congr_fun
      (ydRHS_natural N.coaction (prodCoaction M N) (LinearMap.inr H M N)
        (inr_comm_coaction M N)) (h ⊗ₜ n)
    have hm := congrArg (((LinearMap.inl H M N).restrictScalars k).lTensor H)
      (LinearMap.congr_fun M.yd_compat (h ⊗ₜ m))
    have hn := congrArg (((LinearMap.inr H M N).restrictScalars k).lTensor H)
      (LinearMap.congr_fun N.yd_compat (h ⊗ₜ n))
    have e1 : ydLHS k H (M × N) (prodCoaction M N) (h ⊗ₜ[k] (m, (0 : N))) =
        ydRHS k H (M × N) (prodCoaction M N) (h ⊗ₜ[k] (m, (0 : N))) :=
      hL1.symm.trans (hm.trans hR1)
    have e2 : ydLHS k H (M × N) (prodCoaction M N) (h ⊗ₜ[k] ((0 : M), n)) =
        ydRHS k H (M × N) (prodCoaction M N) (h ⊗ₜ[k] ((0 : M), n)) :=
      hL2.symm.trans (hn.trans hR2)
    have esum := congrArg₂ (· + ·) e1 e2
    rw [← map_add, ← map_add, ← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add] at esum
    exact esum

private def prodFst (M N : YetterDrinfeld.{u, v, w} k H) : prodObj M N ⟶ M where
  toLinearMap := LinearMap.fst H M N
  comm_coaction := by
    apply LinearMap.ext
    rintro ⟨m, n⟩
    change (LinearMap.lTensor H (LinearMap.fst k M N)) (prodCoaction M N (m, n)) = M.coaction m
    simp [prodCoaction, ← LinearMap.lTensor_comp_apply]

private def prodSnd (M N : YetterDrinfeld.{u, v, w} k H) : prodObj M N ⟶ N where
  toLinearMap := LinearMap.snd H M N
  comm_coaction := by
    apply LinearMap.ext
    rintro ⟨m, n⟩
    change (LinearMap.lTensor H (LinearMap.snd k M N)) (prodCoaction M N (m, n)) = N.coaction n
    simp [prodCoaction, ← LinearMap.lTensor_comp_apply]

private lemma hasBinaryProducts_yetterDrinfeld :
    HasBinaryProducts (YetterDrinfeld.{u, v, w} k H) :=
  ⟨fun F =>
    let M := F.obj ⟨WalkingPair.left⟩
    let N := F.obj ⟨WalkingPair.right⟩
    let c : Cone F :=
      { pt := prodObj M N
        π :=
          { app := fun ⟨p⟩ => match p with
              | WalkingPair.left => prodFst M N
              | WalkingPair.right => prodSnd M N
            naturality := fun p q f => by
              cases p with | mk p => cases q with | mk q =>
                have h : p = q := f.down.down
                cases h
                have hf : f = 𝟙 _ := Subsingleton.elim _ _
                rw [hf]
                cases p <;> simp } }
    HasLimit.mk
      ⟨c,
        { lift := fun s =>
            let fL : s.pt ⟶ M := s.π.app ⟨WalkingPair.left⟩
            let fR : s.pt ⟶ N := s.π.app ⟨WalkingPair.right⟩
            ⟨LinearMap.prod fL.toLinearMap fR.toLinearMap, by
              ext t
              have hf := LinearMap.congr_fun fL.comm_coaction t
              have hg := LinearMap.congr_fun fR.comm_coaction t
              have hf' := congrArg ((LinearMap.inl k M N).lTensor H) hf
              have hg' := congrArg ((LinearMap.inr k M N).lTensor H) hg
              have hsum := congrArg₂ (· + ·) hf' hg'
              have hprod : (fL.toLinearMap.prod fR.toLinearMap).restrictScalars k =
                  LinearMap.inl k M N ∘ₗ fL.toLinearMap.restrictScalars k +
                    LinearMap.inr k M N ∘ₗ fR.toLinearMap.restrictScalars k := by
                ext x <;> simp
              change (LinearMap.lTensor H ((fL.toLinearMap.prod fR.toLinearMap).restrictScalars k))
                  (s.pt.coaction t) =
                prodCoaction M N (fL.toLinearMap t, fR.toLinearMap t)
              rw [hprod, LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp,
                LinearMap.lTensor_comp]
              simpa [prodCoaction, LinearMap.comp_apply] using hsum⟩
          fac := fun s ⟨p⟩ => by cases p <;> exact hom_ext rfl
          uniq := fun s m hm => hom_ext (LinearMap.ext fun x => Prod.ext
            (LinearMap.congr_fun
              (congrArg YetterDrinfeld.Hom.toLinearMap (hm ⟨WalkingPair.left⟩)) x)
            (LinearMap.congr_fun
              (congrArg YetterDrinfeld.Hom.toLinearMap (hm ⟨WalkingPair.right⟩)) x)) }⟩⟩

instance : HasFiniteProducts (YetterDrinfeld.{u, v, w} k H) :=
  @hasFiniteProducts_of_has_binary_and_terminal _ _
    hasBinaryProducts_yetterDrinfeld hasTerminal_yetterDrinfeld

end FiniteProducts

section Kernels

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
variable {M N : YetterDrinfeld.{u, v, w} k H} (f : M ⟶ N)

private def kerSub : Submodule H M :=
  LinearMap.ker f.toLinearMap

private def kerSubK : Submodule k M :=
  LinearMap.ker (f.toLinearMap.restrictScalars k)

private def kerEquiv : kerSubK f ≃ₗ[k] kerSub f where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ker_coaction_mem (x : kerSub f) :
    M.coaction (x : M) ∈ LinearMap.range (((kerSub f).subtype.restrictScalars k).lTensor H) := by
  have hker : M.coaction (x : M) ∈
      LinearMap.ker ((f.toLinearMap.restrictScalars k).lTensor H) := by
    have hf := LinearMap.congr_fun f.comm_coaction (x : M)
    rw [LinearMap.mem_ker]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hf
    rw [hf, LinearMap.mem_ker.mp x.property, map_zero]
  have : Module.Flat k H := flat_field k H
  have hrange := Module.Flat.ker_lTensor_eq (R := k) (S := k) (M := H)
    (f.toLinearMap.restrictScalars k)
  change LinearMap.ker ((f.toLinearMap.restrictScalars k).lTensor H) =
    LinearMap.range ((kerSubK f).subtype.lTensor H) at hrange
  rw [hrange, LinearMap.mem_range] at hker
  obtain ⟨y, hy⟩ := hker
  refine ⟨(kerEquiv f).toLinearMap.lTensor H y, ?_⟩
  have hsub : ((kerSub f).subtype.restrictScalars k) ∘ₗ (kerEquiv f).toLinearMap =
      (kerSubK f).subtype := rfl
  rw [← LinearMap.lTensor_comp_apply, hsub, hy]

private noncomputable def kerCoaction : kerSub f →ₗ[k] H ⊗[k] kerSub f :=
  let ιK : kerSub f →ₗ[k] M := (kerSub f).subtype.restrictScalars k
  let e : H ⊗[k] kerSub f ≃ₗ[k] LinearMap.range (ιK.lTensor H) :=
    LinearEquiv.ofInjective (ιK.lTensor H)
      (lTensor_injective ιK (kerSub f).injective_subtype)
  e.symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range (ιK.lTensor H)) (M.coaction ∘ₗ ιK) (ker_coaction_mem f)

private lemma kerCoaction_comm :
    (((kerSub f).subtype.restrictScalars k).lTensor H) ∘ₗ kerCoaction f =
      M.coaction ∘ₗ ((kerSub f).subtype.restrictScalars k) := by
  ext x
  let ιK : kerSub f →ₗ[k] M := (kerSub f).subtype.restrictScalars k
  let e : H ⊗[k] kerSub f ≃ₗ[k] LinearMap.range (ιK.lTensor H) :=
    LinearEquiv.ofInjective (ιK.lTensor H)
      (lTensor_injective ιK (kerSub f).injective_subtype)
  exact congrArg Subtype.val (e.apply_symm_apply ⟨M.coaction (x : M), ker_coaction_mem f x⟩)

private noncomputable def kerObj : YetterDrinfeld.{u, v, w} k H where
  carrier := kerSub f
  coaction := kerCoaction f
  coassoc_coaction := by
    apply LinearMap.ext
    intro x
    apply lTensor_lTensor_injective ((kerSub f).subtype.restrictScalars k) (kerSub f).injective_subtype
    have h1 := LinearMap.congr_fun (kerCoaction_comm f) x
    have h2 := LinearMap.congr_fun M.coassoc_coaction (x : M)
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    have hL : ((((kerSub f).subtype.restrictScalars k).lTensor H).lTensor H)
        ((TensorProduct.assoc k H H (kerSub f)).toLinearMap
          ((Coalgebra.comul (R := k)).rTensor (kerSub f) (kerCoaction f x))) =
        (TensorProduct.assoc k H H M).toLinearMap
          ((Coalgebra.comul (R := k)).rTensor M (M.coaction (x : M))) := by
      calc ((((kerSub f).subtype.restrictScalars k).lTensor H).lTensor H)
            ((TensorProduct.assoc k H H (kerSub f)).toLinearMap
              ((Coalgebra.comul (R := k)).rTensor (kerSub f) (kerCoaction f x)))
        _ = (TensorProduct.assoc k H H M).toLinearMap
              (LinearMap.lTensor (H ⊗[k] H) ((kerSub f).subtype.restrictScalars k)
                ((Coalgebra.comul (R := k)).rTensor (kerSub f) (kerCoaction f x))) := by
              rw [lTensor_assoc_comm_apply]
        _ = (TensorProduct.assoc k H H M).toLinearMap
              ((Coalgebra.comul (R := k)).rTensor M
                (((kerSub f).subtype.restrictScalars k).lTensor H (kerCoaction f x))) := by
              rw [lTensor_rTensor_comul_apply]
        _ = (TensorProduct.assoc k H H M).toLinearMap
              ((Coalgebra.comul (R := k)).rTensor M (M.coaction (x : M))) := by
              rw [h1]; rfl
    have hR : ((((kerSub f).subtype.restrictScalars k).lTensor H).lTensor H)
        ((kerCoaction f).lTensor H (kerCoaction f x)) =
        M.coaction.lTensor H (M.coaction (x : M)) := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, kerCoaction_comm f,
        LinearMap.lTensor_comp, LinearMap.comp_apply, h1]
      rfl
    exact hL.trans (h2.trans hR.symm)
  counit_coaction := by
    apply LinearMap.ext
    intro x
    apply lTensor_k_injective ((kerSub f).subtype.restrictScalars k) (kerSub f).injective_subtype
    have h1 := LinearMap.congr_fun (kerCoaction_comm f) x
    have h2 := LinearMap.congr_fun M.counit_coaction (x : M)
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    change (LinearMap.lTensor k ((kerSub f).subtype.restrictScalars k))
        ((Coalgebra.counit (R := k)).rTensor (kerSub f) (kerCoaction f x)) =
      (LinearMap.lTensor k ((kerSub f).subtype.restrictScalars k))
        (TensorProduct.mk k k (kerSub f) 1 x)
    rw [← LinearMap.comp_apply, lTensor_rTensor_counit, LinearMap.comp_apply, h1]
    have h3 : (Coalgebra.counit (R := k)).rTensor M
        (M.coaction ((kerSub f).subtype.restrictScalars k x)) =
        TensorProduct.mk k k M 1 ((kerSub f).subtype.restrictScalars k x) := h2
    rw [h3]
    exact (LinearMap.congr_fun (lTensor_mk_one ((kerSub f).subtype.restrictScalars k)) x).symm
  yd_compat := by
    apply LinearMap.ext
    intro t
    apply lTensor_injective ((kerSub f).subtype.restrictScalars k) (kerSub f).injective_subtype
    have hL := LinearMap.congr_fun
      (ydLHS_natural (kerCoaction f) M.coaction (kerSub f).subtype (kerCoaction_comm f)) t
    have hR := LinearMap.congr_fun
      (ydRHS_natural (kerCoaction f) M.coaction (kerSub f).subtype (kerCoaction_comm f)) t
    have hM := LinearMap.congr_fun M.yd_compat
      ((((kerSub f).subtype.restrictScalars k).lTensor H) t)
    exact hL.trans (hM.trans hR.symm)

private noncomputable def kerInclusion : kerObj f ⟶ M where
  toLinearMap := (kerSub f).subtype
  comm_coaction := kerCoaction_comm f

private lemma ker_condition : kerInclusion f ≫ f = 0 :=
  hom_ext (by ext x; exact x.property)

private noncomputable def kernelIsLimit :
    IsLimit (KernelFork.ofι (kerInclusion f) (ker_condition f)) :=
  Fork.IsLimit.mk _
    (fun s =>
      let hmem : ∀ c : s.pt, (Fork.ι s).toLinearMap c ∈ kerSub f := fun c =>
        LinearMap.mem_ker.mpr (LinearMap.congr_fun
          (congrArg YetterDrinfeld.Hom.toLinearMap (KernelFork.condition s)) c)
      ⟨LinearMap.codRestrict (kerSub f) (Fork.ι s).toLinearMap hmem, by
        ext c
        apply lTensor_injective ((kerSub f).subtype.restrictScalars k) (kerSub f).injective_subtype
        have h1 := LinearMap.congr_fun (Fork.ι s).comm_coaction c
        have h2 := LinearMap.congr_fun (kerCoaction_comm f)
          (LinearMap.codRestrict (kerSub f) (Fork.ι s).toLinearMap hmem c)
        simp only [LinearMap.comp_apply] at h1 h2 ⊢
        change (LinearMap.lTensor H ((kerSub f).subtype.restrictScalars k))
            ((LinearMap.lTensor H ((LinearMap.codRestrict (kerSub f) (Fork.ι s).toLinearMap hmem).restrictScalars k))
              (s.pt.coaction c)) =
          (LinearMap.lTensor H ((kerSub f).subtype.restrictScalars k))
            (kerCoaction f (LinearMap.codRestrict (kerSub f) (Fork.ι s).toLinearMap hmem c))
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        have hsub : ((kerSub f).subtype.restrictScalars k) ∘ₗ
            ((LinearMap.codRestrict (kerSub f) (Fork.ι s).toLinearMap hmem).restrictScalars k) =
            (Fork.ι s).toLinearMap.restrictScalars k := rfl
        rw [hsub, h1, h2]
        rfl⟩)
    (fun _ => hom_ext (LinearMap.subtype_comp_codRestrict _ _ _))
    (fun s m hm => hom_ext (by
      ext x
      apply Subtype.ext_iff.mpr
      exact LinearMap.congr_fun (congrArg YetterDrinfeld.Hom.toLinearMap hm) x))

instance : HasKernels (YetterDrinfeld.{u, v, w} k H) :=
  ⟨fun f => HasLimit.mk ⟨_, kernelIsLimit f⟩⟩

end Kernels

section Cokernels

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
variable {M N : YetterDrinfeld.{u, v, w} k H} (f : M ⟶ N)

private abbrev cokerQuo := N ⧸ LinearMap.range f.toLinearMap

private noncomputable def liftQuoK {P : Type*} [AddCommGroup P] [Module k P]
    (g : N →ₗ[k] P) (hg : ∀ x ∈ LinearMap.range f.toLinearMap, g x = 0) :
    cokerQuo f →ₗ[k] P where
  toFun q := Quotient.liftOn' q g (fun a b hab => by
    rw [Submodule.quotientRel_def] at hab
    have := hg (a - b) hab
    rw [map_sub, sub_eq_zero] at this
    exact this)
  map_add' x y := Quotient.inductionOn₂' x y (fun a b => map_add g a b)
  map_smul' r x := Quotient.inductionOn' x (fun a => by
    change g (r • a) = r • g a
    exact map_smul g r a)

private lemma liftQuoK_mk {P : Type*} [AddCommGroup P] [Module k P]
    (g : N →ₗ[k] P) (hg : ∀ x ∈ LinearMap.range f.toLinearMap, g x = 0) (n : N) :
    liftQuoK f g hg ((LinearMap.range f.toLinearMap).mkQ n) = g n :=
  rfl

private lemma coker_lift_cond (x : N) (hx : x ∈ LinearMap.range f.toLinearMap) :
    ((((LinearMap.range f.toLinearMap).mkQ.restrictScalars k).lTensor H) ∘ₗ N.coaction) x = 0 := by
  obtain ⟨m, rfl⟩ := hx
  have hf := LinearMap.congr_fun f.comm_coaction m
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hf ⊢
  rw [← hf, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have h0 : ((LinearMap.range f.toLinearMap).mkQ.restrictScalars k) ∘ₗ
      (f.toLinearMap.restrictScalars k) = 0 := by
    ext y; simp [Submodule.Quotient.mk_eq_zero]
  rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]

private noncomputable def cokerCoaction : cokerQuo f →ₗ[k] H ⊗[k] cokerQuo f :=
  liftQuoK f
    ((((LinearMap.range f.toLinearMap).mkQ.restrictScalars k).lTensor H) ∘ₗ N.coaction)
    (coker_lift_cond f)

private lemma cokerCoaction_comm :
    (((LinearMap.range f.toLinearMap).mkQ.restrictScalars k).lTensor H) ∘ₗ N.coaction =
      cokerCoaction f ∘ₗ ((LinearMap.range f.toLinearMap).mkQ.restrictScalars k) := by
  ext n
  exact (liftQuoK_mk f _ (coker_lift_cond f) n).symm

private noncomputable def cokerObj : YetterDrinfeld.{u, v, w} k H where
  carrier := cokerQuo f
  coaction := cokerCoaction f
  coassoc_coaction := by
    apply LinearMap.ext
    intro q
    obtain ⟨n, rfl⟩ := (LinearMap.range f.toLinearMap).mkQ_surjective q
    have h1 := LinearMap.congr_fun (cokerCoaction_comm f) n
    have h2 := LinearMap.congr_fun N.coassoc_coaction n
    have hq : ((LinearMap.range f.toLinearMap).mkQ.restrictScalars k) n =
        (LinearMap.range f.toLinearMap).mkQ n := rfl
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    rw [← hq, ← h1]
    have hL : (TensorProduct.assoc k H H (cokerQuo f)).toLinearMap
        ((Coalgebra.comul (R := k)).rTensor (cokerQuo f)
          ((((LinearMap.range f.toLinearMap).mkQ.restrictScalars k).lTensor H) (N.coaction n))) =
        ((((LinearMap.range f.toLinearMap).mkQ.restrictScalars k).lTensor H).lTensor H)
          ((TensorProduct.assoc k H H N).toLinearMap
            ((Coalgebra.comul (R := k)).rTensor N (N.coaction n))) := by
      change (TensorProduct.assoc k H H (cokerQuo f)).toLinearMap
          (((Coalgebra.comul (R := k)).rTensor (cokerQuo f) ∘ₗ
            (((LinearMap.range f.toLinearMap).mkQ.restrictScalars k).lTensor H)) (N.coaction n)) = _
      rw [← lTensor_rTensor_comul]
      change ((TensorProduct.assoc k H H (cokerQuo f)).toLinearMap ∘ₗ
          LinearMap.lTensor (H ⊗[k] H) ((LinearMap.range f.toLinearMap).mkQ.restrictScalars k))
          ((Coalgebra.comul (R := k)).rTensor N (N.coaction n)) = _
      rw [← lTensor_assoc_comm]
      rfl
    have hR : (cokerCoaction f).lTensor H
        ((((LinearMap.range f.toLinearMap).mkQ.restrictScalars k).lTensor H) (N.coaction n)) =
        ((((LinearMap.range f.toLinearMap).mkQ.restrictScalars k).lTensor H).lTensor H)
          (N.coaction.lTensor H (N.coaction n)) := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← cokerCoaction_comm f,
        LinearMap.lTensor_comp, LinearMap.comp_apply]
    rw [hL, h2, hR]
  counit_coaction := by
    apply LinearMap.ext
    intro q
    obtain ⟨n, rfl⟩ := (LinearMap.range f.toLinearMap).mkQ_surjective q
    have h1 := LinearMap.congr_fun (cokerCoaction_comm f) n
    have h2 := LinearMap.congr_fun N.counit_coaction n
    have hq : ((LinearMap.range f.toLinearMap).mkQ.restrictScalars k) n =
        (LinearMap.range f.toLinearMap).mkQ n := rfl
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    rw [← hq, ← h1, ← LinearMap.comp_apply, ← lTensor_rTensor_counit,
      LinearMap.comp_apply, h2, ← LinearMap.comp_apply, lTensor_mk_one, LinearMap.comp_apply]
  yd_compat := by
    apply LinearMap.ext
    intro t
    obtain ⟨t', rfl⟩ := LinearMap.lTensor_surjective H
      (g := (LinearMap.range f.toLinearMap).mkQ.restrictScalars k)
      (LinearMap.range f.toLinearMap).mkQ_surjective t
    have hL := LinearMap.congr_fun
      (ydLHS_natural N.coaction (cokerCoaction f) (LinearMap.range f.toLinearMap).mkQ
        (cokerCoaction_comm f)) t'
    have hR := LinearMap.congr_fun
      (ydRHS_natural N.coaction (cokerCoaction f) (LinearMap.range f.toLinearMap).mkQ
        (cokerCoaction_comm f)) t'
    have hN := congrArg
      (((LinearMap.range f.toLinearMap).mkQ.restrictScalars k).lTensor H)
      (LinearMap.congr_fun N.yd_compat t')
    exact hL.symm.trans (hN.trans hR)

private noncomputable def cokerProj : N ⟶ cokerObj f where
  toLinearMap := (LinearMap.range f.toLinearMap).mkQ
  comm_coaction := cokerCoaction_comm f

private lemma coker_condition : f ≫ cokerProj f = 0 :=
  hom_ext (LinearMap.range_mkQ_comp _)

private noncomputable def cokernelIsColimit :
    IsColimit (CokernelCofork.ofπ (cokerProj f) (coker_condition f)) :=
  Cofork.IsColimit.mk _
    (fun s =>
      let hrange : LinearMap.range f.toLinearMap ≤ LinearMap.ker (Cofork.π s).toLinearMap :=
        LinearMap.range_le_ker_iff.mpr
          (congrArg YetterDrinfeld.Hom.toLinearMap (CokernelCofork.condition s))
      ⟨(LinearMap.range f.toLinearMap).liftQ (Cofork.π s).toLinearMap hrange, by
        ext q
        obtain ⟨n, rfl⟩ := (LinearMap.range f.toLinearMap).mkQ_surjective q
        have hs := LinearMap.congr_fun (Cofork.π s).comm_coaction n
        have hc := LinearMap.congr_fun (cokerCoaction_comm f) n
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hs hc ⊢
        change (LinearMap.lTensor H
            (((LinearMap.range f.toLinearMap).liftQ (Cofork.π s).toLinearMap hrange).restrictScalars k))
            (cokerCoaction f ((LinearMap.range f.toLinearMap).mkQ n)) =
          s.pt.coaction ((LinearMap.range f.toLinearMap).liftQ (Cofork.π s).toLinearMap hrange
            ((LinearMap.range f.toLinearMap).mkQ n))
        rw [← hc, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        have hl : (((LinearMap.range f.toLinearMap).liftQ
              (Cofork.π s).toLinearMap hrange).restrictScalars k) ∘ₗ
            ((LinearMap.range f.toLinearMap).mkQ.restrictScalars k) =
            (Cofork.π s).toLinearMap.restrictScalars k := by
          ext x; simp
        rw [hl]
        simpa [LinearMap.comp_apply] using hs⟩)
    (fun s => hom_ext (Submodule.liftQ_mkQ _ _ _))
    (fun s m hm => hom_ext (by
      ext q
      obtain ⟨n, rfl⟩ := (LinearMap.range f.toLinearMap).mkQ_surjective q
      exact LinearMap.congr_fun (congrArg YetterDrinfeld.Hom.toLinearMap hm) n))

instance : HasCokernels (YetterDrinfeld.{u, v, w} k H) :=
  ⟨fun f => HasColimit.mk ⟨_, cokernelIsColimit f⟩⟩

end Cokernels

section Normal

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

private lemma injective_of_mono {M N : YetterDrinfeld.{u, v, w} k H} (f : M ⟶ N) [Mono f] :
    Function.Injective f.toLinearMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro m hm
  have h0 : kerInclusion f ≫ f = 0 ≫ f := by rw [ker_condition, zero_comp]
  have hk := (cancel_mono f).mp h0
  exact LinearMap.congr_fun (congrArg YetterDrinfeld.Hom.toLinearMap hk) ⟨m, hm⟩

private lemma surjective_of_epi {M N : YetterDrinfeld.{u, v, w} k H} (f : M ⟶ N) [Epi f] :
    Function.Surjective f.toLinearMap := by
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
  intro n
  have h0 : f ≫ cokerProj f = f ≫ 0 := by rw [coker_condition, comp_zero]
  have hc := (cancel_epi f).mp h0
  have hn := LinearMap.congr_fun (congrArg YetterDrinfeld.Hom.toLinearMap hc) n
  exact (Submodule.Quotient.mk_eq_zero _).mp hn

instance : IsNormalMonoCategory (YetterDrinfeld.{u, v, w} k H) where
  normalMonoOfMono {M N} f hf :=
    ⟨{ Z := cokerObj f
       g := cokerProj f
       w := coker_condition f
       isLimit :=
         Fork.IsLimit.mk _
           (fun s =>
             let e : M ≃ₗ[H] LinearMap.range f.toLinearMap :=
               LinearEquiv.ofInjective f.toLinearMap (injective_of_mono f)
             let hmem : ∀ t : s.pt, (Fork.ι s).toLinearMap t ∈ LinearMap.range f.toLinearMap :=
               fun t => (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun
                 (congrArg YetterDrinfeld.Hom.toLinearMap (KernelFork.condition s)) t)
             let l : s.pt →ₗ[H] M :=
               e.symm.toLinearMap ∘ₗ
                 LinearMap.codRestrict (LinearMap.range f.toLinearMap) (Fork.ι s).toLinearMap hmem
             have hl : f.toLinearMap ∘ₗ l = (Fork.ι s).toLinearMap := by
               ext t
               exact congrArg Subtype.val
                 (e.apply_symm_apply ⟨(Fork.ι s).toLinearMap t, hmem t⟩)
             ⟨l, by
               ext t
               apply lTensor_injective (f.toLinearMap.restrictScalars k) (injective_of_mono f)
               have hs := LinearMap.congr_fun (Fork.ι s).comm_coaction t
               have hfco := LinearMap.congr_fun f.comm_coaction (l t)
               have hlt : f.toLinearMap (l t) = (Fork.ι s).toLinearMap t :=
                 LinearMap.congr_fun hl t
               simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hs hfco ⊢
               change (LinearMap.lTensor H (f.toLinearMap.restrictScalars k))
                   ((LinearMap.lTensor H (l.restrictScalars k)) (s.pt.coaction t)) =
                 (LinearMap.lTensor H (f.toLinearMap.restrictScalars k)) (M.coaction (l t))
               rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
               have hfl : (f.toLinearMap.restrictScalars k) ∘ₗ (l.restrictScalars k) =
                   (Fork.ι s).toLinearMap.restrictScalars k := by
                 ext x; exact LinearMap.congr_fun hl x
               rw [hfl, hs, ← hlt, ← hfco]⟩)
           (fun s => hom_ext (by
             ext t
             have hmem : (Fork.ι s).toLinearMap t ∈ LinearMap.range f.toLinearMap :=
               (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun
                 (congrArg YetterDrinfeld.Hom.toLinearMap (KernelFork.condition s)) t)
             exact congrArg Subtype.val
               ((LinearEquiv.ofInjective f.toLinearMap (injective_of_mono f)).apply_symm_apply
                 ⟨(Fork.ι s).toLinearMap t, hmem⟩)))
           (fun s m hm => (cancel_mono f).mp (hm.trans (hom_ext (by
             ext t
             have hmem : (Fork.ι s).toLinearMap t ∈ LinearMap.range f.toLinearMap :=
               (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun
                 (congrArg YetterDrinfeld.Hom.toLinearMap (KernelFork.condition s)) t)
             exact (congrArg Subtype.val
               ((LinearEquiv.ofInjective f.toLinearMap (injective_of_mono f)).apply_symm_apply
                 ⟨(Fork.ι s).toLinearMap t, hmem⟩)).symm)))) }⟩

instance : IsNormalEpiCategory (YetterDrinfeld.{u, v, w} k H) where
  normalEpiOfEpi {M N} f hf :=
    ⟨{ W := kerObj f
       g := kerInclusion f
       w := ker_condition f
       isColimit :=
         Cofork.IsColimit.mk _
           (fun s =>
             let e : N ≃ₗ[H] (M ⧸ LinearMap.ker f.toLinearMap) :=
               (LinearMap.quotKerEquivOfSurjective f.toLinearMap (surjective_of_epi f)).symm
             let hker : LinearMap.ker f.toLinearMap ≤ LinearMap.ker (Cofork.π s).toLinearMap :=
               fun m hm => LinearMap.mem_ker.mpr (LinearMap.congr_fun
                 (congrArg YetterDrinfeld.Hom.toLinearMap (CokernelCofork.condition s)) ⟨m, hm⟩)
             let l : N →ₗ[H] s.pt :=
               (LinearMap.ker f.toLinearMap).liftQ (Cofork.π s).toLinearMap hker ∘ₗ e.toLinearMap
             have hl : l ∘ₗ f.toLinearMap = (Cofork.π s).toLinearMap := by
               ext m
               change ((LinearMap.ker f.toLinearMap).liftQ (Cofork.π s).toLinearMap hker)
                 (e (f.toLinearMap m)) = (Cofork.π s).toLinearMap m
               have he : e (f.toLinearMap m) = (LinearMap.ker f.toLinearMap).mkQ m := by
                 apply (LinearMap.quotKerEquivOfSurjective f.toLinearMap
                   (surjective_of_epi f)).injective
                 simp [e]
               rw [he]
               exact Submodule.liftQ_apply _ _ _
             ⟨l, by
               ext n
               obtain ⟨m, rfl⟩ := surjective_of_epi f n
               have hfco := LinearMap.congr_fun f.comm_coaction m
               have hsco := LinearMap.congr_fun (Cofork.π s).comm_coaction m
               have hlm : l (f.toLinearMap m) = (Cofork.π s).toLinearMap m :=
                 LinearMap.congr_fun hl m
               simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hfco hsco ⊢
               change (LinearMap.lTensor H (l.restrictScalars k)) (N.coaction (f.toLinearMap m)) =
                 s.pt.coaction (l (f.toLinearMap m))
               rw [← hfco, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
               have hlf : (l.restrictScalars k) ∘ₗ (f.toLinearMap.restrictScalars k) =
                   (Cofork.π s).toLinearMap.restrictScalars k := by
                 ext x; exact LinearMap.congr_fun hl x
               rw [hlf, hsco, hlm]⟩)
           (fun s => hom_ext (by
             ext m
             let hker : LinearMap.ker f.toLinearMap ≤ LinearMap.ker (Cofork.π s).toLinearMap :=
               fun a ha => LinearMap.mem_ker.mpr (LinearMap.congr_fun
                 (congrArg YetterDrinfeld.Hom.toLinearMap (CokernelCofork.condition s)) ⟨a, ha⟩)
             have he : (LinearMap.quotKerEquivOfSurjective f.toLinearMap
                 (surjective_of_epi f)).symm (f.toLinearMap m) =
                 (LinearMap.ker f.toLinearMap).mkQ m := by
               apply (LinearMap.quotKerEquivOfSurjective f.toLinearMap
                 (surjective_of_epi f)).injective
               simp
             change ((LinearMap.ker f.toLinearMap).liftQ (Cofork.π s).toLinearMap hker)
               ((LinearMap.quotKerEquivOfSurjective f.toLinearMap
                 (surjective_of_epi f)).symm (f.toLinearMap m)) = (Cofork.π s).toLinearMap m
             rw [he]
             exact Submodule.liftQ_apply _ _ _))
           (fun s m hm => (cancel_epi f).mp (hm.trans (hom_ext (by
             ext x
             let hker : LinearMap.ker f.toLinearMap ≤ LinearMap.ker (Cofork.π s).toLinearMap :=
               fun a ha => LinearMap.mem_ker.mpr (LinearMap.congr_fun
                 (congrArg YetterDrinfeld.Hom.toLinearMap (CokernelCofork.condition s)) ⟨a, ha⟩)
             have he : (LinearMap.quotKerEquivOfSurjective f.toLinearMap
                 (surjective_of_epi f)).symm (f.toLinearMap x) =
                 (LinearMap.ker f.toLinearMap).mkQ x := by
               apply (LinearMap.quotKerEquivOfSurjective f.toLinearMap
                 (surjective_of_epi f)).injective
               simp
             change (Cofork.π s).toLinearMap x =
               ((LinearMap.ker f.toLinearMap).liftQ (Cofork.π s).toLinearMap hker)
                 ((LinearMap.quotKerEquivOfSurjective f.toLinearMap
                   (surjective_of_epi f)).symm (f.toLinearMap x))
             rw [he]
             exact (Submodule.liftQ_apply _ _ _).symm)))) }⟩

noncomputable instance instAbelian : Abelian (YetterDrinfeld.{u, v, w} k H) where

end Normal

end OMA.P_mo_380306

theorem OMA.solution : type_of% @OMA.S_mo_380306.main := by
  intro k _ H _ _
  exact ⟨OMA.P_mo_380306.instAbelian⟩
