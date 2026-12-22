import OMAStatements.S_mo_147302

open OMA.S_mo_147302
open Coalgebra HopfAlgebra Bialgebra WithConv
open scoped RingTheory.LinearMap TensorProduct

namespace OMA.P_mo_147302
variable {k H B : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable [Ring B] [Algebra k B]

lemma conv_inv (f : H →ₐ[k] B) :
    toConv (f.toLinearMap.comp (antipode k)) * toConv f.toLinearMap = 1 := by
  ext a
  rw [(ℛ k a).convMul_apply, LinearMap.convOne_apply]
  change (∑ i ∈ (ℛ k a).index, f (antipode k ((ℛ k a).left i)) * f ((ℛ k a).right i)) = _
  simp_rw [← map_mul, ← map_sum, sum_antipode_mul_eq_algebraMap_counit, AlgHom.commutes]

noncomputable def wind (g : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map g (AlgHom.id k H)).comp (comulAlgHom k H))

lemma wind_eq (g : H →ₐ[k] k) (a : H) :
    wind g a = (toConv ((Algebra.ofId k H).comp g).toLinearMap *
      toConv (LinearMap.id : H →ₗ[k] H)) a := by
  rw [(ℛ k a).convMul_apply]
  simp only [wind, AlgHom.comp_apply, AlgEquiv.coe_algHom, ← (ℛ k a).eq,
    show comulAlgHom k H a = comul a from rfl, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul]
  simp [Algebra.ofId_apply, Algebra.smul_def]

lemma wind_surj (g : H →ₐ[k] k) : Function.Surjective (wind g) := by
  let f : H →ₐ[k] H := (Algebra.ofId k H).comp g
  let u := toConv (f.toLinearMap.comp (antipode k))
  let v := toConv f.toLinearMap
  let w := toConv (LinearMap.id : H →ₗ[k] H)
  intro a
  refine ⟨(u * w) a, ?_⟩
  calc
    wind g ((u * w) a) = (u * (v * w)) a := by
      rw [(ℛ k a).convMul_apply u w, (ℛ k a).convMul_apply u (v * w), map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change wind g (algebraMap k H (g (antipode k ((ℛ k a).left i))) * (ℛ k a).right i) =
        algebraMap k H (g (antipode k ((ℛ k a).left i))) * (v * w) ((ℛ k a).right i)
      rw [map_mul, AlgHom.commutes, wind_eq]
    _ = a := by rw [← mul_assoc, show u * v = 1 from conv_inv f, one_mul]; rfl

lemma counit_wind (g : H →ₐ[k] k) (a : H) :
    counit (R := k) (wind g a) = g a := by
  rw [wind_eq, (ℛ k a).convMul_apply]
  simp only [map_sum, Bialgebra.counit_mul]
  change (∑ i ∈ (ℛ k a).index,
    counit (R := k) (algebraMap k H (g ((ℛ k a).left i))) *
      counit (R := k) ((ℛ k a).right i)) = g a
  simp only [Bialgebra.counit_algebraMap]
  have he := congrArg (TensorProduct.lid k k)
    (sum_map_tmul_counit_eq g a (repr := ℛ k a))
  simpa only [map_sum, TensorProduct.lid_tmul, smul_eq_mul, mul_one] using he

noncomputable def avg (f : H →ₐ[k] B) (p : B) : H →ₗ[k] B :=
  (toConv ((LinearMap.mulRight k p).comp f.toLinearMap) *
    toConv (f.toLinearMap.comp (antipode k))).ofConv

lemma avg_eq (f : H →ₐ[k] B) (p : B) {a : H} {ι : Type*} (r : Repr k a ι) :
    avg f p a = ∑ i ∈ r.index, f (r.left i) * p * f (antipode k (r.right i)) := by
  exact r.convMul_apply _ _

lemma avg_mul (f : H →ₐ[k] B) (p : B) (a t : H) :
    avg f p (a * t) = ∑ i ∈ (ℛ k a).index,
      f ((ℛ k a).left i) * avg f p t * f (antipode k ((ℛ k a).right i)) := by
  rw [avg_eq f p ((ℛ k a).mul (ℛ k t))]
  simp only [Repr.mul_index, Repr.mul_left, Repr.mul_right, Finset.sum_product,
    map_mul, antipode_mul_antidistrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [avg_eq f p (ℛ k t), Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mul_assoc]

lemma avg_comm (f : H →ₐ[k] B) (p : B) (t : H)
    (ht : ∀ h : H, h * t = counit (R := k) h • t) (a : H) :
    f a * avg f p t = avg f p t * f a := by
  let q := avg f p t
  let u := toConv ((LinearMap.mulRight k q).comp f.toLinearMap)
  let v := toConv (f.toLinearMap.comp (antipode k))
  let w := toConv f.toLinearMap
  let c : WithConv (H →ₗ[k] B) := toConv ((LinearMap.mulLeft k q).comp (Algebra.linearMap k B ∘ₗ counit))
  have huv : u * v = c := by
    ext h
    rw [(ℛ k h).convMul_apply]
    change (∑ i ∈ (ℛ k h).index, f ((ℛ k h).left i) * q *
      f (antipode k ((ℛ k h).right i))) = q * algebraMap k B (counit h)
    rw [← avg_mul, ht, map_smul, Algebra.smul_def, Algebra.commutes]
  have hu : u = c * w := by rw [← huv, mul_assoc, show v * w = 1 from conv_inv f, mul_one]
  have he := congrArg (fun m : WithConv (H →ₗ[k] B) => m a) hu
  rw [(ℛ k a).convMul_apply] at he
  change f a * q = ∑ i ∈ (ℛ k a).index,
    (q * algebraMap k B (counit ((ℛ k a).left i))) * f ((ℛ k a).right i) at he
  simp_rw [mul_assoc, ← Algebra.smul_def, ← map_smul, ← Finset.mul_sum, ← map_sum,
    sum_counit_smul] at he
  exact he

lemma semisimple (t : H) (ht : ∀ h : H, h * t = counit (R := k) h • t)
    (ht1 : counit (R := k) t = 1) : IsSemisimpleRing H := by
  classical
  apply (isSemisimpleModule_iff H H).mpr
  constructor
  intro I
  let J := I.restrictScalars k
  obtain ⟨p, hp⟩ := J.subtype.exists_leftInverse_of_injective J.ker_subtype
  let f : H →ₐ[k] Module.End k H := Algebra.lmul k H
  let q := avg f (J.subtype.comp p) t
  have hq (a : H) : q a ∈ I := by
    change avg f (J.subtype.comp p) t a ∈ I
    rw [avg_eq f _ (ℛ k t)]
    simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.comp_apply]
    exact I.sum_mem fun i hi => I.smul_mem _ (p _).property
  let r : H →ₗ[H] I :=
    { toFun := fun a => ⟨q a, hq a⟩
      map_add' := fun a b => Subtype.ext (map_add q a b)
      map_smul' := fun a b => Subtype.ext (congrArg (fun m : Module.End k H => m b)
        (avg_comm f (J.subtype.comp p) t ht a).symm) }
  refine ⟨LinearMap.ker r, LinearMap.isCompl_of_proj ?_⟩
  intro a
  apply Subtype.ext
  change q (a : H) = a
  dsimp only [q]
  rw [avg_eq f _ (ℛ k t)]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.comp_apply]
  have hp' (b : H) (hb : b ∈ I) : (p b : H) = b := by
    exact congrArg Subtype.val (LinearMap.congr_fun hp (⟨b,hb⟩ : J))
  change (∑ i ∈ (ℛ k t).index, (ℛ k t).left i *
    (p (antipode k ((ℛ k t).right i) * (a : H)) : H)) = a
  calc
    _ = ∑ i ∈ (ℛ k t).index, ((ℛ k t).left i * antipode k ((ℛ k t).right i)) * (a : H) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hm : antipode k ((ℛ k t).right i) * (a : H) ∈ I :=
        I.smul_mem (antipode k ((ℛ k t).right i)) a.property
      rw [hp' _ hm, mul_assoc]
    _ = a := by
      rw [← Finset.sum_mul, sum_mul_antipode_eq_algebraMap_counit, ht1, map_one, one_mul]

end OMA.P_mo_147302

open OMA.P_mo_147302

theorem OMA.solution : type_of% @OMA.S_mo_147302.main := by
  intro k _ H _ _ hn ⟨g,x,hx,hg⟩
  let y := wind g x
  have hy : counit (R := k) y = g x := counit_wind g x
  have hy' (h : H) : h * y = counit (R := k) h • y := by
    obtain ⟨a,rfl⟩ := wind_surj g h
    change wind g a * wind g x = counit (R := k) (wind g a) • wind g x
    rw [← map_mul, hx, map_smul, counit_wind]
  apply hn
  apply semisimple (k := k) ((g x)⁻¹ • y)
  · intro h
    rw [mul_smul_comm, hy', smul_comm]
  · rw [map_smul, hy, smul_eq_mul, inv_mul_cancel₀ hg]
