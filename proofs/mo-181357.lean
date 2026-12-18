import OMAStatements.S_mo_181357
import Mathlib
open OMA.S_mo_181357
open scoped TensorProduct
variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
private noncomputable def row {I : Type} [Fintype I] (a : I → I → H) (i : I) : (I → K) →ₗ[K] H where
  toFun x := ∑ j, x j • a i j
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]
private noncomputable def shift (f : H →ₗ[K] K) : H →ₗ[K] H :=
  (TensorProduct.rid K H).toLinearMap.comp ((f.lTensor H).comp Coalgebra.comul)
private theorem move {I : Type} [Fintype I] [DecidableEq I] {a : I → I → H} (ha : Corep (K := K) a) (i : I) (f : H →ₗ[K] K) (x : I → K) :
    shift f (row a i x) = row a i (act a f x) := by
  classical
  change shift f (∑ j, x j • a i j) = ∑ t, (∑ j, f (a t j) * x j) • a i t
  simp only [map_sum, map_smul, shift, LinearMap.comp_apply, ha.2, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_181357.main := by
  intro K H _ _ _ d a ha hc gen n w hw
  classical
  choose m l i j c eq using fun r s => gen (w r s)
  let T := (r : Fin n) × (s : Fin n) × Fin (m r s)
  let L : T → List Bool := fun ⟨r,s,t⟩ => l r s t
  let X := (u : T) → WordIx d (L u) → K
  let P : X →ₗ[K] (Fin n → H) := LinearMap.pi fun r => ∑ s, ∑ t : Fin (m r s),
    (row (coeff (K := K) a (l r s t)) (i r s t)).comp (LinearMap.proj (R := K) (φ := fun u : T => WordIx d (L u) → K) ⟨r,s,t⟩)
  let E : (Fin n → K) →ₗ[K] (Fin n → H) := LinearMap.pi (row w)
  let D : (Fin n → H) →ₗ[K] (Fin n → K) := LinearMap.pi fun r => Coalgebra.counit.comp (LinearMap.proj r)
  have de (v : Fin n → K) : D (E v) = v := by
    ext r
    change Coalgebra.counit (R := K) (∑ s, v s • w r s) = v r
    simp [hw.1, smul_eq_mul, mul_ite]
  let S := E.range.comap P
  refine ⟨T, inferInstance, L, S, (D.comp P).comp S.subtype, ?_, ?_⟩
  · intro v
    let x : X := fun ⟨r,s,t⟩ b => if j r s t = b then v s * c r s t else 0
    have px : P x = E v := by
      funext r
      simp only [P, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, E]
      change (∑ s, ∑ t : Fin (m r s), row (coeff (K := K) a (l r s t)) (i r s t) (x ⟨r,s,t⟩)) = ∑ s, v s • w r s
      simp [x, row, ite_smul, eq, Finset.smul_sum, smul_smul]
    exact ⟨⟨x, ⟨v, px.symm⟩⟩, (congrArg D px).trans (de v)⟩
  · intro f x
    obtain ⟨v,hv⟩ := x.property
    change E v = P x.val at hv
    let y : X := fun u => act (coeff (K := K) a (L u)) f (x.val u)
    have hy : E (act w f v) = P y := by
      funext r
      have h := congrArg (fun z : Fin n → H => shift f (z r)) hv
      simp only [E,P,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sum,move hw,move (hc _)] at h ⊢
      exact h
    refine ⟨⟨y, ⟨_,hy⟩⟩, rfl, ?_⟩
    change D (P y) = act w f (D (P x.val))
    rw [← hy, ← hv, de, de]
