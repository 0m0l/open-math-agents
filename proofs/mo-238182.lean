import OMAStatements.S_mo_238182
import Mathlib
open OMA.S_mo_238182
open PiTensorProduct
variable {k A : Type} [Field k] [CharZero k] [Ring A] [Algebra k A] {n : ℕ}
private lemma compP (p q : Equiv.Perm (Fin n)) (x : T k A n) : perm p (perm q x) = perm (p*q) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f => simp [perm, reindex_tprod, Function.comp_def]; rfl
  | add x y hx hy => simp [hx, hy]
private lemma mulP (p : Equiv.Perm (Fin n)) (x y : T k A n) : perm p (x*y) = perm p x * perm p y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g => simp [smul_mul_assoc, mul_smul_comm, perm, reindex_tprod, tprod_mul_tprod]; rfl
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]
  | add x z hx hz => simp [add_mul, hx, hz]
theorem OMA.solution : type_of% @OMA.S_mo_238182.main := by
  intro k A _ _ _ _ n
  classical
  let S : Subalgebra k (T k A n) := { carrier := {x | ∀ p : Equiv.Perm (Fin n), perm p x = x}, mul_mem' := fun hx hy p => by rw [mulP, hx p, hy p], add_mem' := fun hx hy p => by rw [map_add, hx p, hy p], algebraMap_mem' := fun r p => by simp [Algebra.algebraMap_eq_smul_one, perm, PiTensorProduct.one_def, reindex_tprod] <;> rfl, one_mem' := by intro p; simp [perm, PiTensorProduct.one_def, reindex_tprod] <;> rfl, zero_mem' := fun p => map_zero _ }
  refine ⟨S, fun _ => Iff.rfl, ?_⟩
  let G := Equiv.Perm (Fin n)
  let L : T k A n →ₗ[k] T k A n := (n.factorial : k)⁻¹ • ∑ p : G, (perm p).toLinearMap
  have hL (x) : L x = (n.factorial : k)⁻¹ • ∑ p : G, perm p x := by simp [L, LinearMap.sum_apply]
  have hfix x : L x ∈ S := by
    intro p
    simp only [hL, map_smul, map_sum, compP]
    rw [← Equiv.sum_comp (Equiv.mulLeft p) (fun q : G => perm q x)]
    rfl
  let F := L.codRestrict S.toSubmodule hfix
  have hker : rel k A n ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,x,rfl⟩
    apply Subtype.ext
    change L (perm p x - x) = 0
    rw [map_sub, sub_eq_zero, hL, hL]
    simp only [compP]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight p) (fun q : G => perm q x)
  let D := (rel k A n).liftQ F hker
  let Q := (rel k A n).mkQ
  have hn : (n.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have card : (Fintype.card G : k) = n.factorial := by simp [G, Fintype.card_perm]
  have left (x) : Q (L x) = Q x := by
    have h p : Q (perm p x) = Q x := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨p,x,rfl⟩)
    simp [hL, map_sum, h, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul, card, hn]
  have right (x : S) : L x = x := by
    have h : ∀ p : G, perm p (x : T k A n) = x := x.property
    simp [hL, h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, smul_smul, card, hn]
  have bij : Function.Bijective D := by
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := (rel k A n).mkQ_surjective a
      obtain ⟨y,rfl⟩ := (rel k A n).mkQ_surjective b
      exact (left x).symm.trans ((congrArg Q (congrArg Subtype.val hab)).trans (left y))
    · intro x
      exact ⟨Q x, Subtype.ext (right x)⟩
  let e := LinearEquiv.ofBijective D bij
  refine ⟨e, fun x => hL x, ?_⟩
  intro a b
  apply e.injective
  rw [e.apply_symm_apply]
  let x := PiTensorProduct.tprod k a
  let y := PiTensorProduct.tprod k b
  have prod (p : G) : x * perm p y = PiTensorProduct.tprod k (fun i => a i * b (p.symm i)) := by simp [x,y,perm,reindex_tprod,tprod_mul_tprod]; rfl
  dsimp [x, y]
  simp_rw [← prod]
  apply Subtype.ext
  change (e (Q x) : T k A n) * (e (Q y) : T k A n) = (e ((n.factorial : k)⁻¹ • ∑ p : G, Q (x * perm p y)) : T k A n)
  rw [← map_sum Q, ← map_smul Q]
  change L x * L y = L (_ • ∑ p : G, x * perm p y)
  rw [← Finset.mul_sum, ← mul_smul_comm, ← hL]
  have hf : ∀ p : G, perm p (L y) = L y := hfix y
  conv_rhs => rw [hL]; simp only [mulP, hf, ← Finset.sum_mul, ← smul_mul_assoc]
  rw [hL x]
