import OMAStatements.S_mo_451211
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.Polynomial.Vieta

open OMA.S_mo_451211 MvPolynomial

namespace VProof

noncomputable section

variable {n : ℕ} {k : Type} [Field k]

abbrev P (n : ℕ) (k : Type) [Field k] := MvPolynomial (Fin n) k
abbrev G (n : ℕ) := Equiv.Perm (Fin n)

lemma vrange : (vietaHom n k).range = symmetricSubalgebra (Fin n) k := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact (esymmAlgHom (Fin n) k n q).property
  · intro hp
    obtain ⟨q, hq⟩ := esymmAlgHom_surjective k (Fintype.card_fin n).le ⟨p, hp⟩
    exact ⟨q, congrArg Subtype.val hq⟩

abbrev act : MulSemiringAction (G n) (P n k) where
  smul g p := rename g p
  one_smul p := rename_id_apply p
  mul_smul g h p := (rename_rename h g p).symm
  smul_zero g := map_zero (rename g)
  smul_add g := map_add (rename g)
  smul_one g := map_one (rename g)
  smul_mul g := map_mul (rename g)

lemma deck (n : ℕ) (k : Type) [Field k] :
    ∃ K : Subfield (FractionRing (P n k)),
      (∀ p : P n k, algebraMap (P n k) (FractionRing (P n k)) p ∈ K ↔
        p ∈ (vietaHom n k).range) ∧
      Module.finrank K (FractionRing (P n k)) = n.factorial ∧
      Nonempty (G n ≃* (FractionRing (P n k) ≃ₐ[K] FractionRing (P n k))) := by
  let L := FractionRing (P n k)
  let : MulSemiringAction (G n) (P n k) := act
  let : FaithfulSMul (G n) (P n k) := by
    constructor
    intro g h e
    apply Equiv.ext
    intro i
    have t : rename g (X i : P n k) = rename h (X i) := e _
    rw [rename_X, rename_X] at t
    exact X_injective t
  let := IsFractionRing.mulSemiringAction (G n) (P n k) L
  let := IsFractionRing.smulDistribClass (G n) (P n k) L
  let := IsFractionRing.faithfulSMul (G n) (P n k) L
  refine ⟨FixedPoints.subfield (G n) L, ?_, ?_, ⟨FixedPoints.toAlgAutMulEquiv (G n) L⟩⟩
  · intro p
    rw [vrange, mem_symmetricSubalgebra]
    change (∀ g : G n, g • algebraMap (P n k) L p = algebraMap (P n k) L p) ↔ _
    apply forall_congr'
    intro g
    have e : g • algebraMap (P n k) L p = algebraMap (P n k) L (rename g p) :=
      IsFractionRing.ringEquivOfRingEquiv_algebraMap
        (MulSemiringAction.toRingEquiv (G n) (P n k) g) p
    rw [e, (IsFractionRing.injective (P n k) L).eq_iff]
  · rw [FixedPoints.finrank_eq_card]
    simp [G, Fintype.card_perm]

lemma fibers (a b : Fin n → k) :
    vietaMap n k b = vietaMap n k a ↔ ∃ σ : G n, b = a ∘ σ := by
  classical
  constructor
  · intro h
    let m (f : Fin n → k) := Finset.univ.val.map f
    have hc (f : Fin n → k) : (m f).card = n := by simp [m]
    have hm : m b = m a := by
      rw [← Polynomial.roots_multiset_prod_X_sub_C (m b),
          ← Polynomial.roots_multiset_prod_X_sub_C (m a),
          Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm,
          hc, hc]
      apply congrArg Polynomial.roots
      apply Finset.sum_congr rfl
      intro j hj
      have he : (m b).esymm j = (m a).esymm j := by
        unfold m
        rw [← aeval_esymm_eq_multiset_esymm (Fin n) k,
            ← aeval_esymm_eq_multiset_esymm (Fin n) k, aeval_eq_eval, aeval_eq_eval]
        cases j with
        | zero => simp [esymm_zero]
        | succ i => exact congrFun h ⟨i, Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hj)⟩
      rw [he]
    have e (x : k) : Nonempty ({i // b i = x} ≃ {i // a i = x}) := by
      apply Fintype.card_eq.mp
      have t := congrArg (Multiset.count x) hm
      simp only [m, Multiset.count_map] at t
      simpa [Fintype.card_subtype, eq_comm, ← Finset.filter_val] using t
    let σ := (Equiv.sigmaFiberEquiv b).symm.trans
      ((Equiv.sigmaCongrRight fun x => (e x).some).trans (Equiv.sigmaFiberEquiv a))
    refine ⟨σ, funext fun i => ?_⟩
    exact ((e (b i)).some ⟨i, rfl⟩).property.symm
  · rintro ⟨σ, rfl⟩
    funext i
    unfold vietaMap
    rw [← eval_rename, rename_esymm]

def pairs (n : ℕ) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

def sortPair (g : G n) (p : Fin n × Fin n) :=
  if g p.1 < g p.2 then (g p.1, g p.2) else (g p.2, g p.1)

lemma sorted (g : G n) (p : Fin n × Fin n) (hp : p ∈ pairs n) :
    sortPair g p ∈ pairs n := by
  have h := g.injective.ne (Finset.mem_filter.mp hp).2.ne
  unfold sortPair
  split <;> simp [pairs] <;> order

lemma undo (g : G n) (p : Fin n × Fin n) (hp : p ∈ pairs n) :
    sortPair g.symm (sortPair g p) = p := by
  have h := (Finset.mem_filter.mp hp).2
  unfold sortPair
  split <;> simp [h, h.not_gt]

lemma invariant : (discriminantPoly n k).IsSymmetric := by
  intro g
  unfold discriminantPoly
  rw [map_prod]
  refine Finset.prod_nbij' (sortPair g) (sortPair g.symm) (sorted g)
    (sorted g.symm) (undo g) (undo g.symm) ?_
  intro p _
  unfold sortPair
  split <;> simp [sub_sq_comm]

lemma ev (a : Fin n → k) (p : P n k) :
    eval (vietaMap n k a) p = eval a (vietaHom n k p) := by
  have h : aeval (vietaMap n k a) = (aeval a).comp (vietaHom n k) := by
    ext i
    rw [aeval_X, AlgHom.comp_apply]
    change _ = aeval a ((esymmAlgHom (Fin n) k n (X i)).val)
    rw [esymmAlgHom_apply, aeval_X, aeval_eq_eval]
    rfl
  rw [← aeval_eq_eval, h, AlgHom.comp_apply, aeval_eq_eval]

lemma free (a : Fin n → k) :
    eval a (discriminantPoly n k) ≠ 0 ↔
      ∀ σ : G n, a ∘ σ = a → σ = 1 := by
  simp only [discriminantPoly, map_prod, map_pow, map_sub, eval_X,
    Finset.prod_ne_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h g e
    apply Equiv.ext
    intro i
    have t : a (g i) = a i := congrFun e i
    rcases lt_trichotomy (g i) i with l | l | l
    · exact False.elim (h (g i, i) l (by simp [t]))
    · exact l
    · exact False.elim (h (i, g i) l (by simp [t]))
  · intro h p hp
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    intro e
    have t := h (Equiv.swap p.1 p.2) (by
      funext i
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> grind)
    exact hp.ne (by simpa using (DFunLike.congr_fun t p.1).symm)

end
end VProof

open VProof

theorem OMA.solution : type_of% @OMA.S_mo_451211.main := by
  intro n k _
  refine ⟨?_, vrange, ?_, deck n k⟩
  · intro p q e
    apply esymmAlgHom_injective k (Fintype.card_fin n).ge
    exact Subtype.ext e
  · have hm : discriminantPoly n k ∈ (vietaHom n k).range := by
      rw [vrange, mem_symmetricSubalgebra]
      exact invariant
    obtain ⟨Δ, hΔ⟩ := hm
    change vietaHom n k Δ = discriminantPoly n k at hΔ
    refine ⟨Δ, ?_, hΔ, fibers, fun a => ?_⟩
    · have hd : discriminantPoly n k ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro p hp
        exact pow_ne_zero _ (sub_ne_zero.mpr (X_injective.ne (Finset.mem_filter.mp hp).2.ne))
      intro e
      exact hd (hΔ.symm.trans (by rw [e, map_zero]))
    · rw [ev, hΔ]
      exact free a
