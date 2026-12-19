import OMAStatements.S_mo_443103
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct
open OMA.S_mo_443103

private lemma galois_linind_vanish {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    ∀ {n : ℕ} (a b : Fin n → L), LinearIndependent K b →
      (∀ σ : L ≃ₐ[K] L, ∑ i : Fin n, a i * σ (b i) = 0) →
      ∀ i : Fin n, a i = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ i
    exact Fin.elim0 i
  | succ n ih =>
    intro a b hb hsum
    by_cases ha0 : a 0 = 0
    · have hb' : LinearIndependent K (b ∘ Fin.succ) := hb.comp Fin.succ (Fin.succ_injective n)
      have hsum' : ∀ σ : L ≃ₐ[K] L, ∑ j : Fin n, a j.succ * σ (b j.succ) = 0 := by
        intro σ
        have h := hsum σ
        rw [Fin.sum_univ_succ, ha0, zero_mul, zero_add] at h
        exact h
      have hrest := ih (a ∘ Fin.succ) (b ∘ Fin.succ) hb' hsum'
      intro i
      refine Fin.cases ha0 hrest i
    · exfalso
      let c : Fin n → L := fun j => a j.succ / a 0
      have hnorm : ∀ σ : L ≃ₐ[K] L, σ (b 0) + ∑ j : Fin n, c j * σ (b j.succ) = 0 := by
        intro σ
        have h := hsum σ
        rw [Fin.sum_univ_succ] at h
        have hdiv : (a 0 * σ (b 0) + ∑ j : Fin n, a j.succ * σ (b j.succ)) / a 0 = 0 := by
          rw [h, zero_div]
        rw [add_div, mul_div_cancel_left₀ _ ha0, div_eq_mul_inv, Finset.sum_mul] at hdiv
        simpa [c, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv
      have hfixed : ∀ (j : Fin n) (τ : L ≃ₐ[K] L), τ (c j) = c j := by
        intro j τ
        have hdiff : ∀ σ : L ≃ₐ[K] L, ∑ k : Fin n, (c k - τ (c k)) * σ (b k.succ) = 0 := by
          intro σ
          have h1 := hnorm σ
          have h2 : τ ((τ⁻¹ * σ) (b 0) + ∑ k : Fin n, c k * (τ⁻¹ * σ) (b k.succ)) = 0 := by
            rw [hnorm (τ⁻¹ * σ), map_zero]
          have h2' : σ (b 0) + ∑ k : Fin n, τ (c k) * σ (b k.succ) = 0 := by
            simpa [map_add, map_sum, map_mul, AlgEquiv.mul_apply] using h2
          have hsub : (σ (b 0) + ∑ k : Fin n, c k * σ (b k.succ)) -
              (σ (b 0) + ∑ k : Fin n, τ (c k) * σ (b k.succ)) = 0 := by
            rw [h1, h2', sub_self]
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hsub
          simpa [sub_mul] using hsub
        have hb' : LinearIndependent K (b ∘ Fin.succ) := hb.comp Fin.succ (Fin.succ_injective n)
        have h0 := ih (fun k => c k - τ (c k)) (b ∘ Fin.succ) hb' hdiff j
        exact (sub_eq_zero.mp h0).symm
      have hk : ∀ j : Fin n, ∃ k : K, algebraMap K L k = c j := by
        intro j
        have hmem : c j ∈ (⊥ : IntermediateField K L) :=
          (InfiniteGalois.mem_bot_iff_fixed (c j)).mpr fun τ => hfixed j τ
        exact IntermediateField.mem_bot.mp hmem
      choose k hk using hk
      have hlin : (1 : K) • b 0 + ∑ j : Fin n, k j • b j.succ = 0 := by
        have h1 := hnorm 1
        simp only [AlgEquiv.one_apply, ← hk] at h1
        simpa [Algebra.smul_def] using h1
      let v : Fin (n + 1) → K := Fin.cons 1 k
      have hcomb : ∑ i : Fin (n + 1), v i • b i = 0 := by
        rw [Fin.sum_univ_succ]
        simpa [v] using hlin
      have hv0 : v 0 = 0 := Fintype.linearIndependent_iff.mp hb v hcomb 0
      exact one_ne_zero hv0

private lemma exists_tensor_basis_repr {K L ι : Type} [Field K] [Field L] [Algebra K L]
    (B : Module.Basis ι K L) (x : L ⊗[K] L) :
    ∃ (s : Finset ι) (a : ι → L), x = ∑ i ∈ s, a i ⊗ₜ[K] B i := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, 0, by simp⟩
  | tmul u v =>
    refine ⟨(B.repr v).support, fun i => B.repr v i • u, ?_⟩
    have hv : ∑ i ∈ (B.repr v).support, B.repr v i • B i = v := by
      have h := B.linearCombination_repr v
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
    conv_lhs => rw [← hv]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy =>
    rcases hx with ⟨sx, ax, rfl⟩
    rcases hy with ⟨sy, ay, rfl⟩
    refine ⟨sx ∪ sy, fun i => (if i ∈ sx then ax i else 0) + (if i ∈ sy then ay i else 0), ?_⟩
    simp_rw [TensorProduct.add_tmul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hi; simp [hi]
    · rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hi; simp [hi]

theorem OMA.solution : type_of% @OMA.S_mo_443103.main := by
  intro K L _ _ _ _
  rw [injective_iff_map_eq_zero]
  intro x hx
  let B := Module.Basis.ofVectorSpace K L
  obtain ⟨s, a, rfl⟩ := exists_tensor_basis_repr B x
  let e : s ≃ Fin s.card := s.equivFin
  let a' : Fin s.card → L := fun i => a (e.symm i).1
  let b' : Fin s.card → L := fun i => B (e.symm i).1
  have hb' : LinearIndependent K b' :=
    B.linearIndependent.comp (fun i : Fin s.card => (e.symm i).1)
      (Subtype.val_injective.comp e.symm.injective)
  have hsum : ∀ σ : L ≃ₐ[K] L, ∑ i : Fin s.card, a' i * σ (b' i) = 0 := by
    intro σ
    have hσ := congrFun hx σ
    simp only [map_sum, Finset.sum_apply, galoisTensorMap, AlgHom.pi_apply,
      Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, Pi.zero_apply] at hσ
    rw [← hσ]
    refine Fintype.sum_equiv e.symm _ (fun j : s => a j.1 * σ (B j.1)) (fun _ => rfl) |>.trans ?_
    exact Finset.sum_coe_sort s (fun j => a j * σ (B j))
  have ha0 : ∀ i : Fin s.card, a' i = 0 := galois_linind_vanish a' b' hb' hsum
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj0 : a j = 0 := by
    have := ha0 (e ⟨j, hj⟩)
    simpa [a'] using this
  rw [hj0, TensorProduct.zero_tmul]
