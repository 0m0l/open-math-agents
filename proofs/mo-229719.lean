import OMAStatements.S_mo_229719
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Abel

theorem OMA.solution : type_of% @OMA.S_mo_229719.main := by
  intro n A V _ _ _ _ _ _ e ε d hsq hanti hAcomm hdcomm
  have hDsq : ∀ v : V,
      OMA.S_mo_229719.cliffordDirac e d (OMA.S_mo_229719.cliffordDirac e d v) =
        ∑ k : Fin n, (ε k) • d k (d k v) := by
    intro v
    let T : Fin n → Fin n → V := fun j k => (e j * e k) • d j (d k v)
    have hsmul_sum : ∀ (a : A) (s : Finset (Fin n)) (f : Fin n → V),
        a • ∑ k ∈ s, f k = ∑ k ∈ s, a • f k := by
      intro a s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih => simp [Finset.sum_insert hk, smul_add, ih]
    have hD2 : OMA.S_mo_229719.cliffordDirac e d (OMA.S_mo_229719.cliffordDirac e d v) =
        ∑ j : Fin n, ∑ k : Fin n, T j k := by
      simp only [OMA.S_mo_229719.cliffordDirac, map_sum, hsmul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hAcomm j (e k) (d k v), smul_smul]
    have hTdiag : ∀ k : Fin n, T k k = (ε k) • d k (d k v) := by
      intro k
      dsimp only [T]
      rw [hsq k, smul_assoc, one_smul]
    have hToff : ∀ j k : Fin n, j ≠ k → T j k + T k j = 0 := by
      intro j k hjk
      dsimp only [T]
      rw [hdcomm k j v, ← add_smul, hanti j k hjk, zero_smul]
    have h2eq : (2 : ℝ) • (∑ j : Fin n, ∑ k : Fin n, T j k) =
        (2 : ℝ) • (∑ k : Fin n, (ε k) • d k (d k v)) := by
      rw [two_smul, two_smul]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ j : Fin n,
          (∑ k : Fin n, T j k) + (∑ k : Fin n, T k j) =
            (ε j) • d j (d j v) + (ε j) • d j (d j v) := by
        intro j
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
        · rw [hTdiag j]
        · intro k _ hkj
          exact hToff j k (Ne.symm hkj)
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      simp_rw [hinner, Finset.sum_add_distrib]
    rw [hD2]
    have hinv := congr_arg (fun x : V => ((2 : ℝ)⁻¹) • x) h2eq
    simpa [smul_smul] using hinv
  refine ⟨hDsq, ?_⟩
  intro hε d₀ hd₀A hd₀d v
  have hD_add : ∀ u w : V,
      OMA.S_mo_229719.cliffordDirac e d (u + w) =
        OMA.S_mo_229719.cliffordDirac e d u + OMA.S_mo_229719.cliffordDirac e d w := by
    intro u w
    simp only [OMA.S_mo_229719.cliffordDirac, map_add, smul_add, Finset.sum_add_distrib]
  have hD_sub : ∀ u w : V,
      OMA.S_mo_229719.cliffordDirac e d (u - w) =
        OMA.S_mo_229719.cliffordDirac e d u - OMA.S_mo_229719.cliffordDirac e d w := by
    intro u w
    simp only [OMA.S_mo_229719.cliffordDirac, map_sub, smul_sub, Finset.sum_sub_distrib]
  have hd₀_comm : d₀ (OMA.S_mo_229719.cliffordDirac e d v) =
      OMA.S_mo_229719.cliffordDirac e d (d₀ v) := by
    simp only [OMA.S_mo_229719.cliffordDirac, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd₀A (e k) (d k v), hd₀d k v]
  have hD2_neg : OMA.S_mo_229719.cliffordDirac e d (OMA.S_mo_229719.cliffordDirac e d v) =
      -(∑ k : Fin n, d k (d k v)) := by
    rw [hDsq v]
    simp_rw [hε, neg_one_smul, Finset.sum_neg_distrib]
  constructor
  · rw [map_sub, hD_sub, hd₀_comm, hD2_neg]
    abel
  · rw [map_add, hD_add, hd₀_comm, hD2_neg]
    abel
