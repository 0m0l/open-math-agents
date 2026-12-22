import OMAReductions.R_mo_334897_R1

/-!
# Proof of mo-334897.R1.H1

For two elements `A, B : Weyl k` of total degree `2` over a characteristic-zero field `k`,
their supports lie inside the 6-element set `{(0,0), (1,0), (0,1), (2,0), (1,1), (0,2)}`.
Expanding the six commutator coefficients of `weylMul A B - weylMul B A = Finsupp.single (0,0) c`
with `c ≠ 0` directly rules out both `tx A = 0` (which forces `A (1,0) = A (2,0) = 0`) and
`ty A = 0` (which forces `A (0,1) = A (0,2) = 0`).
-/

open scoped BigOperators
open OMA.S_mo_334897 (Weyl weylMul totalDegree tx ty)

namespace OMA.Proof_mo_334897_R1_H1

private def S2 : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)}

private lemma support_subset_S2 {k : Type} [Field k] {A : Weyl k} (hA : totalDegree A = 2) :
    A.support ⊆ S2 := by
  intro p hp
  have hle : p.1 + p.2 ≤ 2 := by
    have h1 : p.1 + p.2 ≤ totalDegree A := Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp
    omega
  rcases p with ⟨i, j⟩
  simp only [S2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private def coeffNat (p q u : ℕ × ℕ) : ℕ :=
  ∑ r ∈ Finset.range (min p.2 q.1 + 1),
    if (p.1 + q.1 - r, p.2 + q.2 - r) = u then p.2.choose r * q.1.descFactorial r else 0

private def commCoeff (p q u : ℕ × ℕ) : ℤ :=
  (coeffNat p q u : ℤ) - (coeffNat q p u : ℤ)

private lemma weylMul_apply_S2 {k : Type} [Field k] {A B : Weyl k}
    (hA : A.support ⊆ S2) (hB : B.support ⊆ S2) (u : ℕ × ℕ) :
    weylMul A B u = ∑ pq ∈ S2 ×ˢ S2, A pq.1 * B pq.2 * (coeffNat pq.1 pq.2 u : k) := by
  rw [Finset.sum_product]
  unfold weylMul
  rw [Finsupp.sum_of_support_subset A hA _ (by intro p _; simp)]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finsupp.sum_of_support_subset B hB _ (by intro q _; simp)]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro q _
  unfold coeffNat
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finsupp.single_apply]
  split_ifs <;> simp

private lemma comm_apply_filter {k : Type} [Field k] {A B : Weyl k}
    (hA : A.support ⊆ S2) (hB : B.support ⊆ S2) (u : ℕ × ℕ) :
    (weylMul A B - weylMul B A) u =
      ∑ pq ∈ (S2 ×ˢ S2).filter (fun pq => commCoeff pq.1 pq.2 u ≠ 0),
        A pq.1 * B pq.2 * (commCoeff pq.1 pq.2 u : k) := by
  rw [Finsupp.sub_apply, weylMul_apply_S2 hA hB, weylMul_apply_S2 hB hA]
  have hswap : (∑ pq ∈ S2 ×ˢ S2, B pq.1 * A pq.2 * (coeffNat pq.1 pq.2 u : k)) =
      ∑ pq ∈ S2 ×ˢ S2, A pq.1 * B pq.2 * (coeffNat pq.2 pq.1 u : k) := by
    refine Finset.sum_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_ ?_
    · intro pq hpq
      rcases Finset.mem_product.mp hpq with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨h2, h1⟩
    · intro pq₁ _ pq₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro pq hpq
      rcases Finset.mem_product.mp hpq with ⟨h1, h2⟩
      exact ⟨(pq.2, pq.1), Finset.mem_product.mpr ⟨h2, h1⟩, rfl⟩
    · intro pq _
      ring
  rw [hswap, ← Finset.sum_sub_distrib]
  have hcomb : (∑ pq ∈ S2 ×ˢ S2,
      (A pq.1 * B pq.2 * (coeffNat pq.1 pq.2 u : k) -
        A pq.1 * B pq.2 * (coeffNat pq.2 pq.1 u : k))) =
      ∑ pq ∈ S2 ×ˢ S2, A pq.1 * B pq.2 * (commCoeff pq.1 pq.2 u : k) := by
    apply Finset.sum_congr rfl
    intro pq _
    unfold commCoeff
    push_cast
    ring
  rw [hcomb]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro pq hpq hnot
  simp only [Finset.mem_filter, hpq, true_and, not_not] at hnot
  rw [hnot]
  simp

private lemma filter_00 :
    (S2 ×ˢ S2).filter (fun pq => commCoeff pq.1 pq.2 (0, 0) ≠ 0) =
      {((0, 1), (1, 0)), ((1, 0), (0, 1)), ((0, 2), (2, 0)), ((2, 0), (0, 2))} := by
  decide

private lemma filter_10 :
    (S2 ×ˢ S2).filter (fun pq => commCoeff pq.1 pq.2 (1, 0) ≠ 0) =
      {((0, 1), (2, 0)), ((2, 0), (0, 1)), ((1, 1), (1, 0)), ((1, 0), (1, 1))} := by
  decide

private lemma filter_01 :
    (S2 ×ˢ S2).filter (fun pq => commCoeff pq.1 pq.2 (0, 1) ≠ 0) =
      {((0, 1), (1, 1)), ((1, 1), (0, 1)), ((0, 2), (1, 0)), ((1, 0), (0, 2))} := by
  decide

private lemma filter_20 :
    (S2 ×ˢ S2).filter (fun pq => commCoeff pq.1 pq.2 (2, 0) ≠ 0) =
      {((1, 1), (2, 0)), ((2, 0), (1, 1))} := by
  decide

private lemma filter_11 :
    (S2 ×ˢ S2).filter (fun pq => commCoeff pq.1 pq.2 (1, 1) ≠ 0) =
      {((0, 2), (2, 0)), ((2, 0), (0, 2))} := by
  decide

private lemma filter_02 :
    (S2 ×ˢ S2).filter (fun pq => commCoeff pq.1 pq.2 (0, 2) ≠ 0) =
      {((0, 2), (1, 1)), ((1, 1), (0, 2))} := by
  decide

private lemma comm_coeff_00 {k : Type} [Field k] {A B : Weyl k}
    (hA : A.support ⊆ S2) (hB : B.support ⊆ S2) :
    (weylMul A B - weylMul B A) (0, 0) =
      A (0, 1) * B (1, 0) - A (1, 0) * B (0, 1) +
        2 * (A (0, 2) * B (2, 0) - A (2, 0) * B (0, 2)) := by
  rw [comm_apply_filter hA hB, filter_00]
  have h1 : commCoeff (0, 1) (1, 0) (0, 0) = 1 := by decide
  have h2 : commCoeff (1, 0) (0, 1) (0, 0) = -1 := by decide
  have h3 : commCoeff (0, 2) (2, 0) (0, 0) = 2 := by decide
  have h4 : commCoeff (2, 0) (0, 2) (0, 0) = -2 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3, h4]
  push_cast
  ring

private lemma comm_coeff_10 {k : Type} [Field k] {A B : Weyl k}
    (hA : A.support ⊆ S2) (hB : B.support ⊆ S2) :
    (weylMul A B - weylMul B A) (1, 0) =
      A (1, 1) * B (1, 0) - A (1, 0) * B (1, 1) +
        2 * (A (0, 1) * B (2, 0) - A (2, 0) * B (0, 1)) := by
  rw [comm_apply_filter hA hB, filter_10]
  have h1 : commCoeff (0, 1) (2, 0) (1, 0) = 2 := by decide
  have h2 : commCoeff (2, 0) (0, 1) (1, 0) = -2 := by decide
  have h3 : commCoeff (1, 1) (1, 0) (1, 0) = 1 := by decide
  have h4 : commCoeff (1, 0) (1, 1) (1, 0) = -1 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3, h4]
  push_cast
  ring

private lemma comm_coeff_01 {k : Type} [Field k] {A B : Weyl k}
    (hA : A.support ⊆ S2) (hB : B.support ⊆ S2) :
    (weylMul A B - weylMul B A) (0, 1) =
      A (0, 1) * B (1, 1) - A (1, 1) * B (0, 1) +
        2 * (A (0, 2) * B (1, 0) - A (1, 0) * B (0, 2)) := by
  rw [comm_apply_filter hA hB, filter_01]
  have h1 : commCoeff (0, 1) (1, 1) (0, 1) = 1 := by decide
  have h2 : commCoeff (1, 1) (0, 1) (0, 1) = -1 := by decide
  have h3 : commCoeff (0, 2) (1, 0) (0, 1) = 2 := by decide
  have h4 : commCoeff (1, 0) (0, 2) (0, 1) = -2 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3, h4]
  push_cast
  ring

private lemma comm_coeff_20 {k : Type} [Field k] {A B : Weyl k}
    (hA : A.support ⊆ S2) (hB : B.support ⊆ S2) :
    (weylMul A B - weylMul B A) (2, 0) =
      2 * (A (1, 1) * B (2, 0) - A (2, 0) * B (1, 1)) := by
  rw [comm_apply_filter hA hB, filter_20]
  have h1 : commCoeff (1, 1) (2, 0) (2, 0) = 2 := by decide
  have h2 : commCoeff (2, 0) (1, 1) (2, 0) = -2 := by decide
  simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, Nat.reduceEqDiff, and_false, not_false_eq_true, h1, h2]
  push_cast
  ring

private lemma comm_coeff_11 {k : Type} [Field k] {A B : Weyl k}
    (hA : A.support ⊆ S2) (hB : B.support ⊆ S2) :
    (weylMul A B - weylMul B A) (1, 1) =
      4 * (A (0, 2) * B (2, 0) - A (2, 0) * B (0, 2)) := by
  rw [comm_apply_filter hA hB, filter_11]
  have h1 : commCoeff (0, 2) (2, 0) (1, 1) = 4 := by decide
  have h2 : commCoeff (2, 0) (0, 2) (1, 1) = -4 := by decide
  simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, Nat.reduceEqDiff, and_false, not_false_eq_true, h1, h2]
  push_cast
  ring

private lemma comm_coeff_02 {k : Type} [Field k] {A B : Weyl k}
    (hA : A.support ⊆ S2) (hB : B.support ⊆ S2) :
    (weylMul A B - weylMul B A) (0, 2) =
      2 * (A (0, 2) * B (1, 1) - A (1, 1) * B (0, 2)) := by
  rw [comm_apply_filter hA hB, filter_02]
  have h1 : commCoeff (0, 2) (1, 1) (0, 2) = 2 := by decide
  have h2 : commCoeff (1, 1) (0, 2) (0, 2) = -2 := by decide
  simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, Nat.reduceEqDiff, and_false, not_false_eq_true, h1, h2]
  push_cast
  ring

private lemma deg2_nonzero {k : Type} [Field k] {A : Weyl k} (hA : totalDegree A = 2) :
    A (2, 0) ≠ 0 ∨ A (1, 1) ≠ 0 ∨ A (0, 2) ≠ 0 := by
  by_contra! h
  rcases h with ⟨h20, h11, h02⟩
  have hle : totalDegree A ≤ 1 := by
    unfold totalDegree
    apply Finset.sup_le
    intro p hp
    have hmem : p ∈ S2 := support_subset_S2 hA hp
    have hne : A p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rcases p with ⟨i, j⟩
    simp only [S2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · omega
    · omega
    · exact absurd h20 hne
    · exact absurd h11 hne
    · exact absurd h02 hne
  omega

private lemma coeff_zero_of_tx_zero {k : Type} [Field k] {A : Weyl k} (htx : tx A = 0)
    (i : ℕ) (hi : 0 < i) : A (i, 0) = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ A.support.filter (fun p : ℕ × ℕ => p.2 = 0) :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩
  have hle : i ≤ tx A := Finset.le_sup (f := Prod.fst) hmem
  omega

private lemma coeff_zero_of_ty_zero {k : Type} [Field k] {A : Weyl k} (hty : ty A = 0)
    (j : ℕ) (hj : 0 < j) : A (0, j) = 0 := by
  by_contra hne
  have hmem : (0, j) ∈ A.support.filter (fun p : ℕ × ℕ => p.1 = 0) :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩
  have hle : j ≤ ty A := Finset.le_sup (f := Prod.snd) hmem
  omega

end OMA.Proof_mo_334897_R1_H1

theorem OMA.solution : OMA.R_mo_334897_R1.H1 := by
  intro k _ _ A B c hc hcomm hA hB
  have hSA := OMA.Proof_mo_334897_R1_H1.support_subset_S2 hA
  have hSB := OMA.Proof_mo_334897_R1_H1.support_subset_S2 hB
  have h00 : A (0, 1) * B (1, 0) - A (1, 0) * B (0, 1) +
      2 * (A (0, 2) * B (2, 0) - A (2, 0) * B (0, 2)) = c := by
    rw [← OMA.Proof_mo_334897_R1_H1.comm_coeff_00 hSA hSB, hcomm]
    simp
  have h10 : A (1, 1) * B (1, 0) - A (1, 0) * B (1, 1) +
      2 * (A (0, 1) * B (2, 0) - A (2, 0) * B (0, 1)) = 0 := by
    rw [← OMA.Proof_mo_334897_R1_H1.comm_coeff_10 hSA hSB, hcomm]
    simp
  have h01 : A (0, 1) * B (1, 1) - A (1, 1) * B (0, 1) +
      2 * (A (0, 2) * B (1, 0) - A (1, 0) * B (0, 2)) = 0 := by
    rw [← OMA.Proof_mo_334897_R1_H1.comm_coeff_01 hSA hSB, hcomm]
    simp
  have h20 : 2 * (A (1, 1) * B (2, 0) - A (2, 0) * B (1, 1)) = 0 := by
    rw [← OMA.Proof_mo_334897_R1_H1.comm_coeff_20 hSA hSB, hcomm]
    simp
  have h11 : 4 * (A (0, 2) * B (2, 0) - A (2, 0) * B (0, 2)) = 0 := by
    rw [← OMA.Proof_mo_334897_R1_H1.comm_coeff_11 hSA hSB, hcomm]
    simp
  have h02 : 2 * (A (0, 2) * B (1, 1) - A (1, 1) * B (0, 2)) = 0 := by
    rw [← OMA.Proof_mo_334897_R1_H1.comm_coeff_02 hSA hSB, hcomm]
    simp
  have h2ne : (2 : k) ≠ 0 := two_ne_zero
  have h4ne : (4 : k) ≠ 0 := by norm_num
  have hdeg := OMA.Proof_mo_334897_R1_H1.deg2_nonzero hA
  constructor
  · by_contra htx
    have htx0 : tx A = 0 := by omega
    have ha10 : A (1, 0) = 0 := OMA.Proof_mo_334897_R1_H1.coeff_zero_of_tx_zero htx0 1 (by omega)
    have ha20 : A (2, 0) = 0 := OMA.Proof_mo_334897_R1_H1.coeff_zero_of_tx_zero htx0 2 (by omega)
    simp only [ha10, ha20, zero_mul, sub_zero] at h00 h10 h01 h20 h11 h02
    have hb20 : B (2, 0) = 0 := by
      have h1 : A (1, 1) * B (2, 0) = 0 := (mul_eq_zero.mp h20).resolve_left h2ne
      have h2 : A (0, 2) * B (2, 0) = 0 := (mul_eq_zero.mp h11).resolve_left h4ne
      rcases hdeg with h20' | h11' | h02'
      · exact absurd ha20 h20'
      · exact (mul_eq_zero.mp h1).resolve_left h11'
      · exact (mul_eq_zero.mp h2).resolve_left h02'
    simp only [hb20, mul_zero, add_zero] at h00 h10
    have hb10 : B (1, 0) ≠ 0 := by
      intro hb
      rw [hb, mul_zero] at h00
      exact hc h00.symm
    have ha11 : A (1, 1) = 0 := (mul_eq_zero.mp h10).resolve_right hb10
    have ha02 : A (0, 2) ≠ 0 := by
      rcases hdeg with h20' | h11' | h02'
      · exact absurd ha20 h20'
      · exact absurd ha11 h11'
      · exact h02'
    simp only [ha11, zero_mul, sub_zero] at h01 h02
    have hb11 : B (1, 1) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h02).resolve_left h2ne)).resolve_left ha02
    simp only [hb11, mul_zero, zero_add] at h01
    have hprod : A (0, 2) * B (1, 0) = 0 := (mul_eq_zero.mp h01).resolve_left h2ne
    exact hb10 ((mul_eq_zero.mp hprod).resolve_left ha02)
  · by_contra hty
    have hty0 : ty A = 0 := by omega
    have ha01 : A (0, 1) = 0 := OMA.Proof_mo_334897_R1_H1.coeff_zero_of_ty_zero hty0 1 (by omega)
    have ha02 : A (0, 2) = 0 := OMA.Proof_mo_334897_R1_H1.coeff_zero_of_ty_zero hty0 2 (by omega)
    simp only [ha01, ha02, zero_mul, zero_sub] at h00 h10 h01 h20 h11 h02
    have hb02 : B (0, 2) = 0 := by
      have h1 : A (1, 1) * B (0, 2) = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h02).resolve_left h2ne)
      have h2 : A (2, 0) * B (0, 2) = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h11).resolve_left h4ne)
      rcases hdeg with h20' | h11' | h02'
      · exact (mul_eq_zero.mp h2).resolve_left h20'
      · exact (mul_eq_zero.mp h1).resolve_left h11'
      · exact absurd ha02 h02'
    simp only [hb02, mul_zero, neg_zero, add_zero] at h00 h01
    have hb01 : B (0, 1) ≠ 0 := by
      intro hb
      rw [hb, mul_zero, neg_zero] at h00
      exact hc h00.symm
    have ha11 : A (1, 1) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h01)).resolve_right hb01
    have ha20 : A (2, 0) ≠ 0 := by
      rcases hdeg with h20' | h11' | h02'
      · exact h20'
      · exact absurd ha11 h11'
      · exact absurd ha02 h02'
    simp only [ha11, zero_mul, zero_sub] at h10 h20
    have hb11 : B (1, 1) = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp h20).resolve_left h2ne))).resolve_left ha20
    simp only [hb11, mul_zero, neg_zero, zero_add] at h10
    have hprod : A (2, 0) * B (0, 1) = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h10).resolve_left h2ne)
    exact hb01 ((mul_eq_zero.mp hprod).resolve_left ha20)
