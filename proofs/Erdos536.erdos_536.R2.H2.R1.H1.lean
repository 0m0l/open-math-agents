import OMAReductions.R_Erdos536_erdos_536_R2_H2_R1

/-! Counting squarefree fibres and extracting a dense band. -/

open Finset

private lemma decompose_sq (n : ℕ) (hn : 0 < n) :
    ∃ d b : ℕ, 0 < d ∧ 0 < b ∧ Squarefree b ∧ n = d^2 * b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · exact ⟨1, n, by decide, hn, hs, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, m, rfl⟩ := hs
    have hm := Nat.pos_of_mul_pos_left hn
    have hlt : m < p * p * m := by
      have := Nat.mul_lt_mul_of_pos_right
        (show 1 < p * p from hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hp.pos)) hm
      simpa using this
    obtain ⟨d, b, hd, hb, hs, he⟩ := ih m hlt hm
    exact ⟨p*d, b, Nat.mul_pos hp.pos hd, hb, hs, by rw [he]; ring⟩

private lemma tail_sq (N D n : ℕ) (hd : 0 < D) :
    (∑ i ∈ range n, N / (D+i+1)^2) + N / (D+n) ≤ N / D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc]
    apply le_trans _ ih
    apply Nat.add_le_add_left
    let a := D+n
    let q := N / (a+1)^2
    let r := N / (a+1)
    change q + r ≤ N / a
    have hr : r * (a+1) ≤ N := Nat.div_mul_le_self _ _
    have hq : q * (a+1) ≤ r := by
      apply (Nat.le_div_iff_mul_le (Nat.succ_pos a)).mpr
      rw [mul_assoc, ← sq]
      exact Nat.div_mul_le_self _ _
    apply (Nat.le_div_iff_mul_le (show 0 < a by unfold a; omega)).mpr
    nlinarith

private lemma band_bound (K L : ℕ) (P : ℕ → Prop)
    (bad : ∀ M ≥ L, ∀ B : Finset ℕ, (∀ b ∈ B, P b ∧ b ∈ Ioc M (2*M)) →
      K * B.card < M) (n : ℕ) (S : Finset ℕ)
    (hs : ∀ b ∈ S, P b ∧ b ∈ Icc 1 n) :
    K * S.card ≤ K * (2*L+1) + 3*n := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hn : n ≤ 2*L+1
    · have hc := card_le_card (show S ⊆ Icc 1 n from fun b hb => (hs b hb).2)
      rw [Nat.card_Icc] at hc
      exact le_trans (Nat.mul_le_mul_left K (show S.card ≤ 2*L+1 by omega))
        (Nat.le_add_right _ _)
    let m := (n+1)/2
    have hm : m < n := by unfold m; omega
    have lo := ih m hm (S.filter (· ≤ m)) (by
      intro b hb
      obtain ⟨h, h'⟩ := mem_filter.mp hb
      exact ⟨(hs b h).1, mem_Icc.mpr ⟨(mem_Icc.mp (hs b h).2).1, h'⟩⟩)
    have hi := bad m (by unfold m; omega) (S.filter (fun b => ¬ b ≤ m)) (by
      intro b hb
      obtain ⟨h, h'⟩ := mem_filter.mp hb
      have := (mem_Icc.mp (hs b h).2).2
      exact ⟨(hs b h).1, mem_Ioc.mpr (by unfold m at *; omega)⟩)
    rw [← card_filter_add_card_filter_not (fun b => b ≤ m), mul_add]
    have : 4*m ≤ 3*n := by unfold m; omega
    omega

theorem OMA.solution : OMA.R_Erdos536_erdos_536_R2_H2_R1.H1 := by
  classical
  intro k hk
  let D := 2*k
  have hd : 0 < D := by unfold D; positivity
  let C := 4*k*D
  have hc : 0 < C := by unfold C; positivity
  let K := 4*C
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro L
  refine ⟨K*(2*L+1)+1, ?_⟩
  intro N hN A ha dense
  by_contra h
  let P := fun d b : ℕ => Squarefree b ∧ d^2*b ∈ A
  let S := fun d : ℕ => (Icc 1 (N / d^2)).filter (P d)
  let F := fun d : ℕ => (S d).image (fun b => d^2*b)
  have small : ( (Icc 1 D).biUnion F ).card ≤ D * (N / C) := by
    have size : (Icc 1 D).card = D := by simp
    refine (card_biUnion_le_card_mul _ F (N/C) ?_).trans (by rw [size])
    intro d hdd
    have dp := (mem_Icc.mp hdd).1
    have bound := band_bound K L (P d) (by
      intro M hm B hb
      by_contra! hlarge
      apply h
      refine ⟨d, M, dp, hm, B, hlarge, ?_⟩
      intro b hbb
      exact ⟨(hb b hbb).1.1, (hb b hbb).2, (hb b hbb).1.2⟩) N (S d) (by
        intro b hb
        obtain ⟨hi, hp⟩ := mem_filter.mp hb
        obtain ⟨hl, hu⟩ := mem_Icc.mp hi
        exact ⟨hp, mem_Icc.mpr ⟨hl, hu.trans (Nat.div_le_self _ _)⟩⟩)
    apply card_image_le.trans
    apply (Nat.le_div_iff_mul_le hc).mpr
    rw [show K * (S d).card = 4 * ((S d).card * C) by unfold K; ring] at bound
    omega
  let G := fun i => F (D+i+1)
  have large : ((range N).biUnion G).card ≤ N / D := by
    refine card_biUnion_le.trans (le_trans (b := ∑ i ∈ range N, N / (D+i+1)^2) ?_
      ((Nat.le_add_right _ _).trans (tail_sq N D N hd)))
    apply sum_le_sum
    intro i _
    apply card_image_le.trans
    exact (card_filter_le _ _).trans (by simp)
  have cover : A ⊆ (Icc 1 D).biUnion F ∪ (range N).biUnion G := by
    intro a haa
    obtain ⟨al, au⟩ := mem_Icc.mp (ha haa)
    obtain ⟨d, b, dp, bp, sf, he⟩ := decompose_sq a al
    rw [he] at au haa ⊢
    have hf : d^2*b ∈ F d := by
      apply mem_image.mpr
      refine ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨bp, ?_⟩, sf, haa⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le (pow_pos dp 2)).mpr (by rwa [mul_comm])
    by_cases le : d ≤ D
    · exact mem_union_left _ (mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨dp, le⟩, hf⟩)
    have du := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans
      ((Nat.le_mul_of_pos_right _ bp).trans au)
    apply mem_union_right _ (mem_biUnion.mpr ⟨d-D-1, mem_range.mpr (by omega), ?_⟩)
    unfold G
    rwa [show D + (d-D-1) + 1 = d by omega]
  have total := dense.trans (Nat.mul_le_mul_left k ((card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add small large))))
  have h₁ : 4 * (k * (D * (N/C))) ≤ N := by
    convert Nat.div_mul_le_self N C using 1
    unfold C
    ring
  have h₂ : 2 * (k * (N/D)) ≤ N := by
    convert Nat.div_mul_le_self N D using 1
    unfold D
    ring
  rw [mul_add] at total
  omega
