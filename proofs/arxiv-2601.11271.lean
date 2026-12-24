import OMAStatements.S_arxiv_2601_11271
import Mathlib

open OMA.S_arxiv_2601_11271

private lemma inC0_iff (p a b : ℤ) :
    inC0 p (a, b) ↔ 0 ≤ b ∧ b ≤ a ∧ a + b ≤ p - 4 := by
  unfold inC0 pairAlpha pairBeta pairAlphaBeta pairTwoAlphaBeta rho
  constructor <;> intro h <;> simp only [Prod.fst_add, Prod.snd_add] at h ⊢ <;> omega

private lemma weights_formulas (p a b : ℤ) :
    lam1 p (a, b) = (p - b - 3, p - a - 3) ∧
    lam2 p (a, b) = (p + b - 1, p - a - 3) ∧
    lam1' p (a, b) = (p - a - 4, p - b - 2) ∧
    lam2' p (a, b) = (p - a - 4, p + b) ∧
    mu2 p (a, b) = (p + b - 1, a - p + 1) ∧
    mu2 p (a, b) = affRefl alpha pairAlpha 1 p (a, b) := by
  have hl1 : lam1 p (a, b) = (p - b - 3, p - a - 3) := by
    unfold lam1 affRefl rho pairAlphaBeta; ext <;> simp <;> ring
  have hl2 : lam2 p (a, b) = (p + b - 1, p - a - 3) := by
    unfold lam2; rw [hl1]; unfold affRefl rho pairTwoAlphaBeta; ext; (simp; ring); simp
  have hl1' : lam1' p (a, b) = (p - a - 4, p - b - 2) := by
    unfold lam1'; rw [hl1]; unfold affRefl alpha rho pairAlpha; ext <;> (simp; ring)
  have hl2' : lam2' p (a, b) = (p - a - 4, p + b) := by
    unfold lam2'; rw [hl2]; unfold affRefl alpha rho pairAlpha; ext <;> (simp; ring)
  have hmu2 : mu2 p (a, b) = (p + b - 1, a - p + 1) := by
    unfold mu2; rw [hl2]; unfold affRefl beta rho pairBeta; ext; simp; (simp; ring)
  have hmu2' : mu2 p (a, b) = affRefl alpha pairAlpha 1 p (a, b) := by
    rw [hmu2]; unfold affRefl alpha rho pairAlpha; ext <;> (simp; ring)
  exact ⟨hl1, hl2, hl1', hl2', hmu2, hmu2'⟩

private lemma card_filter_sprod {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [DecidablePred (fun xy : α × β => P xy.1 xy.2)]
    [∀ x, DecidablePred (P x)] :
    ((s ×ˢ t).filter (fun xy => P xy.1 xy.2)).card =
      ∑ x ∈ s, (t.filter (fun y => P x y)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private lemma wGSp4_eq_sum_min (N M : ℤ) (hM : 0 ≤ M) (hMN : M ≤ N) :
    (wGSp4 N M : ℤ) =
      ∑ i ∈ Finset.range (M.toNat + 1), (min ((N - i) / 2) (M - i) + 1) := by
  have hN : 0 ≤ N := le_trans hM hMN
  unfold wGSp4
  rw [if_neg (by omega), Finset.product_eq_sprod,
    card_filter_sprod (P := fun x y : ℕ => (x : ℤ) + 2 * (y : ℤ) ≤ N ∧ (x : ℤ) + (y : ℤ) ≤ M),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : (i : ℤ) ≤ M := by
    have := Finset.mem_range.mp hi
    omega
  set k : ℤ := min ((N - i) / 2) (M - i)
  have hset : (Finset.range (N.toNat + 1)).filter
      (fun y : ℕ => (i : ℤ) + 2 * (y : ℤ) ≤ N ∧ (i : ℤ) + (y : ℤ) ≤ M) =
      Finset.range (k.toNat + 1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hset, Finset.card_range]
  omega

private lemma wGSp4_eq_sum_half (N M : ℤ) (hN : 0 ≤ N) (hNM : N ≤ M) :
    (wGSp4 N M : ℤ) =
      ∑ i ∈ Finset.range (N.toNat + 1), ((N - i) / 2 + 1) := by
  have hM : 0 ≤ M := le_trans hN hNM
  unfold wGSp4
  rw [if_neg (by omega), Finset.product_eq_sprod,
    card_filter_sprod (P := fun x y : ℕ => (x : ℤ) + 2 * (y : ℤ) ≤ N ∧ (x : ℤ) + (y : ℤ) ≤ M)]
  have hsub : Finset.range (N.toNat + 1) ⊆ Finset.range (M.toNat + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : (i : ℤ) ≤ N := by
      have := Finset.mem_range.mp hi
      omega
    have hset : (Finset.range (N.toNat + 1)).filter
        (fun y : ℕ => (i : ℤ) + 2 * (y : ℤ) ≤ N ∧ (i : ℤ) + (y : ℤ) ≤ M) =
        Finset.range (((N - i) / 2).toNat + 1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, Finset.card_range]
    omega
  · intro i hi hni
    simp only [Finset.mem_range, not_lt] at hi hni
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _
    omega

private lemma wGSp4_step_card (N M : ℤ) (hN : 0 ≤ N) (hM : 0 ≤ M) :
    wGSp4 N M = wGSp4 (N - 1) M +
      ((Finset.range ((N / 2).toNat + 1)).filter (fun y : ℕ => N - M ≤ (y : ℤ))).card := by
  set B := Finset.range (M.toNat + 1) ×ˢ Finset.range (N.toNat + 1)
  set P : ℕ × ℕ → Prop := fun xy => (xy.1 : ℤ) + 2 * (xy.2 : ℤ) ≤ N ∧ (xy.1 : ℤ) + (xy.2 : ℤ) ≤ M
  set Q : ℕ × ℕ → Prop := fun xy => (xy.1 : ℤ) + 2 * (xy.2 : ℤ) ≤ N - 1 ∧ (xy.1 : ℤ) + (xy.2 : ℤ) ≤ M
  set E : ℕ × ℕ → Prop := fun xy => (xy.1 : ℤ) + 2 * (xy.2 : ℤ) = N ∧ (xy.1 : ℤ) + (xy.2 : ℤ) ≤ M
  have hpart : (B.filter P).card = (B.filter Q).card + (B.filter E).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext xy
      simp only [Finset.mem_filter, Finset.mem_union, P, Q, E]
      constructor
      · rintro ⟨hB, h1, h2⟩
        by_cases heq : (xy.1 : ℤ) + 2 * (xy.2 : ℤ) = N
        · exact Or.inr ⟨hB, heq, h2⟩
        · exact Or.inl ⟨hB, by omega, h2⟩
      · rintro (⟨hB, h1, h2⟩ | ⟨hB, h1, h2⟩) <;> exact ⟨hB, by omega, h2⟩
    · rw [Finset.disjoint_left]
      intro xy h1 h2
      simp only [Finset.mem_filter, Q, E] at h1 h2
      omega
  have hLHS : wGSp4 N M = (B.filter P).card := by
    unfold wGSp4
    rw [if_neg (by omega), Finset.product_eq_sprod]
  have hQ : wGSp4 (N - 1) M = (B.filter Q).card := by
    by_cases hN0 : N = 0
    · subst hN0
      unfold wGSp4
      rw [if_pos (by omega)]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro xy _
      simp only [Q]
      omega
    · unfold wGSp4
      rw [if_neg (by omega), Finset.product_eq_sprod]
      congr 1
      ext xy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, B, Q]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, by omega⟩, h3, h4⟩
      · rintro ⟨⟨h1, _⟩, h3, h4⟩; exact ⟨⟨h1, by omega⟩, h3, h4⟩
  have hE : (B.filter E).card =
      ((Finset.range ((N / 2).toNat + 1)).filter (fun y : ℕ => N - M ≤ (y : ℤ))).card := by
    symm
    refine Finset.card_bij (fun y _ => ((N - 2 * (y : ℤ)).toNat, y)) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product, B, E] at hy ⊢
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · intro y1 _ y2 _ h
      exact congrArg Prod.snd h
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, B, E] at hxy
      refine ⟨xy.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · ext
        · dsimp; omega
        · rfl
  rw [hLHS, hpart, hQ, hE]

private lemma wGSp4_diff_gt (N M : ℤ) (hM : 0 ≤ M) (hMN : M < N) (hhi : N ≤ 2 * M + 2) :
    (wGSp4 N M : ℤ) - (wGSp4 (N - 1) M : ℤ) = N / 2 - (N - M - 1) := by
  have hN : 0 ≤ N := by omega
  have hstep := wGSp4_step_card N M hN hM
  have hset : (Finset.range ((N / 2).toNat + 1)).filter (fun y : ℕ => N - M ≤ (y : ℤ)) =
      Finset.Ico (N - M).toNat ((N / 2).toNat + 1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hstep, hset, Nat.card_Ico]
  omega

private lemma wGSp4_diff_le (N M : ℤ) (hN : 0 ≤ N) (hNM : N ≤ M) :
    (wGSp4 N M : ℤ) - (wGSp4 (N - 1) M : ℤ) = N / 2 + 1 := by
  have hM : 0 ≤ M := le_trans hN hNM
  have hstep := wGSp4_step_card N M hN hM
  have hset : (Finset.range ((N / 2).toNat + 1)).filter (fun y : ℕ => N - M ≤ (y : ℤ)) =
      Finset.range ((N / 2).toNat + 1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hstep, hset, Finset.card_range]
  omega

private lemma wVer_diff_eq (lam mu : Wt) (hpar : (lam.1 - mu.1 + lam.2 - mu.2) % 2 = 0) :
    wVer lam mu - wVer lam (mu + alpha) =
      (wGSp4 (coeffN lam mu) (coeffM lam mu) : ℤ) -
      (wGSp4 (coeffN lam mu - 1) (coeffM lam mu) : ℤ) := by
  unfold wVer coeffN coeffM alpha
  simp only [Prod.fst_add, Prod.snd_add]
  have hpar2 : (lam.1 - (mu.1 + 1) + lam.2 - (mu.2 + -1)) % 2 = 0 := by omega
  rw [if_pos hpar, if_pos hpar2]
  have hM : (lam.1 - (mu.1 + 1) + (lam.2 - (mu.2 + -1))) / 2 =
      (lam.1 - mu.1 + (lam.2 - mu.2)) / 2 := by
    congr 1; omega
  have hN : lam.1 - (mu.1 + 1) = lam.1 - mu.1 - 1 := by omega
  rw [hM, hN]

private lemma wGSp4_eq_zero_of_neg_N (N M : ℤ) (hN : N < 0) : wGSp4 N M = 0 := by
  unfold wGSp4; rw [if_pos (Or.inl hN)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_11271.main := by
  refine ⟨inC0_iff, weights_formulas, wGSp4_eq_sum_min, wGSp4_eq_sum_half,
    wGSp4_diff_gt, wGSp4_diff_le, ?_⟩
  intro p a b hC0
  have hbounds := (inC0_iff p a b).mp hC0
  obtain ⟨hl1, hl2, hl1', hl2', hmu2, _⟩ := weights_formulas p a b
  have hlam2 : wVer (lam2 p (a, b)) (a, b) - wVer (lam2 p (a, b)) ((a, b) + alpha) =
      (p + b - a - 1) / 2 - b := by
    rw [hl2, wVer_diff_eq (p + b - 1, p - a - 3) (a, b) (by omega)]
    unfold coeffN coeffM
    dsimp
    have hM : (p + b - 1 - a + (p - a - 3 - b)) / 2 = p - a - 2 := by omega
    have hN : p + b - 1 - a = p + b - a - 1 := by omega
    rw [hM, hN, wGSp4_diff_gt (p + b - a - 1) (p - a - 2) (by omega) (by omega) (by omega)]
    omega
  have hlam1 : wVer (lam1 p (a, b)) (a, b) - wVer (lam1 p (a, b)) ((a, b) + alpha) =
      (p - a - b - 3) / 2 + 1 := by
    rw [hl1, wVer_diff_eq (p - b - 3, p - a - 3) (a, b) (by omega)]
    unfold coeffN coeffM
    dsimp
    have hM : (p - b - 3 - a + (p - a - 3 - b)) / 2 = p - a - b - 3 := by omega
    have hN : p - b - 3 - a = p - a - b - 3 := by omega
    rw [hM, hN, wGSp4_diff_le (p - a - b - 3) (p - a - b - 3) (by omega) le_rfl]
  have hlam1' : wVer (lam1' p (a, b)) (a, b) - wVer (lam1' p (a, b)) ((a, b) + alpha) =
      if 2 * a ≤ p - 4 then (p - 2 * a - 4) / 2 + 1 else 0 := by
    rw [hl1', wVer_diff_eq (p - a - 4, p - b - 2) (a, b) (by omega)]
    unfold coeffN coeffM
    dsimp
    have hM : (p - a - 4 - a + (p - b - 2 - b)) / 2 = p - a - b - 3 := by omega
    have hN : p - a - 4 - a = p - 2 * a - 4 := by omega
    rw [hM, hN]
    split_ifs with h
    · exact wGSp4_diff_le (p - 2 * a - 4) (p - a - b - 3) (by omega) (by omega)
    · rw [wGSp4_eq_zero_of_neg_N _ _ (by omega), wGSp4_eq_zero_of_neg_N _ _ (by omega)]
      simp
  have hlam2' : wVer (lam2' p (a, b)) (a, b) - wVer (lam2' p (a, b)) ((a, b) + alpha) =
      if 2 * a ≤ p - 4 then (p - 2 * a - 4) / 2 + 1 else 0 := by
    rw [hl2', wVer_diff_eq (p - a - 4, p + b) (a, b) (by omega)]
    unfold coeffN coeffM
    dsimp
    have hM : (p - a - 4 - a + (p + b - b)) / 2 = p - a - 2 := by omega
    have hN : p - a - 4 - a = p - 2 * a - 4 := by omega
    rw [hM, hN]
    split_ifs with h
    · exact wGSp4_diff_le (p - 2 * a - 4) (p - a - 2) (by omega) (by omega)
    · rw [wGSp4_eq_zero_of_neg_N _ _ (by omega), wGSp4_eq_zero_of_neg_N _ _ (by omega)]
      simp
  have hprime_eq : wVer (lam2' p (a, b)) (a, b) - wVer (lam2' p (a, b)) ((a, b) + alpha) =
      wVer (lam1' p (a, b)) (a, b) - wVer (lam1' p (a, b)) ((a, b) + alpha) := by
    rw [hlam2', hlam1']
  have hmu2_vals : wVer (mu2 p (a, b)) (a, b) = 1 ∧ wVer (mu2 p (a, b)) ((a, b) + alpha) = 1 := by
    rw [hmu2]
    constructor
    · unfold wVer coeffN coeffM
      rw [if_pos (by dsimp; omega)]
      have hM : (p + b - 1 - a + (a - p + 1 - b)) / 2 = 0 := by omega
      have hN : p + b - 1 - a = p + b - a - 1 := by omega
      rw [hM, hN]
      have h := wGSp4_eq_sum_min (p + b - a - 1) 0 le_rfl (by omega)
      simp at h
      omega
    · unfold wVer coeffN coeffM alpha
      simp only [Prod.fst_add, Prod.snd_add]
      rw [if_pos (by omega)]
      have hM : (p + b - 1 - (a + 1) + (a - p + 1 - (b + -1))) / 2 = 0 := by omega
      have hN : p + b - 1 - (a + 1) = p + b - a - 2 := by omega
      rw [hM, hN]
      have h := wGSp4_eq_sum_min (p + b - a - 2) 0 le_rfl (by omega)
      simp at h
      omega
  have hfinal : wL2Lam0 p (a, b) - wL2Lam0Alpha p (a, b) = 1 := by
    unfold wL2Lam0 wL2Lam0Alpha
    omega
  exact ⟨hlam2, hlam1, hlam1', hlam2', hprime_eq, hmu2_vals, hfinal⟩
