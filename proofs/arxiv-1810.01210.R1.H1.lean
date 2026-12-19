import OMAReductions.R_arxiv_1810_01210_R1

-- Step arxiv-1810.01210.R1.H1: Existence of infinite squarefree ternary word (Thue 1906)
-- Proved via overlap-freeness of the Thue-Morse sequence and consecutive-1 gaps.
-- Credit: @PhantasticUniverse

namespace Arxiv181001210H1

open OMA.S_arxiv_1810_01210

/-! ### 1. Thue-Morse sequence and its recurrence -/

private def tm (n : ℕ) : Bool :=
  if h : n = 0 then false
  else if n % 2 = 0 then tm (n / 2)
  else !(tm (n / 2))

private lemma tm_zero : tm 0 = false := by
  unfold tm; simp

private lemma tm_even (n : ℕ) : tm (2 * n) = tm n := by
  cases n with
  | zero => simp [tm_zero]
  | succ n =>
    conv_lhs => unfold tm
    have h1 : 2 * (n + 1) ≠ 0 := by omega
    have h2 : 2 * (n + 1) % 2 = 0 := by omega
    have h3 : 2 * (n + 1) / 2 = n + 1 := by omega
    simp [h1, h2, h3]

private lemma tm_odd (n : ℕ) : tm (2 * n + 1) = !(tm n) := by
  conv_lhs => unfold tm
  have h1 : 2 * n + 1 ≠ 0 := by omega
  have h2 : (2 * n + 1) % 2 ≠ 0 := by omega
  have h3 : (2 * n + 1) / 2 = n := by omega
  simp [h1, h2, h3]

private lemma tm_ne_succ_of_even {n : ℕ} (heven : n % 2 = 0) : tm n ≠ tm (n + 1) := by
  have hk : n = 2 * (n / 2) := by omega
  rw [hk, tm_even, tm_odd]
  cases tm (n / 2) <;> decide

private lemma tm_odd_of_eq_succ {n : ℕ} (h : tm n = tm (n + 1)) : n % 2 = 1 := by
  by_contra hne
  have heven : n % 2 = 0 := by omega
  exact tm_ne_succ_of_even heven h

private lemma tm_no_triple (i : ℕ) : ¬ (tm i = tm (i + 1) ∧ tm (i + 1) = tm (i + 2)) := by
  rintro ⟨h1, h2⟩
  have ho1 : i % 2 = 1 := tm_odd_of_eq_succ h1
  have ho2 : (i + 1) % 2 = 1 := tm_odd_of_eq_succ h2
  omega

/-! ### 2. Overlap-freeness of Thue-Morse -/

private lemma tm_overlap_free :
    ∀ t : ℕ, 1 ≤ t → ∀ i : ℕ, ¬ ∀ j ≤ t, tm (i + j) = tm (i + j + t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht i hov
    by_cases hev : t % 2 = 0
    · -- Even `t = 2 * s`: halve the overlap
      let s := t / 2
      have hs1 : 1 ≤ s := by omega
      have hst : s < t := by omega
      have ht2 : t = 2 * s := by omega
      by_cases hiev : i % 2 = 0
      · let m := i / 2
        have him : i = 2 * m := by omega
        apply ih s hst hs1 m
        intro r hr
        have h := hov (2 * r) (by omega)
        have h2 : i + 2 * r + t = 2 * (m + r + s) := by omega
        have h1 : i + 2 * r = 2 * (m + r) := by omega
        rw [h2, h1, tm_even, tm_even] at h
        exact h
      · let m := i / 2
        have him : i = 2 * m + 1 := by omega
        apply ih s hst hs1 m
        intro r hr
        have h := hov (2 * r) (by omega)
        have h2 : i + 2 * r + t = 2 * (m + r + s) + 1 := by omega
        have h1 : i + 2 * r = 2 * (m + r) + 1 := by omega
        rw [h2, h1, tm_odd, tm_odd] at h
        exact Bool.not_inj h
    · -- Odd `t`: consecutive positions in `[i, i + t]` must strictly alternate!
      have htodd : t % 2 = 1 := by omega
      have halt : ∀ j < t, tm (i + j + 1) = !(tm (i + j)) := by
        intro j hj
        by_contra hne
        have heq : tm (i + j) = tm (i + j + 1) := by
          cases h1 : tm (i + j) <;> cases h2 : tm (i + j + 1) <;> simp_all
        have h1 := hov j (by omega)
        have h2 := hov (j + 1) (by omega)
        have heq' : tm (i + j + t) = tm (i + j + t + 1) := by
          rw [show i + (j + 1) = i + j + 1 by omega, show i + j + 1 + t = i + j + t + 1 by omega] at h2
          rw [← h1, heq, h2]
        have ho1 : (i + j) % 2 = 1 := tm_odd_of_eq_succ heq
        have ho2 : (i + j + t) % 2 = 1 := tm_odd_of_eq_succ heq'
        omega
      have hpat : ∀ j ≤ t, tm (i + j) = if j % 2 = 0 then tm i else !(tm i) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj
          have hstep := halt j (by omega)
          have hprev := ihj (by omega)
          rw [show i + (j + 1) = i + j + 1 by omega, hstep, hprev]
          by_cases hje : j % 2 = 0
          · have : (j + 1) % 2 ≠ 0 := by omega
            simp [hje, this]
          · have : (j + 1) % 2 = 0 := by omega
            simp [hje, this]
      have ht_val := hpat t le_rfl
      have h0_val := hov 0 (by omega)
      simp only [add_zero] at h0_val
      have hne0 : t % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at ht_val
      rw [← h0_val] at ht_val
      cases h : tm i <;> simp [h] at ht_val

/-! ### 3. Enumerating `true` positions of `tm` and extracting a squarefree ternary word -/

private def pos : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let p := pos n
    if tm (p + 1) then p + 1
    else if tm (p + 2) then p + 2
    else p + 3

private lemma tm_pos (n : ℕ) : tm (pos n) = true := by
  induction n with
  | zero =>
    show tm 1 = true
    have := tm_odd 0
    simpa [tm_zero] using this
  | succ n _ =>
    unfold pos
    dsimp only
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · by_contra h3
      have hf1 : tm (pos n + 1) = false := by cases h : tm (pos n + 1) <;> simp_all
      have hf2 : tm (pos n + 2) = false := by cases h : tm (pos n + 2) <;> simp_all
      have hf3 : tm (pos n + 3) = false := by cases h : tm (pos n + 3) <;> simp_all
      exact tm_no_triple (pos n + 1) ⟨by rw [hf1, hf2], by rw [hf2, hf3]⟩

private lemma pos_step_bounds (n : ℕ) :
    pos n + 1 ≤ pos (n + 1) ∧ pos (n + 1) ≤ pos n + 3 := by
  change pos n + 1 ≤ (if tm (pos n + 1) then pos n + 1 else if tm (pos n + 2) then pos n + 2 else pos n + 3) ∧
    (if tm (pos n + 1) then pos n + 1 else if tm (pos n + 2) then pos n + 2 else pos n + 3) ≤ pos n + 3
  split_ifs <;> omega

private lemma pos_strictMono : StrictMono pos :=
  strictMono_nat_of_lt_succ fun n => by have := (pos_step_bounds n).1; omega

private lemma tm_false_between (n k : ℕ) (h1 : pos n < k) (h2 : k < pos (n + 1)) :
    tm k = false := by
  unfold pos at h2; dsimp only at h2
  split_ifs at h2 with ht1 ht2
  · omega
  · have : k = pos n + 1 := by omega
    subst this; cases h : tm (pos n + 1) <;> simp_all
  · have hcases : k = pos n + 1 ∨ k = pos n + 2 := by omega
    rcases hcases with rfl | rfl
    · cases h : tm (pos n + 1) <;> simp_all
    · cases h : tm (pos n + 2) <;> simp_all

private lemma tm_true_iff_exists_pos (i t r : ℕ) (hlo : pos i ≤ r) (hhi : r ≤ pos (i + t)) :
    tm r = true ↔ ∃ j ≤ t, pos (i + j) = r := by
  constructor
  · intro htr
    induction t with
    | zero =>
      simp only [add_zero] at hhi ⊢
      exact ⟨0, le_rfl, by simp only [add_zero]; omega⟩
    | succ t ih =>
      by_cases hr : r ≤ pos (i + t)
      · obtain ⟨j, hj, heq⟩ := ih hr
        exact ⟨j, by omega, heq⟩
      · by_cases heq : r = pos (i + (t + 1))
        · exact ⟨t + 1, le_rfl, heq.symm⟩
        · exfalso
          have hbetween := tm_false_between (i + t) r (by omega)
            (by rw [show i + t + 1 = i + (t + 1) by omega]; omega)
          rw [hbetween] at htr; exact Bool.false_ne_true htr
  · rintro ⟨j, _, rfl⟩
    exact tm_pos (i + j)

private def thueTernary (n : ℕ) : Fin 3 :=
  ⟨pos (n + 1) - pos n - 1, by have := pos_step_bounds n; omega⟩

private lemma thueTernary_squarefree (i t : ℕ) (ht : 1 ≤ t) :
    ¬ ∀ j ∈ Finset.range t, thueTernary (i + j) = thueTernary (i + (j + t)) := by
  intro hsq
  have hdiff : ∀ j < t, pos (i + j + 1) - pos (i + j) = pos (i + t + j + 1) - pos (i + t + j) := by
    intro j hj
    have h := hsq j (Finset.mem_range.mpr hj)
    have hv := congrArg Fin.val h
    simp only [thueTernary] at hv
    have hb1 := pos_step_bounds (i + j)
    have hb2 := pos_step_bounds (i + (j + t))
    rw [show i + t + j = i + (j + t) by omega, show i + (j + t) + 1 = i + (j + t) + 1 by rfl]
    omega
  let L := pos (i + t) - pos i
  have hL_pos : 1 ≤ L := by
    have hlt := pos_strictMono (show i < i + t by omega)
    omega
  have hshift : ∀ j ≤ t, pos (i + t + j) = pos (i + j) + L := by
    intro j
    induction j with
    | zero =>
      intro _
      have hle : pos i ≤ pos (i + t) := pos_strictMono.monotone (by omega)
      simp only [add_zero, L]; omega
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hd := hdiff j (by omega)
      have hb1 := pos_step_bounds (i + j)
      have hb2 := pos_step_bounds (i + t + j)
      rw [show i + t + (j + 1) = i + t + j + 1 by omega,
          show i + (j + 1) = i + j + 1 by omega]
      omega
  apply tm_overlap_free L hL_pos (pos i)
  intro r hr
  have hlo1 : pos i ≤ pos i + r := by omega
  have hhi1 : pos i + r ≤ pos (i + t) := by
    have hle : pos i ≤ pos (i + t) := pos_strictMono.monotone (by omega)
    omega
  have hlo2 : pos (i + t) ≤ pos i + r + L := by
    have hle : pos i ≤ pos (i + t) := pos_strictMono.monotone (by omega)
    omega
  have hhi2 : pos i + r + L ≤ pos (i + t + t) := by
    have hs := hshift t le_rfl
    omega
  have hiff : tm (pos i + r) = true ↔ tm (pos i + r + L) = true := by
    rw [tm_true_iff_exists_pos i t (pos i + r) hlo1 hhi1,
        tm_true_iff_exists_pos (i + t) t (pos i + r + L) hlo2 hhi2]
    constructor
    · rintro ⟨j, hj, heq⟩
      exact ⟨j, hj, by rw [hshift j hj, heq]⟩
    · rintro ⟨j, hj, heq⟩
      exact ⟨j, hj, by rw [hshift j hj] at heq; omega⟩
  cases h1 : tm (pos i + r) <;> cases h2 : tm (pos i + r + L) <;> simp_all

private theorem solve_H1 : OMA.R_arxiv_1810_01210_R1.H1 := by
  intro n _
  refine ⟨thueTernary, ?_⟩
  intro d hd i _ t ht _ hrep
  have hd1 : d = 1 := by
    rw [Finset.mem_Icc] at hd; omega
  subst hd1
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  apply thueTernary_squarefree i t ht1
  intro j hj
  simpa using hrep j hj

end Arxiv181001210H1

theorem OMA.solution : OMA.R_arxiv_1810_01210_R1.H1 :=
  Arxiv181001210H1.solve_H1
