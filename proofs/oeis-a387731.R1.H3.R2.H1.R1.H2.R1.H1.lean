import OMAReductions.R_oeis_a387731_R1_H3_R2_H1_R1_H2_R1

open OMA.S_oeis_a387731

-- Check the two gcd conditions before traversing the history.
private def allowed (l : List ℕ) (p q k : ℕ) : Bool :=
  decide (0 < k ∧ Nat.gcd k p = 1 ∧ 1 < Nat.gcd k q ∧ k ∉ l)

private theorem allowed_iff (l : List ℕ) (p q k : ℕ) :
    allowed l p q k = true ↔ ok l p q k := by
  simp only [allowed, decide_eq_true_eq, ok]
  tauto

private def gap (l : List ℕ) (p q a : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => !(allowed l p q (a+d)) && gap l p q a d

private theorem gap_sound {l : List ℕ} {p q a d : ℕ}
    (h : gap l p q a d = true) (x : ℕ) (hl : a ≤ x) (hu : x < a+d) : ¬ ok l p q x := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [gap,Bool.and_eq_true] at h
    by_cases e : x = a+d
    · subst x
      rw [← allowed_iff]
      intro ha
      simp [ha] at h
    · exact ih h.2 (by omega)

private def valid (l : List ℕ) (p q k : ℕ) : Bool :=
  allowed l p q k &&
    if k < p then gap l p q (k+1) (p-(k+1))
    else decide (p < k) && gap l p q 0 p && gap l p q (p+1) (k-(p+1))

private theorem valid_next (p q k : ℕ) (t : List ℕ)
    (h : valid (p :: q :: t) p q k = true) :
    OMA.S_oeis_a387731.next (p :: q :: t) = k := by
  classical
  rw [valid, Bool.and_eq_true, allowed_iff] at h
  obtain ⟨hok, hg⟩ := h
  rw [OMA.S_oeis_a387731.next]
  by_cases hk : k < p
  · rw [if_pos hk] at hg
    split
    · apply (Finset.max'_eq_iff _ _ _).mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hok⟩, ?_⟩
      intro b hb
      obtain ⟨hbp, hbo⟩ := Finset.mem_filter.mp hb
      have hlt := Finset.mem_range.mp hbp
      by_contra hgt
      exact gap_sound hg b (by omega) (by omega) hbo
    · rename_i hn
      exact (hn ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hok⟩⟩).elim
  · rw [if_neg hk,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hg
    obtain ⟨⟨hp,hlo⟩,hhi⟩ := hg
    split
    · rename_i hn
      obtain ⟨b,hb⟩ := hn
      obtain ⟨hbp,hbo⟩ := Finset.mem_filter.mp hb
      have hlt := Finset.mem_range.mp hbp
      exact (gap_sound hlo b (by omega) (by omega) hbo).elim
    · have hmin : IsLeast {x : ℕ | p < x ∧ ok (p :: q :: t) p q x} k := by
        refine ⟨⟨hp,hok⟩, ?_⟩
        intro b hb
        obtain ⟨hbp,hbo⟩ := hb
        by_contra hgt
        exact gap_sound hhi b (by omega) (by omega) hbo
      exact hmin.csInf_eq

private def cert : List ℕ → ℕ → List ℕ → Bool
  | [], _, _ => true
  | k :: xs, m, p :: q :: t =>
    decide (k % 2 = (m+4) % 2) && valid (p :: q :: t) p q k &&
      cert xs (m+1) (k :: p :: q :: t)
  | _ :: _, _, _ => false

private theorem sound (xs : List ℕ) (m n : ℕ) (h : cert xs m (hist m) = true)
    (hl : m+3 < n) (hu : n ≤ m+3+xs.length) : a n % 2 = n % 2 := by
  induction xs generalizing m with
  | nil => simp at hu; omega
  | cons k xs ih =>
    rw [List.length_cons] at hu
    cases he : hist m with
    | nil => rw [he] at h; cases h
    | cons p rest =>
      cases rest with
      | nil => rw [he] at h; cases h
      | cons q t =>
        rw [he, cert, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        have hh : hist (m+1) = k :: p :: q :: t := by
          rw [hist, he, valid_next _ _ _ _ h.1.2]
        by_cases eq : n = m+4
        · rw [a, if_neg (by omega), show n - 3 = m+1 by omega, hh]
          change k % 2 = n % 2
          rw [eq]
          exact h.1.1
        · apply ih (m+1) _ (by omega) (by omega)
          rw [hh]
          exact h.2

private def terms : List ℕ :=
  [4,9,8,15,14,5,6,25,24,35,34,21,20,7,10,49,48,77,76,63,
   62,57,56,51,50,39,38,33,32,27,26,45,44,65,64,55,54,11,12,121,
   120,143,142,117,116,111,110,93,92,87,86,81,80,69,68,23,22,115,114,85,
   84,17,16,119,118,105,104,99,98,75,74,95,94,19,18,133,132,91,90,13,
   28,169,168,221,220,153,152,147,146,141,140,129,128,123,122,41,40,287,286,259,
   258,245,244,235,234,215,214,205,204,185,184,175,174,161,160,189,188,183,182,177,
   176,171,170,159,158,135,134,125,124,145,144,29,30,203,202,217,216,155,154,31,
   36,341,340,319,318,275,274,265,264,53,52,371,370,357,356,351,350,339,338,333,
   332,327,326,321,320,309,308,303,302,297,296,291,290,279,278,273,272,267,266,261,
   260,249,248,243,242,237,236,231,230,219,218,213,212,207,206,201,200,67,66,335,
   334,325,324,305,304,295,294,59,58,413,412,399,398,393,392,387,386,381,380,369,
   368,363,362,345,344,315,314,301,300,43,42,473,472,451,450,407,406,253,252,209,
   208,187,186,289,288,323,322,285,284,255,254,225,224,195,194,165,164,355,354,71,
   70,639,638,633,632,627,626,621,620,609,608,603,602,597,596,591,590,579,578,573,
   572,567,566,561,560,549,548,543,542,537,536,531,530,519,518,513,512]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
private theorem certified : cert terms 0 [3,2,1] = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a387731_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro n hl hu _
  by_cases hn : n ≤ 3
  · rw [a,if_pos hn]
  · have hs : terms.length = 297 := by decide +kernel
    exact sound terms 0 n certified (by omega) (by omega)
