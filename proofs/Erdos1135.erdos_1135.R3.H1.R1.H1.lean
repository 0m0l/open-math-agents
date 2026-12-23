-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)

import OMAReductions.R_Erdos1135_erdos_1135_R3_H1_R1

/-! A bounded accelerated search certifies descent in each required residue class. -/

private def T (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def elim12 : List ℕ := [287, 347, 367, 423, 507, 575, 583, 735, 815, 923, 975, 999]
private def surv64 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

private lemma elim12_cert : ∀ r ∈ elim12, T^[10] r < r ∧ T^[10] (1024 + r) ≤ 1024 + T^[10] r := by decide

private def scanT (fuel n cur : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 => let nxt := T cur; if nxt < n then true else scanT f n nxt

set_option maxRecDepth 10000 in
private lemma small_cert : ∀ n ∈ List.range 1000, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 1024 ∈ surv64 → scanT 90 n n = true := by decide

private lemma scanT_sound : ∀ fuel n cur, scanT fuel n cur = true → ∃ i, T^[i] cur < n := by
  intro fuel
  induction fuel with
  | zero => simp [scanT]
  | succ fuel ih =>
    intro n cur h
    simp only [scanT] at h
    split_ifs at h with hlt
    · exact ⟨1, by simpa [Function.iterate_succ_apply'] using hlt⟩
    · obtain ⟨i, hi⟩ := ih n (T cur) h
      refine ⟨i + 1, ?_⟩
      simpa [Function.iterate_succ_apply] using hi

private lemma elim12_descent (n : ℕ) (hn : n % 1024 ∈ elim12) : ∃ k, CollatzConjecture.collatzStep^[k] n < n := by
  let r := n % 1024
  let q := n / 1024
  have heq : n = 1024 * q + r := by dsimp [q, r]; omega
  obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R3.residue_affine T (fun _ => rfl) 10 r
  obtain ⟨hr, hr2⟩ := elim12_cert r hn
  have hpow : 2 ^ 10 = 1024 := by norm_num
  have hcoeff : a ≤ 1024 := by
    have h := ha 1
    rw [hpow] at h
    have hone : T^[10] (1024 + r) = a + T^[10] r := by
      simpa [hpow] using ha 1
    rw [hone] at hr2
    omega
  have hq : T^[10] (1024 * q + r) = a * q + T^[10] r := by
    simpa [hpow] using ha q
  have hdrop : T^[10] n < n := by
    rw [heq, hq]
    nlinarith
  obtain ⟨k, hk⟩ := OMA.R_Erdos1135_erdos_1135_R3.accelerated_iterate T (fun _ => rfl) n 10
  exact ⟨k, by rw [hk]; exact hdrop⟩


private lemma small_descent (n : ℕ) (hn1 : 1 < n) (hn1000 : n < 1000) (hcond : n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ)) (hs : n % 1024 ∈ surv64) : ∃ k, CollatzConjecture.collatzStep^[k] n < n := by
  have hrange : n ∈ List.range 1000 := by simp [List.mem_range]; omega
  have hsnd := scanT_sound 90 n n (small_cert n hrange hn1 hcond hs)
  obtain ⟨i, hi⟩ := hsnd
  obtain ⟨k, hk⟩ := OMA.R_Erdos1135_erdos_1135_R3.accelerated_iterate T (fun _ => rfl) n i
  exact ⟨k, by rw [hk]; exact hi⟩

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R3_H1_R1.H1 := by
  constructor
  · intro n hn
    exact elim12_descent n hn
  · intro n hn1 hn1000 hcond hs
    exact small_descent n hn1 hn1000 hcond hs
