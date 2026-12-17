import OMAReductions.R_oeis_a068235_R1

private def checkComposites (start : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (1 < d && d < start && start % d == 0) && checkComposites (start + 1) ds

private lemma checkComposites_sound (start : ℕ) (ds : List ℕ)
    (h : checkComposites start ds = true) :
    ∀ k < ds.length, ¬ Nat.Prime (start + k) := by
  induction ds generalizing start with
  | nil => intro k hk; simp at hk
  | cons d ds ih =>
    simp only [checkComposites, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hd1, hds⟩, hmod⟩, hrest⟩
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      intro hp
      have hdvd : d ∣ start := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    | succ k' =>
      have hk' : k' < ds.length := by simpa using hk
      have := ih (start + 1) hrest k' hk'
      rwa [show start + 1 + k' = start + (k' + 1) by omega] at this

private lemma count_prime_step {p q : ℕ} (hp : Nat.Prime p) (ds : List ℕ)
    (hlen : p + 1 + ds.length = q) (hchk : checkComposites (p + 1) ds = true) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have h1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ, if_pos hp]
  have hgap := checkComposites_sound (p + 1) ds hchk
  suffices h : ∀ d, d ≤ ds.length → Nat.count Nat.Prime (p + 1 + d) = Nat.count Nat.Prime (p + 1) by
    have h2 := h ds.length le_rfl
    rw [hlen] at h2
    omega
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show p + 1 + (d + 1) = (p + 1 + d) + 1 by omega, Nat.count_succ,
        if_neg (hgap d (by omega)), ih (by omega), Nat.add_zero]

theorem OMA.solution : OMA.R_oeis_a068235_R1.H1 := by
  have hp0 : Nat.Prime 260339 := by norm_num
  have hp1 : Nat.Prime 260363 := by norm_num
  have hp2 : Nat.Prime 260387 := by norm_num
  have hp3 : Nat.Prime 260399 := by norm_num
  have hp4 : Nat.Prime 260411 := by norm_num
  have hc1 : Nat.count Nat.Prime 260363 = Nat.count Nat.Prime 260339 + 1 :=
    count_prime_step hp0
      [2, 257, 2, 3, 2, 5, 2, 139, 2, 3, 2, 7, 2, 167, 2, 3, 2, 19, 2, 11, 2, 3, 2]
      rfl rfl
  have hc2 : Nat.count Nat.Prime 260387 = Nat.count Nat.Prime 260363 + 1 :=
    count_prime_step hp1
      [2, 5, 2, 3, 2, 31, 2, 83, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 23, 2, 3, 2]
      rfl rfl
  have hc3 : Nat.count Nat.Prime 260399 = Nat.count Nat.Prime 260387 + 1 :=
    count_prime_step hp2
      [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2]
      rfl rfl
  have hc4 : Nat.count Nat.Prime 260411 = Nat.count Nat.Prime 260399 + 1 :=
    count_prime_step hp3
      [2, 109, 2, 3, 2, 5, 2, 7, 2, 3, 2]
      rfl rfl
  intro n _ hn5
  refine ⟨Nat.count Nat.Prime 260339, ?_⟩
  intro j hj
  have hj5 : j < 5 := lt_of_lt_of_le hj hn5
  interval_cases j
  · rw [Nat.add_zero, Nat.nth_count hp0]
  · rw [← hc1, Nat.nth_count hp1]
  · have h : Nat.count Nat.Prime 260339 + 2 = Nat.count Nat.Prime 260387 := by omega
    rw [h, Nat.nth_count hp2]
  · have h : Nat.count Nat.Prime 260339 + 3 = Nat.count Nat.Prime 260399 := by omega
    rw [h, Nat.nth_count hp3]
  · have h : Nat.count Nat.Prime 260339 + 4 = Nat.count Nat.Prime 260411 := by omega
    rw [h, Nat.nth_count hp4]
