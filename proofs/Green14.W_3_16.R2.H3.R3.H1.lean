import OMAReductions.R_Green14_W_3_16_R2_H3_R3

-- Credit: @vavo

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3.H1 := by
  intro c h
  have triple (a b d : Nat) (ab : a < b) (mid : a+d = b+b) (hd : d < 238) :
      ¬ (c a = true ∧ c b = true ∧ c d = true) := by
    rintro ⟨ha,hb,hd'⟩
    apply h a (b-a) (by omega) (by omega)
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl
    · simpa using ha
    · rwa [show a+1*(b-a) = b by omega]
    · rwa [show a+2*(b-a) = d by omega]
  by_contra bad
  have first (i : Nat) (hi : i < 8)
      (earlier : ∀ j < i, c (110+j) ≠ c (127-j))
      (same : c (110+i) = c (127-i)) : 6 ≤ i ∧ c (110+i) = true := by
    by_contra hn
    exact bad ⟨i,hi,same,earlier,fun hc => by by_contra! hge; exact hn ⟨hge,hc⟩⟩
  have early (j : Nat) (hj : j < 6) : c (110+j) ≠ c (127-j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro e
      exact (Nat.not_le.mpr hj) (first j (by omega) (fun k hk => ih k hk (by omega)) e).1
  have six : c 116 = c 121 → c 116 = true := fun e => (first 6 (by decide) early e).2
  have seven : c 116 ≠ c 121 → c 117 = c 120 → c 117 = true := by
    intro ne eq
    refine (first 7 (by decide) ?_ eq).2
    intro j hj
    by_cases e : j = 6
    · subst j; exact ne
    exact early j (by omega)
  have e0 : c 110 ≠ c 127 := early 0 (by decide)
  have e1 : c 111 ≠ c 126 := early 1 (by decide)
  have e2 : c 112 ≠ c 125 := early 2 (by decide)
  have e3 : c 113 ≠ c 124 := early 3 (by decide)
  have e4 : c 114 ≠ c 123 := early 4 (by decide)
  have e5 : c 115 ≠ c 122 := early 5 (by decide)
  have t0 := triple 115 116 117 (by decide) (by decide) (by decide)
  have t1 := triple 120 121 122 (by decide) (by decide) (by decide)
  have t2 := triple 113 117 121 (by decide) (by decide) (by decide)
  have t3 := triple 116 120 124 (by decide) (by decide) (by decide)
  have t4 := triple 110 115 120 (by decide) (by decide) (by decide)
  have t5 := triple 111 116 121 (by decide) (by decide) (by decide)
  have t6 := triple 116 121 126 (by decide) (by decide) (by decide)
  have t7 := triple 117 122 127 (by decide) (by decide) (by decide)
  have t8 := triple 110 116 122 (by decide) (by decide) (by decide)
  have t9 := triple 115 121 127 (by decide) (by decide) (by decide)
  have t10 := triple 110 117 124 (by decide) (by decide) (by decide)
  have t11 := triple 113 120 127 (by decide) (by decide) (by decide)
  clear early first bad triple h
  grind (splits := 30) only
