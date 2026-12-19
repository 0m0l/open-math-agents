import OMAStatements.S_oeis_a387319

/- Kenneth J. Scheller's A387319. The composite witnesses are those of the
first proof, PR #12521 (statement #12495). Equality of the fractions forces
the multiplier to divide twice the input, which settles the prime case. -/
open OMA.S_oeis_a387319

private lemma scaled {k j w : ℕ} (hj : 0 < j) (h : 2*k = j*w) :
    fracVal k (3*j) = ((w % 3 : ℕ) : ℚ) / 3 := by
  unfold fracVal
  rw [h, Nat.mul_comm 3 j, Nat.mul_mod_mul_left]
  push_cast
  exact mul_div_mul_left _ _ (by exact_mod_cast hj.ne')

private lemma witness {k j w : ℕ} (hj : 2 ≤ j) (hle : 3*j ≤ k)
    (h : 2*k = j*w) (hr : w % 3 = 2*k % 3) : InSeq k :=
  ⟨j, hj, hle, by rw [scaled (by omega) h, hr]; rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a387319.main := by
  constructor
  · intro k hk hn h4 h8 h10 h25
    by_cases h3 : 3 ∣ k
    · have : k ≠ 3 := fun e => hn (e ▸ Nat.prime_three)
      exact witness (j := 2) (w := k) (by decide) (by omega) rfl (by omega)
    by_cases h2 : 2 ∣ k
    · obtain ⟨b, rfl⟩ := h2
      have : b ≠ 1 := by rintro rfl; exact hn Nat.prime_two
      exact witness (j := 4) (w := b) (by decide) (by omega) (by omega) (by omega)
    let q := k.minFac
    let b := k / q
    have hq := Nat.minFac_prime (by omega : k ≠ 1)
    have hqb : q ≤ b := Nat.minFac_le_div (by omega) hn
    have eqn : q*b = k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
    have nd (d : ℕ) (hd : ¬ d ∣ k) : ¬ d ∣ q :=
      fun h => hd (eqn ▸ dvd_mul_of_dvd_left h b)
    have hodd := nd 2 h2
    have hres := nd 3 h3
    have hq2 : 2 ≤ q := hq.two_le
    have hb : 6 ≤ b := by
      by_contra! h
      have : q = 5 ∧ b = 5 := by omega
      rw [this.1, this.2] at eqn
      omega
    have use_factor (j w : ℕ) (hj : 2 ≤ j) (hle : 3*j ≤ k)
        (he : 2*k = j*w) (hr : j%3 = 1) : InSeq k := by
      apply witness hj hle he
      rw [he, Nat.mul_mod, hr, one_mul, Nat.mod_mod]
    by_cases h : q % 3 = 1
    · exact use_factor q (2*b) hq2 (by rw [← eqn]; nlinarith)
        (by rw [← eqn]; ring) h
    · exact use_factor (2*q) b (by omega) (by rw [← eqn]; nlinarith)
        (by rw [← eqn]; ring) (by omega)
  · rintro p hp ⟨j, hj, hle, he⟩
    unfold fracVal at he
    have e : 2*p % (3*j) = j * (2*p % 3) := by
      field_simp at he
      push_cast at he
      exact_mod_cast (show ((2*p % (3*j) : ℕ) : ℚ) = j * ((2*p % 3 : ℕ) : ℚ) by
        linarith)
    have hd : j ∣ 2*p := by
      rw [← Nat.div_add_mod (2*p) (3*j), e]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_right _ _)
    have hc : Nat.Coprime j p := (hp.coprime_iff_not_dvd.mpr
      (fun h => by have := Nat.le_of_dvd (by omega : 0 < j) h; omega)).symm
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_mul_right hd)
    obtain rfl : j = 2 := by omega
    have h3 : 3 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
