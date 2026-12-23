import OMAReductions.R_oeis_a283806_R1

private theorem residue {L q : ℕ} (period : 2^L ≡ 1 [MOD q]) (i : ℕ) :
    2^i ≡ 2^(i%L) [MOD q] := by
  have v := (period.pow (i/L)).mul_left (2^(i%L))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at v
  exact v

private theorem below {p L : ℕ} (pos : 0 < L) (div : p ∣ 2^L-1) :
    p < 2^L := by
  have large := Nat.pow_lt_pow_right (by decide : 1 < 2) pos
  rw [pow_zero] at large
  have := Nat.le_of_dvd (by omega : 0 < 2^L-1) div
  omega

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_oeis_a283806_R1.H2 := by
  intro L p j pos prime dvd small cover B
  let e := j+L*(B+L+2)
  have size : B+L+2 ≤ e := by
    have := Nat.mul_le_mul_right (B+L+2) pos
    dsimp [e]
    omega
  have shift : e ≡ j [MOD L] := by simp [Nat.ModEq, e]
  have even : 2 ∣ 2^e := dvd_pow_self _ (by omega)
  have odd : p ≠ 2 := by
    rintro rfl
    have := dvd_pow_self 2 pos.ne'
    have h : 0 < 2^L := by positivity
    omega
  have parity : Odd (p+2^e) := (prime.odd_of_ne_two odd).add_even (even_iff_two_dvd.mpr even)
  have upper := below pos dvd
  have lower := Nat.pow_lt_pow_right (by decide : 1 < 2) (show L < e by omega)
  have pp := prime.pos
  have all (i : ℕ) : ∃ q : ℕ, q.Prime ∧ q ∣ 2^L-1 ∧ p+2^e ≡ 2^i [MOD q] := by
    obtain ⟨q, pr, div, hit⟩ := cover _ (Nat.mod_lt i pos)
    have period := ((Nat.modEq_iff_dvd' (by apply Nat.succ_le_of_lt; positivity : 1 ≤ 2^L)).mpr div).symm
    have h := residue period e
    have em : e%L=j := Eq.trans shift (Nat.mod_eq_of_lt small)
    rw [em] at h
    exact ⟨q, pr, div, (h.add_left p).trans (hit.trans (residue period i).symm)⟩
  have riesel (k : ℕ) : ∃ q : ℕ, q.Prime ∧ q < 2^L ∧ q ∣ (p+2^e)*2^k-1 := by
    have kl : k ≤ L*k := by simpa using Nat.mul_le_mul_right k pos
    obtain ⟨q, pr, div, hit⟩ := all (L*k-k)
    have period := ((Nat.modEq_iff_dvd' (by apply Nat.succ_le_of_lt; positivity : 1 ≤ 2^L)).mpr div).symm
    have m := hit.mul_right (2^k)
    rw [← pow_add, Nat.sub_add_cancel kl, pow_mul] at m
    have h : (p+2^e)*2^k ≡ 1 [MOD q] := m.trans (by simpa using period.pow k)
    exact ⟨q, pr, below pos div, (Nat.modEq_iff_dvd' (by apply Nat.succ_le_of_lt; positivity)).mp h.symm⟩
  refine ⟨e, by omega, shift, ⟨parity, e, ⟨by omega, by simpa using prime⟩, ?_⟩, parity, ?_, ?_⟩
  · rintro i ⟨less, pr⟩
    rcases lt_trichotomy i e with lt|eq|gt
    · obtain ⟨q, hq, div, h⟩ := all i
      have qsmall := below pos div
      have eq := (Nat.prime_dvd_prime_iff_eq hq pr).mp ((Nat.modEq_iff_dvd' less.le).mp h.symm)
      have half := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ e by omega)
      have half' := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+1 ≤ e by omega)
      rw [pow_succ] at half half'
      omega
    · exact eq
    · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1 ≤ i by omega)
      rw [pow_succ] at h
      omega
  · intro k _ h
    obtain ⟨q, pr, bound, div⟩ := riesel k
    have := (Nat.prime_dvd_prime_iff_eq pr h).mp div
    have m : p+2^e ≤ (p+2^e)*2^k := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  · refine ⟨(Finset.range (2^L)).filter Nat.Prime, fun q h => (Finset.mem_filter.mp h).2, ?_⟩
    intro k _
    obtain ⟨q, pr, bound, div⟩ := riesel k
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound, pr⟩, div⟩
