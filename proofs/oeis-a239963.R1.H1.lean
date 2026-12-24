import OMAReductions.R_oeis_a239963_R1

namespace OMA239963H1Aux

/-- `p` has a prime factor `q ≤ 53` with `q < p`. -/
def smallDiv (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].any
    (fun q => decide (q < p) && p % q == 0)

/-- `g ^ (p - 1) ≡ 1 (mod p)`, and `g ^ d ≢ 1` for each proper divisor `d` of `p - 1`, reached as
`d = e` or `d = (p - 1) / e` with `e ≤ 55`. -/
def full (g p : ℕ) : Bool :=
  g ^ (p - 1) % p == 1 &&
    (List.range 56).all (fun e => !(decide (0 < e) && (p - 1) % e == 0) ||
      ((!decide (e < p - 1) || g ^ e % p != 1) &&
        (!decide ((p - 1) / e < p - 1) || g ^ ((p - 1) / e) % p != 1)))

/-- Some triangular number `k * (k + 1) / 2` with `0 < k < 19` is below `p` and passes `full`. -/
def anyTri (p : ℕ) : Bool :=
  (List.range 19).any
    (fun k => decide (0 < k) && decide (k * (k + 1) / 2 < p) && full (k * (k + 1) / 2) p)

theorem table :
    (List.range 3001).all (fun p => decide (p ≤ 3) || smallDiv p || anyTri p) = true := by
  decide +kernel

theorem smallDiv_spec (p : ℕ) (h : smallDiv p = true) : ∃ q, 2 ≤ q ∧ q < p ∧ p % q = 0 := by
  unfold smallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨q, hq, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  exact ⟨q, by omega, h.1, h.2⟩

theorem full_spec (g p : ℕ) (h : full g p = true) (hp : 2 ≤ p) (hp' : p ≤ 3001) :
    g ^ (p - 1) % p = 1 ∧ ∀ d, 0 < d → d < p - 1 → (p - 1) % d = 0 → g ^ d % p ≠ 1 := by
  unfold full at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun d hd0 hdn hdm => ?_⟩
  have chk := fun e (he : e < 56) => h.2 e (List.mem_range.2 he)
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_eq_false_iff_ne] at chk
  rcases Nat.lt_or_ge d 56 with hd | hd
  · rcases chk d hd with (h0 | h0) | ⟨h1, -⟩
    · omega
    · exact absurd hdm h0
    · rcases h1 with h1 | h1
      · omega
      · exact h1
  · have hdvd : d ∣ p - 1 := Nat.dvd_of_mod_eq_zero hdm
    have hmul : (p - 1) / d * d = p - 1 := Nat.div_mul_cancel hdvd
    have hepos : 0 < (p - 1) / d := Nat.div_pos (by omega) hd0
    have hele : (p - 1) / d < 56 := by
      have := Nat.mul_le_mul_left ((p - 1) / d) hd
      omega
    have hback : (p - 1) / ((p - 1) / d) = d := Nat.div_div_self hdvd (by omega)
    rcases chk ((p - 1) / d) hele with (h0 | h0) | ⟨-, h2⟩
    · omega
    · exact absurd (Nat.mod_eq_zero_of_dvd (Nat.div_dvd_of_dvd hdvd)) h0
    · rw [hback] at h2
      rcases h2 with h2 | h2
      · omega
      · exact h2

theorem anyTri_spec (p : ℕ) (h : anyTri p = true) :
    ∃ k, 0 < k ∧ k * (k + 1) / 2 < p ∧ full (k * (k + 1) / 2) p = true := by
  unfold anyTri at h
  rw [List.any_eq_true] at h
  obtain ⟨k, -, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨k, h.1.1, h.1.2, h.2⟩

end OMA239963H1Aux

open OMA239963H1Aux in
theorem OMA.solution : OMA.R_oeis_a239963_R1.H1 := by
  intro p hp h3 h3000
  have hp1 : 1 < p := hp.one_lt
  have hrow := List.all_eq_true.1 table p (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hrow
  rcases hrow with (h0 | hd) | ht
  · omega
  · exfalso
    obtain ⟨q, hq2, hqp, hmod⟩ := smallDiv_spec p hd
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · obtain ⟨k, hk, hlt, hf⟩ := anyTri_spec p ht
    refine ⟨k, hk, hlt, ?_⟩
    obtain ⟨hfer, hdiv⟩ := full_spec _ p hf (by omega) (by omega)
    have key : ∀ n : ℕ, (n : ZMod p) = 1 ↔ n % p = 1 := by
      intro n
      rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
        ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)]
    unfold OMA.S_oeis_a239963.IsPrimitiveRootMod
    have hx : ((k * (k + 1) / 2 : ℕ) : ZMod p) ^ (p - 1) = 1 := by
      rw [← Nat.cast_pow]
      exact (key _).2 hfer
    have hdvd := orderOf_dvd_of_pow_eq_one hx
    have hpos : 0 < orderOf ((k * (k + 1) / 2 : ℕ) : ZMod p) :=
      Nat.pos_of_dvd_of_pos hdvd (by omega)
    by_contra hne
    have hlt' := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    have h1 := pow_orderOf_eq_one ((k * (k + 1) / 2 : ℕ) : ZMod p)
    rw [← Nat.cast_pow, key] at h1
    exact hdiv _ hpos hlt' (Nat.mod_eq_zero_of_dvd hdvd) h1
