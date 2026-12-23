import OMAReductions.R_oeis_a390107_R1

/-! A bounded certificate of coprimality using the absence of carries in Kummer's theorem. -/

private def witnesses : Array (Array ℕ) := #[
  #[1, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 2, 2, 2, 3, 2, 2],
  #[4, 2, 2, 2, 2, 2, 10, 3, 2, 3, 2, 2, 4, 5, 2, 2, 2, 3, 4, 2, 4, 3, 6, 2, 4],
  #[2, 2, 3, 2, 2, 2, 2, 4, 4, 2, 2, 6, 2, 2, 3, 2, 3, 4, 2, 2, 3, 8, 4, 4, 2],
  #[2, 3, 2, 2, 4, 3, 2, 9, 2, 2, 2, 2, 4, 4, 2, 2, 6, 3, 4, 3, 2, 2, 4, 2, 2],
  #[2, 2, 2, 6, 3, 2, 3, 6, 4, 10, 3, 2, 3, 2, 2, 4, 2, 4, 3, 2, 2, 2, 3, 6, 3],
  #[2, 2, 4, 2, 4, 4, 2, 3, 4, 2, 2, 3, 2, 2, 2, 2, 2, 3, 6, 2, 10, 2, 6, 4, 8],
  #[2, 6, 2, 2, 3, 2, 2, 4, 2, 12, 4, 6, 3, 2, 5, 2, 2, 6, 2, 4, 6, 2, 4, 2, 2],
  #[2, 2, 4, 6, 2, 2, 2, 3, 2, 4, 6, 2, 6, 2, 2, 3, 2, 3, 4, 2, 6, 7, 8, 2, 4],
  #[2, 8, 3, 2, 2, 4, 2, 4, 3, 2, 2, 10, 5, 4, 3, 2, 2, 6, 5, 2, 2, 2, 4, 4, 2],
  #[4, 7, 24, 2, 12, 2, 2, 3, 2, 4, 4, 3, 6, 4, 2, 3, 6, 3, 2, 2, 2, 3, 6, 2, 2],
  #[3, 2, 2, 2, 2, 4, 3, 6, 2, 10, 2, 2, 3, 6, 2, 4, 2, 4, 6, 8, 2, 2, 3, 2, 3],
  #[12, 3, 4, 2, 2, 3, 2, 4, 6, 2, 2, 3, 6, 2, 12, 3, 6, 3, 2, 3, 4, 2, 6, 4, 2],
  #[2, 10, 3, 2, 4, 6, 2, 4, 2, 2, 3, 6, 2, 6, 2, 2, 7, 2, 4, 4, 2, 2, 3, 2, 2],
  #[4, 2, 2, 2, 2, 2, 6, 3, 6, 3, 6, 2, 4, 2, 8, 3, 2, 3, 4, 2, 2, 3, 6, 2, 4],
  #[2, 8, 4, 2, 2, 6, 3, 4, 4, 2, 3, 18, 3, 2, 2, 18, 2, 6, 2, 2, 4, 2, 3, 4, 3],
  #[2, 3, 2, 2, 12, 2, 6, 6, 12, 2, 6, 2, 4, 4, 2, 2, 6, 8, 2, 4, 2, 6, 6, 2, 4],
  #[3, 6, 4, 4, 2, 2, 2, 8, 2, 4, 2, 2, 3, 2, 2, 28, 3, 4, 3, 2, 2, 10, 5, 4, 4],
  #[6, 2, 4, 2, 2, 3, 2, 3, 4, 3, 4, 6, 18, 2, 10, 2, 2, 3, 2, 2, 6, 2, 4, 6, 8],
  #[2, 6, 2, 2, 5, 2, 3, 30, 6, 2, 3, 6, 4, 2, 2, 4, 3, 6, 2, 4, 2, 8, 4, 2, 3],
  #[4, 2, 10, 4, 8, 2, 6, 3, 2, 3, 2, 3, 4, 2, 2, 2, 2, 3, 4, 3, 2, 2, 14, 2, 4],
  #[3, 2, 3, 6, 2, 10, 2, 4, 3, 2, 2, 6, 11, 2, 2, 2, 2, 4, 3, 2, 4, 2, 3, 10, 2],
  #[2, 3, 6, 4, 24, 2, 2, 3, 8, 2, 4, 3, 8, 4, 12, 2, 2, 3, 2, 3, 2, 2, 10, 2, 2],
  #[4, 2, 3, 4, 2, 4, 3, 6, 2, 4, 2, 2, 5, 2, 2, 6, 3, 4, 4, 8, 3, 6, 5, 4, 3],
  #[2, 2, 4, 6, 10, 3, 2, 3, 4, 3, 2, 3, 14, 6, 4, 2, 6, 3, 2, 3, 4, 2, 4, 4, 8],
  #[2, 6, 5, 2, 4, 6, 2, 4, 2, 2, 3, 2, 3, 4, 2, 2, 3, 8, 2, 4, 2, 6, 3, 6, 2],
  #[18, 3, 2, 6, 2, 4, 10, 6, 6, 7, 6, 5, 4, 2, 2, 6, 2, 4, 12, 2, 2, 6, 8, 2, 10],
  #[2, 2, 3, 2, 4, 4, 6, 6, 4, 2, 2, 6, 3, 2, 3, 2, 3, 6, 3, 4, 3, 6, 3, 4, 5],
  #[6, 3, 8, 4, 4, 2, 8, 4, 2, 2, 4, 2, 2, 4, 2, 2, 10, 3, 6, 3, 2, 2, 4, 5, 2],
  #[3, 18, 4, 6, 2, 6, 7, 6, 4, 4, 3, 2, 3, 2, 2, 4, 2, 8, 15, 2, 3, 6, 8, 2, 4],
  #[2, 2, 4, 9, 2, 2, 8, 3, 2, 3, 2, 3, 6, 2, 4, 2, 2, 4, 2, 2, 10, 2, 6, 6, 2],
  #[2, 6, 5, 2, 3, 2, 3, 10, 6, 4, 3, 2, 2, 10, 3, 2, 6, 6, 6, 10, 3, 2, 4, 6, 2],
  #[6, 2, 4, 4, 2, 3, 16, 3, 2, 4, 2, 2, 6, 2, 2, 3, 2, 3, 6, 3, 4, 3, 6, 2, 4],
  #[2, 10, 4, 2, 2, 4, 2, 4, 7, 2, 2, 2, 3, 2, 4, 8, 2, 6, 2, 8, 7, 8, 3, 4, 3],
  #[4, 6, 2, 2, 10, 6, 2, 3, 2, 2, 6, 8, 4, 4, 2, 2, 12, 5, 4, 13, 8, 2, 4, 2, 2],
  #[3, 2, 3, 4, 2, 2, 12, 8, 4, 22, 2, 2, 3, 2, 3, 2, 2, 4, 3, 12, 2, 6, 3, 2, 9],
  #[2, 2, 4, 5, 2, 6, 18, 3, 4, 2, 4, 3, 6, 2, 4, 3, 2, 3, 2, 2, 4, 3, 8, 4, 8],
  #[2, 6, 3, 4, 2, 2, 3, 4, 2, 4, 2, 2, 4, 4, 15, 2, 3, 6, 4, 4, 5, 2, 3, 2, 2],
  #[4, 2, 4, 6, 8, 2, 6, 3, 2, 3, 2, 2, 6, 2, 2, 4, 6, 3, 6, 2, 4, 10, 6, 4, 4],
  #[2, 10, 3, 2, 5, 4, 2, 4, 4, 2, 5, 16, 3, 4, 9, 2, 2, 16, 5, 4, 4, 2, 3, 6, 2],
  #[2, 3, 8, 2, 4, 3, 10, 4, 12, 2, 4, 2, 6, 7, 2, 3, 2, 3, 2, 4, 2, 2, 4, 2, 2]
]

private def witness (n : ℕ) : ℕ :=
  (witnesses[(n - 1) / 25]!)[(n - 1) % 25]!

private def carryFree (base top bottom : ℕ) : Bool :=
  if base ≤ 1 then true else
    (List.range 25).all fun i =>
      let power := base ^ (i + 1)
      decide (bottom % power + (top - bottom) % power < power)

private def verifies (n : ℕ) : Bool :=
  let m := witness n
  let top := m * n ^ 2
  let bottom := m * n
  let modulus := m * (n - 1) + 1
  decide (0 < m ∧ m ^ 2 ≤ 3 * n + 4 ∧ top < 2 ^ 26 ∧ modulus < 160 ^ 2) &&
    (List.range 160).all fun d =>
      if 0 < d ∧ d ∣ modulus then
        carryFree d top bottom && carryFree (modulus / d) top bottom
      else true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem verifyBlocks (block : ℕ) (hb : block < 40) :
    ∀ offset : Fin 25, verifies (block * 25 + offset.val + 1) = true := by
  interval_cases block <;> decide +kernel

private lemma verified (n : ℕ) (hn : 0 < n) (hnmax : n ≤ 1000) : verifies n = true := by
  have h := verifyBlocks ((n - 1) / 25) (by omega) ⟨(n - 1) % 25, by omega⟩
  change verifies ((n - 1) / 25 * 25 + (n - 1) % 25 + 1) = true at h
  rwa [show (n - 1) / 25 * 25 + (n - 1) % 25 + 1 = n by omega] at h

private lemma not_dvd_choose {p top bottom : ℕ} (hp : p.Prime) (hb : bottom ≤ top)
    (hpos : 0 < top) (ht : top < 2 ^ 26) (hc : carryFree p top bottom = true) :
    ¬ p ∣ top.choose bottom := by
  have hlog : Nat.log p top < 26 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt hpos.ne').mpr
      (ht.trans_le (Nat.pow_le_pow_left hp.two_le 26))
  have hzero : (top.choose bottom).factorization p = 0 := by
    rw [Nat.factorization_choose hp hb hlog, Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    unfold carryFree at hc
    rw [if_neg (not_le.mpr hp.one_lt)] at hc
    have noCarry := List.all_eq_true.mp hc (i - 1) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hi'.1, decide_eq_true_eq] at noCarry
    exact not_le.mpr noCarry
  intro h
  have hpow := hp.factorization_pos_of_dvd (Nat.choose_pos hb).ne' h
  omega

theorem OMA.solution : OMA.R_oeis_a390107_R1.H1 := by
  intro n hn hnmax
  let m := witness n
  let top := m * n ^ 2
  let bottom := m * n
  let modulus := m * (n - 1) + 1
  have h := verified n hn hnmax
  unfold verifies at h
  change (decide (0 < m ∧ m ^ 2 ≤ 3 * n + 4 ∧ top < 2 ^ 26 ∧ modulus < 160 ^ 2) &&
    (List.range 160).all (fun d => if 0 < d ∧ d ∣ modulus then
      carryFree d top bottom && carryFree (modulus / d) top bottom else true)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hm, bound, htop, hmodulus⟩, checks⟩ := h
  have small_divisor (d : ℕ) (hd : d < 160) (hpos : 0 < d) (hdvd : d ∣ modulus) :
      carryFree d top bottom = true ∧ carryFree (modulus / d) top bottom = true := by
    have hcheck := checks d (List.mem_range.mpr hd)
    simpa only [if_pos (And.intro hpos hdvd), Bool.and_eq_true] using hcheck
  refine ⟨m, hm, bound, ?_⟩
  change modulus.Coprime (top.choose bottom)
  apply Nat.coprime_of_dvd
  intro p hp hdvd
  have hbot : bottom ≤ top := Nat.mul_le_mul_left m (Nat.le_self_pow (by decide) n)
  apply not_dvd_choose hp hbot (Nat.mul_pos hm (pow_pos hn 2)) htop
  by_cases hsmall : p < 160
  · exact (small_divisor p hsmall hp.pos hdvd).1
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    by_contra! hnq
    have hz : q = 0 := by omega
    simp [modulus, hz] at hq
  have hqlt : q < 160 := by
    by_contra! hqge
    have hbig : 160 * 160 ≤ p * q := Nat.mul_le_mul (by omega) hqge
    omega
  have hdiv : q ∣ modulus := ⟨p, by simpa only [Nat.mul_comm] using hq⟩
  have hquot : modulus / q = p := by rw [hq, Nat.mul_div_cancel p hqpos]
  simpa only [hquot] using (small_divisor q hqlt hqpos hdiv).2
