import OMAReductions.R_oeis_a069567_R1
import Mathlib

private lemma digits_three_ones_perm {a t : ℕ} (ha : 0 < a) (hat : a < t) :
    (Nat.digits 10 (1 + 10 ^ a + 10 ^ t)).Perm
      (1 :: 1 :: 1 :: List.replicate (t - 2) 0) := by
  have hone : Nat.digits 10 1 = [1] := Nat.digits_of_lt _ _ (by decide) (by decide)
  have hmid : Nat.digits 10 (1 + 10 ^ a) = [1] ++ List.replicate (a - 1) 0 ++ [1] := by
    have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := a - 1)
      (m := 1) (n := 1) (by decide) (by decide)
    rw [hone] at h
    simpa [show 1 + (a - 1) = a by omega] using h.symm
  have hlen : (Nat.digits 10 (1 + 10 ^ a)).length = a + 1 := by
    rw [hmid]
    simp
    omega
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := t - a - 1)
    (m := 1) (n := 1 + 10 ^ a) (by decide) (by decide)
  rw [hlen, hone, show a + 1 + (t - a - 1) = t by omega, mul_one, hmid] at h
  rw [← h, List.perm_iff_count]
  intro c
  by_cases h0 : c = 0
  · subst c
    simp [List.count_append]
    omega
  · by_cases h1 : c = 1
    · subst c
      simp [List.count_append, List.count_replicate]
    · simp [List.count_append, List.count_replicate, Ne.symm h0, Ne.symm h1]

private lemma exists_shift_of_card_lt_prime {p : ℕ} (hp : p.Prime) (B : Finset ℕ)
    (hB : B.card < p) : ∃ x : ℕ, ¬ p ∣ ∏ b ∈ B, (x + b) := by
  let : NeZero p := NeZero.of_pos hp.pos
  let forbidden := B.image (fun b : ℕ => -(b : ZMod p))
  have hforbidden : forbidden.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact Finset.card_image_le.trans_lt hB
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hforbidden
  refine ⟨x.val, ?_⟩
  rw [hp.prime.dvd_finsetProd_iff]
  rintro ⟨b, hb, hdiv⟩
  have hadd := (ZMod.natCast_eq_zero_iff (x.val + b) p).mpr hdiv
  rw [Nat.cast_add, ZMod.natCast_zmod_val] at hadd
  exact hx (Finset.mem_image.mpr ⟨b, hb, (eq_neg_of_add_eq_zero_left hadd).symm⟩)

theorem OMA.solution : OMA.R_oeis_a069567_R1.H2 := by
  intro K
  -- The units and leading digits are fixed, and the middle 1 moves in steps of K!.
  let m := K.factorial
  let t := m * (K + 1)
  let f (i : ℕ) := 1 + 10 ^ (m * (i + 1)) + 10 ^ t
  let B := (Finset.range K).image f
  have hm : 0 < m := Nat.factorial_pos K
  have hf_injective : Function.Injective f := by
    intro i j hij
    change 1 + 10 ^ (m * (i + 1)) + 10 ^ t = 1 + 10 ^ (m * (j + 1)) + 10 ^ t at hij
    have hpows := add_left_cancel (add_right_cancel hij)
    have hexps := Nat.pow_right_injective (by decide : 2 ≤ 10) hpows
    exact Nat.succ.inj (Nat.mul_left_cancel hm hexps)
  have hBcard : B.card = K :=
    (Finset.card_image_of_injective _ hf_injective).trans (Finset.card_range K)
  let digits := 1 :: 1 :: 1 :: List.replicate (t - 2) (0 : ℕ)
  have hdigits {b : ℕ} (hb : b ∈ B) : (Nat.digits 10 b).Perm digits := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact digits_three_ones_perm (Nat.mul_pos hm (Nat.succ_pos i))
      (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ (Finset.mem_range.mp hi)) hm)
  have hcop : Nat.Coprime 10 (∏ b ∈ B, b) := by
    rw [Nat.coprime_prod_right_iff]
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    have hten (j : ℕ) : 10 ^ (m * (j + 1)) ≡ 0 [MOD 10] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (Nat.mul_pos hm (Nat.succ_pos j)).ne')
    have hmod : f i ≡ 1 [MOD 10] := ((hten i).add_left 1).add (hten K)
    exact (Nat.coprime_of_mul_modEq_one 1 (by simpa only [mul_one] using hmod)).symm
  refine ⟨digits.length, B, hBcard.ge, fun b hb => (hdigits hb).length_eq,
    fun b hb b' hb' => (hdigits hb).trans (hdigits hb').symm, hcop.pow_left _, ?_⟩
  intro p hp
  by_cases hpK : p ≤ K
  · by_cases hp10 : p ∣ 10
    · exact ⟨0, by
        simpa only [zero_add] using
          hp.coprime_iff_not_dvd.mp (hcop.of_dvd_left hp10)⟩
    · have hpow : 10 ^ m ≡ 1 [MOD p] := by
        obtain ⟨q, hq⟩ := Nat.dvd_factorial (show 0 < p - 1 by have := hp.one_lt; omega)
          (show p - 1 ≤ K by omega)
        have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hp10).symm
        rw [Nat.totient_prime hp] at h
        rw [show m = (p - 1) * q from hq, pow_mul]
        simpa only [one_pow] using h.pow q
      have hpower (j : ℕ) : 10 ^ (m * j) ≡ 1 [MOD p] := by
        rw [pow_mul]
        simpa only [one_pow] using hpow.pow j
      refine ⟨1, ?_⟩
      rw [hp.prime.dvd_finsetProd_iff]
      rintro ⟨b, hb, hdiv⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      have hmod : 1 + f i ≡ 4 [MOD p] :=
        (((hpower (i + 1)).add_left 1).add (hpower (K + 1))).add_left 1
      have hp4 : p ∣ (2 : ℕ) ^ 2 := (hmod.dvd_iff dvd_rfl).mp hdiv
      exact hp10 ((hp.dvd_of_dvd_pow hp4).trans (by decide))
  · exact exists_shift_of_card_lt_prime hp B (hBcard.trans_lt (lt_of_not_ge hpK))
