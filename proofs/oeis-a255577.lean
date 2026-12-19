import OMAStatements.S_oeis_a255577
import Mathlib

open OMA.S_oeis_a255577

lemma T {s D : ℕ} (hs : 0 < s) (hl : s < 10 ^ D) (h2 : 2 ^ D ∣ s) (h5 : ¬ 5 ∣ s) : IsTerm s := by
  have hD : D ≠ 0 := by rintro rfl; omega
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 5).pow D D)).1
    ⟨(Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right h2 _)).trans (Nat.modEq_zero_iff_dvd.2 h2).symm,
      by simpa using (Nat.ModEq.pow_totient ((Nat.prime_five.coprime_iff_not_dvd.2 h5).symm.pow_right D)).mul_right s⟩
  rw [← mul_pow] at hm
  refine ⟨hs, Nat.not_coprime_of_dvd_of_dvd (by norm_num) ((dvd_pow_self 2 hD).trans h2) (by norm_num),
    (5 ^ D).totient + 1, Nat.succ_lt_succ (Nat.totient_pos.2 (by positivity)), ?_⟩
  rw [pow_succ]
  exact Eq.trans (hm.of_dvd (Nat.pow_dvd_pow 10 ((Nat.digits_length_le_iff (by decide) s).2 hl)))
    (Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by decide)))

lemma B (n : ℕ) : 2 * 2 ^ (n + 2) < 10 ^ (n + 1) := by
  have := Nat.pow_le_pow_left (by norm_num : 2 ≤ 10) n
  have := n.one_le_two_pow
  simp only [pow_succ]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a255577.main := by
  intro x y hx hy hxy hg
  have H : ∀ s D, 0 < s ∧ s < 10 ^ D ∧ 2 ^ D ∣ s ∧ ¬ 5 ∣ s → s < y → s ≤ x :=
    fun s D h hs => not_lt.1 fun h' => hg s h' hs (T h.1 h.2.1 h.2.2.1 h.2.2.2)
  have := hx.1
  by_cases hs : y ≤ 10
  · rw [Nat.clog_eq_one (by omega) hs]
    have := H 4 1 (by decide)
    have := H 8 1 (by decide)
    omega
  obtain ⟨n, hn⟩ : ∃ n, Nat.clog 10 y = n + 2 :=
    ⟨_, (Nat.sub_add_cancel ((Nat.lt_clog_iff_pow_lt (by decide)).2 (by omega) : 1 < _)).symm⟩
  have h1 := Nat.pow_lt_of_lt_clog (show n + 1 < Nat.clog 10 y by omega)
  have h2 := hn ▸ Nat.le_pow_clog (by decide : 1 < 10) y
  have K : ∀ c, 0 < c → 2 ^ (n + 2) * c < y → ¬ 5 ∣ c → 2 ^ (n + 2) * c ≤ x :=
    fun c h0 hc h5 => H _ _ ⟨Nat.mul_pos (by positivity) h0, hc.trans_le h2, dvd_mul_right _ _,
      mt ((by decide : Nat.Coprime 5 2).pow_right _).dvd_of_dvd_mul_left h5⟩ hc
  have hr := Nat.mod_lt (y - 1) (show 0 < 2 ^ (n + 2) by positivity)
  have hq := Nat.mod_add_div (y - 1) (2 ^ (n + 2))
  have := B n
  generalize (y - 1) / 2 ^ (n + 2) = q at *
  have := Nat.lt_of_mul_lt_mul_left (a := 2 ^ (n + 2)) (b := 1) (c := q) (by omega)
  rw [hn, pow_succ]
  by_cases h5 : 5 ∣ q
  · have := K (q - 1) (by omega) (by rw [Nat.mul_sub_one]; omega) (by omega)
    rw [Nat.mul_sub_one] at this
    omega
  · have := K q (by omega) (by omega) h5
    omega
