import OMAReductions.R_oeis_a334138_R1
import Mathlib

namespace Disc24Rep

lemma one_sq_zmod3 : IsSquare ((1 : ℕ) : ZMod 3) := ⟨1, by decide⟩

lemma two_not_sq_zmod3 : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by
  rintro ⟨r, hr⟩
  have key : ∀ t : ZMod 3, ((2 : ℕ) : ZMod 3) ≠ t * t := by decide
  exact key r hr

/-- `-6` is a square modulo every prime `p` with `p % 24 ∈ {1, 5, 7, 11}`. -/
lemma neg_six_isSquare (p : ℕ) [hpf : Fact p.Prime]
    (h : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11) :
    IsSquare (-6 : ZMod p) := by
  have hp := hpf.out
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h1)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h1
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h1)
  have hm2ne : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2ne
  have hsq2 : IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3 :=
    ZMod.exists_sq_eq_neg_two_iff hp2
  have hcast3 : ((3 : ℕ) : ZMod p) = (3 : ZMod p) := by norm_num
  have hmod3 : ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  have sq1 : IsSquare ((1 : ℕ) : ZMod 3) := one_sq_zmod3
  have nsq2 : ¬ IsSquare ((2 : ℕ) : ZMod 3) := two_not_sq_zmod3
  have hsix : (-6 : ZMod p) = (-2) * 3 := by ring
  have both_non : ¬ IsSquare (-2 : ZMod p) → ¬ IsSquare (3 : ZMod p) →
      IsSquare (-6 : ZMod p) := by
    intro n2 n3
    have e2 : (-2 : ZMod p) ^ (p / 2) = -1 := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one p hm2ne with e | e
      · exact absurd ((ZMod.euler_criterion p hm2ne).mpr e) n2
      · exact e
    have e3 : (3 : ZMod p) ^ (p / 2) = -1 := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one p h3ne with e | e
      · exact absurd ((ZMod.euler_criterion p h3ne).mpr e) n3
      · exact e
    have h6ne : (-6 : ZMod p) ≠ 0 := by
      rw [hsix]; exact mul_ne_zero hm2ne h3ne
    apply (ZMod.euler_criterion p h6ne).mpr
    rw [hsix, mul_pow, e2, e3]
    norm_num
  rcases h with h | h | h | h
  · have s2 : IsSquare (-2 : ZMod p) := hsq2.mpr (Or.inl (by omega))
    have s3 : IsSquare (3 : ZMod p) := by
      have key : IsSquare ((3 : ℕ) : ZMod p) ↔ IsSquare ((p : ℕ) : ZMod 3) :=
        ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by norm_num)
      rw [← hcast3, key, hmod3]
      rw [show p % 3 = 1 by omega]
      exact sq1
    rw [hsix]; exact s2.mul s3
  · have n2 : ¬ IsSquare (-2 : ZMod p) := by
      rw [hsq2]; omega
    have n3 : ¬ IsSquare (3 : ZMod p) := by
      have key : IsSquare ((3 : ℕ) : ZMod p) ↔ IsSquare ((p : ℕ) : ZMod 3) :=
        ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by norm_num)
      rw [← hcast3, key, hmod3]
      rw [show p % 3 = 2 by omega]
      exact nsq2
    exact both_non n2 n3
  · have n2 : ¬ IsSquare (-2 : ZMod p) := by
      rw [hsq2]; omega
    have n3 : ¬ IsSquare (3 : ZMod p) := by
      have key : IsSquare ((3 : ℕ) : ZMod p) ↔ ¬ IsSquare ((p : ℕ) : ZMod 3) :=
        ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by norm_num) (by omega)
      rw [← hcast3, key, hmod3]
      rw [show p % 3 = 1 by omega]
      exact fun h' => h' sq1
    exact both_non n2 n3
  · have s2 : IsSquare (-2 : ZMod p) := hsq2.mpr (Or.inr (by omega))
    have s3 : IsSquare (3 : ZMod p) := by
      have key : IsSquare ((3 : ℕ) : ZMod p) ↔ ¬ IsSquare ((p : ℕ) : ZMod 3) :=
        ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by norm_num) (by omega)
      rw [← hcast3, key, hmod3]
      rw [show p % 3 = 2 by omega]
      exact nsq2
    rw [hsix]; exact s2.mul s3

/-- Thue-type step: a nonzero pair `(u, v)` with `p ∣ u^2 + 6 v^2` and `u^2 + 6 v^2 < 7 p`. -/
lemma small_pair (p : ℕ) (hp : p.Prime) (r : ZMod p) (hr : (-6 : ZMod p) = r * r) :
    ∃ u v : ℤ, 0 < u ^ 2 + 6 * v ^ 2 ∧ u ^ 2 + 6 * v ^ 2 < 7 * (p : ℤ) ∧
      (p : ℤ) ∣ u ^ 2 + 6 * v ^ 2 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set m := Nat.sqrt p with hm
  have hmm : m * m ≤ p := Nat.sqrt_le p
  have hlt : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
  have hne : m * m ≠ p := by
    intro he
    rcases hp.eq_one_or_self_of_dvd m ⟨m, he.symm⟩ with h1 | h1
    · rw [h1] at he; exact hp.one_lt.ne' (by omega)
    · have h2 := hp.two_le
      rw [h1] at he
      nlinarith
  have hmlt : m * m < p := lt_of_le_of_ne hmm hne
  let s : Finset (ℕ × ℕ) := (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))
  let f : ℕ × ℕ → ZMod p := fun q => (q.1 : ZMod p) + r * (q.2 : ZMod p)
  have hcard : (Finset.univ : Finset (ZMod p)).card < s.card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    exact hlt
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f)
      (fun a _ => Finset.mem_univ (f a))
  obtain ⟨a1, b1⟩ := x
  obtain ⟨a2, b2⟩ := y
  simp only [s, Finset.mem_product, Finset.mem_range] at hx hy
  dsimp only [f] at hfxy
  refine ⟨(a1 : ℤ) - a2, (b1 : ℤ) - b2, ?_, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    have hu2 : ((a1 : ℤ) - a2) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((a1 : ℤ) - a2), sq_nonneg ((b1 : ℤ) - b2)]
    have hv2 : ((b1 : ℤ) - b2) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((a1 : ℤ) - a2), sq_nonneg ((b1 : ℤ) - b2)]
    have hu : (a1 : ℤ) - a2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hu2
    have hv : (b1 : ℤ) - b2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hv2
    apply hxy
    have ha : a1 = a2 := by omega
    have hb : b1 = b2 := by omega
    rw [ha, hb]
  · have hu1 : -(m : ℤ) ≤ (a1 : ℤ) - a2 := by omega
    have hu2 : (a1 : ℤ) - a2 ≤ m := by omega
    have hv1 : -(m : ℤ) ≤ (b1 : ℤ) - b2 := by omega
    have hv2 : (b1 : ℤ) - b2 ≤ m := by omega
    have su : ((a1 : ℤ) - a2) ^ 2 ≤ (m : ℤ) ^ 2 := sq_le_sq' hu1 hu2
    have sv : ((b1 : ℤ) - b2) ^ 2 ≤ (m : ℤ) ^ 2 := sq_le_sq' hv1 hv2
    have hmlt' : (m : ℤ) ^ 2 < p := by
      have : ((m * m : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hmlt
      push_cast at this
      nlinarith
    linarith
  · have key : ((((a1 : ℤ) - a2) ^ 2 + 6 * ((b1 : ℤ) - b2) ^ 2 : ℤ) : ZMod p) = 0 := by
      have hu : ((a1 : ZMod p) - a2) = -(r * ((b1 : ZMod p) - b2)) := by
        linear_combination hfxy
      push_cast
      linear_combination (((a1 : ZMod p) - a2) - r * ((b1 : ZMod p) - b2)) * hu
        - ((b1 : ZMod p) - b2) ^ 2 * hr
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp key

lemma rep_of_mul (p : ℤ) (u v k : ℤ) (h : u ^ 2 + 6 * v ^ 2 = p * k)
    (hk1 : 1 ≤ k) (hk7 : k ≤ 6) :
    ∃ a b : ℤ, p = a ^ 2 + 6 * b ^ 2 ∨ p = 2 * a ^ 2 + 3 * b ^ 2 := by
  have h2 : Prime (2 : ℤ) := Int.prime_two
  have h3 : Prime (3 : ℤ) := Int.prime_three
  have h5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have c2 : (2 : ℤ) ≠ 0 := by norm_num
  have c3 : (3 : ℤ) ≠ 0 := by norm_num
  have c4 : (4 : ℤ) ≠ 0 := by norm_num
  have c5 : (5 : ℤ) ≠ 0 := by norm_num
  have c6 : (6 : ℤ) ≠ 0 := by norm_num
  interval_cases k
  · exact ⟨u, v, Or.inl (by linear_combination -h)⟩
  · have hd : (2 : ℤ) ∣ u ^ 2 := ⟨p - 3 * v ^ 2, by linear_combination h⟩
    obtain ⟨w, rfl⟩ := h2.dvd_of_dvd_pow hd
    exact ⟨w, v, Or.inr (mul_left_cancel₀ c2 (by linear_combination -h))⟩
  · have hd : (3 : ℤ) ∣ u ^ 2 := ⟨p - 2 * v ^ 2, by linear_combination h⟩
    obtain ⟨w, rfl⟩ := h3.dvd_of_dvd_pow hd
    exact ⟨v, w, Or.inr (mul_left_cancel₀ c3 (by linear_combination -h))⟩
  · have hd : (2 : ℤ) ∣ u ^ 2 := ⟨2 * p - 3 * v ^ 2, by linear_combination h⟩
    obtain ⟨w, rfl⟩ := h2.dvd_of_dvd_pow hd
    have hd' : (2 : ℤ) ∣ v ^ 2 :=
      ⟨p - w ^ 2 - v ^ 2, mul_left_cancel₀ c2 (by linear_combination h)⟩
    obtain ⟨z, rfl⟩ := h2.dvd_of_dvd_pow hd'
    exact ⟨w, z, Or.inl (mul_left_cancel₀ c4 (by linear_combination -h))⟩
  · have hd : (5 : ℤ) ∣ (u - 2 * v) * (u + 2 * v) := ⟨p - 2 * v ^ 2, by linear_combination h⟩
    rcases h5.dvd_or_dvd hd with ⟨B, hB⟩ | ⟨B, hB⟩
    · have hu : u = 5 * B + 2 * v := by linarith
      subst hu
      exact ⟨B + v, B, Or.inr (mul_left_cancel₀ c5 (by linear_combination -h))⟩
    · have hu : u = 5 * B - 2 * v := by linarith
      subst hu
      exact ⟨B - v, B, Or.inr (mul_left_cancel₀ c5 (by linear_combination -h))⟩
  · have hd : (3 : ℤ) ∣ u ^ 2 := ⟨2 * p - 2 * v ^ 2, by linear_combination h⟩
    obtain ⟨w, rfl⟩ := h3.dvd_of_dvd_pow hd
    have hd' : (2 : ℤ) ∣ w ^ 2 :=
      ⟨p - v ^ 2 - w ^ 2, mul_left_cancel₀ c3 (by linear_combination h)⟩
    obtain ⟨z, rfl⟩ := h2.dvd_of_dvd_pow hd'
    exact ⟨v, z, Or.inl (mul_left_cancel₀ c6 (by linear_combination -h))⟩

end Disc24Rep

theorem OMA.solution : OMA.R_oeis_a334138_R1.H1 := by
  unfold OMA.R_oeis_a334138_R1.H1
  intro p hp hmod
  haveI : Fact p.Prime := ⟨hp⟩
  have h : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmod
    exact hmod
  obtain ⟨r, hr⟩ := Disc24Rep.neg_six_isSquare p h
  obtain ⟨u, v, hpos, hlt, ⟨k, hk⟩⟩ := Disc24Rep.small_pair p hp r hr
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk1 : 1 ≤ k := by
    by_contra hc
    push_neg at hc
    have : (p : ℤ) * k ≤ 0 := by nlinarith
    linarith
  have hk7 : k ≤ 6 := by
    by_contra hc
    have hc7 : 7 ≤ k := by omega
    have : (p : ℤ) * 7 ≤ p * k := mul_le_mul_of_nonneg_left hc7 hp0.le
    linarith
  exact Disc24Rep.rep_of_mul (p : ℤ) u v k hk hk1 hk7
