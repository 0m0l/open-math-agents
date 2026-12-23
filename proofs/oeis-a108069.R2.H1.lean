import OMAReductions.R_oeis_a108069_R2

/- Proof of the single-left-block case. Licensed under Apache-2.0. -/

namespace LtsH2

theorem valuation_mono {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat 2 a ≤ padicValNat 2 b := by
  exact (padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans h)

theorem choose_valuation_le_log (c u : ℕ) :
    padicValNat 2 ((c + u).choose u) ≤ Nat.log 2 (c + u) := by
  rw [padicValNat_choose' (Nat.lt_succ_self (Nat.log 2 (c + u)))]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem asc_valuation_le (c u : ℕ) :
    padicValNat 2 ((c + 1).ascFactorial u) ≤
      padicValNat 2 u.factorial + Nat.log 2 (c + u) := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero (by omega))]
  exact Nat.add_le_add_left (choose_valuation_le_log c u) _

theorem main_valuation_bound {c d u : ℕ}
    (h : d.factorial ∣ (c + 1).ascFactorial u) :
    padicValNat 2 d.factorial ≤
      padicValNat 2 u.factorial + Nat.log 2 (c + u) := by
  exact (valuation_mono (Nat.ascFactorial_pos c u).ne' h).trans (asc_valuation_le c u)

theorem factorial_val_recur (n : ℕ) :
    padicValNat 2 n.factorial = padicValNat 2 (n / 2).factorial + n / 2 := by
  rw [← padicValNat_mul_div_factorial (p := 2) n, padicValNat_factorial_mul]

theorem factorial_val_lower (n : ℕ) :
    n / 2 + n / 4 ≤ padicValNat 2 n.factorial := by
  rw [factorial_val_recur n, factorial_val_recur (n / 2)]
  simp only [Nat.div_div_eq_div_mul]
  omega

theorem factorial_val_lower_half (n : ℕ) :
    n / 2 ≤ padicValNat 2 n.factorial := by
  exact (Nat.le_add_right _ _).trans (factorial_val_lower n)

theorem carry_free {c u v i : ℕ} (hc : 2 ^ v ∣ c) (hu : u < 2 ^ v) :
    u % 2 ^ i + c % 2 ^ i < 2 ^ i := by
  by_cases hiv : i ≤ v
  · have hi : 2 ^ i ∣ c := (pow_dvd_pow 2 hiv).trans hc
    rw [Nat.mod_eq_zero_of_dvd hi, Nat.add_zero]
    exact Nat.mod_lt _ (by positivity)
  · have hvi : v ≤ i := by omega
    have hdiv : 2 ^ v ∣ 2 ^ i := pow_dvd_pow 2 hvi
    have hrem : 2 ^ v ∣ c % 2 ^ i := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mod_mod_of_dvd c hdiv, Nat.mod_eq_zero_of_dvd hc]
    obtain ⟨x, hx⟩ := hrem
    obtain ⟨y, hy⟩ := hdiv
    have hxy : x < y := (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ v)).mp (by
      rw [← hx, ← hy]
      exact Nat.mod_lt _ (by positivity))
    have hle : 2 ^ v * (x + 1) ≤ 2 ^ v * y := Nat.mul_le_mul_left _ (by omega)
    have humod : u % 2 ^ i ≤ u := Nat.mod_le _ _
    rw [hx, hy]
    rw [hy] at humod
    nlinarith

theorem choose_valuation_zero {c u v : ℕ} (hc : 2 ^ v ∣ c) (hu : u < 2 ^ v) :
    padicValNat 2 ((c + u).choose u) = 0 := by
  rw [padicValNat_choose' (Nat.lt_succ_self (Nat.log 2 (c + u)))]
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i hi
  exact Nat.not_le_of_lt (carry_free hc hu)

theorem asc_valuation_eq_of_lt {c u v : ℕ} (hc : 2 ^ v ∣ c) (hu : u < 2 ^ v) :
    padicValNat 2 ((c + 1).ascFactorial u) = padicValNat 2 u.factorial := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero (by omega)),
    choose_valuation_zero hc hu, Nat.add_zero]

theorem width_lower {c d k u : ℕ} (hk : 2 ≤ k) (hu : 0 < u) (hdu : k * u < d)
    (hkc : k.factorial ∣ c) (hd : d.factorial ∣ (c + 1).ascFactorial u) :
    2 ^ padicValNat 2 k.factorial ≤ u := by
  by_contra h
  have hu' : u < 2 ^ padicValNat 2 k.factorial := by omega
  have he := asc_valuation_eq_of_lt (pow_padicValNat_dvd.trans hkc) hu'
  have hval := valuation_mono (Nat.ascFactorial_pos c u).ne' hd
  rw [he] at hval
  have h2u : 2 * u ≤ d := by nlinarith
  have hfactor := Nat.factorial_dvd_factorial h2u
  have hmono := valuation_mono (Nat.factorial_ne_zero d) hfactor
  rw [padicValNat_factorial_mul] at hmono
  omega

end LtsH2

namespace LtsH2

def vFactAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else vFactAux fuel (n / 2) + n / 2

def vFact (n : ℕ) : ℕ := vFactAux (Nat.log2 n + 1) n

theorem vFactAux_eq (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    vFactAux fuel n = padicValNat 2 n.factorial := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 0 := by norm_num at hn; omega
    simp [h, vFactAux]
  | succ fuel ih =>
    rw [vFactAux]
    by_cases h : n = 0
    · simp [h]
    · rw [if_neg h, ih (n / 2) (by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        simpa only [pow_succ] using hn), factorial_val_recur n]

theorem vFact_eq (n : ℕ) : vFact n = padicValNat 2 n.factorial :=
  vFactAux_eq (Nat.log2 n + 1) n (by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) n)


theorem vFact_mono {a b : ℕ} (h : a ≤ b) : vFact a ≤ vFact b := by
  rw [vFact_eq, vFact_eq]
  exact valuation_mono (Nat.factorial_ne_zero b) (Nat.factorial_dvd_factorial h)



end LtsH2

namespace LtsH1

theorem no_carry_of_divides_add_one {c u i : ℕ}
    (hc : 2 ^ i ∣ c + u + 1) :
    u % 2 ^ i + c % 2 ^ i < 2 ^ i := by
  have hp : 0 < 2 ^ i := by positivity
  have hu := Nat.mod_lt u hp
  have hcm := Nat.mod_lt c hp
  have hd : 2 ^ i ∣ u % 2 ^ i + c % 2 ^ i + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hh := Nat.mod_eq_zero_of_dvd hc
    simpa only [Nat.add_mod, Nat.mod_mod, Nat.add_comm u c, Nat.add_comm (u % 2 ^ i) (c % 2 ^ i)] using hh
  obtain ⟨x, hx⟩ := hd
  have hxpos : 0 < x := by
    by_contra h
    have hz : x = 0 := by omega
    rw [hz, Nat.mul_zero] at hx
    omega
  have hxlt : x < 2 := (Nat.mul_lt_mul_left hp).mp (by omega)
  have hxone : x = 1 := by omega
  rw [hxone, Nat.mul_one] at hx
  omega

theorem carry_free_before {c u v i : ℕ} (hc : 2 ^ v ∣ c + u + 1)
    (hu : u < 2 ^ v) :
    u % 2 ^ i + c % 2 ^ i < 2 ^ i := by
  by_cases hiv : i ≤ v
  · exact no_carry_of_divides_add_one ((pow_dvd_pow 2 hiv).trans hc)
  · have hvi : v ≤ i := by omega
    have hdiv : 2 ^ v ∣ 2 ^ i := pow_dvd_pow 2 hvi
    have hpow : 2 ^ v ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hvi
    rw [Nat.mod_eq_of_lt (hu.trans_le hpow)]
    have hd : 2 ^ v ∣ c % 2 ^ i + u + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      have hh := Nat.mod_eq_zero_of_dvd hc
      rw [Nat.add_mod (c + u) 1, Nat.add_mod c u] at hh
      rw [Nat.add_mod (c % 2 ^ i + u) 1, Nat.add_mod (c % 2 ^ i) u,
        Nat.mod_mod_of_dvd c hdiv]
      exact hh
    by_contra hn
    have hcarry : 2 ^ i ≤ c % 2 ^ i + u := by omega
    have hsub : 2 ^ v ∣ (c % 2 ^ i + u + 1) - 2 ^ i := Nat.dvd_sub hd hdiv
    have hpos : 0 < (c % 2 ^ i + u + 1) - 2 ^ i := by omega
    have hle := Nat.le_of_dvd hpos hsub
    have hrem := Nat.mod_lt c (by positivity : 0 < 2 ^ i)
    omega

theorem choose_valuation_zero_before {c u v : ℕ} (hc : 2 ^ v ∣ c + u + 1)
    (hu : u < 2 ^ v) :
    padicValNat 2 ((c + u).choose u) = 0 := by
  rw [padicValNat_choose' (Nat.lt_succ_self (Nat.log 2 (c + u)))]
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i hi
  exact Nat.not_le_of_lt (carry_free_before hc hu)

theorem asc_valuation_eq_before {c u v : ℕ} (hc : 2 ^ v ∣ c + u + 1)
    (hu : u < 2 ^ v) :
    padicValNat 2 ((c + 1).ascFactorial u) = padicValNat 2 u.factorial := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero (by omega)),
    choose_valuation_zero_before hc hu, Nat.add_zero]

end LtsH1

namespace LtsH1

theorem short_lower_width_lt (m T L : ℕ) (hm : 5 ≤ m)
    (hT : m * (m - 1) ≤ T) (hL : 2 ≤ L)
    (hsep : m + 2 * L + 2 ≤ T) :
    (m + 1).ascFactorial (L + 1) < (T - 1).descFactorial L := by
  revert hsep
  induction L, hL using Nat.le_induction with
  | base =>
      intro hsep
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hsub : 5 + n - 1 = 4 + n := by omega
      rw [hsub] at hT
      have hnum : n ^ 2 + 9 * n + 20 ≤ T := by nlinarith
      have hA : n ^ 2 + 9 * n + 19 ≤ T - 1 := by omega
      have hB : n ^ 2 + 9 * n + 18 ≤ T - 2 := by omega
      have hpoly : (n + 6) * (n + 7) * (n + 8) <
          (n ^ 2 + 9 * n + 19) * (n ^ 2 + 9 * n + 18) := by
        nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]
      have hh := hpoly.trans_le (Nat.mul_le_mul hA hB)
      simpa [Nat.ascFactorial_succ, Nat.descFactorial_succ, Nat.sub_sub,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_assoc,
        Nat.mul_comm, Nat.mul_left_comm] using hh
  | succ L hL ih =>
      intro hsep
      have hh := ih (by omega)
      rw [Nat.ascFactorial_succ, Nat.descFactorial_succ]
      have hfactor : m + 1 + (L + 1) ≤ T - 1 - L := by omega
      exact (Nat.mul_lt_mul_of_pos_left hh (by omega : 0 < m + 1 + (L + 1))).trans_le
        (Nat.mul_le_mul_right _ hfactor)

end LtsH1

namespace LtsH1

theorem factorial_val_gap_two (n : ℕ) :
    padicValNat 2 n.factorial < padicValNat 2 (n + 2).factorial := by
  have hmono := LtsH2.valuation_mono (Nat.factorial_ne_zero ((n + 2) / 2))
    (Nat.factorial_dvd_factorial (by omega : n / 2 ≤ (n + 2) / 2))
  rw [LtsH2.factorial_val_recur n, LtsH2.factorial_val_recur (n + 2)]
  omega

theorem desc_ge_pair {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    m * (m - 1) ≤ m.descFactorial k := by
  have hp : 0 < (m - 2).descFactorial (k - 2) :=
    Nat.descFactorial_pos.mpr (by omega)
  have hh := Nat.le_mul_of_pos_left (m.descFactorial 2) hp
  rw [Nat.descFactorial_mul_descFactorial hk] at hh
  simpa [Nat.descFactorial_succ, Nat.mul_comm] using hh

theorem right_block_longer {m w L d : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hrd : m + w ≤ d)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) : L < w := by
  by_contra hn
  have hwL : w ≤ L := by omega
  have hlo := Nat.pow_succ_le_ascFactorial (d + 1) L
  rw [← heq] at hlo
  have hupper := Nat.ascFactorial_le_pow_add m w
  have hh := (hlo.trans hupper).trans
    (Nat.pow_le_pow_right (by omega : 0 < m + w) hwL)
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_left (by omega : m + w < d + 1) (by omega : L ≠ 0)) hh

theorem left_width_lower {m k w L d : ℕ} (hm : 5 ≤ m)
    (hk : 2 ≤ k) (hkm : k < m) (hL : 2 ≤ L) (hLw : L < w)
    (hrd : m + w ≤ d) (ht : m.descFactorial k = d + L + 1)
    (hdiv : w.factorial ∣ (d + 1).ascFactorial L)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) :
    2 ^ padicValNat 2 k.factorial ≤ L := by
  by_contra hn
  have hLp : L < 2 ^ padicValNat 2 k.factorial := by omega
  have hp : 2 ^ padicValNat 2 k.factorial ∣ d + L + 1 := by
    rw [← ht]
    exact pow_padicValNat_dvd.trans (Nat.factorial_dvd_descFactorial m k)
  have hval := LtsH2.valuation_mono (Nat.ascFactorial_pos d L).ne' hdiv
  rw [asc_valuation_eq_before hp hLp] at hval
  have hw : w ≤ L + 1 := by
    by_contra hn
    have hmono := LtsH2.valuation_mono (Nat.factorial_ne_zero w)
      (Nat.factorial_dvd_factorial (by omega : L + 2 ≤ w))
    have hjump := factorial_val_gap_two L
    omega
  have hwe : w = L + 1 := by omega
  have hB : (m.descFactorial k - 1).descFactorial L = (d + 1).ascFactorial L := by
    rw [ht, show d + L + 1 - 1 = d + L by omega]
    exact Nat.add_descFactorial_eq_ascFactorial d L
  have hsep : m + 2 * L + 2 ≤ m.descFactorial k := by rw [ht]; omega
  have hcomp := short_lower_width_lt m (m.descFactorial k) L hm
    (desc_ge_pair hk hkm.le) hL hsep
  rw [hB] at hcomp
  rw [hwe] at heq
  exact (Nat.ne_of_lt hcomp) heq

end LtsH1

namespace LtsH1

theorem power_growth (q c w : ℕ) (hc : 0 < c) (hw : 0 < w) (hq : w * c < q) :
    (q + c) ^ w < q ^ (w + 1) := by
  have hqc : c < q := lt_of_le_of_lt (by nlinarith) hq
  have hq2 : 1 < q := by omega
  have hb := pow_add_mul_le_add_pow (R := ℤ) (a := (q : ℤ) + c) (b := -(c : ℤ))
    (by omega) (by omega) w
  have he : (q : ℤ) + c + -(c : ℤ) = q := by ring
  rw [he] at hb
  have hs : ((q : ℤ) + c) ^ w = ((q : ℤ) + c) * ((q : ℤ) + c) ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  rw [hs] at hb
  have hp : (0 : ℤ) < ((q : ℤ) + c) ^ (w - 1) := pow_pos (by omega) _
  have hh := mul_le_mul_of_nonneg_left hb (show (0 : ℤ) ≤ q by omega)
  have hg : (c : ℤ) + 1 ≤ (q : ℤ) + c - w * c := by
    have hqi : (w : ℤ) * c < q := by exact_mod_cast hq
    omega
  have hgq := mul_le_mul_of_nonneg_left hg (show (0 : ℤ) ≤ q by omega)
  have hepos : (0 : ℤ) < (q : ℤ) * ((q : ℤ) + c - w * c) - ((q : ℤ) + c) := by
    have hcp : (0 : ℤ) < c := by omega
    have hqone : (1 : ℤ) < q := by omega
    nlinarith
  have hpos := mul_pos hp hepos
  have ht : ((q : ℤ) + c) ^ w < (q : ℤ) ^ (w + 1) := by
    rw [hs, pow_succ]
    nlinarith
  exact_mod_cast ht

theorem collision_size_bound (m k w L d : ℕ) (hk : 2 ≤ k) (hkm : k < m)
    (hL : 2 ≤ L) (hLw : L < w) (hslope : w < k * L)
    (ht : m.descFactorial k = d + L + 1)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) :
    m ≤ w * (w + k) + k := by
  by_contra hn
  have hbig : w * (w + k) + k < m := by omega
  let q := m - k
  have hq : w * (w + k) < q := by dsimp [q]; omega
  have hqL : L ≤ q := by dsimp [q]; nlinarith
  have hqm : q + k = m := by dsimp [q]; omega
  have hpow := Nat.pow_sub_le_descFactorial m k
  have hbase : m + 1 - k = q + 1 := by dsimp [q]; omega
  rw [hbase, ht] at hpow
  have hb := pow_add_mul_le_add_pow (R := ℕ) (a := q) (b := 1)
    (by omega) (by omega) k
  norm_num only [Nat.cast_id, mul_one] at hb
  have hqpos : 0 < q := by nlinarith
  have hexp : q ≤ q ^ (k - 1) := by
    simpa using Nat.pow_le_pow_right hqpos (by omega : 1 ≤ k - 1)
  have hlow : q ^ k ≤ d + 1 := by nlinarith
  have hlower := Nat.pow_succ_le_ascFactorial (d + 1) L
  rw [← heq] at hlower
  have hupper := Nat.ascFactorial_le_pow_add m w
  have hcomp := (Nat.pow_le_pow_left hlow L).trans (hlower.trans hupper)
  rw [← pow_mul] at hcomp
  have hpoww : q ^ (w + 1) ≤ q ^ (k * L) :=
    Nat.pow_le_pow_right hqpos (by omega)
  have hstrict := power_growth q (w + k) w (by omega) (by omega) hq
  have heqbase : q + (w + k) = m + w := by omega
  rw [heqbase] at hstrict
  exact Nat.not_lt_of_ge (hpoww.trans hcomp) hstrict

end LtsH1

namespace LtsH1

theorem scaled_ascFactorial_le (n L : ℕ) (h : n + L ≤ 4 * L + 1) :
    5 ^ L * n.ascFactorial L ≤ 4 ^ L * (n + L).ascFactorial L := by
  have aux : ∀ j : ℕ, j ≤ L →
      5 ^ j * n.ascFactorial j ≤ 4 ^ j * (n + L).ascFactorial j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ L := by omega
      have coeff : 5 * (n + j) ≤ 4 * (n + L + j) := by omega
      calc
        5 ^ (j + 1) * n.ascFactorial (j + 1) =
            (5 * (n + j)) * (5 ^ j * n.ascFactorial j) := by
          rw [pow_succ, Nat.ascFactorial_succ]
          ring
        _ ≤ (4 * (n + L + j)) * (4 ^ j * (n + L).ascFactorial j) :=
          Nat.mul_le_mul coeff (ih hj')
        _ = 4 ^ (j + 1) * (n + L).ascFactorial (j + 1) := by
          rw [pow_succ, Nat.ascFactorial_succ]
          ring
  exact aux L le_rfl

theorem pow_ratio_log_bound (r q L : ℕ) (_hr : 0 < r) (hq : 0 < q)
    (hL : 0 < L) (h : 5 ^ L ≤ 4 ^ L * r ^ q) :
    L < 4 * q * (Nat.log 2 r + 1) := by
  have h4 := Nat.pow_le_pow_left h 4
  simp only [mul_pow, ← pow_mul] at h4
  have hstrict := Nat.pow_lt_pow_left (by norm_num : 2 * 4 ^ 4 < 5 ^ 4)
    (by omega : L ≠ 0)
  simp only [mul_pow, ← pow_mul] at hstrict
  have h4' : 5 ^ (4 * L) ≤ 4 ^ (4 * L) * r ^ (4 * q) := by
    simpa only [Nat.mul_comm L 4, Nat.mul_comm q 4] using h4
  have hpowpos : 0 < 4 ^ (4 * L) := by positivity
  have hlow : 2 ^ L < r ^ (4 * q) := by nlinarith
  have hrlog : r < 2 ^ (Nat.log 2 r + 1) :=
    Nat.lt_pow_succ_log_self (by decide) r
  have hhigh := Nat.pow_lt_pow_left hrlog (by omega : 4 * q ≠ 0)
  have hhigh' : r ^ (4 * q) < 2 ^ (4 * q * (Nat.log 2 r + 1)) := by
    simpa only [← pow_mul, Nat.mul_comm (Nat.log 2 r + 1) (4 * q)] using hhigh
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlow.trans hhigh')

theorem block_ratio_width_bound (m w L d : ℕ)
    (hm : 0 < m) (hL : 2 ≤ L) (hLw : L < w) (hmw : m < w)
    (hrd : m + w ≤ d)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) :
    w ≤ 8 * (w - L) * (Nat.log 2 (m + w) + 1) := by
  let q := w - L
  have hq : 0 < q := by dsimp [q]; omega
  have hw : w = q + L := by dsimp [q]; omega
  have hlogpos : 1 ≤ Nat.log 2 (m + w) + 1 := by omega
  by_cases hhalf : 2 * L ≤ w
  · have hqhalf : w ≤ 2 * q := by omega
    dsimp [q] at *
    nlinarith
  · have hrsmall : m + w < 4 * L := by omega
    have hscaled := scaled_ascFactorial_le (m + 1 + q) L (by omega)
    have hmon : (m + 1 + q + L).ascFactorial L ≤ (d + 1).ascFactorial L :=
      Nat.ascFactorial_le L (by omega)
    have hscaled' : 5 ^ L * (m + 1 + q).ascFactorial L ≤
        4 ^ L * (d + 1).ascFactorial L :=
      hscaled.trans (Nat.mul_le_mul_left _ hmon)
    have hsplit : (d + 1).ascFactorial L =
        (m + 1).ascFactorial q * (m + 1 + q).ascFactorial L := by
      rw [Nat.ascFactorial_mul_ascFactorial, ← hw, heq]
    rw [hsplit] at hscaled'
    have hEpos : 0 < (m + 1 + q).ascFactorial L := by
      simpa only [Nat.add_right_comm m 1 q] using Nat.ascFactorial_pos (m + q) L
    have hcancel : 5 ^ L ≤ 4 ^ L * (m + 1).ascFactorial q := by
      apply (Nat.mul_le_mul_right_iff hEpos).mp
      simpa only [Nat.mul_assoc] using hscaled'
    have hA : (m + 1).ascFactorial q ≤ (m + w) ^ q :=
      (Nat.ascFactorial_le_pow_add m q).trans
        (Nat.pow_le_pow_left (by omega) q)
    have hratio : 5 ^ L ≤ 4 ^ L * (m + w) ^ q :=
      hcancel.trans (Nat.mul_le_mul_left _ hA)
    have hbound := pow_ratio_log_bound (m + w) q L (by omega) hq (by omega) hratio
    change w ≤ 8 * q * (Nat.log 2 (m + w) + 1)
    nlinarith

end LtsH1

namespace LtsH1

theorem block_power_width_bound (m w L d p q : ℕ)
    (hr : 1 < m + w)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L)
    (hpower : (m + w) ^ p ≤ (d + 1) ^ q) :
    p * L ≤ q * w := by
  have hblock : (d + 1) ^ L ≤ (m + w) ^ w := by
    calc
      (d + 1) ^ L ≤ (d + 1).ascFactorial L := Nat.pow_succ_le_ascFactorial _ _
      _ = (m + 1).ascFactorial w := heq.symm
      _ ≤ (m + w) ^ w := Nat.ascFactorial_le_pow_add _ _
  have hlower := Nat.pow_le_pow_left hpower L
  have hupper := Nat.pow_le_pow_left hblock q
  simp only [← pow_mul] at hlower hupper
  have hfull : (m + w) ^ (p * L) ≤ (m + w) ^ (q * w) := by
    calc
      (m + w) ^ (p * L) ≤ (d + 1) ^ (q * L) := hlower
      _ = (d + 1) ^ (L * q) := by rw [Nat.mul_comm q L]
      _ ≤ (m + w) ^ (w * q) := hupper
      _ = (m + w) ^ (q * w) := by rw [Nat.mul_comm w q]
  exact (Nat.pow_le_pow_iff_right hr).mp hfull

theorem cube_le_upper_square (m w L d T : ℕ)
    (hm : 12 ≤ m) (hLw : L < w) (hwm : w ≤ m)
    (hT : T = d + L + 1) (hprod : m * (m - 1) ≤ T) :
    (m + w) ^ 3 ≤ (d + 1) ^ 2 := by
  have hm1 : m - 1 + 1 = m := by omega
  have hm2 : m - 2 + 2 = m := by omega
  have hbase : m * (m - 2) ≤ d + 1 := by nlinarith
  have hten : 10 ≤ m - 2 := by omega
  have hquad : 8 * m ≤ (m - 2) ^ 2 := by
    have hmul := Nat.mul_le_mul_left (m - 2) hten
    nlinarith
  have hmul := Nat.mul_le_mul_left (m ^ 2) hquad
  calc
    (m + w) ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (m * (m - 2)) ^ 2 := by nlinarith
    _ ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left hbase _

theorem first_size_branch_width_bound (m w L d T : ℕ)
    (hm : 12 ≤ m) (_hL : 2 ≤ L) (hLw : L < w) (hwm : w ≤ m)
    (hT : T = d + L + 1) (hprod : m * (m - 1) ≤ T)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) :
    3 * L ≤ 2 * w := by
  exact block_power_width_bound m w L d 3 2 (by omega) heq
    (cube_le_upper_square m w L d T hm hLw hwm hT hprod)


theorem large_middle_power_bound (m w L d T k : ℕ)
    (hm : 26 ≤ m) (hk : 2 ≤ k) (hk' : k ≤ 13) (hLw : L < w) (hwm : w ≤ m)
    (hT : T = d + L + 1) (hdef : T = m.descFactorial k) :
    (m + w) ^ k ≤ (d + 1) ^ 2 := by
  let h := m / 3
  have hh : 8 ≤ h := by dsimp [h]; omega
  have hmdiv : m ≤ 3 * h + 2 := by dsimp [h]; omega
  have hbase : h + 2 ≤ m + 1 - k := by dsimp [h]; omega
  have hpow : h ≤ h ^ (k - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < h) (by omega : 1 ≤ k - 1)
  have hmul := Nat.mul_le_mul hk hpow
  have hinc : m ≤ k * h ^ (k - 1) * 2 := by nlinarith
  have hbern := pow_add_mul_le_add_pow (R := ℕ) (a := h) (b := 2)
    (by omega) (by omega) k
  have hTlower : h ^ k + m ≤ T := by
    calc
      h ^ k + m ≤ h ^ k + k * h ^ (k - 1) * 2 := Nat.add_le_add_left hinc _
      _ ≤ (h + 2) ^ k := hbern
      _ ≤ (m + 1 - k) ^ k := Nat.pow_le_pow_left hbase _
      _ ≤ m.descFactorial k := Nat.pow_sub_le_descFactorial _ _
      _ = T := hdef.symm
  have hupper : h ^ k ≤ d + 1 := by omega
  have hquad : m + w ≤ h ^ 2 := by
    have hmul' := Nat.mul_le_mul_left h hh
    nlinarith
  calc
    (m + w) ^ k ≤ (h ^ 2) ^ k := Nat.pow_le_pow_left hquad _
    _ = (h ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
    _ ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left hupper _

theorem large_middle_width_bound (m w L d T k : ℕ)
    (hm : 26 ≤ m) (hk : 2 ≤ k) (hk' : k ≤ 13) (hLw : L < w) (hwm : w ≤ m)
    (hT : T = d + L + 1) (hdef : T = m.descFactorial k)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) :
    k * L ≤ 2 * w := by
  exact block_power_width_bound m w L d k 2 (by omega) heq
    (large_middle_power_bound m w L d T k hm hk hk' hLw hwm hT hdef)

end LtsH1

namespace LtsH1

theorem log_lt_mul_of_power_bound (m T k b : ℕ) (hT : 0 < T) (hk : 0 < k)
    (hTk : T ≤ m ^ k) (hmb : m < 2 ^ b) : Nat.log 2 T < k * b := by
  have hpow := hTk.trans_lt (Nat.pow_lt_pow_left hmb (by omega : k ≠ 0))
  have hpow' : T < 2 ^ (k * b) := by
    simpa only [← pow_mul, Nat.mul_comm b k] using hpow
  exact Nat.log_lt_of_lt_pow (by omega) hpow'

theorem exponential_domination_a (b : ℕ) (hb : 10 ≤ b) :
    6 * b ^ 2 + 12 * b + 3 < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ 2 b]
    nlinarith

theorem exponential_domination_b (b : ℕ) (hb : 12 ≤ b) :
    20 * b ^ 2 + 76 * b + 72 < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ 2 b]
    nlinarith

theorem exponential_domination_c (b : ℕ) (hb : 11 ≤ b) :
    12 * b ^ 2 + 33 * b + 12 < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ 2 b]
    nlinarith

theorem log_tail_a (m w L T k : ℕ) (hw : 0 < w) (hT : 0 < T)
    (hk : 2 ≤ k) (hmw : m < w) (hwidth : 3 * L ≤ 2 * w)
    (hgap : w ≤ L + Nat.log 2 T + Nat.log 2 w + 1)
    (hklog : k / 2 ≤ Nat.log 2 w) (hTk : T ≤ m ^ k) : w < 1024 := by
  let b := Nat.log 2 w
  have hwpow : w < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) w
  have hkb : k ≤ 2 * b + 1 := by dsimp [b]; omega
  have hTlog := log_lt_mul_of_power_bound m T k (b + 1) hT (by omega)
    hTk (hmw.trans hwpow)
  have hmul := Nat.mul_le_mul_right (b + 1) hkb
  have hpoly : w ≤ 6 * b ^ 2 + 12 * b + 3 := by
    change w ≤ L + Nat.log 2 T + b + 1 at hgap
    nlinarith
  have hlow : 2 ^ b ≤ w := Nat.pow_log_le_self 2 (by omega)
  have hb : b < 10 := by
    by_contra h
    have hhigh := exponential_domination_a b (by omega)
    omega
  have hresult : w < 2 ^ 10 := Nat.lt_pow_of_log_lt (by decide) hb
  norm_num at hresult
  exact hresult

theorem log_tail_c (m w L T k : ℕ) (hw : 0 < w) (hT : 0 < T)
    (hk : 2 ≤ k) (hkw : k ≤ w) (hsize : m ≤ w * (w + k) + k)
    (hwidth : 3 * L ≤ 2 * w)
    (hgap : w ≤ L + Nat.log 2 T + Nat.log 2 w + 1)
    (hklog : k / 2 ≤ Nat.log 2 w) (hTk : T ≤ m ^ k) : w < 2048 := by
  let b := Nat.log 2 w
  have hwpow : w < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) w
  have hkb : k ≤ 2 * b + 1 := by dsimp [b]; omega
  have hkwmul := Nat.mul_le_mul_left w hkw
  have hwsq : w ≤ w ^ 2 := by
    simpa using Nat.pow_le_pow_right hw (by decide : 1 ≤ 2)
  have hmcube : m ≤ 3 * w ^ 2 := by nlinarith
  have hsq := Nat.pow_lt_pow_left hwpow (by decide : 2 ≠ 0)
  have hid : 2 ^ (2 * b + 4) = 4 * (2 ^ (b + 1)) ^ 2 := by
    rw [show 2 * b + 4 = (b + 1) * 2 + 2 by omega, pow_add, pow_mul]
    ring
  have hmpow : m < 2 ^ (2 * b + 4) := by rw [hid]; nlinarith
  have hTlog := log_lt_mul_of_power_bound m T k (2 * b + 4) hT (by omega)
    hTk hmpow
  have hmul := Nat.mul_le_mul_right (2 * b + 4) hkb
  have hpoly : w ≤ 12 * b ^ 2 + 33 * b + 12 := by
    change w ≤ L + Nat.log 2 T + b + 1 at hgap
    nlinarith
  have hlow : 2 ^ b ≤ w := Nat.pow_log_le_self 2 (by omega)
  have hb : b < 11 := by
    by_contra h
    have hhigh := exponential_domination_c b (by omega)
    omega
  have hresult : w < 2 ^ 11 := Nat.lt_pow_of_log_lt (by decide) hb
  norm_num at hresult
  exact hresult


theorem log_tail_b (m w L T : ℕ) (hw : 0 < w) (hT : 0 < T)
    (hLw : L < w) (hmw : m < w)
    (hTw : T ^ 2 < 32 * w ^ 3)
    (hgap : w ≤ L + Nat.log 2 T + Nat.log 2 w + 1)
    (hratio : w ≤ 8 * (w - L) * (Nat.log 2 (m + w) + 1)) :
    w ≤ 3328 ∧ T ≤ 2000000 := by
  let b := Nat.log 2 w
  let q := w - L
  have hrel : w = q + L := by dsimp [q]; omega
  have hwpow : w < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) w
  have hcube := Nat.pow_lt_pow_left hwpow (by decide : 3 ≠ 0)
  have hid : 32 * (2 ^ (b + 1)) ^ 3 = 2 ^ (3 * b + 8) := by
    calc
      32 * (2 ^ (b + 1)) ^ 3 = 2 ^ 5 * 2 ^ ((b + 1) * 3) := by
        rw [pow_mul]
        norm_num
      _ = 2 ^ (5 + (b + 1) * 3) := (pow_add _ _ _).symm
      _ = 2 ^ (3 * b + 8) := by congr 1; omega
  have hTpow : T ^ 2 < 2 ^ (3 * b + 8) := by
    calc
      T ^ 2 < 32 * w ^ 3 := hTw
      _ < 32 * (2 ^ (b + 1)) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by decide)
      _ = 2 ^ (3 * b + 8) := hid
  have hlowT : 2 ^ Nat.log 2 T ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hlowsq : 2 ^ (2 * Nat.log 2 T) ≤ T ^ 2 := by
    simpa only [← pow_mul, Nat.mul_comm (Nat.log 2 T) 2] using
      Nat.pow_le_pow_left hlowT 2
  have hTlog : 2 * Nat.log 2 T ≤ 3 * b + 7 := by
    have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (hlowsq.trans_lt hTpow)
    omega
  have hpowtwo : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by
    rw [show b + 2 = (b + 1) + 1 by omega, pow_succ]
    ring
  have hrpow : m + w < 2 ^ (b + 2) := by rw [hpowtwo]; omega
  have hrlog : Nat.log 2 (m + w) ≤ b + 1 := by
    have hlog := Nat.log_lt_of_lt_pow (by omega : m + w ≠ 0) hrpow
    omega
  have hqbound : 2 * q ≤ 5 * b + 9 := by
    change w ≤ L + Nat.log 2 T + b + 1 at hgap
    omega
  have hmul1 := Nat.mul_le_mul_left (8 * q) (Nat.add_le_add_right hrlog 1)
  have hmul2 := Nat.mul_le_mul_right (4 * (b + 2)) hqbound
  have hpoly : w ≤ 20 * b ^ 2 + 76 * b + 72 := by
    change w ≤ 8 * q * (Nat.log 2 (m + w) + 1) at hratio
    nlinarith
  have hlow : 2 ^ b ≤ w := Nat.pow_log_le_self 2 (by omega)
  have hb : b ≤ 11 := by
    by_contra h
    have hhigh := exponential_domination_b b (by omega)
    omega
  have hbsq := Nat.pow_le_pow_left hb 2
  have hwb : w ≤ 3328 := by nlinarith
  have hTbound : T ≤ 2000000 := by
    have hwcube := Nat.pow_le_pow_left hwb 3
    by_contra h
    have hTsq := Nat.pow_le_pow_left (by omega : 2000001 ≤ T) 2
    norm_num at hwcube hTsq
    nlinarith
  exact ⟨hwb, hTbound⟩

end LtsH1

namespace LtsH1

theorem factorial_val_deficit (n : ℕ) :
    n ≤ padicValNat 2 n.factorial + Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · have he : n = 0 ∨ n = 1 := by omega
      rcases he with rfl | rfl <;> norm_num
    · have hn' : 2 ≤ n := by omega
      have hnpos : 0 < n := by omega
      have ih' := ih (n / 2) (Nat.div_lt_self hnpos (by decide))
      have hlogpos : 0 < Nat.log 2 n := Nat.log_pos (by decide) hn'
      rw [Nat.log_div_base] at ih'
      rw [LtsH2.factorial_val_recur n]
      omega

theorem valuation_gap (w L d T : ℕ) (hT : d + L ≤ T)
    (hdiv : w.factorial ∣ (d + 1).ascFactorial L) :
    w ≤ L + Nat.log 2 T + Nat.log 2 w + 1 := by
  have hdef := factorial_val_deficit w
  have hval := LtsH2.main_valuation_bound hdiv
  have hLf := padicValNat_factorial_le 2 L
  have hlog := Nat.log_mono_right (b := 2) hT
  omega

theorem twice_le_two_pow (n : ℕ) (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem width_parameter_bounds (k L w : ℕ) (hk : 2 ≤ k) (hLw : L < w)
    (hwidth : 2 ^ padicValNat 2 k.factorial ≤ L) :
    k / 2 ≤ Nat.log 2 w ∧ k ≤ w := by
  have hhalf := LtsH2.factorial_val_lower_half k
  have hpow : 2 ^ (k / 2) ≤ L :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hhalf).trans hwidth
  have hlog : k / 2 ≤ Nat.log 2 w :=
    Nat.le_log_of_pow_le (by decide) (hpow.trans hLw.le)
  have hdouble := twice_le_two_pow (k / 2) (by omega)
  exact ⟨hlog, by omega⟩


theorem width_parameter_strict_bound (k L w N a : ℕ) (hLw : L < w)
    (hwidth : 2 ^ padicValNat 2 k.factorial ≤ L)
    (hw : w ≤ 2 ^ a) (hNa : a ≤ padicValNat 2 N.factorial) : k < N := by
  by_contra h
  have hNk : N ≤ k := by omega
  have hmono := LtsH2.valuation_mono (Nat.factorial_ne_zero k)
    (Nat.factorial_dvd_factorial hNk)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (hNa.trans hmono)
  omega

theorem parameter_bound_1024 (k L w : ℕ) (hLw : L < w) (hw : w < 1024)
    (hwidth : 2 ^ padicValNat 2 k.factorial ≤ L) : k < 12 := by
  apply width_parameter_strict_bound k L w 12 10 hLw hwidth
  · norm_num
    omega
  · rw [LtsH2.factorial_val_recur 12, LtsH2.factorial_val_recur 6,
      LtsH2.factorial_val_recur 3]
    omega

theorem parameter_bound_2048 (k L w : ℕ) (hLw : L < w) (hw : w < 2048)
    (hwidth : 2 ^ padicValNat 2 k.factorial ≤ L) : k < 14 := by
  apply width_parameter_strict_bound k L w 14 11 hLw hwidth
  · norm_num
    omega
  · rw [LtsH2.factorial_val_recur 14, LtsH2.factorial_val_recur 7,
      LtsH2.factorial_val_recur 3]
    omega

end LtsH1

namespace LtsH1

theorem finite_domains (m k w L d T : ℕ)
    (hm : 5 ≤ m) (hk : 2 ≤ k) (hkm : k < m) (hL : 2 ≤ L) (hLw : L < w)
    (hrd : m + w ≤ d) (ht : T = d + L + 1) (hdef : T = m.descFactorial k)
    (hband : T < 2 * d) (hslope : w < k * L)
    (hdiv : w.factorial ∣ (d + 1).ascFactorial L)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) :
    (m < w ∧ w < 1024 ∧ k < 12 ∧ 3 * L ≤ 2 * w) ∨
      T ≤ 2000000 ∨
      (26 ≤ m ∧ w ≤ m ∧ w < 2048 ∧ k < 14 ∧ k * L ≤ 2 * w ∧ 3 * L ≤ 2 * w) ∨
      (m < 26 ∧ w ≤ m) := by
  have ht' : m.descFactorial k = d + L + 1 := hdef.symm.trans ht
  have hw : 0 < w := by omega
  have hT : 0 < T := by omega
  have hwidth := left_width_lower hm hk hkm hL hLw hrd ht' hdiv heq
  obtain ⟨hklog, hkw⟩ := width_parameter_bounds k L w hk hLw hwidth
  have hgap := valuation_gap w L d T (by omega) hdiv
  have hTk : T ≤ m ^ k := by rw [hdef]; exact Nat.descFactorial_le_pow _ _
  have hprod : m * (m - 1) ≤ T := by rw [hdef]; exact desc_ge_pair hk hkm.le
  have hsize := collision_size_bound m k w L d hk hkm hL hLw hslope ht' heq
  by_cases hmw : m < w
  · by_cases hcube : (m + w) ^ 3 ≤ (d + 1) ^ 2
    · have hwidth3 := block_power_width_bound m w L d 3 2 (by omega) heq hcube
      have hwb := log_tail_a m w L T k hw hT hk hmw hwidth3 hgap hklog hTk
      have hkb := parameter_bound_1024 k L w hLw hwb hwidth
      exact Or.inl ⟨hmw, hwb, hkb, hwidth3⟩
    · have hcube' : (d + 1) ^ 2 < (m + w) ^ 3 := by omega
      have hTsq := Nat.pow_lt_pow_left hband (by decide : 2 ≠ 0)
      have hdinc := Nat.pow_le_pow_left (by omega : d ≤ d + 1) 2
      have hrcube := Nat.pow_lt_pow_left (by omega : m + w < 2 * w) (by decide : 3 ≠ 0)
      have hTw : T ^ 2 < 32 * w ^ 3 := by nlinarith
      have hratio := block_ratio_width_bound m w L d (by omega) hL hLw hmw hrd heq
      have hbounded := log_tail_b m w L T hw hT hLw hmw hTw hgap hratio
      exact Or.inr (Or.inl hbounded.2)
  · have hwm : w ≤ m := by omega
    by_cases hm26 : 26 ≤ m
    · have hwidth3 := first_size_branch_width_bound m w L d T (by omega)
        hL hLw hwm ht hprod heq
      have hwb := log_tail_c m w L T k hw hT hk hkw hsize hwidth3 hgap hklog hTk
      have hkb := parameter_bound_2048 k L w hLw hwb hwidth
      have hwidthk := large_middle_width_bound m w L d T k hm26 hk (by omega)
        hLw hwm ht hdef heq
      exact Or.inr (Or.inr (Or.inl ⟨hm26, hwm, hwb, hkb, hwidthk, hwidth3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, hwm⟩))


theorem standardized_domains (m k w L d T : ℕ)
    (hm : 5 ≤ m) (hk : 2 ≤ k) (hkm : k < m) (hL : 2 ≤ L) (hLw : L < w)
    (hrd : m + w ≤ d) (ht : T = d + L + 1) (hdef : T = m.descFactorial k)
    (hband : T < 2 * d) (hslope : w < k * L)
    (hdiv : w.factorial ∣ (d + 1).ascFactorial L)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) :
    m ≤ w * (w + k) + k ∧
      2 ^ padicValNat 2 k.factorial ≤ L ∧
      padicValNat 2 w.factorial ≤ padicValNat 2 L.factorial + Nat.log 2 T ∧
      ((m < w ∧ w < 1024 ∧ k < 12 ∧ 3 * L ≤ 2 * w) ∨
        T ≤ 2000000 ∨
        (26 ≤ m ∧ w ≤ m ∧ w < 2048 ∧ k < 14 ∧ k * L ≤ 2 * w ∧ 3 * L ≤ 2 * w) ∨
        (m < 26 ∧ w ≤ m)) := by
  have ht' : m.descFactorial k = d + L + 1 := hdef.symm.trans ht
  have hwidth := left_width_lower hm hk hkm hL hLw hrd ht' hdiv heq
  have hsize := collision_size_bound m k w L d hk hkm hL hLw hslope ht' heq
  have hval := LtsH2.main_valuation_bound hdiv
  have hlog := Nat.log_mono_right (b := 2) (by omega : d + L ≤ T)
  have hval' : padicValNat 2 w.factorial ≤ padicValNat 2 L.factorial + Nat.log 2 T := by omega
  exact ⟨hsize, hwidth, hval',
    finite_domains m k w L d T hm hk hkm hL hLw hrd ht hdef hband hslope hdiv heq⟩

end LtsH1

namespace LtsH1Small

theorem desc_length_mono (m a b : ℕ) (hab : a ≤ b) (hbm : b ≤ m) :
    m.descFactorial a ≤ m.descFactorial b := by
  have hpos : 0 < (m - a).descFactorial (b - a) :=
    Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hbm a)
  have h := Nat.le_mul_of_pos_left (m.descFactorial a) hpos
  rwa [Nat.descFactorial_mul_descFactorial hab] at h

theorem desc_ge_two (m k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) :
    m * (m - 1) ≤ m.descFactorial k := by
  have h := desc_length_mono m 2 k hk hkm
  simpa only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.mul_one, Nat.mul_comm] using h

theorem desc_ge_factorial (m k : ℕ) (hkm : k < m) :
    (k + 1).factorial ≤ m.descFactorial k := by
  have hbase : (k + 1).descFactorial k = (k + 1).factorial := by
    have h := Nat.factorial_mul_descFactorial (n := k + 1) (k := k) (by omega)
    simpa only [show k + 1 - k = 1 by omega, Nat.factorial_one, Nat.one_mul] using h
  rw [← hbase]
  exact Nat.descFactorial_le k (by omega)

theorem small_T_parameter_bounds (m k T : ℕ) (hk : 2 ≤ k) (hkm : k < m)
    (hdef : T = m.descFactorial k) (hT : T ≤ 2000000) : m < 1415 ∧ k < 9 := by
  have hprod : m * (m - 1) ≤ T := by
    rw [hdef]
    exact desc_ge_two m k hk hkm.le
  have hm : m < 1415 := by
    by_contra h
    have hlow := Nat.mul_le_mul (by omega : 1415 ≤ m) (by omega : 1414 ≤ m - 1)
    norm_num at hlow
    omega
  have hfact : (k + 1).factorial ≤ T := by
    rw [hdef]
    exact desc_ge_factorial m k hkm
  have hk' : k < 9 := by
    by_contra h
    have hlow := Nat.factorial_le (by omega : 10 ≤ k + 1)
    have h10 : (10 : ℕ).factorial = 3628800 := by decide
    rw [h10] at hlow
    omega
  exact ⟨hm, hk'⟩

theorem prime_dvd_asc_of_mem (d L p : ℕ) (hp : p.Prime)
    (hdp : d < p) (hpL : p ≤ d + L) : p ∣ (d + 1).ascFactorial L := by
  have hdiv := hp.dvd_factorial.mpr hpL
  rw [← Nat.factorial_mul_ascFactorial d L] at hdiv
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact False.elim ((Nat.not_le_of_lt hdp) (hp.dvd_factorial.mp h))
  · exact h

theorem prime_gap_to_length (T d L r : ℕ) (hT : T = d + L + 1) (hrd : r ≤ d)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ (d + 1).ascFactorial L → p ≤ r)
    (hgap : ∃ p : ℕ, p.Prime ∧ p < T ∧ T ≤ p + 73) : L < 73 := by
  obtain ⟨p, hp, hpT, hTp⟩ := hgap
  have hpd : p ≤ d := by
    by_contra h
    have hdiv := prime_dvd_asc_of_mem d L p hp (by omega) (by omega)
    have hpr := hsmooth p hp hdiv
    omega
  omega

theorem small_T_width_bounds (w L d T : ℕ) (hL : L < 73)
    (hT : d + L ≤ T) (hTmax : T ≤ 2000000)
    (hdiv : w.factorial ∣ (d + 1).ascFactorial L) :
    w < 128 ∧ padicValNat 2 w.factorial ≤ padicValNat 2 L.factorial + 20 := by
  have hval := LtsH2.main_valuation_bound hdiv
  have hlog : Nat.log 2 (d + L) ≤ 20 := by
    have hm := Nat.log_mono_right (b := 2) (hT.trans hTmax)
    have hnum : Nat.log 2 2000000 = 20 := by decide
    simpa only [hnum] using hm
  have hval' : padicValNat 2 w.factorial ≤ padicValNat 2 L.factorial + 20 := by omega
  have hlower := LtsH2.factorial_val_lower w
  have hupper := padicValNat_factorial_le 2 L
  exact ⟨by omega, hval'⟩

end LtsH1Small

namespace LtsH1Small

def primeWitness (m k : ℕ) : ℕ :=
  match k with
  | 2 => ([5, 11, 19, 29, 41, 53, 71, 89, 109, 131, 151, 181, 199, 239, 271, 293,
    337, 379, 419, 461, 503, 547, 599, 647, 701, 751, 811, 863, 929, 991, 1051, 1117,
    1187, 1259, 1327, 1399, 1481, 1559, 1637, 1721, 1801, 1889, 1979, 2069, 2161, 2251, 2351, 2447,
    2549, 2647, 2753, 2861, 2969, 3079, 3191, 3301, 3413, 3539, 3659, 3779, 3889, 4027, 4159, 4289,
    4421, 4549, 4691, 4817, 4969, 5107, 5237, 5399, 5531, 5693, 5851, 5987, 6151, 6317, 6473, 6637,
    6803, 6971, 7129, 7309, 7481, 7649, 7829, 8009, 8179, 8369, 8543, 8741, 8929, 9109, 9311, 9497,
    9697, 9887, 10099, 10301, 10501, 10711, 10909, 11119, 11329, 11551, 11743, 11987, 12203, 12421, 12653, 12853,
    13109, 13339, 13567, 13799, 14033, 14251, 14519, 14759, 14983, 15241, 15497, 15749, 16001, 16253, 16493, 16763,
    17029, 17291, 17551, 17807, 18089, 18353, 18617, 18899, 19181, 19457, 19739, 20021, 20297, 20563, 20879, 21169,
    21433, 21751, 22051, 22349, 22643, 22943, 23251, 23561, 23869, 24179, 24481, 24799, 25121, 25439, 25759, 26053,
    26399, 26731, 27059, 27367, 27701, 28051, 28387, 28729, 29063, 29411, 29753, 30097, 30449, 30781, 31151, 31489,
    31859, 32213, 32579, 32941, 33301, 33647, 34039, 34403, 34781, 35153, 35531, 35899, 36277, 36671, 37049, 37441,
    37813, 38219, 38611, 38993, 39397, 39799, 40193, 40597, 40993, 41411, 41813, 42227, 42641, 43051, 43457, 43889,
    44293, 44729, 45139, 45569, 45989, 46439, 46867, 47303, 47741, 48179, 48619, 49057, 49499, 49943, 50387, 50849,
    51287, 51749, 52201, 52667, 53129, 53591, 54049, 54521, 54983, 55457, 55931, 56401, 56873, 57349, 57839, 58321,
    58789, 59281, 59779, 60259, 60761, 61253, 61751, 62233, 62743, 63247, 63743, 64237, 64763, 65269, 65789, 66301,
    66821, 67339, 67853, 68371, 68903, 69431, 69959, 70489, 71011, 71551, 72091, 72623, 73141, 73709, 74231, 74797,
    75347, 75883, 76441, 77003, 77557, 78101, 78653, 79241, 79801, 80369, 80933, 81509, 82073, 82651, 83231, 83791,
    84389, 84967, 85549, 86137, 86729, 87317, 87911, 88499, 89101, 89689, 90289, 90901, 91499, 92111, 92717, 93329,
    93941, 94547, 95153, 95789, 96401, 97021, 97651, 98269, 98909, 99529, 100169, 100801, 101429, 102079, 102701, 103357,
    104003, 104651, 105277, 105943, 106591, 107251, 107903, 108557, 109229, 109891, 110543, 111217, 111871, 112559, 113227, 113903,
    114577, 115259, 115933, 116593, 117281, 117991, 118673, 119363, 120049, 120749, 121447, 122149, 122849, 123551, 124249, 124951,
    125669, 126359, 127081, 127781, 128521, 129229, 129959, 130681, 131381, 132113, 132859, 133583, 134293, 135049, 135787, 136523,
    137251, 138007, 138739, 139501, 140249, 140989, 141731, 142501, 143261, 144013, 144779, 145531, 146299, 147047, 147827, 148609,
    149381, 150151, 150929, 151703, 152461, 153271, 154043, 154841, 155627, 156419, 157211, 158003, 158791, 159589, 160397, 161201,
    161999, 162791, 163613, 164429, 165233, 166043, 166871, 167683, 168499, 169327, 170141, 170971, 171803, 172633, 173431, 174299,
    175141, 175979, 176819, 177647, 178501, 179351, 180181, 181039, 181891, 182747, 183611, 184463, 185327, 186191, 187049, 187921,
    188779, 189653, 190529, 191353, 192271, 193153, 194027, 194917, 195791, 196687, 197573, 198469, 199357, 200237, 201151, 202049,
    202949, 203843, 204751, 205661, 206551, 207479, 208391, 209299, 210209, 211129, 212057, 212981, 213901, 214831, 215753, 216679,
    217619, 218551, 219491, 220421, 221327, 222311, 223253, 224201, 225149, 226099, 227027, 227993, 228961, 229903, 230873, 231841,
    232801, 233759, 234733, 235699, 236681, 237631, 238627, 239597, 240589, 241567, 242551, 243539, 244529, 245519, 246511, 247501,
    248483, 249499, 250499, 251501, 252481, 253507, 254519, 255523, 256541, 257539, 258569, 259583, 260609, 261631, 262651, 263677,
    264697, 265739, 266767, 267803, 268841, 269879, 270913, 271939, 273001, 274033, 275087, 276137, 277183, 278237, 279311, 280351,
    281429, 282487, 283553, 284593, 285673, 286753, 287821, 288877, 289973, 291043, 292133, 293221, 294293, 295387, 296479, 297533,
    298651, 299749, 300851, 301949, 303049, 304151, 305243, 306359, 307451, 308573, 309677, 310801, 311897, 313037, 314159, 315281,
    316403, 317503, 318653, 319763, 320911, 322051, 323149, 324329, 325463, 326611, 327739, 328901, 330047, 331183, 332317, 333503,
    334661, 335813, 336977, 338141, 339289, 340453, 341629, 342803, 343963, 345143, 346331, 347509, 348671, 349871, 351053, 352237,
    353429, 354619, 355811, 356999, 358201, 359389, 360593, 361799, 362987, 364193, 365419, 366607, 367841, 369029, 370261, 371479,
    372709, 373909, 375149, 376373, 377599, 378823, 380071, 381301, 382541, 383777, 385013, 386249, 387503, 388727, 389999, 391249,
    392489, 393749, 394993, 396269, 397519, 398771, 400051, 401321, 402587, 403849, 405091, 406403, 407669, 408959, 410239, 411503,
    412793, 414083, 415379, 416659, 417961, 419249, 420551, 421847, 423133, 424451, 425713, 427043, 428369, 429679, 430987, 432301,
    433607, 434939, 436253, 437557, 438899, 440227, 441557, 442879, 444209, 445541, 446891, 448207, 449569, 450899, 452239, 453601,
    454943, 456293, 457651, 458993, 460349, 461717, 463033, 464437, 465799, 467171, 468527, 469907, 471281, 472643, 474029, 475403,
    476783, 478171, 479543, 480941, 482323, 483719, 485101, 486503, 487897, 489299, 490697, 492083, 493481, 494903, 496313, 497729,
    499141, 500527, 501971, 503389, 504799, 506213, 507641, 509071, 510481, 511939, 513371, 514793, 516233, 517639, 519119, 520549,
    521999, 523433, 524899, 526307, 527789, 529241, 530711, 532163, 533593, 535061, 536533, 538019, 539479, 540907, 542401, 543901,
    545371, 546859, 548323, 549817, 551297, 552791, 554269, 555767, 557261, 558731, 560249, 561733, 563249, 564713, 566233, 567761,
    569269, 570743, 572281, 573791, 575317, 576791, 578353, 579881, 581393, 582931, 584447, 585989, 587519, 589049, 590573, 592129,
    593651, 595207, 596749, 598261, 599843, 601397, 602951, 604481, 606059, 607619, 609179, 610741, 612301, 613861, 615437, 616999,
    618581, 620117, 621721, 623303, 624859, 626443, 628051, 629623, 631229, 632813, 634397, 635989, 637601, 639181, 640793, 642373,
    643991, 645611, 647219, 648803, 650413, 652039, 653659, 655289, 656891, 658507, 660137, 661777, 663409, 665039, 666671, 668303,
    669937, 671557, 673207, 674857, 676493, 678133, 679793, 681449, 683087, 684751, 686363, 688067, 689723, 691381, 693041, 694721,
    696379, 698053, 699719, 701401, 703081, 704747, 706427, 708119, 709799, 711479, 713177, 714869, 716549, 718241, 719951, 721631,
    723337, 725041, 726751, 728437, 730157, 731869, 733591, 735283, 737017, 738721, 740429, 742153, 743891, 745631, 747343, 749083,
    750817, 752527, 754289, 756023, 757763, 759503, 761251, 763001, 764723, 766487, 768241, 769999, 771739, 773501, 775273, 777041,
    778793, 780553, 782339, 784109, 785879, 787649, 789419, 791209, 792989, 794749, 796553, 798331, 800123, 801883, 803687, 805501,
    807299, 809093, 810893, 812701, 814501, 816271, 818113, 819913, 821741, 823553, 825361, 827161, 829001, 830827, 832639, 834469,
    836299, 838139, 839963, 841801, 843629, 845459, 847309, 849161, 850979, 852851, 854683, 856549, 858397, 860239, 862097, 863959,
    865829, 867689, 869551, 871393, 873263, 875141, 877027, 878893, 880751, 882659, 884537, 886421, 888287, 890177, 892079, 893939,
    895861, 897751, 899617, 901547, 903449, 905347, 907237, 909151, 911063, 912979, 914891, 916787, 918683, 920609, 922549, 924463,
    926399, 928331, 930229, 932189, 934121, 936053, 937991, 939923, 941861, 943801, 945739, 947659, 949649, 951589, 953551, 955501,
    957433, 959389, 961339, 963341, 965303, 967261, 969239, 971207, 973177, 975151, 977107, 979109, 981077, 983069, 985027, 987029,
    989029, 991009, 993011, 994997, 997001, 998989, 1000999, 1003001, 1004987, 1006991, 1009007, 1011029, 1013041, 1015051, 1017061, 1019077,
    1021093, 1023107, 1025153, 1027181, 1029209, 1031231, 1033271, 1035301, 1037339, 1039351, 1041373, 1043453, 1045493, 1047551, 1049599, 1051649,
    1053697, 1055741, 1057807, 1059857, 1061917, 1063987, 1066049, 1068113, 1070189, 1072231, 1074329, 1076401, 1078471, 1080559, 1082629, 1084711,
    1086791, 1088851, 1090979, 1093069, 1095161, 1097237, 1099337, 1101439, 1103549, 1105651, 1107751, 1109861, 1111967, 1114063, 1116187, 1118303,
    1120391, 1122533, 1124659, 1126781, 1128901, 1131023, 1133159, 1135283, 1137407, 1139549, 1141667, 1143829, 1145899, 1148111, 1150249, 1152397,
    1154539, 1156699, 1158847, 1161001, 1163159, 1165303, 1167473, 1169633, 1171801, 1173961, 1176137, 1178297, 1180477, 1182611, 1184797, 1187009,
    1189189, 1191353, 1193537, 1195741, 1197929, 1200109, 1202303, 1204493, 1206701, 1208873, 1211087, 1213301, 1215499, 1217687, 1219919, 1222129,
    1224337, 1226549, 1228763, 1230967, 1233209, 1235431, 1237627, 1239877, 1242107, 1244333, 1246561, 1248799, 1251037, 1253279, 1255519, 1257749,
    1259983, 1262237, 1264499, 1266743, 1269001, 1271251, 1273507, 1275751, 1278029, 1280291, 1282543, 1284793, 1287071, 1289341, 1291603, 1293899,
    1296181, 1298387, 1300727, 1303013, 1305301, 1307591, 1309877, 1312169, 1314451, 1316743, 1319033, 1321349, 1323649, 1325941, 1328237, 1330559,
    1332853, 1335167, 1337489, 1339781, 1342111, 1344407, 1346753, 1349077, 1351403, 1353713, 1356059, 1358387, 1360699, 1363051, 1365383, 1367713,
    1370069, 1372411, 1374749, 1377071, 1379449, 1381769, 1384139, 1386499, 1388837, 1391207, 1393577, 1395923, 1398289, 1400669, 1403021, 1405403,
    1407751, 1410139, 1412527, 1414849, 1417279, 1419643, 1422023, 1424441, 1426811, 1429201, 1431607, 1433989, 1436387, 1438793, 1441199, 1443587,
    1446001, 1448411, 1450819, 1453223, 1455613, 1458053, 1460467, 1462883, 1465301, 1467703, 1470151, 1472579, 1475003, 1477409, 1479871, 1482301,
    1484741, 1487179, 1489613, 1492019, 1494481, 1496941, 1499389, 1501849, 1504297, 1506749, 1509203, 1511669, 1514101, 1516591, 1519051, 1521497,
    1523987, 1526449, 1528897, 1531379, 1533881, 1536349, 1538839, 1541317, 1543793, 1546291, 1548779, 1551269, 1553753, 1556251, 1558729, 1561247,
    1563743, 1566251, 1568741, 1571239, 1573753, 1576277, 1578779, 1581299, 1583809, 1586339, 1588859, 1591367, 1593899, 1596389, 1598953, 1601489,
    1604021, 1606547, 1609087, 1611613, 1614157, 1616711, 1619249, 1621793, 1624349, 1626893, 1629451, 1631989, 1634557, 1637093, 1639663, 1642231,
    1644791, 1647361, 1649927, 1652509, 1655077, 1657651, 1660231, 1662803, 1665343, 1667969, 1670551, 1673137, 1675721, 1678319, 1680907, 1683503,
    1686071, 1688681, 1691297, 1693891, 1696501, 1699111, 1701719, 1704299, 1706927, 1709527, 1712171, 1714789, 1717399, 1720031, 1722653, 1725259,
    1727903, 1730507, 1733159, 1735771, 1738433, 1741079, 1743713, 1746343, 1749001, 1751647, 1754293, 1756943, 1759579, 1762247, 1764901, 1767569,
    1770221, 1772873, 1775551, 1778221, 1780879, 1783553, 1786229, 1788901, 1791563, 1794257, 1796911, 1799621, 1802293, 1804991, 1807643, 1810363,
    1813039, 1815739, 1818451, 1821139, 1823849, 1826549, 1829249, 1831939, 1834669, 1837379, 1840087, 1842803, 1845521, 1848233, 1850951, 1853671,
    1856363, 1859119, 1861859, 1864589, 1867321, 1870049, 1872769, 1875529, 1878263, 1880993, 1883743, 1886471, 1889221, 1891997, 1894741, 1897481,
    1900253, 1903007, 1905779, 1908527, 1911289, 1914067, 1916839, 1919591, 1922353, 1925149, 1927909, 1930693, 1933471, 1936237, 1939039, 1941839,
    1944583, 1947419, 1950211, 1953001, 1955801, 1958591, 1961381, 1964189, 1966999, 1969811, 1972613, 1975427, 1978219, 1981037, 1983871, 1986689,
    1989499, 1992307, 1995143, 1997969] : List ℕ).getD (m - 3) 0
  | 3 => ([23, 59, 113, 199, 331, 503, 719, 983, 1319, 1709, 2179, 2729, 3359, 4079, 4889, 5813,
    6833, 7963, 9239, 10613, 12143, 13799, 15583, 17539, 19609, 21911, 24359, 26959, 29759, 32719, 35899, 39251,
    42839, 46619, 50599, 54833, 59273, 63949, 68879, 74027, 79451, 85133, 91079, 97283, 103769, 110543, 117577, 124919,
    132589, 140551, 148817, 157393, 166319, 175543, 185131, 195053, 205319, 215939, 226913, 238261, 249973, 262079, 274529, 287393,
    300691, 314359, 328439, 342929, 357839, 373171, 388937, 405143, 421783, 438899, 456451, 474443, 492911, 511909, 531359, 551281,
    571699, 592609, 613999, 635969, 658403, 681371, 704867, 728899, 753463, 778579, 804259, 830483, 857273, 884617, 912559, 941093,
    970147, 999883, 1030181, 1061101, 1092601, 1124759, 1157503, 1190899, 1224919, 1259603, 1294849, 1330873, 1367519, 1404811, 1442783, 1481413,
    1520759, 1560749, 1601489, 1642909, 1685039, 1727851, 1771423, 1815707, 1860743, 1906481, 1952989] : List ℕ).getD (m - 4) 0
  | 4 => ([113, 359, 839, 1669, 3023, 5039, 7919, 11867, 17159, 24023, 32749, 43669, 57119, 73433, 93001, 116279,
    143629, 175543, 212507, 255023, 303593, 358793, 421189, 491377, 570013, 657719, 755147, 863017, 982067, 1113019, 1256621, 1413691,
    1585033, 1771559, 1973999] : List ℕ).getD (m - 5) 0
  | 5 => ([719, 2503, 6719, 15107, 30223, 55439, 95027, 154439, 240209, 360337, 524149, 742559, 1028149, 1395347, 1860479] : List ℕ).getD (m - 6) 0
  | 6 => ([5039, 20149, 60457, 151189, 332623, 665279, 1235503] : List ℕ).getD (m - 7) 0
  | 7 => ([40289, 181439, 604787, 1663183] : List ℕ).getD (m - 8) 0
  | 8 => ([362867, 1814383] : List ℕ).getD (m - 9) 0
  | _ => 0

def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all
    (fun q => decide (q < 2) || !(p % q == 0))

theorem trialPrime_sound {p : ℕ} (h : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1, ?_⟩
  intro q hq hqs hdvd
  have hh := List.all_eq_true.mp h.2 q (List.mem_range.mpr (by omega))
  simp [show ¬q < 2 by omega, Nat.mod_eq_zero_of_dvd hdvd] at hh


theorem trialPrime_complete {p : ℕ} (hp : p.Prime) : trialPrime p = true := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, List.all_eq_true.mpr ?_⟩
  intro q hq
  by_cases hq2 : q < 2
  · simp [hq2]
  · have hqs : q ≤ Nat.sqrt p := by have := List.mem_range.mp hq; omega
    have hn := (Nat.prime_def_le_sqrt.mp hp).2 q (by omega) hqs
    have hmod : p % q ≠ 0 := by exact fun h => hn (Nat.dvd_of_mod_eq_zero h)
    simp [hq2, hmod]

def smallPrimes : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
    137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
    313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
    617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
    727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
    1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
    1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
    1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409]

def primeCoverageCertificate : Bool :=
  (List.range 1415).all fun p => !trialPrime p || decide (p ∈ smallPrimes)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 20000 in
theorem primeCoverageCertificate_correct : primeCoverageCertificate = true := by decide +kernel

theorem small_prime_mem {p : ℕ} (hp : p.Prime) (hbound : p < 1415) : p ∈ smallPrimes := by
  have hc := primeCoverageCertificate_correct
  dsimp only [primeCoverageCertificate] at hc
  have hh := List.all_eq_true.mp hc p (List.mem_range.mpr hbound)
  simpa [trialPrime_complete hp] using hh

def fastTrialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 2000000) && smallPrimes.all
    (fun q => decide (p < q * q) || !(p % q == 0))

theorem fastTrialPrime_sound {p : ℕ} (h : fastTrialPrime p = true) : p.Prime := by
  simp only [fastTrialPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1.1, ?_⟩
  intro m hm hms hmp
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqm
  have hqs : q ≤ Nat.sqrt p := hqle.trans hms
  have hsq : q * q ≤ p := Nat.le_sqrt.mp hqs
  have hqb : q < 1415 := by nlinarith [h.1.2]
  have hh := List.all_eq_true.mp h.2 q (small_prime_mem hq hqb)
  have hmod := Nat.mod_eq_zero_of_dvd (hqm.trans hmp)
  simp [show ¬p < q * q by omega, hmod] at hh

def primeGapRow (m : ℕ) : Bool :=
  (List.range 9).all fun k =>
    if 2 ≤ k ∧ k < m ∧ m.descFactorial k ≤ 2000000 then
      fastTrialPrime (primeWitness m k) &&
        decide (primeWitness m k < m.descFactorial k ∧
          m.descFactorial k ≤ primeWitness m k + 73)
    else true

def primeGapCertificate : Bool := (List.range 1415).all primeGapRow

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 20000 in
theorem primeGapCertificate_correct : primeGapCertificate = true := by
  unfold primeGapCertificate
  apply List.all_eq_true.mpr
  intro m hm
  have hm' : m < 1415 := List.mem_range.mp hm
  interval_cases m <;> decide +kernel

theorem prime_near_top (m k : ℕ) (hm : m < 1415) (hk : 2 ≤ k)
    (hkm : k < m) (hk9 : k < 9) (hT : m.descFactorial k ≤ 2000000) :
    ∃ p : ℕ, p.Prime ∧ p < m.descFactorial k ∧ m.descFactorial k ≤ p + 73 := by
  have hc := primeGapCertificate_correct
  dsimp only [primeGapCertificate] at hc
  have hr := List.all_eq_true.mp hc m (List.mem_range.mpr hm)
  dsimp only [primeGapRow] at hr
  have hh := List.all_eq_true.mp hr k (List.mem_range.mpr hk9)
  rw [if_pos ⟨hk, hkm, hT⟩] at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨primeWitness m k, fastTrialPrime_sound hh.1, hh.2⟩

end LtsH1Small

namespace LtsH1

theorem linear_pow_lower (x k L : ℕ) :
    x ^ L * (x + L * k) ≤ x * (x + k) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hmul := Nat.mul_le_mul_right (x + k) ih
    have hnonneg : 0 ≤ x ^ L * L * k * k := Nat.zero_le _
    simp only [pow_succ] at *
    nlinarith

theorem power_ratio_lower (x k w L : ℕ) (hx : 0 < x) (hw : w < k * L) :
    x ^ L * (x + k + w) < (x + k) ^ (L + 1) := by
  have hb := linear_pow_lower x k L
  have hlinear : x * (x + k + w) < (x + k) * (x + L * k) := by
    nlinarith
  have hpos : 0 < x ^ L := by positivity
  have hp := Nat.mul_lt_mul_of_pos_left hlinear hpos
  have hb' := Nat.mul_le_mul_right (x + k) hb
  apply (Nat.mul_lt_mul_left hx).mp
  rw [pow_succ]
  nlinarith

theorem scaled_desc_le (x y T T' : ℕ) (hxy : x ≤ y) (hTT : T ≤ T')
    (hscale : x * T' = y * T) (L : ℕ) (hL : L < T) :
    y ^ L * (T - 1).descFactorial L ≤
      x ^ L * (T' - 1).descFactorial L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hi := ih (by omega)
    have hleft : T - 1 - L + (L + 1) = T := by omega
    have hright : T' - 1 - L + (L + 1) = T' := by omega
    have hf : y * (T - 1 - L) ≤ x * (T' - 1 - L) := by
      nlinarith
    simp only [Nat.descFactorial_succ, pow_succ]
    calc
      _ = (y * (T - 1 - L)) * (y ^ L * (T - 1).descFactorial L) := by ring
      _ ≤ (x * (T' - 1 - L)) * (x ^ L * (T' - 1).descFactorial L) :=
        Nat.mul_le_mul hf hi
      _ = _ := by ring

theorem upper_ratio_bound (m k L : ℕ) (hkm : k ≤ m) (hL : L < m.descFactorial k) :
    (m + 1) ^ L * (m.descFactorial k - 1).descFactorial L ≤
      (m + 1 - k) ^ L * ((m + 1).descFactorial k - 1).descFactorial L := by
  have hr := Nat.succ_descFactorial m k
  have hpos : 0 < m + 1 - k := by omega
  have hT : m.descFactorial k ≤ (m + 1).descFactorial k := by
    apply (Nat.mul_le_mul_left_iff hpos).mp
    calc
      _ ≤ (m + 1) * m.descFactorial k := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = _ := hr.symm
  exact scaled_desc_le (m + 1 - k) (m + 1) (m.descFactorial k)
    ((m + 1).descFactorial k) (by omega) hT hr L hL

theorem block_ratio_step (m k w L : ℕ) (hkm : k ≤ m) (hw : w < k * L)
    (hL : L < m.descFactorial k) :
    (m + 2).ascFactorial w * (m.descFactorial k - 1).descFactorial L <
      (m + 1).ascFactorial w * ((m + 1).descFactorial k - 1).descFactorial L := by
  have hpow := power_ratio_lower (m + 1 - k) k w L (by omega) hw
  have hy : m + 1 - k + k = m + 1 := by omega
  rw [hy] at hpow
  have hb := upper_ratio_bound m k L hkm hL
  have hp : 0 < (m.descFactorial k - 1).descFactorial L :=
    Nat.descFactorial_pos.mpr (by omega)
  have hxbase : 0 < m + 1 - k := by omega
  have hx : 0 < (m + 1 - k) ^ L := by positivity
  have hratio : (m + 1 + w) * (m.descFactorial k - 1).descFactorial L <
      (m + 1) * ((m + 1).descFactorial k - 1).descFactorial L := by
    apply (Nat.mul_lt_mul_left hx).mp
    calc
      _ = ((m + 1 - k) ^ L * (m + 1 + w)) *
          (m.descFactorial k - 1).descFactorial L := by ring
      _ < (m + 1) ^ (L + 1) * (m.descFactorial k - 1).descFactorial L :=
        Nat.mul_lt_mul_of_pos_right hpow hp
      _ = (m + 1) * ((m + 1) ^ L * (m.descFactorial k - 1).descFactorial L) := by
        rw [pow_succ]; ring
      _ ≤ (m + 1) * ((m + 1 - k) ^ L *
          ((m + 1).descFactorial k - 1).descFactorial L) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have hr := Nat.succ_ascFactorial (m + 1) w
  have hD : 0 < (m + 1).ascFactorial w := Nat.ascFactorial_pos _ _
  apply (Nat.mul_lt_mul_left (show 0 < m + 1 by omega)).mp
  calc
    _ = ((m + 1) * (m + 2).ascFactorial w) *
        (m.descFactorial k - 1).descFactorial L := by ring
    _ = (m + 1).ascFactorial w *
        ((m + 1 + w) * (m.descFactorial k - 1).descFactorial L) := by
      rw [show m + 2 = m + 1 + 1 by omega, hr]; ring
    _ < (m + 1).ascFactorial w *
        ((m + 1) * ((m + 1).descFactorial k - 1).descFactorial L) :=
      Nat.mul_lt_mul_of_pos_left hratio hD
    _ = _ := by ring

theorem block_ratio_step_le (m k w L : ℕ) (hkm : k ≤ m) (hw : w < k * L) :
    (m + 2).ascFactorial w * (m.descFactorial k - 1).descFactorial L ≤
      (m + 1).ascFactorial w * ((m + 1).descFactorial k - 1).descFactorial L := by
  by_cases hL : L < m.descFactorial k
  · exact (block_ratio_step m k w L hkm hw hL).le
  · have hLpos : 0 < L := by
      by_contra h
      have : L = 0 := by omega
      simp [this] at hw
    have hz : (m.descFactorial k - 1).descFactorial L = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hz]
    simp

theorem cross_mono_of_step (A B : ℕ → ℕ) (d : ℕ)
    (hB : ∀ n, d ≤ n → 0 < B n)
    (hstep : ∀ n, d ≤ n → A n * B (n + 1) ≤ A (n + 1) * B n)
    {m n : ℕ} (hdm : d ≤ m) (hmn : m ≤ n) : A m * B n ≤ A n * B m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hdn : d ≤ n := hdm.trans hmn
    apply (Nat.mul_le_mul_left_iff (hB n hdn)).mp
    calc
      _ = (A m * B n) * B (n + 1) := by ring
      _ ≤ (A n * B m) * B (n + 1) := Nat.mul_le_mul_right _ ih
      _ = B m * (A n * B (n + 1)) := by ring
      _ ≤ B m * (A (n + 1) * B n) := Nat.mul_le_mul_left _ (hstep n hdn)
      _ = _ := by ring

theorem boundary_no_collision (m k w L : ℕ) (hkm : k < m) (hw : w < k * L)
    (hcut : (k + 1).ascFactorial w ≤ (k.descFactorial k - 1).descFactorial L ∨
      ∃ s, k ≤ s ∧
        (s.descFactorial k - 1).descFactorial L < (s + 1).ascFactorial w ∧
        (s + 2).ascFactorial w < ((s + 1).descFactorial k - 1).descFactorial L) :
    (m + 1).ascFactorial w ≠ (m.descFactorial k - 1).descFactorial L := by
  let A : ℕ → ℕ := fun n => (n.descFactorial k - 1).descFactorial L
  let B : ℕ → ℕ := fun n => (n + 1).ascFactorial w
  have hB (n : ℕ) (_ : k ≤ n) : 0 < B n := Nat.ascFactorial_pos _ _
  have hstep (n : ℕ) (hn : k ≤ n) : A n * B (n + 1) ≤ A (n + 1) * B n := by
    simpa [A, B, Nat.add_assoc, Nat.mul_comm] using block_ratio_step_le n k w L hn hw
  have hmono {i j : ℕ} (hi : k ≤ i) (hij : i ≤ j) : A i * B j ≤ A j * B i :=
    cross_mono_of_step A B k hB hstep hi hij
  change B m ≠ A m
  change B k ≤ A k ∨ ∃ s, k ≤ s ∧ A s < B s ∧ B (s + 1) < A (s + 1) at hcut
  intro heq
  have hBm := hB m hkm.le
  have heq' : A m = B m := heq.symm
  rcases hcut with hzero | ⟨s, hks, hlo, hhi⟩
  · have hLpos : 0 < L := by
      by_contra h
      have : L = 0 := by omega
      simp [this] at hw
    have hAk : 0 < A k := lt_of_lt_of_le (hB k le_rfl) hzero
    have hL : L < k.descFactorial k := by
      have hl := Nat.descFactorial_pos.mp hAk
      omega
    have hs : A k * B (k + 1) < A (k + 1) * B k := by
      simpa [A, B, Nat.add_assoc, Nat.mul_comm] using block_ratio_step k k w L le_rfl hw hL
    have hnext : B (k + 1) < A (k + 1) := by nlinarith
    have hm := hmono (show k ≤ k + 1 by omega) (show k + 1 ≤ m by omega)
    rw [heq'] at hm
    nlinarith
  · by_cases hms : m ≤ s
    · have hm := hmono hkm.le hms
      rw [heq'] at hm
      nlinarith
    · have hm := hmono (show k ≤ s + 1 by omega) (show s + 1 ≤ m by omega)
      rw [heq'] at hm
      nlinarith

end LtsH1

namespace LtsH1

def crossingRowData : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 3, 2 => (2, 3, 1, 4)
  | 3, 3 => (2, 2, 1, 3)
  | 4, 2 => (3, 3, 1, 4)
  | 4, 3 => (2, 3, 3, 28)
  | 5, 2 => (3, 3, 3, 39)
  | 5, 3 => (2, 4, 7, 840)
  | 6, 2 => (4, 3, 3, 38)
  | 6, 3 => (3, 3, 7, 221)
  | 7, 2 => (4, 4, 7, 1115)
  | 7, 3 => (3, 3, 15, 1767)
  | 8, 2 => (5, 4, 7, 1112)
  | 8, 3 => (3, 4, 31, 210014)
  | 9, 2 => (5, 4, 15, 17791)
  | 9, 3 => (4, 3, 31, 14127)
  | 9, 4 => (8, 1, 1, 0)
  | 9, 5 => (8, 1, 1, 0)
  | 10, 2 => (6, 4, 15, 17770)
  | 10, 3 => (4, 4, 63, 3359851)
  | 10, 4 => (8, 1, 3, 0)
  | 10, 5 => (8, 1, 3, 0)
  | 11, 2 => (6, 5, 31, 4364596)
  | 11, 3 => (4, 5, 127, 3326219510)
  | 11, 4 => (8, 3, 7, 4)
  | 11, 5 => (8, 1, 7, 0)
  | 12, 2 => (7, 4, 31, 284301)
  | 12, 3 => (5, 4, 127, 53757290)
  | 12, 4 => (8, 3, 15, 36)
  | 12, 5 => (8, 1, 15, 0)
  | 13, 2 => (7, 5, 63, 173219194)
  | 13, 3 => (5, 4, 255, 860112255)
  | 13, 4 => (8, 3, 31, 292)
  | 13, 5 => (8, 1, 31, 0)
  | 14, 2 => (8, 5, 63, 173219120)
  | 14, 3 => (5, 5, 511, 3406047648095)
  | 14, 4 => (8, 3, 63, 2340)
  | 14, 5 => (8, 1, 63, 0)
  | 15, 2 => (8, 6, 127, 349068628832)
  | 15, 3 => (6, 4, 511, 13761795725)
  | 15, 4 => (8, 3, 127, 18724)
  | 15, 5 => (8, 1, 127, 0)
  | 16, 2 => (9, 5, 127, 5543010676)
  | 16, 3 => (6, 5, 1023, 110093036330325)
  | 16, 4 => (8, 3, 255, 1198373)
  | 16, 5 => (8, 3, 255, 5)
  | 17, 2 => (9, 6, 255, 22340391969767)
  | 17, 3 => (6, 6, 2047, 3531965879209722665)
  | 17, 4 => (8, 3, 511, 9586989)
  | 17, 5 => (8, 3, 511, 45)
  | 17, 6 => (16, 1, 1, 0)
  | 17, 7 => (16, 1, 1, 0)
  | 18, 2 => (10, 5, 255, 177376339383)
  | 18, 3 => (7, 5, 2047, 4648877035822417)
  | 18, 4 => (8, 3, 1023, 613566766)
  | 18, 5 => (8, 3, 1023, 45)
  | 18, 6 => (16, 1, 3, 0)
  | 18, 7 => (16, 1, 3, 0)
  | 19, 2 => (10, 6, 511, 1434182041781422)
  | 19, 3 => (7, 5, 4095, 148764065145233818)
  | 19, 4 => (8, 3, 2047, 4908534126)
  | 19, 5 => (8, 3, 2047, 365)
  | 19, 6 => (16, 1, 7, 0)
  | 19, 7 => (16, 1, 7, 0)
  | 20, 2 => (11, 5, 511, 5710401547771)
  | 20, 3 => (7, 6, 8191, 19189298724111560516660)
  | 20, 4 => (8, 3, 4095, 39268273015)
  | 20, 5 => (8, 3, 4095, 2926)
  | 20, 6 => (16, 1, 15, 0)
  | 20, 7 => (16, 1, 15, 0)
  | 21, 2 => (11, 6, 1023, 91787719376164214)
  | 21, 3 => (8, 5, 8191, 4760450084647444886)
  | 21, 4 => (8, 4, 8191, 1200959900636520)
  | 21, 5 => (8, 3, 8191, 2926)
  | 21, 6 => (16, 1, 31, 0)
  | 21, 7 => (16, 1, 31, 0)
  | 22, 2 => (12, 6, 1023, 109802117885641824)
  | 22, 3 => (8, 6, 16383, 1228115118343138781996001)
  | 22, 4 => (8, 4, 16383, 19215358410184313)
  | 22, 5 => (8, 3, 16383, 23415)
  | 22, 6 => (16, 1, 63, 0)
  | 22, 7 => (16, 1, 63, 0)
  | 23, 2 => (12, 6, 2047, 7027335544664028734)
  | 23, 3 => (8, 7, 32767, 1277632101017500683212974918081)
  | 23, 4 => (8, 4, 32767, 307445734562948746)
  | 23, 5 => (8, 3, 32767, 187255)
  | 23, 6 => (16, 1, 127, 0)
  | 23, 7 => (16, 1, 127, 0)
  | 24, 2 => (13, 6, 2047, 7027335544664024356)
  | 24, 3 => (9, 5, 32767, 4874700885578363447770)
  | 24, 4 => (8, 4, 65535, 4919131753007114140)
  | 24, 5 => (8, 4, 65535, 89478760)
  | 24, 6 => (16, 1, 255, 0)
  | 24, 7 => (16, 1, 255, 0)
  | 25, 2 => (13, 7, 4095, 913833763046801738583495)
  | 25, 3 => (9, 6, 65535, 5030359524715482050346665128)
  | 25, 4 => (8, 4, 131071, 78706108047845386414)
  | 25, 5 => (8, 4, 131071, 89478776)
  | 25, 6 => (16, 1, 511, 0)
  | 25, 7 => (16, 1, 511, 0)
  | 26, 2 => (14, 6, 4095, 449749474858480235945)
  | 26, 3 => (9, 7, 131071, 20932724343069550601573245833677774)
  | 26, 4 => (8, 5, 262143, 159734198617468458036863345)
  | 26, 5 => (8, 4, 262143, 1431660153)
  | 26, 6 => (16, 1, 1023, 0)
  | 26, 7 => (16, 1, 1023, 0)
  | 27, 2 => (14, 7, 8191, 116970721669990622263824209)
  | 27, 3 => (10, 5, 131071, 4991693706832208701207103)
  | 27, 4 => (8, 5, 524287, 5111494355758990657178543541)
  | 27, 5 => (8, 4, 524287, 22906496906)
  | 27, 6 => (16, 1, 2047, 0)
  | 27, 7 => (16, 1, 2047, 0)
  | 28, 2 => (15, 6, 8191, 28785119312447324624494)
  | 28, 3 => (10, 6, 262143, 20604352613234614196674027382128)
  | 28, 4 => (8, 5, 1048575, 163567819384287701028639615483)
  | 28, 5 => (8, 4, 1048575, 366503946123)
  | 28, 6 => (16, 1, 4095, 0)
  | 28, 7 => (16, 1, 4095, 0)
  | 29, 2 => (15, 7, 16383, 14972403489486247045735207259)
  | 29, 3 => (10, 7, 524287, 342961755636851517056175492320890981853)
  | 29, 4 => (8, 6, 2097151, 5401307411443467674040119576754439268)
  | 29, 5 => (8, 4, 2097151, 366504999068)
  | 29, 6 => (16, 1, 8191, 0)
  | 29, 7 => (16, 1, 8191, 0)
  | 30, 2 => (16, 6, 16383, 1842247635992161992652596)
  | 30, 3 => (11, 6, 524287, 1318678567247015308305661684409637)
  | 30, 4 => (8, 6, 4194303, 345683674332381931138567652912266794359)
  | 30, 5 => (8, 4, 4194303, 5864063137966)
  | 30, 6 => (16, 1, 16383, 0)
  | 30, 7 => (16, 1, 16383, 0)
  | 31, 2 => (16, 7, 32767, 1918943526732738320376917267301)
  | 31, 3 => (11, 6, 1048575, 84395428303808979731557948664645176)
  | 31, 4 => (8, 7, 8388607, 92063095264938766501019669327113784345885920619)
  | 31, 5 => (8, 5, 8388607, 185955082497664368)
  | 31, 6 => (16, 1, 32767, 0)
  | 31, 7 => (16, 1, 32767, 0)
  | 32, 2 => (17, 6, 32767, 118206080158401954995853305)
  | 32, 3 => (11, 7, 2097151, 5619085404354175255447198601939713947652205)
  | 32, 4 => (9, 6, 8388607, 22123755157272443592868329504840270529697)
  | 32, 5 => (8, 5, 16777215, 5950562605531932050)
  | 32, 6 => (16, 1, 65535, 0)
  | 32, 7 => (16, 1, 65535, 0)
  | 33, 2 => (17, 7, 65535, 286189590629093845851706690540912)
  | 33, 3 => (12, 6, 2097151, 5401307411443774702819708643635693035)
  | 33, 4 => (9, 6, 16777215, 1415920330065436389938850721826906577888620)
  | 33, 5 => (8, 5, 33554431, 5950562639925225942)
  | 33, 6 => (16, 1, 131071, 0)
  | 33, 7 => (16, 1, 131071, 0)
  | 34, 2 => (18, 6, 65535, 8803129243210081688380602559)
  | 34, 3 => (12, 7, 4194303, 719242931757334432697241420975658373726113345)
  | 34, 4 => (9, 7, 33554431, 1508361752820756750352703786375344375960963465350339)
  | 34, 5 => (8, 5, 67108863, 190418003377021824506)
  | 34, 6 => (16, 1, 262143, 0)
  | 34, 7 => (16, 1, 262143, 0)
  | 35, 2 => (18, 7, 131071, 36632267619866825382848090230708091)
  | 35, 3 => (12, 7, 8388607, 92063095264938807385246750769156819973392667262)
  | 35, 4 => (9, 8, 67108863, 6452959048318455067274388951225658046441096617760914215673730)
  | 35, 5 => (8, 6, 134217727, 98249209467379616552895584)
  | 35, 6 => (16, 3, 524287, 6)
  | 35, 7 => (16, 1, 524287, 0)
  | 36, 2 => (19, 7, 131071, 36632267619866825382848089960108742)
  | 36, 3 => (13, 6, 8388607, 22123755157273701182675721609099657946801)
  | 36, 4 => (10, 6, 67108863, 5799609671948027453189532555431787426145428839)
  | 36, 5 => (8, 6, 268435455, 6287949405894281060858516777)
  | 36, 6 => (16, 3, 1048575, 6)
  | 36, 7 => (16, 1, 1048575, 0)
  | 37, 2 => (19, 8, 262143, 612177319195712388862680517897566793183879)
  | 37, 3 => (13, 7, 16777215, 11784076193912167345311584098452000331582683828299)
  | 37, 4 => (10, 6, 134217727, 371175019004673757004130083547634395203496904309)
  | 37, 5 => (8, 6, 536870911, 402428761977233983427088020983)
  | 37, 6 => (16, 3, 2097151, 54)
  | 37, 7 => (16, 1, 2097151, 0)
  | 38, 2 => (20, 7, 262143, 4688930255342953648931930537682474060)
  | 38, 3 => (13, 8, 33554431, 25206871282493987494739683110684145309999959898169183644049)
  | 38, 4 => (10, 7, 268435455, 3163263866651555660515673410439806850306849522601834090192)
  | 38, 5 => (8, 7, 1073741823, 26165905428838116520149854651157970)
  | 38, 6 => (16, 3, 4194303, 438)
  | 38, 7 => (16, 1, 4194303, 0)
  | 39, 2 => (20, 8, 524287, 156717395043330367333757344672073528994051988)
  | 39, 3 => (14, 6, 33554431, 90618901124517598597898181284447836576761784)
  | 39, 4 => (10, 8, 536870911, 108262687792793157449956954702386047420279831908371608746645892965530)
  | 39, 5 => (8, 8, 2147483647, 437269513696678886341818116484984829255838)
  | 39, 6 => (16, 3, 8388607, 438)
  | 39, 7 => (16, 1, 8388607, 0)
  | 40, 2 => (21, 7, 524287, 600183113248736617179741223401747355219)
  | 40, 3 => (14, 7, 67108863, 193070304361067838821326463899717276396635163489325653)
  | 40, 4 => (11, 6, 536870911, 1520332877843143708688837594048522413420697634543150)
  | 40, 5 => (9, 6, 2147483647, 25755440766542974939263805482343)
  | 40, 6 => (16, 3, 16777215, 3510)
  | 40, 7 => (16, 1, 16777215, 0)
  | 41, 2 => (21, 8, 1048575, 40119653131092594319851483869202162010682637472)
  | 41, 3 => (14, 8, 134217727, 1651957516369525964455259872336603850176413581399817192499589028)
  | 41, 4 => (11, 6, 1073741823, 97301304181961197356085606019105434440910180273698687)
  | 41, 5 => (9, 6, 4294967295, 1648348209058676608855113718629938)
  | 41, 6 => (16, 3, 33554431, 3510)
  | 41, 7 => (16, 1, 33554431, 0)
  | 42, 2 => (22, 7, 1048575, 76824103109836179305827600479707619416154)
  | 42, 3 => (15, 6, 134217727, 371175019006024083856971607654179223446439164031)
  | 42, 4 => (11, 7, 2147483647, 6633845144476043256561765524050661813239486008378067887310852446)
  | 42, 5 => (9, 7, 8589934591, 54873880901896218512383734629733337681347)
  | 42, 6 => (16, 3, 67108863, 28086)
  | 42, 7 => (16, 1, 67108863, 0)
  | 43, 2 => (22, 8, 2097151, 10270653502304902676425893243719689162742387196078)
  | 43, 3 => (15, 7, 268435455, 3163263866651735471248612743968129305176128210015793616095)
  | 43, 4 => (11, 8, 4294967295, 1816346497840254045859937019744146432956277500087721176937286803656954882741)
  | 43, 5 => (9, 7, 17179869183, 7023856755442715969585108809229397418889316)
  | 43, 6 => (16, 3, 134217727, 224695)
  | 43, 7 => (16, 3, 134217727, 7)
  | 44, 2 => (24, 6, 1048575, 147697150620117657541674045323983091)
  | 44, 3 => (15, 8, 536870911, 108262687792817773535193765215185403457313126324135350589723177333944)
  | 44, 4 => (12, 6, 4294965247, 398546141929313064370526642254255556794620110658705635126)
  | 44, 5 => (9, 8, 34359738367, 1878058260865059875439230307432487121137176105330368)
  | 44, 6 => (16, 3, 268435455, 224695)
  | 44, 7 => (16, 3, 268435455, 7)
  | 45, 2 => (23, 8, 4194303, 2630748798227385988083232354011308450242922864658108)
  | 45, 3 => (16, 7, 536870911, 404897774934345143594484237064327920726787089299169289327303)
  | 45, 4 => (12, 7, 8589932543, 108688918847095492715507966335157007406643230992540317335635173413065)
  | 45, 5 => (10, 6, 34359738367, 6751634264304339389852240981181929071)
  | 45, 6 => (16, 3, 536870911, 1797567)
  | 45, 7 => (16, 3, 536870911, 63)
  | 46, 2 => (24, 7, 4194303, 1438485863514709110825309944872509840244186088)
  | 46, 3 => (16, 7, 1073741823, 51826915191596178380093982344233971377148668787471092248172394)
  | 46, 4 => (12, 7, 17179869183, 13912181612428223067585019690900096948050333682950914351137404515390573)
  | 46, 5 => (10, 6, 68719476735, 432104592915477418719088519137258452795)
  | 46, 6 => (16, 3, 1073741823, 1797567)
  | 46, 7 => (16, 3, 1073741823, 63)
  | 47, 2 => (24, 8, 8388607, 769252663650328866601896468682319392355725621276330954)
  | 47, 3 => (16, 8, 2147483647, 7095103507601481745732760107681132896612618296936307275466732948861106894)
  | 47, 4 => (12, 8, 34359738367, 30473237525109475622266069126643435296917829462435428914610121967277056299823280594)
  | 47, 5 => (10, 7, 137438953471, 115078869081173458128769771483468911753247936592)
  | 47, 6 => (16, 3, 2147483647, 14380543)
  | 47, 7 => (16, 3, 2147483647, 511)
  | 48, 2 => (28, 5, 1048575, 327135639987287778176461788991)
  | 48, 3 => (17, 7, 2147483647, 6633845150654292996115585173495336444876265158607006134566327503)
  | 48, 4 => (13, 6, 34359709695, 104476479829917843946347251036507837205966468888178472905959486)
  | 48, 5 => (10, 7, 274877903871, 14730095242390202640482529834925514085437117158263)
  | 48, 6 => (16, 4, 4294967295, 27487790968)
  | 48, 7 => (16, 3, 4294967295, 511)
  | 49, 2 => (28, 6, 2097151, 10802614824144530027718630679671568164)
  | 49, 3 => (17, 7, 4294967295, 849132279717377269689687123580033836266805255116974628518402464246)
  | 49, 4 => (13, 7, 68719448063, 227937183538024006739312962615707188396856624580181991730168073479281595219)
  | 49, 5 => (10, 8, 549755810815, 31508589103117456383175732513464052694192250626853220003301)
  | 49, 6 => (16, 4, 8589934591, 27487795064)
  | 49, 7 => (16, 3, 8589934591, 4095)
  | 50, 2 => (28, 6, 4194303, 691367348745249921773992363430243842155)
  | 50, 3 => (17, 8, 8589934591, 464984710375917054478905953851740878798657852071324067413276874968907754389988)
  | 50, 4 => (13, 7, 137438928895, 29175959492867072862632059214810520114797648189652190841287852470513586083581)
  | 50, 5 => (11, 6, 549755812863, 113273626405234911214751896061896311986538359)
  | 50, 6 => (16, 4, 17179869183, 439804655496)
  | 50, 7 => (16, 4, 17179869183, 30584)
  | 51, 2 => (28, 6, 8388607, 44247510319695994988813144776665943370229)
  | 51, 3 => (18, 7, 8589934591, 108690577308381611726322106776537852610621205201591257658836560369495)
  | 51, 4 => (13, 8, 274877882367, 511256088178067096161492251208628268958414559142355964630639677368865435239834803654113520)
  | 51, 5 => (11, 7, 1099511626751, 241337880451321080056432922108854272084946940445692102)
  | 51, 6 => (16, 4, 34359738367, 439804721032)
  | 51, 7 => (16, 4, 34359738367, 489336)
  | 52, 2 => (32, 5, 1048575, 327135677766219605949216737944)
  | 52, 3 => (18, 8, 17179869183, 119036538169083349212988297510205855159596461966116279005434840747337428242806915)
  | 52, 4 => (14, 7, 274877652991, 3734522815086985326416903579495746574694095614051694958904535773339612761969351)
  | 52, 5 => (11, 7, 2199023248383, 30891248697769098247223414029817281683976233977454662494)
  | 52, 6 => (16, 4, 68719476735, 7036874487689)
  | 52, 7 => (16, 4, 68719476735, 489336)
  | 53, 2 => (30, 6, 8388607, 44247510644214548647239853259480620709929)
  | 53, 3 => (18, 8, 34359738367, 30502996546130090344553438334774923025267131379400171330557257840040984443068499964)
  | 53, 4 => (14, 7, 549755559935, 478018920331134121781363658175455561560844663951575588581699348914408860588381663)
  | 53, 5 => (11, 8, 4398046504959, 528626405238247839111117943224354663444132073514322329269826104460)
  | 53, 6 => (16, 4, 137438953471, 112589991803017)
  | 53, 7 => (16, 4, 137438953471, 7829384)
  | 54, 2 => (32, 5, 4194303, 334986934032608876490897353202494)
  | 54, 3 => (19, 7, 34359738367, 2225949057988515690813603150543664318855514037795714732615917400102574432)
  | 54, 4 => (14, 8, 1099511382015, 33505678994837805214039556175208662234458656547953417674614651428704104628423183085565118460814)
  | 54, 5 => (11, 9, 8796093016063, 36255840074306440837125944425420893687876199994648948099290725131500475935500)
  | 54, 6 => (16, 4, 274877906943, 112589991803033)
  | 54, 7 => (16, 4, 274877906943, 7829384)
  | 55, 2 => (32, 6, 8388607, 44247531413401982786550367381396127057698)
  | 55, 3 => (19, 8, 68719476735, 9751436008035032199125142120525899201110792385066297450113913071470450905341781032335)
  | 55, 4 => (14, 9, 2199023009791, 9412554226068122212754708928032411413071492439691714618092364501905821302424215394479427676983787717041094416)
  | 55, 5 => (12, 7, 8796093020159, 506122218664248905682507750852444916022719950657876010586304)
  | 55, 6 => (16, 4, 549755813887, 1801439868848282)
  | 55, 7 => (16, 4, 549755813887, 125269896)
  | 56, 2 => (32, 6, 16777215, 2831842010457726898339223512409282321430568)
  | 56, 3 => (20, 7, 68719476735, 284921479422530008424141203269589032812841182523027034968141146847271458638)
  | 56, 4 => (15, 7, 2199023140863, 7831861990705301451265862175540533938449415473623700402984234982564590583630843548880)
  | 56, 5 => (12, 7, 17592185980927, 506122218664248905682508415221137426657511456215721805501265)
  | 56, 6 => (16, 4, 1099511627719, 28823037625239706)
  | 56, 7 => (16, 4, 1099511627775, 125270153)
  | 57, 2 => (32, 6, 33554431, 181237888669294521493705582427711198909032750)
  | 57, 3 => (20, 7, 137438953471, 36469949366083841078290074018507396200043671362947460323616451726890622344169)
  | 57, 4 => (15, 7, 4398046396415, 1002478334810278585762030358469188344121525180623837639263751024622664494842194361309291)
  | 57, 5 => (12, 7, 35184372025343, 64783643989023859927360992108867641527545631207527435488122477)
  | 57, 6 => (16, 4, 2199023255503, 28823037893708187)
  | 57, 7 => (16, 4, 2199023255551, 2004318345)
  | 58, 2 => (32, 6, 67108863, 11599573323978576416583743770971522392969587383)
  | 58, 3 => (22, 6, 68719476735, 8358118386393427515707780061315397419049406997877911428871067627)
  | 58, 4 => (15, 8, 8796092923903, 562132013723056743041867866495609544418608856824189058940109092797524715188481821934620447049076914848)
  | 58, 5 => (12, 8, 70368744116223, 8868879383985615458300473729241743878385525594640082914800103685468599202)
  | 58, 6 => (16, 4, 4398046510863, 461168600124787115)
  | 58, 7 => (16, 4, 4398046511103, 2004322441)
  | 59, 2 => (32, 7, 134217727, 49426375006868773359526398771917262604764526774500055236)
  | 59, 3 => (22, 6, 137438953471, 534919576729179361005297923924185434819142700328687718568010823922)
  | 59, 4 => (15, 9, 17592185946111, 1263331642899661736622269653621825770220019869969004838211190593753844772973815866533385813570580639139635108385951026)
  | 59, 5 => (12, 9, 140737488293887, 4866176481504761664925462310634254801360931454864885665549661922278827909323554323255)
  | 59, 6 => (16, 4, 8796093022159, 461168606416243116)
  | 59, 7 => (16, 4, 8796093022207, 32069093529)
  | 60, 2 => (36, 5, 16777215, 344366527135041690681133714092220254)
  | 60, 3 => (24, 5, 68719476735, 247176700139659493283646232579593180249999875096761118)
  | 60, 4 => (16, 7, 17592185028607, 16424605037531604349125105393159181830087068559339496750907655847056577812419048658663102297)
  | 60, 5 => (13, 7, 140737487835135, 1061415223116166921049882483312228146935714200870481215082243461962)
  | 60, 6 => (16, 4, 17592186044191, 7378697632061364924)
  | 60, 7 => (16, 4, 17592186044415, 32069093530)
  | 61, 2 => (36, 6, 33554431, 203892527529427991258986936305228241809544994)
  | 61, 3 => (24, 6, 137438953471, 534919576729179361005297923924185429748540299414617186607626544866)
  | 61, 4 => (16, 7, 35184371073023, 2102349444804045356688013490324375274251144775595463946895629113453185583570716914018769492856)
  | 61, 5 => (13, 7, 281474976190463, 135861148558869365894384957929299417256591467295517131130824145966558)
  | 61, 6 => (16, 4, 35184372088607, 118059162143038151357)
  | 61, 7 => (16, 4, 35184372088831, 513105496218)
  | 62, 2 => (36, 6, 67108863, 13049121761883391440575163923534607406000617510)
  | 62, 3 => (24, 6, 274877906943, 34234852910667479104339067131147867503906579157813115159745813120934)
  | 62, 4 => (16, 8, 70368743194623, 9431010214746687158269914239656004378372595210452493866578786197704229477948651903730043321403935389055926450)
  | 62, 5 => (13, 7, 562949952901119, 17390227015535278834481274613621863048384363897722664110662284795697533)
  | 62, 6 => (16, 4, 70368744177439, 118059162143038216893)
  | 62, 7 => (16, 4, 70368744177663, 513105496474)
  | 63, 2 => (36, 6, 134217727, 835143792760537052196810486383848391114377259243)
  | 63, 3 => (24, 6, 549755813887, 2191030586282718662677700296393463520250019828159926297862694445361260)
  | 63, 4 => (16, 9, 140737487372287, 169561502820499930257975427112468426090781127062095259805713585668210302182156541445557140218285009361882581689474345386418006)
  | 63, 5 => (13, 8, 1125899906326527, 38091546906386844527832586408304293754204703558223144280457128975239517875428604602)
  | 63, 6 => (16, 4, 140737488355135, 1888946594318675192782)
  | 63, 7 => (16, 4, 140737488355327, 8209687939499)
  | 64, 2 => (42, 5, 4194241, 376860255900396423766611461144596)
  | 64, 3 => (32, 4, 4294903807, 113427455640312821461903945249056205756)
  | 64, 4 => (17, 7, 140735340937215, 34444893303669479123976413025474556201024325408301988666821664533721282216804010635550628673804771)
  | 64, 5 => (13, 9, 2251766519308287, 333747974362642218937212259633890224502552706052590273177065576154040954166403138226380972264292)
  | 64, 6 => (16, 4, 281470815895615, 30215766792736254569422)
  | 64, 7 => (16, 4, 281470815960839, 8207682505131)
  | 65, 2 => (42, 5, 8388547, 12059528188812685560531581789012630)
  | 65, 3 => (32, 4, 8589873151, 1814839290245005143501143588427139820493)
  | 65, 4 => (17, 8, 281472929955839, 618070685433638889604377099610095902941017530832832717340035810678606191267281139360570804543932782087582777818245)
  | 65, 5 => (14, 7, 2251783703371775, 284904089195579256789295745853823918003924376497650706552430247116420896340)
  | 65, 6 => (16, 4, 562945926823999, 30215766792736255618015)
  | 65, 7 => (16, 4, 562945926889223, 131352984816043)
  | 66, 2 => (44, 5, 4194289, 376860255900396423766611945586707)
  | 66, 3 => (32, 4, 17179811839, 29037428643920082296128977879276493389022)
  | 66, 4 => (18, 7, 281473970143231, 4408946342869693327868980867260744255081553155090462556626072976937993985679841398197739846472554055)
  | 66, 5 => (14, 7, 4503584590798847, 36469931975865117849441834591279569968063581337035240648220389145919542008042)
  | 66, 6 => (16, 5, 1125896148680831, 245351495090788991015521202640)
  | 66, 7 => (16, 4, 1125896148745991, 131352984816300)
  | 67, 2 => (44, 5, 8388593, 12059528188812685560531582274502677)
  | 67, 3 => (32, 4, 34359681023, 464598858302721316738174295006569248242911)
  | 67, 4 => (18, 7, 562948946853887, 564345131887320745967229551009375264658666322745646563659554486730612187652138155806866441852043172183)
  | 67, 5 => (14, 8, 9007184218169343, 639070110073788773967671086559554723164849653430904333908560229656561159434638897153522062)
  | 67, 6 => (16, 5, 2251796055523455, 7851255096460165399996814176721)
  | 67, 7 => (16, 4, 2251796055588623, 2101677821827772)
  | 68, 2 => (48, 5, 1048575, 368027594833322503301993249264)
  | 68, 3 => (32, 5, 68719427583, 247176700139659493283646232579320462395501596697310672)
  | 68, 4 => (20, 6, 281474708307967, 31576078502208675692405222110936791580886509147481359643594264400785865730640810178406)
  | 68, 5 => (14, 8, 18014385557487615, 163601948216832677937007569075633683274998821115764158664018382279526582256051735550174380755)
  | 68, 6 => (16, 5, 4503596406079615, 7851255096460165399996814177778)
  | 68, 7 => (16, 4, 4503596406140943, 1970324837014204)
  | 69, 2 => (46, 5, 8388605, 12059528227498311788199714791900180)
  | 69, 3 => (32, 5, 137438920703, 7909654404469103785076679442545508351573703650629270001)
  | 69, 4 => (20, 6, 562949752127487, 2020869024141355244313934215099954663047915400484028659652679474114272227646410929051627)
  | 69, 5 => (14, 9, 36028788361936895, 22979868715986625222835690884775325508327859260001248320890492198350519080895405091458451131194379158461844)
  | 69, 6 => (16, 5, 9007197107192063, 251240170340280210487638742152723)
  | 69, 7 => (16, 4, 9007197107253263, 33495522228611773)
  | 70, 2 => (50, 5, 1048575, 368027594833322503301993249264)
  | 70, 3 => (32, 5, 274877677567, 253108940943011321122453742161223889040469467317387311634)
  | 70, 4 => (20, 6, 1125898833166335, 129335617545046735636091789766397098315311141468083649100161551150541191938481642083563696)
  | 70, 5 => (15, 7, 36028766920654847, 76483027250755511488444892733363987826771514745608937494149713280965783966234204383)
  | 70, 6 => (16, 5, 18014383477031167, 8039685458142521653283417595722260)
  | 70, 7 => (16, 4, 18014383477092383, 33495522229201869)
  | 71, 2 => (50, 5, 2097151, 11776884243592175749089977646609)
  | 71, 3 => (32, 5, 549755617279, 8099486110176362275918519749166592089530735235805788716595)
  | 71, 4 => (20, 6, 2251798740008959, 8277479522882991080709874545049414299842390758286797834202073853550802256625689874969516471)
  | 71, 5 => (15, 7, 72057568234586111, 9789827488379401000885487762604157494373881145104459911938953217500758883640694873208)
  | 71, 6 => (16, 5, 36028784133996799, 8039685458142521653283418669497909)
  | 71, 7 => (16, 4, 36028784134058015, 537898680494697422)
  | 72, 2 => (48, 5, 16777153, 385904942894028414946180387003432980)
  | 72, 3 => (36, 4, 68719222783, 7433581732843541067809017801147730370411469)
  | 72, 4 => (24, 5, 281473919754239, 227980266423017332849459250447994528861414775702827531154649613772210773)
  | 72, 5 => (15, 8, 144114654963056639, 2744785059655164786301444775298511374406318694511627283309491390082529255306856731141451758355103905)
  | 72, 6 => (16, 5, 72057327748907519, 257269689316319157033766131492896342)
  | 72, 7 => (16, 4, 72057327749890079, 699359)
  | 73, 2 => (48, 5, 33554369, 12348998737428116581618620294718554134)
  | 73, 3 => (36, 4, 137438699519, 118937307725496657084972618985735706406206686)
  | 73, 4 => (24, 5, 562948896464895, 7295368525536554651182696021472063181064732881119950285850624913424499318)
  | 73, 5 => (15, 8, 288229843038928895, 702665016990218980585502157452937348287420536580339606939556085441309047656695733111818805543688751854)
  | 73, 6 => (16, 5, 144114921786835455, 8232637664025814394456608493174997624)
  | 73, 7 => (16, 4, 144114921787818015, 703711)
  | 74, 2 => (56, 4, 131071, 177165604545833520606)
  | 74, 3 => (36, 4, 137437921279, 118937307725496662036251094777546896080358623)
  | 74, 4 => (24, 5, 562945658470399, 7295368525536554651232082849304879749347151445445334856220649447074809496)
  | 74, 5 => (15, 9, 288228210951356415, 808532251444017818655667426205152258175370657358281562321137863625847230653099560011764732432899041021833286434070770119)
  | 74, 6 => (16, 5, 144114105743049215, 8232637664025814394456608527535785625)
  | 74, 7 => (16, 5, 144114105744031807, 312848848)
  | 75, 2 => (50, 5, 8388545, 13399475763999843137293639500169237)
  | 75, 3 => (36, 4, 137437937663, 118937307725496741264413609546569191587040751)
  | 75, 4 => (24, 5, 562945725579263, 7295368525536554652764578390170775413352836891364913344225025353149074106)
  | 75, 5 => (16, 7, 144114122655563775, 2627936805928573668609261352478423223331654927985821787123100767774571690804330374572408396779)
  | 75, 6 => (16, 5, 144114122922918911, 263444412854729661991987880761818072763)
  | 75, 7 => (16, 5, 144114122923900991, 8462480737302404569346512)
  | 76, 2 => (56, 4, 131071, 196765271292667354863)
  | 76, 3 => (40, 4, 8589871103, 1814839290245025770797940639892130867900)
  | 76, 4 => (26, 5, 140736414621695, 7124383325719291700980894236210168042160745450591353727255798467739187)
  | 76, 5 => (16, 8, 144114121850257407, 11788762768433317065738649290405034827655505623982329542950583160806656547571995684910848986877788858975010439)
  | 76, 6 => (16, 5, 144114122907190271, 8429963949267936465955944703208725170909)
  | 76, 7 => (16, 5, 144114122923900991, 8462480737302404570428913)
  | 77, 2 => (56, 5, 131071, 12479235457103376411998704)
  | 77, 3 => (40, 4, 8589873151, 1814839290245335255807762108174894279612)
  | 77, 4 => (26, 5, 140736414621695, 7124383325719293233476435102099026400507772600900538498916426366534229)
  | 77, 5 => (16, 8, 144114156209995775, 3017923268718939848764273822894100890997174522823941298165877559934068403954968409656735778146614238636499814324)
  | 77, 6 => (16, 5, 144114157266928639, 8429963949267936465955944704308270354207)
  | 77, 7 => (16, 5, 144114157283639423, 279261864330979349368288754)
  | 78, 2 => (52, 5, 2097089, 13085465484330752307868934864917)
  | 78, 3 => (40, 4, 8589680639, 1814839290329515176597602042774277503949)
  | 78, 4 => (28, 5, 35183315128319, 6957405591522795188802253236992190460518247619999040793995749242353)
  | 78, 5 => (16, 9, 144110923173396479, 108519361805119949341069568668552789899060766485626655619777798796247145334214517121876575363794366247308633418615957757993723658)
  | 78, 6 => (16, 6, 144110927451523071, 35632799700568185574240016727596272752195862349410)
  | 78, 7 => (16, 5, 144110927468232831, 279261864330979350442031635)
  | 79, 2 => (52, 5, 2097089, 13086703425550665372878069825559)
  | 79, 3 => (40, 4, 8589680639, 1814839291597165776825831461867462769869)
  | 79, 4 => (28, 5, 35183315128319, 6957405591524327684343119125850548807545397929182659568336699308561)
  | 79, 5 => (16, 9, 144110923173396479, 55561913244221417140909353251530226858627802274001958159029369411088673301446726977921364697446585928195132857378295298964701627900)
  | 79, 6 => (16, 6, 144110927451523071, 2280499314640835067935099919779807008958107831850724)
  | 79, 7 => (16, 5, 144110927468232831, 8944842139328641274735933972)
  | 80, 2 => (64, 4, 511, 46099320013)
  | 80, 3 => (44, 4, 535823359, 27692250241819520833752053079186091)
  | 80, 4 => (32, 4, 2194728288767, 6235740324972577390812758908209942648260218432444)
  | 80, 5 => (17, 7, 71916985398657023, 705388358742521345610132004715382120549089660883769134846733527954893283791344362567573167118098259703)
  | 80, 6 => (16, 6, 143833987708618751, 2244866514940266882360859903052221277774550856988519)
  | 80, 7 => (16, 5, 143833987976003711, 11119541812)
  | 81, 2 => (64, 4, 511, 50394352861)
  | 81, 3 => (44, 4, 535824383, 27692255193579677975280849258126011)
  | 81, 4 => (32, 4, 2194728288767, 6235740412084863322573005554833842150792897407949)
  | 81, 5 => (17, 8, 71917122837610495, 50632347532800429117450681354325569779706598065528281679284900515142897683847746434460546713597735110482060321407976854)
  | 81, 6 => (16, 6, 143834262586527743, 145916323471117347353455893698394371324822396242855915)
  | 81, 7 => (16, 5, 143834262853910783, 354716925525)
  | 82, 2 => (64, 4, 511, 50395401694)
  | 82, 3 => (44, 4, 535824383, 27692334421742192239618511538334396)
  | 82, 4 => (32, 4, 2194728289279, 6235741805881438230736951900816234191865247349709)
  | 82, 5 => (17, 8, 71917097067806719, 12961881737967343377397046541369384941390144596536138310186043771989923033600642025428407441446061444997848133416694927304)
  | 82, 6 => (16, 6, 143834262586527743, 9340889568666450497503538056600249474190178633951582319)
  | 82, 7 => (16, 5, 143834262850765055, 354716959351)
  | 83, 2 => (64, 4, 511, 50412183022)
  | 83, 3 => (44, 4, 535826431, 27693602072342420469144253055544252)
  | 83, 4 => (32, 4, 2194728289279, 6235764106626636761360093436534506840227022814430)
  | 83, 5 => (17, 9, 71917371945779199, 7457393758972295786523115873912737679457802910920015201195556204093678630884562268844859167266202521184225621720013911355492727684419074344)
  | 83, 6 => (16, 6, 143834812342341631, 9340889568666450497503538056600249474208197500317841651)
  | 83, 7 => (16, 5, 143834812606578943, 355825304184)
  | 84, 2 => (64, 4, 511, 50680684015)
  | 84, 3 => (48, 4, 33489407, 422880317412507204308412438954)
  | 84, 4 => (32, 4, 2194728290303, 6241829909320637090854591151904667203352742575326)
  | 84, 5 => (20, 6, 8989727327797247, 10346849403601386249709188718423232056673298247028141530640380522378323050706552484317730858)
  | 84, 6 => (16, 6, 143835907827441663, 43177111941763926182328)
  | 84, 7 => (16, 5, 143835912105624063, 11350941615769)
  | 85, 2 => (64, 4, 511, 54976700143)
  | 85, 3 => (48, 4, 33489407, 427832077569648725412303968682)
  | 85, 4 => (32, 4, 2194728290303, 6333173761653818523242321453949434892085550108143)
  | 85, 5 => (20, 6, 8989727327813631, 662198361830636933855611809009424243593143184220127741734205324315935081481037892571784394925)
  | 85, 6 => (16, 6, 143835907827441663, 37662610412320084583014736539245998539865031584912781732479)
  | 85, 7 => (16, 5, 143835912105624063, 11350942665402)
  | 86, 2 => (64, 5, 511, 13620865350128)
  | 86, 3 => (48, 4, 33489919, 507060240083913063486885305003)
  | 86, 4 => (32, 5, 2194728292351, 8293873776820359244468621943870806386431900219792123569255888)
  | 86, 5 => (20, 6, 8989864766767103, 42380695157160911980633379541333422315865515629832271013536900069140113976345387853795265993009)
  | 86, 6 => (16, 7, 143838106850697215, 161759680002903838768002090522117784041823042144807571470828880533062)
  | 86, 7 => (16, 5, 143838111128879615, 11386409732828)
  | 87, 2 => (64, 5, 511, 13655226138128)
  | 87, 3 => (48, 4, 33490943, 507060240083913071252186180283)
  | 87, 4 => (32, 5, 2194728292351, 8293873776820359244468621943870806386431900219827342302132720)
  | 87, 5 => (20, 6, 8990139644674047, 42380695157160911980633381698129155687916699203193477975107353960111667779591186342153896192502)
  | 87, 6 => (16, 7, 143842504897216511, 20866998720374595201072269677353194141395172260919496783071445743343695)
  | 87, 7 => (16, 5, 143842509175390719, 11386409733885)
  | 88, 2 => (68, 4, 31, 908782)
  | 88, 3 => (50, 4, 8126975, 1980702173910015328630970794)
  | 88, 4 => (36, 4, 133143986687, 118937194298041016442036009662588820777446332)
  | 88, 5 => (24, 5, 545387832152063, 9119210385147037395128777722779898590915056086872886241755798432148604534)
  | 88, 6 => (16, 7, 139620367361654783, 2650270597167576494374946251114377773741225867791301530865673935979633243)
  | 88, 7 => (16, 5, 139620384273073151, 363230131704607)
  | 89, 2 => (68, 4, 31, 909039)
  | 89, 3 => (50, 4, 8127487, 1980702173910015878387833515)
  | 89, 4 => (36, 4, 133143986687, 118937194298041016442036009662588820777511884)
  | 89, 5 => (24, 5, 545422191890431, 9119210385147037395368230151040193725033547809865122051696261605469210263)
  | 89, 6 => (16, 7, 139629163454676991, 341884907034617367774368066393754732812618134067910292606013574041479797993)
  | 89, 7 => (16, 6, 139629180366095359, 183289428272830113)
  | 90, 2 => (68, 4, 31, 913151)
  | 90, 3 => (50, 4, 8128511, 1980702173910024674497637051)
  | 90, 4 => (36, 4, 133143987199, 118937194298041016442036009662589370801765325)
  | 90, 5 => (24, 5, 545478026469375, 9119210385147037403030466707599478417843779337619269792315087123885083320)
  | 90, 6 => (16, 7, 139646704101130239, 2877167755991385248145636761596)
  | 90, 7 => (16, 6, 139646772552139775, 183293895055599331)
  | 91, 2 => (68, 5, 31, 15154672)
  | 91, 3 => (50, 4, 8128511, 1980702173910024674497702587)
  | 91, 4 => (36, 4, 133143987199, 118937194298041016442036009662589370802814157)
  | 91, 5 => (24, 5, 545478026469375, 9119210385147037403030466707599478417843779337619269793469134563865841370)
  | 91, 6 => (16, 8, 139646704101130239, 2983939418458719852932293488880925040602736904784086351577075384737951480368627226396310)
  | 91, 7 => (16, 6, 139646772552140799, 11712508942198077222)
  | 92, 2 => (72, 4, 1, 14)
  | 92, 3 => (52, 4, 1049599, 7253554917688361455557291)
  | 92, 4 => (40, 4, 4294967423, 1701411834604692317316873037158984292779)
  | 92, 5 => (26, 5, 70420283787263, 8627182933488204981228761471275638875258475550956162205480627192939092)
  | 92, 6 => (16, 8, 72127894062661631, 766872430543891002203599426642397735434903384529510180345322120288818013044656093143322556)
  | 92, 7 => (16, 6, 72127958487140351, 11730523340724602792)
  | 93, 2 => (72, 4, 1, 15)
  | 93, 3 => (52, 4, 1050623, 7253554917697157565360827)
  | 93, 4 => (40, 4, 4294967423, 1701411834604692317316873037158984293035)
  | 93, 5 => (26, 5, 70489003266047, 8627182933488212643706465800719930666993611302502080623470631087227477)
  | 93, 6 => (16, 8, 72198262806872063, 766872430543891002203599426642397735434903384529510192308374082354269813517337040724056570)
  | 93, 7 => (16, 6, 72198327231318015, 11730809282484344811)
  | 94, 2 => (72, 4, 1, 15)
  | 94, 3 => (54, 4, 262655, 28334198897254522788522)
  | 94, 4 => (40, 4, 4294967551, 1701411834604692317316873037161132829371)
  | 94, 5 => (28, 5, 17609365914623, 8424983333484582418721825348916575788377951139412989865629168613873)
  | 94, 6 => (16, 9, 72198056648441855, 53753873812267301053378614733642662674919491933631588837599738815988828784367646425005219866039764437873)
  | 94, 7 => (16, 6, 72198327231318015, 11730809283558090862)
  | 95, 2 => (72, 5, 1, 16)
  | 95, 3 => (54, 4, 263167, 28334198897804278602411)
  | 95, 4 => (40, 4, 4294967551, 1701411834604692317316873037161149606588)
  | 95, 5 => (26, 5, 70574902616063, 8627182933488457596057687699507910942823366016228290998084358917081751)
  | 95, 6 => (16, 10, 72338794136797183, 15145146131739127947219756038492701556327524782085156062992625277256949320205670209961514168752774294125683567843464894)
  | 95, 7 => (16, 6, 72339064719675391, 750753493805283522802)
  | 96, 3 => (60, 4, 31, 559241)
  | 96, 4 => (46, 4, 7, 2185)
  | 96, 5 => (32, 4, 4294967423, 1701411834604692317316873037159002188749)
  | 96, 6 => (17, 8, 272678883753983, 12015178629985017850605207799752247178)
  | 96, 7 => (16, 6, 562881233948671, 750771512602930305398)
  | 97, 3 => (60, 4, 31, 559257)
  | 97, 4 => (44, 4, 31, 563610)
  | 97, 5 => (32, 4, 4294967423, 1701411834604692317316873037159002192845)
  | 97, 6 => (17, 8, 272678883753983, 12015198912394621520794715993568136871)
  | 97, 7 => (16, 6, 562881233948671, 750771794147700501050)
  | 98, 3 => (60, 4, 63, 8948121)
  | 98, 4 => (46, 4, 15, 34969)
  | 98, 5 => (32, 4, 12884902143, 28924001188279769394386841631702876077261)
  | 98, 6 => (18, 7, 277076930232319, 3194099899986579881394145205207)
  | 98, 7 => (16, 7, 1125831187374079, 195103502273304131600389440)
  | 99, 3 => (60, 4, 127, 143169945)
  | 99, 4 => (46, 4, 15, 35225)
  | 99, 5 => (32, 4, 30064771327, 464485430847081002627506339144366186740958)
  | 99, 6 => (17, 9, 1117103813951487, 201143120753942685797783952298418031676933910)
  | 99, 7 => (16, 7, 2251731094216703, 195103502273871514230609606)
  | 100, 3 => (64, 4, 7, 2184)
  | 100, 4 => (48, 4, 7, 2201)
  | 100, 5 => (32, 4, 17179869695, 435561429658801233233119497512704560315614)
  | 100, 6 => (20, 6, 123145302327295, 3070362772635711927339181)
  | 100, 7 => (16, 7, 2250700302065663, 195104692160921897167018061)
  | 101, 3 => (62, 4, 63, 8948121)
  | 101, 4 => (48, 4, 7, 2201)
  | 101, 5 => (32, 4, 51539608063, 7404544304199620964963031457715317530938847)
  | 101, 6 => (20, 6, 263882790682623, 3070363925843089574451568)
  | 101, 7 => (16, 7, 4502500115750911, 214447505275323312232815189)
  | 102, 3 => (64, 4, 31, 559257)
  | 102, 4 => (48, 4, 15, 35225)
  | 102, 5 => (32, 4, 68719477247, 111503725992653115707678591363241849049042415)
  | 102, 6 => (20, 6, 545357767409663, 177160404334847028697102836)
  | 102, 7 => (16, 7, 9006099743129599, 24973248291054986438883548255)
  | 103, 3 => (64, 4, 31, 559513)
  | 103, 4 => (48, 4, 15, 35226)
  | 103, 5 => (32, 5, 68719477759, 7662477704329444291791735135751545918094022520588350928)
  | 103, 6 => (20, 6, 545357767409663, 196503217448685494629960312)
  | 103, 7 => (16, 7, 9006099743129599, 24973400596597998404428799595)
  | 104, 3 => (64, 4, 63, 8948121)
  | 104, 4 => (52, 4, 1, 8)
  | 104, 5 => (36, 4, 63, 10136508)
  | 104, 6 => (24, 5, 69269232551935, 11623364178758296)
  | 104, 7 => (16, 7, 17996806323453951, 27449280675168758988859466106)
  | 105, 3 => (64, 4, 127, 143169946)
  | 105, 4 => (52, 4, 1, 9)
  | 105, 5 => (36, 4, 127, 161131452)
  | 105, 6 => (24, 5, 139637976731647, 371946518740520633)
  | 105, 7 => (16, 8, 36011204832952319, 52146950330378664660169872227911564)
  | 106, 3 => (64, 4, 127, 143235482)
  | 106, 4 => (52, 4, 3, 137)
  | 106, 5 => (38, 4, 31, 633515)
  | 106, 6 => (24, 5, 139637976731647, 371946518741569242)
  | 106, 7 => (16, 8, 36011204832952319, 52147029558545901291272914234199717)
  | 107, 3 => (64, 4, 255, 2291767722)
  | 107, 4 => (52, 4, 3, 153)
  | 107, 5 => (38, 4, 31, 633531)
  | 107, 6 => (24, 5, 280375465086975, 371947652646523643)
  | 107, 7 => (16, 8, 72040001851916287, 57339326727774683079847359322412743)
  | 108, 3 => (66, 4, 127, 143235482)
  | 108, 4 => (54, 4, 1, 8)
  | 108, 5 => (40, 4, 15, 39338)
  | 108, 6 => (26, 5, 139637976729599, 11623328710641237)
  | 108, 7 => (16, 8, 144044819331710975, 57339326727774683079848463179603961)
  | 109, 3 => (66, 4, 127, 143235498)
  | 109, 4 => (54, 4, 1, 9)
  | 109, 5 => (40, 4, 15, 39595)
  | 109, 6 => (26, 5, 139637976729599, 11623363070379637)
  | 109, 7 => (16, 9, 144044819331743743, 436499203912307234115421048309150948054347)
  | 110, 3 => (68, 4, 63, 8952217)
  | 110, 5 => (40, 4, 31, 629419)
  | 110, 6 => (28, 5, 69269232550399, 11385301286418)
  | 110, 7 => (16, 9, 287948901175066623, 480055347203340974337322366381538501521382)
  | 111, 3 => (68, 4, 127, 143235482)
  | 111, 5 => (40, 4, 31, 633531)
  | 111, 6 => (28, 5, 139637976728575, 363229022207506)
  | 111, 7 => (16, 10, 576179277326778367, 15715072732941316720132954459833452986276914076)
  | 112, 3 => (72, 4, 7, 2201)
  | 112, 5 => (44, 4, 1, 9)
  | 112, 6 => (32, 4, 7696581394495, 11189453)
  | 112, 7 => (17, 8, 288089638663421951, 13349639566986541786154825878533918877)
  | 113, 3 => (72, 4, 15, 34969)
  | 113, 5 => (44, 4, 3, 154)
  | 113, 6 => (32, 4, 16492674416703, 11255005)
  | 113, 7 => (17, 8, 576320014815133695, 14678867642000829117661669412392425400)
  | 114, 3 => (72, 4, 31, 559513)
  | 114, 6 => (32, 4, 34084860461183, 179027166)
  | 114, 7 => (17, 8, 1152780767118557183, 14678867642310314127555354653989036254)
  | 115, 3 => (72, 4, 31, 563609)
  | 115, 5 => (46, 4, 1, 9)
  | 115, 6 => (32, 4, 34084860461183, 179031262)
  | 115, 7 => (17, 9, 1152780767118557183, 480140417795071211375762233759922812933398)
  | 116, 3 => (74, 4, 15, 35225)
  | 116, 6 => (32, 4, 65970697666687, 180080094)
  | 116, 7 => (18, 7, 1151795604700069887, 449728995086846144605532336186102)
  | 117, 3 => (74, 4, 31, 563609)
  | 117, 6 => (32, 4, 136339441844479, 2864434671)
  | 117, 7 => (18, 8, 2305561534237048831, 14678867642310314127483013377276791684)
  | 118, 3 => (76, 4, 7, 2201)
  | 118, 6 => (32, 4, 123145302311167, 2881277423)
  | 118, 7 => (20, 6, 576179277326729215, 3377392723446624741628535)
  | 119, 3 => (76, 4, 15, 35225)
  | 119, 6 => (32, 5, 263882790666495, 355790665168)
  | 119, 7 => (18, 8, 4610560118520676351, 3757790096069491951793117793843106437294)
  | 120, 3 => (80, 4, 1, 8)
  | 120, 6 => (36, 4, 17592186044447, 699324)
  | 120, 7 => (22, 6, 575334852396589055, 52771761303783684544420)
  | 121, 3 => (80, 4, 1, 9)
  | 121, 6 => (36, 4, 17592186044447, 703436)
  | 121, 7 => (22, 6, 575334852396589055, 52771761303784775329766)
  | 122, 3 => (80, 4, 3, 153)
  | 122, 6 => (36, 4, 52776558133279, 703437)
  | 122, 7 => (24, 5, 287948901175003135, 12820767810605819)
  | 123, 3 => (80, 4, 7, 2201)
  | 123, 6 => (36, 4, 123145302310975, 11189453)
  | 123, 7 => (24, 5, 576179277326716927, 409138634564425500)
  | 124, 3 => (80, 4, 7, 2457)
  | 124, 6 => (40, 4, 7696581394435, 171)
  | 124, 7 => (24, 5, 575334852396584959, 409138669997906749)
  | 125, 3 => (80, 4, 15, 39321)
  | 125, 6 => (40, 4, 16492674416643, 171)
  | 125, 7 => (24, 5, 1151795604700008447, 410264569905830750)
  | 126, 3 => (82, 4, 7, 2457)
  | 126, 6 => (40, 4, 30786325577735, 2747)
  | 126, 7 => (24, 5, 2301339409586331647, 13092436304986791775)
  | 127, 3 => (80, 4, 31, 629146)
  | 127, 6 => (40, 4, 30786325577735, 2747)
  | 127, 7 => (24, 6, 2301339409586331647, 52771761303783684277984)
  | 128, 7 => (32, 4, 16888498602639391, 773342)
  | 129, 7 => (32, 4, 35747322042253343, 773342)
  | 130, 7 => (32, 4, 34902897112121407, 12307934)
  | 131, 7 => (32, 4, 70931694131085375, 12373487)
  | 132, 7 => (32, 4, 139611588448485439, 12373487)
  | 133, 7 => (32, 4, 139611588448485503, 196926959)
  | 134, 7 => (34, 4, 67553994410557471, 773342)
  | 135, 7 => (34, 4, 139611588448485407, 773342)
  | 136, 7 => (38, 4, 7881299347898369, 11)
  | 137, 7 => (38, 4, 16888498602639363, 188)
  | 138, 7 => (38, 4, 31525197391593475, 188)
  | 139, 7 => (38, 4, 31525197391593475, 188)
  | 140, 7 => (40, 4, 13510798882111489, 11)
  | 141, 7 => (40, 4, 31525197391593473, 11)
  | 142, 7 => (40, 4, 18014398509481985, 11)
  | 143, 7 => (40, 4, 67553994410557441, 12)
  | 144, 7 => (96, 1, 1, 0)
  | 145, 7 => (96, 1, 1, 0)
  | 146, 7 => (96, 1, 3, 0)
  | 147, 7 => (96, 1, 7, 0)
  | 148, 7 => (98, 1, 1, 0)
  | 149, 7 => (98, 1, 3, 0)
  | 150, 7 => (100, 1, 1, 0)
  | 151, 7 => (100, 1, 1, 0)
  | 159, 7 => (106, 1, 1, 0)
  | 192, 9 => (128, 1, 1, 0)
  | 193, 9 => (128, 1, 1, 0)
  | 194, 9 => (128, 1, 3, 0)
  | 195, 9 => (128, 1, 7, 0)
  | 196, 9 => (128, 1, 7, 0)
  | 197, 9 => (128, 1, 15, 0)
  | 198, 9 => (128, 1, 31, 0)
  | 199, 9 => (128, 1, 31, 0)
  | 200, 9 => (132, 1, 3, 0)
  | 201, 9 => (132, 1, 7, 0)
  | 202, 9 => (132, 1, 7, 0)
  | 203, 9 => (132, 1, 15, 0)
  | 204, 9 => (136, 1, 1, 0)
  | 205, 9 => (134, 1, 7, 0)
  | 206, 9 => (136, 1, 3, 0)
  | 207, 9 => (136, 1, 7, 0)
  | 210, 9 => (140, 1, 1, 0)
  | 211, 9 => (140, 1, 1, 0)
  | _, _ => (0, 1, 0, 0)

def tableHas (w k L : ℕ) : Bool :=
  let r := crossingRowData w k
  decide (k < 10 ∧ L < 141 ∧ r.1 ≤ L) &&
    decide (r.2.2.1 / 2 ^ (L - r.1) % 2 = 1)

def crossingAt (w k L : ℕ) : ℕ :=
  let r := crossingRowData w k
  r.2.2.2 / 2 ^ (r.2.1 * (L - r.1)) % 2 ^ r.2.1

end LtsH1

namespace LtsH1
open LtsH2

def preA (w k : ℕ) : Bool := decide
  (3 ≤ w ∧ 2 ≤ k ∧ k + 1 < w ∧ 2 ^ vFact k ≤ 2 * w / 3 ∧
    vFact w ≤ vFact (2 * w / 3) + Nat.log2 ((w - 1) ^ k))

def preC (w k : ℕ) : Bool := decide
  (3 ≤ w ∧ 2 ≤ k ∧ k ≤ w ∧ 2 ^ vFact k ≤ min (2 * w / 3) (2 * w / k) ∧
    vFact w ≤ vFact (min (2 * w / 3) (2 * w / k)) +
      Nat.log2 ((w * (w + k) + k) ^ k))

def preCertificateA : Bool :=
  (List.range 1024).all fun w => (List.range 12).all fun k =>
    if preA w k then decide (w < 212 ∧ k < 10) else true

def preCertificateC : Bool :=
  (List.range 2048).all fun w => (List.range 14).all fun k =>
    if preC w k then decide (w < 212 ∧ k < 10) else true

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 20000 in
theorem preCertificateA_correct : preCertificateA = true := by
  unfold preCertificateA
  apply List.all_eq_true.mpr
  intro w hw
  have hw' : w < 1024 := List.mem_range.mp hw
  interval_cases w <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 20000 in
theorem preCertificateC_correct : preCertificateC = true := by
  unfold preCertificateC
  apply List.all_eq_true.mpr
  intro w hw
  have hw' : w < 2048 := List.mem_range.mp hw
  interval_cases w <;> decide +kernel

theorem small_parameters_a {w k L : ℕ} (hw3 : 3 ≤ w) (hw : w < 1024)
    (hk2 : 2 ≤ k) (hk : k < 12) (hkw : k + 1 < w) (hwidth : 3 * L ≤ 2 * w)
    (hleft : 2 ^ padicValNat 2 k.factorial ≤ L)
    (hval : padicValNat 2 w.factorial ≤ padicValNat 2 L.factorial +
      Nat.log 2 ((w - 1) ^ k)) : w < 212 ∧ k < 10 := by
  have hLu : L ≤ 2 * w / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hvm := vFact_mono hLu
  have hpre : preA w k = true := by
    apply decide_eq_true
    rw [vFact_eq, vFact_eq, vFact_eq, Nat.log2_eq_log_two] at *
    exact ⟨hw3, hk2, hkw, hleft.trans hLu, by omega⟩
  have hc := List.all_eq_true.mp preCertificateA_correct w (List.mem_range.mpr hw)
  have ht := List.all_eq_true.mp hc k (List.mem_range.mpr hk)
  rw [hpre] at ht
  exact of_decide_eq_true ht

theorem small_parameters_c {w k L : ℕ} (hw3 : 3 ≤ w) (hw : w < 2048)
    (hk2 : 2 ≤ k) (hk : k < 14) (hkw : k ≤ w)
    (hwidth : 3 * L ≤ 2 * w) (hwidthk : k * L ≤ 2 * w)
    (hleft : 2 ^ padicValNat 2 k.factorial ≤ L)
    (hval : padicValNat 2 w.factorial ≤ padicValNat 2 L.factorial +
      Nat.log 2 ((w * (w + k) + k) ^ k)) : w < 212 ∧ k < 10 := by
  have hLu3 : L ≤ 2 * w / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hLuk : L ≤ 2 * w / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hLu : L ≤ min (2 * w / 3) (2 * w / k) := le_min hLu3 hLuk
  have hvm := vFact_mono hLu
  have hpre : preC w k = true := by
    apply decide_eq_true
    rw [vFact_eq, vFact_eq, vFact_eq, Nat.log2_eq_log_two] at *
    exact ⟨hw3, hk2, hkw, hleft.trans hLu, by omega⟩
  have hc := List.all_eq_true.mp preCertificateC_correct w (List.mem_range.mpr hw)
  have ht := List.all_eq_true.mp hc k (List.mem_range.mpr hk)
  rw [hpre] at ht
  exact of_decide_eq_true ht

theorem small_parameter_k {k L w : ℕ} (hw : w < 256) (hLw : L < w)
    (hleft : 2 ^ padicValNat 2 k.factorial ≤ L) : k < 10 := by
  by_contra hn
  have hm := vFact_mono (by omega : 10 ≤ k)
  have hv : vFact 10 = 8 := by decide
  rw [hv, vFact_eq] at hm
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  norm_num at hp
  omega

end LtsH1

namespace LtsH1
open LtsH2

def candidate (w k L : ℕ) : Bool := decide
  (2 ≤ k ∧ 2 ≤ L ∧ L < w ∧ w < k * L ∧ 2 ^ vFact k ≤ L ∧
    ((3 * L ≤ 2 * w ∧ vFact w ≤ vFact L + Nat.log2 ((w - 1) ^ k)) ∨
      (3 * L ≤ 2 * w ∧ k * L ≤ 2 * w ∧
        vFact w ≤ vFact L + Nat.log2 ((w * (w + k) + k) ^ k)) ∨
      (w < 26 ∧ vFact w ≤ vFact L + Nat.log2 (25 ^ k)) ∨
      (w < 128 ∧ k < 9 ∧ L < 73 ∧ vFact w ≤ vFact L + 20)))

def coverageCertificate : Bool :=
  (List.range 212).all fun w => (List.range 10).all fun k =>
    (List.range 141).all fun L => !candidate w k L || tableHas w k L

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 20000 in
theorem coverageCertificate_correct : coverageCertificate = true := by
  unfold coverageCertificate
  apply List.all_eq_true.mpr
  intro w hw
  have hwb : w < 212 := List.mem_range.mp hw
  interval_cases w <;> decide +kernel

theorem covered_parameters (w k L : ℕ) (hw : w < 212) (hk : k < 10)
    (hL : L < 141) (hcandidate : candidate w k L = true) : tableHas w k L = true := by
  have hwc := List.all_eq_true.mp coverageCertificate_correct w (List.mem_range.mpr hw)
  have hkc := List.all_eq_true.mp hwc k (List.mem_range.mpr hk)
  have hc := List.all_eq_true.mp hkc L (List.mem_range.mpr hL)
  simpa only [hcandidate, Bool.not_true, Bool.false_or] using hc

theorem candidate_of_bounds {w k L : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L)
    (hLw : L < w) (hslope : w < k * L)
    (hleft : 2 ^ padicValNat 2 k.factorial ≤ L)
    (hc : (3 * L ≤ 2 * w ∧ padicValNat 2 w.factorial ≤
        padicValNat 2 L.factorial + Nat.log 2 ((w - 1) ^ k)) ∨
      (3 * L ≤ 2 * w ∧ k * L ≤ 2 * w ∧ padicValNat 2 w.factorial ≤
        padicValNat 2 L.factorial + Nat.log 2 ((w * (w + k) + k) ^ k)) ∨
      (w < 26 ∧ padicValNat 2 w.factorial ≤
        padicValNat 2 L.factorial + Nat.log 2 (25 ^ k)) ∨
      (w < 128 ∧ k < 9 ∧ L < 73 ∧ padicValNat 2 w.factorial ≤
        padicValNat 2 L.factorial + 20)) : candidate w k L = true := by
  apply decide_eq_true
  simpa only [vFact_eq, Nat.log2_eq_log_two] using
    And.intro hk (And.intro hL (And.intro hLw (And.intro hslope (And.intro hleft hc))))

end LtsH1

namespace LtsH1

def checkCrossing (w k L s : ℕ) : Bool :=
  if s = 0 then decide ((k + 1).ascFactorial w ≤ (k.descFactorial k - 1).descFactorial L)
  else decide (k ≤ s ∧ (s.descFactorial k - 1).descFactorial L < (s + 1).ascFactorial w ∧
    (s + 2).ascFactorial w < ((s + 1).descFactorial k - 1).descFactorial L)

def checkAllForW (w : ℕ) : Bool :=
  (List.range 10).all fun k => (List.range 141).all fun L =>
    !tableHas w k L || checkCrossing w k L (crossingAt w k L)

def crossingCertificate : Bool := (List.range 212).all checkAllForW

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 20000 in
theorem crossingCertificate_correct : crossingCertificate = true := by
  apply List.all_eq_true.mpr
  intro w hw
  have hwb := List.mem_range.mp hw
  interval_cases w <;> decide +kernel

theorem certified_crossing (w k L : ℕ) (hw : w < 212) (h : tableHas w k L = true) :
    (k + 1).ascFactorial w ≤ (k.descFactorial k - 1).descFactorial L ∨
      ∃ s, k ≤ s ∧
        (s.descFactorial k - 1).descFactorial L < (s + 1).ascFactorial w ∧
        (s + 2).ascFactorial w < ((s + 1).descFactorial k - 1).descFactorial L := by
  have hbounds : k < 10 ∧ L < 141 ∧ (crossingRowData w k).1 ≤ L := by
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hwc := List.all_eq_true.mp crossingCertificate_correct w (List.mem_range.mpr hw)
  have hkc := List.all_eq_true.mp hwc k (List.mem_range.mpr hbounds.1)
  have hc := List.all_eq_true.mp hkc L (List.mem_range.mpr hbounds.2.1)
  simp only [h, Bool.not_true, Bool.false_or] at hc
  unfold checkCrossing at hc
  split at hc
  · exact Or.inl (of_decide_eq_true hc)
  · exact Or.inr ⟨crossingAt w k L, of_decide_eq_true hc⟩

end LtsH1

namespace LtsH1

theorem normalized_finite_bounds (m k w L d T : ℕ)
    (hm : 5 ≤ m) (hk : 2 ≤ k) (hkm : k < m) (hL : 2 ≤ L) (hLw : L < w)
    (hrd : m + w ≤ d) (ht : T = d + L + 1) (hdef : T = m.descFactorial k)
    (hband : T < 2 * d) (hslope : w < k * L)
    (hdiv : w.factorial ∣ (d + 1).ascFactorial L)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ (d + 1).ascFactorial L → p ≤ m + w)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) :
    w < 212 ∧ k < 10 ∧ L < 141 ∧
      ((3 * L ≤ 2 * w ∧ padicValNat 2 w.factorial ≤
          padicValNat 2 L.factorial + Nat.log 2 ((w - 1) ^ k)) ∨
        (3 * L ≤ 2 * w ∧ k * L ≤ 2 * w ∧ padicValNat 2 w.factorial ≤
          padicValNat 2 L.factorial + Nat.log 2 ((w * (w + k) + k) ^ k)) ∨
        (w < 26 ∧ padicValNat 2 w.factorial ≤
          padicValNat 2 L.factorial + Nat.log 2 (25 ^ k)) ∨
        (w < 128 ∧ k < 9 ∧ L < 73 ∧ padicValNat 2 w.factorial ≤
          padicValNat 2 L.factorial + 20)) := by
  obtain ⟨hsize, hleft, hval, hcases⟩ := standardized_domains m k w L d T hm hk hkm
    hL hLw hrd ht hdef hband hslope hdiv heq
  have hTk : T ≤ m ^ k := by rw [hdef]; exact Nat.descFactorial_le_pow _ _
  have hw3 : 3 ≤ w := by omega
  have hkw : k ≤ w := (width_parameter_bounds k L w hk hLw hleft).2
  rcases hcases with ha | hb | hc | hd
  · obtain ⟨hmw, hwb, hkb, hwidth⟩ := ha
    have hpow : T ≤ (w - 1) ^ k :=
      hTk.trans (Nat.pow_le_pow_left (by omega) k)
    have hlog := Nat.log_mono_right (b := 2) hpow
    have hv : padicValNat 2 w.factorial ≤ padicValNat 2 L.factorial +
        Nat.log 2 ((w - 1) ^ k) := by omega
    obtain ⟨hw', hk'⟩ := small_parameters_a hw3 hwb hk hkb (by omega)
      hwidth hleft hv
    exact ⟨hw', hk', by omega, Or.inl ⟨hwidth, hv⟩⟩
  · obtain ⟨hmb, hkb⟩ := LtsH1Small.small_T_parameter_bounds m k T hk hkm hdef hb
    have htop : m.descFactorial k ≤ 2000000 := by simpa only [hdef] using hb
    have hgap := LtsH1Small.prime_near_top m k hmb hk hkm hkb htop
    have hgap' : ∃ p : ℕ, p.Prime ∧ p < T ∧ T ≤ p + 73 := by
      simpa only [hdef] using hgap
    have hLb := LtsH1Small.prime_gap_to_length T d L (m + w) ht hrd hsmooth hgap'
    obtain ⟨hwb, hv⟩ := LtsH1Small.small_T_width_bounds w L d T hLb (by omega) hb hdiv
    exact ⟨by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr ⟨hwb, hkb, hLb, hv⟩))⟩
  · obtain ⟨hm26, hwm, hwb, hkb, hwidthk, hwidth⟩ := hc
    have hpow : T ≤ (w * (w + k) + k) ^ k :=
      hTk.trans (Nat.pow_le_pow_left hsize k)
    have hlog := Nat.log_mono_right (b := 2) hpow
    have hv : padicValNat 2 w.factorial ≤ padicValNat 2 L.factorial +
        Nat.log 2 ((w * (w + k) + k) ^ k) := by omega
    obtain ⟨hw', hk'⟩ := small_parameters_c hw3 hwb hk hkb hkw hwidth hwidthk hleft hv
    exact ⟨hw', hk', by omega, Or.inr (Or.inl ⟨hwidth, hwidthk, hv⟩)⟩
  · obtain ⟨hmb, hwm⟩ := hd
    have hwb : w < 26 := by omega
    have hkb := small_parameter_k (by omega : w < 256) hLw hleft
    have hpow : T ≤ 25 ^ k := hTk.trans (Nat.pow_le_pow_left (by omega) k)
    have hlog := Nat.log_mono_right (b := 2) hpow
    have hv : padicValNat 2 w.factorial ≤ padicValNat 2 L.factorial +
        Nat.log 2 (25 ^ k) := by omega
    exact ⟨by omega, hkb, by omega, Or.inr (Or.inr (Or.inl ⟨hwb, hv⟩))⟩

end LtsH1

namespace LtsH1

theorem normalized_no_collision (m k w L d T : ℕ)
    (hm : 5 ≤ m) (hk : 2 ≤ k) (hkm : k < m) (hL : 2 ≤ L) (hLw : L < w)
    (hrd : m + w ≤ d) (ht : T = d + L + 1) (hdef : T = m.descFactorial k)
    (hband : T < 2 * d) (hslope : w < k * L)
    (hdiv : w.factorial ∣ (d + 1).ascFactorial L)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ (d + 1).ascFactorial L → p ≤ m + w)
    (heq : (m + 1).ascFactorial w = (d + 1).ascFactorial L) : False := by
  obtain ⟨hwb, hkb, hLb, hcandidate⟩ := normalized_finite_bounds m k w L d T hm hk hkm
    hL hLw hrd ht hdef hband hslope hdiv hsmooth heq
  have ht' : m.descFactorial k = d + L + 1 := hdef.symm.trans ht
  have hleft := left_width_lower hm hk hkm hL hLw hrd ht' hdiv heq
  have hc := candidate_of_bounds hk hL hLw hslope hleft hcandidate
  have htable := covered_parameters w k L hwb hkb hLb hc
  have hcut := certified_crossing w k L hwb htable
  have hupper : (m.descFactorial k - 1).descFactorial L = (d + 1).ascFactorial L := by
    rw [ht', show d + L + 1 - 1 = d + L by omega]
    exact Nat.add_descFactorial_eq_ascFactorial d L
  exact boundary_no_collision m k w L hkm hslope hcut (heq.trans hupper.symm)

end LtsH1

namespace LtsH1

theorem middle_ge_five (m k w L d : ℕ) (hk : 2 ≤ k) (hkm : k < m)
    (hL : 2 ≤ L) (hrd : m + w ≤ d) (ht : m.descFactorial k = d + L + 1)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ (d + 1).ascFactorial L → p ≤ m + w) :
    5 ≤ m := by
  by_contra hm
  have hcases : (m = 3 ∧ k = 2) ∨ (m = 4 ∧ k = 2) ∨ (m = 4 ∧ k = 3) := by omega
  have hp : (m.descFactorial k - 1).Prime := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [Nat.descFactorial_succ] <;> decide
  have hdiv := LtsH1Small.prime_dvd_asc_of_mem d L (m.descFactorial k - 1) hp
    (by omega) (by omega)
  have hle := hsmooth _ hp hdiv
  omega

theorem h1_bridge
    (hc : ∀ m k w L d : ℕ,
      5 ≤ m → 2 ≤ k → k < m → 2 ≤ L → L < w → m + w ≤ d →
      m.descFactorial k = d + L + 1 → m.descFactorial k < 2 * d →
      w < k * L → w.factorial ∣ (d + 1).ascFactorial L →
      (∀ p : ℕ, p.Prime → p ∣ (d + 1).ascFactorial L → p ≤ m + w) →
      (m + 1).ascFactorial w ≠ (d + 1).ascFactorial L) :
    ∀ left middle right bottom : ℕ,
      1 ≤ left → left < middle → middle < right → right ≤ bottom →
      let top := middle.descFactorial (middle - left)
      bottom + 2 ≤ top - 1 → top < 2 * bottom →
      right - middle < (middle - left) * (top - 1 - bottom) →
      (right - middle).factorial ∣ (top - 1).descFactorial (top - 1 - bottom) →
      (∀ prime : ℕ, prime.Prime → prime ∣ (top - 1).descFactorial (top - 1 - bottom) →
        prime ≤ right) →
      right.descFactorial (right - middle) ≠
        (top - 1).descFactorial (top - 1 - bottom) := by
  intro left middle right bottom hleft hlm hmr hrb
  dsimp only
  intro hgap hband hslope hdiv hsmooth heq
  let k := middle - left
  let w := right - middle
  let L := middle.descFactorial k - 1 - bottom
  change bottom + 2 ≤ middle.descFactorial k - 1 at hgap
  change middle.descFactorial k < 2 * bottom at hband
  change w < k * L at hslope
  have hkpos : 0 < k := by dsimp [k]; omega
  have hkm : k < middle := by dsimp [k]; omega
  have hk : 2 ≤ k := by
    by_contra h
    have hone : k = 1 := by omega
    rw [hone, Nat.descFactorial_one] at hgap
    omega
  have hL : 2 ≤ L := by dsimp [L]; omega
  have ht : middle.descFactorial k = bottom + L + 1 := by dsimp [L]; omega
  have hminus : middle.descFactorial k - 1 = bottom + L := by omega
  have hr : middle + w = right := by dsimp [w]; omega
  have hrd : middle + w ≤ bottom := by omega
  have heqa : (middle + 1).ascFactorial w = (bottom + 1).ascFactorial L := by
    change right.descFactorial w = (middle.descFactorial k - 1).descFactorial L at heq
    rw [← hr, hminus, Nat.add_descFactorial_eq_ascFactorial,
      Nat.add_descFactorial_eq_ascFactorial] at heq
    exact heq
  have hdiva : w.factorial ∣ (bottom + 1).ascFactorial L := by
    change w.factorial ∣ (middle.descFactorial k - 1).descFactorial L at hdiv
    rwa [hminus, Nat.add_descFactorial_eq_ascFactorial] at hdiv
  have hsmootha : ∀ p : ℕ, p.Prime → p ∣ (bottom + 1).ascFactorial L →
      p ≤ middle + w := by
    intro p hp hpd
    have hd' : p ∣ (middle.descFactorial k - 1).descFactorial L := by
      rwa [hminus, Nat.add_descFactorial_eq_ascFactorial]
    have hh := hsmooth p hp hd'
    omega
  have hm5 := middle_ge_five middle k w L bottom hk hkm hL hrd ht hsmootha
  have hLw := right_block_longer (by omega : 0 < middle) (by omega : 0 < L) hrd heqa
  exact hc middle k w L bottom hm5 hk hkm hL hLw hrd ht hband hslope hdiva hsmootha heqa

end LtsH1

theorem OMA.solution : OMA.R_oeis_a108069_R2.H1 :=
  LtsH1.h1_bridge (fun m k w L d hm hk hkm hL hLw hrd ht hband hslope hdiv hsmooth heq =>
    LtsH1.normalized_no_collision m k w L d (m.descFactorial k)
      hm hk hkm hL hLw hrd ht rfl hband hslope hdiv hsmooth heq)
