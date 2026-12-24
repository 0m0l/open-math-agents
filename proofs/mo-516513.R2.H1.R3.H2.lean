import OMAReductions.R_mo_516513_R2_H1_R3
import Mathlib

-- Credit: @bigdegenenergy
-- The bitset and prime-power lemmas use the approach in pull request 343599.
-- The residue certificates cover, for example, the factors 315, 311 squared, 313 squared and 317.

namespace OMA.P_mo_516513_six_315

open Finset ArithmeticFunction OMA.S_mo_516513

private def Band (m A B : ℕ) : Prop :=
  ∀ x : ℕ, A ≤ x → x ≤ B → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = x

private def reachable : List ℕ → ℕ
  | [] => 1
  | x :: xs => let z := reachable xs; z ||| (z <<< x)

private theorem reachable_sound {l : List ℕ} (hd : l.Nodup) {x : ℕ}
    (hx : (reachable l).testBit x = true) :
    ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = x := by
  induction l generalizing x with
  | nil =>
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ x => simp [reachable, Nat.testBit_succ] at hx
    subst x
    exact ⟨∅, empty_subset _, by simp⟩
  | cons a l ih =>
    rw [reachable, Nat.testBit_lor, Bool.or_eq_true] at hx
    have htail := (List.nodup_cons.mp hd).2
    rcases hx with hx | hx
    · obtain ⟨s, hs, hv⟩ := ih htail hx
      exact ⟨s, hs.trans (by simp), hv⟩
    · rw [Nat.testBit_shiftLeft] at hx
      have hax : a ≤ x := by
        by_contra! h
        simp [h.not_ge] at hx
      simp [hax] at hx
      obtain ⟨s, hs, hv⟩ := ih htail hx
      have ha : a ∉ s := fun hm => (List.nodup_cons.mp hd).1 (List.mem_toFinset.mp (hs hm))
      refine ⟨insert a s, ?_, ?_⟩
      · simpa using (insert_subset_insert a hs)
      · rw [sum_insert ha, hv]; omega

private theorem band_from_bits (m A B : ℕ) (l : List ℕ) (hn : 0 < m)
    (hd : l.Nodup) (hm : ∀ x ∈ l, x ∣ m)
    (test : (reachable l / 2^A) % 2^(B-A+1) = 2^(B-A+1)-1) :
    Band m A B := by
  intro x hlo hhi
  have hbit := congrArg (fun s : ℕ => s.testBit (x - A)) test
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.sub_add_cancel hlo] at hbit
  simp [show x - A < B - A + 1 by omega] at hbit
  obtain ⟨s, hs, hv⟩ := reachable_sound hd hbit
  exact ⟨s, fun d h => Nat.mem_divisors.mpr ⟨hm d (List.mem_toFinset.mp (hs h)), hn.ne'⟩, hv⟩

private abbrev geo (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private theorem geo_telescopes (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * geo p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [geo]; omega
  | succ e ih =>
    have he : geo p (e + 1) = geo p e + p ^ (e + 1) := by simp [geo, sum_range_succ]
    rw [he, Nat.mul_add, pow_succ p (e + 1)]
    calc
      (p - 1) * geo p e + (p - 1) * p ^ (e + 1) + 1
          = (p - 1) * p ^ (e + 1) + p ^ (e + 1) := by omega
      _ = ((p - 1) + 1) * p ^ (e + 1) := by ring
      _ = p ^ (e + 1) * p := by rw [show p - 1 + 1 = p by omega, Nat.mul_comm]

private theorem overlap {A B a b v x : ℕ} (hAB : A ≤ B) (hab : a ≤ b) (hv : 0 < v)
    (hwidth : A + v ≤ B + 1) (hlo : A + v * a ≤ x) (hhi : x ≤ B + v * b) :
    ∃ y z, A ≤ y ∧ y ≤ B ∧ a ≤ z ∧ z ≤ b ∧ x = y + v * z := by
  let z := min b ((x - A) / v)
  have hzd : z ≤ (x - A) / v := min_le_right _ _
  have hzB : z ≤ b := min_le_left _ _
  have hza : a ≤ z := le_min hab ((Nat.le_div_iff_mul_le hv).mpr (by
    rw [Nat.mul_comm a v]
    omega))
  have hzx : v * z ≤ x - A := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hv).mp hzd
  let y := x - v * z
  have hylo : A ≤ y := by dsimp [y]; omega
  have hyhi : y ≤ B := by
    by_cases hz : z = b
    · dsimp [y]; rw [hz]; omega
    · have he : z = (x - A) / v := by dsimp [z] at *; omega
      have hmm := Nat.mod_lt (x - A) hv
      have hd := Nat.mod_add_div (x - A) v
      rw [← he] at hd
      dsimp [y]; omega
  exact ⟨y, z, hylo, hyhi, hza, hzB, by dsimp [y]; omega⟩

private theorem prime_power_band {m p A B : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnp : ¬ (p ∣ m)) (hAB : A ≤ B)
    (hwidth : p ≤ B - A + 1) (hband : Band m A B) (e : ℕ) :
    Band (m * p ^ e) (A * geo p e) (B * geo p e) := by
  induction e with
  | zero => simpa [geo] using hband
  | succ e ih =>
    intro x hL hU
    let v := p ^ (e + 1)
    have hv : 0 < v := pow_pos hp.pos _
    have he : geo p (e + 1) = geo p e + v := by simp [geo, v, sum_range_succ]
    rw [he, Nat.mul_add, mul_comm A v] at hL
    rw [he, Nat.mul_add, mul_comm B v] at hU
    have hwidth' : A * geo p e + v ≤ B * geo p e + 1 := by
      have he' := geo_telescopes p e hp.one_lt.le
      change (p - 1) * geo p e + 1 = v at he'
      have hmono := Nat.mul_le_mul_right (geo p e) (show A + (p - 1) ≤ B by omega)
      rw [Nat.add_mul] at hmono
      omega
    obtain ⟨y, z, yl, yu, zl, zu, hxz⟩ := overlap (Nat.mul_le_mul_right _ hAB) hAB hv hwidth' hL hU
    obtain ⟨s, hs, hy⟩ := ih y yl yu
    obtain ⟨t, ht, hz⟩ := hband z zl zu
    have hdis : Disjoint s (t.image (v * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd he
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
      have hdvd := (Nat.mem_divisors.mp (hs hd)).1
      have hcanc : p ^ e * p ∣ p ^ e * m := by
        rw [← pow_succ, mul_comm (p ^ e) m]
        exact (dvd_mul_right v c).trans hdvd
      exact hnp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hcanc)
    refine ⟨s ∪ t.image (v * ·), union_subset ?_ ?_, ?_⟩
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans
        (Nat.mul_dvd_mul_left m (pow_dvd_pow p (by omega))), (Nat.mul_pos hm hv).ne'⟩
    · intro d hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      have hdvd : v * c ∣ m * v := by
        rw [mul_comm m v]
        exact Nat.mul_dvd_mul_left v (Nat.mem_divisors.mp (ht hc)).1
      exact Nat.mem_divisors.mpr ⟨hdvd, (Nat.mul_pos hm hv).ne'⟩
    · rw [sum_union hdis, sum_image, ← mul_sum, hy, hz, ← hxz]
      intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hv h

private theorem layer_sum {m p e a b : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnp : ¬ p ∣ m)
    (ha : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = a)
    (hb : ∃ t ⊆ (m * p ^ e).divisors, ∑ d ∈ t, d = b) :
    ∃ u ⊆ (m * p ^ (e + 1)).divisors, ∑ d ∈ u, d = a + p * b := by
  obtain ⟨s, hs, hsumS⟩ := ha
  obtain ⟨t, ht, hsumT⟩ := hb
  have hpos : m * p ^ (e + 1) ≠ 0 := (Nat.mul_pos hm (pow_pos hp.pos _)).ne'
  have hform : m * p ^ (e + 1) = p * (m * p ^ e) := by rw [pow_succ']; ring
  have hdis : Disjoint s (t.image (p * ·)) := by
    apply Finset.disjoint_left.mpr
    intro d hd ht'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht'
    exact hnp ((dvd_mul_right p x).trans (Nat.mem_divisors.mp (hs hd)).1)
  refine ⟨s ∪ t.image (p * ·), union_subset ?_ ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans (dvd_mul_right m _), hpos⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨hform ▸ Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp (ht hx)).1, hpos⟩
  · rw [sum_union hdis, sum_image, ← mul_sum, hsumS, hsumT]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h

private theorem minus_one_pow {m p e : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnp : ¬ p ∣ m)
    (hbase : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (m - 1) / 2)
    (hdig : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (p - 1) / 2)
    (hmOdd : Odd m) (hpOdd : Odd p) :
    ∃ s ⊆ (m * p ^ e).divisors, ∑ d ∈ s, d = (m * p ^ e - 1) / 2 := by
  have hmR := Nat.odd_iff.mp hmOdd
  have hpR := Nat.odd_iff.mp hpOdd
  induction e with
  | zero => simpa using hbase
  | succ e ih =>
    have hmpOdd : Odd (m * p ^ (e + 1)) := hmOdd.mul hpOdd.pow
    have hmpeOdd : Odd (m * p ^ e) := hmOdd.mul hpOdd.pow
    have hmpR := Nat.odd_iff.mp hmpOdd
    have hmpeR := Nat.odd_iff.mp hmpeOdd
    obtain ⟨s, hs, hsum⟩ := layer_sum hm hp hnp hdig ih
    refine ⟨s, hs, ?_⟩
    rw [hsum]
    have hpow : m * p ^ (e + 1) = p * (m * p ^ e) := by rw [pow_succ']; ring
    rw [hpow]
    have h1 : 2 * ((p - 1) / 2) = p - 1 := by omega
    have h2 : 2 * ((m * p ^ e - 1) / 2) = m * p ^ e - 1 := by omega
    have h3 : 2 * ((p - 1) / 2 + p * ((m * p ^ e - 1) / 2)) = p * (m * p ^ e) - 1 := by
      have hmp1 : 1 ≤ m * p ^ e := Nat.mul_pos hm (pow_pos hp.pos _)
      rw [Nat.mul_add, ← mul_assoc, mul_comm 2 p, mul_assoc, h1, h2]
      calc (p - 1) + p * (m * p ^ e - 1)
          = (p - 1) + (p * (m * p ^ e) - p) := by rw [Nat.mul_sub_left_distrib, mul_one]
        _ = p * (m * p ^ e) - 1 := by
            have : p ≤ p * (m * p ^ e) := Nat.le_mul_of_pos_right p hmp1
            omega
    omega

private theorem final_prime_power_high {m p e A B : ℕ}
    (hmOdd : Odd m) (hp : p.Prime) (hp3 : 3 ≤ p) (hnp : ¬ p ∣ m) (he : 0 < e)
    (hband : Band m A B)
    (hlo : 2 * A ≤ m) (hhi : m + 1 ≤ 2 * B)
    (hpLo : 2 * A + 1 ≤ p) (hpHi : p ≤ 2 * B - 1) :
    ∃ s ⊆ (m * p ^ e).divisors, ∑ d ∈ s, d = (m * p ^ e + 1) / 2 := by
  have hm : 0 < m := hmOdd.pos
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hmR := Nat.odd_iff.mp hmOdd
  have hpR := Nat.odd_iff.mp hpOdd
  have hbase : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (m - 1) / 2 :=
    hband ((m - 1) / 2) (by omega) (by omega)
  have hdig : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (p - 1) / 2 :=
    hband ((p - 1) / 2) (by omega) (by omega)
  have hfirst : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (p + 1) / 2 :=
    hband ((p + 1) / 2) (by omega) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hprev := minus_one_pow (e := j) hm hp hnp hbase hdig hmOdd hpOdd
  obtain ⟨s, hs, hsum⟩ := layer_sum hm hp hnp hfirst hprev
  refine ⟨s, hs, ?_⟩
  rw [hsum]
  have hpow : m * p ^ (j + 1) = p * (m * p ^ j) := by rw [pow_succ']; ring
  have hmpjOdd : Odd (m * p ^ j) := hmOdd.mul hpOdd.pow
  have hmpjR := Nat.odd_iff.mp hmpjOdd
  rw [hpow]
  have h1 : 2 * ((p + 1) / 2) = p + 1 := by omega
  have h2 : 2 * ((m * p ^ j - 1) / 2) = m * p ^ j - 1 := by omega
  have h3' : 2 * ((p + 1) / 2 + p * ((m * p ^ j - 1) / 2)) = p * (m * p ^ j) + 1 := by
    have hmp1 : 1 ≤ m * p ^ j := Nat.mul_pos hm (pow_pos hp.pos _)
    rw [Nat.mul_add, ← mul_assoc, mul_comm 2 p, mul_assoc, h1, h2]
    calc (p + 1) + p * (m * p ^ j - 1)
        = (p + 1) + (p * (m * p ^ j) - p) := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ = p * (m * p ^ j) + 1 := by
          have : p ≤ p * (m * p ^ j) := Nat.le_mul_of_pos_right p hmp1
          omega
  omega

private theorem prime_lt_of_def2 {m p e : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnp : ¬ p ∣ m)
    (hdef2 : sigma 1 m + 2 ≤ 2 * m) (habund : IsAbundant (m * p ^ e)) :
    p < m := by
  have hco : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hnp).pow_left e
  have hsig : 2 * m * p ^ e < sigma 1 m * geo p e := by
    unfold IsAbundant at habund
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m * p ^ e)
    have hmul : sigma 1 (m * p ^ e) = sigma 1 m * geo p e := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hco.symm, sigma_one_apply_prime_pow hp]
    rw [← hmul, sigma_one_apply, htot]
    linarith
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp2 : 2 ≤ p := hp.two_le
  have ht := geo_telescopes p e hp1
  rw [pow_succ] at ht
  have hmul_lt : 2 * m * (p - 1) < sigma 1 m * p := by
    have h1 : (p - 1) * (2 * m * p ^ e) < (p - 1) * (sigma 1 m * geo p e) :=
      Nat.mul_lt_mul_of_pos_left hsig (by omega)
    have h2 : (p - 1) * (sigma 1 m * geo p e) = sigma 1 m * ((p - 1) * geo p e) := by ring
    have h3 : sigma 1 m * ((p - 1) * geo p e) < sigma 1 m * (p ^ e * p) := by
      have hspos : 0 < sigma 1 m := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm)
          ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩⟩
      exact Nat.mul_lt_mul_of_pos_left (by omega) hspos
    have h4 : 2 * m * (p - 1) * p ^ e < sigma 1 m * p * p ^ e := by
      have : 2 * m * (p - 1) * p ^ e = (p - 1) * (2 * m * p ^ e) := by ring
      have : sigma 1 m * p * p ^ e = sigma 1 m * (p ^ e * p) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h4
  have hsub : (2 * m - sigma 1 m) * p < 2 * m := by
    have : sigma 1 m ≤ 2 * m := by omega
    have h1 : 2 * m * (p - 1) + 2 * m = 2 * m * p := by
      have : (p - 1) + 1 = p := by omega
      calc 2 * m * (p - 1) + 2 * m = 2 * m * ((p - 1) + 1) := by ring
        _ = 2 * m * p := by rw [this]
    have h2 : (2 * m - sigma 1 m) * p + sigma 1 m * p = 2 * m * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel this]
    omega
  have h2p : 2 * p ≤ (2 * m - sigma 1 m) * p := Nat.mul_le_mul_right p (by omega)
  omega

private def ds315 : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private theorem band315 : Band 315 3 306 :=
  band_from_bits 315 3 306 ds315 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem rep315 {a : ℕ} (ha : (reachable ds315).testBit a = true) :
    ∃ s ⊆ (315 : ℕ).divisors, ∑ d ∈ s, d = a := by
  obtain ⟨s, hs, hsum⟩ := reachable_sound (by decide : ds315.Nodup) ha
  exact ⟨s, hs.trans (by decide), hsum⟩

-- The lower prime layer can realize every residue of the target sum.
private theorem prime_residue {p : ℕ} (hp : p.Prime) (h107 : 107 ≤ p) (h311 : p ≤ 311)
    (x : ℕ) :
    ∃ a, a ≤ 3 * (p - 1) ∧ a ≡ x [MOD p] ∧ ∃ s ⊆ (315 : ℕ).divisors, ∑ d ∈ s, d = a := by
  let r := x % p
  have hr : r < p := Nat.mod_lt _ hp.pos
  by_cases hsmall : p ≤ 304
  · by_cases hlt : r < 3
    · refine ⟨r + p, by omega, ?_, band315 _ (by omega) (by omega)⟩
      change (r + p) % p = x % p
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · exact ⟨r, by omega, Nat.mod_eq_of_lt hr, band315 _ (by omega) (by omega)⟩
  have hc : p = 307 ∨ p = 311 := by
    interval_cases p <;> (try norm_num at hp) <;> norm_num
  rcases hc with rfl | rfl
  · have cert : ∀ z : Fin 307, ∃ k : Fin 3,
        (z : ℕ) + 307 * (k : ℕ) ≤ 624 ∧
        (reachable ds315).testBit ((z : ℕ) + 307 * (k : ℕ)) = true := by decide +kernel
    obtain ⟨k, hle, hk⟩ := cert ⟨r, hr⟩
    dsimp at hle
    refine ⟨r + 307 * (k : ℕ), by omega, ?_, rep315 hk⟩
    change (r + 307 * (k : ℕ)) % 307 = x % 307
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr, r]
  · have cert : ∀ z : Fin 311, ∃ k : Fin 3,
        (z : ℕ) + 311 * (k : ℕ) ≤ 624 ∧
        (reachable ds315).testBit ((z : ℕ) + 311 * (k : ℕ)) = true := by decide +kernel
    obtain ⟨k, hle, hk⟩ := cert ⟨r, hr⟩
    dsimp at hle
    refine ⟨r + 311 * (k : ℕ), by omega, ?_, rep315 hk⟩
    change (r + 311 * (k : ℕ)) % 311 = x % 311
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr, r]

private theorem band315_mul_pow {p : ℕ} (hp : p.Prime) (h107 : 107 ≤ p) (h311 : p ≤ 311)
    (e : ℕ) : Band (315 * p ^ e) (6 * p ^ e - 3) (306 * p ^ e) := by
  have hnp : ¬ p ∣ 315 := by
    intro hd
    obtain ⟨d, he⟩ := hd
    have hd3 : d ≤ 2 := by
      by_contra! h
      have := Nat.mul_le_mul h107 h
      omega
    interval_cases d <;> omega
  induction e with
  | zero => simpa using band315
  | succ e ih =>
    intro x hxL hxU
    obtain ⟨a, ha, hmod, hrep⟩ := prime_residue hp h107 h311 x
    have hpow : 0 < p ^ e := pow_pos hp.pos _
    have hL : p * (6 * p ^ e - 3) + 3 * (p - 1) = 6 * p ^ (e + 1) - 3 := by
      rw [Nat.mul_sub, Nat.mul_sub, pow_succ']
      have h1 := Nat.mul_le_mul_left p (show 3 ≤ 6 * p ^ e by omega)
      have h2 : p * (6 * p ^ e) = 6 * (p * p ^ e) := by ring
      omega
    have hax : a ≤ x := by omega
    obtain ⟨b, hb⟩ := (Nat.modEq_iff_dvd' hax).mp hmod
    have hx : x = a + p * b := by omega
    have hbL : 6 * p ^ e - 3 ≤ b := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      omega
    have hbU : b ≤ 306 * p ^ e := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [pow_succ'] at hxU
      have h2 : p * (306 * p ^ e) = 306 * (p * p ^ e) := by ring
      omega
    rw [hx]
    exact layer_sum (by decide) hp hnp hrep (ih b hbL hbU)

private theorem abundant_iff_sigma (n : ℕ) : IsAbundant n ↔ 2 * n < sigma 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold IsAbundant
  omega

private theorem sigma315 : sigma 1 315 = 624 := by decide +kernel

private theorem geo_cap {p : ℕ} (hp : p.Prime) (e : ℕ) :
    geo p e * (p - 1) < p ^ e * p := by
  have h := geo_telescopes p e hp.one_lt.le
  rw [pow_succ, mul_comm (p - 1)] at h
  omega

private theorem pow_le_geo (p e : ℕ) : p ^ e ≤ geo p e :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self e))

private theorem geo_le_double {p : ℕ} (hp : p.Prime) (e : ℕ) : geo p e ≤ 2 * p ^ e := by
  have h := geo_cap hp e
  have hh := Nat.mul_le_mul_right (p ^ e) (show p ≤ 2 * (p - 1) by have := hp.two_le; omega)
  rw [Nat.mul_comm _ (p ^ e)] at hh
  have h2 : 2 * (p - 1) * p ^ e = (2 * p ^ e) * (p - 1) := by ring
  rw [h2] at hh
  exact Nat.le_of_mul_le_mul_right (h.le.trans hh) (by have := hp.two_le; omega)

private theorem sigma_mul_pow {m p e : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    sigma 1 (m * p ^ e) = sigma 1 m * geo p e := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e), sigma_one_apply_prime_pow hp]

private theorem deficit315 {p : ℕ} (hp : p.Prime) (hpL : 107 ≤ p)
    (hnd : ¬ p ∣ 315) {e : ℕ} (he : 0 < e) :
    sigma 1 (315 * p ^ e) + 18 ≤ 2 * (315 * p ^ e) := by
  rw [sigma_mul_pow hp hnd, sigma315]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  clear he
  induction j with
  | zero => simp [geo, sum_range_succ]; omega
  | succ j ih =>
    have hG : geo p (j + 1 + 1) = 1 + p * geo p (j + 1) := by
      rw [geo, geo, geom_sum_succ]; ring
    rw [hG, pow_succ']
    have hmul := Nat.mul_le_mul_left p ih
    simp only [Nat.succ_eq_add_one] at hmul
    nlinarith only [hmul,hpL]

private def ratio (m : ℕ) : ℚ := (sigma 1 m : ℚ) / m

private theorem ratio_pos {m : ℕ} (hm : 0 < m) : 0 < ratio m := by
  have hs : 0 < sigma 1 m := by
    rw [sigma_one_apply]
    have h := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩)
    omega
  unfold ratio
  positivity

private theorem ratio_mul_pow {m p e : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    ratio (m * p ^ e) = ratio m * ratio (p ^ e) := by
  rw [ratio, sigma_mul_pow hp hnd]
  simp only [ratio, sigma_one_apply_prime_pow hp, Nat.cast_mul, Nat.cast_pow, div_mul_div_comm]

private theorem ratio_pow_le {p b e : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hbp : b ≤ p) :
    ratio (p ^ e) ≤ ((b : ℚ) / (b - 1 : ℚ)) := by
  have hpQ : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hbQ : (1 : ℚ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbpQ : (b : ℚ) ≤ p := by exact_mod_cast hbp
  have h := geo_cap hp e
  have hgeo : (geo p e : ℚ) * ((p : ℚ) - 1) < (p : ℚ)^e * p := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast h
  calc
    ratio (p ^ e) ≤ (p : ℚ) / (p - 1 : ℚ) := by
      simp only [ratio, sigma_one_apply_prime_pow hp, Nat.cast_pow]
      apply (div_le_div_iff₀ (pow_pos (by positivity) e) (by linarith)).mpr
      linarith only [hgeo]
    _ ≤ (b : ℚ) / (b - 1 : ℚ) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith only [hbpQ]

private theorem ratio_abundant {m : ℕ} (hm : 0 < m) (ha : IsAbundant m) :
    2 < ratio m := by
  apply (lt_div_iff₀ (show (0 : ℚ) < m by positivity)).mpr
  exact_mod_cast (abundant_iff_sigma m).mp ha

-- Bounds on abundancy constrain the first two primes beyond 315.
private theorem bounded_first_prime {p q r e f g : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r)
    (hdp : ¬ p ∣ 315) (hdq : ¬ q ∣ 315 * p ^ e)
    (hdr : ¬ r ∣ (315 * p ^ e) * q ^ f)
    (ha : IsAbundant (((315 * p ^ e) * q ^ f) * r ^ g)) :
    p ≤ 311 := by
  have pos₁ : 0 < 315 * p ^ e := Nat.mul_pos (by decide) (pow_pos hp.pos _)
  have pos₂ := Nat.mul_pos pos₁ (pow_pos hq.pos f)
  have h := ratio_abundant (Nat.mul_pos pos₂ (pow_pos hr.pos g)) ha
  by_contra! hlarge
  have h313 : 313 ≤ p := by
    have hne : p ≠ 312 := by intro h; subst p; norm_num at hp
    omega
  have ap := ratio_pow_le (e := e) hp (by decide : 2 ≤ 313) h313
  have aq := ratio_pow_le (e := f) hq (by decide : 2 ≤ 315) (by omega)
  have ar := ratio_pow_le (e := g) hr (by decide : 2 ≤ 317) (by omega)
  rw [ratio_mul_pow hr hdr, ratio_mul_pow hq hdq, ratio_mul_pow hp hdp] at h
  have u₁ := mul_le_mul_of_nonneg_left ap (ratio_pos (by decide : 0 < 315)).le
  have u₂ := mul_le_mul u₁ aq (ratio_pos (pow_pos hq.pos f)).le
    (mul_nonneg (ratio_pos (by decide : 0 < 315)).le (by norm_num))
  have u₃ := mul_le_mul u₂ ar (ratio_pos (pow_pos hr.pos g)).le
    (mul_nonneg (mul_nonneg (ratio_pos (by decide : 0 < 315)).le (by norm_num)) (by norm_num))
  have hnum : ratio 315 = 624 / 315 := by norm_num [ratio, sigma315]
  rw [hnum] at u₃ h
  norm_num at u₃ h
  linarith only [h,u₃]

private theorem bounded_second_prime {p q r e f g : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpL : 107 ≤ p) (hqr : q ≤ r) (he : 0 < e)
    (hdp : ¬ p ∣ 315) (hdq : ¬ q ∣ 315 * p ^ e)
    (hdr : ¬ r ∣ (315 * p ^ e) * q ^ f)
    (ha : IsAbundant (((315 * p ^ e) * q ^ f) * r ^ g)) :
    q ≤ 300 * p ^ e := by
  let t := p ^ e
  let m := 315 * t
  have ht : 0 < t := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos (by decide) ht
  have lim := deficit315 hp hpL hdp he
  change sigma 1 m + 18 ≤ 2 * m at lim
  have limQ : (sigma 1 m : ℚ) + 18 ≤ 2 * m := by exact_mod_cast lim
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have htQ : (0 : ℚ) < t := by exact_mod_cast ht
  have hmt : (m : ℚ) = 315 * t := by norm_num [m]
  have hratio : ratio m ≤ 2 - 18 / m := by
    unfold ratio
    apply (div_le_iff₀ hmQ).mpr
    rw [sub_mul, div_mul_cancel₀ _ hmQ.ne']
    linarith only [limQ]
  by_contra! hqL
  have hi₁ := ratio_pow_le (e := f) hq hq.two_le le_rfl
  have hi₂ := ratio_pow_le (e := g) hr hq.two_le hqr
  have hqpos : 0 < (q : ℚ) - 1 := by
    have hcast : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
    linarith
  have hqLower : 300 * (t : ℚ) ≤ (q : ℚ) - 1 := by
    have h : 300 * t + 1 ≤ q := by simpa [t] using hqL
    have hc : 300 * (t : ℚ) + 1 ≤ q := by exact_mod_cast h
    linarith
  let u : ℚ := 1 / ((q : ℚ) - 1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := by
    dsimp [u]
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
    apply (div_le_iff₀ hqpos).mpr
    linarith
  have hus : u * ((q : ℚ) - 1) = 1 := by
    dsimp [u]
    exact div_mul_cancel₀ _ hqpos.ne'
  have hum : 300 * (t : ℚ) * u ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hqLower hu.le, hus]
  have hform : ((q : ℚ) / (q - 1 : ℚ)) = 1 + u := by
    dsimp [u]
    field_simp
    ring
  rw [hform] at hi₁ hi₂
  have hs : ratio (q ^ f) * ratio (r ^ g) ≤ 1 + 3 * u := by
    have hpw := mul_le_mul hi₁ hi₂ (ratio_pos (pow_pos hr.pos g)).le (by positivity : 0 ≤ 1 + u)
    nlinarith only [hpw, mul_le_mul_of_nonneg_right hu₁ hu.le]
  have hab := ratio_abundant (Nat.mul_pos (Nat.mul_pos hm (pow_pos hq.pos f)) (pow_pos hr.pos g)) ha
  rw [ratio_mul_pow hr hdr, ratio_mul_pow hq hdq, mul_assoc] at hab
  have hupp := mul_le_mul_of_nonneg_left hs (ratio_pos hm).le
  have hlo : 18 / (m : ℚ) ≤ 2 := by
    apply (div_le_iff₀ hmQ).mpr
    exact_mod_cast (show 18 ≤ 2 * m by dsimp [m]; omega)
  have hp₁ := mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ 1 + 3 * u)
  have hp₂ : 6 * u ≤ 18 / (m : ℚ) := by
    apply (le_div_iff₀ hmQ).mpr
    rw [hmt]
    have : 0 ≤ (t : ℚ) * u := by positivity
    nlinarith only [hum, this]
  have hn : 0 ≤ (18 / (m : ℚ)) * u := by positivity
  linarith only [hab, hupp, hp₁,
    show (2 - 18 / (m : ℚ)) * (1 + 3 * u) ≤ 2 by nlinarith only [hp₂, hn]]

private theorem half_three_factors {p q r e f g : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpL : 107 ≤ p) (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r)
    (he : 0 < e) (hg : 0 < g)
    (hdp : ¬ p ∣ 315) (hdq : ¬ q ∣ 315 * p ^ e)
    (hdr : ¬ r ∣ (315 * p ^ e) * q ^ f)
    (ho : Odd ((315 * p ^ e) * q ^ f))
    (ha : IsAbundant (((315 * p ^ e) * q ^ f) * r ^ g))
    (hprim : ¬ IsAbundant ((315 * p ^ e) * q ^ f)) :
    ∃ s ⊆ (((315 * p ^ e) * q ^ f) * r ^ g).divisors,
      ∑ d ∈ s, d = (((315 * p ^ e) * q ^ f) * r ^ g + 1) / 2 := by
  have hpU := bounded_first_prime hp hq hr hpq hqr hdp hdq hdr ha
  have hqU := bounded_second_prime hp hq hr hpL (by omega) he hdp hdq hdr ha
  let t := p ^ e
  let v := q ^ f
  let w := r ^ g
  let m := 315 * t * v
  let A := (6 * t - 3) * geo q f
  let B := 306 * t * geo q f
  have ht : 0 < t := pow_pos hp.pos _
  have hv : 0 < v := pow_pos hq.pos _
  have hgeoLo : v ≤ geo q f := pow_le_geo q f
  have hgeoHi : geo q f ≤ 2 * v := geo_le_double hq f
  have hband : Band m A B := prime_power_band (Nat.mul_pos (by decide) ht) hq hdq
      (by omega) (by change q ≤ 306 * t - (6 * t - 3) + 1; change q ≤ 300 * t at hqU; omega)
      (band315_mul_pow hp hpL hpU e) f
  have hlo : 4 * A ≤ m := by
    dsimp [A,m]
    have h := Nat.mul_le_mul (show 6 * t - 3 ≤ 6 * t by omega) hgeoHi
    nlinarith only [h, Nat.zero_le (t * v)]
  have hhi : m + 1 ≤ 2 * B := by
    dsimp [B,m]
    have h := Nat.mul_le_mul_left (306 * t) hgeoLo
    have htprod := Nat.mul_pos ht hv
    nlinarith only [h, htprod]
  have h3 : 3 * A ≤ B := by
    dsimp [A,B]
    have h := Nat.mul_le_mul_right (geo q f) (show 3 * (6 * t - 3) ≤ 306 * t by omega)
    simpa only [mul_assoc] using h
  have hsig : sigma 1 m = 624 * geo p e * geo q f := by
    dsimp [m,t,v]
    rw [sigma_mul_pow hq hdq, sigma_mul_pow hp hdp, sigma315]
  have hdef : sigma 1 m + 2 ≤ 2 * m := by
    rw [abundant_iff_sigma] at hprim
    have hmod := Nat.odd_iff.mp ho
    have h4 : sigma 1 m % 4 = 0 := by
      rw [hsig]
      have : 624 * geo p e * geo q f = 4 * (156 * geo p e * geo q f) := by ring
      rw [this, Nat.mul_mod_right]
    change m % 2 = 1 at hmod
    change ¬ 2 * m < sigma 1 m at hprim
    omega
  have hrlt : r < m := prime_lt_of_def2 ho.pos hr hdr hdef ha
  change r < m at hrlt
  have hr3 : 3 ≤ r := by omega
  by_cases hs : r ≤ B - A + 1
  · have bw : Band (m * r ^ g) (A * geo r g) (B * geo r g) :=
      prime_power_band ho.pos hr hdr (by omega) hs hband g
    refine bw _ ?_ ?_
    · have hl : (4 * A) * geo r g ≤ m * (2 * w) :=
        Nat.mul_le_mul hlo (geo_le_double hr g)
      change 4 * A * geo r g ≤ m * (2 * w) at hl
      have h1 : 4 * A * geo r g = 2 * (2 * (A * geo r g)) := by ring
      have h2 : m * (2 * w) = 2 * (m * w) := by ring
      change A * geo r g ≤ (m * w + 1) / 2
      omega
    · have hu := Nat.mul_le_mul hhi (pow_le_geo r g)
      have hw : 0 < w := pow_pos hr.pos _
      change (m * w + 1) / 2 ≤ B * geo r g
      change (m + 1) * w ≤ 2 * B * geo r g at hu
      have : m * w + 1 ≤ 2 * (B * geo r g) := by nlinarith only [hu,hw]
      omega
  · exact final_prime_power_high (m := m) ho hr hr3 hdr hg hband (by omega) hhi (by omega) (by omega)

private theorem list_three {xs : List ℕ} (hlen : xs.length = 3) :
    ∃ p q r, xs = [p, q, r] := by
  rcases xs with _ | ⟨p, rest⟩
  · simp at hlen
  rcases rest with _ | ⟨q, rest⟩
  · simp at hlen
  rcases rest with _ | ⟨r, rest⟩
  · simp at hlen
  have hnil : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
  exact ⟨p,q,r,by simp [hnil]⟩

-- Primitivity rules out the abundant divisors 945, 1575 and 2205.
theorem half_six_mul315 {n : ℕ} (ho : Odd n) (ha : IsAbundant n)
    (hprim : ∀ d ∈ n.properDivisors, ¬ IsAbundant d)
    (hc : n.primeFactors.card = 6) (h315 : 315 ∣ n) :
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2 := by
  obtain ⟨k, rfl⟩ := h315
  have hk : 0 < k := Nat.pos_of_mul_pos_left ho.pos
  have forbid (x : ℕ) (hb : IsAbundant (315 * x))
      (hcard : (315 * x).primeFactors.card = 3) : ¬ x ∣ k := by
    intro hd
    have hdvd := Nat.mul_dvd_mul_left 315 hd
    have hlt : 315 * x < 315 * k := by
      apply lt_of_le_of_ne (Nat.le_of_dvd ho.pos hdvd)
      intro h
      rw [← h, hcard] at hc
      omega
    exact hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩) hb
  have hf315 : (315 : ℕ).primeFactors = {3,5,7} := by decide +kernel
  have co : (315 : ℕ).Coprime k := by
    apply (Nat.disjoint_primeFactors (by decide) hk.ne').mp
    rw [hf315, disjoint_left]
    intro p hp hpk
    have hd := Nat.dvd_of_mem_primeFactors hpk
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact forbid 3 (by rw [abundant_iff_sigma]; decide +kernel) (by decide +kernel) hd
    · exact forbid 5 (by rw [abundant_iff_sigma]; decide +kernel) (by decide +kernel) hd
    · exact forbid 7 (by rw [abundant_iff_sigma]; decide +kernel) (by decide +kernel) hd
  have hk3 : k.primeFactors.card = 3 := by
    rw [co.primeFactors_mul, card_union_of_disjoint co.disjoint_primeFactors, hf315] at hc
    exact Nat.add_left_cancel (show 3 + k.primeFactors.card = 3 + 3 by simpa using hc)
  obtain ⟨p,q,r,hshape⟩ := list_three (xs := k.primeFactors.sort) (by simpa using hk3)
  have hF : k.primeFactors = {p,q,r} := by
    have h := congrArg List.toFinset hshape
    simpa using h
  have hsorted : List.Pairwise (· < ·) [p,q,r] := by
    rw [← hshape]
    exact List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have hpq : p < q := (List.pairwise_cons.mp hsorted).1 _ (by simp)
  have hqr : q < r := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 _ (by simp)
  have hpr := hpq.trans hqr
  have memp : p ∈ k.primeFactors := by rw [hF]; simp
  have memq : q ∈ k.primeFactors := by rw [hF]; simp
  have memr : r ∈ k.primeFactors := by rw [hF]; simp
  have hp := Nat.prime_of_mem_primeFactors memp
  have hq := Nat.prime_of_mem_primeFactors memq
  have hr := Nat.prime_of_mem_primeFactors memr
  have pn : p ∣ k := Nat.dvd_of_mem_primeFactors memp
  have qn : q ∣ k := Nat.dvd_of_mem_primeFactors memq
  have rn : r ∣ k := Nat.dvd_of_mem_primeFactors memr
  have oddp (x : ℕ) (hx : x.Prime) (hd : x ∣ k) : Odd x := by
    apply hx.odd_of_ne_two
    rintro rfl
    have hdv := dvd_mul_of_dvd_right hd 315
    have hrem := Nat.mod_eq_zero_of_dvd hdv
    have hodd := Nat.odd_iff.mp ho
    omega
  have hop := oddp p hp pn
  have hoq := oddp q hq qn
  have hor := oddp r hr rn
  have hpq' : p + 2 ≤ q := by
    have := Nat.odd_iff.mp hop
    have := Nat.odd_iff.mp hoq
    omega
  have hqr' : q + 2 ≤ r := by
    have := Nat.odd_iff.mp hoq
    have := Nat.odd_iff.mp hor
    omega
  let e := k.factorization p
  let f := k.factorization q
  let g := k.factorization r
  have he : 0 < e := hp.factorization_pos_of_dvd hk.ne' pn
  have hf : 0 < f := hq.factorization_pos_of_dvd hk.ne' qn
  have hg : 0 < g := hr.factorization_pos_of_dvd hk.ne' rn
  have kval : k = p ^ e * q ^ f * r ^ g := by
    have h := Nat.prod_factorization_pow_eq_self hk.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors, hF] at h
    rw [prod_insert (by simp [hpq.ne,hpr.ne]), prod_pair hqr.ne] at h
    simpa [e,f,g,mul_assoc] using h.symm
  have form : 315 * k = ((315 * p ^ e) * q ^ f) * r ^ g := by
    rw [kval]
    ring
  have hd315 (x : ℕ) (hx : x.Prime) (hd : x ∣ k) : ¬ x ∣ 315 :=
    fun h => hx.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd h hd)
  have hdp := hd315 p hp pn
  have hdq315 := hd315 q hq qn
  have hdr315 := hd315 r hr rn
  have hdq : ¬ q ∣ 315 * p ^ e := by
    intro hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · exact hdq315 hd
    · exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)).symm
  have hdr : ¬ r ∣ (315 * p ^ e) * q ^ f := by
    intro hd
    rcases hr.dvd_mul.mp hd with hd | hd
    · rcases hr.dvd_mul.mp hd with hd | hd
      · exact hdr315 hd
      · exact hpr.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)).symm
    · exact hqr.ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd)).symm
  have hpnab : ¬ IsAbundant (315 * p) := by
    apply hprim _ (Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left 315 pn, ?_⟩)
    have h₁ := Nat.le_of_dvd (pow_pos hp.pos e) (dvd_pow_self p he.ne')
    have h₂ : 1 < q ^ f := one_lt_pow₀ hq.one_lt hf.ne'
    have h₃ : 0 < r ^ g := pow_pos hr.pos g
    rw [form]
    calc
      315 * p ≤ 315 * p ^ e := Nat.mul_le_mul_left 315 h₁
      _ < (315 * p ^ e) * q ^ f := lt_mul_of_one_lt_right (Nat.mul_pos (by decide) (pow_pos hp.pos _)) h₂
      _ ≤ ((315 * p ^ e) * q ^ f) * r ^ g := Nat.le_mul_of_pos_right _ h₃
  have hpL : 107 ≤ p := by
    rw [abundant_iff_sigma, ← pow_one p, sigma_mul_pow hp hdp, sigma315] at hpnab
    simp [geo, sum_range_succ, pow_one] at hpnab
    have p104 : 104 ≤ p := by omega
    by_contra! h
    interval_cases p <;> norm_num at hp
  let m := (315 * p ^ e) * q ^ f
  have hmpos : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp.pos _)) (pow_pos hq.pos _)
  have hmnab : ¬ IsAbundant m := by
    apply hprim _ (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩)
    · rw [form]; exact dvd_mul_right _ _
    · rw [form]
      exact lt_mul_of_one_lt_right hmpos (one_lt_pow₀ hr.one_lt hg.ne')
  have hmo : Odd m := ((by decide : Odd (315 : ℕ)).mul hop.pow).mul hoq.pow
  rw [form]
  exact half_three_factors hp hq hr hpL hpq' hqr' he hg hdp hdq hdr hmo (form ▸ ha) hmnab

end OMA.P_mo_516513_six_315

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3.H2 := by
  intro n odd abundant primitive card divides
  exact OMA.P_mo_516513_six_315.half_six_mul315 odd abundant primitive card divides
