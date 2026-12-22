import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1
import Mathlib

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1.R1.H2.R2
-- Credit: @William7743

/-
# Locating the Euler prime in an odd perfect number coprime to three

Take the Euler form from the parent. Collect complete prime powers
of exponent at least four in D, and the exponent-two part in Y.
All primes r in Y are 2 modulo 3, so Y and σ(Y) are coprime.

The unconditional lemma classify gives three finite searches per D.
If the Euler exponent is greater than one, n = D Y and Y divides σ(D).
Otherwise n = q D Y. The prime q divides σ(D) or it divides r²+r+1
for some r² in Y. In the latter case r cannot divide q+1, so r²
already divides σ(D). In either case q Y ≤ σ(D) σ(Y). The divisor
sum equation now forces (q+1)/2 ≤ D, Y < 2D² and n < 4D⁴.

This argument leaves D unbounded. H1, H2 and H3 are the respective
exclusion problems. The proof uses no numerical search result.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2

open Finset ArithmeticFunction

-- A high Euler exponent. No separate Euler prime has to be enumerated.
def H1 : Prop :=
  ∀ D : ℕ, 625 ≤ D → Odd D → ¬3 ∣ D →
    (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
    ∀ Y : ℕ, Y ∣ sigma 1 D →
    Odd Y → D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    D*Y ≤ 2*D^2 → sigma 1 D * sigma 1 Y ≠ 2*D*Y

-- A single Euler factor supplied by σ(D).
def H2 : Prop :=
  ∀ D : ℕ, 625 ≤ D → Odd D → ¬3 ∣ D →
    (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
    IsSquare D →
    ∀ q : ℕ, q.Prime → q % 12 = 1 → q ∣ sigma 1 D → (q+1)/2 ≤ D →
    ∀ Y : ℕ, Y ∣ sigma 1 D * ((q+1)/2) →
    Odd Y → D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    ¬q ∣ D*Y → Y < 2*D^2 → q*D*Y < 4*D^4 →
    sigma 1 D * ((q+1)/2) * sigma 1 Y ≠ q*D*Y

-- A single Euler factor coming only from the exponent-two block.
def H3 : Prop :=
  ∀ D : ℕ, 625 ≤ D → Odd D → ¬3 ∣ D →
    (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
    IsSquare D →
    ∀ s : ℕ, s.Prime → 5 ≤ s → s % 3 = 2 → s^2 ∣ sigma 1 D →
    ∀ q : ℕ, q.Prime → q % 12 = 1 → q ∣ s^2+s+1 → ¬q ∣ sigma 1 D → (q+1)/2 ≤ D →
    ∀ Y : ℕ, Y ∣ sigma 1 D * ((q+1)/2) →
    Odd Y → D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    ¬q ∣ D*Y → Y < 2*D^2 → q*D*Y < 4*D^4 →
    s^2 ∣ Y → sigma 1 D * ((q+1)/2) * sigma 1 Y ≠ q*D*Y

-- Elementary divisor-sum and residue lemmas adapted from the author's
-- previous 9/7 branch, https://lefttosolve.com/r/98979.
lemma sigma_sq {p : ℕ} (hp : p.Prime) :
    sigma 1 (p^2) = p^2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ]
  ring

lemma sigma_ge {n : ℕ} (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

-- A prime 2 mod 3 cannot divide a third cyclotomic value.
lemma avoid_two_mod_three {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 2) (x : ℕ) :
    ¬q ∣ x^2 + x + 1 := by
  intro hd
  have hcop : x.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have hh : q ∣ x^2 + x := by rw [sq]; exact dvd_add (dvd_mul_of_dvd_left h _) h
    exact hq.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hh).mpr hd))
  have hzero := Nat.modEq_zero_iff_dvd.mpr hd
  have hcube : x^3 ≡ 1 [MOD q] := by
    have e : (x^2 + x + 1) + x^3 = (x^2 + x + 1)*x + 1 := by ring
    apply hzero.add_left_cancel
    rw [e]
    simpa only [zero_mul] using (hzero.mul_right x).add_right 1
  have hfer := Nat.ModEq.pow_card_sub_one_eq_one hq hcop
  rw [show q - 1 = 3*(q/3) + 1 by omega, pow_succ, pow_mul] at hfer
  have hx : x ≡ 1 [MOD q] := by
    have hh : (x^3)^(q/3)*x ≡ x [MOD q] := by
      simpa using (hcube.pow (q/3)).mul_right x
    exact hh.symm.trans hfer
  have h3 : q ∣ 3 := (((hx.pow 2).add hx).add_right 1).dvd_iff (dvd_refl _) |>.mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h3
  omega

lemma one_mod_three {p : ℕ} (h : p % 3 = 1) : 3 ∣ p^2 + p + 1 := by
  have e : p ≡ 1 [MOD 3] := h
  exact ((((e.pow 2).add e).add_right 1).dvd_iff (dvd_refl _)).mpr (by decide)

-- A divisor q of the third cyclotomic value cannot pass the
-- underlying prime back through its own linear divisor sum q+1.
lemma no_return {r q : ℕ} (hr : 5 ≤ r) (hro : Odd r) (hqo : Odd q)
    (hd : q ∣ r^2+r+1) : ¬r ∣ q+1 := by
  intro h
  obtain ⟨m, hm⟩ := hd
  have hm' : r ∣ m+1 := by
    have hx := dvd_mul_of_dvd_left h m
    rw [show (q+1)*m = r*(r+1)+(m+1) by symm; linear_combination hm] at hx
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hx
  have hmin := Nat.le_of_dvd (by omega : 0 < m+1) hm'
  have hq : 2*r ≤ q+1 := by
    obtain ⟨t, ht⟩ := h
    have ht0 : t ≠ 0 := by intro e; simp [e] at ht
    have ht1 : t ≠ 1 := by
      intro e
      rw [e, mul_one] at ht
      rw [Nat.odd_iff] at hro hqo
      omega
    rw [ht, mul_comm]
    exact Nat.mul_le_mul_left r (by omega)
  have hl : (2*r-1)*(r-1) ≤ q*m :=
    Nat.mul_le_mul (by omega) (by omega)
  have ha : 2*r-1+1 = 2*r := by omega
  have hb : r-1+1 = r := by omega
  nlinarith

-- Split m² into a square D with all exponents at least four,
-- and an exact-square block Y. Record the origin of every prime of σ(Y).
set_option maxHeartbeats 700000 in
lemma separate_squares (m : ℕ) (h3 : ¬3 ∣ m) (hs : ¬3 ∣ sigma 1 (m^2)) :
    ∃ D Y : ℕ, m^2 = D*Y ∧ D.Coprime Y ∧ IsSquare D ∧
      (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) ∧
      (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) ∧
      (∀ q : ℕ, q.Prime → q ∣ sigma 1 Y →
        ∃ r : ℕ, r.Prime ∧ r^2 ∣ Y ∧ q ∣ r^2+r+1) := by
  induction m using Nat.recOnPrimePow with
  | zero => exact (h3 (dvd_zero _)).elim
  | one =>
    refine ⟨1, 1, by simp, by simp, ⟨1, rfl⟩, ?_, ?_, ?_⟩
    · exact fun r hr h => (hr.not_dvd_one h).elim
    · exact fun r hr h => (hr.not_dvd_one h).elim
    · intro q hq h
      rw [sigma_one] at h
      exact (hq.not_dvd_one h).elim
  | prime_pow_mul a p e hp hpa he ih =>
    have hc := ((hp.coprime_iff_not_dvd.mpr hpa).pow_right 2).pow_left e
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2)] at hs
    obtain ⟨D, Y, hDY, hcop, hsq, hD, hY, horig⟩ :=
      ih (fun h => h3 (dvd_mul_of_dvd_right h _)) (fun h => hs (dvd_mul_of_dvd_right h _))
    have hpdy := (hp.coprime_iff_not_dvd.mpr hpa).pow_right 2
    rw [hDY] at hpdy
    obtain ⟨hpD, hpY⟩ := Nat.coprime_mul_iff_right.mp hpdy
    rw [mul_pow, hDY]
    by_cases he1 : e = 1
    · subst e
      rw [pow_one] at hs ⊢
      have hm : p % 3 = 2 := by
        have hz : p % 3 ≠ 0 := by
          intro h
          rw [pow_one] at h3
          exact h3 (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _)
        have hn : p % 3 ≠ 1 := by
          intro h
          rw [sigma_sq hp] at hs
          exact hs (dvd_mul_of_dvd_left (one_mod_three h) _)
        omega
      refine ⟨D, p^2*Y, by ring, (hpD.symm.pow_right 2).mul_right hcop, hsq, hD, ?_, ?_⟩
      · intro r hr hd
        by_cases hrp : r = p
        · subst r
          refine ⟨hm, dvd_mul_right _ _, fun h => ?_⟩
          rw [pow_succ] at h
          exact hp.coprime_iff_not_dvd.mp hpY
            (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) h)
        · have hcp := ((Nat.coprime_primes hr hp).mpr hrp).pow_right 2
          obtain ⟨hmod, hy2, hy3⟩ := hY r hr (hcp.dvd_of_dvd_mul_left hd)
          exact ⟨hmod, dvd_mul_of_dvd_right hy2 _, fun h =>
            hy3 ((hcp.pow_left 3).dvd_of_dvd_mul_left h)⟩
      · intro q hq hd
        rw [isMultiplicative_sigma.map_mul_of_coprime (hpY.pow_left 2), sigma_sq hp] at hd
        rcases hq.dvd_mul.mp hd with h | h
        · exact ⟨p, hp, dvd_mul_right _ _, h⟩
        · obtain ⟨r, hr, hr2, hq'⟩ := horig q hq h
          exact ⟨r, hr, dvd_mul_of_dvd_right hr2 _, hq'⟩
    · refine ⟨(p^e)^2*D, Y, by ring, ((hpY.pow_left e).pow_left 2).mul_left hcop,
        (IsSquare.sq _).mul hsq, ?_, hY, horig⟩
      intro r hr hd
      rcases hr.dvd_mul.mp hd with h | h
      · rw [← pow_mul] at h ⊢
        have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)
        subst r
        exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
      · exact dvd_mul_of_dvd_right (hD r hr h) _

lemma separate_coprime {Y : ℕ}
    (hY : ∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y)
    (ho : ∀ q : ℕ, q.Prime → q ∣ sigma 1 Y →
      ∃ r : ℕ, r.Prime ∧ r^2 ∣ Y ∧ q ∣ r^2+r+1) :
    Y.Coprime (sigma 1 Y) := by
  apply Nat.coprime_of_dvd
  intro q hq hqy hqσ
  obtain ⟨r, _, _, h⟩ := ho q hq hqσ
  exact avoid_two_mod_three hq (hY q hq hqy).1 r h

-- An exact exponent of two lets us compare σ(Y)/Y with a local ratio.
lemma local_ratio {r Y : ℕ} (hr : r.Prime) (hY : 0 < Y) (h2 : r^2 ∣ Y) (h3 : ¬r^3 ∣ Y) :
    (r^2+r+1)*Y ≤ r^2 * sigma 1 Y := by
  obtain ⟨b, hb⟩ := h2
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [hb,h] at hY)
  have hcop : r.Coprime b := by
    apply hr.coprime_iff_not_dvd.mpr
    intro hd
    apply h3
    rw [hb, pow_succ]
    exact mul_dvd_mul_left _ hd
  rw [hb, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left 2), sigma_sq hr]
  calc
    _ = r^2*((r^2+r+1)*b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sigma_ge hb0))

-- If q comes from a square r², that entire square has to divide σ(D).
-- In particular one never needs to search for q over all primes.
set_option maxHeartbeats 500000 in
lemma euler_source {D Y q : ℕ}
    (hd : 0 < D) (hy : 0 < Y) (hyo : Odd Y) (hq : q.Prime) (hq12 : q % 12 = 1)
    (hs : sigma 1 D * ((q+1)/2) * sigma 1 Y = q*D*Y)
    (hdiv : Y ∣ sigma 1 D * ((q+1)/2))
    (hY : ∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y)
    (ho : ∀ q : ℕ, q.Prime → q ∣ sigma 1 Y →
      ∃ r : ℕ, r.Prime ∧ r^2 ∣ Y ∧ q ∣ r^2+r+1) :
    q*Y ≤ sigma 1 D * sigma 1 Y ∧
    (q ∣ sigma 1 D ∨ (¬q ∣ sigma 1 D ∧ ∃ r : ℕ,
      r.Prime ∧ 5 ≤ r ∧ r % 3 = 2 ∧ r^2 ∣ Y ∧ r^2 ∣ sigma 1 D ∧ q ∣ r^2+r+1)) := by
  by_cases h : q ∣ sigma 1 D
  · exact ⟨Nat.mul_le_mul (Nat.le_of_dvd (sigma_pos 1 D hd.ne') h) (sigma_ge hy), Or.inl h⟩
  have hq0 := hq.one_lt
  have hnot : ¬ q ∣ (q+1)/2 :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hqσ : q ∣ sigma 1 Y := by
    have hdq : q ∣ sigma 1 D * ((q+1)/2) * sigma 1 Y := by
      rw [hs, mul_assoc]; exact dvd_mul_right _ _
    exact ((hq.coprime_iff_not_dvd.mpr h).mul_right
      (hq.coprime_iff_not_dvd.mpr hnot)).dvd_of_dvd_mul_left hdq
  obtain ⟨r, hr, h2, he⟩ := ho q hq hqσ
  have hry := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) h2
  obtain ⟨hm, _, h3⟩ := hY r hr hry
  have hro := hyo.of_dvd_nat hry
  have hr5 : 5 ≤ r := by have := Nat.odd_iff.mp hro; omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hnr : ¬r ∣ (q+1)/2 :=
    fun h' => no_return hr5 hro hqodd he (h'.trans (Nat.div_dvd_of_dvd
      (by omega : 2 ∣ q+1)))
  have hrd := ((hr.coprime_iff_not_dvd.mpr hnr).pow_left 2).dvd_of_dvd_mul_right
    (h2.trans hdiv)
  refine ⟨?_, Or.inr ⟨h, r, hr, hr5, hm, h2, hrd, he⟩⟩
  calc
    q*Y ≤ (r^2+r+1)*Y := Nat.mul_le_mul_right Y (Nat.le_of_dvd (by positivity) he)
    _ ≤ r^2*sigma 1 Y := local_ratio hr hy h2 h3
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_of_dvd (sigma_pos 1 D hd.ne') hrd)

lemma high_min {D : ℕ} (hd : 1 < D) (ho : Odd D) (h3 : ¬3 ∣ D)
    (hfull : ∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) : 625 ≤ D := by
  have hp := Nat.minFac_prime hd.ne'
  have hpd := Nat.minFac_dvd D
  have h5 : 5 ≤ D.minFac := by
    have := Nat.odd_iff.mp (ho.of_dvd_nat hpd)
    have hne : D.minFac ≠ 3 := fun h => h3 (h ▸ hpd)
    have := hp.two_le
    omega
  exact (Nat.pow_le_pow_left h5 4).trans (Nat.le_of_dvd (by omega) (hfull _ hp hpd))

-- The two cases in which the Euler prime has exponent one.
-- Its source forces (q+1)/2 ≤ D, hence also a quartic search bound.
set_option maxHeartbeats 600000 in
lemma bounded_special {D Y q : ℕ}
    (hdo : Odd D) (hd3 : ¬3 ∣ D) (hyo : Odd Y) (hq : q.Prime) (hq12 : q % 12 = 1)
    (hfull : ∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D)
    (hY : ∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y)
    (ho : ∀ q : ℕ, q.Prime → q ∣ sigma 1 Y →
      ∃ r : ℕ, r.Prime ∧ r^2 ∣ Y ∧ q ∣ r^2+r+1)
    (hs : sigma 1 D * ((q+1)/2) * sigma 1 Y = q*D*Y) :
    625 ≤ D ∧ (q+1)/2 ≤ D ∧ Y ∣ sigma 1 D * ((q+1)/2) ∧
    Y < 2*D^2 ∧ q*D*Y < 4*D^4 ∧
    (q ∣ sigma 1 D ∨ (¬q ∣ sigma 1 D ∧ ∃ r : ℕ,
      r.Prime ∧ 5 ≤ r ∧ r % 3 = 2 ∧ r^2 ∣ Y ∧ r^2 ∣ sigma 1 D ∧ q ∣ r^2+r+1)) := by
  have hd : 0 < D := by rw [Nat.odd_iff] at hdo; omega
  have hy : 0 < Y := by rw [Nat.odd_iff] at hyo; omega
  have hq0 := hq.one_lt
  let Q := (q+1)/2
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hQ2 : 2*Q = q+1 := by dsimp [Q]; omega
  have hdiv : Y ∣ sigma 1 D * Q :=
    (separate_coprime hY ho).dvd_of_dvd_mul_right (by rw [hs]; exact dvd_mul_left _ _)
  obtain ⟨hsource, hcases⟩ := euler_source hd hy hyo hq hq12 hs hdiv hY ho
  have hQD : Q ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q*Y by positivity)
    calc
      _ ≤ sigma 1 D * sigma 1 Y * Q := Nat.mul_le_mul_right _ hsource
      _ = q*D*Y := by rw [mul_right_comm]; exact hs
      _ = _ := by ring
  have hd1 : 1 < D := by dsimp [Q] at hQD; omega
  have hsd := sigma_pos 1 D hd.ne'
  have hsmall : sigma 1 D < 2*D := by
    have hle : sigma 1 D * Q ≤ q*D :=
      Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left (sigma 1 D * Q) (sigma_ge hy)).trans hs.le) hy
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    calc
      _ < sigma 1 D * (q+1) := Nat.mul_lt_mul_of_pos_left (by omega) hsd
      _ = 2 * (sigma 1 D * Q) := by rw [← hQ2]; ring
      _ ≤ 2 * (q*D) := Nat.mul_le_mul_left _ hle
      _ = _ := by ring
  have hys : Y < 2*D^2 := by
    calc
      Y ≤ sigma 1 D * Q := Nat.le_of_dvd (by positivity) hdiv
      _ ≤ sigma 1 D * D := Nat.mul_le_mul_left _ hQD
      _ < 2*D*D := Nat.mul_lt_mul_of_pos_right hsmall hd
      _ = _ := by ring
  refine ⟨high_min hd1 hdo hd3 hfull, hQD, hdiv, hys, ?_, hcases⟩
  calc
    q*D*Y < q*D*(2*D^2) := Nat.mul_lt_mul_of_pos_left hys (by positivity)
    _ ≤ 2*D*D*(2*D^2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show q ≤ 2*D by omega))
    _ = _ := by ring

-- If the Euler prime occurs to higher exponent it belongs to D itself.
lemma bounded_high {D Y : ℕ} (hd : 0 < D) (hy : 0 < Y) (hc : Y.Coprime (sigma 1 Y))
    (he : sigma 1 D * sigma 1 Y = 2*D*Y) :
    Y ∣ sigma 1 D ∧ D*Y ≤ 2*D^2 := by
  have hdiv := hc.dvd_of_dvd_mul_right (show Y ∣ sigma 1 D * sigma 1 Y by
    rw [he]; exact dvd_mul_left _ _)
  have hle : sigma 1 D ≤ 2*D :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (sigma_ge hy)).trans he.le) hy
  refine ⟨hdiv, ?_⟩
  calc
    D*Y ≤ D*(2*D) := Nat.mul_le_mul_left D ((Nat.le_of_dvd (sigma_pos 1 D hd.ne') hdiv).trans hle)
    _ = _ := by ring

-- No exclusion hypothesis is needed for the classification or the bounds.
set_option maxHeartbeats 900000 in
lemma classify {n q α m : ℕ} (hn : Nat.Perfect n) (hq : q.Prime)
    (hq12 : q % 12 = 1) (ha : α % 4 = 1) (hqm : ¬q ∣ m) (hm3 : ¬3 ∣ m)
    (he : n = q^α*m^2) (hn12 : n % 12 = 1) :
    ∃ D Y : ℕ, 625 ≤ D ∧ Odd D ∧ ¬3 ∣ D ∧
      (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) ∧
      Odd Y ∧ D.Coprime Y ∧
      (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) ∧
      ((α ≠ 1 ∧ n = D*Y ∧ n ≤ 2*D^2 ∧ Y ∣ sigma 1 D ∧
        sigma 1 D * sigma 1 Y = 2*D*Y) ∨
      (α = 1 ∧ n = q*D*Y ∧ n < 4*D^4 ∧ IsSquare D ∧
        ¬q ∣ D*Y ∧ (q+1)/2 ≤ D ∧ Y ∣ sigma 1 D * ((q+1)/2) ∧ Y < 2*D^2 ∧
        sigma 1 D * ((q+1)/2) * sigma 1 Y = q*D*Y ∧
        (q ∣ sigma 1 D ∨ (¬q ∣ sigma 1 D ∧ ∃ r : ℕ,
          r.Prime ∧ 5 ≤ r ∧ r % 3 = 2 ∧ r^2 ∣ Y ∧ r^2 ∣ sigma 1 D ∧ q ∣ r^2+r+1)))) := by
  have hn3 : ¬3 ∣ n := by omega
  have hno : Odd n := Nat.odd_iff.mpr (by omega)
  have hc := (hq.coprime_iff_not_dvd.mpr hqm).pow_right 2
  have hsum : sigma 1 (q^α) * sigma 1 (m^2) = 2*n := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left α), ← he, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have hs3 : ¬3 ∣ sigma 1 (m^2) := by
    intro h
    have hh := dvd_mul_of_dvd_right h (sigma 1 (q^α))
    rw [hsum] at hh
    exact hn3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left hh)
  obtain ⟨D, Y, hm, hDY, hsq, hfull, hY, ho⟩ := separate_squares m hm3 hs3
  rw [hm, isMultiplicative_sigma.map_mul_of_coprime hDY] at hsum
  rw [hm] at he hc
  have hfact : n = (q^α*D)*Y := he.trans (mul_assoc _ _ _).symm
  have hdy : D*Y ∣ n := by rw [he]; exact dvd_mul_left _ _
  have hdd := (dvd_mul_right D Y).trans hdy
  have hyd := (dvd_mul_left Y D).trans hdy
  have hdo := hno.of_dvd_nat hdd
  have hyo := hno.of_dvd_nat hyd
  have hd3 : ¬3 ∣ D := fun h => hn3 (h.trans hdd)
  by_cases ha1 : α = 1
  · subst α
    have hσq : sigma 1 (q^1) = q+1 := by
      rw [sigma_one_apply_prime_pow hq]
      simp [Finset.sum_range_succ, add_comm]
    rw [hσq] at hsum
    rw [pow_one] at hfact
    have hs : sigma 1 D * ((q+1)/2) * sigma 1 Y = q*D*Y := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc
        _ = (2*((q+1)/2)) * (sigma 1 D * sigma 1 Y) := by ring
        _ = _ := by rw [show 2*((q+1)/2) = q+1 by omega, hsum, hfact]
    obtain ⟨hmin, hqd, hdiv, hys, hb, hsrc⟩ :=
      bounded_special hdo hd3 hyo hq hq12 hfull hY ho hs
    exact ⟨D, Y, hmin, hdo, hd3, hfull, hyo, hDY, hY,
      Or.inr ⟨rfl, hfact, hfact.trans_lt hb, hsq, hq.coprime_iff_not_dvd.mp hc,
        hqd, hdiv, hys, hs, hsrc⟩⟩
  · let E := q^α*D
    have hed : E ∣ n := by rw [hfact]; exact dvd_mul_right _ _
    have heo := hno.of_dvd_nat hed
    have he3 : ¬3 ∣ E := fun h => hn3 (h.trans hed)
    have he1 : 1 < E := by
      have hqe : q ∣ E := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : α ≠ 0)) _
      exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hed hn.2) hqe)
    have hhigh : ∀ r : ℕ, r.Prime → r ∣ E → r^4 ∣ E := by
      intro r hr hd
      rcases hr.dvd_mul.mp hd with h | h
      · have hrq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)
        subst r
        exact dvd_mul_of_dvd_left (pow_dvd_pow q (by omega : 4 ≤ α)) _
      · exact dvd_mul_of_dvd_right (hfull _ hr h) _
    obtain ⟨hqD, hqY⟩ := Nat.coprime_mul_iff_right.mp hc
    have hbal : sigma 1 E * sigma 1 Y = 2*E*Y := by
      unfold E
      rw [isMultiplicative_sigma.map_mul_of_coprime (hqD.pow_left α), mul_assoc, hsum, hfact]
      ring
    obtain ⟨hdiv, hb⟩ := bounded_high (by omega : 0 < E) (Nat.pos_of_dvd_of_pos hyd hn.2)
      (separate_coprime hY ho) hbal
    exact ⟨E, Y, high_min he1 heo he3 hhigh, heo, he3, hhigh, hyo,
      (hqY.pow_left α).mul_left hDY, hY,
      Or.inl ⟨ha1, hfact, hfact.trans_le hb, hdiv, hbal⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1.H2 := by
  intro h₁ h₂ h₃ n q α m hn hq hq12 ha _ hqm _ hm3 he hn12 _
  obtain ⟨D, Y, hmin, hdo, hd3, hfull, hyo, hc, hY, cases⟩ :=
    classify hn hq hq12 ha hqm hm3 he hn12
  rcases cases with ⟨_, hfactor, hb, hd, hbal⟩ |
    ⟨_, hfactor, hb, hsq, hqd, hQ, hd, hy, hbal, hsrc⟩
  · rw [hfactor] at hb
    exact h₁ D hmin hdo hd3 hfull Y hd hyo hc hY hb hbal
  · rw [hfactor] at hb
    rcases hsrc with h | ⟨h, r, hr, hr5, hm, hrY, hrD, hqr⟩
    · exact h₂ D hmin hdo hd3 hfull hsq q hq hq12 h hQ Y hd hyo hc hY hqd hy hb hbal
    · exact h₃ D hmin hdo hd3 hfull hsq r hr hr5 hm hrD q hq hq12 hqr h hQ Y hd hyo hc
        hY hqd hy hb hrY hbal

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2
