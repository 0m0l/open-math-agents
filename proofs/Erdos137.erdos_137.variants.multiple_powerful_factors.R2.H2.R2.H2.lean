import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2
import Mathlib

/-!
# A primitive triple from seven shifts

We use the polynomial identity of @FelixDou in the R2 reduction, centered at
y = t + 6. The smaller degree-six product is 80 modulo y. This controls the
common factor before division. Its constant multiplier 432 contributes
only the primes 2 and 3 to the radical.
-/

open Filter UniqueFactorizationMonoid
open scoped BigOperators

namespace SevenShifts

def A (t : ℕ) := 432 * (t + 6)
def B (t : ℕ) := (t + 1) * (t + 5)^3 * (t + 10)^2
def C (t : ℕ) := (t + 11) * (t + 7)^3 * (t + 2)^2
def window (t : ℕ) : Finset ℕ :=
  {t + 1, t + 2, t + 5, t + 6, t + 7, t + 10, t + 11}

lemma identity (t : ℕ) : A t + B t = C t := by
  unfold A B C
  ring

lemma common (t : ℕ) : Nat.gcd (A t) (B t) ∣ 34560 := by
  let q := t^5 + 30*t^4 + 330*t^3 + 1620*t^2 + 3405*t + 2070
  have e : 432 * B t = 34560 + A t * q := by
    unfold B A q
    ring
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (A t) (B t)) q)).mpr
  rw [← e]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

lemma radPos {x : ℕ} (h : x ≠ 0) : 0 < radical x := by
  exact Nat.pos_of_ne_zero (fun e => h (by
    have d : radical x ∣ x := radical_dvd_self
    rw [e] at d
    exact zero_dvd_iff.mp d))

lemma rad432 : radical (432 : ℕ) ∣ 6 := by
  rw [show (432 : ℕ) = 2^4 * 3^3 by decide]
  apply dvd_trans radical_mul_dvd
  rw [radical_pow _ (by decide), radical_pow _ (by decide)]
  exact Nat.mul_dvd_mul radical_dvd_self radical_dvd_self

lemma radBound (t : ℕ) :
    radical (A t * B t * C t) ∣ 6 * ∏ x ∈ window t, radical x := by
  have ha : radical (A t) ∣ 6 * radical (t + 6) :=
    dvd_trans radical_mul_dvd (Nat.mul_dvd_mul rad432 (dvd_refl _))
  have hb : radical (B t) ∣ radical (t+1) * radical (t+5) * radical (t+10) := by
    unfold B
    refine dvd_trans radical_mul_dvd (Nat.mul_dvd_mul (dvd_trans radical_mul_dvd ?_) ?_)
    all_goals rw [radical_pow _ (by decide)]
  have hc : radical (C t) ∣ radical (t+11) * radical (t+7) * radical (t+2) := by
    unfold C
    refine dvd_trans radical_mul_dvd (Nat.mul_dvd_mul (dvd_trans radical_mul_dvd ?_) ?_)
    all_goals rw [radical_pow _ (by decide)]
  refine dvd_trans radical_mul_dvd (dvd_trans
    (Nat.mul_dvd_mul (dvd_trans radical_mul_dvd (Nat.mul_dvd_mul ha hb)) hc) ?_)
  apply dvd_of_eq
  norm_num [window, Finset.prod_insert]
  ring

lemma large (t : ℕ) : t^6 ≤ C t := by
  calc
    t^6 = t * t^3 * t^2 := by ring
    _ ≤ C t := Nat.mul_le_mul (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)

lemma result (t : ℕ) (ht : 34560 * 864^5 ≤ t) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
      a ^ 5 ≤ c ∧ t ≤ c ∧ t ^ 6 ≤ 34560 * c ∧
      radical (a * b * c) ≤ 6 * ∏ x ∈ window t, radical x := by
  let d := Nat.gcd (A t) (B t)
  let a := A t / d
  let b := B t / d
  let c := a + b
  have ha : d * a = A t := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : d * b = B t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : d * c = C t := by rw [show c = a + b from rfl, mul_add, ha, hb, identity]
  have hA : 0 < A t := by unfold A; positivity
  have hB : 0 < B t := by unfold B; positivity
  have hC : 0 < C t := by unfold C; positivity
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hA
  have hda : 0 < a := Nat.pos_of_mul_pos_left (ha.symm ▸ hA : 0 < d * a)
  have hdb : 0 < b := Nat.pos_of_mul_pos_left (hb.symm ▸ hB : 0 < d * b)
  have dd : d ≤ 34560 := Nat.le_of_dvd (by decide) (common t)
  have low : t^6 ≤ 34560 * c := (large t).trans
    (hc ▸ Nat.mul_le_mul_right c dd : C t ≤ 34560 * c)
  have atmost : a ≤ 864*t := calc
    a ≤ A t := Nat.div_le_self _ _
    _ ≤ 864*t := by unfold A; omega
  have pow : (864*t)^5 ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (34560 : ℕ) by decide)
    calc
      34560 * (864*t)^5 = 34560 * 864^5 * t^5 := by ring
      _ ≤ t * t^5 := Nat.mul_le_mul_right _ ht
      _ = t^6 := by ring
      _ ≤ 34560*c := low
  have tc : t ≤ c := calc
    t ≤ 864*t := by omega
    _ ≤ (864*t)^5 := Nat.le_self_pow (by decide) _
    _ ≤ c := pow
  refine ⟨a, b, c, hda, hdb, Nat.coprime_div_gcd_div_gcd hd, rfl,
    (Nat.pow_le_pow_left atmost _).trans pow, tc, low, ?_⟩
  have div : a * b * c ∣ A t * B t * C t := by
    refine Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ ?_) ?_
    · exact ⟨d, ha.symm.trans (mul_comm _ _)⟩
    · exact ⟨d, hb.symm.trans (mul_comm _ _)⟩
    · exact ⟨d, hc.symm.trans (mul_comm _ _)⟩
  apply Nat.le_of_dvd _ ((radical_dvd_radical div (by positivity)).trans (radBound t))
  apply Nat.mul_pos (by decide)
  apply Finset.prod_pos
  intro x hx
  apply radPos
  simp [window] at hx
  omega

end SevenShifts

open SevenShifts

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.H2 := by
  filter_upwards [eventually_ge_atTop (34560 * 864^5 : ℕ)] with t ht
  refine ⟨window t, ?_, ?_, result t ht⟩
  · intro x hx
    simp [window] at hx
    rw [Finset.mem_Ioc]
    omega
  · norm_num [window, Finset.card_insert_of_notMem]
