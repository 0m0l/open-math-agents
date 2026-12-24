import OMAReductions.R_oeis_a210531_R1
import Mathlib

/-!
# Reduction `oeis-a210531.R1.H2.R1`

Unconditionally proves the sufficient direction of the Stewart–Sierpiński
characterization of practical numbers:
  For `m > 0`, if every prime factor `p ∈ m.primeFactors` satisfies
  `p ≤ (∑ d ∈ (∏ q ∈ m.primeFactors.filter (· < p), q ^ m.factorization q).divisors, d) + 1`,
  then `Practical m`.

This completely eliminates the subset-sum quantifier `Practical (n + k ^ 3)`
in `OMA.R_oeis_a210531_R1.H2` and splits `3000 < n` into the two structurally
distinct residue regimes:
- `H1`: `n % 4 = 2` (the rigid regime where `v_2(n + k^3) = 1` and `3 ∣ n + k^3` are forced).
- `H2`: `n % 4 ≠ 2` (where higher 2-adic valuations are accessible).
-/

namespace OMA.R_oeis_a210531_R1_H2_R1

open OMA.S_oeis_a210531

private lemma practical_one : Practical 1 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hk' : k ≤ 1 := by simpa using hk
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma sum_divisors_mul_prime_le (a p : ℕ) (ha : 0 < a) (hp : p.Prime) :
    ∑ d ∈ (a * p).divisors, d ≤ (p + 1) * ∑ d ∈ a.divisors, d := by
  have hsub : (a * p).divisors ⊆ a.divisors ∪ a.divisors.image (· * p) := by
    intro d hd
    have hdvd : d ∣ a * p := (Nat.mem_divisors.mp hd).1
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨e, rfl⟩
      have hea : e ∣ a := (Nat.mul_dvd_mul_iff_right hp.pos).mp (by simpa [mul_comm] using hdvd)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e, Nat.mem_divisors.mpr ⟨hea, ha.ne'⟩, mul_comm e p⟩)
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hda : d ∣ a := hcop.dvd_of_dvd_mul_right hdvd
      exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hda, ha.ne'⟩)
  have hunion :
      ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d ≤
        (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := by
    have h := Finset.sum_union_inter (s₁ := a.divisors) (s₂ := a.divisors.image (· * p)) (f := id)
    simp only [id_eq] at h
    omega
  calc
    ∑ d ∈ (a * p).divisors, d
        ≤ ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := hunion
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, (d * p) := by
          gcongr
          exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (p + 1) * ∑ d ∈ a.divisors, d := by
          rw [← Finset.sum_mul]
          ring

private lemma practical_mul_prime {a p : ℕ} (ha : Practical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : Practical (a * p) := by
  rcases ha with ⟨ha_pos, ha_rep⟩
  have hap_pos : 0 < a * p := Nat.mul_pos ha_pos hp.pos
  refine ⟨hap_pos, fun k hk => ?_⟩
  have hsmall : ∀ m : ℕ, m ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) →
      ∃ s : Finset ℕ, s ⊆ (a * p).divisors ∧ ∑ d ∈ s, d = m := by
    intro m hm
    set q := m / p with hq_def
    set r := m % p with hr_def
    have hdm : p * q + r = m := Nat.div_add_mod m p
    have hr_lt : r < p := Nat.mod_lt m hp.pos
    have hr_le : r ≤ ∑ d ∈ a.divisors, d := by omega
    have hq_le : q ≤ ∑ d ∈ a.divisors, d := by
      have hmul : p * q < p * ((∑ d ∈ a.divisors, d) + 1) := by
        have : p * ((∑ d ∈ a.divisors, d) + 1) = p * (∑ d ∈ a.divisors, d) + p := by ring
        omega
      have hlt := Nat.lt_of_mul_lt_mul_left hmul
      omega
    obtain ⟨sr, hsr_sub, hsr_sum⟩ := ha_rep r hr_le
    obtain ⟨sq, hsq_sub, hsq_sum⟩ := ha_rep q hq_le
    set sqp := sq.image (· * p)
    have hdisj : Disjoint sr sqp := by
      rw [Finset.disjoint_left]
      intro x hxr hxq
      rcases Finset.mem_image.mp hxq with ⟨y, hy, rfl⟩
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hsq_sub hy)).1 ha_pos
      have hxp : p ≤ y * p := Nat.le_mul_of_pos_left p hy_pos
      have hxr_le : y * p ≤ r := by
        rw [← hsr_sum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxr
      omega
    refine ⟨sr ∪ sqp, Finset.union_subset ?_ ?_, ?_⟩
    · intro d hd
      have hda := Nat.mem_divisors.mp (hsr_sub hd)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hda.1 p, hap_pos.ne'⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hda := Nat.mem_divisors.mp (hsq_sub hd)
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hda.1 p, hap_pos.ne'⟩
    · rw [Finset.sum_union hdisj, hsr_sum]
      have hinj : Function.Injective (· * p) := fun x y hxy =>
        Nat.eq_of_mul_eq_mul_right hp.pos hxy
      rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.sum_mul, hsq_sum]
      nlinarith
  by_cases hkle : k ≤ p * (∑ d ∈ a.divisors, d) + (p - 1)
  · exact hsmall k hkle
  · have hsig_le := sum_divisors_mul_prime_le a p ha_pos hp
    set k' := (∑ d ∈ (a * p).divisors, d) - k
    have hk'_le : k' ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have hexp : (p + 1) * (∑ d ∈ a.divisors, d) =
          p * (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, d := by ring
      have h1 : k' ≤ ∑ d ∈ a.divisors, d := by omega
      have h2 : ∑ d ∈ a.divisors, d ≤ p * (∑ d ∈ a.divisors, d) :=
        Nat.le_mul_of_pos_left _ hp.pos
      omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hsmall k' hk'_le
    refine ⟨(a * p).divisors \ s, Finset.sdiff_subset, ?_⟩
    have hsum_add : (∑ d ∈ (a * p).divisors \ s, d) + ∑ d ∈ s, d = ∑ d ∈ (a * p).divisors, d :=
      Finset.sum_sdiff hs_sub
    omega

private lemma sum_divisors_mono_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    ∑ d ∈ a.divisors, d ≤ ∑ d ∈ b.divisors, d := by
  refine Finset.sum_le_sum_of_subset ?_
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hab, hb.ne'⟩

private lemma practical_mul_prime_pow {a p e : ℕ} (ha : Practical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : Practical (a * p ^ e) := by
  induction e with
  | zero => simpa using ha
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    refine practical_mul_prime ih hp ?_
    have hmono := sum_divisors_mono_of_dvd (Nat.mul_pos ha.1 (pow_pos hp.pos e))
      (dvd_mul_right a (p ^ e))
    omega

private lemma practical_of_stewart {m : ℕ} (hm : 0 < m)
    (hstew : ∀ p ∈ m.primeFactors,
      p ≤ (∑ d ∈ (∏ q ∈ m.primeFactors.filter (· < p), q ^ m.factorization q).divisors, d) + 1) :
    Practical m := by
  have hprod_eq : ∏ q ∈ m.primeFactors, q ^ m.factorization q = m := by
    have h := Nat.prod_factorization_pow_eq_self hm.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hprefix : ∀ B : ℕ, Practical (∏ q ∈ m.primeFactors.filter (· < B), q ^ m.factorization q) := by
    intro B
    induction B with
    | zero =>
      have : m.primeFactors.filter (· < 0) = ∅ := by
        ext x; simp
      rw [this, Finset.prod_empty]
      exact practical_one
    | succ B ih =>
      by_cases hB : B ∈ m.primeFactors
      · have hfilt : m.primeFactors.filter (· < B + 1) =
            insert B (m.primeFactors.filter (· < B)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hlt⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
            · exact Or.inr ⟨hx, h⟩
            · exact Or.inl h
          · rintro (h | ⟨hx, hlt⟩)
            · subst h; exact ⟨hB, Nat.lt_succ_self x⟩
            · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
        have hnotmem : B ∉ m.primeFactors.filter (· < B) := by simp
        rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
        exact practical_mul_prime_pow ih (Nat.prime_of_mem_primeFactors hB) (hstew B hB)
      · have hfilt : m.primeFactors.filter (· < B + 1) = m.primeFactors.filter (· < B) := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, hlt⟩
            refine ⟨hx, ?_⟩
            have hne : x ≠ B := fun h => hB (h ▸ hx)
            omega
          · rintro ⟨hx, hlt⟩
            exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
        rw [hfilt]
        exact ih
  have hall : m.primeFactors.filter (· < m + 1) = m.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hle := Nat.le_of_dvd hm hdvd
    omega
  have h := hprefix (m + 1)
  rwa [hall, hprod_eq] at h

/-- Rigid `n % 4 = 2` regime (`n > 3000`) under the Stewart–Sierpiński prime-factorization criterion. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n % 4 = 2 →
    ∃ k : ℕ, k < n ∧
      ∀ p ∈ (n + k ^ 3).primeFactors,
        p ≤ (∑ d ∈ (∏ q ∈ (n + k ^ 3).primeFactors.filter (· < p),
          q ^ (n + k ^ 3).factorization q).divisors, d) + 1

/-- Non-rigid `n % 4 ≠ 2` regime (`n > 3000`) under the Stewart–Sierpiński prime-factorization criterion. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → n % 4 ≠ 2 →
    ∃ k : ℕ, k < n ∧
      ∀ p ∈ (n + k ^ 3).primeFactors,
        p ≤ (∑ d ∈ (∏ q ∈ (n + k ^ 3).primeFactors.filter (· < p),
          q ^ (n + k ^ 3).factorization q).divisors, d) + 1

theorem main : H1 → H2 → OMA.R_oeis_a210531_R1.H2 := by
  intro h1 h2 n hn
  by_cases hmod : n % 4 = 2
  · obtain ⟨k, hk, hstew⟩ := h1 n hn hmod
    exact ⟨k, hk, practical_of_stewart (by positivity) hstew⟩
  · obtain ⟨k, hk, hstew⟩ := h2 n hn hmod
    exact ⟨k, hk, practical_of_stewart (by positivity) hstew⟩

end OMA.R_oeis_a210531_R1_H2_R1
