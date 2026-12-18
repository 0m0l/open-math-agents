import OMAReductions.R_oeis_a298904_R1

/-!
# A298904 prime-power peaks from mixed-factor landing bounds

If a Cunningham chain starts at an odd prime and its terminal value has
a prime-power successor, that successor returns to a prime no larger
than the chain start. For a square, this follows from the two-adic
valuations of the factors r - 1 and r + 1. Higher exponents force an
odd divisor of the chain start minus one that is larger than r.

Mixed-factor exits can instead increase the start of a new chain.
We bound their landing primes separately for exactly two distinct prime
factors and at least three. Bounds on the landing primes suffice, since
Fermat's little theorem bounds the length of each increasing chain.

This refines the increasing-chain and terminal-factorization arguments
of Air-crypto in the parent reduction.
-/

namespace OMA.R_oeis_a298904_R1_H1_R1

open OMA.S_oeis_a298904

private theorem up_zero (p : ℕ) (hp : 1 ≤ p) : (2 ^ (0 : ℕ) * (p - 1) + 1) = p := by
  simp
  omega

private theorem up_succ (p n : ℕ) : (2 ^ (n + 1) * (p - 1) + 1) = 2 * (2 ^ n * (p - 1) + 1) - 1 := by
  rw [pow_succ]
  have h : 2 ^ n * 2 * (p - 1) = 2 * (2 ^ n * (p - 1)) := by ring
  rw [h]
  omega

private theorem up_not_prime {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ¬ (2 ^ (p - 1) * (p - 1) + 1).Prime := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro heq
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast heq)
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdvd
    omega
  have hpow := ZMod.pow_card_sub_one_eq_one htwo
  have hcast : (↑(p - 1) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hdvd : p ∣ (2 ^ (p - 1) * (p - 1) + 1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [Nat.cast_pow, Nat.cast_mul, hpow, hcast]
  have hbig : p < (2 ^ (p - 1) * (p - 1) + 1) := by
    have hpow' : 2 ≤ (2 : ℕ) ^ (p - 1) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ p - 1 by omega)
      simpa using h
    have hmul := Nat.mul_le_mul_right (p - 1) hpow'
    omega
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hdvd with heq | heq <;> omega

private theorem increasing_run_bound {p n : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (hall : ∀ i ≤ n, (2 ^ i * (p - 1) + 1).Prime) : n < p - 1 := by
  by_contra! hn
  exact up_not_prime hp hne (hall (p - 1) hn)

/-- The endpoint of k successive increasing steps from s is 1 + 2^k(s - 1).
A prime-power endpoint with exponent divisible by four has an odd divisor
of s - 1 larger than the sole prime successor r. -/
private theorem base_gt_successor_of_large_exponent {s q r e k : ℕ}
    (hr₂ : 2 ≤ r) (hrodd : r % 2 = 1) (he : 2 ≤ e) (hs : 2 ≤ s)
    (hchain : q = 2 ^ k * (s - 1) + 1)
    (hpeak : 2 * q - 1 = r ^ (2 ^ e)) :
    let a := (r ^ 2 + 1) / 2
    a ∣ s - 1 ∧ r < a ∧ a < s := by
  let a := (r ^ 2 + 1) / 2
  change a ∣ s - 1 ∧ r < a ∧ a < s
  have ha : 2 * a = r ^ 2 + 1 ∧ a % 2 = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, r = 2 * u + 1 := ⟨r / 2, by omega⟩
    have hiden : r ^ 2 + 1 = 2 * (2 * (u * u + u) + 1) := by rw [hu]; ring
    have hap : a = 2 * (u * u + u) + 1 := by dsimp [a]; omega
    exact ⟨by omega, by omega⟩
  have hrbig : r < a := by
    have hu : 3 ≤ r := by omega
    have hl := Nat.mul_le_mul_left r hu
    nlinarith [ha.1, hl]
  have hcop : a.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.mod_eq_zero_of_dvd h
      omega)).symm
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hr4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hfour : a ∣ r ^ 4 - 1 := by
    refine ⟨2 * (r ^ 2 - 1), ?_⟩
    have hsub : r ^ 2 - 1 + 1 = r ^ 2 := Nat.sub_add_cancel hr2
    have hprod : a * (2 * (r ^ 2 - 1)) + 1 = r ^ 4 := by
      calc
        _ = (2 * a) * (r ^ 2 - 1) + 1 := by ring
        _ = (r ^ 2 + 1) * (r ^ 2 - 1) + 1 := by rw [ha.1]
        _ = r ^ 4 := by nlinarith [congrArg (fun t : ℕ => (r ^ 2 + 1) * t) hsub]
    omega
  have hmod : 1 ≡ r ^ 4 [MOD a] := (Nat.modEq_iff_dvd' hr4).mpr hfour
  have heqpow : 2 ^ e = 4 * 2 ^ (e - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel he]
    rw [pow_add]
    ring
  have hmod' : 1 ≡ r ^ (2 ^ e) [MOD a] := by
    rw [heqpow, pow_mul]
    simpa using hmod.pow (2 ^ (e - 2))
  have hdvd : a ∣ 2 ^ (k + 1) * (s - 1) := by
    have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow (2 ^ e) r (by omega))).mp hmod'
    rw [← hpeak, hchain] at hd
    rw [pow_succ]
    have hminus : 2 * (2 ^ k * (s - 1) + 1) - 1 - 1 =
        2 ^ k * 2 * (s - 1) := by
      rw [show 2 ^ k * 2 * (s - 1) = 2 * (2 ^ k * (s - 1)) by ring]
      omega
    rwa [hminus] at hd
  have has : a ∣ s - 1 := (hcop.pow_right (k + 1)).dvd_of_dvd_mul_left hdvd
  have hle := Nat.le_of_dvd (show 0 < s - 1 by omega) has
  exact ⟨has, hrbig, by omega⟩

/-- A large-exponent peak is at most quadratic in the start of its
increasing segment, and its sole prime successor is smaller than that start. -/
private theorem large_exponent_peak_quadratic {s q r e k : ℕ}
    (hs : 2 ≤ s) (hr : r.Prime) (he : 2 ≤ e)
    (hchain : q = 2 ^ k * (s - 1) + 1)
    (hpeak : 2 * q - 1 = r ^ (2 ^ e)) :
    q ≤ 2 * (s - 1) ^ 2 ∧ r < s := by
  have hr₂ := hr.two_le
  have hrodd := hr.eq_two_or_odd.resolve_left (by
    intro hr'
    have hpow : 0 < (2 : ℕ) ^ e := by positivity
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ e = n + 1 := ⟨2 ^ e - 1, by omega⟩
    rw [hr', hn, pow_succ] at hpeak
    omega)
  let v := r ^ (2 ^ (e - 2))
  have hvge : r ≤ v := by
    unfold v
    have hpow : 0 < (2 : ℕ) ^ (e - 2) := by positivity
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < r)
      (show 1 ≤ 2 ^ (e - 2) by omega)
  have hvodd : v % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hrodd).pow)
  have heqpow : 2 ^ e = 2 ^ (e - 2) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel he]
    rw [pow_add]
    rfl
  have hpeak' : 2 * q - 1 = v ^ (2 ^ 2) := by
    rw [hpeak, heqpow, pow_mul]
    rfl
  obtain ⟨_, _, hab⟩ := base_gt_successor_of_large_exponent (by omega : 2 ≤ v) hvodd
    (by decide : 2 ≤ 2) hs hchain hpeak'
  have hvlt : v ^ 2 ≤ 2 * (s - 1) := by
    -- The floor of (v²+1)/2 is at most s-1.
    have hfloor : (v ^ 2 + 1) / 2 ≤ s - 1 := by omega
    omega
  have hsq : v ^ 2 * v ^ 2 ≤ (2 * (s - 1)) * (2 * (s - 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hqpos : 1 ≤ q := by omega
  norm_num at hpeak'
  have hvlt' : v < s := by omega
  constructor
  · rw [show (2 * (s - 1)) * (2 * (s - 1)) = 4 * (s - 1) ^ 2 by ring] at hsq
    rw [show v ^ 2 * v ^ 2 = v ^ 4 by ring] at hsq
    omega
  · omega

/-- A square-power terminal peak also has a nonincreasing exit when its
increasing segment starts at an odd vertex. -/
private theorem square_peak_nonexpanding {s q r k : ℕ}
    (hs : 3 ≤ s) (hso : s % 2 = 1) (hr : r.Prime)
    (hchain : q = 2 ^ k * (s - 1) + 1)
    (hpeak : 2 * q - 1 = r ^ 2) :
    r ≤ s ∧ q ≤ s ^ 2 := by
  have hr₂ := hr.two_le
  have hro := hr.eq_two_or_odd.resolve_left (by
    intro he
    rw [he] at hpeak
    norm_num at hpeak
    omega)
  have hid : (r - 1) * (r + 1) = 2 ^ (k + 1) * (s - 1) := by
    have hrr : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    have h₁ : (r - 1) * (r + 1) + 1 = r ^ 2 := by
      nlinarith [congrArg (fun t : ℕ => t * (r + 1)) hrr]
    have h₂ : r ^ 2 = 2 * (2 ^ k * (s - 1)) + 1 := by
      rw [hchain] at hpeak
      omega
    rw [pow_succ]
    calc
      _ = 2 * (2 ^ k * (s - 1)) := by omega
      _ = _ := by ring
  have hd : 2 ^ (k + 2) ∣ (r - 1) * (r + 1) := by
    have hso₂ : s - 1 = 2 * (s / 2) := by omega
    exact ⟨s / 2, by rw [hid, hso₂, show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring⟩
  have hd_of_odd_half {x y : ℕ} (hx : x = 2 * (x / 2)) (ho : x / 2 % 2 = 1)
      (hxy : 2 ^ (k + 2) ∣ x * y) : 2 ^ (k + 1) ∣ y := by
    have hp : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, Nat.mul_comm]
    rw [hp, hx] at hxy
    have hxy' : 2 * 2 ^ (k + 1) ∣ 2 * (x / 2 * y) := by
      simpa only [Nat.mul_assoc] using hxy
    have hcancel := (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hxy'
    have hcop : (2 : ℕ).Coprime (x / 2) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.mod_eq_zero_of_dvd h
        omega)
    exact (hcop.pow_left (k + 1)).dvd_of_dvd_mul_left hcancel
  have hpow : 2 ^ (k + 1) ≤ r + 1 := by
    by_cases h : r % 4 = 3
    · have hdiv := hd_of_odd_half (x := r - 1) (y := r + 1) (by omega) (by omega) hd
      exact Nat.le_of_dvd (by omega) hdiv
    · have hdiv := hd_of_odd_half (x := r + 1) (y := r - 1) (by omega) (by omega)
        (by simpa only [Nat.mul_comm (r + 1) (r - 1)] using hd)
      exact (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
  have hle : r ≤ s := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_right (show s - 1 < r - 1 by omega)
      (show 0 < r + 1 by omega)
    have hmul := Nat.mul_le_mul_right (s - 1) hpow
    rw [Nat.mul_comm (s - 1) (r + 1)] at hlt
    omega
  have hsq : r ^ 2 ≤ s ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hle hle
  exact ⟨hle, by omega⟩

private theorem composite_landing_le {q r : ℕ} (hq : q.Prime) (hqr : Step q r)
    (hn : ¬ (2 * q - 1).Prime) : r ≤ q := by
  have hq₂ := hq.two_le
  obtain ⟨k, hk⟩ := hqr.2
  by_contra! h
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
    omega
  have hkle : k ≤ 1 := by
    by_contra! h'
    have hmul := Nat.mul_le_mul_left r (show 2 ≤ k by omega)
    omega
  have hk₁ : k = 1 := by omega
  have he : 2 * q - 1 = r := by simpa [hk₁] using hk
  exact hn (he ▸ hqr.1)

private theorem asc_mod_twelve {a q : ℕ} (ha : a.Prime) (hq : q.Prime)
    (he : q = 2 * a - 1) (hbig : 5 < q) : q % 12 = 1 := by
  have haodd := ha.eq_two_or_odd.resolve_left (by omega)
  have ha₀ : a % 3 ≠ 0 := by
    intro hz
    have he' := (Nat.dvd_prime_two_le ha (by decide : 2 ≤ 3)).mp
      (Nat.dvd_of_mod_eq_zero hz)
    omega
  have ha₂ : a % 3 ≠ 2 := by
    intro hz
    have hdiv : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have he' := (Nat.dvd_prime_two_le hq (by decide : 2 ≤ 3)).mp hdiv
    omega
  omega

/-- If all mixed-factor steps reachable from p land below B, every reachable
prime lies on an increasing segment starting below max(p, B, 5). -/
private theorem bounded_mixed_landings_chain {p B : ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ Reach p, ∀ r, Step q r →
      q % 12 = 1 → 1 < (2 * q - 1).primeFactors.card → r ≤ B) :
    ∀ q ∈ Reach p,
      q = 2 ∨ ∃ s k : ℕ, s.Prime ∧ 3 ≤ s ∧ s ≤ max (max p B) 5 ∧
        q = (2 ^ k * (s - 1) + 1) ∧ ∀ i ≤ k, (2 ^ i * (s - 1) + 1).Prime := by
  have seed {r : ℕ} (hr : r.Prime) (hrB : r ≤ max (max p B) 5) :
      r = 2 ∨ ∃ s k : ℕ, s.Prime ∧ 3 ≤ s ∧ s ≤ max (max p B) 5 ∧
        r = (2 ^ k * (s - 1) + 1) ∧ ∀ i ≤ k, (2 ^ i * (s - 1) + 1).Prime := by
    by_cases h : r = 2
    · exact Or.inl h
    · have hr3 : 3 ≤ r := by have := hr.two_le; omega
      have he := up_zero r (by omega)
      refine Or.inr ⟨r, 0, hr, hr3, hrB, he.symm, ?_⟩
      intro i hi
      rwa [Nat.eq_zero_of_le_zero hi, he]
  intro q hq
  induction hq with
  | refl => exact seed hp ((le_max_left p B).trans (le_max_left _ 5))
  | @tail q r hq hqr ih =>
      rcases ih with he | ⟨s, k, hs, hs3, hsB, hsk, hprime⟩
      · have hrdvd : r ∣ 3 := by simpa [he] using hqr.2
        have he' := (Nat.prime_dvd_prime_iff_eq hqr.1 (by decide : Nat.Prime 3)).mp hrdvd
        exact seed hqr.1 (by subst r; exact (by decide : 3 ≤ 5).trans (le_max_right _ 5))
      · have hqprime : q.Prime := hsk ▸ hprime k le_rfl
        by_cases hmixed : 1 < (2 * q - 1).primeFactors.card
        · have hnext : ¬ (2 * q - 1).Prime := by
            intro h
            have he := Nat.primeFactors_prime_pow (by decide : (1 : ℕ) ≠ 0) h
            rw [pow_one] at he
            rw [he, Finset.card_singleton] at hmixed
            omega
          have hrq := composite_landing_le hqprime hqr hnext
          by_cases hsmall : q ≤ max (max p B) 5
          · exact seed hqr.1 (hrq.trans hsmall)
          · have hmod : q % 12 = 1 := by
              cases k with
              | zero =>
                  have h := up_zero s (by omega)
                  rw [h] at hsk
                  omega
              | succ k =>
                  rw [up_succ] at hsk
                  exact asc_mod_twelve (hprime k (by omega)) hqprime hsk (by omega)
            exact seed hqr.1 ((hB q hq r hqr hmod hmixed).trans
              ((le_max_right p B).trans (le_max_left _ 5)))
        · by_cases hnext : (2 * q - 1).Prime
          · have he' := (Nat.prime_dvd_prime_iff_eq hqr.1 hnext).mp hqr.2
            have hsk' : r = (2 ^ (k + 1) * (s - 1) + 1) := by rw [up_succ, ← hsk, he']
            refine Or.inr ⟨s, k + 1, hs, hs3, hsB, hsk', ?_⟩
            intro i hi
            rcases lt_or_eq_of_le hi with h | rfl
            · exact hprime i (by omega)
            · rw [← hsk']
              exact hqr.1
          · obtain ⟨u, e, hu, he, hw⟩ :=
                OMA.R_oeis_a298904_R1.terminal_prime_power hqprime hnext (by omega)
            have hrdu : r ∣ u :=
              hqr.1.dvd_of_dvd_pow (hw ▸ hqr.2)
            have hru := (Nat.prime_dvd_prime_iff_eq hqr.1 hu).mp hrdu
            have hsodd := hs.eq_two_or_odd.resolve_left (by omega)
            have hu_le : u ≤ s := by
              by_cases he' : e = 1
              · exact (square_peak_nonexpanding hs3 hsodd hu hsk
                  (by simpa [he'] using hw)).1
              · exact (large_exponent_peak_quadratic (by omega) hu (by omega) hsk hw).2.le
            exact seed hqr.1 ((hru ▸ hu_le).trans hsB)

/-- The original reachable set is finite if the destinations of its
mixed-factor steps are bounded. Pure prime-power exits need no hypothesis. -/
private theorem finite_of_bounded_mixed_landings {p B : ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ Reach p, ∀ r, Step q r →
      q % 12 = 1 → 1 < (2 * q - 1).primeFactors.card → r ≤ B) : (Reach p).Finite := by
  let M := max (max p B) 5
  apply (Set.finite_Iic (2 ^ M * (M - 1) + 2)).subset
  intro q hq
  change q ≤ 2 ^ M * (M - 1) + 2
  rcases bounded_mixed_landings_chain hp hB q hq with rfl | ⟨s, k, hs, hs3, hsM, hqval, hprime⟩
  · omega
  · have hkle := increasing_run_bound hs (by omega) hprime
    have hkM : k ≤ M := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hkM
    have hmul := Nat.mul_le_mul hpow (show s - 1 ≤ M - 1 by omega)
    rw [hqval]
    omega

/-- Bound the landing primes from reachable peaks with exactly two distinct factors. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ q ∈ Reach p, q % 12 = 1 →
    (2 * q - 1).primeFactors.card = 2 → ∀ r, Step q r → r ≤ B

/-- Bound the landing primes from reachable peaks with at least three distinct factors. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ q ∈ Reach p, q % 12 = 1 →
    3 ≤ (2 * q - 1).primeFactors.card → ∀ r, Step q r → r ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a298904_R1.H1 := by
  intro h₁ h₂ p hp
  obtain ⟨B₁, hB₁⟩ := h₁ p hp
  obtain ⟨B₂, hB₂⟩ := h₂ p hp
  have hfinite := finite_of_bounded_mixed_landings hp (B := max B₁ B₂) (by
    intro q hq r hqr hmod hcard
    by_cases hc : (2 * q - 1).primeFactors.card = 2
    · exact (hB₁ q hq hmod hc r hqr).trans (le_max_left _ _)
    · exact (hB₂ q hq hmod (by omega) r hqr).trans (le_max_right _ _))
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  exact ⟨B, fun _ hq _ _ => hB hq⟩

end OMA.R_oeis_a298904_R1_H1_R1
