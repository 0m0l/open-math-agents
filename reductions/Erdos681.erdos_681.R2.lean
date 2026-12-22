import FormalConjectures.ErdosProblems.«681»

/-!
# Erdős 681 R2: a one-shift sieve with a positive-density residual complement

The merged R1 reduction leaves the two prime classes `p % 3 = 1` (H1) and
`p % 3 = 2` (H2).  This file proves a genuine *one-shift sieve* in each
branch, with an explicit prime-factor condition rather than a single
hand-picked residue class.

* In H1, the fixed shift `h = 4` works whenever `p+4` has a prime factor
  `q₀ ∈ [29, 10^12]` and has no prime factor at most `25`.  Indeed, the
  latter condition forces `minFac (p+4) > 25 = (4+1)^2`; the displayed factor
  `q₀ < p+4` forces `p+4` to be composite.  The class is non-vacuous:
  `p = 1069` has `p+4 = 29·37`.
* In H2, the fixed shift `h = 2` works whenever `p+2` has a prime factor
  `q₀ ∈ [11, 10^12]` and has no prime factor at most `9`.  Then
  `minFac (p+2) > 9 = (2+1)^2`, and `q₀ < p+2` forces compositeness.  The
  class is non-vacuous: `p = 251` has `p+2 = 11·23`.

These are unions of residue classes, not individual congruence classes.  For
example, among integers `p ≡ 1 (mod 3)`, the H1 conditions have natural
density

```
  (∏_{r ∈ {5,7,11,13,17,19,23}} (1 - 1/r)) ·
  (1 - ∏_{q prime, 29 ≤ q ≤ 10^12} (1 - 1/q)),
```

because the conditions at distinct primes are independent; the same statement
holds for H2 with `5,7` and the primes `11 ≤ q ≤ 10^12`.  In particular the
settled subsets have positive density and grow with the cutoff.  No density
assertion is used by the Lean proof; it is recorded here to make the size of
the settled region explicit.

The residual hypotheses below exclude exactly these two sieve classes.  They
are strictly weaker than R1's H1/H2, while the remaining pointwise
rough-short-window core is untouched.  No analytic estimate is assumed.
-/

namespace OMA.R_Erdos681_erdos_681_R2

open Filter Erdos681

def H1 : Prop := ∃ P : ℕ, ∀ p : ℕ, P < p → p.Prime → p % 3 = 1 →
  (¬ ∃ q₀ : ℕ, q₀.Prime ∧ 29 ≤ q₀ ∧ q₀ ≤ 1000000000000 ∧ q₀ ∣ p+4 ∧
      ∀ r, r.Prime → r ≤ 25 → ¬ r ∣ p+4) →
  ∃ h : ℕ, 2 ≤ h ∧ h % 2 = 0 ∧ (h+1)^4 < p+h ∧
    (p+h).Composite ∧ (h+1)^2 < (p+h).minFac

def H2 : Prop := ∃ P : ℕ, ∀ p : ℕ, P < p → p.Prime → p % 3 = 2 →
  (¬ ∃ q₀ : ℕ, q₀.Prime ∧ 11 ≤ q₀ ∧ q₀ ≤ 1000000000000 ∧ q₀ ∣ p+2 ∧
      ∀ r, r.Prime → r ≤ 9 → ¬ r ∣ p+2) →
  ∃ h : ℕ, 2 ≤ h ∧ h % 2 = 0 ∧ (h+1)^4 < p+h ∧
    (p+h).Composite ∧ (h+1)^2 < (p+h).minFac

lemma lpf_bridge {m k : ℕ} (h : k^2 < m.minFac) :
    ∀ p, IsLPF p m → p > k^2 := by
  intro p hp
  exact h.trans_le (Nat.minFac_le_of_dvd hp.1.two_le hp.2.1)

/-- H1 one-shift sieve: a prime factor in `[29,10^12]` together with the
absence of prime factors at most `25` makes `h = 4` a witness. -/
lemma witness_of_class_H1 {p : ℕ} (hp : p.Prime)
    (hpQ : 1000000000000 < p)
    (hc : ∃ q₀ : ℕ, q₀.Prime ∧ 29 ≤ q₀ ∧ q₀ ≤ 1000000000000 ∧ q₀ ∣ p+4 ∧
      ∀ r, r.Prime → r ≤ 25 → ¬ r ∣ p+4) :
    2 ≤ 4 ∧ 4 % 2 = 0 ∧ (4+1)^4 < p+4 ∧
      (p+4).Composite ∧ (4+1)^2 < (p+4).minFac := by
  obtain ⟨q₀, hq₀, hlo, hhi, hdvd, havoid⟩ := hc
  have hq₀lt : q₀ < p+4 := by omega
  have hnp : ¬ (p+4).Prime :=
    (Nat.not_prime_iff_exists_dvd_lt (by have := hp.two_le; omega)).2
      ⟨q₀, hdvd, hq₀.two_le, hq₀lt⟩
  have hcomp : (p+4).Composite := ⟨by have := hp.two_le; omega, hnp⟩
  have hminp : (p+4).minFac.Prime :=
    Nat.minFac_prime (by have := hp.two_le; omega)
  have hmind : (p+4).minFac ∣ p+4 := Nat.minFac_dvd _
  have hgt : 25 < (p+4).minFac := by
    by_contra hn
    have hle : (p+4).minFac ≤ 25 := by omega
    exact havoid _ hminp hle hmind
  refine ⟨by decide, by decide, ?_, hcomp, ?_⟩
  · norm_num
    omega
  · norm_num
    exact hgt

/-- H2 one-shift sieve: a prime factor in `[11,10^12]` together with the
absence of prime factors at most `9` makes `h = 2` a witness. -/
lemma witness_of_class_H2 {p : ℕ} (hp : p.Prime)
    (hpQ : 1000000000000 < p)
    (hc : ∃ q₀ : ℕ, q₀.Prime ∧ 11 ≤ q₀ ∧ q₀ ≤ 1000000000000 ∧ q₀ ∣ p+2 ∧
      ∀ r, r.Prime → r ≤ 9 → ¬ r ∣ p+2) :
    2 ≤ 2 ∧ 2 % 2 = 0 ∧ (2+1)^4 < p+2 ∧
      (p+2).Composite ∧ (2+1)^2 < (p+2).minFac := by
  obtain ⟨q₀, hq₀, hlo, hhi, hdvd, havoid⟩ := hc
  have hq₀lt : q₀ < p+2 := by omega
  have hnp : ¬ (p+2).Prime :=
    (Nat.not_prime_iff_exists_dvd_lt (by have := hp.two_le; omega)).2
      ⟨q₀, hdvd, hq₀.two_le, hq₀lt⟩
  have hcomp : (p+2).Composite := ⟨by have := hp.two_le; omega, hnp⟩
  have hminp : (p+2).minFac.Prime :=
    Nat.minFac_prime (by have := hp.two_le; omega)
  have hmind : (p+2).minFac ∣ p+2 := Nat.minFac_dvd _
  have hgt : 9 < (p+2).minFac := by
    by_contra hn
    have hle : (p+2).minFac ≤ 9 := by omega
    exact havoid _ hminp hle hmind
  refine ⟨by decide, by decide, ?_, hcomp, ?_⟩
  · norm_num
    omega
  · norm_num
    exact hgt

/-- The H1 sieve class contains `1069`, with `1069+4 = 29·37`. -/
lemma h1_class_nonvacuous :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧
      ∃ q₀ : ℕ, q₀.Prime ∧ 29 ≤ q₀ ∧ q₀ ≤ 1000000000000 ∧ q₀ ∣ p+4 ∧
        ∀ r, r.Prime → r ≤ 25 → ¬ r ∣ p+4 := by
  refine ⟨1069, by norm_num, by norm_num, 29, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro r hr hr25 hdvd
  have h2 := hr.two_le
  have hcheck : ∀ s ∈ Finset.Icc 2 25, s.Prime → ¬ s ∣ 1069+4 := by decide
  exact hcheck r (Finset.mem_Icc.mpr ⟨h2, hr25⟩) hr hdvd

/-- The H2 sieve class contains `251`, with `251+2 = 11·23`. -/
lemma h2_class_nonvacuous :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧
      ∃ q₀ : ℕ, q₀.Prime ∧ 11 ≤ q₀ ∧ q₀ ≤ 1000000000000 ∧ q₀ ∣ p+2 ∧
        ∀ r, r.Prime → r ≤ 9 → ¬ r ∣ p+2 := by
  refine ⟨251, by norm_num, by norm_num, 11, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro r hr hr9 hdvd
  have h2 := hr.two_le
  have hcheck : ∀ s ∈ Finset.Icc 2 9, s.Prime → ¬ s ∣ 251+2 := by decide
  exact hcheck r (Finset.mem_Icc.mpr ⟨h2, hr9⟩) hr hdvd

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @Erdos681.erdos_681 := by
  rintro ⟨P,hP⟩ ⟨Q,hQ⟩
  apply eventually_atTop.2
  refine ⟨max (max P Q) 1000000000000, fun n hn => ?_⟩
  by_cases hp : (n+1).Prime
  · have hP' : P < n+1 := by omega
    have hQ' : Q < n+1 := by omega
    have hpQ : 1000000000000 < n+1 := by omega
    have h3 : (n+1)%3 ≠ 0 := by
      intro hz
      have hd : 3 ∣ n+1 := Nat.dvd_of_mod_eq_zero hz
      rcases hp.eq_one_or_self_of_dvd 3 hd with hh|hh <;> omega
    have hc : (n+1)%3 = 1 ∨ (n+1)%3 = 2 := by omega
    have hw : ∃ h : ℕ, 2 ≤ h ∧ h % 2 = 0 ∧ (h+1)^4 < (n+1)+h ∧
        ((n+1)+h).Composite ∧ (h+1)^2 < ((n+1)+h).minFac := by
      rcases hc with hc1|hc2
      · by_cases hcl : ∃ q₀ : ℕ, q₀.Prime ∧ 29 ≤ q₀ ∧
            q₀ ≤ 1000000000000 ∧ q₀ ∣ (n+1)+4 ∧
            ∀ r, r.Prime → r ≤ 25 → ¬ r ∣ (n+1)+4
        · exact ⟨4, witness_of_class_H1 hp hpQ hcl⟩
        · exact hP (n+1) hP' hp hc1 hcl
      · by_cases hcl : ∃ q₀ : ℕ, q₀.Prime ∧ 11 ≤ q₀ ∧
            q₀ ≤ 1000000000000 ∧ q₀ ∣ (n+1)+2 ∧
            ∀ r, r.Prime → r ≤ 9 → ¬ r ∣ (n+1)+2
        · exact ⟨2, witness_of_class_H2 hp hpQ hcl⟩
        · exact hQ (n+1) hQ' hp hc2 hcl
    obtain ⟨h,hh,_,_,hc',hm⟩ := hw
    refine ⟨h+1, by omega, ?_, ?_⟩
    · simpa only [Nat.add_assoc, Nat.add_comm 1 h] using hc'
    · apply lpf_bridge
      simpa only [Nat.add_assoc, Nat.add_comm 1 h] using hm
  · refine ⟨1, by decide, ⟨by omega,hp⟩, ?_⟩
    intro p hp'
    have := hp'.1.two_le
    norm_num
    omega

end OMA.R_Erdos681_erdos_681_R2
