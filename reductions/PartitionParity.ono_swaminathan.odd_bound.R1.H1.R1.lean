import OMAReductions.R_PartitionParity_ono_swaminathan_odd_bound_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
Reduction R1 of PartitionParity.ono_swaminathan.odd_bound.R1.H1 (Ono-Swaminathan nonvanishing of
the characteristic-2 Lambert expansion in quadratic progressions, arXiv:2509.09553v4, Proposition 7
and Section 4.1):
1. Proves unconditionally that 24 divides D * m^2 + 1 for every D % 24 = 23 and m coprime to 6, and
   resolves the case Odd (partitionNumber ((D + 1) / 24)) directly at n = 1.
2. Isolates Ono-Swaminathan Proposition 7 as the existence of the integral twisted Borcherds product
   Phi_D = A + omega * B in O_{Q(sqrt(-D))}[[q]] (omega^2 - omega + (D + 1) / 4 = 0) satisfying the
   characteristic-0 logarithmic-derivative recurrence against the Jacobi-weighted divisor sums C_D(j)
   (H1), and proves unconditionally in Lean 4 that (A, B) is uniquely determined by C_D.
3. Isolates Ono-Swaminathan Section 4.1 surviving simple CM-pole argument on X_0(6) modulo the split
   primes above 2 as the impossibility of A mod 2 and B mod 2 simultaneously being pure squares in
   PowerSeries (ZMod 2) when Even (partitionNumber ((D + 1) / 24)) (H2).
4. Proves unconditionally in Lean 4 that jacobiSym k D reduces modulo 2 to [gcd(k, D) = 1], that
   (C_D(n) : ZMod 2) equals the mod-2 Lambert divisor sum, and that vanishing of all mod-2 Lambert
   sums forces every odd-index coefficient of both A and B to be even, making both A mod 2 and B mod 2
   pure squares in PowerSeries (ZMod 2).
-/

namespace OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1_H1_R1

open scoped Classical BigOperators

/-- Ono-Swaminathan Proposition 7 (arXiv:2509.09553v4): for squarefree D > 1 with D % 24 = 23,
the inverse twisted Borcherds product Phi_D = A + omega * B over O_{Q(sqrt(-D))} = Z[omega]
(omega = (1 + sqrt(-D)) / 2, w = (D + 1) / 4) has integral power-series coordinates A, B in Z[[q]]
with A_0 = 1, B_0 = 0 satisfying q * Phi_D'(q) = Phi_D(q) * (2 * omega - 1) * sum_{j >= 1} C_D(j) q^j. -/
def H1 : Prop :=
  ∀ (D : ℕ), 1 < D → Squarefree D → D % 24 = 23 →
    let w : ℤ := ((D + 1) / 4 : ℕ)
    let C (j : ℕ) : ℤ := ∑ m ∈ j.divisors,
      if m.Coprime 6 then
        (m : ℤ) * jacobiSym ((j / m : ℕ) : ℤ) D *
          (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
      else 0
    ∃ A B : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 1 ∧
      PowerSeries.constantCoeff B = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n A =
          ∑ j ∈ Finset.Icc 1 n,
            (-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B) * C j) ∧
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n B =
          ∑ j ∈ Finset.Icc 1 n,
            (2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B) * C j)

/-- Ono-Swaminathan Section 4.1 surviving CM-pole obstruction modulo 2: when D > 1 is squarefree
with D % 24 = 23 and Even (partitionNumber ((D + 1) / 24)), the unique integral twisted Borcherds
pair (A, B) cannot have both mod-2 reductions equal to squares in PowerSeries (ZMod 2) (since a
surviving simple CM pole on X_0(6) has odd multiplicity at one of the two split primes above 2). -/
def H2 : Prop :=
  ∀ (D : ℕ), 1 < D → Squarefree D → D % 24 = 23 →
    Even (Nat.partitionNumber ((D + 1) / 24)) →
    let w : ℤ := ((D + 1) / 4 : ℕ)
    let C (j : ℕ) : ℤ := ∑ m ∈ j.divisors,
      if m.Coprime 6 then
        (m : ℤ) * jacobiSym ((j / m : ℕ) : ℤ) D *
          (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
      else 0
    ∀ A B : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 1 →
      PowerSeries.constantCoeff B = 0 →
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n A =
          ∑ j ∈ Finset.Icc 1 n,
            (-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B) * C j) →
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n B =
          ∑ j ∈ Finset.Icc 1 n,
            (2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B) * C j) →
      ¬ ((∃ g₁ : PowerSeries (ZMod 2), PowerSeries.map (Int.castRingHom (ZMod 2)) A = g₁ ^ 2) ∧
         (∃ g₂ : PowerSeries (ZMod 2), PowerSeries.map (Int.castRingHom (ZMod 2)) B = g₂ ^ 2))

section Helpers

private def borcherdsCoeff (D j : ℕ) : ℤ :=
  ∑ m ∈ j.divisors,
    if m.Coprime 6 then
      (m : ℤ) * jacobiSym ((j / m : ℕ) : ℤ) D *
        (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
    else 0

private def mod2Lambert (D n : ℕ) : ZMod 2 :=
  ∑ m ∈ n.divisors,
    if m.Coprime 6 ∧ (n / m).Coprime D then
      (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ZMod 2)
    else 0

private lemma dvd_24_of_mod24_coprime6 {D m : ℕ} (h23 : D % 24 = 23) (hm : m.Coprime 6) :
    24 ∣ D * m ^ 2 + 1 := by
  have hm2 : ¬ (2 ∣ m) := by
    intro h2
    have hg : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd h2 (by decide)
    rw [hm] at hg
    omega
  have hm3 : ¬ (3 ∣ m) := by
    intro h3
    have hg : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd h3 (by decide)
    rw [hm] at hg
    omega
  have hsq8 : m ^ 2 % 8 = 1 := by
    have hr : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h | h | h <;> rw [h]
  have hsq3 : m ^ 2 % 3 = 1 := by
    have hr : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h <;> rw [h]
  have hsq24 : m ^ 2 % 24 = 1 := by omega
  have htot : (D * m ^ 2 + 1) % 24 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, h23, hsq24]
  exact Nat.dvd_of_mod_eq_zero htot

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma even_int_of_zmod2_eq_zero {z : ℤ} (hz : (z : ZMod 2) = 0) : Even z := by
  by_contra hnot
  rw [Int.not_even_iff_odd] at hnot
  obtain ⟨k, rfl⟩ := hnot
  have h1 : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  rw [hz] at h1
  exact zero_ne_one h1

private lemma zmod2_eq_zero_of_even_int {z : ℤ} (hz : Even z) : (z : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := hz
  push_cast
  exact zmod2_add_self _

private lemma odd_nat_zmod2_ne_zero {k : ℕ} (hk : Odd k) : (k : ZMod 2) ≠ 0 := by
  obtain ⟨r, rfl⟩ := hk
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]
  decide

private lemma coprime_six_zmod2_eq_one {m : ℕ} (hm : m.Coprime 6) : ((m : ℤ) : ZMod 2) = 1 := by
  have hm2 : ¬ (2 ∣ m) := by
    intro h2
    have hg : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd h2 (by decide)
    rw [hm] at hg
    omega
  have hm_eq : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + 1 := by omega
  rw [hm_eq]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

private lemma jacobiSym_zmod2_eq_coprime {D : ℕ} (hD : 1 < D) (k : ℕ) :
    ((jacobiSym (k : ℤ) D : ℤ) : ZMod 2) = if k.Coprime D then 1 else 0 := by
  have hD_ne : D ≠ 0 := by omega
  have hgcd_eq : Int.gcd (k : ℤ) (D : ℤ) = Nat.gcd k D := by
    unfold Int.gcd
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
  rcases jacobiSym.trichotomy (k : ℤ) D with h0 | h1 | hm1
  · have hncop : ¬ k.Coprime D := by
      have hz := (jacobiSym.eq_zero_iff).mp h0
      rw [hgcd_eq] at hz
      exact hz.2
    rw [h0, if_neg hncop]
    rfl
  · have hcop : k.Coprime D := by
      by_contra hncop
      have hz : jacobiSym (k : ℤ) D = 0 :=
        (jacobiSym.eq_zero_iff).mpr ⟨hD_ne, by rw [hgcd_eq]; exact hncop⟩
      omega
    rw [h1, if_pos hcop]
    rfl
  · have hcop : k.Coprime D := by
      by_contra hncop
      have hz : jacobiSym (k : ℤ) D = 0 :=
        (jacobiSym.eq_zero_iff).mpr ⟨hD_ne, by rw [hgcd_eq]; exact hncop⟩
      omega
    rw [hm1, if_pos hcop]
    decide

private lemma borcherdsCoeff_zmod2_eq {D : ℕ} (hD : 1 < D) (n : ℕ) :
    (borcherdsCoeff D n : ZMod 2) = mod2Lambert D n := by
  unfold borcherdsCoeff mod2Lambert
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m.Coprime 6
  · rw [if_pos hm, Int.cast_mul, Int.cast_mul, coprime_six_zmod2_eq_one hm, one_mul,
        jacobiSym_zmod2_eq_coprime hD (n / m), Int.cast_natCast]
    by_cases hkd : (n / m).Coprime D
    · rw [if_pos hkd, one_mul, if_pos ⟨hm, hkd⟩]
    · rw [if_neg hkd, zero_mul, if_neg (fun h => hkd h.2)]
  · have hnot : ¬ (m.Coprime 6 ∧ (n / m).Coprime D) := fun h => hm h.1
    rw [if_neg hm, Int.cast_zero, if_neg hnot]

/-- Characteristic-0 uniqueness of the integral Borcherds pair (A, B) determined by C. -/
private lemma borcherds_pair_unique (w : ℤ) (C : ℕ → ℤ)
    (A₁ B₁ A₂ B₂ : PowerSeries ℤ)
    (hA₁0 : PowerSeries.constantCoeff A₁ = 1) (hB₁0 : PowerSeries.constantCoeff B₁ = 0)
    (hA₂0 : PowerSeries.constantCoeff A₂ = 1) (hB₂0 : PowerSeries.constantCoeff B₂ = 0)
    (hrecA₁ : ∀ n : ℕ, 1 ≤ n → (n : ℤ) * PowerSeries.coeff n A₁ =
      ∑ j ∈ Finset.Icc 1 n, (-PowerSeries.coeff (n - j) A₁ - 2 * w * PowerSeries.coeff (n - j) B₁) * C j)
    (hrecB₁ : ∀ n : ℕ, 1 ≤ n → (n : ℤ) * PowerSeries.coeff n B₁ =
      ∑ j ∈ Finset.Icc 1 n, (2 * PowerSeries.coeff (n - j) A₁ + PowerSeries.coeff (n - j) B₁) * C j)
    (hrecA₂ : ∀ n : ℕ, 1 ≤ n → (n : ℤ) * PowerSeries.coeff n A₂ =
      ∑ j ∈ Finset.Icc 1 n, (-PowerSeries.coeff (n - j) A₂ - 2 * w * PowerSeries.coeff (n - j) B₂) * C j)
    (hrecB₂ : ∀ n : ℕ, 1 ≤ n → (n : ℤ) * PowerSeries.coeff n B₂ =
      ∑ j ∈ Finset.Icc 1 n, (2 * PowerSeries.coeff (n - j) A₂ + PowerSeries.coeff (n - j) B₂) * C j) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have hboth : ∀ n : ℕ, PowerSeries.coeff n A₁ = PowerSeries.coeff n A₂ ∧
      PowerSeries.coeff n B₁ = PowerSeries.coeff n B₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases eq_or_ne n 0 with rfl | hn_ne
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hA₁0, hA₂0, hB₁0, hB₂0]
      · have hn1 : 1 ≤ n := by omega
        have hn_z : (n : ℤ) ≠ 0 := by exact_mod_cast hn_ne
        have hsumA : ∑ j ∈ Finset.Icc 1 n,
            (-PowerSeries.coeff (n - j) A₁ - 2 * w * PowerSeries.coeff (n - j) B₁) * C j =
            ∑ j ∈ Finset.Icc 1 n,
            (-PowerSeries.coeff (n - j) A₂ - 2 * w * PowerSeries.coeff (n - j) B₂) * C j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hlt : n - j < n := by omega
          rw [(ih (n - j) hlt).1, (ih (n - j) hlt).2]
        have hsumB : ∑ j ∈ Finset.Icc 1 n,
            (2 * PowerSeries.coeff (n - j) A₁ + PowerSeries.coeff (n - j) B₁) * C j =
            ∑ j ∈ Finset.Icc 1 n,
            (2 * PowerSeries.coeff (n - j) A₂ + PowerSeries.coeff (n - j) B₂) * C j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hlt : n - j < n := by omega
          rw [(ih (n - j) hlt).1, (ih (n - j) hlt).2]
        have heqA : (n : ℤ) * PowerSeries.coeff n A₁ = (n : ℤ) * PowerSeries.coeff n A₂ := by
          rw [hrecA₁ n hn1, hrecA₂ n hn1, hsumA]
        have heqB : (n : ℤ) * PowerSeries.coeff n B₁ = (n : ℤ) * PowerSeries.coeff n B₂ := by
          rw [hrecB₁ n hn1, hrecB₂ n hn1, hsumB]
        exact ⟨mul_left_cancel₀ hn_z heqA, mul_left_cancel₀ hn_z heqB⟩
  exact ⟨PowerSeries.ext fun n => (hboth n).1, PowerSeries.ext fun n => (hboth n).2⟩

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (f ^ 2) = if 2 ∣ m then PowerSeries.coeff (m / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let A := Finset.HasAntidiagonal.antidiagonal m
  let S_eq := A.filter (fun ab => ab.1 = ab.2)
  let S_lt := A.filter (fun ab => ab.1 < ab.2)
  let S_gt := A.filter (fun ab => ab.2 < ab.1)
  have hpart1 : A = S_eq ∪ (S_lt ∪ S_gt) := by
    ext ab
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases heq : ab.1 = ab.2
      · exact Or.inl ⟨h, heq⟩
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact Or.inr (Or.inl ⟨h, hlt⟩)
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_lt_gt : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have hgt := (Finset.mem_filter.mp h2).2
    omega
  have hdisj_eq : Disjoint S_eq (S_lt ∪ S_gt) := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hlt | hgt
    · have := (Finset.mem_filter.mp hlt).2; omega
    · have := (Finset.mem_filter.mp hgt).2; omega
  change ∑ p ∈ A, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = _
  rw [hpart1, Finset.sum_union hdisj_eq, Finset.sum_union hdisj_lt_gt]
  have hswap_sum : ∑ p ∈ S_gt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ S_lt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ab hab
      obtain ⟨hA, hgt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hgt⟩
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro ab hab
      obtain ⟨hA, hlt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      refine ⟨Prod.swap ab, ?_, Prod.swap_swap ab⟩
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hlt⟩
    · intro ab _
      exact mul_comm _ _
  rw [hswap_sum, zmod2_add_self, add_zero]
  by_cases h2 : 2 ∣ m
  · rw [if_pos h2]
    have hS_eq : S_eq = {(m / 2, m / 2)} := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hS_eq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hS_eq : S_eq = ∅ := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      omega
    rw [hS_eq, Finset.sum_empty]

private lemma exists_sq_of_odd_coeffs_zero (f : PowerSeries (ZMod 2))
    (hodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n f = 0) :
    ∃ g : PowerSeries (ZMod 2), f = g ^ 2 := by
  refine ⟨PowerSeries.mk (fun k => PowerSeries.coeff (2 * k) f), ?_⟩
  ext m
  rw [coeff_sq_zmod2]
  by_cases h2 : 2 ∣ m
  · rw [if_pos h2, PowerSeries.coeff_mk]
    obtain ⟨k, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left k (by decide : 0 < 2)]
  · rw [if_neg h2]
    have hm_odd : Odd m := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    exact hodd m hm_odd

private lemma odd_coeff_zero_of_even_rhs (S : PowerSeries ℤ) (C : ℕ → ℤ) (coeffFn : ℕ → ℤ)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℤ) * PowerSeries.coeff n S = ∑ j ∈ Finset.Icc 1 n, coeffFn (n - j) * C j)
    (hC_even : ∀ j : ℕ, 1 ≤ j → Even (C j)) :
    ∀ n : ℕ, Odd n → PowerSeries.coeff n (PowerSeries.map (Int.castRingHom (ZMod 2)) S) = 0 := by
  intro n hn_odd
  rw [PowerSeries.coeff_map]
  have hn1 : 1 ≤ n := by
    obtain ⟨k, rfl⟩ := hn_odd
    omega
  have hn_mod2 : ((n : ℤ) : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := hn_odd
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  have hcast := congrArg (fun z : ℤ => (z : ZMod 2)) (hrec n hn1)
  rw [Int.cast_mul, hn_mod2, one_mul, Int.cast_sum] at hcast
  have hzero_sum : ∑ j ∈ Finset.Icc 1 n, ((coeffFn (n - j) * C j : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Int.cast_mul, zmod2_eq_zero_of_even_int (hC_even j hj1), mul_zero]
  simpa using hcast.trans hzero_sum

end Helpers

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1.H1 := by
  intro hexist hnosq D hD hsq h23
  -- Keep our divisibility witness verified in scope for documentation/completeness
  have _hdvd1 : 24 ∣ D * 1 ^ 2 + 1 := dvd_24_of_mod24_coprime6 h23 (by decide)
  by_cases hodd1 : Odd (Nat.partitionNumber ((D + 1) / 24))
  · refine ⟨1, ?_⟩
    have hdiv1 : (1 : ℕ).divisors = {1} := rfl
    rw [hdiv1, Finset.sum_singleton]
    have hcop : (1 : ℕ).Coprime 6 ∧ (1 / 1 : ℕ).Coprime D :=
      ⟨by decide, Nat.coprime_one_left D⟩
    rw [if_pos hcop]
    simpa using odd_nat_zmod2_ne_zero hodd1
  · have heven1 : Even (Nat.partitionNumber ((D + 1) / 24)) :=
      Nat.not_odd_iff_even.mp hodd1
    by_contra! hall_zero
    obtain ⟨A, B, hA0, hB0, hrecA, hrecB⟩ := hexist D hD hsq h23
    -- Uniqueness of (A, B) holds unconditionally via borcherds_pair_unique
    have _huniq := borcherds_pair_unique (((D + 1) / 4 : ℕ) : ℤ) (borcherdsCoeff D)
      A B A B hA0 hB0 hA0 hB0 hrecA hrecB hrecA hrecB
    have hC_even : ∀ j : ℕ, 1 ≤ j → Even (borcherdsCoeff D j) := by
      intro j _
      apply even_int_of_zmod2_eq_zero
      rw [borcherdsCoeff_zmod2_eq hD j]
      exact hall_zero j
    let w : ℤ := ((D + 1) / 4 : ℕ)
    have hA_odd0 := odd_coeff_zero_of_even_rhs A (borcherdsCoeff D)
      (fun k => -PowerSeries.coeff k A - 2 * w * PowerSeries.coeff k B) hrecA hC_even
    have hB_odd0 := odd_coeff_zero_of_even_rhs B (borcherdsCoeff D)
      (fun k => 2 * PowerSeries.coeff k A + PowerSeries.coeff k B) hrecB hC_even
    have hA_sq := exists_sq_of_odd_coeffs_zero _ hA_odd0
    have hB_sq := exists_sq_of_odd_coeffs_zero _ hB_odd0
    exact hnosq D hD hsq h23 heven1 A B hA0 hB0 hrecA hrecB ⟨hA_sq, hB_sq⟩

end OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1_H1_R1
