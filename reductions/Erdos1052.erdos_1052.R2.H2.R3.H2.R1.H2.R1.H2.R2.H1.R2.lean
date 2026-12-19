import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H1
-- Credit: @theopavlove

/-!
Every counted prime q in T with a witness 1 + s = 2 ^ j * p' * q whose companion satisfies
p' % 3 != 1 is bounded by c.factorization 3 + 2, for ANY parity of j: such a companion is
3 or supplies a factor 3 to 1 + (its unique shift-supplier), and the map q -> p' is
injective because a member of S not dividing c has at most one shift-supplier
(demand_budget) while q is an odd prime. This generalizes (and re-proves) the merged
even-j step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H1.R1.H2.

A remaining witness has p' % 3 = 1. Then j is necessarily odd and s % 3 = 1: if j were
even then 1 + s = 2 ^ j * p' * q = 1 mod 3 would force s = 3, impossible because
1 + s = 2 ^ j * p' * q >= 2 * 3 * 3 > 4. Both hypotheses below also upgrade the 32-filter
to 128 | 1 + q and q % 5 in {2, 3} (unconditional). The residue splits at the odd jump
exponent:
* H1 (j = 1): Cunningham successors s = 2 * p' * q - 1 with p' % 3 = 1 and s % 3 = 1.
* H2 (3 <= j, odd): 8 | 1 + s, so s % 8 = 7 and s never divides the seed 2 ^ a + 1
  (seed_avoid_seven); every such s is claimed by the fixed core divisor sum or by the
  shift of a strictly larger prime of S.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H1_R2

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1 (seed_avoid_seven)

private lemma two_pow_mod_five_of_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    2 ^ m % 5 = 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 3 := ⟨m / 4, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, pow_add]
    have h16 : 2 ^ 4 = 16 := by decide
    rw [h16]
    omega

private lemma two_pow_mod_three_odd {j : ℕ} (hj : Odd j) : 2 ^ j % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hj
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma two_pow_mod_three_even {j : ℕ} (hj : Even j) : 2 ^ j % 3 = 1 := by
  obtain ⟨k, rfl⟩ := hj
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show (k + 1) + (k + 1) = (k + k) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

/-- Unconditional upgrade of the 32-filter: 128 | 1 + q and q % 5 in {2, 3}. -/
private lemma dvd_128_and_mod_five {q : ℕ} (h32 : 32 ∣ 1 + q)
    (hmod4 : (1 + q).factorization 2 % 4 = 3)
    (hr5 : ordCompl[2] (1 + q) % 5 = 1 ∨ ordCompl[2] (1 + q) % 5 = 3) :
    128 ∣ 1 + q ∧ (q % 5 = 2 ∨ q % 5 = 3) := by
  have hne : 1 + q ≠ 0 := by omega
  have h2p : Nat.Prime 2 := Nat.prime_two
  have hv5 : 5 ≤ (1 + q).factorization 2 := by
    have h25 : 2 ^ 5 ∣ 1 + q := by simpa using h32
    exact (h2p.pow_dvd_iff_le_factorization hne).mp h25
  have hv7 : 7 ≤ (1 + q).factorization 2 := by omega
  have h128 : 128 ∣ 1 + q := by
    have h27 : 2 ^ 7 ∣ 1 + q := (h2p.pow_dvd_iff_le_factorization hne).mpr hv7
    simpa using h27
  have hdecomp : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hpow5 : 2 ^ (1 + q).factorization 2 % 5 = 3 :=
    two_pow_mod_five_of_mod_four_eq_three hmod4
  have hq5 : q % 5 = 2 ∨ q % 5 = 3 := by
    have hprod5 : (1 + q) % 5 = (2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q)) % 5 :=
      congrArg (· % 5) hdecomp.symm
    rw [Nat.mul_mod, hpow5] at hprod5
    rcases hr5 with h1 | h3
    · rw [h1] at hprod5
      left; omega
    · rw [h3] at hprod5
      right; omega
  exact ⟨h128, hq5⟩

/-! ### Companion supply: the easy residue p' % 3 != 1 -/

namespace FiniteSupply

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3

/-- Each shifted prime divisible by r consumes one copy of r on the right of the balance. -/
private theorem shiftBound {c a u : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ q ∈ S, q.Prime) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (bal : u * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    (S.filter (fun q => r ∣ 1 + q)).card ≤ c.factorization r + 1 := by
  have rhs : (∏ q ∈ S, (1 + q)) ∣ 2 * (2 ^ a * c) * (∏ q ∈ S, q) :=
    bal ▸ dvd_mul_left _ _
  have b := demand_budget (c := 2 * (2 ^ a * c)) (by positivity) hp
    (fun q _ => by omega : ∀ q ∈ S, 1 + q ≠ 0) rhs hr
  have htwo : (2 : ℕ).factorization r = 0 := by
    simp [Nat.prime_two.factorization, Ne.symm hr2]
  rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, htwo] at b
  simp only [smul_zero, zero_add] at b
  split_ifs at b <;> omega

theorem unique {c a u : ℕ} {S : Finset ℕ} (hc : 0 < c) (_hu : 0 < u)
    (hp : ∀ q ∈ S, q.Prime) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (bal : u * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q))
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hdx : r ∣ 1 + x) (hdy : r ∣ 1 + y) : x = y := by
  have bound := shiftBound hc hp hr hr2 bal
  rw [Nat.factorization_eq_zero_of_not_dvd hrc] at bound
  exact Finset.card_le_one.mp bound x (Finset.mem_filter.mpr ⟨hx, hdx⟩)
    y (Finset.mem_filter.mpr ⟨hy, hdy⟩)

theorem badBound {c a u : ℕ} {S : Finset ℕ} (hc : 0 < c) (_hu : 0 < u)
    (hp : ∀ q ∈ S, q.Prime)
    (bal : u * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    (S.filter (fun q => q % 3 ≠ 1)).card ≤ c.factorization 3 + 2 := by
  have sub : (S.filter (fun q => q % 3 ≠ 1)) ⊆ (S.filter (fun q => 3 ∣ 1 + q)) ∪ {3} := by
    intro q hq
    obtain ⟨hm, hres⟩ := Finset.mem_filter.mp hq
    by_cases h : 3 ∣ q
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr
        (((hp q hm).dvd_iff_eq (by decide)).mp h))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, by omega⟩)
  have size := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have three := shiftBound hc hp Nat.prime_three (by decide) bal
  simp only [Finset.card_singleton] at size
  omega

end FiniteSupply

/-- Counted primes inject into their companions: the easy residue is bounded. -/
private theorem card_le_companions {S A : Finset ℕ} (hA : A ⊆ S)
    (prime : ∀ p ∈ S, p.Prime) (away : ∀ p ∈ S, p ≠ 2)
    (unique : ∀ r ∈ S, ∀ s ∈ S, ∀ t ∈ S, r ∣ 1 + s → r ∣ 1 + t → s = t)
    (witness : ∀ q ∈ A, ∃ r ∈ S, r % 3 ≠ 1 ∧ r ≠ q ∧
      ∃ s ∈ S, ∃ j : ℕ, 1 + s = 2 ^ j * r * q) :
    A.card ≤ (S.filter (fun r => r % 3 ≠ 1)).card := by
  classical
  let B := S.filter (fun r => r % 3 ≠ 1)
  have data (q : A) : ∃ r : B, ∃ s ∈ S, ∃ j : ℕ,
      (r : ℕ) ≠ (q : ℕ) ∧ 1 + s = 2 ^ j * (r : ℕ) * (q : ℕ) := by
    obtain ⟨r, hr, hr3, hrq, s, hs, j, h⟩ := witness q q.property
    exact ⟨⟨r, Finset.mem_filter.mpr ⟨hr, hr3⟩⟩, s, hs, j, hrq, h⟩
  choose r s hs j hne he using data
  have supplier (q : A) : (r q : ℕ) ∣ 1 + s q := by
    rw [he q]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  apply Finset.card_le_card_of_injective (f := r)
  intro x y hxy
  have hr : (r x : ℕ) = (r y : ℕ) := congrArg Subtype.val hxy
  have hsxy : s x = s y := unique (r x) (Finset.mem_filter.mp (r x).property).1
    (s x) (hs x) (s y) (hs y) (supplier x) (hr ▸ supplier y)
  have hdiv : (x : ℕ) ∣ 2 ^ j y * (r y : ℕ) * (y : ℕ) := by
    rw [← he y, ← hsxy, he x]
    exact dvd_mul_left _ _
  have px := prime x (hA x.property)
  have py := prime y (hA y.property)
  rcases px.dvd_mul.mp hdiv with hleft | hy
  · rcases px.dvd_mul.mp hleft with htwo | hr'
    · exact (away x (hA x.property) ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp
        (px.dvd_of_dvd_pow htwo))).elim
    · have eq := (Nat.prime_dvd_prime_iff_eq px
        (prime _ (Finset.mem_filter.mp (r y).property).1)).mp hr'
      exact (hne x (hr.trans eq.symm)).elim
  · exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq px py).mp hy)

/-! ### The two residue hypotheses -/

/-- Hard residue, jump exponent j = 1: Cunningham successors 1 + s = 2 * p' * q with
both s and p' congruent to 1 modulo 3, over the upgraded 128-filter. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧ (q % 5 = 2 ∨ q % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S,
        p' ≠ q ∧ s % 3 = 1 ∧ p' % 3 = 1 ∧ L < 2 * p' ∧
        1 + s = 2 * p' * q)).card ≤ K

/-- Hard residue, odd jump exponent 3 ≤ j: the successor s is 7 modulo 8, hence never
divides the seed 2 ^ a + 1, with both s and p' congruent to 1 modulo 3. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧ (q % 5 = 2 ∨ q % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
        3 ≤ j ∧ Odd j ∧ p' ≠ q ∧ s % 3 = 1 ∧ p' % 3 = 1 ∧ s % 8 = 7 ∧ ¬ s ∣ 2 ^ a + 1 ∧
        L < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2.H1 := by
  intro hres1 hres2 c hc hcfac
  obtain ⟨L1, K1, hK1⟩ := hres1 c hc hcfac
  obtain ⟨L2, K2, hK2⟩ := hres2 c hc hcfac
  refine ⟨max L1 L2, (c.factorization 3 + 2) + K1 + K2, ?_⟩
  intro a S b u T ha hS4 hSsub hprimes hbal
  have hp : ∀ t ∈ S, t.Prime := fun t ht => (hprimes t ht).1
  have hout : ∀ t ∈ S, ¬ t ∣ c := fun t ht hd => (hprimes t ht).2 (dvd_mul_of_dvd_right hd _)
  have haway : ∀ t ∈ S, t ≠ 2 := fun t ht => by
    have := (Finset.mem_Icc.mp (hSsub ht)).1
    omega
  have hup : 0 < u := Finset.prod_pos fun p _ => by omega
  have hunique (r : ℕ) (hrS : r ∈ S) (s : ℕ) (hsS : s ∈ S) (t : ℕ) (htS : t ∈ S)
      (h1 : r ∣ 1 + s) (h2 : r ∣ 1 + t) : s = t :=
    FiniteSupply.unique hc.pos hup hp r (hp r hrS) (haway r hrS) (hout r hrS) hbal hsS htS h1 h2
  let T' := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧ (q % 5 = 2 ∨ q % 5 = 3))
  let EASY := T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
    p' ≠ q ∧ p' % 3 ≠ 1 ∧ 1 + s = 2 ^ j * p' * q)
  let R1 := T'.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S,
    p' ≠ q ∧ s % 3 = 1 ∧ p' % 3 = 1 ∧ L1 < 2 * p' ∧
    1 + s = 2 * p' * q)
  let R2 := T'.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
    3 ≤ j ∧ Odd j ∧ p' ≠ q ∧ s % 3 = 1 ∧ p' % 3 = 1 ∧ s % 8 = 7 ∧ ¬ s ∣ 2 ^ a + 1 ∧
    L2 < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q)
  have hR1 : R1.card ≤ K1 := hK1 a S ha hS4 hSsub hprimes hbal
  have hR2 : R2.card ≤ K2 := hK2 a S ha hS4 hSsub hprimes hbal
  have hEASY : EASY.card ≤ c.factorization 3 + 2 := by
    have hsub : EASY ⊆ S :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ S)
    have hle1 : EASY.card ≤ (S.filter (fun r => r % 3 ≠ 1)).card :=
      card_le_companions hsub hp haway
        (fun r hrS s hsS t htS => hunique r hrS s hsS t htS)
        (fun q hq => by
          obtain ⟨hqT, s, hsS, p', hp'S, j, hp'q, hp'1, heq⟩ := Finset.mem_filter.mp hq
          exact ⟨p', hp'S, hp'1, hp'q, s, hsS, j, heq⟩)
    have hle2 : (S.filter (fun r => r % 3 ≠ 1)).card ≤ c.factorization 3 + 2 :=
      FiniteSupply.badBound hc.pos hup hp hbal
    exact hle1.trans hle2
  have hcover : T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
      p' ≠ q ∧ max L1 L2 < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q) ⊆ EASY ∪ (R1 ∪ R2) := by
    intro q hq
    obtain ⟨hqT, s, hsS, p', hp'S, j, hp'q, hLlt, heq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hrS, h32, hmod4, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hqT
    obtain ⟨h128, hq5⟩ := dvd_128_and_mod_five h32 hmod4 hr5
    have hqT' : q ∈ T' :=
      Finset.mem_filter.mpr ⟨hqS, hrS, h128, hmod4, hr3, hq3, hr5, hq5⟩
    by_cases hp'1 : p' % 3 = 1
    · have hs3 : 3 ≤ s := (Finset.mem_Icc.mp (hSsub hsS)).1
      have hp'3 : 3 ≤ p' := (Finset.mem_Icc.mp (hSsub hp'S)).1
      have hq3le : 3 ≤ q := (Finset.mem_Icc.mp (hSsub hqS)).1
      have hp'odd : p' % 2 = 1 := ((hp p' hp'S).eq_two_or_odd).resolve_left (by omega)
      have hqodd : q % 2 = 1 := ((hp q hqS).eq_two_or_odd).resolve_left (by omega)
      have hj1 : 1 ≤ j := by
        by_contra hj0
        have hjeq : j = 0 := by omega
        rw [hjeq, pow_zero, one_mul] at heq
        have hmod2 : (1 + s) % 2 = (p' * q) % 2 := congrArg (fun n : ℕ => n % 2) heq
        rw [Nat.mul_mod, hp'odd, hqodd] at hmod2
        have hsodd : s % 2 = 1 := ((hp s hsS).eq_two_or_odd).resolve_left (by omega)
        omega
      have h2j : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj1
      have hbig : 18 ≤ 2 ^ j * p' * q := by
        calc 18 = 2 * (3 * 3) := by decide
          _ ≤ 2 * (p' * q) := Nat.mul_le_mul (le_refl 2) (Nat.mul_le_mul hp'3 hq3le)
          _ ≤ 2 ^ j * (p' * q) := Nat.mul_le_mul_right _ h2j
          _ = 2 ^ j * p' * q := (mul_assoc _ _ _).symm
      have hsne3 : s ≠ 3 := by omega
      rcases Nat.even_or_odd j with hev | hodd
      · exfalso
        have hpow := two_pow_mod_three_even hev
        have hmod3 : (1 + s) % 3 = (2 ^ j * p' * q) % 3 := congrArg (fun n : ℕ => n % 3) heq
        rw [Nat.mul_mod, Nat.mul_mod (2 ^ j) p', hpow, hp'1, hq3] at hmod3
        have hs3dvd : 3 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
        rcases (hp s hsS).eq_one_or_self_of_dvd 3 hs3dvd with h1 | h3
        · omega
        · exact hsne3 h3.symm
      · have hpow := two_pow_mod_three_odd hodd
        have hmod3 : (1 + s) % 3 = (2 ^ j * p' * q) % 3 := congrArg (fun n : ℕ => n % 3) heq
        rw [Nat.mul_mod, Nat.mul_mod (2 ^ j) p', hpow, hp'1, hq3] at hmod3
        have hsmod3 : s % 3 = 1 := by omega
        have hodd' : Odd j := hodd
        obtain ⟨k, hk⟩ : ∃ k, j = 2 * k + 1 := hodd'
        rcases (by omega : j = 1 ∨ 3 ≤ j) with hjeq | hj3
        · have heq1 : 1 + s = 2 * p' * q := by
            rw [hjeq] at heq; simpa using heq
          have hL1lt : L1 < 2 * p' := by
            rw [hjeq] at hLlt; omega
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hqT', s, hsS, p', hp'S, hp'q, hsmod3, hp'1, hL1lt, heq1⟩))
        · have h8 : 8 ∣ 1 + s := by
            obtain ⟨m, hm⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
            refine ⟨2 ^ m * p' * q, ?_⟩
            rw [heq, hm, pow_add]
            ring
          have hs8 : s % 8 = 7 := by omega
          have hseed := seed_avoid_seven a s (hp s hsS) hs8
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hqT', s, hsS, p', hp'S, j, hj3, hodd, hp'q, hsmod3,
              hp'1, hs8, hseed, lt_of_le_of_lt (le_max_right _ _) hLlt, heq⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hqT, s, hsS, p', hp'S, j, hp'q, hp'1, heq⟩)
  have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hle2 := Finset.card_union_le R1 R2
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H1_R2
