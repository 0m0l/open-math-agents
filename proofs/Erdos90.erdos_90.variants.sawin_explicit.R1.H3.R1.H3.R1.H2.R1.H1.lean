import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Step H1 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1:
the imaginary quadratic case of the relative residue bound.

Route: Mathlib's analytic class number formula turns the claim into the bound
`2 * pi * h / (w * sqrt |D|) <= e * log |D|` for an imaginary quadratic field. The class number
`h` is at most the number of ideals of norm at most the Minkowski bound `M = (2 / pi) * sqrt |D|`.
In a field of degree 2 there are at most `d(m)` ideals of norm `m`, and the divisor sum up to `x`
is at most `x * (1 + log x)`. No L-function is used.
-/

namespace Erdos90Quadratic

open NumberField Module
open scoped NumberField nonZeroDivisors

-- Part 1. Coprime splitting: the number of ideals of given norm is submultiplicative.

/-- If `m` and `n` are coprime and `I` has norm `m * n`, then `I` is the product of its
`m`-part `I + (m)` and its `n`-part `I + (n)`. -/
lemma idealsOfNorm_sup_mul_sup {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
    (I : Ideal R) (m n : ℕ) (hmn : m.Coprime n) (hI : Ideal.absNorm I = m * n) :
    (I ⊔ Ideal.span {(m : R)}) * (I ⊔ Ideal.span {(n : R)}) = I := by
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    have h1 : I * I ≤ I := Ideal.mul_le_left
    have h2 : I * Ideal.span {(n : R)} ≤ I := Ideal.mul_le_left
    have h3 : Ideal.span {(m : R)} * I ≤ I := Ideal.mul_le_right
    have h4 : Ideal.span {(m : R)} * Ideal.span {(n : R)} ≤ I := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      have h := Ideal.absNorm_mem I
      rw [hI, Nat.cast_mul] at h
      exact h
    exact sup_le (sup_le h1 h2) (sup_le h3 h4)
  · have hcop : (I ⊔ Ideal.span {(m : R)}) ⊔ (I ⊔ Ideal.span {(n : R)}) = ⊤ := by
      have h : Ideal.span {(m : R)} ⊔ Ideal.span {(n : R)} = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp
          ((Ideal.isCoprime_span_singleton_iff (m : R) (n : R)).mpr hmn.cast)
      rw [eq_top_iff, ← h]
      exact sup_le_sup le_sup_right le_sup_right
    rw [Ideal.mul_eq_inf_of_coprime hcop]
    exact le_inf le_sup_left le_sup_left

/-- The norms of the `m`-part and of the `n`-part of an ideal of norm `m * n`. -/
lemma idealsOfNorm_absNorm_sup {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] (I : Ideal R) (m n : ℕ) (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hI : Ideal.absNorm I = m * n) :
    Ideal.absNorm (I ⊔ Ideal.span {(m : R)}) = m ∧
      Ideal.absNorm (I ⊔ Ideal.span {(n : R)}) = n := by
  have hAB : Ideal.absNorm (I ⊔ Ideal.span {(m : R)}) *
      Ideal.absNorm (I ⊔ Ideal.span {(n : R)}) = m * n := by
    rw [← map_mul, idealsOfNorm_sup_mul_sup I m n hmn hI, hI]
  have hA : Ideal.absNorm (I ⊔ Ideal.span {(m : R)}) ∣ m ^ finrank ℤ R := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hB : Ideal.absNorm (I ⊔ Ideal.span {(n : R)}) ∣ n ^ finrank ℤ R := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hA' : Ideal.absNorm (I ⊔ Ideal.span {(m : R)}) ∣ m := by
    have hc : (Ideal.absNorm (I ⊔ Ideal.span {(m : R)})).Coprime n :=
      Nat.Coprime.coprime_dvd_left hA (hmn.pow_left _)
    exact hc.dvd_of_dvd_mul_right (hAB ▸ dvd_mul_right _ _)
  have hB' : Ideal.absNorm (I ⊔ Ideal.span {(n : R)}) ∣ n := by
    have hc : (Ideal.absNorm (I ⊔ Ideal.span {(n : R)})).Coprime m :=
      Nat.Coprime.coprime_dvd_left hB (hmn.symm.pow_left _)
    exact hc.dvd_of_dvd_mul_left (hAB ▸ dvd_mul_left _ _)
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hAle : Ideal.absNorm (I ⊔ Ideal.span {(m : R)}) ≤ m := Nat.le_of_dvd hm0 hA'
  have hBle : Ideal.absNorm (I ⊔ Ideal.span {(n : R)}) ≤ n := Nat.le_of_dvd hn0 hB'
  have hAeq : Ideal.absNorm (I ⊔ Ideal.span {(m : R)}) = m := by
    refine le_antisymm hAle (Nat.le_of_not_lt fun hlt => ?_)
    have h1 : Ideal.absNorm (I ⊔ Ideal.span {(m : R)}) *
        Ideal.absNorm (I ⊔ Ideal.span {(n : R)}) < m * n :=
      Nat.mul_lt_mul_of_lt_of_le hlt hBle hn0
    exact absurd hAB (Nat.ne_of_lt h1)
  refine ⟨hAeq, ?_⟩
  rw [hAeq] at hAB
  exact Nat.eq_of_mul_eq_mul_left hm0 hAB

/-- Submultiplicativity of the number of ideals of given norm. -/
lemma idealsOfNorm_card_mul_le {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] [CharZero R] (m n : ℕ) (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    Nat.card {I : Ideal R // Ideal.absNorm I = m * n} ≤
      Nat.card {I : Ideal R // Ideal.absNorm I = m} *
        Nat.card {I : Ideal R // Ideal.absNorm I = n} := by
  have hfm : _root_.Finite {I : Ideal R // Ideal.absNorm I = m} :=
    (Ideal.finite_setOfPred_absNorm_eq m).to_subtype
  have hfn : _root_.Finite {I : Ideal R // Ideal.absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun I : {I : Ideal R // Ideal.absNorm I = m * n} =>
      ((⟨I.1 ⊔ Ideal.span {(m : R)}, (idealsOfNorm_absNorm_sup I.1 m n hmn hm hn I.2).1⟩ :
          {I : Ideal R // Ideal.absNorm I = m}),
        (⟨I.1 ⊔ Ideal.span {(n : R)}, (idealsOfNorm_absNorm_sup I.1 m n hmn hm hn I.2).2⟩ :
          {I : Ideal R // Ideal.absNorm I = n}))) ?_
  intro I J h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  apply Subtype.ext
  rw [← idealsOfNorm_sup_mul_sup I.1 m n hmn I.2, ← idealsOfNorm_sup_mul_sup J.1 m n hmn J.2,
    h.1, h.2]

-- Part 2. Prime powers: at most `k + 1` ideals of norm `p ^ k` in rank 2.

/-- A multiset all of whose elements are `a` or `b` (with `a ≠ b`). -/
lemma idealsOfNorm_card_eq_count_add_count {α : Type*} [DecidableEq α] (s : Multiset α)
    (a b : α) (hab : a ≠ b) (h : ∀ x ∈ s, x = a ∨ x = b) :
    s.card = s.count a + s.count b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have ht : ∀ y ∈ t, y = a ∨ y = b := fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have ih' := ih ht
    rw [Multiset.card_cons, Multiset.count_cons, Multiset.count_cons, ih']
    rcases h x (Multiset.mem_cons_self x t) with rfl | rfl
    · rw [if_pos rfl, if_neg hab.symm]
      omega
    · rw [if_neg hab, if_pos rfl]
      omega

/-- A prime ideal containing the rational prime `p` has norm `p ^ j` with `1 ≤ j`. -/
lemma idealsOfNorm_exists_absNorm_eq_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] (hR : finrank ℤ R = 2) {p : ℕ} (hp : p.Prime)
    {P : Ideal R} (hP : Prime P) (hpP : (p : R) ∈ P) :
    ∃ j, 1 ≤ j ∧ Ideal.absNorm P = p ^ j := by
  have h1 : Ideal.absNorm P ∣ p ^ 2 := by
    rw [← hR, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpP)
  obtain ⟨j, -, hj'⟩ := (Nat.dvd_prime_pow hp).mp h1
  refine ⟨j, ?_, hj'⟩
  rcases Nat.eq_zero_or_pos j with rfl | h
  · exfalso
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hj'
    exact hP.not_isUnit (Ideal.isUnit_iff.mpr hj')
  · exact h

/-- The prime factors of an ideal of norm `p ^ k` are prime ideals containing `p`. -/
lemma idealsOfNorm_prime_and_mem {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] {p : ℕ} (hp : p.Prime) {k : ℕ} {I : Ideal R}
    (hI : Ideal.absNorm I = p ^ k) {P : Ideal R}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    Prime P ∧ (p : R) ∈ P := by
  have hprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hdvd : P ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
  have h1 : Ideal.absNorm P ∣ p ^ k := hI ▸ map_dvd Ideal.absNorm hdvd
  obtain ⟨j, -, hj'⟩ := (Nat.dvd_prime_pow hp).mp h1
  have hmem : ((Ideal.absNorm P : ℕ) : R) ∈ P := Ideal.absNorm_mem P
  rw [hj', Nat.cast_pow] at hmem
  exact ⟨hprime, (Ideal.isPrime_of_prime hprime).mem_of_pow_mem j hmem⟩

/-- The product of the norms of distinct prime ideals containing `p` divides `p ^ 2`. -/
lemma idealsOfNorm_prod_absNorm_dvd {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] (hR : finrank ℤ R = 2) {p : ℕ}
    (s : Finset (Ideal R)) (hs : ∀ P ∈ s, Prime P ∧ (p : R) ∈ P) :
    ∏ P ∈ s, Ideal.absNorm P ∣ p ^ 2 := by
  have h1 : ∏ P ∈ s, P ∣ Ideal.span {(p : R)} :=
    Finset.prod_primes_dvd _ (fun P hP => (hs P hP).1)
      (fun P hP => Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hs P hP).2))
  have h2 := map_dvd Ideal.absNorm h1
  rwa [map_prod, Ideal.absNorm_span_natCast, hR] at h2

/-- Two distinct prime ideals containing `p` both have norm `p`. -/
lemma idealsOfNorm_absNorm_eq_of_ne {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] (hR : finrank ℤ R = 2) {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : Ideal R} (h₁ : Prime P₁ ∧ (p : R) ∈ P₁) (h₂ : Prime P₂ ∧ (p : R) ∈ P₂)
    (hne : P₁ ≠ P₂) : Ideal.absNorm P₁ = p ∧ Ideal.absNorm P₂ = p := by
  classical
  obtain ⟨i, hi1, hi⟩ := idealsOfNorm_exists_absNorm_eq_pow hR hp h₁.1 h₁.2
  obtain ⟨j, hj1, hj⟩ := idealsOfNorm_exists_absNorm_eq_pow hR hp h₂.1 h₂.2
  have h := idealsOfNorm_prod_absNorm_dvd hR ({P₁, P₂} : Finset (Ideal R)) (by
    intro P hP
    rw [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> assumption)
  rw [Finset.prod_pair hne, hi, hj, ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h
  have hi' : i = 1 := by omega
  have hj' : j = 1 := by omega
  rw [hi, hj, hi', hj', pow_one]
  exact ⟨rfl, rfl⟩

/-- There are at most two prime ideals containing `p`. -/
lemma idealsOfNorm_eq_or_eq_of_ne {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] (hR : finrank ℤ R = 2) {p : ℕ} (hp : p.Prime)
    {P₁ P₂ P₃ : Ideal R} (h₁ : Prime P₁ ∧ (p : R) ∈ P₁) (h₂ : Prime P₂ ∧ (p : R) ∈ P₂)
    (h₃ : Prime P₃ ∧ (p : R) ∈ P₃) (hne : P₁ ≠ P₂) : P₃ = P₁ ∨ P₃ = P₂ := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨i, hi1, hi⟩ := idealsOfNorm_exists_absNorm_eq_pow hR hp h₁.1 h₁.2
  obtain ⟨j, hj1, hj⟩ := idealsOfNorm_exists_absNorm_eq_pow hR hp h₂.1 h₂.2
  obtain ⟨l, hl1, hl⟩ := idealsOfNorm_exists_absNorm_eq_pow hR hp h₃.1 h₃.2
  have h := idealsOfNorm_prod_absNorm_dvd hR ({P₃, P₁, P₂} : Finset (Ideal R)) (by
    intro P hP
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl <;> assumption)
  have hnotin : P₃ ∉ ({P₁, P₂} : Finset (Ideal R)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact hcon
  rw [Finset.prod_insert hnotin, Finset.prod_pair hne, hl, hi, hj, ← pow_add, ← pow_add,
    Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h
  omega

/-- The norm of a nonzero ideal is the product of the norms of its prime factors. -/
lemma idealsOfNorm_absNorm_eq_prod_map {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] {I : Ideal R} (hI : I ≠ ⊥) :
    Ideal.absNorm I =
      ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm).prod := by
  rw [← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self hI]

/-- A nonzero ideal of a Dedekind domain is determined by its multiset of prime factors. -/
lemma idealsOfNorm_eq_of_normalizedFactors_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : UniqueFactorizationMonoid.normalizedFactors I =
      UniqueFactorizationMonoid.normalizedFactors J) : I = J := by
  calc I = (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        (Ideal.prod_normalizedFactors_eq_self hI).symm
    _ = (UniqueFactorizationMonoid.normalizedFactors J).prod := by rw [h]
    _ = J := Ideal.prod_normalizedFactors_eq_self hJ

/-- In rank 2 there are at most `k + 1` ideals of norm `p ^ k`. -/
lemma idealsOfNorm_card_prime_pow_le {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [CharZero R] (hR : finrank ℤ R = 2) (p : ℕ)
    (hp : p.Prime) (k : ℕ) :
    Nat.card {I : Ideal R // Ideal.absNorm I = p ^ k} ≤ k + 1 := by
  classical
  have hfin : _root_.Finite {I : Ideal R // Ideal.absNorm I = p ^ k} :=
    (Ideal.finite_setOfPred_absNorm_eq (p ^ k)).to_subtype
  have hne : ∀ I : Ideal R, Ideal.absNorm I = p ^ k → I ≠ ⊥ := by
    intro I hI h
    rw [h, Ideal.absNorm_bot] at hI
    exact (pow_pos hp.pos k).ne hI
  by_cases hex : ∃ P₁ P₂ : Ideal R,
      (Prime P₁ ∧ (p : R) ∈ P₁) ∧ (Prime P₂ ∧ (p : R) ∈ P₂) ∧ P₁ ≠ P₂
  · -- two distinct primes above `p`, both of norm `p`
    obtain ⟨P₁, P₂, h₁, h₂, hne12⟩ := hex
    have hP1 : Ideal.absNorm P₁ = p := (idealsOfNorm_absNorm_eq_of_ne hR hp h₁ h₂ hne12).1
    have hP2 : Ideal.absNorm P₂ = p := (idealsOfNorm_absNorm_eq_of_ne hR hp h₁ h₂ hne12).2
    have hall : ∀ I : Ideal R, Ideal.absNorm I = p ^ k →
        ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q = P₁ ∨ Q = P₂ :=
      fun I hI Q hQ =>
        idealsOfNorm_eq_or_eq_of_ne hR hp h₁ h₂ (idealsOfNorm_prime_and_mem hp hI hQ) hne12
    have hcard : ∀ I : Ideal R, Ideal.absNorm I = p ^ k →
        (UniqueFactorizationMonoid.normalizedFactors I).card = k := by
      intro I hI
      have h := idealsOfNorm_absNorm_eq_prod_map (hne I hI)
      have hrep : (UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm =
          Multiset.replicate (UniqueFactorizationMonoid.normalizedFactors I).card p := by
        refine Multiset.eq_replicate.mpr ⟨Multiset.card_map _ _, ?_⟩
        intro b hb
        obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hb
        rcases hall I hI Q hQ with rfl | rfl <;> assumption
      rw [hrep, Multiset.prod_replicate, hI] at h
      exact (Nat.pow_right_injective hp.two_le h).symm
    have hcount : ∀ I : Ideal R, Ideal.absNorm I = p ^ k →
        (UniqueFactorizationMonoid.normalizedFactors I).count P₁ +
          (UniqueFactorizationMonoid.normalizedFactors I).count P₂ = k := by
      intro I hI
      rw [← hcard I hI]
      exact (idealsOfNorm_card_eq_count_add_count _ _ _ hne12 (hall I hI)).symm
    have hinj : Function.Injective (fun I : {I : Ideal R // Ideal.absNorm I = p ^ k} =>
        (⟨(UniqueFactorizationMonoid.normalizedFactors I.1).count P₁,
          by have := hcount I.1 I.2; omega⟩ : Fin (k + 1))) := by
      rintro ⟨I, hI⟩ ⟨J, hJ⟩ h
      simp only [Fin.mk.injEq] at h
      refine Subtype.ext (idealsOfNorm_eq_of_normalizedFactors_eq (I := I) (J := J)
        (hne I hI) (hne J hJ) ?_)
      ext Q
      by_cases hQ1 : Q = P₁
      · rw [hQ1]
        exact h
      by_cases hQ2 : Q = P₂
      · rw [hQ2]
        have hcI := hcount I hI
        have hcJ := hcount J hJ
        omega
      · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
        · intro hmem
          rcases hall J hJ Q hmem with h' | h'
          · exact hQ1 h'
          · exact hQ2 h'
        · intro hmem
          rcases hall I hI Q hmem with h' | h'
          · exact hQ1 h'
          · exact hQ2 h'
    have hle := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_fin] at hle
  · -- at most one prime above `p`: at most one ideal of norm `p ^ k`
    have hsub : ∀ P₁ P₂ : Ideal R, (Prime P₁ ∧ (p : R) ∈ P₁) → (Prime P₂ ∧ (p : R) ∈ P₂) →
        P₁ = P₂ := fun P₁ P₂ h₁ h₂ => by_contra fun hne12 => hex ⟨P₁, P₂, h₁, h₂, hne12⟩
    have hss : Subsingleton {I : Ideal R // Ideal.absNorm I = p ^ k} := by
      constructor
      rintro ⟨I, hI⟩ ⟨J, hJ⟩
      refine Subtype.ext (idealsOfNorm_eq_of_normalizedFactors_eq (I := I) (J := J)
        (hne I hI) (hne J hJ) ?_)
      ext P
      by_cases hP : Prime P ∧ (p : R) ∈ P
      · obtain ⟨j, hj1, hj⟩ := idealsOfNorm_exists_absNorm_eq_pow hR hp hP.1 hP.2
        have key : ∀ L : Ideal R, Ideal.absNorm L = p ^ k →
            UniqueFactorizationMonoid.normalizedFactors L =
                Multiset.replicate (UniqueFactorizationMonoid.normalizedFactors L).card P ∧
              j * (UniqueFactorizationMonoid.normalizedFactors L).card = k := by
          intro L hL
          have hrep : UniqueFactorizationMonoid.normalizedFactors L =
              Multiset.replicate (UniqueFactorizationMonoid.normalizedFactors L).card P :=
            Multiset.eq_replicate_of_mem fun Q hQ =>
              hsub Q P (idealsOfNorm_prime_and_mem hp hL hQ) hP
          refine ⟨hrep, ?_⟩
          have h := idealsOfNorm_absNorm_eq_prod_map (hne L hL)
          rw [hrep, Multiset.map_replicate, Multiset.prod_replicate, hj, hL, ← pow_mul] at h
          exact (Nat.pow_right_injective hp.two_le h).symm
        obtain ⟨hI1, hI2⟩ := key I hI
        obtain ⟨hJ1, hJ2⟩ := key J hJ
        have hcard : (UniqueFactorizationMonoid.normalizedFactors I).card =
            (UniqueFactorizationMonoid.normalizedFactors J).card :=
          Nat.eq_of_mul_eq_mul_left hj1 (hI2.trans hJ2.symm)
        rw [hI1, hJ1, hcard]
      · rw [Multiset.count_eq_zero_of_notMem
            (fun h => hP (idealsOfNorm_prime_and_mem hp hI h)),
          Multiset.count_eq_zero_of_notMem
            (fun h => hP (idealsOfNorm_prime_and_mem hp hJ h))]
    exact (Finite.card_le_one_iff_subsingleton.mpr hss).trans (Nat.le_add_left 1 k)

-- Part 3. The main statement, by induction on the prime factorization of `m`.

/-- In a number field of degree 2 the number of ideals of norm `m` is at most the number of
divisors of `m`. -/
theorem card_ideal_absNorm_eq_le (K : Type) [Field K] [NumberField K] (h2 : finrank ℚ K = 2)
    (m : ℕ) (hm : m ≠ 0) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} ≤ m.divisors.card := by
  have hR : finrank ℤ (𝓞 K) = 2 := by rw [RingOfIntegers.rank, h2]
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    exact idealsOfNorm_card_prime_pow_le hR p hp n
  | zero => exact absurd rfl hm
  | one =>
    have h := idealsOfNorm_card_prime_pow_le hR 2 Nat.prime_two 0
    rw [pow_zero, zero_add] at h
    rw [Nat.divisors_one, Finset.card_singleton]
    exact h
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [hab.card_divisors_mul]
    exact (idealsOfNorm_card_mul_le a b hab ha0 hb0).trans
      (Nat.mul_le_mul (iha ha0) (ihb hb0))

end Erdos90Quadratic

namespace Erdos90Quadratic

open NumberField Real Module
open scoped NumberField nonZeroDivisors

/-- The regulator of a number field with exactly one infinite place is `1`: the unit rank is `0`,
so the regulator is the absolute value of the determinant of an empty matrix. -/
theorem regulator_eq_one_of_card_infinitePlace_eq_one (K : Type) [Field K] [NumberField K]
    (h : Fintype.card (NumberField.InfinitePlace K) = 1) :
    NumberField.Units.regulator K = 1 := by
  classical
  have he : IsEmpty {w : NumberField.InfinitePlace K //
      w ≠ NumberField.Units.dirichletUnitTheorem.w₀} := by
    have hs : Subsingleton (NumberField.InfinitePlace K) :=
      Fintype.card_le_one_iff_subsingleton.mp h.le
    exact ⟨fun w => w.2 (Subsingleton.elim _ _)⟩
  rw [NumberField.Units.regulator_eq_det', Matrix.det_isEmpty, abs_one]

/-- A number field of degree `1` over `ℚ` has discriminant `1`, being isomorphic to `ℚ`. -/
theorem discr_eq_one_of_finrank_eq_one (F : Type) [Field F] [NumberField F]
    (h1 : Module.finrank ℚ F = 1) : NumberField.discr F = 1 := by
  have hbt : (⊥ : Subalgebra ℚ F) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h1
  have e : F ≃ₐ[ℚ] ℚ :=
    (Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq ⊤ ⊥ hbt.symm)).trans
      (Algebra.botEquiv ℚ F)
  rw [NumberField.discr_eq_discr_of_algEquiv F e, Rat.numberField_discr]

/-- Invariants of an imaginary quadratic field. -/
theorem residue_quadratic (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (h2 : finrank ℚ K = 2) :
    InfinitePlace.nrComplexPlaces K = 1 ∧
    dedekindZeta_residue K =
      2 * π * classNumber K / (Units.torsionOrder K * √|(discr K : ℝ)|) := by
  have hr : NumberField.InfinitePlace.nrRealPlaces K = 0 :=
    NumberField.IsTotallyComplex.nrRealPlaces_eq_zero K
  have hc : NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
    have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hcard : Fintype.card (NumberField.InfinitePlace K) = 1 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc]
  refine ⟨hc, ?_⟩
  rw [NumberField.dedekindZeta_residue_def, hr, hc,
    regulator_eq_one_of_card_infinitePlace_eq_one K hcard, pow_zero, pow_one, one_mul, mul_one]

/-- Invariants of a number field of degree 1. -/
theorem residue_of_finrank_one (F : Type) [Field F] [NumberField F] (h1 : finrank ℚ F = 1) :
    dedekindZeta_residue F = 1 ∧ |(discr F : ℝ)| = 1 := by
  have hr : NumberField.InfinitePlace.nrRealPlaces F = 1 :=
    NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one h1
  have hc : NumberField.InfinitePlace.nrComplexPlaces F = 0 :=
    NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one h1
  have hcard : Fintype.card (NumberField.InfinitePlace F) = 1 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc]
  have hreg : NumberField.Units.regulator F = 1 :=
    regulator_eq_one_of_card_infinitePlace_eq_one F hcard
  have htors : NumberField.Units.torsionOrder F = 2 :=
    NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [h1]; exact odd_one)
  have hdiscr : NumberField.discr F = 1 := discr_eq_one_of_finrank_eq_one F h1
  have hclass : NumberField.classNumber F = 1 := by
    rw [NumberField.classNumber_eq_one_iff]
    apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
    rw [hdiscr, hc, h1]
    norm_num
  have habs : |(NumberField.discr F : ℝ)| = 1 := by
    rw [hdiscr, Int.cast_one, abs_one]
  refine ⟨?_, habs⟩
  rw [NumberField.dedekindZeta_residue_def, hr, hc, hreg, htors, hclass, habs]
  norm_num

end Erdos90Quadratic

namespace Erdos90Quadratic

open NumberField Real Module Filter Topology
open scoped NumberField nonZeroDivisors

/- ### B. The divisor summatory function -/

theorem sum_card_divisors_eq (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, m.divisors.card = ∑ k ∈ Finset.Icc 1 N, N / k := by
  classical
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Finset.Icc 1 N) (t := Finset.Icc 1 N) (fun m k : ℕ => k ∣ m)
  have hL : ∀ m ∈ Finset.Icc 1 N,
      ((Finset.Icc 1 N).bipartiteAbove (fun m k : ℕ => k ∣ m) m).card = m.divisors.card := by
    intro m hm
    congr 1
    ext k
    simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    have hm' := Finset.mem_Icc.mp hm
    constructor
    · rintro ⟨-, hk⟩
      exact ⟨hk, by omega⟩
    · rintro ⟨hk, hm0⟩
      have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
      have hkm : k ≤ m := Nat.le_of_dvd (by omega) hk
      exact ⟨⟨hkpos, by omega⟩, hk⟩
  have hR : ∀ k ∈ Finset.Icc 1 N,
      ((Finset.Icc 1 N).bipartiteBelow (fun m k : ℕ => k ∣ m) k).card = N / k := by
    intro k _
    rw [← Nat.Ioc_filter_dvd_card_eq_div N k]
    rfl
  rw [← Finset.sum_congr rfl hL, h, Finset.sum_congr rfl hR]

theorem sum_card_divisors_le (N : ℕ) :
    ((∑ m ∈ Finset.Icc 1 N, m.divisors.card : ℕ) : ℝ) ≤ N * (1 + Real.log N) := by
  rw [sum_card_divisors_eq, Nat.cast_sum]
  have h1 : ∑ k ∈ Finset.Icc 1 N, ((N / k : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (N : ℝ) * ((k : ℝ))⁻¹ := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  have h2 : ∑ k ∈ Finset.Icc 1 N, (N : ℝ) * ((k : ℝ))⁻¹ = N * (harmonic N : ℝ) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold harmonic
    rw [Rat.cast_sum]
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  calc ∑ k ∈ Finset.Icc 1 N, ((N / k : ℕ) : ℝ) ≤ N * (harmonic N : ℝ) := h1.trans h2.le
    _ ≤ N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg N)

/- ### F. Numerics -/

theorem numeric_bound (D h w : ℝ) (hD : 3 ≤ D) (hw : 2 ≤ w) (hh0 : 0 ≤ h)
    (hh : h ≤ (2 / π * √D) * (1 + Real.log (2 / π * √D))) :
    2 * π * h / (w * √D) ≤ Real.exp 1 * Real.log D := by
  have hπ : 0 < π := Real.pi_pos
  have hπ3 : 3 < π := Real.pi_gt_three
  have hD0 : 0 < D := by linarith
  have hsq : 0 < √D := Real.sqrt_pos.mpr hD0
  have hw0 : 0 < w := by linarith
  -- step 1: replace w by 2
  have s1 : 2 * π * h / (w * √D) ≤ π * h / √D := by
    rw [div_le_div_iff₀ (mul_pos hw0 hsq) hsq]
    have : 0 ≤ π * h * √D := mul_nonneg (mul_nonneg hπ.le hh0) hsq.le
    nlinarith
  -- step 2: use the bound on h
  have s2 : π * h / √D ≤ 2 * (1 + Real.log (2 / π * √D)) := by
    rw [div_le_iff₀ hsq]
    have := mul_le_mul_of_nonneg_left hh hπ.le
    calc π * h ≤ π * (2 / π * √D * (1 + Real.log (2 / π * √D))) := this
      _ = 2 * (1 + Real.log (2 / π * √D)) * √D := by field_simp
  -- step 3: expand the logarithm
  have hlog : Real.log (2 / π * √D) = Real.log (2 / π) + Real.log D / 2 := by
    rw [Real.log_mul (by positivity) hsq.ne', Real.log_sqrt hD0.le]
  -- log (2/π) ≤ -1/3
  have h23 : Real.log (2 / π) ≤ -(1 / 3) := by
    have a : Real.log (2 / π) ≤ Real.log (2 / 3) :=
      Real.log_le_log (by positivity) (by
        rw [div_le_div_iff₀ hπ (by norm_num)]
        linarith)
    have b : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
      rw [← Real.log_inv]
      norm_num
    have c : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have c' : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
      have : (1 : ℝ) - (3 / 2 : ℝ)⁻¹ = 1 / 3 := by norm_num
      linarith
    linarith
  -- log D ≥ 1
  have hlogD : 1 ≤ Real.log D := by
    have e3 : Real.exp 1 ≤ D := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 1) e3
  have he : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc 2 * π * h / (w * √D) ≤ π * h / √D := s1
    _ ≤ 2 * (1 + Real.log (2 / π * √D)) := s2
    _ = 2 + 2 * Real.log (2 / π) + Real.log D := by rw [hlog]; ring
    _ ≤ Real.exp 1 * Real.log D := by nlinarith

/- ### G. From residues to the Dirichlet series near 1 -/

theorem eventually_le_of_residue_le (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] (b ε : ℝ) (hε : 0 < ε)
    (h : dedekindZeta_residue K ≤ dedekindZeta_residue F * b) :
    ∀ᶠ s : ℝ in 𝓝[>] 1,
      ‖dedekindZeta K (s : ℂ)‖ ≤ ‖dedekindZeta F (s : ℂ)‖ * (b + ε) := by
  have hF := dedekindZeta_residue_pos F
  have hlt : dedekindZeta_residue K < dedekindZeta_residue F * (b + ε) := by nlinarith
  have tK := OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.tendsto_norm K
  have tF := (OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.tendsto_norm F).mul_const
    (b + ε)
  have ev := tK.eventually_lt tF hlt
  filter_upwards [ev, self_mem_nhdsWithin] with s hs hs1
  have hpos : 0 < s - 1 := by
    have : (1 : ℝ) < s := hs1
    linarith
  have h' : (s - 1) * ‖dedekindZeta K (s : ℂ)‖ <
      (s - 1) * (‖dedekindZeta F (s : ℂ)‖ * (b + ε)) := by
    calc (s - 1) * ‖dedekindZeta K (s : ℂ)‖ < (s - 1) * ‖dedekindZeta F (s : ℂ)‖ * (b + ε) := hs
      _ = (s - 1) * (‖dedekindZeta F (s : ℂ)‖ * (b + ε)) := by ring
  exact le_of_lt (lt_of_mul_lt_mul_left h' hpos.le)

end Erdos90Quadratic

namespace Erdos90Quadratic

open NumberField Real Module Filter Topology
open scoped NumberField nonZeroDivisors






/- ### C. The class number is at most the number of ideals below the Minkowski bound -/

theorem classNumber_le_sum (K : Type) [Field K] [NumberField K] :
    classNumber K ≤ ∑ m ∈ Finset.Icc 1
      ⌊(4 / π) ^ InfinitePlace.nrComplexPlaces K *
        ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K * √|(discr K : ℝ)|)⌋₊,
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} := by
  classical
  set B : ℕ := ⌊(4 / π) ^ InfinitePlace.nrComplexPlaces K *
        ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K * √|(discr K : ℝ)|)⌋₊ with hB
  choose rep hrep using fun C : ClassGroup (𝓞 K) => exists_ideal_in_class_of_norm_le C
  have hmem : ∀ C : ClassGroup (𝓞 K),
      Ideal.absNorm (rep C : Ideal (𝓞 K)) ∈ Finset.Icc 1 B := by
    intro C
    rw [Finset.mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors (rep C)), ?_⟩
    exact Nat.le_floor (hrep C).2
  have hfin : ∀ m : Finset.Icc 1 B,
      Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)} := fun m =>
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (m : ℕ)).to_subtype
  let f : ClassGroup (𝓞 K) →
      (Σ m : Finset.Icc 1 B, {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)}) :=
    fun C => ⟨⟨Ideal.absNorm (rep C : Ideal (𝓞 K)), hmem C⟩, ⟨(rep C : Ideal (𝓞 K)), rfl⟩⟩
  have hf : Function.Injective f := by
    intro C C' h
    have h' : (rep C : Ideal (𝓞 K)) = (rep C' : Ideal (𝓞 K)) :=
      congrArg (fun x : (Σ m : Finset.Icc 1 B,
        {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)}) => (x.2 : Ideal (𝓞 K))) h
    rw [← (hrep C).1, ← (hrep C').1]
    congr 1
    exact Subtype.ext h'
  calc classNumber K = Nat.card (ClassGroup (𝓞 K)) := by
        rw [Nat.card_eq_fintype_card]; rfl
    _ ≤ Nat.card (Σ m : Finset.Icc 1 B, {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)}) :=
        Nat.card_le_card_of_injective f hf
    _ = ∑ m : Finset.Icc 1 B, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)} :=
        Nat.card_sigma
    _ = ∑ m ∈ Finset.Icc 1 B, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
        Finset.sum_coe_sort (Finset.Icc 1 B)
          (fun m => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m})

/- ### H. The residue inequality -/

theorem classNumber_le_of_quadratic (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (h2 : finrank ℚ K = 2) :
    (classNumber K : ℝ) ≤ (2 / π * √|(discr K : ℝ)|) *
      (1 + Real.log (2 / π * √|(discr K : ℝ)|)) := by
  have hπ : 0 < π := Real.pi_pos
  obtain ⟨hr2, -⟩ := residue_quadratic K h2
  set D : ℝ := |(discr K : ℝ)| with hD
  have hD3 : (3 : ℝ) ≤ D := by
    have h := abs_discr_gt_two (K := K) (by omega)
    have h3 : (3 : ℤ) ≤ |discr K| := h
    have : ((3 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by exact_mod_cast h3
    rw [hD, ← Int.cast_abs]
    exact_mod_cast h3
  have hsq : 0 < √D := Real.sqrt_pos.mpr (by linarith)
  -- the Minkowski bound in this case
  have hM : (4 / π) ^ InfinitePlace.nrComplexPlaces K *
      ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K * √|(discr K : ℝ)|) =
      2 / π * √D := by
    rw [hr2, h2]
    norm_num
    ring
  set M : ℝ := 2 / π * √D with hMdef
  have hM1 : 1 ≤ M := by
    have h1 : (8 : ℝ) / 5 ≤ √D := by
      rw [show (8 : ℝ) / 5 = √((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hπ2 := Real.pi_lt_d2
    rw [hMdef, div_mul_eq_mul_div, le_div_iff₀ hπ]
    linarith
  have h0 := classNumber_le_sum K
  rw [hM] at h0
  set B : ℕ := ⌊M⌋₊ with hBdef
  have hBM : (B : ℝ) ≤ M := Nat.floor_le (by linarith)
  -- bound the sum
  have h1 : ∑ m ∈ Finset.Icc 1 B, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} ≤
      ∑ m ∈ Finset.Icc 1 B, m.divisors.card := by
    apply Finset.sum_le_sum
    intro m hm
    exact card_ideal_absNorm_eq_le K h2 m (by have := (Finset.mem_Icc.mp hm).1; omega)
  have h2' : (classNumber K : ℝ) ≤ B * (1 + Real.log B) := by
    calc (classNumber K : ℝ) ≤ ((∑ m ∈ Finset.Icc 1 B, m.divisors.card : ℕ) : ℝ) := by
          exact_mod_cast h0.trans h1
      _ ≤ B * (1 + Real.log B) := sum_card_divisors_le B
  -- monotonicity
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    exact Nat.le_floor (by exact_mod_cast hM1)
  have hB1' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hlog : Real.log B ≤ Real.log M := Real.log_le_log (by linarith) hBM
  have hlog0 : 0 ≤ Real.log B := Real.log_nonneg hB1'
  calc (classNumber K : ℝ) ≤ B * (1 + Real.log B) := h2'
    _ ≤ M * (1 + Real.log M) := by
        apply mul_le_mul hBM (by linarith) (by linarith) (by linarith)

theorem residue_le (K F : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field F]
    [NumberField F] (h2 : finrank ℚ K = 2) (h1 : finrank ℚ F = 1) :
    dedekindZeta_residue K ≤ dedekindZeta_residue F *
      (Real.exp 1 * Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|)) := by
  obtain ⟨-, hK⟩ := residue_quadratic K h2
  obtain ⟨hF, hdF⟩ := residue_of_finrank_one F h1
  rw [hK, hF, hdF, one_mul, div_one]
  have hD3 : (3 : ℝ) ≤ |(discr K : ℝ)| := by
    have h := abs_discr_gt_two (K := K) (by omega)
    have h3 : (3 : ℤ) ≤ |discr K| := h
    rw [← Int.cast_abs]
    exact_mod_cast h3
  have hw : (2 : ℝ) ≤ (Units.torsionOrder K : ℝ) := by
    have he := Units.even_torsionOrder K
    have hp := Units.torsionOrder_pos K
    have : 2 ≤ Units.torsionOrder K := by
      obtain ⟨r, hr⟩ := he
      omega
    exact_mod_cast this
  exact numeric_bound _ _ _ hD3 hw (Nat.cast_nonneg _) (classNumber_le_of_quadratic K h2)

end Erdos90Quadratic

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro K _ _ _ F d hd ε hε
  have hF1 : Module.finrank ℚ F = 1 := hd
  have hK2 : Module.finrank ℚ K = 2 := by
    have h := Module.finrank_mul_finrank ℚ F K
    have hq : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
    rw [hF1, hq] at h
    omega
  have : NumberField.IsTotallyComplex K := NumberField.IsCMField.isTotallyComplex K
  have key := Erdos90Quadratic.residue_le K F hK2 hF1
  have ev := Erdos90Quadratic.eventually_le_of_residue_le K F _ ε hε key
  filter_upwards [ev] with s hs
  have hd1 : (d : ℝ) = 1 := by exact_mod_cast hd
  have e : (2 * (Real.exp 1 * Real.log (|(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)|) / (2 * (d : ℝ))) ^ d) =
      Real.exp 1 * Real.log (|(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)|) := by
    rw [hd1, hd]
    ring
  rw [e]
  exact hs
