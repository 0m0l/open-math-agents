import OMAReductions.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1
import Mathlib

/-!
# Simple-prime forest exclusion for Erdos 1052

We prove `OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1.H1`: no unitary perfect number `n`
satisfies `¬ 3 ∣ n` and repeated-prime Euler product
`∏ q ∈ R(n), (q : ℚ) / (q - 1) ≤ 11 / 10`.

The proof builds the unique-supplier directed forest on the simple odd prime factors `S(n)`,
proves the abstract telescoping forest bound `∏_{p ∈ S} (p + 1) / p ≤ ∏_{ℓ ∈ L} (ℓ + 1) / (ℓ - 1)`
by strong induction erasing the minimum element, splits the leaves `L` into Mersenne leaves
(`≥ 7`) and `R`-smooth non-Mersenne leaves, bounds each part via Weierstrass inequalities to
force `v_2(n) ≤ 3`, and closes `v_2(n) ∈ {1, 2, 3}` directly.
-/

open Finset

namespace Erdos1052ForestExclusion

private theorem component_product_pos {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    0 < ∏ p ∈ s, p ^ n.factorization p :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _

private theorem primeFactors_component_product {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := hs (mem_insert_self p s)
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hfac : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp'
    have hs' : s ⊆ n.primeFactors := fun _ h => hs (mem_insert_of_mem h)
    rw [prod_insert hp, Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero)
      (component_product_pos hs').ne', Nat.primeFactors_pow _ hfac, hprime.primeFactors, ih hs']
    simp

private theorem component_product_mem {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  let a := ∏ p ∈ s, p ^ n.factorization p
  let b := ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p
  have hab : a * b = n := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hs).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, hab.symm⟩, hn⟩, ?_⟩
  change a.Coprime (n / a)
  rw [← hab, Nat.mul_div_cancel_left _ (component_product_pos hs)]
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqn, hqs⟩ := mem_sdiff.mp hq
  have hprime := Nat.prime_of_mem_primeFactors (hs hp)
  have hqprime := Nat.prime_of_mem_primeFactors hqn
  apply Nat.Coprime.pow _ _ (hprime.coprime_iff_not_dvd.mpr ?_)
  intro hdvd
  rcases (Nat.dvd_prime hqprime).mp hdvd with h | rfl
  · exact hprime.ne_one h
  · exact hqs hp

private theorem eq_component_product {n d : ℕ}
    (hd : d ∈ n.divisors.filter (fun e => e.Coprime (n / e))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp (mem_filter.mp hd).1
  have hcop := (mem_filter.mp hd).2
  have hdpos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
  have hqpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hdpos
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hdpos.ne']
  apply Finset.prod_congr rfl
  intro p hp
  have hnd : ¬ p ∣ n / d := by
    intro hpd
    have hgcd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd
    rw [hcop.gcd_eq_one] at hgcd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hgcd
  congr 1
  conv_rhs => rw [← hmul]
  rw [Nat.factorization_mul hdpos.ne' hqpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

private theorem perfect_component_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  let s := n.divisors.filter (fun d => d.Coprime (n / d))
  have hs : s = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [s, mem_filter, Nat.mem_divisors, mem_insert, Erdos1052.properUnitaryDivisors, mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      rcases eq_or_ne d n with rfl | hne
      · exact Or.inl rfl
      exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hn.2, (Nat.le_of_dvd hn.2 hd).lt_of_ne hne⟩, hd, hc⟩
    · rintro (rfl | ⟨_, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn.2.ne'⟩, by simp [Nat.div_self hn.2]⟩
      · exact ⟨⟨hd, hn.2.ne'⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : (∑ d ∈ s, d) = 2 * n := by
    rw [hs, sum_insert hnot, hn.1, two_mul]
  rw [Finset.prod_one_add, ← hsum]
  refine (Finset.sum_nbij' (fun d => d.primeFactors) (fun t => ∏ p ∈ t, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hn.2.ne'))
    (fun t ht => component_product_mem hn.2.ne' (Finset.mem_powerset.mp ht))
    (fun d hd => (eq_component_product hd).symm)
    (fun t ht => primeFactors_component_product (Finset.mem_powerset.mp ht))
    (fun d hd => eq_component_product hd)).symm

private theorem odd_component_contributes {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hp2, hp⟩ := mem_erase.mp hp
  have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have heven : Even (1 + p ^ n.factorization p) := Odd.add_odd odd_one hodd.pow
  have hmem : 2 ∈ (1 + p ^ n.factorization p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, by positivity⟩
  have hsupport : 2 ∈ (1 + p ^ n.factorization p).factorization.support := by
    rwa [Nat.support_factorization]
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hsupport)

private theorem two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by
  have h := congrArg (fun m : ℕ => m.factorization 2) (perfect_component_product hn)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at h
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1] at h
  by_cases hmem : 2 ∈ n.primeFactors
  · have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hpos : n.factorization 2 ≠ 0 := by
        apply Finsupp.mem_support_iff.mp
        rwa [Nat.support_factorization]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hk, pow_succ]
      omega
    have he := Finset.sum_erase_add _ (fun p => (1 + p ^ n.factorization p).factorization 2) hmem
    rw [hzero, add_zero, h] at he
    exact he
  · rwa [Finset.erase_eq_of_notMem hmem]

private theorem card_odd_le_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  calc
    (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_le_sum fun _ hp => odd_component_contributes hp
    _ = n.factorization 2 + 1 := two_adic_budget hn

/-- Subbarao-Warren Theorem 1: every unitary perfect number is even (`2 ∈ n.primeFactors`). -/
private theorem two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  by_contra hnot
  have hfac0 : n.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩))
  have hcard : n.primeFactors.card ≤ 1 := by
    have h := card_odd_le_budget hn
    rw [Finset.erase_eq_of_notMem hnot, hfac0] at h
    exact h
  have hprod := perfect_component_product hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hn1 : n = 1 := by
      have := Nat.prod_primeFactors_pow_factorization hn.2.ne'
      rw [hemp, Finset.prod_empty] at this
      exact this
    rw [hemp, Finset.prod_empty, hn1] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hself := Nat.prod_primeFactors_pow_factorization hn.2.ne'
    rw [hp, Finset.prod_singleton] at hprod hself
    have hn1 : n = 1 := by omega
    rw [hn1, Nat.primeFactors_one] at hp
    exact Finset.singleton_ne_empty p hp.symm

/-- Elementary Weierstrass product lower bound: `1 - ∑ f ≤ ∏ (1 - f)` when `0 ≤ f x ≤ 1`. -/
private theorem one_sub_sum_le_prod_one_sub {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℚ) (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0a : 0 ≤ f a := h0 a (mem_insert_self a s)
    have h1a : f a ≤ 1 := h1 a (mem_insert_self a s)
    have h0s : ∀ x ∈ s, 0 ≤ f x := fun x hx => h0 x (mem_insert_of_mem hx)
    have h1s : ∀ x ∈ s, f x ≤ 1 := fun x hx => h1 x (mem_insert_of_mem hx)
    have hsum_nonneg : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg h0s
    have hih := ih h0s h1s
    have hstep1 : 1 - (f a + ∑ x ∈ s, f x) ≤ (1 - f a) * (1 - ∑ x ∈ s, f x) := by nlinarith
    have hstep2 : (1 - f a) * (1 - ∑ x ∈ s, f x) ≤ (1 - f a) * ∏ x ∈ s, (1 - f x) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    exact hstep1.trans hstep2

/-- Elementary Bernoulli-type lower bound: `1 + ∑ f ≤ ∏ (1 + f)` when `0 ≤ f x`. -/
private theorem one_add_sum_le_prod_one_add {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℚ) (h0 : ∀ x ∈ s, 0 ≤ f x) :
    1 + ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 + f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0a : 0 ≤ f a := h0 a (mem_insert_self a s)
    have h0s : ∀ x ∈ s, 0 ≤ f x := fun x hx => h0 x (mem_insert_of_mem hx)
    have hsum_nonneg : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg h0s
    have hih := ih h0s
    have hstep1 : 1 + (f a + ∑ x ∈ s, f x) ≤ (1 + f a) * (1 + ∑ x ∈ s, f x) := by nlinarith
    have hstep2 : (1 + f a) * (1 + ∑ x ∈ s, f x) ≤ (1 + f a) * ∏ x ∈ s, (1 + f x) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    exact hstep1.trans hstep2

/-- Abstract telescoping forest inequality: for any finite set `S` of integers `≥ 2` and
parent map `π` with `π p ∈ S → 2 * p ≤ 1 + π p`, the product of `(p + 1) / p` over `S`
is bounded by the product of `(ℓ + 1) / (ℓ - 1)` over the leaves of `(S, π)`. -/
private theorem forest_telescope (π : ℕ → ℕ) :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k → (∀ p ∈ S, 2 ≤ p) →
      (∀ p ∈ S, π p ∈ S → 2 * p ≤ 1 + π p) →
      (∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ))) ≤
        ∏ ℓ ∈ S.filter (fun p => ∀ w ∈ S, π w ≠ p), (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) := by
  intro k
  induction k with
  | zero =>
    intro S hcard _ _
    have hemp : S = ∅ := Finset.card_eq_zero.mp hcard
    simp [hemp]
  | succ k ih =>
    intro S hcard hge2 hgrow
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_min : ∀ x ∈ S, m ≤ x := fun x hx => Finset.min'_le S x hx
    have hm_ge2 : 2 ≤ m := hge2 m hm_mem
    let L := S.filter (fun p => ∀ w ∈ S, π w ≠ p)
    have hm_leaf : m ∈ L := by
      refine Finset.mem_filter.mpr ⟨hm_mem, ?_⟩
      intro w hw heq
      have h2w : 2 * w ≤ 1 + m := by
        have := hgrow w hw (heq ▸ hm_mem)
        rwa [heq] at this
      have hw_ge2 : 2 ≤ w := hge2 w hw
      have hm_lew : m ≤ w := hm_min w hw
      omega
    let S' := S.erase m
    have hcard' : S'.card = k := by
      change (S.erase m).card = k
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hge2' : ∀ p ∈ S', 2 ≤ p := fun p hp => hge2 p (Finset.mem_of_mem_erase hp)
    have hgrow' : ∀ p ∈ S', π p ∈ S' → 2 * p ≤ 1 + π p :=
      fun p hp hπ => hgrow p (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase hπ)
    let L' := S'.filter (fun p => ∀ w ∈ S', π w ≠ p)
    have hih : (∏ p ∈ S', (((p : ℚ) + 1) / (p : ℚ))) ≤
        ∏ ℓ ∈ L', (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) := ih S' hcard' hge2' hgrow'
    have hS_prod : (∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ))) =
        (((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ S', (((p : ℚ) + 1) / (p : ℚ)) := by
      rw [← Finset.mul_prod_erase S _ hm_mem]
    have hL_prod : (∏ ℓ ∈ L, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) =
        (((m : ℚ) + 1) / ((m : ℚ) - 1)) * ∏ ℓ ∈ L.erase m, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) := by
      rw [← Finset.mul_prod_erase L _ hm_leaf]
    have hpos_m : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hpos_m1 : (0 : ℚ) < (m : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge2
      linarith
    have hprod_nonneg : (0 : ℚ) ≤ ∏ ℓ ∈ L.erase m, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro ℓ hℓ
      have hℓge2 : (2 : ℚ) ≤ (ℓ : ℚ) := by
        exact_mod_cast hge2 ℓ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hℓ)).1
      have hden : (0 : ℚ) < (ℓ : ℚ) - 1 := by linarith
      positivity
    have hL_erase_sub : L.erase m ⊆ L' := by
      intro x hx
      obtain ⟨hxm, hxL⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxS, hno⟩ := Finset.mem_filter.mp hxL
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxm, hxS⟩, ?_⟩
      intro w hw
      exact hno w (Finset.mem_of_mem_erase hw)
    by_cases hπL' : π m ∈ L'
    · -- Case B: π m becomes a new leaf in S', so L' = insert (π m) (L.erase m).
      have hπ_not_in : π m ∉ L.erase m := by
        intro hmem
        have hno := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).2
        exact hno m hm_mem rfl
      have hL'_eq : L' = insert (π m) (L.erase m) := by
        ext x
        simp only [Finset.mem_insert]
        constructor
        · intro hx
          by_cases hxe : x = π m
          · exact Or.inl hxe
          · refine Or.inr (Finset.mem_erase.mpr ⟨?_, ?_⟩)
            · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
            · refine Finset.mem_filter.mpr
                ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2, ?_⟩
              intro w hw
              by_cases hwm : w = m
              · rw [hwm]; exact fun h => hxe h.symm
              · exact (Finset.mem_filter.mp hx).2 w (Finset.mem_erase.mpr ⟨hwm, hw⟩)
        · rintro (rfl | hx)
          · exact hπL'
          · exact hL_erase_sub hx
      have hπS : π m ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hπL').1
      have h2m : 2 * m ≤ 1 + π m := hgrow m hm_mem hπS
      have h2m_q : (2 : ℚ) * ((m : ℚ) - 1) ≤ (π m : ℚ) - 1 := by
        have : (2 * m : ℚ) ≤ (1 + π m : ℚ) := by exact_mod_cast h2m
        linarith
      have hpos_π1 : (0 : ℚ) < (π m : ℚ) - 1 := by linarith
      have htelescope : (((m : ℚ) + 1) / (m : ℚ)) * (((π m : ℚ) + 1) / ((π m : ℚ) - 1)) ≤
          (((m : ℚ) + 1) / ((m : ℚ) - 1)) := by
        have h1 : (((π m : ℚ) + 1) / ((π m : ℚ) - 1)) ≤ (m : ℚ) / ((m : ℚ) - 1) := by
          rw [div_le_div_iff₀ hpos_π1 hpos_m1]
          nlinarith
        have h2 : (((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1)) =
            (((m : ℚ) + 1) / ((m : ℚ) - 1)) := by
          field_simp
        calc
          (((m : ℚ) + 1) / (m : ℚ)) * (((π m : ℚ) + 1) / ((π m : ℚ) - 1))
              ≤ (((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (((m : ℚ) + 1) / ((m : ℚ) - 1)) := h2
      rw [hS_prod, hL_prod]
      rw [hL'_eq, Finset.prod_insert hπ_not_in] at hih
      calc
        (((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ S', (((p : ℚ) + 1) / (p : ℚ))
            ≤ (((m : ℚ) + 1) / (m : ℚ)) *
                ((((π m : ℚ) + 1) / ((π m : ℚ) - 1)) *
                  ∏ ℓ ∈ L.erase m, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        _ = ((((m : ℚ) + 1) / (m : ℚ)) * (((π m : ℚ) + 1) / ((π m : ℚ) - 1))) *
              ∏ ℓ ∈ L.erase m, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) := by ring
        _ ≤ (((m : ℚ) + 1) / ((m : ℚ) - 1)) *
              ∏ ℓ ∈ L.erase m, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right htelescope hprod_nonneg
    · -- Case A: no new leaf appears in S', so L' = L.erase m.
      have hL'_eq : L' = L.erase m := by
        apply Finset.Subset.antisymm _ hL_erase_sub
        intro x hx
        have hxe : x ≠ π m := fun h => hπL' (h ▸ hx)
        refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1, ?_⟩
        refine Finset.mem_filter.mpr
          ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2, ?_⟩
        intro w hw
        by_cases hwm : w = m
        · rw [hwm]; exact fun h => hxe h.symm
        · exact (Finset.mem_filter.mp hx).2 w (Finset.mem_erase.mpr ⟨hwm, hw⟩)
      have hstep : (((m : ℚ) + 1) / (m : ℚ)) ≤ (((m : ℚ) + 1) / ((m : ℚ) - 1)) := by
        rw [div_le_div_iff₀ hpos_m hpos_m1]
        nlinarith
      rw [hS_prod, hL_prod]
      rw [hL'_eq] at hih
      calc
        (((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ S', (((p : ℚ) + 1) / (p : ℚ))
            ≤ (((m : ℚ) + 1) / (m : ℚ)) * ∏ ℓ ∈ L.erase m, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        _ ≤ (((m : ℚ) + 1) / ((m : ℚ) - 1)) *
              ∏ ℓ ∈ L.erase m, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right hstep hprod_nonneg

/-- Geometric sum bound for Mersenne tail: `∑_{m ∈ Ico 13 N} 2 / 2^m < 1 / 2048`. -/
private theorem sum_two_div_two_pow_ge13 (N : ℕ) :
    (∑ m ∈ Finset.Ico 13 N, (2 : ℚ) / (2 : ℚ) ^ m) < 1 / 2048 := by
  by_cases hN : N ≤ 13
  · rw [Finset.Ico_eq_empty (by omega)]
    norm_num
  · suffices hclosed : ∀ k : ℕ,
        (∑ m ∈ Finset.Ico 13 (k + 13), (2 : ℚ) / (2 : ℚ) ^ m) =
          1 / 2048 - 1 / (2 : ℚ) ^ (k + 11) by
      have hk := hclosed (N - 13)
      rw [show N - 13 + 13 = N by omega] at hk
      rw [hk]
      have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (N - 13 + 11) := by positivity
      linarith
    intro k
    induction k with
    | zero =>
      simp
      norm_num
    | succ k ihk =>
      rw [show k + 1 + 13 = (k + 13) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 13 ≤ k + 13), ihk]
      rw [show k + 1 + 11 = (k + 11) + 1 by omega, show k + 13 = (k + 11) + 2 by omega]
      ring

/-- Small exponents `m < 13` where `2^m - 1` is a prime `≥ 5`: only `m ∈ {3, 5, 7}`. -/
private theorem mersenne_small_exp {m : ℕ} (hm3 : 3 ≤ m) (hm13 : m < 13)
    (hp : Nat.Prime (2 ^ m - 1)) : m = 3 ∨ m = 5 ∨ m = 7 := by
  interval_cases m
  · exact Or.inl rfl
  · exfalso; exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 5 ≠ 1) (by simpa using hp)
  · exact Or.inr (Or.inl rfl)
  · exfalso; exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 21 ≠ 1) (by simpa using hp)
  · exact Or.inr (Or.inr rfl)
  · exfalso; exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 85 ≠ 1) (by simpa using hp)
  · exfalso; exact Nat.not_prime_mul (by decide : 7 ≠ 1) (by decide : 73 ≠ 1) (by simpa using hp)
  · exfalso; exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 341 ≠ 1) (by simpa using hp)
  · exfalso; exact Nat.not_prime_mul (by decide : 23 ≠ 1) (by decide : 89 ≠ 1) (by simpa using hp)
  · exfalso; exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 1365 ≠ 1) (by simpa using hp)

/-- Bound on the Mersenne leaf product when `3 ∉ L₁`: `∏_{ℓ ∈ L₁} (ℓ + 1) / (ℓ - 1) ≤ (4096/2835) * (2048/2047)`. -/
private theorem prod_mersenne_leaves_le {L₁ : Finset ℕ}
    (hL₁ : ∀ ℓ ∈ L₁, ℓ.Prime ∧ 5 ≤ ℓ ∧ 2 ^ (ℓ + 1).factorization 2 = ℓ + 1) :
    (∏ ℓ ∈ L₁, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) ≤ (4096 / 2835 : ℚ) * (2048 / 2047) := by
  let b : ℕ → ℕ := fun ℓ => (ℓ + 1).factorization 2
  have hinj : Set.InjOn b (L₁ : Set ℕ) := by
    intro x hx y hy heq
    have hx_eq := (hL₁ x hx).2.2
    have hy_eq := (hL₁ y hy).2.2
    change 2 ^ b x = x + 1 at hx_eq
    change 2 ^ b y = y + 1 at hy_eq
    rw [heq] at hx_eq
    omega
  let F := L₁.image b
  have hF_prop : ∀ m ∈ F, 3 ≤ m ∧ (m = 3 ∨ m = 5 ∨ m = 7 ∨ 13 ≤ m) := by
    intro m hm
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hpr, h5, heq⟩ := hL₁ ℓ hℓ
    change 2 ^ b ℓ = ℓ + 1 at heq
    have hge3 : 3 ≤ b ℓ := by
      by_contra hlt
      have hb2 : b ℓ ≤ 2 := by omega
      have h2le : 2 ^ b ℓ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hb2
      omega
    refine ⟨hge3, ?_⟩
    by_cases h13 : 13 ≤ b ℓ
    · exact Or.inr (Or.inr (Or.inr h13))
    · have hpr' : Nat.Prime (2 ^ b ℓ - 1) := by
        have : 2 ^ b ℓ - 1 = ℓ := by omega
        rwa [this]
      rcases mersenne_small_exp hge3 (by omega) hpr' with h3 | h5' | h7
      · exact Or.inl h3
      · exact Or.inr (Or.inl h5')
      · exact Or.inr (Or.inr (Or.inl h7))
  have hL₁_eq : (∏ ℓ ∈ L₁, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) =
      ∏ m ∈ F, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2)) := by
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    have heq : 2 ^ b ℓ = ℓ + 1 := (hL₁ ℓ hℓ).2.2
    have hq1 : ((2 : ℚ) ^ b ℓ) = (ℓ : ℚ) + 1 := by
      have : ((2 ^ b ℓ : ℕ) : ℚ) = ((ℓ + 1 : ℕ) : ℚ) := by exact_mod_cast heq
      push_cast at this
      exact this
    rw [hq1]
    ring
  let F_small := F.filter (fun m => m < 13)
  let F_big := F.filter (fun m => 13 ≤ m)
  have hF_split : (∏ m ∈ F, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2))) =
      (∏ m ∈ F_small, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2))) *
      (∏ m ∈ F_big, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2))) := by
    have hcompl : F \ F_small = F_big := by
      ext m
      simp only [F_small, F_big, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hmF, hnot⟩
        exact ⟨hmF, by by_contra h; exact hnot ⟨hmF, by omega⟩⟩
      · rintro ⟨hmF, h13⟩
        exact ⟨hmF, fun h => by omega⟩
    rw [← hcompl, ← Finset.prod_sdiff (Finset.filter_subset (fun m => m < 13) F), mul_comm]
  have hF_small_sub : F_small ⊆ ({3, 5, 7} : Finset ℕ) := by
    intro m hm
    obtain ⟨hmF, hlt13⟩ := Finset.mem_filter.mp hm
    rcases (hF_prop m hmF).2 with rfl | rfl | rfl | h13
    · simp
    · simp
    · simp
    · omega
  have hterm_ge1 : ∀ m : ℕ, 3 ≤ m → (1 : ℚ) ≤ (2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2) := by
    intro m hm
    have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ m := by
      have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      exact_mod_cast this
    rw [one_le_div (by linarith)]
    linarith
  have hsmall_le : (∏ m ∈ F_small, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2))) ≤ 4096 / 2835 := by
    calc
      (∏ m ∈ F_small, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2)))
          ≤ ∏ m ∈ ({3, 5, 7} : Finset ℕ), ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2)) := by
        apply Finset.prod_le_prod_of_subset_of_one_le hF_small_sub
        · intro m hm
          exact le_trans (by norm_num) (hterm_ge1 m (hF_prop m (Finset.mem_filter.mp hm).1).1)
        · intro m hm _
          have hm3 : 3 ≤ m := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            omega
          exact hterm_ge1 m hm3
      _ = 4096 / 2835 := by norm_num
  have hbig_le : (∏ m ∈ F_big, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2))) ≤ 2048 / 2047 := by
    let N := F_big.sup id + 1
    have hsub : F_big ⊆ Finset.Ico 13 N := by
      intro m hm
      refine Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2, ?_⟩
      have hle : m ≤ F_big.sup id := Finset.le_sup (f := id) hm
      omega
    have hsum_lt : (∑ m ∈ F_big, (2 : ℚ) / (2 : ℚ) ^ m) < 1 / 2048 := by
      calc
        (∑ m ∈ F_big, (2 : ℚ) / (2 : ℚ) ^ m)
            ≤ ∑ m ∈ Finset.Ico 13 N, (2 : ℚ) / (2 : ℚ) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ < 1 / 2048 := sum_two_div_two_pow_ge13 N
    have hprod_gt : (2047 : ℚ) / 2048 < ∏ m ∈ F_big, (1 - (2 : ℚ) / (2 : ℚ) ^ m) := by
      have hw := one_sub_sum_le_prod_one_sub F_big (fun m => (2 : ℚ) / (2 : ℚ) ^ m)
        (fun m _ => by positivity)
        (fun m hm => by
          have hm13 : 13 ≤ m := (Finset.mem_filter.mp hm).2
          have h2le : (2 : ℚ) ≤ (2 : ℚ) ^ m := by
            have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
            exact_mod_cast this
          exact div_le_one_of_le₀ h2le (by positivity))
      linarith
    have hpos_den : ∀ m ∈ F_big, (0 : ℚ) < (2 : ℚ) ^ m - 2 := by
      intro m hm
      have hm13 : 13 ≤ m := (Finset.mem_filter.mp hm).2
      have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ m := by
        have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      linarith
    have hinv : (∏ m ∈ F_big, (1 - (2 : ℚ) / (2 : ℚ) ^ m)) *
        (∏ m ∈ F_big, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro m hm
      have h2ne : (2 : ℚ) ^ m ≠ 0 := by positivity
      have hsubne : (2 : ℚ) ^ m - 2 ≠ 0 := (hpos_den m hm).ne'
      field_simp
    have hbig_pos : (0 : ℚ) < ∏ m ∈ F_big, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2)) :=
      Finset.prod_pos fun m hm => div_pos (by positivity) (hpos_den m hm)
    nlinarith
  have hsmall_nonneg : (0 : ℚ) ≤ ∏ m ∈ F_small, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2)) :=
    Finset.prod_nonneg fun m hm => le_trans (by norm_num) (hterm_ge1 m (hF_prop m (Finset.mem_filter.mp hm).1).1)
  have hbig_nonneg : (0 : ℚ) ≤ ∏ m ∈ F_big, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 2)) :=
    Finset.prod_nonneg fun m hm => le_trans (by norm_num) (hterm_ge1 m (hF_prop m (Finset.mem_filter.mp hm).1).1)
  rw [hL₁_eq, hF_split]
  exact mul_le_mul hsmall_le hbig_le hbig_nonneg (by norm_num)

/-- Geometric sum bound `∑_{b ∈ Ico 1 B} (2 / 2^b) ≤ 2`. -/
private theorem sum_two_div_two_pow_Ico1 (B : ℕ) :
    (∑ b ∈ Finset.Ico 1 B, (2 : ℚ) / (2 : ℚ) ^ b) ≤ 2 := by
  by_cases hB : B ≤ 1
  · rw [Finset.Ico_eq_empty (by omega)]
    norm_num
  · suffices hclosed : ∀ k : ℕ,
        (∑ b ∈ Finset.Ico 1 (k + 1), (2 : ℚ) / (2 : ℚ) ^ b) = 2 - 2 / (2 : ℚ) ^ k by
      have hk := hclosed (B - 1)
      rw [show B - 1 + 1 = B by omega] at hk
      rw [hk]
      have hpos : (0 : ℚ) ≤ 2 / (2 : ℚ) ^ (B - 1) := by positivity
      linarith
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ihk, pow_succ]
      ring

/-- Geometric sum bound for an odd prime `q ≥ 3`: `∑_{j ∈ range E} (1 / q^j) ≤ q / (q - 1)`. -/
private theorem sum_inv_pow_range_le {q : ℕ} (hq : 2 ≤ q) (E : ℕ) :
    (∑ j ∈ Finset.range E, (1 : ℚ) / (q : ℚ) ^ j) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
  have hq_gt1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have hq_ne0 : (q : ℚ) ≠ 0 := by linarith
  have hq1_pos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  suffices hclosed : (∑ j ∈ Finset.range E, (1 : ℚ) / (q : ℚ) ^ j) * ((q : ℚ) - 1) =
      (q : ℚ) - 1 / (q : ℚ) ^ (E - 1) ∨ E = 0 by
    rcases hclosed with heq | rfl
    · rw [le_div_iff₀ hq1_pos, heq]
      have hpos : (0 : ℚ) ≤ 1 / (q : ℚ) ^ (E - 1) := by positivity
      linarith
    · simp
      positivity
  cases E with
  | zero => exact Or.inr rfl
  | succ E =>
    left
    induction E with
    | zero => simp
    | succ E ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      field_simp
      ring

/-- Sum of `1 / d` over all `d > 1` with `d.primeFactors ⊆ R` and exponents `< E` is at most
`∏_{q ∈ R} q / (q - 1) - 1`. -/
private theorem sum_inv_smooth_gt1_le (R : Finset ℕ) (hR : ∀ q ∈ R, q.Prime)
    (D : Finset ℕ) (hD : ∀ d ∈ D, 1 < d ∧ d.primeFactors ⊆ R) :
    (∑ d ∈ D, (1 : ℚ) / (d : ℚ)) ≤ (∏ q ∈ R, ((q : ℚ) / ((q : ℚ) - 1))) - 1 := by
  -- Choose a uniform strict exponent upper bound E > v_q(d) for all d ∈ D, q ∈ R.
  let E := D.sup id + 1
  let Fset := R.pi (fun _ => Finset.range E)
  let eval : (∀ q ∈ R, ℕ) → ℕ := fun c => ∏ q ∈ R.attach, q.1 ^ c q.1 q.2
  have h1_mem : (fun _ _ => 0) ∈ Fset := by
    rw [Finset.mem_pi]
    intro q _
    exact Finset.mem_range.mpr (by omega)
  have heval_zero : eval (fun _ _ => 0) = 1 := by
    simp [eval]
  -- Every d ∈ D equals eval c for some c ∈ Fset.erase (fun _ _ => 0).
  have hD_sub : D ⊆ (Fset.erase (fun _ _ => 0)).image eval := by
    intro d hd
    obtain ⟨hd1, hdsub⟩ := hD d hd
    have hdne : d ≠ 0 := by omega
    let c : ∀ q ∈ R, ℕ := fun q _ => d.factorization q
    have hc_mem : c ∈ Fset := by
      rw [Finset.mem_pi]
      intro q hq
      refine Finset.mem_range.mpr ?_
      change d.factorization q < E
      have hfac_lt : d.factorization q < d := Nat.factorization_lt q hdne
      have hd_le : d ≤ D.sup id := Finset.le_sup (f := id) hd
      omega
    have heval_c : eval c = d := by
      change (∏ q ∈ R.attach, q.1 ^ d.factorization q.1) = d
      rw [Finset.prod_attach R (fun q => q ^ d.factorization q)]
      have hprod_eq : (∏ q ∈ R, q ^ d.factorization q) =
          ∏ q ∈ d.primeFactors, q ^ d.factorization q := by
        symm
        apply Finset.prod_subset hdsub
        intro q _ hqnot
        have hzero : d.factorization q = 0 := by
          by_contra hne0
          have hmem : q ∈ d.factorization.support := Finsupp.mem_support_iff.mpr hne0
          rw [Nat.support_factorization] at hmem
          exact hqnot hmem
        simp [hzero]
      rw [hprod_eq]
      exact (Nat.prod_primeFactors_pow_factorization hdne).symm
    have hc_ne0 : c ≠ (fun _ _ => 0) := by
      intro heq
      rw [heq, heval_zero] at heval_c
      omega
    exact Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc_ne0, hc_mem⟩, heval_c⟩
  -- Bound ∑_{d ∈ D} 1 / d ≤ ∑_{c ∈ Fset.erase 0} 1 / eval c = (∑_{c ∈ Fset} 1 / eval c) - 1.
  have hstep1 : (∑ d ∈ D, (1 : ℚ) / (d : ℚ)) ≤
      ∑ c ∈ Fset.erase (fun _ _ => 0), (1 : ℚ) / (eval c : ℚ) := by
    calc
      (∑ d ∈ D, (1 : ℚ) / (d : ℚ))
          ≤ ∑ d ∈ (Fset.erase (fun _ _ => 0)).image eval, (1 : ℚ) / (d : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hD_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ c ∈ Fset.erase (fun _ _ => 0), (1 : ℚ) / (eval c : ℚ) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
  have hstep2 : (1 : ℚ) + ∑ c ∈ Fset.erase (fun _ _ => 0), (1 : ℚ) / (eval c : ℚ) =
      ∑ c ∈ Fset, (1 : ℚ) / (eval c : ℚ) := by
    have hadd := Finset.add_sum_erase Fset (fun c => (1 : ℚ) / (eval c : ℚ)) h1_mem
    simpa [heval_zero] using hadd
  -- Factor ∑_{c ∈ Fset} 1 / eval c = ∏_{q ∈ R} ∑_{j ∈ range E} 1 / q^j.
  have hfactor : (∑ c ∈ Fset, (1 : ℚ) / (eval c : ℚ)) =
      ∏ q ∈ R, ∑ j ∈ Finset.range E, (1 : ℚ) / (q : ℚ) ^ j := by
    rw [Finset.prod_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [eval, Nat.cast_prod, Nat.cast_pow, one_div]
    rw [← Finset.prod_inv_distrib]
  have hprod_le : (∏ q ∈ R, ∑ j ∈ Finset.range E, (1 : ℚ) / (q : ℚ) ^ j) ≤
      ∏ q ∈ R, ((q : ℚ) / ((q : ℚ) - 1)) := by
    apply Finset.prod_le_prod
    · intro q _
      exact Finset.sum_nonneg fun _ _ => by positivity
    · intro q hq
      exact sum_inv_pow_range_le (hR q hq).two_le E
  linarith

/-- Non-Mersenne leaf bound: `∏_{ℓ ∈ L₂} (ℓ + 1) / (ℓ - 1) ≤ 5 / 4` when `∏_{q ∈ R} q/(q-1) ≤ 11/10`. -/
private theorem prod_non_mersenne_leaves_le {R L₂ : Finset ℕ}
    (hR : ∀ q ∈ R, q.Prime)
    (hSR : (∏ q ∈ R, ((q : ℚ) / ((q : ℚ) - 1))) ≤ 11 / 10)
    (hL₂ : ∀ ℓ ∈ L₂, ℓ.Prime ∧ 5 ≤ ℓ ∧
      1 ≤ (ℓ + 1).factorization 2 ∧
      1 < (ℓ + 1) / 2 ^ (ℓ + 1).factorization 2 ∧
      ((ℓ + 1) / 2 ^ (ℓ + 1).factorization 2).primeFactors ⊆ R) :
    (∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) ≤ 5 / 4 := by
  let b : ℕ → ℕ := fun ℓ => (ℓ + 1).factorization 2
  let d : ℕ → ℕ := fun ℓ => (ℓ + 1) / 2 ^ b ℓ
  have hmul_eq : ∀ ℓ ∈ L₂, 2 ^ b ℓ * d ℓ = ℓ + 1 := fun ℓ _ =>
    Nat.mul_div_cancel' (Nat.ordProj_dvd (ℓ + 1) 2)
  have hinj : Set.InjOn (fun ℓ => (b ℓ, d ℓ)) (L₂ : Set ℕ) := by
    intro x hx y hy heq
    obtain ⟨hb, hd⟩ := Prod.mk.inj heq
    have h1 := hmul_eq x hx
    have h2 := hmul_eq y hy
    rw [hb, hd] at h1
    omega
  let B := L₂.sup b + 1
  let D := L₂.image d
  have hsub_prod : L₂.image (fun ℓ => (b ℓ, d ℓ)) ⊆ Finset.Ico 1 B ×ˢ D := by
    intro p hp
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨(hL₂ ℓ hℓ).2.2.1, ?_⟩,
      Finset.mem_image_of_mem d hℓ⟩
    have hle : b ℓ ≤ L₂.sup b := Finset.le_sup hℓ
    omega
  have hsum_le : (∑ ℓ ∈ L₂, (2 : ℚ) / ((ℓ : ℚ) + 1)) ≤ 1 / 5 := by
    have hsum_eq : (∑ ℓ ∈ L₂, (2 : ℚ) / ((ℓ : ℚ) + 1)) =
        ∑ p ∈ L₂.image (fun ℓ => (b ℓ, d ℓ)),
          ((2 : ℚ) / (2 : ℚ) ^ p.1) * ((1 : ℚ) / (p.2 : ℚ)) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      have hm : ((2 ^ b ℓ * d ℓ : ℕ) : ℚ) = ((ℓ + 1 : ℕ) : ℚ) := by
        exact_mod_cast hmul_eq ℓ hℓ
      push_cast at hm
      rw [← hm]
      ring
    have hsum_bd1 : (∑ p ∈ L₂.image (fun ℓ => (b ℓ, d ℓ)),
          ((2 : ℚ) / (2 : ℚ) ^ p.1) * ((1 : ℚ) / (p.2 : ℚ))) ≤
        (∑ m ∈ Finset.Ico 1 B, (2 : ℚ) / (2 : ℚ) ^ m) * (∑ u ∈ D, (1 : ℚ) / (u : ℚ)) := by
      calc
        _ ≤ ∑ p ∈ Finset.Ico 1 B ×ˢ D, ((2 : ℚ) / (2 : ℚ) ^ p.1) * ((1 : ℚ) / (p.2 : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_prod (fun _ _ _ => by positivity)
        _ = (∑ m ∈ Finset.Ico 1 B, (2 : ℚ) / (2 : ℚ) ^ m) * (∑ u ∈ D, (1 : ℚ) / (u : ℚ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.mul_sum]
    have hD_prop : ∀ u ∈ D, 1 < u ∧ u.primeFactors ⊆ R := by
      intro u hu
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨(hL₂ ℓ hℓ).2.2.2.1, (hL₂ ℓ hℓ).2.2.2.2⟩
    have hsumD : (∑ u ∈ D, (1 : ℚ) / (u : ℚ)) ≤ 1 / 10 := by
      have h := sum_inv_smooth_gt1_le R hR D hD_prop
      linarith
    have hsumB := sum_two_div_two_pow_Ico1 B
    have hD_nonneg : (0 : ℚ) ≤ ∑ u ∈ D, (1 : ℚ) / (u : ℚ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [hsum_eq]
    calc
      _ ≤ (∑ m ∈ Finset.Ico 1 B, (2 : ℚ) / (2 : ℚ) ^ m) * (∑ u ∈ D, (1 : ℚ) / (u : ℚ)) := hsum_bd1
      _ ≤ 2 * (1 / 10) := mul_le_mul hsumB hsumD hD_nonneg (by norm_num)
      _ = 1 / 5 := by norm_num
  have hprod_ge : (4 : ℚ) / 5 ≤ ∏ ℓ ∈ L₂, (1 - (2 : ℚ) / ((ℓ : ℚ) + 1)) := by
    have hw := one_sub_sum_le_prod_one_sub L₂ (fun ℓ => (2 : ℚ) / ((ℓ : ℚ) + 1))
      (fun _ _ => by positivity)
      (fun ℓ hℓ => by
        have h5 : (5 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast (hL₂ ℓ hℓ).2.1
        exact div_le_one_of_le₀ (by linarith) (by linarith))
    linarith
  have hpos_sub : ∀ ℓ ∈ L₂, (0 : ℚ) < (ℓ : ℚ) - 1 := by
    intro ℓ hℓ
    have h5 : (5 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast (hL₂ ℓ hℓ).2.1
    linarith
  have hinv : (∏ ℓ ∈ L₂, (1 - (2 : ℚ) / ((ℓ : ℚ) + 1))) *
      (∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro ℓ hℓ
    have h5 : (5 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast (hL₂ ℓ hℓ).2.1
    have haddne : (ℓ : ℚ) + 1 ≠ 0 := by linarith
    have hsubne : (ℓ : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hprod_pos : (0 : ℚ) < ∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) :=
    Finset.prod_pos fun ℓ hℓ => div_pos (by linarith [hpos_sub ℓ hℓ]) (hpos_sub ℓ hℓ)
  nlinarith

/-- Repeated-prime factor bound: `∏_{q ∈ R} (q^e_q + 1) / q^e_q ≤ 50 / 49` when `q ≥ 5` and
`∏_{q ∈ R} q / (q - 1) ≤ 11 / 10`. -/
private theorem prod_repeated_le {n : ℕ} {R : Finset ℕ}
    (hR : ∀ q ∈ R, 5 ≤ q ∧ 2 ≤ n.factorization q)
    (hSR : (∏ q ∈ R, ((q : ℚ) / ((q : ℚ) - 1))) ≤ 11 / 10) :
    (∏ q ∈ R, (((q : ℚ) ^ n.factorization q + 1) / (q : ℚ) ^ n.factorization q)) ≤ 50 / 49 := by
  have hsum_inv : (∑ q ∈ R, (1 : ℚ) / ((q : ℚ) - 1)) ≤ 1 / 10 := by
    have hb := one_add_sum_le_prod_one_add R (fun q => (1 : ℚ) / ((q : ℚ) - 1))
      (fun q hq => by
        have h5 : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hR q hq).1
        have hpos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        positivity)
    have hprod_eq : (∏ q ∈ R, (1 + (1 : ℚ) / ((q : ℚ) - 1))) =
        ∏ q ∈ R, ((q : ℚ) / ((q : ℚ) - 1)) := by
      apply Finset.prod_congr rfl
      intro q hq
      have h5 : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hR q hq).1
      have hne : (q : ℚ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hterm_le : ∀ q ∈ R, (1 : ℚ) / ((q : ℚ) ^ n.factorization q + 1) ≤
      (1 / 5 : ℚ) * ((1 : ℚ) / ((q : ℚ) - 1)) := by
    intro q hq
    obtain ⟨hq5, he2⟩ := hR q hq
    have hq_q : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq5
    have hpow : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ n.factorization q :=
      pow_le_pow_right₀ (by linarith) he2
    have hden1 : (0 : ℚ) < (q : ℚ) ^ n.factorization q + 1 := by positivity
    have hden2 : (0 : ℚ) < 5 * ((q : ℚ) - 1) := by linarith
    have h5le : 5 * ((q : ℚ) - 1) ≤ (q : ℚ) ^ n.factorization q + 1 := by nlinarith
    have hq1_ne : (q : ℚ) - 1 ≠ 0 := by linarith
    calc
      (1 : ℚ) / ((q : ℚ) ^ n.factorization q + 1) ≤ (1 : ℚ) / (5 * ((q : ℚ) - 1)) :=
        one_div_le_one_div_of_le hden2 h5le
      _ = (1 / 5 : ℚ) * ((1 : ℚ) / ((q : ℚ) - 1)) := by field_simp
  have hsum_le : (∑ q ∈ R, (1 : ℚ) / ((q : ℚ) ^ n.factorization q + 1)) ≤ 1 / 50 := by
    calc
      (∑ q ∈ R, (1 : ℚ) / ((q : ℚ) ^ n.factorization q + 1))
          ≤ ∑ q ∈ R, (1 / 5 : ℚ) * ((1 : ℚ) / ((q : ℚ) - 1)) :=
        Finset.sum_le_sum hterm_le
      _ = (1 / 5 : ℚ) * ∑ q ∈ R, (1 : ℚ) / ((q : ℚ) - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 5 : ℚ) * (1 / 10) := by linarith
      _ = 1 / 50 := by norm_num
  have hprod_ge : (49 : ℚ) / 50 ≤
      ∏ q ∈ R, (1 - (1 : ℚ) / ((q : ℚ) ^ n.factorization q + 1)) := by
    have hw := one_sub_sum_le_prod_one_sub R (fun q => (1 : ℚ) / ((q : ℚ) ^ n.factorization q + 1))
      (fun _ _ => by positivity)
      (fun q hq => by
        have h5 : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hR q hq).1
        have h1 : (1 : ℚ) ≤ (q : ℚ) ^ n.factorization q + 1 := by
          have : (0 : ℚ) ≤ (q : ℚ) ^ n.factorization q := by positivity
          linarith
        exact div_le_one_of_le₀ h1 (by positivity))
    linarith
  have hinv : (∏ q ∈ R, (1 - (1 : ℚ) / ((q : ℚ) ^ n.factorization q + 1))) *
      (∏ q ∈ R, (((q : ℚ) ^ n.factorization q + 1) / (q : ℚ) ^ n.factorization q)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro q hq
    have h5 : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hR q hq).1
    have hpow_ne : (q : ℚ) ^ n.factorization q ≠ 0 := by positivity
    have hadd_ne : (q : ℚ) ^ n.factorization q + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hprod_pos : (0 : ℚ) <
      ∏ q ∈ R, (((q : ℚ) ^ n.factorization q + 1) / (q : ℚ) ^ n.factorization q) :=
    Finset.prod_pos fun q hq => by
      have h5 : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hR q hq).1
      positivity
  nlinarith

/-- Main exclusion theorem: no unitary perfect number has `¬ 3 ∣ n` and
`∏_{q ∈ R(n)} q / (q - 1) ≤ 11 / 10`. -/
private theorem forest_exclusion {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hnd3 : ¬ 3 ∣ n)
    (hSR : (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
      ((q : ℚ) / ((q : ℚ) - 1))) ≤ 11 / 10) : False := by
  classical
  let P := n.primeFactors
  let P_odd := P.erase 2
  let S := P.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := P.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  let a := n.factorization 2
  have h2mem : 2 ∈ P := two_mem_primeFactors hn
  have hprime_P : ∀ p ∈ P, p.Prime ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hfac : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    exact ⟨hpr, Nat.one_le_iff_ne_zero.mpr hfac⟩
  have ha_ge1 : 1 ≤ a := (hprime_P 2 h2mem).2
  have hodd_ge5 : ∀ p ∈ P_odd, p.Prime ∧ p ≠ 2 ∧ Odd p ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨hp2, hpP⟩ := Finset.mem_erase.mp hp
    have hpr := (hprime_P p hpP).1
    have hodd := hpr.odd_of_ne_two hp2
    have hne3 : p ≠ 3 := fun h3 => hnd3 (h3 ▸ Nat.dvd_of_mem_primeFactors hpP)
    have h5 : 5 ≤ p := by
      have := hpr.two_le
      obtain ⟨k, hk⟩ := hodd
      omega
    exact ⟨hpr, hp2, hodd, h5⟩
  -- Rational abundancy identity: ((2^a + 1)/2^a) * ∏_{p ∈ P_odd} (p^e_p + 1)/p^e_p = 2.
  have hbal_odd : (((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a) *
      (∏ p ∈ P_odd, (((p : ℚ) ^ n.factorization p + 1) / (p : ℚ) ^ n.factorization p)) = 2 := by
    have hprod_nat := perfect_component_product hn
    have hself_nat := Nat.prod_primeFactors_pow_factorization hn.2.ne'
    have hprod_q : (∏ p ∈ P, ((p : ℚ) ^ n.factorization p + 1)) = 2 * (n : ℚ) := by
      have hcast : ((∏ p ∈ P, (1 + p ^ n.factorization p) : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by
        exact_mod_cast hprod_nat
      push_cast at hcast
      simpa only [add_comm] using hcast
    have hself_q : (∏ p ∈ P, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      have hcast : ((∏ p ∈ P, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast hself_nat.symm
      simpa [Nat.cast_prod] using hcast
    have hratio_all : (∏ p ∈ P, (((p : ℚ) ^ n.factorization p + 1) / (p : ℚ) ^ n.factorization p)) = 2 := by
      rw [Finset.prod_div_distrib, hprod_q, hself_q]
      have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
      field_simp
    rw [← Finset.mul_prod_erase P _ h2mem] at hratio_all
    exact hratio_all
  -- Partition P_odd = S ⊔ R.
  have hdisj_SR : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    have h1 := (Finset.mem_filter.mp hpS).2.2
    have h2 := (Finset.mem_filter.mp hpR).2.2
    omega
  have hunion_SR : S ∪ R = P_odd := by
    ext p
    simp only [Finset.mem_union, S, R, P_odd, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hpP, hp2, _⟩ | ⟨hpP, hp2, _⟩) <;> exact ⟨hp2, hpP⟩
    · rintro ⟨hp2, hpP⟩
      have hge1 := (hprime_P p hpP).2
      by_cases h1 : n.factorization p = 1
      · exact Or.inl ⟨hpP, hp2, h1⟩
      · exact Or.inr ⟨hpP, hp2, by omega⟩
  have hprod_split : (∏ p ∈ P_odd, (((p : ℚ) ^ n.factorization p + 1) / (p : ℚ) ^ n.factorization p)) =
      (∏ q ∈ R, (((q : ℚ) ^ n.factorization q + 1) / (q : ℚ) ^ n.factorization q)) *
      (∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ))) := by
    rw [← hunion_SR, Finset.prod_union hdisj_SR, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro p hpS
    have h1 := (Finset.mem_filter.mp hpS).2.2
    simp [h1]
  -- Unique supplier π : ℕ → ℕ on S.
  have hsup_exists : ∀ p ∈ S, ∃ x ∈ P, p ∣ 1 + x ^ n.factorization x := by
    intro p hpS
    have hpP := (Finset.mem_filter.mp hpS).1
    have hpr := (hprime_P p hpP).1
    have hdvd : p ∣ ∏ x ∈ P, (1 + x ^ n.factorization x) := by
      rw [perfect_component_product hn]
      exact (Nat.dvd_of_mem_primeFactors hpP).trans (dvd_mul_left n 2)
    exact hpr.prime.exists_mem_finset_dvd hdvd
  have hsup_unique : ∀ p ∈ S, ∀ x₁ ∈ P, ∀ x₂ ∈ P,
      p ∣ 1 + x₁ ^ n.factorization x₁ → p ∣ 1 + x₂ ^ n.factorization x₂ → x₁ = x₂ := by
    intro p hpS x₁ hx₁ x₂ hx₂ hd₁ hd₂
    by_contra hne
    have hpP := (Finset.mem_filter.mp hpS).1
    have hp2 := (Finset.mem_filter.mp hpS).2.1
    have hfac1 := (Finset.mem_filter.mp hpS).2.2
    have hpr := (hprime_P p hpP).1
    have hpair_dvd : (1 + x₁ ^ n.factorization x₁) * (1 + x₂ ^ n.factorization x₂) ∣
        ∏ x ∈ P, (1 + x ^ n.factorization x) := by
      have hsub : ({x₁, x₂} : Finset ℕ) ⊆ P := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hprod_pair : (∏ x ∈ ({x₁, x₂} : Finset ℕ), (1 + x ^ n.factorization x)) =
          (1 + x₁ ^ n.factorization x₁) * (1 + x₂ ^ n.factorization x₂) := by
        rw [Finset.prod_pair hne]
      rw [← hprod_pair]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hp2_dvd_2n : p ^ 2 ∣ 2 * n := by
      rw [← perfect_component_product hn, sq]
      exact (mul_dvd_mul hd₁ hd₂).trans hpair_dvd
    have hcop : Nat.Coprime (p ^ 2) 2 :=
      (hpr.coprime_iff_not_dvd.mpr (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hd))).pow_left 2
    have hp2_dvd_n : p ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hp2_dvd_2n
    have hle := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp hp2_dvd_n
    omega
  let π : ℕ → ℕ := fun p => if hp : p ∈ S then Classical.choose (hsup_exists p hp) else 0
  have hπ_spec : ∀ p ∈ S, π p ∈ P ∧ p ∣ 1 + (π p) ^ n.factorization (π p) := by
    intro p hp
    simp only [π, dif_pos hp]
    exact Classical.choose_spec (hsup_exists p hp)
  have hπ_grow : ∀ p ∈ S, π p ∈ S → 2 * p ≤ 1 + π p := by
    intro p hp hπS
    have h1 := (Finset.mem_filter.mp hπS).2.2
    have hdvd : p ∣ 1 + π p := by
      have h := (hπ_spec p hp).2
      simpa [h1] using h
    have hp_odd := (hodd_ge5 p (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).1⟩)).2.2.1
    have hπ_odd := (hodd_ge5 (π p) (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hπS).2.1, (Finset.mem_filter.mp hπS).1⟩)).2.2.1
    have h2_dvd : 2 ∣ 1 + π p := even_iff_two_dvd.mp (Odd.add_odd odd_one hπ_odd)
    have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hp_odd
    have h2p_dvd : 2 * p ∣ 1 + π p := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hdvd
    exact Nat.le_of_dvd (by positivity) h2p_dvd
  -- Apply the abstract telescoping forest inequality to S.
  let L := S.filter (fun p => ∀ w ∈ S, π w ≠ p)
  have hS_le_L : (∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ))) ≤
      ∏ ℓ ∈ L, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) :=
    forest_telescope π S.card S rfl
      (fun p hp => by
        have h5 := (hodd_ge5 p (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).1⟩)).2.2.2
        omega)
      hπ_grow
  -- Every odd prime factor of ℓ + 1 for a leaf ℓ ∈ L belongs to R.
  have hleaf_smooth : ∀ ℓ ∈ L, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ ℓ + 1 → q ∈ R := by
    intro ℓ hℓ q hq hq2 hqdvd
    obtain ⟨hℓS, hno_child⟩ := Finset.mem_filter.mp hℓ
    have hℓP := (Finset.mem_filter.mp hℓS).1
    have hℓfac1 := (Finset.mem_filter.mp hℓS).2.2
    have h1ℓ_dvd : 1 + ℓ ∣ 2 * n := by
      rw [← perfect_component_product hn]
      have hd := Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hℓP
      simpa [hℓfac1] using hd
    have hq_dvd_2n : q ∣ 2 * n := hqdvd.trans (by simpa [add_comm] using h1ℓ_dvd)
    have hq_dvd_n : q ∣ n := by
      rcases hq.dvd_mul.mp hq_dvd_2n with hq2' | hqn
      · exact ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2' |> hq2).elim
      · exact hqn
    have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_n, hn.2.ne'⟩
    have hq_not_S : q ∉ S := by
      intro hqS
      have hπq_eq : π q = ℓ :=
        hsup_unique q hqS (π q) (hπ_spec q hqS).1 ℓ hℓP (hπ_spec q hqS).2
          (by simpa [hℓfac1, add_comm] using hqdvd)
      exact hno_child q hqS hπq_eq
    have hq_ge1 := (hprime_P q hqP).2
    have hq_ne1 : n.factorization q ≠ 1 := fun h1 => hq_not_S (Finset.mem_filter.mpr ⟨hqP, hq2, h1⟩)
    exact Finset.mem_filter.mpr ⟨hqP, hq2, by omega⟩
  -- Split L into Mersenne leaves L₁ and non-Mersenne leaves L₂.
  let L₁ := L.filter (fun ℓ => 2 ^ (ℓ + 1).factorization 2 = ℓ + 1)
  let L₂ := L \ L₁
  have hL_split : (∏ ℓ ∈ L, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) =
      (∏ ℓ ∈ L₁, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) *
      (∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) := by
    rw [← Finset.prod_sdiff (Finset.filter_subset (fun ℓ => 2 ^ (ℓ + 1).factorization 2 = ℓ + 1) L),
      mul_comm]
  have hL₁_bd : (∏ ℓ ∈ L₁, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) ≤ (4096 / 2835 : ℚ) * (2048 / 2047) := by
    apply prod_mersenne_leaves_le
    intro ℓ hℓ
    obtain ⟨hℓL, heq⟩ := Finset.mem_filter.mp hℓ
    have hℓS := (Finset.mem_filter.mp hℓL).1
    have hℓodd := hodd_ge5 ℓ (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hℓS).2.1, (Finset.mem_filter.mp hℓS).1⟩)
    exact ⟨hℓodd.1, hℓodd.2.2.2, heq⟩
  have hL₂_bd : (∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) ≤ 5 / 4 := by
    apply prod_non_mersenne_leaves_le (fun q hq => (hprime_P q (Finset.mem_filter.mp hq).1).1) hSR
    intro ℓ hℓ
    obtain ⟨hℓL, hℓnot1⟩ := Finset.mem_sdiff.mp hℓ
    have hℓS := (Finset.mem_filter.mp hℓL).1
    have hℓodd := hodd_ge5 ℓ (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hℓS).2.1, (Finset.mem_filter.mp hℓS).1⟩)
    have hne : 2 ^ (ℓ + 1).factorization 2 ≠ ℓ + 1 := fun h => hℓnot1 (Finset.mem_filter.mpr ⟨hℓL, h⟩)
    have hb1 : 1 ≤ (ℓ + 1).factorization 2 := by
      have h2d : 2 ^ 1 ∣ ℓ + 1 := by
        simpa [pow_one] using even_iff_two_dvd.mp (Odd.add_odd hℓodd.2.2.1 odd_one)
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2d
    have hd_mul : 2 ^ (ℓ + 1).factorization 2 * ((ℓ + 1) / 2 ^ (ℓ + 1).factorization 2) = ℓ + 1 :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd (ℓ + 1) 2)
    have hd_gt1 : 1 < (ℓ + 1) / 2 ^ (ℓ + 1).factorization 2 := by
      by_contra hle
      have h01 : (ℓ + 1) / 2 ^ (ℓ + 1).factorization 2 = 0 ∨
          (ℓ + 1) / 2 ^ (ℓ + 1).factorization 2 = 1 := by
        have := Nat.zero_le ((ℓ + 1) / 2 ^ (ℓ + 1).factorization 2)
        omega
      rcases h01 with h0 | h1
      · rw [h0, mul_zero] at hd_mul; omega
      · rw [h1, mul_one] at hd_mul; exact hne hd_mul
    have hd_sub : ((ℓ + 1) / 2 ^ (ℓ + 1).factorization 2).primeFactors ⊆ R := by
      intro q hq
      have hqpr := Nat.prime_of_mem_primeFactors hq
      have hqdvd_d := Nat.dvd_of_mem_primeFactors hq
      have hqne2 : q ≠ 2 := by
        intro hq2
        rw [hq2] at hqdvd_d
        obtain ⟨w, hw⟩ := hqdvd_d
        have h2pow : 2 ^ ((ℓ + 1).factorization 2 + 1) ∣ ℓ + 1 := by
          refine ⟨w, ?_⟩
          calc
            ℓ + 1 = 2 ^ (ℓ + 1).factorization 2 * (2 * w) := by rw [← hw, hd_mul]
            _ = 2 ^ ((ℓ + 1).factorization 2 + 1) * w := by rw [pow_succ]; ring
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2pow
        omega
      have hqdvd_ℓ1 : q ∣ ℓ + 1 := hqdvd_d.trans ⟨2 ^ (ℓ + 1).factorization 2, by rw [mul_comm, hd_mul]⟩
      exact hleaf_smooth ℓ hℓL q hqpr hqne2 hqdvd_ℓ1
    exact ⟨hℓodd.1, hℓodd.2.2.2, hb1, hd_gt1, hd_sub⟩
  have hR_bd : (∏ q ∈ R, (((q : ℚ) ^ n.factorization q + 1) / (q : ℚ) ^ n.factorization q)) ≤ 50 / 49 := by
    apply prod_repeated_le _ hSR
    intro q hq
    obtain ⟨hqP, hq2, hqe2⟩ := Finset.mem_filter.mp hq
    exact ⟨(hodd_ge5 q (Finset.mem_erase.mpr ⟨hq2, hqP⟩)).2.2.2, hqe2⟩
  -- Combine all bounds to force a ≤ 3.
  have hodd_prod_le :
      (∏ p ∈ P_odd, (((p : ℚ) ^ n.factorization p + 1) / (p : ℚ) ^ n.factorization p)) ≤
        (50 / 49 : ℚ) * ((4096 / 2835 : ℚ) * (2048 / 2047) * (5 / 4)) := by
    have hL₁_nonneg : (0 : ℚ) ≤ ∏ ℓ ∈ L₁, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro ℓ hℓ
      have hℓS := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1
      have h5 : (5 : ℚ) ≤ (ℓ : ℚ) := by
        exact_mod_cast (hodd_ge5 ℓ (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hℓS).2.1, (Finset.mem_filter.mp hℓS).1⟩)).2.2.2
      have hden : (0 : ℚ) < (ℓ : ℚ) - 1 := by linarith
      positivity
    have hL₂_nonneg : (0 : ℚ) ≤ ∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro ℓ hℓ
      have hℓS := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hℓ).1).1
      have h5 : (5 : ℚ) ≤ (ℓ : ℚ) := by
        exact_mod_cast (hodd_ge5 ℓ (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hℓS).2.1, (Finset.mem_filter.mp hℓS).1⟩)).2.2.2
      have hden : (0 : ℚ) < (ℓ : ℚ) - 1 := by linarith
      positivity
    have hS_nonneg : (0 : ℚ) ≤ ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hR_nonneg : (0 : ℚ) ≤
        ∏ q ∈ R, (((q : ℚ) ^ n.factorization q + 1) / (q : ℚ) ^ n.factorization q) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hS_le : (∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ))) ≤
        (4096 / 2835 : ℚ) * (2048 / 2047) * (5 / 4) := by
      calc
        (∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)))
            ≤ (∏ ℓ ∈ L₁, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) *
              (∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / ((ℓ : ℚ) - 1))) := by rw [← hL_split]; exact hS_le_L
        _ ≤ ((4096 / 2835 : ℚ) * (2048 / 2047)) * (5 / 4) :=
          mul_le_mul hL₁_bd hL₂_bd hL₂_nonneg (by norm_num)
    rw [hprod_split]
    exact mul_le_mul hR_bd hS_le hS_nonneg (by norm_num)
  have ha_le3 : a ≤ 3 := by
    by_contra hgt
    have ha4 : 4 ≤ a := by omega
    have hpow16 : (16 : ℚ) ≤ (2 : ℚ) ^ a := by
      have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha4
      exact_mod_cast this
    have h2a_le : (((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a) ≤ 17 / 16 := by
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ a)]
      linarith
    have hodd_nonneg : (0 : ℚ) ≤
        ∏ p ∈ P_odd, (((p : ℚ) ^ n.factorization p + 1) / (p : ℚ) ^ n.factorization p) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have h2_le : (2 : ℚ) ≤ (17 / 16 : ℚ) * ((50 / 49 : ℚ) * ((4096 / 2835 : ℚ) * (2048 / 2047) * (5 / 4))) := by
      rw [← hbal_odd]
      exact mul_le_mul h2a_le hodd_prod_le hodd_nonneg (by norm_num)
    norm_num at h2_le
  -- Close the three remaining small exponents a ∈ {1, 2, 3}.
  have h12a_dvd : 1 + 2 ^ a ∣ 2 * n := by
    rw [← perfect_component_product hn]
    exact Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) h2mem
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases hcases with ha1 | ha2 | ha3
  · have h3_dvd_2n : 3 ∣ 2 * n := by
      rw [ha1] at h12a_dvd
      exact h12a_dvd
    have h3_dvd_n : 3 ∣ n := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_dvd_2n
    exact hnd3 h3_dvd_n
  · -- a = 2: 5 ∣ n and P_odd.card ≤ 3, with all other odd primes ≥ 7.
    have h5_dvd_2n : 5 ∣ 2 * n := by
      rw [ha2] at h12a_dvd
      exact h12a_dvd
    have h5_dvd_n : 5 ∣ n := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_dvd_2n
    have h5_mem : 5 ∈ P_odd :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h5_dvd_n, hn.2.ne'⟩⟩
    have hcard_le3 : P_odd.card ≤ 3 := by
      have hbud : P_odd.card ≤ a + 1 := card_odd_le_budget hn
      omega
    have hcard_er : (P_odd.erase 5).card ≤ 2 := by
      have := Finset.card_erase_of_mem h5_mem
      omega
    have h5_fac : (((5 : ℚ) ^ n.factorization 5 + 1) / (5 : ℚ) ^ n.factorization 5) ≤ 6 / 5 := by
      have h5e1 : 1 ≤ n.factorization 5 := (hprime_P 5 (Finset.mem_of_mem_erase h5_mem)).2
      have h5pow : (5 : ℚ) ≤ (5 : ℚ) ^ n.factorization 5 := by
        have : 5 ^ 1 ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by decide) h5e1
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrem_le : (∏ p ∈ P_odd.erase 5,
          (((p : ℚ) ^ n.factorization p + 1) / (p : ℚ) ^ n.factorization p)) ≤ (8 / 7 : ℚ) ^ 2 := by
      calc
        (∏ p ∈ P_odd.erase 5, (((p : ℚ) ^ n.factorization p + 1) / (p : ℚ) ^ n.factorization p))
            ≤ ∏ _p ∈ P_odd.erase 5, (8 / 7 : ℚ) := by
          apply Finset.prod_le_prod
          · intro _ _; positivity
          · intro p hp
            obtain ⟨hp5, hpodd⟩ := Finset.mem_erase.mp hp
            obtain ⟨hpr, _, hodd, h5⟩ := hodd_ge5 p hpodd
            have hp7 : 7 ≤ p := by
              obtain ⟨k, hk⟩ := hodd
              omega
            have hpe1 : 1 ≤ n.factorization p := (hprime_P p (Finset.mem_of_mem_erase hpodd)).2
            have hppow : (7 : ℚ) ≤ (p : ℚ) ^ n.factorization p := by
              have h1 : p ^ 1 ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpr.pos hpe1
              rw [pow_one] at h1
              have h2 : 7 ≤ p ^ n.factorization p := le_trans hp7 h1
              exact_mod_cast h2
            rw [div_le_iff₀ (by positivity)]
            linarith
        _ = (8 / 7 : ℚ) ^ (P_odd.erase 5).card := by rw [Finset.prod_const]
        _ ≤ (8 / 7 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard_er
    have hodd_le : (∏ p ∈ P_odd, (((p : ℚ) ^ n.factorization p + 1) / (p : ℚ) ^ n.factorization p)) ≤
        (6 / 5 : ℚ) * (8 / 7 : ℚ) ^ 2 := by
      rw [← Finset.mul_prod_erase P_odd _ h5_mem]
      exact mul_le_mul h5_fac hrem_le (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
    rw [ha2] at hbal_odd
    have h54 : (((2 : ℚ) ^ 2 + 1) / (2 : ℚ) ^ 2) = 5 / 4 := by norm_num
    rw [h54] at hbal_odd
    nlinarith
  · have h3_dvd_2n : 3 ∣ 2 * n := by
      rw [ha3] at h12a_dvd
      exact (by decide : 3 ∣ 1 + 2 ^ 3).trans h12a_dvd
    have h3_dvd_n : 3 ∣ n := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_dvd_2n
    exact hnd3 h3_dvd_n

end Erdos1052ForestExclusion

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1.H1 := by
  intro n hn hnd3 hSR
  exact Erdos1052ForestExclusion.forest_exclusion hn hnd3 hSR
