import FormalConjectures.ErdosProblems.«1053»
import Mathlib

-- Reduction Erdos1053.erdos_1053.variants.guy.R2 of Erdős Problem 1053 — guy
-- Credit: @Tim123-pro
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R2

/-- For each fixed multiplicity k ≥ 3, all repeated prime factors of k-perfect numbers are bounded. -/
def H1 : Prop :=
  ∀ k ≥ 3, ∃ B : ℕ, ∀ n : ℕ, Nat.IsPerfectFor n 1 k →
    ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p → p ≤ B

/-- For each fixed multiplicity k ≥ 3 and prime p, all prime factors of σ(p^{v_p(n)})
over k-perfect numbers n are bounded. -/
def H2 : Prop :=
  ∀ k ≥ 3, ∀ p : ℕ, p.Prime → ∃ C : ℕ, ∀ n : ℕ, Nat.IsPerfectFor n 1 k →
    ∀ q ∈ (σ 1 (p ^ n.factorization p)).primeFactors, q ≤ C

section Proof

private lemma dvd_eq_of_isPerfectFor {k n₁ n₂ : ℕ}
    (h₁ : Nat.IsPerfectFor n₁ 1 k) (h₂ : Nat.IsPerfectFor n₂ 1 k) (hdvd : n₁ ∣ n₂) :
    n₁ = n₂ := by
  by_contra hne
  obtain ⟨m, rfl⟩ := hdvd
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left h₂.1
  have hm_ge : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    exact hne (by simp)
  have hinj : Function.Injective (fun d : ℕ => d * m) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_right hm_pos hab
  have hsub : insert 1 (n₁.divisors.image (fun d => d * m)) ⊆ (n₁ * m).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, h₂.1.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx'
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) m, h₂.1.ne'⟩
  have hnotmem : 1 ∉ n₁.divisors.image (fun d => d * m) := by
    intro hmem
    obtain ⟨d, hd, hdm⟩ := Finset.mem_image.mp hmem
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hge : 2 ≤ d * m := by nlinarith
    omega
  have hsum_le : 1 + ∑ d ∈ n₁.divisors, d * m ≤ ∑ x ∈ (n₁ * m).divisors, x := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    rw [Finset.sum_insert hnotmem, Finset.sum_image (fun a _ b _ h => hinj h)] at h1
    exact h1
  have hσ₁ : σ 1 n₁ = k * n₁ := by simpa [Nat.IsPerfectFor] using h₁.2
  have hσ₂ : σ 1 (n₁ * m) = k * (n₁ * m) := by simpa [Nat.IsPerfectFor] using h₂.2
  have hmul : ∑ d ∈ n₁.divisors, d * m = σ 1 n₁ * m := by
    rw [← Finset.sum_mul]
    simp [ArithmeticFunction.sigma_apply]
  have hσ₂_eq : ∑ x ∈ (n₁ * m).divisors, x = σ 1 (n₁ * m) := by
    simp [ArithmeticFunction.sigma_apply]
  rw [hmul, hσ₂_eq, hσ₁, hσ₂] at hsum_le
  have hassoc : k * n₁ * m = k * (n₁ * m) := mul_assoc k n₁ m
  omega

private lemma finite_smooth_antichain :
    ∀ N : ℕ, ∀ S : Finset ℕ, S.card ≤ N → (∀ p ∈ S, p.Prime) →
      ∀ A : Set ℕ, (∀ n ∈ A, 0 < n) → (∀ n ∈ A, n.primeFactors ⊆ S) →
        (∀ n₁ ∈ A, ∀ n₂ ∈ A, n₁ ∣ n₂ → n₁ = n₂) → A.Finite := by
  intro N
  induction N with
  | zero =>
    intro S hcard _ A hpos hsmooth _
    have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine (Set.finite_singleton 1).subset ?_
    intro n hn
    have hpf : n.primeFactors = ∅ := Finset.subset_empty.mp (hSempty ▸ hsmooth n hn)
    have hfac : n.factorization = 0 := by
      ext p
      by_contra hne
      have hmem : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hne
      rw [hpf] at hmem
      exact Finset.notMem_empty p hmem
    have hn1 : n = 1 := by
      have hprod := Nat.prod_factorization_pow_eq_self (hpos n hn).ne'
      rw [hfac] at hprod
      simpa using hprod.symm
    exact Set.mem_singleton_iff.mpr hn1
  | succ N ih =>
    intro S hcard hS A hpos hsmooth hanti
    by_cases hA : A = ∅
    · simp [hA]
    obtain ⟨n₀, hn₀⟩ := Set.nonempty_iff_ne_empty.mpr hA
    have hcov :
        A ⊆ {n₀} ∪ ⋃ q ∈ (S : Set ℕ), ⋃ e ∈ (Finset.range (n₀.factorization q) : Set ℕ),
          {n ∈ A | n.factorization q = e} := by
      intro n hn
      by_cases hEq : n = n₀
      · exact Or.inl (Set.mem_singleton_iff.mpr hEq)
      · right
        have hndvd : ¬ n₀ ∣ n := fun hd => hEq (hanti n₀ hn₀ n hn hd).symm
        have hex : ∃ q ∈ S, n.factorization q < n₀.factorization q := by
          by_contra hall
          push Not at hall
          apply hndvd
          rw [← Nat.factorization_le_iff_dvd (hpos n₀ hn₀).ne' (hpos n hn).ne']
          intro q
          by_cases hq : q ∈ S
          · exact hall q hq
          · have hnot : q ∉ n₀.primeFactors := fun hmem => hq (hsmooth n₀ hn₀ hmem)
            have hz : n₀.factorization q = 0 := by
              rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
              exact hnot
            omega
        obtain ⟨q, hq, hlt⟩ := hex
        refine Set.mem_iUnion₂.mpr ⟨q, hq, Set.mem_iUnion₂.mpr ⟨n.factorization q, ?_, hn, rfl⟩⟩
        exact Finset.mem_range.mpr hlt
    refine ((Set.finite_singleton n₀).union ?_).subset hcov
    refine S.finite_toSet.biUnion fun q hq => ?_
    refine (Finset.range (n₀.factorization q)).finite_toSet.biUnion fun e _ => ?_
    let B : Set ℕ := {n ∈ A | n.factorization q = e}
    let f : ℕ → ℕ := fun n => n / q ^ e
    have hqprime : q.Prime := hS q hq
    have hmul_eq : ∀ n ∈ B, q ^ e * f n = n := by
      intro n hn
      have hdvd : q ^ e ∣ n :=
        (hqprime.pow_dvd_iff_le_factorization (hpos n hn.1).ne').mpr hn.2.ge
      exact Nat.mul_div_cancel' hdvd
    have hinj : Set.InjOn f B := by
      intro n₁ hn₁ n₂ hn₂ hfeq
      have h1 := hmul_eq n₁ hn₁
      have h2 := hmul_eq n₂ hn₂
      rw [hfeq] at h1
      omega
    have himg : (f '' B).Finite := by
      refine ih (S.erase q) ?_ (fun p hp => hS p (Finset.mem_of_mem_erase hp)) (f '' B) ?_ ?_ ?_
      · have hce := Finset.card_erase_of_mem hq
        omega
      · rintro m ⟨n, hn, rfl⟩
        have h1 := hmul_eq n hn
        have hn_pos := hpos n hn.1
        rw [← h1] at hn_pos
        exact Nat.pos_of_mul_pos_left hn_pos
      · rintro m ⟨n, hn, rfl⟩ r hr
        have h1 := hmul_eq n hn
        have hm_pos : 0 < f n := by
          have hn_pos := hpos n hn.1
          rw [← h1] at hn_pos
          exact Nat.pos_of_mul_pos_left hn_pos
        have hr_mem : r ∈ n.primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, ?_, (hpos n hn.1).ne'⟩
          exact (Nat.dvd_of_mem_primeFactors hr).trans ⟨q ^ e, by rw [Nat.mul_comm]; exact h1.symm⟩
        refine Finset.mem_erase.mpr ⟨?_, hsmooth n hn.1 hr_mem⟩
        intro hrq
        subst r
        have hfac_mul : n.factorization q = e + (f n).factorization q := by
          calc
            n.factorization q = (q ^ e * f n).factorization q := by rw [h1]
            _ = e + (f n).factorization q := by
              rw [Nat.factorization_mul (pow_ne_zero e hqprime.ne_zero) hm_pos.ne',
                Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                hqprime.factorization_self, mul_one]
        have hqpos : 0 < (f n).factorization q :=
          hqprime.factorization_pos_of_dvd hm_pos.ne' (Nat.dvd_of_mem_primeFactors hr)
        have hne_e : n.factorization q = e := hn.2
        omega
      · rintro m₁ ⟨n₁, hn₁, rfl⟩ m₂ ⟨n₂, hn₂, rfl⟩ hmdvd
        have hndvd : n₁ ∣ n₂ := by
          rw [← hmul_eq n₁ hn₁, ← hmul_eq n₂ hn₂]
          exact Nat.mul_dvd_mul_left (q ^ e) hmdvd
        rw [hanti n₁ hn₁.1 n₂ hn₂.1 hndvd]
    exact Set.Finite.of_finite_image himg hinj

private lemma prime_dvd_succ_of_smaller_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hle : q ≤ p) (hd : p ∣ q + 1) : p ≤ 3 := by
  have hlow := Nat.le_of_dvd (Nat.succ_pos q) hd
  by_cases heq : q = p
  · subst q
    have hone : p ∣ 1 := by simpa using Nat.dvd_sub hd (dvd_refl p)
    exact (Nat.le_of_dvd Nat.one_pos hone).trans (by decide)
  · rcases hp.eq_two_or_odd with h | h <;>
      rcases hq.eq_two_or_odd with h' | h' <;> omega

private lemma largest_prime_alternative {n P : ℕ} (hn : n ≠ 0) (hd : n ∣ σ 1 n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ q ∈ n.primeFactors, q ≤ P) :
    P ≤ 3 ∨ ∃ q ∈ n.primeFactors, 2 ≤ n.factorization q ∧ P ∣ σ 1 (q ^ n.factorization q) := by
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hsig := (Nat.dvd_of_mem_primeFactors hP).trans hd
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn] at hsig
  obtain ⟨q, hq, hterm⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hsig
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hqpos := hqprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
  by_cases ha : 2 ≤ n.factorization q
  · exact Or.inr ⟨q, hq, ha, by simpa [sigma_one_apply_prime_pow hqprime] using hterm⟩
  · have he : n.factorization q = 1 := by omega
    have hsucc : P ∣ q + 1 := by simpa [he, Finset.sum_range_succ, Nat.add_comm] using hterm
    exact Or.inl (prime_dvd_succ_of_smaller_prime hprime hqprime (hmax q hq) hsucc)

end Proof

theorem main : H1 → H2 → type_of% @Erdos1053.erdos_1053.variants.guy := by
  classical
  intro h1 h2 k hk
  obtain ⟨B, hB⟩ := h1 k hk
  let Pset : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  let bound : ℕ → ℕ := fun p => if hp : p.Prime then Classical.choose (h2 k hk p hp) else 0
  let M : ℕ := max 3 (Pset.sup bound)
  let S : Finset ℕ := (Finset.range (M + 1)).filter Nat.Prime
  refine finite_smooth_antichain S.card S le_rfl (fun p hp => (Finset.mem_filter.mp hp).2)
    {n : ℕ | Nat.IsPerfectFor n 1 k} (fun n hn => hn.1) ?_
    (fun n₁ hn₁ n₂ hn₂ hdvd => dvd_eq_of_isPerfectFor hn₁ hn₂ hdvd)
  intro n hn p hp
  have heq : σ 1 n = k * n := by simpa [Nat.IsPerfectFor] using hn.2
  have hd : n ∣ σ 1 n := heq ▸ dvd_mul_left n k
  let P := n.primeFactors.max' ⟨p, hp⟩
  have hP : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hmax : ∀ q ∈ n.primeFactors, q ≤ P := fun q hq => Finset.le_max' _ _ hq
  have hP_le : P ≤ M := by
    rcases largest_prime_alternative hn.1.ne' hd hP hmax with h3 | ⟨q, hq, ha, hdiv⟩
    · exact le_max_of_le_left h3
    · have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqB : q ≤ B := hB n hn q hq ha
      have hqPset : q ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqprime⟩
      have hsig_ne : σ 1 (q ^ n.factorization q) ≠ 0 :=
        (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hqprime.ne_zero)).ne'
      have hP_mem : P ∈ (σ 1 (q ^ n.factorization q)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hP, hdiv, hsig_ne⟩
      have hP_c : P ≤ Classical.choose (h2 k hk q hqprime) :=
        Classical.choose_spec (h2 k hk q hqprime) n hn P hP_mem
      have hbound_eq : bound q = Classical.choose (h2 k hk q hqprime) := dif_pos hqprime
      exact le_max_of_le_right (hP_c.trans (hbound_eq ▸ Finset.le_sup (f := bound) hqPset))
  have hp_le : p ≤ M := (hmax p hp).trans hP_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩

end OMA.R_Erdos1053_erdos_1053_variants_guy_R2
