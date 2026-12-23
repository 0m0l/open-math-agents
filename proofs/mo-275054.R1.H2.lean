import OMAReductions.R_mo_275054_R1
import Mathlib

open OMA.S_mo_275054

theorem card_divisors_le_two_mul_sqrt (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  set A : Finset ℕ := n.divisors.filter (fun d => d ≤ Nat.sqrt n) with hA
  have hsub : n.divisors ⊆ A ∪ A.image (fun d => n / d) := by
    intro d hd
    obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hd
    rcases le_or_gt d (Nat.sqrt n) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h⟩)
    · have hmem : n / d ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn⟩
      have hle : n / d ≤ Nat.sqrt n := by
        by_contra hcon
        push_neg at hcon
        have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ d * (n / d) := Nat.mul_le_mul h hcon
        rw [Nat.mul_div_cancel' hdvd] at h2
        exact absurd h2 (Nat.lt_succ_sqrt n).not_ge
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n / d, Finset.mem_filter.mpr ⟨hmem, hle⟩, ?_⟩)
      exact Nat.div_div_self hdvd hn
  have hcardA : A.card ≤ Nat.sqrt n := by
    have hA2 : A ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.pos_of_mem_divisors hd1).ne', hd2⟩
    have := Finset.card_le_card hA2
    simpa using this
  calc n.divisors.card ≤ (A ∪ A.image (fun d => n / d)).card := Finset.card_le_card hsub
    _ ≤ A.card + (A.image (fun d => n / d)).card := Finset.card_union_le _ _
    _ ≤ A.card + A.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ 2 * Nat.sqrt n := by omega

theorem commute_of_prime_pow_order {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x y : G} {a b : ℕ}
    (hx : orderOf x = p ^ a) (hy : orderOf y = q ^ b) : Commute x y := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hxP : IsPGroup p (Subgroup.zpowers x) := by
    apply IsPGroup.of_card (n := a)
    rw [Nat.card_zpowers]; exact hx
  have hyQ : IsPGroup q (Subgroup.zpowers y) := by
    apply IsPGroup.of_card (n := b)
    rw [Nat.card_zpowers]; exact hy
  obtain ⟨P, hP⟩ := hxP.exists_le_sylow
  obtain ⟨Q, hQ⟩ := hyQ.exists_le_sylow
  have hdisj : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
    IsPGroup.disjoint_of_ne p q hpq _ _ P.isPGroup' Q.isPGroup'
  exact Subgroup.commute_of_normal_of_disjoint _ _ inferInstance inferInstance hdisj
    x y (hP (Subgroup.mem_zpowers x)) (hQ (Subgroup.mem_zpowers y))

theorem exists_orderOf_eq_exponent_nilpotent (G : Type*) [Group G] [Fintype G]
    [Group.IsNilpotent G] : ∃ g : G, orderOf g = Monoid.exponent G := by
  classical
  have hm0 : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have key : ∀ T : Finset ℕ, T ⊆ (Monoid.exponent G).primeFactors →
      ∃ g : G, orderOf g = ∏ p ∈ T, p ^ (Monoid.exponent G).factorization p ∧
        ∀ q : ℕ, q.Prime → q ∉ T → ∀ (y : G) (b : ℕ), orderOf y = q ^ b → Commute g y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by simp, fun _ _ _ _ _ _ => Commute.one_left _⟩
    | insert q T hq ih =>
        intro hsub
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self q T))
        obtain ⟨g, hgord, hgcom⟩ := ih (fun p hp => hsub (Finset.mem_insert_of_mem hp))
        obtain ⟨h, hh⟩ := hqp.exists_orderOf_eq_pow_factorization_exponent G
        have hcom : Commute g h := hgcom q hqp hq h _ hh
        have hcop : Nat.Coprime (orderOf g) (orderOf h) := by
          rw [hgord, hh]
          apply Nat.Coprime.prod_left
          intro p hp
          refine Nat.Coprime.pow _ _ ((Nat.coprime_primes ?_ hqp).mpr ?_)
          · exact Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_of_mem hp))
          · rintro rfl; exact hq hp
        refine ⟨g * h, ?_, ?_⟩
        · rw [hcom.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hgord, hh,
            Finset.prod_insert hq, mul_comm]
        · intro r hr hrn y b hy
          have h1 : Commute g y := hgcom r hr (fun hmem => hrn (Finset.mem_insert_of_mem hmem)) y b hy
          have h2 : Commute h y :=
            commute_of_prime_pow_order hqp hr (by rintro rfl; exact hrn (Finset.mem_insert_self _ _)) hh hy
          exact h1.mul_left h2
  obtain ⟨g, hgord, -⟩ := key (Monoid.exponent G).primeFactors (subset_refl _)
  refine ⟨g, ?_⟩
  rw [hgord, ← Nat.support_factorization, ← Finsupp.prod]
  exact Nat.prod_factorization_pow_eq_self hm0

theorem OMA.solution : OMA.R_mo_275054_R1.H2 := by
  intro ε hε
  refine ⟨⌈4 / ε ^ 2⌉₊ + 9, ?_⟩
  intro n hn h8 G _ _ hnil _ hwithin
  haveI : Group.IsNilpotent G := hnil
  obtain ⟨g, hg⟩ := exists_orderOf_eq_exponent_nilpotent G
  have hm0 : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hmn : Monoid.exponent G ≤ n := by
    have h := hwithin g
    rw [hg] at h
    exact (Finset.mem_Icc.mp h).2
  have hsub : elementOrderSpectrum G ⊆ (Monoid.exponent G).divisors := by
    intro d hd
    simp only [elementOrderSpectrum, Finset.mem_image] at hd
    obtain ⟨x, -, rfl⟩ := hd
    exact Nat.mem_divisors.mpr ⟨Monoid.order_dvd_exponent x, hm0⟩
  have hcard : (elementOrderSpectrum G).card ≤ 2 * Nat.sqrt n :=
    (Finset.card_le_card hsub).trans
      ((card_divisors_le_two_mul_sqrt _).trans (Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt hmn)))
  have h9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h8
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have h := Nat.sqrt_le' n
    have h2 : ((Nat.sqrt n ^ 2 : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    exact h2
  have hn4 : 4 / ε ^ 2 < (n : ℝ) := by
    have h1 : (4 / ε ^ 2 : ℝ) ≤ (⌈4 / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 / ε ^ 2⌉₊ + 9 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  have h4 : (4 : ℝ) < ε ^ 2 * n := by
    rw [div_lt_iff₀ hε2] at hn4
    nlinarith [hn4]
  have hεn : (0 : ℝ) < ε * n := mul_pos hε hnpos
  have key : 2 * (Nat.sqrt n : ℝ) < ε * (n : ℝ) := by
    have hb : (0 : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by positivity
    have h1 : (2 * (Nat.sqrt n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) := by nlinarith [hsq]
    have h2 : 4 * (n : ℝ) < (ε * (n : ℝ)) ^ 2 := by nlinarith [h4, hnpos]
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hεn) (lt_of_le_of_lt h1 h2)
  have hcardR : ((elementOrderSpectrum G).card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
    exact_mod_cast hcard
  show ((elementOrderSpectrum G).card : ℝ) / (n : ℝ) < ε
  calc ((elementOrderSpectrum G).card : ℝ) / (n : ℝ)
      ≤ (2 * (Nat.sqrt n : ℝ)) / (n : ℝ) := by gcongr
    _ < ε := by rw [div_lt_iff₀ hnpos]; exact key
