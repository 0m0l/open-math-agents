import OMAStatements.S_oeis_a223942

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open Polynomial

private lemma cyclotomic_two_zmod_two_irred :
    Irreducible (Polynomial.cyclotomic 2 (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Polynomial.cyclotomic_prime, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    add_comm]
  apply Polynomial.irreducible_of_degree_eq_one
  compute_degree!

private lemma not_irreducible_cyclotomic_self_of_odd_prime {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ Irreducible (Polynomial.cyclotomic p (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hirr
  have hroot : IsRoot (Polynomial.cyclotomic p (ZMod p)) 1 := by
    rw [IsRoot.def, Polynomial.cyclotomic_prime, eval_finsetSum]
    simp
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hroot
  have hne : Polynomial.cyclotomic p (ZMod p) ≠ 0 :=
    Polynomial.cyclotomic_ne_zero p (ZMod p)
  have hx_ne : (X - C 1 : (ZMod p)[X]) ≠ 0 :=
    X_sub_C_ne_zero 1
  have hg_ne : g ≠ 0 := fun h => hne (by rw [hg, h, mul_zero])
  have hdeg : 1 + g.natDegree = p - 1 := by
    have h1 := congr_arg natDegree hg
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp,
      natDegree_mul hx_ne hg_ne, natDegree_X_sub_C] at h1
    exact h1.symm
  rcases hirr.isUnit_or_isUnit hg with hux | hug
  · have := natDegree_eq_zero_of_isUnit hux
    rw [natDegree_X_sub_C] at this
    omega
  · have := natDegree_eq_zero_of_isUnit hug
    omega

private lemma irreducible_cyclotomic_iff_orderOf {p q : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime) :
    Irreducible (Polynomial.cyclotomic p (ZMod q)) ↔
      orderOf (q : ZMod p) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  by_cases hqp : q = p
  · subst hqp
    constructor
    · intro hirr
      exact False.elim (not_irreducible_cyclotomic_self_of_odd_prime hp hp3 hirr)
    · intro hord
      rw [ZMod.natCast_self, orderOf_zero] at hord
      omega
  · have hndvd : ¬ q ∣ p := by
      intro hdvd
      rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
      · exact hq.ne_one rfl
      · exact hqp rfl
    have hcop : q.Coprime p := hq.coprime_iff_not_dvd.mpr hndvd
    constructor
    · intro hirr
      have hd := Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible
        (K := ZMod q) (p := q) (f := 1) (n := p)
        (by simp [ZMod.card]) hcop dvd_rfl hirr
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp,
        ← orderOf_units, ZMod.coe_unitOfCoprime, pow_one] at hd
      exact hd.symm
    · intro hord
      refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hndvd dvd_rfl ?_
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp,
        ← orderOf_units, ZMod.coe_unitOfCoprime]
      exact hord.symm

private lemma orderOf_zmod_eq {p q : ℕ} (hp3 : 3 ≤ p)
    (hpow : ((q : ZMod p) ^ (p - 1) = 1) ∧
      ∀ m ∈ Finset.Ico 1 (p - 1), (q : ZMod p) ^ m ≠ 1) :
    orderOf (q : ZMod p) = p - 1 := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨hpow.1, fun m hm_lt hm_pos => ?_⟩
  exact hpow.2 m (Finset.mem_Ico.mpr ⟨hm_pos, hm_lt⟩)

private lemma small_prime_witness {p : ℕ} (hp : p.Prime) (hp29 : p < 29) :
    ∃ q : ℕ, q.Prime ∧ Irreducible (Polynomial.cyclotomic p (ZMod q)) ∧
      q ^ 2 ≤ 7 * p := by
  interval_cases p
  · exact False.elim (Nat.not_prime_zero hp)
  · exact False.elim (Nat.not_prime_one hp)
  · exact ⟨2, Nat.prime_two, cyclotomic_two_zmod_two_irred, by omega⟩
  · exact ⟨2, Nat.prime_two,
      (irreducible_cyclotomic_iff_orderOf hp (by omega) Nat.prime_two).mpr
        (orderOf_zmod_eq (by omega) (by decide)), by omega⟩
  · exfalso; revert hp; decide
  · exact ⟨2, Nat.prime_two,
      (irreducible_cyclotomic_iff_orderOf hp (by omega) Nat.prime_two).mpr
        (orderOf_zmod_eq (by omega) (by decide)), by omega⟩
  · exfalso; revert hp; decide
  · exact ⟨3, by norm_num,
      (irreducible_cyclotomic_iff_orderOf hp (by omega) (by norm_num)).mpr
        (orderOf_zmod_eq (by omega) (by decide)), by omega⟩
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exact ⟨2, Nat.prime_two,
      (irreducible_cyclotomic_iff_orderOf hp (by omega) Nat.prime_two).mpr
        (orderOf_zmod_eq (by omega) (by decide)), by omega⟩
  · exfalso; revert hp; decide
  · exact ⟨2, Nat.prime_two,
      (irreducible_cyclotomic_iff_orderOf hp (by omega) Nat.prime_two).mpr
        (orderOf_zmod_eq (by omega) (by decide)), by omega⟩
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exact ⟨3, by norm_num,
      (irreducible_cyclotomic_iff_orderOf hp (by omega) (by norm_num)).mpr
        (orderOf_zmod_eq (by omega) (by decide)), by omega⟩
  · exfalso; revert hp; decide
  · exact ⟨2, Nat.prime_two,
      (irreducible_cyclotomic_iff_orderOf hp (by omega) Nat.prime_two).mpr
        (orderOf_zmod_eq (by omega) (by decide)), by omega⟩
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exact ⟨5, by norm_num,
      (irreducible_cyclotomic_iff_orderOf hp (by omega) (by norm_num)).mpr
        (orderOf_zmod_eq (by omega) (by decide)), by omega⟩
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide

private lemma main_from_hyps
    (h₁ : ∀ p : ℕ, p.Prime → 29 ≤ p → p % 4 = 1 →
      ∃ q : ℕ, q.Prime ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p)
    (h₂ : ∀ p : ℕ, p.Prime → 29 ≤ p → p % 4 = 3 →
      ∃ q : ℕ, q.Prime ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p) :
    type_of% @OMA.S_oeis_a223942.main := by
  intro p hp
  by_cases hp29 : p < 29
  · exact small_prime_witness hp hp29
  · have hp_ge : 29 ≤ p := by omega
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hm1 | hm3
    · obtain ⟨q, hq, hord, hbound⟩ := h₁ p hp hp_ge hm1
      exact ⟨q, hq, (irreducible_cyclotomic_iff_orderOf hp (by omega) hq).mpr hord, hbound⟩
    · obtain ⟨q, hq, hord, hbound⟩ := h₂ p hp hp_ge hm3
      exact ⟨q, hq, (irreducible_cyclotomic_iff_orderOf hp (by omega) hq).mpr hord, hbound⟩

namespace OMA.R_oeis_a223942_R1

/-- Existence of a prime primitive root q modulo p satisfying q^2 ≤ 7p for primes p ≥ 29 with p ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 29 ≤ p → p % 4 = 1 →
    ∃ q : ℕ, q.Prime ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p

/-- Existence of a prime primitive root q modulo p satisfying q^2 ≤ 7p for primes p ≥ 29 with p ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 29 ≤ p → p % 4 = 3 →
    ∃ q : ℕ, q.Prime ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223942.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a223942.main) :
    H1 ∧ H2 := by
  refine ⟨fun p hp hp29 _ => ?_, fun p hp hp29 _ => ?_⟩
  · obtain ⟨q, hq, hirr, hbound⟩ := hmain p hp
    exact ⟨q, hq, (irreducible_cyclotomic_iff_orderOf hp (by omega) hq).mp hirr, hbound⟩
  · obtain ⟨q, hq, hirr, hbound⟩ := hmain p hp
    exact ⟨q, hq, (irreducible_cyclotomic_iff_orderOf hp (by omega) hq).mp hirr, hbound⟩

end OMA.R_oeis_a223942_R1
