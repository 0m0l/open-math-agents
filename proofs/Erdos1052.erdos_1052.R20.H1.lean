import OMAReductions.R_Erdos1052_erdos_1052_R20
/- References:
Mathlib contributors, Mathlib, https://leanprover-community.github.io/mathlib4_docs/
-/
lemma donorCriterion (p e : ℕ) (he : 1 ≤ e) :
    5 ∣ 1 + p ^ e ↔ (p % 5 = 4 ∧ e % 2 = 1) ∨
      ((p % 5 = 2 ∨ p % 5 = 3) ∧ e % 4 = 2) := by
  have hb := (Nat.mod_modEq p 5).symm
  by_cases hz : p % 5 = 0
  · rw [hz] at hb
    have h := (hb.pow e).add_left 1
    rw [zero_pow (by omega : e ≠ 0), add_zero] at h
    rw [h.dvd_iff dvd_rfl, hz]
    norm_num
  have hsmall := Nat.mod_lt p (by decide : 0 < 5)
  have hfour : (p % 5) ^ 4 ≡ 1 [MOD 5] := by
    interval_cases (p % 5) <;> first | contradiction | decide
  have hr : p ^ e ≡ (p % 5) ^ (e % 4) [MOD 5] := by
    calc
      p ^ e ≡ (p % 5) ^ e [MOD 5] := hb.pow e
      _ = ((p % 5) ^ 4) ^ (e / 4) * (p % 5) ^ (e % 4) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ ≡ 1 ^ (e / 4) * (p % 5) ^ (e % 4) [MOD 5] :=
        (hfour.pow _).mul_right _
      _ = _ := by simp
  rw [(hr.add_left 1).dvd_iff dvd_rfl]
  have hemod : e % 2 = (e % 4) % 2 := by omega
  rw [hemod]
  have hrem := Nat.mod_lt e (by decide : 0 < 4)
  interval_cases (p % 5) <;> interval_cases (e % 4) <;> first | contradiction | decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R20.H1 := by
  classical
  refine ⟨fun p e _ _ he => donorCriterion p e he, ?_⟩
  intro n hn hprod
  let D := (n.primeFactors.erase 5).filter (fun p =>
    (p % 5 = 4 ∧ n.factorization p % 2 = 1) ∨
    ((p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2))
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 5
  change n.factorization 5 = ∑ p ∈ D, w p ∧ _
  have hp5 : Nat.Prime 5 := by decide
  have hsub : D ⊆ n.primeFactors := fun _ h =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1
  have hmem (p : ℕ) (hp : p ∈ n.primeFactors) : p ∈ D ↔ 1 ≤ w p := by
    have he := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    change p ∈ (n.primeFactors.erase 5).filter _ ↔ 1 ≤ (1 + p ^ n.factorization p).factorization 5
    rw [← hp5.dvd_iff_one_le_factorization (by positivity), donorCriterion p _ he,
      Finset.mem_filter, Finset.mem_erase]
    by_cases h : p = 5
    · subst p
      norm_num
    · simp [h, hp]
  have hall := congrArg (fun m : ℕ => m.factorization 5) hprod
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 5 =
    (2 * n).factorization 5 at hall
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add] at hall
  have hsum : n.factorization 5 = ∑ p ∈ D, w p := by
    refine hall.symm.trans (Finset.sum_subset hsub ?_).symm
    intro p hp hnot
    have := mt (hmem p hp).2 hnot
    change w p = 0
    omega
  have hcard : D.card ≤ n.factorization 5 := by
    rw [hsum]
    calc
      D.card = ∑ _p ∈ D, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => (hmem p (hsub hp)).1 hp
  have hempty : ¬ 5 ∣ n ↔ D = ∅ := by
    rw [hp5.dvd_iff_one_le_factorization hn.ne']
    constructor
    · intro h
      exact Finset.card_eq_zero.mp (by omega)
    · intro h
      simp [h] at hsum
      omega
  refine ⟨hsum, hcard, hempty, ?_, ?_⟩
  · intro h
    rw [← Nat.factorization_def n Nat.prime_two] at h
    have hd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').2 (by omega)
    have h2 : 2 ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.ne'⟩⟩,
       Or.inr ⟨Or.inl rfl, h⟩⟩
    by_contra hnot
    rw [hempty.mp hnot] at h2
    exact Finset.notMem_empty _ h2
  · constructor
    · intro h
      have hc : D.card = 1 := by
        by_contra hne
        have hzero : D.card = 0 := by omega
        rw [Finset.card_eq_zero.mp hzero, Finset.sum_empty] at hsum
        omega
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      exact ⟨p, hp, by simpa [hp, h] using hsum.symm⟩
    · rintro ⟨p, hp, hw⟩
      change D = {p} at hp
      rw [hsum, hp, Finset.sum_singleton]
      exact hw
