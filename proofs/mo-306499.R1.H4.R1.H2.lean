import OMAReductions.R_mo_306499_R1_H4_R1

/-! If a prime divides the power but misses the root, its multiplicity in
the next value is bounded by its multiplicity in the power's factorial.
This forces the next power to be strictly smaller. -/

open Finset

private lemma factorization_lt {a g q : ℕ} (ha : a ≠ 0) (hg : g ≠ 0)
    (hq : q.Prime) (hn : ¬ q ∣ a) :
    (∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x).factorization q < g := by
  classical
  let U := g.divisors ∪ g.properDivisors.image (fun e => a ^ e)
  have hU (x : ℕ) (hx : x ∈ U) : x ≠ 0 := by
    rcases mem_union.mp hx with hx | hx
    · exact Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx).1 (Nat.pos_of_ne_zero hg))
    · obtain ⟨e, _, rfl⟩ := mem_image.mp hx
      exact pow_ne_zero _ ha
  have hsum : (∑ x ∈ U, x.factorization q) = ∑ x ∈ g.divisors, x.factorization q := by
    symm
    apply sum_subset subset_union_left
    intro x hx hxD
    obtain ⟨e, _, rfl⟩ := mem_image.mp ((mem_union.mp hx).resolve_left hxD)
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, smul_zero]
  have hdvd : (∏ x ∈ g.divisors, x) ∣ g.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    apply prod_dvd_prod_of_subset
    intro x hx
    have h := (Nat.mem_divisors.mp hx).1
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hg),
      Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) h)⟩
  have hprod : (∏ x ∈ g.divisors, x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun x hx => hU x (mem_union_left _ hx))
  have hbound := (Nat.factorization_le_iff_dvd hprod (Nat.factorial_ne_zero g)).2 hdvd q
  haveI : Fact q.Prime := ⟨hq⟩
  change (∏ x ∈ U, x).factorization q < g
  rw [Nat.factorization_prod_apply hU, hsum, ← Nat.factorization_prod_apply
    (fun x hx => hU x (mem_union_left _ hx))]
  exact hbound.trans_lt (by
    rw [Nat.factorization_def _ hq]
    exact padicValNat_factorial_lt_of_ne_zero q hg)

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1.H2 := by
  classical
  intro f hf n _hn
  rintro ⟨K, tail⟩
  by_contra! hnone
  choose a g q ha horbit hprime hdiv hnot using
    fun j : ℕ => tail (K + j) (Nat.le_add_right K j)
  have hstep (j : ℕ) : f (a j ^ g j) = a (j + 1) ^ g (j + 1) := by
    rw [← horbit j, ← horbit (j + 1), ← Nat.add_assoc, Function.iterate_succ_apply']
  have hg (j : ℕ) : g j ≠ 0 := by
    intro hz
    have hnow : f^[K + j] n = 1 := by simp [horbit j, hz]
    have hfix : f 1 = 1 := by
      simpa using hf (a j) 0 (ha j)
    apply hnone (K + j) 1 (by decide)
    rw [Function.iterate_succ_apply', hnow, hfix]
  have ha0 (j : ℕ) : a j ≠ 0 := by
    intro hz
    have hbad := ha j 0 2 (by simp [hz])
    omega
  have hdown (j : ℕ) : g (j + 1) < g j := by
    have hqF : q j ∣ f (a j ^ g j) := by
      rw [hf _ _ (ha j)]
      exact (hdiv j).trans (Finset.dvd_prod_of_mem _ (mem_union_left _
        (Nat.mem_divisors_self _ (hg j))))
    rw [hstep j] at hqF
    have hqA := (hprime j).dvd_of_dvd_pow hqF
    have hvpos := (hprime j).factorization_pos_of_dvd (ha0 (j + 1)) hqA
    have hlt := factorization_lt (ha0 j) (hg j) (hprime j) (hnot j)
    rw [← hf _ _ (ha j), hstep j, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hlt
    exact (Nat.le_mul_of_pos_right _ hvpos).trans_lt hlt
  have hdecrease (j : ℕ) : g j + j ≤ g 0 := by
    induction j with
    | zero => simp
    | succ j ih => have := hdown j; omega
  have := hdecrease (g 0 + 1)
  omega
