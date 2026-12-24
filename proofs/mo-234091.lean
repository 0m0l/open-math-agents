import OMAStatements.S_mo_234091

namespace OMA.P_mo_234091

open OMA.S_mo_234091

lemma logarithmic_parameter (L : ℂ) (n : ℕ) (hL : L ≠ 0) :
    Complex.exp ((-(n : ℂ) / 2 + Complex.log (-1) / L) * L) =
      -((Complex.exp (L / 2) ^ n)⁻¹) := by
  rw [show (-(n : ℂ) / 2 + Complex.log (-1) / L) * L =
      -((n : ℂ) * (L / 2)) + Complex.log (-1) by
    rw [add_mul, div_mul_cancel₀ _ hL]
    ring]
  rw [Complex.exp_add, Complex.exp_log (by norm_num), Complex.exp_neg, Complex.exp_nat_mul]
  ring

private noncomputable def a : ℂ := Complex.I / 2

private lemma a_sq : a ^ 2 = -((4 : ℂ)⁻¹) := by
  rw [a, div_pow, Complex.I_sq]
  norm_num

private lemma a_ne : a ≠ 0 :=
  div_ne_zero Complex.I_ne_zero (by norm_num)

private lemma a_inv : a⁻¹ = -4 * a := by
  rw [inv_eq_one_div, div_eq_iff a_ne]
  linear_combination 4 * a_sq

private noncomputable def witness : ℤ →₀ ℂ :=
  Finsupp.single (-1) 1 + Finsupp.single 1 (1 / 4)

private lemma witness_zero {j : ℤ} (hn : j ≠ -1) (hp : j ≠ 1) :
    witness j = 0 := by
  simp [witness, Ne.symm hn, Ne.symm hp]

private lemma pi_witness (j : ℤ) : (4 : ℂ) ^ (-j) * witness (-j) = witness j := by
  by_cases hn : j = -1
  · subst j
    norm_num [witness, Finsupp.single_apply]
  by_cases hp : j = 1
  · subst j
    norm_num [witness, Finsupp.single_apply]
  rw [witness_zero (by omega) (by omega), witness_zero hn hp, mul_zero]

private lemma hecke_witness : HeckeAction a witness (fun j => (4 * a) * witness j) := by
  intro j
  change (4 * a) * witness (j - 2) - (4 * a) * witness j = _
  rw [a_inv]
  by_cases hn : j = -1
  · subst j
    norm_num [witness, Finsupp.single_apply]
    ring
  by_cases hp : j = 1
  · subst j
    norm_num [witness, Finsupp.single_apply]
    ring
  by_cases ht : j = 3
  · subst j
    norm_num [witness, Finsupp.single_apply]
    ring
  rw [witness_zero (j := j - 2) (by omega) (by omega), witness_zero hn hp,
    witness_zero (j := 2 - j) (by omega) (by omega),
    witness_zero (j := -j) (by omega) (by omega)]
  ring

private lemma witness_is_e : IsNegativeE 1 4 a witness := by
  refine ⟨by norm_num [witness, Finsupp.single_apply], ?_, ?_⟩
  · intro j hj
    apply witness_zero <;> intro h <;> subst j <;> norm_num at hj
  · simp only [pow_one]
    have hfun : (fun j : ℤ => (4 * a) * (4 : ℂ) ^ (-j) * witness (-j)) =
        (fun j : ℤ => (4 * a) * witness j) := by
      funext j
      rw [mul_assoc, pi_witness]
    rw [hfun]
    exact hecke_witness

private lemma four_not_root (m : ℕ) (hm : 0 < m) : (4 : ℂ) ^ m ≠ 1 := by
  have hr : (4 : ℝ) ^ m ≠ 1 := ne_of_gt (one_lt_pow₀ (by norm_num) hm.ne')
  exact_mod_cast hr

private lemma witness_not_hecke_fixed : ¬ HeckeAction a witness (fun j => a * witness j) := by
  intro h
  have h3 := h 3
  norm_num [witness, Finsupp.single_apply] at h3
  apply a_ne
  linear_combination (-4 / 3 : ℂ) * h3

private lemma witness_not_symmetric : ¬ ∀ j : ℤ, witness (-j) = witness j := by
  intro h
  have h1 := h 1
  norm_num [witness, Finsupp.single_apply] at h1

theorem counterexample :
    ∃ (r a : ℂ) (f : ℤ →₀ ℂ), r ≠ 0 ∧
      (∀ m : ℕ, 0 < m → r ^ m ≠ 1) ∧ a ^ 2 = -r⁻¹ ∧ IsNegativeE 1 r a f ∧
      (¬ HeckeAction a f (fun j => a * f j)) ∧ (¬ ∀ j : ℤ, f (-j) = f j) :=
  ⟨4, a, witness, by norm_num, four_not_root, a_sq, witness_is_e,
    witness_not_hecke_fixed, witness_not_symmetric⟩

end OMA.P_mo_234091

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234091.main) := by
  intro h
  obtain ⟨r, a, f, hr, hroot, ha, he, hT, _⟩ := OMA.P_mo_234091.counterexample
  exact hT (h.2 1 r a (by norm_num) hr hroot (by simpa only [pow_one] using ha) f he).1
