import OMAStatements.S_mo_379228
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379228.main := by
  intro L hpos hinv h1
  constructor
  · intro e he
    let g : BoundedContinuousFunction ℤ ℝ := e.compContinuous (ContinuousMap.addRight (1:ℤ))
    have hg : L g = L e := hinv e g 1 (fun x => rfl)
    have hsum : e + g = 1 := by
      ext x
      simp only [g, BoundedContinuousFunction.coe_add, Pi.add_apply,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_addRight,
        BoundedContinuousFunction.coe_one, Pi.one_apply, he]
      rcases Int.even_or_odd x with h | h
      · have : ¬ Even (x + 1) := by rw [Int.even_add_one]; exact not_not.2 h
        simp [h, this]
      · have h' : ¬ Even x := Int.not_even_iff_odd.2 h
        have : Even (x + 1) := by rw [Int.even_add_one]; exact h'
        simp [h', this]
    have := congrArg L hsum
    rw [map_add, hg, h1] at this
    linarith
  · intro S e he
    have h0 : 0 ≤ L e := hpos e (fun x => by rw [he]; split_ifs <;> norm_num)
    have hN : ∀ N : ℕ, (N:ℝ) * L e ≤ S.card := by
      intro N
      let F : BoundedContinuousFunction ℤ ℝ :=
        ∑ k ∈ Finset.range N, e.compContinuous (ContinuousMap.addRight (k:ℤ))
      have hF : L F = N * L e := by
        simp only [F, map_sum]
        rw [Finset.sum_congr rfl (fun (k : ℕ) _ => hinv e (e.compContinuous (ContinuousMap.addRight (k:ℤ))) (k:ℤ) (fun x => rfl))]
        simp
      have hle : 0 ≤ L ((S.card : ℝ) • 1 - F) := by
        apply hpos
        intro x
        have hx : F x = ∑ k ∈ Finset.range N, (if x + (k:ℤ) ∈ S then (1:ℝ) else 0) := by
          simp [F, he]
        have hc : ∑ k ∈ Finset.range N, (if x + (k:ℤ) ∈ S then (1:ℝ) else 0) ≤ S.card := by
          rw [Finset.sum_boole]
          exact_mod_cast Finset.card_le_card_of_injOn (fun k : ℕ => x + (k:ℤ))
            (fun k hk => (Finset.mem_filter.1 hk).2) (fun a _ b _ h => by simpa using h)
        simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
          BoundedContinuousFunction.coe_one, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one]
        linarith
      rw [map_sub, map_smul, h1, hF, smul_eq_mul, mul_one] at hle
      linarith
    by_contra hne
    have hpos' : 0 < L e := lt_of_le_of_ne h0 (Ne.symm hne)
    obtain ⟨N, hN'⟩ := exists_nat_gt ((S.card : ℝ) / L e)
    have := hN N
    rw [div_lt_iff₀ hpos'] at hN'
    linarith
