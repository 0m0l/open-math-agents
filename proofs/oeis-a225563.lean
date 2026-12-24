import OMAStatements.S_oeis_a225563

open Finset

namespace OMA.S_oeis_a225563

/-- Among the numbers below an even number, each pair contributes at most one coprime. -/
private lemma twice_totient_le {m : ℕ} (hm : 2 ∣ m) : 2 * m.totient ≤ m := by
  obtain ⟨d, rfl⟩ := hm
  rw [Nat.totient]
  let coprimes := (range (2 * d)).filter (fun i => (2 * d).Coprime i)
  have odd_of_mem {i : ℕ} (hi : i ∈ coprimes) : Odd i :=
    ((mem_filter.mp hi).2.coprime_dvd_left (dvd_mul_right 2 d)).odd_of_left
  have hcard : coprimes.card ≤ (range d).card := by
    apply card_le_card_of_injOn (fun i => i / 2)
    · intro i hi
      have hi' := mem_range.mp (mem_filter.mp hi).1
      apply mem_range.mpr
      change i / 2 < d
      omega
    · intro i hi j hj hij
      rcases odd_of_mem hi with ⟨a, ha⟩
      rcases odd_of_mem hj with ⟨b, hb⟩
      change i / 2 = j / 2 at hij
      omega
  simp only [card_range] at hcard
  exact Nat.mul_le_mul_left 2 hcard

private def terms (m steps : ℕ) := (range steps).image fun i => Nat.totient^[i] m

private def mass (m steps : ℕ) := ∑ x ∈ terms m steps, x

private lemma mass_step (m steps : ℕ) :
    mass m (steps + 1) ≤ m + mass m.totient steps := by
  unfold mass
  have h : terms m (steps + 1) ⊆ insert m (terms m.totient steps) := by
    intro x hx
    simp only [terms, mem_image, mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    cases i with
    | zero => simp
    | succ i =>
      apply mem_insert_of_mem
      simp only [terms, mem_image, mem_range]
      exact ⟨i, by omega, by rw [Function.iterate_succ_apply]⟩
  refine (sum_le_sum_of_subset h).trans ?_
  by_cases hm : m ∈ terms m.totient steps
  · rw [insert_eq_of_mem hm]; omega
  · rw [sum_insert hm]

private lemma mass_one (steps : ℕ) : mass 1 steps ≤ 1 := by
  have h : terms 1 steps ⊆ {1} := by
    intro x hx
    simp only [terms, mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simp [Function.iterate_fixed Nat.totient_one]
  simpa [mass] using (sum_le_sum_of_subset (f := id) h)

private lemma totient_one_or_even (m : ℕ) : m.totient = 1 ∨ 2 ∣ m.totient := by
  rcases Nat.even_or_odd m.totient with he | ho
  · exact Or.inr he.two_dvd
  · exact Or.inl (Nat.odd_totient_iff_eq_one.mp ho)

private lemma mass_le_twice (steps m : ℕ) (hm : m = 1 ∨ 2 ∣ m) :
    mass m steps ≤ 2 * m := by
  induction steps generalizing m with
  | zero => simp [mass, terms]
  | succ steps ih =>
    rcases hm with rfl | he
    · have := mass_one (steps + 1)
      omega
    · have := ih m.totient (totient_one_or_even m)
      have := twice_totient_le he
      have := mass_step m steps
      omega

private lemma trajectory_sum_lt (m : ℕ) (hm : 1 ≤ m) :
    ∑ x ∈ trajectory m, x < 3 * m := by
  change mass m (m + 1) < 3 * m
  by_cases h : m = 1
  · subst m
    exact (mass_one _).trans_lt (by decide)
  · have := Nat.totient_lt m (by omega)
    have := mass_le_twice m m.totient (totient_one_or_even m)
    have := mass_step m m
    omega

end OMA.S_oeis_a225563

open OMA.S_oeis_a225563

theorem OMA.solution : type_of% @OMA.S_oeis_a225563.main := by
  intro m hm k _ hk ⟨c, hc⟩
  let part (j : Fin k) := ∑ x ∈ (trajectory m).filter (fun x => c x = j), x
  have hmem : m ∈ trajectory m := by
    unfold trajectory
    exact mem_image.mpr ⟨0, mem_range.mpr (Nat.zero_lt_succ m), rfl⟩
  have hmPart : m ≤ part (c m) := by
    unfold part
    exact single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hmem, rfl⟩)
  have htotal : ∑ x ∈ trajectory m, x = ∑ j : Fin k, part j := by
    exact (sum_fiberwise_of_maps_to (g := c) (s := trajectory m) (t := univ)
      (fun _ _ => mem_univ _) (fun x => x)).symm
  have hb := trajectory_sum_lt m hm
  rw [htotal, sum_congr rfl (fun j _ => hc j (c m))] at hb
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hb
  exact hb.not_ge (Nat.mul_le_mul hk hmPart)
