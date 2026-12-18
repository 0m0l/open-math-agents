import OMAStatements.S_mo_234251
import Mathlib

-- Problem: mo-234251, partitions of [0,1] into finitely many sets with arbitrarily large total spread
-- Upstream: formal-conjectures statements/mo-234251.lean:0 (declaration OMA.S_mo_234251.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: with m parts, put x in part number floor(m^2 x) mod m. Part i contains i / m^2 and
-- (m (m - 1) + i) / m^2, so its spread is at least (m - 1) / m >= 1/2, and the total is >= m / 2.

theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |V|)
  have hm2 : 2 ≤ k + 2 := by omega
  generalize hmdef : k + 2 = m at hm2
  have hmk : (m : ℝ) = k + 2 := by rw [← hmdef]; push_cast; ring
  have hm : (0 : ℝ) < m := by rw [hmk]; positivity
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmsq : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  let A : Fin m → Set ℝ := fun i =>
    {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ ⌊(m : ℝ) ^ 2 * x⌋₊ % m = i.val}
  have ha : ∀ i : Fin m, (i.val : ℝ) / (m : ℝ) ^ 2 ∈ A i := by
    intro i
    have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
    refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hmsq]
      nlinarith
    · have e : (m : ℝ) ^ 2 * ((i.val : ℝ) / (m : ℝ) ^ 2) = (i.val : ℝ) := by field_simp
      rw [e, Nat.floor_natCast, Nat.mod_eq_of_lt i.isLt]
  have hb : ∀ i : Fin m, ((m * (m - 1) + i.val : ℕ) : ℝ) / (m : ℝ) ^ 2 ∈ A i := by
    intro i
    have hle : m * (m - 1) + i.val ≤ m * m := by
      have h1 : m * (m - 1) + m = m * m := by
        have h2 : m - 1 + 1 = m := by omega
        calc m * (m - 1) + m = m * (m - 1 + 1) := by ring
          _ = m * m := by rw [h2]
      have := i.isLt
      omega
    refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hmsq]
      have : ((m * (m - 1) + i.val : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast hle
      rw [pow_two]
      exact_mod_cast hle
    · have e : (m : ℝ) ^ 2 * (((m * (m - 1) + i.val : ℕ) : ℝ) / (m : ℝ) ^ 2) =
          ((m * (m - 1) + i.val : ℕ) : ℝ) := by field_simp
      rw [e, Nat.floor_natCast, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hbdd_above : ∀ i : Fin m, BddAbove (A i) := fun i => ⟨1, fun x hx => hx.1.2⟩
  have hbdd_below : ∀ i : Fin m, BddBelow (A i) := fun i => ⟨0, fun x hx => hx.1.1⟩
  refine ⟨m, A, ⟨fun i => ⟨_, ha i⟩, ?_, ?_⟩, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hij (Fin.ext (hx.2.symm.trans hx'.2))
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hx, _⟩
      exact hx
    · intro hx
      exact ⟨⟨⌊(m : ℝ) ^ 2 * x⌋₊ % m, Nat.mod_lt _ (by omega)⟩, hx, rfl⟩
  · have hterm : ∀ i : Fin m, (1 / 2 : ℝ) ≤ sSup (A i) - sInf (A i) := by
      intro i
      have h1 := le_csSup (hbdd_above i) (hb i)
      have h2 := csInf_le (hbdd_below i) (ha i)
      have h3 : (1 / 2 : ℝ) ≤ ((m * (m - 1) + i.val : ℕ) : ℝ) / (m : ℝ) ^ 2 -
          (i.val : ℝ) / (m : ℝ) ^ 2 := by
        rw [← sub_div, le_div_iff₀ hmsq]
        have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        push_cast
        rw [hc]
        nlinarith
      linarith
    have hsum : (m : ℝ) / 2 ≤ ∑ i : Fin m, (sSup (A i) - sInf (A i)) := by
      calc (m : ℝ) / 2 = ∑ _i : Fin m, (1 / 2 : ℝ) := by simp; ring
        _ ≤ ∑ i : Fin m, (sSup (A i) - sInf (A i)) := Finset.sum_le_sum fun i _ => hterm i
    have hV : V < (m : ℝ) / 2 := by
      have := le_abs_self V
      rw [hmk]
      linarith
    linarith
