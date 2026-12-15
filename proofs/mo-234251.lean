import OMAStatements.S_mo_234251
import Mathlib

namespace OMA.Aux234251

noncomputable def f (k : ℕ) (x : ℝ) : Fin (k + 1) :=
  ⟨⌊((k : ℝ) + 1) ^ 2 * x⌋₊ % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

noncomputable def A (k : ℕ) (i : Fin (k + 1)) : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ f k x = i}

theorem f_nat (k n : ℕ) :
    f k ((n : ℝ) / ((k : ℝ) + 1) ^ 2) = ⟨n % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
  have hD : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  have e : ((k : ℝ) + 1) ^ 2 * ((n : ℝ) / ((k : ℝ) + 1) ^ 2) = (n : ℝ) := by
    field_simp
  apply Fin.ext
  show ⌊((k : ℝ) + 1) ^ 2 * ((n : ℝ) / ((k : ℝ) + 1) ^ 2)⌋₊ % (k + 1) = n % (k + 1)
  rw [e, Nat.floor_natCast]

theorem lo_mem (k : ℕ) (i : Fin (k + 1)) :
    ((i.val : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 2 ∈ A k i := by
  have h1 : ((i.val : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by positivity)]
    nlinarith
  · rw [f_nat]
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt

theorem hi_mem (k : ℕ) (i : Fin (k + 1)) :
    (((k + 1) * k + i.val : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 2 ∈ A k i := by
  have h1 : ((i.val : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by positivity)]
    push_cast
    nlinarith
  · rw [f_nat]
    apply Fin.ext
    show ((k + 1) * k + i.val) % (k + 1) = i.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

theorem bound (k : ℕ) (i : Fin (k + 1)) :
    (k : ℝ) / ((k : ℝ) + 1) ≤ sSup (A k i) - sInf (A k i) := by
  have h1 := le_csSup (⟨1, fun x hx => hx.1.2⟩ : BddAbove (A k i)) (hi_mem k i)
  have h2 := csInf_le (⟨0, fun x hx => hx.1.1⟩ : BddBelow (A k i)) (lo_mem k i)
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have e : (((k + 1) * k + i.val : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 2
      - ((i.val : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 2 = (k : ℝ) / ((k : ℝ) + 1) := by
    push_cast
    first
      | (field_simp; done)
      | (field_simp; ring)
  linarith

theorem total (k : ℕ) : (k : ℝ) = ∑ _i : Fin (k + 1), (k : ℝ) / ((k : ℝ) + 1) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  first
    | (field_simp; done)
    | (field_simp; ring)

end OMA.Aux234251

theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨k, hk⟩ := exists_nat_gt V
  refine ⟨k + 1, OMA.Aux234251.A k, ?_, ?_⟩
  · unfold OMA.S_mo_234251.IsPartition
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨_, OMA.Aux234251.lo_mem k i⟩
    · intro i j hij
      exact Set.disjoint_left.mpr (fun x hx hx' => hij (hx.2.symm.trans hx'.2))
    · ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact hi.1
      · intro hx
        exact Set.mem_iUnion.mpr ⟨OMA.Aux234251.f k x, hx, rfl⟩
  · calc V < (k : ℝ) := hk
      _ = ∑ _i : Fin (k + 1), (k : ℝ) / ((k : ℝ) + 1) := OMA.Aux234251.total k
      _ ≤ ∑ i, (sSup (OMA.Aux234251.A k i) - sInf (OMA.Aux234251.A k i)) :=
          Finset.sum_le_sum (fun i _ => OMA.Aux234251.bound k i)
