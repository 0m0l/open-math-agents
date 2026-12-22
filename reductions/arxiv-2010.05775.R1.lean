import OMAStatements.S_arxiv_2010_05775

/-!
# Reduction of Sun's 4-4-2-2 Conjecture to non-two-square integers

For any nonnegative rational `r = p / q` with `p ≥ 0` and `q > 0`, clearing the denominator via
`n = p * q^3` gives `r = n / q^4`. Any representation `n = a w^4 + b x^4 + y^2 + z^2` over `ℚ`
scales to `r = a (w / q)^4 + b (x / q)^4 + (y / q^2)^2 + (z / q^2)^2`. Moreover, whenever `n` is
a sum of two integer squares `y^2 + z^2`, taking `w = x = 0` solves it unconditionally.

This reduces `OMA.S_arxiv_2010_05775.main` from all `r ∈ ℚ≥0` to even (`H1`) and odd (`H2`)
natural numbers `n` that are not sums of two squares.
-/

namespace OMA.R_arxiv_2010_05775_R1

/-- Reduction to even natural numbers `n` that are not sums of two squares. -/
def H1 : Prop :=
  ∀ a b n : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Even n →
    (∀ y z : ℕ, n ≠ y ^ 2 + z ^ 2) →
    ∃ w x y z : ℚ, (n : ℚ) = (a : ℚ) * w ^ 4 + (b : ℚ) * x ^ 4 + y ^ 2 + z ^ 2

/-- Reduction to odd natural numbers `n` that are not sums of two squares. -/
def H2 : Prop :=
  ∀ a b n : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Odd n →
    (∀ y z : ℕ, n ≠ y ^ 2 + z ^ 2) →
    ∃ w x y z : ℚ, (n : ℚ) = (a : ℚ) * w ^ 4 + (b : ℚ) * x ^ 4 + y ^ 2 + z ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_05775.main := by
  intro hH1 hH2 a b ha hb hcop r hr
  let p : ℕ := r.num.toNat
  let q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hp_int : (p : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
  have hr_eq : r = (p : ℚ) / (q : ℚ) := by
    rw [← Rat.num_div_den r]
    congr 1
    exact_mod_cast hp_int.symm
  let n : ℕ := p * q ^ 3
  have hn_rep : ∃ w x y z : ℚ,
      (n : ℚ) = (a : ℚ) * w ^ 4 + (b : ℚ) * x ^ 4 + y ^ 2 + z ^ 2 := by
    by_cases h2sq : ∃ y z : ℕ, n = y ^ 2 + z ^ 2
    · rcases h2sq with ⟨y, z, hyz⟩
      refine ⟨0, 0, y, z, ?_⟩
      have hcast : (n : ℚ) = (y : ℚ) ^ 2 + (z : ℚ) ^ 2 := by exact_mod_cast hyz
      linarith
    · have hnot : ∀ y z : ℕ, n ≠ y ^ 2 + z ^ 2 := fun y z h => h2sq ⟨y, z, h⟩
      rcases Nat.even_or_odd n with heven | hodd
      · exact hH1 a b n ha hb hcop heven hnot
      · exact hH2 a b n ha hb hcop hodd hnot
  rcases hn_rep with ⟨w, x, y, z, hn_eq⟩
  refine ⟨w / q, x / q, y / q ^ 2, z / q ^ 2, ?_⟩
  have hr_n : r = (n : ℚ) / (q : ℚ) ^ 4 := by
    rw [hr_eq]
    dsimp [n]
    push_cast
    field_simp
  rw [hr_n, hn_eq]
  field_simp

end OMA.R_arxiv_2010_05775_R1
