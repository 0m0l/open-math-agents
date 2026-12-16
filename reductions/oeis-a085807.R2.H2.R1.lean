import OMAReductions.R_oeis_a085807_R2

/-!
# A085807: sparse positive increments and descent between band assignments

-- Credit: @qtyan0721 (OpenAI Codex, GPT-6)
The owner selected the problem. Codex developed and formalized the argument.
For the unit-off-first branch of the Spezia minimum question, use a separate
common lower matrix for *each* comparison. Given a proposed predecessor g
and target f, mark the rows receiving the positive increment above their
pointwise minimum. Keeping only small sets of marks gives a lower bound
without cancellation. In the opposite direction the payment is exactly the
weight of all nonempty sets of g-marks. The unmarked terms cancel.

The rank is the total upward displacement from the identity, independent
of the choice of predecessor. At small rank we ask for a cubic bound from
the identity. Further out we allow a quadratic bound from ANY lower rank
in the class, or from the identity. A direct quadratic comparison need not
work even in order ten. The steps are sufficient conditions, not claimed
necessary. They deliberately dispense with the three earlier filters.
-/

namespace OMA.R_oeis_a085807_R2_H2_R1
open Finset OMA.S_oeis_a085807

/-- The two useful truncations, with and without charging the unmarked
product. This works for arbitrary nonnegative arrays along a matching. -/
private theorem marks {n : ℕ} (b c : Fin n → ℤ)
    (hc : ∀ i, 0 ≤ c i) (hcb : ∀ i, c i ≤ b i) (k : ℕ) :
    let W := fun S : Finset (Fin n) =>
      (∏ i ∈ S, (b i - c i)) * ∏ i ∈ univ \ S, c i
    (∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ k), W S) ≤
      ∏ i, b i ∧
    (∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => 0 < S.card ∧ S.card ≤ k), W S) ≤
      (∏ i, b i) - ∏ i, c i := by
  intro W
  let T := (univ : Finset (Fin n)).powerset
  have total : (∑ S ∈ T, W S) = ∏ i, b i := by
    simpa only [sub_add_cancel] using
      (Finset.prod_add (fun i => b i - c i) c univ).symm
  have hp : ∀ S, 0 ≤ W S := fun S =>
    mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr (hcb i))
      (prod_nonneg fun i _ => hc i)
  constructor
  · rw [← total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S _ _ => hp S)
  · have he : (∅ : Finset (Fin n)) ∈ T := by simp [T]
    have hw : W ∅ = ∏ i, c i := by simp [W]
    rw [← total, ← hw, ← sum_erase_eq_sub he]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => hp S)
    intro S hS
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hS
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (card_pos.mp h₂), h₁⟩

/-- A comparison can be funded entirely by positive marks. In particular
this bound does not require bijectivity or an entrywise order of A and B. -/
private theorem compare_marks {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) :
    let C : Matrix (Fin n) (Fin n) ℤ := fun i j => min (A i j) (B i j)
    let W := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
      (∏ i ∈ S, (B i (σ i) - C i (σ i))) * ∏ i ∈ univ \ S, C i (σ i)
    (∑ σ, ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ k), W σ S) ≤
      matrixPerm B ∧
    (∑ σ, ∑ S ∈ (univ : Finset (Fin n)).powerset.filter
      (fun S => 0 < S.card ∧ S.card ≤ k), W σ S) ≤ matrixPerm B - matrixPerm C := by
  intro C W
  have row := fun σ : Equiv.Perm (Fin n) =>
    marks (fun i => B i (σ i)) (fun i => C i (σ i))
      (fun i => le_min (hA _ _) (hB _ _)) (fun i => min_le_right _ _) k
  constructor
  · exact sum_le_sum (fun σ _ => (row σ).1)
  · unfold matrixPerm
    rw [← sum_sub_distrib]
    exact sum_le_sum (fun σ _ => (row σ).2)

private theorem nn {n : ℕ} (f : ℕ → ℕ) (i j : Fin n) : 0 ≤ toeplitzMatrix n f i j :=
  Int.natCast_nonneg _

/-- Small total displacement. Only products of at most three increases
above the common matrix are available to pay for the net loss. -/
def H1 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → f 1 ≠ 1 →
  (∑ d ∈ Ico 1 n, (f d - d)) ^ 2 ≤ n →
  let A := toeplitzMatrix n id
  let B := toeplitzMatrix n f
  let C : Matrix (Fin n) (Fin n) ℤ := fun i j => min (A i j) (B i j)
  a n ≤ (∑ σ : Equiv.Perm (Fin n),
      ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ 3),
        (∏ i ∈ S, (B i (σ i) - C i (σ i))) * ∏ i ∈ univ \ S, C i (σ i))

/-- For distant profiles demand a two-mark comparison on some descending
edge. The left side is the cost of deleting all excess of the predecessor
over the common matrix. Only one- and two-row gains may fund this cost. -/
def H2 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → f 1 ≠ 1 →
  n < (∑ d ∈ Ico 1 n, (f d - d)) ^ 2 →
  ∃ g : ℕ → ℕ,
    (g = id ∨ (g 0 = 0 ∧ Set.BijOn g (Set.Ico 1 n) (Set.Ico 1 n) ∧ g 1 ≠ 1 ∧
      (∑ d ∈ Ico 1 n, (g d - d)) < ∑ d ∈ Ico 1 n, (f d - d))) ∧
    (let A := toeplitzMatrix n g
     let B := toeplitzMatrix n f
     let C : Matrix (Fin n) (Fin n) ℤ := fun i j => min (A i j) (B i j)
     matrixPerm A - matrixPerm C ≤ (∑ σ : Equiv.Perm (Fin n),
         ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => 0 < S.card ∧ S.card ≤ 2),
           (∏ i ∈ S, (B i (σ i) - C i (σ i))) * ∏ i ∈ univ \ S, C i (σ i)))

/-- Only the rank decreases. No monotonicity of individual band swaps is needed. -/
theorem main : H1 → H2 → OMA.R_oeis_a085807_R2.H2 := by
  intro near far n f hn hf hbij hunit _ _ _
  let rank := fun h : ℕ → ℕ => ∑ d ∈ Ico 1 n, (h d - d)
  suffices aux : ∀ m : ℕ, ∀ h : ℕ → ℕ, rank h = m → h 0 = 0 →
      Set.BijOn h (Set.Ico 1 n) (Set.Ico 1 n) → h 1 ≠ 1 →
      a n ≤ matrixPerm (toeplitzMatrix n h) by
    exact aux (rank f) f rfl hf hbij hunit
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro h hr h0 hb hu
    by_cases hsmall : rank h ^ 2 ≤ n
    · exact le_trans (near n h hn h0 hb hu hsmall)
        (compare_marks (n := n) _ _ (nn id) (nn h) 3).1
    obtain ⟨g, hg, pay⟩ := far n h hn h0 hb hu (lt_of_not_ge hsmall)
    have prev : a n ≤ matrixPerm (toeplitzMatrix n g) := by
      rcases hg with rfl | ⟨g0, gb, gu, hrank⟩
      · exact le_rfl
      · exact ih (rank g) (hr ▸ (show rank g < rank h from hrank)) g rfl g0 gb gu
    have step := le_trans pay (compare_marks (n := n) _ _ (nn g) (nn h) 2).2
    exact le_trans prev ((sub_le_sub_iff_right _).mp step)

end OMA.R_oeis_a085807_R2_H2_R1
