import OMAStatements.S_oeis_a281369

-- Reduction oeis-a281369.R1 of A281369: Orbit of 25 under repeated applications of the map m -> A280864(m).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A281369: the small cycles, the step structure, and the open non-periodicity of 25

* `H1` (finite, provable by computation): every `1 ≤ m < 25` is periodic under A280864. The orbits
  are the fixed points `1, 2`, the 2-cycle `{3, 4}`, a 9-cycle on `5 … 14`, and a 23-cycle with
  largest element `49`. So only `a(1), …, a(49)` are needed; radicals of small numbers evaluate
  with `decide +kernel`.
* `H2` (open core): `25` is not periodic, i.e. `t^[k] 25 ≠ 25` for every `k ≥ 1`.
* `H3` (provable, the step structure): `t` maps positive integers to positive integers injectively.
  The candidates for the next term are the multiples of `m = rad(last) / w` coprime to `w`. Since
  radicals are squarefree, `m` is coprime to `w`, so large unused candidates exist.

`main`: if `t^[i] 25 = t^[j] 25` with `i < j`, iterating injectivity along the (positive) orbit
gives `t^[j - i] 25 = 25`, contradicting `H2`. The second conjunct is `H1`.
-/

namespace OMA.R_oeis_a281369_R1

open OMA.S_oeis_a281369

/-- Every `1 ≤ m < 25` lies on a finite cycle of A280864. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m < 25 → ∃ k : ℕ, 1 ≤ k ∧ t^[k] m = m

/-- `25` is not periodic under A280864. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → t^[k] 25 ≠ 25

/-- A280864 maps positive integers to positive integers injectively. -/
def H3 : Prop := (∀ n : ℕ, 1 ≤ n → 1 ≤ t n) ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → t i = t j → i = j

lemma iter_pos (h3 : H3) : ∀ k x, 1 ≤ x → 1 ≤ t^[k] x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact h3.1 _ (ih x hx)

lemma iter_inj (h3 : H3) : ∀ k x y, 1 ≤ x → 1 ≤ y → t^[k] x = t^[k] y → x = y := by
  intro k
  induction k with
  | zero =>
    intro x y _ _ h
    exact h
  | succ k ih =>
    intro x y hx hy h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih x y hx hy (h3.2 _ _ (iter_pos h3 k x hx) (iter_pos h3 k y hy) h)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a281369.main := by
  intro h1 h2 h3
  refine ⟨?_, h1⟩
  have key : ∀ i j, i < j → t^[i] 25 ≠ t^[j] 25 := by
    intro i j hij heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    rw [Function.iterate_add_apply] at heq
    have h := iter_inj h3 i 25 (t^[d + 1] 25) (by norm_num) (iter_pos h3 _ 25 (by norm_num)) heq
    exact h2 (d + 1) (by omega) h.symm
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact key i j hlt h
  · exact key j i hgt h.symm

end OMA.R_oeis_a281369_R1
