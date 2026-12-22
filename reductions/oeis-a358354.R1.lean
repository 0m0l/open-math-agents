import OMAStatements.S_oeis_a358354

-- Credit: @vika527
-- Source: https://oeis.org/A358354
-- The observation about unused radicals is also recorded in desk notes #1004398
-- (@paul-schappert) and #2460870 (@wzwzwz9394).

/-!
# Reduce the squarefree tail to collisions in the radical recurrence

The greedy rule chooses the least unused number with a specified radical. Its
radical therefore follows a deterministic recurrence, independent of the search
for an unused representative. If a prescribed radical has never appeared in
that recurrence, it cannot be an earlier term of the greedy sequence; it is
itself the least admissible representative and is squarefree.

Using zero-based indices for the radical sequence, H1 rules out a collision
between the first sixty radicals and the tail. H2 rules out collisions within
the tail. These are two distinct collision problems for the simple recurrence
with initial values 1, 2, 3. The bridge establishes the existence of every
greedy choice and eliminates the noncomputable search from both subgoals.
-/

namespace OMA.R_oeis_a358354_R1

open OMA.S_oeis_a358354
open UniqueFactorizationMonoid

private lemma rad_eq_radical (n : ℕ) : rad n = radical n :=
  Nat.radical_eq_prod_primeFactors.symm

private lemma rad_sqfree (n : ℕ) : Squarefree (rad n) := by
  rw [rad_eq_radical]
  exact squarefree_radical

private lemma rad_idem (n : ℕ) : rad (rad n) = rad n :=
  Nat.prod_primeFactors_of_squarefree (rad_sqfree n)

private lemma rad_gt_one (x y : ℕ) : 1 < rad (rad x + rad y) := by
  simp only [rad_eq_radical, Nat.one_lt_radical_iff]
  have hx := Nat.radical_pos x
  have hy := Nat.radical_pos y
  omega

private lemma candidate_exists (l : List ℕ) (r : ℕ) (hr : 1 < r) (hrr : rad r = r) :
    ({m : ℕ | m ∉ l ∧ rad m = r} : Set ℕ).Nonempty := by
  let e := l.sum + 1
  refine ⟨r ^ e, ?_, ?_⟩
  · intro hm
    have hlarge : e < r ^ e := Nat.lt_pow_self hr
    have hsum : r ^ e ≤ l.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm
    dsimp [e] at hlarge hsum
    omega
  · unfold rad
    rw [Nat.primeFactors_pow _ (by dsimp [e]; omega : e ≠ 0)]
    exact hrr

private lemma build_succ (k : ℕ) :
    build (k + 1) = build k ++ [sInf {m : ℕ | m ∉ build k ∧
      rad m = rad (rad ((build k).getD ((build k).length - 3) 0) +
        rad ((build k).getD ((build k).length - 1) 0))}] := rfl

private lemma build_length (k : ℕ) : (build k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [build_succ, List.length_append, ih]; simp

private lemma build_stable {k l i : ℕ} (hkl : k ≤ l) (hi : i < k + 3) :
    (build l).getD i 0 = (build k).getD i 0 := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    rw [build_succ, List.getD_append _ _ _ _ (by rw [build_length]; omega), ih]

private lemma a_index (k i : ℕ) (hi : i < k + 3) :
    a (i + 1) = (build k).getD i 0 := by
  unfold a
  simp only [Nat.add_sub_cancel]
  rcases le_total (i + 1) k with h | h
  · exact (build_stable h (by omega)).symm
  · exact build_stable h hi

private lemma a_next (k : ℕ) :
    a (k + 4) = sInf {m : ℕ | m ∉ build k ∧
      rad m = rad (rad (a (k + 1)) + rad (a (k + 3)))} := by
  rw [a_index (k + 1) (k + 3) (by omega), build_succ,
    List.getD_append_right _ _ _ _ (by rw [build_length])]
  simp only [build_length, Nat.sub_self, List.getD_cons_zero]
  rw [show k + 3 - 3 = k by omega, show k + 3 - 1 = k + 2 by omega,
    ← a_index k k (by omega), ← a_index k (k + 2) (by omega)]

private lemma a_next_spec (k : ℕ) :
    a (k + 4) ∉ build k ∧
      rad (a (k + 4)) = rad (rad (a (k + 1)) + rad (a (k + 3))) := by
  rw [a_next]
  let r := rad (rad (a (k + 1)) + rad (a (k + 3)))
  have hS := candidate_exists (build k) r (rad_gt_one _ _) (rad_idem _)
  exact Nat.sInf_mem hS

/-- When the prescribed radical is unused, the greedy choice is that radical. -/
private lemma squarefree_of_new_rad (k : ℕ)
    (hnew : rad (rad (a (k + 1)) + rad (a (k + 3))) ∉ build k) :
    Squarefree (a (k + 4)) := by
  let r := rad (rad (a (k + 1)) + rad (a (k + 3)))
  have hrad : rad (a (k + 4)) = r := (a_next_spec k).2
  have hmin : a (k + 4) ≤ r := by
    rw [a_next]
    exact Nat.sInf_le (show r ∉ build k ∧ rad r = r from ⟨hnew, rad_idem _⟩)
  have hpos : 0 < a (k + 4) := by
    by_contra! h
    have heq : a (k + 4) = 0 := by omega
    rw [heq, rad_eq_radical, radical_zero] at hrad
    have hlt : 1 < r := rad_gt_one _ _
    omega
  have hle : r ≤ a (k + 4) := Nat.le_of_dvd hpos
    (hrad ▸ Nat.prod_primeFactors_dvd (a (k + 4)))
  rw [le_antisymm hmin hle]
  exact rad_sqfree _

/-- No radical in the tail is equal to one of the initial sixty radicals. -/
def H1 : Prop :=
  ∀ r : ℕ → ℕ, r 0 = 1 → r 1 = 2 → r 2 = 3 →
    (∀ k : ℕ, r (k + 3) = rad (r k + r (k + 2))) →
    ∀ i j : ℕ, i < 60 → 60 ≤ j → r i ≠ r j

/-- The radical recurrence has no repeated values within its tail. -/
def H2 : Prop :=
  ∀ r : ℕ → ℕ, r 0 = 1 → r 1 = 2 → r 2 = 3 →
    (∀ k : ℕ, r (k + 3) = rad (r k + r (k + 2))) →
    ∀ i j : ℕ, 60 ≤ i → i < j → r i ≠ r j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358354.main := by
  intro h1 h2 n hn
  let r : ℕ → ℕ := fun i => rad (a (i + 1))
  have hr0 : r 0 = 1 := by
    rw [show r 0 = rad (a 1) from rfl, a_index 0 0 (by omega)]
    change rad 1 = 1
    exact Nat.prod_primeFactors_of_squarefree squarefree_one
  have hr1 : r 1 = 2 := by
    rw [show r 1 = rad (a 2) from rfl, a_index 0 1 (by omega)]
    change rad 2 = 2
    exact Nat.prod_primeFactors_of_squarefree Nat.prime_two.squarefree
  have hr2 : r 2 = 3 := by
    rw [show r 2 = rad (a 3) from rfl, a_index 0 2 (by omega)]
    change rad 3 = 3
    exact Nat.prod_primeFactors_of_squarefree Nat.prime_three.squarefree
  have hrstep (k : ℕ) : r (k + 3) = rad (r k + r (k + 2)) := (a_next_spec k).2
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  apply squarefree_of_new_rad
  intro hm
  rw [← hrstep k] at hm
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < k + 3 := by simpa only [build_length] using hi
  have ha : a (i + 1) = r (k + 3) := by
    rw [a_index k i hi', List.getD_eq_getElem _ _ hi]
    exact he
  have heq : r i = r (k + 3) := by
    change rad (a (i + 1)) = r (k + 3)
    rw [ha]
    exact rad_idem _
  by_cases h : i < 60
  · exact h1 r hr0 hr1 hr2 hrstep i (k + 3) h (by omega) heq
  · exact h2 r hr0 hr1 hr2 hrstep i (k + 3) (by omega) hi' heq

end OMA.R_oeis_a358354_R1
