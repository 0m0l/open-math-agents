import OMAStatements.S_oeis_a257340
import Mathlib

-- Reduction oeis-a257340.R2 of A257340: Arrange numbers in a single clockwise spiral so that each number is relatively prime to its four (N,S,E,W) neighbors.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# What is proved here, and what is left

* Geometry of the spiral (proved below): cell `n` sits on ring `k = max |x| |y|`, and
  `(2k-1)^2 ≤ n < (2k+1)^2`. This follows from an explicit spiral index of a lattice point
  that increases by one along `nextPosition`. Hence all neighbours of a late cell are late
  (`late_neighbours`).
* Every prime power `p ^ k` appears in every greedy spiral (proved below, `prime_pow_appears`).
  Suppose `p ^ k` never appears. If infinitely many terms are multiples of `p`, then at each
  such cell every placed neighbour is coprime to the term, hence to `p`, so `p ^ k` is eligible
  there and the greedy term is `≤ p ^ k`. If only finitely many terms are multiples of `p`,
  then at every late cell all placed neighbours are late, hence coprime to `p`, and the same
  bound holds. Either way infinitely many distinct terms are `≤ p ^ k`, which contradicts
  injectivity.
* `H1`: the greedy spiral exists. A prime larger than all earlier terms is always eligible.
  (A proof is ready; it is filed as the step once this file is accepted.)
* `H2`: the open core, for values that are not prime powers only: such a `v > 1` has
  infinitely many cells whose placed neighbours are all coprime to `v`. At such a cell `v` is
  eligible unless it was used, so a missing `v` would give infinitely many terms `≤ v`.
-/

namespace OMA.R_oeis_a257340_R2

open OMA.S_oeis_a257340

section geometry

variable (F : ℤ → ℤ → ℤ → ℤ)
  (hF : ∀ x y k : ℤ, F x y k =
    if k = 0 then 0
    else if x = k ∧ y < k then (2 * k - 1) ^ 2 + (k - 1 - y)
    else if y = -k ∧ x < k then (2 * k - 1) ^ 2 + 2 * k + (k - 1 - x)
    else if x = -k ∧ -k < y then (2 * k - 1) ^ 2 + 4 * k + (y + k - 1)
    else (2 * k - 1) ^ 2 + 6 * k + (x + k - 1))

private lemma ring_eq (x y : ℤ) : max |x| |y| = max (max x (-x)) (max y (-y)) := by
  simp only [abs_eq_max_neg]

include hF in
private lemma step_same (x y x' y' k : ℤ) (hk : max (max x (-x)) (max y (-y)) = k)
    (h : (0 < x ∧ -x < y ∧ y < x ∧ x' = x ∧ y' = y - 1) ∨
      (¬(0 < x ∧ -x < y ∧ y < x) ∧ y < 0 ∧ y < x ∧ x ≤ -y ∧ x' = x - 1 ∧ y' = y) ∨
      (¬(0 < x ∧ -x < y ∧ y < x) ∧ ¬(y < 0 ∧ y < x ∧ x ≤ -y) ∧
        x < 0 ∧ x ≤ y ∧ y < -x ∧ x' = x ∧ y' = y + 1) ∨
      (¬(0 < x ∧ -x < y ∧ y < x) ∧ ¬(y < 0 ∧ y < x ∧ x ≤ -y) ∧
        ¬(x < 0 ∧ x ≤ y ∧ y < -x) ∧ ¬(x = k ∧ y = k) ∧ x' = x + 1 ∧ y' = y)) :
    F x' y' k = F x y k + 1 := by
  have ha : x ≤ k := by omega
  have hb : -x ≤ k := by omega
  have hc' : y ≤ k := by omega
  have hd : -y ≤ k := by omega
  have he : x = k ∨ -x = k ∨ y = k ∨ -y = k := by omega
  clear hk
  rcases h with ⟨h1, h2, h3, rfl, rfl⟩ | ⟨h0, h1, h2, h3, rfl, rfl⟩ |
      ⟨h0, h0', h1, h2, h3, rfl, rfl⟩ | ⟨h0, h0', h0'', hc, rfl, rfl⟩
  all_goals
    rw [hF, hF]
    generalize (2 * k - 1) ^ 2 = S
    split_ifs <;> omega

include hF in
private lemma step (x y : ℤ) :
    F (nextPosition x y).1 (nextPosition x y).2
        (max |(nextPosition x y).1| |(nextPosition x y).2|) = F x y (max |x| |y|) + 1 := by
  rw [ring_eq x y, ring_eq]
  generalize hK : max (max x (-x)) (max y (-y)) = k
  by_cases h1 : 0 < x ∧ -x < y ∧ y < x
  · rw [nextPosition, if_pos h1]
    have hk' : max (max x (-x)) (max (y - 1) (-(y - 1))) = k := by omega
    simp only
    rw [hk']
    exact step_same F hF x y _ _ k hK (Or.inl ⟨h1.1, h1.2.1, h1.2.2, rfl, rfl⟩)
  by_cases h2 : y < 0 ∧ y < x ∧ x ≤ -y
  · rw [nextPosition, if_neg h1, if_pos h2]
    have hk' : max (max (x - 1) (-(x - 1))) (max y (-y)) = k := by omega
    simp only
    rw [hk']
    exact step_same F hF x y _ _ k hK (Or.inr (Or.inl ⟨h1, h2.1, h2.2.1, h2.2.2, rfl, rfl⟩))
  by_cases h3 : x < 0 ∧ x ≤ y ∧ y < -x
  · rw [nextPosition, if_neg h1, if_neg h2, if_pos h3]
    have hk' : max (max x (-x)) (max (y + 1) (-(y + 1))) = k := by omega
    simp only
    rw [hk']
    exact step_same F hF x y _ _ k hK
      (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3.1, h3.2.1, h3.2.2, rfl, rfl⟩)))
  · rw [nextPosition, if_neg h1, if_neg h2, if_neg h3]
    simp only
    by_cases hc : x = k ∧ y = k
    · have hk' : max (max (x + 1) (-(x + 1))) (max y (-y)) = k + 1 := by omega
      rw [hk']
      have hsq : (2 * (k + 1) - 1) ^ 2 = (2 * k - 1) ^ 2 + 8 * k := by ring
      obtain ⟨hxk, hyk⟩ := hc
      by_cases hx0 : k = 0
      · subst hx0; subst hxk; subst hyk; simp [hF]
      rw [hF, hF, hsq]
      have hkpos : 0 < k := by omega
      clear hK hk'
      generalize (2 * k - 1) ^ 2 = S
      split_ifs <;> omega
    · have hk' : max (max (x + 1) (-(x + 1))) (max y (-y)) = k := by omega
      rw [hk']
      exact step_same F hF x y _ _ k hK
        (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hc, rfl, rfl⟩)))

include hF in
private lemma index_position (n : ℕ) :
    F (position n).1 (position n).2 (max |(position n).1| |(position n).2|) = n := by
  induction n with
  | zero => simp [position, hF]
  | succ n ih =>
    simp only [position]
    rw [step F hF, ih]
    push_cast; ring

include hF in
private lemma index_bounds (x y : ℤ) :
    F x y (max |x| |y|) < (2 * max |x| |y| + 1) ^ 2 ∧
      (1 ≤ max |x| |y| → (2 * max |x| |y| - 1) ^ 2 ≤ F x y (max |x| |y|)) := by
  rw [ring_eq]
  generalize hK : max (max x (-x)) (max y (-y)) = k
  have ha : x ≤ k := by omega
  have hb : -x ≤ k := by omega
  have hc' : y ≤ k := by omega
  have hd : -y ≤ k := by omega
  have hk0 : 0 ≤ k := by omega
  clear hK
  have hsq : (2 * k + 1) ^ 2 = (2 * k - 1) ^ 2 + 8 * k := by ring
  rw [hF, hsq]
  by_cases h0 : k = 0
  · subst h0; simp
  have hS : 0 ≤ (2 * k - 1) ^ 2 := sq_nonneg _
  generalize (2 * k - 1) ^ 2 = S at *
  split_ifs <;> omega

private lemma adj_ring {u v : ℤ × ℤ} (h : Adjacent u v) :
    max |u.1| |u.2| ≤ max |v.1| |v.2| + 1 := by
  unfold Adjacent at h
  rw [ring_eq, ring_eq]
  omega

include hF in
private lemma late_aux (M : ℕ) : ∃ N : ℕ, ∀ n j : ℕ, N ≤ n →
    Adjacent (position j) (position n) → M ≤ j := by
  refine ⟨(2 * M + 5) ^ 2, fun n j hn hadj => ?_⟩
  have hn' := index_bounds F hF (position n).1 (position n).2
  have hj' := index_bounds F hF (position j).1 (position j).2
  rw [index_position F hF] at hn' hj'
  have hr : max |(position n).1| |(position n).2| ≤
      max |(position j).1| |(position j).2| + 1 := by
    apply adj_ring
    unfold Adjacent at hadj ⊢
    omega
  have hkn0 : 0 ≤ max |(position n).1| |(position n).2| := le_max_of_le_left (abs_nonneg _)
  generalize max |(position n).1| |(position n).2| = kn at *
  generalize max |(position j).1| |(position j).2| = kj at *
  have hnZ : ((2 * M + 5) ^ 2 : ℤ) ≤ n := by exact_mod_cast hn
  have hkn : (M : ℤ) + 2 ≤ kn := by
    by_contra hcon
    push Not at hcon
    have h1 : 2 * kn + 1 ≤ 2 * (M : ℤ) + 3 := by omega
    have h2 : (2 * kn + 1) ^ 2 ≤ (2 * (M : ℤ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by omega) h1 2
    nlinarith [hn'.1]
  have hkj : 1 ≤ kj := by omega
  have := hj'.2 hkj
  have : (M : ℤ) ≤ j := by nlinarith
  exact_mod_cast this

end geometry

/-- All neighbours of a late cell are late. -/
theorem late_neighbours (M : ℕ) : ∃ N : ℕ, ∀ n j : ℕ, N ≤ n →
    Adjacent (position j) (position n) → M ≤ j := by
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℤ → ℤ → ℤ, ∀ x y k : ℤ, F x y k =
      if k = 0 then 0
      else if x = k ∧ y < k then (2 * k - 1) ^ 2 + (k - 1 - y)
      else if y = -k ∧ x < k then (2 * k - 1) ^ 2 + 2 * k + (k - 1 - x)
      else if x = -k ∧ -k < y then (2 * k - 1) ^ 2 + 4 * k + (y + k - 1)
      else (2 * k - 1) ^ 2 + 6 * k + (x + k - 1) := ⟨_, fun _ _ _ => rfl⟩
  exact late_aux F hF M

/-- A greedy spiral is injective. -/
theorem greedy_injective (a : ℕ → ℕ)
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) : Function.Injective a := by
  intro i j hij
  by_contra hij'
  rcases Nat.lt_or_gt_of_ne hij' with h | h
  · exact (hg j (by omega)).1.2.1 i h hij
  · exact (hg i (by omega)).1.2.1 j h hij.symm

/-- A value that never appears bounds the terms at all cells where it is eligible, so there
are only finitely many such cells. -/
theorem missing_bound (a : ℕ → ℕ)
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) (v : ℕ) (hv : 0 < v)
    (hne : ∀ n, a n ≠ v) (T : Set ℕ) (hT : T.Infinite)
    (hfree : ∀ n ∈ T, 0 < n ∧ ∀ j < n, Adjacent (position j) (position n) →
      Nat.Coprime v (a j)) : False := by
  have hle : ∀ n ∈ T, a n ≤ v := fun n hn =>
    (hg n (hfree n hn).1).2 ⟨hv, fun j _ h => hne j h, (hfree n hn).2⟩
  have himg : (a '' T).Infinite := hT.image (greedy_injective a hg).injOn
  exact himg ((Set.finite_Iic v).subset (by
    rintro _ ⟨n, hn, rfl⟩; exact hle n hn))

/-- Every prime power appears in every greedy spiral. -/
theorem prime_pow_appears (a : ℕ → ℕ) (ha0 : a 0 = 1)
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (p k : ℕ) (hp : p.Prime) : ∃ n : ℕ, a n = p ^ k := by
  by_contra hne
  push Not at hne
  have cop : ∀ j, ¬ p ∣ a j → Nat.Coprime (p ^ k) (a j) := fun j h =>
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  by_cases hS : {n : ℕ | p ∣ a n}.Infinite
  · refine missing_bound a hg (p ^ k) (pow_pos hp.pos k) hne _ hS (fun n hn => ?_)
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp only [Set.mem_ofPred_eq, ha0] at hn
        exact absurd (Nat.le_of_dvd one_pos hn) (by have := hp.two_le; omega)
      · exact h
    refine ⟨hn0, fun j hj hadj => cop j (fun hdvd => ?_)⟩
    have hcop := (hg n hn0).1.2.2 j hj hadj
    have : p ∣ Nat.gcd (a n) (a j) := Nat.dvd_gcd hn hdvd
    rw [hcop] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · have hfin : {n : ℕ | p ∣ a n}.Finite := Set.not_infinite.mp hS
    obtain ⟨M, hM⟩ := hfin.bddAbove
    obtain ⟨N, hN⟩ := late_neighbours (M + 1)
    refine missing_bound a hg (p ^ k) (pow_pos hp.pos k) hne (Set.Ici (N + 1))
      (Set.Ici_infinite _) (fun n hn => ?_)
    simp only [Set.mem_Ici] at hn
    refine ⟨by omega, fun j hj hadj => cop j (fun hdvd => ?_)⟩
    have h1 := hN n j (by omega) hadj
    have h2 := hM hdvd
    omega

/-- The greedy spiral exists: `a 0 = 1` and every later term is the least eligible value. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)

/-- The open core, for values that are not prime powers: in every greedy spiral, such a
`v > 1` has arbitrarily late cells all of whose placed neighbours are coprime to `v`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, 1 < v → ¬ IsPrimePow v → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257340.main := by
  intro h1 h2
  obtain ⟨a, ha0, hg⟩ := h1
  refine ⟨a, ha0, hg, fun v hv => ?_⟩
  by_cases hv1 : v = 1
  · exact ⟨0, by rw [ha0, hv1]⟩
  by_cases hpp : IsPrimePow v
  · obtain ⟨p, k, hp, _, rfl⟩ := hpp
    exact prime_pow_appears a ha0 hg p k (Nat.prime_iff.mpr hp)
  by_contra hne
  push Not at hne
  have hcore := h2 a ha0 hg v (by omega) hpp
  refine missing_bound a hg v hv hne
    {n | 0 < n ∧ ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)}
    (Set.infinite_of_forall_exists_gt (fun m => ?_)) (fun n hn => hn)
  obtain ⟨n, hn, hfree⟩ := hcore (m + 1)
  exact ⟨n, ⟨by omega, hfree⟩, by omega⟩

end OMA.R_oeis_a257340_R2
