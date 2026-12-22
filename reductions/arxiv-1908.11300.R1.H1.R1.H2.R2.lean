import OMAReductions.R_arxiv_1908_11300_R1_H1_R1

-- Reduction arxiv-1908.11300.R1.H1.R1.H2.R2 of step arxiv-1908.11300.R1.H1.R1.H2
-- Credit: @lettucrisp

/-!
# Odd circuits with pairwise distinct lengths: nested layers

The step asks for a graceful difference labeling (gdl) of every union of at least three odd
circuits with one of length at least `5`, the case left open by Hertz and Picouleau
(arXiv:1908.11300). This reduction proves it whenever the lengths are pairwise distinct,
and leaves the lists with a repeated length:

* `H1`: a repeated length, every circuit of length at least `5`;
* `H2`: a repeated length, with a triangle and a circuit of length at least `5`.

## The construction

Sort the lengths. The longest circuit `C_{2m+1}` is the core: position `j` gets `j/2` for
even `j` and `2m - j/2` for odd `j` (for odd `m` the three high labels at `j/2 = t, t+1, t+2`,
`t = (m-5)/2`, are permuted to `2m-t-1, 2m-t-2, 2m-t`). Then every shorter circuit
`C_{2m+1}` is wrapped around the current labeling of size `S` (`layer`): its even positions
take the low labels `0, …, m`, its odd positions the high labels `2m+S, 2m+S-1, …`, and the
old labels move up by `m+1`. Every new arc between a low and a high label has a difference of
magnitude between `S+1` and `S+2m`, beyond all old differences, with one sign per magnitude.
The only small new difference is the closing arc `m → 0`, equal to `-m`.

The invariant: the differences are distinct, and two differences `d, -d` occur only for
`|d| ≥ T`, where `T` is the half-length of the last circuit added. Since the lengths decrease
outwards, `m < T`, so at most one of `±m` is taken; if `-m` is, the whole labeling is first
reflected (`x ↦ S-1-x`, `reflect`), which negates every difference. The new pair `±m` is
allowed for the next, shorter, layer. Lists whose longest circuit is shorter than `9` are
`C₃ + C₅ + C₇` up to order, done by a table.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R2

open OMA.S_arxiv_1908_11300

/-- A repeated length, all circuits odd of length at least `5`. -/
def H1 : Prop := ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 5 ≤ k ∧ k % 2 = 1) → ¬ ks.Nodup →
    HasGDL ks

/-- A repeated length, with a triangle and a circuit of length at least `5`. -/
def H2 : Prop := ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) → 3 ∈ ks →
    (∃ k ∈ ks, 5 ≤ k) → ¬ ks.Nodup → HasGDL ks

section

/-- The labels of a new layer circuit `C_{2m+1}` around an inner block of size `S`:
even positions get the low labels `0, 1, …, m`, odd positions the high labels
`2m+S, 2m+S-1, …`. -/
theorem layer_dif (m S j : ℕ) (hj : j < 2 * m + 1) :
    (((if ((j + 1) % (2 * m + 1)) % 2 = 0 then ((j + 1) % (2 * m + 1)) / 2
        else 2 * m + S - ((j + 1) % (2 * m + 1)) / 2 : ℕ) : ℤ) -
      ((if j % 2 = 0 then j / 2 else 2 * m + S - j / 2 : ℕ) : ℤ)) =
      if j = 2 * m then -(m : ℤ) else if j % 2 = 0 then (2 * m + S - j : ℤ) else (j : ℤ) - 2 * m - S := by
  rcases Nat.lt_or_ge j (2 * m) with h | h
  · rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 * m + 1)]
    split_ifs <;> omega
  · have hj2 : j = 2 * m := by omega
    subst hj2
    rw [Nat.mod_self]
    split_ifs <;> omega

theorem layer (ks : List ℕ) (T m : ℕ) (L : ℕ → ℕ → ℕ)
    (hlt : ∀ i j, i < ks.length → j < ks.getD i 0 → L i j < ks.sum)
    (hinj : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      L i j = L i' j' → i = i' ∧ j = j')
    (hdinj : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j = (L i' ((j' + 1) % ks.getD i' 0) : ℤ) - L i' j' →
      i = i' ∧ j = j')
    (hopp : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j + ((L i' ((j' + 1) % ks.getD i' 0) : ℤ) - L i' j') = 0 →
      (T : ℤ) ≤ (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j ∨
        (T : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % ks.getD i 0))
    (hm : 1 ≤ m) (hmT : m < T) (hpar : m ≤ ks.sum ∨ (m + ks.sum) % 2 = 0)
    (hfree : ∀ i j, i < ks.length → j < ks.getD i 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j ≠ -(m : ℤ)) :
    ∃ L' : ℕ → ℕ → ℕ,
      (∀ i j, i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 →
        L' i j < ((2 * m + 1) :: ks).sum) ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 →
        i' < ((2 * m + 1) :: ks).length → j' < ((2 * m + 1) :: ks).getD i' 0 →
        L' i j = L' i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 →
        i' < ((2 * m + 1) :: ks).length → j' < ((2 * m + 1) :: ks).getD i' 0 →
        (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j =
          (L' i' ((j' + 1) % ((2 * m + 1) :: ks).getD i' 0) : ℤ) - L' i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 →
        i' < ((2 * m + 1) :: ks).length → j' < ((2 * m + 1) :: ks).getD i' 0 →
        (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j +
          ((L' i' ((j' + 1) % ((2 * m + 1) :: ks).getD i' 0) : ℤ) - L' i' j') = 0 →
        (m : ℤ) ≤ (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j ∨
          (m : ℤ) ≤ (L' i j : ℤ) - L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0)) := by
  set S := ks.sum with hS
  -- old differences are smaller than `S` in magnitude
  have hsmall : ∀ i j, i < ks.length → j < ks.getD i 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j < S ∧
        -(S : ℤ) < (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j := by
    intro i j hi hj
    have h1 := hlt i j hi hj
    have h2 := hlt i ((j + 1) % ks.getD i 0) hi (Nat.mod_lt _ (by omega))
    omega
  refine ⟨fun i j => if i = 0 then (if j % 2 = 0 then j / 2 else 2 * m + S - j / 2)
      else L (i - 1) j + m + 1, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rcases i with _ | i
    · simp only [List.getD_cons_zero] at hj
      simp only [List.sum_cons, if_true]
      split_ifs <;> omega
    · simp only [List.length_cons, List.getD_cons_succ] at hi hj
      simp only [List.sum_cons, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      have := hlt i j (by omega) hj
      omega
  · intro i j i' j' hi hj hi' hj' e
    rcases i with _ | i <;> rcases i' with _ | i'
    · simp only [List.getD_cons_zero, if_true] at hj hj' e
      split_ifs at e <;> omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hj hi' hj' e
      have := hlt i' j' (by omega) hj'
      split_ifs at e <;> omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hi hj hj' e
      have := hlt i j (by omega) hj
      split_ifs at e <;> omega
    · simp only [List.length_cons, List.getD_cons_succ, Nat.add_one_ne_zero, if_false,
        Nat.add_sub_cancel] at hi hj hi' hj' e
      have := hinj i j i' j' (by omega) hj (by omega) hj' (by omega)
      omega
  · intro i j i' j' hi hj hi' hj' e
    rcases i with _ | i <;> rcases i' with _ | i'
    · simp only [List.getD_cons_zero, if_true] at hj hj' e
      rw [layer_dif m S j hj, layer_dif m S j' hj'] at e
      split_ifs at e <;> omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hj hi' hj' e
      rw [layer_dif m S j hj] at e
      have h1 := hsmall i' j' (by omega) hj'
      have h2 := hfree i' j' (by omega) hj'
      push_cast at e
      split_ifs at e <;> omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hi hj hj' e
      rw [layer_dif m S j' hj'] at e
      have h1 := hsmall i j (by omega) hj
      have h2 := hfree i j (by omega) hj
      push_cast at e
      split_ifs at e <;> omega
    · simp only [List.length_cons, List.getD_cons_succ, Nat.add_one_ne_zero, if_false,
        Nat.add_sub_cancel] at hi hj hi' hj' e
      push_cast at e
      have := hdinj i j i' j' (by omega) hj (by omega) hj' (by omega)
      omega
  · intro i j i' j' hi hj hi' hj' e
    rcases i with _ | i <;> rcases i' with _ | i'
    · simp only [List.getD_cons_zero, if_true] at hj hj' e ⊢
      have hD := layer_dif m S j hj
      rw [layer_dif m S j hj, layer_dif m S j' hj'] at e
      split_ifs at e hD ⊢ <;> omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hj hi' hj' e ⊢
      have hD := layer_dif m S j hj
      rw [layer_dif m S j hj] at e
      have h1 := hsmall i' j' (by omega) hj'
      push_cast at e
      split_ifs at e hD ⊢ <;> omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hi hj hj' e ⊢
      rw [layer_dif m S j' hj'] at e
      have h1 := hsmall i j (by omega) hj
      push_cast at e ⊢
      split_ifs at e <;> omega
    · simp only [List.length_cons, List.getD_cons_succ, Nat.add_one_ne_zero, if_false,
        Nat.add_sub_cancel] at hi hj hi' hj' e ⊢
      push_cast at e ⊢
      have := hopp i j i' j' (by omega) hj (by omega) hj' (by omega)
      omega

/-- Reflecting all labels `x ↦ S - 1 - x` negates every difference and keeps the invariant. -/
theorem reflect (ks : List ℕ) (T : ℕ) (L : ℕ → ℕ → ℕ)
    (hlt : ∀ i j, i < ks.length → j < ks.getD i 0 → L i j < ks.sum)
    (hinj : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      L i j = L i' j' → i = i' ∧ j = j')
    (hdinj : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j = (L i' ((j' + 1) % ks.getD i' 0) : ℤ) - L i' j' →
      i = i' ∧ j = j')
    (hopp : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j + ((L i' ((j' + 1) % ks.getD i' 0) : ℤ) - L i' j') = 0 →
      (T : ℤ) ≤ (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j ∨
        (T : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % ks.getD i 0)) :
    let L' : ℕ → ℕ → ℕ := fun i j => ks.sum - 1 - L i j
    (∀ i j, i < ks.length → j < ks.getD i 0 → L' i j < ks.sum) ∧
    (∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      L' i j = L' i' j' → i = i' ∧ j = j') ∧
    (∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      (L' i ((j + 1) % ks.getD i 0) : ℤ) - L' i j = (L' i' ((j' + 1) % ks.getD i' 0) : ℤ) - L' i' j' →
      i = i' ∧ j = j') ∧
    (∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      (L' i ((j + 1) % ks.getD i 0) : ℤ) - L' i j + ((L' i' ((j' + 1) % ks.getD i' 0) : ℤ) - L' i' j') = 0 →
      (T : ℤ) ≤ (L' i ((j + 1) % ks.getD i 0) : ℤ) - L' i j ∨
        (T : ℤ) ≤ (L' i j : ℤ) - L' i ((j + 1) % ks.getD i 0)) ∧
    (∀ i j, i < ks.length → j < ks.getD i 0 →
      (L' i ((j + 1) % ks.getD i 0) : ℤ) - L' i j =
        -((L i ((j + 1) % ks.getD i 0) : ℤ) - L i j)) := by
  intro L'
  have hn : ∀ i j, i < ks.length → j < ks.getD i 0 → (j + 1) % ks.getD i 0 < ks.getD i 0 :=
    fun i j _ hj => Nat.mod_lt _ (by omega)
  have hd : ∀ i j, i < ks.length → j < ks.getD i 0 →
      (L' i ((j + 1) % ks.getD i 0) : ℤ) - L' i j =
        -((L i ((j + 1) % ks.getD i 0) : ℤ) - L i j) := by
    intro i j hi hj
    have h1 := hlt i j hi hj
    have h2 := hlt i _ hi (hn i j hi hj)
    simp only [L']
    omega
  refine ⟨fun i j hi hj => ?_, fun i j i' j' hi hj hi' hj' e => ?_,
    fun i j i' j' hi hj hi' hj' e => ?_, fun i j i' j' hi hj hi' hj' e => ?_, hd⟩
  · have := hlt i j hi hj; simp only [L']; omega
  · have h1 := hlt i j hi hj; have h2 := hlt i' j' hi' hj'
    simp only [L'] at e
    exact hinj i j i' j' hi hj hi' hj' (by omega)
  · rw [hd i j hi hj, hd i' j' hi' hj'] at e
    exact hdinj i j i' j' hi hj hi' hj' (by omega)
  · rw [hd i j hi hj, hd i' j' hi' hj'] at e
    have := hopp i j i' j' hi hj hi' hj' (by omega)
    have h3 := hd i j hi hj
    omega

set_option maxHeartbeats 1000000 in
/-- The high label of the odd core at odd position `2i+1`: `2m - i`, except in the
window `i ∈ {t, t+1, t+2}` with `t = (m-5)/2`, where it is `2m-t-1, 2m-t-2, 2m-t`. -/
theorem core_odd (m : ℕ) (hm : 5 ≤ m) (hodd : m % 2 = 1) :
    let L : ℕ → ℕ → ℕ := fun _ j => if j % 2 = 0 then j / 2 else
      (if j / 2 = (m - 5) / 2 then 2 * m - (m - 5) / 2 - 1
       else if j / 2 = (m - 5) / 2 + 1 then 2 * m - (m - 5) / 2 - 2
       else if j / 2 = (m - 5) / 2 + 2 then 2 * m - (m - 5) / 2
       else 2 * m - j / 2)
    (∀ i j, i < [2 * m + 1].length → j < [2 * m + 1].getD i 0 → L i j < [2 * m + 1].sum) ∧
    (∀ i j i' j', i < [2 * m + 1].length → j < [2 * m + 1].getD i 0 →
      i' < [2 * m + 1].length → j' < [2 * m + 1].getD i' 0 →
      L i j = L i' j' → i = i' ∧ j = j') ∧
    (∀ i j i' j', i < [2 * m + 1].length → j < [2 * m + 1].getD i 0 →
      i' < [2 * m + 1].length → j' < [2 * m + 1].getD i' 0 →
      (L i ((j + 1) % [2 * m + 1].getD i 0) : ℤ) - L i j =
        (L i' ((j' + 1) % [2 * m + 1].getD i' 0) : ℤ) - L i' j' → i = i' ∧ j = j') ∧
    (∀ i j i' j', i < [2 * m + 1].length → j < [2 * m + 1].getD i 0 →
      i' < [2 * m + 1].length → j' < [2 * m + 1].getD i' 0 →
      (L i ((j + 1) % [2 * m + 1].getD i 0) : ℤ) - L i j +
        ((L i' ((j' + 1) % [2 * m + 1].getD i' 0) : ℤ) - L i' j') = 0 →
      (m : ℤ) ≤ (L i ((j + 1) % [2 * m + 1].getD i 0) : ℤ) - L i j ∨
        (m : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % [2 * m + 1].getD i 0)) := by
  intro L
  have hlen : [2 * m + 1].length = 1 := rfl
  have hget : ∀ i, i < 1 → [2 * m + 1].getD i 0 = 2 * m + 1 := by
    intro i hi; obtain rfl : i = 0 := by omega
    rfl
  have hsum : [2 * m + 1].sum = 2 * m + 1 := by simp
  have hnext : ∀ j, j < 2 * m + 1 → (j + 1) % (2 * m + 1) = if j = 2 * m then 0 else j + 1 := by
    intro j hj
    split_ifs with h
    · subst h; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  -- the difference at position `j`, as an explicit integer
  have hdif : ∀ j, j < 2 * m + 1 →
      (L 0 ((j + 1) % (2 * m + 1)) : ℤ) - L 0 j =
        if j = 2 * m then -(m : ℤ)
        else if j % 2 = 0 then
          (if j / 2 = (m - 5) / 2 then (m : ℤ) + 4
           else if j / 2 = (m - 5) / 2 + 1 then (m : ℤ) + 2
           else if j / 2 = (m - 5) / 2 + 2 then (m : ℤ) + 3
           else 2 * (m : ℤ) - j)
        else
          (if j / 2 = (m - 5) / 2 then -((m : ℤ) + 3)
           else if j / 2 = (m - 5) / 2 + 1 then -((m : ℤ) + 1)
           else if j / 2 = (m - 5) / 2 + 2 then -((m : ℤ) + 2)
           else (j : ℤ) - 2 * m) := by
    intro j hj
    rw [hnext j hj]
    dsimp only [L]
    by_cases h2 : j = 2 * m
    · subst h2
      simp only [if_true]
      split_ifs <;> omega
    · rw [if_neg h2, if_neg h2]
      split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [hlen] at hi; rw [hget i hi] at hj; rw [hsum]
    simp only [L]; split_ifs <;> omega
  · intro i j i' j' hi hj hi' hj' e
    rw [hlen] at hi hi'; rw [hget i hi] at hj; rw [hget i' hi'] at hj'
    simp only [L] at e
    refine ⟨by omega, ?_⟩
    split_ifs at e <;> omega
  · intro i j i' j' hi hj hi' hj' e
    rw [hlen] at hi hi'; rw [hget i hi] at hj e; rw [hget i' hi'] at hj' e
    obtain rfl : i = 0 := by omega
    obtain rfl : i' = 0 := by omega
    rw [hdif j hj, hdif j' hj'] at e
    refine ⟨rfl, ?_⟩
    split_ifs at e <;> omega
  · intro i j i' j' hi hj hi' hj' e
    rw [hlen] at hi hi'; rw [hget i hi] at hj e ⊢; rw [hget i' hi'] at hj' e
    obtain rfl : i = 0 := by omega
    obtain rfl : i' = 0 := by omega
    have hD := hdif j hj
    rw [hdif j hj, hdif j' hj'] at e
    have hneg : (L 0 j : ℤ) - L 0 ((j + 1) % (2 * m + 1)) =
        -((L 0 ((j + 1) % (2 * m + 1)) : ℤ) - L 0 j) := by ring
    rw [hneg, hD]
    split_ifs at e ⊢ <;> omega

/-- One step: wrap `C_{2m+1}` around a labelling whose opposite differences have
magnitude `≥ T > m`, reflecting the labelling first if `-m` is already a difference. -/
theorem step (ks : List ℕ) (T m : ℕ) (L : ℕ → ℕ → ℕ)
    (hlt : ∀ i j, i < ks.length → j < ks.getD i 0 → L i j < ks.sum)
    (hinj : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      L i j = L i' j' → i = i' ∧ j = j')
    (hdinj : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j = (L i' ((j' + 1) % ks.getD i' 0) : ℤ) - L i' j' →
      i = i' ∧ j = j')
    (hopp : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j + ((L i' ((j' + 1) % ks.getD i' 0) : ℤ) - L i' j') = 0 →
      (T : ℤ) ≤ (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j ∨
        (T : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % ks.getD i 0))
    (hm : 1 ≤ m) (hmT : m < T) (hmS : m ≤ ks.sum) :
    ∃ L' : ℕ → ℕ → ℕ,
      (∀ i j, i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 →
        L' i j < ((2 * m + 1) :: ks).sum) ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 →
        i' < ((2 * m + 1) :: ks).length → j' < ((2 * m + 1) :: ks).getD i' 0 →
        L' i j = L' i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 →
        i' < ((2 * m + 1) :: ks).length → j' < ((2 * m + 1) :: ks).getD i' 0 →
        (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j =
          (L' i' ((j' + 1) % ((2 * m + 1) :: ks).getD i' 0) : ℤ) - L' i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 →
        i' < ((2 * m + 1) :: ks).length → j' < ((2 * m + 1) :: ks).getD i' 0 →
        (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j +
          ((L' i' ((j' + 1) % ((2 * m + 1) :: ks).getD i' 0) : ℤ) - L' i' j') = 0 →
        (m : ℤ) ≤ (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j ∨
          (m : ℤ) ≤ (L' i j : ℤ) - L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0)) := by
  by_cases hf : ∀ i j, i < ks.length → j < ks.getD i 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j ≠ -(m : ℤ)
  · exact layer ks T m L hlt hinj hdinj hopp hm hmT (Or.inl hmS) hf
  · push Not at hf
    obtain ⟨i₀, j₀, hi₀, hj₀, he₀⟩ := hf
    obtain ⟨r1, r2, r3, r4, r5⟩ := reflect ks T L hlt hinj hdinj hopp
    refine layer ks T m _ r1 r2 r3 r4 hm hmT (Or.inl hmS) ?_
    intro i j hi hj e
    rw [r5 i j hi hj] at e
    have := hopp i j i₀ j₀ hi hj hi₀ hj₀ (by omega)
    omega

/-- Build the labelling of `l ++ [top]` for an increasing list `l` of odd lengths below
`top`, from the core `C_top` outwards. -/
theorem build (top : ℕ) (htop : 9 ≤ top) (hto : top % 2 = 1) :
    ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ k ∈ l, 3 ≤ k ∧ k % 2 = 1 ∧ k < top) →
    ∃ L : ℕ → ℕ → ℕ,
      (∀ i j, i < (l ++ [top]).length → j < (l ++ [top]).getD i 0 → L i j < (l ++ [top]).sum) ∧
      (∀ i j i' j', i < (l ++ [top]).length → j < (l ++ [top]).getD i 0 →
        i' < (l ++ [top]).length → j' < (l ++ [top]).getD i' 0 →
        L i j = L i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < (l ++ [top]).length → j < (l ++ [top]).getD i 0 →
        i' < (l ++ [top]).length → j' < (l ++ [top]).getD i' 0 →
        (L i ((j + 1) % (l ++ [top]).getD i 0) : ℤ) - L i j =
          (L i' ((j' + 1) % (l ++ [top]).getD i' 0) : ℤ) - L i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < (l ++ [top]).length → j < (l ++ [top]).getD i 0 →
        i' < (l ++ [top]).length → j' < (l ++ [top]).getD i' 0 →
        (L i ((j + 1) % (l ++ [top]).getD i 0) : ℤ) - L i j +
          ((L i' ((j' + 1) % (l ++ [top]).getD i' 0) : ℤ) - L i' j') = 0 →
        ((((l ++ [top]).headD 0 - 1) / 2 : ℕ) : ℤ) ≤ (L i ((j + 1) % (l ++ [top]).getD i 0) : ℤ) - L i j ∨
          ((((l ++ [top]).headD 0 - 1) / 2 : ℕ) : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % (l ++ [top]).getD i 0)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    obtain ⟨m, rfl⟩ : ∃ m, top = 2 * m + 1 := ⟨top / 2, by omega⟩
    simp only [List.nil_append, List.headD_cons]
    have hmm : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hmm]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- even `m`: the plain layer around the empty list
      have := layer [] (m + 1) m (fun _ _ => 0) (by simp) (by simp) (by simp) (by simp)
        (by omega) (by omega) (Or.inr (by simp; omega)) (by simp)
      simpa using this
    · exact ⟨_, core_odd m (by omega) (by omega)⟩
  | cons k l ih =>
    intro hpw hk
    rw [List.pairwise_cons] at hpw
    obtain ⟨hkl, hpw⟩ := hpw
    obtain ⟨L, h1, h2, h3, h4⟩ := ih hpw (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    obtain ⟨hk3, hk2, hkt⟩ := hk k List.mem_cons_self
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    -- the next inner length is odd and larger than `k`
    have hhead : (2 * m + 1) < (l ++ [top]).headD 0 ∧ (l ++ [top]).headD 0 % 2 = 1 := by
      cases l with
      | nil => simp only [List.nil_append, List.headD_cons]; omega
      | cons x xs =>
        simp only [List.cons_append, List.headD_cons]
        exact ⟨hkl x List.mem_cons_self, (hk x (List.mem_cons_of_mem _ List.mem_cons_self)).2.1⟩
    have hsum : top ≤ (l ++ [top]).sum := by simp
    have := step (l ++ [top]) (((l ++ [top]).headD 0 - 1) / 2) m L h1 h2 h3 h4
      (by omega) (by omega) (by omega)
    simpa only [List.cons_append, List.headD_cons, show (2 * m + 1 - 1) / 2 = m by omega] using this

theorem card_vert (ks : List ℕ) : Fintype.card (Vert ks) = ks.sum := by
  simp only [Vert, Fintype.card_sigma, Fintype.card_fin]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ]

theorem hasGDL_of_nat {ks : List ℕ} (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ)) :
    HasGDL ks := by
  let g : Vert ks → Fin (Fintype.card (Vert ks)) :=
    fun v => ⟨f v, by rw [card_vert]; exact hbound v⟩
  have hg : Function.Injective g := fun u v h => hinj (congrArg Fin.val h)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩
  exact ⟨Equiv.ofBijective g hbij, fun u v h => hdiff h⟩

theorem val_finRotate (m : ℕ) (x : Fin m) :
    ((finRotate m x : Fin m) : ℕ) = ((x : ℕ) + 1) % m := by
  cases m with
  | zero => exact x.elim0
  | succ m =>
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- A labelling `L i j` of position `j` of circuit `i` with the invariant gives a gdl. -/
theorem hasGDL_of_inv (ks : List ℕ) (L : ℕ → ℕ → ℕ)
    (hlt : ∀ i j, i < ks.length → j < ks.getD i 0 → L i j < ks.sum)
    (hinj : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      L i j = L i' j' → i = i' ∧ j = j')
    (hdinj : ∀ i j i' j', i < ks.length → j < ks.getD i 0 → i' < ks.length → j' < ks.getD i' 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j = (L i' ((j' + 1) % ks.getD i' 0) : ℤ) - L i' j' →
      i = i' ∧ j = j') :
    HasGDL ks := by
  have hg : ∀ v : Vert ks, ks.getD v.1 0 = ks[v.1] := fun v => List.getD_eq_getElem _ _ v.1.isLt
  have h1 : ∀ v : Vert ks, (v.1 : ℕ) < ks.length := fun v => v.1.isLt
  have h2 : ∀ v : Vert ks, (v.2 : ℕ) < ks.getD v.1 0 := fun v => by rw [hg]; exact v.2.isLt
  have hn : ∀ v : Vert ks,
      ((next v).1 : ℕ) = v.1 ∧ ((next v).2 : ℕ) = ((v.2 : ℕ) + 1) % ks.getD v.1 0 := fun v => by
    refine ⟨rfl, ?_⟩
    show ((finRotate _ v.2 : Fin _) : ℕ) = _
    rw [val_finRotate, hg]
  have hext : ∀ v w : Vert ks, (v.1 : ℕ) = w.1 → (v.2 : ℕ) = w.2 → v = w := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ e1 e2
    simp only at e1 e2
    subst e1; subst e2; rfl
  refine hasGDL_of_nat (fun v => L v.1 v.2) (fun v => hlt _ _ (h1 v) (h2 v))
    (fun v w e => ?_) (fun v w e => ?_)
  · obtain ⟨a, b⟩ := hinj _ _ _ _ (h1 v) (h2 v) (h1 w) (h2 w) e
    exact hext v w a b
  · simp only at e
    rw [(hn v).1, (hn v).2, (hn w).1, (hn w).2] at e
    obtain ⟨a, b⟩ := hdinj _ _ _ _ (h1 v) (h2 v) (h1 w) (h2 w) e
    exact hext v w a b

theorem perm_fin {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm), ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using he j
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro i
    rcases i with ⟨_ | _ | k, hk⟩
    · simp
    · simp
    · have hs : Equiv.swap (0 : Fin (x :: y :: l).length) 1 ⟨k + 1 + 1, hk⟩ = ⟨k + 1 + 1, hk⟩ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      simp only [hs]
      simp
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    exact ⟨e1.trans e2, fun i => (h1 i).trans (h2 (e1 i))⟩

/-- The invariant (first three parts) is preserved under reordering the circuits. -/
theorem inv_perm {l ks : List ℕ} (hp : l.Perm ks) (L : ℕ → ℕ → ℕ)
    (hlt : ∀ i j, i < l.length → j < l.getD i 0 → L i j < l.sum)
    (hinj : ∀ i j i' j', i < l.length → j < l.getD i 0 → i' < l.length → j' < l.getD i' 0 →
      L i j = L i' j' → i = i' ∧ j = j')
    (hdinj : ∀ i j i' j', i < l.length → j < l.getD i 0 → i' < l.length → j' < l.getD i' 0 →
      (L i ((j + 1) % l.getD i 0) : ℤ) - L i j = (L i' ((j' + 1) % l.getD i' 0) : ℤ) - L i' j' →
      i = i' ∧ j = j') :
    HasGDL ks := by
  obtain ⟨e, he⟩ := perm_fin hp
  have hlen : l.length = ks.length := hp.length_eq
  let σ : ℕ → ℕ := fun i => if h : i < ks.length then (e.symm ⟨i, h⟩ : ℕ) else 0
  have hσ : ∀ i, i < ks.length → σ i < l.length ∧ ks.getD i 0 = l.getD (σ i) 0 := by
    intro i hi
    simp only [σ, hi, dite_true]
    refine ⟨(e.symm ⟨i, hi⟩).isLt, ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (e.symm ⟨i, hi⟩).isLt]
    have := he (e.symm ⟨i, hi⟩)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  have hσinj : ∀ i i', i < ks.length → i' < ks.length → σ i = σ i' → i = i' := by
    intro i i' hi hi' h
    simp only [σ, hi, hi', dite_true] at h
    have := e.symm.injective (Fin.ext h)
    simpa using this
  refine hasGDL_of_inv ks (fun i j => L (σ i) j) (fun i j hi hj => ?_)
    (fun i j i' j' hi hj hi' hj' h => ?_) (fun i j i' j' hi hj hi' hj' h => ?_)
  · rw [← hp.sum_eq]
    obtain ⟨a, b⟩ := hσ i hi
    exact hlt _ _ a (b ▸ hj)
  · obtain ⟨a, b⟩ := hσ i hi
    obtain ⟨a', b'⟩ := hσ i' hi'
    obtain ⟨c, d⟩ := hinj _ _ _ _ a (b ▸ hj) a' (b' ▸ hj') h
    exact ⟨hσinj i i' hi hi' c, d⟩
  · obtain ⟨a, b⟩ := hσ i hi
    obtain ⟨a', b'⟩ := hσ i' hi'
    simp only [b, b'] at h
    obtain ⟨c, d⟩ := hdinj _ _ _ _ a (b ▸ hj) a' (b' ▸ hj') h
    exact ⟨hσinj i i' hi hi' c, d⟩

/-- Every union of odd circuits with pairwise distinct lengths, the largest at least `9`,
has a gdl. -/
theorem distinct (ks : List ℕ) (hnd : ks.Nodup) (hodd : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1)
    (h9 : ∃ k ∈ ks, 9 ≤ k) : HasGDL ks := by
  have hp : (ks.mergeSort (fun a b => decide (a ≤ b))).Perm ks := List.mergeSort_perm ks _
  have hs : (ks.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) ks
  have hnd' := hp.nodup_iff.mpr hnd
  have hlt : (ks.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· < ·) :=
    (hs.and hnd').imp (fun h => lt_of_le_of_ne h.1 h.2)
  rcases List.eq_nil_or_concat' (ks.mergeSort (fun a b => decide (a ≤ b))) with h0 | ⟨init, top, ht⟩
  · obtain ⟨k, hk, _⟩ := h9
    rw [h0] at hp
    exact absurd (hp.mem_iff.mpr hk) (by simp)
  · rw [ht] at hp hlt
    rw [List.pairwise_append] at hlt
    obtain ⟨hpw, _, hlast⟩ := hlt
    have htop := hodd top (hp.mem_iff.mp (by simp))
    have h9' : 9 ≤ top := by
      obtain ⟨k, hk, hk9⟩ := h9
      rcases List.mem_append.mp (hp.mem_iff.mpr hk) with h | h
      · have := hlast k h top (by simp); omega
      · simp at h; omega
    obtain ⟨L, h1, h2, h3, _⟩ := build top h9' htop.2 init hpw (fun k hk => by
      have := hodd k (hp.mem_iff.mp (List.mem_append_left _ hk))
      exact ⟨this.1, this.2, hlast k hk top (by simp)⟩)
    exact inv_perm hp L h1 h2 h3

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- `C₃ + C₅ + C₇`, from a table. -/
theorem t357 {ks : List ℕ} (hp : [3, 5, 7].Perm ks) : HasGDL ks := by
  have P1 : ∀ i < 3, ∀ j < [3, 5, 7].getD i 0,
      ([[3, 1, 8], [9, 10, 7, 0, 13], [12, 2, 14, 6, 11, 5, 4]].getD i []).getD j 0 < 15 := by
    decide
  have P2 : ∀ i < 3, ∀ j < [3, 5, 7].getD i 0, ∀ i' < 3, ∀ j' < [3, 5, 7].getD i' 0,
      ([[3, 1, 8], [9, 10, 7, 0, 13], [12, 2, 14, 6, 11, 5, 4]].getD i []).getD j 0 =
        ([[3, 1, 8], [9, 10, 7, 0, 13], [12, 2, 14, 6, 11, 5, 4]].getD i' []).getD j' 0 →
      i = i' ∧ j = j' := by
    decide
  have P3 : ∀ i < 3, ∀ j < [3, 5, 7].getD i 0, ∀ i' < 3, ∀ j' < [3, 5, 7].getD i' 0,
      ((([[3, 1, 8], [9, 10, 7, 0, 13], [12, 2, 14, 6, 11, 5, 4]].getD i []).getD
          ((j + 1) % [3, 5, 7].getD i 0) 0 : ℕ) : ℤ) -
        (([[3, 1, 8], [9, 10, 7, 0, 13], [12, 2, 14, 6, 11, 5, 4]].getD i []).getD j 0 : ℕ) =
      ((([[3, 1, 8], [9, 10, 7, 0, 13], [12, 2, 14, 6, 11, 5, 4]].getD i' []).getD
          ((j' + 1) % [3, 5, 7].getD i' 0) 0 : ℕ) : ℤ) -
        (([[3, 1, 8], [9, 10, 7, 0, 13], [12, 2, 14, 6, 11, 5, 4]].getD i' []).getD j' 0 : ℕ) →
      i = i' ∧ j = j' := by
    decide
  exact inv_perm hp (fun i j => ([[3, 1, 8], [9, 10, 7, 0, 13], [12, 2, 14, 6, 11, 5, 4]].getD i []).getD j 0)
    (fun i j hi hj => P1 i hi j hj) (fun i j i' j' hi hj hi' hj' e => P2 i hi j hj i' hi' j' hj' e)
    (fun i j i' j' hi hj hi' hj' e => P3 i hi j hj i' hi' j' hj' e)

end

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R1.H2 := by
  intro h1 h2 ks hlen hodd h5
  by_cases hnd : ks.Nodup
  · by_cases h9 : ∃ k ∈ ks, 9 ≤ k
    · exact distinct ks hnd hodd h9
    · push Not at h9
      have hsub : ks ⊆ [3, 5, 7] := by
        intro k hk
        have := hodd k hk
        have := h9 k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      have hp : ks.Perm [3, 5, 7] := (hnd.subperm hsub).perm_of_length_le (by simp; omega)
      exact t357 hp.symm
  · by_cases h3 : 3 ∈ ks
    · exact h2 ks hlen hodd h3 h5 hnd
    · refine h1 ks hlen (fun k hk => ⟨?_, (hodd k hk).2⟩) hnd
      have := hodd k hk
      have : k ≠ 3 := fun e => h3 (e ▸ hk)
      omega

end OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R2
