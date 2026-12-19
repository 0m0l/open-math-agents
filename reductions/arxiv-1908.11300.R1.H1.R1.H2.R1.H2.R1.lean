import OMAReductions.R_arxiv_1908_11300_R1_H1_R1_H2_R1

-- Reduction arxiv-1908.11300.R1.H1.R1.H2.R1.H2.R1 of step arxiv-1908.11300.R1.H1.R1.H2.R1.H2
-- Credit: @lettucrisp

/-!
# Odd circuits of length at least `5`: distinct lengths, and layered families

The step asks for a graceful difference labeling (gdl) of every sorted list of at least three
odd circuits of length at least `5` (total size above `24`), the case left open by Hertz and
Picouleau (arXiv:1908.11300). This reduction proves it when the lengths are pairwise distinct,
and when a length repeats but the circuits can be wrapped around one of three cores with
distinct closing values (examples: `C₉ + 2 C₇ + C₁₁ + C₁₃`, `6 C₅ + 2 C₇`, `r C₅` for `r ≥ 4`,
`r C₇` for `r ≥ 3`). It leaves the repeated-length lists outside these families:

* `H1`: at most three pentagons and at most three heptagons;
* `H2`: at least four pentagons or four heptagons.

## The construction

*Distinct lengths* (ported from the reduction `arxiv-1908.11300.R1.H1.R1.H2.R2`): the longest
circuit is the core, and every shorter circuit `C_{2m+1}` is wrapped around the current labeling
of size `S` (`layer`): its even positions take the low labels `0, …, m`, its odd positions the
high labels `2m+S, 2m+S-1, …`, and the old labels move up by `m+1`. Every new arc between a low
and a high label has a difference of size between `S+1` and `2m+S`, one sign per size; the only
small new difference is the closing one, `-m`. Two opposite differences occur only from size `T`
on (`T` the half-length of the last circuit added), so if `-m` is taken the labeling is first
reflected (`reflect`). Lists whose longest circuit is shorter than `9` are `C₃ + C₅ + C₇`.

*Repeated lengths*: the low labels of a layer may be visited in any order `lo` ending at `c`
(`layerg`), so a layer closes with `-c` for any `1 ≤ c ≤ m` (`lo_exists`: `0, …, c-1, c+1, …,
m, c` if `m + c` is even, `0, …, c-2, c+1, …, m, c-1, c` otherwise, which needs `c ≥ 2`). With
the closing values decreasing outwards the invariant carries over with `T = c` (`stepc`). Three
cores (`families`): the longest circuit `C_top` with `top ≥ 9` (`T = (top-1)/2`); `rc C₅` for
`rc ≢ 0 (mod 3)`, pentagon `i` labelled `i, 4rc-1-e-2i, 2rc-1-i, 2rc+e+2i, 5rc-1-i` (`e = 0` for
`rc ≡ 1`, `e = 1` for `rc ≡ 2`, `T = rc`); `rc C₇` for odd `rc`, heptagon `i` labelled
`i, 7rc-2-2i, 2rc-1-i, 3rc+i, 5rc-1-i, 2rc+i, 5rc+1+2i` (`T = rc + 1`). The other circuits,
listed outermost first, close with `-b, -(b+1), …`: the `i`-th needs half-length at least
`b + i` (odd when it closes with `-1`), and `b + |l| ≤ T`.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R1_H2_R1

open OMA.S_arxiv_1908_11300

/-- A repeated length outside the layered families, at most three pentagons and heptagons. -/
def H1 : Prop := ∀ ks : List ℕ, ks.Pairwise (· ≤ ·) → 3 ≤ ks.length → 24 < ks.sum →
    (∀ k ∈ ks, 5 ≤ k ∧ k % 2 = 1) → ¬ ks.Nodup → ks.count 5 ≤ 3 → ks.count 7 ≤ 3 →
    ¬ ((∃ l : List ℕ, ∃ top b : ℕ, (l ++ [top]).Perm ks ∧ 9 ≤ top ∧ 1 ≤ b ∧ (∀ k ∈ l, k ≤ top) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ (top - 1) / 2) ∨
        (∃ l : List ℕ, ∃ rc b : ℕ, (l ++ List.replicate rc 5).Perm ks ∧ 2 ≤ rc ∧ rc % 3 ≠ 0 ∧ 1 ≤ b ∧
        (∀ k ∈ l, (k - 1) / 2 ≤ 5 * rc) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ rc) ∨
        (∃ l : List ℕ, ∃ rc b : ℕ, (l ++ List.replicate rc 7).Perm ks ∧ rc % 2 = 1 ∧ 1 ≤ b ∧
        (∀ k ∈ l, (k - 1) / 2 ≤ 7 * rc) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ rc + 1)) →
    HasGDL ks

/-- A repeated length outside the layered families, four pentagons or four heptagons. -/
def H2 : Prop := ∀ ks : List ℕ, ks.Pairwise (· ≤ ·) → 3 ≤ ks.length → 24 < ks.sum →
    (∀ k ∈ ks, 5 ≤ k ∧ k % 2 = 1) → ¬ ks.Nodup → (4 ≤ ks.count 5 ∨ 4 ≤ ks.count 7) →
    ¬ ((∃ l : List ℕ, ∃ top b : ℕ, (l ++ [top]).Perm ks ∧ 9 ≤ top ∧ 1 ≤ b ∧ (∀ k ∈ l, k ≤ top) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ (top - 1) / 2) ∨
        (∃ l : List ℕ, ∃ rc b : ℕ, (l ++ List.replicate rc 5).Perm ks ∧ 2 ≤ rc ∧ rc % 3 ≠ 0 ∧ 1 ≤ b ∧
        (∀ k ∈ l, (k - 1) / 2 ≤ 5 * rc) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ rc) ∨
        (∃ l : List ℕ, ∃ rc b : ℕ, (l ++ List.replicate rc 7).Perm ks ∧ rc % 2 = 1 ∧ 1 ≤ b ∧
        (∀ k ∈ l, (k - 1) / 2 ≤ 7 * rc) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ rc + 1)) →
    HasGDL ks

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


theorem getD_rep (r i : ℕ) (hi : i < r) : (List.replicate r 5).getD i 0 = 5 := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The differences of the core labelling along each pentagon. -/
theorem cl_diff (r e i j : ℕ) (L : ℕ → ℕ → ℕ) (hL : ∀ i j, L i j = if j = 0 then i else if j = 1 then 4 * r - 1 - e - 2 * i else if j = 2 then 2 * r - 1 - i
      else if j = 3 then 2 * r + e + 2 * i else 5 * r - 1 - i)
    (D : ℕ → ℕ → ℤ) (hD : ∀ i j, D i j = if j = 0 then 4 * (r : ℤ) - 1 - e - 3 * i else if j = 1 then -2 * (r : ℤ) + e + i
      else if j = 2 then 3 * (i : ℤ) + 1 + e else if j = 3 then 3 * (r : ℤ) - 1 - e - 3 * i
      else -5 * (r : ℤ) + 1 + 2 * i)
    (hr : 2 ≤ r) (he : e ≤ 1) (hi : i < r) (hj : j < 5) :
    (L i ((j + 1) % 5) : ℤ) - L i j = D i j := by
  rw [hL, hL, hD]
  interval_cases j <;> simp <;> omega

theorem cl_lt (r e i j : ℕ) (L : ℕ → ℕ → ℕ) (hL : ∀ i j, L i j = if j = 0 then i else if j = 1 then 4 * r - 1 - e - 2 * i else if j = 2 then 2 * r - 1 - i
      else if j = 3 then 2 * r + e + 2 * i else 5 * r - 1 - i)
    (hr : 2 ≤ r) (he : e ≤ 1) (hi : i < r) (hj : j < 5) : L i j < 5 * r := by
  rw [hL]
  interval_cases j <;> simp <;> omega

set_option maxHeartbeats 1000000 in
theorem cl_inj (r e i j i' j' : ℕ) (L : ℕ → ℕ → ℕ) (hL : ∀ i j, L i j = if j = 0 then i else if j = 1 then 4 * r - 1 - e - 2 * i else if j = 2 then 2 * r - 1 - i
      else if j = 3 then 2 * r + e + 2 * i else 5 * r - 1 - i)
    (hr : 2 ≤ r) (he : e ≤ 1) (hi : i < r) (hj : j < 5)
    (hi' : i' < r) (hj' : j' < 5) (h : L i j = L i' j') : i = i' ∧ j = j' := by
  rw [hL, hL] at h
  interval_cases j <;> interval_cases j' <;> simp at h <;> omega

set_option maxHeartbeats 1000000 in
theorem cd_inj (r e i j i' j' : ℕ) (D : ℕ → ℕ → ℤ) (hD : ∀ i j, D i j = if j = 0 then 4 * (r : ℤ) - 1 - e - 3 * i else if j = 1 then -2 * (r : ℤ) + e + i
      else if j = 2 then 3 * (i : ℤ) + 1 + e else if j = 3 then 3 * (r : ℤ) - 1 - e - 3 * i
      else -5 * (r : ℤ) + 1 + 2 * i)
    (hre : r % 3 = 1 ∧ e = 0 ∨ r % 3 = 2 ∧ e = 1)
    (hr : 2 ≤ r) (hi : i < r) (hj : j < 5) (hi' : i' < r) (hj' : j' < 5)
    (h : D i j = D i' j') : i = i' ∧ j = j' := by
  rw [hD, hD] at h
  interval_cases j <;> interval_cases j' <;> norm_num at h <;> omega

set_option maxHeartbeats 1000000 in
theorem cd_opp (r e i j i' j' : ℕ) (D : ℕ → ℕ → ℤ) (hD : ∀ i j, D i j = if j = 0 then 4 * (r : ℤ) - 1 - e - 3 * i else if j = 1 then -2 * (r : ℤ) + e + i
      else if j = 2 then 3 * (i : ℤ) + 1 + e else if j = 3 then 3 * (r : ℤ) - 1 - e - 3 * i
      else -5 * (r : ℤ) + 1 + 2 * i)
    (hre : r % 3 = 1 ∧ e = 0 ∨ r % 3 = 2 ∧ e = 1)
    (hr : 2 ≤ r) (hi : i < r) (hj : j < 5) (hi' : i' < r) (hj' : j' < 5)
    (h : D i j + D i' j' = 0) : (r : ℤ) ≤ D i j ∨ (r : ℤ) ≤ -D i j := by
  rw [hD, hD] at h; rw [hD]
  interval_cases j <;> interval_cases j' <;> norm_num at h ⊢ <;> omega

/-- The core `r C₅` for `r ≢ 0 (mod 3)`: a gdl whose opposite differences have size `≥ r`. -/
theorem core (r e : ℕ) (L : ℕ → ℕ → ℕ) (hL : ∀ i j, L i j = if j = 0 then i else if j = 1 then 4 * r - 1 - e - 2 * i else if j = 2 then 2 * r - 1 - i
      else if j = 3 then 2 * r + e + 2 * i else 5 * r - 1 - i)
    (hr : 2 ≤ r) (hre : r % 3 = 1 ∧ e = 0 ∨ r % 3 = 2 ∧ e = 1) :
    (∀ i j, i < (List.replicate r 5).length → j < (List.replicate r 5).getD i 0 → L i j < (List.replicate r 5).sum) ∧
    (∀ i j i' j', i < (List.replicate r 5).length → j < (List.replicate r 5).getD i 0 → i' < (List.replicate r 5).length →
      j' < (List.replicate r 5).getD i' 0 → L i j = L i' j' → i = i' ∧ j = j') ∧
    (∀ i j i' j', i < (List.replicate r 5).length → j < (List.replicate r 5).getD i 0 → i' < (List.replicate r 5).length →
      j' < (List.replicate r 5).getD i' 0 →
      (L i ((j + 1) % (List.replicate r 5).getD i 0) : ℤ) - L i j =
        (L i' ((j' + 1) % (List.replicate r 5).getD i' 0) : ℤ) - L i' j' → i = i' ∧ j = j') ∧
    (∀ i j i' j', i < (List.replicate r 5).length → j < (List.replicate r 5).getD i 0 → i' < (List.replicate r 5).length →
      j' < (List.replicate r 5).getD i' 0 →
      (L i ((j + 1) % (List.replicate r 5).getD i 0) : ℤ) - L i j +
        ((L i' ((j' + 1) % (List.replicate r 5).getD i' 0) : ℤ) - L i' j') = 0 →
      ((r : ℕ) : ℤ) ≤ (L i ((j + 1) % (List.replicate r 5).getD i 0) : ℤ) - L i j ∨
        ((r : ℕ) : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % (List.replicate r 5).getD i 0)) := by
  have hl : (List.replicate r 5).length = r := by simp
  have hs : (List.replicate r 5).sum = 5 * r := by simp [List.sum_replicate]; ring
  have hg : ∀ i, i < (List.replicate r 5).length → (List.replicate r 5).getD i 0 = 5 :=
    fun i hi => getD_rep r i (by omega)
  have he : e ≤ 1 := by omega
  have hD : ∀ i j, (fun (i j : ℕ) =>
      if j = 0 then 4 * (r : ℤ) - 1 - e - 3 * i else if j = 1 then -2 * (r : ℤ) + e + i
      else if j = 2 then 3 * (i : ℤ) + 1 + e else if j = 3 then 3 * (r : ℤ) - 1 - e - 3 * i else -5 * (r : ℤ) + 1 + 2 * i) i j =
      if j = 0 then 4 * (r : ℤ) - 1 - e - 3 * i else if j = 1 then -2 * (r : ℤ) + e + i
      else if j = 2 then 3 * (i : ℤ) + 1 + e else if j = 3 then 3 * (r : ℤ) - 1 - e - 3 * i
      else -5 * (r : ℤ) + 1 + 2 * i := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [hg i hi] at hj; rw [hs]; rw [hl] at hi
    exact cl_lt r e i j L hL hr he hi hj
  · intro i j i' j' hi hj hi' hj' h
    rw [hg i hi] at hj; rw [hg i' hi'] at hj'; rw [hl] at hi hi'
    exact cl_inj r e i j i' j' L hL hr he hi hj hi' hj' h
  · intro i j i' j' hi hj hi' hj' h
    rw [hg i hi] at hj h; rw [hg i' hi'] at hj' h; rw [hl] at hi hi'
    rw [cl_diff r e i j L hL _ hD hr he hi hj, cl_diff r e i' j' L hL _ hD hr he hi' hj'] at h
    exact cd_inj r e i j i' j' _ hD hre hr hi hj hi' hj' h
  · intro i j i' j' hi hj hi' hj' h
    rw [hg i hi] at hj h ⊢; rw [hg i' hi'] at hj' h; rw [hl] at hi hi'
    rw [cl_diff r e i j L hL _ hD hr he hi hj, cl_diff r e i' j' L hL _ hD hr he hi' hj'] at h
    rw [show ((L i j : ℕ) : ℤ) - L i ((j + 1) % 5) = -((L i ((j + 1) % 5) : ℤ) - L i j) by ring,
      cl_diff r e i j L hL _ hD hr he hi hj]
    exact cd_opp r e i j i' j' _ hD hre hr hi hj hi' hj' h

theorem getD_rep7 (r i : ℕ) (hi : i < r) : (List.replicate r 7).getD i 0 = 7 := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The differences of the heptagon core labelling. -/
theorem cl7_diff (r i j : ℕ) (L : ℕ → ℕ → ℕ) (hL : ∀ i j, L i j = if j = 0 then i else if j = 1 then 7 * r - 2 - 2 * i else if j = 2 then 2 * r - 1 - i
      else if j = 3 then 3 * r + i else if j = 4 then 5 * r - 1 - i else if j = 5 then 2 * r + i
      else 5 * r + 1 + 2 * i)
    (D : ℕ → ℕ → ℤ) (hD : ∀ i j, D i j = if j = 0 then 7 * (r : ℤ) - 2 - 3 * i else if j = 1 then -5 * (r : ℤ) + 1 + i
      else if j = 2 then (r : ℤ) + 1 + 2 * i else if j = 3 then 2 * (r : ℤ) - 1 - 2 * i
      else if j = 4 then -3 * (r : ℤ) + 1 + 2 * i else if j = 5 then 3 * (r : ℤ) + 1 + i
      else -5 * (r : ℤ) - 1 - i)
    (hr : 1 ≤ r) (hi : i < r) (hj : j < 7) :
    (L i ((j + 1) % 7) : ℤ) - L i j = D i j := by
  rw [hL, hL, hD]
  interval_cases j <;> simp <;> omega

theorem cl7_lt (r i j : ℕ) (L : ℕ → ℕ → ℕ) (hL : ∀ i j, L i j = if j = 0 then i else if j = 1 then 7 * r - 2 - 2 * i else if j = 2 then 2 * r - 1 - i
      else if j = 3 then 3 * r + i else if j = 4 then 5 * r - 1 - i else if j = 5 then 2 * r + i
      else 5 * r + 1 + 2 * i)
    (hr : 1 ≤ r) (hi : i < r) (hj : j < 7) : L i j < 7 * r := by
  rw [hL]
  interval_cases j <;> simp <;> omega

set_option maxHeartbeats 2000000 in
theorem cl7_inj (r i j i' j' : ℕ) (L : ℕ → ℕ → ℕ) (hL : ∀ i j, L i j = if j = 0 then i else if j = 1 then 7 * r - 2 - 2 * i else if j = 2 then 2 * r - 1 - i
      else if j = 3 then 3 * r + i else if j = 4 then 5 * r - 1 - i else if j = 5 then 2 * r + i
      else 5 * r + 1 + 2 * i)
    (hr : 1 ≤ r) (hi : i < r) (hj : j < 7)
    (hi' : i' < r) (hj' : j' < 7) (h : L i j = L i' j') : i = i' ∧ j = j' := by
  rw [hL, hL] at h
  interval_cases j <;> interval_cases j' <;> simp at h <;> omega

set_option maxHeartbeats 2000000 in
theorem cd7_inj (r i j i' j' : ℕ) (D : ℕ → ℕ → ℤ) (hD : ∀ i j, D i j = if j = 0 then 7 * (r : ℤ) - 2 - 3 * i else if j = 1 then -5 * (r : ℤ) + 1 + i
      else if j = 2 then (r : ℤ) + 1 + 2 * i else if j = 3 then 2 * (r : ℤ) - 1 - 2 * i
      else if j = 4 then -3 * (r : ℤ) + 1 + 2 * i else if j = 5 then 3 * (r : ℤ) + 1 + i
      else -5 * (r : ℤ) - 1 - i)
    (hodd : r % 2 = 1) (hi : i < r) (hj : j < 7) (hi' : i' < r) (hj' : j' < 7)
    (h : D i j = D i' j') : i = i' ∧ j = j' := by
  rw [hD, hD] at h
  interval_cases j <;> interval_cases j' <;> norm_num at h <;> omega

set_option maxHeartbeats 2000000 in
theorem cd7_opp (r i j i' j' : ℕ) (D : ℕ → ℕ → ℤ) (hD : ∀ i j, D i j = if j = 0 then 7 * (r : ℤ) - 2 - 3 * i else if j = 1 then -5 * (r : ℤ) + 1 + i
      else if j = 2 then (r : ℤ) + 1 + 2 * i else if j = 3 then 2 * (r : ℤ) - 1 - 2 * i
      else if j = 4 then -3 * (r : ℤ) + 1 + 2 * i else if j = 5 then 3 * (r : ℤ) + 1 + i
      else -5 * (r : ℤ) - 1 - i)
    (hi : i < r) (hj : j < 7) (hi' : i' < r) (hj' : j' < 7)
    (h : D i j + D i' j' = 0) : (r : ℤ) + 1 ≤ D i j ∨ (r : ℤ) + 1 ≤ -D i j := by
  rw [hD, hD] at h; rw [hD]
  interval_cases j <;> interval_cases j' <;> norm_num at h ⊢ <;> omega

/-- The core `r C₇` for odd `r`: a gdl whose opposite differences have size `≥ r + 1`. -/
theorem core7 (r : ℕ) (L : ℕ → ℕ → ℕ) (hL : ∀ i j, L i j = if j = 0 then i else if j = 1 then 7 * r - 2 - 2 * i else if j = 2 then 2 * r - 1 - i
      else if j = 3 then 3 * r + i else if j = 4 then 5 * r - 1 - i else if j = 5 then 2 * r + i
      else 5 * r + 1 + 2 * i)
    (hodd : r % 2 = 1) :
    (∀ i j, i < (List.replicate r 7).length → j < (List.replicate r 7).getD i 0 → L i j < (List.replicate r 7).sum) ∧
    (∀ i j i' j', i < (List.replicate r 7).length → j < (List.replicate r 7).getD i 0 → i' < (List.replicate r 7).length →
      j' < (List.replicate r 7).getD i' 0 → L i j = L i' j' → i = i' ∧ j = j') ∧
    (∀ i j i' j', i < (List.replicate r 7).length → j < (List.replicate r 7).getD i 0 → i' < (List.replicate r 7).length →
      j' < (List.replicate r 7).getD i' 0 →
      (L i ((j + 1) % (List.replicate r 7).getD i 0) : ℤ) - L i j =
        (L i' ((j' + 1) % (List.replicate r 7).getD i' 0) : ℤ) - L i' j' → i = i' ∧ j = j') ∧
    (∀ i j i' j', i < (List.replicate r 7).length → j < (List.replicate r 7).getD i 0 → i' < (List.replicate r 7).length →
      j' < (List.replicate r 7).getD i' 0 →
      (L i ((j + 1) % (List.replicate r 7).getD i 0) : ℤ) - L i j +
        ((L i' ((j' + 1) % (List.replicate r 7).getD i' 0) : ℤ) - L i' j') = 0 →
      ((r + 1 : ℕ) : ℤ) ≤ (L i ((j + 1) % (List.replicate r 7).getD i 0) : ℤ) - L i j ∨
        ((r + 1 : ℕ) : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % (List.replicate r 7).getD i 0)) := by
  have hr : 1 ≤ r := by omega
  have hl : (List.replicate r 7).length = r := by simp
  have hs : (List.replicate r 7).sum = 7 * r := by simp [List.sum_replicate]; ring
  have hg : ∀ i, i < (List.replicate r 7).length → (List.replicate r 7).getD i 0 = 7 :=
    fun i hi => getD_rep7 r i (by omega)
  have hD : ∀ i j, (fun (i j : ℕ) =>
      if j = 0 then 7 * (r : ℤ) - 2 - 3 * i else if j = 1 then -5 * (r : ℤ) + 1 + i
      else if j = 2 then (r : ℤ) + 1 + 2 * i else if j = 3 then 2 * (r : ℤ) - 1 - 2 * i
      else if j = 4 then -3 * (r : ℤ) + 1 + 2 * i else if j = 5 then 3 * (r : ℤ) + 1 + i
      else -5 * (r : ℤ) - 1 - i) i j =
      if j = 0 then 7 * (r : ℤ) - 2 - 3 * i else if j = 1 then -5 * (r : ℤ) + 1 + i
      else if j = 2 then (r : ℤ) + 1 + 2 * i else if j = 3 then 2 * (r : ℤ) - 1 - 2 * i
      else if j = 4 then -3 * (r : ℤ) + 1 + 2 * i else if j = 5 then 3 * (r : ℤ) + 1 + i
      else -5 * (r : ℤ) - 1 - i := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [hg i hi] at hj; rw [hs]; rw [hl] at hi
    exact cl7_lt r i j L hL hr hi hj
  · intro i j i' j' hi hj hi' hj' h
    rw [hg i hi] at hj; rw [hg i' hi'] at hj'; rw [hl] at hi hi'
    exact cl7_inj r i j i' j' L hL hr hi hj hi' hj' h
  · intro i j i' j' hi hj hi' hj' h
    rw [hg i hi] at hj h; rw [hg i' hi'] at hj' h; rw [hl] at hi hi'
    rw [cl7_diff r i j L hL _ hD hr hi hj, cl7_diff r i' j' L hL _ hD hr hi' hj'] at h
    exact cd7_inj r i j i' j' _ hD hodd hi hj hi' hj' h
  · intro i j i' j' hi hj hi' hj' h
    rw [hg i hi] at hj h ⊢; rw [hg i' hi'] at hj' h; rw [hl] at hi hi'
    rw [cl7_diff r i j L hL _ hD hr hi hj, cl7_diff r i' j' L hL _ hD hr hi' hj'] at h
    rw [show ((L i j : ℕ) : ℤ) - L i ((j + 1) % 7) = -((L i ((j + 1) % 7) : ℤ) - L i j) by ring,
      cl7_diff r i j L hL _ hD hr hi hj]
    push_cast
    exact cd7_opp r i j i' j' _ hD hi hj hi' hj' h

/-- The differences along a new layer circuit whose low labels are visited in the order `lo`. -/
theorem layerg_dif (m S c j : ℕ) (lo : ℕ → ℕ) (hlo0 : lo 0 = 0) (hlom : lo m = c)
    (hlob : ∀ t, t ≤ m → lo t ≤ m) (hj : j < 2 * m + 1) :
    (((if ((j + 1) % (2 * m + 1)) % 2 = 0 then lo (((j + 1) % (2 * m + 1)) / 2)
        else 2 * m + S - ((j + 1) % (2 * m + 1)) / 2 : ℕ) : ℤ) -
      ((if j % 2 = 0 then lo (j / 2) else 2 * m + S - j / 2 : ℕ) : ℤ)) =
      if j = 2 * m then -(c : ℤ) else if j % 2 = 0 then (2 * m + S - j / 2 : ℤ) - lo (j / 2)
      else (lo (j / 2 + 1) : ℤ) - (2 * m + S - j / 2) := by
  rcases Nat.lt_or_ge j (2 * m) with h | h
  · rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 * m + 1)]
    have hne : j ≠ 2 * m := by omega
    rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
    · have e1 : (j + 1) % 2 = 1 := by omega
      have e3 : (j + 1) / 2 = j / 2 := by omega
      have := hlob (j / 2) (by omega)
      simp only [e1, h2, e3, hne, ↓reduceIte, one_ne_zero]
      push_cast [show j / 2 ≤ 2 * m + S by omega]
      ring
    · have e1 : (j + 1) % 2 = 0 := by omega
      have e3 : (j + 1) / 2 = j / 2 + 1 := by omega
      simp only [e1, h2, e3, hne, ↓reduceIte, one_ne_zero]
      push_cast [show j / 2 ≤ 2 * m + S by omega]
      ring
  · have hj2 : j = 2 * m := by omega
    subst hj2
    simp [Nat.mod_self, hlo0, hlom]

/-- Wrap `C_(2m+1)` around a good labelling of `ks`; its low labels `0, …, m` are visited in
the order `lo`, its high labels `2m+S, 2m+S-1, …` in decreasing order, and its only small
difference is the closing one, `-c`. -/
theorem layerg (ks : List ℕ) (T m c : ℕ) (L : ℕ → ℕ → ℕ) (lo : ℕ → ℕ)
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
    (hlo0 : lo 0 = 0) (hlom : lo m = c) (hlob : ∀ t, t ≤ m → lo t ≤ m)
    (hloi : ∀ t t', t ≤ m → t' ≤ m → lo t = lo t' → t = t')
    (hup : ∀ t t', t < m → t' < m → t + lo t = t' + lo t' → t = t')
    (hdn : ∀ t t', t < m → t' < m → t + lo (t + 1) = t' + lo (t' + 1) → t = t')
    (hc : 1 ≤ c) (hcT : c ≤ T) (hmS : m ≤ ks.sum)
    (hfree : ∀ i j, i < ks.length → j < ks.getD i 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j ≠ -(c : ℤ)) :
    ∃ L' : ℕ → ℕ → ℕ,
      (∀ i j, i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 → L' i j < ((2 * m + 1) :: ks).sum) ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 → i' < ((2 * m + 1) :: ks).length →
        j' < ((2 * m + 1) :: ks).getD i' 0 → L' i j = L' i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 → i' < ((2 * m + 1) :: ks).length →
        j' < ((2 * m + 1) :: ks).getD i' 0 →
        (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j =
          (L' i' ((j' + 1) % ((2 * m + 1) :: ks).getD i' 0) : ℤ) - L' i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 → i' < ((2 * m + 1) :: ks).length →
        j' < ((2 * m + 1) :: ks).getD i' 0 →
        (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j +
          ((L' i' ((j' + 1) % ((2 * m + 1) :: ks).getD i' 0) : ℤ) - L' i' j') = 0 →
        ((c : ℕ) : ℤ) ≤ (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j ∨
          ((c : ℕ) : ℤ) ≤ (L' i j : ℤ) - L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0)) := by
  set S := ks.sum with hS
  have hsmall : ∀ i j, i < ks.length → j < ks.getD i 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j < S ∧
        -(S : ℤ) < (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j := by
    intro i j hi hj
    have h1 := hlt i j hi hj
    have h2 := hlt i ((j + 1) % ks.getD i 0) hi (Nat.mod_lt _ (by omega))
    omega
  have hcm : c ≤ m := hlom ▸ hlob m le_rfl
  set nw : ℕ → ℕ := fun j => if j % 2 = 0 then lo (j / 2) else 2 * m + S - j / 2 with hnw
  -- the difference at one position of the new circuit, in three cases
  have hD : ∀ j, j < 2 * m + 1 →
      (j = 2 * m ∧ (nw ((j + 1) % (2 * m + 1)) : ℤ) - nw j = -(c : ℤ)) ∨
      (j < 2 * m ∧ j % 2 = 0 ∧ lo (j / 2) ≤ m ∧
        (nw ((j + 1) % (2 * m + 1)) : ℤ) - nw j = (2 * m + S : ℤ) - (j / 2 : ℕ) - lo (j / 2)) ∨
      (j < 2 * m ∧ j % 2 = 1 ∧ lo (j / 2 + 1) ≤ m ∧
        (nw ((j + 1) % (2 * m + 1)) : ℤ) - nw j = ((j / 2 : ℕ) : ℤ) + lo (j / 2 + 1) - (2 * m + S)) := by
    intro j hj
    have key := layerg_dif m S c j lo hlo0 hlom hlob hj
    by_cases h1 : j = 2 * m
    · left; refine ⟨h1, ?_⟩; rw [key]; simp [h1]
    · right
      rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
      · left
        refine ⟨by omega, h2, hlob _ (by omega), ?_⟩
        rw [key]; simp only [h1, h2, ↓reduceIte]; push_cast; ring
      · right
        refine ⟨by omega, h2, hlob _ (by omega), ?_⟩
        rw [key]; simp only [h1, h2, ↓reduceIte, one_ne_zero]; omega
  have hnwb : ∀ j, j < 2 * m + 1 → (j % 2 = 0 → nw j = lo (j / 2) ∧ lo (j / 2) ≤ m) ∧
      (j % 2 = 1 → nw j = 2 * m + S - j / 2) := by
    intro j hj
    refine ⟨fun h => ⟨by simp [hnw, h], hlob _ (by omega)⟩, fun h => by simp [hnw, h]⟩
  refine ⟨fun i j => if i = 0 then nw j else L (i - 1) j + m + 1, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rcases i with _ | i
    · simp only [List.getD_cons_zero] at hj
      simp only [List.sum_cons, if_true]
      have := hnwb j hj
      rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
      · have := (hnwb j hj).1 h2; omega
      · have := (hnwb j hj).2 h2; omega
    · simp only [List.length_cons, List.getD_cons_succ] at hi hj
      simp only [List.sum_cons, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      have := hlt i j (by omega) hj
      omega
  · intro i j i' j' hi hj hi' hj' e
    rcases i with _ | i <;> rcases i' with _ | i'
    · simp only [List.getD_cons_zero, if_true] at hj hj' e
      rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
      rcases Nat.mod_two_eq_zero_or_one j' with h2' | h2'
      · have a := (hnwb j hj).1 h2; have b := (hnwb j' hj').1 h2'
        rw [a.1, b.1] at e
        have := hloi _ _ (by omega) (by omega) e; omega
      · have a := (hnwb j hj).1 h2; have b := (hnwb j' hj').2 h2'; omega
      · have a := (hnwb j hj).2 h2; have b := (hnwb j' hj').1 h2'; omega
      · have a := (hnwb j hj).2 h2; have b := (hnwb j' hj').2 h2'; omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hj hi' hj' e
      have := hlt i' j' (by omega) hj'
      rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
      · have a := (hnwb j hj).1 h2; omega
      · have a := (hnwb j hj).2 h2; omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hi hj hj' e
      have := hlt i j (by omega) hj
      rcases Nat.mod_two_eq_zero_or_one j' with h2 | h2
      · have a := (hnwb j' hj').1 h2; omega
      · have a := (hnwb j' hj').2 h2; omega
    · simp only [List.length_cons, List.getD_cons_succ, Nat.add_one_ne_zero, if_false,
        Nat.add_sub_cancel] at hi hj hi' hj' e
      have := hinj i j i' j' (by omega) hj (by omega) hj' (by omega)
      omega
  · intro i j i' j' hi hj hi' hj' e
    rcases i with _ | i <;> rcases i' with _ | i'
    · simp only [List.getD_cons_zero, if_true] at hj hj' e
      rcases hD j hj with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases hD j' hj' with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
      · omega
      · rw [a2, b4] at e; omega
      · rw [a2, b4] at e; omega
      · rw [a4, b2] at e; omega
      · rw [a4, b4] at e
        have := hup (j / 2) (j' / 2) (by omega) (by omega) (by omega); omega
      · rw [a4, b4] at e; omega
      · rw [a4, b2] at e; omega
      · rw [a4, b4] at e; omega
      · rw [a4, b4] at e
        have := hdn (j / 2) (j' / 2) (by omega) (by omega) (by omega); omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hj hi' hj' e
      have h1 := hsmall i' j' (by omega) hj'
      have h2 := hfree i' j' (by omega) hj'
      push_cast at e
      rcases hD j hj with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
        first | (rw [a2] at e; omega) | (rw [a4] at e; omega)
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hi hj hj' e
      have h1 := hsmall i j (by omega) hj
      have h2 := hfree i j (by omega) hj
      push_cast at e
      rcases hD j' hj' with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
        first | (rw [a2] at e; omega) | (rw [a4] at e; omega)
    · simp only [List.length_cons, List.getD_cons_succ, Nat.add_one_ne_zero, if_false,
        Nat.add_sub_cancel] at hi hj hi' hj' e
      push_cast at e
      have := hdinj i j i' j' (by omega) hj (by omega) hj' (by omega)
      omega
  · intro i j i' j' hi hj hi' hj' e
    rcases i with _ | i <;> rcases i' with _ | i'
    · simp only [List.getD_cons_zero, if_true] at hj hj' e ⊢
      rw [show ((nw j : ℕ) : ℤ) - nw ((j + 1) % (2 * m + 1)) =
        -((nw ((j + 1) % (2 * m + 1)) : ℤ) - nw j) by ring]
      rcases hD j hj with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases hD j' hj' with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
      · rw [a2, b2] at e; omega
      · rw [a2, b4] at e; rw [a2]; omega
      · rw [a2, b4] at e; rw [a2]; omega
      · rw [a4, b2] at e; rw [a4]; omega
      · rw [a4, b4] at e; rw [a4]; omega
      · rw [a4, b4] at e; rw [a4]; omega
      · rw [a4, b2] at e; rw [a4]; omega
      · rw [a4, b4] at e; rw [a4]; omega
      · rw [a4, b4] at e; rw [a4]; omega
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hj hi' hj' e ⊢
      have h1 := hsmall i' j' (by omega) hj'
      rw [show ((nw j : ℕ) : ℤ) - nw ((j + 1) % (2 * m + 1)) =
        -((nw ((j + 1) % (2 * m + 1)) : ℤ) - nw j) by ring]
      push_cast at e
      rcases hD j hj with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
        first | (rw [a2] at e; rw [a2]; omega) | (rw [a4] at e; rw [a4]; omega)
    · simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ, if_true,
        Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hi hj hj' e ⊢
      have h1 := hsmall i j (by omega) hj
      push_cast at e ⊢
      rcases hD j' hj' with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
        first | (rw [a2] at e; omega) | (rw [a4] at e; omega)
    · simp only [List.length_cons, List.getD_cons_succ, Nat.add_one_ne_zero, if_false,
        Nat.add_sub_cancel] at hi hj hi' hj' e ⊢
      push_cast at e ⊢
      have := hopp i j i' j' (by omega) hj (by omega) hj' (by omega)
      omega

/-- An order of the low labels `0, …, m` that ends at `c`, for the layer `layerg`. -/
theorem lo_exists (m c : ℕ) (hc : 1 ≤ c) (hcm : c ≤ m) (hpar : (m + c) % 2 = 0 ∨ 2 ≤ c) :
    ∃ lo : ℕ → ℕ, lo 0 = 0 ∧ lo m = c ∧ (∀ t, t ≤ m → lo t ≤ m) ∧
      (∀ t t', t ≤ m → t' ≤ m → lo t = lo t' → t = t') ∧
      (∀ t t', t < m → t' < m → t + lo t = t' + lo t' → t = t') ∧
      (∀ t t', t < m → t' < m → t + lo (t + 1) = t' + lo (t' + 1) → t = t') := by
  by_cases hp : (m + c) % 2 = 0
  · -- `0, …, c-1, c+1, …, m, c`
    refine ⟨fun t => if t < c then t else if t < m then t + 1 else c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only; split_ifs <;> omega
    · simp only; split_ifs <;> omega
    · intro t ht; simp only; split_ifs <;> omega
    · intro t t' ht ht' h; simp only at h; split_ifs at h <;> omega
    · intro t t' ht ht' h; simp only at h; split_ifs at h <;> omega
    · intro t t' ht ht' h; simp only at h; split_ifs at h <;> omega
  · -- `0, …, c-2, c+1, …, m, c-1, c`
    have h2 : 2 ≤ c := by omega
    refine ⟨fun t => if t + 1 < c then t else if t + 1 < m then t + 2
      else if t + 1 = m then c - 1 else c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only; split_ifs <;> omega
    · simp only; split_ifs <;> omega
    · intro t ht; simp only; split_ifs <;> omega
    · intro t t' ht ht' h; simp only at h; split_ifs at h <;> omega
    · intro t t' ht ht' h; simp only at h; split_ifs at h <;> omega
    · intro t t' ht ht' h; simp only at h; split_ifs at h <;> omega

/-- One layer with closing difference `-c` (`c < T`), reflecting first if `-c` is taken. -/
theorem stepc (ks : List ℕ) (T m c : ℕ) (L : ℕ → ℕ → ℕ)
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
    (hc : 1 ≤ c) (hcm : c ≤ m) (hpar : (m + c) % 2 = 0 ∨ 2 ≤ c) (hcT : c < T) (hmS : m ≤ ks.sum) :
    ∃ L' : ℕ → ℕ → ℕ,
      (∀ i j, i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 → L' i j < ((2 * m + 1) :: ks).sum) ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 → i' < ((2 * m + 1) :: ks).length →
        j' < ((2 * m + 1) :: ks).getD i' 0 → L' i j = L' i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 → i' < ((2 * m + 1) :: ks).length →
        j' < ((2 * m + 1) :: ks).getD i' 0 →
        (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j =
          (L' i' ((j' + 1) % ((2 * m + 1) :: ks).getD i' 0) : ℤ) - L' i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < ((2 * m + 1) :: ks).length → j < ((2 * m + 1) :: ks).getD i 0 → i' < ((2 * m + 1) :: ks).length →
        j' < ((2 * m + 1) :: ks).getD i' 0 →
        (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j +
          ((L' i' ((j' + 1) % ((2 * m + 1) :: ks).getD i' 0) : ℤ) - L' i' j') = 0 →
        ((c : ℕ) : ℤ) ≤ (L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0) : ℤ) - L' i j ∨
          ((c : ℕ) : ℤ) ≤ (L' i j : ℤ) - L' i ((j + 1) % ((2 * m + 1) :: ks).getD i 0)) := by
  obtain ⟨lo, l0, lm, lb, li, lu, ld⟩ := lo_exists m c hc hcm hpar
  by_cases hf : ∀ i j, i < ks.length → j < ks.getD i 0 →
      (L i ((j + 1) % ks.getD i 0) : ℤ) - L i j ≠ -(c : ℤ)
  · exact layerg ks T m c L lo hlt hinj hdinj hopp l0 lm lb li lu ld hc hcT.le hmS hf
  · push Not at hf
    obtain ⟨i₀, j₀, hi₀, hj₀, he₀⟩ := hf
    obtain ⟨r1, r2, r3, r4, r5⟩ := reflect ks T L hlt hinj hdinj hopp
    refine layerg ks T m c _ lo r1 r2 r3 r4 l0 lm lb li lu ld hc hcT.le hmS ?_
    intro i j hi hj e
    rw [r5 i j hi hj] at e
    have := hopp i j i₀ j₀ hi hj hi₀ hj₀ (by omega)
    omega

/-- Wrap the circuits of `l` around the core `C_top`, the `i`-th one closing with `-(b + i)`
(innermost last in `l` has the largest closing value). -/
theorem buildc1 (top : ℕ) (htop : 9 ≤ top) (hto : top % 2 = 1) :
    ∀ l : List ℕ, ∀ b : ℕ, 1 ≤ b → (∀ k ∈ l, 3 ≤ k ∧ k % 2 = 1 ∧ k ≤ top) →
    (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
      (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) → b + l.length ≤ (top - 1) / 2 →
    ∃ L : ℕ → ℕ → ℕ,
      (∀ i j, i < (l ++ [top]).length → j < (l ++ [top]).getD i 0 → L i j < (l ++ [top]).sum) ∧
      (∀ i j i' j', i < (l ++ [top]).length → j < (l ++ [top]).getD i 0 → i' < (l ++ [top]).length →
        j' < (l ++ [top]).getD i' 0 → L i j = L i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < (l ++ [top]).length → j < (l ++ [top]).getD i 0 → i' < (l ++ [top]).length →
        j' < (l ++ [top]).getD i' 0 →
        (L i ((j + 1) % (l ++ [top]).getD i 0) : ℤ) - L i j =
          (L i' ((j' + 1) % (l ++ [top]).getD i' 0) : ℤ) - L i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < (l ++ [top]).length → j < (l ++ [top]).getD i 0 → i' < (l ++ [top]).length →
        j' < (l ++ [top]).getD i' 0 →
        (L i ((j + 1) % (l ++ [top]).getD i 0) : ℤ) - L i j +
          ((L i' ((j' + 1) % (l ++ [top]).getD i' 0) : ℤ) - L i' j') = 0 →
        (((if l = [] then (top - 1) / 2 else b) : ℕ) : ℤ) ≤ (L i ((j + 1) % (l ++ [top]).getD i 0) : ℤ) - L i j ∨
          (((if l = [] then (top - 1) / 2 else b) : ℕ) : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % (l ++ [top]).getD i 0)) := by
  intro l
  induction l with
  | nil =>
    intro b _ _ _ _
    obtain ⟨L, h1, h2, h3, h4⟩ := build top htop hto [] List.Pairwise.nil (by simp)
    exact ⟨L, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
  | cons k l ih =>
    intro b hb hk hc hlen
    obtain ⟨L, h1, h2, h3, h4⟩ := ih (b + 1) (by omega)
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))
      (fun i hi => by have := hc (i + 1) (by simp; omega); rw [List.getD_cons_succ] at this; omega)
      (by simp at hlen; omega)
    obtain ⟨hk3, hk2, hkt⟩ := hk k List.mem_cons_self
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hb0 := hc 0 (by simp)
    rw [List.getD_cons_zero] at hb0
    have hbm : b ≤ m := by omega
    have hpar : (m + b) % 2 = 0 ∨ 2 ≤ b := by omega
    have hsum : top ≤ (l ++ [top]).sum := by simp
    have hT : b < (if l = [] then (top - 1) / 2 else b + 1) := by
      split_ifs with hl
      · subst hl; simp at hlen; omega
      · omega
    have := stepc _ _ m b L h1 h2 h3 h4 (by omega) hbm hpar hT (by omega)
    simpa only [List.cons_append, List.cons_ne_nil, if_false] using this

/-- Wrap the circuits of `l` around the core `rc C_5`, the `i`-th one closing with `-(b + i)`. -/
theorem build5c (rc : ℕ) (e : ℕ) (hr : 2 ≤ rc) (hre : rc % 3 = 1 ∧ e = 0 ∨ rc % 3 = 2 ∧ e = 1) :
    ∀ l : List ℕ, ∀ b : ℕ, 1 ≤ b → (∀ k ∈ l, 3 ≤ k ∧ k % 2 = 1 ∧ (k - 1) / 2 ≤ 5 * rc) →
    (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
      (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) → b + l.length ≤ rc →
    ∃ L : ℕ → ℕ → ℕ,
      (∀ i j, i < (l ++ List.replicate rc 5).length → j < (l ++ List.replicate rc 5).getD i 0 → L i j < (l ++ List.replicate rc 5).sum) ∧
      (∀ i j i' j', i < (l ++ List.replicate rc 5).length → j < (l ++ List.replicate rc 5).getD i 0 → i' < (l ++ List.replicate rc 5).length →
        j' < (l ++ List.replicate rc 5).getD i' 0 → L i j = L i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < (l ++ List.replicate rc 5).length → j < (l ++ List.replicate rc 5).getD i 0 → i' < (l ++ List.replicate rc 5).length →
        j' < (l ++ List.replicate rc 5).getD i' 0 →
        (L i ((j + 1) % (l ++ List.replicate rc 5).getD i 0) : ℤ) - L i j =
          (L i' ((j' + 1) % (l ++ List.replicate rc 5).getD i' 0) : ℤ) - L i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < (l ++ List.replicate rc 5).length → j < (l ++ List.replicate rc 5).getD i 0 → i' < (l ++ List.replicate rc 5).length →
        j' < (l ++ List.replicate rc 5).getD i' 0 →
        (L i ((j + 1) % (l ++ List.replicate rc 5).getD i 0) : ℤ) - L i j +
          ((L i' ((j' + 1) % (l ++ List.replicate rc 5).getD i' 0) : ℤ) - L i' j') = 0 →
        (((if l = [] then rc else b) : ℕ) : ℤ) ≤ (L i ((j + 1) % (l ++ List.replicate rc 5).getD i 0) : ℤ) - L i j ∨
          (((if l = [] then rc else b) : ℕ) : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % (l ++ List.replicate rc 5).getD i 0)) := by
  intro l
  induction l with
  | nil =>
    intro b _ _ _ _
    have := core rc e (fun (i j : ℕ) => if j = 0 then i else if j = 1 then 4 * rc - 1 - e - 2 * i else if j = 2 then 2 * rc - 1 - i
      else if j = 3 then 2 * rc + e + 2 * i else 5 * rc - 1 - i) (fun _ _ => rfl) hr hre
    refine ⟨fun (i j : ℕ) => if j = 0 then i else if j = 1 then 4 * rc - 1 - e - 2 * i else if j = 2 then 2 * rc - 1 - i
      else if j = 3 then 2 * rc + e + 2 * i else 5 * rc - 1 - i, ?_⟩
    simpa only [List.nil_append, if_true] using this
  | cons k l ih =>
    intro b hb hk hc hlen
    obtain ⟨L, h1, h2, h3, h4⟩ := ih (b + 1) (by omega)
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))
      (fun i hi => by have := hc (i + 1) (by simp; omega); rw [List.getD_cons_succ] at this; omega)
      (by simp at hlen; omega)
    obtain ⟨hk3, hk2, hkt⟩ := hk k List.mem_cons_self
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hb0 := hc 0 (by simp)
    rw [List.getD_cons_zero] at hb0
    have hbm : b ≤ m := by omega
    have hpar : (m + b) % 2 = 0 ∨ 2 ≤ b := by omega
    have hsum : 5 * rc ≤ (l ++ List.replicate rc 5).sum := by
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul]; omega
    have hT : b < (if l = [] then rc else b + 1) := by
      split_ifs with hl
      · subst hl; simp at hlen; omega
      · omega
    have := stepc _ _ m b L h1 h2 h3 h4 (by omega) hbm hpar hT (by omega)
    simpa only [List.cons_append, List.cons_ne_nil, if_false] using this

/-- Wrap the circuits of `l` around the core `rc C_7`, the `i`-th one closing with `-(b + i)`. -/
theorem build7c (rc : ℕ) (hodd : rc % 2 = 1) :
    ∀ l : List ℕ, ∀ b : ℕ, 1 ≤ b → (∀ k ∈ l, 3 ≤ k ∧ k % 2 = 1 ∧ (k - 1) / 2 ≤ 7 * rc) →
    (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
      (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) → b + l.length ≤ rc + 1 →
    ∃ L : ℕ → ℕ → ℕ,
      (∀ i j, i < (l ++ List.replicate rc 7).length → j < (l ++ List.replicate rc 7).getD i 0 → L i j < (l ++ List.replicate rc 7).sum) ∧
      (∀ i j i' j', i < (l ++ List.replicate rc 7).length → j < (l ++ List.replicate rc 7).getD i 0 → i' < (l ++ List.replicate rc 7).length →
        j' < (l ++ List.replicate rc 7).getD i' 0 → L i j = L i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < (l ++ List.replicate rc 7).length → j < (l ++ List.replicate rc 7).getD i 0 → i' < (l ++ List.replicate rc 7).length →
        j' < (l ++ List.replicate rc 7).getD i' 0 →
        (L i ((j + 1) % (l ++ List.replicate rc 7).getD i 0) : ℤ) - L i j =
          (L i' ((j' + 1) % (l ++ List.replicate rc 7).getD i' 0) : ℤ) - L i' j' → i = i' ∧ j = j') ∧
      (∀ i j i' j', i < (l ++ List.replicate rc 7).length → j < (l ++ List.replicate rc 7).getD i 0 → i' < (l ++ List.replicate rc 7).length →
        j' < (l ++ List.replicate rc 7).getD i' 0 →
        (L i ((j + 1) % (l ++ List.replicate rc 7).getD i 0) : ℤ) - L i j +
          ((L i' ((j' + 1) % (l ++ List.replicate rc 7).getD i' 0) : ℤ) - L i' j') = 0 →
        (((if l = [] then rc + 1 else b) : ℕ) : ℤ) ≤ (L i ((j + 1) % (l ++ List.replicate rc 7).getD i 0) : ℤ) - L i j ∨
          (((if l = [] then rc + 1 else b) : ℕ) : ℤ) ≤ (L i j : ℤ) - L i ((j + 1) % (l ++ List.replicate rc 7).getD i 0)) := by
  intro l
  induction l with
  | nil =>
    intro b _ _ _ _
    have := core7 rc (fun (i j : ℕ) => if j = 0 then i else if j = 1 then 7 * rc - 2 - 2 * i else if j = 2 then 2 * rc - 1 - i
      else if j = 3 then 3 * rc + i else if j = 4 then 5 * rc - 1 - i else if j = 5 then 2 * rc + i
      else 5 * rc + 1 + 2 * i) (fun _ _ => rfl) hodd
    refine ⟨fun (i j : ℕ) => if j = 0 then i else if j = 1 then 7 * rc - 2 - 2 * i else if j = 2 then 2 * rc - 1 - i
      else if j = 3 then 3 * rc + i else if j = 4 then 5 * rc - 1 - i else if j = 5 then 2 * rc + i
      else 5 * rc + 1 + 2 * i, ?_⟩
    simpa only [List.nil_append, if_true] using this
  | cons k l ih =>
    intro b hb hk hc hlen
    obtain ⟨L, h1, h2, h3, h4⟩ := ih (b + 1) (by omega)
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))
      (fun i hi => by have := hc (i + 1) (by simp; omega); rw [List.getD_cons_succ] at this; omega)
      (by simp at hlen; omega)
    obtain ⟨hk3, hk2, hkt⟩ := hk k List.mem_cons_self
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hb0 := hc 0 (by simp)
    rw [List.getD_cons_zero] at hb0
    have hbm : b ≤ m := by omega
    have hpar : (m + b) % 2 = 0 ∨ 2 ≤ b := by omega
    have hsum : 7 * rc ≤ (l ++ List.replicate rc 7).sum := by
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul]; omega
    have hT : b < (if l = [] then rc + 1 else b + 1) := by
      split_ifs with hl
      · subst hl; simp at hlen; omega
      · omega
    have := stepc _ _ m b L h1 h2 h3 h4 (by omega) hbm hpar hT (by omega)
    simpa only [List.cons_append, List.cons_ne_nil, if_false] using this

/-- The three families: the core is the longest circuit, `rc C₅` or `rc C₇`; the other
circuits, listed outermost first as `l`, close with `-b, -(b+1), …`. -/
theorem families (ks : List ℕ) (hodd : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1)
    (h : (∃ l : List ℕ, ∃ top b : ℕ, (l ++ [top]).Perm ks ∧ 9 ≤ top ∧ 1 ≤ b ∧ (∀ k ∈ l, k ≤ top) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ (top - 1) / 2) ∨
      (∃ l : List ℕ, ∃ rc b : ℕ, (l ++ List.replicate rc 5).Perm ks ∧ 2 ≤ rc ∧ rc % 3 ≠ 0 ∧ 1 ≤ b ∧
        (∀ k ∈ l, (k - 1) / 2 ≤ 5 * rc) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ rc) ∨
      (∃ l : List ℕ, ∃ rc b : ℕ, (l ++ List.replicate rc 7).Perm ks ∧ rc % 2 = 1 ∧ 1 ≤ b ∧
        (∀ k ∈ l, (k - 1) / 2 ≤ 7 * rc) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ rc + 1)) : HasGDL ks := by
  rcases h with ⟨l, top, b, hp, htop, hb, hlt, hc, hl⟩ | ⟨l, rc, b, hp, hr, h3, hb, hlt, hc, hl⟩ |
      ⟨l, rc, b, hp, hr, hb, hlt, hc, hl⟩
  · have htk : top ∈ ks := hp.mem_iff.mp (by simp)
    obtain ⟨L, h1, h2, h3, -⟩ := buildc1 top htop (hodd top htk).2 l b hb
      (fun k hk => by
        have := hodd k (hp.mem_iff.mp (List.mem_append_left _ hk))
        exact ⟨this.1, this.2, hlt k hk⟩) hc hl
    exact inv_perm hp L h1 h2 h3
  · have hre : rc % 3 = 1 ∧ (if rc % 3 = 1 then 0 else 1) = 0 ∨
        rc % 3 = 2 ∧ (if rc % 3 = 1 then 0 else 1) = 1 := by split_ifs <;> omega
    obtain ⟨L, h1, h2, h3, -⟩ := build5c rc _ hr hre l b hb
      (fun k hk => by
        have := hodd k (hp.mem_iff.mp (List.mem_append_left _ hk))
        exact ⟨this.1, this.2, hlt k hk⟩) hc hl
    exact inv_perm hp L h1 h2 h3
  · obtain ⟨L, h1, h2, h3, -⟩ := build7c rc hr l b hb
      (fun k hk => by
        have := hodd k (hp.mem_iff.mp (List.mem_append_left _ hk))
        exact ⟨this.1, this.2, hlt k hk⟩) hc hl
    exact inv_perm hp L h1 h2 h3

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 ks hs hlen hsum hodd
  have hodd3 : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1 := fun k hk => ⟨by have := hodd k hk; omega, (hodd k hk).2⟩
  by_cases hnd : ks.Nodup
  · by_cases h9 : ∃ k ∈ ks, 9 ≤ k
    · exact distinct ks hnd hodd3 h9
    · push Not at h9
      have hsub : ks ⊆ [5, 7] := by
        intro k hk
        have := hodd k hk
        have := h9 k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      have := (hnd.subperm hsub).length_le
      simp at this
      omega
  by_cases fc : ((∃ l : List ℕ, ∃ top b : ℕ, (l ++ [top]).Perm ks ∧ 9 ≤ top ∧ 1 ≤ b ∧ (∀ k ∈ l, k ≤ top) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ (top - 1) / 2) ∨
        (∃ l : List ℕ, ∃ rc b : ℕ, (l ++ List.replicate rc 5).Perm ks ∧ 2 ≤ rc ∧ rc % 3 ≠ 0 ∧ 1 ≤ b ∧
        (∀ k ∈ l, (k - 1) / 2 ≤ 5 * rc) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ rc) ∨
        (∃ l : List ℕ, ∃ rc b : ℕ, (l ++ List.replicate rc 7).Perm ks ∧ rc % 2 = 1 ∧ 1 ≤ b ∧
        (∀ k ∈ l, (k - 1) / 2 ≤ 7 * rc) ∧
        (∀ i, i < l.length → b + i ≤ (l.getD i 0 - 1) / 2 ∧
          (((l.getD i 0 - 1) / 2 + b + i) % 2 = 0 ∨ 2 ≤ b + i)) ∧ b + l.length ≤ rc + 1))
  · exact families ks hodd3 fc
  by_cases hc : ks.count 5 ≤ 3 ∧ ks.count 7 ≤ 3
  · exact h1 ks hs hlen hsum hodd hnd hc.1 hc.2 fc
  · exact h2 ks hs hlen hsum hodd hnd (by omega) fc

end

end OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R1_H2_R1
