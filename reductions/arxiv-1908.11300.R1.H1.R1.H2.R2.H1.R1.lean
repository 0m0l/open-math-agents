import OMAReductions.R_arxiv_1908_11300_R1_H1_R1_H2_R2

-- Reduction arxiv-1908.11300.R1.H1.R1.H2.R2.H1.R1 of step arxiv-1908.11300.R1.H1.R1.H2.R2.H1
-- Credit: @lettucrisp

/-!
# Repeated lengths, all circuits of length at least `5`: layers with distinct closing values

The step asks for a graceful difference labeling (gdl) of every union of at least three odd
circuits of length at least `5` with a repeated length (arXiv:1908.11300, the case left open).
This reduction proves it whenever the circuits can be wrapped around one of three cores with
distinct closing values (`families`, see below). Examples: `C₉ + 2 C₇ + C₁₁ + C₁₃` (core `C₁₃`),
`6 C₅ + 2 C₇` (core `5 C₅`, then `C₇, C₅, C₇` closing with `-1, -2, -3`), `r C₅` for
`r ≥ 4`, `r C₇` for `r ≥ 3`. It leaves the lists outside the three families:

* `H1`: at most three pentagons and at most three heptagons;
* `H2`: at least four pentagons or four heptagons.

## The construction

A layer around a gdl of size `S`, as in the parent reduction `R2`: a new circuit `C_{2m+1}`
takes the low labels `0, …, m` at its even positions and the high labels `2m+S, 2m+S-1, …` at
its odd positions, and the old labels move up by `m+1`. Every arc between a low and a high label
has a difference of size between `S+1` and `2m+S`, one sign per size. `R2` visits the low labels
in increasing order, so the layer closes with `-m`; here they may be visited in any order `lo`
ending at `c` (`layerg`), so the layer closes with `-c` for any `1 ≤ c ≤ m` (`lo_exists`:
`0, …, c-1, c+1, …, m, c` if `m + c` is even, `0, …, c-2, c+1, …, m, c-1, c` otherwise, which
needs `c ≥ 2`). With the closing values decreasing outwards, the invariant of `R2` (two opposite
differences only from size `T` on) carries over with `T = c`, and `R2`'s `reflect` handles a
taken `-c` (`stepc`). So circuits of equal length can be wrapped one after another.

Three cores (`families`), each a gdl whose opposite differences have size at least `T`:
* the longest circuit `C_top`, `top ≥ 9` (`R2`'s `build`), `T = (top - 1) / 2`;
* `rc C₅`, `rc ≢ 0 (mod 3)`: pentagon `i` gets `i, 4rc-1-e-2i, 2rc-1-i, 2rc+e+2i, 5rc-1-i`
  (`e = 0` for `rc ≡ 1`, `e = 1` for `rc ≡ 2`); the positive differences are told apart by
  their residues mod `3`, the negative ones lie in `[-2rc+e, -rc-1+e]` and `[-5rc+1, -3rc-1]`;
  `T = rc`;
* `rc C₇`, `rc` odd: heptagon `i` gets `i, 7rc-2-2i, 2rc-1-i, 3rc+i, 5rc-1-i, 2rc+i, 5rc+1+2i`;
  the positive differences are told apart by parity and range, the negative ones have size at
  least `rc + 1`; `T = rc + 1`.

The other circuits, listed outermost first as `l`, close with `-b, -(b+1), …, -(b + |l| - 1)`;
this needs the `i`-th of them to have half-length at least `b + i` (and an odd half-length when
it closes with `-1`), and `b + |l| ≤ T`.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R2_H1_R1

open OMA.S_arxiv_1908_11300 OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R2

/-- Outside the three families, with at most three pentagons and at most three heptagons. -/
def H1 : Prop := ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 5 ≤ k ∧ k % 2 = 1) → ¬ ks.Nodup →
    ks.count 5 ≤ 3 → ks.count 7 ≤ 3 →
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

/-- Outside the three families, with at least four pentagons or four heptagons. -/
def H2 : Prop := ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 5 ≤ k ∧ k % 2 = 1) → ¬ ks.Nodup →
    (4 ≤ ks.count 5 ∨ 4 ≤ ks.count 7) →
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

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 ks hlen hodd hnd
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
  · exact families ks (fun k hk => ⟨by have := hodd k hk; omega, (hodd k hk).2⟩) fc
  by_cases hc : ks.count 5 ≤ 3 ∧ ks.count 7 ≤ 3
  · exact h1 ks hlen hodd hnd hc.1 hc.2 fc
  · exact h2 ks hlen hodd hnd (by omega) fc

end

end OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R2_H1_R1
