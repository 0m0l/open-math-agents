import OMAReductions.R_oeis_a007063_R1_H1_R3

-- Reduction oeis-a007063.R1.H1.R3.H1.R1 of step oeis-a007063.R1.H1.R3.H1

namespace OMA.R_oeis_a007063_R1_H1_R3_H1_R1

open OMA.R_oeis_a007063_R1_H1_R3

/-!
Before the residual `r` enters the winning band `[2*n + 2, 2*n + 5]` (where `n = i + t`),
the two transitions `s = 2*r` and `s = 2*r - (4*n + 3)` never both lie in `[0, 4*(n+1) + 7]`.
Hence the binary subset `B` in `OMA.R_oeis_a007063_R1_H1_R3.H1` is uniquely forced at
every step prior to the first hit.

This reduction:
1. Formulates the canonical deterministic residual orbit via `Nat.rec` (no extra `def`s).
2. Proves `orbit_bounds`, `orbit_word`, `orbit_unique`, and the exact equivalence
   `exists_word_iff_orbit`, completely eliminating the existential quantifier over
   arbitrary subsets `B : Finset ℕ`.
3. Splits the remaining deterministic orbit reachability statement into even seeds
   `d ∈ {4, 6}` (`H1`) and odd seeds `d ∈ {5, 7}` (`H2`).
-/

/-- Deterministic orbit reachability for even seeds `d ∈ {4, 6}` (no `B` quantifier). -/
def H1 : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ d ∈ ({4, 6} : Finset ℕ), d ≤ 2 * i + 2 →
    let orb := Nat.rec (motive := fun _ => ℕ) d
      (fun t r => if 2 * r ≤ 4 * (i + t + 1) + 7 then 2 * r else 2 * r - (4 * (i + t) + 3))
    ∃ t : ℕ, 2 * (i + t) + 2 ≤ orb t ∧ orb t ≤ 2 * (i + t) + 5

/-- Deterministic orbit reachability for odd seeds `d ∈ {5, 7}` (no `B` quantifier). -/
def H2 : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ d ∈ ({5, 7} : Finset ℕ), d ≤ 2 * i + 2 →
    let orb := Nat.rec (motive := fun _ => ℕ) d
      (fun t r => if 2 * r ≤ 4 * (i + t + 1) + 7 then 2 * r else 2 * r - (4 * (i + t) + 3))
    ∃ t : ℕ, 2 * (i + t) + 2 ≤ orb t ∧ orb t ≤ 2 * (i + t) + 5

/-- One deterministic step preserves the upper bound `r ≤ 4*n + 7`. -/
lemma step_le (n r : ℕ) (hr : r ≤ 4 * n + 7) :
    (if 2 * r ≤ 4 * (n + 1) + 7 then 2 * r else 2 * r - (4 * n + 3)) ≤ 4 * (n + 1) + 7 := by
  split_ifs with h
  · exact h
  · omega

/-- One deterministic step always produces a valid binary transition. -/
lemma step_digit (n r : ℕ) :
    (if 2 * r ≤ 4 * (n + 1) + 7 then 2 * r else 2 * r - (4 * n + 3)) = 2 * r ∨
    (if 2 * r ≤ 4 * (n + 1) + 7 then 2 * r else 2 * r - (4 * n + 3)) + (4 * n + 3) = 2 * r := by
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr (by omega)

/-- Outside the winning band `[2*n+2, 2*n+5]`, the deterministic step is the unique
valid transition landing in `[0, 4*(n+1)+7]`. -/
lemma step_unique (n r x : ℕ)
    (hmiss : r < 2 * n + 2 ∨ 2 * n + 5 < r)
    (hx : x ≤ 4 * (n + 1) + 7)
    (digit : x = 2 * r ∨ x + (4 * n + 3) = 2 * r) :
    x = if 2 * r ≤ 4 * (n + 1) + 7 then 2 * r else 2 * r - (4 * n + 3) := by
  split_ifs with h
  · rcases digit with hd | hd <;> omega
  · rcases digit with hd | hd <;> omega

/-- Every point of the canonical orbit stays in `[0, 4*(i+t)+7]`. -/
lemma orbit_bounds (i d : ℕ) (f : ℕ → ℕ)
    (hf0 : f 0 = d)
    (hfs : ∀ t, f (t + 1) = if 2 * f t ≤ 4 * (i + t + 1) + 7 then 2 * f t else 2 * f t - (4 * (i + t) + 3))
    (hd : d ≤ 4 * i + 7) (t : ℕ) :
    f t ≤ 4 * (i + t) + 7 := by
  induction t with
  | zero => simpa [hf0] using hd
  | succ t ih =>
    rw [hfs t, show i + (t + 1) = (i + t) + 1 by omega]
    exact step_le (i + t) (f t) ih

/-- Every point of the canonical orbit is realized by a weighted binary subset sum. -/
lemma orbit_word (i d : ℕ) (f : ℕ → ℕ)
    (hf0 : f 0 = d)
    (hfs : ∀ t, f (t + 1) = if 2 * f t ≤ 4 * (i + t + 1) + 7 then 2 * f t else 2 * f t - (4 * (i + t) + 3))
    (t : ℕ) :
    ∃ B : Finset ℕ, B ⊆ Finset.range t ∧
      f t + (∑ j ∈ B, 2 ^ (t - 1 - j) * (4 * (i + j) + 3)) = 2 ^ t * d := by
  induction t with
  | zero =>
    exact ⟨∅, Finset.Subset.refl _, by simp [hf0]⟩
  | succ t ih =>
    exact extend_word i t d (f t) (f (t + 1)) ih (by rw [hfs t]; exact step_digit (i + t) (f t))

/-- Until the canonical orbit first enters `[2*(i+u)+2, 2*(i+u)+5]`, it is the unique
residual in `[0, 4*(i+t)+7]` realized by any subset `B ⊆ range t`. -/
lemma orbit_unique (i d : ℕ) (f : ℕ → ℕ)
    (hf0 : f 0 = d)
    (hfs : ∀ t, f (t + 1) = if 2 * f t ≤ 4 * (i + t + 1) + 7 then 2 * f t else 2 * f t - (4 * (i + t) + 3))
    (t : ℕ)
    (avoid : ∀ u < t, f u < 2 * (i + u) + 2 ∨ 2 * (i + u) + 5 < f u)
    (x : ℕ) (hx : x ≤ 4 * (i + t) + 7) :
    (∃ B : Finset ℕ, B ⊆ Finset.range t ∧
      x + (∑ j ∈ B, 2 ^ (t - 1 - j) * (4 * (i + j) + 3)) = 2 ^ t * d) ↔
    x = f t := by
  induction t generalizing x with
  | zero =>
    simp [hf0]
  | succ t ih =>
    constructor
    · intro hw
      have hx' : x ≤ 4 * (i + t + 1) + 7 := by
        simpa [Nat.add_assoc] using hx
      obtain ⟨r, hr, digit, word⟩ := trim_word i t d x hx' hw
      have req : r = f t :=
        (ih (fun u hu => avoid u (by omega)) r hr).mp word
      subst req
      rw [hfs t]
      exact step_unique (i + t) (f t) x (avoid t (by omega)) hx' digit
    · rintro rfl
      exact orbit_word i d f hf0 hfs (t + 1)

/-- Exact equivalence: the parent subset-sum reachability condition holds if and only if
the canonical deterministic orbit `f` enters `[2*(i+t)+2, 2*(i+t)+5]`. -/
theorem exists_word_iff_orbit (i d : ℕ) (f : ℕ → ℕ)
    (hf0 : f 0 = d)
    (hfs : ∀ t, f (t + 1) = if 2 * f t ≤ 4 * (i + t + 1) + 7 then 2 * f t else 2 * f t - (4 * (i + t) + 3)) :
    (∃ t c : ℕ, c ≤ 3 ∧ ∃ B : Finset ℕ, B ⊆ Finset.range t ∧
      2 * (i + t) + 2 + c + (∑ j ∈ B, 2 ^ (t - 1 - j) * (4 * (i + j) + 3)) = 2 ^ t * d) ↔
    (∃ t : ℕ, 2 * (i + t) + 2 ≤ f t ∧ f t ≤ 2 * (i + t) + 5) := by
  constructor
  · rintro ⟨t, c, hc, B, hb, heq⟩
    by_contra hno
    push Not at hno
    have avoid : ∀ u < t, f u < 2 * (i + u) + 2 ∨ 2 * (i + u) + 5 < f u := by
      intro u _
      by_cases hle : 2 * (i + u) + 2 ≤ f u
      · exact Or.inr (hno u hle)
      · exact Or.inl (by omega)
    have hx : 2 * (i + t) + 2 + c ≤ 4 * (i + t) + 7 := by omega
    have hEq := (orbit_unique i d f hf0 hfs t avoid (2 * (i + t) + 2 + c) hx).mp ⟨B, hb, heq⟩
    have hgt := hno t (by omega)
    omega
  · rintro ⟨t, hlo, hhi⟩
    refine ⟨t, f t - (2 * (i + t) + 2), by omega, ?_⟩
    obtain ⟨B, hb, heq⟩ := orbit_word i d f hf0 hfs t
    refine ⟨B, hb, ?_⟩
    omega

/-- Combine the even-seed (`d ∈ {4, 6}`) and odd-seed (`d ∈ {5, 7}`) deterministic orbit
hypotheses to prove `OMA.R_oeis_a007063_R1_H1_R3.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R3.H1 := by
  intro hEven hOdd i d hi h4 h7 hle
  let orb := Nat.rec (motive := fun _ => ℕ) d
    (fun t r => if 2 * r ≤ 4 * (i + t + 1) + 7 then 2 * r else 2 * r - (4 * (i + t) + 3))
  have horb : ∃ t : ℕ, 2 * (i + t) + 2 ≤ orb t ∧ orb t ≤ 2 * (i + t) + 5 := by
    have hd_cases : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl
    · exact hEven i hi 4 (by simp) hle
    · exact hOdd i hi 5 (by simp) hle
    · exact hEven i hi 6 (by simp) hle
    · exact hOdd i hi 7 (by simp) hle
  exact (exists_word_iff_orbit i d orb rfl (fun _ => rfl)).mpr horb

end OMA.R_oeis_a007063_R1_H1_R3_H1_R1
