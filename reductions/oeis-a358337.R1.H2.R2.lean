import OMAReductions.R_oeis_a358337_R1

-- Reduction oeis-a358337.R1.H2.R2 of step oeis-a358337.R1.H2
-- Credit: @a458312
-- Related work: @evelyn-pearce3, notes 1527609 and 1529303 (density,
-- forced diamond). The two simultaneous pins are at prescribed sites.

namespace OMA.R_oeis_a358337_R1_H2_R2

open OMA.S_oeis_a358337

/-!
Prescribed labels and controlled inverse growth. D(r) is the l1 ball.
H1 asks for two independent prescribed values just TWO layers beyond
a frozen diamond, together with a bound on every other inverse image.
H2 compares actual permutations only, using changes on an inner prefix.
Neither the position of the prescribed value nor its direction is variable.
-/

/-- Extend the unchanged diamond, with prescribed values at opposite
axial sites. The inverse bound in particular guarantees surjectivity. -/
def H1 : Prop :=
  let rad := fun i : ℕ => |(spiralCell i).1| + |(spiralCell i).2|
  ∀ (a : ℕ → ℤ), IsSumSpiral a → ∀ (r : ℕ) (z w : ℤ), z ≠ w →
    (∀ i, rad i ≤ r → a i ≠ z ∧ a i ≠ w) →
    ∃ b : ℕ → ℤ, IsSumSpiral b ∧
      (∀ i, rad i ≤ r → b i = a i) ∧
      (∃ i, spiralCell i = ((r:ℤ)+2,0) ∧ b i = z) ∧
      (∃ i, spiralCell i = (-((r:ℤ)+2),0) ∧ b i = w) ∧
      ∀ y : ℤ, ∃ i, rad i ≤ (r:ℤ)+2*|y|+4 ∧ b i = y

/-- At some radius, each permutation with the given east pin can be
improved within the prefix contained in the diamond, keeping the inverse
bound. No condition on the west pin is needed in this comparison. -/
def H2 : Prop :=
  let rad := fun i : ℕ => |(spiralCell i).1| + |(spiralCell i).2|
  ∀ z : ℤ, ∃ r : ℕ, ∀ b : ℕ → ℤ, IsSumSpiral b →
    (∃ i, spiralCell i = ((r:ℤ)+2,0) ∧ b i = z) →
    (∀ y : ℤ, ∃ i, rad i ≤ (r:ℤ)+2*|y|+4 ∧ b i = y) →
    ∃ (n : ℕ) (c : ℕ → ℤ), (∀ i ≤ n, rad i ≤ r) ∧
      IsSumSpiral c ∧ (∀ y : ℤ, ∃ i, rad i ≤ (r:ℤ)+2*|y|+4 ∧ c i = y) ∧
      (∀ i < n, b i = c i) ∧ priority (c n) < priority (b n)

lemma outside (r : ℕ) : ∃ n, (r:ℤ) < |(spiralCell n).1| + |(spiralCell n).2| := by
  let k := 2*r+1
  have h : spiralRadius (k^2) = r+1 := by
    rw [spiralRadius, pow_two, Nat.sqrt_eq]
    dsimp [k]
    omega
  have a : (spiralCell (k^2)).1 = ((r:ℤ)+1) := by
    have e : 2*(r+1)-1 = k := by dsimp [k];omega
    simp [spiralCell, h, e]
  refine ⟨k^2, ?_⟩
  rw [a]
  simp only [abs_eq_max_neg]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a358337_R1.H2 := by
  intro extend improve a ha hleast z
  by_contra miss
  obtain ⟨r,better⟩ := improve z
  obtain ⟨j,hj⟩ := outside r
  have hz (i : ℕ) : a i ≠ z := fun e => miss ⟨i,e⟩
  obtain ⟨b,hb,fix,hit,_,bound⟩ :=
    extend a ha r z (a j) (hz j).symm (fun i hi =>
      ⟨hz i,fun e => (not_lt_of_ge hi) (by rwa [ha.1 e])⟩)
  obtain ⟨n,c,small,hc,_,pref,drop⟩ := better b hb hit bound
  rw [fix n (small n le_rfl)] at drop
  exact (not_lt_of_ge (hleast c hc n (fun i hi =>
    (fix i (small i hi.le)).symm.trans (pref i hi)))) drop

end OMA.R_oeis_a358337_R1_H2_R2
