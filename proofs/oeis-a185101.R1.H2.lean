import OMAReductions.R_oeis_a185101_R1

open OMA.S_oeis_a185101

namespace A185101Lift

private theorem oneTerm (x : ℕ) (hx : IsNoncomposite x) :
    ∃ S : Finset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, IsNoncomposite t) ∧ ∑ t ∈ S, t = x := by
  exact ⟨{x}, by simp, by simpa using hx, by simp⟩

private theorem twoTerms (x y : ℕ) (hxy : x ≠ y)
    (hx : IsNoncomposite x) (hy : IsNoncomposite y) :
    ∃ S : Finset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, IsNoncomposite t) ∧ ∑ t ∈ S, t = x + y := by
  refine ⟨{x, y}, by simp [hxy], ?_, by simp [hxy]⟩
  simpa using And.intro hx hy

private theorem threeTerms (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : IsNoncomposite x) (hy : IsNoncomposite y) (hz : IsNoncomposite z) :
    ∃ S : Finset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, IsNoncomposite t) ∧
      ∑ t ∈ S, t = x + y + z := by
  refine ⟨{x, y, z}, by simp [hxy, hxz, hyz], ?_, by simp [hxy, hxz, hyz, Nat.add_assoc]⟩
  simpa using And.intro hx (And.intro hy hz)

/-- Replace a repeated 3 by 1 and 5. The two collisions left by this
replacement are the primes 7 and 11. -/
private theorem addSix (x : ℕ) (hx : IsNoncomposite x) :
    ∃ S : Finset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, IsNoncomposite t) ∧ ∑ t ∈ S, t = x + 6 := by
  by_cases h1 : x = 1
  · subst x
    exact oneTerm 7 (Or.inr (by decide))
  by_cases h5 : x = 5
  · subst x
    exact oneTerm 11 (Or.inr (by decide))
  simpa only [show x + 6 = 1 + 5 + x by omega] using
    threeTerms 1 5 x (by decide) (Ne.symm h1) (Ne.symm h5)
      (Or.inl rfl) (Or.inr (by decide)) hx

theorem liftOddPair : OMA.R_oeis_a185101_R1.H2 := by
  intro a b hab ha hb hpa hpb d hd
  have hne := ne_of_lt hab
  rcases hd with rfl | rfl
  · by_cases h1 : a = 1
    · subst a
      simpa only [show 1 + b + 1 = 2 + b by omega] using
        twoTerms 2 b (by omega) (Or.inr (by decide)) hpb
    · exact threeTerms a b 1 hne h1 (by omega) hpa hpb (Or.inl rfl)
  · by_cases h3a : a = 3
    · subst a
      simpa only [show 3 + b + 3 = b + 6 by omega] using addSix b hpb
    by_cases h3b : b = 3
    · subst b
      simpa only [show a + 3 + 3 = a + 6 by omega] using addSix a hpa
    exact threeTerms a b 3 hne h3a h3b hpa hpb (Or.inr (by decide))

end A185101Lift

theorem OMA.solution : OMA.R_oeis_a185101_R1.H2 := by
  exact A185101Lift.liftOddPair
