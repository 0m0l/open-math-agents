import OMAStatements.S_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients

/-!
Expand three alternating factors against a generating function for nonnegative
three-dimensional tables. The margin equations add the permuted staircase
before comparing exponents, so negative residual margins give no tables.

The first input is a signed coefficient identity. The second asks for a
pairing on these explicit tables and a uniform encoding of its positive
fixed points. Only recognition of the encoded survivors needs to be efficient.
-/

open scoped Classical
open OMA.S_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients

namespace OMA.R_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients_R1

def H1 : Prop :=
  ∀ (n : ℕ) (lam μ ν : Nat.Partition n),
    let P := Equiv.Perm (Fin n)
    let X := P × P × P × (Fin n → Fin n → Fin n → Fin (n + 1))
    let w := fun x : X =>
      ((↑(Equiv.Perm.sign x.1 * Equiv.Perm.sign x.2.1 * Equiv.Perm.sign x.2.2.1) : ℤ) : ℚ)
    let tables := Finset.univ.filter fun x : X =>
      let a := x.2.2.2
      (∀ i, (∑ j, ∑ k, (a i j k).val) + (n - 1 - (x.1 i).val) = shiftedExponents lam i) ∧
      (∀ j, (∑ i, ∑ k, (a i j k).val) + (n - 1 - (x.2.1 j).val) = shiftedExponents μ j) ∧
      (∀ k, (∑ i, ∑ j, (a i j k).val) + (n - 1 - (x.2.2.1 k).val) = shiftedExponents ν k)
    kronecker lam μ ν = ∑ x ∈ tables, w x

def H2 : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : (List Bool × List Bool) → Bool),
    IsPolyTimeVerifier verify ∧
    ∀ (n : ℕ) (lam μ ν : Nat.Partition n),
    let P := Equiv.Perm (Fin n)
    let X := P × P × P × (Fin n → Fin n → Fin n → Fin (n + 1))
    let w := fun x : X =>
      ((↑(Equiv.Perm.sign x.1 * Equiv.Perm.sign x.2.1 * Equiv.Perm.sign x.2.2.1) : ℤ) : ℚ)
    let tables := Finset.univ.filter fun x : X =>
      let a := x.2.2.2
      (∀ i, (∑ j, ∑ k, (a i j k).val) + (n - 1 - (x.1 i).val) = shiftedExponents lam i) ∧
      (∀ j, (∑ i, ∑ k, (a i j k).val) + (n - 1 - (x.2.1 j).val) = shiftedExponents μ j) ∧
      (∀ k, (∑ i, ∑ j, (a i j k).val) + (n - 1 - (x.2.2.1 k).val) = shiftedExponents ν k)
    let input := encodePartitions (lam.parts.sort (· ≥ ·))
      (μ.parts.sort (· ≥ ·)) (ν.parts.sort (· ≥ ·))
    let words := Finset.univ.filter fun b : Fin (bound.eval input.length) → Bool =>
      verify (input, List.ofFn b) = true
    ∃ flip : X → X, (∀ x ∈ tables, flip x ∈ tables) ∧
      (∀ x ∈ tables, flip (flip x) = x) ∧
      (∀ x ∈ tables, flip x ≠ x → w x + w (flip x) = 0) ∧
      (∀ x ∈ tables, flip x = x → w x = 1) ∧
      Nonempty (↥words ≃ ↥(tables.filter fun x => flip x = x))

lemma cancelPairs {X : Type} [DecidableEq X] (s : Finset X) (w : X → ℚ) (f : X → X)
    (closed : ∀ x ∈ s, f x ∈ s) (inv : ∀ x ∈ s, f (f x) = x)
    (opp : ∀ x ∈ s, f x ≠ x → w x + w (f x) = 0)
    (pos : ∀ x ∈ s, f x = x → w x = 1) :
    ∑ x ∈ s, w x = ((s.filter fun x => f x = x).card : ℚ) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun x => f x = x) w]
  have zero : ∑ x ∈ s with ¬ f x = x, w x = 0 := by
    apply Finset.sum_involution (fun x _ => f x)
    · intro x hx
      exact opp x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    · intro x hx _
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨closed x hs, fun h => hn (h.symm.trans (inv x hs))⟩
    · intro x hx
      exact inv x (Finset.mem_filter.mp hx).1
  rw [zero, add_zero]
  calc
    _ = ∑ _x ∈ s.filter (fun x => f x = x), (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact pos x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    _ = _ := by simp

theorem main : H1 → H2 → type_of% @OMA.S_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients.main := by
  rintro formula ⟨bound, verify, poly, pairing⟩
  refine ⟨bound, verify, poly, ?_⟩
  intro n lam μ ν
  obtain ⟨f, closed, inv, opp, pos, ⟨e⟩⟩ := pairing n lam μ ν
  have hc := Fintype.card_congr e
  simp only [Fintype.card_coe] at hc
  have hs := formula n lam μ ν
  dsimp only at hs
  rw [hs, cancelPairs _ _ f closed inv opp pos]
  exact congrArg Nat.cast hc

end OMA.R_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients_R1
