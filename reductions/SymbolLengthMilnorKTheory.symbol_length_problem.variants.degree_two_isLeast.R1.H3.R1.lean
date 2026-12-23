import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1

/-! One-step compression for the Becher–Hoffmann symbol length problem.

Write {a,b} for a degree-two Milnor symbol modulo p. With n pairs (aᵢ,bᵢ)
already present, an additional {x,y} can be absorbed if x is a monomial
in y and the old slots modulo p-th powers. Explicitly, replace the old
slots by (aᵢ y^(−sᵢ), bᵢ y^rᵢ). Slot exchange and reindexing permit any
entry to be the pivot. The remaining rational-function-field problem only
concerns n+1 pairs with independent slot classes modulo p-th powers.
-/

-- Credit: @csjune
namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H3_R1

open MilnorK

/-- Alternating slot exchange and the explicit absorption identity over every complex field. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℂ F] (p : ℕ), 0 < p →
    (∀ a b : Fˣ, of p a * of p b = of p b * of p a⁻¹) ∧
    ∀ (n : ℕ) (a b : Fin n → Fˣ) (y w : Fˣ) (d : ℕ) (r s : Fin n → ℕ),
      (∑ i, of p (a i) * of p (b i)) +
          of p (w ^ p * y ^ d * ∏ i, (a i) ^ r i * (b i) ^ s i) * of p y =
        ∑ i, of p (a i * (y ^ s i)⁻¹) * of p (b i * y ^ r i)

/-- It suffices to find a presentation with a dependent slot for tuples in
which no slot is initially a monomial in the others modulo p-th powers.
The Boolean chooses either orientation of the pivot pair. -/
def H2 : Prop :=
  ∀ (n p : ℕ), 2 ≤ n → p.Prime →
    let F := MvRatFunc (Fin (n + 1)) ℂ
    ∀ a b : Fin (n + 1) → Fˣ,
      (∀ (i : Fin (n + 1)) (flip : Bool) (w : Fˣ) (d : ℕ) (r s : Fin n → ℕ),
        (if flip then b i else a i) ≠ w ^ p * (if flip then (a i)⁻¹ else b i) ^ d *
          ∏ j, (a (i.succAbove j)) ^ r j * (b (i.succAbove j)) ^ s j) →
      ∃ (A B : Fin n → Fˣ) (y w : Fˣ) (d : ℕ) (r s : Fin n → ℕ),
        ∑ i, of p (a i) * of p (b i) =
          (∑ i, of p (A i) * of p (B i)) +
            of p (w ^ p * y ^ d * ∏ i, (A i) ^ r i * (B i) ^ s i) * of p y

theorem width_of_compression {F : Type*} [Field F] (p n : ℕ)
    (shorten : ∀ a b : Fin (n + 1) → Fˣ, ∃ u v : Fin n → Fˣ,
      ∑ i, of p (a i) * of p (b i) = ∑ i, of p (u i) * of p (v i)) :
    n ∈ symbolLengthBounds F p 2 := by
  intro z hz
  let R : MilnorK F p → Prop := fun t => ∃ a b : Fin n → Fˣ,
    t = ∑ i, of p (a i) * of p (b i)
  have add_pair (x y : Fˣ) {t : MilnorK F p} (ht : R t) : R (of p x * of p y + t) := by
    obtain ⟨a, b, rfl⟩ := ht
    obtain ⟨u, v, h⟩ := shorten (Fin.cons x a) (Fin.cons y b)
    exact ⟨u, v, by simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using h⟩
  have gen (s : Fin 2 → Fˣ) : symbol p s = of p (s 0) * of p (s 1) := by simp [symbol_succ]
  have rep : R z := by
    apply AddSubgroup.closure_induction_left (p := fun t _ => R t) _ _ _ hz
    · exact ⟨fun _ => 1, fun _ => 1, by simp⟩
    · rintro _ ⟨s, rfl⟩ y _ hy
      rw [gen]
      exact add_pair _ _ hy
    · rintro _ ⟨s, rfl⟩ y _ hy
      have neg : -((of p (s 0)) * of p (s 1)) = of p ((s 0)⁻¹) * of p (s 1) := by
        rw [of_inv]
        exact ((AddMonoidHom.mulRight (of p (s 1))).map_neg (of p (s 0))).symm
      rw [gen, neg]
      exact add_pair _ _ hy
  obtain ⟨a, b, heq⟩ := rep
  exact ⟨n, le_rfl, fun i => ![a i, b i], by simpa only [symbol_pair] using heq⟩

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1.H3 := by
  intro algebra field_cases m p hm hp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  let F := MvRatFunc (Fin (n + 1)) ℂ
  obtain ⟨swap, absorb⟩ := algebra F p hp.pos
  apply width_of_compression p n
  intro a b
  classical
  by_cases independent : ∀ (i : Fin (n + 1)) (flip : Bool) (w : Fˣ) (d : ℕ) (r s : Fin n → ℕ),
      (if flip then b i else a i) ≠ w ^ p * (if flip then (a i)⁻¹ else b i) ^ d *
        ∏ j, (a (i.succAbove j)) ^ r j * (b (i.succAbove j)) ^ s j
  · obtain ⟨A, B, y, w, d, r, s, eq⟩ := field_cases n p (by omega) hp a b independent
    exact ⟨fun i => A i * (y ^ s i)⁻¹, fun i => B i * y ^ r i, eq.trans (absorb n A B y w d r s)⟩
  · push Not at independent
    obtain ⟨i, flip, w, d, r, s, rel⟩ := independent
    let A := fun j => a (i.succAbove j)
    let B := fun j => b (i.succAbove j)
    let x := if flip then b i else a i
    let y := if flip then (a i)⁻¹ else b i
    have pivot : of p (a i) * of p (b i) = of p x * of p y := by
      cases flip
      · rfl
      · exact swap _ _
    change x = w ^ p * y ^ d * ∏ j, (A j) ^ r j * (B j) ^ s j at rel
    refine ⟨fun j => A j * (y ^ s j)⁻¹, fun j => B j * y ^ r j, ?_⟩
    calc
      ∑ j, of p (a j) * of p (b j) =
          (∑ j, of p (A j) * of p (B j)) + of p (a i) * of p (b i) := by
            exact (Fin.sum_univ_succAbove (fun j => of p (a j) * of p (b j)) i).trans (add_comm _ _)
      _ = _ := by
        rw [pivot, rel]
        exact absorb n A B y w d r s

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H3_R1
