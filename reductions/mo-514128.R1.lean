import OMAStatements.S_mo_514128

-- Credit: @bigdegenenergy
namespace OMA.R_mo_514128_R1

open scoped Manifold ContDiff
open OMA.S_mo_514128 (V IsProjective TrivialCanonical Simplex Cochain face δ cup
  RepresentsThirdChernModTwo)

/-- If all degree-two cocycle squares are coboundaries, their fourth powers are
also coboundaries. This case uses only the cochain algebra, not projectivity. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    (∀ a : Cochain X 2, δ a = 0 → ∃ t : Cochain X 3, cup a a = δ t) →
    ∀ a : Cochain X 2, δ a = 0 →
      ∃ b : Cochain X 7, cup (cup a a) (cup a a) = δ b

/-- On the complementary fourfolds, the cup product vanishes on every pair
of classes in the image of the degree-two cup-square map. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X],
    IsProjective X → TrivialCanonical X →
    (∃ a : Cochain X 2, δ a = 0 ∧ ¬ ∃ t : Cochain X 3, cup a a = δ t) →
    ∀ a d : Cochain X 2, δ a = 0 → δ d = 0 →
      ∃ b : Cochain X 7, cup (cup a a) (cup d d) = δ b

lemma delta_zero (X : Type) [TopologicalSpace X] (p : ℕ) :
    δ (0 : Cochain X p) = 0 := by
  funext σ
  simp [δ]

private lemma cup_zero_right {X : Type} [TopologicalSpace X] {p q : ℕ} (a : Cochain X p) :
    cup a (0 : Cochain X q) = 0 := by
  funext σ
  simp [cup]

private lemma face_face {X : Type} [TopologicalSpace X] {p q r : ℕ}
    (σ : Simplex X r) (f : Fin (q + 1) → Fin (r + 1)) (g : Fin (p + 1) → Fin (q + 1)) :
    face (face σ f) g = face σ (f ∘ g) := by
  apply ContinuousMap.ext
  intro x
  change σ (stdSimplex.map f (stdSimplex.map g x)) = σ (stdSimplex.map (f ∘ g) x)
  rw [stdSimplex.map_comp_apply]

-- The two extra terms use the same overlapping face and cancel mod two.
private lemma glue {m n : ℕ} (f f' : Fin m → ZMod 2) (g g' : Fin n → ZMod 2)
    (s t : ZMod 2) (hf : ∀ i, f i = f' i) (hg : ∀ i, g i = g' i) (hst : s = t) :
    (∑ i, f i) + (∑ i, g i) = ((∑ i, f' i) + s) + (t + (∑ i, g' i)) := by
  simp only [hf, hg, hst]
  have ht : t + t = 0 :=
    (congrArg (t + ·) (ZMod.neg_eq_self_mod_two t)).symm.trans (add_neg_cancel t)
  symm
  calc
    _ = (∑ i, f' i) + (t + t) + (∑ i, g' i) := by ac_rfl
    _ = _ := by rw [ht, add_zero]

private lemma leibniz_fixed (X : Type) [TopologicalSpace X] :
    (∀ u v : Cochain X 2, δ (cup u v) = cup (δ u) v + cup u (δ v)) ∧
    (∀ (u : Cochain X 3) (v : Cochain X 4), δ (cup u v) = cup (δ u) v + cup u (δ v)) := by
  constructor <;> intro u v <;> funext σ <;> simp only [δ, cup, Pi.add_apply, face_face]
  all_goals
    first
    | rw [Fin.sum_univ_add (a := 4) (b := 5)]
    | rw [Fin.sum_univ_add (a := 3) (b := 3)]
    conv_rhs =>
      congr
      · congr
        · rw [Fin.sum_univ_castSucc]
        · skip
      · congr
        · skip
        · rw [Fin.sum_univ_succ]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    apply glue
    · intro i
      apply congrArg₂ (· * ·)
      · apply congrArg u
        apply congrArg (face σ)
        funext j
        fin_cases i <;> fin_cases j <;> decide
      · apply congrArg v
        apply congrArg (face σ)
        funext j
        fin_cases i <;> fin_cases j <;> decide
    · intro i
      apply congrArg₂ (· * ·)
      · apply congrArg u
        apply congrArg (face σ)
        funext j
        fin_cases i <;> fin_cases j <;> decide
      · apply congrArg v
        apply congrArg (face σ)
        funext j
        fin_cases i <;> fin_cases j <;> decide
    · apply congrArg₂ (· * ·)
      · apply congrArg u
        apply congrArg (face σ)
        funext j
        fin_cases j <;> decide
      · apply congrArg v
        apply congrArg (face σ)
        funext j
        fin_cases j <;> decide

/-- The zero-square-map case, with explicit primitive given by the cup product
of a primitive of the square and the square itself. -/
theorem square_zero_case : H1 := by
  intro X _ hz a ha
  obtain ⟨t, ht⟩ := hz a ha
  have hs : δ (cup a a) = 0 := by
    rw [(leibniz_fixed X).1 a a, ha, cup_zero_right]
    funext σ
    simp [cup]
  refine ⟨cup t (cup a a), ?_⟩
  rw [(leibniz_fixed X).2 t (cup a a), hs, cup_zero_right, add_zero, ← ht]

/-- In either case, every fourth power is a coboundary, so the zero cochain
represents the required class. Use the negative of a primitive for the sign
in the representing predicate. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_514128.main := by
  classical
  intro h1 h2 X _ _ _ _ _ _ _ hp hk
  have fourth : ∀ a : Cochain X 2, δ a = 0 →
      ∃ b : Cochain X 7, cup (cup a a) (cup a a) = δ b := by
    by_cases hz : ∀ a : Cochain X 2, δ a = 0 → ∃ t : Cochain X 3, cup a a = δ t
    · exact h1 X hz
    · push Not at hz
      obtain ⟨d, hd, hdt⟩ := hz
      intro a ha
      exact h2 X hp hk ⟨d, hd, fun ⟨t, ht⟩ => hdt t ht⟩ a a ha ha
  refine ⟨0, ⟨delta_zero X 6, ?_⟩, 0, (delta_zero X 5).symm⟩
  intro a ha
  obtain ⟨b, hb⟩ := fourth a ha
  refine ⟨-b, ?_⟩
  rw [cup_zero_right, zero_sub, hb]
  funext σ
  simp [δ]

end OMA.R_mo_514128_R1
