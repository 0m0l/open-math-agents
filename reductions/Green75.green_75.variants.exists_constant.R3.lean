import FormalConjectures.GreensOpenProblems.«75»

-- Credit: @bigdegenenergy

namespace OMA.R_Green75_green_75_variants_exists_constant_R3

open scoped Finset

/-- A centrally symmetric finite set admits an exactly balanced line. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 2 ≤ #X →
    (∃ c : ℝ × ℝ, ∀ x ∈ X, (2 * c.1 - x.1, 2 * c.2 - x.2) ∈ X) →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ Green75.imbalance X p q = 0

/-- The open remainder asks for a uniform bound only on sets with no center of symmetry. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ X : Finset (ℝ × ℝ), 2 ≤ #X →
    (¬ ∃ c : ℝ × ℝ, ∀ x ∈ X, (2 * c.1 - x.1, 2 * c.2 - x.2) ∈ X) →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ Green75.imbalance X p q ≤ C

/-- A point away from the center and its reflection determine a line whose sides are
exchanged by the reflection. -/
lemma centralSymmetry : H1 := by
  classical
  unfold H1
  intro X hX hsym
  obtain ⟨c, hc⟩ := hsym
  let r (x : ℝ × ℝ) : ℝ × ℝ := (2 * c.1 - x.1, 2 * c.2 - x.2)
  have hr (x : ℝ × ℝ) (hx : x ∈ X) : r x ∈ X := hc x hx
  have hinv (x : ℝ × ℝ) : r (r x) = x := by
    apply Prod.ext <;> dsimp [r] <;> ring
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < #X from hX)
  have hex : ∃ p ∈ X, p ≠ c := by
    by_cases ha' : a = c
    · exact ⟨b, hb, fun hb' => hab (ha'.trans hb'.symm)⟩
    · exact ⟨a, ha, ha'⟩
  obtain ⟨p, hp, hpc⟩ := hex
  have hpq : p ≠ r p := by
    intro h
    apply hpc
    apply Prod.ext
    · have h₁ := congrArg Prod.fst h
      change p.1 = 2 * c.1 - p.1 at h₁
      linarith
    · have h₂ := congrArg Prod.snd h
      change p.2 = 2 * c.2 - p.2 at h₂
      linarith
  have hcross (x : ℝ × ℝ) :
      Green75.cross p (r p) (r x) = -Green75.cross p (r p) x := by
    dsimp [Green75.cross, r]
    ring
  have hcounts : Green75.leftCount X p (r p) = Green75.rightCount X p (r p) := by
    unfold Green75.leftCount Green75.rightCount
    apply Finset.card_bij' (fun x _ => r x) (fun x _ => r x)
    · intro x hx
      obtain ⟨hxX, hxpos⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr x hxX, by rw [hcross]; linarith⟩
    · intro x hx
      obtain ⟨hxX, hxneg⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr x hxX, by rw [hcross]; linarith⟩
    · intro x _
      exact hinv x
    · intro x _
      exact hinv x
  exact ⟨p, hp, r p, hr p hp, hpq, by simp [Green75.imbalance, hcounts]⟩

/-- Use the bound from the nonsymmetric case; it also covers the zero imbalance in the
symmetric case. -/
theorem main : H1 → H2 → type_of% @Green75.green_75.variants.exists_constant := by
  classical
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, ?_⟩
  intro X hX
  by_cases hsym : ∃ c : ℝ × ℝ, ∀ x ∈ X, (2 * c.1 - x.1, 2 * c.2 - x.2) ∈ X
  · obtain ⟨p, hp, q, hq, hpq, hz⟩ := h1 X hX hsym
    exact ⟨p, hp, q, hq, hpq, hz.le.trans (Int.natCast_nonneg C)⟩
  · exact hC X hX hsym

end OMA.R_Green75_green_75_variants_exists_constant_R3
