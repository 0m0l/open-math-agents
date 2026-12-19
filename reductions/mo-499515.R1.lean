import OMAStatements.S_mo_499515
import Mathlib.Algebra.Group.Shrink
import Mathlib.GroupTheory.Finiteness
import Mathlib.Logic.Small.Basic
import Mathlib.Tactic.Positivity

/-!
Credit: @bigdegenenergy.

Split according to whether the Cayley graph admits a uniform positive expansion
constant. The complementary condition is written using finite, nonempty right
Følner sets for the given generating set.
-/

namespace OMA.R_mo_499515_R1

open scoped Pointwise

/-- The positive isoperimetric constant case. Neither finite generation nor
symmetry is needed for the iteration once uniform expansion is assumed. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    1 ∈ S →
    (∃ δ : ℝ, 0 < δ ∧ ∀ A : Finset G,
      (1 + δ) * (A.card : ℝ) ≤ ((A * S).card : ℝ)) →
    ∀ (K ε : ℝ), 1 ≤ K → 0 < ε →
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        K * ((S ^ n).card : ℝ) ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ)

/-- The amenable remainder, expressed by the right Følner condition for `S`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G],
    (¬ ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H) →
    ∀ (S : Finset G), 1 ∈ S → (∀ g ∈ S, g⁻¹ ∈ S) →
      Subgroup.closure (S : Set G) = ⊤ →
      (∀ δ : ℝ, 0 < δ → ∃ A : Finset G, A.Nonempty ∧
        ((A * S).card : ℝ) < (1 + δ) * (A.card : ℝ)) →
      ∀ (K ε : ℝ), 1 ≤ K → 0 < ε →
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          K * ((S ^ n).card : ℝ) ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ)

theorem positive_expansion_case : H1 := by
  intro G _ _ S hS hexp K ε _ hε
  obtain ⟨δ, hδ, hexp⟩ := hexp
  have hd : 1 < 1 + δ := lt_add_of_pos_right _ hδ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K hd
  obtain ⟨N, hN⟩ := exists_nat_ge ((m : ℝ) / ε)
  have hiter (n j : ℕ) :
      (1 + δ) ^ j * ((S ^ n).card : ℝ) ≤ ((S ^ (n + j)).card : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (1 + δ) ^ (j + 1) * ((S ^ n).card : ℝ) =
            (1 + δ) * ((1 + δ) ^ j * ((S ^ n).card : ℝ)) := by
              rw [pow_succ', mul_assoc]
        _ ≤ (1 + δ) * ((S ^ (n + j)).card : ℝ) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ ((S ^ (n + (j + 1))).card : ℝ) := by
          rw [← Nat.add_assoc, pow_succ]
          exact hexp (S ^ (n + j))
  refine ⟨N, fun n hn => ?_⟩
  have hmn : (m : ℝ) ≤ (n : ℝ) * ε :=
    (div_le_iff₀ hε).mp (hN.trans (Nat.cast_le.mpr hn))
  have hr : n + m ≤ ⌊(1 + ε) * (n : ℝ)⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).2
    rw [Nat.cast_add, add_mul, one_mul, mul_comm ε]
    exact add_le_add (le_refl _) hmn
  calc
    K * ((S ^ n).card : ℝ) ≤ (1 + δ) ^ m * ((S ^ n).card : ℝ) :=
      mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg _)
    _ ≤ ((S ^ (n + m)).card : ℝ) := hiter n m
    _ ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.pow_subset_pow_right hS hr))

theorem main : H1 → H2 → type_of% @OMA.S_mo_499515.main := by
  classical
  intro h₁ h₂ G _ _ hG S hS hsym hgen K ε hK hε
  -- A finitely generated group has a model in `Type`, irrespective of its
  -- original universe: it is a quotient of a free group on finitely many letters.
  have hfg : Group.FG G := Group.fg_iff.mpr ⟨S, hgen, S.finite_toSet⟩
  obtain ⟨α, _, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hfg
  let _ : Small.{0} G := small_of_surjective hf
  let e : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
  let T : Finset (Shrink.{0} G) := S.image e
  have hT : 1 ∈ T := by
    exact Finset.mem_image.mpr ⟨1, hS, map_one e⟩
  have hball (r : ℕ) : (T ^ r).card = (S ^ r).card := by
    rw [← Finset.image_pow e S r]
    exact Finset.card_image_of_injective _ e.injective
  have hgrowth : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      K * ((T ^ n).card : ℝ) ≤ ((T ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ) := by
    by_cases hexp : ∃ δ : ℝ, 0 < δ ∧ ∀ A : Finset (Shrink.{0} G),
        (1 + δ) * (A.card : ℝ) ≤ ((A * T).card : ℝ)
    · exact h₁ (Shrink.{0} G) T hT hexp K ε hK hε
    · have hG' : ¬ ∃ H : Subgroup (Shrink.{0} G), H.FiniteIndex ∧ Group.IsNilpotent H := by
        rintro ⟨H, hindex, hnil⟩
        refine hG ⟨H.map e.symm.toMonoidHom, ?_, ?_⟩
        · rw [Subgroup.finiteIndex_iff, Subgroup.index_map_of_bijective e.symm.bijective]
          exact Subgroup.finiteIndex_iff.mp hindex
        · exact (Group.isNilpotent_congr (e.symm.subgroupMap H)).mp hnil
      have hsym' : ∀ g ∈ T, g⁻¹ ∈ T := by
        intro g hg
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
        exact Finset.mem_image.mpr ⟨a⁻¹, hsym a ha, map_inv e a⟩
      have hgen' : Subgroup.closure (T : Set (Shrink.{0} G)) = ⊤ := by
        change Subgroup.closure ((S.image e : Finset (Shrink.{0} G)) : Set (Shrink.{0} G)) = ⊤
        rw [Finset.coe_image]
        change Subgroup.closure (e.toMonoidHom '' (S : Set G)) = ⊤
        rw [← e.toMonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _ e.surjective]
      apply h₂ (Shrink.{0} G) hG' T hT hsym' hgen' _ K ε hK hε
      intro δ hδ
      have hfail : ¬ ∀ A : Finset (Shrink.{0} G),
          (1 + δ) * (A.card : ℝ) ≤ ((A * T).card : ℝ) :=
        fun h => hexp ⟨δ, hδ, h⟩
      obtain ⟨A, hA⟩ := not_forall.mp hfail
      have hlt := lt_of_not_ge hA
      refine ⟨A, ?_, hlt⟩
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hlt
      simp at hlt
  simpa only [hball] using hgrowth

end OMA.R_mo_499515_R1
