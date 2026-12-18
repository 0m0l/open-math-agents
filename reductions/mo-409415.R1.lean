import OMAStatements.S_mo_409415

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_409415_R1

universe u

open OMA.S_mo_409415 (boundingCardinal)

/-- A closed forbidden set can be avoided without independence or countability assumptions. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (B C : Set X),
    Cardinal.mk ↥B < boundingCardinal → IsClosed C →
    ∃ K : ℕ → Set X,
      (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧ K n ⊆ Cᶜ) ∧
        B \ C ⊆ Set.iUnion K

/-- The remaining problem is on the closure of the countable forbidden set. -/
def H2 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (B C : Set X),
    LinearIndependent ℝ (fun x : B => (x : X)) →
    Cardinal.mk ↥B < boundingCardinal →
    C ⊆ B → C.Countable → ¬ IsClosed C → B ⊆ closure C →
    ∃ K : ℕ → Set X,
      (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧ K n ⊆ Cᶜ) ∧
        B \ C ⊆ Set.iUnion K

theorem small_compact_cover (X : Type u) [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [Nonempty X] (B : Set X)
    (hB : Cardinal.mk ↥B < Cardinal.lift.{u, 0} boundingCardinal) :
    ∃ L : ℕ → Set X, (∀ n, IsCompact (L n)) ∧ B ⊆ Set.iUnion L := by
  classical
  obtain ⟨f, hf, hs⟩ := exists_nat_nat_continuous_surjective_of_completeSpace X
  have hl : ∀ x : B, ∃ a : ℕ → ℕ, f a = (x : X) := fun x => hs x
  choose g hg using hl
  have hA : Cardinal.mk ↥(Set.range g) < boundingCardinal := by
    exact Cardinal.lift_lt.mp ((Cardinal.mk_range_le_lift (f := g)).trans_lt
      (by simpa using hB))
  have hcover : ∃ L : ℕ → Set (ℕ → ℕ), (∀ n, IsCompact (L n)) ∧
      Set.range g ⊆ Set.iUnion L := by
    by_contra h
    exact notMem_of_lt_csInf' hA ⟨Set.range g, rfl, h⟩
  obtain ⟨L, hL, hBL⟩ := hcover
  refine ⟨fun n => f '' L n, fun n => (hL n).image hf, ?_⟩
  intro x hx
  have hm := hBL (Set.mem_range_self (f := g) ⟨x, hx⟩)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hm
  exact Set.mem_iUnion.mpr ⟨n, g ⟨x, hx⟩, hn, hg ⟨x, hx⟩⟩

/-- Refine the compact cover by balls whose closures avoid the forbidden set,
then take the closed convex hull inside each closed ball. -/
theorem closed_case : H1 := by
  classical
  intro X _ _ _ _ B C hsmall hC
  by_cases hn : (Cᶜ : Set X).Nonempty
  · letI : Nonempty ↥(Cᶜ : Set X) := hn.to_subtype
    have hball (x : ↥(Cᶜ : Set X)) : ∃ r : ℝ, 0 < r ∧
        Metric.closedBall (x : X) r ⊆ Cᶜ := by
      obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hC.isOpen_compl x x.property
      exact ⟨r / 2, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hs⟩
    choose r hr hp using hball
    have hb : Cᶜ ⊆ ⋃ x : ↥(Cᶜ : Set X), Metric.ball (x : X) (r x) := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
    obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof (Cᶜ : Set X)).indexed_countable_subcover
      _ (fun _ => Metric.isOpen_ball) hb
    obtain ⟨L, hL, hBL⟩ := small_compact_cover X B (by simpa using hsmall)
    let D (j : ℕ) := Metric.closedBall (a j : X) (r (a j))
    let K (p : ℕ × ℕ) := closure (convexHull ℝ (L p.1 ∩ D p.2))
    have hK (p : ℕ × ℕ) : IsCompact (K p) ∧ Convex ℝ (K p) ∧ K p ⊆ Cᶜ := by
      have ht := ((hL p.1).inter_right (Metric.isClosed_closedBall (x := (a p.2 : X))
        (ε := r (a p.2)))).totallyBounded
      refine ⟨(totallyBounded_closure.mpr ht.convexHull).isCompact_of_isClosed isClosed_closure,
        (convex_convexHull ℝ _).closure, ?_⟩
      exact (closure_minimal (convexHull_min Set.inter_subset_right (convex_closedBall _ _))
        Metric.isClosed_closedBall).trans (hp (a p.2))
    refine ⟨fun n => K (Nat.pairEquiv.symm n), fun n => hK _, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hBL hx.1)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ha hx.2)
    refine Set.mem_iUnion.mpr ⟨Nat.pairEquiv (i, j), ?_⟩
    rw [Equiv.symm_apply_apply]
    exact subset_closure (subset_convexHull ℝ _ ⟨hi, Metric.ball_subset_closedBall hj⟩)
  · refine ⟨fun _ => ∅, fun _ => ⟨isCompact_empty, convex_empty, Set.empty_subset _⟩, ?_⟩
    intro x hx
    exact (hn ⟨x, hx.2⟩).elim

-- The outer cover avoids the entire closure; the inner cover only needs to avoid C.
theorem combine_small (h₁ : H1) (h₂ : H2)
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (B C : Set X)
    (hlin : LinearIndependent ℝ (fun x : B => (x : X)))
    (hsmall : Cardinal.mk ↥B < boundingCardinal) (hCB : C ⊆ B) (hcount : C.Countable) :
    ∃ K : ℕ → Set X,
      (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧ K n ⊆ Cᶜ) ∧
        B \ C ⊆ Set.iUnion K := by
  by_cases hc : IsClosed C
  · exact h₁ X B C hsmall hc
  · obtain ⟨L, hL, hBL⟩ := h₁ X B (closure C) hsmall isClosed_closure
    let A := B ∩ closure C
    let e : A → B := fun x => ⟨x, x.property.1⟩
    have he : Function.Injective e := fun x y h =>
      Subtype.ext (congrArg (fun z : B => (z : X)) h)
    have hAlin : LinearIndependent ℝ (fun x : A => (x : X)) := hlin.comp e he
    have hAsmall : Cardinal.mk ↥A < boundingCardinal :=
      (Cardinal.mk_le_of_injective he).trans_lt hsmall
    obtain ⟨M, hM, hAM⟩ := h₂ X A C hAlin hAsmall
      (fun _ h => ⟨hCB h, subset_closure h⟩) hcount hc Set.inter_subset_right
    let F : Bool → ℕ → Set X := fun b => if b then L else M
    have hF (b : Bool) (n : ℕ) : IsCompact (F b n) ∧ Convex ℝ (F b n) ∧ F b n ⊆ Cᶜ := by
      cases b
      · exact hM n
      · obtain ⟨hcomp, hconv, hsub⟩ := hL n
        exact ⟨hcomp, hconv, hsub.trans (Set.compl_subset_compl.mpr subset_closure)⟩
    let p : ℕ ≃ Bool × ℕ := Equiv.boolProdNatEquivNat.symm
    have hp (b : Bool) (n : ℕ) : ∃ m, p m = (b, n) := p.surjective (b, n)
    refine ⟨fun n => F (p n).1 (p n).2, fun n => hF _ _, ?_⟩
    intro x hx
    by_cases hxc : x ∈ closure C
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hAM ⟨⟨hx.1, hxc⟩, hx.2⟩)
      obtain ⟨m, hm⟩ := hp false n
      exact Set.mem_iUnion.mpr ⟨m, by rw [hm]; exact hn⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hBL ⟨hx.1, hxc⟩)
      obtain ⟨m, hm⟩ := hp true n
      exact Set.mem_iUnion.mpr ⟨m, by rw [hm]; exact hn⟩

-- A separable Banach space has a model in Type 0: it is a quotient of Baire
-- space as a set. Transport the normed space structure along that equivalence.
theorem main : H1 → H2 → type_of% @OMA.S_mo_409415.main := by
  intro h₁ h₂ X _ _ _ _ B hlin hsmall C hCB hcount
  obtain ⟨f, _, hf⟩ := exists_nat_nat_continuous_surjective_of_completeSpace X
  letI : Small.{0} X := small_of_surjective hf
  let Y := Shrink.{0} X
  let e : Y ≃ X := (equivShrink X).symm
  letI : NormedAddCommGroup Y := e.normedAddCommGroup
  letI : NormedSpace ℝ Y := e.normedSpace ℝ
  let i : Y ≃ₗᵢ[ℝ] X :=
    { toEquiv := e
      map_add' := fun _ _ => e.apply_symm_apply _
      map_smul' := fun _ _ => e.apply_symm_apply _
      norm_map' := fun _ => rfl }
  letI : CompleteSpace Y := i.toIsometryEquiv.completeSpace
  letI : TopologicalSpace.SeparableSpace Y :=
    i.symm.surjective.denseRange.separableSpace i.symm.continuous
  let B' : Set Y := i.symm '' B
  let C' : Set Y := i.symm '' C
  have hlin' : LinearIndependent ℝ (fun y : B' => (y : Y)) := by
    apply linearIndependent_subtype_iff.mpr
    apply (linearIndepOn_iff_image i.symm.injective.injOn).mp
    exact hlin.map' i.symm.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr i.symm.injective)
  have hsmall' : Cardinal.mk ↥B' < boundingCardinal := by
    have h := Cardinal.lift_mk_le_lift_mk_of_injective (e.symm.image B).symm.injective
    exact Cardinal.lift_lt.mp (h.trans_lt (by simpa using hsmall))
  obtain ⟨K, hK, hBK⟩ := combine_small h₁ h₂ Y B' C' hlin' hsmall'
    (Set.image_mono hCB) (hcount.image _)
  refine ⟨fun n => i '' K n, ?_, ?_⟩
  · intro n
    obtain ⟨hc, hv, hd⟩ := hK n
    refine ⟨hc.image i.continuous, hv.linear_image i.toLinearEquiv.toLinearMap, ?_⟩
    rintro x ⟨y, hy, rfl⟩ hx
    exact hd hy ⟨i y, hx, i.symm_apply_apply y⟩
  · intro x hx
    have hy : i.symm x ∈ B' \ C' := by
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rintro ⟨z, hz, hzx⟩
      exact hx.2 (i.symm.injective hzx ▸ hz)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hBK hy)
    exact Set.mem_iUnion.mpr ⟨n, i.symm x, hn, i.apply_symm_apply x⟩

end OMA.R_mo_409415_R1
