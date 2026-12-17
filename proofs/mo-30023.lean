import OMAStatements.S_mo_30023

universe u

namespace OMA.S_mo_30023

open ZFSet

private theorem equipotent_iff_card {z y : ZFSet.{u}} :
    Equipotent z y ↔ z.card = y.card := by
  rw [Equipotent, ← Cardinal.eq, cardinalMk_coe_sort, cardinalMk_coe_sort,
    Cardinal.lift_inj]

/-- The greatest transitive subset of `y`. -/
private noncomputable def core (y : ZFSet.{u}) : ZFSet.{u} :=
  sUnion (ZFSet.sep IsTransitive y.powerset)

private theorem mem_core {y t : ZFSet.{u}} :
    t ∈ core y ↔ ∃ s : ZFSet.{u}, s ⊆ y ∧ s.IsTransitive ∧ t ∈ s := by
  simp only [core, mem_sUnion, mem_sep, mem_powerset, and_assoc]

private theorem core_subset (y : ZFSet.{u}) : core y ⊆ y := by
  intro t ht
  obtain ⟨s, hsy, _, hts⟩ := mem_core.mp ht
  exact hsy hts

private theorem core_transitive (y : ZFSet.{u}) : (core y).IsTransitive := by
  intro z hz t ht
  obtain ⟨s, hsy, htr, hzs⟩ := mem_core.mp hz
  exact mem_core.mpr ⟨s, hsy, htr, htr z hzs ht⟩

private theorem transfer (a b : Bool × Bool × Bool × Bool)
    (source : Variant.{u} a) : Variant.{u} b := by
  intro x
  obtain ⟨o, hx⟩ := exists_mem_vonNeumann x
  let X := vonNeumann o
  have hX : X.IsTransitive := isTransitive_vonNeumann o
  -- Starting with a transitive input makes its elements accessible in either first clause.
  obtain ⟨y, hOne, hTwo, hThree, hFour⟩ := source X
  have small : ∀ z ⊆ y, z.card < y.card → z ∈ y := by
    intro z hzy hcard
    cases h : a.2.2.2 with
    | false =>
      simp [h] at hFour
      apply hFour z hzy
      intro t htz ht
      have htLe : t.card ≤ z.card := card_mono htz
      rw [equipotent_iff_card.mp ht] at htLe
      exact (not_le_of_gt hcard) htLe
    | true =>
      simp [h] at hFour
      exact hFour z hzy (fun he => hcard.ne (equipotent_iff_card.mp he))
  have container : ∀ z ∈ y, ∃ w ∈ y, z.powerset ⊆ w := by
    intro z hz
    cases h : a.2.2.1 with
    | false =>
      simp [h] at hThree
      exact hThree z hz
    | true =>
      simp [h] at hThree
      exact ⟨z.powerset, hThree z hz, (fun _ h => h)⟩
  have powerSubset : ∀ z ∈ y, z.powerset ⊆ y := by
    intro z hz t ht
    cases h : a.2.1 with
    | false =>
      simp [h] at hTwo
      obtain ⟨w, hw, hzw⟩ := container z hz
      exact hTwo w hw (hzw ht)
    | true =>
      simp [h] at hTwo
      exact hTwo z hz t (mem_powerset.mp ht)
  have memSmall : ∀ z ∈ y, z.card < y.card := by
    intro z hz
    calc
      z.card < z.powerset.card := by rw [card_powerset]; exact Cardinal.cantor _
      _ ≤ y.card := card_mono (powerSubset z hz)
  have powerSmall : ∀ z ∈ y, z.powerset.card < y.card := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := container z hz
    exact (card_mono hzw).trans_lt (memSmall w hw)
  have Xsubset : X ⊆ y := by
    intro t ht
    cases ho : a.1 with
    | false =>
      simp [ho] at hOne
      exact hOne ht
    | true =>
      simp [ho] at hOne
      cases ht' : a.2.1 with
      | false =>
        simp [ht'] at hTwo
        exact hTwo X hOne ht
      | true =>
        simp [ht'] at hTwo
        exact hTwo X hOne t (hX t ht)
  let C := core y
  have hCy : C ⊆ y := core_subset y
  have hC : C.IsTransitive := core_transitive y
  have Xcore : X ⊆ C := by
    intro t ht
    exact mem_core.mpr ⟨X, Xsubset, hX, ht⟩
  have xC : x ∈ C := Xcore hx
  have coreSmall : ∀ z ⊆ C, z.card < y.card → z ∈ C := by
    intro z hzc hz
    have hzy : z ∈ y := small z (hzc.trans hCy) hz
    -- Adjoining a subset of the core preserves transitivity.
    apply mem_core.mpr
    refine ⟨insert z C, ?_, ?_, mem_insert z C⟩
    · intro t ht
      rcases mem_insert_iff.mp ht with rfl | ht
      · exact hzy
      · exact hCy ht
    · intro t ht w hw
      apply mem_insert_of_mem
      rcases mem_insert_iff.mp ht with rfl | ht
      · exact hzc hw
      · exact hC t ht hw
  have subsetsInCore : ∀ z ∈ C, ∀ t ⊆ z, t ∈ C := by
    intro z hz t ht
    exact coreSmall t (ht.trans (hC z hz)) ((card_mono ht).trans_lt (memSmall z (hCy hz)))
  have powerInCore : ∀ z ∈ C, z.powerset ∈ C := by
    intro z hz
    apply coreSmall z.powerset _ (powerSmall z (hCy hz))
    intro t ht
    exact subsetsInCore z hz t (mem_powerset.mp ht)
  have smallInCore : ∀ z ⊆ C, ¬ Equipotent z C → z ∈ C := by
    intro z hzc hz
    apply coreSmall z hzc
    have hstrict : z.card < C.card :=
      lt_of_le_of_ne (card_mono hzc) (fun he => hz (equipotent_iff_card.mpr he))
    exact hstrict.trans_le (card_mono hCy)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · cases b.1
    · exact hC x xC
    · exact xC
  · cases b.2.1
    · exact hC
    · exact subsetsInCore
  · cases b.2.2.1
    · exact fun z hz => ⟨z.powerset, powerInCore z hz, fun _ ht => ht⟩
    · exact powerInCore
  · cases b.2.2.2
    · intro z hz h
      exact smallInCore z hz (fun he => h ⟨z, fun _ ht => ht, he⟩)
    · exact smallInCore

end OMA.S_mo_30023

theorem OMA.solution : type_of% @OMA.S_mo_30023.main := by
  intro a b
  exact ⟨OMA.S_mo_30023.transfer a b, OMA.S_mo_30023.transfer b a⟩
