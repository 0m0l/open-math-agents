import OMAStatements.S_mo_286253
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.SetTheory.Cardinal.Regular

/-!
# A Borel refinement criterion for disjoint covering numbers

For MO 286253, Taras Banakh stated equality when the covering number is at most
ℵ₁. Will Brian's comment gives the transfinite disjointification, and Banakh
explains the Borel obstruction at longer initial segments:
https://mathoverflow.net/questions/286253.
The singleton partition gives the continuum endpoint. Together these remove
every case where the continuum is at most ℵ₂. The general question is equivalent to disjoint Borel refinement of arbitrary
infinite Borel covers with no increase in cardinality. The residual hypotheses
concern just such covers of intermediate regular or singular cardinality.
PR #255102 gives a parallel endpoint reduction with residual hypotheses on
ideals. Here the residual hypotheses concern only Borel covers.
-/
namespace OMA.R_mo_286253_R2
open Cardinal Set OMA.S_mo_286253
open scoped Cardinal

private theorem singletonCoverWitness {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {I : Set (Set X)} (hI : IsBorelSigmaIdeal I) :
    ∃ C : Set (Set X), #C ≤ Cardinal.continuum ∧
      (∀ A ∈ C, MeasurableSet A ∧ A ∈ I) ∧ C.PairwiseDisjoint id ∧ ⋃₀ C = Set.univ := by
  let C : Set (Set X) := Set.range (fun x : X => ({x} : Set X))
  refine ⟨C, ?_, ?_, Set.pairwiseDisjoint_range_singleton, ?_⟩
  · calc
      #C ≤ #X := Cardinal.mk_range_le
      _ ≤ #ℝ := Cardinal.mk_le_of_injective (MeasureTheory.measurableEmbedding_embeddingReal X).injective
      _ = Cardinal.continuum := Cardinal.mk_real
  · rintro A ⟨x, rfl⟩
    have hx : x ∈ ⋃₀ I := by rw [hI.2.2.2.2]; exact Set.mem_univ x
    obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.mp hx
    exact ⟨measurableSet_singleton x, hI.2.1 _ B (Set.singleton_subset_iff.mpr hxB) hB⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_sUnion.mpr
      ⟨{x}, ⟨x, rfl⟩, Set.mem_singleton x⟩

private theorem disjointCovLeContinuum {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {I : Set (Set X)} (hI : IsBorelSigmaIdeal I) :
    covDisjoint I ≤ Cardinal.continuum := by
  obtain ⟨C, hcard, hCI, hd, hcover⟩ := singletonCoverWitness hI
  refine le_trans ?_ hcard
  exact csInf_le' (s := {κ : Cardinal | ∃ D : Set (Set X), #D = κ ∧
    (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧ D.PairwiseDisjoint id ∧ ⋃₀ D = Set.univ})
    ⟨C, rfl, hCI, hd, hcover⟩

private theorem continuumEndpoint {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {I : Set (Set X)} (hI : IsBorelSigmaIdeal I)
    (hc : cov I = Cardinal.continuum) : covDisjoint I ≤ cov I :=
  (disjointCovLeContinuum hI).trans_eq hc.symm

/-- Subtract the preceding sets in a well-order of length at most ω₁.
Each subtracted union is countable, so every refined piece is Borel. -/
theorem disjointifySmallCover {X : Type} [MeasurableSpace X] {I C : Set (Set X)}
    (down : ∀ A B : Set X, A ⊆ B → B ∈ I → A ∈ I)
    (hsize : #C ≤ ℵ₁) (hC : ∀ A ∈ C, MeasurableSet A ∧ A ∈ I)
    (hcover : ⋃₀ C = Set.univ) :
    ∃ D : Set (Set X), #D ≤ #C ∧ (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧
      D.PairwiseDisjoint id ∧ ⋃₀ D = Set.univ := by
  classical
  let O := (ℵ₁ : Cardinal.{0}).ord.ToType
  have card : #O = ℵ₁ := Cardinal.mk_ord_toType _
  obtain ⟨e : C ↪ O⟩ := (Cardinal.le_def _ _).mp (hsize.trans card.ge)
  have initial (o : O) : (Set.Iio o).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    simpa [O] using (Cardinal.mk_Iio_lt o (by simp [O]))
  let piece (a : C) : Set X := (a : Set X) \ ⋃ b ∈ e ⁻¹' Set.Iio (e a), (b : Set X)
  have prior {a b : C} (lt : e b < e a) {x : X} (hx : x ∈ (b : Set X)) :
      x ∈ ⋃ b ∈ e ⁻¹' Set.Iio (e a), (b : Set X) :=
    Set.mem_iUnion₂.mpr ⟨b, lt, hx⟩
  refine ⟨Set.range piece, Cardinal.mk_range_le, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨meas, inIdeal⟩ := hC a a.2
    exact ⟨meas.diff (MeasurableSet.biUnion ((initial (e a)).preimage e.injective)
      fun b _ => (hC b b.2).1), down _ _ Set.sdiff_subset inIdeal⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro x ha hb
    change x ∈ piece a at ha
    change x ∈ piece b at hb
    rcases lt_trichotomy (e a) (e b) with h | h | h
    · exact hb.2 (prior h ha.1)
    · exact hne (congrArg piece (e.injective h))
    · exact ha.2 (prior h hb.1)
  · apply Set.eq_univ_of_forall
    intro x
    have hxC : x ∈ ⋃₀ C := by rw [hcover]; exact Set.mem_univ x
    obtain ⟨A, hAC, hxA⟩ := Set.mem_sUnion.mp hxC
    let T : Set O := e '' {a : C | x ∈ (a : Set X)}
    have hT : T.Nonempty := ⟨e ⟨A, hAC⟩, ⟨A, hAC⟩, hxA, rfl⟩
    obtain ⟨_, ⟨a, hxa, rfl⟩, hmin⟩ := (wellFounded_lt (α := O)).has_min T hT
    refine Set.mem_sUnion.mpr ⟨piece a, Set.mem_range_self _, hxa, ?_⟩
    intro hx
    obtain ⟨b, hba, hxb⟩ := Set.mem_iUnion₂.mp hx
    exact hmin (e b) ⟨b, hxb, rfl⟩ hba

private theorem ordinaryCoverBound {X : Type} [MeasurableSpace X] {I C : Set (Set X)}
    (hC : ∀ A ∈ C, MeasurableSet A ∧ A ∈ I) (hu : ⋃₀ C = Set.univ) :
    cov I ≤ #C :=
  csInf_le' ⟨C, rfl, hC, hu⟩

private theorem disjointCoverBound {X : Type} [MeasurableSpace X] {I C : Set (Set X)}
    (hC : ∀ A ∈ C, MeasurableSet A ∧ A ∈ I) (hd : C.PairwiseDisjoint id)
    (hu : ⋃₀ C = Set.univ) : covDisjoint I ≤ #C :=
  csInf_le' ⟨C, rfl, hC, hd, hu⟩

private theorem coverMinimum {X : Type} [MeasurableSpace X] {I C : Set (Set X)}
    (hC : ∀ A ∈ C, MeasurableSet A ∧ A ∈ I) (hu : ⋃₀ C = Set.univ) :
    ∃ D : Set (Set X), #D = cov I ∧ (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧ ⋃₀ D = Set.univ :=
  csInf_mem (s := {κ : Cardinal | ∃ D : Set (Set X), #D = κ ∧
    (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧ ⋃₀ D = Set.univ}) ⟨#C, C, rfl, hC, hu⟩

private theorem ordinary_le_disjoint {X : Type} [MeasurableSpace X] {I C : Set (Set X)}
    (hC : ∀ A ∈ C, MeasurableSet A ∧ A ∈ I) (hd : C.PairwiseDisjoint id)
    (hu : ⋃₀ C = Set.univ) : cov I ≤ covDisjoint I := by
  apply le_csInf
  · exact ⟨#C, C, rfl, hC, hd, hu⟩
  · rintro _ ⟨D, rfl, hD, _, hU⟩
    exact ordinaryCoverBound hD hU

/-- A minimizing cover of size at most ℵ₁ can be disjointified without increasing its size. -/
theorem smallEndpoint {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {I : Set (Set X)} (hI : IsBorelSigmaIdeal I) (hs : cov I ≤ ℵ₁) :
    cov I = covDisjoint I := by
  obtain ⟨C, _, hC, hdC, huC⟩ := singletonCoverWitness hI
  obtain ⟨A, hcA, hA, huA⟩ := coverMinimum hC huC
  obtain ⟨D, hDsize, hD, hDd, hDu⟩ :=
    disjointifySmallCover hI.2.1 (hcA.trans_le hs) hA huA
  exact le_antisymm (ordinary_le_disjoint hC hdC huC)
    ((disjointCoverBound hD hDd hDu).trans (hDsize.trans_eq hcA))

/-- The ideal question has a positive answer whenever the continuum is at most ℵ₂. -/
theorem continuum_le_aleph_two (hc : Cardinal.continuum.{0} ≤ ℵ_ 2) :
    type_of% @OMA.S_mo_286253.main := by
  intro X _ _ _ _ _ I hI
  obtain ⟨C, hcard, hC, hd, hu⟩ := singletonCoverWitness hI
  by_cases hs : cov I ≤ ℵ₁
  · exact smallEndpoint hI hs
  have hsuc : Order.succ (ℵ₁ : Cardinal.{0}) ≤ cov I := Order.succ_le_of_lt (lt_of_not_ge hs)
  have htwo : (ℵ_ 2 : Cardinal.{0}) ≤ cov I := by
    simpa only [Cardinal.succ_aleph, one_add_one_eq_two] using hsuc
  exact le_antisymm (ordinary_le_disjoint hC hd hu)
    ((disjointCoverBound hC hd hu).trans (hcard.trans (hc.trans htwo)))

/-- A small-subcover property for Borel covers suffices even without an upper bound on
the continuum. It is applied only to a minimizing cover of size below the continuum. -/
theorem of_borel_subcovers {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (subcovers : ∀ C : Set (Set X), #C < Cardinal.continuum →
      (∀ A ∈ C, MeasurableSet A) → ⋃₀ C = Set.univ →
      ∃ D ⊆ C, #D ≤ ℵ₁ ∧ ⋃₀ D = Set.univ)
    {I : Set (Set X)} (hI : IsBorelSigmaIdeal I) : cov I = covDisjoint I := by
  obtain ⟨C, cap, hC, hd, hu⟩ := singletonCoverWitness hI
  by_cases hi : cov I < Cardinal.continuum
  · obtain ⟨A, hsize, hA, cover⟩ := coverMinimum hC hu
    obtain ⟨D, hsub, hsmall, hD⟩ :=
      subcovers A (hsize.trans_lt hi) (fun s hs => (hA s hs).1) cover
    exact smallEndpoint hI ((ordinaryCoverBound (fun s hs => hA s (hsub hs)) hD).trans hsmall)
  · exact le_antisymm (ordinary_le_disjoint hC hd hu)
      ((disjointCoverBound hC hd hu).trans (cap.trans (le_of_not_gt hi)))

/-- On each cell of a measurable partition, assign each point to the first member of
the chosen countable subcover that contains it. -/
theorem refineCountableUnions {X : Type} [MeasurableSpace X] {C D : Set (Set X)}
    {κ : Cardinal} (hκ : ℵ₀ ≤ κ) (hsize : #D ≤ κ)
    (hC : ∀ A ∈ C, MeasurableSet A)
    (hD : ∀ B ∈ D, MeasurableSet B ∧ ∃ f : ℕ → C, B ⊆ ⋃ n, (f n : Set X))
    (hd : D.PairwiseDisjoint id) (hu : ⋃₀ D = Set.univ) :
    ∃ E : Set (Set X), #E ≤ κ ∧
      (∀ B ∈ E, MeasurableSet B ∧ ∃ A ∈ C, B ⊆ A) ∧
      E.PairwiseDisjoint id ∧ ⋃₀ E = Set.univ := by
  classical
  choose f hf using fun d : D => (hD d d.2).2
  let F (d : D) (n : ℕ) : Set X := (f d n : Set X)
  let piece (i : D × ℕ) : Set X := (i.1 : Set X) ∩ disjointed (F i.1) i.2
  refine ⟨Set.range piece, Cardinal.mk_range_le.trans ?_, ?_, ?_, ?_⟩
  · calc
      #(D × ℕ) = #D * ℵ₀ := by simp [Cardinal.mk_prod]
      _ ≤ κ * κ := mul_le_mul' hsize hκ
      _ = κ := Cardinal.mul_eq_self hκ
  · rintro _ ⟨⟨d, n⟩, rfl⟩
    refine ⟨(hD d d.2).1.inter (MeasurableSet.disjointed
      (fun j => hC (f d j) (f d j).2) n), f d n, (f d n).2, ?_⟩
    exact Set.inter_subset_right.trans (disjointed_le (F d) n)
  · rintro _ ⟨⟨d, n⟩, rfl⟩ _ ⟨⟨e, m⟩, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x ∈ (d : Set X) ∩ disjointed (F d) n at hx
    change x ∈ (e : Set X) ∩ disjointed (F e) m at hy
    obtain rfl : d = e := Subtype.ext (hd.elim_set d.2 e.2 x hx.1 hy.1)
    have hnm : n ≠ m := fun h => hne (h ▸ rfl)
    exact Set.disjoint_left.mp (disjoint_disjointed (F d) hnm) hx.2 hy.2
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃₀ D := by rw [hu]; exact Set.mem_univ x
    obtain ⟨B, hBD, hxB⟩ := Set.mem_sUnion.mp hx
    let d : D := ⟨B, hBD⟩
    have hxf : x ∈ ⋃ n, disjointed (F d) n := by
      rw [iUnion_disjointed]
      exact hf d hxB
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxf
    exact Set.mem_sUnion.mpr ⟨piece (d, n), Set.mem_range_self _, hxB, hn⟩

/-- Each cell of a Borel cover lies in the σ-ideal it generates. -/
private theorem inCoverIdeal {X : Type} {C : Set (Set X)} {A : Set X} (hA : A ∈ C) :
    ∃ f : ℕ → C, A ⊆ ⋃ n, (f n : Set X) := by
  refine ⟨fun _ => ⟨A,hA⟩, ?_⟩
  exact Set.subset_iUnion (fun _ : ℕ => A) 0

/-- The sets covered by a sequence of members of a Borel cover form a σ-ideal with
a Borel base. Properness means precisely that the cover has no countable subcover. -/
private theorem generatedIdeal {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {C : Set (Set X)} (hC : ∀ A ∈ C, MeasurableSet A) (hu : ⋃₀ C = Set.univ)
    (hn : ¬ ∃ f : ℕ → C, (⋃ n, (f n : Set X)) = Set.univ) :
    IsBorelSigmaIdeal {A : Set X | ∃ f : ℕ → C, A ⊆ ⋃ n, (f n : Set X)} := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    exact hn ⟨f, Set.eq_univ_iff_forall.mpr (fun x => hf (Set.mem_univ x))⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A B hAB ⟨f, hf⟩
    exact ⟨f, hAB.trans hf⟩
  · intro A hA
    change ∀ n, ∃ f : ℕ → C, A n ⊆ ⋃ k, (f k : Set X) at hA
    choose f hf using hA
    refine ⟨fun k => f k.unpair.1 k.unpair.2, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hf i hi)
    exact Set.mem_iUnion.mpr ⟨i.pair j, by simpa only [Nat.unpair_pair] using hj⟩
  · rintro A ⟨f, hf⟩
    exact ⟨⋃ k, (f k : Set X), ⟨f, Set.Subset.rfl⟩,
      MeasurableSet.iUnion (fun k => hC _ (f k).2), hf⟩
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃₀ C := by rw [hu]; exact Set.mem_univ x
    obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨A, inCoverIdeal hA, hxA⟩

private theorem disjointMinimum {X : Type} [MeasurableSpace X] {I C : Set (Set X)}
    (hC : ∀ A ∈ C, MeasurableSet A ∧ A ∈ I) (hd : C.PairwiseDisjoint id)
    (hu : ⋃₀ C = Set.univ) :
    ∃ D : Set (Set X), #D = covDisjoint I ∧ (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧
      D.PairwiseDisjoint id ∧ ⋃₀ D = Set.univ :=
  csInf_mem (s := {κ : Cardinal | ∃ D : Set (Set X), #D = κ ∧
    (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧ D.PairwiseDisjoint id ∧ ⋃₀ D = Set.univ})
    ⟨#C, C, rfl, hC, hd, hu⟩

/-- Disjoint Borel refinement preserves the cardinal bound for Borel covers of
regular intermediate size. Every refined set is subordinate to one original set. -/
def H1 : Prop := ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X], Uncountable X → ∀ C : Set (Set X), ℵ₁ < #C → #C < Cardinal.continuum →
    (#C).IsRegular → (∀ A ∈ C, MeasurableSet A) → ⋃₀ C = Set.univ →
    ∃ P : Set (Set X), #P ≤ #C ∧ (∀ B ∈ P, MeasurableSet B ∧ ∃ A ∈ C, B ⊆ A) ∧
      P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ

/-- Disjoint Borel refinement at singular intermediate size. -/
def H2 : Prop := ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X], Uncountable X → ∀ C : Set (Set X), ℵ₁ < #C → #C < Cardinal.continuum →
    (#C).IsSingular → (∀ A ∈ C, MeasurableSet A) → ⋃₀ C = Set.univ →
    ∃ P : Set (Set X), #P ≤ #C ∧ (∀ B ∈ P, MeasurableSet B ∧ ∃ A ∈ C, B ⊆ A) ∧
      P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ

theorem main : H1 → H2 → type_of% @OMA.S_mo_286253.main := by
  classical
  intro regular singular X _ _ _ _ hX I hI
  obtain ⟨D, cap, hD, hd, hu⟩ := singletonCoverWitness hI
  have lower := ordinary_le_disjoint hD hd hu
  by_cases hs : cov I ≤ ℵ₁
  · exact smallEndpoint hI hs
  by_cases hi : cov I < Cardinal.continuum
  · obtain ⟨C, hcard, hC, hcover⟩ := coverMinimum hD hu
    have lo : ℵ₁ < #C := (lt_of_not_ge hs).trans_eq hcard.symm
    have upper : #C < Cardinal.continuum := hcard.trans_lt hi
    have borel : ∀ A ∈ C, MeasurableSet A := fun A ha => (hC A ha).1
    have result := if hr : (#C).IsRegular then regular X hX C lo upper hr borel hcover
      else singular X hX C lo upper
        (Cardinal.IsSingular.of_not_isRegular (Cardinal.aleph0_lt_aleph_one.trans lo).le hr)
        borel hcover
    obtain ⟨P, hsize, hP, disjoint, covers⟩ := result
    have small (B) (hB : B ∈ P) : MeasurableSet B ∧ B ∈ I := by
      obtain ⟨m, A, ha, s⟩ := hP B hB
      exact ⟨m, hI.2.1 B A s (hC A ha).2⟩
    exact le_antisymm lower ((disjointCoverBound small disjoint covers).trans (hsize.trans_eq hcard))
  · have eqc : cov I = Cardinal.continuum :=
      le_antisymm ((ordinaryCoverBound hD hu).trans cap) (le_of_not_gt hi)
    exact le_antisymm lower (continuumEndpoint hI eqc)

/-- Normalize the ideal question to a purely descriptive-set-theoretic one. It is
equivalent to disjoint refinement of every infinite Borel cover by at most as many
Borel sets, each contained in a single original cover member. -/
theorem ideal_iff_borel_refinement :
    (type_of% @OMA.S_mo_286253.main) ↔
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
      Uncountable X → ∀ C : Set (Set X), ℵ₀ ≤ #C →
      (∀ A ∈ C, MeasurableSet A) → ⋃₀ C = Set.univ →
      ∃ P : Set (Set X), #P ≤ #C ∧ (∀ B ∈ P, MeasurableSet B ∧ ∃ A ∈ C, B ⊆ A) ∧
        P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ := by
  classical
  constructor
  · intro ideal X _ _ _ _ hX C hinf hc hu
    by_cases hseq : ∃ f : ℕ → C, (⋃ n, (f n : Set X)) = Set.univ
    · obtain ⟨f, hf⟩ := hseq
      have hs : #({Set.univ} : Set (Set X)) ≤ #C := by
        simpa only [Cardinal.mk_singleton] using (Cardinal.one_le_aleph0.trans hinf)
      apply refineCountableUnions (D := {Set.univ}) hinf hs hc
      · intro B hB
        obtain rfl : B = Set.univ := Set.mem_singleton_iff.mp hB
        exact ⟨MeasurableSet.univ, f, hf.ge⟩
      · exact Set.pairwiseDisjoint_singleton _ _
      · exact Set.sUnion_singleton Set.univ
    · let I : Set (Set X) := {A | ∃ f : ℕ → C, A ⊆ ⋃ n, (f n : Set X)}
      have hI : IsBorelSigmaIdeal I := generatedIdeal hc hu hseq
      obtain ⟨S, _, hS, hs, hsu⟩ := singletonCoverWitness hI
      obtain ⟨D, he, hD, hd, hdU⟩ := disjointMinimum hS hs hsu
      have bound : #D ≤ #C := he.trans_le ((ideal X hX I hI).ge.trans
        (ordinaryCoverBound (fun A hA => ⟨hc A hA, inCoverIdeal hA⟩) hu))
      exact refineCountableUnions hinf bound hc hD hd hdU
  · intro h
    apply main <;> intro X _ _ _ _ hX C hlow _ _ hC hu
    all_goals exact h X hX C (Cardinal.aleph0_lt_aleph_one.trans hlow).le hC hu

end OMA.R_mo_286253_R2
