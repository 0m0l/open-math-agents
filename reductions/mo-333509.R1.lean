import OMAStatements.S_mo_333509
import Mathlib.Analysis.Real.Cardinality
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# Luzin-(N) functions with uncountable fibers

For the question at https://mathoverflow.net/questions/333509, we work throughout
with Lebesgue outer measure on arbitrary sets of reals.

A witness can always be replaced by disjoint sets of size ℵ₁ with a nonnull set
of labels, such that each null test meets sets over only a null set of labels.
In the absence of a Sierpiński set all the sets can themselves be taken null.
The coset and diagonal constructions below prove positive cases. With κ the
cofinality of the null ideal, the remaining cardinal regimes are cov < κ, or
cov = κ and non < κ. Both hypotheses ask for families of null sets; the
unconditional existence question remains open.
-/

namespace OMA.R_mo_333509_R1

open Set MeasureTheory
open Cardinal hiding univ
open scoped Pointwise Cardinal

/-- Choosing representatives modulo an uncountable null-additive subgroup sends
null sets to null sets, while each point of the range has an uncountable fiber. -/
theorem witness_of_null_additive_subgroup (G : AddSubgroup ℝ)
    (hunc : ¬ (G : Set ℝ).Countable)
    (hadd : ∀ N : Set ℝ, volume N = 0 → volume (N + (G : Set ℝ)) = 0) :
    (type_of% @OMA.S_mo_333509.main) := by
  classical
  let π (x : ℝ) : ℝ ⧸ G := x
  have surj : Function.Surjective π := QuotientAddGroup.mk_surjective
  let rep (q : ℝ ⧸ G) : ℝ := (surj q).choose
  have section_eq (q : ℝ ⧸ G) : π (rep q) = q := (surj q).choose_spec
  let f (x : ℝ) : ℝ := rep (π x)
  have same (x : ℝ) : π (f x) = π x := section_eq _
  have diff_mem {a b : ℝ} (h : π a = π b) : -a + b ∈ G :=
    QuotientAddGroup.eq.mp h
  refine ⟨f, ?_, range f, ?_, ?_⟩
  · intro N hN
    apply measure_mono_null _ (hadd N hN)
    rintro _ ⟨a, ha, rfl⟩
    exact Set.mem_add.mpr ⟨a, ha, -a + f a, diff_mem (same a).symm, by simp⟩
  · intro hz
    have hu : univ ⊆ range f + (G : Set ℝ) := by
      intro x _
      exact Set.mem_add.mpr ⟨f x, ⟨x, rfl⟩, -(f x) + x, diff_mem (same x), by simp⟩
    exact ENNReal.top_ne_zero ((Real.volume_univ.symm).trans
      (measure_mono_null hu (hadd _ hz)))
  · rintro _ ⟨a, rfl⟩ hcount
    let shift (g : G) : f ⁻¹' {f a} := ⟨a + g, by
      change rep (π (a + g)) = rep (π a)
      apply congrArg rep
      symm
      apply QuotientAddGroup.eq.mpr
      simp⟩
    have inj : Function.Injective shift := by
      intro g h he
      apply Subtype.ext
      exact add_left_cancel (congrArg Subtype.val he : a + (g : ℝ) = a + (h : ℝ))
    let : Countable (f ⁻¹' {f a}) := hcount
    exact hunc inj.countable

/-- The null-additivity endpoint: closure of the null ideal under unions of at
most ℵ₁ sets yields a subgroup of size ℵ₁ usable in the coset construction. -/
theorem witness_of_additivity
    (hadd : ∀ C : Set (Set ℝ), #C ≤ ℵ₁ → (∀ N ∈ C, volume N = 0) → volume (⋃₀ C) = 0) :
    (type_of% @OMA.S_mo_333509.main) := by
  classical
  have hr : ℵ₁ ≤ #ℝ := Cardinal.mk_real ▸ aleph_one_le_continuum
  obtain ⟨A, hA⟩ := Cardinal.le_mk_iff_exists_set.mp hr
  let G := (Subfield.closure A).toAddSubgroup
  have hGle : #G ≤ ℵ₁ := by
    change #(Subfield.closure A) ≤ _
    simpa only [hA, max_eq_left Cardinal.aleph0_lt_aleph_one.le] using
      Subfield.cardinalMk_closure_le_max A
  have hGlow : ℵ₁ ≤ #G := by
    rw [← hA]
    exact Cardinal.mk_le_mk_of_subset (show A ⊆ (G : Set ℝ) from Subfield.subset_closure)
  apply witness_of_null_additive_subgroup G
  · intro h
    exact Cardinal.aleph0_lt_aleph_one.not_ge
      (hGlow.trans (Cardinal.le_aleph0_iff_set_countable.mpr h))
  · intro N hN
    let tr (g : G) := (fun a : ℝ => a + g) '' N
    have hnull (g : G) : volume (tr g) = 0 := by
      simpa only [tr, Set.image_add_right, measure_preimage_add_right] using hN
    apply measure_mono_null _ (hadd (range tr) (Cardinal.mk_range_le.trans hGle) ?_)
    · rintro x ⟨a, ha, g, hg, rfl⟩
      exact Set.mem_sUnion.mpr ⟨tr ⟨g,hg⟩, ⟨_,rfl⟩, ⟨a,ha,rfl⟩⟩
    · rintro _ ⟨g, rfl⟩
      exact hnull g

/-- The trace of the null ideal on a nonnull set may be too small to
map onto any nonnull subset of the reals. Then the duplication of
that set into equicardinal fibers supplies a Luzin-(N) witness. -/
theorem witness_of_small_trace {S : Set ℝ} (hpos : volume S ≠ 0)
    (htrace : ∀ N : Set ℝ, volume N = 0 → ∀ g : ℝ → ℝ,
      volume (g '' (S ∩ N)) = 0) : (type_of% @OMA.S_mo_333509.main) := by
  classical
  have hunc : ¬ S.Countable := fun hc => hpos (hc.measure_zero volume)
  letI : Infinite S := Set.infinite_coe_iff.mpr (fun h => hunc h.countable)
  let e : S × S ≃ S := (Cardinal.eq.mp (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk S))).some
  let f : ℝ → ℝ := fun r => if h : r ∈ S then (e.symm ⟨r,h⟩).1.1 else 0
  refine ⟨f, ?_, S, hpos, ?_⟩
  · intro N hN
    have hsub : f '' N ⊆ insert 0 (f '' (S ∩ N)) := by
      rintro _ ⟨r, hrN, rfl⟩
      by_cases hr : r ∈ S
      · exact Or.inr ⟨r, ⟨hr, hrN⟩, rfl⟩
      · exact Or.inl (by simp [f, hr])
    apply measure_mono_null hsub
    rw [← Set.singleton_union]
    exact measure_union_null (measure_singleton 0) (htrace N hN f)
  · intro x hx hsmall
    let a : S := ⟨x, hx⟩
    let j (b : S) : (f ⁻¹' {x}) := ⟨(e (a, b)).1, by
      change f (e (a, b)).1 = x
      simp [f, (e (a, b)).property, a]⟩
    have hinj : Function.Injective j := by
      intro b c h
      have he : e (a, b) = e (a, c) := Subtype.ext (congrArg (fun t : (f ⁻¹' {x}) => (t : ℝ)) h)
      exact congrArg Prod.snd (e.injective he)
    letI : Countable (f ⁻¹' {x}) := hsmall
    exact hunc (hinj.countable)

/-- Any uncountable Sierpiński set gives the requested witness. The
outer measure of the witnessing set is positive by its defining property. -/
theorem witness_of_sierpinski {S : Set ℝ} (hunc : ¬ S.Countable)
    (hS : ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable) : (type_of% @OMA.S_mo_333509.main) := by
  apply witness_of_small_trace (S := S)
  · intro hn
    exact hunc (by simpa using hS S hn)
  · intro N hn g
    exact ((hS N hn).image g).measure_zero volume

open Cardinal
open scoped Cardinal

/-- A cofinal family of at most ℵ₁ Lebesgue-null sets yields an uncountable
Sierpiński set, even without assuming the continuum hypothesis. At each
countable ordinal choose a real outside the sets indexed up to that stage. -/
theorem sierpinski_of_cofinal_family
    (C : Set (Set ℝ)) (hs : #C ≤ ℵ₁) (hnull : ∀ N ∈ C, volume N = 0)
    (hcof : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B) :
    ∃ S : Set ℝ, ¬ S.Countable ∧ ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable := by
  classical
  let O := (ℵ₁ : Cardinal.{0}).ord.ToType
  have card : #O = ℵ₁ := Cardinal.mk_ord_toType _
  obtain ⟨e : C ↪ O⟩ := (Cardinal.le_def _ _).mp (hs.trans card.ge)
  have initial (o : O) : (Set.Iio o).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    simpa [O] using (Cardinal.mk_Iio_lt o (by simp [O]))
  let U (o : O) : Set ℝ := ⋃ b ∈ e ⁻¹' Set.Iic o, (b : Set ℝ)
  have hU (o : O) : volume (U o) = 0 := by
    have hi : (Set.Iic o).Countable := by
      rw [← Set.Iio_union_right]
      exact (initial o).union (Set.countable_singleton _)
    exact (measure_biUnion_null_iff (hi.preimage e.injective)).mpr (fun b _ => hnull b b.2)
  have outside (o : O) : ∃ x : ℝ, x ∉ U o := by
    by_contra! h
    have all : U o = Set.univ := Set.eq_univ_of_forall h
    simpa [all, Real.volume_univ] using hU o
  choose x hx using outside
  have excludes {o : O} {b : C} (hb : e b ≤ o) : x o ∉ (b : Set ℝ) :=
    fun h => hx o (Set.mem_iUnion₂.mpr ⟨b, hb, h⟩)
  refine ⟨Set.range x, ?_, ?_⟩
  · intro hc
    obtain ⟨B, hB, hsub⟩ := hcof _ (hc.measure_zero volume)
    let b : C := ⟨B, hB⟩
    exact excludes (b := b) le_rfl (hsub (Set.mem_range_self (e b)))
  · intro N hn
    obtain ⟨B, hB, hsub⟩ := hcof N hn
    let b : C := ⟨B, hB⟩
    apply ((initial (e b)).image x).mono
    rintro _ ⟨⟨o, rfl⟩, ho⟩
    exact ⟨o, lt_of_not_ge (fun hb => excludes (b := b) hb (hsub ho)), rfl⟩

theorem witness_of_cofinal_family
    (C : Set (Set ℝ)) (hs : #C ≤ ℵ₁) (hnull : ∀ N ∈ C, volume N = 0)
    (hcof : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B) : (type_of% @OMA.S_mo_333509.main) := by
  obtain ⟨S, hS, ht⟩ := sierpinski_of_cofinal_family C hs hnull hcof
  exact witness_of_sierpinski hS ht

/-- Diagonalization at an arbitrary infinite κ. A cofinal family of κ null
sets, together with the two lower bounds on covering and nonuniformity of the
null ideal, produces a nonnull set with null traces of cardinality below κ.
Regularity of κ is unnecessary. -/
theorem witness_of_matching_invariants (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (C : Set (Set ℝ)) (hs : #C ≤ κ) (hnull : ∀ N ∈ C, volume N = 0)
    (hcof : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B)
    (hcov : ∀ D : Set (Set ℝ), #D < κ → (∀ N ∈ D, volume N = 0) → ⋃₀ D ≠ Set.univ)
    (hnon : ∀ A : Set ℝ, #A < κ → volume A = 0) : (type_of% @OMA.S_mo_333509.main) := by
  classical
  let O := κ.ord.ToType
  have card : #O = κ := Cardinal.mk_ord_toType κ
  obtain ⟨e : C ↪ O⟩ := (Cardinal.le_def _ _).mp (hs.trans card.ge)
  have initial (o : O) : #(Set.Iic o) < κ := by
    simpa [O] using (Cardinal.mk_Iic_lt o (by simp [O]) (by simpa [O] using hκ))
  let D (o : O) : Set (Set ℝ) := Subtype.val '' (e ⁻¹' Set.Iic o)
  have small (o : O) : #(D o) < κ := by
    exact Cardinal.mk_image_le.trans_lt <|
      (Cardinal.mk_preimage_of_injective _ _ e.injective).trans_lt (initial o)
  have outside (o : O) : ∃ x : ℝ, x ∉ ⋃₀ (D o) := by
    by_contra! h
    apply hcov (D o) (small o) _ (Set.eq_univ_of_forall h)
    rintro _ ⟨b, _, rfl⟩
    exact hnull b b.2
  choose x hx using outside
  have excludes {o : O} {b : C} (hb : e b ≤ o) : x o ∉ (b : Set ℝ) :=
    fun h => hx o (Set.mem_sUnion.mpr ⟨b, ⟨b, hb, rfl⟩, h⟩)
  apply witness_of_small_trace (S := Set.range x)
  · intro hn
    obtain ⟨B, hB, hsub⟩ := hcof _ hn
    let b : C := ⟨B, hB⟩
    exact excludes (b := b) le_rfl (hsub (Set.mem_range_self (e b)))
  · intro N hn g
    obtain ⟨B, hB, hsub⟩ := hcof N hn
    let b : C := ⟨B, hB⟩
    have confined : Set.range x ∩ N ⊆ x '' Set.Iic (e b) := by
      rintro _ ⟨⟨o, rfl⟩, ho⟩
      have hl : o < e b := lt_of_not_ge (fun he => excludes (b := b) he (hsub ho))
      exact ⟨o, hl.le, rfl⟩
    exact hnon _ <| Cardinal.mk_image_le.trans_lt <|
      (Cardinal.mk_le_mk_of_subset confined).trans_lt (Cardinal.mk_image_le.trans_lt (initial (e b)))

private theorem thin_fiber_selection (w : (type_of% @OMA.S_mo_333509.main)) (P : Set ℝ → Prop)
    (select : ∀ U : Set ℝ, ¬ U.Countable → ∃ K ⊆ U, #K = ℵ₁ ∧ P K) :
    ∃ (A : Set ℝ) (F : A → Set ℝ), volume A ≠ 0 ∧ (∀ a, #(F a) = ℵ₁) ∧
      (Pairwise fun a b => Disjoint (F a) (F b)) ∧ (∀ N : Set ℝ, volume N = 0 →
      volume ((fun a : A => (a : ℝ)) '' {a | (F a ∩ N).Nonempty}) = 0) ∧ ∀ a, P (F a) := by
  classical
  obtain ⟨f, hN, A, hA, hu⟩ := w
  have hs (a : A) := select (f ⁻¹' {(a : ℝ)}) (hu a a.property)
  choose F hsub hcard hp using hs
  refine ⟨A, F, hA, hcard, ?_, ?_, hp⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro r hra hrb
    have ha : f r = a.val := hsub a hra
    have hb : f r = b.val := hsub b hrb
    exact hab (Subtype.ext (ha.symm.trans hb))
  · intro N hn
    apply measure_mono_null _ (hN N hn)
    rintro _ ⟨a, ⟨r, hr, hrN⟩, rfl⟩
    exact ⟨r, hrN, hsub a hr⟩

private theorem pick_aleph_one {U : Set ℝ} (hu : ¬ U.Countable) :
    ∃ K : Set ℝ, K ⊆ U ∧ #K = ℵ₁ := by
  apply Cardinal.le_mk_iff_exists_subset.mp
  exact Cardinal.aleph_one_le_iff.mpr (lt_of_not_ge fun h => hu (Cardinal.le_aleph0_iff_set_countable.mp h))

/-- The function can be recovered from the label of the unique fiber containing each
point, using a fixed label outside their union. -/
theorem witness_of_thin_fibers {A : Set ℝ} (F : A → Set ℝ) (hA : volume A ≠ 0)
    (hc : ∀ a, #(F a) = ℵ₁) (hd : Pairwise fun a b => Disjoint (F a) (F b))
    (ht : (∀ N : Set ℝ, volume N = 0 →
      volume ((fun a : A => (a : ℝ)) '' {a | (F a ∩ N).Nonempty}) = 0)) : (type_of% @OMA.S_mo_333509.main) := by
  classical
  let f : ℝ → ℝ := fun r => if h : ∃ a : A, r ∈ F a then h.choose.val else 0
  have label {r : ℝ} {a : A} (hr : r ∈ F a) : f r = a.val := by
    have h : ∃ i : A, r ∈ F i := ⟨a, hr⟩
    have e : h.choose = a := by
      by_contra hn
      exact (Set.disjoint_left.mp (hd hn)) h.choose_spec hr
    simpa only [f, dif_pos h] using congrArg Subtype.val e
  refine ⟨f, ?_, A, hA, ?_⟩
  · intro N hn
    let hits := (fun a : A => (a : ℝ)) '' {a | (F a ∩ N).Nonempty}
    have hsub : f '' N ⊆ insert 0 hits := by
      rintro _ ⟨r, hr, rfl⟩
      by_cases h : ∃ a : A, r ∈ F a
      · obtain ⟨a, ha⟩ := h
        exact Or.inr ⟨a, ⟨r, ha, hr⟩, (label ha).symm⟩
      · exact Or.inl (by simp only [f, dif_neg h])
    apply measure_mono_null hsub
    rw [← Set.singleton_union]
    exact measure_union_null (measure_singleton 0) (ht N hn)
  · intro y hy hcount
    let a : A := ⟨y, hy⟩
    have hsub : F a ⊆ f ⁻¹' {y} := fun r hr => label hr
    have hle := Cardinal.le_aleph0_iff_set_countable.mpr (hcount.mono hsub)
    rw [hc a] at hle
    exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hle

/-- Every witness can be thinned to a pairwise disjoint family of fibers of size ℵ₁. -/
theorem iff_thin_fibers : (type_of% @OMA.S_mo_333509.main) ↔
    ∃ (A : Set ℝ) (F : A → Set ℝ), volume A ≠ 0 ∧ (∀ a, #(F a) = ℵ₁) ∧
      (Pairwise fun a b => Disjoint (F a) (F b)) ∧ (∀ N : Set ℝ, volume N = 0 →
      volume ((fun a : A => (a : ℝ)) '' {a | (F a ∩ N).Nonempty}) = 0) := by
  constructor
  · intro w
    obtain ⟨A, F, hA, hc, hd, ht, _⟩ := thin_fiber_selection w (fun _ => True) (by
      intro U hU
      obtain ⟨K, hs, hk⟩ := pick_aleph_one hU
      exact ⟨K, hs, hk, trivial⟩)
    exact ⟨A, F, hA, hc, hd, ht⟩
  · rintro ⟨A, F, hA, hc, hd, ht⟩
    exact witness_of_thin_fibers F hA hc hd ht

/-- In the absence of a Sierpiński set all chosen fibers can additionally be null. -/
theorem null_thin_fibers_forward (w : (type_of% @OMA.S_mo_333509.main))
    (split : ∀ U : Set ℝ, ¬ U.Countable → ∃ K ⊆ U, ¬ K.Countable ∧ volume K = 0) :
    ∃ (A : Set ℝ) (F : A → Set ℝ), volume A ≠ 0 ∧ (∀ a, #(F a) = ℵ₁) ∧
      (Pairwise fun a b => Disjoint (F a) (F b)) ∧ (∀ N : Set ℝ, volume N = 0 →
      volume ((fun a : A => (a : ℝ)) '' {a | (F a ∩ N).Nonempty}) = 0) ∧ ∀ a, volume (F a) = 0 := by
  apply thin_fiber_selection w (fun K => volume K = 0)
  intro U hU
  obtain ⟨S, hSU, hunc, hnull⟩ := split U hU
  obtain ⟨K, hKS, hcard⟩ := pick_aleph_one hunc
  exact ⟨K, hKS.trans hSU, hcard, measure_mono_null hKS hnull⟩


/-- If no uncountable set has countable intersection with every null set, then
every uncountable carrier contains an uncountable null subset. -/
theorem uncountable_null_subsets_of_no_sierpinski
    (h : ¬ ∃ S : Set ℝ, ¬ S.Countable ∧
      ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable) :
    ∀ U : Set ℝ, ¬ U.Countable → ∃ K ⊆ U, ¬ K.Countable ∧ volume K = 0 := by
  classical
  intro U hU
  by_contra hn
  apply h
  refine ⟨U, hU, ?_⟩
  intro N hN
  by_contra hlarge
  exact hn ⟨U ∩ N, Set.inter_subset_left, hlarge, measure_mono_null Set.inter_subset_right hN⟩

/-- The fibers can all be chosen null unless there is a Sierpiński set, which is
itself sufficient for a positive answer. -/
theorem iff_sierpinski_or_null_fibers : (type_of% @OMA.S_mo_333509.main) ↔
    (∃ S : Set ℝ, ¬ S.Countable ∧ ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable) ∨
    (∃ (A : Set ℝ) (F : A → Set ℝ), volume A ≠ 0 ∧ (∀ a, #(F a) = ℵ₁) ∧
      (Pairwise fun a b => Disjoint (F a) (F b)) ∧ (∀ N : Set ℝ, volume N = 0 →
      volume ((fun a : A => (a : ℝ)) '' {a | (F a ∩ N).Nonempty}) = 0) ∧ ∀ a, volume (F a) = 0) := by
  classical
  constructor
  · intro w
    by_cases h : (∃ S : Set ℝ, ¬ S.Countable ∧ ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable)
    · exact Or.inl h
    · exact Or.inr (null_thin_fibers_forward w (uncountable_null_subsets_of_no_sierpinski h))
  · rintro (⟨S, hu, ht⟩ | ⟨A, F, hA, hc, hd, ht, _⟩)
    · exact witness_of_sierpinski hu ht
    · exact witness_of_thin_fibers F hA hc hd ht

private theorem least_null_basis : ∃ C : Set (Set ℝ),
    (∀ N ∈ C, volume N = 0) ∧
    (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B) ∧
    ∀ D : Set (Set ℝ), (∀ N ∈ D, volume N = 0) →
      (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ D, N ⊆ B) → #C ≤ #D := by
  classical
  let K : Set Cardinal.{0} := {k | ∃ C : Set (Set ℝ), #C = k ∧
    (∀ N ∈ C, volume N = 0) ∧ (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B)}
  let allNull := {N : Set ℝ | volume N = 0}
  have hk : K.Nonempty := ⟨#allNull, allNull, rfl, fun _ h => h, fun N h => ⟨N,h,Subset.rfl⟩⟩
  obtain ⟨C, eq, hn, hc⟩ := (show sInf K ∈ K from csInf_mem hk)
  refine ⟨C, hn, hc, ?_⟩
  intro D hd hf
  exact eq.trans_le (csInf_le' (s := K) ⟨D, rfl, hd, hf⟩)

/-- The null covering number is strictly less than the cofinality of the null ideal. -/
def H1 : Prop :=
  ¬ (∃ S : Set ℝ, ¬ S.Countable ∧ ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable) →
  ¬ (∃ G : AddSubgroup ℝ, ¬ (G : Set ℝ).Countable ∧
    ∀ N : Set ℝ, volume N = 0 → volume (N + (G : Set ℝ)) = 0) →
  ∀ C : Set (Set ℝ), ℵ₁ < #C → (∀ N ∈ C, volume N = 0) →
    (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B) →
    (∀ D : Set (Set ℝ), (∀ N ∈ D, volume N = 0) →
      (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ D, N ⊆ B) → #C ≤ #D) →
    (∃ D : Set (Set ℝ), #D < #C ∧ (∀ N ∈ D, volume N = 0) ∧ ⋃₀ D = Set.univ) →
    ∃ (A : Set ℝ) (F : A → Set ℝ), volume A ≠ 0 ∧ (∀ a, #(F a) = ℵ₁) ∧
      (Pairwise fun a b => Disjoint (F a) (F b)) ∧ (∀ N : Set ℝ, volume N = 0 →
      volume ((fun a : A => (a : ℝ)) '' {a | (F a ∩ N).Nonempty}) = 0) ∧ ∀ a, volume (F a) = 0

/-- The covering number equals that cofinality, but a smaller set of reals has positive outer measure. -/
def H2 : Prop :=
  ¬ (∃ S : Set ℝ, ¬ S.Countable ∧ ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable) →
  ¬ (∃ G : AddSubgroup ℝ, ¬ (G : Set ℝ).Countable ∧
    ∀ N : Set ℝ, volume N = 0 → volume (N + (G : Set ℝ)) = 0) →
  ∀ C : Set (Set ℝ), ℵ₁ < #C → (∀ N ∈ C, volume N = 0) →
    (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B) →
    (∀ D : Set (Set ℝ), (∀ N ∈ D, volume N = 0) →
      (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ D, N ⊆ B) → #C ≤ #D) →
    (∀ D : Set (Set ℝ), #D < #C → (∀ N ∈ D, volume N = 0) → ⋃₀ D ≠ Set.univ) →
    (∃ E : Set ℝ, #E < #C ∧ volume E ≠ 0) →
    ∃ (A : Set ℝ) (F : A → Set ℝ), volume A ≠ 0 ∧ (∀ a, #(F a) = ℵ₁) ∧
      (Pairwise fun a b => Disjoint (F a) (F b)) ∧ (∀ N : Set ℝ, volume N = 0 →
      volume ((fun a : A => (a : ℝ)) '' {a | (F a ∩ N).Nonempty}) = 0) ∧ ∀ a, volume (F a) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_333509.main := by
  classical
  intro lowCover lowNon
  by_cases hs : (∃ S : Set ℝ, ¬ S.Countable ∧ ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable)
  · obtain ⟨S, hu, ht⟩ := hs
    exact witness_of_sierpinski hu ht
  by_cases hg : (∃ G : AddSubgroup ℝ, ¬ (G : Set ℝ).Countable ∧
    ∀ N : Set ℝ, volume N = 0 → volume (N + (G : Set ℝ)) = 0)
  · obtain ⟨G, hu, ht⟩ := hg
    exact witness_of_null_additive_subgroup G hu ht
  obtain ⟨C, hn, hb, hmin⟩ := least_null_basis
  by_cases hsmall : #C ≤ ℵ₁
  · exact witness_of_cofinal_family C hsmall hn hb
  have large := lt_of_not_ge hsmall
  by_cases hc : (∃ D : Set (Set ℝ), #D < #C ∧ (∀ N ∈ D, volume N = 0) ∧ ⋃₀ D = Set.univ)
  · exact iff_sierpinski_or_null_fibers.mpr (Or.inr (lowCover hs hg C large hn hb hmin hc))
  have hcov : (∀ D : Set (Set ℝ), #D < #C → (∀ N ∈ D, volume N = 0) → ⋃₀ D ≠ Set.univ) := fun D hd hn' hu => hc ⟨D, hd, hn', hu⟩
  by_cases he : (∃ E : Set ℝ, #E < #C ∧ volume E ≠ 0)
  · exact iff_sierpinski_or_null_fibers.mpr (Or.inr (lowNon hs hg C large hn hb hmin hcov he))
  apply witness_of_matching_invariants (#C) (Cardinal.aleph0_lt_aleph_one.trans large).le C le_rfl hn hb hcov
  intro A ha
  exact by_contra (fun h => he ⟨A, ha, h⟩)

end OMA.R_mo_333509_R1
