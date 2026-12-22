import FormalConjectures.ErdosProblems.«965»

/-!
# A single coloring for sums of all finite lengths

Use Komjáth's pair-sum coloring and translate the remaining summands by half the
sum of a fixed prefix. For the pair-sum coloring the proof below uses the Lean
formalization by Boris Alexeev and contributors, copyright 2026, Apache 2.0.
Source: https://github.com/plby/lean-proofs/tree/main/src/latest/ErdosProblems/Erdos965
The modules are combined here for the standalone checker.
-/

section


open Function Set

universe u v

namespace Erdos965

variable {α : Type u} {β : Type v}

/-- An uncountable set mapped to a countable type has an uncountable fibre. -/
theorem q9 [Countable β]
    (f : α → β) {I : Set α} (hI : ¬ I.Countable) :
    ∃ b, ¬ {x ∈ I | f x = b}.Countable := by
  by_contra! h
  apply hI
  refine (Set.countable_iUnion h).mono ?_
  intro x hx
  exact Set.mem_iUnion.2 ⟨f x, hx, rfl⟩

/-- If all relative fibres of a map are countable, its restriction to an
uncountable set has uncountable range. -/
theorem q17
    (f : α → β) {I : Set α} (hI : ¬ I.Countable)
    (hfib : ∀ b, {x ∈ I | f x = b}.Countable) :
    ¬ (f '' I).Countable := by
  intro him
  apply hI
  refine (him.biUnion fun b hb ↦ hfib b).mono ?_
  rintro x hx
  refine Set.mem_iUnion.2 ⟨f x, Set.mem_iUnion.2 ⟨⟨x, hx, rfl⟩, hx, rfl⟩⟩

/-- On an uncountable set, every map is constant on an uncountable subset or
injective on an uncountable subset. -/
theorem q41
    (f : α → β) {I : Set α} (hI : ¬ I.Countable) :
    ∃ J ⊆ I, ¬ J.Countable ∧
      ((∃ b, ∀ x ∈ J, f x = b) ∨ InjOn f J) := by
  classical
  by_cases hbig : ∃ b, ¬ {x ∈ I | f x = b}.Countable
  · obtain ⟨b, hb⟩ := hbig
    refine ⟨{x ∈ I | f x = b}, fun _ hx ↦ hx.1, hb, Or.inl ⟨b, ?_⟩⟩
    intro x hx
    exact hx.2
  · push Not at hbig
    have himage : ¬ (f '' I).Countable :=
      q17 f hI hbig
    let R := f '' I
    have hsec : ∀ b : R, ∃ x ∈ I, f x = b := by
      rintro ⟨b, x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    choose g hgI hgf using hsec
    let J : Set α := Set.range g
    have hg_inj : Injective g := by
      intro b c hbc
      apply Subtype.ext
      rw [← hgf b, ← hgf c, hbc]
    have hJsub : J ⊆ I := by
      rintro x ⟨b, rfl⟩
      exact hgI b
    have hJunc : ¬ J.Countable := by
      intro hJ
      apply himage
      rw [← Set.countable_coe_iff]
      let _ : Countable J := hJ.to_subtype
      let gj : R → J := fun b ↦ ⟨g b, Set.mem_range_self b⟩
      exact (show Injective gj from fun b c hbc ↦
        hg_inj (congrArg Subtype.val hbc)).countable
    refine ⟨J, hJsub, hJunc, Or.inr ?_⟩
    rintro x ⟨b, rfl⟩ y ⟨c, rfl⟩ hxy
    exact congrArg g (Subtype.ext ((hgf b).symm.trans (hxy.trans (hgf c))))

/-- The union of all countable relative fibres of a map to a countable type is
countable.  Equivalently, after deleting this set, every surviving fibre is
uncountable. -/
theorem q37 [Countable β]
    (f : α → β) (I : Set α) :
    {x ∈ I | {y ∈ I | f y = f x}.Countable}.Countable := by
  classical
  let C : β → Set α := fun b ↦
    if {x ∈ I | f x = b}.Countable then {x ∈ I | f x = b} else ∅
  have hC : ∀ b, (C b).Countable := by
    intro b
    by_cases h : {x ∈ I | f x = b}.Countable
    · change (if {x ∈ I | f x = b}.Countable then
          {x ∈ I | f x = b} else ∅).Countable
      rw [if_pos h]
      exact h
    · simp [C, h]
  refine (Set.countable_iUnion hC).mono ?_
  intro x hx
  refine Set.mem_iUnion.2 ⟨f x, ?_⟩
  simp [C, hx.2, hx.1]

/-- A point can be chosen outside any countable exceptional subset of an
uncountable set. -/
theorem q5
    {I C : Set α} (hI : ¬ I.Countable) (hC : C.Countable) :
    ∃ x ∈ I, x ∉ C := by
  by_contra! h
  exact hI (hC.mono h)

/-- Lower-countable normalization of an injective map into a well-order.  The
resulting uncountable set has only countably many earlier elements below each
of its members (where earlier is measured after applying `p`). -/
theorem q50 {r : β → β → Prop} [IsWellOrder β r]
    (p : α → β) {I : Set α} (hI : ¬ I.Countable) (hp : InjOn p I) :
    ∃ J ⊆ I, ¬ J.Countable ∧
      ∀ x ∈ J, {y ∈ J | r (p y) (p x)}.Countable := by
  classical
  let P : Set β := p '' I
  let Bad : Set β := {x ∈ P | ¬ {y ∈ P | r y x}.Countable}
  by_cases hBad : Bad.Nonempty
  · let wf : WellFounded r := IsWellFounded.wf
    let m : β := wf.min Bad hBad
    have hmBad : m ∈ Bad := wf.min_mem Bad hBad
    have hmmin : ∀ z ∈ Bad, ¬ r z m := fun z hz ↦
      wf.not_lt_min Bad hz
    let J : Set α := {x ∈ I | r (p x) m}
    have hJsub : J ⊆ I := fun _ hx ↦ hx.1
    have hpred_image : {y ∈ P | r y m} ⊆ p '' J := by
      rintro y ⟨⟨x, hxI, rfl⟩, hxm⟩
      exact ⟨x, ⟨hxI, hxm⟩, rfl⟩
    have hJunc : ¬ J.Countable := by
      intro hJ
      apply hmBad.2
      exact (hJ.image p).mono hpred_image
    refine ⟨J, hJsub, hJunc, ?_⟩
    intro x hxJ
    have hpxP : p x ∈ P := ⟨x, hxJ.1, rfl⟩
    have hpxNotBad : p x ∉ Bad := by
      intro hpxBad
      exact hmmin (p x) hpxBad hxJ.2
    have hpredP : {y ∈ P | r y (p x)}.Countable := by
      by_contra hnot
      exact hpxNotBad ⟨hpxP, hnot⟩
    have himage : (p '' {y ∈ J | r (p y) (p x)}).Countable := by
      refine hpredP.mono ?_
      rintro z ⟨y, hy, rfl⟩
      exact ⟨⟨y, hJsub hy.1, rfl⟩, hy.2⟩
    exact Set.countable_of_injective_of_countable_image
      (hp.mono fun _ hy ↦ hJsub hy.1) himage
  · refine ⟨I, Set.Subset.rfl, hI, ?_⟩
    intro x hxI
    have hpxP : p x ∈ P := ⟨x, hxI, rfl⟩
    have hpredP : {y ∈ P | r y (p x)}.Countable := by
      by_contra hnot
      exact hBad ⟨p x, hpxP, hnot⟩
    have himage : (p '' {y ∈ I | r (p y) (p x)}).Countable := by
      refine hpredP.mono ?_
      rintro z ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
    exact Set.countable_of_injective_of_countable_image
      (hp.mono fun _ hy ↦ hy.1) himage

end Erdos965

end

section


open Function Set

namespace Erdos965

/- ## Hamel indices and their binary rational-cut codes -/

/-- The index type of Mathlib's chosen Hamel basis of `ℝ` over `ℚ`.
It is definitionally a subtype of `ℝ`, so it inherits the ordinary real order. -/
abbrev q1 := Module.Basis.ofVectorSpaceIndex ℚ ℝ

/-- Mathlib's chosen Hamel basis of `ℝ` over `ℚ`. -/
noncomputable abbrev hamelBasis : Module.Basis q1 ℚ ℝ :=
  Module.Basis.ofVectorSpace ℚ ℝ

/-- A fixed enumeration of the rationals. -/
noncomputable def q42 : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm

@[simp] theorem ratEnum_apply_eq (q : ℚ) :
    q42 ((Denumerable.eqv ℚ) q) = q := by
  simp [q42]

/-- The rational-cut code of a Hamel index.  The `n`th bit records whether
the `n`th rational in the fixed enumeration lies strictly below the index. -/
noncomputable def q2 (x : q1) (n : ℕ) : Bool :=
  decide (((q42 n : ℚ) : ℝ) < (x : ℝ))

theorem q74 {x y : q1} (hxy : x ≤ y) (n : ℕ) :
    q2 x n ≤ q2 y n := by
  by_cases hx : (((q42 n : ℚ) : ℝ) < (x : ℝ))
  · have hy : (((q42 n : ℚ) : ℝ) < (y : ℝ)) := hx.trans_le hxy
    simp [q2, hx, hy]
  · simp [q2, hx]

/-- A `false`/`true` separation at any coordinate forces the corresponding
ordinary order on the underlying reals. -/
theorem q44 {x y : q1} {n : ℕ}
    (hx : q2 x n = false) (hy : q2 y n = true) : x < y := by
  have hxq : ¬ (((q42 n : ℚ) : ℝ) < (x : ℝ)) := by
    apply of_decide_eq_false
    exact hx
  have hqy : (((q42 n : ℚ) : ℝ) < (y : ℝ)) := by
    apply of_decide_eq_true
    exact hy
  exact (le_of_not_gt hxq).trans_lt hqy

/-- Rational cuts separate distinct reals, hence also distinct Hamel indices. -/
theorem binaryCode_injective : Injective q2 := by
  intro x y hxy
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hxq, hqy⟩ : ∃ q : ℚ, (x : ℝ) < q ∧ (q : ℝ) < y :=
      exists_rat_btwn hlt
    have hbit := congrFun hxy ((Denumerable.eqv ℚ) q)
    simp [q2, q42, hxq.not_gt, hqy] at hbit
  · obtain ⟨q, hyq, hqx⟩ : ∃ q : ℚ, (y : ℝ) < q ∧ (q : ℝ) < x :=
      exists_rat_btwn hgt
    have hbit := congrFun hxy ((Denumerable.eqv ℚ) q)
    simp [q2, q42, hqx, hyq.not_gt] at hbit

/-- The first position at which the rational-cut codes differ. -/
noncomputable def firstDiff (x y : q1) : ℕ :=
  PiNat.firstDiff (q2 x) (q2 y)

theorem q62 {x y : q1} (hxy : x ≠ y) :
    q2 x ≠ q2 y :=
  binaryCode_injective.ne hxy

theorem q16 {x y : q1} (hxy : x ≠ y) :
    q2 x (firstDiff x y) ≠ q2 y (firstDiff x y) := by
  exact PiNat.apply_firstDiff_ne (q62 hxy)

theorem q10 {x y : q1} {n : ℕ}
    (hn : n < firstDiff x y) : q2 x n = q2 y n := by
  exact PiNat.apply_eq_of_lt_firstDiff hn

theorem firstDiff_comm (x y : q1) : firstDiff x y = firstDiff y x := by
  exact PiNat.firstDiff_comm _ _

/-- At the first difference, the rational-cut code has the same orientation
as the ordinary order on the underlying reals. -/
theorem q13 {x y : q1} (hxy : x < y) :
    q2 x (firstDiff x y) = false ∧
      q2 y (firstDiff x y) = true := by
  have hne := q16 hxy.ne
  have hle := q74 hxy.le (firstDiff x y)
  revert hne hle
  generalize q2 x (firstDiff x y) = a
  generalize q2 y (firstDiff x y) = b
  cases a <;> cases b <;> decide

/-- If two different points lie above the same lower point and split from it
at the same level, then they split from each other strictly later. -/
theorem q30 {x y z : q1}
    (hxy : x < y) (hxz : x < z) (hyz : y ≠ z)
    (hEq : firstDiff x y = firstDiff x z) :
    firstDiff x y < firstDiff y z := by
  have hyzCode : q2 y ≠ q2 z := q62 hyz
  have hle := PiNat.min_firstDiff_le (q2 y) (q2 x) (q2 z) hyzCode
  change min (firstDiff y x) (firstDiff x z) ≤ firstDiff y z at hle
  rw [firstDiff_comm y x, ← hEq, min_self] at hle
  refine hle.lt_of_ne ?_
  intro heq
  have hdiff := PiNat.apply_firstDiff_ne hyzCode
  have hybit := (q13 hxy).2
  have hzbit := (q13 hxz).2
  apply hdiff
  change q2 y (firstDiff y z) = q2 z (firstDiff y z)
  rw [← heq, hybit, hEq, hzbit]

/- ## The canonical critical pair -/

/-- An oriented pair `(x,y)` is critical for `s` when it belongs to `s`,
maximizes the first-difference level, and its lower endpoint is least among
all ordered pairs attaining that maximum. -/
def IsCriticalPair (s : Finset q1) (x y : q1) : Prop :=
  x ∈ s ∧ y ∈ s ∧ x < y ∧
    (∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a ≠ b →
      firstDiff a b ≤ firstDiff x y) ∧
    (∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a < b →
      firstDiff a b = firstDiff x y → x ≤ a)

theorem IsCriticalPair.fst_mem {s : Finset q1} {x y : q1}
    (h : IsCriticalPair s x y) : x ∈ s := h.1

theorem IsCriticalPair.snd_mem {s : Finset q1} {x y : q1}
    (h : IsCriticalPair s x y) : y ∈ s := h.2.1

theorem IsCriticalPair.lt {s : Finset q1} {x y : q1}
    (h : IsCriticalPair s x y) : x < y := h.2.2.1

theorem IsCriticalPair.maximal {s : Finset q1} {x y : q1}
    (h : IsCriticalPair s x y) {a b : q1}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    firstDiff a b ≤ firstDiff x y :=
  h.2.2.2.1 ha hb hab

theorem IsCriticalPair.le_lower {s : Finset q1} {x y : q1}
    (h : IsCriticalPair s x y) {a b : q1}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a < b)
    (hdiff : firstDiff a b = firstDiff x y) : x ≤ a :=
  h.2.2.2.2 ha hb hab hdiff

/-- The finite set of all ordinarily oriented pairs from `s`. -/
private noncomputable def q49 (s : Finset q1) :
    Finset (q1 × q1) :=
  (s ×ˢ s).filter fun p ↦ p.1 < p.2

private theorem mem_orientedPairs {s : Finset q1} {p : q1 × q1} :
    p ∈ q49 s ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 := by
  rw [q49, Finset.mem_filter, Finset.mem_product]
  tauto

private theorem q64 {s : Finset q1} (hs : 2 ≤ s.card) :
    (q49 s).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  rcases lt_or_gt_of_ne hab with hablt | hbalt
  · exact ⟨(a, b), mem_orientedPairs.2 ⟨ha, hb, hablt⟩⟩
  · exact ⟨(b, a), mem_orientedPairs.2 ⟨hb, ha, hbalt⟩⟩

/-- Every finite set with at least two members has a critical pair. -/
theorem q47 (s : Finset q1) (hs : 2 ≤ s.card) :
    ∃ x y, IsCriticalPair s x y := by
  classical
  let P := q49 s
  have hP : P.Nonempty := q64 hs
  let D : Finset ℕ := P.image fun p ↦ firstDiff p.1 p.2
  have hD : D.Nonempty := hP.image _
  let N : ℕ := D.max' hD
  let Q : Finset (q1 × q1) :=
    P.filter fun p ↦ firstDiff p.1 p.2 = N
  have hQ : Q.Nonempty := by
    have hNmem : N ∈ D := D.max'_mem hD
    obtain ⟨p, hpP, hpN⟩ := Finset.mem_image.mp hNmem
    exact ⟨p, Finset.mem_filter.2 ⟨hpP, hpN⟩⟩
  let L : Finset q1 := Q.image Prod.fst
  have hL : L.Nonempty := hQ.image _
  let x : q1 := L.min' hL
  have hxL : x ∈ L := L.min'_mem hL
  obtain ⟨⟨a, b⟩, hpQ, hax⟩ := Finset.mem_image.mp hxL
  simp only at hax
  subst a
  have hpP : (x, b) ∈ P := (Finset.mem_filter.mp hpQ).1
  have hpN : firstDiff x b = N := (Finset.mem_filter.mp hpQ).2
  refine ⟨x, b, ?_⟩
  have hxy := mem_orientedPairs.mp hpP
  refine ⟨hxy.1, hxy.2.1, hxy.2.2, ?_, ?_⟩
  · intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with hablt | hbalt
    · have hpab : (a, b) ∈ P := mem_orientedPairs.2 ⟨ha, hb, hablt⟩
      have hmem : firstDiff a b ∈ D := Finset.mem_image.2 ⟨(a, b), hpab, rfl⟩
      simpa only [hpN] using D.le_max' _ hmem
    · have hpba : (b, a) ∈ P := mem_orientedPairs.2 ⟨hb, ha, hbalt⟩
      have hmem : firstDiff b a ∈ D := Finset.mem_image.2 ⟨(b, a), hpba, rfl⟩
      rw [firstDiff_comm]
      simpa only [hpN] using D.le_max' _ hmem
  · intro a ha b hb hab hdiff
    have hpab : (a, b) ∈ P := mem_orientedPairs.2 ⟨ha, hb, hab⟩
    have habN : firstDiff a b = N := hdiff.trans hpN
    have hpabQ : (a, b) ∈ Q := Finset.mem_filter.2 ⟨hpab, habN⟩
    have haL : a ∈ L := Finset.mem_image.2 ⟨(a, b), hpabQ, rfl⟩
    exact L.min'_le _ haL

/-- Critical pairs are unique.  The key point is that two distinct upper
endpoints above the same lower endpoint would have a later first difference. -/
theorem q69 {s : Finset q1} {x y x' y' : q1}
    (h : IsCriticalPair s x y) (h' : IsCriticalPair s x' y') :
    x = x' ∧ y = y' := by
  have hdiff_le := h.maximal h'.fst_mem h'.snd_mem h'.lt.ne
  have hdiff_ge := h'.maximal h.fst_mem h.snd_mem h.lt.ne
  have hdiff : firstDiff x y = firstDiff x' y' := le_antisymm hdiff_ge hdiff_le
  have hxx' : x ≤ x' := h.le_lower h'.fst_mem h'.snd_mem h'.lt hdiff.symm
  have hx'x : x' ≤ x := h'.le_lower h.fst_mem h.snd_mem h.lt hdiff
  have hx : x = x' := le_antisymm hxx' hx'x
  subst x'
  refine ⟨rfl, ?_⟩
  by_contra hyy'
  have hlate : firstDiff x y < firstDiff y y' :=
    q30 h.lt h'.lt hyy' hdiff
  exact (not_le_of_gt hlate) (h.maximal h.snd_mem h'.snd_mem hyy')

private noncomputable instance : Inhabited q1 :=
  ⟨hamelBasis.index_nonempty.some⟩

/-- The canonical critical pair.  Its value on sets of size at most one is an
irrelevant default; all specifications below assume `2 ≤ s.card`. -/
noncomputable def q15 (s : Finset q1) : q1 × q1 :=
  if hs : 2 ≤ s.card then
    let h := q47 s hs
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else default

theorem q59 {s : Finset q1} (hs : 2 ≤ s.card) :
    IsCriticalPair s (q15 s).1 (q15 s).2 := by
  rw [q15, dif_pos hs]
  exact Classical.choose_spec (Classical.choose_spec (q47 s hs))

/-- Characterization of the canonical pair.  This is the main interface used
to identify it in structured unions. -/
theorem q40 {s : Finset q1}
    (hs : 2 ≤ s.card) {x y : q1} :
    q15 s = (x, y) ↔ IsCriticalPair s x y := by
  constructor
  · intro hp
    have h := q59 hs
    rw [hp] at h
    exact h
  · intro h
    have hu := q69 (q59 hs) h
    exact Prod.ext hu.1 hu.2

/-- A convenient cross-union characterization: to identify a proposed pair,
it suffices to prove membership and ordinary orientation, an upper bound for
every first difference in the union, and leastness of its lower endpoint among
the maximizing pairs. -/
theorem q22 {s : Finset q1}
    (hs : 2 ≤ s.card) {x y : q1}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hmax : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a ≠ b →
      firstDiff a b ≤ firstDiff x y)
    (hleast : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a < b →
      firstDiff a b = firstDiff x y → x ≤ a) :
    q15 s = (x, y) := by
  exact (q40 hs).2 ⟨hx, hy, hxy, hmax, hleast⟩

/- ## The support colouring -/

/-- Colour a finite support by comparing the ordinary orientation of its
critical pair with the fixed choice well-order. -/
noncomputable def q14 (s : Finset q1) : Fin 2 :=
  by
    classical
    exact if hs : 2 ≤ s.card then
      if WellOrderingRel (q15 s).1 (q15 s).2 then 0 else 1
    else 0

theorem q18 {s : Finset q1}
    (hs : 2 ≤ s.card) {x y : q1}
    (hp : q15 s = (x, y)) (hxy : WellOrderingRel x y) :
    q14 s = 0 := by
  classical
  simp [q14, hs, hp, hxy]

theorem q19 {s : Finset q1}
    (hs : 2 ≤ s.card) {x y : q1}
    (hp : q15 s = (x, y)) (hxy : ¬ WellOrderingRel x y) :
    q14 s = 1 := by
  classical
  simp [q14, hs, hp, hxy]

end Erdos965

end

section


open Function Set

universe u v

namespace Erdos965

variable {ι : Type u} {α : Type v}

private lemma q58 {β : Type*} [Countable β]
    (f : ι → β) {I : Set ι} (hI : ¬ I.Countable) :
    ∃ b, ¬ {i ∈ I | f i = b}.Countable := by
  by_contra! h
  apply hI
  refine (Set.countable_iUnion h).mono ?_
  intro i hi
  exact Set.mem_iUnion.2 ⟨f i, hi, rfl⟩

private lemma q43
    (F : ι → Finset α) (I : Set ι) :
    ∃ J, Maximal (fun J : Set ι ↦ J ⊆ I ∧ J.Pairwise fun i j ↦ Disjoint (F i) (F j)) J := by
  classical
  let P : Set (Set ι) := {J | J ⊆ I ∧ J.Pairwise fun i j ↦ Disjoint (F i) (F j)}
  simpa only [P, Set.mem_ofPred_eq] using
    (zorn_subset P fun c hc hchain ↦ by
      refine ⟨⋃₀ c, ?_, fun J hJ ↦ Set.subset_sUnion_of_mem hJ⟩
      constructor
      · exact Set.sUnion_subset fun J hJ ↦ (hc hJ).1
      · rintro i ⟨Ji, hJi, hiJi⟩ j ⟨Jj, hJj, hjJj⟩ hij
        rcases hchain.total hJi hJj with hsub | hsub
        · exact (hc hJj).2 (hsub hiJi) hjJj hij
        · exact (hc hJi).2 hiJi (hsub hjJj) hij)

/-- If every point-star of a family of nonempty finite sets is countable, then an
uncountable index set has an uncountable pairwise-disjoint subset. -/
private lemma q36
    (F : ι → Finset α) {I : Set ι} (hI : ¬ I.Countable)
    (hne : ∀ i ∈ I, (F i).Nonempty)
    (hstar : ∀ a : α, {i ∈ I | a ∈ F i}.Countable) :
    ∃ J ⊆ I, ¬ J.Countable ∧ J.Pairwise fun i j ↦ Disjoint (F i) (F j) := by
  classical
  obtain ⟨J, hJmax⟩ := q43 F I
  refine ⟨J, hJmax.prop.1, ?_, hJmax.prop.2⟩
  intro hJcount
  let _ : Countable J := hJcount.to_subtype
  let U : Set α := ⋃ j : J, (F j : Set α)
  have hUcount : U.Countable := by
    dsimp [U]
    exact Set.countable_iUnion fun j : J ↦ (F j).countable_toSet
  have hintersects : ∀ i ∈ I, ∃ j ∈ J, ¬ Disjoint (F i) (F j) := by
    intro i hi
    by_contra! hdisj
    have hins : insert i J ⊆ I ∧
        (insert i J).Pairwise fun x y ↦ Disjoint (F x) (F y) := by
      constructor
      · exact Set.insert_subset hi hJmax.prop.1
      · rw [Set.pairwise_insert_of_symm]
        exact ⟨hJmax.prop.2, fun j hj _ ↦ hdisj j hj⟩
    have hiJ : i ∈ J := hJmax.mem_of_prop_insert hins
    exact (hne i hi).ne_empty ((Finset.disjoint_self_iff_empty (F i)).mp (hdisj i hiJ))
  have hsub : I ⊆ ⋃ a : U, {i ∈ I | (a : α) ∈ F i} := by
    intro i hi
    obtain ⟨j, hjJ, hij⟩ := hintersects i hi
    rw [Finset.not_disjoint_iff] at hij
    obtain ⟨a, hai, haj⟩ := hij
    refine Set.mem_iUnion.2 ⟨⟨a, ?_⟩, hi, hai⟩
    exact Set.mem_iUnion.2 ⟨⟨j, hjJ⟩, haj⟩
  apply hI
  let _ : Countable U := hUcount.to_subtype
  refine (Set.countable_iUnion fun a : U ↦ ?_).mono hsub
  exact (hstar a).mono fun i hi ↦ hi

private theorem q53 [DecidableEq α] : ∀ n : ℕ,
    ∀ (F : ι → Finset α) (I : Set ι),
      (∀ i ∈ I, (F i).card = n) → ¬ I.Countable →
      ∃ J ⊆ I, ¬ J.Countable ∧ ∃ r : Finset α,
        ∀ ⦃i⦄, i ∈ J → ∀ ⦃j⦄, j ∈ J → i ≠ j → F i ∩ F j = r
  | 0, F, I, hcard, hI => by
      refine ⟨I, Set.Subset.rfl, hI, ∅, ?_⟩
      intro i hi j hj hij
      have hFi : F i = ∅ := Finset.card_eq_zero.mp (hcard i hi)
      simp [hFi]
  | n + 1, F, I, hcard, hI => by
      classical
      by_cases hstar : ∃ a : α, ¬ {i ∈ I | a ∈ F i}.Countable
      · obtain ⟨a, ha⟩ := hstar
        let Ia : Set ι := {i ∈ I | a ∈ F i}
        let G : ι → Finset α := fun i ↦ (F i).erase a
        have hGcard : ∀ i ∈ Ia, (G i).card = n := by
          intro i hi
          simp only [Ia, Set.mem_ofPred_eq] at hi
          dsimp [G]
          have herase := Finset.card_erase_add_one hi.2
          rw [hcard i hi.1] at herase
          omega
        obtain ⟨J, hJIa, hJunc, r, hr⟩ :=
          q53 n G Ia hGcard ha
        refine ⟨J, hJIa.trans fun i hi ↦ hi.1, hJunc, insert a r, ?_⟩
        intro i hi j hj hij
        have hai : a ∈ F i := (hJIa hi).2
        have haj : a ∈ F j := (hJIa hj).2
        have hcore : G i ∩ G j = r := hr hi hj hij
        rw [← Finset.insert_erase hai, ← Finset.insert_erase haj]
        rw [← Finset.insert_inter_distrib]
        exact congrArg (insert a) hcore
      · push Not at hstar
        have hne : ∀ i ∈ I, (F i).Nonempty := by
          intro i hi
          apply Finset.card_pos.mp
          rw [hcard i hi]
          omega
        obtain ⟨J, hJI, hJunc, hJdisj⟩ :=
          q36 F hI hne hstar
        refine ⟨J, hJI, hJunc, ∅, ?_⟩
        intro i hi j hj hij
        exact Finset.disjoint_iff_inter_eq_empty.mp (hJdisj hi hj hij)

/-- Every uncountably indexed family of finite sets has an uncountable
Δ-subsystem. The family need not be injective. -/
theorem q46 [DecidableEq α]
    (F : ι → Finset α) {I : Set ι} (hI : ¬ I.Countable) :
    ∃ J ⊆ I, ¬ J.Countable ∧ ∃ r : Finset α,
      ∀ ⦃i⦄, i ∈ J → ∀ ⦃j⦄, j ∈ J → i ≠ j → F i ∩ F j = r := by
  obtain ⟨n, hn⟩ := q58 (fun i ↦ (F i).card) hI
  let In : Set ι := {i ∈ I | (F i).card = n}
  obtain ⟨J, hJIn, hJunc, r, hr⟩ :=
    q53 n F In (fun _ hi ↦ hi.2) hn
  exact ⟨J, hJIn.trans fun _ hi ↦ hi.1, hJunc, r, hr⟩

end Erdos965

end

section


open Function Set

universe u v

namespace Erdos965

noncomputable section

/- ## Ordered coordinates for fixed-cardinality finite sets -/

variable {ι : Type u} {α : Type v}

/-- The increasing enumeration of a finite set whose cardinality is known. -/
def q4 [LinearOrder α] {n : ℕ} (F : ι → Finset α)
    (hcard : ∀ i, (F i).card = n) (i : ι) : Fin n → α :=
  (F i).orderEmbOfFin (hcard i)

theorem q6 [LinearOrder α] {n : ℕ} (F : ι → Finset α)
    (hcard : ∀ i, (F i).card = n) (i : ι) (j : Fin n) :
    q4 F hcard i j ∈ F i := by
  exact Finset.orderEmbOfFin_mem _ _ _

theorem q70 [LinearOrder α] {n : ℕ} (F : ι → Finset α)
    (hcard : ∀ i, (F i).card = n) (i : ι) :
    Injective (q4 F hcard i) := by
  exact ((F i).orderEmbOfFin (hcard i)).injective

theorem q67 [LinearOrder α] {n : ℕ} (F : ι → Finset α)
    (hcard : ∀ i, (F i).card = n) (i : ι) :
    StrictMono (q4 F hcard i) := by
  exact ((F i).orderEmbOfFin (hcard i)).strictMono

theorem q29 [LinearOrder α] {n : ℕ} (F : ι → Finset α)
    (hcard : ∀ i, (F i).card = n) (i : ι) :
    Set.range (q4 F hcard i) = (F i : Set α) := by
  exact Finset.range_orderEmbOfFin _ _

/- ## A common finite prefix separating one finite set -/

/-- One more than the largest first-difference level occurring among pairs
of elements of `s`.  Restriction to this many bits is injective on `s`. -/
def q12 (s : Finset q1) : ℕ :=
  s.sup fun x ↦ s.sup fun y ↦ firstDiff x y + 1

theorem q48 {s : Finset q1} {x y : q1}
    (hx : x ∈ s) (hy : y ∈ s) :
    firstDiff x y < q12 s := by
  apply Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
  dsimp [q12]
  exact (Finset.le_sup (s := s) (f := fun y ↦ firstDiff x y + 1) hy).trans
    (Finset.le_sup (s := s) (f := fun x ↦
      s.sup fun y ↦ firstDiff x y + 1) hx)

/-- If two finite prefixes differ, the first differing bit occurs inside the
prefix. -/
theorem q66 {x y : q1} {L : ℕ}
    (hres : PiNat.res (q2 x) L ≠ PiNat.res (q2 y) L) :
    firstDiff x y < L := by
  by_contra h
  apply hres
  rw [PiNat.res_eq_res]
  intro m hm
  exact q10
    (hm.trans_le (le_of_not_gt h))

/-- A first difference inside the restriction length makes the restrictions
different. -/
theorem q63 {x y : q1} {L : ℕ}
    (hxy : x ≠ y) (hfd : firstDiff x y < L) :
    PiNat.res (q2 x) L ≠ PiNat.res (q2 y) L := by
  intro hres
  have heq := PiNat.res_eq_res.mp hres hfd
  exact q16 hxy heq

theorem q72 (s : Finset q1) :
    Set.InjOn (fun x ↦ PiNat.res (q2 x) (q12 s))
      (s : Set q1) := by
  intro x hx y hy hres
  by_contra hxy
  exact q63 hxy
    (q48 (by simpa using hx) (by simpa using hy)) hres

/- ## Uniform-prefix thinning -/

/-- The common data retained when thinning a fixed-size family: a restriction
length, followed by one finite binary prefix for each ordered coordinate. -/
abbrev q71 (n : ℕ) := ℕ × (Fin n → List Bool)

instance prefixRecord_countable (n : ℕ) : Countable (q71 n) :=
  inferInstance

def q68 {n : ℕ} (F : ι → Finset q1)
    (hcard : ∀ i, (F i).card = n) (i : ι) : q71 n :=
  let L := q12 (F i)
  (L, fun j ↦ PiNat.res (q2 (q4 F hcard i j)) L)

/-- An uncountable subfamily on which the separating restriction length and
all coordinate prefixes are constant. -/
structure UniformPrefixWitness {n : ℕ} (F : ι → Finset q1)
    (hcard : ∀ i, (F i).card = n) where
  carrier : Set ι
  uncountable : ¬ carrier.Countable
  L : ℕ
  prefixes : Fin n → List Bool
  prefixes_injective : Injective prefixes
  prefix_eq : ∀ i ∈ carrier, ∀ j,
    PiNat.res (q2 (q4 F hcard i j)) L = prefixes j

/-- Thin an uncountable fixed-cardinality family to a uniform-prefix witness. -/
theorem q51 {n : ℕ} (F : ι → Finset q1)
    (hcard : ∀ i, (F i).card = n) {I : Set ι} (hI : ¬ I.Countable) :
    ∃ W : UniformPrefixWitness F hcard, W.carrier ⊆ I := by
  let recordOf : ι → q71 n := q68 F hcard
  obtain ⟨r, hr⟩ := q9 recordOf hI
  let J : Set ι := {i ∈ I | recordOf i = r}
  have hJ : ¬ J.Countable := hr
  have hJne : J.Nonempty := by
    by_contra hn
    exact hJ (Set.not_nonempty_iff_eq_empty.mp hn ▸ Set.countable_empty)
  obtain ⟨i₀, hi₀J⟩ := hJne
  let L := r.1
  let p : Fin n → List Bool := r.2
  have hrecord₀ : recordOf i₀ = r := hi₀J.2
  have hL : q12 (F i₀) = L := congrArg Prod.fst hrecord₀
  have hp : ∀ j, PiNat.res (q2 (q4 F hcard i₀ j)) L = p j := by
    intro j
    have h := congrFun (congrArg Prod.snd hrecord₀) j
    simpa [recordOf, q68, L, p, hL] using h
  have hpinj : Injective p := by
    intro j k hjk
    apply q70 F hcard i₀
    apply q72 (F i₀)
    · exact q6 F hcard i₀ j
    · exact q6 F hcard i₀ k
    change PiNat.res (q2 (q4 F hcard i₀ j))
        (q12 (F i₀)) =
      PiNat.res (q2 (q4 F hcard i₀ k))
        (q12 (F i₀))
    rw [hL, hp j, hp k, hjk]
  refine ⟨{
    carrier := J
    uncountable := hJ
    L := L
    prefixes := p
    prefixes_injective := hpinj
    prefix_eq := ?_ }, fun _ hi ↦ hi.1⟩
  intro i hi j
  have hrecord : recordOf i = r := hi.2
  have hLi : q12 (F i) = L := congrArg Prod.fst hrecord
  have h := congrFun (congrArg Prod.snd hrecord) j
  simpa [recordOf, q68, L, p, hLi] using h

/-- Distinct ordered coordinates, even in two different members of the
uniform family, split before the common restriction length. -/
theorem UniformPrefixWitness.crossCoordinate_firstDiff_lt {n : ℕ}
    (F : ι → Finset q1) (hcard : ∀ i, (F i).card = n)
    (W : UniformPrefixWitness F hcard) {i k : ι} (hi : i ∈ W.carrier)
    (hk : k ∈ W.carrier) {j l : Fin n} (hjl : j ≠ l) :
    firstDiff (q4 F hcard i j) (q4 F hcard k l) < W.L := by
  apply q66
  rw [W.prefix_eq i hi j, W.prefix_eq k hk l]
  exact W.prefixes_injective.ne hjl

end

end Erdos965

end

section


open Function Set

universe u

namespace Erdos965
namespace FiniteColoring

variable {ι : Type u}

/- ## Simultaneous normalization of finitely many coordinates -/

/-- A coordinate is normalized on `J` if it is constant there, or if it is
injective and every one of its strict initial segments (for the fixed
well-order) is countable. -/
def q11 (p : ι → q1) (J : Set ι) : Prop :=
  (∃ b, ∀ x ∈ J, p x = b) ∨
    InjOn p J ∧ ∀ x ∈ J, {y ∈ J | WellOrderingRel (p y) (p x)}.Countable

namespace q11

/-- Coordinate normalization is preserved when the index set is thinned. -/
theorem mono {p : ι → q1} {J K : Set ι}
    (h : q11 p J) (hKJ : K ⊆ J) :
    q11 p K := by
  rcases h with hconst | ⟨hinj, hlower⟩
  · exact Or.inl ⟨hconst.choose, fun x hx ↦ hconst.choose_spec x (hKJ hx)⟩
  · refine Or.inr ⟨hinj.mono hKJ, ?_⟩
    intro x hx
    refine (hlower x (hKJ hx)).mono ?_
    intro y hy
    exact ⟨hKJ hy.1, hy.2⟩

end q11

/-- Simultaneous coordinate normalization on an uncountable thinning of an
initial index set. -/
structure CoordinateNormalization {n : ℕ} (p : Fin n → ι → q1)
    (I J : Set ι) : Prop where
  subset : J ⊆ I
  uncountable : ¬ J.Countable
  normalized : ∀ j, q11 (p j) J

namespace CoordinateNormalization

/-- A simultaneous normalization remains valid after any further
uncountable thinning. -/
theorem mono {n : ℕ} {p : Fin n → ι → q1} {I J K : Set ι}
    (h : CoordinateNormalization p I J) (hKJ : K ⊆ J)
    (hKunc : ¬ K.Countable) : CoordinateNormalization p I K where
  subset := hKJ.trans h.subset
  uncountable := hKunc
  normalized j := (h.normalized j).mono hKJ

end CoordinateNormalization

/-- Normalize the coordinates in a prescribed finite set.  This is the
inductive engine used for all coordinates below. -/
private theorem q52 {n : ℕ}
    (p : Fin n → ι → q1) (s : Finset (Fin n))
    (I : Set ι) (hI : ¬ I.Countable) :
    ∃ J ⊆ I, ¬ J.Countable ∧
      ∀ j ∈ s, q11 (p j) J := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty =>
      exact ⟨I, Set.Subset.rfl, hI, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨J, hJI, hJunc, hJnorm⟩ := ih I hI
      obtain ⟨K, hKJ, hKunc, hKcase⟩ :=
        q41 (p a) hJunc
      rcases hKcase with hconst | hinj
      · refine ⟨K, hKJ.trans hJI, hKunc, ?_⟩
        intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact Or.inl hconst
        · exact (hJnorm j hj).mono hKJ
      · obtain ⟨L, hLK, hLunc, hlower⟩ :=
          q50 (r := WellOrderingRel) (p a) hKunc hinj
        refine ⟨L, hLK.trans (hKJ.trans hJI), hLunc, ?_⟩
        intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact Or.inr ⟨hinj.mono hLK, hlower⟩
        · exact (hJnorm j hj).mono (hLK.trans hKJ)

/-- Any finite family of Hamel-index-valued coordinate maps can be
simultaneously normalized on an uncountable subset. -/
theorem exists_coordinateNormalization {n : ℕ}
    (p : Fin n → ι → q1) {I : Set ι} (hI : ¬ I.Countable) :
    ∃ J, CoordinateNormalization p I J := by
  obtain ⟨J, hJI, hJunc, hnorm⟩ :=
    q52 p Finset.univ I hI
  exact ⟨J, hJI, hJunc, fun j ↦ hnorm j (Finset.mem_univ j)⟩

/- ## Ordered coordinates of a uniform finite-set family -/

/-- The `j`th member, in ordinary increasing order, of a uniformly
`n`-element family of finite sets. -/
noncomputable def coordinate {n : ℕ} (F : ι → Finset q1)
    (hcard : ∀ i, (F i).card = n) (j : Fin n) (i : ι) : q1 :=
  q4 F hcard i j

/-- Normalize all ordered coordinates of a uniform-prefix witness while
remaining inside its carrier.  Thus every prefix identity furnished by `W`
is preserved automatically. -/
theorem exists_coordinateNormalization_of_uniformPrefixWitness {n : ℕ}
    (F : ι → Finset q1) (hcard : ∀ i, (F i).card = n)
    (W : UniformPrefixWitness F hcard) :
    ∃ J, CoordinateNormalization
      (fun j i ↦ q4 F hcard i j) W.carrier J :=
  Erdos965.FiniteColoring.exists_coordinateNormalization
    (fun (j : Fin n) (i : ι) ↦ q4 F hcard i j) W.uncountable

end FiniteColoring
end Erdos965

end

section


open Function Set

universe u

namespace Erdos965

variable {ι : Type u}

/- ## Countable exceptional prefix fibres -/

/-- The first `n` bits of the rational-cut code of a Hamel index. -/
noncomputable def q7 (n : ℕ) (x : q1) : Fin n → Bool :=
  fun i ↦ q2 x i

/-- Points which belong to a countable relative prefix fibre at some finite
depth.  There are only countably many depths and finitely many prefixes at
each depth, so this is a countable exceptional set. -/
def q28 (p : ι → q1) (I : Set ι) : Set ι :=
  {x ∈ I | ∃ n, {y ∈ I | q7 n (p y) = q7 n (p x)}.Countable}

theorem q34 (p : ι → q1) (I : Set ι) :
    (q28 p I).Countable := by
  classical
  refine (Set.countable_iUnion fun n ↦
    q37
      (fun x ↦ q7 n (p x)) I).mono ?_
  rintro x ⟨hxI, n, hn⟩
  exact Set.mem_iUnion.2 ⟨n, hxI, hn⟩

/-- A point outside `q28` has an uncountable relative prefix
fibre at every finite depth. -/
theorem q20 (p : ι → q1) (I : Set ι)
    {x : ι} (hxI : x ∈ I) (hx : x ∉ q28 p I) (n : ℕ) :
    ¬ {y ∈ I | q7 n (p y) = q7 n (p x)}.Countable := by
  intro h
  exact hx ⟨hxI, n, h⟩

/- ## Prefixes determine the split level and ordinary orientation -/

/-- If `x` and `y` have the same length-`N+1` prefixes as two distinct
points `a` and `b`, where `N` is the first difference of `a` and `b`, then
`N` is also the first difference of `x` and `y`. -/
theorem q39 {x y a b : q1}
    (hab : a ≠ b)
    (hx : q7 (firstDiff a b + 1) x = q7 (firstDiff a b + 1) a)
    (hy : q7 (firstDiff a b + 1) y = q7 (firstDiff a b + 1) b) :
    firstDiff x y = firstDiff a b := by
  let N := firstDiff a b
  have hxN : q2 x N = q2 a N :=
    congrFun hx ⟨N, by omega⟩
  have hyN : q2 y N = q2 b N :=
    congrFun hy ⟨N, by omega⟩
  have habN : q2 a N ≠ q2 b N := by
    simpa only [N] using q16 hab
  have hxyN : q2 x N ≠ q2 y N := by
    intro h
    exact habN (hxN.symm.trans (h.trans hyN))
  have hcodeNe : q2 x ≠ q2 y := by
    intro h
    exact hxyN (congrFun h N)
  have hge : N ≤ firstDiff x y := by
    rw [firstDiff]
    refine (PiNat.mem_cylinder_iff_le_firstDiff hcodeNe N).1 ?_
    intro i hi
    have hxi : q2 x i = q2 a i :=
      congrFun hx ⟨i, by omega⟩
    have hyi : q2 y i = q2 b i :=
      congrFun hy ⟨i, by omega⟩
    calc
      q2 x i = q2 a i := hxi
      _ = q2 b i := q10 hi
      _ = q2 y i := hyi.symm
  have hle : firstDiff x y ≤ N := by
    by_contra h
    exact hxyN (q10 (Nat.lt_of_not_ge h))
  exact le_antisymm hle hge

/-- The same prefix hypotheses also preserve ordinary orientation. -/
theorem q24 {x y a b : q1} (hab : a < b)
    (hx : q7 (firstDiff a b + 1) x = q7 (firstDiff a b + 1) a)
    (hy : q7 (firstDiff a b + 1) y = q7 (firstDiff a b + 1) b) :
    x < y := by
  let N := firstDiff a b
  have hxN : q2 x N = q2 a N :=
    congrFun hx ⟨N, by omega⟩
  have hyN : q2 y N = q2 b N :=
    congrFun hy ⟨N, by omega⟩
  have habBits : q2 a N = false ∧ q2 b N = true := by
    simpa only [N] using q13 hab
  have hxBit : q2 x N = false := hxN.trans habBits.1
  have hyBit : q2 y N = true := hyN.trans habBits.2
  have hxLe : (x : ℝ) ≤ ((q42 N : ℚ) : ℝ) := by
    have : ¬ (((q42 N : ℚ) : ℝ) < (x : ℝ)) := by
      change decide (((q42 N : ℚ) : ℝ) < (x : ℝ)) = false at hxBit
      exact of_decide_eq_false hxBit
    exact le_of_not_gt this
  have hyLt : (((q42 N : ℚ) : ℝ) < (y : ℝ)) := by
    change decide (((q42 N : ℚ) : ℝ) < (y : ℝ)) = true at hyBit
    exact of_decide_eq_true hyBit
  exact hxLe.trans_lt hyLt

/- ## The uncountable binary-cylinder split -/

/-- Two uncountable subfamilies on which `p` is injective can be thinned to
uncountable subfamilies separated by one fixed binary split.  Across the two
subfamilies the first-difference level is constant and the ordinary order has
one fixed orientation.

This is the form needed when identifying the critical pair in a structured
union of finite supports. -/
theorem q54 (p : ι → q1) {D U V : Set ι}
    (hp : InjOn p D) (hUD : U ⊆ D) (hVD : V ⊆ D)
    (hU : ¬ U.Countable) (hV : ¬ V.Countable) :
    ∃ (U' V' : Set ι) (N : ℕ),
      U' ⊆ U ∧ V' ⊆ V ∧ ¬ U'.Countable ∧ ¬ V'.Countable ∧
        (∀ u ∈ U', ∀ v ∈ V', firstDiff (p u) (p v) = N) ∧
        ((∀ u ∈ U', ∀ v ∈ V', p u < p v) ∨
          ∀ u ∈ U', ∀ v ∈ V', p v < p u) := by
  classical
  let BU := q28 p U
  let BV := q28 p V
  have hBU : BU.Countable := q34 p U
  have hBV : BV.Countable := q34 p V
  obtain ⟨u₀, hu₀U, hu₀good⟩ :=
    q5 hU hBU
  obtain ⟨v₀, hv₀V, hv₀good⟩ :=
    q5 hV
      (hBV.union (Set.countable_singleton u₀))
  have hv₀BV : v₀ ∉ BV := by
    intro hv
    exact hv₀good (Or.inl hv)
  have hv₀ne : v₀ ≠ u₀ := by
    intro h
    exact hv₀good (Or.inr h)
  have hpne : p u₀ ≠ p v₀ := by
    intro h
    exact hv₀ne (hp (hVD hv₀V) (hUD hu₀U) h.symm)
  let N := firstDiff (p u₀) (p v₀)
  let U' : Set ι :=
    {u ∈ U | q7 (N + 1) (p u) = q7 (N + 1) (p u₀)}
  let V' : Set ι :=
    {v ∈ V | q7 (N + 1) (p v) = q7 (N + 1) (p v₀)}
  have hU'sub : U' ⊆ U := fun _ h ↦ h.1
  have hV'sub : V' ⊆ V := fun _ h ↦ h.1
  have hU' : ¬ U'.Countable := by
    simpa only [U', N, BU] using
      q20 p U hu₀U hu₀good (N + 1)
  have hV' : ¬ V'.Countable := by
    simpa only [V', N, BV] using
      q20 p V hv₀V hv₀BV (N + 1)
  have hdiff : ∀ u ∈ U', ∀ v ∈ V', firstDiff (p u) (p v) = N := by
    intro u hu v hv
    simpa only [N] using
      q39 hpne hu.2 hv.2
  refine ⟨U', V', N, hU'sub, hV'sub, hU', hV', hdiff, ?_⟩
  rcases lt_or_gt_of_ne hpne with huv | hvu
  · exact Or.inl fun u hu v hv ↦ by
      exact q24 huv hu.2 hv.2
  · exact Or.inr fun u hu v hv ↦ by
      have hvPrefix :
          q7 (firstDiff (p v₀) (p u₀) + 1) (p v) =
            q7 (firstDiff (p v₀) (p u₀) + 1) (p v₀) := by
        rw [firstDiff_comm (p v₀) (p u₀)]
        simpa only [N] using hv.2
      have huPrefix :
          q7 (firstDiff (p v₀) (p u₀) + 1) (p u) =
            q7 (firstDiff (p v₀) (p u₀) + 1) (p u₀) := by
        rw [firstDiff_comm (p v₀) (p u₀)]
        simpa only [N] using hu.2
      exact q24 hvu hvPrefix huPrefix

end Erdos965

end

section


open Function Set

universe u

namespace Erdos965

noncomputable section

/- ## Simultaneous splitting of the varying coordinates -/

structure FiniteSplitWitness {ι : Type u} {n : ℕ}
    (p : Fin n → ι → q1) (D : Set ι) (M : Finset (Fin n)) where
  left : Set ι
  right : Set ι
  left_subset : left ⊆ D
  right_subset : right ⊆ D
  left_uncountable : ¬ left.Countable
  right_uncountable : ¬ right.Countable
  level : Fin n → ℕ
  split : ∀ j ∈ M,
    (∀ a ∈ left, ∀ b ∈ right, firstDiff (p j a) (p j b) = level j) ∧
      ((∀ a ∈ left, ∀ b ∈ right, p j a < p j b) ∨
        ∀ a ∈ left, ∀ b ∈ right, p j b < p j a)

theorem q57 {ι : Type u} {n : ℕ}
    (p : Fin n → ι → q1) (D : Set ι) (M : Finset (Fin n))
    (hD : ¬ D.Countable) (hinj : ∀ j ∈ M, InjOn (p j) D) :
    Nonempty (FiniteSplitWitness p D M) := by
  classical
  induction M using Finset.induction_on with
  | empty =>
      exact ⟨{
        left := D
        right := D
        left_subset := Set.Subset.rfl
        right_subset := Set.Subset.rfl
        left_uncountable := hD
        right_uncountable := hD
        level := fun _ ↦ 0
        split := by simp }⟩
  | @insert j M hjM ih =>
      have hinjM : ∀ k ∈ M, InjOn (p k) D := by
        intro k hk
        exact hinj k (Finset.mem_insert_of_mem hk)
      obtain ⟨W⟩ := ih hinjM
      obtain ⟨U, V, N, hUW, hVW, hUunc, hVunc, hdiff, hord⟩ :=
        q54 (p j) (hinj j (Finset.mem_insert_self j M))
          W.left_subset W.right_subset W.left_uncountable W.right_uncountable
      refine ⟨{
        left := U
        right := V
        left_subset := hUW.trans W.left_subset
        right_subset := hVW.trans W.right_subset
        left_uncountable := hUunc
        right_uncountable := hVunc
        level := Function.update W.level j N
        split := ?_ }⟩
      intro k hk
      rw [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · simpa using And.intro hdiff hord
      · obtain ⟨hkdiff, hkord⟩ := W.split k hk
        have hkj : k ≠ j := fun h ↦ hjM (h ▸ hk)
        constructor
        · simpa [Function.update, hkj] using
            (fun a ha b hb ↦ hkdiff a (hUW ha) b (hVW hb))
        · rcases hkord with hkord | hkord
          · exact Or.inl fun a ha b hb ↦ hkord a (hUW ha) b (hVW hb)
          · exact Or.inr fun a ha b hb ↦ hkord a (hUW ha) b (hVW hb)

/- ## Structural lemmas for one uniform family -/

private theorem q23 {ι : Type u} {n : ℕ}
    (F : ι → Finset q1) (hcard : ∀ i, (F i).card = n)
    (W : UniformPrefixWitness F hcard) {a b : ι}
    (ha : a ∈ W.carrier) (hb : b ∈ W.carrier) {j k : Fin n} (hjk : j < k) :
    q4 F hcard a j < q4 F hcard b k := by
  let x := q4 F hcard a j
  let y := q4 F hcard a k
  let x' := q4 F hcard a j
  let y' := q4 F hcard b k
  have hxy : x < y := q67 F hcard a hjk
  have hN : firstDiff x y < W.L :=
    W.crossCoordinate_firstDiff_lt F hcard ha ha hjk.ne
  have hbits := q13 hxy
  have hy' : q2 y' (firstDiff x y) = q2 y (firstDiff x y) := by
    apply PiNat.res_eq_res.mp
      ((W.prefix_eq b hb k).trans (W.prefix_eq a ha k).symm)
    exact hN
  exact q44 hbits.1 (hy'.trans hbits.2)

theorem q56 {ι : Type u} {n : ℕ}
    (F : ι → Finset q1) (hcard : ∀ i, (F i).card = n) {a b : ι}
    (h : ∀ j, q4 F hcard a j = q4 F hcard b j) :
    F a = F b := by
  ext x
  constructor
  · intro hx
    have hx' : x ∈ (F a : Set q1) := hx
    rw [← q29 F hcard a] at hx'
    obtain ⟨j, rfl⟩ := hx'
    rw [h j]
    exact q6 F hcard b j
  · intro hx
    have hx' : x ∈ (F b : Set q1) := hx
    rw [← q29 F hcard b] at hx'
    obtain ⟨j, rfl⟩ := hx'
    rw [← h j]
    exact q6 F hcard a j

theorem q61 {ι : Type u} {n : ℕ}
    (F : ι → Finset q1) (hcard : ∀ i, (F i).card = n)
    (W : UniformPrefixWitness F hcard) {D : Set ι} {M : Finset (Fin n)}
    (hDW : D ⊆ W.carrier)
    (hconst : ∀ j ∉ M, ∃ c, ∀ i ∈ D, q4 F hcard i j = c)
    (S : FiniteSplitWitness (fun j i ↦ q4 F hcard i j) D M)
    {jstar : Fin n} (hjstarM : jstar ∈ M)
    (hlevel_le : ∀ j ∈ M, S.level j ≤ S.level jstar)
    (hlevel_ge : ∀ j ∈ M, W.L ≤ S.level j)
    (hjstarleast : ∀ j ∈ M, S.level j = S.level jstar → jstar ≤ j)
    {a b : ι} (ha : a ∈ S.left) (hb : b ∈ S.right) :
    q15 (F a ∪ F b) =
      (min (q4 F hcard a jstar) (q4 F hcard b jstar),
        max (q4 F hcard a jstar) (q4 F hcard b jstar)) := by
  classical
  let p : Fin n → ι → q1 := fun j i ↦ q4 F hcard i j
  let m := S.level jstar
  have haD : a ∈ D := S.left_subset ha
  have hbD : b ∈ D := S.right_subset hb
  have haW : a ∈ W.carrier := hDW haD
  have hbW : b ∈ W.carrier := hDW hbD
  have hLm : W.L ≤ m := hlevel_ge jstar hjstarM
  have hjstarsplit := S.split jstar hjstarM
  have hjstardiff : firstDiff (p jstar a) (p jstar b) = m :=
    hjstarsplit.1 a ha b hb
  have hcoord : ∀ {z}, z ∈ F a ∪ F b →
      ∃ j, z = p j a ∨ z = p j b := by
    intro z hz
    rw [Finset.mem_union] at hz
    rcases hz with hz | hz
    · have hz' : z ∈ (F a : Set q1) := hz
      rw [← q29 F hcard a] at hz'
      obtain ⟨j, rfl⟩ := hz'
      exact ⟨j, Or.inl rfl⟩
    · have hz' : z ∈ (F b : Set q1) := hz
      rw [← q29 F hcard b] at hz'
      obtain ⟨j, rfl⟩ := hz'
      exact ⟨j, Or.inr rfl⟩
  have hcross_lt : ∀ {r s : ι}, r ∈ D → s ∈ D →
      ∀ {j k : Fin n}, j ≠ k → firstDiff (p j r) (p k s) < W.L := by
    intro r s hr hs j k hjk
    exact W.crossCoordinate_firstDiff_lt F hcard (hDW hr) (hDW hs) hjk
  have hbound : ∀ {z}, z ∈ F a ∪ F b → ∀ {w}, w ∈ F a ∪ F b → z ≠ w →
      firstDiff z w ≤ m := by
    intro z hz w hw hzw
    obtain ⟨j, hzj⟩ := hcoord hz
    obtain ⟨k, hwk⟩ := hcoord hw
    rcases hzj with rfl | rfl <;> rcases hwk with rfl | rfl
    · by_cases hjk : j = k
      · subst k
        exact (hzw rfl).elim
      · exact (hcross_lt haD haD hjk).le.trans hLm
    · by_cases hjk : j = k
      · subst k
        by_cases hjM : j ∈ M
        · exact (S.split j hjM).1 a ha b hb ▸ hlevel_le j hjM
        · obtain ⟨c, hc⟩ := hconst j hjM
          exact (hzw ((hc a haD).trans (hc b hbD).symm)).elim
      · exact (hcross_lt haD hbD hjk).le.trans hLm
    · by_cases hjk : j = k
      · subst k
        by_cases hjM : j ∈ M
        · rw [firstDiff_comm]
          exact (S.split j hjM).1 a ha b hb ▸ hlevel_le j hjM
        · obtain ⟨c, hc⟩ := hconst j hjM
          exact (hzw ((hc b hbD).trans (hc a haD).symm)).elim
      · exact (hcross_lt hbD haD hjk).le.trans hLm
    · by_cases hjk : j = k
      · subst k
        exact (hzw rfl).elim
      · exact (hcross_lt hbD hbD hjk).le.trans hLm
  have hlo_le_of_max : ∀ {z}, z ∈ F a ∪ F b → ∀ {w}, w ∈ F a ∪ F b →
      z < w → firstDiff z w = m →
      min (p jstar a) (p jstar b) ≤ z := by
    intro z hz w hw hzw hzwm
    obtain ⟨j, hzj⟩ := hcoord hz
    obtain ⟨k, hwk⟩ := hcoord hw
    have hcoord_le_a {j : Fin n} (hjM : j ∈ M) (hjm : S.level j = m) :
        min (p jstar a) (p jstar b) ≤ p j a := by
      have hjstarj : jstar ≤ j := hjstarleast j hjM hjm
      rcases hjstarj.eq_or_lt with hEq | hlt
      · subst j
        exact min_le_left _ _
      · exact (min_le_left _ _).trans
          (by simpa only [p] using
            (q23 F hcard W haW haW hlt).le)
    have hcoord_le_b {j : Fin n} (hjM : j ∈ M) (hjm : S.level j = m) :
        min (p jstar a) (p jstar b) ≤ p j b := by
      have hjstarj : jstar ≤ j := hjstarleast j hjM hjm
      rcases hjstarj.eq_or_lt with hEq | hlt
      · subst j
        exact min_le_right _ _
      · exact (min_le_left _ _).trans
          (by simpa only [p] using
            (q23 F hcard W haW hbW hlt).le)
    rcases hzj with rfl | rfl <;> rcases hwk with rfl | rfl
    · by_cases hjk : j = k
      · subst k
        exact (hzw.false).elim
      · have hlt := hcross_lt haD haD hjk
        omega
    · by_cases hjk : j = k
      · subst k
        by_cases hjM : j ∈ M
        · have hjm : S.level j = m := by
            exact ((S.split j hjM).1 a ha b hb).symm.trans hzwm
          exact hcoord_le_a hjM hjm
        · obtain ⟨c, hc⟩ := hconst j hjM
          exact (hzw.ne ((hc a haD).trans (hc b hbD).symm)).elim
      · have hlt := hcross_lt haD hbD hjk
        omega
    · by_cases hjk : j = k
      · subst k
        by_cases hjM : j ∈ M
        · have hjm : S.level j = m := by
            have hforward : firstDiff (p j a) (p j b) = m := by
              rw [firstDiff_comm]
              exact hzwm
            exact ((S.split j hjM).1 a ha b hb).symm.trans hforward
          exact hcoord_le_b hjM hjm
        · obtain ⟨c, hc⟩ := hconst j hjM
          exact (hzw.ne ((hc b hbD).trans (hc a haD).symm)).elim
      · have hlt := hcross_lt hbD haD hjk
        omega
    · by_cases hjk : j = k
      · subst k
        exact (hzw.false).elim
      · have hlt := hcross_lt hbD hbD hjk
        omega
  rcases hjstarsplit.2 with hord | hord
  · have hs : 2 ≤ (F a ∪ F b).card := by
      have hcard' : 1 < (F a ∪ F b).card := Finset.one_lt_card.mpr
        ⟨p jstar a, Finset.mem_union_left _ (q6 F hcard a jstar),
          p jstar b, Finset.mem_union_right _ (q6 F hcard b jstar),
          (hord a ha b hb).ne⟩
      omega
    have hp := q22 hs
      (Finset.mem_union_left _ (q6 F hcard a jstar))
      (Finset.mem_union_right _ (q6 F hcard b jstar))
      (hord a ha b hb)
      (by
        intro z hz w hw hzw
        exact (hbound hz hw hzw).trans_eq hjstardiff.symm)
      (by
        intro z hz w hw hzw hdiff
        have hlo := hlo_le_of_max hz hw hzw (hdiff.trans hjstardiff)
        rw [min_eq_left (hord a ha b hb).le] at hlo
        exact hlo)
    simpa [min_eq_left (hord a ha b hb).le, max_eq_right (hord a ha b hb).le] using hp
  · have hs : 2 ≤ (F a ∪ F b).card := by
      have hcard' : 1 < (F a ∪ F b).card := Finset.one_lt_card.mpr
        ⟨p jstar b, Finset.mem_union_right _ (q6 F hcard b jstar),
          p jstar a, Finset.mem_union_left _ (q6 F hcard a jstar),
          (hord a ha b hb).ne⟩
      omega
    have hreverseDiff : firstDiff (p jstar b) (p jstar a) = m := by
      rw [firstDiff_comm]
      exact hjstardiff
    have hp := q22 hs
      (Finset.mem_union_right _ (q6 F hcard b jstar))
      (Finset.mem_union_left _ (q6 F hcard a jstar))
      (hord a ha b hb)
      (by
        intro z hz w hw hzw
        exact (hbound hz hw hzw).trans_eq hreverseDiff.symm)
      (by
        intro z hz w hw hzw hdiff
        have hlo := hlo_le_of_max hz hw hzw (hdiff.trans hreverseDiff)
        rw [min_eq_right (hord a ha b hb).le] at hlo
        exact hlo)
    simpa [min_eq_right (hord a ha b hb).le, max_eq_left (hord a ha b hb).le] using hp

end

end Erdos965

end

section


open Function Set Module

namespace Erdos965

/-- The finite support of a real in the chosen Hamel basis. -/
noncomputable def q3 (x : ℝ) : Finset q1 :=
  (hamelBasis.repr x).support

/-- Coordinates on a fixed finite support determine the real uniquely. -/
noncomputable def q73 (s : Finset q1)
    (x : {x : ℝ // q3 x = s}) : s → ℚ :=
  fun i ↦ hamelBasis.repr x.1 i.1

theorem q55 (s : Finset q1) :
    Injective (q73 s) := by
  intro x y hxy
  apply Subtype.ext
  apply hamelBasis.repr.injective
  ext i
  by_cases hi : i ∈ s
  · exact congrFun hxy ⟨i, hi⟩
  · have hix : i ∉ q3 x.1 := by simpa [x.2]
    have hiy : i ∉ q3 y.1 := by simpa [y.2]
    rw [Finsupp.notMem_support_iff.mp hix, Finsupp.notMem_support_iff.mp hiy]

/-- Only countably many reals have any specified finite Hamel support. -/
theorem q65 (s : Finset q1) :
    ({x : ℝ | q3 x = s} : Set ℝ).Countable := by
  rw [← Set.countable_coe_iff]
  exact (q55 s).countable

/-- An uncountable set of reals has uncountably many Hamel supports. -/
theorem q45 {A : Set ℝ} (hA : ¬ A.Countable) :
    ¬ (q3 '' A).Countable := by
  apply q17 q3 hA
  intro s
  exact (q65 s).mono fun _ hx ↦ hx.2

/-- The tuple of Hamel coefficients on a finite root. -/
noncomputable def q75 (root : Finset q1) (x : ℝ) : root → ℚ :=
  fun i ↦ hamelBasis.repr x i.1

/-- On an uncountable subset, the coefficient tuple on a fixed finite root
can be made constant. -/
theorem q31 (root : Finset q1)
    {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ (q : root → ℚ) (A' : Set ℝ),
      A' ⊆ A ∧ ¬ A'.Countable ∧
        ∀ x ∈ A', ∀ i : root, hamelBasis.repr x i.1 = q i := by
  obtain ⟨q, hq⟩ := q9 (q75 root) hA
  let A' : Set ℝ := {x ∈ A | q75 root x = q}
  refine ⟨q, A', ?_, hq, ?_⟩
  · intro x hx
    exact hx.1
  · intro x hx i
    exact congrFun hx.2 i

theorem q60 (x y : ℝ) :
    q3 (x + y) ⊆ q3 x ∪ q3 y := by
  change (hamelBasis.repr (x + y)).support ⊆
    (hamelBasis.repr x).support ∪ (hamelBasis.repr y).support
  rw [map_add]
  exact Finsupp.support_add

/-- If every common nonzero coordinate survives addition, support of a sum
is exactly the union of the supports. -/
theorem q33 (x y : ℝ)
    (h : ∀ i, i ∈ q3 x → i ∈ q3 y →
      hamelBasis.repr x i + hamelBasis.repr y i ≠ 0) :
    q3 (x + y) = q3 x ∪ q3 y := by
  apply Finset.Subset.antisymm (q60 x y)
  intro i hi
  rw [Finset.mem_union] at hi
  rw [q3, map_add, Finsupp.mem_support_iff, Finsupp.add_apply]
  rcases hi with hix | hiy
  · by_cases hiy : i ∈ q3 y
    · exact h i hix hiy
    · rw [Finsupp.notMem_support_iff.mp hiy]
      simpa using Finsupp.mem_support_iff.mp hix
  · by_cases hix : i ∈ q3 x
    · exact h i hix hiy
    · rw [Finsupp.notMem_support_iff.mp hix, zero_add]
      exact Finsupp.mem_support_iff.mp hiy

/-- Equal nonzero coefficients on an intersection cannot cancel in
characteristic zero. -/
theorem q26 (x y : ℝ)
    (hEq : ∀ i, i ∈ q3 x → i ∈ q3 y →
      hamelBasis.repr x i = hamelBasis.repr y i) :
    q3 (x + y) = q3 x ∪ q3 y := by
  apply q33 x y
  intro i hix hiy
  have hiy0 : hamelBasis.repr y i ≠ 0 := Finsupp.mem_support_iff.mp hiy
  rw [hEq i hix hiy]
  simpa [← two_mul] using mul_ne_zero (two_ne_zero' ℚ) hiy0

/-- Support addition on one pair from a Δ-system, after coefficients on its
root have been made equal. -/
theorem q27 (root : Finset q1)
    (x y : ℝ) (hDelta : q3 x ∩ q3 y = root)
    (hCoeff : ∀ i ∈ root, hamelBasis.repr x i = hamelBasis.repr y i) :
    q3 (x + y) = q3 x ∪ q3 y := by
  apply q26 x y
  intro i hix hiy
  apply hCoeff i
  rw [← hDelta]
  exact Finset.mem_inter.mpr ⟨hix, hiy⟩

/-- Uniform support addition on a root-coefficient-thinned Δ-system. -/
theorem q8 (root : Finset q1)
    {A : Set ℝ}
    (hDelta : ∀ {x}, x ∈ A → ∀ {y}, y ∈ A → x ≠ y →
      q3 x ∩ q3 y = root)
    (q : root → ℚ)
    (hCoeff : ∀ x ∈ A, ∀ i : root, hamelBasis.repr x i.1 = q i)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    q3 (x + y) = q3 x ∪ q3 y := by
  apply q27 root x y (hDelta hx hy hxy)
  intro i hi
  exact (hCoeff x hx ⟨i, hi⟩).trans (hCoeff y hy ⟨i, hi⟩).symm

/-- Abstract finite-support anti-Ramsey property needed by the Hamel transfer. -/
def q25 (color : Finset q1 → Fin 2) : Prop :=
  ∀ S : Set (Finset q1), ¬ S.Countable →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ c ≠ d ∧ color (a ∪ b) ≠ color (c ∪ d)

/-- A real coloring witnessing the negative solution to Erdős 965. -/
def q38 : Prop :=
  ∃ color : ℝ → Fin 2, ∀ A : Set ℝ, ¬ A.Countable →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
      a ≠ b ∧ c ≠ d ∧ color (a + b) ≠ color (c + d)

/-- An anti-Ramsey coloring of finite Hamel supports transfers to an
anti-Ramsey coloring of the reals. -/
theorem q32
    (color : Finset q1 → Fin 2) (hcolor : q25 color) :
    q38 := by
  let realColor : ℝ → Fin 2 := fun x ↦ color (q3 x)
  refine ⟨realColor, ?_⟩
  intro A hA
  obtain ⟨J, hJA, hJunc, root, hDelta⟩ :=
    q46 q3 hA
  obtain ⟨q, K, hKJ, hKunc, hCoeff⟩ :=
    q31 root hJunc
  have hSuppK : ¬ (q3 '' K).Countable := q45 hKunc
  obtain ⟨sa, hsa, sb, hsb, sc, hsc, sd, hsd, hsab, hscd, hcolors⟩ :=
    hcolor (q3 '' K) hSuppK
  obtain ⟨a, haK, rfl⟩ := hsa
  obtain ⟨b, hbK, rfl⟩ := hsb
  obtain ⟨c, hcK, rfl⟩ := hsc
  obtain ⟨d, hdK, rfl⟩ := hsd
  have hab : a ≠ b := fun hab ↦ hsab (congrArg q3 hab)
  have hcd : c ≠ d := fun hcd ↦ hscd (congrArg q3 hcd)
  have hsum_ab : q3 (a + b) = q3 a ∪ q3 b :=
    q8 root
      (fun {x} hxK {y} hyK hxy ↦ hDelta (hKJ hxK) (hKJ hyK) hxy)
      q hCoeff haK hbK hab
  have hsum_cd : q3 (c + d) = q3 c ∪ q3 d :=
    q8 root
      (fun {x} hxK {y} hyK hxy ↦ hDelta (hKJ hxK) (hKJ hyK) hxy)
      q hCoeff hcK hdK hcd
  refine ⟨a, hJA (hKJ haK), b, hJA (hKJ hbK), c, hJA (hKJ hcK),
    d, hJA (hKJ hdK), hab, hcd, ?_⟩
  simpa [realColor, hsum_ab, hsum_cd] using hcolors

/-- Specialization of the Hamel transfer to the canonical finite-support
coloring. -/
theorem q21
    (hcolor : q25 q14) : q38 :=
  q32 q14 hcolor

end Erdos965

end

section


open Function Set

namespace Erdos965

noncomputable section

/- The finite-support form of Komjáth's anti-Ramsey coloring. -/

theorem q35 :
    q25 q14 := by
  classical
  intro T hT
  obtain ⟨n, hI⟩ :=
    q9 (fun s : Finset q1 ↦ s.card) hT
  let I : Set (Finset q1) := {s ∈ T | s.card = n}
  let ι := I
  let F : ι → Finset q1 := fun s ↦ s.1
  have hcard : ∀ s : ι, (F s).card = n := fun s ↦ s.2.2
  have hι : ¬ (Set.univ : Set ι).Countable := by
    intro hu
    apply hI
    rw [← Set.countable_coe_iff]
    exact Set.countable_univ_iff.mp hu
  obtain ⟨W, hWuniv⟩ :=
    q51 F hcard hι
  obtain ⟨D, ND⟩ :=
    FiniteColoring.exists_coordinateNormalization_of_uniformPrefixWitness F hcard W
  let p : Fin n → ι → q1 := fun j s ↦ q4 F hcard s j
  let M : Finset (Fin n) := Finset.univ.filter fun j ↦ InjOn (p j) D
  have hM_inj : ∀ j ∈ M, InjOn (p j) D := by
    intro j hj
    simpa [M] using (Finset.mem_filter.mp hj).2
  have hconst : ∀ j ∉ M, ∃ c, ∀ s ∈ D, p j s = c := by
    intro j hj
    have hjnot : ¬ InjOn (p j) D := by
      intro hinj
      apply hj
      simp [M, hinj]
    rcases ND.normalized j with hconst | hinj
    · exact hconst
    · exact (hjnot hinj.1).elim
  have hMne : M.Nonempty := by
    by_contra hMempty
    have hMempty' : M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMempty
    have hDne : D.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact ND.uncountable (h ▸ Set.countable_empty)
    obtain ⟨s₀, hs₀⟩ := hDne
    apply ND.uncountable
    refine (Set.countable_singleton s₀).mono ?_
    intro s hs
    have hFs : F s = F s₀ :=
      q56 F hcard fun j ↦ by
        obtain ⟨c, hc⟩ := hconst j (by simp [hMempty'])
        exact (hc s hs).trans (hc s₀ hs₀).symm
    have : s = s₀ := Subtype.ext hFs
    exact Set.mem_singleton_iff.mpr this
  obtain ⟨S⟩ := q57 p D M ND.uncountable hM_inj
  have hleftD : S.left ⊆ D := S.left_subset
  have hrightD : S.right ⊆ D := S.right_subset
  have hleftW : S.left ⊆ W.carrier :=
    S.left_subset.trans ND.subset
  have hrightW : S.right ⊆ W.carrier :=
    S.right_subset.trans ND.subset
  have hleftne : S.left.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact S.left_uncountable (h ▸ Set.countable_empty)
  have hrightne : S.right.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact S.right_uncountable (h ▸ Set.countable_empty)
  let aBase : ι := hleftne.choose
  have haBase : aBase ∈ S.left := hleftne.choose_spec
  let bBase : ι := hrightne.choose
  have hbBase : bBase ∈ S.right := hrightne.choose_spec
  have hlevel_ge : ∀ j ∈ M, W.L ≤ S.level j := by
    intro j hj
    have hpneq : p j aBase ≠ p j bBase := by
      rcases (S.split j hj).2 with hord | hord
      · exact (hord aBase haBase bBase hbBase).ne
      · exact (hord aBase haBase bBase hbBase).ne.symm
    have hprefix :
        PiNat.res (q2 (p j aBase)) W.L =
          PiNat.res (q2 (p j bBase)) W.L := by
      exact (W.prefix_eq aBase (hleftW haBase) j).trans
        (W.prefix_eq bBase (hrightW hbBase) j).symm
    have hle : W.L ≤ firstDiff (p j aBase) (p j bBase) := by
      apply (PiNat.mem_cylinder_iff_le_firstDiff (q62 hpneq) W.L).1
      exact PiNat.res_eq_res.mp hprefix
    rw [(S.split j hj).1 aBase haBase bBase hbBase] at hle
    exact hle
  let levels : Finset ℕ := M.image S.level
  have hlevels : levels.Nonempty := hMne.image _
  let m : ℕ := levels.max' hlevels
  have hmlevels : m ∈ levels := Finset.max'_mem levels hlevels
  obtain ⟨j₀, hj₀M, hj₀m⟩ := Finset.mem_image.mp hmlevels
  let C : Finset (Fin n) := M.filter fun j ↦ S.level j = m
  have hC : C.Nonempty := by
    refine ⟨j₀, ?_⟩
    exact Finset.mem_filter.mpr ⟨hj₀M, hj₀m⟩
  let jstar : Fin n := C.min' hC
  have hjstarC : jstar ∈ C := Finset.min'_mem C hC
  have hjstarM : jstar ∈ M := (Finset.mem_filter.mp hjstarC).1
  have hjstarm : S.level jstar = m := (Finset.mem_filter.mp hjstarC).2
  have hlevel_le : ∀ j ∈ M, S.level j ≤ S.level jstar := by
    intro j hj
    rw [hjstarm]
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have hjstarleast :
      ∀ j ∈ M, S.level j = S.level jstar → jstar ≤ j := by
    intro j hjM hjlevel
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨hjM, hjlevel.trans hjstarm⟩
  have hcrit : ∀ {a b : ι}, a ∈ S.left → b ∈ S.right →
      q15 (F a ∪ F b) =
        (min (p jstar a) (p jstar b), max (p jstar a) (p jstar b)) := by
    intro a b ha hb
    exact q61 F hcard W ND.subset hconst S hjstarM
      hlevel_le hlevel_ge hjstarleast ha hb
  have hjstarLower :
      ∀ x ∈ D, {y ∈ D | WellOrderingRel (p jstar y) (p jstar x)}.Countable := by
    rcases ND.normalized jstar with hc | hi
    · have hinj := hM_inj jstar hjstarM
      obtain ⟨c, hc⟩ := hc
      obtain ⟨x₀, hx₀⟩ := hleftne
      exfalso
      apply ND.uncountable
      refine (Set.countable_singleton x₀).mono ?_
      intro x hx
      have hpx : p jstar x = p jstar x₀ :=
        (hc x hx).trans (hc x₀ (hleftD hx₀)).symm
      exact Set.mem_singleton_iff.mpr (hinj hx (hleftD hx₀) hpx)
    · exact hi.2
  have hjstarInj : InjOn (p jstar) D := hM_inj jstar hjstarM
  obtain ⟨a₀, ha₀⟩ := hleftne
  obtain ⟨b₀, hb₀, hb₀not⟩ :=
    q5 S.right_uncountable
      (hjstarLower a₀ (hleftD ha₀))
  have hp₀ne : p jstar a₀ ≠ p jstar b₀ := by
    rcases (S.split jstar hjstarM).2 with hord | hord
    · exact (hord a₀ ha₀ b₀ hb₀).ne
    · exact (hord a₀ ha₀ b₀ hb₀).ne.symm
  have hW₀ : WellOrderingRel (p jstar a₀) (p jstar b₀) := by
    rcases trichotomous_of WellOrderingRel (p jstar a₀) (p jstar b₀) with h | h | h
    · exact h
    · exact (hp₀ne h).elim
    · exact (hb₀not ⟨hrightD hb₀, h⟩).elim
  obtain ⟨b₁, hb₁⟩ := hrightne
  obtain ⟨a₁, ha₁, ha₁not⟩ :=
    q5 S.left_uncountable
      (hjstarLower b₁ (hrightD hb₁))
  have hp₁ne : p jstar a₁ ≠ p jstar b₁ := by
    rcases (S.split jstar hjstarM).2 with hord | hord
    · exact (hord a₁ ha₁ b₁ hb₁).ne
    · exact (hord a₁ ha₁ b₁ hb₁).ne.symm
  have hW₁ : WellOrderingRel (p jstar b₁) (p jstar a₁) := by
    rcases trichotomous_of WellOrderingRel (p jstar b₁) (p jstar a₁) with h | h | h
    · exact h
    · exact (hp₁ne h.symm).elim
    · exact (ha₁not ⟨hleftD ha₁, h⟩).elim
  have hcard_union : ∀ {a b : ι}, a ∈ S.left → b ∈ S.right →
      2 ≤ (F a ∪ F b).card := by
    intro a b ha hb
    rcases (S.split jstar hjstarM).2 with hord | hord
    · have h : 1 < (F a ∪ F b).card := Finset.one_lt_card.mpr
        ⟨p jstar a, Finset.mem_union_left _ (q6 F hcard a jstar),
          p jstar b, Finset.mem_union_right _ (q6 F hcard b jstar),
          (hord a ha b hb).ne⟩
      omega
    · have h : 1 < (F a ∪ F b).card := Finset.one_lt_card.mpr
        ⟨p jstar b, Finset.mem_union_right _ (q6 F hcard b jstar),
          p jstar a, Finset.mem_union_left _ (q6 F hcard a jstar),
          (hord a ha b hb).ne⟩
      omega
  have ha₀T : F a₀ ∈ T := a₀.2.1
  have hb₀T : F b₀ ∈ T := b₀.2.1
  have ha₁T : F a₁ ∈ T := a₁.2.1
  have hb₁T : F b₁ ∈ T := b₁.2.1
  refine ⟨F a₀, ha₀T, F b₀, hb₀T, F a₁, ha₁T, F b₁, hb₁T, ?_, ?_, ?_⟩
  · intro hab
    exact hp₀ne (congrArg (fun s ↦ q4 (fun t : ι ↦ t.1) hcard s jstar)
      (Subtype.ext hab))
  · intro hab
    exact hp₁ne (congrArg (fun s ↦ q4 (fun t : ι ↦ t.1) hcard s jstar)
      (Subtype.ext hab))
  · rcases (S.split jstar hjstarM).2 with hord | hord
    · have hord₀ := hord a₀ ha₀ b₀ hb₀
      have hord₁ := hord a₁ ha₁ b₁ hb₁
      have hc₀ : q14 (F a₀ ∪ F b₀) = 0 :=
        q18 (hcard_union ha₀ hb₀)
          (by simpa [min_eq_left hord₀.le, max_eq_right hord₀.le] using hcrit ha₀ hb₀) hW₀
      have hc₁ : q14 (F a₁ ∪ F b₁) = 1 :=
        q19 (hcard_union ha₁ hb₁)
          (by simpa [min_eq_left hord₁.le, max_eq_right hord₁.le] using hcrit ha₁ hb₁)
          (fun h ↦
            (show WellFounded WellOrderingRel from IsWellFounded.wf).asymmetric
              _ _ h hW₁)
      simp [hc₀, hc₁]
    · have hord₀ := hord a₀ ha₀ b₀ hb₀
      have hord₁ := hord a₁ ha₁ b₁ hb₁
      have hc₀ : q14 (F a₀ ∪ F b₀) = 1 :=
        q19 (hcard_union ha₀ hb₀)
          (by simpa [min_eq_right hord₀.le, max_eq_left hord₀.le] using hcrit ha₀ hb₀)
          (fun h ↦
            (show WellFounded WellOrderingRel from IsWellFounded.wf).asymmetric
              _ _ h hW₀)
      have hc₁ : q14 (F a₁ ∪ F b₁) = 0 :=
        q18 (hcard_union ha₁ hb₁)
          (by simpa [min_eq_right hord₁.le, max_eq_left hord₁.le] using hcrit ha₁ hb₁) hW₁
      simp [hc₀, hc₁]

end

end Erdos965

end
open Erdos965 Finset

theorem OMA.solution : type_of% @Erdos965.erdos_965.variants.generalization := by
  classical
  intro hom
  obtain ⟨color,hcolor⟩ := q21
    q35
  obtain ⟨k,hk,A,hA,hsame⟩ := hom color
  have hi : A.Infinite := fun h => hA h.countable
  obtain ⟨T,hTA,hTcard⟩ := hi.exists_subset_card_eq (k-2)
  let R := A \ (T : Set ℝ)
  let shift := T.sum id / 2
  let f := fun x : ℝ => x + shift
  have hf : Function.Injective f := fun _ _ h => add_right_cancel h
  have hR : ¬ (f '' R).Countable := by
    intro h
    have hc : R.Countable := (h.preimage hf).mono (fun {x} hx => Set.mem_image_of_mem f hx)
    apply hA
    apply (hc.union T.finite_toSet.countable).mono
    intro x hx
    by_cases hxt : x ∈ T
    · exact Or.inr hxt
    · exact Or.inl ⟨hx,hxt⟩
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,hab,hcd,hne⟩ :=
    hcolor _ hR
  have extend (x y : ℝ) (hx : x ∈ R) (hy : y ∈ R) (hxy : f x ≠ f y) :
      ∃ s : Finset ℝ, ↑s ⊆ A ∧ s.card = k ∧ s.sum id = f x + f y := by
    have hne : x ≠ y := fun h => hxy (congrArg f h)
    have hx' : x ∉ insert y T := by
      rw [mem_insert,not_or]
      exact ⟨hne,hx.2⟩
    refine ⟨insert x (insert y T),?_,?_,?_⟩
    · intro z hz
      simp only [coe_insert,Set.mem_insert_iff] at hz
      rcases hz with rfl|rfl|hz
      · exact hx.1
      · exact hy.1
      · exact hTA hz
    · rw [card_insert_of_notMem hx',card_insert_of_notMem hy.2,hTcard]
      omega
    · rw [sum_insert hx',sum_insert hy.2]
      change x + (y + T.sum id) = (x + T.sum id / 2) + (y + T.sum id / 2)
      ring
  obtain ⟨s,hs,hsk,hss⟩ := extend a b ha hb hab
  obtain ⟨t,ht,htk,htt⟩ := extend c d hc hd hcd
  exact hne (hss ▸ htt ▸ hsame s t hs ht hsk htk)
