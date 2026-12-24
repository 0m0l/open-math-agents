import OMAReductions.R_mo_194281_R1

-- Reduction mo-194281.R1.H2.R1 of step mo-194281.R1.H2
-- Credit: @qixingyiguan

/-!
First partition only the points having a top coordinate. Two boxes with
disjoint traces on that part of the space can meet in at most one point.
The second step asks for local partitions that avoid each such collision
on at least one side. All remaining points can be added as singletons.
-/

namespace OMA.R_mo_194281_R1_H2_R1

open Set OMA.S_mo_194281

/-- Refine on the nonisolated subspace, allowing overlaps elsewhere. -/
def H1 : Prop :=
  ∀ C : Set (Set (ℕ → WithTop ℕ)), ¬ C.Countable →
    (∀ B ∈ C, IsBasicBox B) → ⋃₀ C = univ →
    ∃ D : Set (Set (ℕ → WithTop ℕ)),
      (∀ B ∈ D, IsBasicBox B) ∧
      (∀ B ∈ D, ∃ A ∈ C, B ⊆ A) ∧
      (∀ x : ℕ → WithTop ℕ, (∃ n, x n = ⊤) → x ∈ ⋃₀ D) ∧
      ∀ A ∈ D, ∀ B ∈ D, A ≠ B → ∀ x ∈ A ∩ B, ∀ n, x n ≠ ⊤

/-- Resolve singleton collisions locally. Only points with a top
coordinate must be retained. Each collision must be dropped on one side. -/
def H2 : Prop :=
  ∀ D : Set (Set (ℕ → WithTop ℕ)),
    (∀ B ∈ D, IsBasicBox B) →
    (∀ x : ℕ → WithTop ℕ, (∃ n, x n = ⊤) → x ∈ ⋃₀ D) →
    (∀ A ∈ D, ∀ B ∈ D, A ≠ B →
      (A ∩ B).Subsingleton ∧ ∀ x ∈ A ∩ B, ∀ n, x n ≠ ⊤) →
    ∃ E : Set (ℕ → WithTop ℕ) → Set (Set (ℕ → WithTop ℕ)),
      (∀ B ∈ D, ∀ U ∈ E B, IsBasicBox U ∧ U ⊆ B) ∧
      (∀ B ∈ D, ∀ x ∈ B, (∃ n, x n = ⊤) → x ∈ ⋃₀ E B) ∧
      (∀ B ∈ D, ∀ U ∈ E B, ∀ V ∈ E B, U ≠ V → Disjoint U V) ∧
      ∀ A ∈ D, ∀ B ∈ D, A ≠ B → ∀ x ∈ A ∩ B,
        x ∉ ⋃₀ E A ∨ x ∉ ⋃₀ E B

lemma update_top {B : Set (ℕ → WithTop ℕ)} (hb : IsBasicBox B)
    {x y : ℕ → WithTop ℕ} (hx : x ∈ B) (hy : y ∈ B)
    {n : ℕ} (hne : x n ≠ y n) : Function.update x n ⊤ ∈ B := by
  obtain ⟨U, hU, rfl⟩ := hb
  intro i hi
  by_cases h : i = n
  · subst i
    rw [Function.update_self]
    have a := hx n hi
    have b := hy n hi
    rcases hU n with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm] at a b
      exact (hne ((mem_singleton_iff.mp a).trans (mem_singleton_iff.mp b).symm)).elim
    · rw [hm]
      exact (le_top : (m : WithTop ℕ) ≤ ⊤)
  · rw [Function.update_of_ne h]
    exact hx i hi

lemma small_inter {A B : Set (ℕ → WithTop ℕ)} (ha : IsBasicBox A) (hb : IsBasicBox B)
    (h : ∀ x ∈ A ∩ B, ∀ n, x n ≠ ⊤) : (A ∩ B).Subsingleton := by
  intro x hx y hy
  funext n
  by_contra ne
  exact h (Function.update x n ⊤)
    ⟨update_top ha hx.1 hy.1 ne, update_top hb hx.2 hy.2 ne⟩ n (Function.update_self ..)

lemma isolated_box (x : ℕ → WithTop ℕ) (h : ∀ n, x n ≠ ⊤) : IsBasicBox {x} := by
  refine ⟨fun i => {x i}, fun i => Or.inl ⟨(x i).untop (h i), ?_⟩, ?_⟩
  · exact congrArg (fun t : WithTop ℕ => ({t} : Set (WithTop ℕ)))
      (WithTop.coe_untop (x i) (h i)).symm
  · ext y
    constructor
    · intro hy
      rw [mem_singleton_iff] at hy
      subst y
      exact fun _ _ => rfl
    · intro hy
      exact mem_singleton_iff.mpr (funext fun i => mem_singleton_iff.mp (hy i (mem_univ i)))

lemma fill {C T : Set (Set (ℕ → WithTop ℕ))} (cover : ⋃₀ C = univ)
    (basic : ∀ U ∈ T, IsBasicBox U)
    (refines : ∀ U ∈ T, ∃ A ∈ C, U ⊆ A)
    (part : ∀ U ∈ T, ∀ V ∈ T, U ≠ V → Disjoint U V)
    (hits : ∀ x : ℕ → WithTop ℕ, (∃ n, x n = ⊤) → x ∈ ⋃₀ T) :
    ∃ D : Set (Set (ℕ → WithTop ℕ)), (∀ B ∈ D, IsBasicBox B) ∧ ⋃₀ D = univ ∧
      (∀ B ∈ D, ∃ A ∈ C, B ⊆ A) ∧
      ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := by
  let D := T ∪ {U | ∃ x, x ∉ ⋃₀ T ∧ U = {x}}
  refine ⟨D, ?_, eq_univ_of_forall ?_, ?_, ?_⟩
  · rintro U (hu | ⟨x, hx, rfl⟩)
    · exact basic U hu
    · exact isolated_box x fun n hn => hx (hits x ⟨n, hn⟩)
  · intro x
    by_cases hx : x ∈ ⋃₀ T
    · obtain ⟨U, hu, h⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨U, Or.inl hu, h⟩
    · exact mem_sUnion.mpr ⟨{x}, Or.inr ⟨x, hx, rfl⟩, rfl⟩
  · rintro U (hu | ⟨x, _, rfl⟩)
    · exact refines U hu
    · obtain ⟨A, ha, h⟩ := mem_sUnion.mp (show x ∈ ⋃₀ C by rw [cover]; exact mem_univ x)
      exact ⟨A, ha, singleton_subset_iff.mpr h⟩
  · rintro U (hu | ⟨x, hx, rfl⟩) V (hv | ⟨y, hy, rfl⟩) ne
    · exact part U hu V hv ne
    · exact disjoint_left.mpr fun z hz hzy =>
        hy (mem_sUnion.mpr ⟨U, hu, mem_singleton_iff.mp hzy ▸ hz⟩)
    · exact disjoint_left.mpr fun z hzx hz =>
        hx (mem_sUnion.mpr ⟨V, hv, mem_singleton_iff.mp hzx ▸ hz⟩)
    · apply disjoint_left.mpr
      intro z hzx hzy
      exact ne (congrArg (fun t : ℕ → WithTop ℕ => ({t} : Set (ℕ → WithTop ℕ))) ((mem_singleton_iff.mp hzx).symm.trans
        (mem_singleton_iff.mp hzy)))

theorem main : H1 → H2 → OMA.R_mo_194281_R1.H2 := by
  intro traces resolve C uncountable basic cover
  obtain ⟨D, hd, refines, hits, sep⟩ := traces C uncountable basic cover
  obtain ⟨E, sub, keep, localPart, avoid⟩ := resolve D hd hits fun A ha B hb ne =>
    ⟨small_inter (hd A ha) (hd B hb) (sep A ha B hb ne), sep A ha B hb ne⟩
  let T : Set (Set (ℕ → WithTop ℕ)) := {U | ∃ B ∈ D, U ∈ E B}
  apply fill (T := T) cover
  · rintro U ⟨B, hb, hu⟩
    exact (sub B hb U hu).1
  · rintro U ⟨B, hb, hu⟩
    obtain ⟨A, ha, h⟩ := refines B hb
    exact ⟨A, ha, (sub B hb U hu).2.trans h⟩
  · rintro U ⟨A, ha, hu⟩ V ⟨B, hb, hv⟩ ne
    by_cases eq : A = B
    · subst B
      exact localPart A ha U hu V hv ne
    · apply disjoint_left.mpr
      intro x hx hy
      rcases avoid A ha B hb eq x ⟨(sub A ha U hu).2 hx, (sub B hb V hv).2 hy⟩ with h | h
      · exact h (mem_sUnion.mpr ⟨U, hu, hx⟩)
      · exact h (mem_sUnion.mpr ⟨V, hv, hy⟩)
  · intro x hx
    obtain ⟨B, hb, h⟩ := mem_sUnion.mp (hits x hx)
    obtain ⟨U, hu, hxu⟩ := mem_sUnion.mp (keep B hb x h hx)
    exact mem_sUnion.mpr ⟨U, ⟨B, hb, hu⟩, hxu⟩

end OMA.R_mo_194281_R1_H2_R1
