import OMAStatements.S_mo_77617
import Mathlib

/-!
Disproof. The cardinal aleph0 is regular but not weakly indescribable in the stated sense: the
sentence saying that the domain is nonempty and has no largest element holds in the ordinals
below omega, but fails below every finite ordinal (the empty one, or one with a largest element).
-/

open FirstOrder FirstOrder.Language in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77617.main) := by
  intro h
  have hw := (h Cardinal.aleph0).2 Cardinal.isRegular_aleph0
  unfold OMA.S_mo_77617.Weak at hw
  rw [Cardinal.ord_aleph0] at hw
  have hH : ∀ (a : Ordinal) (R : Set Ordinal), OMA.S_mo_77617.Holds
      (∃' ∀' ∃' (Relations.boundedFormula₂
        (OMA.S_mo_77617.Rel.mem : OMA.S_mo_77617.L.Relations 2) (&1) (&2))) a R ↔
      ∃ _ : Set.Iio a, ∀ x : Set.Iio a, ∃ y : Set.Iio a, x.1 < y.1 := by
    intro a R
    simp only [OMA.S_mo_77617.Holds, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex, BoundedFormula.realize_all]
    rfl
  have hω : ∃ _ : Set.Iio Ordinal.omega0, ∀ x : Set.Iio Ordinal.omega0,
      ∃ y : Set.Iio Ordinal.omega0, x.1 < y.1 := by
    refine ⟨⟨0, Ordinal.omega0_pos⟩, fun x => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 x.2
    refine ⟨⟨((n + 1 : ℕ) : Ordinal), Ordinal.natCast_lt_omega0 _⟩, ?_⟩
    change x.1 < ((n + 1 : ℕ) : Ordinal)
    rw [hn]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨a, ha, hHa⟩ := hw _ ∅ (Set.empty_subset _) ((hH _ _).2 hω)
  obtain ⟨⟨z, hz⟩, hall⟩ := (hH _ _).1 hHa
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
  cases n with
  | zero => simp at hz
  | succ m =>
    obtain ⟨⟨y, hy⟩, hxy⟩ := hall ⟨(m : Ordinal),
      Set.mem_Iio.2 (by exact_mod_cast Nat.lt_succ_self m)⟩
    rw [Set.mem_Iio, Nat.cast_succ, Order.lt_add_one_iff] at hy
    exact absurd hxy (not_lt_of_ge hy)
