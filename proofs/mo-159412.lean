import OMAStatements.S_mo_159412
import Mathlib
-- Credit: @pankajarm

theorem padicInt_countable_of_units (p : ℕ) [Fact p.Prime] (h : Countable (ℤ_[p])ˣ) :
    Countable ℤ_[p] := by
  classical
  let f : Option ((ℤ_[p])ˣ × ℕ) → ℤ_[p] := fun o =>
    match o with
    | none => 0
    | some (u, n) => (u : ℤ_[p]) * (p : ℤ_[p]) ^ n
  have hf : Function.Surjective f := by
    intro x
    by_cases hx : x = 0
    · exact ⟨none, by simp [f, hx]⟩
    · exact ⟨some (PadicInt.unitCoeff hx, x.valuation), (PadicInt.unitCoeff_spec hx).symm⟩
  exact hf.countable

theorem padic_countable_of_int (p : ℕ) [Fact p.Prime] (h : Countable ℤ_[p]) :
    Countable ℚ_[p] := by
  let f : ℤ_[p] ⊕ ℤ_[p] → ℚ_[p] := fun s =>
    match s with
    | Sum.inl y => (y : ℚ_[p])
    | Sum.inr y => (y : ℚ_[p])⁻¹
  have hf : Function.Surjective f := by
    intro x
    by_cases hx : ‖x‖ ≤ 1
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · have : ‖x⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        push Not at hx
        exact inv_le_one_of_one_le₀ hx.le
      exact ⟨Sum.inr ⟨x⁻¹, this⟩, by simp [f]⟩
  exact hf.countable

theorem padic_not_countable (p : ℕ) [Fact p.Prime] : ¬ Countable ℚ_[p] := by
  intro h
  have h1 := continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]
  have h2 : Cardinal.mk ℚ_[p] ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr h
  exact absurd (h1.trans h2) (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem loc_countable {R : Type} [CommRing R] [Countable R] (M : Submonoid R) :
    Countable (Localization M) := by
  have hf : Function.Surjective (fun q : R × M => (IsLocalization.mk' (Localization M) q.1 q.2)) := by
    intro z
    exact IsLocalization.mk'_surjective M z
  exact hf.countable

theorem units_countable' {L : Type} [Monoid L] (h : Countable L) : Countable Lˣ :=
  Function.Injective.countable (f := fun u : Lˣ => (u : L)) Units.val_injective

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159412.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ := h 2
  refine padic_not_countable 2 (padic_countable_of_int 2 (padicInt_countable_of_units 2 ?_))
  exact @Function.Injective.countable _ _ (units_countable' (loc_countable _)) _ e.symm.injective
