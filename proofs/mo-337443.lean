import OMAStatements.S_mo_337443
import Mathlib

-- Credit: @pankajarm
-- Counterexample: A = ℚ[ε], n = 1, m = 0, f(g) = (fst g₀) + (fst g₁) ε is a surjective
-- ring hom whose kernel contains no coordinate of A[[X]] over A.

open DualNumber

abbrev AA := DualNumber ℚ

instance instFinAA : Module.Finite ℚ AA := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))

instance instArtAA : IsArtinianRing AA := IsArtinianRing.of_finite ℚ AA

noncomputable abbrev s1 : Fin 1 →₀ ℕ := Finsupp.single 0 1

lemma coeff_s1_mul (g h : MvPowerSeries (Fin 1) AA) : MvPowerSeries.coeff s1 (g * h) =
    MvPowerSeries.coeff 0 g * MvPowerSeries.coeff s1 h +
      MvPowerSeries.coeff s1 g * MvPowerSeries.coeff 0 h := by
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

/-- Truncation modulo `X^2` after killing `ε` in the coefficients, then sending `X` to `ε`. -/
noncomputable def f0 : MvPowerSeries (Fin 1) AA →+* AA where
  toFun g := TrivSqZeroExt.inl (MvPowerSeries.coeff 0 g).fst +
    TrivSqZeroExt.inr (MvPowerSeries.coeff s1 g).fst
  map_one' := by
    ext <;> simp [MvPowerSeries.coeff_one]
  map_zero' := by ext <;> simp
  map_add' g h := by ext <;> simp
  map_mul' g h := by
    ext
    · simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
    · simp [coeff_s1_mul, MvPowerSeries.coeff_zero_eq_constantCoeff]

lemma f0_C (c : AA) : f0 (MvPowerSeries.C c) = TrivSqZeroExt.inl c.fst := by
  ext <;> simp [f0, MvPowerSeries.coeff_C]

lemma f0_X : f0 (MvPowerSeries.X 0) = TrivSqZeroExt.inr 1 := by
  ext <;> simp [f0, MvPowerSeries.coeff_X]

lemma f0_surj : Function.Surjective f0 := by
  intro a
  refine ⟨MvPowerSeries.C (TrivSqZeroExt.inl a.fst) +
    MvPowerSeries.C (TrivSqZeroExt.inl a.snd) * MvPowerSeries.X 0, ?_⟩
  rw [map_add, map_mul, f0_C, f0_C, f0_X]
  ext <;> simp

theorem disproof_aux : ¬ (∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (n m : ℕ)
      (f : MvPowerSeries (Fin n) A →+* MvPowerSeries (Fin m) A),
      Function.Surjective f →
      ∃ e : MvPowerSeries (Fin n) A ≃ₐ[A] MvPowerSeries (Fin n) A,
        ∀ i : Fin n, f (e (MvPowerSeries.X i)) =
          if h : i.val < m then MvPowerSeries.X ⟨i.val, h⟩ else 0) := by
  intro H
  let F : MvPowerSeries (Fin 1) AA →+* MvPowerSeries (Fin 0) AA :=
    (MvPowerSeries.C (σ := Fin 0)).comp f0
  have hF : Function.Surjective F := by
    intro p
    obtain ⟨g, hg⟩ := f0_surj (MvPowerSeries.constantCoeff p)
    refine ⟨g, MvPowerSeries.ext fun d => ?_⟩
    have hd : d = 0 := Subsingleton.elim _ _
    subst hd
    simp [F, hg, MvPowerSeries.coeff_zero_eq_constantCoeff]
  obtain ⟨e, he⟩ := H AA 1 0 F hF
  have h0 : f0 (e (MvPowerSeries.X 0)) = 0 := by
    have := congrArg MvPowerSeries.constantCoeff (he 0)
    simpa [F] using this
  set h := e.symm (MvPowerSeries.X 0) with hh
  have hX : MvPowerSeries.X 0 = e h := by simp [hh]
  clear_value h
  set c := MvPowerSeries.constantCoeff h with hc
  have hdvd : MvPowerSeries.X 0 ∣ h - MvPowerSeries.C c := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    have : m = 0 := by
      refine Finsupp.ext fun i => ?_
      fin_cases i
      simpa using hm
    subst this
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hc]
  obtain ⟨q, hq⟩ := hdvd
  have h2 : h = MvPowerSeries.C c + MvPowerSeries.X 0 * q := by
    rw [← hq]; ring
  have key : f0 (MvPowerSeries.X 0) = TrivSqZeroExt.inl c.fst := by
    rw [hX, h2, map_add, map_mul, map_add, map_mul, h0, zero_mul, add_zero]
    have : e (MvPowerSeries.C c) =
        MvPowerSeries.C c := e.commutes _
    rw [this, f0_C]
  rw [f0_X] at key
  have := congrArg TrivSqZeroExt.snd key
  simp at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337443.main) := disproof_aux
