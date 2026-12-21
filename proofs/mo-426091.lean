import OMAStatements.S_mo_426091

open OMA.S_mo_426091

namespace OMA.P_mo_426091

/-- Pull a strict field order back along an embedding into a linearly ordered field. -/
noncomputable def pullback {K L : Type} [Field K] [Field L] [LinearOrder L]
    [IsStrictOrderedRing L] (f : K →+* L) : FieldOrder K where
  lt a b := f a < f b
  irrefl a := lt_irrefl (f a)
  trans := lt_trans
  cotrans := by
    intro a b hab x
    rcases lt_or_ge (f a) (f x) with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_lt h hab)
  tight := by
    intro a b hab hba
    exact f.injective (le_antisymm (le_of_not_gt hba) (le_of_not_gt hab))
  zero_lt_one := by simp
  add_pos := by
    intro a b ha hb
    simpa only [map_add, map_zero] using
      add_pos (by simpa only [map_zero] using ha) (by simpa only [map_zero] using hb)
  mul_pos := by
    intro a b ha hb
    simpa only [map_mul, map_zero] using
      mul_pos (by simpa only [map_zero] using ha) (by simpa only [map_zero] using hb)
  inverse a ha := by
    refine ⟨a⁻¹, mul_inv_cancel₀ ?_⟩
    intro h
    subst a
    exact ha.elim (lt_irrefl _) (lt_irrefl _)

/-- The usual rational order supplies the lattice field needed as a base. -/
noncomputable def ratLattice : LatticeOps (pullback (RingHom.id ℚ)) where
  meet := min
  join := max
  isMeet := by
    intro a b z
    show (¬ min a b < z) ↔ (¬ a < z) ∧ (¬ b < z)
    simp only [not_lt, le_min_iff]
  isJoin := by
    intro a b z
    show (¬ z < max a b) ↔ (¬ z < a) ∧ (¬ z < b)
    simp only [not_lt, max_le_iff]

lemma exists_transcendental_between {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, Transcendental ℚ x := by
  classical
  by_contra h
  have hsub : Set.Ioo a b ⊆ {x : ℝ | IsAlgebraic ℚ x} := by
    intro x hx
    by_contra hx'
    exact h ⟨x, hx, hx'⟩
  have hcount := (Algebraic.countable ℚ ℝ).mono hsub
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr hcount
  rw [Cardinal.mk_Ioo_real hab] at hcard
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hcard

noncomputable def evaluate (x : ℝ) (hx : Transcendental ℚ x) :
    RationalFunctions ℚ →+* ℝ :=
  IsFractionRing.lift (K := RationalFunctions ℚ)
    (g := (Polynomial.aeval (R := ℚ) x).toRingHom)
    (show Function.Injective (Polynomial.aeval (R := ℚ) x).toRingHom from
      transcendental_iff_injective.mp hx)

lemma evaluate_polynomial (x : ℝ) (hx : Transcendental ℚ x) (p : Polynomial ℚ) :
    evaluate x hx (ofPolynomial ℚ p) = Polynomial.aeval x p :=
  IsFractionRing.lift_algebraMap (K := RationalFunctions ℚ)
    (g := (Polynomial.aeval (R := ℚ) x).toRingHom)
    (show Function.Injective (Polynomial.aeval (R := ℚ) x).toRingHom from
      transcendental_iff_injective.mp hx) p

lemma evaluate_X (x : ℝ) (hx : Transcendental ℚ x) :
    evaluate x hx (ofPolynomial ℚ Polynomial.X) = x := by
  rw [evaluate_polynomial, Polynomial.aeval_X]

lemma evaluate_constant (x : ℝ) (hx : Transcendental ℚ x) (a : ℚ) :
    evaluate x hx (ofPolynomial ℚ (Polynomial.C a)) = (a : ℝ) := by
  rw [evaluate_polynomial, Polynomial.aeval_C]
  rfl

lemma evaluation_extends (x : ℝ) (hx : Transcendental ℚ x) (hpos : 0 < x) :
    ExtendsPositive (pullback (RingHom.id ℚ)) (pullback (evaluate x hx)) := by
  constructor
  · intro a b
    change (evaluate x hx (ofPolynomial ℚ (Polynomial.C a)) <
      evaluate x hx (ofPolynomial ℚ (Polynomial.C b))) ↔ a < b
    rw [evaluate_constant, evaluate_constant, Rat.cast_lt]
  · change evaluate x hx 0 < evaluate x hx (ofPolynomial ℚ Polynomial.X)
    rwa [map_zero, evaluate_X]

lemma no_least_positive_order (s : FieldOrder (RationalFunctions ℚ))
    (hs : ExtendsPositive (pullback (RingHom.id ℚ)) s)
    (hmin : ∀ q : FieldOrder (RationalFunctions ℚ),
      ExtendsPositive (pullback (RingHom.id ℚ)) q → ∀ f g, s.lt f g → q.lt f g) :
    False := by
  obtain ⟨x, hx, hxt⟩ := exists_transcendental_between (a := 0) (b := 1) zero_lt_one
  obtain ⟨y, hy, hyt⟩ := exists_transcendental_between (a := 2) (b := 3) (by norm_num)
  have h12 : s.lt (ofPolynomial ℚ (Polynomial.C 1)) (ofPolynomial ℚ (Polynomial.C 2)) :=
    (hs.1 1 2).mpr (by change (1 : ℚ) < 2; norm_num)
  rcases s.cotrans h12 (ofPolynomial ℚ Polynomial.X) with h | h
  · have hbad := hmin _ (evaluation_extends x hxt hx.1) _ _ h
    change evaluate x hxt (ofPolynomial ℚ (Polynomial.C 1)) <
      evaluate x hxt (ofPolynomial ℚ Polynomial.X) at hbad
    rw [evaluate_constant, evaluate_X, Rat.cast_one] at hbad
    exact (not_lt_of_ge hx.2.le) hbad
  · have hypos : 0 < y := lt_trans (by norm_num) hy.1
    have hbad := hmin _ (evaluation_extends y hyt hypos) _ _ h
    change evaluate y hyt (ofPolynomial ℚ Polynomial.X) <
      evaluate y hyt (ofPolynomial ℚ (Polynomial.C 2)) at hbad
    rw [evaluate_constant, evaluate_X, Rat.cast_ofNat] at hbad
    exact (not_lt_of_ge hy.1.le) hbad

end OMA.P_mo_426091

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426091.main) := by
  intro h
  obtain ⟨s, hs, hmin, _⟩ := h.1 ℚ (OMA.P_mo_426091.pullback (RingHom.id ℚ))
    ⟨OMA.P_mo_426091.ratLattice⟩
  exact OMA.P_mo_426091.no_least_positive_order s hs hmin
