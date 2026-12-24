import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Reused by lts-wiki: OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 states the same proposition as OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1.H2,
-- solved in proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean (LTS bc13763). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bc137633ea7c9777b152eb0a73e3c05b7fc6a357/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean (via LTS Wiki)

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @sonyafarmer54-art
-- H2 := ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F), (∀ x, σ x = x ^ Nat.card F) → Nat.card {P : (W.baseChange (AlgebraicClosure F)).toAffine.Point // P = Affine.Point.map (W' := W) σ P} = Nat.card W.toAffine.Point -- Discriminant bound for an integral binary quadratic form with leading coefficient one.

/-- In any extension of a finite field `F`, the solutions of `x ^ #F = x` are the
elements of `F`: otherwise `X ^ #F - X` would have `#F + 1` roots. -/
theorem OMA.frobfix_range {F : Type} [Field F] [Fintype F] {K : Type} [Field K] [Algebra F K]
    (x : K) (hx : x ^ Fintype.card F = x) : ∃ a : F, algebraMap F K a = x := by
  classical
  by_contra hne
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h0 : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K hq
  have hZ : (insert x (Finset.univ.image (algebraMap F K))).val ⊆
      (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_insert, Finset.mem_image] at hz
    rw [Polynomial.mem_roots h0, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    rcases hz with rfl | ⟨a, -, rfl⟩
    · exact hx
    · rw [← map_pow, FiniteField.pow_card]
  have hcard := Polynomial.card_le_degree_of_subset_roots hZ
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq K hq] at hcard
  have hnot : x ∉ Finset.univ.image (algebraMap F K) := by
    intro hm
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hm
    exact hne ⟨a, ha⟩
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ] at hcard
  omega

/-- Nonsingularity is insensitive to base change along a field extension. -/
theorem OMA.frobfix_ns {F : Type} [Field F] (W : WeierstrassCurve F) (K : Type) [Field K]
    [Algebra F K] (x y : F) :
    (W.baseChange K).toAffine.Nonsingular (algebraMap F K x) (algebraMap F K y) ↔
      W.toAffine.Nonsingular x y :=
  WeierstrassCurve.Affine.map_nonsingular W (algebraMap F K).injective x y

/-- Base change of a point of `W` to a field extension. -/
noncomputable def OMA.frobfix_lift {F : Type} [Field F] (W : WeierstrassCurve F) (K : Type)
    [Field K] [Algebra F K] : W.toAffine.Point → (W.baseChange K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (algebraMap F K x) (algebraMap F K y)
      ((OMA.frobfix_ns W K x y).2 h)

theorem OMA.frobfix_lift_injective {F : Type} [Field F] (W : WeierstrassCurve F) (K : Type)
    [Field K] [Algebra F K] : Function.Injective (OMA.frobfix_lift W K) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) he
  · rfl
  · simp [OMA.frobfix_lift] at he
  · simp [OMA.frobfix_lift] at he
  · have he' : WeierstrassCurve.Affine.Point.some (algebraMap F K x) (algebraMap F K y)
        ((OMA.frobfix_ns W K x y).2 h) =
        WeierstrassCurve.Affine.Point.some (algebraMap F K x') (algebraMap F K y')
        ((OMA.frobfix_ns W K x' y').2 h') := he
    obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj he'
    have hx' := (algebraMap F K).injective hx
    have hy' := (algebraMap F K).injective hy
    subst hx' hy'
    rfl

/-- The points of the base change fixed by the Frobenius automorphism are exactly the
base changes of the points over `F`: a fixed affine point has both coordinates fixed,
so both lie in `F`, and nonsingularity descends along the injective `algebraMap`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro F _ _ W _ σ hσ
  classical
  have : Fintype F := Fintype.ofFinite F
  have hcard : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hfix : ∀ x : AlgebraicClosure F, x = σ x →
      ∃ a : F, algebraMap F (AlgebraicClosure F) a = x := by
    intro x hx
    rw [hσ x, hcard] at hx
    exact OMA.frobfix_range x hx.symm
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun Q => ⟨OMA.frobfix_lift W (AlgebraicClosure F) Q, ?_⟩) ⟨?_, ?_⟩)
  · rcases Q with _ | ⟨x, y, h⟩
    · rfl
    · change WeierstrassCurve.Affine.Point.some _ _ _ =
        WeierstrassCurve.Affine.Point.map (W' := W) σ (WeierstrassCurve.Affine.Point.some _ _ _)
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨(σ.commutes x).symm, (σ.commutes y).symm⟩
  · intro Q1 Q2 he
    exact OMA.frobfix_lift_injective W _ (Subtype.ext_iff.1 he)
  · rintro ⟨P, hP⟩
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨.zero, Subtype.ext rfl⟩
    · have hP' := hP
      rw [WeierstrassCurve.Affine.Point.map_some,
        WeierstrassCurve.Affine.Point.some.injEq] at hP'
      obtain ⟨a, rfl⟩ := hfix x hP'.1
      obtain ⟨b, rfl⟩ := hfix y hP'.2
      have h0 : W.toAffine.Nonsingular a b := (OMA.frobfix_ns W _ a b).1 h
      exact ⟨.some a b h0, Subtype.ext rfl⟩
