import OMAStatements.S_mo_85267

open OMA.S_mo_85267
open WeierstrassCurve

theorem OMA.solution : type_of% @OMA.S_mo_85267.main := by
  have he : curve.IsElliptic := by
    constructor
    apply isUnit_iff_ne_zero.mpr
    norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  letI : curve.IsElliptic := he
  have hs : Function.Surjective coordinate := by
    intro z
    induction z using OnePoint.rec with
    | infty => exact ⟨.zero, rfl⟩
    | coe x =>
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) (n := 2) (by decide)
      have h : curve.toAffine.Equation x y := by
        rw [Affine.equation_iff]
        simpa [curve, sub_eq_add_neg] using hy
      exact ⟨.some x y (Affine.equation_iff_nonsingular.mp h), rfl⟩
  have hf : ∀ P Q : Point, coordinate P = coordinate Q ↔ relation P Q := by
    intro P Q
    cases P <;> cases Q
    · simp [relation, coordinate]
    · simp [relation, coordinate, ← Affine.Point.zero_def]
    · simp [relation, coordinate, ← Affine.Point.zero_def]
    · rw [coordinate, coordinate, OnePoint.coe_eq_coe, relation, ← Affine.Point.X_eq_iff]
      exact eq_comm
  let f : Quot relation → OnePoint ℂ :=
    Quot.lift coordinate (fun P Q h => (hf P Q).mpr h)
  have hb : Function.Bijective f := by
    constructor
    · intro a b
      induction a using Quot.inductionOn with
      | _ P =>
        induction b using Quot.inductionOn with
        | _ Q =>
          intro h
          exact Quot.sound ((hf P Q).mp h)
    · intro z
      obtain ⟨P, rfl⟩ := hs z
      exact ⟨Quot.mk relation P, rfl⟩
  refine ⟨he, hs, hf, ⟨Equiv.ofBijective f hb, fun P => rfl⟩, ?_⟩
  have h0 : curve.toAffine.Equation 0 0 := by
    rw [Affine.equation_iff]
    norm_num [curve]
  have hn : curve.toAffine.Nonsingular 0 0 := Affine.equation_iff_nonsingular.mp h0
  let T : Point := .some 0 0 hn
  have ht : T ≠ 0 := Affine.Point.some_ne_zero hn
  have hd : T + T = 0 := by
    apply Affine.Point.add_self_of_Y_eq
    simp [Affine.negY, curve]
  refine ⟨T, ht, hd, ?_, ?_⟩
  · intro P
    rcases P with ⟨a,b⟩
    simp [diagonal, add_assoc, hd]
  · intro P h
    have h' : P.1 + T = P.1 + 0 := by
      simpa [diagonal] using congrArg Prod.fst h
    exact ht (add_left_cancel h')
