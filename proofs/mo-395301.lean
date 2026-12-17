import OMAStatements.S_mo_395301

/-!
# Proof of `mo-395301`: Lefschetz `sl_2` and Gross's theorem for minuscule Grassmannians

1. **Section 1**: Explicit constructor and uniqueness for `sl_2(K)` representations
   on a `K`-module `M` from an `sl_2`-triple `(E, H, F)`.
2. **Section 2**: Universal commutator identities `[L^m, Λ]` and `[L, Λ^m]` on
   graded vector spaces, and the general Hard Lefschetz `sl_2`-triple existence
   and uniqueness theorem (via recursive Lefschetz decomposition).
3. **Section 3**: Algebraic converse of Hard Lefschetz: any bounded-degree graded
   space over a characteristic-`0` field carrying a degree-`(±2)` `sl_2`-triple
   satisfies `IsHardLefschetz L`.
4. **Section 4**: Principal `sl_2` relations on `∧^k K^m`, Schubert degree
   identities, and Gross's `sl_2`-equivariant isomorphism `H*(Gr(k, m), K) ≃ ∧^k K^m`.
5. **Section 5**: Assembly of `OMA.solution`.
-/

namespace OMA.P_mo_395301

universe u

open OMA.S_mo_395301
open LieAlgebra.SpecialLinear

/-! ## Section 1: `sl_2(K)` representation constructor and uniqueness -/

section Sl2RepUtils

variable {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]

private lemma sl2_entry11 (X : sl (Fin 2) K) : X.1 1 1 = -X.1 0 0 := by
  have htr : Matrix.trace X.1 = 0 := X.2
  simp [Matrix.trace, Fin.sum_univ_two] at htr
  exact eq_neg_of_add_eq_zero_right htr

private lemma sl2_decomp (X : sl (Fin 2) K) :
    X = X.1 0 0 • sl2H K + X.1 0 1 • sl2E K + X.1 1 0 • sl2F K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2E, sl2F, sl2_entry11 X]

private lemma sl2Rep_ext {ρ₁ ρ₂ : Sl2Rep K M}
    (hE : ρ₁ (sl2E K) = ρ₂ (sl2E K))
    (hH : ρ₁ (sl2H K) = ρ₂ (sl2H K))
    (hF : ρ₁ (sl2F K) = ρ₂ (sl2F K)) : ρ₁ = ρ₂ := by
  let : LieRing (Module.End K M) := LieRing.ofAssociativeRing
  let : LieAlgebra K (Module.End K M) := LieAlgebra.ofAssociativeAlgebra
  apply LieHom.ext
  intro X
  conv_lhs => rw [sl2_decomp X]
  conv_rhs => rw [sl2_decomp X]
  simp only [map_add, map_smul, hE, hH, hF]

private def mkSl2Rep (E H F : Module.End K M)
    (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = (-2 : K) • F)
    (hEF : E * F - F * E = H) : Sl2Rep K M :=
  letI : LieRing (Module.End K M) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (Module.End K M) := LieAlgebra.ofAssociativeAlgebra
  { toFun := fun X => X.1 0 0 • H + X.1 0 1 • E + X.1 1 0 • F
    map_add' := fun X Y => by
      have hadd : (X + Y).1 = X.1 + Y.1 := rfl
      rw [hadd]
      simp only [Matrix.add_apply, add_smul]
      abel
    map_smul' := fun c X => by
      have hsm : (c • X).1 = c • X.1 := rfl
      rw [hsm]
      simp only [Matrix.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]
    map_lie' := fun {X Y} => by
      have hlie : ⁅X, Y⁆.1 = X.1 * Y.1 - Y.1 * X.1 := rfl
      rw [hlie]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Ring.lie_def]
      have hX11 := sl2_entry11 X
      have hY11 := sl2_entry11 Y
      rw [hX11, hY11]
      have h1 : (X.1 0 0 • H + X.1 0 1 • E + X.1 1 0 • F) *
          (Y.1 0 0 • H + Y.1 0 1 • E + Y.1 1 0 • F) -
        (Y.1 0 0 • H + Y.1 0 1 • E + Y.1 1 0 • F) *
          (X.1 0 0 • H + X.1 0 1 • E + X.1 1 0 • F) =
        (X.1 0 0 * Y.1 0 1 - Y.1 0 0 * X.1 0 1) • (H * E - E * H) +
        (X.1 0 0 * Y.1 1 0 - Y.1 0 0 * X.1 1 0) • (H * F - F * H) +
        (X.1 0 1 * Y.1 1 0 - Y.1 0 1 * X.1 1 0) • (E * F - F * E) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_add, smul_sub, sub_smul]
        have hmul : ∀ a b : K, ∀ A : Module.End K M, (a * b) • A = (b * a) • A :=
          fun a b A => by rw [mul_comm]
        rw [hmul (Y.1 0 0) (X.1 0 0), hmul (Y.1 0 1) (X.1 0 1), hmul (Y.1 1 0) (X.1 1 0),
            hmul (Y.1 0 1) (X.1 0 0), hmul (X.1 0 1) (Y.1 0 0),
            hmul (Y.1 1 0) (X.1 0 0), hmul (X.1 1 0) (Y.1 0 0),
            hmul (Y.1 1 0) (X.1 0 1), hmul (X.1 1 0) (Y.1 0 1)]
        abel
      rw [h1, hHE, hHF, hEF]
      simp only [smul_smul]
      have cH : X.1 0 0 * Y.1 0 0 + X.1 0 1 * Y.1 1 0 -
          (Y.1 0 0 * X.1 0 0 + Y.1 0 1 * X.1 1 0) =
          X.1 0 1 * Y.1 1 0 - Y.1 0 1 * X.1 1 0 := by ring
      have cE : X.1 0 0 * Y.1 0 1 + X.1 0 1 * -Y.1 0 0 -
          (Y.1 0 0 * X.1 0 1 + Y.1 0 1 * -X.1 0 0) =
          (X.1 0 0 * Y.1 0 1 - Y.1 0 0 * X.1 0 1) * 2 := by ring
      have cF : X.1 1 0 * Y.1 0 0 + -X.1 0 0 * Y.1 1 0 -
          (Y.1 1 0 * X.1 0 0 + -Y.1 0 0 * X.1 1 0) =
          (X.1 0 0 * Y.1 1 0 - Y.1 0 0 * X.1 1 0) * (-2) := by ring
      rw [cH, cE, cF]
      abel }

private lemma mkSl2Rep_apply (E H F : Module.End K M) hHE hHF hEF (X : sl (Fin 2) K) :
    mkSl2Rep E H F hHE hHF hEF X = X.1 0 0 • H + X.1 0 1 • E + X.1 1 0 • F := rfl

private lemma mkSl2Rep_E (E H F : Module.End K M) hHE hHF hEF :
    mkSl2Rep E H F hHE hHF hEF (sl2E K) = E := by
  rw [mkSl2Rep_apply]
  simp [sl2E]

private lemma mkSl2Rep_H (E H F : Module.End K M) hHE hHF hEF :
    mkSl2Rep E H F hHE hHF hEF (sl2H K) = H := by
  rw [mkSl2Rep_apply]
  simp [sl2H]

private lemma mkSl2Rep_F (E H F : Module.End K M) hHE hHF hEF :
    mkSl2Rep E H F hHE hHF hEF (sl2F K) = F := by
  rw [mkSl2Rep_apply]
  simp [sl2F]

private lemma sl2Rep_comm_EF (ρ : Sl2Rep K M) :
    ρ (sl2E K) * ρ (sl2F K) - ρ (sl2F K) * ρ (sl2E K) = ρ (sl2H K) := by
  let : LieRing (Module.End K M) := LieRing.ofAssociativeRing
  let : LieAlgebra K (Module.End K M) := LieAlgebra.ofAssociativeAlgebra
  have hlie : ⁅sl2E K, sl2F K⁆ = sl2H K := by
    apply Subtype.ext
    change (sl2E K).1 * (sl2F K).1 - (sl2F K).1 * (sl2E K).1 = (sl2H K).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2E, sl2F, sl2H]
  have h := ρ.map_lie (sl2E K) (sl2F K)
  rw [hlie] at h
  exact h.symm

end Sl2RepUtils

/-! ## Section 2: Graded operators, commutators, and Hard Lefschetz `sl_2`-triple theorem -/

section GradedOps

variable {K : Type u} [CommRing K] {d : ℕ}
variable {V : Fin (2 * d + 1) → Type u}
variable [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

private abbrev GrSpace (d : ℕ) (V : Fin (2 * d + 1) → Type u) :=
  ∀ j : Fin (2 * d + 1), V j

private lemma pi_eq_sum_single (v : GrSpace d V) :
    v = ∑ j : Fin (2 * d + 1), Pi.single j (v j) := by
  funext i
  rw [Finset.sum_apply]
  simp

private lemma linearMap_ext_single {f g : Module.End K (GrSpace d V)}
    (h : ∀ (j : Fin (2 * d + 1)) (v : V j), f (Pi.single j v) = g (Pi.single j v)) :
    f = g := by
  apply LinearMap.ext
  intro v
  have hv : v = ∑ j : Fin (2 * d + 1), Pi.single j (v j) := pi_eq_sum_single v
  rw [hv]
  simp only [map_sum, h]

private lemma gradingOp_single (j : Fin (2 * d + 1)) (v : V j) :
    gradingOp K d V (Pi.single j v) = (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) • Pi.single j v := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [gradingOp]
  · simp [gradingOp, Pi.single_eq_of_ne hi]

private lemma eq_single_of_support {x : GrSpace d V} {j : Fin (2 * d + 1)}
    (hx : ∀ i : Fin (2 * d + 1), i ≠ j → x i = 0) :
    x = Pi.single j (x j) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · rw [Pi.single_eq_of_ne hi, hx i hi]

private lemma posTwo_apply_single_eq {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (j : Fin (2 * d + 1)) (v : V j)
    (hj : j.1 + 2 < 2 * d + 1) :
    L (Pi.single j v) = Pi.single ⟨j.1 + 2, hj⟩ (L (Pi.single j v) ⟨j.1 + 2, hj⟩) := by
  apply eq_single_of_support
  intro i hi
  apply hL j v i
  intro heq
  apply hi
  exact Fin.ext heq

private lemma posTwo_apply_single_zero {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (j : Fin (2 * d + 1)) (v : V j)
    (hj : ¬ j.1 + 2 < 2 * d + 1) :
    L (Pi.single j v) = 0 := by
  funext i
  apply hL j v i
  have := i.2
  omega

private lemma pow_posTwo_apply_single_ne {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) :
    ∀ (m : ℕ) (j : Fin (2 * d + 1)) (v : V j) (i : Fin (2 * d + 1)),
      i.1 ≠ j.1 + 2 * m → (L ^ m) (Pi.single j v) i = 0
  | 0, j, v, i, hi => by
      simp only [pow_zero, Module.End.one_apply]
      apply Pi.single_eq_of_ne
      intro heq
      apply hi
      simp [heq]
  | m + 1, j, v, i, hi => by
      rw [pow_succ, Module.End.mul_apply]
      by_cases hj : j.1 + 2 < 2 * d + 1
      · rw [posTwo_apply_single_eq hL j v hj]
        apply pow_posTwo_apply_single_ne hL m ⟨j.1 + 2, hj⟩
        dsimp; omega
      · rw [posTwo_apply_single_zero hL j v hj, map_zero, Pi.zero_apply]

private lemma pow_posTwo_apply_single_eq {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (m : ℕ) (j : Fin (2 * d + 1)) (v : V j)
    (hj : j.1 + 2 * m < 2 * d + 1) :
    (L ^ m) (Pi.single j v) =
      Pi.single ⟨j.1 + 2 * m, hj⟩ ((L ^ m) (Pi.single j v) ⟨j.1 + 2 * m, hj⟩) := by
  apply eq_single_of_support
  intro i hi
  apply pow_posTwo_apply_single_ne hL m j v i
  intro heq
  apply hi
  exact Fin.ext heq

private lemma pow_posTwo_apply_single_zero {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (m : ℕ) (j : Fin (2 * d + 1)) (v : V j)
    (hj : ¬ j.1 + 2 * m < 2 * d + 1) :
    (L ^ m) (Pi.single j v) = 0 := by
  funext i
  apply pow_posTwo_apply_single_ne hL m j v i
  have := i.2
  omega

private lemma negTwo_apply_single_eq {Λ : Module.End K (GrSpace d V)}
    (hΛ : HasDegreeNegTwo Λ) (j : Fin (2 * d + 1)) (v : V j)
    (hj : 2 ≤ j.1) :
    Λ (Pi.single j v) = Pi.single ⟨j.1 - 2, by omega⟩ (Λ (Pi.single j v) ⟨j.1 - 2, by omega⟩) := by
  apply eq_single_of_support
  intro i hi
  apply hΛ j v i
  intro heq
  apply hi
  exact Fin.ext (by dsimp; omega)

private lemma negTwo_apply_single_zero {Λ : Module.End K (GrSpace d V)}
    (hΛ : HasDegreeNegTwo Λ) (j : Fin (2 * d + 1)) (v : V j)
    (hj : ¬ 2 ≤ j.1) :
    Λ (Pi.single j v) = 0 := by
  funext i
  apply hΛ j v i
  omega

private lemma pow_negTwo_apply_single_ne {Λ : Module.End K (GrSpace d V)}
    (hΛ : HasDegreeNegTwo Λ) :
    ∀ (m : ℕ) (j : Fin (2 * d + 1)) (v : V j) (i : Fin (2 * d + 1)),
      i.1 + 2 * m ≠ j.1 → (Λ ^ m) (Pi.single j v) i = 0
  | 0, j, v, i, hi => by
      simp only [pow_zero, Module.End.one_apply]
      apply Pi.single_eq_of_ne
      intro heq
      apply hi
      simp [heq]
  | m + 1, j, v, i, hi => by
      rw [pow_succ, Module.End.mul_apply]
      by_cases hj : 2 ≤ j.1
      · rw [negTwo_apply_single_eq hΛ j v hj]
        apply pow_negTwo_apply_single_ne hΛ m ⟨j.1 - 2, by omega⟩
        dsimp; omega
      · rw [negTwo_apply_single_zero hΛ j v hj, map_zero, Pi.zero_apply]

private lemma pow_negTwo_apply_single_eq {Λ : Module.End K (GrSpace d V)}
    (hΛ : HasDegreeNegTwo Λ) (m : ℕ) (j : Fin (2 * d + 1)) (v : V j)
    (hj : 2 * m ≤ j.1) :
    (Λ ^ m) (Pi.single j v) =
      Pi.single ⟨j.1 - 2 * m, by omega⟩ ((Λ ^ m) (Pi.single j v) ⟨j.1 - 2 * m, by omega⟩) := by
  apply eq_single_of_support
  intro i hi
  apply pow_negTwo_apply_single_ne hΛ m j v i
  intro heq
  apply hi
  exact Fin.ext (by dsimp; omega)

private lemma comm_gradingOp_posTwo {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) :
    gradingOp K d V * L - L * gradingOp K d V = (2 : K) • L := by
  apply linearMap_ext_single
  intro j v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, gradingOp_single,
    map_smul]
  by_cases hj : j.1 + 2 < 2 * d + 1
  · rw [posTwo_apply_single_eq hL j v hj, gradingOp_single]
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  · rw [posTwo_apply_single_zero hL j v hj, map_zero, smul_zero, sub_self, smul_zero]

private lemma comm_gradingOp_negTwo {Λ : Module.End K (GrSpace d V)}
    (hΛ : HasDegreeNegTwo Λ) :
    gradingOp K d V * Λ - Λ * gradingOp K d V = (-2 : K) • Λ := by
  apply linearMap_ext_single
  intro j v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, gradingOp_single,
    map_smul]
  by_cases hj : 2 ≤ j.1
  · rw [negTwo_apply_single_eq hΛ j v hj, gradingOp_single]
    rw [← sub_smul]
    congr 1
    have hsub : ((j.1 - 2 : ℕ) : ℤ) = (j.1 : ℤ) - 2 := by omega
    rw [hsub]
    push_cast
    ring
  · rw [negTwo_apply_single_zero hΛ j v hj, map_zero, smul_zero, sub_self, smul_zero]

private lemma gradingOp_pow_posTwo {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (m : ℕ) (j : Fin (2 * d + 1)) (v : V j) :
    gradingOp K d V ((L ^ m) (Pi.single j v)) =
      ((((j.1 : ℤ) + 2 * (m : ℤ) - (d : ℤ) : ℤ) : K)) • (L ^ m) (Pi.single j v) := by
  by_cases hj : j.1 + 2 * m < 2 * d + 1
  · rw [pow_posTwo_apply_single_eq hL m j v hj, gradingOp_single]
    push_cast
    rfl
  · rw [pow_posTwo_apply_single_zero hL m j v hj, map_zero, smul_zero]

private lemma gradingOp_pow_negTwo {Λ : Module.End K (GrSpace d V)}
    (hΛ : HasDegreeNegTwo Λ) (m : ℕ) (j : Fin (2 * d + 1)) (v : V j) :
    gradingOp K d V ((Λ ^ m) (Pi.single j v)) =
      ((((j.1 : ℤ) - 2 * (m : ℤ) - (d : ℤ) : ℤ) : K)) • (Λ ^ m) (Pi.single j v) := by
  by_cases hj : 2 * m ≤ j.1
  · rw [pow_negTwo_apply_single_eq hΛ m j v hj, gradingOp_single]
    have hsub : ((j.1 - 2 * m : ℕ) : ℤ) = (j.1 : ℤ) - 2 * (m : ℤ) := by omega
    dsimp
    rw [hsub]
  · have hzero : (Λ ^ m) (Pi.single j v) = 0 := by
      funext i
      apply pow_negTwo_apply_single_ne hΛ m j v i
      omega
    rw [hzero, map_zero, smul_zero]

/-- Universal commutator `[L^(m+1), Λ](v)` on a homogeneous vector `v` of degree `q`. -/
private lemma comm_pow_posTwo_negTwo {L Λ : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hcomm : L * Λ - Λ * L = gradingOp K d V) :
    ∀ (m : ℕ) (q : Fin (2 * d + 1)) (v : V q),
      (L ^ (m + 1)) (Λ (Pi.single q v)) - Λ ((L ^ (m + 1)) (Pi.single q v)) =
        ((((m + 1 : ℤ) * ((q.1 : ℤ) + (m : ℤ) - (d : ℤ)) : ℤ) : K)) •
          (L ^ m) (Pi.single q v)
  | 0, q, v => by
      have h0 : L (Λ (Pi.single q v)) - Λ (L (Pi.single q v)) =
          gradingOp K d V (Pi.single q v) := by
        simpa [LinearMap.sub_apply, Module.End.mul_apply] using
          LinearMap.congr_fun hcomm (Pi.single q v)
      simp only [pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, add_zero, one_mul,
        zero_add]
      rw [h0, gradingOp_single]
  | m + 1, q, v => by
      have ih := comm_pow_posTwo_negTwo hL hcomm m q v
      have h0 : L (Λ ((L ^ (m + 1)) (Pi.single q v))) -
          Λ (L ((L ^ (m + 1)) (Pi.single q v))) =
          gradingOp K d V ((L ^ (m + 1)) (Pi.single q v)) := by
        simpa [LinearMap.sub_apply, Module.End.mul_apply] using
          LinearMap.congr_fun hcomm ((L ^ (m + 1)) (Pi.single q v))
      have hsplit : (L ^ (m + 2)) (Λ (Pi.single q v)) - Λ ((L ^ (m + 2)) (Pi.single q v)) =
          L ((L ^ (m + 1)) (Λ (Pi.single q v)) - Λ ((L ^ (m + 1)) (Pi.single q v))) +
          (L (Λ ((L ^ (m + 1)) (Pi.single q v))) - Λ (L ((L ^ (m + 1)) (Pi.single q v)))) := by
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, map_sub]
        abel
      rw [hsplit, ih, h0, map_smul, gradingOp_pow_posTwo hL (m + 1) q v]
      have hLm : L ((L ^ m) (Pi.single q v)) = (L ^ (m + 1)) (Pi.single q v) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [hLm, ← add_smul]
      congr 1
      push_cast
      ring

/-- Dual universal commutator `[L, Λ^(m+1)](v)` on a homogeneous vector `v` of degree `q`. -/
private lemma comm_posTwo_pow_negTwo {L Λ : Module.End K (GrSpace d V)}
    (hΛ : HasDegreeNegTwo Λ) (hcomm : L * Λ - Λ * L = gradingOp K d V) :
    ∀ (m : ℕ) (q : Fin (2 * d + 1)) (v : V q),
      L ((Λ ^ (m + 1)) (Pi.single q v)) - (Λ ^ (m + 1)) (L (Pi.single q v)) =
        ((((m + 1 : ℤ) * ((q.1 : ℤ) - (m : ℤ) - (d : ℤ)) : ℤ) : K)) •
          (Λ ^ m) (Pi.single q v)
  | 0, q, v => by
      have h0 : L (Λ (Pi.single q v)) - Λ (L (Pi.single q v)) =
          gradingOp K d V (Pi.single q v) := by
        simpa [LinearMap.sub_apply, Module.End.mul_apply] using
          LinearMap.congr_fun hcomm (Pi.single q v)
      simp only [pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, sub_zero, one_mul,
        zero_add]
      rw [h0, gradingOp_single]
  | m + 1, q, v => by
      have ih := comm_posTwo_pow_negTwo hΛ hcomm m q v
      have h0 : L (Λ ((Λ ^ (m + 1)) (Pi.single q v))) -
          Λ (L ((Λ ^ (m + 1)) (Pi.single q v))) =
          gradingOp K d V ((Λ ^ (m + 1)) (Pi.single q v)) := by
        simpa [LinearMap.sub_apply, Module.End.mul_apply] using
          LinearMap.congr_fun hcomm ((Λ ^ (m + 1)) (Pi.single q v))
      have hsplit : L ((Λ ^ (m + 2)) (Pi.single q v)) - (Λ ^ (m + 2)) (L (Pi.single q v)) =
          (L (Λ ((Λ ^ (m + 1)) (Pi.single q v))) - Λ (L ((Λ ^ (m + 1)) (Pi.single q v)))) +
          Λ (L ((Λ ^ (m + 1)) (Pi.single q v)) - (Λ ^ (m + 1)) (L (Pi.single q v))) := by
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, map_sub]
        abel
      rw [hsplit, ih, h0, map_smul, gradingOp_pow_negTwo hΛ (m + 1) q v]
      have hΛm : Λ ((Λ ^ m) (Pi.single q v)) = (Λ ^ (m + 1)) (Pi.single q v) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [hΛm, ← add_smul]
      congr 1
      push_cast
      ring

end GradedOps

/-! ## Section 2B: General Hard Lefschetz `sl_2`-triple existence and uniqueness -/

section HardLefschetzTriple

variable {K : Type u} [Field K] [CharZero K] {d : ℕ}
variable {V : Fin (2 * d + 1) → Type u}
variable [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

/-- The Hard Lefschetz linear equivalence `V k ≃ₗ[K] V (2 * d - k)` for `k ≤ d`. -/
private noncomputable def hlEquiv {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) (k : ℕ) (hk : k ≤ d) :
    V ⟨k, by omega⟩ ≃ₗ[K] V ⟨2 * d - k, by omega⟩ :=
  LinearEquiv.ofBijective
    { toFun := fun v => (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) ⟨2 * d - k, by omega⟩
      map_add' := fun v w => by simp [Pi.single_add]
      map_smul' := fun c v => by
        simp only [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }
    (hHL k hk)

omit [CharZero K] in
private lemma hlEquiv_apply {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L) (k : ℕ) (hk : k ≤ d)
    (v : V ⟨k, by omega⟩) :
    Pi.single ⟨2 * d - k, by omega⟩ (hlEquiv hHL k hk v) =
      (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) := by
  have hj : k + 2 * (d - k) < 2 * d + 1 := by omega
  have heq := pow_posTwo_apply_single_eq hL (d - k) ⟨k, by omega⟩ v hj
  have hfin : (⟨k + 2 * (d - k), hj⟩ : Fin (2 * d + 1)) = ⟨2 * d - k, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hfin] at heq
  exact heq.symm

omit [CharZero K] in
private lemma hlEquiv_symm_pow {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L) (k : ℕ) (hk : k ≤ d)
    (w : V ⟨2 * d - k, by omega⟩) :
    (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ ((hlEquiv hHL k hk).symm w)) =
      Pi.single ⟨2 * d - k, by omega⟩ w := by
  rw [← hlEquiv_apply hL hHL k hk, LinearEquiv.apply_symm_apply]

omit [CharZero K] in
private lemma hl_pow_injective {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) (k : ℕ) (hk : k ≤ d)
    {v : V ⟨k, by omega⟩}
    (hv : (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) = 0) : v = 0 := by
  apply (hlEquiv hHL k hk).injective
  rw [map_zero]
  change (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) ⟨2 * d - k, by omega⟩ = 0
  rw [hv, Pi.zero_apply]

/-- For `2 ≤ j ≤ d`, the canonical `K`-linear projection `wMap : V j →ₗ[K] V (j - 2)`
characterizing the Lefschetz decomposition `v = x + L(wMap v)` with `x` primitive. -/
private noncomputable def wMap {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) (j : ℕ) (hj2 : 2 ≤ j) (hjd : j ≤ d) :
    V ⟨j, by omega⟩ →ₗ[K] V ⟨j - 2, by omega⟩ :=
  (hlEquiv hHL (j - 2) (by omega)).symm.toLinearMap.comp
    ({ toFun := fun v => (L ^ (d - j + 1)) (Pi.single ⟨j, by omega⟩ v) ⟨2 * d - (j - 2), by omega⟩
       map_add' := fun v w => by simp [Pi.single_add]
       map_smul' := fun c v => by simp [Pi.single_smul] } :
      V ⟨j, by omega⟩ →ₗ[K] V ⟨2 * d - (j - 2), by omega⟩)

omit [CharZero K] in
private lemma wMap_apply {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) (j : ℕ) (hj2 : 2 ≤ j) (hjd : j ≤ d) (v : V ⟨j, by omega⟩) :
    wMap hHL j hj2 hjd v =
      (hlEquiv hHL (j - 2) (by omega)).symm
        ((L ^ (d - j + 1)) (Pi.single ⟨j, by omega⟩ v) ⟨2 * d - (j - 2), by omega⟩) := rfl

omit [CharZero K] in
private lemma wMap_spec {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L) (j : ℕ) (hj2 : 2 ≤ j) (hjd : j ≤ d)
    (v : V ⟨j, by omega⟩) :
    (L ^ (d - j + 1)) (Pi.single ⟨j, by omega⟩ v -
      L (Pi.single ⟨j - 2, by omega⟩ (wMap hHL j hj2 hjd v))) = 0 := by
  rw [map_sub]
  have hpow : L ^ (d - (j - 2)) = L ^ (d - j + 1) * L := by
    rw [← pow_succ]; congr 1; omega
  have h1 : (L ^ (d - j + 1)) (L (Pi.single ⟨j - 2, by omega⟩ (wMap hHL j hj2 hjd v))) =
      (L ^ (d - (j - 2))) (Pi.single ⟨j - 2, by omega⟩ (wMap hHL j hj2 hjd v)) := by
    rw [hpow, Module.End.mul_apply]
  rw [h1, wMap_apply, hlEquiv_symm_pow hL hHL (j - 2) (by omega)]
  have hj' : j + 2 * (d - j + 1) < 2 * d + 1 := by omega
  have heq := pow_posTwo_apply_single_eq hL (d - j + 1) ⟨j, by omega⟩ v hj'
  have hfin : (⟨j + 2 * (d - j + 1), hj'⟩ : Fin (2 * d + 1)) = ⟨2 * d - (j - 2), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hfin] at heq
  rw [← heq, sub_self]

omit [CharZero K] in
private lemma wMap_L {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L) (j : ℕ) (hj2 : 2 ≤ j) (hjd : j ≤ d)
    (u : V ⟨j - 2, by omega⟩) :
    wMap hHL j hj2 hjd (L (Pi.single ⟨j - 2, by omega⟩ u) ⟨j, by omega⟩) = u := by
  have h1 : Pi.single ⟨j, by omega⟩ (L (Pi.single ⟨j - 2, by omega⟩ u) ⟨j, by omega⟩) =
      L (Pi.single ⟨j - 2, by omega⟩ u) := by
    have hj' : (j - 2) + 2 < 2 * d + 1 := by omega
    have heq := posTwo_apply_single_eq hL ⟨j - 2, by omega⟩ u hj'
    have hfin : (⟨(j - 2) + 2, hj'⟩ : Fin (2 * d + 1)) = ⟨j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin] at heq
    exact heq.symm
  have hpow : L ^ (d - (j - 2)) = L ^ (d - j + 1) * L := by
    rw [← pow_succ]; congr 1; omega
  rw [wMap_apply, h1, ← Module.End.mul_apply, ← hpow]
  exact (hlEquiv hHL (j - 2) (by omega)).symm_apply_apply u

/-- Recursive construction of the Lefschetz lowering operator `lambdaLow j : V j →ₗ[K] GrSpace d V`
on degrees `0 ≤ j ≤ d`. -/
private noncomputable def lambdaLow {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) :
    ∀ (j : ℕ) (hjd : j ≤ d), (V ⟨j, by omega⟩ →ₗ[K] GrSpace d V)
  | 0, _ => 0
  | 1, _ => 0
  | j + 2, hjd =>
      let prev := lambdaLow hHL j (by omega)
      let w := wMap hHL (j + 2) (by omega) hjd
      let inc : V ⟨j, by omega⟩ →ₗ[K] GrSpace d V :=
        LinearMap.single K V ⟨j, by omega⟩
      (L.comp prev + (((d - j : ℕ) : K) • inc)).comp w

omit [CharZero K] in
private lemma lambdaLow_deg {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L) :
    ∀ (j : ℕ) (hjd : j ≤ d) (v : V ⟨j, by omega⟩) (i : Fin (2 * d + 1)),
      i.1 + 2 ≠ j → lambdaLow hHL j hjd v i = 0
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | j + 2, hjd, v, i, hi => by
      simp only [lambdaLow, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Pi.add_apply, Pi.smul_apply, LinearMap.single_apply]
      set u := wMap hHL (j + 2) (by omega) hjd v
      have h1 : L (lambdaLow hHL j (by omega) u) i = 0 := by
        by_cases hj2 : 2 ≤ j
        · have hsupp : lambdaLow hHL j (by omega) u =
              Pi.single ⟨j - 2, by omega⟩ (lambdaLow hHL j (by omega) u ⟨j - 2, by omega⟩) := by
            apply eq_single_of_support
            intro t ht
            apply lambdaLow_deg hL hHL j (by omega) u t
            intro heq; apply ht; exact Fin.ext (by dsimp; omega)
          rw [hsupp]
          apply hL ⟨j - 2, by omega⟩ _ i
          dsimp; omega
        · have hzero : lambdaLow hHL j (by omega) u = 0 := by
            funext t
            apply lambdaLow_deg hL hHL j (by omega) u t
            omega
          rw [hzero, map_zero, Pi.zero_apply]
      have h2 : Pi.single (⟨j, by omega⟩ : Fin (2 * d + 1)) u i = 0 := by
        apply Pi.single_eq_of_ne
        intro heq
        apply hi
        have : i.1 = j := congrArg Fin.val heq
        omega
      rw [h1, h2, smul_zero, add_zero]

omit [CharZero K] in
private lemma lambdaLow_apply_L {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L)
    (j : ℕ) (hjd : j + 2 ≤ d) (u : V ⟨j, by omega⟩) :
    lambdaLow hHL (j + 2) hjd (L (Pi.single ⟨j, by omega⟩ u) ⟨j + 2, by omega⟩) =
      L (lambdaLow hHL j (by omega) u) +
        ((d - j : ℕ) : K) • Pi.single (⟨j, by omega⟩ : Fin (2 * d + 1)) u := by
  simp only [lambdaLow, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.single_apply]
  have hw := wMap_L hL hHL (j + 2) (by omega) hjd u
  exact congrArg (fun x => L (lambdaLow hHL j (by omega) x) +
    ((d - j : ℕ) : K) • Pi.single (⟨j, by omega⟩ : Fin (2 * d + 1)) x) hw

/-- Helper linear equivalence `V i ≃ₗ[K] V j` from `i = j`. -/
private def degCast (K : Type u) [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {i j : Fin (2 * d + 1)} (h : i = j) : V i ≃ₗ[K] V j where
  toFun v := h ▸ v
  invFun w := h.symm ▸ w
  left_inv v := by cases h; rfl
  right_inv w := by cases h; rfl
  map_add' _ _ := by cases h; rfl
  map_smul' _ _ := by cases h; rfl

omit [CharZero K] in
private lemma pi_single_degCast {i j : Fin (2 * d + 1)} (h : i = j) (v : V i) :
    Pi.single j (degCast K h v) = Pi.single i v := by
  subst h; rfl

omit [CharZero K] in
private lemma lambdaLow_degCast {L : Module.End K (GrSpace d V)} (hHL : IsHardLefschetz L)
    {a b : ℕ} (ha : a ≤ d) (hb : b ≤ d) (hab : a = b) (v : V ⟨a, by omega⟩) :
    lambdaLow hHL b hb (degCast K (Fin.ext hab) v) = lambdaLow hHL a ha v := by
  subst hab; rfl

/-- Full Lefschetz lowering map `lambdaDeg j : V j →ₗ[K] GrSpace d V` for all `j : Fin (2 * d + 1)`. -/
private noncomputable def lambdaDeg {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) (j : Fin (2 * d + 1)) :
    V j →ₗ[K] GrSpace d V :=
  if hjd : j.1 ≤ d then
    (lambdaLow hHL j.1 hjd).comp (degCast K (V := V) (Fin.ext rfl)).toLinearMap
  else
    let k := 2 * d - j.1
    have hk : k ≤ d := by have := j.2; omega
    have hfin : j = ⟨2 * d - k, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
    let eInv : V j →ₗ[K] V ⟨k, by omega⟩ :=
      (hlEquiv hHL k hk).symm.toLinearMap.comp (degCast K (V := V) hfin).toLinearMap
    let inc : V ⟨k, by omega⟩ →ₗ[K] GrSpace d V := LinearMap.single K V ⟨k, by omega⟩
    ((L ^ (j.1 - d)).comp (lambdaLow hHL k hk) +
      (((j.1 - d : ℕ) : K) • (L ^ (j.1 - d - 1)).comp inc)).comp eInv

omit [CharZero K] in
private lemma lambdaDeg_le {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) (j : Fin (2 * d + 1)) (hjd : j.1 ≤ d) (v : V j) :
    lambdaDeg hHL j v = lambdaLow hHL j.1 hjd v := by
  simp only [lambdaDeg, dif_pos hjd]
  rfl

omit [CharZero K] in
private lemma lambdaDeg_gt_pow {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L)
    (j : Fin (2 * d + 1)) (hj : d < j.1) (u : V ⟨2 * d - j.1, by omega⟩) :
    lambdaDeg hHL j ((L ^ (j.1 - d)) (Pi.single ⟨2 * d - j.1, by omega⟩ u) j) =
      (L ^ (j.1 - d)) (lambdaLow hHL (2 * d - j.1) (by have := j.2; omega) u) +
        ((j.1 - d : ℕ) : K) • (L ^ (j.1 - d - 1)) (Pi.single ⟨2 * d - j.1, by omega⟩ u) := by
  have hjlt := j.2
  have hnot : ¬ j.1 ≤ d := by omega
  simp only [lambdaDeg, dif_neg hnot, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.single_apply, LinearEquiv.coe_coe]
  have hfin : j = ⟨2 * d - (2 * d - j.1), by omega⟩ := Fin.ext (by dsimp; omega)
  have heq : (hlEquiv hHL (2 * d - j.1) (by omega)).symm
      (degCast K (V := V) hfin ((L ^ (j.1 - d)) (Pi.single ⟨2 * d - j.1, by omega⟩ u) j)) = u := by
    apply (hlEquiv hHL (2 * d - j.1) (by omega)).injective
    rw [LinearEquiv.apply_symm_apply]
    have hpow : d - (2 * d - j.1) = j.1 - d := by omega
    change degCast K hfin ((L ^ (j.1 - d)) (Pi.single ⟨2 * d - j.1, by omega⟩ u) j) =
      (L ^ (d - (2 * d - j.1))) (Pi.single ⟨2 * d - j.1, by omega⟩ u)
        ⟨2 * d - (2 * d - j.1), by omega⟩
    rw [hpow]
    have hgen : ∀ (a b : Fin (2 * d + 1)) (hab : a = b) (f : GrSpace d V),
        degCast K hab (f a) = f b := fun a b hab f => by subst hab; rfl
    exact hgen j ⟨2 * d - (2 * d - j.1), by omega⟩ hfin _
  rw [heq]

/-- The assembled Lefschetz lowering endomorphism `Λ : Module.End K (GrSpace d V)`. -/
private noncomputable def lambdaOp {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) : Module.End K (GrSpace d V) where
  toFun v := ∑ j : Fin (2 * d + 1), lambdaDeg hHL j (v j)
  map_add' v w := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [map_smul, Finset.smul_sum]

omit [CharZero K] in
private lemma lambdaOp_single {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) (j : Fin (2 * d + 1)) (v : V j) :
    lambdaOp hHL (Pi.single j v) = lambdaDeg hHL j v := by
  simp only [lambdaOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, map_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

omit [CharZero K] in
private lemma hl_high_preimage {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L)
    (j : Fin (2 * d + 1)) (hj : d < j.1) (v : V j) :
    ∃ u : V ⟨2 * d - j.1, by omega⟩,
      Pi.single j v = (L ^ (j.1 - d)) (Pi.single ⟨2 * d - j.1, by omega⟩ u) := by
  have hjlt := j.2
  have hfin : j = ⟨2 * d - (2 * d - j.1), by omega⟩ := Fin.ext (by dsimp; omega)
  refine ⟨(hlEquiv hHL (2 * d - j.1) (by omega)).symm (degCast K (V := V) hfin v), ?_⟩
  have hpow : d - (2 * d - j.1) = j.1 - d := by omega
  have h1 := hlEquiv_symm_pow hL hHL (2 * d - j.1) (by omega) (degCast K (V := V) hfin v)
  rw [hpow] at h1
  rw [h1, pi_single_degCast]

omit [CharZero K] in
private lemma lambdaOp_hasDegreeNegTwo {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L) :
    HasDegreeNegTwo (lambdaOp hHL) := by
  intro j v i hi
  have hjlt := j.2
  rw [lambdaOp_single]
  by_cases hjd : j.1 ≤ d
  · rw [lambdaDeg_le hHL j hjd]
    exact lambdaLow_deg hL hHL j.1 hjd v i hi
  · have hj : d < j.1 := by omega
    obtain ⟨u, hv⟩ := hl_high_preimage hL hHL j hj v
    have hvj : v = (L ^ (j.1 - d)) (Pi.single ⟨2 * d - j.1, by omega⟩ u) j := by
      have := congrFun hv j
      simpa using this
    rw [hvj, lambdaDeg_gt_pow hHL j hj u]
    simp only [Pi.add_apply, Pi.smul_apply]
    set k := 2 * d - j.1
    have h1 : (L ^ (j.1 - d)) (lambdaLow hHL k (by omega) u) i = 0 := by
      by_cases hk2 : 2 ≤ k
      · have hsupp : lambdaLow hHL k (by omega) u =
            Pi.single ⟨k - 2, by omega⟩ (lambdaLow hHL k (by omega) u ⟨k - 2, by omega⟩) := by
          apply eq_single_of_support
          intro t ht
          apply lambdaLow_deg hL hHL k (by omega) u t
          intro heq; apply ht; exact Fin.ext (by dsimp; omega)
        rw [hsupp]
        apply pow_posTwo_apply_single_ne hL (j.1 - d) ⟨k - 2, by omega⟩ _ i
        dsimp; omega
      · have hzero : lambdaLow hHL k (by omega) u = 0 := by
          funext t
          apply lambdaLow_deg hL hHL k (by omega) u t
          omega
        rw [hzero, map_zero, Pi.zero_apply]
    have h2 : (L ^ (j.1 - d - 1)) (Pi.single ⟨k, by omega⟩ u) i = 0 := by
      apply pow_posTwo_apply_single_ne hL (j.1 - d - 1) ⟨k, by omega⟩ u i
      dsimp; omega
    rw [h1, h2, smul_zero, add_zero]

omit [CharZero K] in
private lemma lambdaLow_succ2_eq {L : Module.End K (GrSpace d V)}
    (hHL : IsHardLefschetz L) (n : ℕ) (hn2 : 2 ≤ n) (hnd : n ≤ d) (v : V ⟨n, by omega⟩) :
    lambdaLow hHL n hnd v =
      L (lambdaLow hHL (n - 2) (by omega) (wMap hHL n hn2 hnd v)) +
        ((d - (n - 2) : ℕ) : K) •
          Pi.single (⟨n - 2, by omega⟩ : Fin (2 * d + 1)) (wMap hHL n hn2 hnd v) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rfl

private lemma lambdaOp_comm {L : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L) :
    L * lambdaOp hHL - lambdaOp hHL * L = gradingOp K d V := by
  apply linearMap_ext_single
  intro j v
  have hjlt := j.2
  simp only [LinearMap.sub_apply, Module.End.mul_apply, gradingOp_single]
  by_cases hj1 : j.1 + 2 ≤ d
  · -- Case 1: j + 2 ≤ d
    have hLsingle : L (Pi.single j v) =
        Pi.single ⟨j.1 + 2, by omega⟩ (L (Pi.single j v) ⟨j.1 + 2, by omega⟩) :=
      posTwo_apply_single_eq hL j v (by omega)
    rw [hLsingle, lambdaOp_single, lambdaOp_single,
        lambdaDeg_le hHL j (by omega), lambdaDeg_le hHL ⟨j.1 + 2, by omega⟩ hj1]
    rw [lambdaLow_apply_L hL hHL j.1 hj1 v]
    have hcoeff : -(((d - j.1 : ℕ) : K)) = (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) := by
      have : ((d - j.1 : ℕ) : ℤ) = (d : ℤ) - (j.1 : ℤ) := by omega
      calc -(((d - j.1 : ℕ) : K)) = -((((d - j.1 : ℕ) : ℤ) : K)) := by norm_cast
        _ = -((((d : ℤ) - (j.1 : ℤ) : ℤ) : K)) := by rw [this]
        _ = (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) := by push_cast; ring
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, hcoeff]
  · by_cases hj2 : j.1 + 1 = d
    · -- Case 2: j = d - 1
      have hLsingle : L (Pi.single j v) =
          Pi.single ⟨j.1 + 2, by omega⟩ (L (Pi.single j v) ⟨j.1 + 2, by omega⟩) :=
        posTwo_apply_single_eq hL j v (by omega)
      rw [hLsingle, lambdaOp_single, lambdaOp_single, lambdaDeg_le hHL j (by omega)]
      have hgt : d < (⟨j.1 + 2, by omega⟩ : Fin (2 * d + 1)).1 := by dsimp; omega
      have hfin : (⟨2 * d - (j.1 + 2), by omega⟩ : Fin (2 * d + 1)) = j :=
        Fin.ext (by dsimp; omega)
      have hstep := lambdaDeg_gt_pow hHL ⟨j.1 + 2, by omega⟩ hgt
        (degCast K (V := V) hfin.symm v)
      have hpow1 : j.1 + 2 - d = 1 := by omega
      have hcast : Pi.single (⟨2 * d - (j.1 + 2), by omega⟩ : Fin (2 * d + 1))
          (degCast K (V := V) hfin.symm v) = Pi.single j v := pi_single_degCast hfin.symm v
      have hlow : lambdaLow hHL (2 * d - (j.1 + 2)) (by omega)
          (degCast K (V := V) hfin.symm v) = lambdaLow hHL j.1 (by omega) v :=
        lambdaLow_degCast hHL (by omega) (by omega) (by omega) v
      dsimp only at hstep
      rw [hpow1, hcast, hlow, pow_one, Nat.sub_self, pow_zero, Module.End.one_apply,
          Nat.cast_one, one_smul] at hstep
      rw [hstep, sub_add_eq_sub_sub, sub_self, zero_sub]
      have hcoeff : (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) = -1 := by
        have : (j.1 : ℤ) - (d : ℤ) = -1 := by omega
        rw [this]; norm_cast
      rw [hcoeff, neg_one_smul]
    · by_cases hj3 : j.1 = d
      · -- Case 3: j = d
        have hcoeff : (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) = 0 := by
          rw [hj3, sub_self, Int.cast_zero]
        rw [hcoeff, zero_smul]
        by_cases hd2 : 2 ≤ d
        · have hj2' : 2 ≤ j.1 := by omega
          have hLsingle : L (Pi.single j v) =
              Pi.single ⟨j.1 + 2, by omega⟩ (L (Pi.single j v) ⟨j.1 + 2, by omega⟩) :=
            posTwo_apply_single_eq hL j v (by omega)
          set w := wMap hHL j.1 hj2' (by omega) v
          have hprim : L (Pi.single j v - L (Pi.single ⟨j.1 - 2, by omega⟩ w)) = 0 := by
            have := wMap_spec hL hHL j.1 hj2' (by omega) v
            have h1 : d - j.1 + 1 = 1 := by omega
            rw [h1, pow_one] at this
            exact this
          have hLv : L (Pi.single j v) = (L ^ 2) (Pi.single ⟨j.1 - 2, by omega⟩ w) := by
            rw [map_sub, sub_eq_zero] at hprim
            rw [hprim, pow_two, Module.End.mul_apply]
          rw [hLsingle, lambdaOp_single, lambdaOp_single, lambdaDeg_le hHL j (by omega)]
          have hgt : d < (⟨j.1 + 2, by omega⟩ : Fin (2 * d + 1)).1 := by dsimp; omega
          have hfin : (⟨2 * d - (j.1 + 2), by omega⟩ : Fin (2 * d + 1)) =
              ⟨j.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hstep := lambdaDeg_gt_pow hHL ⟨j.1 + 2, by omega⟩ hgt
            (degCast K (V := V) hfin.symm w)
          have hcast : Pi.single (⟨2 * d - (j.1 + 2), by omega⟩ : Fin (2 * d + 1))
              (degCast K (V := V) hfin.symm w) = Pi.single ⟨j.1 - 2, by omega⟩ w :=
            pi_single_degCast hfin.symm w
          have hlow : lambdaLow hHL (2 * d - (j.1 + 2)) (by omega)
              (degCast K (V := V) hfin.symm w) = lambdaLow hHL (j.1 - 2) (by omega) w :=
            lambdaLow_degCast hHL (by omega) (by omega) (by omega) w
          have hpow2 : j.1 + 2 - d = 2 := by omega
          dsimp only at hstep
          rw [hpow2, hcast, hlow, show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← hLv] at hstep
          rw [hstep, lambdaLow_succ2_eq hHL j.1 hj2' (by omega) v]
          have hdsub : ((d - (j.1 - 2) : ℕ) : K) = (2 : K) := by
            have : d - (j.1 - 2) = 2 := by omega
            rw [this]; norm_cast
          rw [hdsub, map_add, map_smul]
          have hL2 : L (L (lambdaLow hHL (j.1 - 2) (by omega) w)) =
              (L ^ 2) (lambdaLow hHL (j.1 - 2) (by omega) w) := by
            rw [pow_two, Module.End.mul_apply]
          rw [hL2, Nat.cast_ofNat]
          exact sub_self _
        · -- d = 0 or d = 1, j = d
          have hLzero : L (Pi.single j v) = 0 := posTwo_apply_single_zero hL j v (by omega)
          have hlamzero : lambdaOp hHL (Pi.single j v) = 0 := by
            funext i
            apply lambdaOp_hasDegreeNegTwo hL hHL j v i
            omega
          rw [hLzero, hlamzero, map_zero, map_zero, sub_self]
      · -- Case 4: j > d
        have hjgt : d < j.1 := by omega
        set k := 2 * d - j.1
        obtain ⟨u, hv⟩ := hl_high_preimage hL hHL j hjgt v
        have hvj : v = (L ^ (j.1 - d)) (Pi.single ⟨k, by omega⟩ u) j := by
          have := congrFun hv j
          simpa using this
        have hlamv : lambdaOp hHL (Pi.single j v) =
            (L ^ (j.1 - d)) (lambdaLow hHL k (by omega) u) +
              ((j.1 - d : ℕ) : K) • (L ^ (j.1 - d - 1)) (Pi.single ⟨k, by omega⟩ u) := by
          rw [lambdaOp_single, hvj, lambdaDeg_gt_pow hHL j hjgt u]
        have hcoeff : ((j.1 - d : ℕ) : K) = (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) := by
          have : ((j.1 - d : ℕ) : ℤ) = (j.1 : ℤ) - (d : ℤ) := by omega
          calc ((j.1 - d : ℕ) : K) = ((((j.1 - d : ℕ) : ℤ) : K)) := by norm_cast
            _ = (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) := by rw [this]
        have hpow_step : L ((L ^ (j.1 - d - 1)) (Pi.single ⟨k, by omega⟩ u)) =
            Pi.single j v := by
          rw [hv, ← Module.End.mul_apply, ← pow_succ']
          congr 2; omega
        by_cases hk2 : 2 ≤ k
        · -- Subcase 4a: j + 2 ≤ 2 * d (so k = 2 * d - j ≥ 2)
          set w := wMap hHL k hk2 (by omega) u
          have hprim : (L ^ (j.1 - d + 1)) (Pi.single ⟨k, by omega⟩ u -
              L (Pi.single ⟨k - 2, by omega⟩ w)) = 0 := by
            have := wMap_spec hL hHL k hk2 (by omega) u
            have h1 : d - k + 1 = j.1 - d + 1 := by omega
            rw [h1] at this
            exact this
          have hLv : L (Pi.single j v) =
              (L ^ (j.1 + 2 - d)) (Pi.single ⟨k - 2, by omega⟩ w) := by
            rw [map_sub, sub_eq_zero] at hprim
            rw [hv, ← Module.End.mul_apply, ← pow_succ', hprim, ← Module.End.mul_apply, ← pow_succ]
            congr 2; omega
          have hLsingle : L (Pi.single j v) =
              Pi.single ⟨j.1 + 2, by omega⟩ (L (Pi.single j v) ⟨j.1 + 2, by omega⟩) :=
            posTwo_apply_single_eq hL j v (by omega)
          have hgt2 : d < (⟨j.1 + 2, by omega⟩ : Fin (2 * d + 1)).1 := by dsimp; omega
          have hfin2 : (⟨2 * d - (j.1 + 2), by omega⟩ : Fin (2 * d + 1)) =
              ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hstep2 := lambdaDeg_gt_pow hHL ⟨j.1 + 2, by omega⟩ hgt2
            (degCast K (V := V) hfin2.symm w)
          have hcast2 : Pi.single (⟨2 * d - (j.1 + 2), by omega⟩ : Fin (2 * d + 1))
              (degCast K (V := V) hfin2.symm w) = Pi.single ⟨k - 2, by omega⟩ w :=
            pi_single_degCast hfin2.symm w
          have hlow2 : lambdaLow hHL (2 * d - (j.1 + 2)) (by omega)
              (degCast K (V := V) hfin2.symm w) = lambdaLow hHL (k - 2) (by omega) w :=
            lambdaLow_degCast hHL (by omega) (by omega) (by omega) w
          dsimp only at hstep2
          rw [hcast2, hlow2, ← hLv] at hstep2
          have hlamu : lambdaLow hHL k (by omega) u =
              L (lambdaLow hHL (k - 2) (by omega) w) +
                ((j.1 + 2 - d : ℕ) : K) • Pi.single (⟨k - 2, by omega⟩ : Fin (2 * d + 1)) w := by
            have hsc : d - (k - 2) = j.1 + 2 - d := by omega
            rw [lambdaLow_succ2_eq hHL k hk2 (by omega) u, hsc]
          rw [hlamv, hLsingle, lambdaOp_single, hstep2, hlamu]
          simp only [map_add, map_smul]
          rw [hpow_step, hcoeff]
          have hpowA : L ((L ^ (j.1 - d)) (L (lambdaLow hHL (k - 2) (by omega) w))) =
              (L ^ (j.1 + 2 - d)) (lambdaLow hHL (k - 2) (by omega) w) := by
            have h1 : L ^ (j.1 + 2 - d) = L * (L ^ (j.1 - d) * L) := by
              rw [← pow_succ, ← pow_succ']; congr 1; omega
            rw [h1, Module.End.mul_apply, Module.End.mul_apply]
          have hpowB : L ((L ^ (j.1 - d)) (Pi.single ⟨k - 2, by omega⟩ w)) =
              (L ^ (j.1 + 2 - d - 1)) (Pi.single ⟨k - 2, by omega⟩ w) := by
            rw [← Module.End.mul_apply, ← pow_succ']
            congr 2; omega
          rw [hpowA, hpowB]
          abel
        · -- Subcase 4b: j + 2 > 2 * d (so k = 0 or 1, L v = 0 and lambdaLow k u = 0)
          have hLzero : L (Pi.single j v) = 0 := posTwo_apply_single_zero hL j v (by omega)
          have hlowzero : lambdaLow hHL k (by omega) u = 0 := by
            funext t
            apply lambdaLow_deg hL hHL k (by omega) u t
            omega
          rw [hlamv, hLzero, hlowzero, map_zero, zero_add, map_zero, sub_zero, map_smul,
              hpow_step, hcoeff]

/-- Uniqueness of the degree-`-2` operator `Λ` satisfying `[L, Λ] = gradingOp`. -/
private lemma lambdaOp_unique {L Λ : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L)
    (hΛ : HasDegreeNegTwo Λ) (hcomm : L * Λ - Λ * L = gradingOp K d V) :
    Λ = lambdaOp hHL := by
  have hsingle : ∀ (n : ℕ) (hn : n < 2 * d + 1) (v : V ⟨n, hn⟩),
      Λ (Pi.single ⟨n, hn⟩ v) = lambdaOp hHL (Pi.single ⟨n, hn⟩ v) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn v
      by_cases hn2 : n < 2
      · funext i
        rw [hΛ ⟨n, hn⟩ v i (by dsimp; omega),
            lambdaOp_hasDegreeNegTwo hL hHL ⟨n, hn⟩ v i (by dsimp; omega)]
      · by_cases hnd : n ≤ d
        · set w := wMap hHL n (by omega) hnd v
          have hLw_eq : L (Pi.single ⟨n - 2, by omega⟩ w) =
              Pi.single ⟨n, hn⟩ (L (Pi.single ⟨n - 2, by omega⟩ w) ⟨n, hn⟩) := by
            have h1 := posTwo_apply_single_eq hL ⟨n - 2, by omega⟩ w (by dsimp; omega)
            have hfin : (⟨(⟨n - 2, by omega⟩ : Fin (2 * d + 1)).1 + 2, by dsimp; omega⟩ :
                Fin (2 * d + 1)) = ⟨n, hn⟩ := Fin.ext (by dsimp; omega)
            rw [hfin] at h1
            exact h1
          set x : V ⟨n, hn⟩ := v - L (Pi.single ⟨n - 2, by omega⟩ w) ⟨n, hn⟩
          have hv_split : Pi.single ⟨n, hn⟩ v =
              Pi.single ⟨n, hn⟩ x + L (Pi.single ⟨n - 2, by omega⟩ w) := by
            rw [hLw_eq, ← Pi.single_add]
            congr 1; simp [x]
          have h_Lw : Λ (L (Pi.single ⟨n - 2, by omega⟩ w)) =
              lambdaOp hHL (L (Pi.single ⟨n - 2, by omega⟩ w)) := by
            have h1 : L (Λ (Pi.single ⟨n - 2, by omega⟩ w)) -
                Λ (L (Pi.single ⟨n - 2, by omega⟩ w)) =
                gradingOp K d V (Pi.single ⟨n - 2, by omega⟩ w) := by
              simpa [LinearMap.sub_apply, Module.End.mul_apply] using
                LinearMap.congr_fun hcomm (Pi.single ⟨n - 2, by omega⟩ w)
            have h2 : L (lambdaOp hHL (Pi.single ⟨n - 2, by omega⟩ w)) -
                lambdaOp hHL (L (Pi.single ⟨n - 2, by omega⟩ w)) =
                gradingOp K d V (Pi.single ⟨n - 2, by omega⟩ w) := by
              simpa [LinearMap.sub_apply, Module.End.mul_apply] using
                LinearMap.congr_fun (lambdaOp_comm hL hHL) (Pi.single ⟨n - 2, by omega⟩ w)
            have hih := ih (n - 2) (by omega) (by omega) w
            rw [hih] at h1
            have h3 := h1.trans h2.symm
            exact sub_right_inj.mp h3
          have hx_prim : (L ^ (d - n + 1)) (Pi.single ⟨n, hn⟩ x) = 0 := by
            have hsub : Pi.single ⟨n, hn⟩ x =
                Pi.single ⟨n, hn⟩ v - L (Pi.single ⟨n - 2, by omega⟩ w) := by
              rw [hv_split, add_sub_cancel_right]
            rw [hsub]
            exact wMap_spec hL hHL n (by omega) hnd v
          have h_prim_zero : ∀ (Λ' : Module.End K (GrSpace d V)),
              HasDegreeNegTwo Λ' → L * Λ' - Λ' * L = gradingOp K d V →
              Λ' (Pi.single ⟨n, hn⟩ x) = 0 := by
            intro Λ' hΛ' hcomm'
            have hc := comm_pow_posTwo_negTwo hL hcomm' (d - n) ⟨n, hn⟩ x
            have hzero_c : ((n : ℤ) + ((d - n : ℕ) : ℤ) - (d : ℤ)) = 0 := by omega
            dsimp at hc
            rw [hx_prim, map_zero, sub_zero, hzero_c, mul_zero, Int.cast_zero, zero_smul] at hc
            have hsupp : Λ' (Pi.single ⟨n, hn⟩ x) =
                Pi.single ⟨n - 2, by omega⟩ (Λ' (Pi.single ⟨n, hn⟩ x) ⟨n - 2, by omega⟩) :=
              negTwo_apply_single_eq hΛ' ⟨n, hn⟩ x (by dsimp; omega)
            rw [hsupp] at hc ⊢
            have hpow : L ^ (d - (n - 2)) = L * L ^ (d - n + 1) := by
              rw [← pow_succ']; congr 1; omega
            have hzero2 : (L ^ (d - (n - 2)))
                (Pi.single ⟨n - 2, by omega⟩ (Λ' (Pi.single ⟨n, hn⟩ x) ⟨n - 2, by omega⟩)) = 0 := by
              rw [hpow, Module.End.mul_apply, hc, map_zero]
            have hval := hl_pow_injective hHL (n - 2) (by omega) hzero2
            rw [hval, Pi.single_zero]
          rw [hv_split, map_add, map_add, h_prim_zero Λ hΛ hcomm,
              h_prim_zero (lambdaOp hHL) (lambdaOp_hasDegreeNegTwo hL hHL) (lambdaOp_comm hL hHL),
              zero_add, zero_add, h_Lw]
        · have hngt : d < n := by omega
          set k := 2 * d - n
          obtain ⟨u, hv⟩ := hl_high_preimage hL hHL ⟨n, hn⟩ hngt v
          have hc1 := comm_pow_posTwo_negTwo hL hcomm (n - d - 1) ⟨k, by omega⟩ u
          have hc2 := comm_pow_posTwo_negTwo hL (lambdaOp_comm hL hHL) (n - d - 1) ⟨k, by omega⟩ u
          have hpow1 : (n - d - 1) + 1 = n - d := by omega
          rw [hpow1] at hc1 hc2
          have hih := ih k (by omega) (by omega) u
          rw [hv]
          rw [hih] at hc1
          have h3 := hc1.trans hc2.symm
          exact sub_right_inj.mp h3
  apply linearMap_ext_single
  intro j v
  exact hsingle j.1 j.2 v

/-- Part (1) of `mo-395301`: General Hard Lefschetz `sl_2`-triple existence and uniqueness. -/
private theorem hard_lefschetz_sl2_unique
    (L : Module.End K (GrSpace d V)) (hL : HasDegreePosTwo L) (hHL : IsHardLefschetz L) :
    ∃! ρ : Sl2Rep K (GrSpace d V),
      ρ (sl2E K) = L ∧ ρ (sl2H K) = gradingOp K d V ∧ HasDegreeNegTwo (ρ (sl2F K)) := by
  refine ⟨mkSl2Rep L (gradingOp K d V) (lambdaOp hHL)
    (comm_gradingOp_posTwo hL)
    (comm_gradingOp_negTwo (lambdaOp_hasDegreeNegTwo hL hHL))
    (lambdaOp_comm hL hHL),
    ⟨mkSl2Rep_E .., mkSl2Rep_H .., by rw [mkSl2Rep_F]; exact lambdaOp_hasDegreeNegTwo hL hHL⟩, ?_⟩
  intro ρ ⟨hE, hH, hF⟩
  have hcomm : L * ρ (sl2F K) - ρ (sl2F K) * L = gradingOp K d V := by
    rw [← hE, ← hH]
    exact sl2Rep_comm_EF ρ
  have hFeq : ρ (sl2F K) = lambdaOp hHL := lambdaOp_unique hL hHL hF hcomm
  apply sl2Rep_ext
  · rw [hE, mkSl2Rep_E]
  · rw [hH, mkSl2Rep_H]
  · rw [hFeq, mkSl2Rep_F]

end HardLefschetzTriple

/-! ## Section 3: Algebraic converse of Hard Lefschetz from an `sl_2`-triple -/

section Sl2ImpliesHardLefschetz

variable {K : Type u} [Field K] [CharZero K] {d : ℕ}
variable {V : Fin (2 * d + 1) → Type u}
variable [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

omit [CharZero K] in
private lemma neg_pow_pos_of_lowest {L Λ : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hcomm : L * Λ - Λ * L = gradingOp K d V)
    {p : Fin (2 * d + 1)} {x : V p} (hx : Λ (Pi.single p x) = 0) (m : ℕ) :
    Λ ((L ^ (m + 1)) (Pi.single p x)) =
      ((((m + 1 : ℤ) * ((d : ℤ) - (p.1 : ℤ) - (m : ℤ)) : ℤ) : K)) •
        (L ^ m) (Pi.single p x) := by
  have hc := comm_pow_posTwo_negTwo hL hcomm m p x
  rw [hx, map_zero, zero_sub] at hc
  have h1 := congrArg Neg.neg hc
  rw [neg_neg, ← neg_smul] at h1
  rw [h1]
  congr 1
  push_cast
  ring

omit [CharZero K] in
private lemma pos_pow_neg_of_highest {L Λ : Module.End K (GrSpace d V)}
    (hΛ : HasDegreeNegTwo Λ) (hcomm : L * Λ - Λ * L = gradingOp K d V)
    {q : Fin (2 * d + 1)} {z : V q} (hz : L (Pi.single q z) = 0) (m : ℕ) :
    L ((Λ ^ (m + 1)) (Pi.single q z)) =
      ((((m + 1 : ℤ) * ((q.1 : ℤ) - (m : ℤ) - (d : ℤ)) : ℤ) : K)) •
        (Λ ^ m) (Pi.single q z) := by
  have hc := comm_posTwo_pow_negTwo hΛ hcomm m q z
  rw [hz, map_zero, sub_zero] at hc
  exact hc

omit [CharZero K] in
private lemma pow_neg_pow_pos_of_lowest_gt {L Λ : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hcomm : L * Λ - Λ * L = gradingOp K d V)
    {p : Fin (2 * d + 1)} {x : V p} (hx : Λ (Pi.single p x) = 0) :
    ∀ (m s : ℕ), m < s → (Λ ^ s) ((L ^ m) (Pi.single p x)) = 0
  | 0, s + 1, _ => by
      rw [pow_zero, Module.End.one_apply, pow_succ, Module.End.mul_apply, hx, map_zero]
  | m + 1, s + 1, hlt => by
      rw [pow_succ, Module.End.mul_apply, neg_pow_pos_of_lowest hL hcomm hx m, map_smul,
          pow_neg_pow_pos_of_lowest_gt hL hcomm hx m s (by omega), smul_zero]

private lemma pow_neg_pow_pos_of_lowest_eq {L Λ : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hcomm : L * Λ - Λ * L = gradingOp K d V)
    {p : Fin (2 * d + 1)} {x : V p} (hx : Λ (Pi.single p x) = 0) :
    ∀ (m : ℕ), p.1 + m ≤ d →
      ∃ c : K, c ≠ 0 ∧ (Λ ^ m) ((L ^ m) (Pi.single p x)) = c • Pi.single p x
  | 0, _ => ⟨1, one_ne_zero, by simp⟩
  | m + 1, hm => by
      obtain ⟨c, hc, ih⟩ := pow_neg_pow_pos_of_lowest_eq hL hcomm hx m (by omega)
      have hfac : (((m + 1 : ℤ) * ((d : ℤ) - (p.1 : ℤ) - (m : ℤ)) : ℤ) : K) ≠ 0 := by
        have hpos : (0 : ℤ) < (m + 1 : ℤ) * ((d : ℤ) - (p.1 : ℤ) - (m : ℤ)) :=
          mul_pos (by omega) (by omega)
        exact Int.cast_ne_zero.mpr (ne_of_gt hpos)
      refine ⟨(((m + 1 : ℤ) * ((d : ℤ) - (p.1 : ℤ) - (m : ℤ)) : ℤ) : K) * c,
        mul_ne_zero hfac hc, ?_⟩
      rw [pow_succ, Module.End.mul_apply, neg_pow_pos_of_lowest hL hcomm hx m, map_smul, ih,
          smul_smul]

private lemma pow_pos_pow_neg_of_highest {L Λ : Module.End K (GrSpace d V)}
    (hΛ : HasDegreeNegTwo Λ) (hcomm : L * Λ - Λ * L = gradingOp K d V)
    {q : Fin (2 * d + 1)} {z : V q} (hz : L (Pi.single q z) = 0) :
    ∀ (t r : ℕ), d + r + t ≤ q.1 →
      ∃ c : K, c ≠ 0 ∧ (L ^ t) ((Λ ^ (r + t)) (Pi.single q z)) = c • (Λ ^ r) (Pi.single q z)
  | 0, r, _ => ⟨1, one_ne_zero, by simp⟩
  | t + 1, r, hle => by
      obtain ⟨c, hc, ih⟩ := pow_pos_pow_neg_of_highest hΛ hcomm hz t r (by omega)
      have hfac : (((r + t + 1 : ℤ) * ((q.1 : ℤ) - (r + t : ℤ) - (d : ℤ)) : ℤ) : K) ≠ 0 := by
        have hpos : (0 : ℤ) < (r + t + 1 : ℤ) * ((q.1 : ℤ) - (r + t : ℤ) - (d : ℤ)) :=
          mul_pos (by omega) (by omega)
        exact Int.cast_ne_zero.mpr (ne_of_gt hpos)
      refine ⟨(((r + t + 1 : ℤ) * ((q.1 : ℤ) - (r + t : ℤ) - (d : ℤ)) : ℤ) : K) * c,
        mul_ne_zero hfac hc, ?_⟩
      have hidx : r + (t + 1) = (r + t) + 1 := by omega
      rw [hidx, pow_succ, Module.End.mul_apply, pos_pow_neg_of_highest hΛ hcomm hz (r + t),
          map_smul, ih, smul_smul]
      push_cast
      rfl

private lemma lowest_weight_decomp {L Λ : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hΛ : HasDegreeNegTwo Λ)
    (hcomm : L * Λ - Λ * L = gradingOp K d V) :
    ∀ (k : ℕ) (hk : k ≤ d) (v : V ⟨k, by omega⟩),
      ∃ (xs : ∀ r : ℕ, 2 * r ≤ k → V ⟨k - 2 * r, by omega⟩),
        (∀ r hr, Λ (Pi.single ⟨k - 2 * r, by omega⟩ (xs r hr)) = 0) ∧
        Pi.single ⟨k, by omega⟩ v =
          ∑ r ∈ Finset.range (k / 2 + 1),
            if hr : 2 * r ≤ k then
              (L ^ r) (Pi.single ⟨k - 2 * r, by omega⟩ (xs r hr))
            else 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk v
    by_cases hk2 : k < 2
    · refine ⟨fun r hr => degCast K (V := V) (Fin.ext (by dsimp; omega)) v, ?_, ?_⟩
      · intro r hr
        funext i
        apply hΛ ⟨k - 2 * r, by omega⟩ _ i
        dsimp; omega
      · have hrange : k / 2 + 1 = 1 := by omega
        rw [hrange, Finset.sum_range_one]
        simp only [Nat.zero_le, Nat.mul_zero, dite_true, pow_zero, Module.End.one_apply,
          Nat.sub_zero]
        rfl
    · set u : V ⟨k - 2, by omega⟩ := Λ (Pi.single ⟨k, by omega⟩ v) ⟨k - 2, by omega⟩
      have hΛv : Λ (Pi.single ⟨k, by omega⟩ v) = Pi.single ⟨k - 2, by omega⟩ u :=
        negTwo_apply_single_eq hΛ ⟨k, by omega⟩ v (by dsimp; omega)
      obtain ⟨ys, hys_low, hys_sum⟩ := ih (k - 2) (by omega) (by omega) u
      let c : ℕ → K := fun r =>
        ((((r + 1 : ℤ) * ((d : ℤ) - ((k - 2 - 2 * r : ℕ) : ℤ) - (r : ℤ)) : ℤ) : K))⁻¹
      let w : GrSpace d V :=
        ∑ r ∈ Finset.range ((k - 2) / 2 + 1),
          if hr : 2 * r ≤ k - 2 then
            c r • (L ^ r) (Pi.single ⟨k - 2 - 2 * r, by omega⟩ (ys r hr))
          else 0
      have hΛLw : Λ (L w) = Λ (Pi.single ⟨k, by omega⟩ v) := by
        rw [hΛv, hys_sum, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        split_ifs with hr
        · rw [map_smul, map_smul]
          have hLr : L ((L ^ r) (Pi.single ⟨k - 2 - 2 * r, by omega⟩ (ys r hr))) =
              (L ^ (r + 1)) (Pi.single ⟨k - 2 - 2 * r, by omega⟩ (ys r hr)) := by
            rw [pow_succ', Module.End.mul_apply]
          rw [hLr, neg_pow_pos_of_lowest hL hcomm (hys_low r hr) r, smul_smul]
          have hne : ((((r + 1 : ℤ) * ((d : ℤ) - ((k - 2 - 2 * r : ℕ) : ℤ) - (r : ℤ)) : ℤ) : K)) ≠ 0 := by
            have hpos : (0 : ℤ) < (r + 1 : ℤ) * ((d : ℤ) - ((k - 2 - 2 * r : ℕ) : ℤ) - (r : ℤ)) :=
              mul_pos (by omega) (by omega)
            exact Int.cast_ne_zero.mpr (ne_of_gt hpos)
          dsimp [c]
          rw [inv_mul_cancel₀ hne, one_smul]
        · simp
      have hLw_supp : L w = Pi.single ⟨k, by omega⟩ (L w ⟨k, by omega⟩) := by
        apply eq_single_of_support
        intro i hi
        rw [map_sum, Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro r _
        split_ifs with hr
        · rw [map_smul, Pi.smul_apply]
          have hLr : L ((L ^ r) (Pi.single ⟨k - 2 - 2 * r, by omega⟩ (ys r hr))) =
              (L ^ (r + 1)) (Pi.single ⟨k - 2 - 2 * r, by omega⟩ (ys r hr)) := by
            rw [pow_succ', Module.End.mul_apply]
          rw [hLr, pow_posTwo_apply_single_ne hL (r + 1) ⟨k - 2 - 2 * r, by omega⟩ _ i
                (by intro heq; apply hi; exact Fin.ext (by dsimp at heq ⊢; omega)), smul_zero]
        · rw [map_zero, Pi.zero_apply]
      have hklt : k < 2 * d + 1 := by omega
      let x0 : V ⟨k, hklt⟩ := v - L w ⟨k, hklt⟩
      have hx0_eq : Pi.single ⟨k, by omega⟩ x0 = Pi.single ⟨k, by omega⟩ v - L w := by
        dsimp only [x0]
        rw [Pi.single_sub, ← hLw_supp]
      have hx0_low : Λ (Pi.single ⟨k, by omega⟩ x0) = 0 := by
        rw [hx0_eq, map_sub, hΛLw, sub_self]
      refine ⟨fun r hr =>
        match r with
        | 0 => x0
        | r' + 1 =>
            degCast K (V := V) (Fin.ext (by dsimp; omega)) (c r' • ys r' (by omega)), ?_, ?_⟩
      · intro r hr
        cases r with
        | zero => exact hx0_low
        | succ r' =>
            have hfin : (⟨k - 2 - 2 * r', by omega⟩ : Fin (2 * d + 1)) =
                ⟨k - 2 * (r' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have h1 : Pi.single (⟨k - 2 * (r' + 1), by omega⟩ : Fin (2 * d + 1))
                (degCast K (V := V) hfin (c r' • ys r' (by omega))) =
                c r' • Pi.single (⟨k - 2 - 2 * r', by omega⟩ : Fin (2 * d + 1))
                  (ys r' (by omega)) := by
              rw [pi_single_degCast, Pi.single_smul]
            rw [h1, map_smul, hys_low r' (by omega), smul_zero]
      · have hsplit : k / 2 + 1 = ((k - 2) / 2 + 1) + 1 := by omega
        rw [hsplit, Finset.sum_range_succ']
        simp only [Nat.zero_le, Nat.mul_zero, dite_true, pow_zero, Module.End.one_apply,
          Nat.sub_zero]
        have hLw_sum : L w = ∑ r' ∈ Finset.range ((k - 2) / 2 + 1),
            if hr' : 2 * (r' + 1) ≤ k then
              (L ^ (r' + 1)) (Pi.single ⟨k - 2 * (r' + 1), by omega⟩
                (degCast K (V := V) (Fin.ext (by dsimp; omega)) (c r' • ys r' (by omega))))
            else 0 := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro r' _
          by_cases hr' : 2 * r' ≤ k - 2
          · have hr'' : 2 * (r' + 1) ≤ k := by omega
            rw [dif_pos hr', dif_pos hr'', map_smul]
            have hLr : L ((L ^ r') (Pi.single ⟨k - 2 - 2 * r', by omega⟩ (ys r' hr'))) =
                (L ^ (r' + 1)) (Pi.single ⟨k - 2 - 2 * r', by omega⟩ (ys r' hr')) := by
              rw [pow_succ', Module.End.mul_apply]
            have hfin : (⟨k - 2 - 2 * r', by omega⟩ : Fin (2 * d + 1)) =
                ⟨k - 2 * (r' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have h1 : Pi.single (⟨k - 2 * (r' + 1), by omega⟩ : Fin (2 * d + 1))
                (degCast K (V := V) hfin (c r' • ys r' (by omega))) =
                c r' • Pi.single (⟨k - 2 - 2 * r', by omega⟩ : Fin (2 * d + 1))
                  (ys r' hr') := by
              rw [pi_single_degCast, Pi.single_smul]
            rw [h1, map_smul, hLr]
          · have hr'' : ¬ 2 * (r' + 1) ≤ k := by omega
            rw [dif_neg hr', dif_neg hr'', map_zero]
        rw [← hLw_sum, hx0_eq, add_sub_cancel]

private lemma highest_weight_decomp {L Λ : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hΛ : HasDegreeNegTwo Λ)
    (hcomm : L * Λ - Λ * L = gradingOp K d V) :
    ∀ (k : ℕ) (hk : k ≤ d) (w : V ⟨2 * d - k, by omega⟩),
      ∃ (zs : ∀ (r : ℕ) (hr : 2 * r ≤ k), V ⟨2 * d - k + 2 * r, by omega⟩),
        (∀ r hr, L (Pi.single ⟨2 * d - k + 2 * r, by omega⟩ (zs r hr)) = 0) ∧
        Pi.single ⟨2 * d - k, by omega⟩ w =
          ∑ r ∈ Finset.range (k / 2 + 1),
            if hr : 2 * r ≤ k then
              (Λ ^ r) (Pi.single ⟨2 * d - k + 2 * r, by omega⟩ (zs r hr))
            else 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk w
    by_cases hk2 : k < 2
    · refine ⟨fun r hr => degCast K (V := V) (Fin.ext (by dsimp; omega)) w, ?_, ?_⟩
      · intro r hr
        funext i
        apply hL ⟨2 * d - k + 2 * r, by omega⟩ _ i
        have := i.2
        dsimp; omega
      · have hrange : k / 2 + 1 = 1 := by omega
        rw [hrange, Finset.sum_range_one]
        simp only [Nat.zero_le, Nat.mul_zero, dite_true, pow_zero, Module.End.one_apply]
        rfl
    · set u : V ⟨2 * d - (k - 2), by omega⟩ :=
        L (Pi.single ⟨2 * d - k, by omega⟩ w) ⟨2 * d - (k - 2), by omega⟩
      have hLw : L (Pi.single ⟨2 * d - k, by omega⟩ w) =
          Pi.single ⟨2 * d - (k - 2), by omega⟩ u := by
        have h1 := posTwo_apply_single_eq hL ⟨2 * d - k, by omega⟩ w (by dsimp; omega)
        have hfin : (⟨(⟨2 * d - k, by omega⟩ : Fin (2 * d + 1)).1 + 2, by dsimp; omega⟩ :
            Fin (2 * d + 1)) = ⟨2 * d - (k - 2), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at h1
        exact h1
      obtain ⟨ys, hys_high, hys_sum⟩ := ih (k - 2) (by omega) (by omega) u
      let c : ℕ → K := fun r =>
        ((((r + 1 : ℤ) * (((2 * d - (k - 2) + 2 * r : ℕ) : ℤ) - (r : ℤ) - (d : ℤ)) : ℤ) : K))⁻¹
      let v : GrSpace d V :=
        ∑ r ∈ Finset.range ((k - 2) / 2 + 1),
          if hr : 2 * r ≤ k - 2 then
            c r • (Λ ^ r) (Pi.single ⟨2 * d - (k - 2) + 2 * r, by omega⟩ (ys r hr))
          else 0
      have hLΛv : L (Λ v) = L (Pi.single ⟨2 * d - k, by omega⟩ w) := by
        rw [hLw, hys_sum, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        split_ifs with hr
        · rw [map_smul, map_smul]
          have hΛr : Λ ((Λ ^ r) (Pi.single ⟨2 * d - (k - 2) + 2 * r, by omega⟩ (ys r hr))) =
              (Λ ^ (r + 1)) (Pi.single ⟨2 * d - (k - 2) + 2 * r, by omega⟩ (ys r hr)) := by
            rw [pow_succ', Module.End.mul_apply]
          rw [hΛr, pos_pow_neg_of_highest hΛ hcomm (hys_high r hr) r, smul_smul]
          have hne : ((((r + 1 : ℤ) * (((2 * d - (k - 2) + 2 * r : ℕ) : ℤ) - (r : ℤ) - (d : ℤ)) : ℤ) : K)) ≠ 0 := by
            have hpos : (0 : ℤ) < (r + 1 : ℤ) * (((2 * d - (k - 2) + 2 * r : ℕ) : ℤ) - (r : ℤ) - (d : ℤ)) :=
              mul_pos (by omega) (by omega)
            exact Int.cast_ne_zero.mpr (ne_of_gt hpos)
          have hceq : ((((r + 1 : ℤ) * (((2 * d - (k - 2) + 2 * r : ℕ) : ℤ) - (r : ℤ) - (d : ℤ)) : ℤ) : K)) =
              (((r + 1 : ℤ) * (((2 * d - (k - 2) : ℕ) : ℤ) + 2 * (r : ℤ) - (r : ℤ) - (d : ℤ)) : ℤ) : K) := by
            push_cast; ring
          dsimp [c]
          rw [← hceq, inv_mul_cancel₀ hne, one_smul]
        · simp
      have hΛv_supp : Λ v = Pi.single ⟨2 * d - k, by omega⟩ (Λ v ⟨2 * d - k, by omega⟩) := by
        apply eq_single_of_support
        intro i hi
        rw [map_sum, Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro r _
        split_ifs with hr
        · rw [map_smul, Pi.smul_apply]
          have hΛr : Λ ((Λ ^ r) (Pi.single ⟨2 * d - (k - 2) + 2 * r, by omega⟩ (ys r hr))) =
              (Λ ^ (r + 1)) (Pi.single ⟨2 * d - (k - 2) + 2 * r, by omega⟩ (ys r hr)) := by
            rw [pow_succ', Module.End.mul_apply]
          rw [hΛr, pow_negTwo_apply_single_ne hΛ (r + 1) ⟨2 * d - (k - 2) + 2 * r, by omega⟩ _ i
                (by intro heq; apply hi; exact Fin.ext (by dsimp at heq ⊢; omega)), smul_zero]
        · rw [map_zero, Pi.zero_apply]
      have h2dklt : 2 * d - k < 2 * d + 1 := by omega
      let z0 : V ⟨2 * d - k, h2dklt⟩ := w - Λ v ⟨2 * d - k, h2dklt⟩
      have hz0_eq : Pi.single ⟨2 * d - k, by omega⟩ z0 = Pi.single ⟨2 * d - k, by omega⟩ w - Λ v := by
        dsimp only [z0]
        rw [Pi.single_sub, ← hΛv_supp]
      have hz0_high : L (Pi.single ⟨2 * d - k, by omega⟩ z0) = 0 := by
        rw [hz0_eq, map_sub, hLΛv, sub_self]
      refine ⟨fun r hr =>
        match r with
        | 0 => z0
        | r' + 1 =>
            degCast K (V := V) (Fin.ext (by dsimp; omega)) (c r' • ys r' (by omega)), ?_, ?_⟩
      · intro r hr
        cases r with
        | zero => exact hz0_high
        | succ r' =>
            have hfin : (⟨2 * d - (k - 2) + 2 * r', by omega⟩ : Fin (2 * d + 1)) =
                ⟨2 * d - k + 2 * (r' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have h1 : Pi.single (⟨2 * d - k + 2 * (r' + 1), by omega⟩ : Fin (2 * d + 1))
                (degCast K (V := V) hfin (c r' • ys r' (by omega))) =
                c r' • Pi.single (⟨2 * d - (k - 2) + 2 * r', by omega⟩ : Fin (2 * d + 1))
                  (ys r' (by omega)) := by
              rw [pi_single_degCast, Pi.single_smul]
            rw [h1, map_smul, hys_high r' (by omega), smul_zero]
      · have hsplit : k / 2 + 1 = ((k - 2) / 2 + 1) + 1 := by omega
        rw [hsplit, Finset.sum_range_succ']
        simp only [Nat.zero_le, Nat.mul_zero, dite_true, pow_zero, Module.End.one_apply]
        have hΛv_sum : Λ v = ∑ r' ∈ Finset.range ((k - 2) / 2 + 1),
            if hr' : 2 * (r' + 1) ≤ k then
              (Λ ^ (r' + 1)) (Pi.single ⟨2 * d - k + 2 * (r' + 1), by omega⟩
                (degCast K (V := V) (Fin.ext (by dsimp; omega)) (c r' • ys r' (by omega))))
            else 0 := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro r' _
          by_cases hr' : 2 * r' ≤ k - 2
          · have hr'' : 2 * (r' + 1) ≤ k := by omega
            rw [dif_pos hr', dif_pos hr'', map_smul]
            have hΛr : Λ ((Λ ^ r') (Pi.single ⟨2 * d - (k - 2) + 2 * r', by omega⟩ (ys r' hr'))) =
                (Λ ^ (r' + 1)) (Pi.single ⟨2 * d - (k - 2) + 2 * r', by omega⟩ (ys r' hr')) := by
              rw [pow_succ', Module.End.mul_apply]
            have hfin : (⟨2 * d - (k - 2) + 2 * r', by omega⟩ : Fin (2 * d + 1)) =
                ⟨2 * d - k + 2 * (r' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have h1 : Pi.single (⟨2 * d - k + 2 * (r' + 1), by omega⟩ : Fin (2 * d + 1))
                (degCast K (V := V) hfin (c r' • ys r' (by omega))) =
                c r' • Pi.single (⟨2 * d - (k - 2) + 2 * r', by omega⟩ : Fin (2 * d + 1))
                  (ys r' hr') := by
              rw [pi_single_degCast, Pi.single_smul]
            rw [h1, map_smul, hΛr]
          · have hr'' : ¬ 2 * (r' + 1) ≤ k := by omega
            rw [dif_neg hr', dif_neg hr'', map_zero]
        rw [← hΛv_sum]
        change Pi.single ⟨2 * d - k, h2dklt⟩ w = Λ v + Pi.single ⟨2 * d - k, h2dklt⟩ z0
        rw [hz0_eq, add_sub_cancel]

/-- Algebraic converse of Hard Lefschetz: any graded space with `HasDegreePosTwo L`,
`HasDegreeNegTwo Λ`, and `[L, Λ] = gradingOp` satisfies `IsHardLefschetz L`. -/
private theorem isHardLefschetz_of_sl2 {L Λ : Module.End K (GrSpace d V)}
    (hL : HasDegreePosTwo L) (hΛ : HasDegreeNegTwo Λ)
    (hcomm : L * Λ - Λ * L = gradingOp K d V) :
    IsHardLefschetz L := by
  intro k hk
  constructor
  · -- Injectivity
    intro v₁ v₂ heq
    dsimp at heq
    have hdiff : (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ (v₁ - v₂)) = 0 := by
      have h1 : (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ (v₁ - v₂)) ⟨2 * d - k, by omega⟩ = 0 := by
        rw [Pi.single_sub, map_sub, Pi.sub_apply, heq, sub_self]
      have hj : k + 2 * (d - k) < 2 * d + 1 := by omega
      have h2 := pow_posTwo_apply_single_eq hL (d - k) ⟨k, by omega⟩ (v₁ - v₂) hj
      have hfin : (⟨k + 2 * (d - k), hj⟩ : Fin (2 * d + 1)) = ⟨2 * d - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at h2
      rw [h2, h1, Pi.single_zero]
    obtain ⟨xs, hxs_low, hxs_sum⟩ := lowest_weight_decomp hL hΛ hcomm k hk (v₁ - v₂)
    have hall : ∀ R : ℕ, R ≤ k / 2 + 1 →
        (∑ r ∈ Finset.range R,
          if hr : 2 * r ≤ k then
            (L ^ (d - k + r)) (Pi.single ⟨k - 2 * r, by omega⟩ (xs r hr))
          else 0) = 0 →
        ∀ r, r < R → ∀ hr : 2 * r ≤ k,
          Pi.single (⟨k - 2 * r, by omega⟩ : Fin (2 * d + 1)) (xs r hr) = 0 := by
      intro R
      induction R with
      | zero => intro _ _ r hr; omega
      | succ R ih =>
        intro hR hsum
        by_cases h2R : 2 * R ≤ k
        · have htop : (Λ ^ (d - k + R))
              (∑ r ∈ Finset.range (R + 1),
                if hr : 2 * r ≤ k then
                  (L ^ (d - k + r)) (Pi.single ⟨k - 2 * r, by omega⟩ (xs r hr))
                else 0) = 0 := by
            rw [hsum, map_zero]
          rw [map_sum, Finset.sum_range_succ, dif_pos h2R] at htop
          have hlt_zero : (∑ r ∈ Finset.range R,
              (Λ ^ (d - k + R)) (if hr : 2 * r ≤ k then
                (L ^ (d - k + r)) (Pi.single ⟨k - 2 * r, by omega⟩ (xs r hr))
              else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro r hr_mem
            have hrlt : r < R := Finset.mem_range.mp hr_mem
            split_ifs with hr
            · exact pow_neg_pow_pos_of_lowest_gt hL hcomm (hxs_low r hr) (d - k + r)
                (d - k + R) (by omega)
            · rw [map_zero]
          rw [hlt_zero, zero_add] at htop
          obtain ⟨c, hc, hce⟩ := pow_neg_pow_pos_of_lowest_eq hL hcomm (hxs_low R h2R)
            (d - k + R) (by dsimp; omega)
          rw [hce] at htop
          have hxR : Pi.single (⟨k - 2 * R, by omega⟩ : Fin (2 * d + 1)) (xs R h2R) = 0 :=
            (smul_eq_zero.mp htop).resolve_left hc
          have hsum' : (∑ r ∈ Finset.range R,
              if hr : 2 * r ≤ k then
                (L ^ (d - k + r)) (Pi.single ⟨k - 2 * r, by omega⟩ (xs r hr))
              else 0) = 0 := by
            rw [Finset.sum_range_succ, dif_pos h2R, hxR, map_zero, add_zero] at hsum
            exact hsum
          intro r hrlt hr
          by_cases heqR : r = R
          · subst heqR; exact hxR
          · exact ih (by omega) hsum' r (by omega) hr
        · have hsum' : (∑ r ∈ Finset.range R,
              if hr : 2 * r ≤ k then
                (L ^ (d - k + r)) (Pi.single ⟨k - 2 * r, by omega⟩ (xs r hr))
              else 0) = 0 := by
            rw [Finset.sum_range_succ, dif_neg h2R, add_zero] at hsum
            exact hsum
          intro r hrlt hr
          have : r < R := by omega
          exact ih (by omega) hsum' r this hr
    have hsum0 : (∑ r ∈ Finset.range (k / 2 + 1),
        if hr : 2 * r ≤ k then
          (L ^ (d - k + r)) (Pi.single ⟨k - 2 * r, by omega⟩ (xs r hr))
        else 0) = 0 := by
      rw [hxs_sum, map_sum] at hdiff
      refine Eq.trans ?_ hdiff
      apply Finset.sum_congr rfl
      intro r _
      split_ifs with hr
      · rw [← Module.End.mul_apply, ← pow_add]
      · exact (map_zero _).symm
    have hzero : Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1)) (v₁ - v₂) = 0 := by
      rw [hxs_sum]
      apply Finset.sum_eq_zero
      intro r hr_mem
      split_ifs with hr
      · rw [hall (k / 2 + 1) le_rfl hsum0 r (Finset.mem_range.mp hr_mem) hr, map_zero]
      · rfl
    have hv0 : v₁ - v₂ = 0 := by
      have := congrFun hzero ⟨k, by omega⟩
      simpa using this
    exact sub_eq_zero.mp hv0
  · -- Surjectivity
    intro w
    obtain ⟨zs, hzs_high, hzs_sum⟩ := highest_weight_decomp hL hΛ hcomm k hk w
    have hpre : ∀ (r : ℕ) (hr : 2 * r ≤ k),
        ∃ u : V ⟨k, by omega⟩,
          (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ u) =
            (Λ ^ r) (Pi.single ⟨2 * d - k + 2 * r, by omega⟩ (zs r hr)) := by
      intro r hr
      obtain ⟨c, hc, hce⟩ := pow_pos_pow_neg_of_highest hΛ hcomm (hzs_high r hr)
        (d - k + r) r (by dsimp; omega)
      let a : GrSpace d V :=
        c⁻¹ • (L ^ r) ((Λ ^ (r + (d - k + r)))
          (Pi.single ⟨2 * d - k + 2 * r, by omega⟩ (zs r hr)))
      have ha_supp : a = Pi.single ⟨k, by omega⟩ (a ⟨k, by omega⟩) := by
        apply eq_single_of_support
        intro i hi
        simp only [a, Pi.smul_apply]
        have hΛ_eq := pow_negTwo_apply_single_eq hΛ (r + (d - k + r))
          ⟨2 * d - k + 2 * r, by omega⟩ (zs r hr) (by dsimp; omega)
        rw [hΛ_eq, pow_posTwo_apply_single_ne hL r _ _ i
              (by intro heq; apply hi; exact Fin.ext (by dsimp at heq ⊢; omega)), smul_zero]
      refine ⟨a ⟨k, by omega⟩, ?_⟩
      rw [← ha_supp]
      dsimp only [a]
      rw [map_smul, ← Module.End.mul_apply, ← pow_add, hce, smul_smul, inv_mul_cancel₀ hc,
          one_smul]
    choose us hus using hpre
    refine ⟨∑ r ∈ Finset.range (k / 2 + 1), if hr : 2 * r ≤ k then us r hr else 0, ?_⟩
    have hsingle_sum : Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1))
        (∑ r ∈ Finset.range (k / 2 + 1), if hr : 2 * r ≤ k then us r hr else 0) =
        ∑ r ∈ Finset.range (k / 2 + 1),
          Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1)) (if hr : 2 * r ≤ k then us r hr else 0) :=
      map_sum (LinearMap.single K V ⟨k, by omega⟩) _ _
    have htotal : (L ^ (d - k)) (Pi.single ⟨k, by omega⟩
        (∑ r ∈ Finset.range (k / 2 + 1), if hr : 2 * r ≤ k then us r hr else 0)) =
        Pi.single ⟨2 * d - k, by omega⟩ w := by
      rw [hzs_sum, hsingle_sum, map_sum]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs with hr
      · exact hus r hr
      · rw [Pi.single_zero, map_zero]
    have := congrFun htotal ⟨2 * d - k, by omega⟩
    simpa using this

end Sl2ImpliesHardLefschetz

/-! ## Section 4: Principal `sl_2` on `∧^k K^m` and Gross's theorem for `Gr(k, m)` -/

section MinusculeGrassmannian

variable {K : Type u} [CommRing K]

private def weightF (m i : ℕ) : ℕ := i * (m - i)

private lemma weightF_diff_int {m i : ℕ} (hi : i < m) :
    ((weightF m i : ℕ) : ℤ) - ((weightF m (i + 1) : ℕ) : ℤ) =
      2 * (i : ℤ) - ((m : ℤ) - 1) := by
  simp only [weightF]
  have h1 : ((m - i : ℕ) : ℤ) = (m : ℤ) - (i : ℤ) := by omega
  have h2 : ((m - (i + 1) : ℕ) : ℤ) = (m : ℤ) - (i : ℤ) - 1 := by omega
  push_cast [h1, h2]
  ring

private lemma step_up_unique {m : ℕ} {I J : Finset (Fin m)}
    {i₁ i₂ : Fin m} {h₁ : i₁.1 + 1 < m} {h₂ : i₂.1 + 1 < m}
    (hi₁ : i₁ ∈ I)
    (hJ₁ : J = insert ⟨i₁.1 + 1, h₁⟩ (I.erase i₁))
    (hJ₂ : J = insert ⟨i₂.1 + 1, h₂⟩ (I.erase i₂)) : i₁ = i₂ := by
  by_contra hne
  have hmem : i₁ ∈ J := by
    rw [hJ₂]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hi₁⟩)
  rw [hJ₁] at hmem
  rcases Finset.mem_insert.mp hmem with heq | hmem'
  · have : i₁.1 = i₁.1 + 1 := congrArg Fin.val heq
    omega
  · exact (Finset.mem_erase.mp hmem').1 rfl

private lemma step_down_unique {m : ℕ} {I J : Finset (Fin m)}
    {i₁ i₂ : Fin m} {h₁ : 0 < i₁.1} {h₂ : 0 < i₂.1}
    (hi₁ : i₁ ∈ I)
    (hJ₁ : J = insert ⟨i₁.1 - 1, by omega⟩ (I.erase i₁))
    (hJ₂ : J = insert ⟨i₂.1 - 1, by omega⟩ (I.erase i₂)) : i₁ = i₂ := by
  by_contra hne
  have hmem : i₁ ∈ J := by
    rw [hJ₂]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hi₁⟩)
  rw [hJ₁] at hmem
  rcases Finset.mem_insert.mp hmem with heq | hmem'
  · have : i₁.1 = i₁.1 - 1 := congrArg Fin.val heq
    omega
  · exact (Finset.mem_erase.mp hmem').1 rfl

private lemma card_step_up {m k : ℕ} (I : KSubset m k) (i : Fin m) (hi : i.1 + 1 < m)
    (hmem : i ∈ I.1) (hnot : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1) :
    (insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)).card = k := by
  rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hmem, I.2]
  · have hpos : 0 < I.1.card := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · intro h
    exact hnot (Finset.mem_of_mem_erase h)

private lemma card_step_down {m k : ℕ} (I : KSubset m k) (i : Fin m) (hi : 0 < i.1)
    (hmem : i ∈ I.1) (hnot : (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1) :
    (insert (⟨i.1 - 1, by omega⟩ : Fin m) (I.1.erase i)).card = k := by
  rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hmem, I.2]
  · have hpos : 0 < I.1.card := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · intro h
    exact hnot (Finset.mem_of_mem_erase h)

/-- Explicit action of `principalE` summed over all `j : Fin m`. -/
private lemma principalE_apply (m k : ℕ) (v : MinusculeSpace K m k) (J : KSubset m k) :
    principalE K m k v J =
      ∑ j : Fin m,
        if hmem : j ∈ J.1 then
          if hj : 0 < j.1 then
            if hnot : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then
              v ⟨insert ⟨j.1 - 1, by omega⟩ (J.1.erase j), card_step_down J j hj hmem hnot⟩
            else 0
          else 0
        else 0 := by
  change ∑ I : KSubset m k, pieriMatrix K m k I J * v I = _
  have hterm : ∀ I : KSubset m k,
      pieriMatrix K m k I J * v I =
        ∑ j : Fin m,
          if hmem : j ∈ J.1 then
            if hj : 0 < j.1 then
              if hnot : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then
                if I.1 = insert ⟨j.1 - 1, by omega⟩ (J.1.erase j) then v I else 0
              else 0
            else 0
          else 0 := by
    intro I
    unfold pieriMatrix
    by_cases hex : ∃ (i : Fin m) (hi : i.1 + 1 < m),
        i ∈ I.1 ∧ (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 ∧
        J.1 = insert ⟨i.1 + 1, hi⟩ (I.1.erase i)
    · rw [if_pos hex, one_mul]
      rcases hex with ⟨i, hi, himem, hinot, hJeq⟩
      let j₀ : Fin m := ⟨i.1 + 1, hi⟩
      have hj₀_mem : j₀ ∈ J.1 := by rw [hJeq]; exact Finset.mem_insert_self j₀ _
      have hj₀_pos : 0 < j₀.1 := by dsimp [j₀]; omega
      have hj₀_pred : (⟨j₀.1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [j₀])
      have hj₀_not : (⟨j₀.1 - 1, by omega⟩ : Fin m) ∉ J.1 := by
        rw [hj₀_pred, hJeq]
        intro h
        rcases Finset.mem_insert.mp h with heq | h'
        · have : i.1 = i.1 + 1 := congrArg Fin.val heq; omega
        · exact (Finset.mem_erase.mp h').1 rfl
      have hIeq : I.1 = insert ⟨j₀.1 - 1, by omega⟩ (J.1.erase j₀) := by
        rw [hj₀_pred, hJeq, Finset.erase_insert]
        · exact (Finset.insert_erase himem).symm
        · intro h; exact hinot (Finset.mem_of_mem_erase h)
      symm
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀_mem, hj₀_pos, hj₀_not, hIeq]
      · intro j _ hjne
        by_cases hjmem : j ∈ J.1
        · rw [dif_pos hjmem]
          by_cases hjp : 0 < j.1
          · rw [dif_pos hjp]
            by_cases hjn : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1
            · rw [dif_pos hjn]
              rw [if_neg]
              intro hI'
              exact hjne (step_down_unique (h₁ := hj₀_pos) (h₂ := hjp) hj₀_mem hIeq hI').symm
            · rw [dif_neg hjn]
          · rw [dif_neg hjp]
        · rw [dif_neg hjmem]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · rw [if_neg hex, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro j _
      by_cases hjmem : j ∈ J.1
      · rw [dif_pos hjmem]
        by_cases hjp : 0 < j.1
        · rw [dif_pos hjp]
          by_cases hjn : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1
          · rw [dif_pos hjn]
            rw [if_neg]
            intro hI'
            apply hex
            let i₀ : Fin m := ⟨j.1 - 1, by omega⟩
            have hi₀_lt : i₀.1 + 1 < m := by dsimp [i₀]; omega
            have hi₀_succ : (⟨i₀.1 + 1, hi₀_lt⟩ : Fin m) = j := Fin.ext (by dsimp [i₀]; omega)
            refine ⟨i₀, hi₀_lt, ?_, ?_, ?_⟩
            · rw [hI']; exact Finset.mem_insert_self i₀ _
            · rw [hi₀_succ, hI']
              intro h
              rcases Finset.mem_insert.mp h with heq | h'
              · have : j.1 = j.1 - 1 := congrArg Fin.val heq; omega
              · exact (Finset.mem_erase.mp h').1 rfl
            · rw [hi₀_succ, hI', Finset.erase_insert]
              · exact (Finset.insert_erase hjmem).symm
              · intro h; exact hjn (Finset.mem_of_mem_erase h)
          · rw [dif_neg hjn]
        · rw [dif_neg hjp]
      · rw [dif_neg hjmem]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjmem : j ∈ J.1
  · by_cases hjp : 0 < j.1
    · by_cases hjn : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1
      · simp only [dif_pos hjmem, dif_pos hjp, dif_pos hjn]
        let I₀ : KSubset m k := ⟨insert ⟨j.1 - 1, by omega⟩ (J.1.erase j),
          card_step_down J j hjp hjmem hjn⟩
        rw [Finset.sum_eq_single I₀]
        · simp [I₀]
        · intro I _ hIne
          rw [if_neg]
          intro h; exact hIne (Subtype.ext h)
        · intro h; exact absurd (Finset.mem_univ I₀) h
      · simp [hjmem, hjp, hjn]
    · simp [hjmem, hjp]
  · simp [hjmem]

/-- Explicit action of `principalF` summed over all `j : Fin m`. -/
private lemma principalF_apply (m k : ℕ) (v : MinusculeSpace K m k) (J : KSubset m k) :
    principalF K m k v J =
      ∑ j : Fin m,
        if hmem : j ∈ J.1 then
          if hj : j.1 + 1 < m then
            if hnot : (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1 then
              ((weightF m (j.1 + 1) : ℕ) : K) *
                v ⟨insert ⟨j.1 + 1, hj⟩ (J.1.erase j), card_step_up J j hj hmem hnot⟩
            else 0
          else 0
        else 0 := by
  change ∑ I : KSubset m k, principalFMatrix K m k I J * v I = _
  have hterm : ∀ I : KSubset m k,
      principalFMatrix K m k I J * v I =
        ∑ j : Fin m,
          if hmem : j ∈ J.1 then
            if hj : j.1 + 1 < m then
              if hnot : (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1 then
                if I.1 = insert ⟨j.1 + 1, hj⟩ (J.1.erase j) then
                  ((weightF m (j.1 + 1) : ℕ) : K) * v I
                else 0
              else 0
            else 0
          else 0 := by
    intro I
    unfold principalFMatrix
    rw [Finset.sum_mul]
    by_cases hex : ∃ (i : Fin m) (hi : 0 < i.1),
        i ∈ I.1 ∧ (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
        J.1 = insert ⟨i.1 - 1, by omega⟩ (I.1.erase i)
    · rcases hex with ⟨i₀, hi₀, hi₀mem, hi₀not, hJeq⟩
      have hLHS : (∑ i ∈ I.1,
          (if hi : 0 < i.1 then
            if (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
                J.1 = insert ⟨i.1 - 1, by omega⟩ (I.1.erase i)
            then ((i.1 * (m - i.1) : ℕ) : K) else 0
          else 0) * v I) = ((weightF m i₀.1 : ℕ) : K) * v I := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀, hi₀not, hJeq, weightF]
        · intro i himem hine
          by_cases hip : 0 < i.1
          · rw [dif_pos hip]
            by_cases hcond : (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
                J.1 = insert ⟨i.1 - 1, by omega⟩ (I.1.erase i)
            · exfalso
              exact hine (step_down_unique (h₁ := hip) (h₂ := hi₀) himem hcond.2 hJeq)
            · simp [hcond]
          · simp [hip]
        · intro h; exact absurd hi₀mem h
      let j₀ : Fin m := ⟨i₀.1 - 1, by omega⟩
      have hj₀mem : j₀ ∈ J.1 := by rw [hJeq]; exact Finset.mem_insert_self j₀ _
      have hj₀lt : j₀.1 + 1 < m := by dsimp [j₀]; omega
      have hj₀succ : (⟨j₀.1 + 1, hj₀lt⟩ : Fin m) = i₀ := Fin.ext (by dsimp [j₀]; omega)
      have hj₀not : (⟨j₀.1 + 1, hj₀lt⟩ : Fin m) ∉ J.1 := by
        rw [hj₀succ, hJeq]
        intro h
        rcases Finset.mem_insert.mp h with heq | h'
        · have : i₀.1 = i₀.1 - 1 := congrArg Fin.val heq; omega
        · exact (Finset.mem_erase.mp h').1 rfl
      have hIeq : I.1 = insert ⟨j₀.1 + 1, hj₀lt⟩ (J.1.erase j₀) := by
        rw [hj₀succ, hJeq, Finset.erase_insert]
        · exact (Finset.insert_erase hi₀mem).symm
        · intro h; exact hi₀not (Finset.mem_of_mem_erase h)
      have hRHS : (∑ j : Fin m,
          if hmem : j ∈ J.1 then
            if hj : j.1 + 1 < m then
              if hnot : (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1 then
                if I.1 = insert ⟨j.1 + 1, hj⟩ (J.1.erase j) then
                  ((weightF m (j.1 + 1) : ℕ) : K) * v I
                else 0
              else 0
            else 0
          else 0) = ((weightF m i₀.1 : ℕ) : K) * v I := by
        rw [Finset.sum_eq_single j₀]
        · have hw : j₀.1 + 1 = i₀.1 := by dsimp [j₀]; omega
          rw [dif_pos hj₀mem, dif_pos hj₀lt, dif_pos hj₀not, if_pos hIeq, hw]
        · intro j _ hjne
          by_cases hjmem : j ∈ J.1
          · rw [dif_pos hjmem]
            by_cases hjl : j.1 + 1 < m
            · rw [dif_pos hjl]
              by_cases hjn : (⟨j.1 + 1, hjl⟩ : Fin m) ∉ J.1
              · rw [dif_pos hjn]
                rw [if_neg]
                intro hI'
                exact hjne (step_up_unique hj₀mem hIeq hI').symm
              · rw [dif_neg hjn]
            · rw [dif_neg hjl]
          · rw [dif_neg hjmem]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hLHS, hRHS]
    · have hLHS : (∑ i ∈ I.1,
          (if hi : 0 < i.1 then
            if (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
                J.1 = insert ⟨i.1 - 1, by omega⟩ (I.1.erase i)
            then ((i.1 * (m - i.1) : ℕ) : K) else 0
          else 0) * v I) = 0 := by
        apply Finset.sum_eq_zero
        intro i himem
        by_cases hip : 0 < i.1
        · rw [dif_pos hip]
          by_cases hcond : (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
              J.1 = insert ⟨i.1 - 1, by omega⟩ (I.1.erase i)
          · exact absurd ⟨i, hip, himem, hcond.1, hcond.2⟩ hex
          · simp [hcond]
        · simp [hip]
      have hRHS : (∑ j : Fin m,
          if hmem : j ∈ J.1 then
            if hj : j.1 + 1 < m then
              if hnot : (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1 then
                if I.1 = insert ⟨j.1 + 1, hj⟩ (J.1.erase j) then
                  ((weightF m (j.1 + 1) : ℕ) : K) * v I
                else 0
              else 0
            else 0
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_cases hjmem : j ∈ J.1
        · rw [dif_pos hjmem]
          by_cases hjl : j.1 + 1 < m
          · rw [dif_pos hjl]
            by_cases hjn : (⟨j.1 + 1, hjl⟩ : Fin m) ∉ J.1
            · rw [dif_pos hjn]
              rw [if_neg]
              intro hI'
              apply hex
              let i₀ : Fin m := ⟨j.1 + 1, hjl⟩
              have hi₀_pos : 0 < i₀.1 := by dsimp [i₀]; omega
              have hi₀_pred : (⟨i₀.1 - 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp [i₀])
              refine ⟨i₀, hi₀_pos, ?_, ?_, ?_⟩
              · rw [hI']; exact Finset.mem_insert_self i₀ _
              · rw [hi₀_pred, hI']
                intro h
                rcases Finset.mem_insert.mp h with heq | h'
                · have : j.1 = j.1 + 1 := congrArg Fin.val heq; omega
                · exact (Finset.mem_erase.mp h').1 rfl
              · rw [hi₀_pred, hI', Finset.erase_insert]
                · exact (Finset.insert_erase hjmem).symm
                · intro h; exact hjn (Finset.mem_of_mem_erase h)
            · rw [dif_neg hjn]
          · rw [dif_neg hjl]
        · rw [dif_neg hjmem]
      rw [hLHS, hRHS]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjmem : j ∈ J.1
  · by_cases hjl : j.1 + 1 < m
    · by_cases hjn : (⟨j.1 + 1, hjl⟩ : Fin m) ∉ J.1
      · simp only [dif_pos hjmem, dif_pos hjl, dif_pos hjn]
        let I₀ : KSubset m k := ⟨insert ⟨j.1 + 1, hjl⟩ (J.1.erase j),
          card_step_up J j hjl hjmem hjn⟩
        rw [Finset.sum_eq_single I₀]
        · simp [I₀]
        · intro I _ hIne
          rw [if_neg]
          intro h; exact hIne (Subtype.ext h)
        · intro h; exact absurd (Finset.mem_univ I₀) h
      · simp [hjmem, hjl, hjn]
    · simp [hjmem, hjl]
  · simp [hjmem]

private lemma principalHWeight_step_down {m k : ℕ} (J : KSubset m k) (j : Fin m)
    (hj : 0 < j.1) (hmem : j ∈ J.1) (hnot : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1) :
    principalHWeight ⟨insert ⟨j.1 - 1, by omega⟩ (J.1.erase j),
      card_step_down J j hj hmem hnot⟩ = principalHWeight J - 2 := by
  unfold principalHWeight
  have hnot' : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1.erase j :=
    fun h => hnot (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hnot', ← Finset.add_sum_erase _ _ hmem]
  have hsub : ((j.1 - 1 : ℕ) : ℤ) = (j.1 : ℤ) - 1 := by omega
  dsimp
  rw [hsub]
  ring

private lemma principalHWeight_step_up {m k : ℕ} (J : KSubset m k) (j : Fin m)
    (hj : j.1 + 1 < m) (hmem : j ∈ J.1) (hnot : (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1) :
    principalHWeight ⟨insert ⟨j.1 + 1, hj⟩ (J.1.erase j),
      card_step_up J j hj hmem hnot⟩ = principalHWeight J + 2 := by
  unfold principalHWeight
  have hnot' : (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1.erase j :=
    fun h => hnot (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hnot', ← Finset.add_sum_erase _ _ hmem]
  dsimp
  ring

private lemma principal_comm_HE (m k : ℕ) :
    principalH K m k * principalE K m k - principalE K m k * principalH K m k =
      (2 : K) • principalE K m k := by
  apply LinearMap.ext; intro v; funext J
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  change (principalHWeight J : K) * principalE K m k v J -
      principalE K m k (principalH K m k v) J = 2 * principalE K m k v J
  rw [principalE_apply, principalE_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjmem : j ∈ J.1
  · rw [dif_pos hjmem, dif_pos hjmem]
    by_cases hjp : 0 < j.1
    · rw [dif_pos hjp, dif_pos hjp]
      by_cases hjn : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1
      · rw [dif_pos hjn, dif_pos hjn]
        change (principalHWeight J : K) * v _ -
            (principalHWeight _ : K) * v _ = 2 * v _
        rw [principalHWeight_step_down J j hjp hjmem hjn]
        push_cast
        ring
      · simp [hjn]
    · simp [hjp]
  · simp [hjmem]

private lemma principal_comm_HF (m k : ℕ) :
    principalH K m k * principalF K m k - principalF K m k * principalH K m k =
      (-2 : K) • principalF K m k := by
  apply LinearMap.ext; intro v; funext J
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  change (principalHWeight J : K) * principalF K m k v J -
      principalF K m k (principalH K m k v) J = (-2) * principalF K m k v J
  rw [principalF_apply, principalF_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjmem : j ∈ J.1
  · rw [dif_pos hjmem, dif_pos hjmem]
    by_cases hjl : j.1 + 1 < m
    · rw [dif_pos hjl, dif_pos hjl]
      by_cases hjn : (⟨j.1 + 1, hjl⟩ : Fin m) ∉ J.1
      · rw [dif_pos hjn, dif_pos hjn]
        change (principalHWeight J : K) * (_ * v _) -
            _ * ((principalHWeight _ : K) * v _) = (-2) * (_ * v _)
        rw [principalHWeight_step_up J j hjl hjmem hjn]
        push_cast
        ring
      · simp [hjn]
    · simp [hjl]
  · simp [hjmem]

private lemma principal_diag_identity (m k : ℕ) (J : KSubset m k) :
    (∑ j : Fin m,
      if j ∈ J.1 then
        if hj : 0 < j.1 then
          if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then ((weightF m j.1 : ℕ) : K) else 0
        else 0
      else 0) -
    (∑ j : Fin m,
      if j ∈ J.1 then
        if hj : j.1 + 1 < m then
          if (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1 then ((weightF m (j.1 + 1) : ℕ) : K) else 0
        else 0
      else 0) = (principalHWeight J : K) := by
  have hto1 : (∑ j : Fin m,
      if j ∈ J.1 then
        if hj : 0 < j.1 then
          if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then ((weightF m j.1 : ℕ) : K) else 0
        else 0
      else 0) =
    ∑ j ∈ J.1,
      if hj : 0 < j.1 then
        if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then ((weightF m j.1 : ℕ) : K) else 0
      else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext j; simp
  have hto2 : (∑ j : Fin m,
      if j ∈ J.1 then
        if hj : j.1 + 1 < m then
          if (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1 then ((weightF m (j.1 + 1) : ℕ) : K) else 0
        else 0
      else 0) =
    ∑ j ∈ J.1,
      if hj : j.1 + 1 < m then
        if (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1 then ((weightF m (j.1 + 1) : ℕ) : K) else 0
      else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext j; simp
  rw [hto1, hto2]
  have h1 : (∑ j ∈ J.1,
      if hj : 0 < j.1 then
        if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then ((weightF m j.1 : ℕ) : K) else 0
      else 0) +
    (∑ j ∈ J.1,
      if hj : 0 < j.1 then
        if (⟨j.1 - 1, by omega⟩ : Fin m) ∈ J.1 then ((weightF m j.1 : ℕ) : K) else 0
      else 0) = ∑ j ∈ J.1, ((weightF m j.1 : ℕ) : K) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hjp : 0 < j.1
    · rw [dif_pos hjp, dif_pos hjp]
      by_cases hmem : (⟨j.1 - 1, by omega⟩ : Fin m) ∈ J.1
      · simp [hmem]
      · simp [hmem]
    · rw [dif_neg hjp, dif_neg hjp, add_zero]
      have : j.1 = 0 := by omega
      simp [weightF, this]
  have h2 : (∑ j ∈ J.1,
      if hj : j.1 + 1 < m then
        if (⟨j.1 + 1, hj⟩ : Fin m) ∉ J.1 then ((weightF m (j.1 + 1) : ℕ) : K) else 0
      else 0) +
    (∑ j ∈ J.1,
      if hj : j.1 + 1 < m then
        if (⟨j.1 + 1, hj⟩ : Fin m) ∈ J.1 then ((weightF m (j.1 + 1) : ℕ) : K) else 0
      else 0) = ∑ j ∈ J.1, ((weightF m (j.1 + 1) : ℕ) : K) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hjl : j.1 + 1 < m
    · rw [dif_pos hjl, dif_pos hjl]
      by_cases hmem : (⟨j.1 + 1, hjl⟩ : Fin m) ∈ J.1
      · simp [hmem]
      · simp [hmem]
    · rw [dif_neg hjl, dif_neg hjl, add_zero]
      have : m - (j.1 + 1) = 0 := by omega
      simp [weightF, this]
  have hcancel : (∑ j ∈ J.1,
      if hj : 0 < j.1 then
        if (⟨j.1 - 1, by omega⟩ : Fin m) ∈ J.1 then ((weightF m j.1 : ℕ) : K) else 0
      else 0) =
    (∑ j ∈ J.1,
      if hj : j.1 + 1 < m then
        if (⟨j.1 + 1, hj⟩ : Fin m) ∈ J.1 then ((weightF m (j.1 + 1) : ℕ) : K) else 0
      else 0) := by
    have hL : (∑ j ∈ J.1,
        if hj : 0 < j.1 then
          if (⟨j.1 - 1, by omega⟩ : Fin m) ∈ J.1 then ((weightF m j.1 : ℕ) : K) else 0
        else 0) =
      ∑ j ∈ J.1.filter (fun j => ∃ hj : 0 < j.1, (⟨j.1 - 1, by omega⟩ : Fin m) ∈ J.1),
        ((weightF m j.1 : ℕ) : K) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjp : 0 < j.1
      · rw [dif_pos hjp]
        by_cases hm : (⟨j.1 - 1, by omega⟩ : Fin m) ∈ J.1
        · simp [hjp, hm]
        · simp [hjp, hm]
      · simp [hjp]
    have hR : (∑ j ∈ J.1,
        if hj : j.1 + 1 < m then
          if (⟨j.1 + 1, hj⟩ : Fin m) ∈ J.1 then ((weightF m (j.1 + 1) : ℕ) : K) else 0
        else 0) =
      ∑ j ∈ J.1.filter (fun j => ∃ hj : j.1 + 1 < m, (⟨j.1 + 1, hj⟩ : Fin m) ∈ J.1),
        ((weightF m (j.1 + 1) : ℕ) : K) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjl : j.1 + 1 < m
      · rw [dif_pos hjl]
        by_cases hm : (⟨j.1 + 1, hjl⟩ : Fin m) ∈ J.1
        · simp [hjl, hm]
        · simp [hjl, hm]
      · simp [hjl]
    rw [hL, hR]
    symm
    apply Finset.sum_bij (fun j hj => ⟨j.1 + 1, (Finset.mem_filter.mp hj).2.1⟩)
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjmem, ⟨hjl, hsucc⟩⟩
      exact Finset.mem_filter.mpr ⟨hsucc, ⟨by dsimp; omega, by
        have hpred : (⟨(⟨j.1 + 1, hjl⟩ : Fin m).1 - 1, by dsimp; omega⟩ : Fin m) = j :=
          Fin.ext (by dsimp)
        rwa [hpred]⟩⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjmem, ⟨hjp, hpred⟩⟩
      refine ⟨⟨j.1 - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨hpred, ⟨by dsimp; omega, by
          have hsucc : (⟨(⟨j.1 - 1, by omega⟩ : Fin m).1 + 1, by dsimp; omega⟩ : Fin m) = j :=
            Fin.ext (by dsimp; omega)
          rwa [hsucc]⟩⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro j _
      rfl
  have hdiff : (∑ j ∈ J.1, ((weightF m j.1 : ℕ) : K)) -
      (∑ j ∈ J.1, ((weightF m (j.1 + 1) : ℕ) : K)) = (principalHWeight J : K) := by
    rw [← Finset.sum_sub_distrib, principalHWeight, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h := weightF_diff_int j.2
    have hK := congrArg (Int.cast (R := K)) h
    simpa using hK
  rw [← hdiff, ← h1, ← h2, hcancel]
  abel

private lemma principal_comm_EF (m k : ℕ) :
    principalE K m k * principalF K m k - principalF K m k * principalE K m k =
      principalH K m k := by
  apply LinearMap.ext; intro v; funext J
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply]
  change principalE K m k (principalF K m k v) J -
      principalF K m k (principalE K m k v) J = (principalHWeight J : K) * v J
  rw [principalE_apply, principalF_apply]
  -- Off-diagonal term for pair (j, a)
  let offTerm : Fin m → Fin m → K := fun j a =>
    if hjmem : j ∈ J.1 then
      if hamem : a ∈ J.1 then
        if hjp : 0 < j.1 then
          if hal : a.1 + 1 < m then
            if hjn : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then
              if han : (⟨a.1 + 1, hal⟩ : Fin m) ∉ J.1 then
                if hne : a ≠ j ∧ (⟨a.1 + 1, hal⟩ : Fin m) ≠ ⟨j.1 - 1, by omega⟩ then
                  ((weightF m (a.1 + 1) : ℕ) : K) *
                    v ⟨insert ⟨a.1 + 1, hal⟩ ((insert ⟨j.1 - 1, by omega⟩ (J.1.erase j)).erase a), by
                      have h1 := card_step_down J j hjp hjmem hjn
                      apply card_step_up ⟨_, h1⟩ a hal
                      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.1, hamem⟩)
                      · intro h
                        rcases Finset.mem_insert.mp h with heq | h'
                        · exact hne.2 heq
                        · exact han (Finset.mem_of_mem_erase h')⟩
                else 0
              else 0
            else 0
          else 0
        else 0
      else 0
    else 0
  have hEF : (∑ j : Fin m,
      if hmem : j ∈ J.1 then
        if hj : 0 < j.1 then
          if hnot : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then
            principalF K m k v
              ⟨insert ⟨j.1 - 1, by omega⟩ (J.1.erase j), card_step_down J j hj hmem hnot⟩
          else 0
        else 0
      else 0) =
    (∑ j : Fin m,
      if j ∈ J.1 then
        if hj : 0 < j.1 then
          if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then ((weightF m j.1 : ℕ) : K) * v J else 0
        else 0
      else 0) +
    (∑ j : Fin m, ∑ a : Fin m, offTerm j a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hjmem : j ∈ J.1
    · rw [dif_pos hjmem, if_pos hjmem]
      by_cases hjp : 0 < j.1
      · rw [dif_pos hjp, dif_pos hjp]
        by_cases hjn : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1
        · rw [dif_pos hjn, if_pos hjn]
          set J' : KSubset m k := ⟨insert ⟨j.1 - 1, by omega⟩ (J.1.erase j),
            card_step_down J j hjp hjmem hjn⟩
          rw [principalF_apply]
          let jpred : Fin m := ⟨j.1 - 1, by omega⟩
          have hnot_er : jpred ∉ J.1.erase j := fun h => hjn (Finset.mem_of_mem_erase h)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jpred)]
          have hdiag : (if hmem' : jpred ∈ J'.1 then
              if hj' : jpred.1 + 1 < m then
                if hnot' : (⟨jpred.1 + 1, hj'⟩ : Fin m) ∉ J'.1 then
                  ((weightF m (jpred.1 + 1) : ℕ) : K) *
                    v ⟨insert ⟨jpred.1 + 1, hj'⟩ (J'.1.erase jpred),
                       card_step_up J' jpred hj' hmem' hnot'⟩
                else 0
              else 0
            else 0) = ((weightF m j.1 : ℕ) : K) * v J := by
            have hmem' : jpred ∈ J'.1 := Finset.mem_insert_self jpred _
            have hlt : jpred.1 + 1 < m := by dsimp [jpred]; omega
            have hsucc : (⟨jpred.1 + 1, hlt⟩ : Fin m) = j := Fin.ext (by dsimp [jpred]; omega)
            have hnot' : (⟨jpred.1 + 1, hlt⟩ : Fin m) ∉ J'.1 := by
              rw [hsucc]
              intro h
              rcases Finset.mem_insert.mp h with heq | h'
              · have : j.1 = j.1 - 1 := congrArg Fin.val heq; omega
              · exact (Finset.mem_erase.mp h').1 rfl
            rw [dif_pos hmem', dif_pos hlt, dif_pos hnot']
            have hval : jpred.1 + 1 = j.1 := by dsimp [jpred]; omega
            have hset : (⟨insert ⟨jpred.1 + 1, hlt⟩ (J'.1.erase jpred),
                card_step_up J' jpred hlt hmem' hnot'⟩ : KSubset m k) = J := by
              apply Subtype.ext
              dsimp [J']
              rw [hsucc, Finset.erase_insert hnot_er, Finset.insert_erase hjmem]
            rw [hset, hval]
          rw [hdiag]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jpred)]
          have hoff_jpred : offTerm j jpred = 0 := by
            dsimp only [offTerm]
            rw [dif_pos hjmem, dif_neg hjn]
          rw [hoff_jpred, zero_add]
          apply Finset.sum_congr rfl
          intro a haer
          have hane_pred : a ≠ jpred := (Finset.mem_erase.mp haer).1
          dsimp only [offTerm]
          rw [dif_pos hjmem]
          by_cases hamem : a ∈ J.1
          · rw [dif_pos hamem, dif_pos hjp]
            by_cases hanej : a ≠ j
            · have haJ' : a ∈ J'.1 :=
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hanej, hamem⟩)
              rw [dif_pos haJ']
              by_cases hal : a.1 + 1 < m
              · rw [dif_pos hal, dif_pos hal, dif_pos hjn]
                by_cases han : (⟨a.1 + 1, hal⟩ : Fin m) ∉ J.1
                · rw [dif_pos han]
                  by_cases hne2 : (⟨a.1 + 1, hal⟩ : Fin m) ≠ jpred
                  · have hnotJ' : (⟨a.1 + 1, hal⟩ : Fin m) ∉ J'.1 := by
                      intro h
                      rcases Finset.mem_insert.mp h with heq | h'
                      · exact hne2 heq
                      · exact han (Finset.mem_of_mem_erase h')
                    rw [dif_pos hnotJ', dif_pos ⟨hanej, hne2⟩]
                  · push Not at hne2
                    have hmemJ' : (⟨a.1 + 1, hal⟩ : Fin m) ∈ J'.1 := by
                      rw [hne2]; exact Finset.mem_insert_self jpred _
                    rw [dif_neg (not_not.mpr hmemJ'), dif_neg (fun h => h.2 hne2)]
                · rw [dif_neg han]
                  push Not at han
                  have hsucc_ne_j : (⟨a.1 + 1, hal⟩ : Fin m) ≠ j := by
                    intro heq
                    apply hane_pred
                    exact Fin.ext (by have := congrArg Fin.val heq; dsimp [jpred] at *; omega)
                  have hmemJ' : (⟨a.1 + 1, hal⟩ : Fin m) ∈ J'.1 :=
                    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hsucc_ne_j, han⟩)
                  rw [dif_neg (not_not.mpr hmemJ')]
              · rw [dif_neg hal, dif_neg hal]
            · push Not at hanej
              subst hanej
              have haJ' : a ∉ J'.1 := by
                intro h
                rcases Finset.mem_insert.mp h with heq | h'
                · exact hane_pred heq
                · exact (Finset.mem_erase.mp h').1 rfl
              rw [dif_neg haJ']
              by_cases hal : a.1 + 1 < m
              · rw [dif_pos hal, dif_pos hjn]
                by_cases han : (⟨a.1 + 1, hal⟩ : Fin m) ∉ J.1
                · rw [dif_pos han, dif_neg (fun h => h.1 rfl)]
                · rw [dif_neg han]
              · rw [dif_neg hal]
          · have haJ' : a ∉ J'.1 := by
              intro h
              rcases Finset.mem_insert.mp h with heq | h'
              · exact hane_pred heq
              · exact hamem (Finset.mem_of_mem_erase h')
            rw [dif_neg haJ', dif_neg hamem]
        · rw [dif_neg hjn, if_neg hjn, zero_add]
          symm; apply Finset.sum_eq_zero; intro a _
          dsimp only [offTerm]; rw [dif_pos hjmem]
          split_ifs <;> rfl
      · rw [dif_neg hjp, dif_neg hjp, zero_add]
        symm; apply Finset.sum_eq_zero; intro a _
        dsimp only [offTerm]; rw [dif_pos hjmem]
        split_ifs <;> rfl
    · rw [dif_neg hjmem, if_neg hjmem, zero_add]
      symm; apply Finset.sum_eq_zero; intro a _
      dsimp only [offTerm]; rw [dif_neg hjmem]
  have hFE : (∑ a : Fin m,
      if hmem : a ∈ J.1 then
        if ha : a.1 + 1 < m then
          if han : (⟨a.1 + 1, ha⟩ : Fin m) ∉ J.1 then
            ((weightF m (a.1 + 1) : ℕ) : K) *
              principalE K m k v
                ⟨insert ⟨a.1 + 1, ha⟩ (J.1.erase a), card_step_up J a ha hmem han⟩
          else 0
        else 0
      else 0) =
    (∑ a : Fin m,
      if a ∈ J.1 then
        if ha : a.1 + 1 < m then
          if (⟨a.1 + 1, ha⟩ : Fin m) ∉ J.1 then ((weightF m (a.1 + 1) : ℕ) : K) * v J else 0
        else 0
      else 0) +
    (∑ a : Fin m, ∑ j : Fin m, offTerm j a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hamem : a ∈ J.1
    · rw [dif_pos hamem, if_pos hamem]
      by_cases hal : a.1 + 1 < m
      · rw [dif_pos hal, dif_pos hal]
        by_cases han : (⟨a.1 + 1, hal⟩ : Fin m) ∉ J.1
        · rw [dif_pos han, if_pos han]
          set J' : KSubset m k := ⟨insert ⟨a.1 + 1, hal⟩ (J.1.erase a),
            card_step_up J a hal hamem han⟩
          rw [principalE_apply, Finset.mul_sum]
          let asucc : Fin m := ⟨a.1 + 1, hal⟩
          have hnot_er : asucc ∉ J.1.erase a := fun h => han (Finset.mem_of_mem_erase h)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ asucc)]
          have hdiag : ((weightF m (a.1 + 1) : ℕ) : K) *
              (if hmem' : asucc ∈ J'.1 then
                if hj' : 0 < asucc.1 then
                  if hnot' : (⟨asucc.1 - 1, by omega⟩ : Fin m) ∉ J'.1 then
                    v ⟨insert ⟨asucc.1 - 1, by omega⟩ (J'.1.erase asucc),
                       card_step_down J' asucc hj' hmem' hnot'⟩
                  else 0
                else 0
              else 0) = ((weightF m (a.1 + 1) : ℕ) : K) * v J := by
            have hmem' : asucc ∈ J'.1 := Finset.mem_insert_self asucc _
            have hpos : 0 < asucc.1 := by dsimp [asucc]; omega
            have hpred : (⟨asucc.1 - 1, by omega⟩ : Fin m) = a := Fin.ext (by dsimp [asucc])
            have hnot' : (⟨asucc.1 - 1, by omega⟩ : Fin m) ∉ J'.1 := by
              rw [hpred]
              intro h
              rcases Finset.mem_insert.mp h with heq | h'
              · have : a.1 = a.1 + 1 := congrArg Fin.val heq; omega
              · exact (Finset.mem_erase.mp h').1 rfl
            rw [dif_pos hmem', dif_pos hpos, dif_pos hnot']
            have hset : (⟨insert ⟨asucc.1 - 1, by omega⟩ (J'.1.erase asucc),
                card_step_down J' asucc hpos hmem' hnot'⟩ : KSubset m k) = J := by
              apply Subtype.ext
              dsimp [J']
              rw [hpred, Finset.erase_insert hnot_er, Finset.insert_erase hamem]
            rw [hset]
          rw [hdiag]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ asucc)]
          have hoff_asucc : offTerm asucc a = 0 := by
            dsimp only [offTerm]
            rw [dif_neg han]
          rw [hoff_asucc, zero_add]
          apply Finset.sum_congr rfl
          intro j hjer
          have hjne_succ : j ≠ asucc := (Finset.mem_erase.mp hjer).1
          dsimp only [offTerm]
          by_cases hjmem : j ∈ J.1
          · rw [dif_pos hjmem, dif_pos hamem]
            by_cases hanej : a ≠ j
            · have hjJ' : j ∈ J'.1 :=
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hanej.symm, hjmem⟩)
              rw [dif_pos hjJ']
              by_cases hjp : 0 < j.1
              · rw [dif_pos hjp, dif_pos hjp, dif_pos hal]
                by_cases hjn : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1
                · rw [dif_pos hjn, dif_pos han]
                  by_cases hne2 : asucc ≠ ⟨j.1 - 1, by omega⟩
                  · have hnotJ' : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J'.1 := by
                      intro h
                      rcases Finset.mem_insert.mp h with heq | h'
                      · exact hne2 heq.symm
                      · exact hjn (Finset.mem_of_mem_erase h')
                    rw [dif_pos hnotJ', dif_pos ⟨hanej, hne2⟩]
                    congr 1
                    apply congrArg v
                    apply Subtype.ext
                    ext x
                    simp only [J', Finset.mem_insert, Finset.mem_erase]
                    have h1 : asucc ≠ j := hjne_succ.symm
                    have h2 : (⟨j.1 - 1, by omega⟩ : Fin m) ≠ a := by
                      intro heq; apply hjn; rw [heq]; exact hamem
                    grind
                  · push Not at hne2
                    have hmemJ' : (⟨j.1 - 1, by omega⟩ : Fin m) ∈ J'.1 := by
                      rw [← hne2]; exact Finset.mem_insert_self asucc _
                    rw [dif_neg (not_not.mpr hmemJ'), dif_neg (fun h => h.2 hne2), mul_zero]
                · rw [dif_neg hjn]
                  push Not at hjn
                  have hpred_ne_a : (⟨j.1 - 1, by omega⟩ : Fin m) ≠ a := by
                    intro heq
                    apply hjne_succ
                    exact Fin.ext (by have := congrArg Fin.val heq; dsimp [asucc] at *; omega)
                  have hmemJ' : (⟨j.1 - 1, by omega⟩ : Fin m) ∈ J'.1 :=
                    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpred_ne_a, hjn⟩)
                  rw [dif_neg (not_not.mpr hmemJ'), mul_zero]
              · rw [dif_neg hjp, dif_neg hjp, mul_zero]
            · push Not at hanej
              subst hanej
              have hjJ' : a ∉ J'.1 := by
                intro h
                rcases Finset.mem_insert.mp h with heq | h'
                · exact hjne_succ heq
                · exact (Finset.mem_erase.mp h').1 rfl
              rw [dif_neg hjJ', mul_zero]
              by_cases hjp : 0 < a.1
              · rw [dif_pos hjp, dif_pos hal]
                by_cases hjn : (⟨a.1 - 1, by omega⟩ : Fin m) ∉ J.1
                · rw [dif_pos hjn, dif_pos han, dif_neg (fun h => h.1 rfl)]
                · rw [dif_neg hjn]
              · rw [dif_neg hjp]
          · have hjJ' : j ∉ J'.1 := by
              intro h
              rcases Finset.mem_insert.mp h with heq | h'
              · exact hjne_succ heq
              · exact hjmem (Finset.mem_of_mem_erase h')
            rw [dif_neg hjJ', dif_neg hjmem, mul_zero]
        · rw [dif_neg han, if_neg han, zero_add]
          symm; apply Finset.sum_eq_zero; intro j _
          dsimp only [offTerm]
          split_ifs <;> rfl
      · rw [dif_neg hal, dif_neg hal, zero_add]
        symm; apply Finset.sum_eq_zero; intro j _
        dsimp only [offTerm]
        split_ifs <;> rfl
    · rw [dif_neg hamem, if_neg hamem, zero_add]
      symm; apply Finset.sum_eq_zero; intro j _
      dsimp only [offTerm]
      split_ifs <;> rfl
  rw [hEF, hFE, Finset.sum_comm (f := fun a j => offTerm j a), add_sub_add_right_eq_sub]
  have hf1 : (∑ j : Fin m,
      if j ∈ J.1 then
        if hj : 0 < j.1 then
          if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then ((weightF m j.1 : ℕ) : K) * v J else 0
        else 0
      else 0) =
    (∑ j : Fin m,
      if j ∈ J.1 then
        if hj : 0 < j.1 then
          if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ J.1 then ((weightF m j.1 : ℕ) : K) else 0
        else 0
      else 0) * v J := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have hf2 : (∑ a : Fin m,
      if a ∈ J.1 then
        if ha : a.1 + 1 < m then
          if (⟨a.1 + 1, ha⟩ : Fin m) ∉ J.1 then ((weightF m (a.1 + 1) : ℕ) : K) * v J else 0
        else 0
      else 0) =
    (∑ a : Fin m,
      if a ∈ J.1 then
        if ha : a.1 + 1 < m then
          if (⟨a.1 + 1, ha⟩ : Fin m) ∉ J.1 then ((weightF m (a.1 + 1) : ℕ) : K) else 0
        else 0
      else 0) * v J := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  rw [hf1, hf2, ← sub_mul, principal_diag_identity (K := K) m k J]

private def principalSl2Rep (K : Type u) [CommRing K] (m k : ℕ) :
    Sl2Rep K (MinusculeSpace K m k) :=
  mkSl2Rep (principalE K m k) (principalH K m k) (principalF K m k)
    (principal_comm_HE m k) (principal_comm_HF m k) (principal_comm_EF m k)

/-! ### Schubert degree bounds and weight identity -/

private lemma sum_val_ge_tri : ∀ (k : ℕ) (S : Finset ℕ), S.card = k →
    k * (k - 1) / 2 ≤ ∑ x ∈ S, x := by
  intro k
  induction k with
  | zero => intro S _; simp
  | succ k ih =>
    intro S hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M := S.max' hne
    have hMmem : M ∈ S := Finset.max'_mem S hne
    have hMge : k ≤ M := by
      have hsub : S ⊆ Finset.range (M + 1) := by
        intro x hx
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S x hx))
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_range] at hle
      omega
    have her : (S.erase M).card = k := by
      rw [Finset.card_erase_of_mem hMmem, hcard]; omega
    have hih := ih (S.erase M) her
    rw [← Finset.add_sum_erase _ _ hMmem]
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        have h1 : (k' + 1 + 1) * (k' + 1) = (k' + 1) * k' + 2 * (k' + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by omega)]
    simp only [Nat.add_sub_cancel]
    omega

private lemma schubert_sum_bounds {m k : ℕ} (I : KSubset m k) :
    k * (k - 1) / 2 ≤ ∑ i ∈ I.1, i.1 ∧
    ∑ i ∈ I.1, i.1 ≤ k * (m - k) + k * (k - 1) / 2 := by
  have himg : (I.1.image Fin.val).card = k := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, I.2]
  have hsum : ∑ i ∈ I.1, i.1 = ∑ x ∈ I.1.image Fin.val, x := by
    rw [Finset.sum_image (fun _ _ _ _ h => Fin.val_injective h)]
  constructor
  · rw [hsum]
    exact sum_val_ge_tri k (I.1.image Fin.val) himg
  · have hkm : k ≤ m := by
      have := I.1.card_le_univ
      rw [I.2, Fintype.card_fin] at this
      exact this
    let f : Fin m → ℕ := fun i => m - 1 - i.1
    have hfinj : Function.Injective f := by
      intro a b hab
      exact Fin.ext (by dsimp [f] at hab; omega)
    have href : (I.1.image f).card = k := by
      rw [Finset.card_image_of_injective _ hfinj, I.2]
    have hlow := sum_val_ge_tri k (I.1.image f) href
    rw [Finset.sum_image (fun _ _ _ _ h => hfinj h)] at hlow
    have hadd : (∑ i ∈ I.1, i.1) + (∑ i ∈ I.1, f i) = k * (m - 1) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i ∈ I.1, (i.1 + f i) = ∑ _i ∈ I.1, (m - 1) := by
            apply Finset.sum_congr rfl
            intro i _
            dsimp [f]; omega
        _ = k * (m - 1) := by rw [Finset.sum_const, I.2, smul_eq_mul]
    have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · subst hr
        have : (r + r) * (r + r - 1) = 2 * (r * (r + r - 1)) := by ring
        rw [this, Nat.mul_div_right _ (by omega)]
      · subst hr
        have : (2 * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) := by
          have : 2 * r + 1 - 1 = 2 * r := by omega
          rw [this]; ring
        rw [this, Nat.mul_div_right _ (by omega)]
    have hmul : k * (m - 1) = k * (m - k) + k * (k - 1) := by
      cases k with
      | zero => simp
      | succ k' =>
        have : m - 1 = (m - (k' + 1)) + k' := by omega
        rw [this, mul_add]
        simp
    omega

private lemma schubertDeg_le {m k : ℕ} (I : KSubset m k) :
    schubertDeg I ≤ 2 * (k * (m - k)) := by
  have h := (schubert_sum_bounds I).2
  unfold schubertDeg
  omega

private lemma schubertDeg_sub_eq_principalHWeight {m k : ℕ} (hkm : k ≤ m) (I : KSubset m k) :
    ((schubertDeg I : ℤ) - ((k * (m - k) : ℕ) : ℤ)) = principalHWeight I := by
  have hlow := (schubert_sum_bounds I).1
  unfold schubertDeg principalHWeight
  rw [Finset.sum_sub_distrib, Finset.sum_const, I.2, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      have : (r + r) * (r + r - 1) = 2 * (r * (r + r - 1)) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    · subst hr
      have : (2 * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) := by
        have : 2 * r + 1 - 1 = 2 * r := by omega
        rw [this]; ring
      rw [this, Nat.mul_div_right _ (by omega)]
  have hnat : 2 * ((∑ i ∈ I.1, i.1) - k * (k - 1) / 2) + k * (k - 1) =
      2 * (∑ i ∈ I.1, i.1) := by omega
  have hkm' : (k : ℤ) * ((m - k : ℕ) : ℤ) + (k : ℤ) * ((k - 1 : ℕ) : ℤ) =
      (k : ℤ) * ((m : ℤ) - 1) := by
    cases k with
    | zero => simp
    | succ k' =>
      have hm1 : ((m - (k' + 1) : ℕ) : ℤ) = (m : ℤ) - ((k' + 1 : ℕ) : ℤ) := by omega
      have hk1 : (((k' + 1) - 1 : ℕ) : ℤ) = (k' : ℤ) := by omega
      rw [hm1, hk1]
      push_cast
      ring
  have hnatZ : ((2 * ((∑ i ∈ I.1, i.1) - k * (k - 1) / 2) : ℕ) : ℤ) +
      (k : ℤ) * ((k - 1 : ℕ) : ℤ) = 2 * (∑ i ∈ I.1, (i.1 : ℤ)) := by
    have h := congrArg (Nat.cast (R := ℤ)) hnat
    simpa [Nat.cast_sum] using h
  have hcast : ((k * (m - k) : ℕ) : ℤ) = (k : ℤ) * ((m - k : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast]
  push_cast at hnatZ ⊢
  linarith

private def grossEquiv (K : Type u) [CommRing K] (m k : ℕ) :
    (∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j) ≃ₗ[K]
      MinusculeSpace K m k where
  toFun v I := v ⟨schubertDeg I, Nat.lt_succ_of_le (schubertDeg_le I)⟩ ⟨I, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w j I := w I.1
  left_inv v := by
    funext j ⟨I, hI⟩
    have hfin : (⟨schubertDeg I, Nat.lt_succ_of_le (schubertDeg_le I)⟩ :
        Fin (2 * (k * (m - k)) + 1)) = j := Fin.ext hI
    cases hfin
    rfl
  right_inv w := rfl

private def conjEnd {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (Φ : M ≃ₗ[K] N) (T : Module.End K N) : Module.End K M :=
  Φ.symm.toLinearMap.comp (T.comp Φ.toLinearMap)

private lemma conjEnd_mul {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (Φ : M ≃ₗ[K] N) (T₁ T₂ : Module.End K N) :
    conjEnd Φ (T₁ * T₂) = conjEnd Φ T₁ * conjEnd Φ T₂ := by
  ext v; simp [conjEnd]

private lemma conjEnd_sub {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (Φ : M ≃ₗ[K] N) (T₁ T₂ : Module.End K N) :
    conjEnd Φ (T₁ - T₂) = conjEnd Φ T₁ - conjEnd Φ T₂ := by
  ext v; simp [conjEnd]

private lemma conjEnd_apply {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (Φ : M ≃ₗ[K] N) (T : Module.End K N) (v : M) :
    conjEnd Φ T v = Φ.symm (T (Φ v)) := rfl

private lemma grossEquiv_apply (m k : ℕ)
    (v : ∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j) (I : KSubset m k) :
    grossEquiv K m k v I = v ⟨schubertDeg I, Nat.lt_succ_of_le (schubertDeg_le I)⟩ ⟨I, rfl⟩ := rfl

private lemma grossEquiv_symm_apply (m k : ℕ) (w : MinusculeSpace K m k)
    (j : Fin (2 * (k * (m - k)) + 1)) (I : {I : KSubset m k // schubertDeg I = j.1}) :
    (grossEquiv K m k).symm w j I = w I.1 := rfl

private lemma conjEnd_principalH {m k : ℕ} (hkm : k ≤ m) :
    conjEnd (grossEquiv K m k) (principalH K m k) =
      gradingOp K (k * (m - k)) (GrassmannCohomDeg K m k) := by
  apply LinearMap.ext; intro v; funext j ⟨I, hI⟩
  rw [conjEnd_apply, grossEquiv_symm_apply]
  change (principalHWeight I : K) • grossEquiv K m k v I =
    (((j.1 : ℤ) - ((k * (m - k) : ℕ) : ℤ) : ℤ) : K) • v j ⟨I, hI⟩
  rw [grossEquiv_apply]
  have hfin : (⟨schubertDeg I, Nat.lt_succ_of_le (schubertDeg_le I)⟩ :
      Fin (2 * (k * (m - k)) + 1)) = j := Fin.ext hI
  cases hfin
  rw [← schubertDeg_sub_eq_principalHWeight hkm I]

private lemma conjEnd_principalE_posTwo (m k : ℕ) :
    HasDegreePosTwo (conjEnd (grossEquiv K m k) (principalE K m k)) := by
  intro j v i hi
  funext ⟨J, hJ⟩
  rw [conjEnd_apply, grossEquiv_symm_apply, Pi.zero_apply, principalE_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases hamem : a ∈ J.1
  · rw [dif_pos hamem]
    by_cases hap : 0 < a.1
    · rw [dif_pos hap]
      by_cases han : (⟨a.1 - 1, by omega⟩ : Fin m) ∉ J.1
      · rw [dif_pos han]
        let I : KSubset m k := ⟨insert ⟨a.1 - 1, by omega⟩ (J.1.erase a),
          card_step_down J a hap hamem han⟩
        have hdeg : schubertDeg I + 2 = schubertDeg J := by
          have hlow1 := (schubert_sum_bounds I).1
          have hlow2 := (schubert_sum_bounds J).1
          have hnot' : (⟨a.1 - 1, by omega⟩ : Fin m) ∉ J.1.erase a :=
            fun h => han (Finset.mem_of_mem_erase h)
          have hsum : (∑ x ∈ I.1, x.1) + 1 = ∑ x ∈ J.1, x.1 := by
            dsimp [I]
            rw [Finset.sum_insert hnot', ← Finset.add_sum_erase _ _ hamem]
            dsimp; omega
          unfold schubertDeg
          omega
        have hne : (⟨schubertDeg I, Nat.lt_succ_of_le (schubertDeg_le I)⟩ :
            Fin (2 * (k * (m - k)) + 1)) ≠ j := by
          intro heq
          have : schubertDeg I = j.1 := congrArg Fin.val heq
          omega
        rw [grossEquiv_apply, Pi.single_eq_of_ne hne, Pi.zero_apply]
      · rw [dif_neg han]
    · rw [dif_neg hap]
  · rw [dif_neg hamem]

private lemma conjEnd_principalF_negTwo (m k : ℕ) :
    HasDegreeNegTwo (conjEnd (grossEquiv K m k) (principalF K m k)) := by
  intro j v i hi
  funext ⟨J, hJ⟩
  rw [conjEnd_apply, grossEquiv_symm_apply, Pi.zero_apply, principalF_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases hamem : a ∈ J.1
  · rw [dif_pos hamem]
    by_cases hal : a.1 + 1 < m
    · rw [dif_pos hal]
      by_cases han : (⟨a.1 + 1, hal⟩ : Fin m) ∉ J.1
      · rw [dif_pos han]
        let I : KSubset m k := ⟨insert ⟨a.1 + 1, hal⟩ (J.1.erase a),
          card_step_up J a hal hamem han⟩
        have hdeg : schubertDeg J + 2 = schubertDeg I := by
          have hlow1 := (schubert_sum_bounds I).1
          have hlow2 := (schubert_sum_bounds J).1
          have hnot' : (⟨a.1 + 1, hal⟩ : Fin m) ∉ J.1.erase a :=
            fun h => han (Finset.mem_of_mem_erase h)
          have hsum : (∑ x ∈ J.1, x.1) + 1 = ∑ x ∈ I.1, x.1 := by
            dsimp [I]
            rw [Finset.sum_insert hnot', ← Finset.add_sum_erase _ _ hamem]
            dsimp; omega
          unfold schubertDeg
          omega
        have hne : (⟨schubertDeg I, Nat.lt_succ_of_le (schubertDeg_le I)⟩ :
            Fin (2 * (k * (m - k)) + 1)) ≠ j := by
          intro heq
          have : schubertDeg I = j.1 := congrArg Fin.val heq
          omega
        rw [grossEquiv_apply, Pi.single_eq_of_ne hne, Pi.zero_apply, mul_zero]
      · rw [dif_neg han]
    · rw [dif_neg hal]
  · rw [dif_neg hamem]

/-- Part (2) of `mo-395301`: Gross's theorem for minuscule Grassmannians `Gr(k, m)`. -/
private theorem gross_grassmannian {K : Type u} [Field K] [CharZero K]
    (m k : ℕ) (hkm : k ≤ m) :
    ∃ (L : Module.End K (∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j))
      (ρ_lef : Sl2Rep K (∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j))
      (ρ_prin : Sl2Rep K (MinusculeSpace K m k))
      (Φ : (∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j) ≃ₗ[K]
        MinusculeSpace K m k),
      HasDegreePosTwo L ∧
      IsHardLefschetz L ∧
      ρ_lef (sl2E K) = L ∧
      ρ_lef (sl2H K) = gradingOp K (k * (m - k)) (GrassmannCohomDeg K m k) ∧
      HasDegreeNegTwo (ρ_lef (sl2F K)) ∧
      ρ_prin (sl2E K) = principalE K m k ∧
      ρ_prin (sl2H K) = principalH K m k ∧
      ρ_prin (sl2F K) = principalF K m k ∧
      (∀ (x : sl (Fin 2) K)
         (v : ∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j),
        Φ (ρ_lef x v) = ρ_prin x (Φ v)) := by
  let Φ := grossEquiv K m k
  let L := conjEnd Φ (principalE K m k)
  let H := gradingOp K (k * (m - k)) (GrassmannCohomDeg K m k)
  let Λ := conjEnd Φ (principalF K m k)
  have hH : conjEnd Φ (principalH K m k) = H := conjEnd_principalH hkm
  have hL : HasDegreePosTwo L := conjEnd_principalE_posTwo m k
  have hΛ : HasDegreeNegTwo Λ := conjEnd_principalF_negTwo m k
  have hHE : H * L - L * H = (2 : K) • L := comm_gradingOp_posTwo hL
  have hHF : H * Λ - Λ * H = (-2 : K) • Λ := comm_gradingOp_negTwo hΛ
  have hEF : L * Λ - Λ * L = H := by
    rw [← hH, ← conjEnd_mul, ← conjEnd_mul, ← conjEnd_sub, principal_comm_EF]
  have hHL : IsHardLefschetz L := isHardLefschetz_of_sl2 hL hΛ hEF
  let ρ_lef : Sl2Rep K _ := mkSl2Rep L H Λ hHE hHF hEF
  let ρ_prin : Sl2Rep K _ := principalSl2Rep K m k
  refine ⟨L, ρ_lef, ρ_prin, Φ, hL, hHL,
    mkSl2Rep_E .., mkSl2Rep_H .., by rw [mkSl2Rep_F]; exact hΛ,
    mkSl2Rep_E .., mkSl2Rep_H .., mkSl2Rep_F .., ?_⟩
  intro x v
  dsimp only [ρ_lef, ρ_prin, principalSl2Rep]
  rw [mkSl2Rep_apply, mkSl2Rep_apply]
  rw [← hH]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    L, Λ, conjEnd, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

end MinusculeGrassmannian

end OMA.P_mo_395301

/-! ## Section 5: Final assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_395301.main := by
  intro K _ _
  refine ⟨fun d V _ _ L hL hHL => OMA.P_mo_395301.hard_lefschetz_sl2_unique L hL hHL,
    fun m k hkm => OMA.P_mo_395301.gross_grassmannian m k hkm⟩
