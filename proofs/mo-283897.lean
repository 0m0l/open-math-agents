import OMAStatements.S_mo_283897

open OMA.S_mo_283897
open Finset.HasAntidiagonal
open scoped BigOperators

namespace OMA.P_mo_283897

noncomputable section

variable {n : ℕ}

def coefficient (k : ℕ) (A : Mat n R) : Mat n ℂ :=
  fun i j => PowerSeries.coeff k (A i j)

def residue (A : Mat n R) : Mat n ℂ :=
  PowerSeries.constantCoeff.mapMatrix A

def monomialMatrix (k : ℕ) (A : Mat n ℂ) : Mat n R :=
  fun i j => PowerSeries.monomial k (A i j)

theorem coefficient_zero (A : Mat n R) : coefficient 0 A = residue A := by
  ext i j : 1
  exact PowerSeries.coeff_zero_eq_constantCoeff_apply (A i j)

theorem residue_one : residue (1 : Mat n R) = 1 :=
  map_one PowerSeries.constantCoeff.mapMatrix

theorem coefficient_zero_mul (A B : Mat n R) :
    coefficient 0 (A * B) = coefficient 0 A * coefficient 0 B := by
  simp only [coefficient_zero, residue, map_mul]

theorem residue_det (A : Mat n R) :
    (residue A).det = PowerSeries.constantCoeff A.det :=
  (RingHom.map_det (PowerSeries.constantCoeff (R := ℂ)) A).symm

theorem coefficient_add (k : ℕ) (A B : Mat n R) :
    coefficient k (A + B) = coefficient k A + coefficient k B := by
  ext i j : 1
  exact map_add (PowerSeries.coeff k) (A i j) (B i j)

theorem coefficient_sub (k : ℕ) (A B : Mat n R) :
    coefficient k (A - B) = coefficient k A - coefficient k B := by
  ext i j : 1
  exact map_sub (PowerSeries.coeff k) (A i j) (B i j)

theorem coefficient_transpose (k : ℕ) (A : Mat n R) :
    coefficient k A.transpose = (coefficient k A).transpose := rfl

theorem coefficient_monomialMatrix (k d : ℕ) (A : Mat n ℂ) :
    coefficient k (monomialMatrix d A) = if k = d then A else 0 := by
  by_cases h : k = d <;> ext i j : 1 <;>
    simp [coefficient, monomialMatrix, PowerSeries.coeff_monomial, h]

theorem coefficient_mul (k : ℕ) (A B : Mat n R) :
    coefficient k (A * B) =
      ∑ p ∈ antidiagonal k, coefficient p.1 A * coefficient p.2 B := by
  ext i j : 1
  simp only [coefficient, Matrix.mul_apply, Matrix.sum_apply, map_sum, PowerSeries.coeff_mul]
  rw [Finset.sum_comm]

theorem coefficient_mul_congr (k : ℕ) {A B C D : Mat n R}
    (hA : ∀ j ≤ k, coefficient j A = coefficient j C)
    (hB : ∀ j ≤ k, coefficient j B = coefficient j D) :
    coefficient k (A * B) = coefficient k (C * D) := by
  rw [coefficient_mul, coefficient_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hA _ (antidiagonal.fst_le hp), hB _ (antidiagonal.snd_le hp)]

theorem coefficient_mul_monomialMatrix (k : ℕ) (A : Mat n R) (D : Mat n ℂ) :
    coefficient k (A * monomialMatrix k D) = coefficient 0 A * D := by
  rw [coefficient_mul, Finset.sum_eq_single (0, k)]
  · simp [coefficient_monomialMatrix]
  · intro p hp hne
    have hp' := mem_antidiagonal.mp hp
    have hs : p.2 ≠ k := by
      intro he
      apply hne
      exact Prod.ext (by omega) he
    simp [coefficient_monomialMatrix, hs]
  · simp

theorem coefficient_monomialMatrix_mul (k : ℕ) (A : Mat n R) (D : Mat n ℂ) :
    coefficient k (monomialMatrix k D * A) = D * coefficient 0 A := by
  apply Matrix.transpose_injective
  rw [← coefficient_transpose, Matrix.transpose_mul, Matrix.transpose_mul]
  change coefficient k (A.transpose * monomialMatrix k D.transpose) =
    (coefficient 0 A).transpose * D.transpose
  rw [coefficient_mul_monomialMatrix, coefficient_transpose]

/-- The correction must have zero columns at the marked indices. -/
def halfError (S : Set (Fin n)) (E : Mat n ℂ) : Mat n ℂ := by
  classical
  exact fun i j => if j ∈ S then 0 else if i ∈ S then E i j else E i j / 2

theorem halfError_marked {S : Set (Fin n)} {E : Mat n ℂ} (i : Fin n) {j : Fin n}
    (hj : j ∈ S) : halfError S E i j = 0 := by
  classical
  simp [halfError, hj]

theorem halfError_add_transpose {S : Set (Fin n)} {E : Mat n ℂ}
    (sym : E.transpose = E) (zero : ∀ i ∈ S, ∀ j ∈ S, E i j = 0) :
    (halfError S E).transpose + halfError S E = E := by
  classical
  ext i j : 1
  have hij : E j i = E i j := congr_fun (congr_fun sym i) j
  change halfError S E j i + halfError S E i j = E i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [halfError, hi, hj, zero i hi j hj]
  · simp [halfError, hi, hj]
  · simp [halfError, hi, hj, hij]
  · simp [halfError, hi, hj, hij]

def FixesColumns (S : Set (Fin n)) (A : Mat n R) : Prop :=
  ∀ i j, j ∈ S → A i j = (1 : Mat n R) i j

theorem mul_apply_of_fixed {S : Set (Fin n)} {B : Mat n R}
    (h : FixesColumns S B) (A : Mat n R) (i j : Fin n) (hj : j ∈ S) :
    (A * B) i j = A i j := by
  rw [Matrix.mul_apply]
  simp_rw [fun k => h k j hj]
  exact congr_fun (congr_fun (Matrix.mul_one A) i) j

theorem gram_of_fixed {S : Set (Fin n)} {B : Mat n R}
    (h : FixesColumns S B) (A : Mat n R) {i j : Fin n}
    (hi : i ∈ S) (hj : j ∈ S) : gram A B i j = A i j := by
  unfold gram
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [fun k => mul_apply_of_fixed h A k j hj]
  change (∑ k, B k i * A k j) = A i j
  simp_rw [fun k => h k i hi]
  change ((1 : Mat n R).transpose * A) i j = A i j
  rw [Matrix.transpose_one, Matrix.one_mul]

theorem gram_symm (G A : Mat n R) (hG : G.transpose = G) :
    (gram G A).transpose = gram G A := by
  simp [gram, Matrix.transpose_mul, hG, Matrix.mul_assoc]

theorem update_gram_coefficient (k : ℕ) (hk : k ≠ 0) (G A : Mat n R) (D : Mat n ℂ)
    (hA : coefficient 0 A = 1) :
    coefficient k (gram G (A + monomialMatrix k D)) =
      coefficient k (gram G A) + D.transpose * coefficient 0 G + coefficient 0 G * D := by
  have ht : (monomialMatrix k D).transpose = monomialMatrix k D.transpose := rfl
  simp only [gram, Matrix.transpose_add, ht, add_mul, mul_add, coefficient_add,
    Matrix.mul_assoc (monomialMatrix k D.transpose) G A,
    coefficient_mul_monomialMatrix, coefficient_monomialMatrix_mul,
    coefficient_zero_mul, coefficient_transpose, hA, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one, coefficient_monomialMatrix, if_neg (Ne.symm hk),
    Matrix.zero_mul, add_zero]

/-- Lift a congruence from the residue field. At each degree the error on the marked
block is zero, so the next correction can keep every marked column fixed. -/
theorem lift_congruence (G H : Mat n R) (S : Set (Fin n))
    (symG : G.transpose = G) (symH : H.transpose = H)
    (unitG : IsUnit (coefficient 0 G).det)
    (hzero : coefficient 0 G = coefficient 0 H)
    (hmarked : ∀ i ∈ S, ∀ j ∈ S, G i j = H i j) :
    ∃ V : Mat n R, residue V = 1 ∧ FixesColumns S V ∧ gram G V = H := by
  let D (k : ℕ) (A : Mat n R) : Mat n ℂ :=
    (coefficient 0 G)⁻¹ * halfError S (coefficient k (H - gram G A))
  let F : ℕ → Mat n R :=
    Nat.rec 1 (fun k A => A + monomialMatrix (k + 1) (D (k + 1) A))
  have step (k j : ℕ) (hj : j ≤ k) :
      coefficient j (F (k + 1)) = coefficient j (F k) := by
    change coefficient j (F k + monomialMatrix (k + 1) (D (k + 1) (F k))) = _
    rw [coefficient_add, coefficient_monomialMatrix, if_neg (by omega), add_zero]
  have fixed (k : ℕ) : FixesColumns S (F k) := by
    induction k with
    | zero => intro i j hj; rfl
    | succ k ih =>
      intro i j hj
      change F k i j + PowerSeries.monomial (k + 1) (D (k + 1) (F k) i j) = _
      have hd : D (k + 1) (F k) i j = 0 := by
        unfold D
        rw [Matrix.mul_apply]
        simp_rw [fun r => halfError_marked (E := coefficient (k + 1) (H - gram G (F k))) r hj,
          mul_zero, Finset.sum_const_zero]
      rw [hd, map_zero, add_zero, ih i j hj]
  have stable (j k : ℕ) (h : j ≤ k) : coefficient j (F k) = coefficient j (F j) := by
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k h ih => exact (step k j h).trans ih
  have const (k : ℕ) : coefficient 0 (F k) = 1 := by
    rw [stable 0 k (Nat.zero_le k), coefficient_zero]
    exact residue_one
  have matchCoeff (k : ℕ) : coefficient k (gram G (F k)) = coefficient k H := by
    cases k with
    | zero => simpa [F, gram, Matrix.transpose_one] using hzero
    | succ k =>
      let E := coefficient (k + 1) (H - gram G (F k))
      have hE : E.transpose = E := by
        dsimp [E]
        rw [← coefficient_transpose, Matrix.transpose_sub, symH, gram_symm G _ symG]
      have hEz : ∀ i ∈ S, ∀ j ∈ S, E i j = 0 := by
        intro i hi j hj
        simp [E, coefficient, gram_of_fixed (fixed k) G hi hj, hmarked i hi j hj]
      have hd : coefficient 0 G * D (k + 1) (F k) = halfError S E := by
        dsimp [D, E]
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unitG, Matrix.one_mul]
      have hdt : (D (k + 1) (F k)).transpose * coefficient 0 G = (halfError S E).transpose := by
        have ht := congrArg Matrix.transpose hd
        rwa [Matrix.transpose_mul, ← coefficient_transpose, symG] at ht
      change coefficient (k + 1)
        (gram G (F k + monomialMatrix (k + 1) (D (k + 1) (F k)))) = _
      rw [update_gram_coefficient _ (Nat.succ_ne_zero k) _ _ _ (const k), hd, hdt, add_assoc,
        halfError_add_transpose hE hEz]
      simp [E, coefficient_sub]
  -- Each coefficient has stabilized by the step with the same index.
  let V : Mat n R := fun i j => PowerSeries.mk (fun k => coefficient k (F k) i j)
  have hV (k : ℕ) : coefficient k V = coefficient k (F k) := by
    ext i j : 1
    exact PowerSeries.coeff_mk _ _
  refine ⟨V, ?_, ?_, ?_⟩
  · rw [← coefficient_zero, hV, const]
  · intro i j hj
    apply PowerSeries.ext
    intro k
    exact (congr_fun (congr_fun (hV k) i) j).trans (congrArg (PowerSeries.coeff k) (fixed k i j hj))
  · ext i j : 1
    apply PowerSeries.ext
    intro k
    have eqLow (l : ℕ) (hl : l ≤ k) : coefficient l V = coefficient l (F k) :=
      (hV l).trans (stable l k hl).symm
    have hgram : coefficient k (gram G V) = coefficient k (gram G (F k)) := by
      unfold gram
      refine coefficient_mul_congr k (fun l hl => ?_) eqLow
      apply coefficient_mul_congr l (fun m hm => ?_) (fun _ _ => rfl)
      rw [coefficient_transpose, coefficient_transpose, eqLow m (hm.trans hl)]
    exact congr_fun (congr_fun (hgram.trans (matchCoeff k)) i) j

theorem adapted_basis (N : Submodule R (Fin n → R)) (sat : Saturated N) :
    ∃ (B : Mat n R) (S : Set (Fin n)), IsUnit B.det ∧ markedSpan B S = N := by
  classical
  let e := Pi.basisFun R (Fin n)
  obtain ⟨m, snf⟩ := N.smithNormalForm e
  let B : Mat n R := e.toMatrix snf.bM
  have hB : ∀ i j, B i j = snf.bM j i := by
    intro i j
    exact Pi.basisFun_repr R (Fin n) _ _
  refine ⟨B, Set.range snf.f, ?_, ?_⟩
  · let : Invertible B := Module.Basis.invertibleToMatrix e snf.bM
    exact Matrix.isUnit_det_of_invertible B
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have ha : snf.a i ≠ 0 := by
        intro h
        have he : (snf.bN i : Fin n → R) = 0 := by rw [snf.snf, h, zero_smul]
        exact snf.bN.ne_zero i (Subtype.ext he)
      have hc : (fun k => B k (snf.f i)) = snf.bM (snf.f i) := funext (fun k => hB k _)
      change (fun k => B k (snf.f i)) ∈ N
      rw [hc]
      apply sat _ ha
      rw [← snf.snf]
      exact (snf.bN i).property
    · have hspan : Submodule.span R (Set.range (fun i => (snf.bN i : Fin n → R))) = N := by
        have he := congrArg (Submodule.map N.subtype) snf.bN.span_eq
        rw [Submodule.map_span, Submodule.map_subtype_top] at he
        rw [← Set.range_comp] at he
        exact he
      refine hspan.ge.trans ?_
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change (snf.bN i : Fin n → R) ∈ markedSpan B (Set.range snf.f)
      rw [snf.snf]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨snf.f i, ⟨i, rfl⟩, funext fun k => hB k _⟩

theorem records_nonempty (Q : Mat n R) (N : Submodule R (Fin n → R)) (sat : Saturated N) :
    (records Q N).Nonempty := by
  obtain ⟨B, S, hdet, hspan⟩ := adapted_basis N sat
  refine ⟨⟨S, fun i j => gram Q B i j, residue (gram Q B),
    PowerSeries.constantCoeff B.det⟩, B, hdet, hspan, ?_, rfl, rfl⟩
  intro i j
  rfl

theorem gram_mul (Q A B : Mat n R) : gram Q (A * B) = gram (gram Q A) B := by
  simp [gram, Matrix.transpose_mul, Matrix.mul_assoc]

theorem gram_one (Q : Mat n R) : gram Q 1 = Q := by
  simp [gram]

theorem det_gram (Q A : Mat n R) : (gram Q A).det = A.det * Q.det * A.det := by
  simp [gram, Matrix.det_mul, Matrix.det_transpose]

theorem markedSpan_mul (U B : Mat n R) (S : Set (Fin n)) :
    markedSpan (U * B) S = (markedSpan B S).map U.mulVecLin := by
  unfold markedSpan
  rw [Submodule.map_span, Set.image_image]
  rfl

theorem markedSpan_fixed {S : Set (Fin n)} {V : Mat n R}
    (hV : FixesColumns S V) (C : Mat n R) :
    markedSpan (C * V) S = markedSpan C S := by
  unfold markedSpan
  congr 1
  ext x
  constructor <;> rintro ⟨j, hj, rfl⟩
  · exact ⟨j, hj, funext fun i => (mul_apply_of_fixed hV C i j hj).symm⟩
  · exact ⟨j, hj, funext fun i => mul_apply_of_fixed hV C i j hj⟩

theorem records_subset_of_orbit (Q : Mat n R) (N P : Submodule R (Fin n → R))
    (h : OrbitEq Q N P) : records Q N ⊆ records Q P := by
  obtain ⟨U, hdU, hQU, hNP⟩ := h
  rintro d ⟨B, hdB, hBN, hB1, hB2, hB3⟩
  have hdet : (U * B).det = B.det := by rw [Matrix.det_mul, hdU, one_mul]
  have hgram : gram Q (U * B) = gram Q B := by rw [gram_mul, hQU]
  refine ⟨U * B, hdet ▸ hdB, ?_, ?_, ?_, ?_⟩
  · rw [markedSpan_mul, hBN, hNP]
  · simpa only [hgram] using hB1
  · simpa only [hgram] using hB2
  · simpa only [hdet] using hB3

theorem orbit_symm {Q : Mat n R} {N P : Submodule R (Fin n → R)}
    (h : OrbitEq Q N P) : OrbitEq Q P N := by
  obtain ⟨U, hd, hg, hNP⟩ := h
  have hu : IsUnit U.det := hd.symm ▸ isUnit_one
  have hinv := Matrix.nonsing_inv_mul U hu
  have hinv' := Matrix.mul_nonsing_inv U hu
  refine ⟨U⁻¹, ?_, ?_, ?_⟩
  · have hdet := congrArg Matrix.det hinv
    simpa only [Matrix.det_mul, hd, mul_one, Matrix.det_one] using hdet
  · calc
      gram Q U⁻¹ = gram (gram Q U) U⁻¹ := by rw [hg]
      _ = Q := by rw [← gram_mul, hinv', gram_one]
  · rw [← hNP, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, hinv, Matrix.mulVecLin_one,
      Submodule.map_id]

theorem det_one_of_residue_one {Q U : Mat n R} (hQ : IsUnit Q.det)
    (hu : gram Q U = Q) (hr : PowerSeries.constantCoeff U.det = 1) : U.det = 1 := by
  have hd := congrArg Matrix.det hu
  rw [det_gram] at hd
  have he : U.det * U.det = 1 := by
    apply mul_right_cancel₀ hQ.ne_zero
    calc
      U.det * U.det * Q.det = U.det * Q.det * U.det := by ac_rfl
      _ = 1 * Q.det := hd.trans (one_mul _).symm
  have hp : (U.det - 1) * (U.det + 1) = 0 := by
    calc
      _ = U.det * U.det - 1 := by ring
      _ = 0 := by rw [he, sub_self]
  rcases mul_eq_zero.mp hp with h | h
  · exact sub_eq_zero.mp h
  · have hm : U.det = -1 := eq_neg_of_add_eq_zero_left h
    rw [hm, map_neg, map_one] at hr
    exact False.elim (by norm_num at hr)

/-- A common basis record gives a congruence preserving the marked span.
The common residue determinant forces the isometry to have determinant one. -/
theorem orbit_of_common_record {Q : Mat n R} (symQ : Q.transpose = Q) (unitQ : IsUnit Q.det)
    {N P : Submodule R (Fin n → R)} {d : Record n} (hN : d ∈ records Q N)
    (hP : d ∈ records Q P) : OrbitEq Q N P := by
  obtain ⟨B, hdB, hBN, hB1, hB2, hB3⟩ := hN
  obtain ⟨C, hdC, hCP, hC1, hC2, hC3⟩ := hP
  have hCG : IsUnit (coefficient 0 (gram Q C)).det := by
    rw [coefficient_zero, residue_det, det_gram]
    exact PowerSeries.isUnit_iff_constantCoeff.mp ((hdC.mul unitQ).mul hdC)
  obtain ⟨V, hv0, hvS, hvG⟩ := lift_congruence (gram Q C) (gram Q B) d.marked
    (gram_symm Q C symQ) (gram_symm Q B symQ) hCG
    (by rw [coefficient_zero, coefficient_zero]; exact hC2.trans hB2.symm)
    (fun i hi j hj => (hC1 ⟨i, hi⟩ ⟨j, hj⟩).trans (hB1 ⟨i, hi⟩ ⟨j, hj⟩).symm)
  let U := C * V * B⁻¹
  have hUB : U * B = C * V := by
    dsimp [U]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdB, Matrix.mul_one]
  have huQ : gram Q U = Q := by
    change gram Q (C * V * B⁻¹) = Q
    rw [gram_mul, gram_mul Q C V, hvG, ← gram_mul, Matrix.mul_nonsing_inv B hdB, gram_one]
  have hu0 : PowerSeries.constantCoeff U.det = 1 := by
    have hVdet : PowerSeries.constantCoeff V.det = 1 := by
      rw [← residue_det, hv0, Matrix.det_one]
    have hp := congrArg (fun W : Mat n R => PowerSeries.constantCoeff W.det) hUB
    simp only [Matrix.det_mul, map_mul, hVdet, hC3, hB3, mul_one] at hp
    have hne : d.residueVolume ≠ 0 := by
      rw [← hB3]
      exact (PowerSeries.isUnit_iff_constantCoeff.mp hdB).ne_zero
    exact mul_right_cancel₀ hne (hp.trans (one_mul _).symm)
  refine ⟨U, det_one_of_residue_one unitQ huQ hu0, huQ, ?_⟩
  rw [← hBN, ← markedSpan_mul, hUB, markedSpan_fixed hvS, hCP]

end

end OMA.P_mo_283897

theorem OMA.solution : type_of% @OMA.S_mo_283897.main := by
  intro n Q symQ unitQ N P satN satP
  have hn := OMA.P_mo_283897.records_nonempty Q N satN
  refine ⟨hn, ⟨?_, ?_⟩⟩
  · intro h
    exact Set.Subset.antisymm
      (OMA.P_mo_283897.records_subset_of_orbit Q N P h)
      (OMA.P_mo_283897.records_subset_of_orbit Q P N (OMA.P_mo_283897.orbit_symm h))
  · intro h
    obtain ⟨d, hd⟩ := hn
    exact OMA.P_mo_283897.orbit_of_common_record symQ unitQ hd (h ▸ hd)
