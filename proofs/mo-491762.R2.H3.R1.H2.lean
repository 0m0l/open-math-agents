import OMAReductions.R_mo_491762_R2_H3_R1

/-!
Proof of `mo-491762.R2.H3.R1.H2`: for all `T ≥ 1` and `111 ≤ m ≤ 137`,
`0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff m`.

For each fixed `m`, `g_m(u) := (a u * a (u + 2) - a (u + 1) ^ 2).coeff m` agrees with a
rational polynomial of degree at most `2 * m`, so its `(2 * m + 1)`-th forward difference
vanishes identically. By induction on the degree, nonnegativity of the initial forward
differences `Δ^d g_m(0) ≥ 0` for `0 ≤ d ≤ 2 * m` implies `g_m(u) ≥ 0` for all `u : ℕ`.
The initial forward differences for all `m ∈ [111, 137]` are verified in the kernel via
base-`B` Kronecker substitution with binary-tree packing and unpacking.
-/

namespace OMA.P_mo_491762_R2_H3_R1_H2

open Finset Polynomial OMA.S_mo_491762

-- ============================================================================
-- Section 1: Pure computable Kronecker-substitution checker
-- ============================================================================

private def factListAux (k cur : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => cur :: factListAux (k + 1) (cur * (k + 1)) n

private def factList (n : ℕ) : List ℕ := factListAux 0 1 (n + 1)

private def nextPascalRowAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, x :: xs => (prev + x) :: nextPascalRowAux x xs

private def nextPascalRow (row : List ℕ) : List ℕ := nextPascalRowAux 0 row

private def initPascalRow (M : ℕ) : List ℕ := 1 :: List.replicate M 0

private def sqPows : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, p => p :: sqPows k (p * p)

private def mergePairs (p : ℕ) : List ℕ → List ℕ
  | a :: b :: rest => (a + b * p) :: mergePairs p rest
  | xs => xs

private def packPows : List ℕ → List ℕ → ℕ
  | [], xs => xs.headD 0
  | p :: ps, xs => packPows ps (mergePairs p xs)

private def splitPairsCap (p : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | 1, x :: _ => [x % p]
  | c + 2, x :: rest => (x % p) :: (x / p) :: splitPairsCap p c rest
  | _, [] => []

private def unpackLevels : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], xs => xs
  | (p, cap) :: rest, xs => unpackLevels rest (splitPairsCap p cap xs)

private def makeUnpackLevelsAux : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | p :: ps, cap => (p, cap) :: makeUnpackLevelsAux ps ((cap + 1) / 2)

private def makeUnpackLevels (pows : List ℕ) (need : ℕ) : List (ℕ × ℕ) :=
  (makeUnpackLevelsAux pows need).reverse

private def unpackFrom (pows : List ℕ) (topMod need x : ℕ) : List ℕ :=
  unpackLevels (makeUnpackLevels pows need) [x % topMod]

private def computeCRow (pows1 : List ℕ) (topMod1 factM2 : ℕ) (M : ℕ)
    (invFactM fMList row : List ℕ) : List ℕ :=
  let coeffs := List.zipWith (fun invf r => invf * (r * r)) invFactM row
  let P := packPows pows1 coeffs
  let raw := unpackFrom pows1 topMod1 (M + 1) (P * P)
  List.zipWith (fun ck fk => (ck * fk) / factM2) raw fMList

private def computeAPackedAux (pows1 : List ℕ) (topMod1 : ℕ) (pows2 : List ℕ)
    (factM2 M : ℕ) (invFactM fMList : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | rem + 1, row =>
    let crow := computeCRow pows1 topMod1 factM2 M invFactM fMList row
    let Ap := packPows pows2 crow
    Ap :: computeAPackedAux pows1 topMod1 pows2 factM2 M invFactM fMList rem (nextPascalRow row)

private def extractPosNeg (shift111 : ℕ) (pows2u : List ℕ) (topMod2u : ℕ) :
    List ℕ → List (List ℕ × List ℕ)
  | a0 :: a1 :: a2 :: rest =>
    let p := unpackFrom pows2u topMod2u 27 ((a0 * a2) / shift111)
    let q := unpackFrom pows2u topMod2u 27 ((a1 * a1) / shift111)
    (p, q) :: extractPosNeg shift111 pows2u topMod2u (a1 :: a2 :: rest)
  | _ => []

private def splitEOAux (even : Bool) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: xs =>
    let p := splitEOAux (!even) xs
    if even then (x :: p.1, 0 :: p.2) else (0 :: p.1, x :: p.2)

private def checkAllM (pows3 : List ℕ) (topMod3 E O : ℕ) (invFactD : List ℕ) :
    ℕ → ℕ → List (List ℕ × List ℕ) → Bool
  | 0, _, _ => true
  | rem + 1, m, rows =>
    let D := 2 * m
    let posCol := (rows.take (D + 1)).map (fun pq => pq.1.headD 0)
    let negCol := (rows.take (D + 1)).map (fun pq => pq.2.headD 0)
    let U := packPows pows3 (List.zipWith (· * ·) invFactD posCol)
    let V := packPows pows3 (List.zipWith (· * ·) invFactD negCol)
    let LHS := E * U + O * V
    let RHS := O * U + E * V
    let lLimbs := unpackFrom pows3 topMod3 (D + 1) LHS
    let rLimbs := unpackFrom pows3 topMod3 (D + 1) RHS
    let ok := List.all (List.zipWith (fun l r => Nat.ble r l) lLimbs rLimbs) id
    if ok then
      let nextRows := rows.map (fun pq => (pq.1.tail, pq.2.tail))
      checkAllM pows3 topMod3 E O invFactD rem (m + 1) nextRows
    else
      false

private def B1 : ℕ := 2 ^ 1900
private def B2 : ℕ := 2 ^ 2040
private def B3 : ℕ := 2 ^ 5740

private def fList274 : List ℕ := factList 274
private def fMList137 : List ℕ := fList274.take 138
private def factM137 : ℕ := fMList137.getLastD 1
private def invFactM137 : List ℕ := fMList137.map (fun f => factM137 / f)
private def invFactD274 : List ℕ := fList274.map (fun f => fList274.getLastD 1 / f)
private def As277 : List ℕ :=
  computeAPackedAux (sqPows 8 B1) (B1 ^ (2 ^ 8)) (sqPows 8 B2) (factM137 * factM137) 137
    invFactM137 fMList137 277 (initPascalRow 137)
private def rows275 : List (List ℕ × List ℕ) :=
  extractPosNeg (B2 ^ 111) (sqPows 5 B2) (B2 ^ (2 ^ 5)) As277
private def E274 : ℕ := packPows (sqPows 9 B3) (splitEOAux true invFactD274).1
private def O274 : ℕ := packPows (sqPows 9 B3) (splitEOAux true invFactD274).2

private def checkAll : Bool :=
  checkAllM (sqPows 9 B3) (B3 ^ (2 ^ 9)) E274 O274 invFactD274 27 111 rows275

private def checkStepABound : Bool :=
  let row := Nat.repeat nextPascalRow 276 (initPascalRow 137)
  let coeffs := List.zipWith (fun invf r => invf * (r * r)) invFactM137 row
  coeffs.all (fun x => Nat.ble x (2 ^ 945))

private def checkStepBBound : Bool :=
  let row := Nat.repeat nextPascalRow 276 (initPascalRow 137)
  let crow := computeCRow (sqPows 8 B1) (B1 ^ (2 ^ 8)) (factM137 * factM137) 137 invFactM137 fMList137 row
  crow.all (fun x => Nat.ble x (2 ^ 1014))

private theorem checkAll_eq_true : checkAll = true := by decide +kernel

private theorem checkStepABound_eq_true : checkStepABound = true := by decide +kernel

private theorem checkStepBBound_eq_true : checkStepBBound = true := by decide +kernel

private theorem fact274_lt : Nat.factorial 274 < 2 ^ 1845 := by decide +kernel

-- ============================================================================
-- Section 2: Mathematical definitions of coefficients and forward differences
-- ============================================================================

private def cNat (n k : ℕ) : ℕ :=
  ∑ i ∈ range (k + 1), n.choose i ^ 2 * n.choose (k - i) ^ 2 * k.choose i

private def posNat (m u : ℕ) : ℕ :=
  ∑ k ∈ range (m + 1), cNat u k * cNat (u + 2) (m - k)

private def negNat (m u : ℕ) : ℕ :=
  ∑ k ∈ range (m + 1), cNat (u + 1) k * cNat (u + 1) (m - k)

private def gapInt (m u : ℕ) : ℤ :=
  (posNat m u : ℤ) - (negNat m u : ℤ)

private lemma cNat_mono_left {n1 n2 : ℕ} (hn : n1 ≤ n2) (k : ℕ) :
    cNat n1 k ≤ cNat n2 k := by
  unfold cNat
  apply sum_le_sum
  intro i _
  have h1 : n1.choose i ≤ n2.choose i := Nat.choose_le_choose i hn
  have h2 : n1.choose (k - i) ≤ n2.choose (k - i) := Nat.choose_le_choose (k - i) hn
  gcongr

private lemma coeff_a_eq (n k : ℕ) : (a n).coeff k = (cNat n k : ℤ) := by
  let box := range (n + 1) ×ˢ range (n + 1)
  let d := Finset.HasAntidiagonal.antidiagonal k
  have hfilter : box.filter (fun ij => k = ij.1 + ij.2) = d ∩ box := by
    ext ij
    simp [d, eq_comm, and_comm]
  have h1 : (a n).coeff k =
      ∑ ij ∈ d, ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
    calc
      (a n).coeff k =
          ∑ ij ∈ box,
            if k = ij.1 + ij.2 then
              ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ)
            else 0 := by
        simp only [box, Finset.sum_product, a, finsetSum_coeff, coeff_C_mul_X_pow]
      _ = ∑ ij ∈ d ∩ box,
            ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
        rw [← sum_filter, hfilter]
      _ = ∑ ij ∈ d,
            ((n.choose ij.1 ^ 2 * n.choose ij.2 ^ 2 * (ij.1 + ij.2).choose ij.1 : ℕ) : ℤ) := by
        refine sum_subset inter_subset_left ?_
        intro ij hd hnot
        have hb : ij ∉ box := fun h => hnot (mem_inter.mpr ⟨hd, h⟩)
        simp only [box, mem_product, mem_range, not_and_or] at hb
        rcases hb with hi | hj
        · simp [Nat.choose_eq_zero_of_lt (show n < ij.1 by omega)]
        · simp [Nat.choose_eq_zero_of_lt (show n < ij.2 by omega)]
  rw [h1, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold cNat
  push_cast
  refine sum_congr rfl ?_
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.add_sub_cancel' hik]

private lemma coeff_gap_eq (T m : ℕ) (hT : 0 < T) :
    (a (T - 1) * a (T + 1) - a T ^ 2).coeff m = gapInt m (T - 1) := by
  have h1 : T - 1 + 1 = T := by omega
  have h2 : T - 1 + 2 = T + 1 := by omega
  rw [pow_two, coeff_sub, coeff_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold gapInt posNat negNat
  push_cast
  simp only [coeff_a_eq, h1, h2]

-- ============================================================================
-- Section 3: Polynomial degree bound and Newton forward-difference theorem
-- ============================================================================

private noncomputable def fallingPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | i + 1 => fallingPoly i * (Polynomial.X - Polynomial.C (i : ℚ))

private lemma fallingPoly_natDegree_le (i : ℕ) : (fallingPoly i).natDegree ≤ i := by
  induction i with
  | zero => simp [fallingPoly]
  | succ i ih =>
    simp only [fallingPoly]
    calc
      (fallingPoly i * (Polynomial.X - Polynomial.C (i : ℚ))).natDegree
          ≤ (fallingPoly i).natDegree + (Polynomial.X - Polynomial.C (i : ℚ)).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ i + 1 := by
        have hlin : (Polynomial.X - Polynomial.C (i : ℚ)).natDegree ≤ 1 := by
          exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
        omega

private lemma fallingPoly_eval_nat (i n : ℕ) :
    (fallingPoly i).eval (n : ℚ) = ((n.descFactorial i : ℕ) : ℚ) := by
  induction i with
  | zero => simp [fallingPoly]
  | succ i ih =>
    simp only [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ih, Nat.descFactorial_succ]
    by_cases hni : i ≤ n
    · have hsub : ((n - i : ℕ) : ℚ) = (n : ℚ) - (i : ℚ) := Nat.cast_sub hni
      push_cast
      rw [hsub]
      ring
    · have hlt : n < i := by omega
      have h0 : n.descFactorial i = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have hsub : n - i = 0 := by omega
      simp [h0, hsub]

private noncomputable def choosePoly (i : ℕ) : Polynomial ℚ :=
  Polynomial.C ((i.factorial : ℚ)⁻¹) * fallingPoly i

private lemma choosePoly_natDegree_le (i : ℕ) : (choosePoly i).natDegree ≤ i := by
  unfold choosePoly
  exact (Polynomial.natDegree_C_mul_le _ _).trans (fallingPoly_natDegree_le i)

private lemma choosePoly_eval_nat (i n : ℕ) :
    (choosePoly i).eval (n : ℚ) = ((n.choose i : ℕ) : ℚ) := by
  unfold choosePoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, fallingPoly_eval_nat,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hf : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  push_cast
  field_simp [hf]

private lemma cNat_poly (k : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ 2 * k ∧ ∀ n : ℕ, (cNat n k : ℚ) = P.eval (n : ℚ) := by
  refine ⟨∑ i ∈ range (k + 1),
    choosePoly i ^ 2 * choosePoly (k - i) ^ 2 * Polynomial.C ((k.choose i : ℕ) : ℚ), ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1 : (choosePoly i ^ 2).natDegree ≤ 2 * i := by
      calc
        (choosePoly i ^ 2).natDegree ≤ 2 * (choosePoly i).natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * i := Nat.mul_le_mul_left 2 (choosePoly_natDegree_le i)
    have h2 : (choosePoly (k - i) ^ 2).natDegree ≤ 2 * (k - i) := by
      calc
        (choosePoly (k - i) ^ 2).natDegree ≤ 2 * (choosePoly (k - i)).natDegree :=
          Polynomial.natDegree_pow_le
        _ ≤ 2 * (k - i) := Nat.mul_le_mul_left 2 (choosePoly_natDegree_le (k - i))
    calc
      (choosePoly i ^ 2 * choosePoly (k - i) ^ 2 * Polynomial.C ((k.choose i : ℕ) : ℚ)).natDegree
          ≤ (choosePoly i ^ 2 * choosePoly (k - i) ^ 2).natDegree +
            (Polynomial.C ((k.choose i : ℕ) : ℚ)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (choosePoly i ^ 2).natDegree + (choosePoly (k - i) ^ 2).natDegree + 0 := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_right Polynomial.natDegree_mul_le 0
      _ ≤ 2 * k := by omega
  · intro n
    unfold cNat
    rw [Polynomial.eval_finsetSum]
    push_cast
    refine sum_congr rfl ?_
    intro i _
    simp [choosePoly_eval_nat]

private lemma comp_add_C_natDegree_le (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ P.natDegree := by
  calc
    (P.comp (Polynomial.X + Polynomial.C c)).natDegree
        ≤ P.natDegree * (Polynomial.X + Polynomial.C c).natDegree := Polynomial.natDegree_comp_le
    _ ≤ P.natDegree * 1 := by
      apply Nat.mul_le_mul_left
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    _ = P.natDegree := mul_one _

private lemma gapInt_poly (m : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ 2 * m ∧ ∀ u : ℕ, (gapInt m u : ℚ) = P.eval (u : ℚ) := by
  have hc : ∀ k, ∃ P : Polynomial ℚ, P.natDegree ≤ 2 * k ∧ ∀ n : ℕ, (cNat n k : ℚ) = P.eval (n : ℚ) :=
    cNat_poly
  choose Pc hPc_deg hPc_eval using hc
  let Q : Polynomial ℚ :=
    ∑ k ∈ range (m + 1),
      (Pc k * (Pc (m - k)).comp (Polynomial.X + Polynomial.C 2) -
        (Pc k).comp (Polynomial.X + Polynomial.C 1) *
          (Pc (m - k)).comp (Polynomial.X + Polynomial.C 1))
  refine ⟨Q, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · calc
        (Pc k * (Pc (m - k)).comp (Polynomial.X + Polynomial.C 2)).natDegree
            ≤ (Pc k).natDegree + ((Pc (m - k)).comp (Polynomial.X + Polynomial.C 2)).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 2 * k + 2 * (m - k) :=
          Nat.add_le_add (hPc_deg k) ((comp_add_C_natDegree_le _ _).trans (hPc_deg (m - k)))
        _ = 2 * m := by omega
    · calc
        ((Pc k).comp (Polynomial.X + Polynomial.C 1) *
            (Pc (m - k)).comp (Polynomial.X + Polynomial.C 1)).natDegree
            ≤ ((Pc k).comp (Polynomial.X + Polynomial.C 1)).natDegree +
              ((Pc (m - k)).comp (Polynomial.X + Polynomial.C 1)).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 2 * k + 2 * (m - k) :=
          Nat.add_le_add ((comp_add_C_natDegree_le _ _).trans (hPc_deg k))
            ((comp_add_C_natDegree_le _ _).trans (hPc_deg (m - k)))
        _ = 2 * m := by omega
  · intro u
    unfold gapInt posNat negNat
    rw [Polynomial.eval_finsetSum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl ?_
    intro k _
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [hPc_eval k u, hPc_eval (m - k) (u + 2), hPc_eval k (u + 1), hPc_eval (m - k) (u + 1)]
    push_cast
    ring

private def fdiff (g : ℕ → ℤ) (u : ℕ) : ℤ := g (u + 1) - g u

private def fdiffIter (d : ℕ) (g : ℕ → ℤ) : ℕ → ℤ := fdiff^[d] g

private lemma fdiffIter_succ (d : ℕ) (g : ℕ → ℤ) :
    fdiffIter (d + 1) g = fdiffIter d (fdiff g) := by
  unfold fdiffIter
  exact Function.iterate_succ_apply fdiff d g

private lemma poly_diff_natDegree_le (P : Polynomial ℚ) (D : ℕ) (hD : P.natDegree ≤ D + 1) :
    (P.comp (Polynomial.X + 1) - P).natDegree ≤ D := by
  have hP : P = ∑ k ∈ range (D + 2), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    exact Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => by
      have hgt : P.natDegree < k := by
        simp only [mem_range] at hnot
        omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hcomp : P.comp (Polynomial.X + 1) - P =
      ∑ k ∈ range (D + 2),
        Polynomial.C (P.coeff k) * ((Polynomial.X + 1) ^ k - Polynomial.X ^ k) := by
    conv_lhs => rw [hP]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine sum_congr rfl ?_
    intro k _
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring
  rw [hcomp]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hkD : k ≤ D + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  cases k with
  | zero => simp
  | succ r =>
    have hexp : (Polynomial.X + (1 : Polynomial ℚ)) ^ (r + 1) - Polynomial.X ^ (r + 1) =
        ∑ j ∈ range (r + 1),
          Polynomial.X ^ j * 1 ^ (r + 1 - j) * Polynomial.C (((r + 1).choose j : ℕ) : ℚ) := by
      rw [add_pow, Finset.sum_range_succ]
      simp
    rw [hexp]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [one_pow, mul_one]
    calc
      (Polynomial.X ^ j * Polynomial.C (((r + 1).choose j : ℕ) : ℚ)).natDegree
          ≤ (Polynomial.X ^ j).natDegree + (Polynomial.C (((r + 1).choose j : ℕ) : ℚ)).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ D := by
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]
        omega

private lemma fdiffIter_zero_of_poly :
    ∀ (D : ℕ) (g : ℕ → ℤ) (P : Polynomial ℚ),
      P.natDegree ≤ D → (∀ u : ℕ, (g u : ℚ) = P.eval (u : ℚ)) →
      ∀ u : ℕ, fdiffIter (D + 1) g u = 0
  | 0, g, P, hD, heval, u => by
    have hconst : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hD)
    have hq : ((g (u + 1) : ℚ)) = (g u : ℚ) := by
      rw [heval (u + 1), heval u, hconst]
      simp
    have hg : g (u + 1) = g u := Int.cast_injective hq
    simp [fdiffIter, fdiff, hg]
  | D + 1, g, P, hD, heval, u => by
    rw [fdiffIter_succ]
    let Q := P.comp (Polynomial.X + 1) - P
    have hQdeg : Q.natDegree ≤ D := poly_diff_natDegree_le P D hD
    have hQeval : ∀ v : ℕ, (fdiff g v : ℚ) = Q.eval (v : ℚ) := by
      intro v
      simp only [fdiff, Q, Int.cast_sub, heval, Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      push_cast
      rfl
    exact fdiffIter_zero_of_poly D (fdiff g) Q hQdeg hQeval u

private lemma newton_nonneg :
    ∀ (D : ℕ) (g : ℕ → ℤ),
      (∀ u : ℕ, fdiffIter (D + 1) g u = 0) →
      (∀ d ≤ D, 0 ≤ fdiffIter d g 0) →
      ∀ u : ℕ, 0 ≤ g u
  | 0, g, hvanish, hdiff, u => by
    have h0 : 0 ≤ g 0 := hdiff 0 le_rfl
    induction u with
    | zero => exact h0
    | succ u ih =>
      have hv : fdiff g u = 0 := hvanish u
      unfold fdiff at hv
      omega
  | D + 1, g, hvanish, hdiff, u => by
    have hstep : ∀ v : ℕ, 0 ≤ fdiff g v := by
      apply newton_nonneg D (fdiff g)
      · intro v
        have hv := hvanish v
        rwa [fdiffIter_succ] at hv
      · intro d hd
        have hd' := hdiff (d + 1) (by omega)
        rwa [fdiffIter_succ] at hd'
    have h0 : 0 ≤ g 0 := hdiff 0 (Nat.zero_le _)
    induction u with
    | zero => exact h0
    | succ u ih =>
      have hs := hstep u
      simp only [fdiff] at hs
      omega

private lemma fdiffIter_formula (d : ℕ) (g : ℕ → ℤ) (u : ℕ) :
    fdiffIter d g u =
      ∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) * g (u + j) := by
  induction d generalizing g u with
  | zero =>
    simp [fdiffIter]
  | succ d ih =>
    rw [fdiffIter_succ]
    have h1 : fdiffIter d (fdiff g) u =
        (∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) * g (u + 1 + j)) -
        (∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) * g (u + j)) := by
      rw [ih (fdiff g) u]
      simp only [fdiff, mul_sub, Finset.sum_sub_distrib]
      congr 1
      refine sum_congr rfl ?_
      intro j _
      rw [show u + j + 1 = u + 1 + j by omega]
    rw [h1]
    have hsplit_rhs :
        ∑ j ∈ range (d + 2), (-1 : ℤ) ^ (d + 1 - j) * ((d + 1).choose j : ℤ) * g (u + j) =
        (-1 : ℤ) ^ (d + 1) * g u +
        (∑ j ∈ range d,
          (-1 : ℤ) ^ (d - j) * ((d + 1).choose (j + 1) : ℤ) * g (u + (j + 1))) +
        g (u + (d + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_zero, Nat.choose_zero_right, add_zero, Nat.succ_sub_succ_eq_sub]
      ring
    have hsplit_a :
        ∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) * g (u + 1 + j) =
        (∑ j ∈ range d, (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) * g (u + (j + 1))) +
        g (u + (d + 1)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
      have heq1 : u + 1 + d = u + (d + 1) := by omega
      rw [heq1]
      congr 1
      refine sum_congr rfl ?_
      intro j _
      rw [show u + 1 + j = u + (j + 1) by omega]
    have hsplit_b :
        ∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) * g (u + j) =
        (-1 : ℤ) ^ d * g u +
        ∑ j ∈ range d, (-1 : ℤ) ^ (d - (j + 1)) * (d.choose (j + 1) : ℤ) * g (u + (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
      ring
    rw [hsplit_rhs, hsplit_a, hsplit_b]
    have hmid :
        (∑ j ∈ range d, (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) * g (u + (j + 1))) -
        (∑ j ∈ range d, (-1 : ℤ) ^ (d - (j + 1)) * (d.choose (j + 1) : ℤ) * g (u + (j + 1))) =
        ∑ j ∈ range d, (-1 : ℤ) ^ (d - j) * ((d + 1).choose (j + 1) : ℤ) * g (u + (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl ?_
      intro j hj
      have hjd : j < d := mem_range.mp hj
      have hpow : (-1 : ℤ) ^ (d - j) = -((-1 : ℤ) ^ (d - (j + 1))) := by
        rw [show d - j = d - (j + 1) + 1 by omega, pow_succ]
        ring
      have hch : ((d + 1).choose (j + 1) : ℤ) = (d.choose j : ℤ) + (d.choose (j + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ d j
      rw [hch, hpow]
      ring
    have hpow0 : (-1 : ℤ) ^ (d + 1) = -((-1 : ℤ) ^ d) := by rw [pow_succ]; ring
    rw [hpow0]
    linarith [hmid]

-- ============================================================================
-- Section 4: Base-B polynomial evaluation and pack/unpack soundness
-- ============================================================================

private def evalPoly (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + B * evalPoly B xs

private lemma evalPoly_eq_sum (B : ℕ) (xs : List ℕ) :
    evalPoly B xs = ∑ i ∈ range xs.length, xs.getD i 0 * B ^ i := by
  induction xs with
  | nil => simp [evalPoly]
  | cons x xs ih =>
    simp only [evalPoly, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    rw [pow_succ']
    ring

private lemma evalPoly_mergePairs (p : ℕ) (xs : List ℕ) :
    evalPoly (p * p) (mergePairs p xs) = evalPoly p xs := by
  match xs with
  | [] => simp [mergePairs, evalPoly]
  | [a] => simp [mergePairs, evalPoly]
  | a :: b :: rest =>
    simp only [mergePairs, evalPoly]
    rw [evalPoly_mergePairs p rest]
    ring

private lemma mergePairs_length_le (p : ℕ) (xs : List ℕ) :
    (mergePairs p xs).length ≤ (xs.length + 1) / 2 := by
  match xs with
  | [] => simp [mergePairs]
  | [a] => simp [mergePairs]
  | a :: b :: rest =>
    simp only [mergePairs, List.length_cons]
    have ih := mergePairs_length_le p rest
    omega

private lemma packPows_eq_evalPoly :
    ∀ (k : ℕ) (B : ℕ) (xs : List ℕ), xs.length ≤ 2 ^ k →
      packPows (sqPows k B) xs = evalPoly B xs
  | 0, B, xs, hlen => by
    cases xs with
    | nil => simp [sqPows, packPows, evalPoly]
    | cons x rest =>
      cases rest with
      | nil => simp [sqPows, packPows, evalPoly]
      | cons y _ => simp at hlen
  | k + 1, B, xs, hlen => by
    simp only [sqPows, packPows]
    have hlen' : (mergePairs B xs).length ≤ 2 ^ k := by
      have hm := mergePairs_length_le B xs
      rw [pow_succ'] at hlen
      omega
    rw [packPows_eq_evalPoly k (B * B) (mergePairs B xs) hlen', evalPoly_mergePairs]

private lemma splitPairsCap_spec (p cap X : ℕ) (_hp : 0 < p) (xs : List ℕ)
    (hcap : cap ≤ 2 * xs.length)
    (hxs : ∀ j < xs.length, xs.getD j 0 = (X / (p * p) ^ j) % (p * p)) :
    (splitPairsCap p cap xs).length = cap ∧
    ∀ i < cap, (splitPairsCap p cap xs).getD i 0 = (X / p ^ i) % p := by
  induction cap using Nat.strong_induction_on generalizing X xs with
  | h cap ih =>
    match cap, xs with
    | 0, _ => simp [splitPairsCap]
    | 1, x :: rest =>
      refine ⟨by simp [splitPairsCap], ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hx := hxs 0 (by simp)
      simp only [List.getD_cons_zero, pow_zero, Nat.div_one] at hx
      simp only [splitPairsCap, List.getD_cons_zero, pow_zero, Nat.div_one, hx]
      exact Nat.mod_mul_left_mod X p p
    | 1, [] => simp at hcap
    | c + 2, x :: rest =>
      have hx0 : x = X % (p * p) := by
        have h := hxs 0 (by simp)
        simpa using h
      have hrest : ∀ j < rest.length, rest.getD j 0 = ((X / (p * p)) / (p * p) ^ j) % (p * p) := by
        intro j hj
        have h := hxs (j + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at h
        rw [h, pow_succ', Nat.div_div_eq_div_mul]
      have hsub := ih c (by omega) (X / (p * p)) rest (by simp at hcap; omega) hrest
      refine ⟨by simp [splitPairsCap, hsub.1], ?_⟩
      intro i hi
      match i with
      | 0 =>
        simp only [splitPairsCap, List.getD_cons_zero, pow_zero, Nat.div_one, hx0]
        exact Nat.mod_mul_left_mod X p p
      | 1 =>
        simp only [splitPairsCap, List.getD_cons_succ, List.getD_cons_zero, pow_one, hx0]
        rw [Nat.mod_mul_left_div_self]
      | i' + 2 =>
        simp only [splitPairsCap, List.getD_cons_succ]
        rw [hsub.2 i' (by omega), Nat.div_div_eq_div_mul,
          show p * p * p ^ i' = p ^ (i' + 2) by rw [pow_succ', pow_succ']; ring]
    | c + 2, [] => simp at hcap

-- Require 1 ≤ need in unpackFrom_spec so k=0 is exact.
private lemma unpackFrom_spec (k B need X : ℕ) (hB : 0 < B) (hne : 1 ≤ need) (hneed : need ≤ 2 ^ k) :
    (unpackFrom (sqPows k B) (B ^ (2 ^ k)) need X).length = need ∧
    ∀ i < need, (unpackFrom (sqPows k B) (B ^ (2 ^ k)) need X).getD i 0 = (X / B ^ i) % B := by
  unfold unpackFrom makeUnpackLevels
  induction k generalizing B need with
  | zero =>
    have hn1 : need = 1 := by omega
    subst hn1
    simp only [sqPows, makeUnpackLevelsAux, List.reverse_nil, unpackLevels, pow_zero, pow_one]
    refine ⟨rfl, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ k ih =>
    simp only [sqPows, makeUnpackLevelsAux, List.reverse_cons]
    have happ : ∀ (ls : List (ℕ × ℕ)) (x : ℕ × ℕ) (ys : List ℕ),
        unpackLevels (ls ++ [x]) ys = splitPairsCap x.1 x.2 (unpackLevels ls ys) := by
      intro ls x ys
      induction ls generalizing ys with
      | nil => rfl
      | cons hd tl iht => exact iht _
    rw [happ]
    have hpow : B ^ (2 ^ (k + 1)) = (B * B) ^ (2 ^ k) := by
      rw [pow_succ', pow_mul, sq]
    rw [hpow]
    have hne' : 1 ≤ (need + 1) / 2 := by omega
    have hneed' : (need + 1) / 2 ≤ 2 ^ k := by rw [pow_succ'] at hneed; omega
    have hprev := ih (B * B) ((need + 1) / 2) (Nat.mul_pos hB hB) hne' hneed'
    apply splitPairsCap_spec B need X hB _ (by rw [hprev.1]; omega)
    intro j hj
    exact hprev.2 j (by omega)

private lemma sum_mul_pow_div_mod (B : ℕ) (f : ℕ → ℕ) (L : ℕ)
    (hf : ∀ k < L, f k < B) (r : ℕ) :
    ((∑ k ∈ range L, f k * B ^ k) / B ^ r) % B = if r < L then f r else 0 := by
  induction L generalizing f r with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hpull : ∑ k ∈ range L, f (k + 1) * B ^ (k + 1) =
        B * ∑ k ∈ range L, f (k + 1) * B ^ k := by
      rw [Finset.mul_sum]
      refine sum_congr rfl ?_
      intro k _
      rw [pow_succ']
      ring
    rw [hpull]
    have h0 : f 0 < B := hf 0 (Nat.succ_pos L)
    have hB : 0 < B := Nat.pos_of_ne_zero (by omega)
    cases r with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.succ_pos, if_true]
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ r =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, add_comm,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
      have hrec := ih (fun k => f (k + 1)) (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk)) r
      rw [hrec]
      by_cases hr : r < L
      · simp [hr]
      · simp [hr, show ¬ (r + 1 < L + 1) by omega]

private lemma sum_mul_sum_pow (B L1 L2 : ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ range L1, f i * B ^ i) * (∑ j ∈ range L2, g j * B ^ j) =
      ∑ k ∈ range (L1 + L2),
        (∑ i ∈ range (k + 1), (if i < L1 then f i else 0) * (if k - i < L2 then g (k - i) else 0)) * B ^ k := by
  have h1 : (∑ i ∈ range L1, f i * B ^ i) * (∑ j ∈ range L2, g j * B ^ j) =
      ∑ ij ∈ range L1 ×ˢ range L2, (f ij.1 * g ij.2) * B ^ (ij.1 + ij.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine sum_congr rfl ?_
    intro i _
    refine sum_congr rfl ?_
    intro j _
    rw [pow_add]
    ring
  rw [h1]
  have h2 : ∑ k ∈ range (L1 + L2),
      (∑ i ∈ range (k + 1), (if i < L1 then f i else 0) * (if k - i < L2 then g (k - i) else 0)) * B ^ k =
      ∑ k ∈ range (L1 + L2),
        ∑ ij ∈ (range L1 ×ˢ range L2).filter (fun ij => ij.1 + ij.2 = k),
          (f ij.1 * g ij.2) * B ^ (ij.1 + ij.2) := by
    refine sum_congr rfl ?_
    intro k _
    rw [Finset.sum_mul]
    have hbij : ∑ ij ∈ (range L1 ×ˢ range L2).filter (fun ij => ij.1 + ij.2 = k),
        (f ij.1 * g ij.2) * B ^ (ij.1 + ij.2) =
        ∑ i ∈ (range (k + 1)).filter (fun i => i < L1 ∧ k - i < L2),
          (f i * g (k - i)) * B ^ k := by
      refine Finset.sum_nbij' (fun ij => ij.1) (fun i => (i, k - i)) ?_ ?_ ?_ ?_ ?_
      · intro ij hij
        simp only [mem_filter, mem_product, mem_range] at hij ⊢
        omega
      · intro i hi
        simp only [mem_filter, mem_product, mem_range] at hi ⊢
        exact ⟨⟨hi.2.1, hi.2.2⟩, by omega⟩
      · intro ij hij
        simp only [mem_filter, mem_product, mem_range] at hij
        apply Prod.ext
        · rfl
        · dsimp only; omega
      · intro i _
        simp
      · intro ij hij
        simp only [mem_filter] at hij
        have heq : k - ij.1 = ij.2 := by omega
        rw [hij.2, heq]
    rw [hbij, Finset.sum_filter]
    refine sum_congr rfl ?_
    intro i _
    by_cases h1' : i < L1 <;> by_cases h2' : k - i < L2 <;> simp [h1', h2']
  rw [h2, ← Finset.sum_fiberwise_of_maps_to (g := fun ij : ℕ × ℕ => ij.1 + ij.2)]
  intro ij hij
  simp only [mem_product, mem_range] at hij ⊢
  omega

-- ============================================================================
-- Section 5: List helpers and exact specifications of Steps A, B, C
-- ============================================================================

private lemma getD_zipWith {α β γ : Type} (f : α → β → γ) (d : γ) (da : α) (db : β)
    (xs : List α) (ys : List β) (i : ℕ) (hi : i < min xs.length ys.length) :
    (List.zipWith f xs ys).getD i d = f (xs.getD i da) (ys.getD i db) := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp at hi
    | cons y ys =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        apply ih
        simp only [List.length_cons] at hi
        omega

private lemma getD_map {α β : Type} (f : α → β) (da : α) (db : β) (xs : List α) (i : ℕ)
    (hi : i < xs.length) :
    (xs.map f).getD i db = f (xs.getD i da) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.map_cons, List.getD_cons_succ]
      apply ih
      simp only [List.length_cons] at hi
      omega

private lemma getD_take {α : Type} (d : α) (n : ℕ) (xs : List α) (i : ℕ) (hi : i < n) :
    (xs.take n).getD i d = xs.getD i d := by
  induction n generalizing xs i with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.take_succ_cons, List.getD_cons_succ]
        exact ih xs i (by omega)

private lemma getD_tail {α : Type} (d : α) (xs : List α) (i : ℕ) :
    xs.tail.getD i d = xs.getD (i + 1) d := by
  cases xs with
  | nil => simp
  | cons x xs => simp

private lemma all_eq_true_getD {α : Type} (p : α → Bool) (d : α) (xs : List α)
    (h : xs.all p = true) (i : ℕ) (hi : i < xs.length) : p (xs.getD i d) = true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simp only [List.getD_cons_succ]
      exact ih h.2 i (by simp at hi; omega)

private lemma factListAux_spec (k cur len : ℕ) (hcur : cur = k.factorial) :
    (factListAux k cur len).length = len ∧
    ∀ i < len, (factListAux k cur len).getD i 0 = (k + i).factorial := by
  induction len generalizing k cur with
  | zero => simp [factListAux]
  | succ len ih =>
    have hnext : cur * (k + 1) = (k + 1).factorial := by
      rw [hcur, Nat.factorial_succ, mul_comm]
    have hrec := ih (k + 1) (cur * (k + 1)) hnext
    refine ⟨by simp [factListAux, hrec.1], ?_⟩
    intro i hi
    cases i with
    | zero => simpa [factListAux] using hcur
    | succ i =>
      simp only [factListAux, List.getD_cons_succ]
      rw [hrec.2 i (by omega), show k + 1 + i = k + (i + 1) by omega]

private lemma factList_spec (N : ℕ) :
    (factList N).length = N + 1 ∧ ∀ i ≤ N, (factList N).getD i 0 = i.factorial := by
  unfold factList
  have h := factListAux_spec 0 1 (N + 1) rfl
  refine ⟨h.1, ?_⟩
  intro i hi
  simpa using h.2 i (by omega)

private lemma getD_congr_default {α : Type} (d1 d2 : α) (xs : List α) (i : ℕ) (hi : i < xs.length) :
    xs.getD i d1 = xs.getD i d2 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma headD_eq_getD0 {α : Type} (xs : List α) (d : α) : xs.headD d = xs.getD 0 d := by
  cases xs <;> rfl

private lemma getLastD_eq_getD {α : Type} (d : α) (xs : List α) (hne : 0 < xs.length) :
    xs.getLastD d = xs.getD (xs.length - 1) d := by
  induction xs generalizing d with
  | nil => simp at hne
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      have hstep : (x :: y :: ys).getLastD d = (y :: ys).getLastD x := rfl
      rw [hstep, ih x (Nat.succ_pos _)]
      simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ]
      exact getD_congr_default x d (y :: ys) ys.length (Nat.lt_succ_self _)

private lemma factList_getLastD (N : ℕ) : (factList N).getLastD 1 = N.factorial := by
  have hs := factList_spec N
  have hne : 0 < (factList N).length := by omega
  rw [getLastD_eq_getD 1 (factList N) hne]
  have h0 : (factList N).getD ((factList N).length - 1) 1 = (factList N).getD ((factList N).length - 1) 0 := by
    have hlt : (factList N).length - 1 < (factList N).length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [h0, hs.1, Nat.add_sub_cancel]
  exact hs.2 N le_rfl

private lemma nextPascalRowAux_spec (prev : ℕ) (xs : List ℕ) :
    (nextPascalRowAux prev xs).length = xs.length ∧
    ∀ i < xs.length,
      (nextPascalRowAux prev xs).getD i 0 =
        (match i with | 0 => prev | j + 1 => xs.getD j 0) + xs.getD i 0 := by
  induction xs generalizing prev with
  | nil => simp [nextPascalRowAux]
  | cons x xs ih =>
    have hrec := ih x
    refine ⟨by simp [nextPascalRowAux, hrec.1], ?_⟩
    intro i hi
    cases i with
    | zero => simp [nextPascalRowAux]
    | succ i =>
      simp only [nextPascalRowAux, List.getD_cons_succ]
      rw [hrec.2 i (by simp at hi; omega)]
      cases i with
      | zero => simp
      | succ j => simp

private lemma pascalRow_spec (M n : ℕ) :
    (Nat.repeat nextPascalRow n (initPascalRow M)).length = M + 1 ∧
    ∀ i ≤ M, (Nat.repeat nextPascalRow n (initPascalRow M)).getD i 0 = n.choose i := by
  induction n with
  | zero =>
    refine ⟨by simp [Nat.repeat, initPascalRow], ?_⟩
    intro i hi
    cases i with
    | zero => simp [Nat.repeat, initPascalRow]
    | succ j =>
      simp only [Nat.repeat, initPascalRow, List.getD_cons_succ, Nat.choose_zero_succ]
      have hj : j < M := by omega
      simp [List.getD_eq_getElem?_getD, hj]
  | succ n ih =>
    simp only [Nat.repeat]
    have hstep := nextPascalRowAux_spec 0 (Nat.repeat nextPascalRow n (initPascalRow M))
    refine ⟨by rw [nextPascalRow, hstep.1, ih.1], ?_⟩
    intro i hi
    rw [nextPascalRow, hstep.2 i (by rw [ih.1]; omega)]
    cases i with
    | zero =>
      dsimp only
      rw [ih.2 0 (Nat.zero_le _)]
      simp
    | succ j =>
      dsimp only
      rw [ih.2 j (by omega), ih.2 (j + 1) hi, Nat.choose_succ_succ]

private lemma invFact_mul_choose (M k i : ℕ) (hk : k ≤ M) (hik : i ≤ k) :
    (M.factorial / i.factorial) * (M.factorial / (k - i).factorial) * k.factorial =
      M.factorial * M.factorial * k.choose i := by
  have hd1 : i.factorial ∣ M.factorial := Nat.factorial_dvd_factorial (by omega)
  have hd2 : (k - i).factorial ∣ M.factorial := Nat.factorial_dvd_factorial (by omega)
  have hpos : 0 < i.factorial * (k - i).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (M.factorial / i.factorial) * (M.factorial / (k - i).factorial) * k.factorial *
        (i.factorial * (k - i).factorial)
        = ((M.factorial / i.factorial) * i.factorial) *
          ((M.factorial / (k - i).factorial) * (k - i).factorial) * k.factorial := by ring
    _ = M.factorial * M.factorial * k.factorial := by
      rw [Nat.div_mul_cancel hd1, Nat.div_mul_cancel hd2]
    _ = M.factorial * M.factorial * (k.choose i * (i.factorial * (k - i).factorial)) := by
      rw [← Nat.choose_mul_factorial_mul_factorial hik]
      ring
    _ = M.factorial * M.factorial * k.choose i * (i.factorial * (k - i).factorial) := by ring

private lemma fMList137_spec :
    fMList137.length = 138 ∧ ∀ i ≤ 137, fMList137.getD i 0 = i.factorial := by
  have hf274 := factList_spec 274
  refine ⟨by simp [fMList137, fList274, hf274.1], ?_⟩
  intro i hi
  simp only [fMList137, fList274]
  rw [getD_take 0 138 _ i (by omega), hf274.2 i (by omega)]

private lemma pow2_pos (n : ℕ) : 0 < (2 : ℕ) ^ n := Nat.pow_pos Nat.zero_lt_two

private lemma getLastD_eq_getD_zero (xs : List ℕ) (n : ℕ) (hlen : xs.length = n + 1) :
    xs.getLastD 1 = xs.getD n 0 := by
  rw [getLastD_eq_getD 1 xs (by omega), getD_congr_default 1 0 xs (xs.length - 1) (by omega),
    hlen, Nat.add_sub_cancel]

private lemma factM137_eq : factM137 = Nat.factorial 137 :=
  (getLastD_eq_getD_zero fMList137 137 fMList137_spec.1).trans (fMList137_spec.2 137 le_rfl)

private lemma invFactM137_spec :
    invFactM137.length = 138 ∧ ∀ i ≤ 137, invFactM137.getD i 0 = Nat.factorial 137 / i.factorial := by
  have hfM := fMList137_spec
  refine ⟨by simp [invFactM137, hfM.1], ?_⟩
  intro i hi
  unfold invFactM137
  rw [getD_map _ 0 0 _ i (by omega), hfM.2 i hi, factM137_eq]

private lemma stepA_coeff_le (n i : ℕ) (hn : n ≤ 276) (hi : i ≤ 137) :
    (Nat.factorial 137 / i.factorial) * (n.choose i * n.choose i) ≤ 2 ^ 945 := by
  have hchk := checkStepABound_eq_true
  unfold checkStepABound at hchk
  dsimp only at hchk
  have hinv := invFactM137_spec
  have hrow := pascalRow_spec 137 276
  have hall := all_eq_true_getD _ 0 _ hchk i (by rw [List.length_zipWith, hinv.1, hrow.1]; omega)
  rw [getD_zipWith _ 0 0 0 _ _ i (by rw [hinv.1, hrow.1]; omega),
    hinv.2 i hi, hrow.2 i hi] at hall
  have hle : (Nat.factorial 137 / i.factorial) * ((276 : ℕ).choose i * (276 : ℕ).choose i) ≤ 2 ^ 945 :=
    Nat.le_of_ble_eq_true hall
  have hch : n.choose i ≤ (276 : ℕ).choose i := Nat.choose_le_choose i hn
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hch hch)).trans hle

private lemma computeCRow_spec (B : ℕ) (hB : 2 ^ 1900 ≤ B) (n : ℕ) (hn : n ≤ 276) (row : List ℕ)
    (hrow_len : row.length = 138) (hrow_eq : ∀ i ≤ 137, row.getD i 0 = n.choose i) :
    (computeCRow (sqPows 8 B) (B ^ (2 ^ 8)) (factM137 * factM137) 137 invFactM137 fMList137 row).length = 138 ∧
    ∀ k ≤ 137,
      (computeCRow (sqPows 8 B) (B ^ (2 ^ 8)) (factM137 * factM137) 137 invFactM137 fMList137 row).getD k 0 = cNat n k := by
  have hfM := fMList137_spec
  have hinvM := invFactM137_spec
  let coeffs := List.zipWith (fun invf r => invf * (r * r)) invFactM137 row
  have hcoeffs_len : coeffs.length = 138 := by rw [List.length_zipWith, hinvM.1, hrow_len]; rfl
  have hcoeffs_get : ∀ i ≤ 137,
      coeffs.getD i 0 = (Nat.factorial 137 / i.factorial) * (n.choose i * n.choose i) := by
    intro i hi
    rw [getD_zipWith _ 0 0 0 _ _ i (by rw [hinvM.1, hrow_len]; omega),
      hinvM.2 i hi, hrow_eq i hi]
  let P := packPows (sqPows 8 B) coeffs
  have hP : P = ∑ i ∈ range 138, coeffs.getD i 0 * B ^ i := by
    unfold P
    rw [packPows_eq_evalPoly 8 B coeffs (by rw [hcoeffs_len]; decide), evalPoly_eq_sum, hcoeffs_len]
  have hP2 : P * P = ∑ k ∈ range 276,
      (∑ i ∈ range (k + 1),
        (if i < 138 then coeffs.getD i 0 else 0) *
        (if k - i < 138 then coeffs.getD (k - i) 0 else 0)) * B ^ k := by
    rw [hP, sum_mul_sum_pow]
  have hconv_lt : ∀ k < 276,
      (∑ i ∈ range (k + 1),
        (if i < 138 then coeffs.getD i 0 else 0) *
        (if k - i < 138 then coeffs.getD (k - i) 0 else 0)) < B := by
    intro k hk
    have hlt1900 :
        (∑ i ∈ range (k + 1),
          (if i < 138 then coeffs.getD i 0 else 0) *
          (if k - i < 138 then coeffs.getD (k - i) 0 else 0)) < 2 ^ 1900 := by
      calc
        ∑ i ∈ range (k + 1),
            (if i < 138 then coeffs.getD i 0 else 0) *
            (if k - i < 138 then coeffs.getD (k - i) 0 else 0)
            ≤ ∑ _i ∈ range (k + 1), (2 ^ 945) * (2 ^ 945) := by
          apply sum_le_sum
          intro i _
          apply Nat.mul_le_mul
          · split_ifs with hi
            · rw [hcoeffs_get i (Nat.lt_succ_iff.mp hi)]; exact stepA_coeff_le n i hn (Nat.lt_succ_iff.mp hi)
            · exact Nat.zero_le _
          · split_ifs with hki
            · rw [hcoeffs_get (k - i) (Nat.lt_succ_iff.mp hki)]; exact stepA_coeff_le n (k - i) hn (Nat.lt_succ_iff.mp hki)
            · exact Nat.zero_le _
        _ = (k + 1) * (2 ^ 945 * 2 ^ 945) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ 276 * (2 ^ 945 * 2 ^ 945) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
        _ < 2 ^ 1900 := by
          have h276 : 276 < 2 ^ 10 := by decide
          have heq : 2 ^ 10 * (2 ^ 945 * 2 ^ 945) = 2 ^ 1900 := by
            rw [← pow_add, ← pow_add, show 10 + (945 + 945) = 1900 from rfl]
          have hpos : 0 < 2 ^ 945 * 2 ^ 945 :=
            Nat.mul_pos (pow2_pos 945) (pow2_pos 945)
          exact (Nat.mul_lt_mul_of_pos_right h276 hpos).trans_eq heq
    exact Nat.lt_of_lt_of_le hlt1900 hB
  have hBpos : 0 < B := Nat.lt_of_lt_of_le (pow2_pos 1900) hB
  let raw := unpackFrom (sqPows 8 B) (B ^ (2 ^ 8)) 138 (P * P)
  have hraw : raw.length = 138 ∧ ∀ i < 138, raw.getD i 0 = (P * P / B ^ i) % B :=
    unpackFrom_spec 8 B 138 (P * P) hBpos (by decide) (by decide)
  have hcrow_eq : computeCRow (sqPows 8 B) (B ^ (2 ^ 8)) (factM137 * factM137) 137 invFactM137 fMList137 row =
      List.zipWith (fun ck fk => (ck * fk) / (factM137 * factM137)) raw fMList137 := rfl
  refine ⟨by rw [hcrow_eq, List.length_zipWith, hraw.1, hfM.1]; rfl, ?_⟩
  intro k hk
  have hk138 : k < 138 := Nat.lt_succ_of_le hk
  have hk276 : k < 276 := Nat.lt_trans hk138 (by decide)
  rw [hcrow_eq, getD_zipWith _ 0 0 0 _ _ k (by rw [hraw.1, hfM.1, min_self]; exact hk138),
    hraw.2 k hk138, hP2, sum_mul_pow_div_mod B _ 276 hconv_lt k,
    if_pos hk276, hfM.2 k hk, factM137_eq]
  have hmul : (∑ i ∈ range (k + 1),
      (if i < 138 then coeffs.getD i 0 else 0) *
      (if k - i < 138 then coeffs.getD (k - i) 0 else 0)) * k.factorial =
      (Nat.factorial 137 * Nat.factorial 137) * cNat n k := by
    rw [Finset.sum_mul]
    unfold cNat
    rw [Finset.mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hi137 : i ≤ 137 := le_trans hik hk
    have hki137 : k - i ≤ 137 := le_trans (Nat.sub_le k i) hk
    rw [if_pos (Nat.lt_succ_of_le hi137), if_pos (Nat.lt_succ_of_le hki137),
      hcoeffs_get i hi137, hcoeffs_get (k - i) hki137]
    have hinv := invFact_mul_choose 137 k i hk hik
    calc
      (Nat.factorial 137 / i.factorial) * (n.choose i * n.choose i) *
          ((Nat.factorial 137 / (k - i).factorial) * (n.choose (k - i) * n.choose (k - i))) *
          k.factorial
          = ((Nat.factorial 137 / i.factorial) * (Nat.factorial 137 / (k - i).factorial) *
              k.factorial) * (n.choose i ^ 2 * n.choose (k - i) ^ 2) := by ring
      _ = (Nat.factorial 137 * Nat.factorial 137 * k.choose i) *
            (n.choose i ^ 2 * n.choose (k - i) ^ 2) := by rw [hinv]
      _ = Nat.factorial 137 * Nat.factorial 137 *
            (n.choose i ^ 2 * n.choose (k - i) ^ 2 * k.choose i) := by ring
  rw [hmul, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]

private lemma stepB_cNat_le (n k : ℕ) (hn : n ≤ 276) (hk : k ≤ 137) :
    cNat n k ≤ 2 ^ 1014 := by
  have hmono : cNat n k ≤ cNat 276 k := cNat_mono_left hn k
  apply hmono.trans
  have hchk := checkStepBBound_eq_true
  unfold checkStepBBound at hchk
  dsimp only at hchk
  have hrow := pascalRow_spec 137 276
  have hspec := computeCRow_spec B1 le_rfl 276 le_rfl (Nat.repeat nextPascalRow 276 (initPascalRow 137))
    hrow.1 hrow.2
  have hall := all_eq_true_getD _ 0 _ hchk k (by rw [hspec.1]; exact Nat.lt_succ_of_le hk)
  rw [hspec.2 k hk] at hall
  exact Nat.le_of_ble_eq_true hall

private lemma computeAPackedAux_spec (Ba Bb : ℕ) (hBa : 2 ^ 1900 ≤ Ba)
    (rem start : ℕ) (hbound : start + rem ≤ 277) (row : List ℕ)
    (hrow_len : row.length = 138) (hrow_eq : ∀ i ≤ 137, row.getD i 0 = start.choose i) :
    (computeAPackedAux (sqPows 8 Ba) (Ba ^ (2 ^ 8)) (sqPows 8 Bb) (factM137 * factM137) 137
      invFactM137 fMList137 rem row).length = rem ∧
    ∀ t < rem,
      (computeAPackedAux (sqPows 8 Ba) (Ba ^ (2 ^ 8)) (sqPows 8 Bb) (factM137 * factM137) 137
        invFactM137 fMList137 rem row).getD t 0 = ∑ k ∈ range 138, cNat (start + t) k * Bb ^ k := by
  induction rem generalizing start row with
  | zero =>
    simp only [computeAPackedAux, List.length_nil, Nat.not_lt_zero, false_implies, implies_true, and_self]
  | succ rem ih =>
    have hstart276 : start ≤ 276 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos rem)) hbound)
    have hcr := computeCRow_spec Ba hBa start hstart276 row hrow_len hrow_eq
    have hnext_step := nextPascalRowAux_spec 0 row
    have hnext_len : (nextPascalRow row).length = 138 := by rw [nextPascalRow, hnext_step.1, hrow_len]
    have hnext_eq : ∀ i ≤ 137, (nextPascalRow row).getD i 0 = (start + 1).choose i := by
      intro i hi
      rw [nextPascalRow, hnext_step.2 i (by rw [hrow_len]; exact Nat.lt_succ_of_le hi)]
      cases i with
      | zero => dsimp only; rw [hrow_eq 0 (Nat.zero_le _)]; simp
      | succ j =>
        dsimp only
        rw [hrow_eq j (Nat.le_of_succ_le hi), hrow_eq (j + 1) hi, Nat.choose_succ_succ]
    have hrec := ih (start + 1) (by rw [Nat.add_right_comm]; exact hbound) (nextPascalRow row) hnext_len hnext_eq
    refine ⟨?_, ?_⟩
    · simp only [computeAPackedAux, List.length_cons, hrec.1]
    · intro t ht
      cases t with
      | zero =>
        simp only [computeAPackedAux, List.getD_cons_zero, add_zero]
        rw [packPows_eq_evalPoly 8 Bb _ (by rw [hcr.1]; decide), evalPoly_eq_sum, hcr.1]
        refine sum_congr rfl ?_
        intro k hk
        rw [hcr.2 k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
      | succ t =>
        simp only [computeAPackedAux, List.getD_cons_succ]
        rw [hrec.2 t (Nat.lt_of_succ_lt_succ ht), show start + 1 + t = start + (t + 1) by omega]

private lemma posNat_lt_pow2040 (m u : ℕ) (hm : m ≤ 275) (hu : u ≤ 274) :
    (∑ k ∈ range (m + 1),
      (if k < 138 then cNat u k else 0) * (if m - k < 138 then cNat (u + 2) (m - k) else 0)) < 2 ^ 2040 := by
  calc
    ∑ k ∈ range (m + 1),
        (if k < 138 then cNat u k else 0) * (if m - k < 138 then cNat (u + 2) (m - k) else 0)
        ≤ ∑ _k ∈ range (m + 1), 2 ^ 1014 * 2 ^ 1014 := by
      apply sum_le_sum
      intro k _
      apply Nat.mul_le_mul
      · split_ifs with hk
        · exact stepB_cNat_le u k (le_trans hu (by decide)) (Nat.lt_succ_iff.mp hk)
        · exact Nat.zero_le _
      · split_ifs with hmk
        · exact stepB_cNat_le (u + 2) (m - k) (Nat.add_le_add_right hu 2) (Nat.lt_succ_iff.mp hmk)
        · exact Nat.zero_le _
    _ = (m + 1) * (2 ^ 1014 * 2 ^ 1014) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ 276 * (2 ^ 1014 * 2 ^ 1014) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)
    _ < 2 ^ 2040 := by
      have h276 : 276 < 2 ^ 12 := by decide
      have heq : 2 ^ 12 * (2 ^ 1014 * 2 ^ 1014) = 2 ^ 2040 := by
        rw [← pow_add, ← pow_add, show 12 + (1014 + 1014) = 2040 from rfl]
      have hpos : 0 < 2 ^ 1014 * 2 ^ 1014 :=
        Nat.mul_pos (pow2_pos 1014) (pow2_pos 1014)
      exact (Nat.mul_lt_mul_of_pos_right h276 hpos).trans_eq heq

private lemma negNat_lt_pow2040 (m u : ℕ) (hm : m ≤ 275) (hu : u ≤ 274) :
    (∑ k ∈ range (m + 1),
      (if k < 138 then cNat (u + 1) k else 0) * (if m - k < 138 then cNat (u + 1) (m - k) else 0)) < 2 ^ 2040 := by
  calc
    ∑ k ∈ range (m + 1),
        (if k < 138 then cNat (u + 1) k else 0) * (if m - k < 138 then cNat (u + 1) (m - k) else 0)
        ≤ ∑ _k ∈ range (m + 1), 2 ^ 1014 * 2 ^ 1014 := by
      apply sum_le_sum
      intro k _
      apply Nat.mul_le_mul
      · split_ifs with hk
        · exact stepB_cNat_le (u + 1) k (le_trans (Nat.add_le_add_right hu 1) (by decide)) (Nat.lt_succ_iff.mp hk)
        · exact Nat.zero_le _
      · split_ifs with hmk
        · exact stepB_cNat_le (u + 1) (m - k) (le_trans (Nat.add_le_add_right hu 1) (by decide)) (Nat.lt_succ_iff.mp hmk)
        · exact Nat.zero_le _
    _ = (m + 1) * (2 ^ 1014 * 2 ^ 1014) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ 276 * (2 ^ 1014 * 2 ^ 1014) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)
    _ < 2 ^ 2040 := by
      have h276 : 276 < 2 ^ 12 := by decide
      have heq : 2 ^ 12 * (2 ^ 1014 * 2 ^ 1014) = 2 ^ 2040 := by
        rw [← pow_add, ← pow_add, show 12 + (1014 + 1014) = 2040 from rfl]
      have hpos : 0 < 2 ^ 1014 * 2 ^ 1014 :=
        Nat.mul_pos (pow2_pos 1014) (pow2_pos 1014)
      exact (Nat.mul_lt_mul_of_pos_right h276 hpos).trans_eq heq

private lemma extractPosNeg_spec (B : ℕ) (hB : 2 ^ 2040 ≤ B)
    (As : List ℕ) (start : ℕ) (hbound : start + As.length ≤ 277)
    (hAs : ∀ t < As.length, As.getD t 0 = ∑ k ∈ range 138, cNat (start + t) k * B ^ k) :
    (extractPosNeg (B ^ 111) (sqPows 5 B) (B ^ (2 ^ 5)) As).length = As.length - 2 ∧
    ∀ u < As.length - 2,
      ((extractPosNeg (B ^ 111) (sqPows 5 B) (B ^ (2 ^ 5)) As).getD u ([], [])).1.length = 27 ∧
      ((extractPosNeg (B ^ 111) (sqPows 5 B) (B ^ (2 ^ 5)) As).getD u ([], [])).2.length = 27 ∧
      ∀ j < 27,
        ((extractPosNeg (B ^ 111) (sqPows 5 B) (B ^ (2 ^ 5)) As).getD u ([], [])).1.getD j 0 = posNat (111 + j) (start + u) ∧
        ((extractPosNeg (B ^ 111) (sqPows 5 B) (B ^ (2 ^ 5)) As).getD u ([], [])).2.getD j 0 = negNat (111 + j) (start + u) := by
  induction As generalizing start with
  | nil => simp only [extractPosNeg, List.length_nil, Nat.zero_sub, Nat.not_lt_zero, false_implies, implies_true, and_self]
  | cons a0 tl ih =>
    match tl with
    | [] => simp only [extractPosNeg, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_eq_zero_of_le (by decide : 1 ≤ 2), Nat.not_lt_zero, false_implies, implies_true, and_self]
    | [a1] => simp only [extractPosNeg, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.not_lt_zero, false_implies, implies_true, and_self]
    | a1 :: a2 :: rest =>
      have hAs' : ∀ t < (a1 :: a2 :: rest).length,
          (a1 :: a2 :: rest).getD t 0 = ∑ k ∈ range 138, cNat (start + 1 + t) k * B ^ k := by
        intro t ht
        have h := hAs (t + 1) (Nat.succ_lt_succ ht)
        simpa only [List.getD_cons_succ, show start + (t + 1) = start + 1 + t by omega] using h
      have hbound' : start + 1 + (a1 :: a2 :: rest).length ≤ 277 := by
        simp only [List.length_cons] at hbound ⊢; omega
      have hrec := ih (start + 1) hbound' hAs'
      have ha0 : a0 = ∑ k ∈ range 138, cNat start k * B ^ k := by
        simpa only [List.getD_cons_zero, add_zero] using hAs 0 (Nat.succ_pos _)
      have ha1 : a1 = ∑ k ∈ range 138, cNat (start + 1) k * B ^ k := by
        simpa only [List.getD_cons_succ, List.getD_cons_zero] using hAs 1 (by simp only [List.length_cons]; omega)
      have ha2 : a2 = ∑ k ∈ range 138, cNat (start + 2) k * B ^ k := by
        simpa only [List.getD_cons_succ, List.getD_cons_zero] using hAs 2 (by simp only [List.length_cons]; omega)
      have hBpos : 0 < B := Nat.lt_of_lt_of_le (pow2_pos 2040) hB
      have hp_unp := unpackFrom_spec 5 B 27 ((a0 * a2) / B ^ 111) hBpos (by decide) (by decide)
      have hq_unp := unpackFrom_spec 5 B 27 ((a1 * a1) / B ^ 111) hBpos (by decide) (by decide)
      refine ⟨by simp only [extractPosNeg, List.length_cons, hrec.1]; omega, ?_⟩
      intro u hu
      cases u with
      | zero =>
        simp only [extractPosNeg, List.getD_cons_zero, add_zero]
        refine ⟨hp_unp.1, hq_unp.1, ?_⟩
        intro j hj
        have hstart : start ≤ 274 := by simp only [List.length_cons] at hbound; omega
        have h111j : 111 + j < 276 := by omega
        constructor
        · rw [hp_unp.2 j hj, Nat.div_div_eq_div_mul, ← pow_add, ha0, ha2, sum_mul_sum_pow,
            sum_mul_pow_div_mod B _ 276 (fun m hm => Nat.lt_of_lt_of_le (posNat_lt_pow2040 m start (Nat.lt_succ_iff.mp hm) hstart) hB) (111 + j),
            if_pos h111j]
          unfold posNat
          refine sum_congr rfl ?_
          intro k hk
          have hkm : k ≤ 111 + j := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hk138 : k < 138 := by omega
          have hmk138 : 111 + j - k < 138 := by omega
          rw [if_pos hk138, if_pos hmk138]
        · rw [hq_unp.2 j hj, Nat.div_div_eq_div_mul, ← pow_add, ha1, sum_mul_sum_pow,
            sum_mul_pow_div_mod B _ 276 (fun m hm => Nat.lt_of_lt_of_le (negNat_lt_pow2040 m start (Nat.lt_succ_iff.mp hm) hstart) hB) (111 + j),
            if_pos h111j]
          unfold negNat
          refine sum_congr rfl ?_
          intro k hk
          have hkm : k ≤ 111 + j := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hk138 : k < 138 := by omega
          have hmk138 : 111 + j - k < 138 := by omega
          rw [if_pos hk138, if_pos hmk138]
      | succ u =>
        simp only [extractPosNeg, List.getD_cons_succ]
        have hu' : u < (a1 :: a2 :: rest).length - 2 := by simp only [List.length_cons] at hu ⊢; omega
        have h := hrec.2 u hu'
        simpa only [show start + 1 + u = start + (u + 1) by omega] using h

private lemma splitEOAux_spec (even : Bool) (xs : List ℕ) :
    (splitEOAux even xs).1.length = xs.length ∧
    (splitEOAux even xs).2.length = xs.length ∧
    ∀ r < xs.length,
      (splitEOAux even xs).1.getD r 0 = (if (r % 2 == 0) == even then xs.getD r 0 else 0) ∧
      (splitEOAux even xs).2.getD r 0 = (if (r % 2 == 0) == (!even) then xs.getD r 0 else 0) := by
  induction xs generalizing even with
  | nil => simp [splitEOAux]
  | cons x xs ih =>
    have hrec := ih (!even)
    refine ⟨?_, ?_, ?_⟩
    · cases even <;> simp only [Bool.not_true, Bool.not_false] at hrec <;>
        simp [splitEOAux, hrec.1]
    · cases even <;> simp only [Bool.not_true, Bool.not_false] at hrec <;>
        simp [splitEOAux, hrec.2.1]
    · intro r hr
      cases r with
      | zero =>
        cases even <;> simp [splitEOAux]
      | succ r =>
        have hr' := hrec.2.2 r (by simp at hr; omega)
        have hpar : ((r + 1) % 2 == 0) = !((r % 2 == 0)) := by
          rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [Nat.add_mod, h]
        cases even <;> simp only [Bool.not_true, Bool.not_false] at hr' <;>
          cases hb : (r % 2 == 0) <;>
          simp only [splitEOAux, List.getD_cons_succ, hpar, hb, Bool.not_true, Bool.not_false,
            beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hr' ⊢ <;>
          exact hr'

private lemma posNat_le_2036 (m j : ℕ) (hm : m ≤ 137) (hj : j ≤ 274) :
    posNat m j ≤ 2 ^ 2036 := by
  unfold posNat
  calc
    ∑ k ∈ range (m + 1), cNat j k * cNat (j + 2) (m - k)
        ≤ ∑ _k ∈ range (m + 1), 2 ^ 1014 * 2 ^ 1014 := by
      apply sum_le_sum
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      exact Nat.mul_le_mul (stepB_cNat_le j k (by omega) (by omega))
        (stepB_cNat_le (j + 2) (m - k) (by omega) (by omega))
    _ = (m + 1) * (2 ^ 1014 * 2 ^ 1014) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ 2 ^ 8 * (2 ^ 1014 * 2 ^ 1014) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ 2036 := by rw [← pow_add, ← pow_add, show 8 + (1014 + 1014) = 2036 from rfl]

private lemma negNat_le_2036 (m j : ℕ) (hm : m ≤ 137) (hj : j ≤ 274) :
    negNat m j ≤ 2 ^ 2036 := by
  unfold negNat
  calc
    ∑ k ∈ range (m + 1), cNat (j + 1) k * cNat (j + 1) (m - k)
        ≤ ∑ _k ∈ range (m + 1), 2 ^ 1014 * 2 ^ 1014 := by
      apply sum_le_sum
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      exact Nat.mul_le_mul (stepB_cNat_le (j + 1) k (by omega) (by omega))
        (stepB_cNat_le (j + 1) (m - k) (by omega) (by omega))
    _ = (m + 1) * (2 ^ 1014 * 2 ^ 1014) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ 2 ^ 8 * (2 ^ 1014 * 2 ^ 1014) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ 2036 := by rw [← pow_add, ← pow_add, show 8 + (1014 + 1014) = 2036 from rfl]

private lemma stepC_coeff_lt (B : ℕ) (hB : 2 ^ 5740 ≤ B)
    (f1 f2 g1 g2 : ℕ → ℕ) (L1 L2 : ℕ) (hL1 : L1 ≤ 275) (hL2 : L2 ≤ 275)
    (hf1 : ∀ r < L1, f1 r ≤ 2 ^ 1845) (hf2 : ∀ r < L1, f2 r ≤ 2 ^ 1845)
    (hg1 : ∀ j < L2, g1 j ≤ 2 ^ 1845 * 2 ^ 2036) (hg2 : ∀ j < L2, g2 j ≤ 2 ^ 1845 * 2 ^ 2036)
    (k : ℕ) (hk : k < L1 + L2) :
    (∑ i ∈ range (k + 1), (if i < L1 then f1 i else 0) * (if k - i < L2 then g1 (k - i) else 0)) +
    (∑ i ∈ range (k + 1), (if i < L1 then f2 i else 0) * (if k - i < L2 then g2 (k - i) else 0)) < B := by
  have hbound : ∀ (fa ga : ℕ → ℕ),
      (∀ r < L1, fa r ≤ 2 ^ 1845) → (∀ j < L2, ga j ≤ 2 ^ 1845 * 2 ^ 2036) →
      (∑ i ∈ range (k + 1), (if i < L1 then fa i else 0) * (if k - i < L2 then ga (k - i) else 0)) ≤
        550 * (2 ^ 1845 * (2 ^ 1845 * 2 ^ 2036)) := by
    intro fa ga hfa hga
    calc
      ∑ i ∈ range (k + 1), (if i < L1 then fa i else 0) * (if k - i < L2 then ga (k - i) else 0)
          ≤ ∑ _i ∈ range (k + 1), 2 ^ 1845 * (2 ^ 1845 * 2 ^ 2036) := by
        apply sum_le_sum
        intro i _
        apply Nat.mul_le_mul
        · split_ifs with hi
          · exact hfa i hi
          · exact Nat.zero_le _
        · split_ifs with hki
          · exact hga (k - i) hki
          · exact Nat.zero_le _
      _ = (k + 1) * (2 ^ 1845 * (2 ^ 1845 * 2 ^ 2036)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 550 * (2 ^ 1845 * (2 ^ 1845 * 2 ^ 2036)) := Nat.mul_le_mul_right _ (by omega)
  have h1 := hbound f1 g1 hf1 hg1
  have h2 := hbound f2 g2 hf2 hg2
  have hpos : 0 < 2 ^ 1845 * (2 ^ 1845 * 2 ^ 2036) :=
    Nat.mul_pos (pow2_pos 1845) (Nat.mul_pos (pow2_pos 1845) (pow2_pos 2036))
  have hlt : (∑ i ∈ range (k + 1), (if i < L1 then f1 i else 0) * (if k - i < L2 then g1 (k - i) else 0)) +
      (∑ i ∈ range (k + 1), (if i < L1 then f2 i else 0) * (if k - i < L2 then g2 (k - i) else 0)) < 2 ^ 5740 := by
    calc
      _ ≤ 550 * (2 ^ 1845 * (2 ^ 1845 * 2 ^ 2036)) + 550 * (2 ^ 1845 * (2 ^ 1845 * 2 ^ 2036)) :=
        Nat.add_le_add h1 h2
      _ = 1100 * (2 ^ 1845 * (2 ^ 1845 * 2 ^ 2036)) := by rw [← add_mul]
      _ < 2 ^ 14 * (2 ^ 1845 * (2 ^ 1845 * 2 ^ 2036)) :=
        Nat.mul_lt_mul_of_pos_right (by decide : 1100 < 2 ^ 14) hpos
      _ = 2 ^ 5740 := by rw [← pow_add, ← pow_add, ← pow_add, show 14 + (1845 + (1845 + 2036)) = 5740 from rfl]
  exact Nat.lt_of_lt_of_le hlt hB

private lemma checkAllM_sound (B : ℕ) (hB : 2 ^ 5740 ≤ B) (invFactD : List ℕ) (E O : ℕ)
    (hinv_len : invFactD.length = 275)
    (hinv_eq : ∀ r ≤ 274, invFactD.getD r 0 = Nat.factorial 274 / r.factorial)
    (hE : E = ∑ r ∈ range 275, (if r % 2 = 0 then Nat.factorial 274 / r.factorial else 0) * B ^ r)
    (hO : O = ∑ r ∈ range 275, (if r % 2 = 1 then Nat.factorial 274 / r.factorial else 0) * B ^ r) :
    ∀ (rem m0 : ℕ) (rows : List (List ℕ × List ℕ)),
      m0 + rem ≤ 138 →
      rows.length = 275 →
      (∀ u < 275, ∀ idx < rem,
        (rows.getD u ([], [])).1.getD idx 0 = posNat (m0 + idx) u ∧
        (rows.getD u ([], [])).2.getD idx 0 = negNat (m0 + idx) u) →
      checkAllM (sqPows 9 B) (B ^ (2 ^ 9)) E O invFactD rem m0 rows = true →
      ∀ m, m0 ≤ m → m < m0 + rem → ∀ d ≤ 2 * m, 0 ≤ fdiffIter d (gapInt m) 0
  | 0, _, _, _, _, _, _, m, hm1, hm2 => by omega
  | rem + 1, m0, rows, hmbound, hrows_len, hrows_eq, hchk, m, hm1, hm2 => by
    unfold checkAllM at hchk
    dsimp only at hchk
    have hsplit : ∀ (b : Bool) (t : Bool), (if b then t else false) = true → b = true ∧ t = true := by
      intro b t h; cases b <;> simp at h ⊢; exact h
    obtain ⟨hok, hrest⟩ := hsplit _ _ hchk
    by_cases heq : m = m0
    · subst heq
      intro d hd
      let D := 2 * m
      have hD : D ≤ 274 := by omega
      let posCol := (rows.take (D + 1)).map (fun pq => pq.1.headD 0)
      let negCol := (rows.take (D + 1)).map (fun pq => pq.2.headD 0)
      have hpos_len : posCol.length = D + 1 := by simp only [posCol, List.length_map, List.length_take, hrows_len]; omega
      have hneg_len : negCol.length = D + 1 := by simp only [negCol, List.length_map, List.length_take, hrows_len]; omega
      have hpos_eq : ∀ j ≤ D, posCol.getD j 0 = posNat m j := by
        intro j hj
        unfold posCol
        rw [getD_map _ ([], []) 0 _ j (by simp only [List.length_take, hrows_len]; omega),
          getD_take ([], []) (D + 1) rows j (by omega), headD_eq_getD0]
        have h := (hrows_eq j (by omega) 0 (by omega)).1
        simpa only [add_zero] using h
      have hneg_eq : ∀ j ≤ D, negCol.getD j 0 = negNat m j := by
        intro j hj
        unfold negCol
        rw [getD_map _ ([], []) 0 _ j (by simp only [List.length_take, hrows_len]; omega),
          getD_take ([], []) (D + 1) rows j (by omega), headD_eq_getD0]
        have h := (hrows_eq j (by omega) 0 (by omega)).2
        simpa only [add_zero] using h
      let Ulist := List.zipWith (· * ·) invFactD posCol
      let Vlist := List.zipWith (· * ·) invFactD negCol
      have hU_len : Ulist.length = D + 1 := by rw [List.length_zipWith, hinv_len, hpos_len]; omega
      have hV_len : Vlist.length = D + 1 := by rw [List.length_zipWith, hinv_len, hneg_len]; omega
      have hU_eq : ∀ j ≤ D, Ulist.getD j 0 = (Nat.factorial 274 / j.factorial) * posNat m j := by
        intro j hj
        rw [getD_zipWith _ 0 0 0 _ _ j (by rw [hinv_len, hpos_len]; omega),
          hinv_eq j (by omega), hpos_eq j hj]
      have hV_eq : ∀ j ≤ D, Vlist.getD j 0 = (Nat.factorial 274 / j.factorial) * negNat m j := by
        intro j hj
        rw [getD_zipWith _ 0 0 0 _ _ j (by rw [hinv_len, hneg_len]; omega),
          hinv_eq j (by omega), hneg_eq j hj]
      let U := packPows (sqPows 9 B) Ulist
      let V := packPows (sqPows 9 B) Vlist
      have hU : U = ∑ j ∈ range (D + 1), ((Nat.factorial 274 / j.factorial) * posNat m j) * B ^ j := by
        unfold U
        rw [packPows_eq_evalPoly 9 B Ulist (by rw [hU_len]; omega), evalPoly_eq_sum, hU_len]
        refine sum_congr rfl ?_
        intro j hj
        rw [hU_eq j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      have hV : V = ∑ j ∈ range (D + 1), ((Nat.factorial 274 / j.factorial) * negNat m j) * B ^ j := by
        unfold V
        rw [packPows_eq_evalPoly 9 B Vlist (by rw [hV_len]; omega), evalPoly_eq_sum, hV_len]
        refine sum_congr rfl ?_
        intro j hj
        rw [hV_eq j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      let fE : ℕ → ℕ := fun r => if r % 2 = 0 then Nat.factorial 274 / r.factorial else 0
      let fO : ℕ → ℕ := fun r => if r % 2 = 1 then Nat.factorial 274 / r.factorial else 0
      let gU : ℕ → ℕ := fun j => (Nat.factorial 274 / j.factorial) * posNat m j
      let gV : ℕ → ℕ := fun j => (Nat.factorial 274 / j.factorial) * negNat m j
      have hfE_b : ∀ r < 275, fE r ≤ 2 ^ 1845 := by
        intro r _
        dsimp only [fE]
        split_ifs
        · exact (Nat.div_le_self _ _).trans fact274_lt.le
        · exact Nat.zero_le _
      have hfO_b : ∀ r < 275, fO r ≤ 2 ^ 1845 := by
        intro r _
        dsimp only [fO]
        split_ifs
        · exact (Nat.div_le_self _ _).trans fact274_lt.le
        · exact Nat.zero_le _
      have hgU_b : ∀ j < D + 1, gU j ≤ 2 ^ 1845 * 2 ^ 2036 := by
        intro j hj
        exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans fact274_lt.le)
          (posNat_le_2036 m j (by omega) (by omega))
      have hgV_b : ∀ j < D + 1, gV j ≤ 2 ^ 1845 * 2 ^ 2036 := by
        intro j hj
        exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans fact274_lt.le)
          (negNat_le_2036 m j (by omega) (by omega))
      have hLHS_eq : E * U + O * V =
          ∑ k ∈ range (275 + (D + 1)),
            ((∑ i ∈ range (k + 1), (if i < 275 then fE i else 0) * (if k - i < D + 1 then gU (k - i) else 0)) +
             (∑ i ∈ range (k + 1), (if i < 275 then fO i else 0) * (if k - i < D + 1 then gV (k - i) else 0))) * B ^ k := by
        rw [hE, hO, hU, hV, sum_mul_sum_pow, sum_mul_sum_pow, ← Finset.sum_add_distrib]
        refine sum_congr rfl ?_
        intro k _
        rw [← add_mul]
      have hRHS_eq : O * U + E * V =
          ∑ k ∈ range (275 + (D + 1)),
            ((∑ i ∈ range (k + 1), (if i < 275 then fO i else 0) * (if k - i < D + 1 then gU (k - i) else 0)) +
             (∑ i ∈ range (k + 1), (if i < 275 then fE i else 0) * (if k - i < D + 1 then gV (k - i) else 0))) * B ^ k := by
        rw [hE, hO, hU, hV, sum_mul_sum_pow, sum_mul_sum_pow, ← Finset.sum_add_distrib]
        refine sum_congr rfl ?_
        intro k _
        rw [← add_mul]
      have hBpos : 0 < B := Nat.lt_of_lt_of_le (pow2_pos 5740) hB
      have hD512 : D + 1 ≤ 2 ^ 9 := by omega
      have hl_unp := unpackFrom_spec 9 B (D + 1) (E * U + O * V) hBpos (Nat.succ_pos D) hD512
      have hr_unp := unpackFrom_spec 9 B (D + 1) (O * U + E * V) hBpos (Nat.succ_pos D) hD512
      have hdD1 : d < D + 1 := Nat.lt_succ_of_le hd
      have hle_limb :
          (unpackFrom (sqPows 9 B) (B ^ (2 ^ 9)) (D + 1) (O * U + E * V)).getD d 0 ≤
          (unpackFrom (sqPows 9 B) (B ^ (2 ^ 9)) (D + 1) (E * U + O * V)).getD d 0 := by
        have hall := all_eq_true_getD id false _ hok d
          (by rw [List.length_zipWith, hl_unp.1, hr_unp.1, min_self]; exact hdD1)
        rw [getD_zipWith _ false 0 0 _ _ d (by rw [hl_unp.1, hr_unp.1, min_self]; exact hdD1)] at hall
        exact Nat.le_of_ble_eq_true hall
      have hd_lt_tot : d < 275 + (D + 1) := Nat.lt_add_left 275 hdD1
      rw [hl_unp.2 d hdD1, hr_unp.2 d hdD1, hLHS_eq, hRHS_eq,
        sum_mul_pow_div_mod B _ (275 + (D + 1))
          (stepC_coeff_lt B hB fE fO gU gV 275 (D + 1) le_rfl (by omega) hfE_b hfO_b hgU_b hgV_b) d,
        sum_mul_pow_div_mod B _ (275 + (D + 1))
          (stepC_coeff_lt B hB fO fE gU gV 275 (D + 1) le_rfl (by omega) hfO_b hfE_b hgU_b hgV_b) d,
        if_pos hd_lt_tot, if_pos hd_lt_tot] at hle_limb
      have hdiff_nonneg :
          (0 : ℤ) ≤
            (((∑ i ∈ range (d + 1), (if i < 275 then fE i else 0) * (if d - i < D + 1 then gU (d - i) else 0)) +
              (∑ i ∈ range (d + 1), (if i < 275 then fO i else 0) * (if d - i < D + 1 then gV (d - i) else 0)) : ℕ) : ℤ) -
            (((∑ i ∈ range (d + 1), (if i < 275 then fO i else 0) * (if d - i < D + 1 then gU (d - i) else 0)) +
              (∑ i ∈ range (d + 1), (if i < 275 then fE i else 0) * (if d - i < D + 1 then gV (d - i) else 0)) : ℕ) : ℤ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr hle_limb)
      have hrel :
          (d.factorial : ℤ) *
            ((((∑ i ∈ range (d + 1), (if i < 275 then fE i else 0) * (if d - i < D + 1 then gU (d - i) else 0)) +
               (∑ i ∈ range (d + 1), (if i < 275 then fO i else 0) * (if d - i < D + 1 then gV (d - i) else 0)) : ℕ) : ℤ) -
             (((∑ i ∈ range (d + 1), (if i < 275 then fO i else 0) * (if d - i < D + 1 then gU (d - i) else 0)) +
               (∑ i ∈ range (d + 1), (if i < 275 then fE i else 0) * (if d - i < D + 1 then gV (d - i) else 0)) : ℕ) : ℤ)) =
          ((Nat.factorial 274 * Nat.factorial 274 : ℕ) : ℤ) * fdiffIter d (gapInt m) 0 := by
        rw [fdiffIter_formula]
        have hswap :
            ∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) * gapInt m (0 + j) =
            ∑ i ∈ range (d + 1), (-1 : ℤ) ^ i * (d.choose i : ℤ) * gapInt m (d - i) := by
          rw [← Finset.sum_range_reflect]
          refine sum_congr rfl ?_
          intro i hi
          have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
          rw [Nat.add_sub_cancel, zero_add, Nat.sub_sub_self hid, Nat.choose_symm hid]
        rw [hswap, Finset.mul_sum]
        simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
        have hcomb :
            ((∑ i ∈ range (d + 1), (((if i < 275 then fE i else 0) : ℕ) : ℤ) * (((if d - i < D + 1 then gU (d - i) else 0) : ℕ) : ℤ)) +
             (∑ i ∈ range (d + 1), (((if i < 275 then fO i else 0) : ℕ) : ℤ) * (((if d - i < D + 1 then gV (d - i) else 0) : ℕ) : ℤ))) -
            ((∑ i ∈ range (d + 1), (((if i < 275 then fO i else 0) : ℕ) : ℤ) * (((if d - i < D + 1 then gU (d - i) else 0) : ℕ) : ℤ)) +
             (∑ i ∈ range (d + 1), (((if i < 275 then fE i else 0) : ℕ) : ℤ) * (((if d - i < D + 1 then gV (d - i) else 0) : ℕ) : ℤ))) =
            ∑ i ∈ range (d + 1),
              (-1 : ℤ) ^ i * (((Nat.factorial 274 / i.factorial) * (Nat.factorial 274 / (d - i).factorial) : ℕ) : ℤ) *
                gapInt m (d - i) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine sum_congr rfl ?_
          intro i hi
          have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have hi1 : i < 275 := by omega
          have hi2 : d - i < D + 1 := by omega
          simp only [hi1, hi2, ite_true]
          dsimp only [fE, fO, gU, gV, gapInt]
          rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
          · have hneg : (-1 : ℤ) ^ i = 1 := by
              obtain ⟨q, hq⟩ : ∃ q, i = 2 * q := ⟨i / 2, by omega⟩
              rw [hq, pow_mul]; norm_num
            simp only [hpar, ite_true, show ¬ (0 = 1) by decide, ite_false, hneg, Nat.cast_zero,
              zero_mul, add_zero, zero_add, one_mul]
            push_cast
            ring
          · have hneg : (-1 : ℤ) ^ i = -1 := by
              obtain ⟨q, hq⟩ : ∃ q, i = 2 * q + 1 := ⟨i / 2, by omega⟩
              rw [hq, pow_succ, pow_mul]; norm_num
            simp only [hpar, ite_true, show ¬ (1 = 0) by decide, ite_false, hneg, Nat.cast_zero,
              zero_mul, add_zero, zero_add]
            push_cast
            ring
        rw [hcomb, Finset.mul_sum]
        refine sum_congr rfl ?_
        intro i hi
        have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hinv : ((Nat.factorial 274 / i.factorial) * (Nat.factorial 274 / (d - i).factorial) *
            d.factorial : ℤ) = ((Nat.factorial 274 * Nat.factorial 274 * d.choose i : ℕ) : ℤ) := by
          exact_mod_cast invFact_mul_choose 274 d i (by omega) hid
        push_cast at hinv ⊢
        linear_combination (-1 : ℤ) ^ i * gapInt m (d - i) * hinv
      have hprod_nonneg : 0 ≤ ((Nat.factorial 274 * Nat.factorial 274 : ℕ) : ℤ) * fdiffIter d (gapInt m) 0 := by
        rw [← hrel]
        exact mul_nonneg (Nat.cast_nonneg _) hdiff_nonneg
      have hpos_f : (0 : ℤ) < ((Nat.factorial 274 * Nat.factorial 274 : ℕ) : ℤ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      exact nonneg_of_mul_nonneg_right hprod_nonneg hpos_f
    · let nextRows := rows.map (fun pq => (pq.1.tail, pq.2.tail))
      have hnext_len : nextRows.length = 275 := by simp [nextRows, hrows_len]
      have hnext_eq : ∀ u < 275, ∀ idx < rem,
          (nextRows.getD u ([], [])).1.getD idx 0 = posNat (m0 + 1 + idx) u ∧
          (nextRows.getD u ([], [])).2.getD idx 0 = negNat (m0 + 1 + idx) u := by
        intro u hu idx hidx
        unfold nextRows
        rw [getD_map _ ([], []) ([], []) rows u (by omega)]
        simp only [getD_tail]
        have h := hrows_eq u hu (idx + 1) (by omega)
        simpa only [show m0 + (idx + 1) = m0 + 1 + idx by omega] using h
      exact checkAllM_sound B hB invFactD E O hinv_len hinv_eq hE hO rem (m0 + 1) nextRows
        (by omega) hnext_len hnext_eq hrest m (by omega) (by omega)

private theorem all_fdiffs_nonneg (m : ℕ) (hm1 : 111 ≤ m) (hm2 : m ≤ 137)
    (d : ℕ) (hd : d ≤ 2 * m) : 0 ≤ fdiffIter d (gapInt m) 0 := by
  have hf274 := factList_spec 274
  have hlast274 := factList_getLastD 274
  have hinv_len : invFactD274.length = 275 := by simp [invFactD274, fList274, hf274.1]
  have hinv_eq : ∀ r ≤ 274, invFactD274.getD r 0 = Nat.factorial 274 / r.factorial := by
    intro r hr
    unfold invFactD274 fList274
    rw [getD_map _ 0 0 _ r (by omega), hf274.2 r hr, hlast274]
  have heo := splitEOAux_spec true invFactD274
  have hE : E274 =
      ∑ r ∈ range 275, (if r % 2 = 0 then Nat.factorial 274 / r.factorial else 0) * B3 ^ r := by
    unfold E274
    rw [packPows_eq_evalPoly 9 B3 _ (by rw [heo.1, hinv_len]; decide),
      evalPoly_eq_sum, heo.1, hinv_len]
    refine sum_congr rfl ?_
    intro r hr
    have hr' : r ≤ 274 := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [(heo.2.2 r (by rw [hinv_len]; exact Nat.lt_succ_of_le hr')).1, hinv_eq r hr']
    rcases Nat.mod_two_eq_zero_or_one r with hp | hp <;> simp [hp]
  have hO : O274 =
      ∑ r ∈ range 275, (if r % 2 = 1 then Nat.factorial 274 / r.factorial else 0) * B3 ^ r := by
    unfold O274
    rw [packPows_eq_evalPoly 9 B3 _ (by rw [heo.2.1, hinv_len]; decide),
      evalPoly_eq_sum, heo.2.1, hinv_len]
    refine sum_congr rfl ?_
    intro r hr
    have hr' : r ≤ 274 := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [(heo.2.2 r (by rw [hinv_len]; exact Nat.lt_succ_of_le hr')).2, hinv_eq r hr']
    rcases Nat.mod_two_eq_zero_or_one r with hp | hp <;> simp [hp]
  have hinit := pascalRow_spec 137 0
  have hAs : As277.length = 277 ∧
      ∀ t < 277, As277.getD t 0 = ∑ k ∈ range 138, cNat (0 + t) k * B2 ^ k :=
    computeAPackedAux_spec B1 B2 le_rfl 277 0 (by decide) (initPascalRow 137) hinit.1 hinit.2
  have hrows : rows275.length = As277.length - 2 ∧
      ∀ u < As277.length - 2,
        (rows275.getD u ([], [])).1.length = 27 ∧
        (rows275.getD u ([], [])).2.length = 27 ∧
        ∀ j < 27,
          (rows275.getD u ([], [])).1.getD j 0 = posNat (111 + j) (0 + u) ∧
          (rows275.getD u ([], [])).2.getD j 0 = negNat (111 + j) (0 + u) :=
    extractPosNeg_spec B2 le_rfl As277 0 (by rw [hAs.1]) (fun t ht => hAs.2 t (hAs.1 ▸ ht))
  have hrows_len : rows275.length = 275 := by rw [hrows.1, hAs.1]
  have hrows_eq : ∀ u < 275, ∀ idx < 27,
      (rows275.getD u ([], [])).1.getD idx 0 = posNat (111 + idx) u ∧
      (rows275.getD u ([], [])).2.getD idx 0 = negNat (111 + idx) u := by
    intro u hu idx hidx
    have h := (hrows.2 u (by rw [hAs.1]; exact hu)).2.2 idx hidx
    simpa only [zero_add] using h
  exact checkAllM_sound B3 le_rfl invFactD274 E274 O274 hinv_len hinv_eq hE hO 27 111 rows275
    (by decide) hrows_len hrows_eq checkAll_eq_true m hm1 (Nat.lt_succ_of_le hm2) d hd

end OMA.P_mo_491762_R2_H3_R1_H2

theorem OMA.solution : OMA.R_mo_491762_R2_H3_R1.H2 := by
  intro T m hT hm1 hm2
  rw [OMA.P_mo_491762_R2_H3_R1_H2.coeff_gap_eq T m hT]
  obtain ⟨P, hPdeg, hPeval⟩ := OMA.P_mo_491762_R2_H3_R1_H2.gapInt_poly m
  exact OMA.P_mo_491762_R2_H3_R1_H2.newton_nonneg (2 * m)
    (OMA.P_mo_491762_R2_H3_R1_H2.gapInt m)
    (OMA.P_mo_491762_R2_H3_R1_H2.fdiffIter_zero_of_poly (2 * m) _ P hPdeg hPeval)
    (fun d hd => OMA.P_mo_491762_R2_H3_R1_H2.all_fdiffs_nonneg m hm1 hm2 d hd)
    (T - 1)
