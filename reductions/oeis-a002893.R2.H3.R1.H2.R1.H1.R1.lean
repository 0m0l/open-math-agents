import OMAReductions.R_oeis_a002893_R2_H3_R1_H2_R1
import Mathlib

/-!
The remaining composite, non-binary-successor degrees congruent to one
modulo four through 77 are 45, 57, 69 and 77. Their reciprocal polynomial
reductions modulo 227, 131, 191 and 421 have exact Frobenius and Bézout
certificates. The decoded coefficient rows are checked before lifting
irreducibility to the rational polynomials.
-/

open Polynomial Finset

namespace A002893Rabin

/-- A Bézout identity for a computed remainder is also one for the original
polynomial when the two have equal images in the quotient. -/
private theorem coprime_of_remainder {p : ℕ} {f a r : (ZMod p)[X]}
    (hm : AdjoinRoot.mk f a = AdjoinRoot.mk f r) (hc : IsCoprime f r) :
    IsCoprime f a := by
  have hd : f ∣ a - r := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, hm, sub_self])
  obtain ⟨q, hq⟩ := hd
  obtain ⟨u, v, hv⟩ := hc
  refine ⟨u - v * q, v, ?_⟩
  linear_combination hv + v * hq

private theorem mul_residue {p : ℕ} (f a b q r : (ZMod p)[X])
    (h : a * b = q * f + r) :
    AdjoinRoot.mk f a * AdjoinRoot.mk f b = AdjoinRoot.mk f r := by
  rw [← map_mul, h, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add]

private theorem mk_comp_value {p : ℕ} {f a b : (ZMod p)[X]} :
    AdjoinRoot.mk f (a.comp b) = aeval (AdjoinRoot.mk f b) a := by
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, AdjoinRoot.aeval_eq]

private theorem frobenius_transport {p : ℕ} [Fact p.Prime] {f a b : (ZMod p)[X]}
    (h : AdjoinRoot.mk f (X ^ p) = AdjoinRoot.mk f b) :
    (AdjoinRoot.mk f a) ^ p = aeval (AdjoinRoot.mk f b) a := by
  rw [← map_pow, ← ZMod.expand_card, Polynomial.expand_eq_comp_X_pow, mk_comp_value, h]

private theorem frobenius_succ {p k : ℕ} {f a b : (ZMod p)[X]}
    (h : AdjoinRoot.mk f (X ^ (p ^ k)) = AdjoinRoot.mk f a)
    (hnext : (AdjoinRoot.mk f a) ^ p = AdjoinRoot.mk f b) :
    AdjoinRoot.mk f (X ^ (p ^ (k + 1))) = AdjoinRoot.mk f b := by
  rw [pow_succ, pow_mul, map_pow, h, hnext]

private def sunCoefficient (n k : ℕ) : ℕ := (n.choose k) ^ 2 * (2 * k).choose k

private noncomputable def sunReverse (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C (sunCoefficient n (n - k) : ℤ) * X ^ k

private theorem sunReverse_coeff (n i : ℕ) :
    (sunReverse n).coeff i = if i ≤ n then (sunCoefficient n (n - i) : ℤ) else 0 := by
  classical
  simp [sunReverse, finsetSum_coeff, coeff_X_pow, Finset.mem_range]

private theorem sunReverse_degree (n : ℕ) : (sunReverse n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · simp [sunReverse_coeff, hi.not_ge]
  · simp [sunReverse_coeff, sunCoefficient]

private theorem sunReverse_monic (n : ℕ) : (sunReverse n).Monic := by
  simp [Monic, leadingCoeff, sunReverse_degree, sunReverse_coeff, sunCoefficient]

private theorem irreducible_from_reverse (n : ℕ) (hZ : Irreducible (sunReverse n)) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  have hQ : Irreducible ((sunReverse n).map (Int.castRingHom Rat)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (sunReverse_monic n).isPrimitive).mp hZ
  change Irreducible (∑ k ∈ range (n + 1), C (sunCoefficient n k : Rat) * X ^ k)
  apply OMA.R_oeis_a002893_R2.PrimePower.irreducible_of_reciprocal n (sunCoefficient n)
  · simp [sunCoefficient]
  · have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    simpa [sunCoefficient] using hpos.ne'
  · have reindex :
        (∑ k ∈ range (n + 1), C (sunCoefficient n k : Rat) * X ^ (n - k)) =
          ∑ k ∈ range (n + 1), C (sunCoefficient n (n - k) : Rat) * X ^ k := by
      rw [← sum_range_reflect (fun k => C (sunCoefficient n k : Rat) * X ^ (n - k)) (n + 1)]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      congr 2
      omega
    rw [reindex]
    simpa [sunReverse, Polynomial.map_sum] using hQ

private abbrev Terms := List (ℕ × ℕ)

private noncomputable def termValue (p : ℕ) (a : ℕ × ℕ) : (ZMod p)[X] :=
  monomial a.1 (a.2 : ZMod p)

private noncomputable def polyValue (p : ℕ) (s : Terms) : (ZMod p)[X] :=
  (s.map (termValue p)).sum

private def timesTerm (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.1, a.2 * b.2)

private def timesList (a b : Terms) : Terms := a.flatMap fun x => b.map (timesTerm x)

private def listCoeff : Terms → ℕ → ℕ
  | [], _ => 0
  | a :: s, i => (if a.1 = i then a.2 else 0) + listCoeff s i

private theorem poly_cons (p : ℕ) (a : ℕ × ℕ) (s : Terms) :
    polyValue p (a :: s) = termValue p a + polyValue p s := by
  simp [polyValue]


@[simp] private theorem polyValue_empty (p : ℕ) : polyValue p [] = 0 := rfl

private theorem poly_append (p : ℕ) (s t : Terms) :
    polyValue p (s ++ t) = polyValue p s + polyValue p t := by
  simp [polyValue, List.sum_append]

private theorem termValue_mul (p : ℕ) (a b : ℕ × ℕ) :
    termValue p (timesTerm a b) = termValue p a * termValue p b := by
  simp [termValue, timesTerm, monomial_mul_monomial, Nat.cast_mul]

private theorem poly_mul_row (p : ℕ) (a : ℕ × ℕ) (t : Terms) :
    polyValue p (t.map (timesTerm a)) = termValue p a * polyValue p t := by
  induction t with
  | nil => simp [polyValue]
  | cons b t ih => simp only [List.map_cons, poly_cons, termValue_mul, ih, mul_add]

private theorem poly_mul (p : ℕ) (s t : Terms) :
    polyValue p (timesList s t) = polyValue p s * polyValue p t := by
  induction s with
  | nil => simp [timesList, polyValue]
  | cons a s ih =>
    rw [show timesList (a :: s) t = t.map (timesTerm a) ++ timesList s t by rfl,
      poly_append, poly_mul_row, ih, poly_cons, add_mul]

private theorem poly_coeff (p : ℕ) (s : Terms) (i : ℕ) :
    (polyValue p s).coeff i = (listCoeff s i : ZMod p) := by
  induction s with
  | nil => simp [polyValue, listCoeff]
  | cons a s ih =>
    rw [poly_cons, coeff_add, ih]
    by_cases h : a.1 = i
    · simp [termValue, coeff_monomial, listCoeff, h, Nat.cast_add]
    · simp [termValue, coeff_monomial, listCoeff, h, Ne.symm h]

private theorem listCoeff_zero (s : Terms) {b i : ℕ} (hi : b ≤ i)
    (hs : s.all (fun a => decide (a.1 < b)) = true) : listCoeff s i = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hne : a.1 ≠ i := by have := hs.1; omega
    simp [listCoeff, hne, ih hs.2]

private theorem checked_poly {p : ℕ} {s t : Terms} (b : ℕ)
    (hs : s.all (fun a => decide (a.1 < b)) = true)
    (ht : t.all (fun a => decide (a.1 < b)) = true)
    (hc : ∀ i : Fin b, listCoeff s i % p = listCoeff t i % p) :
    polyValue p s = polyValue p t := by
  apply Polynomial.ext
  intro i
  rw [poly_coeff, poly_coeff]
  by_cases hi : i < b
  · exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hc ⟨i, hi⟩)
  · rw [listCoeff_zero s (Nat.le_of_not_gt hi) hs,
      listCoeff_zero t (Nat.le_of_not_gt hi) ht]

private theorem poly_const (p c : ℕ) :
    polyValue p [(0, c)] = (c : (ZMod p)[X]) := by
  simp [polyValue, termValue, monomial_zero_left, Polynomial.C_eq_natCast]

private theorem poly_X (p : ℕ) : polyValue p [(1, 1)] = (X : (ZMod p)[X]) := by
  simp [polyValue, termValue, monomial_one_one_eq_X]

private theorem irreducible_of_frobenius_finite {p n : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hn : 0 < n)
    (hAll : f ∣ X^(p^n)-X)
    (hCheck : ∀ d : ℕ, d ∣ n → 0 < d → d ≤ n/2 →
      ∃ e : ℕ, d ∣ e ∧ IsCoprime f (X^(p^e)-X)) : Irreducible f := by
  have hf1 : f ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hdeg
    omega
  apply (hf.irreducible_iff_degree_lt hf1).2
  intro q hq hqd
  by_contra hnu
  have hq0 : q ≠ 0 := by
    intro he
    subst q
    exact hf.ne_zero (zero_dvd_iff.mp hqd)
  have hqPos : 0 < q.degree := degree_pos_of_not_isUnit_of_dvd_monic hf hnu hqd
  obtain ⟨g,hg,hgd⟩ := exists_irreducible_of_degree_pos hqPos
  have hqBound : q.natDegree ≤ n/2 := by
    rw [← hdeg]
    exact natDegree_le_iff_degree_le.mpr hq
  have hgBound := (natDegree_le_of_dvd hgd hq0).trans hqBound
  have hgF := hgd.trans hqd
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hgDvd : g.natDegree ∣ n :=
    (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mpr (by
      simpa only [Nat.card_zmod] using hgF.trans hAll)
  obtain ⟨e,he,hCoprime⟩ := hCheck _ hgDvd hg.natDegree_pos hgBound
  have hFrob : g ∣ (X^(p^e)-X : (ZMod p)[X]) := by
    simpa only [Nat.card_zmod] using (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp he
  exact hg.not_isUnit (hCoprime.isUnit_of_dvd' hgF hFrob)

private def evaluatedTerms (s : Terms) (bases : ℕ → Terms) : Terms :=
  s.flatMap fun a => (bases a.1).map (timesTerm (0,a.2))

private theorem eval_check {p n : ℕ} {f b : (ZMod p)[X]} (s : Terms) (bases : ℕ → Terms)
    (hB : ∀ i, i < n → (AdjoinRoot.mk f b)^i = AdjoinRoot.mk f (polyValue p (bases i)))
    (hs : s.all (fun a => decide (a.1 < n)) = true) :
    aeval (AdjoinRoot.mk f b) (polyValue p s) = AdjoinRoot.mk f (polyValue p (evaluatedTerms s bases)) := by
  induction s with
  | nil => simp [evaluatedTerms, polyValue]
  | cons a s ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [poly_cons, map_add, ih hs.2]
    rw [show evaluatedTerms (a :: s) bases = (bases a.1).map (timesTerm (0,a.2)) ++
      evaluatedTerms s bases by rfl, poly_append, map_add, poly_mul_row, map_mul]
    have hValue : termValue p a = (a.2 : (ZMod p)[X]) * X ^ a.1 := by
      rw [termValue, ← C_mul_X_pow_eq_monomial, C_eq_natCast]
    have hConst : termValue p (0,a.2) = (a.2 : (ZMod p)[X]) := by
      simp [termValue, monomial_zero_left, Polynomial.C_eq_natCast]
    simp only [hValue, hConst, map_mul, map_pow, map_natCast, Polynomial.aeval_X, hB _ hs.1]

private theorem reverse_map_of_certificate {p n : ℕ} {s : Terms}
    (hs : s.all (fun a => decide (a.1 < n+1)) = true)
    (hc : ∀ i : Fin (n+1), sunCoefficient n (n-i.val) % p = listCoeff s i.val % p) :
    (sunReverse n).map (Int.castRingHom (ZMod p)) = polyValue p s := by
  apply Polynomial.ext
  intro i
  rw [coeff_map, sunReverse_coeff, poly_coeff]
  by_cases hi : i ≤ n
  · have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hc ⟨i, by omega⟩)
    simpa only [if_pos hi, Int.castRingHom_apply, Int.cast_natCast] using h
  · rw [if_neg hi, map_zero, listCoeff_zero s (by omega) hs, Nat.cast_zero]

private def denseTermsFrom (i : ℕ) : List ℕ → Terms
  | [] => []
  | c :: tail => if c=0 then denseTermsFrom (i+1) tail
    else (i,c) :: denseTermsFrom (i+1) tail

private abbrev denseTerms : List ℕ → Terms := denseTermsFrom 0

private def coefficientCheck (p bound : ℕ) (s t : Terms) : Prop :=
  s.all (fun a => decide (a.1 < bound)) = true ∧
  t.all (fun a => decide (a.1 < bound)) = true ∧
  ∀ i : Fin bound, listCoeff s i % p = listCoeff t i % p

private instance (p bound : ℕ) (s t : Terms) : Decidable (coefficientCheck p bound s t) := by
  unfold coefficientCheck
  infer_instance

private theorem coefficient_check_sound {p bound : ℕ} {s t : Terms}
    (h : coefficientCheck p bound s t) : polyValue p s = polyValue p t :=
  checked_poly bound h.1 h.2.1 h.2.2

private theorem checked_mul_residue (p bound : ℕ) (f a b q r : Terms)
    (h : coefficientCheck p bound (timesList a b) (timesList q f ++ r)) :
    AdjoinRoot.mk (polyValue p f) (polyValue p a) * AdjoinRoot.mk (polyValue p f) (polyValue p b) =
      AdjoinRoot.mk (polyValue p f) (polyValue p r) := by
  apply mul_residue _ _ _ (polyValue p q)
  simpa only [poly_append,poly_mul] using coefficient_check_sound h

end A002893Rabin

namespace A002893Rabin.Degree45

local instance : Fact (Nat.Prime 227) := ⟨by norm_num⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def fTerms : Terms := (denseTerms [154, 146, 90, 217, 26, 25, 8, 60, 150, 115, 69, 210, 120, 206, 142, 43, 114, 192, 75, 154, 31, 64, 136, 176, 144, 75, 68, 174, 49, 26, 210, 209, 73, 49, 137, 71, 211, 54, 81, 139, 4, 82, 125, 165, 191, 1])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private noncomputable def f : (ZMod 227)[X] := polyValue 227 fTerms

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def firstTerms : Terms := (denseTerms [141, 143, 77, 212, 81, 211, 96, 89, 33, 200, 148, 155, 59, 85, 12, 66, 1, 201, 40, 81, 206, 131, 130, 58, 100, 145, 44, 131, 205, 91, 139, 68, 77, 94, 153, 206, 127, 156, 224, 5, 163, 34, 81, 62, 225])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def bases : Array Terms := #[
  [(0, 1)],
  (denseTerms [141, 143, 77, 212, 81, 211, 96, 89, 33, 200, 148, 155, 59, 85, 12, 66, 1, 201, 40, 81, 206, 131, 130, 58, 100, 145, 44, 131, 205, 91, 139, 68, 77, 94, 153, 206, 127, 156, 224, 5, 163, 34, 81, 62, 225]),
  (denseTerms [157, 211, 84, 13, 65, 154, 44, 125, 41, 162, 117, 216, 137, 9, 42, 181, 103, 123, 194, 185, 7, 82, 225, 47, 70, 51, 68, 143, 196, 192, 98, 76, 176, 122, 25, 111, 183, 206, 96, 201, 20, 165, 211, 217, 81]),
  (denseTerms [153, 117, 4, 133, 5, 181, 1, 178, 141, 8, 16, 126, 54, 26, 38, 137, 207, 46, 159, 93, 171, 163, 168, 26, 99, 48, 209, 23, 205, 145, 120, 89, 181, 22, 93, 44, 110, 52, 57, 206, 141, 153, 43, 119, 130]),
  (denseTerms [13, 154, 176, 65, 160, 5, 38, 17, 3, 151, 166, 188, 95, 95, 203, 107, 79, 112, 181, 151, 111, 82, 94, 97, 132, 213, 61, 59, 196, 55, 127, 197, 50, 215, 94, 47, 40, 121, 56, 112, 146, 8, 214, 196, 21]),
  (denseTerms [201, 182, 207, 179, 123, 63, 68, 146, 14, 96, 29, 84, 177, 33, 128, 12, 144, 94, 157, 80, 30, 29, 56, 90, 77, 172, 27, 34, 129, 160, 163, 99, 140, 26, 19, 11, 56, 68, 192, 67, 193, 37, 0, 167, 216]),
  (denseTerms [54, 7, 112, 26, 53, 179, 110, 214, 176, 11, 218, 88, 78, 88, 112, 112, 129, 214, 52, 48, 53, 24, 128, 210, 207, 11, 28, 174, 196, 111, 65, 71, 185, 203, 91, 150, 220, 107, 141, 74, 101, 184, 184, 69, 210]),
  (denseTerms [11, 132, 66, 126, 36, 144, 163, 66, 117, 155, 20, 128, 98, 35, 51, 214, 172, 55, 77, 101, 185, 75, 116, 190, 162, 104, 53, 88, 199, 125, 51, 140, 59, 106, 45, 82, 128, 34, 147, 147, 191, 156, 47, 181, 97]),
  (denseTerms [13, 75, 93, 69, 90, 114, 135, 2, 43, 75, 100, 6, 38, 200, 22, 59, 215, 206, 12, 48, 85, 190, 92, 112, 48, 160, 26, 22, 26, 64, 195, 207, 114, 151, 62, 69, 71, 136, 73, 153, 66, 192, 168, 87, 123]),
  (denseTerms [88, 226, 48, 175, 108, 225, 190, 41, 37, 124, 142, 85, 125, 89, 113, 124, 111, 69, 6, 3, 170, 198, 33, 106, 137, 125, 184, 80, 112, 180, 44, 90, 14, 84, 98, 29, 33, 92, 184, 203, 159, 134, 141, 172, 57]),
  (denseTerms [147, 51, 52, 217, 38, 19, 126, 106, 73, 65, 220, 84, 90, 218, 191, 127, 68, 105, 205, 86, 121, 47, 165, 97, 27, 190, 214, 107, 125, 91, 70, 57, 42, 177, 208, 118, 153, 55, 171, 124, 178, 36, 145, 84, 40]),
  (denseTerms [0, 126, 14, 167, 100, 61, 180, 3, 150, 105, 76, 89, 201, 163, 127, 217, 200, 191, 173, 9, 32, 46, 166, 61, 33, 199, 154, 179, 212, 45, 72, 142, 82, 8, 199, 16, 72, 0, 81, 10, 112, 19, 161, 32, 132]),
  (denseTerms [38, 218, 129, 69, 20, 95, 108, 129, 181, 221, 207, 59, 64, 192, 203, 187, 63, 148, 31, 86, 52, 6, 10, 91, 216, 132, 145, 48, 119, 185, 46, 61, 162, 183, 117, 225, 215, 3, 222, 98, 3, 21, 125, 32, 184]),
  (denseTerms [183, 158, 217, 105, 50, 12, 9, 143, 199, 36, 117, 39, 56, 67, 175, 90, 161, 51, 215, 1, 13, 164, 54, 89, 12, 53, 183, 129, 215, 202, 34, 206, 37, 181, 77, 57, 23, 171, 19, 97, 49, 38, 151, 73, 168]),
  (denseTerms [62, 84, 154, 122, 115, 177, 129, 45, 221, 126, 60, 5, 121, 200, 21, 111, 186, 47, 179, 47, 44, 74, 83, 12, 61, 80, 147, 148, 111, 204, 169, 66, 81, 128, 200, 156, 142, 88, 99, 17, 92, 79, 82, 226, 27]),
  (denseTerms [82, 101, 210, 110, 16, 211, 95, 83, 178, 171, 42, 57, 210, 193, 24, 208, 11, 195, 197, 205, 219, 70, 187, 188, 9, 0, 134, 93, 62, 86, 226, 82, 80, 134, 44, 30, 192, 82, 181, 121, 67, 140, 159, 73, 193]),
  (denseTerms [220, 121, 37, 3, 190, 4, 20, 29, 89, 141, 205, 187, 60, 219, 198, 107, 34, 100, 47, 123, 47, 73, 182, 121, 159, 148, 102, 60, 55, 0, 134, 41, 37, 95, 214, 15, 34, 9, 102, 131, 92, 184, 206, 45, 124]),
  (denseTerms [185, 36, 79, 178, 131, 107, 2, 111, 145, 53, 125, 22, 28, 63, 74, 51, 116, 130, 109, 213, 3, 17, 81, 161, 22, 152, 111, 36, 20, 137, 48, 214, 216, 126, 14, 196, 35, 222, 182, 146, 61, 85, 149, 208, 87]),
  (denseTerms [204, 197, 93, 34, 210, 136, 211, 167, 93, 135, 69, 57, 172, 16, 201, 23, 169, 83, 126, 221, 109, 61, 35, 216, 196, 148, 88, 211, 212, 106, 84, 209, 36, 201, 11, 7, 189, 168, 14, 157, 190, 209, 69, 40, 15]),
  (denseTerms [18, 154, 134, 55, 36, 16, 159, 151, 39, 80, 182, 99, 1, 1, 210, 200, 24, 122, 31, 55, 130, 170, 80, 152, 211, 100, 183, 202, 195, 175, 126, 184, 132, 25, 42, 185, 82, 213, 101, 74, 217, 100, 73, 129, 170]),
  (denseTerms [67, 30, 72, 86, 59, 138, 159, 224, 96, 2, 83, 101, 100, 92, 176, 124, 8, 158, 186, 74, 100, 211, 5, 41, 0, 79, 15, 10, 219, 133, 76, 64, 223, 109, 139, 122, 150, 112, 107, 169, 185, 108, 40, 194, 146]),
  (denseTerms [60, 179, 66, 32, 29, 147, 172, 204, 183, 96, 22, 12, 73, 71, 51, 132, 107, 191, 166, 172, 126, 173, 54, 200, 83, 83, 66, 144, 193, 121, 135, 81, 135, 225, 203, 202, 140, 164, 62, 212, 86, 209, 157, 211, 129]),
  (denseTerms [44, 66, 156, 58, 111, 55, 36, 3, 21, 39, 103, 45, 33, 212, 22, 145, 217, 40, 0, 169, 171, 13, 78, 128, 97, 103, 144, 11, 47, 200, 46, 131, 159, 192, 103, 56, 203, 56, 169, 157, 215, 18, 81, 195, 154]),
  (denseTerms [100, 102, 221, 188, 163, 220, 207, 11, 114, 47, 191, 151, 67, 119, 51, 215, 24, 100, 103, 145, 157, 83, 69, 223, 122, 192, 196, 218, 175, 191, 164, 134, 103, 121, 78, 60, 175, 134, 92, 220, 92, 96, 185, 74, 192]),
  (denseTerms [208, 1, 157, 151, 132, 166, 177, 206, 5, 139, 110, 1, 169, 44, 114, 204, 164, 214, 90, 160, 50, 131, 147, 5, 212, 197, 111, 32, 46, 21, 0, 220, 139, 53, 139, 154, 168, 152, 175, 158, 90, 99, 100, 160, 204]),
  (denseTerms [87, 23, 32, 163, 129, 32, 142, 126, 179, 0, 161, 134, 189, 48, 217, 53, 188, 112, 225, 191, 129, 175, 138, 225, 129, 124, 1, 192, 192, 86, 68, 99, 61, 197, 140, 41, 18, 204, 216, 211, 19, 115, 120, 162, 26]),
  (denseTerms [147, 182, 47, 125, 204, 1, 36, 53, 103, 138, 5, 88, 9, 130, 101, 205, 209, 98, 166, 126, 143, 4, 215, 176, 22, 87, 174, 62, 156, 1, 17, 191, 74, 203, 93, 137, 100, 183, 80, 132, 144, 128, 22, 119, 24]),
  (denseTerms [91, 214, 42, 168, 8, 34, 51, 142, 51, 100, 119, 170, 86, 118, 30, 67, 129, 207, 96, 108, 50, 70, 118, 182, 118, 50, 131, 16, 209, 96, 91, 137, 147, 49, 223, 190, 216, 126, 206, 30, 128, 153, 60, 199, 31]),
  (denseTerms [186, 92, 137, 174, 81, 143, 134, 125, 137, 91, 68, 50, 168, 1, 156, 164, 201, 157, 27, 77, 126, 177, 9, 113, 117, 45, 107, 25, 132, 112, 199, 135, 225, 1, 103, 50, 37, 39, 32, 161, 112, 148, 50, 132, 189]),
  (denseTerms [100, 161, 133, 188, 160, 163, 195, 64, 48, 95, 31, 46, 217, 35, 97, 145, 210, 23, 119, 3, 167, 81, 88, 165, 103, 118, 51, 64, 37, 47, 106, 167, 78, 76, 183, 203, 154, 170, 51, 11, 89, 56, 43, 154, 135]),
  (denseTerms [44, 207, 225, 149, 72, 84, 139, 91, 154, 113, 55, 88, 209, 51, 43, 129, 205, 54, 190, 98, 59, 48, 109, 216, 77, 164, 108, 174, 168, 105, 174, 113, 29, 90, 218, 126, 45, 73, 60, 73, 90, 51, 135, 201, 128]),
  (denseTerms [199, 1, 115, 158, 118, 71, 50, 116, 99, 35, 60, 88, 99, 98, 175, 109, 41, 82, 42, 207, 108, 205, 21, 31, 20, 113, 53, 123, 96, 156, 14, 224, 202, 193, 87, 224, 181, 54, 22, 22, 74, 179, 2, 142, 180]),
  (denseTerms [176, 22, 73, 80, 100, 189, 39, 131, 45, 167, 148, 134, 0, 108, 144, 17, 8, 160, 94, 198, 193, 21, 176, 139, 84, 60, 137, 179, 41, 39, 158, 136, 30, 176, 183, 27, 60, 108, 92, 183, 38, 138, 108, 211, 47]),
  (denseTerms [103, 142, 114, 45, 17, 166, 136, 30, 18, 69, 141, 109, 176, 68, 188, 118, 72, 217, 21, 117, 173, 34, 198, 144, 138, 103, 155, 160, 180, 14, 27, 178, 103, 20, 77, 147, 149, 98, 151, 83, 173, 163, 157, 0, 147]),
  (denseTerms [215, 16, 198, 198, 118, 93, 35, 93, 53, 98, 139, 194, 185, 222, 133, 156, 148, 28, 160, 119, 127, 57, 200, 172, 64, 39, 36, 216, 147, 74, 113, 144, 175, 140, 59, 215, 194, 89, 2, 224, 221, 50, 163, 125, 145]),
  (denseTerms [190, 53, 18, 56, 222, 105, 6, 160, 12, 13, 74, 5, 98, 50, 128, 197, 52, 159, 67, 191, 138, 135, 110, 123, 160, 135, 35, 77, 194, 7, 141, 209, 158, 216, 163, 18, 42, 170, 219, 221, 105, 115, 116, 114, 33]),
  (denseTerms [52, 21, 191, 120, 134, 9, 87, 138, 187, 99, 109, 163, 135, 46, 82, 47, 182, 154, 21, 176, 28, 15, 136, 193, 137, 220, 197, 128, 1, 16, 171, 172, 176, 33, 102, 90, 113, 152, 44, 34, 53, 208, 36, 156, 61]),
  (denseTerms [96, 123, 169, 210, 11, 118, 146, 82, 167, 189, 185, 220, 107, 109, 197, 90, 52, 117, 127, 156, 92, 10, 42, 185, 203, 42, 198, 153, 147, 132, 130, 209, 77, 85, 132, 84, 219, 12, 29, 98, 54, 104, 218, 122, 99]),
  (denseTerms [141, 208, 22, 23, 85, 108, 7, 172, 148, 177, 212, 129, 201, 37, 116, 219, 166, 180, 217, 27, 63, 188, 196, 176, 156, 2, 20, 211, 170, 70, 62, 71, 132, 111, 213, 179, 214, 120, 35, 12, 122, 144, 158, 34, 108]),
  (denseTerms [131, 103, 128, 112, 85, 201, 197, 81, 39, 175, 86, 158, 4, 97, 7, 204, 84, 135, 24, 196, 24, 95, 130, 61, 178, 119, 189, 127, 18, 40, 225, 6, 98, 90, 189, 189, 43, 71, 77, 17, 194, 12, 216, 72, 36]),
  (denseTerms [197, 147, 32, 29, 126, 176, 103, 165, 85, 123, 121, 94, 219, 127, 93, 178, 39, 149, 53, 145, 157, 119, 190, 206, 72, 147, 59, 117, 209, 194, 88, 81, 52, 178, 187, 158, 49, 88, 142, 55, 172, 85, 88, 6, 200]),
  (denseTerms [167, 140, 132, 4, 51, 222, 147, 71, 129, 162, 56, 97, 194, 209, 77, 52, 75, 100, 61, 1, 84, 143, 63, 86, 157, 48, 142, 35, 96, 57, 163, 27, 141, 118, 201, 93, 220, 154, 45, 191, 132, 18, 73, 223, 181]),
  (denseTerms [115, 29, 140, 55, 99, 80, 53, 181, 167, 137, 24, 81, 176, 36, 17, 27, 168, 207, 88, 202, 0, 67, 41, 210, 163, 87, 161, 225, 14, 120, 182, 23, 109, 109, 45, 190, 28, 102, 97, 105, 15, 95, 159, 17, 70]),
  (denseTerms [18, 25, 190, 169, 39, 79, 121, 159, 115, 127, 172, 25, 106, 10, 146, 115, 168, 163, 24, 185, 139, 190, 172, 142, 64, 176, 84, 176, 34, 36, 132, 89, 183, 38, 142, 118, 112, 27, 59, 65, 56, 166, 190, 95, 71]),
  (denseTerms [203, 77, 208, 130, 62, 191, 65, 187, 59, 52, 152, 81, 150, 28, 167, 44, 18, 161, 176, 108, 84, 100, 0, 116, 168, 224, 104, 126, 183, 175, 120, 98, 73, 93, 125, 114, 36, 122, 63, 194, 67, 8, 95, 202, 174])
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def remainders : Array Terms := #[
  [(1, 1)],
  (denseTerms [141, 143, 77, 212, 81, 211, 96, 89, 33, 200, 148, 155, 59, 85, 12, 66, 1, 201, 40, 81, 206, 131, 130, 58, 100, 145, 44, 131, 205, 91, 139, 68, 77, 94, 153, 206, 127, 156, 224, 5, 163, 34, 81, 62, 225]),
  (denseTerms [127, 161, 60, 39, 8, 55, 203, 7, 208, 27, 24, 218, 181, 220, 88, 58, 134, 31, 155, 21, 180, 6, 147, 57, 106, 24, 156, 106, 86, 125, 43, 207, 148, 21, 42, 105, 164, 198, 161, 192, 136, 31, 59, 115, 22]),
  (denseTerms [194, 204, 212, 51, 18, 34, 224, 64, 37, 226, 156, 180, 51, 104, 36, 56, 33, 216, 180, 60, 90, 86, 144, 195, 77, 163, 63, 66, 120, 175, 21, 207, 82, 23, 106, 43, 216, 128, 67, 207, 54, 210, 116, 201, 189]),
  (denseTerms [77, 149, 222, 190, 109, 206, 118, 219, 200, 73, 99, 3, 119, 49, 73, 97, 4, 194, 167, 0, 45, 77, 44, 122, 181, 175, 160, 226, 72, 213, 35, 206, 136, 187, 74, 122, 135, 143, 15, 3, 56, 52, 142, 22, 63]),
  (denseTerms [49, 164, 122, 203, 73, 152, 119, 113, 87, 134, 103, 200, 109, 130, 1, 26, 111, 171, 51, 47, 42, 41, 187, 55, 213, 139, 3, 115, 138, 117, 140, 9, 161, 193, 194, 41, 161, 221, 81, 156, 57, 160, 5, 23, 24]),
  (denseTerms [151, 116, 200, 204, 93, 40, 69, 197, 201, 200, 100, 39, 43, 125, 9, 170, 102, 48, 35, 101, 138, 157, 23, 98, 207, 78, 166, 59, 44, 210, 187, 36, 51, 3, 112, 129, 182, 214, 47, 118, 37, 15, 104, 163, 123]),
  (denseTerms [105, 207, 60, 6, 136, 146, 112, 114, 179, 164, 226, 71, 102, 15, 114, 226, 12, 75, 109, 11, 141, 70, 112, 143, 102, 156, 20, 70, 164, 12, 127, 13, 101, 84, 84, 216, 60, 31, 195, 65, 64, 109, 59, 219, 200]),
  (denseTerms [89, 130, 114, 76, 179, 154, 82, 124, 60, 47, 113, 3, 161, 105, 112, 69, 187, 212, 189, 146, 37, 147, 224, 89, 167, 128, 208, 86, 218, 37, 93, 56, 60, 198, 80, 90, 159, 168, 196, 97, 216, 88, 90, 221, 219]),
  (denseTerms [53, 119, 194, 162, 157, 63, 157, 218, 12, 74, 49, 179, 174, 163, 106, 154, 78, 25, 57, 48, 224, 182, 136, 154, 115, 66, 51, 125, 123, 192, 53, 129, 183, 76, 200, 40, 97, 93, 25, 17, 83, 11, 137, 223, 110]),
  (denseTerms [29, 139, 17, 222, 61, 206, 26, 2, 158, 169, 72, 93, 31, 125, 19, 208, 141, 215, 155, 60, 5, 128, 39, 201, 102, 115, 4, 153, 76, 80, 39, 77, 74, 138, 66, 134, 148, 48, 138, 204, 209, 95, 157, 36, 1]),
  (denseTerms [171, 16, 202, 212, 208, 144, 106, 166, 156, 83, 29, 205, 148, 171, 33, 202, 184, 67, 200, 134, 221, 86, 42, 110, 101, 165, 179, 216, 104, 85, 139, 44, 221, 123, 73, 5, 34, 49, 178, 133, 158, 163, 86, 208, 126]),
  (denseTerms [199, 6, 162, 216, 52, 224, 31, 41, 74, 101, 103, 28, 167, 52, 141, 49, 218, 7, 86, 76, 225, 197, 202, 133, 218, 83, 11, 210, 224, 131, 113, 223, 178, 54, 22, 18, 34, 184, 145, 43, 94, 205, 122, 42, 153]),
  (denseTerms [88, 223, 146, 85, 157, 92, 184, 153, 199, 91, 162, 17, 37, 76, 180, 152, 212, 84, 38, 157, 135, 38, 89, 127, 51, 127, 83, 190, 151, 143, 203, 25, 50, 123, 193, 101, 152, 118, 155, 217, 36, 145, 90, 124, 126]),
  (denseTerms [1, 7, 201, 185, 23, 31, 115, 152, 7, 192, 116, 13, 146, 8, 100, 25, 113, 20, 29, 185, 81, 62, 130, 151, 109, 10, 0, 95, 182, 220, 169, 27, 127, 76, 143, 135, 142, 13, 53, 133, 21, 121, 7, 88, 187]),
  (denseTerms [146, 187, 157, 19, 209, 34, 69, 202, 171, 106, 57, 83, 103, 223, 153, 149, 59, 0, 134, 59, 143, 12, 67, 12, 43, 212, 203, 81, 50, 74, 118, 203, 109, 41, 112, 165, 149, 153, 11, 203, 182, 184, 77, 133, 195]),
  (denseTerms [41, 143, 215, 214, 58, 204, 36, 56, 218, 89, 206, 48, 195, 178, 192, 72, 218, 24, 159, 60, 181, 79, 208, 194, 170, 128, 221, 175, 101, 141, 124, 37, 67, 78, 124, 75, 151, 24, 117, 174, 128, 113, 196, 54, 15]),
  (denseTerms [172, 129, 88, 214, 67, 135, 31, 111, 2, 135, 184, 111, 19, 181, 172, 172, 12, 33, 91, 78, 27, 163, 53, 87, 159, 81, 65, 138, 192, 223, 77, 171, 86, 110, 37, 162, 0, 90, 174, 209, 23, 103, 210, 69, 204]),
  (denseTerms [140, 187, 109, 14, 217, 49, 63, 30, 191, 19, 212, 168, 93, 20, 29, 24, 72, 4, 106, 1, 176, 24, 50, 197, 166, 114, 222, 38, 167, 132, 212, 106, 208, 64, 91, 1, 95, 151, 56, 121, 113, 31, 182, 150, 146]),
  (denseTerms [174, 32, 171, 183, 44, 109, 130, 65, 65, 104, 187, 62, 127, 23, 217, 9, 80, 138, 129, 77, 4, 211, 75, 30, 98, 47, 130, 70, 65, 116, 209, 7, 55, 180, 196, 214, 80, 96, 112, 164, 112, 176, 119, 160, 156]),
  (denseTerms [0, 169, 71, 145, 202, 78, 198, 153, 212, 109, 163, 98, 187, 54, 68, 133, 21, 65, 78, 90, 143, 182, 179, 84, 6, 19, 24, 155, 194, 157, 95, 160, 147, 124, 159, 1, 166, 45, 116, 107, 224, 154, 89, 139, 37]),
  (denseTerms [140, 28, 162, 163, 205, 75, 161, 64, 165, 114, 181, 204, 226, 69, 113, 152, 10, 164, 78, 40, 102, 136, 31, 122, 63, 215, 133, 164, 132, 17, 178, 164, 6, 102, 19, 193, 123, 63, 220, 226, 204, 38, 83, 82, 160]),
  (denseTerms [202, 125, 167, 12, 32, 215, 25, 180, 130, 44, 89, 208, 139, 158, 111, 178, 214, 95, 188, 220, 130, 226, 99, 145, 205, 39, 109, 176, 176, 97, 70, 17, 136, 31, 170, 204, 105, 106, 96, 199, 144, 186, 64, 14, 28]),
  (denseTerms [31, 109, 4, 78, 3, 63, 80, 4, 38, 109, 1, 59, 186, 115, 90, 28, 81, 134, 197, 36, 129, 149, 149, 182, 91, 203, 125, 119, 196, 118, 70, 132, 118, 85, 192, 157, 143, 112, 76, 32, 84, 72, 52, 92, 205]),
  (denseTerms [171, 174, 84, 30, 199, 116, 193, 150, 219, 201, 3, 20, 214, 26, 4, 219, 162, 108, 45, 161, 151, 151, 195, 106, 210, 143, 167, 20, 29, 157, 144, 143, 143, 70, 154, 176, 105, 86, 134, 17, 28, 6, 64, 31, 222]),
  (denseTerms [5, 130, 210, 169, 164, 60, 106, 162, 178, 163, 160, 195, 221, 49, 213, 129, 82, 160, 128, 75, 151, 111, 145, 19, 138, 1, 127, 95, 104, 148, 142, 87, 212, 149, 147, 65, 166, 223, 73, 124, 114, 37, 13, 100, 170]),
  (denseTerms [208, 182, 86, 100, 16, 167, 177, 179, 42, 220, 136, 0, 128, 85, 163, 151, 171, 181, 49, 166, 136, 190, 191, 129, 92, 108, 219, 167, 52, 139, 216, 162, 80, 179, 3, 160, 215, 213, 15, 37, 60, 31, 166, 16, 138]),
  (denseTerms [156, 84, 48, 122, 173, 21, 173, 103, 27, 188, 206, 162, 107, 116, 142, 86, 197, 92, 110, 65, 94, 121, 185, 13, 74, 62, 50, 194, 125, 206, 74, 158, 50, 164, 104, 48, 121, 221, 225, 43, 211, 125, 7, 86, 215]),
  (denseTerms [76, 51, 163, 182, 37, 165, 225, 212, 4, 14, 71, 74, 65, 10, 193, 150, 88, 53, 47, 25, 78, 90, 9, 127, 93, 219, 199, 207, 59, 84, 187, 76, 172, 13, 208, 92, 80, 120, 114, 89, 26, 88, 58, 14, 208]),
  (denseTerms [148, 84, 120, 66, 212, 55, 201, 115, 18, 135, 192, 76, 88, 54, 219, 58, 8, 70, 202, 198, 111, 199, 72, 153, 139, 225, 5, 78, 5, 180, 118, 27, 46, 153, 147, 124, 6, 96, 98, 140, 14, 212, 45, 81, 215]),
  (denseTerms [93, 115, 77, 171, 0, 137, 164, 190, 188, 92, 8, 184, 5, 109, 10, 32, 14, 67, 151, 15, 221, 25, 110, 141, 177, 182, 53, 95, 68, 16, 142, 118, 155, 150, 186, 26, 183, 226, 18, 9, 125, 37, 67, 73, 14]),
  (denseTerms [204, 149, 164, 53, 81, 32, 9, 71, 76, 186, 25, 18, 102, 152, 143, 188, 12, 51, 1, 116, 88, 87, 39, 65, 69, 181, 70, 87, 110, 134, 112, 166, 163, 166, 215, 53, 221, 58, 134, 76, 154, 43, 209, 226, 135]),
  (denseTerms [179, 10, 96, 111, 163, 175, 83, 222, 144, 216, 40, 39, 31, 98, 16, 45, 82, 202, 165, 216, 147, 198, 157, 155, 78, 22, 67, 180, 44, 5, 121, 49, 89, 189, 6, 90, 126, 182, 4, 209, 120, 192, 219, 17, 206]),
  (denseTerms [86, 143, 195, 144, 44, 151, 30, 193, 92, 206, 98, 16, 82, 68, 150, 174, 173, 93, 1, 163, 137, 207, 34, 82, 46, 182, 40, 132, 46, 17, 101, 91, 48, 127, 39, 126, 84, 132, 24, 39, 179, 180, 8, 139, 207]),
  (denseTerms [200, 132, 100, 176, 142, 217, 113, 210, 174, 218, 111, 131, 191, 61, 159, 210, 141, 112, 115, 219, 118, 32, 65, 113, 191, 22, 137, 214, 153, 55, 202, 203, 42, 114, 208, 194, 170, 2, 119, 33, 131, 131, 17, 126, 205]),
  (denseTerms [39, 4, 177, 48, 153, 145, 60, 222, 26, 189, 137, 70, 188, 108, 103, 168, 17, 38, 103, 211, 172, 136, 184, 67, 147, 28, 193, 53, 104, 23, 45, 17, 170, 207, 51, 66, 208, 170, 118, 152, 87, 160, 191, 218, 44]),
  (denseTerms [34, 110, 161, 163, 217, 79, 162, 122, 133, 208, 154, 164, 41, 182, 95, 157, 80, 190, 97, 172, 137, 143, 138, 61, 168, 154, 47, 134, 20, 39, 158, 164, 32, 1, 204, 78, 154, 131, 18, 157, 83, 160, 180, 226, 184]),
  (denseTerms [112, 32, 188, 173, 70, 91, 18, 152, 110, 221, 125, 215, 41, 30, 127, 92, 66, 36, 133, 132, 159, 130, 63, 224, 139, 136, 188, 210, 203, 19, 163, 52, 68, 211, 157, 195, 91, 76, 91, 138, 167, 40, 37, 195, 142]),
  (denseTerms [223, 108, 149, 166, 89, 3, 31, 147, 15, 82, 121, 46, 139, 59, 170, 138, 147, 4, 154, 11, 64, 40, 85, 145, 198, 93, 17, 186, 1, 207, 53, 185, 182, 111, 88, 54, 206, 58, 8, 118, 12, 20, 157, 118, 48]),
  (denseTerms [10, 177, 116, 127, 7, 173, 90, 212, 184, 51, 176, 114, 64, 119, 204, 41, 183, 143, 91, 169, 199, 8, 71, 55, 108, 61, 137, 108, 204, 144, 122, 194, 96, 206, 203, 188, 25, 142, 9, 98, 78, 75, 143, 191, 165]),
  (denseTerms [134, 28, 47, 183, 120, 133, 33, 28, 179, 105, 51, 208, 10, 82, 121, 223, 130, 220, 177, 142, 182, 92, 168, 120, 86, 164, 90, 68, 69, 107, 132, 104, 197, 144, 140, 47, 158, 196, 75, 78, 85, 96, 120, 159, 25]),
  (denseTerms [136, 48, 73, 116, 178, 171, 208, 68, 67, 6, 175, 105, 129, 102, 171, 78, 171, 105, 27, 36, 191, 33, 109, 141, 75, 14, 114, 139, 204, 226, 203, 134, 92, 198, 154, 36, 35, 218, 91, 36, 103, 121, 52, 117, 49]),
  (denseTerms [25, 157, 153, 163, 173, 13, 96, 152, 34, 213, 48, 184, 223, 138, 59, 48, 83, 46, 169, 27, 76, 118, 120, 25, 186, 146, 11, 207, 59, 158, 216, 5, 82, 205, 91, 198, 10, 96, 137, 139, 48, 72, 56, 64, 29]),
  (denseTerms [187, 14, 109, 213, 130, 178, 170, 148, 32, 72, 5, 39, 71, 112, 220, 9, 68, 0, 4, 153, 223, 46, 191, 195, 111, 40, 57, 32, 124, 20, 163, 150, 191, 13, 112, 8, 180, 9, 164, 169, 95, 184, 36, 149, 96]),
  (denseTerms [84, 168, 26, 121, 7, 219, 217, 93, 22, 79, 172, 35, 51, 104, 143, 123, 168, 119, 147, 53, 35, 20, 103, 112, 73, 179, 172, 105, 31, 4, 207, 158, 103, 16, 189, 186, 81, 189, 213, 68, 22, 34, 141, 8, 44]),
  [(1, 1)]
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_1 : (AdjoinRoot.mk f X)^1 = AdjoinRoot.mk f (polyValue 227 [(1,1)]) := by
  rw [pow_one,poly_X]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_2 : (AdjoinRoot.mk f X)^2 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(1+1) = _
  rw [pow_add, xpow_1]
  exact checked_mul_residue 227 92 fTerms [(1,1)] [(1,1)] q (denseTerms [0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_3 : (AdjoinRoot.mk f X)^3 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(2+1) = _
  rw [pow_add, xpow_2, xpow_1]
  exact checked_mul_residue 227 92 fTerms (denseTerms [0, 0, 1]) [(1,1)] q (denseTerms [0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_6 : (AdjoinRoot.mk f X)^6 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(3+3) = _
  rw [pow_add, xpow_3]
  exact checked_mul_residue 227 92 fTerms (denseTerms [0, 0, 0, 1]) (denseTerms [0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_7 : (AdjoinRoot.mk f X)^7 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(6+1) = _
  rw [pow_add, xpow_6, xpow_1]
  exact checked_mul_residue 227 92 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 1]) [(1,1)] q (denseTerms [0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_14 : (AdjoinRoot.mk f X)^14 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(7+7) = _
  rw [pow_add, xpow_7]
  exact checked_mul_residue 227 92 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_28 : (AdjoinRoot.mk f X)^28 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(14+14) = _
  rw [pow_add, xpow_14]
  exact checked_mul_residue 227 92 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_56 : (AdjoinRoot.mk f X)^56 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [32, 68, 191, 89, 7, 17, 145, 123, 200, 205, 32, 153, 111, 200, 79, 99, 203, 86, 170, 157, 163, 28, 190, 134, 34, 37, 130, 220, 5, 163, 93, 213, 61, 34, 140, 9, 92, 87, 133, 24, 131, 140, 115, 9, 90])) := by
  let q : Terms := (denseTerms [215, 64, 206, 18, 106, 1, 136, 8, 147, 223, 36, 1])
  change (AdjoinRoot.mk f X)^(28+28) = _
  rw [pow_add, xpow_28]
  exact checked_mul_residue 227 92 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [32, 68, 191, 89, 7, 17, 145, 123, 200, 205, 32, 153, 111, 200, 79, 99, 203, 86, 170, 157, 163, 28, 190, 134, 34, 37, 130, 220, 5, 163, 93, 213, 61, 34, 140, 9, 92, 87, 133, 24, 131, 140, 115, 9, 90]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_112 : (AdjoinRoot.mk f X)^112 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [196, 139, 6, 207, 43, 88, 143, 221, 165, 205, 80, 4, 60, 133, 26, 141, 38, 143, 176, 207, 6, 86, 194, 154, 209, 206, 168, 193, 187, 122, 157, 146, 45, 112, 132, 99, 58, 200, 3, 88, 84, 166, 183, 172, 97])) := by
  let q : Terms := (denseTerms [197, 16, 153, 188, 89, 125, 126, 140, 203, 117, 3, 142, 141, 211, 225, 198, 7, 71, 33, 40, 100, 151, 180, 116, 130, 16, 26, 120, 51, 124, 77, 155, 31, 46, 42, 100, 12, 49, 127, 79, 142, 166, 163, 155])
  change (AdjoinRoot.mk f X)^(56+56) = _
  rw [pow_add, xpow_56]
  exact checked_mul_residue 227 92 fTerms (denseTerms [32, 68, 191, 89, 7, 17, 145, 123, 200, 205, 32, 153, 111, 200, 79, 99, 203, 86, 170, 157, 163, 28, 190, 134, 34, 37, 130, 220, 5, 163, 93, 213, 61, 34, 140, 9, 92, 87, 133, 24, 131, 140, 115, 9, 90]) (denseTerms [32, 68, 191, 89, 7, 17, 145, 123, 200, 205, 32, 153, 111, 200, 79, 99, 203, 86, 170, 157, 163, 28, 190, 134, 34, 37, 130, 220, 5, 163, 93, 213, 61, 34, 140, 9, 92, 87, 133, 24, 131, 140, 115, 9, 90]) q (denseTerms [196, 139, 6, 207, 43, 88, 143, 221, 165, 205, 80, 4, 60, 133, 26, 141, 38, 143, 176, 207, 6, 86, 194, 154, 209, 206, 168, 193, 187, 122, 157, 146, 45, 112, 132, 99, 58, 200, 3, 88, 84, 166, 183, 172, 97]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_113 : (AdjoinRoot.mk f X)^113 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [44, 108, 35, 68, 182, 115, 220, 225, 199, 133, 95, 140, 168, 54, 206, 168, 206, 28, 132, 220, 151, 154, 60, 147, 33, 198, 193, 88, 207, 162, 182, 87, 102, 59, 216, 55, 62, 41, 61, 140, 154, 75, 72, 68, 32])) := by
  let q : Terms := [(0, 97)]
  change (AdjoinRoot.mk f X)^(112+1) = _
  rw [pow_add, xpow_112, xpow_1]
  exact checked_mul_residue 227 92 fTerms (denseTerms [196, 139, 6, 207, 43, 88, 143, 221, 165, 205, 80, 4, 60, 133, 26, 141, 38, 143, 176, 207, 6, 86, 194, 154, 209, 206, 168, 193, 187, 122, 157, 146, 45, 112, 132, 99, 58, 200, 3, 88, 84, 166, 183, 172, 97]) [(1,1)] q (denseTerms [44, 108, 35, 68, 182, 115, 220, 225, 199, 133, 95, 140, 168, 54, 206, 168, 206, 28, 132, 220, 151, 154, 60, 147, 33, 198, 193, 88, 207, 162, 182, 87, 102, 59, 216, 55, 62, 41, 61, 140, 154, 75, 72, 68, 32]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_226 : (AdjoinRoot.mk f X)^226 =
    AdjoinRoot.mk f (polyValue 227 (denseTerms [198, 142, 3, 125, 166, 127, 208, 217, 220, 160, 4, 70, 32, 165, 34, 159, 37, 132, 167, 14, 152, 203, 59, 204, 10, 194, 181, 26, 135, 215, 55, 218, 142, 88, 169, 65, 195, 169, 118, 65, 68, 83, 219, 199, 89])) := by
  let q : Terms := (denseTerms [141, 104, 211, 61, 210, 66, 1, 5, 201, 184, 131, 15, 61, 151, 69, 156, 120, 208, 11, 207, 19, 63, 199, 68, 32, 193, 112, 74, 164, 110, 126, 223, 161, 145, 128, 200, 136, 165, 70, 1, 186, 184, 129, 116])
  change (AdjoinRoot.mk f X)^(113+113) = _
  rw [pow_add, xpow_113]
  exact checked_mul_residue 227 92 fTerms (denseTerms [44, 108, 35, 68, 182, 115, 220, 225, 199, 133, 95, 140, 168, 54, 206, 168, 206, 28, 132, 220, 151, 154, 60, 147, 33, 198, 193, 88, 207, 162, 182, 87, 102, 59, 216, 55, 62, 41, 61, 140, 154, 75, 72, 68, 32]) (denseTerms [44, 108, 35, 68, 182, 115, 220, 225, 199, 133, 95, 140, 168, 54, 206, 168, 206, 28, 132, 220, 151, 154, 60, 147, 33, 198, 193, 88, 207, 162, 182, 87, 102, 59, 216, 55, 62, 41, 61, 140, 154, 75, 72, 68, 32]) q (denseTerms [198, 142, 3, 125, 166, 127, 208, 217, 220, 160, 4, 70, 32, 165, 34, 159, 37, 132, 167, 14, 152, 203, 59, 204, 10, 194, 181, 26, 135, 215, 55, 218, 142, 88, 169, 65, 195, 169, 118, 65, 68, 83, 219, 199, 89]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_227 : (AdjoinRoot.mk f X)^227 =
    AdjoinRoot.mk f (polyValue 227 firstTerms) := by
  let q : Terms := [(0, 89)]
  change (AdjoinRoot.mk f X)^(226+1) = _
  rw [pow_add, xpow_226, xpow_1]
  exact checked_mul_residue 227 92 fTerms (denseTerms [198, 142, 3, 125, 166, 127, 208, 217, 220, 160, 4, 70, 32, 165, 34, 159, 37, 132, 167, 14, 152, 203, 59, 204, 10, 194, 181, 26, 135, 215, 55, 218, 142, 88, 169, 65, 195, 169, 118, 65, 68, 83, 219, 199, 89]) [(1,1)] q firstTerms (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem first_eq : AdjoinRoot.mk f (X^227) = AdjoinRoot.mk f (polyValue 227 firstTerms) := by
  rw [map_pow]
  exact xpow_227

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_0 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^0 =
    AdjoinRoot.mk f (polyValue 227 bases[0]!) := by
  change _ = AdjoinRoot.mk f (polyValue 227 [(0,1)])
  simp only [pow_zero,poly_const,Nat.cast_one,map_one]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_1 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^1 =
    AdjoinRoot.mk f (polyValue 227 bases[1]!) := by
  change _ = AdjoinRoot.mk f (polyValue 227 firstTerms)
  rw [pow_one]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_2 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^2 =
    AdjoinRoot.mk f (polyValue 227 bases[2]!) := by
  let q : Terms := (denseTerms [19, 14, 156, 80, 116, 43, 197, 162, 128, 121, 57, 161, 170, 84, 10, 11, 173, 28, 99, 6, 164, 97, 159, 201, 57, 163, 146, 196, 143, 176, 172, 13, 193, 9, 197, 121, 3, 55, 109, 98, 192, 24, 123, 4])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(1+1) = _
  rw [pow_succ,basis_pow_1]
  exact checked_mul_residue 227 92 fTerms bases[1]! firstTerms q bases[2]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_3 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^3 =
    AdjoinRoot.mk f (polyValue 227 bases[3]!) := by
  let q : Terms := (denseTerms [72, 12, 6, 127, 142, 71, 208, 144, 73, 79, 141, 190, 71, 44, 18, 107, 146, 126, 135, 161, 161, 151, 110, 57, 55, 9, 188, 90, 105, 97, 136, 92, 53, 65, 46, 43, 169, 225, 199, 139, 56, 177, 118, 65])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(2+1) = _
  rw [pow_succ,basis_pow_2]
  exact checked_mul_residue 227 92 fTerms bases[2]! firstTerms q bases[3]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_4 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^4 =
    AdjoinRoot.mk f (polyValue 227 bases[4]!) := by
  let q : Terms := (denseTerms [140, 142, 154, 49, 118, 183, 119, 30, 14, 14, 46, 88, 146, 52, 130, 158, 141, 103, 140, 159, 82, 147, 108, 45, 46, 3, 147, 67, 77, 81, 43, 167, 67, 220, 225, 119, 33, 211, 217, 22, 119, 133, 51, 194])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(3+1) = _
  rw [pow_succ,basis_pow_3]
  exact checked_mul_residue 227 92 fTerms bases[3]! firstTerms q bases[4]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_5 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^5 =
    AdjoinRoot.mk f (polyValue 227 bases[5]!) := by
  let q : Terms := (denseTerms [158, 36, 3, 79, 151, 49, 65, 0, 197, 187, 207, 125, 96, 16, 98, 210, 166, 16, 128, 4, 21, 35, 219, 123, 24, 103, 76, 91, 75, 52, 65, 33, 41, 31, 71, 209, 99, 102, 190, 136, 69, 45, 79, 185])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(4+1) = _
  rw [pow_succ,basis_pow_4]
  exact checked_mul_residue 227 92 fTerms bases[4]! firstTerms q bases[5]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_6 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^6 =
    AdjoinRoot.mk f (polyValue 227 bases[6]!) := by
  let q : Terms := (denseTerms [194, 187, 147, 10, 211, 113, 18, 79, 183, 186, 143, 86, 17, 66, 17, 21, 77, 66, 188, 220, 225, 1, 73, 1, 76, 203, 139, 185, 49, 76, 87, 1, 176, 193, 216, 182, 81, 71, 146, 184, 115, 39, 3, 22])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(5+1) = _
  rw [pow_succ,basis_pow_5]
  exact checked_mul_residue 227 92 fTerms bases[5]! firstTerms q bases[6]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_7 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^7 =
    AdjoinRoot.mk f (polyValue 227 bases[7]!) := by
  let q : Terms := (denseTerms [42, 94, 218, 198, 70, 91, 191, 203, 206, 167, 8, 45, 90, 142, 45, 59, 54, 193, 199, 38, 150, 114, 50, 184, 101, 220, 222, 129, 157, 135, 47, 9, 202, 193, 64, 168, 223, 214, 125, 76, 100, 118, 32, 34])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(6+1) = _
  rw [pow_succ,basis_pow_6]
  exact checked_mul_residue 227 92 fTerms bases[6]! firstTerms q bases[7]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_8 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^8 =
    AdjoinRoot.mk f (polyValue 227 bases[8]!) := by
  let q : Terms := (denseTerms [66, 12, 135, 134, 158, 75, 62, 72, 149, 7, 104, 41, 87, 26, 58, 226, 4, 85, 118, 130, 145, 108, 74, 45, 163, 29, 101, 20, 60, 186, 220, 26, 186, 200, 55, 86, 196, 193, 18, 219, 43, 92, 30, 33])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(7+1) = _
  rw [pow_succ,basis_pow_7]
  exact checked_mul_residue 227 92 fTerms bases[7]! firstTerms q bases[8]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_9 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^9 =
    AdjoinRoot.mk f (polyValue 227 bases[9]!) := by
  let q : Terms := (denseTerms [172, 155, 198, 31, 69, 140, 30, 85, 110, 182, 210, 94, 173, 71, 165, 205, 38, 142, 206, 144, 116, 97, 0, 90, 135, 151, 211, 136, 158, 90, 42, 193, 200, 79, 175, 215, 135, 226, 22, 76, 52, 73, 185, 208])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(8+1) = _
  rw [pow_succ,basis_pow_8]
  exact checked_mul_residue 227 92 fTerms bases[8]! firstTerms q bases[9]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_10 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^10 =
    AdjoinRoot.mk f (polyValue 227 bases[10]!) := by
  let q : Terms := (denseTerms [143, 166, 86, 0, 35, 16, 58, 181, 215, 49, 6, 142, 74, 204, 109, 133, 193, 169, 9, 165, 0, 208, 180, 221, 206, 90, 146, 109, 197, 18, 201, 43, 201, 149, 186, 40, 32, 13, 180, 86, 205, 224, 221, 113])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(9+1) = _
  rw [pow_succ,basis_pow_9]
  exact checked_mul_residue 227 92 fTerms bases[9]! firstTerms q bases[10]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_11 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^11 =
    AdjoinRoot.mk f (polyValue 227 bases[11]!) := by
  let q : Terms := (denseTerms [83, 86, 171, 168, 115, 95, 100, 211, 180, 155, 102, 100, 195, 118, 129, 12, 90, 125, 27, 194, 147, 209, 161, 200, 168, 53, 35, 35, 13, 131, 118, 170, 99, 11, 83, 219, 163, 3, 197, 221, 110, 2, 113, 147])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(10+1) = _
  rw [pow_succ,basis_pow_10]
  exact checked_mul_residue 227 92 fTerms bases[10]! firstTerms q bases[11]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_12 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^12 =
    AdjoinRoot.mk f (polyValue 227 bases[12]!) := by
  let q : Terms := (denseTerms [156, 196, 107, 170, 141, 211, 167, 120, 218, 34, 71, 193, 207, 135, 102, 110, 2, 34, 90, 142, 129, 80, 76, 60, 3, 190, 120, 138, 160, 23, 200, 96, 38, 118, 225, 163, 168, 11, 162, 91, 40, 188, 205, 190])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(11+1) = _
  rw [pow_succ,basis_pow_11]
  exact checked_mul_residue 227 92 fTerms bases[11]! firstTerms q bases[12]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_13 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^13 =
    AdjoinRoot.mk f (polyValue 227 bases[13]!) := by
  let q : Terms := (denseTerms [153, 21, 161, 25, 6, 194, 169, 193, 26, 29, 219, 147, 153, 107, 189, 216, 42, 140, 44, 222, 15, 151, 144, 58, 170, 151, 124, 91, 3, 211, 8, 175, 83, 79, 67, 71, 126, 197, 94, 185, 81, 188, 139, 86])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(12+1) = _
  rw [pow_succ,basis_pow_12]
  exact checked_mul_residue 227 92 fTerms bases[12]! firstTerms q bases[13]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_14 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^14 =
    AdjoinRoot.mk f (polyValue 227 bases[14]!) := by
  let q : Terms := (denseTerms [204, 72, 45, 61, 218, 125, 103, 102, 88, 147, 30, 28, 10, 5, 110, 96, 108, 94, 148, 224, 151, 100, 141, 214, 15, 138, 208, 217, 104, 22, 141, 8, 17, 174, 86, 57, 210, 178, 193, 53, 124, 45, 217, 118])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(13+1) = _
  rw [pow_succ,basis_pow_13]
  exact checked_mul_residue 227 92 fTerms bases[13]! firstTerms q bases[14]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_15 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^15 =
    AdjoinRoot.mk f (polyValue 227 bases[15]!) := by
  let q : Terms := (denseTerms [183, 121, 139, 5, 6, 216, 82, 43, 4, 86, 153, 165, 17, 180, 95, 88, 184, 174, 16, 219, 58, 11, 58, 103, 205, 163, 77, 32, 21, 196, 7, 42, 95, 32, 149, 93, 119, 135, 205, 23, 200, 88, 186, 173])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(14+1) = _
  rw [pow_succ,basis_pow_14]
  exact checked_mul_residue 227 92 fTerms bases[14]! firstTerms q bases[15]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_16 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^16 =
    AdjoinRoot.mk f (polyValue 227 bases[16]!) := by
  let q : Terms := (denseTerms [224, 209, 98, 64, 7, 169, 60, 152, 2, 94, 94, 120, 117, 179, 202, 195, 160, 55, 154, 60, 126, 137, 188, 118, 177, 30, 111, 205, 176, 137, 127, 150, 224, 82, 187, 199, 219, 81, 106, 98, 112, 169, 194, 68])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(15+1) = _
  rw [pow_succ,basis_pow_15]
  exact checked_mul_residue 227 92 fTerms bases[15]! firstTerms q bases[16]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_17 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^17 =
    AdjoinRoot.mk f (polyValue 227 bases[17]!) := by
  let q : Terms := (denseTerms [128, 136, 136, 12, 177, 85, 129, 224, 88, 124, 144, 223, 64, 12, 207, 96, 60, 49, 36, 74, 196, 79, 25, 9, 35, 163, 72, 19, 83, 137, 193, 3, 87, 56, 21, 118, 132, 134, 35, 51, 181, 14, 32, 206])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(16+1) = _
  rw [pow_succ,basis_pow_16]
  exact checked_mul_residue 227 92 fTerms bases[16]! firstTerms q bases[17]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_18 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^18 =
    AdjoinRoot.mk f (polyValue 227 bases[18]!) := by
  let q : Terms := (denseTerms [143, 62, 101, 22, 71, 48, 181, 131, 134, 136, 140, 222, 167, 157, 93, 18, 167, 54, 101, 70, 71, 81, 156, 135, 209, 68, 200, 2, 168, 158, 204, 32, 141, 105, 142, 101, 88, 13, 71, 215, 70, 16, 76, 53])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(17+1) = _
  rw [pow_succ,basis_pow_17]
  exact checked_mul_residue 227 92 fTerms bases[17]! firstTerms q bases[18]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_19 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^19 =
    AdjoinRoot.mk f (polyValue 227 bases[19]!) := by
  let q : Terms := (denseTerms [54, 210, 0, 22, 165, 155, 36, 163, 30, 191, 173, 76, 43, 178, 14, 203, 210, 195, 143, 26, 220, 217, 160, 42, 55, 88, 56, 64, 31, 173, 196, 137, 132, 40, 32, 69, 6, 132, 77, 84, 51, 0, 224, 197])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(18+1) = _
  rw [pow_succ,basis_pow_18]
  exact checked_mul_residue 227 92 fTerms bases[18]! firstTerms q bases[19]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_20 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^20 =
    AdjoinRoot.mk f (polyValue 227 bases[20]!) := by
  let q : Terms := (denseTerms [47, 54, 57, 21, 114, 28, 103, 146, 189, 18, 209, 213, 206, 143, 154, 81, 59, 58, 142, 140, 223, 90, 64, 214, 183, 169, 199, 179, 131, 1, 24, 87, 124, 3, 98, 121, 67, 196, 61, 15, 53, 197, 85, 114])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(19+1) = _
  rw [pow_succ,basis_pow_19]
  exact checked_mul_residue 227 92 fTerms bases[19]! firstTerms q bases[20]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_21 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^21 =
    AdjoinRoot.mk f (polyValue 227 bases[21]!) := by
  let q : Terms := (denseTerms [30, 178, 1, 70, 31, 167, 209, 24, 163, 222, 185, 154, 133, 223, 178, 181, 98, 197, 102, 21, 168, 107, 32, 214, 115, 24, 111, 110, 67, 63, 130, 47, 44, 31, 109, 102, 11, 124, 224, 183, 143, 205, 195, 162])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(20+1) = _
  rw [pow_succ,basis_pow_20]
  exact checked_mul_residue 227 92 fTerms bases[20]! firstTerms q bases[21]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_22 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^22 =
    AdjoinRoot.mk f (polyValue 227 bases[22]!) := by
  let q : Terms := (denseTerms [205, 100, 184, 56, 222, 76, 20, 33, 72, 6, 119, 50, 97, 41, 221, 115, 104, 18, 205, 76, 56, 82, 82, 115, 162, 17, 141, 130, 184, 41, 170, 3, 143, 60, 79, 55, 100, 211, 139, 203, 16, 69, 104, 196])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(21+1) = _
  rw [pow_succ,basis_pow_21]
  exact checked_mul_residue 227 92 fTerms bases[21]! firstTerms q bases[22]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_23 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^23 =
    AdjoinRoot.mk f (polyValue 227 bases[23]!) := by
  let q : Terms := (denseTerms [19, 174, 112, 122, 26, 206, 95, 135, 95, 142, 149, 95, 50, 106, 205, 183, 193, 64, 131, 218, 94, 48, 72, 99, 31, 221, 30, 219, 109, 183, 201, 45, 76, 133, 29, 197, 203, 192, 215, 96, 160, 67, 113, 146])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(22+1) = _
  rw [pow_succ,basis_pow_22]
  exact checked_mul_residue 227 92 fTerms bases[22]! firstTerms q bases[23]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_24 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^24 =
    AdjoinRoot.mk f (polyValue 227 bases[24]!) := by
  let q : Terms := (denseTerms [102, 35, 97, 132, 185, 184, 38, 181, 96, 15, 111, 16, 28, 144, 138, 168, 161, 139, 12, 86, 56, 122, 60, 140, 89, 67, 52, 60, 171, 48, 54, 54, 122, 58, 183, 66, 14, 59, 105, 190, 80, 56, 202, 70])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(23+1) = _
  rw [pow_succ,basis_pow_23]
  exact checked_mul_residue 227 92 fTerms bases[23]! firstTerms q bases[24]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_25 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^25 =
    AdjoinRoot.mk f (polyValue 227 bases[25]!) := by
  let q : Terms := (denseTerms [41, 214, 57, 131, 156, 103, 91, 124, 33, 102, 120, 92, 19, 129, 133, 87, 172, 78, 12, 94, 11, 109, 160, 50, 154, 186, 64, 139, 72, 194, 78, 140, 74, 62, 56, 120, 105, 51, 46, 12, 156, 205, 137, 46])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(24+1) = _
  rw [pow_succ,basis_pow_24]
  exact checked_mul_residue 227 92 fTerms bases[24]! firstTerms q bases[25]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_26 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^26 =
    AdjoinRoot.mk f (polyValue 227 bases[26]!) := by
  let q : Terms := (denseTerms [5, 205, 128, 73, 146, 183, 28, 36, 137, 203, 128, 7, 188, 84, 107, 172, 226, 86, 176, 189, 15, 143, 213, 111, 220, 217, 103, 161, 13, 77, 17, 121, 82, 170, 89, 225, 164, 198, 25, 6, 205, 147, 97, 175])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(25+1) = _
  rw [pow_succ,basis_pow_25]
  exact checked_mul_residue 227 92 fTerms bases[25]! firstTerms q bases[26]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_27 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^27 =
    AdjoinRoot.mk f (polyValue 227 bases[27]!) := by
  let q : Terms := (denseTerms [134, 73, 123, 61, 113, 167, 151, 44, 161, 111, 224, 52, 198, 138, 170, 20, 165, 122, 202, 45, 44, 90, 34, 21, 102, 144, 201, 56, 90, 218, 17, 64, 34, 43, 48, 144, 50, 75, 101, 152, 52, 217, 203, 179])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(26+1) = _
  rw [pow_succ,basis_pow_26]
  exact checked_mul_residue 227 92 fTerms bases[26]! firstTerms q bases[27]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_28 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^28 =
    AdjoinRoot.mk f (polyValue 227 bases[28]!) := by
  let q : Terms := (denseTerms [60, 192, 47, 106, 153, 147, 198, 152, 95, 220, 192, 126, 23, 173, 25, 128, 134, 110, 11, 61, 22, 35, 138, 16, 39, 10, 220, 35, 43, 63, 219, 134, 225, 17, 157, 98, 49, 178, 166, 49, 128, 152, 200, 165])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(27+1) = _
  rw [pow_succ,basis_pow_27]
  exact checked_mul_residue 227 92 fTerms bases[27]! firstTerms q bases[28]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_29 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^29 =
    AdjoinRoot.mk f (polyValue 227 bases[29]!) := by
  let q : Terms := (denseTerms [93, 181, 80, 30, 195, 90, 21, 33, 112, 22, 174, 168, 24, 80, 206, 181, 160, 15, 85, 124, 226, 224, 126, 100, 109, 223, 87, 177, 204, 113, 45, 115, 145, 153, 86, 139, 146, 57, 176, 3, 11, 47, 116, 76])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(28+1) = _
  rw [pow_succ,basis_pow_28]
  exact checked_mul_residue 227 92 fTerms bases[28]! firstTerms q bases[29]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_30 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^30 =
    AdjoinRoot.mk f (polyValue 227 bases[30]!) := by
  let q : Terms := (denseTerms [50, 221, 0, 70, 225, 122, 206, 137, 133, 220, 109, 140, 130, 110, 191, 175, 40, 224, 210, 10, 133, 163, 210, 168, 22, 12, 99, 54, 221, 51, 138, 226, 3, 28, 33, 118, 185, 109, 94, 208, 64, 38, 158, 184])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(29+1) = _
  rw [pow_succ,basis_pow_29]
  exact checked_mul_residue 227 92 fTerms bases[29]! firstTerms q bases[30]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_31 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^31 =
    AdjoinRoot.mk f (polyValue 227 bases[31]!) := by
  let q : Terms := (denseTerms [67, 102, 120, 105, 152, 70, 78, 225, 118, 17, 91, 71, 118, 100, 29, 189, 208, 188, 215, 190, 214, 45, 135, 17, 98, 140, 78, 73, 110, 31, 109, 216, 10, 215, 113, 220, 116, 22, 103, 8, 131, 162, 134, 198])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(30+1) = _
  rw [pow_succ,basis_pow_30]
  exact checked_mul_residue 227 92 fTerms bases[30]! firstTerms q bases[31]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_32 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^32 =
    AdjoinRoot.mk f (polyValue 227 bases[32]!) := by
  let q : Terms := (denseTerms [156, 132, 42, 109, 45, 226, 177, 101, 94, 6, 170, 165, 64, 182, 179, 151, 226, 189, 36, 94, 59, 88, 124, 61, 65, 111, 18, 114, 48, 122, 174, 224, 191, 14, 131, 197, 103, 18, 149, 95, 151, 38, 186, 94])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(31+1) = _
  rw [pow_succ,basis_pow_31]
  exact checked_mul_residue 227 92 fTerms bases[31]! firstTerms q bases[32]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_33 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^33 =
    AdjoinRoot.mk f (polyValue 227 bases[33]!) := by
  let q : Terms := (denseTerms [159, 197, 141, 73, 127, 221, 73, 214, 147, 88, 47, 34, 45, 75, 21, 43, 29, 215, 19, 201, 107, 174, 125, 26, 91, 169, 170, 198, 204, 3, 172, 48, 147, 58, 114, 67, 179, 117, 164, 214, 1, 71, 16, 133])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(32+1) = _
  rw [pow_succ,basis_pow_32]
  exact checked_mul_residue 227 92 fTerms bases[32]! firstTerms q bases[33]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_34 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^34 =
    AdjoinRoot.mk f (polyValue 227 bases[34]!) := by
  let q : Terms := (denseTerms [31, 177, 102, 100, 78, 188, 18, 35, 135, 22, 98, 14, 169, 148, 162, 29, 100, 59, 170, 98, 96, 103, 219, 178, 187, 96, 32, 55, 135, 36, 133, 78, 190, 92, 175, 94, 3, 73, 141, 136, 3, 146, 119, 160])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(33+1) = _
  rw [pow_succ,basis_pow_33]
  exact checked_mul_residue 227 92 fTerms bases[33]! firstTerms q bases[34]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_35 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^35 =
    AdjoinRoot.mk f (polyValue 227 bases[35]!) := by
  let q : Terms := (denseTerms [32, 48, 2, 10, 65, 20, 16, 35, 43, 142, 193, 76, 122, 104, 222, 11, 192, 132, 22, 20, 35, 12, 163, 217, 152, 127, 66, 78, 210, 226, 107, 142, 20, 188, 119, 101, 165, 104, 82, 220, 139, 144, 116, 164])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(34+1) = _
  rw [pow_succ,basis_pow_34]
  exact checked_mul_residue 227 92 fTerms bases[34]! firstTerms q bases[35]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_36 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^36 =
    AdjoinRoot.mk f (polyValue 227 bases[36]!) := by
  let q : Terms := (denseTerms [209, 65, 185, 210, 42, 94, 76, 187, 181, 171, 172, 38, 2, 64, 206, 33, 112, 2, 122, 161, 216, 217, 149, 99, 15, 219, 131, 84, 96, 52, 5, 28, 15, 125, 129, 35, 180, 190, 49, 119, 125, 84, 123, 161])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(35+1) = _
  rw [pow_succ,basis_pow_35]
  exact checked_mul_residue 227 92 fTerms bases[35]! firstTerms q bases[36]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_37 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^37 =
    AdjoinRoot.mk f (polyValue 227 bases[37]!) := by
  let q : Terms := (denseTerms [103, 143, 81, 173, 16, 201, 51, 102, 110, 47, 168, 84, 157, 156, 4, 204, 61, 77, 204, 74, 177, 136, 210, 152, 64, 29, 197, 64, 11, 114, 129, 175, 210, 5, 159, 217, 34, 30, 92, 178, 162, 117, 213, 105])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(36+1) = _
  rw [pow_succ,basis_pow_36]
  exact checked_mul_residue 227 92 fTerms bases[36]! firstTerms q bases[37]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_38 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^38 =
    AdjoinRoot.mk f (polyValue 227 bases[38]!) := by
  let q : Terms := (denseTerms [171, 140, 149, 117, 39, 99, 135, 212, 152, 88, 143, 204, 202, 122, 223, 208, 217, 8, 68, 126, 39, 58, 175, 18, 4, 13, 53, 1, 154, 147, 29, 27, 58, 220, 43, 45, 180, 160, 64, 122, 17, 215, 128, 29])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(37+1) = _
  rw [pow_succ,basis_pow_37]
  exact checked_mul_residue 227 92 fTerms bases[37]! firstTerms q bases[38]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_39 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^39 =
    AdjoinRoot.mk f (polyValue 227 bases[39]!) := by
  let q : Terms := (denseTerms [199, 191, 217, 201, 220, 81, 52, 144, 38, 179, 82, 219, 81, 176, 138, 100, 145, 186, 167, 83, 73, 28, 127, 110, 57, 122, 186, 8, 183, 52, 186, 206, 2, 221, 142, 27, 74, 171, 207, 13, 15, 85, 214, 11])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(38+1) = _
  rw [pow_succ,basis_pow_38]
  exact checked_mul_residue 227 92 fTerms bases[38]! firstTerms q bases[39]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_40 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^40 =
    AdjoinRoot.mk f (polyValue 227 bases[40]!) := by
  let q : Terms := (denseTerms [213, 215, 53, 120, 3, 64, 39, 170, 8, 155, 2, 109, 182, 24, 155, 207, 20, 18, 96, 221, 82, 177, 180, 65, 13, 119, 170, 44, 2, 20, 46, 71, 195, 104, 105, 189, 184, 100, 199, 113, 100, 3, 177, 155])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(39+1) = _
  rw [pow_succ,basis_pow_39]
  exact checked_mul_residue 227 92 fTerms bases[39]! firstTerms q bases[40]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_41 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^41 =
    AdjoinRoot.mk f (polyValue 227 bases[41]!) := by
  let q : Terms := (denseTerms [82, 118, 27, 11, 94, 156, 139, 178, 15, 32, 61, 17, 55, 82, 220, 160, 143, 153, 113, 40, 24, 157, 199, 26, 219, 215, 5, 208, 49, 91, 150, 49, 207, 42, 137, 182, 197, 57, 190, 132, 70, 203, 31, 54])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(40+1) = _
  rw [pow_succ,basis_pow_40]
  exact checked_mul_residue 227 92 fTerms bases[40]! firstTerms q bases[41]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_42 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^42 =
    AdjoinRoot.mk f (polyValue 227 bases[42]!) := by
  let q : Terms := (denseTerms [161, 98, 30, 181, 123, 112, 121, 181, 204, 20, 222, 159, 22, 10, 8, 210, 180, 67, 141, 163, 182, 33, 26, 213, 112, 108, 193, 209, 3, 141, 65, 2, 22, 142, 108, 124, 164, 95, 11, 217, 173, 45, 14, 92])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(41+1) = _
  rw [pow_succ,basis_pow_41]
  exact checked_mul_residue 227 92 fTerms bases[41]! firstTerms q bases[42]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_43 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^43 =
    AdjoinRoot.mk f (polyValue 227 bases[43]!) := by
  let q : Terms := (denseTerms [30, 118, 194, 194, 197, 11, 145, 74, 111, 111, 67, 13, 3, 83, 188, 94, 172, 30, 59, 133, 226, 38, 213, 125, 58, 75, 93, 100, 104, 13, 146, 127, 220, 168, 36, 65, 23, 21, 75, 20, 121, 131, 174, 87])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(42+1) = _
  rw [pow_succ,basis_pow_42]
  exact checked_mul_residue 227 92 fTerms bases[42]! firstTerms q bases[43]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_44 : (AdjoinRoot.mk f (polyValue 227 firstTerms))^44 =
    AdjoinRoot.mk f (polyValue 227 bases[44]!) := by
  let q : Terms := (denseTerms [223, 37, 35, 59, 190, 145, 92, 66, 122, 6, 225, 210, 3, 101, 8, 22, 119, 128, 130, 222, 183, 208, 120, 99, 192, 110, 32, 128, 68, 28, 95, 180, 222, 23, 222, 55, 187, 175, 189, 169, 153, 21, 8, 85])
  change (AdjoinRoot.mk f (polyValue 227 firstTerms))^(43+1) = _
  rw [pow_succ,basis_pow_43]
  exact checked_mul_residue 227 92 fTerms bases[43]! firstTerms q bases[44]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_correct (i : ℕ) (hi : i < 45) :
    (AdjoinRoot.mk f (polyValue 227 firstTerms))^i = AdjoinRoot.mk f (polyValue 227 bases[i]!) := by
  have h (j : Fin 45) : (AdjoinRoot.mk f (polyValue 227 firstTerms))^j.val =
      AdjoinRoot.mk f (polyValue 227 bases[j.val]!) := by
    fin_cases j
    · exact basis_pow_0
    · exact basis_pow_1
    · exact basis_pow_2
    · exact basis_pow_3
    · exact basis_pow_4
    · exact basis_pow_5
    · exact basis_pow_6
    · exact basis_pow_7
    · exact basis_pow_8
    · exact basis_pow_9
    · exact basis_pow_10
    · exact basis_pow_11
    · exact basis_pow_12
    · exact basis_pow_13
    · exact basis_pow_14
    · exact basis_pow_15
    · exact basis_pow_16
    · exact basis_pow_17
    · exact basis_pow_18
    · exact basis_pow_19
    · exact basis_pow_20
    · exact basis_pow_21
    · exact basis_pow_22
    · exact basis_pow_23
    · exact basis_pow_24
    · exact basis_pow_25
    · exact basis_pow_26
    · exact basis_pow_27
    · exact basis_pow_28
    · exact basis_pow_29
    · exact basis_pow_30
    · exact basis_pow_31
    · exact basis_pow_32
    · exact basis_pow_33
    · exact basis_pow_34
    · exact basis_pow_35
    · exact basis_pow_36
    · exact basis_pow_37
    · exact basis_pow_38
    · exact basis_pow_39
    · exact basis_pow_40
    · exact basis_pow_41
    · exact basis_pow_42
    · exact basis_pow_43
    · exact basis_pow_44
  exact h ⟨i,hi⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem eval_step (i : ℕ)
    (hs : remainders[i]!.all (fun a => decide (a.1 < 45)) = true)
    (hEval : coefficientCheck 227 46 (evaluatedTerms remainders[i]! (fun j => bases[j]!))
      remainders[i+1]!) :
    (AdjoinRoot.mk f (polyValue 227 remainders[i]!))^227 =
      AdjoinRoot.mk f (polyValue 227 remainders[i+1]!) := by
  calc
    _ = aeval (AdjoinRoot.mk f (polyValue 227 firstTerms)) (polyValue 227 remainders[i]!) :=
      frobenius_transport first_eq
    _ = AdjoinRoot.mk f (polyValue 227 (evaluatedTerms remainders[i]! (fun j => bases[j]!))) :=
      eval_check _ _ basis_correct hs
    _ = _ := congrArg (AdjoinRoot.mk f) (coefficient_check_sound hEval)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_1 : AdjoinRoot.mk f (X^(227^1)) =
    AdjoinRoot.mk f (polyValue 227 remainders[1]!) := by
  change _ = AdjoinRoot.mk f (polyValue 227 firstTerms)
  simpa only [pow_one] using first_eq

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_2 : AdjoinRoot.mk f (X^(227^2)) =
    AdjoinRoot.mk f (polyValue 227 remainders[2]!) := by
  exact frobenius_succ frob_1 (eval_step 1 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_3 : AdjoinRoot.mk f (X^(227^3)) =
    AdjoinRoot.mk f (polyValue 227 remainders[3]!) := by
  exact frobenius_succ frob_2 (eval_step 2 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_4 : AdjoinRoot.mk f (X^(227^4)) =
    AdjoinRoot.mk f (polyValue 227 remainders[4]!) := by
  exact frobenius_succ frob_3 (eval_step 3 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_5 : AdjoinRoot.mk f (X^(227^5)) =
    AdjoinRoot.mk f (polyValue 227 remainders[5]!) := by
  exact frobenius_succ frob_4 (eval_step 4 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_6 : AdjoinRoot.mk f (X^(227^6)) =
    AdjoinRoot.mk f (polyValue 227 remainders[6]!) := by
  exact frobenius_succ frob_5 (eval_step 5 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_7 : AdjoinRoot.mk f (X^(227^7)) =
    AdjoinRoot.mk f (polyValue 227 remainders[7]!) := by
  exact frobenius_succ frob_6 (eval_step 6 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_8 : AdjoinRoot.mk f (X^(227^8)) =
    AdjoinRoot.mk f (polyValue 227 remainders[8]!) := by
  exact frobenius_succ frob_7 (eval_step 7 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_9 : AdjoinRoot.mk f (X^(227^9)) =
    AdjoinRoot.mk f (polyValue 227 remainders[9]!) := by
  exact frobenius_succ frob_8 (eval_step 8 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_10 : AdjoinRoot.mk f (X^(227^10)) =
    AdjoinRoot.mk f (polyValue 227 remainders[10]!) := by
  exact frobenius_succ frob_9 (eval_step 9 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_11 : AdjoinRoot.mk f (X^(227^11)) =
    AdjoinRoot.mk f (polyValue 227 remainders[11]!) := by
  exact frobenius_succ frob_10 (eval_step 10 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_12 : AdjoinRoot.mk f (X^(227^12)) =
    AdjoinRoot.mk f (polyValue 227 remainders[12]!) := by
  exact frobenius_succ frob_11 (eval_step 11 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_13 : AdjoinRoot.mk f (X^(227^13)) =
    AdjoinRoot.mk f (polyValue 227 remainders[13]!) := by
  exact frobenius_succ frob_12 (eval_step 12 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_14 : AdjoinRoot.mk f (X^(227^14)) =
    AdjoinRoot.mk f (polyValue 227 remainders[14]!) := by
  exact frobenius_succ frob_13 (eval_step 13 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_15 : AdjoinRoot.mk f (X^(227^15)) =
    AdjoinRoot.mk f (polyValue 227 remainders[15]!) := by
  exact frobenius_succ frob_14 (eval_step 14 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_16 : AdjoinRoot.mk f (X^(227^16)) =
    AdjoinRoot.mk f (polyValue 227 remainders[16]!) := by
  exact frobenius_succ frob_15 (eval_step 15 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_17 : AdjoinRoot.mk f (X^(227^17)) =
    AdjoinRoot.mk f (polyValue 227 remainders[17]!) := by
  exact frobenius_succ frob_16 (eval_step 16 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_18 : AdjoinRoot.mk f (X^(227^18)) =
    AdjoinRoot.mk f (polyValue 227 remainders[18]!) := by
  exact frobenius_succ frob_17 (eval_step 17 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_19 : AdjoinRoot.mk f (X^(227^19)) =
    AdjoinRoot.mk f (polyValue 227 remainders[19]!) := by
  exact frobenius_succ frob_18 (eval_step 18 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_20 : AdjoinRoot.mk f (X^(227^20)) =
    AdjoinRoot.mk f (polyValue 227 remainders[20]!) := by
  exact frobenius_succ frob_19 (eval_step 19 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_21 : AdjoinRoot.mk f (X^(227^21)) =
    AdjoinRoot.mk f (polyValue 227 remainders[21]!) := by
  exact frobenius_succ frob_20 (eval_step 20 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_22 : AdjoinRoot.mk f (X^(227^22)) =
    AdjoinRoot.mk f (polyValue 227 remainders[22]!) := by
  exact frobenius_succ frob_21 (eval_step 21 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_23 : AdjoinRoot.mk f (X^(227^23)) =
    AdjoinRoot.mk f (polyValue 227 remainders[23]!) := by
  exact frobenius_succ frob_22 (eval_step 22 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_24 : AdjoinRoot.mk f (X^(227^24)) =
    AdjoinRoot.mk f (polyValue 227 remainders[24]!) := by
  exact frobenius_succ frob_23 (eval_step 23 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_25 : AdjoinRoot.mk f (X^(227^25)) =
    AdjoinRoot.mk f (polyValue 227 remainders[25]!) := by
  exact frobenius_succ frob_24 (eval_step 24 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_26 : AdjoinRoot.mk f (X^(227^26)) =
    AdjoinRoot.mk f (polyValue 227 remainders[26]!) := by
  exact frobenius_succ frob_25 (eval_step 25 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_27 : AdjoinRoot.mk f (X^(227^27)) =
    AdjoinRoot.mk f (polyValue 227 remainders[27]!) := by
  exact frobenius_succ frob_26 (eval_step 26 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_28 : AdjoinRoot.mk f (X^(227^28)) =
    AdjoinRoot.mk f (polyValue 227 remainders[28]!) := by
  exact frobenius_succ frob_27 (eval_step 27 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_29 : AdjoinRoot.mk f (X^(227^29)) =
    AdjoinRoot.mk f (polyValue 227 remainders[29]!) := by
  exact frobenius_succ frob_28 (eval_step 28 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_30 : AdjoinRoot.mk f (X^(227^30)) =
    AdjoinRoot.mk f (polyValue 227 remainders[30]!) := by
  exact frobenius_succ frob_29 (eval_step 29 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_31 : AdjoinRoot.mk f (X^(227^31)) =
    AdjoinRoot.mk f (polyValue 227 remainders[31]!) := by
  exact frobenius_succ frob_30 (eval_step 30 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_32 : AdjoinRoot.mk f (X^(227^32)) =
    AdjoinRoot.mk f (polyValue 227 remainders[32]!) := by
  exact frobenius_succ frob_31 (eval_step 31 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_33 : AdjoinRoot.mk f (X^(227^33)) =
    AdjoinRoot.mk f (polyValue 227 remainders[33]!) := by
  exact frobenius_succ frob_32 (eval_step 32 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_34 : AdjoinRoot.mk f (X^(227^34)) =
    AdjoinRoot.mk f (polyValue 227 remainders[34]!) := by
  exact frobenius_succ frob_33 (eval_step 33 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_35 : AdjoinRoot.mk f (X^(227^35)) =
    AdjoinRoot.mk f (polyValue 227 remainders[35]!) := by
  exact frobenius_succ frob_34 (eval_step 34 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_36 : AdjoinRoot.mk f (X^(227^36)) =
    AdjoinRoot.mk f (polyValue 227 remainders[36]!) := by
  exact frobenius_succ frob_35 (eval_step 35 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_37 : AdjoinRoot.mk f (X^(227^37)) =
    AdjoinRoot.mk f (polyValue 227 remainders[37]!) := by
  exact frobenius_succ frob_36 (eval_step 36 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_38 : AdjoinRoot.mk f (X^(227^38)) =
    AdjoinRoot.mk f (polyValue 227 remainders[38]!) := by
  exact frobenius_succ frob_37 (eval_step 37 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_39 : AdjoinRoot.mk f (X^(227^39)) =
    AdjoinRoot.mk f (polyValue 227 remainders[39]!) := by
  exact frobenius_succ frob_38 (eval_step 38 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_40 : AdjoinRoot.mk f (X^(227^40)) =
    AdjoinRoot.mk f (polyValue 227 remainders[40]!) := by
  exact frobenius_succ frob_39 (eval_step 39 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_41 : AdjoinRoot.mk f (X^(227^41)) =
    AdjoinRoot.mk f (polyValue 227 remainders[41]!) := by
  exact frobenius_succ frob_40 (eval_step 40 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_42 : AdjoinRoot.mk f (X^(227^42)) =
    AdjoinRoot.mk f (polyValue 227 remainders[42]!) := by
  exact frobenius_succ frob_41 (eval_step 41 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_43 : AdjoinRoot.mk f (X^(227^43)) =
    AdjoinRoot.mk f (polyValue 227 remainders[43]!) := by
  exact frobenius_succ frob_42 (eval_step 42 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_44 : AdjoinRoot.mk f (X^(227^44)) =
    AdjoinRoot.mk f (polyValue 227 remainders[44]!) := by
  exact frobenius_succ frob_43 (eval_step 43 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_45 : AdjoinRoot.mk f (X^(227^45)) =
    AdjoinRoot.mk f (polyValue 227 remainders[45]!) := by
  exact frobenius_succ frob_44 (eval_step 44 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem coprime_15 : IsCoprime f (X^(227^15)-X) := by
  let r : Terms := (denseTerms [146, 186, 157, 19, 209, 34, 69, 202, 171, 106, 57, 83, 103, 223, 153, 149, 59, 0, 134, 59, 143, 12, 67, 12, 43, 212, 203, 81, 50, 74, 118, 203, 109, 41, 112, 165, 149, 153, 11, 203, 182, 184, 77, 133, 195])
  let u : Terms := (denseTerms [67, 165, 215, 57, 194, 70, 78, 175, 17, 193, 207, 58, 95, 190, 36, 220, 62, 32, 120, 35, 91, 110, 82, 125, 99, 37, 84, 174, 114, 79, 47, 103, 183, 215, 99, 223, 138, 93, 172, 133, 46, 130, 44, 145])
  let v : Terms := (denseTerms [161, 154, 188, 161, 28, 125, 207, 16, 28, 73, 159, 187, 103, 144, 92, 181, 140, 52, 169, 110, 107, 193, 54, 172, 32, 200, 192, 114, 77, 90, 79, 10, 124, 49, 90, 206, 97, 89, 97, 9, 127, 200, 161, 118, 40])
  apply coprime_of_remainder (r := polyValue 227 r)
  · have hAdd : polyValue 227 (r ++ [(1,1)]) = polyValue 227 remainders[15]! :=
      checked_poly 46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [map_sub,frob_15,← hAdd,poly_append,poly_X,map_add]
    abel
  · refine ⟨polyValue 227 u,polyValue 227 v,?_⟩
    have h : polyValue 227 (timesList u fTerms ++ timesList v r) =
        polyValue 227 [(0,1)] :=
      checked_poly 92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [poly_append,poly_mul,poly_const,Nat.cast_one,f] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem coprime_9 : IsCoprime f (X^(227^9)-X) := by
  let r : Terms := (denseTerms [53, 118, 194, 162, 157, 63, 157, 218, 12, 74, 49, 179, 174, 163, 106, 154, 78, 25, 57, 48, 224, 182, 136, 154, 115, 66, 51, 125, 123, 192, 53, 129, 183, 76, 200, 40, 97, 93, 25, 17, 83, 11, 137, 223, 110])
  let u : Terms := (denseTerms [21, 8, 148, 196, 136, 13, 150, 96, 92, 61, 47, 211, 204, 31, 57, 66, 48, 55, 171, 13, 83, 7, 65, 136, 48, 166, 30, 13, 101, 88, 144, 91, 45, 73, 87, 17, 41, 100, 169, 96, 138, 76, 40, 125])
  let v : Terms := (denseTerms [166, 59, 131, 54, 0, 59, 150, 177, 31, 94, 88, 17, 123, 21, 45, 127, 44, 132, 191, 38, 68, 100, 47, 122, 132, 222, 192, 88, 98, 206, 151, 219, 172, 166, 88, 108, 101, 145, 77, 12, 21, 185, 197, 33, 133])
  apply coprime_of_remainder (r := polyValue 227 r)
  · have hAdd : polyValue 227 (r ++ [(1,1)]) = polyValue 227 remainders[9]! :=
      checked_poly 46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [map_sub,frob_9,← hAdd,poly_append,poly_X,map_add]
    abel
  · refine ⟨polyValue 227 u,polyValue 227 v,?_⟩
    have h : polyValue 227 (timesList u fTerms ++ timesList v r) =
        polyValue 227 [(0,1)] :=
      checked_poly 92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [poly_append,poly_mul,poly_const,Nat.cast_one,f] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem reverse_eq : (sunReverse 45).map (Int.castRingHom (ZMod 227)) = f := by
  exact reverse_map_of_certificate (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem f_irred : Irreducible f := by
  have hMonic : f.Monic := reverse_eq ▸ Polynomial.Monic.map (Int.castRingHom (ZMod 227)) (sunReverse_monic 45)
  have hLead : (Int.castRingHom (ZMod 227)) (sunReverse 45).leadingCoeff ≠ 0 := by
    rw [show (sunReverse 45).leadingCoeff = 1 from sunReverse_monic 45,map_one]
    exact one_ne_zero
  have hDegree : f.natDegree = 45 := by
    rw [← reverse_eq,natDegree_map_of_leadingCoeff_ne_zero _ hLead,sunReverse_degree]
  have hLast : polyValue 227 remainders[45]! = (X : (ZMod 227)[X]) := by
    change polyValue 227 [(1,1)] = _
    exact poly_X _
  have hAll : f ∣ X^(227^45)-X := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,frob_45,hLast,sub_self]
  apply irreducible_of_frobenius_finite hMonic hDegree (by decide) hAll
  intro d hd hPos hBound
  have hTable : ∀ i : Fin 23, i.val ∣ 45 → 0 < i.val →
      i.val = 1 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 9 ∨ i.val = 15 := by decide +kernel
  obtain rfl | rfl | rfl | rfl | rfl := hTable ⟨d,by omega⟩ hd hPos
  · exact ⟨15,by decide,coprime_15⟩
  · exact ⟨15,by decide,coprime_15⟩
  · exact ⟨15,by decide,coprime_15⟩
  · exact ⟨9,by decide,coprime_9⟩
  · exact ⟨15,by decide,coprime_15⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem certified : Irreducible (OMA.S_oeis_a002893.g 45) := by
  refine irreducible_from_reverse 45 (Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 227)) (sunReverse 45) (sunReverse_monic 45) ?_)
  rw [reverse_eq]
  exact f_irred

end A002893Rabin.Degree45

namespace A002893Rabin.Degree57

local instance : Fact (Nat.Prime 131) := ⟨by norm_num⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def fTerms : Terms := (denseTerms [21, 13, 115, 114, 100, 86, 32, 110, 68, 50, 18, 102, 71, 100, 113, 41, 50, 7, 82, 34, 104, 113, 108, 121, 77, 106, 23, 30, 127, 107, 50, 64, 127, 46, 71, 42, 116, 108, 115, 59, 36, 46, 44, 121, 99, 37, 90, 63, 98, 127, 124, 99, 49, 8, 33, 50, 79, 1])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private noncomputable def f : (ZMod 131)[X] := polyValue 131 fTerms

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def firstTerms : Terms := (denseTerms [44, 69, 25, 83, 114, 70, 21, 117, 17, 34, 81, 31, 115, 6, 79, 60, 19, 100, 81, 67, 93, 116, 104, 63, 128, 24, 14, 5, 75, 86, 23, 41, 2, 1, 123, 123, 76, 112, 103, 49, 56, 77, 127, 29, 63, 32, 71, 118, 16, 98, 49, 36, 45, 61, 40, 98, 16])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def bases : Array Terms := #[
  [(0, 1)],
  (denseTerms [44, 69, 25, 83, 114, 70, 21, 117, 17, 34, 81, 31, 115, 6, 79, 60, 19, 100, 81, 67, 93, 116, 104, 63, 128, 24, 14, 5, 75, 86, 23, 41, 2, 1, 123, 123, 76, 112, 103, 49, 56, 77, 127, 29, 63, 32, 71, 118, 16, 98, 49, 36, 45, 61, 40, 98, 16]),
  (denseTerms [99, 77, 74, 16, 51, 47, 130, 33, 11, 130, 47, 61, 40, 108, 43, 3, 125, 60, 68, 112, 78, 38, 93, 11, 104, 53, 101, 24, 11, 23, 24, 123, 3, 86, 94, 20, 51, 118, 52, 34, 97, 38, 11, 48, 39, 20, 35, 5, 1, 78, 61, 75, 111, 117, 115, 67, 97]),
  (denseTerms [84, 91, 114, 12, 98, 77, 96, 19, 58, 56, 7, 119, 20, 27, 98, 107, 129, 42, 62, 14, 126, 23, 76, 35, 49, 127, 66, 127, 126, 111, 127, 61, 36, 85, 8, 76, 101, 108, 11, 92, 3, 79, 106, 93, 85, 98, 97, 61, 26, 65, 3, 5, 15, 6, 108, 12]),
  (denseTerms [123, 39, 52, 83, 119, 118, 28, 58, 34, 48, 6, 20, 34, 85, 68, 15, 68, 49, 109, 49, 76, 113, 115, 62, 27, 24, 92, 87, 11, 65, 41, 118, 96, 2, 127, 6, 14, 48, 91, 120, 55, 14, 72, 75, 67, 45, 42, 35, 24, 37, 35, 42, 66, 20, 96, 119, 21]),
  (denseTerms [58, 95, 17, 9, 61, 8, 66, 95, 41, 82, 82, 88, 64, 41, 57, 122, 34, 17, 93, 50, 88, 12, 59, 53, 48, 68, 50, 124, 119, 80, 53, 22, 94, 32, 37, 90, 72, 44, 45, 97, 18, 28, 118, 51, 130, 28, 55, 96, 80, 66, 89, 88, 111, 11, 34, 95, 97]),
  (denseTerms [74, 53, 117, 30, 76, 114, 118, 28, 120, 114, 3, 29, 14, 33, 16, 26, 108, 7, 123, 117, 123, 83, 75, 21, 45, 25, 29, 68, 25, 47, 122, 128, 84, 69, 74, 72, 33, 110, 102, 114, 39, 38, 14, 12, 52, 91, 47, 34, 20, 74, 18, 91, 113, 118, 36, 78, 102]),
  (denseTerms [13, 75, 64, 73, 71, 68, 56, 3, 63, 29, 1, 13, 68, 111, 47, 87, 50, 19, 122, 41, 68, 118, 65, 23, 74, 71, 87, 38, 101, 39, 121, 111, 74, 127, 10, 92, 54, 40, 87, 66, 32, 92, 35, 18, 0, 81, 82, 14, 109, 49, 22, 88, 99, 129, 85, 54, 44]),
  (denseTerms [50, 40, 84, 51, 99, 46, 21, 42, 119, 94, 97, 49, 24, 79, 63, 52, 95, 39, 81, 26, 111, 72, 26, 45, 104, 24, 78, 29, 39, 67, 105, 80, 29, 76, 65, 51, 125, 77, 65, 23, 60, 88, 14, 50, 128, 72, 68, 71, 105, 16, 70, 89, 12, 101, 81, 87, 102]),
  (denseTerms [46, 2, 109, 83, 96, 41, 55, 115, 127, 65, 38, 44, 43, 70, 90, 55, 33, 79, 43, 15, 16, 77, 36, 77, 64, 92, 105, 18, 0, 128, 27, 49, 125, 99, 17, 95, 128, 63, 36, 56, 94, 18, 122, 55, 121, 1, 96, 120, 51, 63, 34, 87, 126, 40, 35, 33, 28]),
  (denseTerms [13, 65, 21, 8, 105, 54, 22, 84, 128, 52, 30, 84, 86, 79, 82, 98, 109, 73, 51, 74, 102, 78, 39, 76, 35, 73, 42, 74, 35, 49, 32, 91, 102, 15, 17, 126, 109, 116, 67, 33, 111, 8, 59, 128, 108, 126, 18, 48, 5, 103, 24, 93, 78, 90, 63, 95, 118]),
  (denseTerms [7, 47, 116, 43, 30, 126, 29, 65, 9, 79, 69, 101, 98, 37, 111, 127, 85, 95, 15, 102, 18, 50, 25, 1, 47, 64, 4, 7, 53, 42, 100, 91, 55, 66, 93, 36, 6, 6, 30, 107, 36, 122, 129, 30, 40, 100, 8, 92, 17, 77, 6, 65, 37, 8, 111, 29, 98]),
  (denseTerms [20, 130, 112, 118, 124, 117, 25, 52, 13, 32, 107, 29, 126, 1, 117, 44, 25, 21, 69, 88, 24, 78, 87, 57, 21, 14, 69, 83, 37, 113, 92, 3, 73, 85, 21, 21, 83, 90, 127, 116, 121, 81, 106, 130, 88, 60, 118, 93, 129, 1, 100, 30, 52, 123, 2, 41, 46]),
  (denseTerms [30, 128, 124, 52, 33, 98, 61, 24, 73, 51, 116, 94, 18, 34, 69, 45, 87, 49, 46, 25, 1, 101, 45, 110, 10, 48, 109, 10, 101, 23, 71, 8, 40, 120, 62, 116, 15, 90, 101, 79, 10, 88, 40, 102, 0, 128, 43, 83, 108, 121, 105, 47, 14, 101, 120, 128, 29]),
  (denseTerms [102, 108, 101, 9, 83, 15, 12, 29, 59, 48, 126, 17, 88, 78, 9, 126, 49, 78, 15, 4, 66, 15, 39, 104, 71, 82, 97, 20, 123, 36, 4, 88, 99, 74, 129, 5, 88, 61, 119, 65, 16, 64, 120, 111, 1, 72, 51, 99, 7, 90, 22, 121, 17, 86, 128, 1, 98]),
  (denseTerms [45, 54, 66, 87, 16, 47, 112, 14, 7, 79, 112, 32, 119, 75, 74, 74, 86, 86, 57, 121, 43, 65, 109, 32, 109, 91, 73, 23, 20, 40, 87, 25, 99, 117, 57, 11, 81, 115, 23, 68, 11, 81, 66, 120, 107, 24, 27, 67, 45, 114, 122, 90, 24, 113, 62, 112, 6]),
  (denseTerms [66, 106, 36, 14, 46, 49, 51, 2, 36, 113, 49, 30, 103, 19, 29, 76, 122, 111, 29, 88, 92, 100, 34, 7, 104, 86, 111, 14, 101, 58, 82, 118, 9, 108, 28, 88, 9, 28, 13, 86, 79, 105, 105, 121, 27, 13, 118, 58, 55, 101, 80, 100, 43, 16, 95, 47, 30]),
  (denseTerms [109, 4, 127, 81, 11, 24, 16, 89, 86, 94, 61, 95, 90, 81, 36, 68, 21, 94, 63, 108, 109, 0, 107, 33, 31, 65, 43, 85, 49, 36, 81, 49, 116, 124, 119, 26, 65, 14, 21, 119, 84, 129, 94, 39, 102, 104, 2, 85, 124, 16, 96, 63, 107, 8, 37, 74, 90]),
  (denseTerms [76, 127, 66, 48, 42, 56, 123, 29, 92, 58, 69, 118, 123, 90, 44, 16, 83, 124, 123, 128, 95, 38, 19, 89, 65, 64, 1, 128, 70, 108, 79, 31, 27, 39, 62, 81, 99, 102, 79, 103, 90, 81, 89, 94, 105, 33, 51, 120, 101, 19, 75, 76, 39, 123, 79, 34, 115]),
  (denseTerms [26, 121, 30, 128, 79, 109, 123, 23, 73, 71, 58, 43, 100, 89, 111, 74, 10, 104, 117, 74, 26, 102, 119, 60, 28, 85, 13, 96, 68, 91, 14, 65, 59, 81, 78, 129, 94, 21, 81, 97, 123, 7, 87, 120, 126, 58, 97, 6, 101, 43, 81, 53, 22, 12, 121, 130, 123]),
  (denseTerms [98, 62, 130, 108, 56, 114, 38, 29, 122, 109, 90, 115, 110, 100, 93, 5, 18, 68, 117, 55, 100, 121, 28, 84, 56, 94, 67, 91, 71, 1, 98, 90, 124, 75, 129, 120, 112, 32, 65, 57, 26, 128, 44, 31, 79, 98, 22, 98, 55, 24, 39, 109, 60, 121, 3, 41, 31]),
  (denseTerms [23, 71, 60, 63, 58, 7, 77, 62, 114, 30, 71, 119, 73, 109, 23, 71, 90, 55, 7, 36, 117, 18, 68, 118, 102, 66, 20, 54, 107, 84, 107, 19, 9, 114, 7, 46, 94, 34, 107, 31, 89, 14, 95, 59, 16, 102, 97, 26, 35, 67, 57, 117, 53, 91, 105, 35, 57]),
  (denseTerms [108, 20, 47, 8, 31, 42, 120, 67, 83, 57, 76, 8, 90, 38, 31, 105, 85, 88, 42, 67, 53, 83, 126, 70, 18, 13, 130, 15, 35, 0, 34, 27, 77, 72, 28, 75, 7, 44, 58, 85, 33, 109, 127, 93, 88, 40, 71, 12, 24, 85, 45, 130, 84, 29, 38, 16, 51]),
  (denseTerms [77, 0, 36, 101, 75, 47, 110, 33, 3, 46, 124, 97, 98, 55, 18, 102, 120, 23, 55, 12, 120, 23, 78, 18, 66, 49, 56, 82, 23, 116, 8, 127, 95, 86, 51, 41, 16, 17, 119, 21, 48, 92, 119, 70, 2, 108, 95, 71, 20, 128, 45, 21, 107, 72, 61, 101, 31]),
  (denseTerms [44, 81, 125, 82, 72, 96, 23, 114, 45, 58, 42, 55, 70, 47, 69, 38, 8, 29, 44, 73, 128, 9, 33, 15, 0, 4, 86, 49, 82, 95, 13, 117, 60, 41, 114, 102, 49, 64, 87, 1, 53, 56, 119, 104, 53, 104, 102, 55, 125, 97, 66, 85, 52, 16, 15, 64, 80]),
  (denseTerms [89, 13, 98, 84, 18, 106, 123, 115, 46, 37, 96, 74, 46, 70, 1, 129, 51, 36, 18, 128, 1, 82, 106, 4, 59, 56, 13, 52, 128, 89, 122, 37, 10, 71, 32, 103, 35, 12, 24, 86, 79, 76, 71, 5, 23, 3, 39, 5, 15, 37, 79, 115, 9, 34, 24, 26, 81]),
  (denseTerms [30, 123, 50, 39, 23, 100, 71, 74, 60, 100, 109, 10, 45, 83, 33, 99, 96, 63, 85, 102, 1, 10, 68, 104, 28, 77, 33, 32, 16, 92, 82, 53, 75, 64, 80, 41, 21, 40, 49, 89, 7, 8, 58, 85, 16, 87, 39, 114, 14, 18, 53, 119, 104, 80, 62, 112, 32]),
  (denseTerms [64, 26, 41, 112, 20, 107, 38, 81, 109, 100, 112, 59, 126, 19, 123, 41, 88, 49, 101, 126, 95, 7, 14, 127, 94, 58, 95, 14, 54, 117, 113, 56, 80, 94, 60, 103, 79, 116, 80, 9, 99, 18, 125, 4, 13, 101, 50, 124, 75, 53, 128, 62, 118, 124, 108, 125, 64]),
  (denseTerms [33, 9, 99, 52, 84, 105, 129, 57, 39, 95, 110, 71, 72, 117, 85, 129, 74, 109, 111, 52, 79, 6, 91, 97, 89, 100, 104, 41, 49, 69, 74, 72, 82, 11, 106, 84, 23, 22, 130, 71, 41, 125, 126, 71, 70, 119, 13, 42, 14, 117, 102, 22, 92, 43, 54, 36, 83]),
  (denseTerms [22, 34, 3, 35, 117, 125, 10, 6, 86, 78, 83, 76, 106, 19, 8, 50, 106, 44, 104, 31, 119, 84, 28, 73, 58, 129, 24, 113, 59, 15, 69, 98, 30, 68, 113, 12, 57, 68, 28, 72, 106, 91, 96, 109, 26, 84, 94, 52, 97, 109, 96, 44, 110, 81, 59, 103, 126]),
  (denseTerms [50, 66, 93, 37, 31, 8, 106, 105, 33, 38, 87, 105, 26, 103, 12, 129, 81, 114, 81, 115, 55, 91, 3, 119, 68, 119, 108, 81, 118, 65, 91, 121, 85, 61, 31, 90, 115, 25, 41, 62, 39, 12, 28, 0, 98, 129, 110, 114, 62, 1, 3, 79, 104, 129, 53, 26, 52]),
  (denseTerms [31, 67, 23, 65, 54, 50, 32, 65, 19, 99, 88, 28, 83, 72, 118, 1, 88, 3, 50, 83, 72, 54, 15, 85, 119, 109, 26, 82, 21, 130, 54, 25, 1, 129, 67, 66, 74, 114, 59, 101, 17, 76, 51, 37, 47, 47, 85, 51, 22, 55, 35, 53, 130, 69, 9, 75, 57]),
  (denseTerms [98, 114, 2, 53, 116, 125, 64, 64, 82, 84, 63, 91, 64, 90, 13, 25, 80, 55, 54, 8, 56, 50, 105, 14, 85, 85, 79, 3, 22, 19, 60, 38, 89, 49, 90, 15, 39, 92, 78, 88, 112, 73, 123, 56, 90, 10, 120, 83, 4, 49, 10, 95, 53, 64, 30, 12, 16]),
  (denseTerms [55, 59, 99, 59, 18, 18, 77, 52, 72, 35, 120, 42, 12, 76, 11, 62, 5, 96, 65, 104, 71, 114, 100, 119, 55, 123, 35, 22, 3, 85, 92, 48, 99, 56, 18, 69, 112, 30, 113, 90, 32, 129, 60, 55, 10, 113, 109, 129, 15, 72, 78, 59, 104, 2, 53, 31, 28]),
  (denseTerms [50, 39, 122, 17, 112, 121, 111, 72, 52, 21, 33, 23, 25, 103, 50, 80, 17, 119, 16, 63, 125, 77, 128, 98, 118, 3, 9, 86, 4, 75, 71, 105, 3, 32, 67, 24, 34, 75, 120, 100, 107, 72, 87, 78, 100, 8, 9, 93, 65, 94, 18, 12, 93, 12, 73, 88, 53]),
  (denseTerms [89, 14, 47, 78, 5, 126, 106, 62, 69, 47, 37, 130, 103, 63, 37, 38, 56, 110, 2, 52, 40, 130, 74, 107, 15, 89, 71, 95, 9, 18, 121, 117, 90, 70, 89, 21, 115, 18, 76, 29, 87, 115, 107, 62, 66, 126, 68, 119, 8, 90, 103, 83, 124, 24, 103, 80, 74]),
  (denseTerms [40, 10, 88, 83, 74, 60, 129, 84, 7, 126, 12, 19, 99, 38, 33, 88, 72, 42, 5, 127, 71, 23, 2, 55, 93, 120, 28, 41, 47, 33, 12, 60, 46, 42, 85, 112, 63, 66, 66, 101, 33, 47, 107, 7, 54, 80, 7, 39, 67, 125, 25, 117, 18, 96, 34, 50, 25]),
  (denseTerms [103, 33, 20, 32, 118, 57, 94, 110, 42, 126, 39, 21, 29, 110, 122, 3, 48, 108, 111, 14, 74, 79, 89, 79, 60, 88, 102, 46, 29, 29, 77, 37, 58, 19, 116, 43, 60, 60, 11, 29, 26, 81, 14, 71, 32, 20, 119, 16, 23, 15, 109, 123, 42, 63, 105, 48, 82]),
  (denseTerms [95, 129, 94, 50, 42, 120, 8, 58, 65, 51, 95, 104, 22, 109, 49, 29, 105, 112, 14, 69, 13, 99, 26, 102, 73, 44, 113, 85, 83, 88, 20, 8, 11, 0, 8, 14, 61, 11, 32, 99, 30, 92, 122, 39, 95, 55, 46, 111, 42, 127, 104, 50, 22, 119, 64, 66, 96]),
  (denseTerms [17, 37, 15, 107, 111, 93, 7, 9, 128, 62, 72, 38, 110, 94, 49, 5, 64, 58, 85, 106, 20, 120, 47, 98, 39, 81, 41, 19, 93, 45, 57, 103, 55, 116, 11, 57, 19, 100, 34, 97, 107, 91, 66, 100, 12, 19, 75, 37, 33, 61, 43, 66, 67, 34, 109, 10, 90]),
  (denseTerms [16, 94, 17, 98, 46, 51, 109, 35, 21, 35, 30, 101, 105, 42, 125, 112, 97, 88, 88, 56, 105, 128, 123, 97, 16, 54, 56, 130, 0, 22, 14, 88, 92, 124, 8, 126, 28, 92, 31, 23, 4, 75, 77, 96, 14, 95, 43, 83, 44, 18, 47, 38, 84, 5, 28, 57, 87]),
  (denseTerms [87, 40, 5, 111, 13, 20, 128, 45, 44, 68, 52, 100, 7, 112, 117, 51, 23, 125, 45, 123, 39, 105, 76, 8, 29, 74, 60, 79, 78, 57, 103, 94, 48, 39, 26, 75, 88, 74, 103, 36, 130, 91, 121, 30, 89, 5, 111, 90, 71, 125, 93, 0, 104, 77, 52, 89, 36]),
  (denseTerms [51, 43, 58, 116, 127, 50, 32, 59, 85, 77, 56, 13, 104, 18, 33, 116, 9, 58, 24, 50, 84, 16, 105, 62, 96, 86, 103, 5, 24, 118, 75, 125, 47, 21, 112, 53, 65, 78, 111, 40, 74, 124, 66, 0, 128, 37, 25, 96, 52, 128, 24, 50, 79, 72, 43, 49, 55]),
  (denseTerms [28, 100, 60, 129, 118, 109, 124, 10, 44, 119, 23, 63, 106, 63, 45, 21, 6, 125, 35, 75, 110, 28, 76, 51, 115, 46, 100, 120, 28, 108, 48, 28, 64, 19, 105, 2, 87, 32, 61, 22, 105, 75, 56, 95, 60, 1, 24, 98, 115, 77, 53, 99, 104, 79, 47, 76, 119]),
  (denseTerms [120, 121, 28, 91, 52, 56, 54, 71, 105, 18, 54, 2, 65, 46, 83, 42, 73, 84, 45, 38, 39, 65, 36, 70, 130, 84, 33, 98, 50, 30, 121, 41, 102, 3, 50, 97, 78, 81, 50, 55, 63, 15, 84, 51, 29, 89, 71, 99, 119, 116, 91, 9, 3, 110, 56, 127, 48]),
  (denseTerms [91, 127, 124, 51, 37, 28, 55, 125, 95, 1, 78, 82, 71, 125, 117, 97, 65, 121, 94, 45, 4, 121, 37, 105, 48, 111, 56, 11, 96, 29, 68, 86, 52, 33, 50, 5, 12, 58, 20, 97, 57, 124, 35, 116, 76, 1, 62, 48, 27, 40, 83, 61, 47, 128, 120, 79, 55]),
  (denseTerms [95, 83, 85, 67, 14, 5, 104, 91, 0, 67, 5, 18, 6, 39, 56, 130, 49, 120, 118, 27, 76, 65, 50, 17, 55, 92, 116, 10, 89, 66, 36, 23, 95, 119, 28, 105, 78, 116, 67, 91, 101, 117, 107, 18, 72, 38, 45, 21, 22, 127, 74, 33, 38, 55, 95, 80, 72]),
  (denseTerms [41, 36, 31, 95, 82, 128, 60, 128, 77, 76, 27, 105, 56, 6, 68, 24, 57, 92, 20, 114, 71, 102, 36, 63, 79, 57, 98, 32, 34, 65, 104, 15, 69, 26, 73, 103, 115, 40, 72, 74, 15, 64, 70, 14, 57, 102, 52, 85, 36, 102, 41, 127, 14, 89, 5, 57, 12]),
  (denseTerms [18, 43, 110, 73, 55, 5, 86, 21, 5, 125, 124, 29, 70, 31, 113, 121, 97, 36, 110, 59, 96, 130, 36, 90, 79, 101, 17, 93, 2, 106, 124, 37, 82, 19, 119, 90, 92, 10, 118, 82, 95, 50, 112, 129, 74, 1, 9, 5, 74, 11, 121, 130, 25, 130, 25, 73, 86]),
  (denseTerms [57, 74, 46, 46, 116, 130, 100, 10, 31, 101, 77, 13, 28, 56, 9, 120, 27, 103, 98, 61, 30, 22, 115, 112, 82, 32, 34, 61, 119, 111, 6, 46, 30, 109, 126, 1, 96, 83, 101, 46, 79, 77, 36, 96, 120, 53, 127, 113, 35, 88, 42, 4, 77, 21, 108, 72, 2]),
  (denseTerms [41, 41, 48, 15, 76, 39, 92, 37, 106, 22, 77, 70, 92, 76, 44, 27, 9, 64, 93, 39, 95, 99, 16, 35, 41, 7, 82, 46, 23, 100, 7, 10, 113, 12, 124, 95, 26, 2, 92, 91, 87, 32, 8, 63, 82, 21, 33, 52, 123, 48, 76, 115, 109, 89, 47, 48, 127]),
  (denseTerms [124, 116, 53, 82, 61, 130, 65, 13, 41, 125, 55, 101, 3, 49, 119, 39, 117, 123, 50, 52, 34, 7, 7, 78, 0, 0, 16, 7, 112, 33, 9, 65, 68, 100, 106, 38, 126, 97, 121, 99, 27, 40, 1, 68, 105, 14, 40, 66, 99, 8, 85, 99, 107, 108, 106, 55, 124]),
  (denseTerms [88, 53, 25, 115, 60, 72, 46, 95, 45, 117, 78, 127, 129, 35, 117, 9, 21, 63, 79, 43, 15, 79, 73, 84, 55, 71, 71, 29, 125, 68, 130, 26, 34, 38, 28, 91, 122, 110, 19, 16, 65, 91, 47, 51, 32, 59, 5, 47, 33, 39, 117, 66, 16, 24, 119, 13, 100]),
  (denseTerms [76, 63, 130, 11, 111, 37, 116, 38, 5, 125, 2, 53, 105, 60, 13, 58, 17, 91, 68, 130, 48, 24, 83, 7, 122, 6, 73, 83, 68, 25, 19, 13, 49, 13, 77, 51, 46, 29, 118, 43, 38, 68, 84, 93, 23, 72, 86, 51, 119, 46, 107, 99, 100, 46, 22, 9, 99]),
  (denseTerms [55, 61, 121, 22, 77, 56, 48, 102, 71, 65, 98, 24, 8, 12, 100, 113, 53, 63, 88, 58, 12, 26, 3, 8, 84, 99, 119, 128, 53, 99, 122, 80, 38, 17, 99, 96, 68, 68, 17, 2, 40, 30, 97, 16, 92, 11, 94, 80, 28, 60, 61, 24, 100, 54, 129, 130, 80]),
  (denseTerms [30, 113, 120, 41, 108, 18, 75, 1, 111, 96, 2, 55, 83, 28, 61, 40, 123, 69, 6, 32, 118, 87, 26, 54, 102, 34, 81, 17, 5, 122, 53, 101, 33, 90, 30, 46, 46, 123, 52, 90, 3, 80, 83, 116, 89, 99, 112, 26, 43, 112, 18, 106, 82, 43, 63, 109, 87]),
  (denseTerms [85, 22, 94, 115, 90, 56, 42, 38, 14, 99, 120, 72, 3, 10, 104, 17, 90, 47, 98, 84, 21, 67, 37, 2, 112, 121, 46, 101, 22, 122, 72, 82, 117, 110, 98, 32, 128, 111, 20, 128, 124, 15, 33, 119, 120, 54, 91, 109, 64, 37, 84, 59, 52, 102, 93, 74, 79])
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def remainders : Array Terms := #[
  [(1, 1)],
  (denseTerms [44, 69, 25, 83, 114, 70, 21, 117, 17, 34, 81, 31, 115, 6, 79, 60, 19, 100, 81, 67, 93, 116, 104, 63, 128, 24, 14, 5, 75, 86, 23, 41, 2, 1, 123, 123, 76, 112, 103, 49, 56, 77, 127, 29, 63, 32, 71, 118, 16, 98, 49, 36, 45, 61, 40, 98, 16]),
  (denseTerms [8, 84, 48, 128, 125, 53, 110, 39, 111, 124, 95, 63, 77, 112, 29, 28, 55, 123, 104, 104, 41, 95, 1, 128, 47, 33, 75, 84, 31, 29, 29, 6, 7, 98, 62, 23, 91, 49, 129, 53, 77, 97, 129, 5, 39, 126, 63, 84, 48, 116, 69, 0, 36, 86, 73, 62, 124]),
  (denseTerms [79, 49, 12, 117, 88, 25, 76, 21, 55, 85, 112, 9, 111, 31, 129, 84, 71, 12, 70, 103, 82, 117, 77, 125, 9, 40, 41, 15, 19, 72, 111, 17, 101, 86, 111, 85, 99, 28, 79, 8, 82, 52, 14, 53, 16, 64, 102, 76, 71, 69, 65, 32, 90, 91, 46, 113, 28]),
  (denseTerms [6, 29, 3, 90, 50, 124, 44, 106, 12, 16, 127, 82, 105, 125, 75, 62, 69, 130, 122, 51, 54, 93, 71, 73, 36, 14, 96, 58, 10, 73, 111, 76, 32, 84, 116, 25, 127, 12, 84, 61, 126, 2, 126, 38, 22, 19, 82, 74, 82, 116, 107, 75, 21, 18, 99, 67, 107]),
  (denseTerms [8, 126, 72, 4, 110, 28, 7, 6, 123, 82, 115, 90, 104, 98, 105, 96, 59, 119, 48, 58, 33, 93, 52, 31, 37, 122, 95, 116, 72, 108, 103, 5, 35, 31, 106, 95, 97, 66, 69, 33, 39, 28, 51, 113, 109, 39, 123, 18, 77, 37, 125, 120, 71, 57, 22, 46, 121]),
  (denseTerms [121, 51, 122, 103, 84, 78, 60, 96, 104, 113, 84, 118, 117, 108, 114, 76, 0, 129, 39, 122, 118, 36, 49, 77, 106, 120, 23, 36, 80, 41, 38, 128, 91, 24, 86, 95, 117, 127, 58, 38, 95, 55, 87, 88, 102, 98, 58, 75, 85, 111, 127, 41, 51, 103, 32, 9, 123]),
  (denseTerms [85, 70, 61, 41, 93, 110, 7, 82, 93, 111, 77, 89, 80, 101, 38, 46, 96, 91, 28, 32, 93, 123, 7, 104, 14, 92, 121, 119, 31, 14, 125, 127, 75, 38, 95, 92, 130, 79, 56, 92, 23, 43, 117, 66, 31, 10, 71, 26, 88, 18, 100, 122, 38, 90, 104, 102, 115]),
  (denseTerms [33, 98, 129, 64, 120, 13, 46, 7, 106, 37, 3, 15, 119, 46, 91, 4, 106, 73, 69, 18, 30, 31, 121, 5, 58, 98, 103, 52, 6, 17, 8, 82, 15, 0, 93, 75, 8, 4, 45, 99, 3, 15, 72, 62, 60, 107, 83, 68, 13, 97, 3, 27, 78, 130, 89, 86, 86]),
  (denseTerms [101, 54, 12, 84, 55, 127, 114, 70, 120, 105, 6, 92, 56, 98, 10, 63, 102, 82, 7, 41, 110, 49, 129, 13, 110, 69, 77, 66, 108, 93, 82, 30, 116, 79, 7, 105, 115, 0, 107, 2, 4, 31, 21, 102, 56, 112, 103, 52, 128, 29, 78, 20, 30, 13, 76, 82, 45]),
  (denseTerms [60, 111, 56, 16, 64, 97, 128, 118, 107, 75, 86, 55, 100, 60, 46, 46, 127, 120, 4, 79, 94, 54, 72, 61, 94, 84, 36, 81, 6, 122, 21, 39, 120, 121, 20, 10, 47, 13, 2, 28, 32, 75, 58, 94, 125, 36, 84, 33, 5, 25, 47, 26, 100, 123, 80, 104, 7]),
  (denseTerms [48, 53, 51, 7, 48, 104, 60, 29, 78, 42, 43, 37, 96, 121, 47, 71, 99, 69, 39, 48, 88, 125, 68, 125, 12, 80, 35, 111, 78, 102, 119, 60, 115, 87, 56, 58, 3, 50, 17, 77, 51, 118, 54, 38, 74, 118, 62, 88, 97, 58, 71, 111, 35, 123, 15, 47, 119]),
  (denseTerms [113, 97, 30, 121, 0, 105, 27, 14, 89, 110, 93, 54, 112, 50, 14, 71, 83, 51, 77, 12, 73, 70, 92, 62, 77, 101, 55, 48, 42, 90, 82, 1, 3, 97, 63, 105, 85, 57, 43, 70, 80, 50, 81, 2, 121, 13, 28, 61, 64, 26, 78, 50, 79, 12, 117, 83, 48]),
  (denseTerms [50, 6, 39, 6, 45, 64, 69, 35, 32, 28, 26, 90, 79, 117, 28, 2, 97, 109, 3, 36, 42, 36, 29, 71, 101, 130, 97, 65, 21, 94, 45, 11, 124, 39, 72, 102, 87, 54, 27, 46, 31, 38, 120, 2, 65, 39, 98, 45, 79, 60, 75, 32, 81, 59, 107, 17, 53]),
  (denseTerms [59, 21, 13, 124, 77, 127, 73, 40, 53, 113, 120, 121, 45, 47, 95, 59, 12, 96, 112, 100, 1, 103, 71, 90, 35, 85, 112, 93, 90, 91, 104, 43, 34, 5, 116, 61, 82, 48, 102, 103, 82, 121, 76, 8, 81, 7, 123, 9, 53, 41, 48, 104, 53, 33, 32, 93, 46]),
  (denseTerms [24, 59, 0, 94, 43, 0, 60, 32, 25, 8, 95, 118, 61, 67, 39, 92, 93, 51, 127, 94, 63, 48, 16, 94, 72, 76, 120, 27, 103, 85, 119, 79, 90, 79, 26, 30, 37, 27, 110, 130, 29, 94, 20, 12, 78, 90, 90, 118, 60, 108, 57, 46, 122, 50, 112, 55, 81]),
  (denseTerms [12, 9, 88, 6, 119, 62, 39, 19, 102, 5, 86, 19, 75, 82, 40, 49, 88, 109, 86, 43, 118, 22, 124, 45, 119, 81, 82, 38, 109, 18, 54, 98, 19, 130, 86, 45, 23, 105, 73, 83, 103, 119, 84, 4, 103, 48, 6, 114, 21, 91, 65, 67, 30, 9, 129, 35, 60]),
  (denseTerms [1, 73, 5, 46, 62, 127, 20, 114, 121, 99, 63, 61, 17, 5, 18, 104, 82, 13, 109, 102, 36, 25, 28, 89, 129, 66, 65, 34, 127, 10, 51, 88, 6, 7, 47, 101, 29, 80, 95, 9, 94, 2, 32, 29, 102, 120, 100, 123, 36, 96, 29, 71, 13, 129, 27, 125, 8]),
  (denseTerms [72, 0, 37, 26, 33, 77, 97, 91, 73, 3, 80, 26, 5, 32, 129, 105, 124, 114, 16, 13, 54, 111, 20, 72, 11, 52, 88, 85, 58, 126, 6, 72, 25, 54, 58, 58, 56, 87, 18, 110, 48, 118, 58, 45, 78, 53, 91, 109, 13, 9, 53, 52, 88, 25, 90, 17, 46]),
  (denseTerms [108, 62, 130, 107, 96, 104, 126, 97, 12, 85, 112, 52, 63, 13, 18, 67, 123, 24, 63, 107, 65, 28, 93, 40, 75, 3, 63, 29, 109, 27, 80, 29, 29, 62, 57, 29, 24, 91, 77, 25, 106, 96, 104, 4, 90, 30, 57, 93, 122, 4, 44, 109, 58, 45, 28, 109, 103]),
  (denseTerms [11, 89, 25, 80, 56, 48, 74, 81, 28, 2, 92, 85, 30, 29, 124, 14, 116, 14, 107, 80, 94, 91, 86, 69, 40, 119, 21, 67, 106, 80, 76, 98, 110, 75, 59, 3, 104, 126, 26, 116, 33, 2, 71, 68, 17, 116, 124, 86, 38, 123, 16, 118, 103, 24, 3, 31, 102]),
  (denseTerms [18, 114, 14, 67, 45, 1, 108, 63, 13, 106, 72, 116, 101, 85, 32, 81, 93, 8, 116, 58, 130, 25, 33, 76, 88, 12, 29, 46, 126, 82, 54, 42, 112, 23, 85, 30, 3, 64, 48, 88, 20, 96, 74, 61, 5, 66, 2, 25, 65, 22, 126, 84, 58, 32, 108, 45, 87]),
  (denseTerms [47, 18, 59, 26, 103, 117, 99, 20, 41, 97, 124, 74, 124, 127, 122, 82, 114, 42, 57, 120, 15, 63, 17, 55, 0, 63, 18, 49, 96, 83, 37, 29, 29, 15, 31, 68, 81, 115, 29, 85, 45, 1, 71, 123, 26, 129, 55, 7, 96, 55, 93, 122, 21, 117, 117, 18, 31]),
  (denseTerms [128, 44, 64, 129, 89, 127, 49, 59, 15, 5, 70, 121, 25, 118, 74, 8, 68, 13, 71, 0, 53, 95, 86, 108, 27, 109, 2, 93, 107, 107, 77, 13, 129, 1, 77, 58, 47, 65, 123, 100, 108, 99, 73, 35, 76, 48, 105, 71, 11, 77, 81, 130, 89, 94, 116, 71, 111]),
  (denseTerms [117, 27, 65, 99, 99, 38, 67, 68, 47, 14, 117, 9, 112, 3, 3, 38, 78, 121, 67, 37, 32, 17, 46, 93, 6, 9, 60, 96, 97, 65, 68, 37, 20, 11, 101, 100, 59, 21, 74, 39, 49, 114, 117, 48, 1, 126, 28, 40, 16, 96, 57, 98, 95, 61, 78, 79, 43]),
  (denseTerms [27, 70, 79, 51, 117, 7, 47, 110, 88, 25, 43, 94, 4, 23, 130, 36, 15, 87, 52, 119, 127, 68, 75, 123, 9, 10, 93, 22, 11, 29, 3, 66, 43, 41, 82, 26, 62, 15, 91, 66, 23, 43, 70, 112, 92, 91, 98, 72, 71, 83, 129, 75, 124, 100, 130, 105, 72]),
  (denseTerms [119, 25, 127, 4, 26, 72, 33, 110, 74, 39, 72, 107, 14, 116, 56, 77, 27, 22, 17, 24, 122, 79, 98, 102, 111, 117, 16, 75, 126, 111, 74, 60, 119, 68, 74, 124, 44, 84, 82, 126, 110, 105, 109, 101, 56, 54, 51, 119, 85, 53, 100, 121, 89, 48, 62, 119, 94]),
  (denseTerms [84, 74, 30, 83, 80, 102, 113, 130, 61, 71, 35, 28, 125, 77, 29, 128, 85, 75, 15, 56, 32, 77, 37, 47, 13, 15, 38, 100, 74, 36, 71, 51, 20, 103, 84, 58, 90, 70, 114, 47, 6, 23, 112, 10, 31, 130, 122, 94, 35, 17, 25, 24, 77, 14, 53, 74, 32]),
  (denseTerms [41, 127, 8, 107, 19, 68, 38, 101, 119, 82, 52, 48, 11, 95, 55, 124, 13, 85, 63, 0, 98, 103, 50, 9, 116, 31, 0, 22, 71, 109, 79, 14, 67, 46, 29, 129, 102, 90, 14, 13, 87, 84, 4, 36, 36, 98, 110, 74, 114, 51, 62, 37, 60, 2, 93, 58, 115]),
  (denseTerms [33, 4, 51, 89, 26, 40, 96, 106, 120, 120, 101, 68, 72, 120, 120, 64, 119, 22, 99, 48, 87, 68, 75, 35, 84, 62, 41, 3, 102, 81, 95, 113, 92, 0, 31, 9, 22, 17, 128, 51, 111, 97, 84, 7, 99, 123, 68, 129, 80, 25, 124, 25, 109, 121, 43, 102, 60]),
  (denseTerms [13, 76, 41, 112, 38, 101, 3, 20, 107, 78, 9, 16, 103, 99, 39, 91, 20, 121, 4, 103, 73, 50, 13, 76, 42, 123, 118, 43, 18, 60, 125, 96, 80, 128, 40, 49, 30, 86, 25, 69, 95, 89, 64, 0, 116, 112, 44, 2, 49, 129, 27, 15, 84, 4, 111, 122, 86]),
  (denseTerms [49, 90, 31, 33, 94, 31, 83, 43, 37, 73, 129, 64, 44, 8, 117, 12, 88, 26, 90, 53, 49, 23, 7, 55, 0, 41, 110, 85, 121, 9, 58, 6, 19, 72, 93, 90, 122, 107, 3, 18, 72, 0, 105, 124, 83, 98, 50, 122, 11, 52, 33, 110, 52, 97, 94, 79, 3]),
  (denseTerms [91, 83, 13, 92, 107, 123, 51, 10, 115, 47, 57, 56, 128, 69, 47, 99, 115, 16, 23, 76, 46, 90, 36, 15, 124, 17, 65, 92, 40, 14, 92, 14, 66, 87, 129, 66, 31, 118, 22, 13, 85, 84, 67, 91, 97, 78, 127, 72, 87, 95, 29, 83, 30, 115, 94, 36, 29]),
  (denseTerms [124, 67, 115, 96, 76, 68, 112, 123, 117, 84, 105, 123, 112, 22, 87, 117, 107, 31, 9, 16, 92, 85, 73, 65, 48, 108, 110, 54, 87, 46, 114, 31, 38, 87, 30, 10, 72, 116, 29, 71, 79, 73, 49, 28, 87, 121, 42, 99, 61, 75, 77, 74, 0, 38, 17, 57, 79]),
  (denseTerms [70, 79, 69, 61, 107, 3, 72, 87, 24, 95, 44, 50, 21, 74, 87, 27, 65, 80, 94, 34, 30, 41, 7, 12, 113, 109, 82, 9, 104, 12, 2, 85, 119, 46, 93, 90, 69, 18, 69, 82, 44, 33, 2, 40, 119, 98, 100, 30, 103, 11, 18, 44, 25, 1, 54, 61, 87]),
  (denseTerms [87, 101, 53, 22, 21, 115, 3, 76, 121, 54, 40, 118, 16, 89, 44, 130, 47, 114, 4, 4, 9, 100, 98, 30, 92, 24, 62, 53, 32, 125, 121, 97, 66, 127, 61, 115, 84, 23, 107, 104, 40, 81, 109, 29, 17, 128, 11, 100, 18, 84, 16, 88, 103, 81, 77, 13, 15]),
  (denseTerms [25, 67, 88, 20, 93, 49, 58, 121, 98, 49, 32, 104, 30, 17, 49, 117, 7, 67, 45, 122, 96, 110, 63, 75, 11, 89, 27, 38, 104, 119, 50, 0, 99, 56, 1, 17, 79, 84, 62, 21, 87, 18, 58, 125, 35, 98, 67, 1, 3, 30, 52, 41, 116, 8, 70, 91, 125]),
  (denseTerms [81, 87, 108, 116, 23, 14, 4, 23, 122, 43, 118, 66, 101, 71, 13, 127, 130, 31, 2, 4, 10, 53, 16, 98, 130, 5, 128, 68, 43, 76, 66, 7, 115, 94, 61, 92, 115, 89, 96, 52, 25, 105, 93, 93, 17, 22, 127, 111, 66, 125, 21, 3, 119, 99, 115, 9, 80]),
  (denseTerms [22, 75, 72, 38, 17, 23, 43, 129, 21, 84, 112, 39, 118, 6, 30, 124, 49, 67, 34, 77, 105, 2, 18, 67, 41, 27, 17, 30, 68, 121, 9, 75, 7, 68, 122, 89, 108, 8, 14, 31, 5, 70, 100, 72, 19, 4, 78, 42, 72, 98, 103, 90, 125, 110, 55, 90, 69]),
  (denseTerms [11, 29, 64, 125, 51, 54, 8, 53, 21, 8, 77, 98, 1, 88, 90, 44, 9, 74, 117, 105, 8, 64, 44, 92, 14, 25, 129, 44, 53, 56, 68, 14, 77, 38, 46, 46, 125, 2, 2, 110, 10, 53, 47, 74, 36, 66, 5, 58, 42, 103, 43, 61, 117, 52, 85, 66, 41]),
  (denseTerms [24, 28, 35, 43, 27, 112, 50, 20, 59, 99, 33, 14, 25, 3, 55, 28, 46, 14, 66, 13, 66, 37, 120, 94, 95, 85, 28, 25, 57, 56, 109, 1, 122, 19, 109, 10, 97, 53, 108, 103, 8, 116, 103, 67, 49, 85, 123, 57, 0, 89, 82, 65, 13, 89, 31, 66, 59]),
  (denseTerms [50, 116, 123, 30, 45, 80, 123, 14, 53, 85, 19, 60, 23, 44, 121, 107, 74, 2, 71, 56, 11, 31, 46, 100, 99, 55, 45, 47, 8, 51, 127, 83, 92, 48, 43, 113, 6, 67, 95, 120, 108, 127, 39, 17, 39, 14, 121, 46, 82, 34, 60, 85, 99, 97, 77, 86, 88]),
  (denseTerms [38, 68, 23, 7, 52, 121, 55, 78, 75, 102, 55, 64, 39, 12, 113, 99, 120, 24, 44, 24, 94, 116, 12, 97, 70, 126, 60, 76, 6, 126, 31, 81, 77, 56, 79, 97, 16, 9, 70, 20, 82, 0, 7, 90, 60, 56, 37, 40, 130, 116, 19, 82, 102, 123, 53, 0, 8]),
  (denseTerms [12, 3, 64, 99, 82, 40, 35, 54, 96, 89, 102, 64, 77, 82, 80, 104, 91, 116, 119, 80, 53, 24, 45, 111, 121, 46, 40, 99, 14, 32, 45, 93, 34, 66, 98, 24, 113, 109, 114, 90, 47, 82, 109, 101, 39, 98, 125, 64, 16, 51, 94, 88, 101, 58, 116, 61, 59]),
  (denseTerms [56, 70, 94, 15, 110, 78, 24, 67, 31, 33, 47, 82, 1, 125, 97, 117, 91, 21, 77, 115, 111, 42, 51, 58, 64, 54, 47, 56, 98, 113, 62, 98, 94, 98, 58, 125, 39, 77, 43, 65, 54, 13, 72, 101, 118, 112, 77, 66, 122, 55, 83, 122, 115, 67, 68, 10, 5]),
  (denseTerms [126, 49, 48, 83, 13, 78, 64, 31, 46, 117, 123, 6, 92, 94, 22, 77, 20, 1, 98, 109, 22, 39, 34, 84, 67, 36, 57, 109, 1, 66, 99, 10, 46, 89, 58, 12, 104, 106, 41, 68, 74, 46, 89, 15, 62, 60, 50, 111, 18, 44, 121, 76, 41, 55, 12, 97, 90]),
  (denseTerms [31, 57, 113, 11, 98, 112, 107, 37, 14, 64, 75, 70, 1, 75, 106, 86, 48, 101, 48, 80, 11, 119, 44, 89, 54, 78, 102, 30, 76, 10, 107, 82, 46, 72, 11, 58, 84, 113, 112, 20, 85, 0, 100, 108, 70, 89, 84, 62, 54, 23, 37, 126, 2, 105, 83, 34, 87]),
  (denseTerms [87, 119, 55, 49, 56, 0, 22, 45, 125, 21, 47, 61, 10, 82, 103, 130, 67, 13, 113, 119, 121, 40, 32, 79, 51, 57, 78, 22, 8, 130, 55, 96, 2, 66, 43, 87, 67, 93, 41, 109, 125, 42, 90, 76, 0, 4, 50, 24, 130, 64, 57, 56, 96, 12, 98, 79, 49]),
  (denseTerms [79, 104, 42, 33, 31, 100, 44, 105, 81, 32, 47, 36, 85, 86, 93, 9, 20, 9, 16, 33, 11, 119, 42, 64, 85, 82, 22, 90, 37, 119, 70, 25, 111, 102, 96, 51, 30, 61, 92, 1, 76, 111, 11, 113, 62, 88, 99, 126, 37, 12, 113, 126, 14, 65, 31, 20, 79]),
  (denseTerms [78, 79, 6, 84, 22, 120, 20, 59, 104, 41, 79, 22, 116, 41, 18, 63, 52, 119, 113, 109, 59, 102, 59, 60, 93, 128, 4, 16, 39, 8, 109, 56, 101, 102, 0, 9, 45, 36, 87, 122, 0, 19, 96, 14, 79, 47, 14, 13, 82, 84, 17, 22, 106, 113, 124, 117, 55]),
  (denseTerms [78, 91, 86, 76, 61, 28, 79, 101, 63, 63, 77, 99, 130, 42, 67, 55, 6, 109, 30, 117, 112, 84, 106, 77, 48, 24, 78, 97, 76, 9, 1, 67, 109, 123, 130, 66, 92, 83, 25, 30, 39, 34, 73, 112, 105, 52, 130, 58, 22, 30, 53, 99, 25, 31, 64, 48, 121]),
  (denseTerms [119, 113, 107, 68, 30, 126, 109, 2, 74, 86, 100, 70, 51, 41, 21, 61, 17, 58, 112, 19, 57, 101, 32, 84, 107, 126, 81, 59, 123, 58, 13, 25, 85, 57, 104, 33, 121, 116, 29, 92, 61, 7, 95, 84, 39, 93, 54, 78, 82, 123, 127, 60, 52, 119, 49, 125, 36]),
  (denseTerms [54, 118, 38, 47, 97, 77, 39, 22, 86, 67, 99, 31, 49, 127, 64, 77, 29, 110, 116, 64, 116, 48, 31, 76, 102, 43, 21, 83, 102, 126, 73, 21, 65, 120, 15, 22, 110, 74, 130, 110, 10, 6, 129, 56, 100, 54, 39, 64, 8, 24, 47, 37, 67, 43, 111, 95, 4]),
  (denseTerms [8, 25, 34, 29, 110, 118, 42, 100, 53, 125, 119, 52, 76, 25, 106, 121, 47, 130, 73, 18, 53, 123, 60, 23, 69, 64, 120, 39, 125, 31, 70, 16, 124, 118, 29, 109, 31, 65, 55, 63, 129, 40, 82, 16, 126, 102, 79, 1, 126, 59, 44, 84, 24, 38, 66, 16, 74]),
  (denseTerms [115, 119, 20, 107, 8, 18, 9, 23, 3, 110, 116, 118, 54, 62, 41, 82, 118, 84, 100, 3, 11, 55, 22, 71, 27, 26, 32, 101, 87, 32, 123, 66, 9, 43, 41, 24, 34, 116, 89, 99, 66, 118, 119, 118, 73, 3, 101, 17, 76, 17, 40, 126, 50, 14, 36, 104, 105]),
  (denseTerms [16, 53, 103, 67, 17, 56, 68, 32, 119, 119, 98, 64, 30, 123, 17, 126, 101, 44, 24, 18, 33, 3, 60, 108, 127, 91, 104, 109, 66, 82, 43, 22, 97, 64, 83, 107, 89, 130, 90, 48, 68, 106, 100, 16, 43, 2, 13, 29, 115, 27, 22, 25, 64, 12, 21, 4, 52]),
  (denseTerms [126, 119, 44, 103, 96, 101, 40, 81, 26, 95, 82, 49, 111, 80, 52, 125, 113, 113, 27, 63, 0, 37, 15, 116, 10, 62, 54, 97, 115, 31, 12, 60, 119, 117, 73, 4, 70, 84, 126, 90, 79, 38, 99, 100, 124, 4, 87, 74, 25, 72, 130, 67, 113, 21, 128, 30]),
  [(1, 1)]
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_1 : (AdjoinRoot.mk f X)^1 = AdjoinRoot.mk f (polyValue 131 [(1,1)]) := by
  rw [pow_one,poly_X]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_2 : (AdjoinRoot.mk f X)^2 =
    AdjoinRoot.mk f (polyValue 131 (denseTerms [0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(1+1) = _
  rw [pow_add, xpow_1]
  exact checked_mul_residue 131 116 fTerms [(1,1)] [(1,1)] q (denseTerms [0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_4 : (AdjoinRoot.mk f X)^4 =
    AdjoinRoot.mk f (polyValue 131 (denseTerms [0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(2+2) = _
  rw [pow_add, xpow_2]
  exact checked_mul_residue 131 116 fTerms (denseTerms [0, 0, 1]) (denseTerms [0, 0, 1]) q (denseTerms [0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_8 : (AdjoinRoot.mk f X)^8 =
    AdjoinRoot.mk f (polyValue 131 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(4+4) = _
  rw [pow_add, xpow_4]
  exact checked_mul_residue 131 116 fTerms (denseTerms [0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_16 : (AdjoinRoot.mk f X)^16 =
    AdjoinRoot.mk f (polyValue 131 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(8+8) = _
  rw [pow_add, xpow_8]
  exact checked_mul_residue 131 116 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_32 : (AdjoinRoot.mk f X)^32 =
    AdjoinRoot.mk f (polyValue 131 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(16+16) = _
  rw [pow_add, xpow_16]
  exact checked_mul_residue 131 116 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_64 : (AdjoinRoot.mk f X)^64 =
    AdjoinRoot.mk f (polyValue 131 (denseTerms [34, 126, 90, 100, 28, 27, 20, 18, 89, 29, 7, 89, 77, 28, 102, 34, 10, 52, 88, 109, 112, 97, 90, 117, 98, 45, 83, 28, 67, 79, 94, 102, 35, 72, 55, 104, 30, 5, 53, 29, 32, 0, 65, 108, 4, 108, 42, 27, 33, 30, 4, 34, 105, 73, 29, 3, 102])) := by
  let q : Terms := (denseTerms [67, 96, 31, 66, 52, 34, 52, 1])
  change (AdjoinRoot.mk f X)^(32+32) = _
  rw [pow_add, xpow_32]
  exact checked_mul_residue 131 116 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [34, 126, 90, 100, 28, 27, 20, 18, 89, 29, 7, 89, 77, 28, 102, 34, 10, 52, 88, 109, 112, 97, 90, 117, 98, 45, 83, 28, 67, 79, 94, 102, 35, 72, 55, 104, 30, 5, 53, 29, 32, 0, 65, 108, 4, 108, 42, 27, 33, 30, 4, 34, 105, 73, 29, 3, 102]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_65 : (AdjoinRoot.mk f X)^65 =
    AdjoinRoot.mk f (polyValue 131 (denseTerms [85, 18, 55, 121, 118, 33, 38, 66, 25, 98, 27, 83, 52, 95, 30, 112, 43, 82, 72, 26, 112, 114, 85, 62, 123, 28, 57, 36, 43, 26, 88, 116, 117, 59, 35, 94, 62, 18, 65, 61, 25, 56, 97, 37, 97, 29, 98, 35, 118, 48, 89, 124, 14, 75, 113, 38, 67])) := by
  let q : Terms := [(0, 102)]
  change (AdjoinRoot.mk f X)^(64+1) = _
  rw [pow_add, xpow_64, xpow_1]
  exact checked_mul_residue 131 116 fTerms (denseTerms [34, 126, 90, 100, 28, 27, 20, 18, 89, 29, 7, 89, 77, 28, 102, 34, 10, 52, 88, 109, 112, 97, 90, 117, 98, 45, 83, 28, 67, 79, 94, 102, 35, 72, 55, 104, 30, 5, 53, 29, 32, 0, 65, 108, 4, 108, 42, 27, 33, 30, 4, 34, 105, 73, 29, 3, 102]) [(1,1)] q (denseTerms [85, 18, 55, 121, 118, 33, 38, 66, 25, 98, 27, 83, 52, 95, 30, 112, 43, 82, 72, 26, 112, 114, 85, 62, 123, 28, 57, 36, 43, 26, 88, 116, 117, 59, 35, 94, 62, 18, 65, 61, 25, 56, 97, 37, 97, 29, 98, 35, 118, 48, 89, 124, 14, 75, 113, 38, 67]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_130 : (AdjoinRoot.mk f X)^130 =
    AdjoinRoot.mk f (polyValue 131 (denseTerms [48, 71, 50, 23, 52, 60, 30, 18, 54, 62, 98, 91, 46, 98, 24, 39, 129, 9, 2, 56, 4, 121, 59, 54, 14, 128, 17, 21, 24, 43, 119, 79, 98, 99, 35, 70, 129, 18, 125, 18, 43, 66, 25, 24, 73, 107, 117, 29, 44, 20, 128, 117, 38, 27, 118, 100, 79])) := by
  let q : Terms := (denseTerms [86, 8, 51, 125, 33, 9, 26, 71, 122, 98, 51, 88, 130, 13, 45, 19, 99, 72, 31, 64, 77, 108, 45, 101, 10, 83, 105, 42, 35, 10, 75, 51, 82, 105, 37, 15, 32, 109, 36, 37, 55, 120, 123, 90, 24, 54, 103, 98, 77, 122, 6, 32, 67, 124, 100, 35])
  change (AdjoinRoot.mk f X)^(65+65) = _
  rw [pow_add, xpow_65]
  exact checked_mul_residue 131 116 fTerms (denseTerms [85, 18, 55, 121, 118, 33, 38, 66, 25, 98, 27, 83, 52, 95, 30, 112, 43, 82, 72, 26, 112, 114, 85, 62, 123, 28, 57, 36, 43, 26, 88, 116, 117, 59, 35, 94, 62, 18, 65, 61, 25, 56, 97, 37, 97, 29, 98, 35, 118, 48, 89, 124, 14, 75, 113, 38, 67]) (denseTerms [85, 18, 55, 121, 118, 33, 38, 66, 25, 98, 27, 83, 52, 95, 30, 112, 43, 82, 72, 26, 112, 114, 85, 62, 123, 28, 57, 36, 43, 26, 88, 116, 117, 59, 35, 94, 62, 18, 65, 61, 25, 56, 97, 37, 97, 29, 98, 35, 118, 48, 89, 124, 14, 75, 113, 38, 67]) q (denseTerms [48, 71, 50, 23, 52, 60, 30, 18, 54, 62, 98, 91, 46, 98, 24, 39, 129, 9, 2, 56, 4, 121, 59, 54, 14, 128, 17, 21, 24, 43, 119, 79, 98, 99, 35, 70, 129, 18, 125, 18, 43, 66, 25, 24, 73, 107, 117, 29, 44, 20, 128, 117, 38, 27, 118, 100, 79]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_131 : (AdjoinRoot.mk f X)^131 =
    AdjoinRoot.mk f (polyValue 131 firstTerms) := by
  let q : Terms := [(0, 79)]
  change (AdjoinRoot.mk f X)^(130+1) = _
  rw [pow_add, xpow_130, xpow_1]
  exact checked_mul_residue 131 116 fTerms (denseTerms [48, 71, 50, 23, 52, 60, 30, 18, 54, 62, 98, 91, 46, 98, 24, 39, 129, 9, 2, 56, 4, 121, 59, 54, 14, 128, 17, 21, 24, 43, 119, 79, 98, 99, 35, 70, 129, 18, 125, 18, 43, 66, 25, 24, 73, 107, 117, 29, 44, 20, 128, 117, 38, 27, 118, 100, 79]) [(1,1)] q firstTerms (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem first_eq : AdjoinRoot.mk f (X^131) = AdjoinRoot.mk f (polyValue 131 firstTerms) := by
  rw [map_pow]
  exact xpow_131

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_0 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^0 =
    AdjoinRoot.mk f (polyValue 131 bases[0]!) := by
  change _ = AdjoinRoot.mk f (polyValue 131 [(0,1)])
  simp only [pow_zero,poly_const,Nat.cast_one,map_one]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_1 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^1 =
    AdjoinRoot.mk f (polyValue 131 bases[1]!) := by
  change _ = AdjoinRoot.mk f (polyValue 131 firstTerms)
  rw [pow_one]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_2 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^2 =
    AdjoinRoot.mk f (polyValue 131 bases[2]!) := by
  let q : Terms := (denseTerms [75, 2, 47, 8, 102, 85, 78, 38, 38, 118, 106, 123, 10, 66, 23, 1, 16, 100, 122, 19, 22, 110, 1, 104, 50, 56, 85, 9, 71, 30, 130, 110, 66, 70, 56, 117, 86, 16, 49, 19, 76, 20, 50, 107, 24, 74, 98, 73, 109, 54, 44, 4, 86, 46, 73, 125])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(1+1) = _
  rw [pow_succ,basis_pow_1]
  exact checked_mul_residue 131 116 fTerms bases[1]! firstTerms q bases[2]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_3 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^3 =
    AdjoinRoot.mk f (polyValue 131 bases[3]!) := by
  let q : Terms := (denseTerms [35, 130, 30, 7, 106, 12, 130, 69, 44, 110, 39, 80, 5, 113, 96, 44, 20, 59, 26, 103, 127, 80, 104, 31, 95, 89, 25, 94, 18, 109, 43, 83, 80, 40, 12, 128, 38, 30, 98, 54, 27, 111, 57, 9, 117, 15, 24, 93, 78, 94, 22, 65, 43, 65, 106, 111])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(2+1) = _
  rw [pow_succ,basis_pow_2]
  exact checked_mul_residue 131 116 fTerms bases[2]! firstTerms q bases[3]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_4 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^4 =
    AdjoinRoot.mk f (polyValue 131 bases[4]!) := by
  let q : Terms := (denseTerms [114, 126, 114, 68, 77, 35, 127, 104, 31, 117, 8, 116, 107, 94, 117, 103, 1, 87, 39, 59, 99, 24, 15, 114, 46, 43, 130, 36, 87, 83, 1, 74, 66, 23, 83, 41, 105, 26, 110, 53, 99, 29, 53, 35, 84, 76, 80, 98, 94, 52, 10, 96, 99, 50, 61])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(3+1) = _
  rw [pow_succ,basis_pow_3]
  exact checked_mul_residue 131 116 fTerms bases[3]! firstTerms q bases[4]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_5 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^5 =
    AdjoinRoot.mk f (polyValue 131 bases[5]!) := by
  let q : Terms := (denseTerms [99, 52, 8, 56, 28, 113, 20, 1, 79, 8, 22, 123, 59, 48, 71, 9, 41, 16, 98, 54, 48, 31, 105, 60, 116, 24, 61, 30, 24, 62, 5, 14, 78, 80, 82, 104, 101, 124, 40, 37, 5, 86, 31, 71, 1, 77, 115, 93, 69, 32, 87, 111, 51, 9, 81, 74])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(4+1) = _
  rw [pow_succ,basis_pow_4]
  exact checked_mul_residue 131 116 fTerms bases[4]! firstTerms q bases[5]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_6 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^6 =
    AdjoinRoot.mk f (polyValue 131 bases[6]!) := by
  let q : Terms := (denseTerms [118, 77, 48, 66, 86, 35, 64, 124, 106, 63, 81, 130, 1, 89, 103, 102, 93, 130, 98, 105, 81, 1, 118, 67, 20, 76, 26, 119, 78, 129, 12, 10, 64, 4, 85, 73, 6, 102, 65, 7, 78, 98, 27, 116, 97, 43, 109, 36, 0, 121, 57, 72, 51, 50, 30, 111])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(5+1) = _
  rw [pow_succ,basis_pow_5]
  exact checked_mul_residue 131 116 fTerms bases[5]! firstTerms q bases[6]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_7 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^7 =
    AdjoinRoot.mk f (polyValue 131 bases[7]!) := by
  let q : Terms := (denseTerms [117, 116, 85, 69, 21, 52, 78, 62, 119, 43, 44, 8, 32, 106, 6, 93, 98, 125, 123, 68, 50, 127, 16, 124, 124, 99, 58, 7, 12, 90, 46, 50, 53, 19, 78, 98, 77, 75, 31, 0, 10, 75, 42, 104, 115, 19, 27, 56, 5, 125, 49, 56, 27, 96, 85, 60])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(6+1) = _
  rw [pow_succ,basis_pow_6]
  exact checked_mul_residue 131 116 fTerms bases[6]! firstTerms q bases[7]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_8 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^8 =
    AdjoinRoot.mk f (polyValue 131 bases[8]!) := by
  let q : Terms := (denseTerms [81, 48, 31, 23, 28, 55, 88, 109, 0, 95, 106, 119, 3, 97, 108, 44, 112, 50, 72, 50, 81, 112, 62, 103, 112, 84, 32, 108, 6, 11, 78, 79, 115, 111, 112, 87, 47, 32, 94, 97, 67, 19, 122, 125, 16, 94, 109, 100, 101, 26, 113, 4, 36, 69, 126, 49])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(7+1) = _
  rw [pow_succ,basis_pow_7]
  exact checked_mul_residue 131 116 fTerms bases[7]! firstTerms q bases[8]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_9 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^9 =
    AdjoinRoot.mk f (polyValue 131 bases[9]!) := by
  let q : Terms := (denseTerms [9, 74, 92, 32, 69, 21, 19, 83, 20, 92, 90, 126, 104, 17, 93, 96, 114, 23, 49, 59, 102, 103, 101, 2, 112, 73, 33, 99, 69, 120, 3, 70, 3, 28, 98, 128, 65, 37, 62, 42, 62, 73, 85, 54, 59, 30, 39, 123, 125, 35, 125, 94, 108, 16, 98, 60])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(8+1) = _
  rw [pow_succ,basis_pow_8]
  exact checked_mul_residue 131 116 fTerms bases[8]! firstTerms q bases[9]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_10 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^10 =
    AdjoinRoot.mk f (polyValue 131 bases[10]!) := by
  let q : Terms := (denseTerms [102, 8, 87, 52, 68, 31, 78, 62, 8, 98, 26, 28, 79, 102, 33, 27, 55, 83, 103, 93, 81, 46, 49, 51, 120, 100, 52, 108, 4, 81, 109, 61, 105, 16, 17, 68, 124, 35, 39, 19, 113, 62, 34, 127, 121, 53, 32, 57, 62, 64, 126, 55, 109, 78, 106, 55])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(9+1) = _
  rw [pow_succ,basis_pow_9]
  exact checked_mul_residue 131 116 fTerms bases[9]! firstTerms q bases[10]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_11 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^11 =
    AdjoinRoot.mk f (polyValue 131 bases[11]!) := by
  let q : Terms := (denseTerms [108, 10, 13, 25, 123, 80, 89, 78, 93, 111, 11, 29, 80, 92, 58, 29, 76, 5, 48, 117, 45, 119, 17, 118, 59, 85, 105, 109, 57, 70, 113, 113, 123, 22, 18, 90, 124, 106, 116, 20, 45, 44, 25, 4, 78, 77, 76, 103, 82, 21, 5, 89, 84, 60, 41, 54])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(10+1) = _
  rw [pow_succ,basis_pow_10]
  exact checked_mul_residue 131 116 fTerms bases[10]! firstTerms q bases[11]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_12 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^12 =
    AdjoinRoot.mk f (polyValue 131 bases[12]!) := by
  let q : Terms := (denseTerms [126, 56, 100, 108, 21, 101, 92, 108, 37, 6, 70, 48, 97, 5, 33, 11, 55, 115, 128, 0, 83, 48, 35, 121, 6, 19, 58, 103, 87, 92, 74, 5, 8, 69, 22, 80, 73, 33, 119, 84, 93, 46, 55, 54, 99, 100, 13, 86, 56, 6, 99, 23, 15, 78, 35, 127])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(11+1) = _
  rw [pow_succ,basis_pow_11]
  exact checked_mul_residue 131 116 fTerms bases[11]! firstTerms q bases[12]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_13 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^13 =
    AdjoinRoot.mk f (polyValue 131 bases[13]!) := by
  let q : Terms := (denseTerms [28, 9, 28, 79, 94, 74, 96, 43, 95, 31, 29, 81, 64, 69, 56, 127, 12, 15, 55, 123, 115, 43, 99, 17, 94, 116, 41, 72, 100, 88, 127, 63, 120, 117, 114, 41, 54, 47, 23, 15, 62, 43, 64, 81, 73, 27, 92, 103, 101, 94, 65, 4, 118, 107, 75, 81])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(12+1) = _
  rw [pow_succ,basis_pow_12]
  exact checked_mul_residue 131 116 fTerms bases[12]! firstTerms q bases[13]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_14 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^14 =
    AdjoinRoot.mk f (polyValue 131 bases[14]!) := by
  let q : Terms := (denseTerms [58, 45, 4, 36, 101, 122, 103, 96, 2, 29, 100, 51, 4, 111, 77, 26, 45, 61, 20, 119, 59, 71, 57, 98, 41, 73, 103, 111, 10, 22, 73, 35, 5, 48, 130, 67, 18, 102, 111, 127, 29, 21, 119, 21, 110, 105, 57, 71, 50, 110, 60, 68, 122, 100, 67, 71])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(13+1) = _
  rw [pow_succ,basis_pow_13]
  exact checked_mul_residue 131 116 fTerms bases[13]! firstTerms q bases[14]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_15 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^15 =
    AdjoinRoot.mk f (polyValue 131 bases[15]!) := by
  let q : Terms := (denseTerms [118, 124, 124, 87, 28, 40, 90, 50, 80, 90, 112, 51, 90, 67, 65, 83, 121, 24, 45, 112, 0, 128, 88, 92, 38, 82, 22, 6, 50, 128, 62, 31, 45, 73, 28, 54, 72, 31, 55, 15, 128, 63, 59, 109, 92, 86, 28, 9, 126, 79, 76, 123, 37, 117, 111, 127])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(14+1) = _
  rw [pow_succ,basis_pow_14]
  exact checked_mul_residue 131 116 fTerms bases[14]! firstTerms q bases[15]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_16 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^16 =
    AdjoinRoot.mk f (polyValue 131 bases[16]!) := by
  let q : Terms := (denseTerms [35, 122, 38, 21, 28, 93, 37, 11, 88, 52, 59, 118, 73, 50, 42, 43, 37, 93, 107, 99, 110, 2, 54, 63, 30, 84, 46, 47, 124, 56, 56, 105, 100, 51, 85, 66, 7, 10, 17, 31, 55, 72, 122, 108, 45, 21, 80, 36, 55, 74, 117, 43, 120, 110, 36, 96])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(15+1) = _
  rw [pow_succ,basis_pow_15]
  exact checked_mul_residue 131 116 fTerms bases[15]! firstTerms q bases[16]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_17 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^17 =
    AdjoinRoot.mk f (polyValue 131 bases[17]!) := by
  let q : Terms := (denseTerms [52, 51, 130, 26, 90, 72, 55, 40, 47, 124, 97, 106, 99, 26, 37, 51, 125, 73, 30, 95, 19, 58, 39, 59, 118, 118, 8, 9, 22, 0, 118, 99, 47, 93, 16, 15, 57, 100, 53, 98, 83, 16, 96, 93, 54, 100, 63, 0, 50, 119, 15, 6, 18, 4, 94, 87])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(16+1) = _
  rw [pow_succ,basis_pow_16]
  exact checked_mul_residue 131 116 fTerms bases[16]! firstTerms q bases[17]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_18 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^18 =
    AdjoinRoot.mk f (polyValue 131 bases[18]!) := by
  let q : Terms := (denseTerms [100, 74, 37, 68, 73, 5, 60, 124, 109, 29, 21, 16, 69, 125, 78, 122, 43, 58, 23, 34, 83, 76, 21, 76, 22, 50, 68, 53, 23, 113, 106, 112, 130, 124, 113, 23, 87, 23, 106, 54, 6, 51, 81, 34, 88, 22, 73, 43, 7, 83, 43, 106, 115, 20, 127, 130])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(17+1) = _
  rw [pow_succ,basis_pow_17]
  exact checked_mul_residue 131 116 fTerms bases[17]! firstTerms q bases[18]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_19 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^19 =
    AdjoinRoot.mk f (polyValue 131 bases[19]!) := by
  let q : Terms := (denseTerms [27, 13, 77, 92, 52, 85, 17, 67, 89, 120, 66, 58, 71, 49, 49, 99, 58, 106, 12, 28, 99, 99, 100, 5, 77, 102, 28, 96, 87, 69, 69, 96, 49, 127, 27, 104, 3, 17, 29, 96, 10, 121, 111, 2, 70, 54, 65, 69, 16, 8, 5, 41, 129, 37, 74, 6])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(18+1) = _
  rw [pow_succ,basis_pow_18]
  exact checked_mul_residue 131 116 fTerms bases[18]! firstTerms q bases[19]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_20 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^20 =
    AdjoinRoot.mk f (polyValue 131 bases[20]!) := by
  let q : Terms := (denseTerms [81, 80, 42, 29, 77, 13, 44, 32, 70, 75, 24, 85, 62, 117, 76, 25, 103, 9, 80, 80, 62, 20, 7, 12, 9, 38, 1, 49, 127, 96, 48, 21, 25, 19, 37, 96, 13, 107, 94, 42, 85, 85, 62, 96, 17, 97, 62, 45, 58, 76, 92, 125, 10, 106, 11, 3])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(19+1) = _
  rw [pow_succ,basis_pow_19]
  exact checked_mul_residue 131 116 fTerms bases[19]! firstTerms q bases[20]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_21 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^21 =
    AdjoinRoot.mk f (polyValue 131 bases[21]!) := by
  let q : Terms := (denseTerms [67, 39, 124, 77, 19, 18, 20, 82, 25, 34, 45, 21, 38, 128, 55, 129, 52, 65, 93, 128, 44, 96, 56, 97, 86, 79, 40, 23, 12, 115, 54, 50, 121, 106, 9, 41, 116, 61, 95, 20, 117, 130, 0, 49, 96, 16, 38, 99, 9, 30, 31, 86, 106, 73, 11, 103])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(20+1) = _
  rw [pow_succ,basis_pow_20]
  exact checked_mul_residue 131 116 fTerms bases[20]! firstTerms q bases[21]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_22 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^22 =
    AdjoinRoot.mk f (polyValue 131 bases[22]!) := by
  let q : Terms := (denseTerms [68, 69, 125, 104, 99, 3, 65, 7, 35, 54, 50, 97, 93, 19, 72, 38, 9, 67, 6, 123, 77, 66, 2, 84, 44, 46, 111, 113, 10, 106, 34, 123, 40, 20, 33, 22, 22, 127, 9, 111, 33, 23, 75, 122, 90, 75, 113, 74, 98, 121, 103, 8, 64, 98, 122, 126])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(21+1) = _
  rw [pow_succ,basis_pow_21]
  exact checked_mul_residue 131 116 fTerms bases[21]! firstTerms q bases[22]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_23 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^23 =
    AdjoinRoot.mk f (polyValue 131 bases[23]!) := by
  let q : Terms := (denseTerms [23, 2, 89, 108, 47, 87, 17, 70, 10, 43, 10, 3, 110, 109, 49, 56, 104, 126, 107, 82, 49, 125, 70, 123, 93, 76, 104, 94, 29, 81, 21, 128, 63, 52, 111, 61, 30, 16, 27, 66, 8, 77, 99, 39, 96, 35, 89, 34, 75, 75, 46, 103, 88, 69, 2, 30])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(22+1) = _
  rw [pow_succ,basis_pow_22]
  exact checked_mul_residue 131 116 fTerms bases[22]! firstTerms q bases[23]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_24 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^24 =
    AdjoinRoot.mk f (polyValue 131 bases[24]!) := by
  let q : Terms := (denseTerms [22, 117, 93, 6, 99, 25, 123, 97, 16, 77, 30, 53, 12, 92, 12, 2, 74, 6, 96, 127, 10, 87, 66, 40, 89, 88, 52, 10, 52, 11, 130, 12, 8, 52, 76, 122, 73, 59, 39, 32, 10, 44, 119, 35, 102, 3, 110, 129, 99, 57, 19, 17, 14, 78, 54, 103])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(23+1) = _
  rw [pow_succ,basis_pow_23]
  exact checked_mul_residue 131 116 fTerms bases[23]! firstTerms q bases[24]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_25 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^25 =
    AdjoinRoot.mk f (polyValue 131 bases[25]!) := by
  let q : Terms := (denseTerms [63, 100, 94, 57, 40, 73, 15, 31, 95, 109, 84, 53, 56, 123, 87, 82, 28, 65, 119, 11, 28, 28, 110, 35, 109, 58, 71, 102, 54, 10, 28, 33, 97, 45, 98, 28, 0, 96, 11, 54, 121, 69, 16, 28, 85, 118, 35, 130, 62, 40, 64, 90, 103, 116, 99, 101])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(24+1) = _
  rw [pow_succ,basis_pow_24]
  exact checked_mul_residue 131 116 fTerms bases[24]! firstTerms q bases[25]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_26 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^26 =
    AdjoinRoot.mk f (polyValue 131 bases[26]!) := by
  let q : Terms := (denseTerms [79, 84, 129, 113, 4, 109, 51, 28, 12, 92, 106, 77, 70, 73, 72, 67, 25, 65, 130, 12, 120, 30, 108, 59, 74, 32, 70, 19, 125, 52, 14, 99, 128, 34, 79, 14, 24, 59, 22, 40, 37, 50, 80, 103, 99, 84, 27, 41, 94, 29, 38, 55, 49, 75, 28, 117])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(25+1) = _
  rw [pow_succ,basis_pow_25]
  exact checked_mul_residue 131 116 fTerms bases[25]! firstTerms q bases[26]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_27 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^27 =
    AdjoinRoot.mk f (polyValue 131 bases[27]!) := by
  let q : Terms := (denseTerms [91, 18, 2, 99, 81, 93, 108, 118, 98, 63, 104, 65, 42, 11, 110, 61, 108, 118, 101, 60, 44, 43, 19, 97, 111, 115, 111, 74, 67, 19, 98, 101, 60, 99, 42, 34, 30, 31, 52, 123, 45, 21, 51, 53, 37, 66, 110, 75, 77, 93, 96, 32, 34, 22, 112, 119])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(26+1) = _
  rw [pow_succ,basis_pow_26]
  exact checked_mul_residue 131 116 fTerms bases[26]! firstTerms q bases[27]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_28 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^28 =
    AdjoinRoot.mk f (polyValue 131 bases[28]!) := by
  let q : Terms := (denseTerms [14, 81, 116, 22, 99, 67, 68, 46, 51, 14, 68, 70, 128, 17, 110, 79, 107, 28, 100, 20, 95, 54, 44, 14, 2, 120, 25, 114, 68, 74, 105, 75, 101, 112, 85, 5, 20, 53, 45, 1, 49, 79, 104, 66, 65, 78, 22, 74, 12, 67, 114, 44, 2, 73, 81, 107])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(27+1) = _
  rw [pow_succ,basis_pow_27]
  exact checked_mul_residue 131 116 fTerms bases[27]! firstTerms q bases[28]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_29 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^29 =
    AdjoinRoot.mk f (polyValue 131 bases[29]!) := by
  let q : Terms := (denseTerms [118, 115, 89, 53, 3, 82, 110, 5, 85, 23, 51, 33, 44, 14, 52, 108, 26, 11, 59, 76, 123, 90, 118, 33, 106, 59, 63, 75, 60, 120, 81, 64, 83, 96, 129, 73, 92, 12, 9, 44, 125, 100, 58, 11, 38, 91, 46, 2, 128, 13, 41, 41, 39, 124, 83, 18])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(28+1) = _
  rw [pow_succ,basis_pow_28]
  exact checked_mul_residue 131 116 fTerms bases[28]! firstTerms q bases[29]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_30 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^30 =
    AdjoinRoot.mk f (polyValue 131 bases[30]!) := by
  let q : Terms := (denseTerms [25, 75, 50, 12, 2, 16, 68, 111, 118, 107, 19, 118, 47, 103, 56, 120, 42, 45, 92, 39, 107, 69, 38, 50, 127, 62, 123, 107, 56, 43, 0, 48, 36, 45, 130, 90, 78, 99, 11, 11, 117, 49, 115, 2, 57, 80, 76, 54, 101, 114, 98, 66, 7, 83, 11, 51])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(29+1) = _
  rw [pow_succ,basis_pow_29]
  exact checked_mul_residue 131 116 fTerms bases[29]! firstTerms q bases[30]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_31 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^31 =
    AdjoinRoot.mk f (polyValue 131 bases[31]!) := by
  let q : Terms := (denseTerms [122, 18, 3, 12, 87, 1, 2, 82, 15, 126, 83, 54, 118, 85, 116, 34, 119, 71, 118, 59, 83, 57, 88, 109, 18, 61, 41, 5, 130, 24, 37, 88, 98, 81, 44, 77, 109, 6, 31, 82, 93, 93, 48, 40, 25, 121, 7, 14, 65, 98, 124, 96, 12, 93, 44, 46])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(30+1) = _
  rw [pow_succ,basis_pow_30]
  exact checked_mul_residue 131 116 fTerms bases[30]! firstTerms q bases[31]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_32 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^32 =
    AdjoinRoot.mk f (polyValue 131 bases[32]!) := by
  let q : Terms := (denseTerms [79, 7, 99, 39, 32, 127, 36, 128, 32, 63, 61, 7, 97, 74, 116, 34, 128, 63, 118, 37, 95, 118, 67, 123, 118, 110, 98, 92, 6, 119, 60, 0, 94, 87, 125, 102, 49, 79, 112, 36, 121, 90, 21, 94, 118, 126, 126, 106, 81, 64, 38, 4, 82, 130, 107, 126])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(31+1) = _
  rw [pow_succ,basis_pow_31]
  exact checked_mul_residue 131 116 fTerms bases[31]! firstTerms q bases[32]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_33 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^33 =
    AdjoinRoot.mk f (polyValue 131 bases[33]!) := by
  let q : Terms := (denseTerms [53, 126, 110, 10, 31, 77, 4, 44, 62, 77, 82, 22, 45, 55, 33, 0, 84, 34, 20, 100, 130, 119, 66, 53, 123, 105, 127, 84, 94, 24, 71, 72, 1, 28, 114, 28, 96, 1, 20, 36, 90, 49, 95, 118, 35, 1, 9, 0, 128, 13, 85, 73, 23, 78, 7, 125])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(32+1) = _
  rw [pow_succ,basis_pow_32]
  exact checked_mul_residue 131 116 fTerms bases[32]! firstTerms q bases[33]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_34 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^34 =
    AdjoinRoot.mk f (polyValue 131 bases[34]!) := by
  let q : Terms := (denseTerms [38, 123, 27, 45, 101, 59, 28, 4, 10, 38, 36, 126, 103, 63, 94, 54, 7, 38, 16, 129, 35, 84, 10, 87, 51, 82, 17, 126, 94, 49, 62, 115, 93, 6, 38, 46, 85, 121, 16, 36, 108, 99, 48, 1, 97, 36, 43, 5, 91, 60, 34, 21, 34, 78, 74, 55])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(33+1) = _
  rw [pow_succ,basis_pow_33]
  exact checked_mul_residue 131 116 fTerms bases[33]! firstTerms q bases[34]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_35 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^35 =
    AdjoinRoot.mk f (polyValue 131 bases[35]!) := by
  let q : Terms := (denseTerms [113, 113, 33, 23, 101, 53, 59, 57, 11, 104, 3, 94, 39, 78, 54, 35, 15, 97, 8, 68, 60, 129, 22, 104, 34, 62, 9, 54, 118, 26, 46, 118, 109, 13, 85, 42, 66, 113, 73, 39, 67, 68, 111, 116, 122, 74, 125, 69, 7, 120, 19, 118, 21, 87, 1, 62])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(34+1) = _
  rw [pow_succ,basis_pow_34]
  exact checked_mul_residue 131 116 fTerms bases[34]! firstTerms q bases[35]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_36 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^36 =
    AdjoinRoot.mk f (polyValue 131 bases[36]!) := by
  let q : Terms := (denseTerms [91, 109, 36, 37, 43, 124, 28, 81, 64, 91, 53, 11, 99, 83, 102, 55, 12, 108, 95, 24, 113, 94, 91, 19, 34, 3, 105, 101, 8, 48, 68, 94, 91, 58, 23, 87, 70, 27, 97, 95, 41, 15, 7, 2, 36, 99, 84, 64, 25, 17, 6, 68, 60, 9, 15, 5])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(35+1) = _
  rw [pow_succ,basis_pow_35]
  exact checked_mul_residue 131 116 fTerms bases[35]! firstTerms q bases[36]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_37 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^37 =
    AdjoinRoot.mk f (polyValue 131 bases[37]!) := by
  let q : Terms := (denseTerms [29, 58, 38, 108, 12, 81, 47, 113, 80, 37, 6, 120, 36, 128, 91, 27, 108, 98, 100, 48, 96, 108, 6, 63, 114, 117, 22, 71, 80, 52, 36, 75, 8, 114, 73, 103, 97, 46, 123, 99, 3, 111, 112, 88, 127, 68, 61, 116, 22, 31, 21, 122, 37, 11, 77, 7])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(36+1) = _
  rw [pow_succ,basis_pow_36]
  exact checked_mul_residue 131 116 fTerms bases[36]! firstTerms q bases[37]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_38 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^38 =
    AdjoinRoot.mk f (polyValue 131 bases[38]!) := by
  let q : Terms := (denseTerms [99, 22, 87, 127, 105, 103, 12, 12, 115, 125, 75, 20, 75, 116, 68, 86, 21, 126, 65, 102, 115, 129, 47, 87, 73, 1, 13, 2, 42, 2, 3, 26, 112, 117, 113, 100, 10, 2, 58, 83, 53, 123, 68, 57, 99, 9, 6, 112, 36, 5, 37, 19, 128, 1, 0, 2])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(37+1) = _
  rw [pow_succ,basis_pow_37]
  exact checked_mul_residue 131 116 fTerms bases[37]! firstTerms q bases[38]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_39 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^39 =
    AdjoinRoot.mk f (polyValue 131 bases[39]!) := by
  let q : Terms := (denseTerms [61, 100, 69, 66, 95, 19, 122, 60, 118, 116, 127, 6, 63, 109, 40, 44, 100, 24, 110, 110, 8, 95, 88, 61, 48, 95, 75, 128, 55, 102, 10, 31, 57, 73, 78, 52, 84, 44, 87, 27, 64, 74, 90, 22, 64, 92, 7, 7, 67, 32, 62, 65, 3, 106, 77, 95])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(38+1) = _
  rw [pow_succ,basis_pow_38]
  exact checked_mul_residue 131 116 fTerms bases[38]! firstTerms q bases[39]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_40 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^40 =
    AdjoinRoot.mk f (polyValue 131 bases[40]!) := by
  let q : Terms := (denseTerms [91, 110, 130, 89, 14, 1, 103, 118, 86, 48, 116, 51, 24, 19, 69, 79, 78, 78, 14, 23, 24, 66, 107, 83, 110, 65, 129, 116, 2, 86, 64, 43, 36, 96, 41, 9, 118, 99, 114, 126, 130, 44, 63, 55, 37, 130, 9, 91, 11, 111, 98, 4, 31, 78, 20, 130])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(39+1) = _
  rw [pow_succ,basis_pow_39]
  exact checked_mul_residue 131 116 fTerms bases[39]! firstTerms q bases[40]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_41 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^41 =
    AdjoinRoot.mk f (polyValue 131 bases[41]!) := by
  let q : Terms := (denseTerms [98, 31, 32, 90, 18, 96, 91, 18, 79, 6, 80, 34, 96, 94, 106, 70, 11, 55, 34, 124, 42, 77, 38, 122, 85, 117, 78, 125, 90, 79, 59, 110, 27, 12, 8, 48, 88, 84, 56, 57, 102, 87, 19, 49, 38, 31, 65, 28, 34, 54, 54, 74, 17, 38, 78, 82])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(40+1) = _
  rw [pow_succ,basis_pow_40]
  exact checked_mul_residue 131 116 fTerms bases[40]! firstTerms q bases[41]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_42 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^42 =
    AdjoinRoot.mk f (polyValue 131 bases[42]!) := by
  let q : Terms := (denseTerms [105, 103, 103, 36, 38, 89, 102, 36, 50, 59, 5, 27, 111, 88, 78, 104, 8, 30, 40, 38, 124, 118, 86, 39, 98, 40, 54, 120, 91, 0, 79, 106, 79, 46, 95, 48, 130, 32, 14, 27, 95, 84, 51, 126, 39, 13, 83, 4, 22, 94, 18, 128, 22, 13, 58, 52])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(41+1) = _
  rw [pow_succ,basis_pow_41]
  exact checked_mul_residue 131 116 fTerms bases[41]! firstTerms q bases[42]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_43 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^43 =
    AdjoinRoot.mk f (polyValue 131 bases[43]!) := by
  let q : Terms := (denseTerms [118, 105, 121, 51, 55, 89, 124, 91, 7, 98, 125, 58, 43, 4, 110, 91, 33, 111, 22, 126, 103, 70, 99, 79, 37, 77, 5, 130, 105, 129, 119, 43, 86, 77, 79, 52, 52, 84, 66, 72, 109, 54, 120, 25, 7, 123, 72, 1, 30, 15, 120, 16, 102, 111, 58, 94])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(42+1) = _
  rw [pow_succ,basis_pow_42]
  exact checked_mul_residue 131 116 fTerms bases[42]! firstTerms q bases[43]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_44 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^44 =
    AdjoinRoot.mk f (polyValue 131 bases[44]!) := by
  let q : Terms := (denseTerms [28, 110, 59, 114, 107, 16, 70, 30, 31, 62, 27, 57, 18, 35, 9, 69, 97, 27, 52, 8, 39, 60, 39, 98, 28, 47, 47, 42, 11, 78, 1, 129, 49, 115, 32, 102, 129, 128, 116, 17, 62, 44, 1, 80, 127, 9, 13, 94, 70, 35, 29, 60, 3, 128, 12, 70])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(43+1) = _
  rw [pow_succ,basis_pow_43]
  exact checked_mul_residue 131 116 fTerms bases[43]! firstTerms q bases[44]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_45 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^45 =
    AdjoinRoot.mk f (polyValue 131 bases[45]!) := by
  let q : Terms := (denseTerms [35, 15, 124, 113, 98, 39, 11, 21, 25, 10, 99, 119, 8, 23, 80, 29, 22, 19, 38, 105, 118, 56, 90, 1, 38, 53, 22, 29, 94, 80, 119, 54, 8, 38, 35, 47, 63, 19, 124, 28, 64, 96, 123, 61, 7, 1, 58, 67, 101, 107, 117, 12, 103, 87, 36, 113])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(44+1) = _
  rw [pow_succ,basis_pow_44]
  exact checked_mul_residue 131 116 fTerms bases[44]! firstTerms q bases[45]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_46 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^46 =
    AdjoinRoot.mk f (polyValue 131 bases[46]!) := by
  let q : Terms := (denseTerms [130, 44, 36, 53, 113, 58, 6, 109, 123, 128, 0, 108, 51, 38, 81, 62, 70, 67, 56, 59, 110, 65, 101, 28, 29, 105, 129, 15, 52, 53, 56, 5, 115, 45, 26, 129, 104, 127, 47, 45, 108, 29, 65, 66, 129, 105, 47, 93, 123, 103, 25, 38, 3, 30, 14, 94])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(45+1) = _
  rw [pow_succ,basis_pow_45]
  exact checked_mul_residue 131 116 fTerms bases[45]! firstTerms q bases[46]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_47 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^47 =
    AdjoinRoot.mk f (polyValue 131 bases[47]!) := by
  let q : Terms := (denseTerms [116, 32, 107, 12, 27, 5, 113, 77, 22, 61, 98, 95, 89, 79, 126, 77, 55, 16, 130, 49, 105, 103, 67, 13, 38, 102, 67, 42, 66, 109, 2, 62, 79, 53, 69, 10, 108, 78, 45, 116, 112, 114, 74, 28, 60, 86, 41, 89, 51, 44, 62, 55, 25, 49, 120, 104])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(46+1) = _
  rw [pow_succ,basis_pow_46]
  exact checked_mul_residue 131 116 fTerms bases[46]! firstTerms q bases[47]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_48 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^48 =
    AdjoinRoot.mk f (polyValue 131 bases[48]!) := by
  let q : Terms := (denseTerms [110, 9, 68, 107, 34, 91, 74, 67, 38, 77, 42, 71, 77, 5, 32, 70, 127, 71, 79, 31, 60, 97, 115, 125, 95, 101, 49, 25, 26, 60, 49, 98, 58, 99, 15, 81, 61, 40, 123, 104, 17, 49, 54, 9, 51, 11, 93, 114, 4, 83, 120, 71, 49, 75, 20, 61])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(47+1) = _
  rw [pow_succ,basis_pow_47]
  exact checked_mul_residue 131 116 fTerms bases[47]! firstTerms q bases[48]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_49 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^49 =
    AdjoinRoot.mk f (polyValue 131 bases[49]!) := by
  let q : Terms := (denseTerms [35, 18, 26, 124, 90, 101, 62, 73, 75, 111, 112, 28, 93, 41, 10, 25, 8, 53, 86, 51, 116, 96, 0, 20, 121, 24, 36, 4, 89, 35, 72, 90, 42, 42, 91, 37, 116, 113, 82, 73, 59, 98, 61, 15, 113, 108, 106, 29, 11, 56, 86, 113, 93, 20, 59, 66])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(48+1) = _
  rw [pow_succ,basis_pow_48]
  exact checked_mul_residue 131 116 fTerms bases[48]! firstTerms q bases[49]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_50 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^50 =
    AdjoinRoot.mk f (polyValue 131 bases[50]!) := by
  let q : Terms := (denseTerms [105, 82, 85, 25, 89, 31, 75, 14, 100, 85, 17, 125, 27, 13, 23, 12, 102, 40, 115, 65, 13, 125, 87, 109, 82, 95, 2, 12, 60, 116, 84, 63, 60, 71, 59, 73, 25, 28, 37, 110, 108, 72, 71, 47, 7, 59, 14, 26, 47, 126, 72, 50, 49, 7, 130, 32])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(49+1) = _
  rw [pow_succ,basis_pow_49]
  exact checked_mul_residue 131 116 fTerms bases[49]! firstTerms q bases[50]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_51 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^51 =
    AdjoinRoot.mk f (polyValue 131 bases[51]!) := by
  let q : Terms := (denseTerms [80, 72, 11, 66, 24, 85, 69, 122, 74, 25, 49, 40, 56, 20, 86, 47, 86, 55, 60, 5, 12, 120, 33, 6, 26, 33, 66, 43, 72, 29, 69, 81, 81, 91, 6, 106, 124, 23, 115, 55, 10, 8, 24, 128, 26, 91, 38, 11, 127, 72, 13, 83, 31, 9, 61, 67])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(50+1) = _
  rw [pow_succ,basis_pow_50]
  exact checked_mul_residue 131 116 fTerms bases[50]! firstTerms q bases[51]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_52 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^52 =
    AdjoinRoot.mk f (polyValue 131 bases[52]!) := by
  let q : Terms := (denseTerms [56, 108, 53, 3, 76, 51, 88, 95, 96, 111, 102, 23, 110, 25, 111, 29, 31, 23, 25, 51, 102, 100, 23, 110, 27, 25, 78, 20, 25, 117, 106, 46, 80, 88, 28, 93, 14, 119, 126, 119, 105, 38, 8, 2, 33, 50, 128, 97, 15, 17, 92, 85, 70, 117, 3, 19])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(51+1) = _
  rw [pow_succ,basis_pow_51]
  exact checked_mul_residue 131 116 fTerms bases[51]! firstTerms q bases[52]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_53 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^53 =
    AdjoinRoot.mk f (polyValue 131 bases[53]!) := by
  let q : Terms := (denseTerms [56, 113, 67, 0, 93, 124, 100, 30, 112, 19, 59, 37, 21, 108, 8, 120, 68, 82, 22, 6, 123, 79, 29, 26, 119, 49, 36, 109, 103, 122, 103, 119, 110, 43, 93, 39, 64, 112, 5, 8, 60, 108, 47, 88, 99, 108, 26, 55, 13, 76, 23, 104, 50, 92, 67, 28])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(52+1) = _
  rw [pow_succ,basis_pow_52]
  exact checked_mul_residue 131 116 fTerms bases[52]! firstTerms q bases[53]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_54 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^54 =
    AdjoinRoot.mk f (polyValue 131 bases[54]!) := by
  let q : Terms := (denseTerms [88, 106, 54, 76, 81, 37, 106, 92, 101, 76, 23, 50, 55, 34, 92, 53, 101, 90, 25, 104, 89, 28, 85, 50, 119, 72, 9, 25, 122, 31, 16, 72, 39, 93, 100, 65, 110, 79, 1, 117, 17, 78, 128, 7, 101, 61, 50, 129, 88, 78, 31, 2, 115, 13, 121, 12])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(53+1) = _
  rw [pow_succ,basis_pow_53]
  exact checked_mul_residue 131 116 fTerms bases[53]! firstTerms q bases[54]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_55 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^55 =
    AdjoinRoot.mk f (polyValue 131 bases[55]!) := by
  let q : Terms := (denseTerms [14, 20, 119, 92, 72, 4, 52, 96, 0, 94, 76, 69, 21, 62, 66, 42, 115, 31, 2, 75, 52, 96, 57, 129, 1, 111, 79, 13, 121, 52, 114, 114, 55, 41, 121, 55, 5, 67, 101, 118, 121, 105, 12, 56, 43, 8, 97, 59, 28, 129, 89, 103, 55, 47, 107, 101])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(54+1) = _
  rw [pow_succ,basis_pow_54]
  exact checked_mul_residue 131 116 fTerms bases[54]! firstTerms q bases[55]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_56 : (AdjoinRoot.mk f (polyValue 131 firstTerms))^56 =
    AdjoinRoot.mk f (polyValue 131 bases[56]!) := by
  let q : Terms := (denseTerms [90, 54, 84, 35, 124, 33, 40, 29, 9, 50, 24, 62, 56, 120, 10, 108, 90, 53, 68, 46, 127, 129, 120, 61, 87, 29, 70, 106, 112, 72, 41, 17, 49, 109, 34, 50, 94, 112, 73, 32, 98, 114, 45, 16, 20, 98, 15, 78, 6, 99, 70, 52, 118, 95, 124, 82])
  change (AdjoinRoot.mk f (polyValue 131 firstTerms))^(55+1) = _
  rw [pow_succ,basis_pow_55]
  exact checked_mul_residue 131 116 fTerms bases[55]! firstTerms q bases[56]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_correct (i : ℕ) (hi : i < 57) :
    (AdjoinRoot.mk f (polyValue 131 firstTerms))^i = AdjoinRoot.mk f (polyValue 131 bases[i]!) := by
  have h (j : Fin 57) : (AdjoinRoot.mk f (polyValue 131 firstTerms))^j.val =
      AdjoinRoot.mk f (polyValue 131 bases[j.val]!) := by
    fin_cases j
    · exact basis_pow_0
    · exact basis_pow_1
    · exact basis_pow_2
    · exact basis_pow_3
    · exact basis_pow_4
    · exact basis_pow_5
    · exact basis_pow_6
    · exact basis_pow_7
    · exact basis_pow_8
    · exact basis_pow_9
    · exact basis_pow_10
    · exact basis_pow_11
    · exact basis_pow_12
    · exact basis_pow_13
    · exact basis_pow_14
    · exact basis_pow_15
    · exact basis_pow_16
    · exact basis_pow_17
    · exact basis_pow_18
    · exact basis_pow_19
    · exact basis_pow_20
    · exact basis_pow_21
    · exact basis_pow_22
    · exact basis_pow_23
    · exact basis_pow_24
    · exact basis_pow_25
    · exact basis_pow_26
    · exact basis_pow_27
    · exact basis_pow_28
    · exact basis_pow_29
    · exact basis_pow_30
    · exact basis_pow_31
    · exact basis_pow_32
    · exact basis_pow_33
    · exact basis_pow_34
    · exact basis_pow_35
    · exact basis_pow_36
    · exact basis_pow_37
    · exact basis_pow_38
    · exact basis_pow_39
    · exact basis_pow_40
    · exact basis_pow_41
    · exact basis_pow_42
    · exact basis_pow_43
    · exact basis_pow_44
    · exact basis_pow_45
    · exact basis_pow_46
    · exact basis_pow_47
    · exact basis_pow_48
    · exact basis_pow_49
    · exact basis_pow_50
    · exact basis_pow_51
    · exact basis_pow_52
    · exact basis_pow_53
    · exact basis_pow_54
    · exact basis_pow_55
    · exact basis_pow_56
  exact h ⟨i,hi⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem eval_step (i : ℕ)
    (hs : remainders[i]!.all (fun a => decide (a.1 < 57)) = true)
    (hEval : coefficientCheck 131 58 (evaluatedTerms remainders[i]! (fun j => bases[j]!))
      remainders[i+1]!) :
    (AdjoinRoot.mk f (polyValue 131 remainders[i]!))^131 =
      AdjoinRoot.mk f (polyValue 131 remainders[i+1]!) := by
  calc
    _ = aeval (AdjoinRoot.mk f (polyValue 131 firstTerms)) (polyValue 131 remainders[i]!) :=
      frobenius_transport first_eq
    _ = AdjoinRoot.mk f (polyValue 131 (evaluatedTerms remainders[i]! (fun j => bases[j]!))) :=
      eval_check _ _ basis_correct hs
    _ = _ := congrArg (AdjoinRoot.mk f) (coefficient_check_sound hEval)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_1 : AdjoinRoot.mk f (X^(131^1)) =
    AdjoinRoot.mk f (polyValue 131 remainders[1]!) := by
  change _ = AdjoinRoot.mk f (polyValue 131 firstTerms)
  simpa only [pow_one] using first_eq

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_2 : AdjoinRoot.mk f (X^(131^2)) =
    AdjoinRoot.mk f (polyValue 131 remainders[2]!) := by
  exact frobenius_succ frob_1 (eval_step 1 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_3 : AdjoinRoot.mk f (X^(131^3)) =
    AdjoinRoot.mk f (polyValue 131 remainders[3]!) := by
  exact frobenius_succ frob_2 (eval_step 2 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_4 : AdjoinRoot.mk f (X^(131^4)) =
    AdjoinRoot.mk f (polyValue 131 remainders[4]!) := by
  exact frobenius_succ frob_3 (eval_step 3 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_5 : AdjoinRoot.mk f (X^(131^5)) =
    AdjoinRoot.mk f (polyValue 131 remainders[5]!) := by
  exact frobenius_succ frob_4 (eval_step 4 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_6 : AdjoinRoot.mk f (X^(131^6)) =
    AdjoinRoot.mk f (polyValue 131 remainders[6]!) := by
  exact frobenius_succ frob_5 (eval_step 5 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_7 : AdjoinRoot.mk f (X^(131^7)) =
    AdjoinRoot.mk f (polyValue 131 remainders[7]!) := by
  exact frobenius_succ frob_6 (eval_step 6 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_8 : AdjoinRoot.mk f (X^(131^8)) =
    AdjoinRoot.mk f (polyValue 131 remainders[8]!) := by
  exact frobenius_succ frob_7 (eval_step 7 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_9 : AdjoinRoot.mk f (X^(131^9)) =
    AdjoinRoot.mk f (polyValue 131 remainders[9]!) := by
  exact frobenius_succ frob_8 (eval_step 8 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_10 : AdjoinRoot.mk f (X^(131^10)) =
    AdjoinRoot.mk f (polyValue 131 remainders[10]!) := by
  exact frobenius_succ frob_9 (eval_step 9 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_11 : AdjoinRoot.mk f (X^(131^11)) =
    AdjoinRoot.mk f (polyValue 131 remainders[11]!) := by
  exact frobenius_succ frob_10 (eval_step 10 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_12 : AdjoinRoot.mk f (X^(131^12)) =
    AdjoinRoot.mk f (polyValue 131 remainders[12]!) := by
  exact frobenius_succ frob_11 (eval_step 11 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_13 : AdjoinRoot.mk f (X^(131^13)) =
    AdjoinRoot.mk f (polyValue 131 remainders[13]!) := by
  exact frobenius_succ frob_12 (eval_step 12 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_14 : AdjoinRoot.mk f (X^(131^14)) =
    AdjoinRoot.mk f (polyValue 131 remainders[14]!) := by
  exact frobenius_succ frob_13 (eval_step 13 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_15 : AdjoinRoot.mk f (X^(131^15)) =
    AdjoinRoot.mk f (polyValue 131 remainders[15]!) := by
  exact frobenius_succ frob_14 (eval_step 14 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_16 : AdjoinRoot.mk f (X^(131^16)) =
    AdjoinRoot.mk f (polyValue 131 remainders[16]!) := by
  exact frobenius_succ frob_15 (eval_step 15 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_17 : AdjoinRoot.mk f (X^(131^17)) =
    AdjoinRoot.mk f (polyValue 131 remainders[17]!) := by
  exact frobenius_succ frob_16 (eval_step 16 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_18 : AdjoinRoot.mk f (X^(131^18)) =
    AdjoinRoot.mk f (polyValue 131 remainders[18]!) := by
  exact frobenius_succ frob_17 (eval_step 17 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_19 : AdjoinRoot.mk f (X^(131^19)) =
    AdjoinRoot.mk f (polyValue 131 remainders[19]!) := by
  exact frobenius_succ frob_18 (eval_step 18 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_20 : AdjoinRoot.mk f (X^(131^20)) =
    AdjoinRoot.mk f (polyValue 131 remainders[20]!) := by
  exact frobenius_succ frob_19 (eval_step 19 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_21 : AdjoinRoot.mk f (X^(131^21)) =
    AdjoinRoot.mk f (polyValue 131 remainders[21]!) := by
  exact frobenius_succ frob_20 (eval_step 20 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_22 : AdjoinRoot.mk f (X^(131^22)) =
    AdjoinRoot.mk f (polyValue 131 remainders[22]!) := by
  exact frobenius_succ frob_21 (eval_step 21 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_23 : AdjoinRoot.mk f (X^(131^23)) =
    AdjoinRoot.mk f (polyValue 131 remainders[23]!) := by
  exact frobenius_succ frob_22 (eval_step 22 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_24 : AdjoinRoot.mk f (X^(131^24)) =
    AdjoinRoot.mk f (polyValue 131 remainders[24]!) := by
  exact frobenius_succ frob_23 (eval_step 23 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_25 : AdjoinRoot.mk f (X^(131^25)) =
    AdjoinRoot.mk f (polyValue 131 remainders[25]!) := by
  exact frobenius_succ frob_24 (eval_step 24 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_26 : AdjoinRoot.mk f (X^(131^26)) =
    AdjoinRoot.mk f (polyValue 131 remainders[26]!) := by
  exact frobenius_succ frob_25 (eval_step 25 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_27 : AdjoinRoot.mk f (X^(131^27)) =
    AdjoinRoot.mk f (polyValue 131 remainders[27]!) := by
  exact frobenius_succ frob_26 (eval_step 26 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_28 : AdjoinRoot.mk f (X^(131^28)) =
    AdjoinRoot.mk f (polyValue 131 remainders[28]!) := by
  exact frobenius_succ frob_27 (eval_step 27 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_29 : AdjoinRoot.mk f (X^(131^29)) =
    AdjoinRoot.mk f (polyValue 131 remainders[29]!) := by
  exact frobenius_succ frob_28 (eval_step 28 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_30 : AdjoinRoot.mk f (X^(131^30)) =
    AdjoinRoot.mk f (polyValue 131 remainders[30]!) := by
  exact frobenius_succ frob_29 (eval_step 29 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_31 : AdjoinRoot.mk f (X^(131^31)) =
    AdjoinRoot.mk f (polyValue 131 remainders[31]!) := by
  exact frobenius_succ frob_30 (eval_step 30 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_32 : AdjoinRoot.mk f (X^(131^32)) =
    AdjoinRoot.mk f (polyValue 131 remainders[32]!) := by
  exact frobenius_succ frob_31 (eval_step 31 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_33 : AdjoinRoot.mk f (X^(131^33)) =
    AdjoinRoot.mk f (polyValue 131 remainders[33]!) := by
  exact frobenius_succ frob_32 (eval_step 32 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_34 : AdjoinRoot.mk f (X^(131^34)) =
    AdjoinRoot.mk f (polyValue 131 remainders[34]!) := by
  exact frobenius_succ frob_33 (eval_step 33 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_35 : AdjoinRoot.mk f (X^(131^35)) =
    AdjoinRoot.mk f (polyValue 131 remainders[35]!) := by
  exact frobenius_succ frob_34 (eval_step 34 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_36 : AdjoinRoot.mk f (X^(131^36)) =
    AdjoinRoot.mk f (polyValue 131 remainders[36]!) := by
  exact frobenius_succ frob_35 (eval_step 35 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_37 : AdjoinRoot.mk f (X^(131^37)) =
    AdjoinRoot.mk f (polyValue 131 remainders[37]!) := by
  exact frobenius_succ frob_36 (eval_step 36 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_38 : AdjoinRoot.mk f (X^(131^38)) =
    AdjoinRoot.mk f (polyValue 131 remainders[38]!) := by
  exact frobenius_succ frob_37 (eval_step 37 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_39 : AdjoinRoot.mk f (X^(131^39)) =
    AdjoinRoot.mk f (polyValue 131 remainders[39]!) := by
  exact frobenius_succ frob_38 (eval_step 38 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_40 : AdjoinRoot.mk f (X^(131^40)) =
    AdjoinRoot.mk f (polyValue 131 remainders[40]!) := by
  exact frobenius_succ frob_39 (eval_step 39 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_41 : AdjoinRoot.mk f (X^(131^41)) =
    AdjoinRoot.mk f (polyValue 131 remainders[41]!) := by
  exact frobenius_succ frob_40 (eval_step 40 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_42 : AdjoinRoot.mk f (X^(131^42)) =
    AdjoinRoot.mk f (polyValue 131 remainders[42]!) := by
  exact frobenius_succ frob_41 (eval_step 41 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_43 : AdjoinRoot.mk f (X^(131^43)) =
    AdjoinRoot.mk f (polyValue 131 remainders[43]!) := by
  exact frobenius_succ frob_42 (eval_step 42 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_44 : AdjoinRoot.mk f (X^(131^44)) =
    AdjoinRoot.mk f (polyValue 131 remainders[44]!) := by
  exact frobenius_succ frob_43 (eval_step 43 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_45 : AdjoinRoot.mk f (X^(131^45)) =
    AdjoinRoot.mk f (polyValue 131 remainders[45]!) := by
  exact frobenius_succ frob_44 (eval_step 44 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_46 : AdjoinRoot.mk f (X^(131^46)) =
    AdjoinRoot.mk f (polyValue 131 remainders[46]!) := by
  exact frobenius_succ frob_45 (eval_step 45 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_47 : AdjoinRoot.mk f (X^(131^47)) =
    AdjoinRoot.mk f (polyValue 131 remainders[47]!) := by
  exact frobenius_succ frob_46 (eval_step 46 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_48 : AdjoinRoot.mk f (X^(131^48)) =
    AdjoinRoot.mk f (polyValue 131 remainders[48]!) := by
  exact frobenius_succ frob_47 (eval_step 47 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_49 : AdjoinRoot.mk f (X^(131^49)) =
    AdjoinRoot.mk f (polyValue 131 remainders[49]!) := by
  exact frobenius_succ frob_48 (eval_step 48 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_50 : AdjoinRoot.mk f (X^(131^50)) =
    AdjoinRoot.mk f (polyValue 131 remainders[50]!) := by
  exact frobenius_succ frob_49 (eval_step 49 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_51 : AdjoinRoot.mk f (X^(131^51)) =
    AdjoinRoot.mk f (polyValue 131 remainders[51]!) := by
  exact frobenius_succ frob_50 (eval_step 50 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_52 : AdjoinRoot.mk f (X^(131^52)) =
    AdjoinRoot.mk f (polyValue 131 remainders[52]!) := by
  exact frobenius_succ frob_51 (eval_step 51 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_53 : AdjoinRoot.mk f (X^(131^53)) =
    AdjoinRoot.mk f (polyValue 131 remainders[53]!) := by
  exact frobenius_succ frob_52 (eval_step 52 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_54 : AdjoinRoot.mk f (X^(131^54)) =
    AdjoinRoot.mk f (polyValue 131 remainders[54]!) := by
  exact frobenius_succ frob_53 (eval_step 53 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_55 : AdjoinRoot.mk f (X^(131^55)) =
    AdjoinRoot.mk f (polyValue 131 remainders[55]!) := by
  exact frobenius_succ frob_54 (eval_step 54 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_56 : AdjoinRoot.mk f (X^(131^56)) =
    AdjoinRoot.mk f (polyValue 131 remainders[56]!) := by
  exact frobenius_succ frob_55 (eval_step 55 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_57 : AdjoinRoot.mk f (X^(131^57)) =
    AdjoinRoot.mk f (polyValue 131 remainders[57]!) := by
  exact frobenius_succ frob_56 (eval_step 56 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem coprime_19 : IsCoprime f (X^(131^19)-X) := by
  let r : Terms := (denseTerms [108, 61, 130, 107, 96, 104, 126, 97, 12, 85, 112, 52, 63, 13, 18, 67, 123, 24, 63, 107, 65, 28, 93, 40, 75, 3, 63, 29, 109, 27, 80, 29, 29, 62, 57, 29, 24, 91, 77, 25, 106, 96, 104, 4, 90, 30, 57, 93, 122, 4, 44, 109, 58, 45, 28, 109, 103])
  let u : Terms := (denseTerms [31, 55, 122, 70, 53, 68, 72, 34, 112, 115, 111, 128, 23, 89, 59, 116, 41, 11, 89, 127, 51, 110, 80, 70, 47, 58, 20, 114, 45, 55, 39, 124, 45, 55, 7, 99, 14, 33, 38, 69, 44, 63, 114, 106, 42, 84, 11, 82, 9, 4, 36, 78, 40, 49, 89, 126])
  let v : Terms := (denseTerms [108, 58, 65, 89, 60, 61, 27, 86, 39, 78, 23, 41, 48, 5, 85, 80, 72, 94, 129, 1, 106, 72, 106, 101, 92, 88, 119, 83, 104, 53, 50, 52, 1, 63, 121, 76, 20, 122, 116, 39, 19, 86, 6, 41, 112, 118, 35, 28, 2, 90, 69, 99, 8, 62, 79, 37, 70])
  apply coprime_of_remainder (r := polyValue 131 r)
  · have hAdd : polyValue 131 (r ++ [(1,1)]) = polyValue 131 remainders[19]! :=
      checked_poly 58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [map_sub,frob_19,← hAdd,poly_append,poly_X,map_add]
    abel
  · refine ⟨polyValue 131 u,polyValue 131 v,?_⟩
    have h : polyValue 131 (timesList u fTerms ++ timesList v r) =
        polyValue 131 [(0,1)] :=
      checked_poly 116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [poly_append,poly_mul,poly_const,Nat.cast_one,f] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem coprime_3 : IsCoprime f (X^(131^3)-X) := by
  let r : Terms := (denseTerms [79, 48, 12, 117, 88, 25, 76, 21, 55, 85, 112, 9, 111, 31, 129, 84, 71, 12, 70, 103, 82, 117, 77, 125, 9, 40, 41, 15, 19, 72, 111, 17, 101, 86, 111, 85, 99, 28, 79, 8, 82, 52, 14, 53, 16, 64, 102, 76, 71, 69, 65, 32, 90, 91, 46, 113, 28])
  let u : Terms := (denseTerms [53, 87, 8, 40, 31, 55, 87, 128, 112, 107, 120, 29, 31, 71, 130, 38, 21, 9, 0, 19, 97, 6, 96, 102, 129, 116, 34, 6, 4, 57, 24, 99, 85, 2, 51, 64, 117, 90, 21, 104, 111, 125, 32, 117, 82, 86, 86, 39, 48, 62, 70, 99, 106, 6, 33, 114])
  let v : Terms := (denseTerms [102, 72, 76, 51, 130, 3, 91, 77, 38, 60, 114, 49, 100, 88, 94, 25, 112, 36, 62, 56, 64, 29, 44, 124, 50, 28, 39, 40, 30, 9, 46, 61, 106, 92, 62, 8, 38, 109, 45, 38, 32, 115, 108, 18, 25, 11, 123, 110, 123, 9, 86, 65, 46, 104, 94, 109, 24])
  apply coprime_of_remainder (r := polyValue 131 r)
  · have hAdd : polyValue 131 (r ++ [(1,1)]) = polyValue 131 remainders[3]! :=
      checked_poly 58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [map_sub,frob_3,← hAdd,poly_append,poly_X,map_add]
    abel
  · refine ⟨polyValue 131 u,polyValue 131 v,?_⟩
    have h : polyValue 131 (timesList u fTerms ++ timesList v r) =
        polyValue 131 [(0,1)] :=
      checked_poly 116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [poly_append,poly_mul,poly_const,Nat.cast_one,f] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem reverse_eq : (sunReverse 57).map (Int.castRingHom (ZMod 131)) = f := by
  exact reverse_map_of_certificate (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem f_irred : Irreducible f := by
  have hMonic : f.Monic := reverse_eq ▸ Polynomial.Monic.map (Int.castRingHom (ZMod 131)) (sunReverse_monic 57)
  have hLead : (Int.castRingHom (ZMod 131)) (sunReverse 57).leadingCoeff ≠ 0 := by
    rw [show (sunReverse 57).leadingCoeff = 1 from sunReverse_monic 57,map_one]
    exact one_ne_zero
  have hDegree : f.natDegree = 57 := by
    rw [← reverse_eq,natDegree_map_of_leadingCoeff_ne_zero _ hLead,sunReverse_degree]
  have hLast : polyValue 131 remainders[57]! = (X : (ZMod 131)[X]) := by
    change polyValue 131 [(1,1)] = _
    exact poly_X _
  have hAll : f ∣ X^(131^57)-X := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,frob_57,hLast,sub_self]
  apply irreducible_of_frobenius_finite hMonic hDegree (by decide) hAll
  intro d hd hPos hBound
  have hTable : ∀ i : Fin 29, i.val ∣ 57 → 0 < i.val →
      i.val = 1 ∨ i.val = 3 ∨ i.val = 19 := by decide +kernel
  obtain rfl | rfl | rfl := hTable ⟨d,by omega⟩ hd hPos
  · exact ⟨19,by decide,coprime_19⟩
  · exact ⟨3,by decide,coprime_3⟩
  · exact ⟨19,by decide,coprime_19⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem certified : Irreducible (OMA.S_oeis_a002893.g 57) := by
  refine irreducible_from_reverse 57 (Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 131)) (sunReverse 57) (sunReverse_monic 57) ?_)
  rw [reverse_eq]
  exact f_irred

end A002893Rabin.Degree57

namespace A002893Rabin.Degree69

local instance : Fact (Nat.Prime 191) := ⟨by norm_num⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def fTerms : Terms := (denseTerms [100, 88, 66, 61, 151, 161, 115, 21, 41, 52, 175, 139, 160, 16, 25, 37, 55, 122, 183, 134, 143, 167, 158, 79, 167, 134, 80, 103, 134, 152, 167, 146, 170, 144, 58, 59, 85, 55, 102, 133, 52, 100, 129, 87, 71, 47, 117, 72, 161, 145, 99, 63, 68, 88, 103, 145, 154, 102, 27, 64, 187, 55, 124, 59, 178, 182, 184, 115, 163, 1])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private noncomputable def f : (ZMod 191)[X] := polyValue 191 fTerms

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def firstTerms : Terms := (denseTerms [169, 182, 188, 36, 55, 35, 67, 150, 15, 107, 182, 98, 132, 170, 5, 170, 40, 148, 92, 42, 156, 36, 177, 183, 71, 2, 161, 14, 149, 83, 67, 111, 1, 83, 57, 69, 138, 188, 167, 114, 187, 189, 169, 156, 106, 10, 86, 50, 33, 190, 168, 62, 37, 169, 103, 25, 105, 3, 76, 104, 42, 22, 145, 132, 10, 170, 160, 124, 142])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def bases : Array Terms := #[
  [(0, 1)],
  (denseTerms [169, 182, 188, 36, 55, 35, 67, 150, 15, 107, 182, 98, 132, 170, 5, 170, 40, 148, 92, 42, 156, 36, 177, 183, 71, 2, 161, 14, 149, 83, 67, 111, 1, 83, 57, 69, 138, 188, 167, 114, 187, 189, 169, 156, 106, 10, 86, 50, 33, 190, 168, 62, 37, 169, 103, 25, 105, 3, 76, 104, 42, 22, 145, 132, 10, 170, 160, 124, 142]),
  (denseTerms [75, 177, 184, 29, 124, 41, 132, 91, 98, 151, 183, 81, 144, 160, 51, 171, 111, 176, 118, 96, 177, 139, 13, 67, 88, 138, 156, 172, 39, 62, 106, 42, 43, 95, 69, 67, 83, 21, 125, 99, 35, 40, 98, 155, 39, 16, 157, 64, 11, 44, 165, 173, 109, 129, 78, 19, 24, 151, 186, 114, 127, 190, 133, 84, 4, 126, 14, 67, 107]),
  (denseTerms [121, 52, 187, 50, 148, 9, 109, 34, 142, 96, 3, 24, 140, 142, 51, 173, 47, 159, 169, 49, 52, 19, 0, 133, 98, 20, 73, 98, 86, 11, 57, 48, 97, 100, 97, 128, 155, 32, 168, 183, 97, 109, 44, 28, 100, 23, 152, 63, 140, 104, 160, 115, 163, 24, 29, 166, 112, 33, 114, 156, 11, 63, 164, 57, 80, 179, 51, 58, 65]),
  (denseTerms [15, 10, 150, 80, 83, 102, 56, 67, 51, 72, 96, 175, 178, 23, 89, 71, 18, 99, 83, 185, 132, 82, 129, 134, 105, 136, 37, 126, 104, 19, 42, 9, 139, 64, 158, 161, 55, 1, 159, 42, 156, 126, 0, 85, 33, 34, 127, 150, 42, 112, 105, 88, 122, 190, 189, 34, 83, 94, 182, 57, 91, 19, 83, 91, 109, 30, 59, 175, 189]),
  (denseTerms [29, 178, 118, 64, 182, 100, 94, 164, 131, 36, 97, 137, 57, 1, 58, 81, 40, 55, 127, 188, 37, 31, 59, 75, 102, 146, 103, 147, 96, 101, 119, 40, 17, 170, 132, 98, 137, 68, 116, 110, 22, 124, 186, 155, 34, 3, 64, 85, 144, 131, 152, 169, 63, 16, 105, 126, 62, 30, 83, 178, 150, 35, 165, 158, 37, 152, 153, 56, 109]),
  (denseTerms [177, 174, 123, 165, 85, 141, 136, 43, 73, 48, 22, 89, 79, 70, 182, 177, 50, 106, 142, 45, 112, 42, 113, 64, 68, 79, 170, 2, 159, 6, 162, 28, 17, 95, 22, 45, 154, 76, 67, 126, 58, 188, 22, 119, 185, 1, 72, 85, 3, 189, 17, 189, 163, 188, 178, 31, 53, 183, 81, 164, 82, 94, 32, 48, 4, 82, 105, 40, 60]),
  (denseTerms [177, 59, 63, 133, 5, 157, 95, 100, 186, 40, 130, 165, 61, 12, 90, 15, 35, 86, 93, 94, 112, 111, 141, 171, 166, 1, 150, 67, 37, 64, 55, 127, 64, 121, 157, 135, 62, 115, 30, 165, 31, 103, 53, 164, 95, 163, 171, 33, 92, 45, 156, 83, 71, 163, 111, 179, 145, 76, 176, 169, 84, 1, 8, 80, 143, 55, 150, 109, 118]),
  (denseTerms [33, 178, 81, 33, 64, 30, 121, 11, 6, 88, 31, 80, 175, 55, 19, 87, 100, 4, 7, 157, 101, 155, 88, 35, 125, 46, 22, 187, 0, 40, 171, 17, 112, 141, 142, 184, 176, 26, 114, 73, 101, 89, 95, 115, 117, 58, 19, 157, 169, 116, 25, 31, 171, 172, 74, 109, 187, 11, 98, 133, 14, 88, 87, 161, 67, 165, 90, 129, 147]),
  (denseTerms [49, 148, 155, 167, 80, 178, 115, 93, 139, 85, 152, 77, 159, 17, 43, 97, 18, 184, 148, 44, 52, 60, 69, 15, 137, 178, 176, 41, 146, 81, 158, 2, 41, 160, 70, 142, 142, 103, 136, 46, 86, 69, 48, 65, 112, 110, 75, 74, 124, 86, 190, 106, 55, 25, 132, 3, 42, 63, 169, 101, 134, 119, 104, 126, 49, 37, 133, 11, 71]),
  (denseTerms [157, 107, 71, 31, 19, 114, 36, 12, 11, 91, 176, 155, 162, 123, 138, 189, 24, 184, 20, 58, 143, 39, 54, 94, 183, 89, 2, 120, 129, 170, 82, 20, 166, 44, 48, 153, 183, 150, 100, 72, 188, 46, 61, 176, 172, 54, 32, 178, 188, 20, 6, 0, 18, 121, 132, 56, 66, 171, 190, 25, 111, 157, 41, 142, 184, 157, 99, 87, 2]),
  (denseTerms [148, 84, 48, 188, 127, 180, 67, 162, 20, 181, 55, 79, 182, 54, 51, 130, 45, 165, 10, 76, 101, 106, 167, 63, 41, 21, 103, 174, 102, 64, 21, 61, 142, 30, 108, 34, 130, 178, 72, 54, 75, 54, 63, 62, 165, 32, 54, 72, 132, 123, 56, 60, 130, 150, 166, 186, 89, 21, 141, 150, 44, 81, 189, 53, 20, 92, 74, 79, 85]),
  (denseTerms [68, 13, 77, 88, 165, 53, 135, 164, 26, 47, 172, 86, 59, 71, 76, 1, 150, 115, 6, 26, 68, 2, 24, 49, 12, 65, 142, 60, 64, 135, 62, 56, 74, 129, 5, 178, 53, 33, 154, 91, 15, 29, 18, 186, 15, 160, 127, 69, 21, 156, 1, 62, 51, 170, 74, 126, 165, 43, 18, 96, 152, 122, 129, 134, 17, 74, 108, 162, 118]),
  (denseTerms [161, 3, 106, 83, 158, 97, 112, 17, 97, 126, 55, 159, 12, 27, 7, 8, 7, 177, 129, 74, 185, 149, 73, 14, 21, 173, 126, 98, 102, 56, 161, 87, 88, 163, 151, 155, 128, 85, 181, 67, 124, 7, 50, 40, 117, 179, 103, 108, 132, 33, 115, 4, 20, 137, 13, 176, 129, 32, 154, 143, 71, 181, 27, 86, 61, 118, 142, 122, 101]),
  (denseTerms [62, 151, 170, 10, 190, 108, 91, 24, 190, 185, 115, 75, 29, 65, 23, 76, 30, 112, 19, 179, 41, 64, 108, 162, 126, 62, 177, 134, 86, 61, 103, 0, 22, 34, 133, 101, 81, 158, 154, 1, 93, 111, 174, 31, 55, 46, 170, 68, 103, 20, 85, 5, 35, 43, 53, 101, 164, 2, 92, 128, 52, 175, 52, 8, 62, 47, 104, 59, 64]),
  (denseTerms [135, 64, 68, 94, 1, 123, 116, 138, 89, 72, 171, 17, 169, 65, 62, 127, 125, 31, 102, 18, 21, 68, 58, 22, 48, 124, 179, 1, 180, 31, 146, 156, 148, 32, 18, 133, 122, 49, 134, 55, 134, 28, 116, 124, 132, 27, 59, 151, 90, 73, 33, 128, 65, 163, 189, 72, 26, 151, 140, 171, 103, 12, 175, 93, 85, 28, 22, 100, 36]),
  (denseTerms [13, 0, 71, 4, 187, 169, 0, 7, 20, 16, 148, 176, 34, 91, 156, 134, 155, 76, 130, 67, 42, 138, 185, 43, 70, 17, 77, 93, 166, 161, 81, 83, 141, 94, 72, 11, 1, 64, 45, 75, 138, 23, 7, 23, 25, 98, 160, 181, 122, 139, 19, 67, 28, 52, 78, 17, 40, 187, 9, 149, 148, 85, 96, 142, 79, 138, 129, 33, 72]),
  (denseTerms [136, 66, 140, 27, 94, 111, 98, 168, 38, 12, 105, 136, 31, 1, 28, 122, 184, 5, 157, 32, 71, 163, 1, 26, 2, 129, 78, 97, 133, 99, 21, 27, 190, 51, 156, 130, 180, 33, 82, 79, 75, 90, 27, 45, 136, 118, 94, 146, 51, 100, 11, 113, 63, 92, 180, 130, 37, 146, 154, 149, 143, 86, 188, 50, 175, 127, 61, 179, 19]),
  (denseTerms [19, 152, 149, 62, 156, 157, 133, 43, 119, 58, 32, 34, 99, 114, 12, 96, 149, 89, 130, 46, 97, 7, 30, 189, 128, 74, 122, 113, 149, 85, 190, 82, 51, 163, 185, 106, 37, 158, 97, 37, 159, 52, 19, 70, 162, 138, 5, 184, 37, 36, 38, 132, 20, 42, 122, 130, 57, 175, 86, 59, 127, 96, 105, 70, 40, 157, 54, 169, 116]),
  (denseTerms [4, 102, 117, 32, 157, 103, 116, 174, 36, 2, 57, 177, 28, 187, 120, 135, 167, 37, 81, 8, 120, 63, 133, 124, 120, 155, 127, 49, 63, 18, 91, 27, 59, 5, 47, 107, 17, 168, 159, 24, 22, 153, 85, 157, 7, 158, 12, 38, 151, 103, 42, 91, 61, 155, 10, 34, 66, 182, 106, 151, 46, 110, 169, 170, 61, 34, 104, 111, 66]),
  (denseTerms [137, 137, 61, 64, 98, 160, 149, 137, 127, 113, 46, 25, 16, 142, 55, 1, 146, 75, 96, 14, 15, 91, 14, 162, 73, 88, 107, 60, 1, 93, 156, 49, 65, 159, 31, 95, 165, 47, 156, 145, 167, 140, 118, 13, 178, 158, 50, 174, 121, 161, 188, 52, 28, 71, 106, 94, 141, 164, 146, 63, 117, 27, 49, 168, 112, 40, 66, 186, 33]),
  (denseTerms [35, 12, 92, 35, 91, 89, 116, 82, 35, 182, 37, 166, 149, 78, 83, 13, 99, 14, 111, 125, 127, 2, 98, 61, 92, 106, 76, 49, 13, 103, 171, 146, 121, 61, 90, 18, 43, 159, 157, 41, 24, 11, 178, 28, 110, 60, 44, 91, 3, 141, 17, 40, 65, 10, 163, 0, 36, 62, 18, 169, 27, 11, 175, 86, 173, 67, 9, 184, 134]),
  (denseTerms [57, 7, 169, 4, 6, 34, 92, 169, 109, 182, 186, 38, 53, 17, 80, 31, 179, 71, 92, 22, 84, 126, 4, 21, 96, 118, 80, 169, 177, 93, 85, 189, 126, 137, 114, 143, 114, 46, 128, 164, 121, 169, 182, 40, 47, 187, 58, 138, 34, 37, 23, 103, 27, 169, 49, 112, 106, 39, 102, 108, 9, 80, 171, 29, 136, 55, 25, 143, 77]),
  (denseTerms [164, 184, 21, 161, 100, 90, 92, 31, 2, 121, 24, 29, 141, 174, 84, 117, 7, 13, 163, 170, 166, 74, 82, 187, 78, 148, 167, 98, 115, 134, 43, 146, 130, 52, 23, 126, 1, 152, 119, 146, 61, 29, 147, 66, 105, 121, 130, 121, 124, 6, 170, 72, 85, 6, 72, 188, 51, 93, 85, 79, 176, 114, 60, 161, 72, 121, 167, 101, 38]),
  (denseTerms [125, 97, 72, 17, 65, 70, 51, 153, 27, 74, 14, 111, 112, 29, 151, 179, 160, 76, 58, 139, 179, 57, 87, 78, 120, 83, 144, 164, 181, 147, 132, 1, 133, 72, 25, 77, 117, 173, 81, 112, 127, 170, 107, 77, 126, 30, 38, 149, 82, 20, 173, 97, 119, 103, 137, 105, 79, 141, 130, 56, 112, 41, 166, 175, 55, 179, 110, 123, 21]),
  (denseTerms [79, 55, 159, 89, 21, 177, 72, 149, 31, 162, 59, 168, 92, 5, 149, 153, 49, 181, 61, 157, 87, 15, 167, 32, 87, 79, 68, 70, 61, 164, 21, 71, 128, 31, 154, 34, 177, 97, 113, 0, 150, 127, 24, 40, 64, 146, 123, 187, 6, 66, 162, 81, 34, 30, 13, 93, 66, 71, 19, 55, 150, 114, 38, 166, 103, 82, 144, 141, 103]),
  (denseTerms [138, 111, 99, 175, 27, 120, 123, 95, 17, 3, 98, 65, 67, 69, 37, 161, 8, 181, 73, 18, 76, 72, 99, 90, 37, 154, 152, 94, 80, 84, 124, 66, 72, 163, 186, 154, 151, 45, 158, 76, 159, 80, 49, 138, 184, 32, 38, 130, 7, 139, 20, 0, 61, 59, 106, 132, 23, 68, 45, 80, 115, 136, 32, 54, 25, 97, 150, 85, 39]),
  (denseTerms [12, 88, 176, 3, 31, 95, 78, 96, 48, 28, 183, 19, 52, 42, 38, 74, 159, 186, 60, 164, 164, 94, 176, 94, 62, 174, 50, 124, 49, 108, 31, 15, 100, 98, 122, 134, 168, 5, 71, 42, 102, 55, 159, 88, 71, 176, 69, 33, 176, 145, 132, 82, 4, 90, 175, 155, 136, 136, 140, 49, 188, 168, 32, 10, 104, 33, 15, 15, 134]),
  (denseTerms [179, 183, 89, 80, 125, 173, 117, 170, 35, 185, 11, 81, 24, 49, 150, 25, 11, 164, 167, 28, 125, 107, 21, 16, 172, 25, 150, 99, 136, 9, 136, 63, 85, 158, 171, 31, 28, 18, 173, 16, 11, 183, 27, 148, 145, 106, 170, 141, 34, 72, 6, 110, 10, 81, 116, 98, 65, 148, 22, 49, 150, 124, 173, 7, 5, 122, 149, 56, 67]),
  (denseTerms [99, 14, 166, 126, 190, 4, 44, 54, 75, 34, 152, 144, 169, 183, 146, 158, 32, 70, 69, 130, 59, 139, 177, 120, 180, 15, 134, 22, 165, 156, 140, 34, 111, 14, 147, 16, 140, 74, 122, 26, 22, 125, 111, 146, 84, 1, 94, 56, 131, 109, 109, 94, 138, 126, 155, 106, 127, 90, 110, 118, 131, 83, 8, 138, 41, 122, 127, 158, 151]),
  (denseTerms [46, 15, 189, 127, 129, 93, 140, 31, 49, 60, 106, 99, 122, 41, 65, 1, 107, 36, 32, 83, 119, 165, 79, 159, 139, 49, 53, 24, 170, 181, 119, 164, 146, 178, 18, 9, 72, 164, 126, 82, 119, 108, 57, 147, 121, 28, 4, 172, 130, 65, 180, 91, 132, 118, 11, 144, 109, 133, 2, 59, 16, 107, 87, 17, 171, 139, 187, 56, 124]),
  (denseTerms [32, 100, 149, 168, 133, 141, 82, 63, 56, 173, 117, 73, 167, 64, 6, 181, 122, 89, 67, 188, 156, 172, 128, 161, 8, 131, 120, 82, 137, 125, 158, 65, 135, 179, 113, 170, 111, 86, 23, 141, 181, 78, 51, 6, 90, 29, 51, 150, 38, 89, 153, 64, 149, 93, 84, 101, 79, 176, 112, 92, 98, 121, 110, 98, 78, 33, 155, 19, 73]),
  (denseTerms [51, 10, 127, 4, 103, 153, 41, 143, 58, 166, 179, 4, 182, 57, 2, 148, 25, 40, 51, 124, 173, 154, 12, 34, 92, 165, 80, 150, 121, 103, 41, 11, 14, 172, 97, 120, 172, 101, 87, 5, 129, 60, 35, 68, 21, 93, 33, 141, 189, 117, 168, 41, 184, 137, 122, 143, 89, 74, 102, 8, 154, 69, 181, 189, 88, 61, 100, 25, 171]),
  (denseTerms [167, 148, 1, 1, 11, 148, 103, 129, 143, 90, 63, 66, 132, 19, 85, 164, 14, 18, 139, 31, 25, 47, 55, 12, 34, 15, 110, 121, 187, 93, 17, 42, 137, 68, 107, 55, 30, 159, 84, 156, 172, 126, 26, 29, 20, 126, 51, 106, 115, 171, 111, 25, 103, 74, 75, 138, 127, 156, 20, 30, 74, 125, 8, 51, 122, 89, 139, 165, 77]),
  (denseTerms [76, 49, 189, 44, 169, 120, 120, 105, 117, 172, 82, 48, 92, 170, 57, 65, 33, 54, 77, 86, 8, 164, 188, 67, 85, 81, 71, 170, 124, 46, 138, 105, 111, 142, 89, 110, 44, 18, 132, 23, 118, 94, 161, 156, 100, 167, 21, 184, 109, 35, 182, 139, 146, 60, 159, 151, 105, 92, 159, 182, 167, 164, 60, 37, 33, 138, 13, 124, 164]),
  (denseTerms [46, 105, 0, 24, 61, 62, 188, 103, 124, 31, 44, 167, 127, 178, 94, 53, 110, 76, 91, 126, 6, 149, 6, 14, 163, 28, 72, 21, 188, 3, 167, 158, 92, 175, 19, 65, 73, 86, 121, 122, 135, 105, 37, 64, 134, 105, 128, 57, 139, 134, 187, 109, 107, 31, 35, 65, 63, 38, 181, 93, 158, 28, 187, 170, 87, 180, 82, 36, 117]),
  (denseTerms [82, 139, 45, 41, 49, 169, 29, 25, 49, 187, 41, 94, 57, 106, 167, 148, 101, 188, 11, 77, 93, 111, 142, 22, 118, 137, 130, 97, 99, 149, 133, 58, 25, 169, 58, 63, 162, 148, 148, 166, 19, 49, 147, 48, 178, 186, 96, 125, 128, 180, 177, 19, 79, 119, 189, 128, 96, 50, 181, 117, 97, 96, 7, 190, 83, 183, 89, 51, 16]),
  (denseTerms [130, 51, 166, 115, 82, 23, 117, 47, 59, 121, 175, 154, 100, 49, 121, 14, 99, 75, 140, 115, 96, 63, 170, 3, 170, 37, 38, 115, 13, 146, 143, 1, 188, 31, 66, 13, 186, 113, 18, 66, 37, 133, 72, 112, 124, 29, 103, 43, 158, 143, 163, 13, 145, 97, 170, 44, 106, 117, 131, 90, 60, 184, 22, 55, 170, 169, 145, 31, 157]),
  (denseTerms [63, 155, 19, 58, 155, 79, 92, 119, 70, 93, 160, 135, 149, 155, 137, 103, 135, 80, 0, 123, 160, 176, 71, 124, 70, 100, 3, 108, 158, 116, 88, 70, 171, 33, 35, 137, 57, 184, 54, 37, 170, 87, 21, 170, 119, 105, 15, 93, 141, 190, 130, 170, 74, 187, 138, 181, 6, 49, 120, 21, 155, 122, 111, 188, 176, 17, 86, 139, 31]),
  (denseTerms [111, 21, 162, 59, 63, 185, 74, 145, 111, 73, 104, 186, 189, 184, 147, 93, 62, 144, 68, 21, 42, 133, 17, 53, 132, 61, 134, 84, 188, 136, 26, 173, 0, 7, 190, 43, 133, 107, 58, 104, 43, 128, 35, 155, 92, 129, 100, 35, 0, 179, 0, 18, 100, 17, 2, 124, 128, 78, 97, 125, 14, 114, 49, 65, 79, 1, 24, 157, 140]),
  (denseTerms [58, 24, 131, 83, 96, 105, 120, 94, 12, 90, 39, 185, 174, 178, 158, 152, 34, 95, 171, 100, 181, 12, 58, 153, 104, 60, 20, 145, 14, 74, 81, 31, 138, 64, 70, 134, 184, 17, 6, 27, 97, 8, 186, 109, 40, 67, 167, 30, 96, 54, 63, 63, 107, 51, 82, 132, 176, 179, 185, 148, 168, 14, 169, 53, 103, 69, 22, 104, 24]),
  (denseTerms [115, 172, 120, 27, 83, 184, 144, 83, 188, 31, 41, 16, 28, 108, 184, 60, 58, 65, 179, 86, 85, 66, 153, 184, 91, 51, 70, 26, 162, 66, 105, 42, 1, 164, 67, 134, 87, 128, 84, 91, 83, 181, 147, 186, 31, 10, 132, 71, 94, 127, 108, 81, 174, 48, 119, 87, 8, 23, 86, 111, 168, 57, 70, 178, 70, 101, 174, 31, 168]),
  (denseTerms [115, 188, 86, 74, 62, 17, 115, 82, 45, 132, 12, 64, 34, 84, 56, 84, 27, 11, 146, 117, 17, 158, 146, 31, 28, 47, 3, 129, 160, 140, 135, 51, 185, 109, 161, 1, 116, 29, 166, 66, 167, 71, 131, 18, 106, 19, 1, 92, 181, 51, 156, 164, 156, 115, 70, 145, 77, 175, 46, 91, 39, 102, 181, 107, 120, 119, 79, 29, 58]),
  (denseTerms [110, 85, 184, 89, 190, 135, 12, 59, 126, 43, 155, 158, 125, 79, 113, 46, 41, 94, 179, 149, 33, 110, 41, 84, 76, 54, 148, 177, 109, 177, 6, 28, 89, 77, 25, 56, 38, 118, 106, 75, 26, 153, 79, 23, 159, 45, 61, 167, 117, 29, 83, 190, 137, 129, 170, 29, 164, 99, 42, 8, 135, 168, 10, 10, 130, 169, 53, 121, 62]),
  (denseTerms [69, 185, 41, 135, 93, 35, 69, 187, 61, 50, 38, 93, 112, 127, 97, 150, 173, 137, 148, 95, 145, 103, 127, 0, 184, 110, 41, 119, 104, 178, 72, 104, 21, 141, 159, 36, 55, 54, 20, 110, 41, 137, 31, 185, 154, 121, 56, 141, 53, 167, 33, 175, 51, 118, 36, 10, 51, 113, 78, 177, 132, 38, 186, 11, 42, 35, 173, 83, 77]),
  (denseTerms [91, 139, 46, 98, 37, 70, 106, 63, 90, 111, 128, 78, 22, 109, 55, 29, 145, 165, 148, 70, 100, 24, 49, 49, 85, 74, 6, 75, 175, 16, 90, 150, 97, 145, 119, 40, 88, 65, 30, 23, 101, 19, 177, 58, 179, 97, 145, 104, 135, 151, 31, 3, 6, 14, 100, 38, 126, 92, 14, 8, 89, 21, 105, 28, 111, 62, 52, 68, 97]),
  (denseTerms [160, 4, 100, 5, 161, 31, 12, 177, 145, 131, 149, 182, 67, 100, 39, 38, 39, 57, 133, 141, 50, 172, 44, 160, 135, 190, 146, 67, 151, 5, 30, 74, 144, 135, 113, 151, 147, 38, 166, 15, 59, 163, 182, 128, 132, 135, 67, 170, 36, 187, 166, 99, 24, 66, 70, 23, 102, 69, 16, 56, 85, 171, 6, 128, 74, 52, 172, 178, 78]),
  (denseTerms [9, 59, 28, 189, 51, 175, 164, 93, 140, 183, 152, 25, 167, 181, 14, 87, 157, 146, 86, 159, 92, 9, 31, 167, 147, 135, 68, 36, 153, 181, 28, 155, 113, 11, 139, 164, 81, 4, 17, 169, 156, 93, 35, 9, 151, 34, 71, 92, 40, 75, 32, 167, 148, 29, 42, 68, 81, 37, 28, 113, 37, 2, 178, 89, 170, 136, 113, 9, 171]),
  (denseTerms [99, 103, 147, 18, 155, 78, 29, 69, 35, 7, 64, 131, 182, 30, 116, 45, 66, 134, 79, 6, 164, 100, 113, 159, 107, 43, 48, 36, 64, 26, 135, 121, 136, 154, 104, 89, 127, 161, 27, 156, 170, 185, 172, 22, 171, 185, 65, 105, 144, 95, 151, 190, 168, 93, 165, 51, 135, 12, 78, 106, 69, 123, 173, 96, 174, 158, 147, 153, 136]),
  (denseTerms [96, 28, 87, 178, 151, 151, 150, 61, 47, 104, 166, 106, 135, 45, 91, 17, 120, 128, 46, 49, 146, 61, 46, 30, 6, 175, 159, 164, 160, 106, 23, 71, 105, 13, 32, 59, 94, 179, 69, 154, 119, 115, 132, 143, 118, 152, 42, 48, 42, 21, 11, 76, 141, 74, 162, 159, 178, 125, 100, 40, 141, 11, 45, 75, 174, 82, 65, 100, 140]),
  (denseTerms [77, 147, 12, 101, 87, 76, 152, 145, 55, 38, 68, 111, 165, 52, 8, 188, 22, 74, 171, 173, 172, 96, 16, 179, 52, 18, 65, 119, 3, 143, 92, 167, 88, 3, 15, 135, 143, 173, 80, 108, 77, 166, 82, 49, 80, 8, 42, 16, 106, 50, 184, 36, 181, 40, 140, 90, 110, 71, 69, 129, 123, 115, 54, 29, 36, 49, 94, 147, 130]),
  (denseTerms [109, 22, 138, 166, 30, 46, 181, 13, 149, 74, 134, 67, 160, 51, 35, 165, 74, 46, 146, 57, 76, 43, 82, 168, 186, 17, 94, 84, 114, 39, 72, 40, 134, 18, 67, 159, 127, 45, 17, 106, 32, 170, 31, 5, 143, 155, 16, 98, 170, 98, 5, 174, 115, 154, 37, 120, 82, 96, 25, 138, 162, 128, 147, 82, 112, 28, 11, 134, 161]),
  (denseTerms [62, 56, 32, 16, 1, 43, 42, 11, 47, 159, 69, 15, 147, 145, 3, 111, 91, 109, 15, 28, 47, 66, 76, 162, 14, 46, 61, 3, 116, 123, 110, 187, 78, 25, 114, 53, 24, 93, 72, 112, 123, 16, 86, 167, 103, 35, 14, 14, 108, 75, 143, 12, 48, 60, 98, 97, 132, 50, 9, 182, 56, 73, 6, 184, 113, 57, 79, 7, 21]),
  (denseTerms [115, 112, 13, 155, 15, 88, 97, 1, 32, 3, 138, 139, 66, 44, 126, 18, 132, 66, 128, 153, 134, 138, 52, 135, 1, 61, 92, 117, 92, 135, 91, 52, 143, 4, 160, 171, 52, 41, 124, 143, 161, 0, 174, 137, 181, 96, 38, 98, 56, 51, 7, 46, 179, 190, 99, 107, 24, 16, 116, 179, 77, 95, 163, 96, 79, 17, 178, 111, 4]),
  (denseTerms [109, 190, 119, 139, 11, 30, 62, 17, 28, 64, 114, 95, 169, 146, 128, 107, 72, 70, 175, 53, 174, 7, 126, 40, 148, 0, 77, 114, 85, 163, 78, 24, 177, 58, 153, 26, 46, 177, 162, 133, 53, 74, 89, 118, 129, 116, 87, 157, 121, 43, 135, 107, 2, 99, 112, 143, 56, 77, 110, 97, 143, 37, 126, 96, 134, 132, 61, 170, 126]),
  (denseTerms [180, 45, 181, 13, 134, 40, 21, 123, 68, 132, 139, 64, 186, 172, 40, 149, 110, 103, 75, 164, 59, 118, 7, 146, 89, 119, 172, 73, 139, 169, 1, 127, 57, 40, 77, 55, 111, 142, 57, 33, 117, 42, 62, 119, 186, 158, 59, 168, 69, 127, 151, 171, 73, 60, 171, 39, 57, 170, 94, 0, 67, 31, 153, 99, 176, 46, 162, 31, 72]),
  (denseTerms [74, 6, 153, 86, 106, 40, 18, 108, 169, 164, 93, 128, 27, 180, 60, 133, 127, 108, 35, 97, 126, 65, 65, 175, 88, 100, 94, 37, 44, 154, 166, 150, 127, 187, 184, 85, 42, 89, 164, 66, 169, 60, 177, 52, 0, 138, 163, 77, 57, 149, 101, 139, 91, 125, 148, 142, 161, 166, 172, 145, 88, 184, 76, 97, 166, 33, 26, 73, 60]),
  (denseTerms [10, 150, 109, 73, 46, 162, 20, 98, 41, 166, 78, 140, 145, 145, 133, 129, 154, 81, 137, 164, 86, 114, 22, 152, 162, 118, 99, 116, 127, 57, 4, 0, 69, 155, 29, 185, 166, 71, 30, 142, 168, 74, 101, 6, 151, 166, 70, 30, 132, 60, 125, 43, 180, 61, 179, 142, 176, 167, 45, 1, 105, 131, 103, 16, 7, 101, 122, 25, 37]),
  (denseTerms [177, 130, 114, 29, 75, 35, 140, 148, 156, 99, 165, 34, 78, 119, 42, 55, 162, 124, 95, 48, 51, 90, 185, 170, 68, 51, 185, 127, 79, 163, 122, 128, 168, 43, 51, 158, 8, 44, 148, 56, 171, 21, 146, 146, 136, 60, 178, 163, 74, 6, 132, 118, 123, 104, 19, 123, 58, 97, 124, 35, 158, 111, 31, 144, 46, 120, 120, 134, 183]),
  (denseTerms [142, 86, 134, 185, 99, 30, 27, 163, 4, 29, 10, 115, 63, 92, 17, 80, 184, 65, 162, 172, 1, 158, 47, 148, 8, 99, 58, 47, 104, 154, 151, 94, 150, 6, 129, 160, 27, 45, 153, 111, 60, 156, 5, 52, 93, 150, 137, 128, 9, 171, 127, 104, 69, 186, 182, 160, 52, 133, 121, 115, 153, 137, 10, 185, 15, 28, 104, 38, 97]),
  (denseTerms [13, 176, 146, 120, 35, 13, 136, 143, 22, 83, 36, 151, 71, 136, 38, 39, 49, 92, 119, 48, 67, 38, 182, 124, 115, 33, 53, 129, 51, 125, 10, 24, 86, 137, 57, 6, 58, 178, 85, 63, 18, 7, 100, 136, 101, 82, 7, 65, 126, 173, 111, 35, 152, 97, 190, 74, 161, 13, 12, 187, 113, 56, 74, 149, 143, 60, 96, 54, 96]),
  (denseTerms [130, 56, 119, 101, 50, 92, 18, 39, 17, 175, 147, 162, 41, 155, 51, 53, 96, 68, 10, 75, 148, 158, 57, 113, 87, 44, 5, 28, 131, 72, 64, 5, 174, 183, 9, 39, 12, 81, 173, 143, 95, 34, 121, 29, 46, 61, 183, 53, 43, 163, 4, 22, 40, 91, 31, 35, 18, 38, 114, 69, 68, 25, 91, 70, 124, 80, 93, 161, 113]),
  (denseTerms [170, 180, 167, 59, 19, 188, 164, 90, 12, 64, 18, 100, 82, 90, 73, 184, 20, 97, 137, 176, 37, 180, 113, 56, 71, 162, 38, 21, 18, 33, 8, 21, 137, 67, 153, 41, 5, 83, 56, 59, 144, 39, 117, 89, 22, 113, 48, 140, 165, 51, 111, 94, 38, 120, 50, 157, 102, 51, 16, 58, 50, 153, 152, 30, 137, 161, 123, 135, 180]),
  (denseTerms [172, 81, 145, 136, 28, 143, 128, 95, 55, 77, 20, 151, 97, 65, 116, 73, 60, 17, 65, 9, 40, 131, 42, 105, 84, 17, 139, 12, 120, 76, 105, 185, 4, 71, 149, 40, 170, 63, 25, 130, 48, 110, 136, 32, 87, 151, 134, 135, 25, 45, 8, 165, 37, 96, 166, 2, 47, 32, 164, 22, 19, 86, 173, 11, 177, 170, 23, 168, 29]),
  (denseTerms [145, 67, 96, 98, 115, 57, 180, 31, 63, 20, 108, 176, 123, 74, 188, 47, 181, 14, 144, 10, 74, 142, 42, 31, 134, 127, 18, 103, 29, 10, 176, 36, 115, 116, 156, 52, 153, 38, 17, 180, 35, 188, 99, 20, 170, 79, 45, 110, 42, 175, 44, 46, 67, 69, 101, 146, 121, 73, 103, 82, 143, 94, 32, 94, 170, 117, 60, 99, 52]),
  (denseTerms [73, 82, 71, 103, 110, 107, 176, 49, 178, 151, 31, 66, 32, 23, 44, 21, 124, 41, 155, 83, 172, 7, 112, 48, 149, 166, 168, 21, 89, 65, 35, 127, 3, 93, 172, 152, 97, 29, 190, 68, 123, 18, 15, 154, 11, 160, 49, 164, 68, 72, 88, 125, 120, 79, 166, 25, 41, 67, 18, 4, 41, 12, 69, 12, 85, 80, 6, 104, 17]),
  (denseTerms [144, 156, 65, 162, 173, 47, 187, 169, 8, 58, 166, 43, 94, 52, 146, 20, 110, 39, 43, 103, 137, 119, 7, 152, 144, 23, 41, 46, 177, 117, 67, 166, 96, 20, 119, 113, 17, 92, 59, 0, 115, 177, 117, 26, 87, 64, 162, 127, 73, 45, 180, 180, 87, 79, 103, 53, 33, 93, 139, 92, 19, 108, 85, 88, 73, 91, 188, 19, 127]),
  (denseTerms [114, 188, 71, 52, 158, 154, 179, 80, 88, 1, 58, 93, 113, 145, 72, 93, 75, 10, 61, 155, 190, 87, 40, 189, 185, 80, 179, 176, 173, 13, 130, 98, 129, 0, 177, 18, 80, 118, 17, 146, 113, 179, 29, 132, 109, 136, 190, 49, 64, 106, 92, 110, 105, 38, 177, 38, 5, 1, 28, 32, 156, 52, 137, 88, 113, 91, 70, 121, 37]),
  (denseTerms [186, 136, 124, 186, 52, 171, 141, 10, 132, 22, 80, 27, 109, 102, 174, 59, 3, 48, 48, 167, 31, 185, 134, 91, 72, 91, 135, 134, 52, 5, 74, 108, 49, 104, 143, 30, 38, 140, 45, 147, 98, 130, 27, 133, 84, 42, 21, 185, 17, 32, 190, 178, 162, 169, 143, 189, 41, 48, 142, 161, 8, 41, 156, 35, 188, 56, 115, 59, 151])
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def remainders : Array Terms := #[
  [(1, 1)],
  (denseTerms [169, 182, 188, 36, 55, 35, 67, 150, 15, 107, 182, 98, 132, 170, 5, 170, 40, 148, 92, 42, 156, 36, 177, 183, 71, 2, 161, 14, 149, 83, 67, 111, 1, 83, 57, 69, 138, 188, 167, 114, 187, 189, 169, 156, 106, 10, 86, 50, 33, 190, 168, 62, 37, 169, 103, 25, 105, 3, 76, 104, 42, 22, 145, 132, 10, 170, 160, 124, 142]),
  (denseTerms [69, 77, 56, 141, 16, 91, 41, 59, 172, 175, 148, 184, 144, 47, 111, 164, 112, 29, 55, 87, 153, 40, 103, 39, 114, 163, 81, 6, 59, 102, 124, 113, 15, 97, 17, 156, 62, 38, 63, 136, 187, 73, 186, 4, 185, 133, 24, 36, 163, 14, 178, 178, 189, 111, 23, 168, 190, 88, 7, 5, 121, 131, 28, 172, 136, 100, 26, 120, 29]),
  (denseTerms [99, 147, 20, 86, 83, 173, 12, 189, 143, 121, 59, 114, 113, 186, 135, 158, 91, 155, 137, 100, 7, 45, 73, 3, 152, 7, 126, 137, 50, 86, 41, 153, 178, 175, 113, 14, 112, 113, 18, 71, 44, 177, 181, 1, 23, 76, 62, 59, 107, 89, 13, 134, 49, 100, 64, 157, 171, 182, 32, 27, 98, 126, 106, 152, 38, 9, 155, 133, 6]),
  (denseTerms [146, 171, 177, 181, 44, 163, 138, 10, 179, 148, 138, 28, 96, 184, 129, 171, 43, 76, 51, 172, 180, 185, 35, 46, 107, 177, 5, 110, 40, 165, 140, 177, 94, 122, 130, 25, 126, 116, 70, 55, 145, 30, 61, 90, 143, 2, 86, 114, 151, 15, 54, 139, 127, 179, 127, 56, 179, 56, 105, 176, 186, 144, 167, 184, 34, 149, 78, 181, 32]),
  (denseTerms [18, 56, 8, 87, 26, 16, 31, 153, 42, 154, 66, 32, 29, 108, 87, 47, 165, 120, 55, 102, 12, 57, 133, 55, 170, 70, 179, 76, 78, 115, 134, 16, 117, 70, 134, 43, 68, 181, 159, 19, 99, 43, 66, 67, 14, 29, 65, 95, 160, 135, 31, 186, 108, 119, 107, 41, 0, 7, 1, 184, 44, 18, 174, 117, 149, 50, 162, 188, 71]),
  (denseTerms [178, 178, 6, 124, 22, 112, 132, 119, 52, 71, 15, 50, 88, 142, 129, 74, 162, 28, 132, 182, 118, 23, 117, 12, 1, 138, 86, 92, 180, 43, 87, 184, 124, 174, 57, 152, 31, 140, 101, 93, 131, 94, 110, 112, 117, 63, 119, 10, 177, 48, 185, 111, 167, 100, 53, 96, 78, 52, 73, 82, 93, 106, 5, 133, 151, 77, 149, 81, 154]),
  (denseTerms [91, 130, 87, 98, 127, 134, 84, 115, 91, 120, 108, 20, 80, 165, 125, 124, 56, 123, 181, 150, 69, 160, 148, 57, 117, 179, 10, 59, 162, 93, 172, 44, 89, 135, 84, 21, 71, 53, 164, 151, 110, 168, 118, 181, 89, 180, 145, 70, 179, 10, 7, 160, 58, 17, 109, 46, 92, 158, 12, 161, 148, 56, 84, 155, 104, 112, 50, 173, 181]),
  (denseTerms [166, 152, 81, 90, 190, 146, 17, 35, 80, 59, 134, 152, 189, 185, 100, 187, 57, 189, 107, 150, 26, 5, 81, 65, 38, 133, 93, 2, 162, 145, 5, 73, 86, 46, 32, 1, 73, 72, 95, 95, 62, 83, 44, 96, 47, 175, 108, 67, 95, 63, 69, 56, 179, 103, 21, 171, 103, 171, 59, 44, 122, 22, 162, 188, 154, 153, 3, 79, 123]),
  (denseTerms [144, 12, 47, 120, 102, 172, 76, 80, 91, 39, 3, 26, 138, 98, 102, 108, 68, 188, 58, 100, 57, 125, 72, 100, 56, 75, 19, 102, 183, 78, 146, 185, 57, 116, 3, 84, 14, 23, 7, 126, 45, 117, 4, 54, 73, 113, 39, 36, 147, 152, 97, 145, 36, 36, 188, 56, 183, 95, 63, 49, 124, 176, 67, 88, 33, 7, 26, 5, 25]),
  (denseTerms [46, 61, 20, 97, 23, 106, 13, 81, 173, 93, 108, 154, 128, 40, 132, 96, 175, 145, 123, 37, 130, 35, 181, 127, 157, 68, 161, 37, 51, 78, 179, 181, 143, 161, 80, 112, 120, 139, 5, 38, 78, 89, 42, 125, 93, 165, 131, 135, 138, 95, 26, 28, 74, 25, 139, 76, 48, 22, 188, 124, 5, 35, 52, 35, 156, 40, 91, 42, 147]),
  (denseTerms [66, 187, 130, 3, 0, 56, 78, 54, 172, 63, 140, 31, 74, 79, 138, 53, 142, 126, 104, 123, 190, 148, 146, 54, 8, 104, 148, 160, 131, 71, 100, 2, 24, 36, 119, 14, 90, 138, 188, 96, 151, 96, 186, 155, 109, 30, 34, 159, 41, 168, 36, 40, 163, 53, 21, 64, 74, 98, 114, 159, 26, 44, 36, 41, 42, 48, 156, 52, 10]),
  (denseTerms [49, 31, 27, 73, 161, 28, 156, 98, 22, 127, 134, 13, 105, 17, 120, 133, 179, 76, 129, 26, 173, 96, 178, 89, 185, 187, 105, 168, 66, 63, 19, 186, 50, 42, 26, 68, 48, 147, 114, 150, 61, 140, 144, 52, 150, 75, 92, 133, 97, 131, 11, 55, 82, 10, 53, 14, 6, 125, 94, 117, 178, 28, 48, 176, 136, 79, 130, 73, 64]),
  (denseTerms [140, 99, 105, 26, 104, 138, 36, 50, 41, 138, 182, 52, 33, 112, 25, 47, 111, 75, 106, 40, 55, 81, 126, 188, 64, 160, 80, 105, 95, 181, 140, 43, 86, 60, 78, 114, 167, 76, 51, 33, 161, 142, 82, 83, 80, 56, 81, 21, 97, 144, 162, 164, 98, 156, 89, 33, 6, 135, 64, 171, 105, 171, 116, 183, 156, 140, 145, 59, 14]),
  (denseTerms [121, 138, 6, 141, 30, 10, 183, 136, 98, 101, 62, 44, 169, 146, 156, 160, 55, 90, 107, 78, 20, 42, 181, 7, 95, 175, 56, 62, 86, 65, 166, 169, 66, 168, 31, 28, 41, 73, 186, 146, 57, 44, 39, 80, 85, 161, 16, 14, 125, 181, 90, 50, 36, 181, 161, 72, 155, 74, 131, 70, 5, 98, 173, 100, 157, 149, 89, 94, 161]),
  (denseTerms [171, 101, 7, 106, 172, 5, 34, 120, 74, 33, 14, 36, 13, 95, 9, 98, 165, 37, 117, 186, 57, 132, 164, 59, 175, 39, 56, 50, 104, 78, 133, 178, 4, 169, 23, 58, 5, 100, 5, 2, 81, 21, 55, 71, 158, 53, 36, 159, 71, 184, 112, 184, 39, 52, 68, 141, 183, 163, 68, 118, 61, 182, 12, 105, 21, 43, 168, 160, 60]),
  (denseTerms [35, 174, 64, 56, 183, 122, 19, 56, 4, 53, 170, 78, 55, 10, 23, 179, 173, 3, 151, 146, 57, 150, 75, 20, 80, 99, 148, 125, 76, 163, 169, 172, 110, 107, 161, 139, 173, 7, 165, 121, 8, 170, 44, 154, 103, 29, 53, 25, 175, 11, 164, 56, 13, 48, 5, 161, 34, 142, 11, 120, 14, 190, 158, 109, 44, 170, 169, 74, 80]),
  (denseTerms [116, 109, 77, 158, 166, 128, 148, 12, 52, 34, 83, 51, 135, 59, 74, 56, 46, 57, 91, 22, 124, 13, 139, 10, 128, 90, 17, 159, 166, 131, 130, 34, 95, 166, 188, 186, 24, 189, 87, 173, 118, 135, 140, 157, 11, 27, 73, 34, 19, 126, 153, 116, 81, 22, 132, 168, 3, 25, 36, 53, 37, 20, 123, 13, 33, 70, 151, 66, 2]),
  (denseTerms [160, 33, 12, 173, 128, 78, 32, 96, 113, 81, 144, 21, 126, 87, 113, 170, 7, 162, 38, 102, 77, 158, 10, 179, 79, 112, 48, 170, 136, 173, 121, 17, 9, 41, 23, 142, 45, 76, 78, 65, 150, 6, 84, 117, 161, 185, 142, 152, 113, 80, 130, 92, 7, 130, 165, 52, 25, 57, 32, 132, 170, 81, 10, 146, 111, 76, 108, 37, 143]),
  (denseTerms [125, 79, 43, 127, 171, 173, 86, 111, 15, 49, 141, 115, 157, 136, 111, 144, 175, 53, 20, 76, 134, 38, 75, 54, 24, 25, 148, 15, 76, 134, 34, 54, 133, 127, 53, 61, 118, 116, 72, 89, 24, 0, 77, 88, 58, 141, 54, 67, 29, 190, 159, 29, 63, 117, 97, 77, 133, 55, 17, 55, 174, 29, 119, 184, 150, 68, 74, 137, 182]),
  (denseTerms [141, 60, 154, 38, 178, 112, 145, 158, 188, 73, 47, 101, 99, 39, 29, 93, 57, 96, 39, 21, 30, 19, 35, 52, 101, 25, 172, 180, 114, 16, 148, 72, 110, 79, 115, 115, 23, 2, 173, 53, 137, 55, 44, 76, 98, 26, 17, 181, 31, 70, 77, 26, 12, 117, 56, 117, 59, 170, 156, 4, 99, 35, 155, 152, 129, 160, 155, 125, 187]),
  (denseTerms [116, 56, 148, 21, 185, 26, 77, 56, 99, 146, 25, 111, 101, 63, 138, 52, 53, 2, 29, 11, 33, 73, 140, 178, 90, 28, 147, 140, 56, 83, 77, 95, 100, 38, 112, 51, 94, 78, 9, 184, 4, 36, 124, 117, 190, 99, 164, 97, 178, 161, 68, 3, 20, 73, 99, 100, 11, 18, 71, 32, 183, 57, 6, 124, 153, 23, 107, 167, 81]),
  (denseTerms [156, 83, 147, 0, 23, 27, 135, 102, 36, 71, 2, 37, 186, 27, 125, 58, 36, 92, 163, 172, 107, 105, 126, 20, 16, 101, 176, 93, 177, 79, 40, 148, 40, 118, 59, 148, 77, 49, 32, 132, 116, 142, 158, 178, 65, 47, 104, 36, 133, 122, 41, 152, 45, 185, 167, 92, 147, 144, 132, 120, 154, 63, 47, 58, 119, 149, 155, 143, 79]),
  (denseTerms [187, 189, 67, 39, 137, 137, 153, 183, 103, 69, 19, 13, 172, 178, 157, 109, 124, 81, 59, 61, 156, 181, 133, 131, 9, 142, 131, 8, 95, 2, 25, 46, 137, 165, 99, 96, 122, 113, 6, 66, 140, 42, 147, 50, 152, 144, 39, 146, 162, 66, 40, 165, 153, 108, 160, 29, 158, 37, 150, 190, 123, 69, 148, 66, 121, 67, 27, 151, 31]),
  (denseTerms [126, 24, 32, 153, 117, 89, 12, 57, 74, 25, 46, 41, 117, 81, 23, 187, 111, 51, 168, 69, 167, 107, 64, 150, 185, 59, 112, 155, 78, 91, 144, 83, 189, 65, 95, 5, 53, 36, 15, 141, 171, 142, 83, 184, 112, 119, 50, 139, 13, 123, 151, 134, 85, 125, 115, 0, 143, 90, 3, 105, 69, 43, 28, 105, 52, 169, 100, 60, 166]),
  (denseTerms [154, 4, 77, 71, 102, 96, 61, 67, 144, 85, 129, 125, 83, 137, 139, 139, 171, 171, 179, 157, 59, 166, 81, 30, 108, 113, 37, 74, 156, 7, 13, 54, 79, 15, 79, 95, 112, 80, 174, 173, 140, 136, 2, 95, 42, 147, 154, 66, 150, 12, 139, 163, 127, 120, 79, 142, 108, 168, 22, 113, 120, 52, 21, 135, 188, 172, 96, 82, 43]),
  (denseTerms [14, 181, 36, 41, 47, 87, 160, 183, 123, 151, 26, 179, 80, 18, 45, 113, 171, 126, 158, 1, 162, 8, 166, 182, 136, 18, 18, 119, 86, 169, 123, 29, 35, 28, 131, 155, 115, 121, 25, 162, 124, 108, 60, 167, 30, 123, 78, 6, 44, 47, 158, 5, 113, 58, 155, 118, 16, 44, 189, 177, 28, 10, 35, 115, 151, 37, 39, 82, 43]),
  (denseTerms [156, 108, 63, 27, 63, 58, 24, 148, 88, 25, 33, 91, 33, 53, 24, 190, 116, 141, 124, 91, 85, 150, 113, 136, 92, 166, 64, 71, 53, 169, 42, 48, 142, 56, 146, 87, 173, 2, 138, 118, 40, 98, 8, 77, 136, 166, 138, 142, 159, 71, 42, 157, 141, 114, 36, 82, 27, 99, 80, 59, 120, 168, 5, 33, 7, 185, 107, 39, 113]),
  (denseTerms [55, 24, 53, 184, 35, 26, 94, 151, 39, 9, 65, 35, 24, 94, 123, 103, 48, 88, 84, 53, 165, 18, 84, 110, 104, 189, 96, 181, 187, 190, 81, 156, 128, 17, 105, 181, 25, 78, 48, 37, 84, 89, 55, 138, 39, 134, 161, 149, 85, 168, 84, 32, 59, 57, 130, 37, 82, 151, 90, 79, 189, 58, 137, 33, 189, 136, 116, 128, 35]),
  (denseTerms [16, 97, 138, 28, 4, 89, 158, 119, 173, 78, 10, 6, 111, 87, 40, 101, 38, 78, 149, 13, 183, 48, 25, 18, 59, 156, 59, 17, 175, 8, 56, 107, 33, 15, 160, 78, 92, 174, 174, 116, 30, 23, 20, 48, 85, 125, 69, 99, 154, 117, 34, 94, 35, 173, 75, 70, 40, 127, 54, 38, 5, 7, 174, 150, 148, 12, 39, 68, 47]),
  (denseTerms [171, 133, 119, 148, 107, 31, 6, 16, 60, 57, 105, 64, 164, 69, 114, 114, 38, 100, 20, 109, 62, 115, 189, 65, 125, 85, 7, 175, 0, 25, 166, 119, 61, 164, 49, 137, 57, 64, 28, 3, 161, 33, 126, 105, 74, 137, 115, 139, 40, 73, 75, 13, 94, 164, 87, 53, 107, 91, 13, 18, 132, 32, 14, 107, 43, 184, 63, 190, 132]),
  (denseTerms [7, 178, 76, 137, 189, 95, 46, 31, 36, 121, 155, 81, 139, 40, 77, 131, 155, 51, 187, 50, 5, 138, 152, 79, 170, 120, 94, 121, 92, 87, 106, 10, 122, 132, 28, 144, 69, 120, 76, 8, 122, 188, 31, 180, 182, 74, 171, 25, 51, 158, 134, 121, 111, 96, 61, 54, 148, 170, 120, 74, 148, 95, 46, 62, 104, 47, 12, 7, 36]),
  (denseTerms [186, 152, 5, 120, 75, 159, 187, 130, 5, 78, 121, 154, 24, 18, 142, 101, 129, 15, 39, 32, 188, 84, 64, 63, 161, 118, 178, 74, 27, 109, 145, 138, 76, 109, 103, 116, 85, 71, 4, 151, 161, 91, 133, 113, 64, 63, 174, 131, 69, 5, 126, 85, 38, 145, 121, 97, 134, 184, 162, 134, 48, 168, 13, 23, 85, 55, 20, 92, 43]),
  (denseTerms [83, 19, 130, 187, 77, 83, 61, 185, 66, 108, 114, 165, 159, 22, 21, 33, 155, 14, 85, 169, 6, 155, 114, 73, 115, 50, 190, 6, 73, 74, 113, 39, 129, 113, 142, 107, 36, 45, 29, 72, 31, 162, 86, 26, 98, 54, 51, 135, 110, 25, 182, 76, 41, 130, 173, 13, 87, 179, 4, 126, 82, 24, 116, 44, 16, 118, 147, 174, 189]),
  (denseTerms [80, 175, 81, 3, 29, 174, 71, 96, 82, 147, 20, 39, 43, 189, 152, 20, 69, 21, 41, 119, 50, 9, 108, 169, 15, 31, 80, 81, 101, 99, 98, 9, 39, 141, 37, 50, 157, 112, 109, 13, 176, 90, 98, 159, 110, 25, 141, 166, 149, 60, 52, 136, 12, 114, 69, 93, 144, 46, 139, 13, 93, 106, 69, 28, 149, 0, 187, 59, 147]),
  (denseTerms [173, 88, 76, 160, 61, 70, 86, 140, 157, 132, 37, 170, 97, 13, 130, 115, 8, 86, 161, 157, 4, 181, 45, 179, 22, 138, 118, 75, 22, 184, 85, 1, 95, 92, 113, 129, 154, 105, 4, 185, 156, 40, 118, 20, 122, 106, 30, 126, 159, 180, 55, 32, 128, 101, 85, 84, 49, 164, 141, 190, 170, 76, 117, 57, 53, 87, 92, 156, 46]),
  (denseTerms [101, 26, 84, 59, 159, 3, 163, 32, 39, 32, 173, 60, 6, 15, 139, 48, 179, 118, 57, 63, 156, 2, 157, 152, 181, 172, 158, 44, 48, 64, 100, 138, 32, 171, 143, 90, 163, 179, 79, 124, 89, 31, 12, 123, 4, 160, 82, 20, 106, 63, 67, 108, 98, 143, 163, 149, 16, 157, 17, 104, 15, 132, 3, 163, 43, 58, 101, 42, 172]),
  (denseTerms [54, 23, 22, 139, 120, 23, 100, 189, 117, 172, 45, 60, 171, 188, 45, 175, 129, 106, 163, 169, 3, 167, 112, 110, 67, 128, 8, 77, 101, 28, 72, 38, 154, 25, 169, 3, 3, 147, 95, 6, 190, 153, 153, 172, 73, 130, 131, 115, 152, 136, 78, 75, 114, 38, 74, 60, 154, 154, 136, 95, 87, 35, 47, 0, 129, 109, 73, 111, 94]),
  (denseTerms [87, 95, 135, 83, 105, 111, 74, 42, 169, 174, 166, 25, 93, 133, 30, 11, 190, 15, 131, 88, 87, 87, 130, 114, 75, 33, 34, 150, 135, 135, 176, 5, 102, 186, 170, 27, 0, 163, 166, 156, 26, 13, 190, 120, 131, 59, 51, 71, 8, 169, 61, 29, 103, 111, 41, 169, 44, 150, 118, 185, 158, 77, 169, 137, 174, 184, 15, 143, 61]),
  (denseTerms [102, 59, 160, 130, 189, 43, 34, 48, 53, 116, 159, 186, 89, 152, 101, 145, 134, 175, 27, 146, 109, 8, 73, 21, 46, 38, 131, 104, 9, 152, 62, 15, 124, 126, 127, 115, 79, 10, 104, 15, 116, 139, 18, 160, 149, 28, 148, 94, 132, 77, 96, 60, 174, 182, 170, 173, 114, 139, 109, 3, 182, 144, 154, 141, 187, 51, 124, 118, 57]),
  (denseTerms [119, 37, 134, 136, 107, 90, 45, 146, 46, 117, 42, 86, 154, 115, 48, 35, 128, 115, 121, 129, 123, 183, 57, 152, 40, 26, 138, 130, 169, 78, 131, 59, 118, 144, 76, 90, 99, 88, 57, 156, 63, 50, 179, 62, 24, 76, 91, 12, 115, 188, 32, 79, 94, 7, 167, 118, 54, 58, 106, 91, 29, 28, 3, 113, 25, 187, 47, 141, 82]),
  (denseTerms [35, 168, 162, 82, 95, 58, 181, 15, 70, 34, 75, 102, 176, 156, 98, 21, 71, 152, 77, 73, 59, 40, 132, 42, 40, 69, 10, 23, 96, 71, 10, 185, 53, 120, 139, 63, 178, 166, 54, 155, 83, 35, 93, 88, 8, 133, 18, 177, 83, 152, 125, 53, 51, 16, 8, 150, 20, 77, 48, 24, 142, 10, 172, 91, 50, 89, 169, 103, 120]),
  (denseTerms [97, 90, 25, 97, 166, 119, 23, 55, 9, 10, 155, 98, 4, 123, 149, 3, 109, 177, 35, 167, 154, 156, 139, 152, 106, 139, 93, 99, 75, 165, 137, 166, 59, 40, 109, 171, 38, 31, 19, 133, 150, 170, 97, 107, 100, 62, 163, 182, 28, 40, 94, 161, 128, 94, 153, 111, 115, 78, 50, 68, 144, 110, 126, 40, 168, 113, 173, 17, 85]),
  (denseTerms [19, 145, 165, 87, 81, 81, 17, 170, 41, 13, 140, 32, 37, 116, 45, 126, 125, 12, 80, 138, 153, 63, 58, 179, 170, 189, 178, 94, 126, 133, 46, 17, 100, 65, 10, 13, 52, 102, 59, 85, 22, 188, 168, 42, 87, 161, 146, 130, 50, 145, 143, 47, 95, 111, 155, 12, 13, 22, 43, 33, 10, 86, 1, 141, 31, 161, 173, 130, 154]),
  (denseTerms [132, 114, 156, 75, 159, 188, 3, 153, 68, 140, 129, 66, 39, 48, 23, 144, 54, 41, 105, 65, 185, 127, 138, 38, 52, 61, 127, 9, 174, 46, 130, 134, 177, 158, 82, 134, 79, 38, 54, 164, 93, 71, 140, 21, 180, 89, 95, 181, 49, 107, 71, 49, 115, 2, 122, 14, 82, 12, 113, 28, 180, 89, 101, 108, 19, 84, 9, 160, 36]),
  (denseTerms [18, 108, 185, 108, 118, 173, 165, 48, 173, 52, 60, 154, 171, 50, 103, 28, 77, 187, 17, 91, 97, 186, 27, 86, 84, 111, 28, 99, 93, 185, 94, 158, 143, 182, 144, 60, 107, 88, 74, 11, 21, 118, 23, 140, 177, 106, 112, 154, 85, 16, 125, 160, 41, 71, 134, 176, 67, 101, 53, 166, 120, 173, 175, 155, 12, 40, 17, 171, 56]),
  (denseTerms [185, 154, 70, 149, 153, 5, 75, 152, 44, 81, 25, 26, 30, 156, 96, 159, 103, 100, 134, 134, 150, 58, 159, 24, 139, 21, 97, 142, 70, 49, 115, 70, 129, 120, 178, 61, 71, 190, 120, 136, 181, 159, 164, 86, 141, 100, 114, 33, 167, 122, 51, 135, 86, 115, 149, 91, 0, 32, 135, 100, 52, 8, 75, 166, 3, 128, 104, 148, 94]),
  (denseTerms [177, 177, 150, 84, 6, 57, 26, 147, 118, 56, 103, 110, 169, 87, 127, 26, 63, 85, 1, 123, 96, 14, 22, 186, 29, 42, 52, 59, 58, 187, 35, 135, 25, 165, 170, 74, 44, 141, 10, 35, 111, 5, 109, 115, 100, 15, 168, 120, 1, 156, 139, 60, 105, 139, 131, 154, 77, 5, 17, 77, 41, 128, 100, 41, 56, 140, 145, 129, 176]),
  (denseTerms [128, 105, 154, 97, 62, 142, 138, 182, 95, 182, 119, 123, 48, 110, 62, 155, 63, 15, 113, 21, 115, 156, 130, 29, 122, 187, 162, 166, 57, 125, 122, 119, 100, 166, 113, 93, 135, 149, 67, 126, 100, 54, 75, 64, 169, 111, 174, 156, 186, 44, 9, 65, 122, 159, 168, 67, 78, 14, 74, 45, 154, 23, 70, 142, 17, 162, 69, 153, 138]),
  (denseTerms [18, 23, 153, 172, 23, 177, 149, 98, 114, 17, 3, 82, 71, 35, 175, 92, 14, 130, 32, 7, 131, 140, 158, 22, 36, 49, 39, 40, 125, 3, 34, 40, 78, 34, 133, 174, 68, 145, 21, 159, 148, 20, 19, 136, 189, 93, 119, 190, 113, 7, 86, 82, 143, 129, 169, 134, 34, 119, 151, 33, 27, 26, 181, 21, 101, 57, 63, 6, 174]),
  (denseTerms [133, 40, 37, 153, 146, 187, 144, 1, 183, 1, 154, 83, 31, 143, 174, 71, 107, 43, 13, 85, 26, 27, 86, 71, 9, 16, 87, 177, 41, 42, 57, 23, 153, 6, 128, 0, 96, 25, 135, 64, 42, 73, 74, 171, 187, 166, 113, 113, 166, 16, 77, 173, 32, 25, 51, 116, 175, 156, 24, 147, 141, 115, 64, 179, 29, 178, 110, 151, 97]),
  (denseTerms [79, 77, 16, 43, 124, 3, 145, 90, 56, 17, 46, 189, 94, 104, 44, 40, 137, 70, 62, 167, 3, 24, 32, 91, 140, 27, 159, 83, 188, 100, 54, 12, 151, 37, 112, 108, 120, 95, 119, 135, 171, 180, 132, 28, 102, 30, 138, 46, 150, 96, 33, 141, 59, 27, 170, 36, 25, 0, 107, 47, 101, 156, 38, 140, 43, 40, 96, 149, 128]),
  (denseTerms [134, 59, 140, 157, 154, 86, 49, 68, 30, 45, 9, 64, 162, 46, 27, 11, 81, 149, 183, 55, 34, 23, 142, 111, 173, 41, 120, 88, 110, 58, 93, 138, 5, 129, 88, 85, 41, 71, 110, 189, 8, 83, 31, 119, 74, 67, 98, 160, 120, 53, 10, 177, 48, 42, 116, 144, 129, 159, 1, 99, 186, 90, 103, 75, 5, 184, 133, 13, 171]),
  (denseTerms [152, 154, 86, 97, 96, 83, 160, 142, 105, 47, 18, 167, 172, 3, 23, 189, 155, 133, 12, 84, 143, 186, 153, 5, 141, 42, 149, 128, 92, 38, 154, 183, 168, 152, 120, 189, 125, 180, 13, 104, 155, 42, 31, 178, 176, 81, 48, 112, 23, 86, 141, 83, 142, 155, 27, 80, 188, 58, 35, 165, 131, 186, 61, 23, 168, 102, 93, 10, 124]),
  (denseTerms [168, 112, 29, 76, 111, 146, 120, 32, 38, 21, 148, 59, 98, 120, 10, 3, 114, 88, 121, 7, 24, 108, 149, 80, 38, 78, 58, 5, 150, 18, 72, 139, 121, 134, 185, 70, 68, 81, 63, 34, 142, 37, 45, 190, 13, 187, 46, 44, 170, 21, 105, 80, 52, 159, 28, 30, 148, 81, 24, 89, 96, 43, 63, 136, 140, 154, 101, 0, 112]),
  (denseTerms [185, 67, 169, 159, 16, 86, 135, 151, 188, 185, 21, 152, 71, 98, 115, 68, 70, 17, 77, 124, 68, 46, 56, 10, 86, 55, 98, 121, 23, 101, 7, 149, 186, 116, 3, 9, 63, 35, 122, 52, 111, 156, 31, 2, 36, 107, 148, 63, 151, 135, 118, 35, 188, 145, 89, 57, 59, 39, 80, 90, 5, 56, 14, 53, 79, 95, 76, 158, 3]),
  (denseTerms [122, 91, 171, 31, 32, 183, 33, 4, 63, 100, 27, 160, 100, 92, 11, 152, 33, 138, 34, 149, 103, 115, 147, 190, 88, 37, 7, 111, 150, 141, 10, 100, 180, 159, 157, 39, 51, 64, 56, 104, 178, 26, 22, 184, 117, 56, 162, 158, 39, 70, 60, 172, 78, 127, 1, 166, 178, 97, 74, 86, 173, 187, 156, 12, 26, 122, 142, 177, 101]),
  (denseTerms [130, 166, 67, 16, 88, 185, 14, 163, 74, 6, 80, 57, 129, 1, 122, 183, 155, 15, 45, 115, 71, 72, 163, 138, 179, 16, 128, 100, 74, 28, 85, 65, 179, 34, 131, 14, 127, 37, 154, 172, 104, 0, 63, 159, 64, 28, 171, 88, 45, 146, 5, 189, 104, 67, 16, 108, 22, 138, 133, 94, 50, 140, 67, 32, 155, 5, 66, 4, 1]),
  (denseTerms [165, 123, 156, 78, 121, 184, 83, 29, 45, 33, 94, 167, 136, 27, 13, 136, 74, 153, 188, 12, 182, 141, 177, 48, 179, 107, 54, 190, 98, 13, 54, 14, 158, 95, 53, 184, 5, 98, 65, 59, 6, 95, 31, 67, 94, 45, 138, 102, 16, 68, 89, 74, 164, 96, 25, 183, 150, 71, 172, 9, 40, 156, 59, 33, 149, 44, 0, 21, 24]),
  (denseTerms [40, 151, 185, 52, 158, 121, 56, 61, 14, 68, 0, 17, 18, 73, 144, 98, 89, 17, 186, 55, 161, 168, 66, 106, 133, 116, 11, 155, 152, 124, 54, 147, 51, 2, 57, 169, 138, 87, 63, 7, 119, 75, 98, 15, 141, 53, 76, 100, 41, 120, 178, 174, 135, 69, 101, 179, 124, 33, 34, 147, 122, 73, 27, 147, 84, 70, 10, 96, 40]),
  (denseTerms [117, 105, 177, 9, 26, 98, 58, 34, 64, 15, 154, 50, 158, 8, 168, 6, 32, 171, 15, 157, 84, 186, 68, 87, 72, 22, 181, 72, 21, 53, 6, 3, 139, 109, 155, 69, 1, 78, 93, 50, 22, 15, 99, 58, 141, 2, 113, 4, 18, 72, 6, 15, 43, 124, 151, 174, 74, 9, 7, 111, 105, 119, 81, 142, 109, 149, 180, 22, 19]),
  (denseTerms [107, 38, 108, 21, 178, 32, 119, 67, 152, 8, 177, 23, 150, 91, 110, 159, 86, 125, 103, 28, 41, 18, 7, 109, 47, 118, 18, 178, 65, 75, 9, 54, 133, 120, 35, 59, 53, 152, 46, 164, 186, 84, 7, 66, 182, 33, 75, 26, 2, 4, 169, 123, 48, 24, 129, 162, 149, 20, 19, 153, 72, 6, 58, 101, 66, 150, 95, 15, 165]),
  (denseTerms [173, 9, 52, 182, 77, 100, 142, 164, 78, 69, 188, 183, 58, 33, 37, 141, 176, 185, 102, 92, 24, 48, 97, 121, 24, 178, 22, 55, 164, 24, 17, 118, 92, 128, 140, 75, 16, 49, 161, 33, 73, 79, 11, 127, 56, 105, 153, 66, 86, 72, 150, 8, 64, 8, 151, 136, 177, 17, 83, 20, 32, 30, 130, 10, 133, 72, 38, 87, 131]),
  (denseTerms [12, 127, 129, 92, 88, 114, 109, 42, 95, 11, 139, 141, 92, 104, 15, 22, 36, 84, 131, 9, 10, 118, 54, 115, 66, 2, 35, 44, 103, 135, 165, 38, 158, 70, 34, 20, 2, 188, 10, 115, 110, 9, 146, 10, 159, 167, 171, 96, 38, 98, 65, 148, 173, 103, 3, 91, 49, 74, 47, 66, 48, 183, 9, 176, 49, 88, 64, 74, 106]),
  (denseTerms [80, 51, 37, 65, 153, 65, 129, 44, 47, 177, 32, 65, 174, 178, 47, 45, 138, 168, 24, 65, 72, 157, 3, 158, 19, 63, 11, 190, 122, 142, 47, 9, 158, 6, 144, 116, 106, 124, 43, 172, 12, 180, 147, 71, 67, 152, 88, 124, 15, 177, 37, 18, 12, 43, 44, 86, 115, 29, 74, 144, 150, 3, 97, 77, 128, 135, 117, 98, 34]),
  (denseTerms [189, 33, 47, 127, 22, 1, 12, 172, 106, 85, 94, 97, 31, 101, 39, 149, 1, 102, 128, 74, 47, 76, 93, 183, 141, 130, 45, 48, 29, 6, 43, 3, 76, 53, 120, 138, 58, 22, 80, 145, 143, 93, 1, 157, 167, 28, 116, 142, 180, 102, 76, 181, 173, 92, 48, 68, 75, 5, 127, 42, 34, 106, 14, 144, 32, 70, 92, 54, 150]),
  (denseTerms [115, 108, 63, 86, 16, 79, 98, 103, 126, 169, 149, 59, 91, 95, 169, 87, 151, 104, 92, 50, 187, 93, 122, 158, 170, 149, 127, 43, 137, 130, 137, 73, 167, 165, 145, 39, 54, 67, 76, 115, 174, 11, 188, 175, 3, 166, 50, 174, 173, 158, 39, 80, 98, 127, 104, 107, 128, 184, 142, 36, 23, 8, 20, 145, 43, 31, 116, 110, 82]),
  (denseTerms [162, 38, 5, 33, 63, 62, 130, 8, 148, 133, 169, 81, 179, 19, 169, 41, 108, 142, 78, 134, 83, 114, 99, 116, 133, 42, 156, 33, 37, 190, 41, 143, 88, 64, 34, 61, 164, 32, 108, 64, 104, 152, 44, 145, 0, 32, 129, 148, 44, 184, 73, 126, 41, 17, 5, 0, 61, 18, 149, 34, 113, 23, 142, 156, 0, 10, 90, 123, 175]),
  (denseTerms [12, 123, 120, 48, 50, 164, 133, 96, 51, 12, 34, 186, 38, 98, 131, 109, 2, 69, 77, 30, 65, 70, 8, 117, 140, 66, 176, 27, 51, 25, 174, 176, 123, 153, 99, 128, 165, 137, 13, 59, 122, 33, 155, 133, 161, 183, 129, 65, 129, 101, 10, 146, 169, 119, 38, 138, 181, 25, 137, 58, 15, 48, 43, 122, 137, 112, 41, 150, 97]),
  [(1, 1)]
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_1 : (AdjoinRoot.mk f X)^1 = AdjoinRoot.mk f (polyValue 191 [(1,1)]) := by
  rw [pow_one,poly_X]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_2 : (AdjoinRoot.mk f X)^2 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(1+1) = _
  rw [pow_add, xpow_1]
  exact checked_mul_residue 191 140 fTerms [(1,1)] [(1,1)] q (denseTerms [0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_4 : (AdjoinRoot.mk f X)^4 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(2+2) = _
  rw [pow_add, xpow_2]
  exact checked_mul_residue 191 140 fTerms (denseTerms [0, 0, 1]) (denseTerms [0, 0, 1]) q (denseTerms [0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_5 : (AdjoinRoot.mk f X)^5 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(4+1) = _
  rw [pow_add, xpow_4, xpow_1]
  exact checked_mul_residue 191 140 fTerms (denseTerms [0, 0, 0, 0, 1]) [(1,1)] q (denseTerms [0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_10 : (AdjoinRoot.mk f X)^10 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(5+5) = _
  rw [pow_add, xpow_5]
  exact checked_mul_residue 191 140 fTerms (denseTerms [0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_11 : (AdjoinRoot.mk f X)^11 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(10+1) = _
  rw [pow_add, xpow_10, xpow_1]
  exact checked_mul_residue 191 140 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) [(1,1)] q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_22 : (AdjoinRoot.mk f X)^22 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(11+11) = _
  rw [pow_add, xpow_11]
  exact checked_mul_residue 191 140 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_23 : (AdjoinRoot.mk f X)^23 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(22+1) = _
  rw [pow_add, xpow_22, xpow_1]
  exact checked_mul_residue 191 140 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) [(1,1)] q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_46 : (AdjoinRoot.mk f X)^46 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(23+23) = _
  rw [pow_add, xpow_23]
  exact checked_mul_residue 191 140 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_47 : (AdjoinRoot.mk f X)^47 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(46+1) = _
  rw [pow_add, xpow_46, xpow_1]
  exact checked_mul_residue 191 140 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) [(1,1)] q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_94 : (AdjoinRoot.mk f X)^94 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [123, 96, 185, 27, 3, 95, 181, 49, 8, 71, 40, 112, 158, 51, 23, 152, 83, 1, 31, 137, 139, 37, 190, 24, 21, 15, 111, 92, 164, 155, 148, 137, 37, 152, 61, 79, 106, 65, 117, 65, 184, 19, 51, 11, 106, 108, 141, 60, 84, 188, 70, 50, 186, 64, 65, 184, 11, 16, 33, 136, 129, 142, 172, 179, 141, 179, 159, 10, 62])) := by
  let q : Terms := (denseTerms [100, 18, 29, 163, 151, 141, 108, 38, 39, 164, 55, 73, 150, 75, 79, 129, 153, 189, 87, 130, 125, 59, 48, 96, 28, 1])
  change (AdjoinRoot.mk f X)^(47+47) = _
  rw [pow_add, xpow_47]
  exact checked_mul_residue 191 140 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [123, 96, 185, 27, 3, 95, 181, 49, 8, 71, 40, 112, 158, 51, 23, 152, 83, 1, 31, 137, 139, 37, 190, 24, 21, 15, 111, 92, 164, 155, 148, 137, 37, 152, 61, 79, 106, 65, 117, 65, 184, 19, 51, 11, 106, 108, 141, 60, 84, 188, 70, 50, 186, 64, 65, 184, 11, 16, 33, 136, 129, 142, 172, 179, 141, 179, 159, 10, 62]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_95 : (AdjoinRoot.mk f X)^95 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [103, 15, 15, 32, 24, 144, 32, 25, 181, 31, 108, 17, 124, 121, 29, 21, 180, 159, 115, 127, 57, 99, 173, 67, 175, 117, 21, 28, 188, 99, 115, 73, 102, 86, 185, 32, 157, 134, 44, 84, 88, 96, 43, 5, 2, 57, 112, 70, 10, 71, 162, 175, 36, 78, 172, 52, 186, 181, 61, 76, 2, 157, 94, 143, 30, 126, 40, 96, 27])) := by
  let q : Terms := [(0, 62)]
  change (AdjoinRoot.mk f X)^(94+1) = _
  rw [pow_add, xpow_94, xpow_1]
  exact checked_mul_residue 191 140 fTerms (denseTerms [123, 96, 185, 27, 3, 95, 181, 49, 8, 71, 40, 112, 158, 51, 23, 152, 83, 1, 31, 137, 139, 37, 190, 24, 21, 15, 111, 92, 164, 155, 148, 137, 37, 152, 61, 79, 106, 65, 117, 65, 184, 19, 51, 11, 106, 108, 141, 60, 84, 188, 70, 50, 186, 64, 65, 184, 11, 16, 33, 136, 129, 142, 172, 179, 141, 179, 159, 10, 62]) [(1,1)] q (denseTerms [103, 15, 15, 32, 24, 144, 32, 25, 181, 31, 108, 17, 124, 121, 29, 21, 180, 159, 115, 127, 57, 99, 173, 67, 175, 117, 21, 28, 188, 99, 115, 73, 102, 86, 185, 32, 157, 134, 44, 84, 88, 96, 43, 5, 2, 57, 112, 70, 10, 71, 162, 175, 36, 78, 172, 52, 186, 181, 61, 76, 2, 157, 94, 143, 30, 126, 40, 96, 27]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_190 : (AdjoinRoot.mk f X)^190 =
    AdjoinRoot.mk f (polyValue 191 (denseTerms [18, 65, 122, 8, 143, 35, 189, 173, 149, 125, 56, 129, 36, 106, 75, 33, 129, 159, 18, 176, 46, 143, 166, 81, 169, 64, 178, 125, 147, 77, 82, 153, 23, 1, 124, 23, 181, 29, 170, 38, 20, 163, 72, 156, 70, 85, 20, 141, 50, 79, 179, 136, 5, 76, 76, 9, 56, 17, 141, 171, 15, 157, 187, 95, 126, 147, 92, 90, 111])) := by
  let q : Terms := (denseTerms [104, 124, 70, 43, 22, 122, 159, 115, 107, 179, 9, 174, 109, 5, 120, 61, 41, 92, 118, 91, 84, 20, 167, 29, 49, 116, 37, 97, 137, 185, 189, 130, 145, 95, 136, 19, 64, 15, 140, 19, 180, 128, 99, 102, 101, 116, 126, 177, 180, 27, 40, 165, 41, 103, 99, 33, 21, 171, 111, 112, 150, 142, 22, 111, 56, 177, 2, 156])
  change (AdjoinRoot.mk f X)^(95+95) = _
  rw [pow_add, xpow_95]
  exact checked_mul_residue 191 140 fTerms (denseTerms [103, 15, 15, 32, 24, 144, 32, 25, 181, 31, 108, 17, 124, 121, 29, 21, 180, 159, 115, 127, 57, 99, 173, 67, 175, 117, 21, 28, 188, 99, 115, 73, 102, 86, 185, 32, 157, 134, 44, 84, 88, 96, 43, 5, 2, 57, 112, 70, 10, 71, 162, 175, 36, 78, 172, 52, 186, 181, 61, 76, 2, 157, 94, 143, 30, 126, 40, 96, 27]) (denseTerms [103, 15, 15, 32, 24, 144, 32, 25, 181, 31, 108, 17, 124, 121, 29, 21, 180, 159, 115, 127, 57, 99, 173, 67, 175, 117, 21, 28, 188, 99, 115, 73, 102, 86, 185, 32, 157, 134, 44, 84, 88, 96, 43, 5, 2, 57, 112, 70, 10, 71, 162, 175, 36, 78, 172, 52, 186, 181, 61, 76, 2, 157, 94, 143, 30, 126, 40, 96, 27]) q (denseTerms [18, 65, 122, 8, 143, 35, 189, 173, 149, 125, 56, 129, 36, 106, 75, 33, 129, 159, 18, 176, 46, 143, 166, 81, 169, 64, 178, 125, 147, 77, 82, 153, 23, 1, 124, 23, 181, 29, 170, 38, 20, 163, 72, 156, 70, 85, 20, 141, 50, 79, 179, 136, 5, 76, 76, 9, 56, 17, 141, 171, 15, 157, 187, 95, 126, 147, 92, 90, 111]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_191 : (AdjoinRoot.mk f X)^191 =
    AdjoinRoot.mk f (polyValue 191 firstTerms) := by
  let q : Terms := [(0, 111)]
  change (AdjoinRoot.mk f X)^(190+1) = _
  rw [pow_add, xpow_190, xpow_1]
  exact checked_mul_residue 191 140 fTerms (denseTerms [18, 65, 122, 8, 143, 35, 189, 173, 149, 125, 56, 129, 36, 106, 75, 33, 129, 159, 18, 176, 46, 143, 166, 81, 169, 64, 178, 125, 147, 77, 82, 153, 23, 1, 124, 23, 181, 29, 170, 38, 20, 163, 72, 156, 70, 85, 20, 141, 50, 79, 179, 136, 5, 76, 76, 9, 56, 17, 141, 171, 15, 157, 187, 95, 126, 147, 92, 90, 111]) [(1,1)] q firstTerms (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem first_eq : AdjoinRoot.mk f (X^191) = AdjoinRoot.mk f (polyValue 191 firstTerms) := by
  rw [map_pow]
  exact xpow_191

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_0 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^0 =
    AdjoinRoot.mk f (polyValue 191 bases[0]!) := by
  change _ = AdjoinRoot.mk f (polyValue 191 [(0,1)])
  simp only [pow_zero,poly_const,Nat.cast_one,map_one]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_1 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^1 =
    AdjoinRoot.mk f (polyValue 191 bases[1]!) := by
  change _ = AdjoinRoot.mk f (polyValue 191 firstTerms)
  rw [pow_one]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_2 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^2 =
    AdjoinRoot.mk f (polyValue 191 bases[2]!) := by
  let q : Terms := (denseTerms [6, 186, 186, 189, 78, 49, 140, 25, 3, 141, 14, 153, 57, 34, 188, 87, 125, 24, 178, 6, 74, 70, 99, 95, 50, 163, 49, 151, 179, 52, 84, 77, 16, 126, 24, 101, 34, 133, 29, 54, 181, 150, 118, 153, 82, 95, 81, 113, 49, 13, 96, 160, 44, 136, 178, 105, 174, 143, 158, 57, 112, 88, 48, 50, 103, 143, 68, 109])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(1+1) = _
  rw [pow_succ,basis_pow_1]
  exact checked_mul_residue 191 140 fTerms bases[1]! firstTerms q bases[2]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_3 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^3 =
    AdjoinRoot.mk f (polyValue 191 bases[3]!) := by
  let q : Terms := (denseTerms [137, 114, 125, 142, 98, 173, 94, 8, 0, 80, 30, 2, 28, 28, 158, 103, 49, 53, 19, 187, 65, 183, 85, 181, 109, 90, 152, 107, 84, 136, 182, 117, 179, 156, 117, 63, 80, 177, 125, 187, 76, 134, 164, 118, 22, 170, 131, 166, 102, 113, 127, 49, 149, 15, 121, 37, 95, 13, 27, 180, 74, 79, 42, 149, 48, 16, 128, 105])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(2+1) = _
  rw [pow_succ,basis_pow_2]
  exact checked_mul_residue 191 140 fTerms bases[2]! firstTerms q bases[3]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_4 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^4 =
    AdjoinRoot.mk f (polyValue 191 bases[4]!) := by
  let q : Terms := (denseTerms [63, 31, 54, 182, 70, 130, 114, 148, 50, 71, 75, 11, 176, 69, 130, 178, 145, 114, 98, 82, 28, 75, 125, 180, 151, 132, 22, 69, 108, 93, 16, 45, 87, 153, 145, 63, 144, 144, 73, 9, 76, 28, 132, 147, 124, 61, 1, 49, 42, 117, 187, 186, 92, 73, 52, 148, 97, 126, 127, 103, 147, 143, 99, 99, 87, 24, 78, 62])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(3+1) = _
  rw [pow_succ,basis_pow_3]
  exact checked_mul_residue 191 140 fTerms bases[3]! firstTerms q bases[4]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_5 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^5 =
    AdjoinRoot.mk f (polyValue 191 bases[5]!) := by
  let q : Terms := (denseTerms [90, 74, 136, 67, 145, 51, 31, 58, 7, 185, 134, 17, 100, 12, 148, 187, 6, 48, 119, 77, 77, 105, 45, 10, 20, 24, 173, 138, 32, 144, 105, 159, 31, 164, 27, 40, 104, 138, 117, 89, 131, 34, 142, 178, 184, 98, 94, 154, 63, 137, 10, 31, 168, 92, 7, 184, 132, 47, 8, 10, 153, 155, 53, 65, 169, 121, 33, 98])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(4+1) = _
  rw [pow_succ,basis_pow_4]
  exact checked_mul_residue 191 140 fTerms bases[4]! firstTerms q bases[5]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_6 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^6 =
    AdjoinRoot.mk f (polyValue 191 bases[6]!) := by
  let q : Terms := (denseTerms [116, 139, 55, 83, 33, 15, 81, 42, 182, 9, 103, 21, 162, 187, 185, 184, 141, 138, 117, 83, 101, 15, 8, 141, 15, 121, 183, 51, 158, 87, 66, 190, 73, 98, 134, 47, 39, 14, 111, 159, 32, 56, 3, 13, 116, 172, 60, 77, 90, 103, 8, 158, 3, 7, 117, 129, 53, 117, 139, 163, 13, 114, 126, 39, 153, 14, 81, 7])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(5+1) = _
  rw [pow_succ,basis_pow_5]
  exact checked_mul_residue 191 140 fTerms bases[5]! firstTerms q bases[6]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_7 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^7 =
    AdjoinRoot.mk f (polyValue 191 bases[7]!) := by
  let q : Terms := (denseTerms [114, 97, 146, 61, 152, 108, 11, 15, 47, 11, 39, 1, 85, 139, 152, 155, 147, 134, 65, 51, 96, 159, 77, 53, 117, 147, 140, 126, 104, 118, 103, 16, 133, 168, 98, 110, 129, 141, 111, 168, 121, 86, 125, 123, 161, 88, 117, 53, 138, 157, 158, 182, 180, 137, 141, 183, 74, 16, 2, 46, 96, 151, 54, 45, 143, 181, 133, 116])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(6+1) = _
  rw [pow_succ,basis_pow_6]
  exact checked_mul_residue 191 140 fTerms bases[6]! firstTerms q bases[7]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_8 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^8 =
    AdjoinRoot.mk f (polyValue 191 bases[8]!) := by
  let q : Terms := (denseTerms [146, 7, 46, 116, 124, 52, 65, 51, 38, 122, 46, 31, 2, 158, 98, 152, 108, 58, 183, 115, 59, 17, 24, 175, 12, 17, 20, 83, 168, 100, 180, 123, 32, 74, 171, 165, 46, 7, 80, 69, 49, 177, 42, 59, 76, 161, 131, 150, 67, 149, 69, 77, 176, 20, 68, 84, 66, 16, 178, 166, 120, 11, 7, 55, 5, 5, 4, 139])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(7+1) = _
  rw [pow_succ,basis_pow_7]
  exact checked_mul_residue 191 140 fTerms bases[7]! firstTerms q bases[8]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_9 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^9 =
    AdjoinRoot.mk f (polyValue 191 bases[9]!) := by
  let q : Terms := (denseTerms [40, 95, 79, 82, 144, 145, 81, 81, 166, 4, 71, 148, 167, 167, 106, 86, 23, 92, 107, 139, 172, 72, 181, 151, 152, 75, 1, 129, 125, 116, 60, 131, 76, 137, 100, 4, 29, 163, 50, 187, 84, 64, 7, 144, 34, 103, 43, 9, 155, 163, 171, 56, 90, 70, 26, 52, 122, 163, 145, 43, 163, 94, 161, 12, 176, 186, 77, 55])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(8+1) = _
  rw [pow_succ,basis_pow_8]
  exact checked_mul_residue 191 140 fTerms bases[8]! firstTerms q bases[9]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_10 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^10 =
    AdjoinRoot.mk f (polyValue 191 bases[10]!) := by
  let q : Terms := (denseTerms [150, 105, 141, 151, 105, 12, 149, 30, 98, 34, 85, 55, 153, 100, 145, 91, 37, 64, 75, 61, 14, 187, 154, 43, 10, 98, 158, 97, 169, 20, 150, 62, 144, 14, 174, 58, 181, 150, 66, 139, 10, 52, 154, 96, 185, 110, 123, 85, 146, 88, 42, 88, 64, 43, 148, 15, 154, 43, 75, 176, 152, 69, 28, 163, 4, 98, 50, 150])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(9+1) = _
  rw [pow_succ,basis_pow_9]
  exact checked_mul_residue 191 140 fTerms bases[9]! firstTerms q bases[10]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_11 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^11 =
    AdjoinRoot.mk f (polyValue 191 bases[11]!) := by
  let q : Terms := (denseTerms [6, 88, 125, 4, 130, 135, 76, 33, 104, 37, 52, 157, 45, 70, 107, 112, 28, 108, 145, 38, 88, 138, 93, 85, 134, 80, 140, 98, 5, 93, 128, 73, 139, 172, 92, 99, 147, 99, 90, 170, 0, 16, 159, 127, 126, 52, 98, 101, 51, 4, 39, 169, 109, 180, 28, 130, 42, 156, 45, 156, 25, 108, 175, 23, 52, 175, 117, 93])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(10+1) = _
  rw [pow_succ,basis_pow_10]
  exact checked_mul_residue 191 140 fTerms bases[10]! firstTerms q bases[11]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_12 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^12 =
    AdjoinRoot.mk f (polyValue 191 bases[12]!) := by
  let q : Terms := (denseTerms [89, 33, 120, 46, 97, 165, 113, 99, 104, 156, 29, 7, 157, 173, 96, 8, 139, 190, 175, 74, 142, 139, 129, 151, 106, 155, 106, 136, 150, 173, 131, 167, 153, 44, 58, 182, 123, 11, 139, 24, 185, 170, 7, 8, 186, 43, 77, 38, 11, 102, 79, 69, 124, 162, 95, 38, 156, 152, 105, 76, 186, 105, 154, 26, 143, 145, 65, 37])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(11+1) = _
  rw [pow_succ,basis_pow_11]
  exact checked_mul_residue 191 140 fTerms bases[11]! firstTerms q bases[12]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_13 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^13 =
    AdjoinRoot.mk f (polyValue 191 bases[13]!) := by
  let q : Terms := (denseTerms [35, 134, 130, 44, 29, 18, 68, 133, 118, 137, 99, 24, 24, 90, 34, 140, 166, 123, 175, 21, 98, 6, 0, 128, 107, 53, 157, 72, 91, 41, 62, 173, 1, 68, 51, 27, 180, 160, 111, 126, 159, 74, 136, 131, 99, 135, 36, 125, 179, 162, 25, 123, 161, 38, 163, 70, 62, 48, 52, 156, 86, 6, 15, 12, 22, 95, 81, 139])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(12+1) = _
  rw [pow_succ,basis_pow_12]
  exact checked_mul_residue 191 140 fTerms bases[12]! firstTerms q bases[13]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_14 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^14 =
    AdjoinRoot.mk f (polyValue 191 bases[14]!) := by
  let q : Terms := (denseTerms [48, 113, 152, 12, 109, 155, 150, 119, 53, 163, 101, 164, 154, 149, 74, 126, 190, 14, 167, 137, 6, 43, 126, 168, 22, 95, 71, 130, 73, 121, 53, 43, 81, 42, 88, 128, 36, 85, 115, 90, 146, 129, 139, 135, 40, 60, 138, 77, 14, 137, 50, 164, 117, 190, 56, 161, 25, 102, 165, 176, 87, 91, 94, 17, 23, 105, 146, 17])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(13+1) = _
  rw [pow_succ,basis_pow_13]
  exact checked_mul_residue 191 140 fTerms bases[13]! firstTerms q bases[14]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_15 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^15 =
    AdjoinRoot.mk f (polyValue 191 bases[15]!) := by
  let q : Terms := (denseTerms [155, 61, 98, 103, 40, 127, 91, 112, 23, 4, 173, 48, 162, 174, 85, 183, 39, 30, 143, 67, 116, 170, 23, 75, 28, 111, 170, 80, 169, 77, 9, 164, 31, 39, 102, 149, 103, 150, 80, 56, 36, 29, 32, 83, 135, 13, 144, 63, 77, 119, 4, 63, 63, 120, 84, 186, 31, 41, 101, 162, 41, 161, 153, 19, 9, 116, 131, 111])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(14+1) = _
  rw [pow_succ,basis_pow_14]
  exact checked_mul_residue 191 140 fTerms bases[14]! firstTerms q bases[15]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_16 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^16 =
    AdjoinRoot.mk f (polyValue 191 bases[16]!) := by
  let q : Terms := (denseTerms [186, 3, 170, 175, 126, 167, 124, 122, 68, 4, 11, 185, 61, 10, 92, 92, 108, 42, 38, 95, 52, 155, 74, 17, 142, 92, 105, 94, 125, 54, 142, 64, 185, 181, 12, 96, 21, 94, 20, 14, 177, 83, 91, 56, 39, 83, 97, 71, 48, 89, 92, 118, 121, 85, 179, 38, 164, 164, 178, 157, 24, 54, 2, 85, 120, 172, 23, 146])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(15+1) = _
  rw [pow_succ,basis_pow_15]
  exact checked_mul_residue 191 140 fTerms bases[15]! firstTerms q bases[16]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_17 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^17 =
    AdjoinRoot.mk f (polyValue 191 bases[17]!) := by
  let q : Terms := (denseTerms [76, 86, 0, 43, 2, 149, 107, 158, 173, 39, 19, 175, 15, 54, 188, 118, 66, 77, 123, 85, 100, 153, 106, 24, 68, 92, 122, 37, 13, 32, 22, 93, 17, 150, 1, 10, 190, 166, 151, 63, 117, 144, 62, 184, 14, 66, 181, 171, 66, 119, 89, 183, 80, 46, 4, 36, 154, 63, 156, 107, 31, 171, 189, 176, 24, 34, 16, 101])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(16+1) = _
  rw [pow_succ,basis_pow_16]
  exact checked_mul_residue 191 140 fTerms bases[16]! firstTerms q bases[17]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_18 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^18 =
    AdjoinRoot.mk f (polyValue 191 bases[18]!) := by
  let q : Terms := (denseTerms [10, 131, 44, 99, 103, 6, 98, 179, 82, 87, 159, 123, 161, 36, 172, 43, 79, 13, 8, 1, 25, 49, 113, 76, 149, 154, 46, 50, 78, 132, 52, 143, 173, 112, 170, 139, 156, 69, 63, 100, 169, 154, 133, 85, 109, 61, 81, 186, 105, 17, 122, 190, 174, 157, 149, 40, 160, 166, 143, 7, 81, 126, 97, 115, 183, 23, 178, 24])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(17+1) = _
  rw [pow_succ,basis_pow_17]
  exact checked_mul_residue 191 140 fTerms bases[17]! firstTerms q bases[18]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_19 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^19 =
    AdjoinRoot.mk f (polyValue 191 bases[19]!) := by
  let q : Terms := (denseTerms [76, 2, 152, 143, 61, 135, 139, 161, 15, 73, 118, 144, 64, 157, 83, 23, 181, 123, 134, 64, 128, 85, 85, 35, 159, 189, 182, 22, 145, 147, 46, 82, 60, 3, 105, 22, 44, 133, 61, 190, 137, 100, 171, 142, 138, 148, 1, 32, 150, 65, 120, 180, 166, 180, 42, 187, 12, 58, 181, 60, 13, 71, 188, 109, 126, 160, 133, 46])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(18+1) = _
  rw [pow_succ,basis_pow_18]
  exact checked_mul_residue 191 140 fTerms bases[18]! firstTerms q bases[19]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_20 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^20 =
    AdjoinRoot.mk f (polyValue 191 bases[20]!) := by
  let q : Terms := (denseTerms [141, 186, 145, 64, 126, 50, 86, 143, 147, 75, 40, 68, 3, 172, 126, 88, 8, 58, 126, 39, 29, 59, 180, 32, 1, 114, 163, 15, 28, 0, 94, 73, 53, 122, 74, 134, 115, 113, 168, 45, 174, 54, 162, 141, 156, 6, 90, 83, 91, 17, 121, 47, 85, 74, 21, 150, 97, 166, 99, 61, 152, 175, 117, 124, 46, 117, 53, 13])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(19+1) = _
  rw [pow_succ,basis_pow_19]
  exact checked_mul_residue 191 140 fTerms bases[19]! firstTerms q bases[20]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_21 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^21 =
    AdjoinRoot.mk f (polyValue 191 bases[21]!) := by
  let q : Terms := (denseTerms [44, 188, 130, 14, 184, 114, 154, 178, 168, 106, 70, 22, 133, 46, 62, 92, 119, 104, 34, 112, 5, 164, 3, 4, 151, 93, 57, 158, 145, 106, 76, 117, 147, 100, 56, 114, 187, 104, 104, 49, 176, 109, 163, 38, 93, 156, 55, 68, 74, 34, 37, 15, 115, 150, 95, 146, 90, 117, 24, 72, 179, 99, 104, 99, 58, 100, 126, 102])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(20+1) = _
  rw [pow_succ,basis_pow_20]
  exact checked_mul_residue 191 140 fTerms bases[20]! firstTerms q bases[21]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_22 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^22 =
    AdjoinRoot.mk f (polyValue 191 bases[22]!) := by
  let q : Terms := (denseTerms [177, 186, 108, 62, 43, 126, 70, 24, 184, 76, 0, 37, 136, 100, 121, 111, 185, 84, 37, 40, 157, 155, 145, 187, 20, 106, 172, 14, 119, 149, 7, 85, 15, 166, 178, 146, 73, 122, 7, 171, 70, 38, 63, 125, 124, 51, 45, 104, 190, 81, 60, 94, 190, 52, 50, 33, 176, 185, 111, 33, 18, 138, 18, 183, 0, 66, 45, 119])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(21+1) = _
  rw [pow_succ,basis_pow_21]
  exact checked_mul_residue 191 140 fTerms bases[21]! firstTerms q bases[22]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_23 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^23 =
    AdjoinRoot.mk f (polyValue 191 bases[23]!) := by
  let q : Terms := (denseTerms [173, 78, 169, 140, 4, 38, 34, 118, 96, 83, 28, 1, 49, 47, 152, 77, 112, 26, 27, 95, 25, 42, 169, 116, 100, 183, 17, 120, 186, 71, 118, 68, 95, 29, 31, 157, 112, 82, 129, 98, 66, 0, 34, 105, 67, 9, 69, 174, 5, 6, 120, 114, 120, 71, 27, 28, 128, 163, 33, 77, 24, 110, 127, 112, 68, 10, 37, 47])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(22+1) = _
  rw [pow_succ,basis_pow_22]
  exact checked_mul_residue 191 140 fTerms bases[22]! firstTerms q bases[23]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_24 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^24 =
    AdjoinRoot.mk f (polyValue 191 bases[24]!) := by
  let q : Terms := (denseTerms [83, 14, 120, 181, 29, 11, 18, 90, 188, 131, 31, 179, 1, 104, 177, 44, 89, 142, 66, 114, 27, 188, 190, 131, 5, 122, 21, 50, 25, 176, 112, 76, 135, 126, 111, 64, 6, 23, 70, 158, 27, 171, 113, 16, 171, 55, 173, 180, 7, 99, 156, 131, 85, 136, 130, 13, 150, 82, 13, 71, 5, 94, 129, 93, 83, 180, 152, 48])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(23+1) = _
  rw [pow_succ,basis_pow_23]
  exact checked_mul_residue 191 140 fTerms bases[23]! firstTerms q bases[24]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_25 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^25 =
    AdjoinRoot.mk f (polyValue 191 bases[25]!) := by
  let q : Terms := (denseTerms [8, 147, 36, 12, 64, 0, 15, 151, 105, 173, 160, 143, 181, 123, 189, 48, 8, 3, 64, 22, 8, 59, 102, 190, 92, 90, 110, 37, 38, 9, 112, 62, 40, 177, 17, 37, 152, 111, 48, 164, 124, 144, 184, 181, 58, 54, 63, 163, 50, 147, 134, 151, 170, 67, 4, 42, 34, 128, 170, 165, 170, 119, 144, 96, 89, 44, 44, 117])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(24+1) = _
  rw [pow_succ,basis_pow_24]
  exact checked_mul_residue 191 140 fTerms bases[24]! firstTerms q bases[25]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_26 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^26 =
    AdjoinRoot.mk f (polyValue 191 bases[26]!) := by
  let q : Terms := (denseTerms [50, 35, 82, 1, 79, 48, 173, 73, 46, 175, 105, 15, 103, 108, 179, 72, 115, 136, 134, 24, 172, 170, 135, 126, 39, 156, 168, 103, 147, 180, 58, 171, 37, 34, 108, 163, 103, 185, 133, 111, 16, 32, 183, 121, 55, 59, 33, 76, 115, 140, 8, 63, 140, 107, 125, 185, 44, 25, 169, 165, 75, 55, 68, 175, 69, 127, 157, 110])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(25+1) = _
  rw [pow_succ,basis_pow_25]
  exact checked_mul_residue 191 140 fTerms bases[25]! firstTerms q bases[26]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_27 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^27 =
    AdjoinRoot.mk f (polyValue 191 bases[27]!) := by
  let q : Terms := (denseTerms [23, 49, 32, 81, 16, 164, 50, 189, 14, 69, 146, 108, 63, 149, 146, 102, 173, 35, 164, 34, 150, 90, 186, 179, 27, 142, 34, 92, 26, 142, 172, 73, 156, 151, 75, 0, 101, 115, 144, 83, 77, 120, 130, 145, 104, 115, 127, 6, 154, 58, 108, 138, 143, 70, 112, 117, 127, 127, 108, 54, 93, 52, 42, 95, 158, 45, 70, 190])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(26+1) = _
  rw [pow_succ,basis_pow_26]
  exact checked_mul_residue 191 140 fTerms bases[26]! firstTerms q bases[27]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_28 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^28 =
    AdjoinRoot.mk f (polyValue 191 bases[28]!) := by
  let q : Terms := (denseTerms [135, 6, 43, 141, 125, 160, 74, 28, 61, 74, 116, 128, 119, 9, 45, 48, 5, 181, 159, 15, 152, 160, 51, 74, 48, 5, 30, 190, 161, 156, 104, 29, 59, 20, 152, 98, 76, 115, 172, 149, 184, 1, 158, 44, 143, 22, 189, 72, 9, 119, 135, 87, 37, 142, 188, 59, 78, 48, 156, 60, 11, 135, 118, 186, 8, 11, 113, 119])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(27+1) = _
  rw [pow_succ,basis_pow_27]
  exact checked_mul_residue 191 140 fTerms bases[27]! firstTerms q bases[28]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_29 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^29 =
    AdjoinRoot.mk f (polyValue 191 bases[29]!) := by
  let q : Terms := (denseTerms [164, 15, 164, 156, 148, 47, 87, 100, 95, 137, 11, 32, 79, 20, 145, 177, 100, 98, 78, 9, 65, 11, 134, 69, 27, 132, 135, 101, 54, 121, 25, 66, 111, 120, 177, 0, 27, 30, 154, 31, 106, 95, 182, 89, 53, 105, 45, 51, 77, 51, 99, 59, 3, 123, 185, 189, 109, 81, 84, 97, 169, 174, 88, 56, 130, 158, 163, 155])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(28+1) = _
  rw [pow_succ,basis_pow_28]
  exact checked_mul_residue 191 140 fTerms bases[28]! firstTerms q bases[29]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_30 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^30 =
    AdjoinRoot.mk f (polyValue 191 bases[30]!) := by
  let q : Terms := (denseTerms [100, 3, 95, 72, 86, 88, 160, 96, 69, 63, 120, 104, 125, 188, 88, 34, 125, 7, 49, 179, 22, 104, 75, 158, 126, 140, 111, 114, 48, 148, 180, 47, 142, 9, 167, 170, 185, 9, 142, 50, 28, 24, 106, 173, 106, 155, 45, 173, 182, 180, 108, 127, 183, 148, 45, 76, 63, 91, 189, 135, 87, 164, 91, 6, 163, 104, 158, 50])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(29+1) = _
  rw [pow_succ,basis_pow_29]
  exact checked_mul_residue 191 140 fTerms bases[29]! firstTerms q bases[30]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_31 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^31 =
    AdjoinRoot.mk f (polyValue 191 bases[31]!) := by
  let q : Terms := (denseTerms [150, 20, 105, 120, 107, 140, 140, 63, 24, 118, 163, 171, 10, 153, 154, 5, 52, 136, 114, 116, 26, 29, 108, 0, 158, 115, 150, 3, 130, 190, 85, 177, 1, 101, 163, 32, 123, 99, 29, 50, 39, 152, 68, 18, 66, 83, 105, 126, 45, 27, 6, 184, 59, 99, 10, 67, 179, 125, 113, 152, 95, 132, 9, 43, 61, 31, 79, 36])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(30+1) = _
  rw [pow_succ,basis_pow_30]
  exact checked_mul_residue 191 140 fTerms bases[30]! firstTerms q bases[31]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_32 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^32 =
    AdjoinRoot.mk f (polyValue 191 bases[32]!) := by
  let q : Terms := (denseTerms [2, 0, 75, 122, 180, 109, 36, 159, 137, 86, 101, 183, 121, 77, 143, 129, 120, 53, 90, 38, 47, 108, 2, 99, 3, 117, 29, 93, 0, 124, 147, 156, 4, 180, 119, 35, 47, 24, 10, 51, 29, 118, 153, 160, 89, 70, 161, 155, 53, 131, 187, 119, 98, 120, 27, 76, 86, 21, 173, 190, 125, 66, 109, 145, 21, 71, 27, 52])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(31+1) = _
  rw [pow_succ,basis_pow_31]
  exact checked_mul_residue 191 140 fTerms bases[31]! firstTerms q bases[32]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_33 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^33 =
    AdjoinRoot.mk f (polyValue 191 bases[33]!) := by
  let q : Terms := (denseTerms [138, 25, 59, 132, 50, 75, 113, 49, 45, 127, 181, 41, 90, 18, 44, 59, 162, 146, 4, 97, 96, 128, 138, 69, 145, 89, 72, 29, 170, 22, 68, 108, 187, 7, 181, 103, 147, 120, 130, 164, 35, 86, 135, 170, 165, 188, 155, 77, 8, 178, 27, 180, 60, 117, 164, 94, 182, 175, 11, 144, 166, 159, 54, 22, 98, 47, 51, 25])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(32+1) = _
  rw [pow_succ,basis_pow_32]
  exact checked_mul_residue 191 140 fTerms bases[32]! firstTerms q bases[33]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_34 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^34 =
    AdjoinRoot.mk f (polyValue 191 bases[34]!) := by
  let q : Terms := (denseTerms [58, 153, 181, 105, 48, 176, 142, 16, 13, 153, 101, 182, 178, 15, 85, 61, 149, 57, 122, 109, 22, 3, 56, 153, 126, 11, 88, 167, 178, 163, 167, 136, 178, 81, 61, 66, 146, 52, 68, 70, 105, 156, 131, 140, 3, 177, 177, 50, 90, 107, 142, 141, 59, 159, 121, 55, 5, 165, 76, 79, 119, 21, 90, 4, 53, 11, 105, 47])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(33+1) = _
  rw [pow_succ,basis_pow_33]
  exact checked_mul_residue 191 140 fTerms bases[33]! firstTerms q bases[34]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_35 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^35 =
    AdjoinRoot.mk f (polyValue 191 bases[35]!) := by
  let q : Terms := (denseTerms [170, 17, 155, 122, 72, 182, 56, 6, 104, 60, 28, 71, 150, 94, 0, 7, 33, 171, 70, 24, 102, 81, 88, 36, 59, 42, 52, 3, 14, 106, 170, 171, 103, 71, 38, 190, 184, 116, 134, 30, 34, 163, 14, 53, 21, 73, 139, 24, 136, 17, 155, 25, 45, 153, 106, 38, 153, 150, 26, 133, 67, 151, 123, 136, 16, 188, 116, 177])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(34+1) = _
  rw [pow_succ,basis_pow_34]
  exact checked_mul_residue 191 140 fTerms bases[34]! firstTerms q bases[35]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_36 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^36 =
    AdjoinRoot.mk f (polyValue 191 bases[36]!) := by
  let q : Terms := (denseTerms [54, 48, 56, 81, 82, 75, 115, 37, 19, 33, 66, 10, 72, 26, 42, 108, 12, 125, 25, 72, 86, 177, 10, 61, 111, 8, 28, 27, 81, 144, 171, 175, 80, 32, 26, 106, 105, 71, 76, 66, 39, 13, 155, 96, 28, 167, 4, 2, 166, 26, 124, 10, 35, 186, 101, 136, 36, 186, 166, 167, 104, 167, 86, 28, 121, 13, 54, 188])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(35+1) = _
  rw [pow_succ,basis_pow_35]
  exact checked_mul_residue 191 140 fTerms bases[35]! firstTerms q bases[36]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_37 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^37 =
    AdjoinRoot.mk f (polyValue 191 bases[37]!) := by
  let q : Terms := (denseTerms [122, 70, 51, 50, 133, 105, 155, 2, 16, 71, 104, 97, 162, 154, 170, 167, 52, 3, 138, 76, 18, 144, 176, 158, 10, 115, 62, 172, 28, 162, 67, 137, 56, 177, 109, 3, 141, 179, 147, 102, 138, 65, 29, 155, 156, 48, 82, 5, 8, 134, 62, 63, 87, 90, 44, 189, 14, 115, 143, 18, 87, 13, 121, 61, 187, 25, 71, 171])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(36+1) = _
  rw [pow_succ,basis_pow_36]
  exact checked_mul_residue 191 140 fTerms bases[36]! firstTerms q bases[37]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_38 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^38 =
    AdjoinRoot.mk f (polyValue 191 bases[38]!) := by
  let q : Terms := (denseTerms [72, 128, 169, 180, 133, 137, 156, 154, 171, 107, 100, 189, 68, 187, 80, 161, 10, 10, 89, 54, 112, 126, 150, 35, 125, 92, 156, 5, 1, 47, 128, 9, 167, 135, 36, 98, 8, 134, 123, 81, 30, 151, 182, 6, 110, 34, 103, 116, 31, 182, 82, 102, 121, 180, 170, 176, 11, 139, 123, 42, 179, 69, 112, 21, 22, 14, 39, 138])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(37+1) = _
  rw [pow_succ,basis_pow_37]
  exact checked_mul_residue 191 140 fTerms bases[37]! firstTerms q bases[38]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_39 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^39 =
    AdjoinRoot.mk f (polyValue 191 bases[39]!) := by
  let q : Terms := (denseTerms [113, 170, 140, 73, 85, 137, 40, 97, 66, 51, 11, 177, 90, 168, 116, 103, 67, 112, 144, 98, 0, 50, 54, 35, 98, 75, 143, 22, 51, 56, 132, 94, 163, 137, 4, 177, 184, 180, 168, 73, 130, 88, 123, 151, 176, 156, 133, 17, 0, 178, 99, 42, 84, 84, 175, 16, 117, 77, 158, 164, 56, 102, 127, 107, 115, 137, 150, 9])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(38+1) = _
  rw [pow_succ,basis_pow_38]
  exact checked_mul_residue 191 140 fTerms bases[38]! firstTerms q bases[39]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_40 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^40 =
    AdjoinRoot.mk f (polyValue 191 bases[40]!) := by
  let q : Terms := (denseTerms [166, 74, 41, 138, 73, 35, 150, 22, 16, 37, 170, 105, 119, 107, 157, 113, 45, 160, 52, 173, 18, 14, 136, 147, 28, 98, 86, 83, 122, 168, 1, 39, 136, 23, 99, 24, 38, 115, 157, 26, 54, 58, 92, 41, 122, 69, 9, 160, 151, 132, 20, 5, 148, 72, 174, 47, 74, 116, 98, 190, 69, 164, 81, 6, 114, 46, 183, 16])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(39+1) = _
  rw [pow_succ,basis_pow_39]
  exact checked_mul_residue 191 140 fTerms bases[39]! firstTerms q bases[40]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_41 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^41 =
    AdjoinRoot.mk f (polyValue 191 bases[41]!) := by
  let q : Terms := (denseTerms [179, 48, 54, 2, 163, 190, 70, 11, 5, 0, 20, 52, 124, 171, 87, 72, 50, 15, 63, 137, 150, 184, 39, 147, 153, 33, 170, 143, 176, 187, 100, 190, 3, 65, 117, 1, 54, 134, 69, 54, 41, 11, 15, 127, 134, 166, 50, 143, 164, 66, 181, 57, 105, 102, 99, 176, 133, 110, 111, 50, 158, 179, 125, 63, 74, 22, 96, 161])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(40+1) = _
  rw [pow_succ,basis_pow_40]
  exact checked_mul_residue 191 140 fTerms bases[40]! firstTerms q bases[41]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_42 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^42 =
    AdjoinRoot.mk f (polyValue 191 bases[42]!) := by
  let q : Terms := (denseTerms [155, 37, 115, 87, 77, 188, 17, 126, 166, 102, 174, 186, 107, 8, 134, 52, 63, 77, 52, 168, 12, 126, 32, 51, 33, 18, 176, 140, 166, 71, 36, 18, 109, 149, 89, 83, 18, 187, 123, 77, 115, 111, 179, 27, 110, 56, 17, 94, 117, 43, 22, 13, 107, 146, 6, 182, 4, 35, 32, 35, 133, 91, 178, 176, 189, 171, 63, 172])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(41+1) = _
  rw [pow_succ,basis_pow_41]
  exact checked_mul_residue 191 140 fTerms bases[41]! firstTerms q bases[42]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_43 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^43 =
    AdjoinRoot.mk f (polyValue 191 bases[43]!) := by
  let q : Terms := (denseTerms [50, 125, 89, 43, 45, 114, 118, 177, 14, 119, 95, 123, 122, 175, 17, 86, 152, 160, 55, 107, 88, 138, 126, 34, 173, 170, 129, 114, 47, 167, 86, 46, 43, 146, 125, 47, 8, 92, 24, 184, 91, 117, 71, 68, 35, 67, 4, 19, 171, 18, 95, 2, 116, 109, 3, 92, 176, 15, 2, 102, 61, 114, 110, 170, 32, 137, 112, 23])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(42+1) = _
  rw [pow_succ,basis_pow_42]
  exact checked_mul_residue 191 140 fTerms bases[42]! firstTerms q bases[43]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_44 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^44 =
    AdjoinRoot.mk f (polyValue 191 bases[44]!) := by
  let q : Terms := (denseTerms [126, 170, 21, 132, 96, 88, 178, 66, 44, 38, 125, 119, 99, 75, 9, 118, 28, 39, 145, 137, 111, 73, 81, 103, 35, 31, 61, 73, 99, 80, 89, 95, 113, 30, 110, 156, 64, 38, 75, 98, 50, 175, 45, 103, 145, 131, 145, 190, 176, 50, 116, 121, 94, 55, 75, 125, 136, 72, 2, 62, 47, 138, 183, 187, 56, 154, 162, 18])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(43+1) = _
  rw [pow_succ,basis_pow_43]
  exact checked_mul_residue 191 140 fTerms bases[43]! firstTerms q bases[44]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_45 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^45 =
    AdjoinRoot.mk f (polyValue 191 bases[45]!) := by
  let q : Terms := (denseTerms [173, 170, 48, 21, 85, 160, 129, 107, 115, 17, 180, 46, 97, 11, 105, 30, 70, 189, 45, 63, 24, 142, 136, 178, 105, 38, 113, 55, 159, 162, 84, 16, 180, 93, 2, 128, 169, 159, 141, 47, 124, 38, 118, 20, 4, 119, 68, 120, 38, 46, 136, 120, 69, 31, 0, 171, 19, 134, 182, 138, 4, 184, 56, 69, 39, 24, 112, 47])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(44+1) = _
  rw [pow_succ,basis_pow_44]
  exact checked_mul_residue 191 140 fTerms bases[44]! firstTerms q bases[45]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_46 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^46 =
    AdjoinRoot.mk f (polyValue 191 bases[46]!) := by
  let q : Terms := (denseTerms [135, 169, 114, 104, 19, 79, 145, 148, 46, 77, 12, 122, 78, 147, 78, 48, 12, 160, 35, 60, 115, 158, 189, 67, 76, 170, 75, 160, 48, 172, 53, 159, 148, 19, 25, 22, 160, 61, 64, 138, 112, 144, 95, 33, 158, 58, 120, 10, 110, 112, 120, 49, 129, 161, 138, 81, 175, 61, 170, 56, 157, 57, 24, 76, 39, 177, 144, 22])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(45+1) = _
  rw [pow_succ,basis_pow_45]
  exact checked_mul_residue 191 140 fTerms bases[45]! firstTerms q bases[46]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_47 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^47 =
    AdjoinRoot.mk f (polyValue 191 bases[47]!) := by
  let q : Terms := (denseTerms [1, 31, 170, 62, 115, 111, 66, 28, 154, 124, 132, 6, 161, 136, 0, 15, 81, 115, 80, 178, 131, 160, 6, 96, 11, 106, 138, 72, 40, 101, 43, 135, 0, 5, 37, 126, 129, 109, 0, 54, 130, 17, 35, 37, 149, 134, 134, 163, 90, 122, 122, 168, 107, 22, 156, 41, 154, 94, 120, 50, 60, 48, 49, 177, 103, 7, 130, 189])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(46+1) = _
  rw [pow_succ,basis_pow_46]
  exact checked_mul_residue 191 140 fTerms bases[46]! firstTerms q bases[47]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_48 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^48 =
    AdjoinRoot.mk f (polyValue 191 bases[48]!) := by
  let q : Terms := (denseTerms [125, 70, 112, 122, 110, 7, 66, 156, 73, 95, 27, 97, 61, 55, 11, 0, 169, 72, 24, 113, 84, 92, 109, 148, 1, 27, 78, 79, 108, 151, 69, 94, 19, 147, 35, 6, 175, 120, 113, 66, 148, 23, 40, 30, 166, 114, 176, 41, 35, 15, 146, 183, 141, 43, 71, 130, 113, 60, 185, 40, 152, 32, 25, 70, 25, 87, 71, 25])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(47+1) = _
  rw [pow_succ,basis_pow_47]
  exact checked_mul_residue 191 140 fTerms bases[47]! firstTerms q bases[48]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_49 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^49 =
    AdjoinRoot.mk f (polyValue 191 bases[49]!) := by
  let q : Terms := (denseTerms [4, 169, 168, 65, 63, 86, 117, 39, 120, 100, 162, 135, 105, 35, 69, 51, 50, 183, 81, 77, 67, 93, 187, 59, 86, 7, 18, 125, 85, 112, 165, 37, 149, 50, 4, 7, 107, 47, 54, 64, 61, 23, 169, 188, 145, 150, 31, 183, 30, 34, 156, 143, 48, 106, 119, 168, 186, 167, 148, 107, 143, 36, 94, 71, 126, 52, 23, 21])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(48+1) = _
  rw [pow_succ,basis_pow_48]
  exact checked_mul_residue 191 140 fTerms bases[48]! firstTerms q bases[49]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_50 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^50 =
    AdjoinRoot.mk f (polyValue 191 bases[50]!) := by
  let q : Terms := (denseTerms [129, 2, 110, 189, 47, 61, 141, 109, 112, 10, 45, 181, 135, 166, 3, 181, 64, 187, 30, 158, 73, 65, 133, 85, 174, 147, 152, 134, 100, 185, 38, 30, 7, 111, 85, 119, 64, 171, 83, 150, 23, 20, 169, 154, 165, 182, 118, 141, 85, 109, 132, 142, 68, 183, 73, 127, 168, 78, 83, 6, 134, 129, 44, 190, 160, 31, 111, 16])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(49+1) = _
  rw [pow_succ,basis_pow_49]
  exact checked_mul_residue 191 140 fTerms bases[49]! firstTerms q bases[50]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_51 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^51 =
    AdjoinRoot.mk f (polyValue 191 bases[51]!) := by
  let q : Terms := (denseTerms [45, 110, 171, 126, 187, 162, 150, 36, 184, 86, 92, 138, 33, 64, 138, 120, 126, 177, 49, 176, 11, 146, 159, 0, 42, 45, 183, 52, 104, 12, 153, 135, 16, 93, 4, 152, 90, 40, 62, 66, 40, 91, 64, 86, 21, 12, 0, 63, 76, 181, 132, 21, 187, 146, 56, 173, 78, 34, 155, 2, 77, 46, 92, 153, 89, 143, 165, 124])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(50+1) = _
  rw [pow_succ,basis_pow_50]
  exact checked_mul_residue 191 140 fTerms bases[50]! firstTerms q bases[51]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_52 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^52 =
    AdjoinRoot.mk f (polyValue 191 bases[52]!) := by
  let q : Terms := (denseTerms [90, 3, 30, 59, 18, 33, 80, 26, 54, 65, 33, 120, 128, 9, 27, 67, 83, 86, 96, 124, 5, 57, 64, 45, 50, 9, 168, 184, 147, 123, 49, 181, 13, 178, 27, 102, 110, 14, 0, 83, 88, 91, 9, 36, 34, 90, 41, 92, 6, 122, 65, 157, 88, 32, 185, 190, 184, 120, 24, 152, 144, 51, 120, 137, 34, 190, 123, 133])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(51+1) = _
  rw [pow_succ,basis_pow_51]
  exact checked_mul_residue 191 140 fTerms bases[51]! firstTerms q bases[52]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_53 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^53 =
    AdjoinRoot.mk f (polyValue 191 bases[53]!) := by
  let q : Terms := (denseTerms [117, 27, 181, 66, 80, 58, 132, 76, 108, 80, 85, 2, 182, 87, 28, 85, 94, 181, 125, 129, 136, 157, 130, 3, 26, 30, 164, 3, 101, 153, 60, 51, 13, 122, 100, 104, 189, 38, 75, 101, 139, 91, 78, 39, 157, 28, 186, 159, 39, 88, 149, 181, 82, 131, 136, 63, 187, 186, 0, 68, 188, 86, 111, 89, 72, 25, 189, 117])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(52+1) = _
  rw [pow_succ,basis_pow_52]
  exact checked_mul_residue 191 140 fTerms bases[52]! firstTerms q bases[53]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_54 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^54 =
    AdjoinRoot.mk f (polyValue 191 bases[54]!) := by
  let q : Terms := (denseTerms [29, 35, 70, 111, 106, 156, 114, 63, 154, 73, 51, 18, 148, 134, 12, 95, 128, 90, 160, 21, 77, 92, 71, 139, 76, 113, 19, 74, 160, 74, 9, 53, 47, 128, 70, 109, 122, 119, 109, 181, 189, 61, 78, 6, 153, 73, 84, 117, 147, 37, 129, 171, 126, 146, 82, 69, 110, 162, 71, 167, 161, 133, 157, 155, 2, 116, 74, 186])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(53+1) = _
  rw [pow_succ,basis_pow_53]
  exact checked_mul_residue 191 140 fTerms bases[53]! firstTerms q bases[54]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_55 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^55 =
    AdjoinRoot.mk f (polyValue 191 bases[55]!) := by
  let q : Terms := (denseTerms [85, 152, 33, 0, 7, 92, 169, 110, 133, 89, 174, 64, 104, 122, 159, 27, 86, 49, 33, 174, 185, 141, 188, 130, 183, 174, 79, 58, 150, 190, 132, 158, 35, 13, 171, 49, 35, 124, 95, 175, 135, 0, 64, 40, 19, 76, 175, 166, 26, 37, 84, 40, 34, 173, 3, 42, 110, 178, 100, 154, 155, 83, 155, 12, 54, 73, 19, 129])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(54+1) = _
  rw [pow_succ,basis_pow_54]
  exact checked_mul_residue 191 140 fTerms bases[54]! firstTerms q bases[55]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_56 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^56 =
    AdjoinRoot.mk f (polyValue 191 bases[56]!) := by
  let q : Terms := (denseTerms [101, 160, 97, 64, 145, 178, 150, 10, 25, 23, 26, 158, 153, 42, 119, 43, 117, 127, 176, 74, 123, 25, 139, 17, 106, 127, 169, 169, 120, 128, 145, 185, 73, 172, 124, 176, 63, 93, 107, 170, 91, 4, 89, 181, 114, 80, 186, 113, 156, 115, 139, 139, 131, 156, 72, 83, 67, 111, 128, 180, 58, 151, 93, 46, 63, 149, 114, 101])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(55+1) = _
  rw [pow_succ,basis_pow_55]
  exact checked_mul_residue 191 140 fTerms bases[55]! firstTerms q bases[56]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_57 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^57 =
    AdjoinRoot.mk f (polyValue 191 bases[57]!) := by
  let q : Terms := (denseTerms [18, 74, 2, 111, 78, 179, 103, 16, 123, 105, 146, 56, 98, 185, 62, 36, 63, 151, 43, 161, 53, 17, 9, 6, 11, 26, 114, 115, 163, 100, 54, 166, 36, 55, 25, 31, 138, 36, 37, 113, 154, 164, 173, 48, 121, 137, 21, 7, 101, 173, 166, 8, 166, 58, 103, 47, 179, 74, 84, 130, 18, 23, 174, 188, 56, 113, 44, 116])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(56+1) = _
  rw [pow_succ,basis_pow_56]
  exact checked_mul_residue 191 140 fTerms bases[56]! firstTerms q bases[57]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_58 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^58 =
    AdjoinRoot.mk f (polyValue 191 bases[58]!) := by
  let q : Terms := (denseTerms [124, 146, 64, 161, 100, 56, 70, 33, 117, 86, 23, 100, 146, 145, 89, 18, 180, 175, 182, 183, 78, 179, 7, 71, 110, 35, 84, 178, 117, 174, 6, 163, 161, 92, 133, 2, 185, 57, 123, 71, 66, 38, 172, 105, 111, 147, 125, 94, 140, 96, 57, 151, 36, 70, 48, 50, 72, 54, 139, 54, 188, 15, 179, 178, 152, 131, 158, 97])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(57+1) = _
  rw [pow_succ,basis_pow_57]
  exact checked_mul_residue 191 140 fTerms bases[57]! firstTerms q bases[58]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_59 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^59 =
    AdjoinRoot.mk f (polyValue 191 bases[59]!) := by
  let q : Terms := (denseTerms [143, 121, 174, 42, 63, 143, 165, 82, 59, 121, 34, 96, 38, 8, 8, 171, 44, 124, 161, 47, 136, 72, 51, 173, 6, 85, 64, 176, 146, 157, 174, 73, 163, 65, 4, 74, 181, 128, 15, 168, 189, 131, 40, 134, 29, 30, 156, 2, 160, 13, 120, 28, 53, 157, 5, 78, 2, 152, 150, 18, 1, 114, 87, 184, 38, 106, 171, 10])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(58+1) = _
  rw [pow_succ,basis_pow_58]
  exact checked_mul_residue 191 140 fTerms bases[58]! firstTerms q bases[59]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_60 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^60 =
    AdjoinRoot.mk f (polyValue 191 bases[60]!) := by
  let q : Terms := (denseTerms [173, 139, 72, 30, 120, 152, 187, 118, 175, 39, 13, 109, 60, 60, 75, 171, 120, 120, 151, 112, 135, 23, 4, 91, 127, 4, 34, 121, 147, 185, 58, 159, 125, 21, 59, 45, 185, 43, 78, 186, 132, 53, 99, 80, 168, 135, 149, 49, 140, 86, 127, 48, 88, 168, 110, 157, 76, 185, 75, 103, 27, 171, 170, 124, 102, 116, 86, 22])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(59+1) = _
  rw [pow_succ,basis_pow_59]
  exact checked_mul_residue 191 140 fTerms bases[59]! firstTerms q bases[60]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_61 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^61 =
    AdjoinRoot.mk f (polyValue 191 bases[61]!) := by
  let q : Terms := (denseTerms [141, 185, 153, 170, 103, 38, 79, 80, 137, 32, 109, 98, 45, 104, 168, 37, 81, 157, 45, 134, 112, 80, 93, 2, 154, 74, 57, 60, 20, 39, 83, 66, 101, 121, 21, 42, 112, 154, 109, 89, 56, 38, 141, 82, 37, 181, 158, 186, 69, 137, 4, 176, 35, 125, 122, 86, 173, 149, 58, 56, 38, 1, 186, 172, 84, 139, 168, 71])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(60+1) = _
  rw [pow_succ,basis_pow_60]
  exact checked_mul_residue 191 140 fTerms bases[60]! firstTerms q bases[61]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_62 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^62 =
    AdjoinRoot.mk f (polyValue 191 bases[62]!) := by
  let q : Terms := (denseTerms [27, 23, 183, 8, 59, 22, 179, 169, 123, 7, 185, 70, 34, 181, 101, 92, 173, 54, 153, 71, 173, 28, 157, 68, 136, 57, 45, 52, 83, 19, 169, 137, 186, 136, 83, 142, 48, 79, 24, 153, 139, 80, 165, 71, 102, 118, 140, 133, 91, 148, 106, 189, 126, 0, 28, 35, 89, 50, 31, 53, 187, 153, 131, 28, 80, 180, 67, 2])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(61+1) = _
  rw [pow_succ,basis_pow_61]
  exact checked_mul_residue 191 140 fTerms bases[61]! firstTerms q bases[62]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_63 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^63 =
    AdjoinRoot.mk f (polyValue 191 bases[63]!) := by
  let q : Terms := (denseTerms [22, 72, 67, 130, 30, 154, 58, 95, 138, 40, 152, 34, 9, 172, 26, 123, 166, 50, 189, 120, 179, 7, 116, 109, 82, 87, 51, 155, 94, 8, 143, 2, 117, 119, 145, 77, 89, 183, 100, 95, 34, 39, 4, 52, 109, 31, 66, 120, 122, 19, 141, 133, 30, 166, 5, 115, 125, 27, 107, 54, 122, 65, 64, 188, 76, 17, 46, 157])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(62+1) = _
  rw [pow_succ,basis_pow_62]
  exact checked_mul_residue 191 140 fTerms bases[62]! firstTerms q bases[63]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_64 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^64 =
    AdjoinRoot.mk f (polyValue 191 bases[64]!) := by
  let q : Terms := (denseTerms [188, 89, 98, 8, 135, 15, 38, 69, 146, 38, 150, 69, 175, 59, 128, 159, 138, 72, 64, 44, 126, 17, 23, 106, 18, 21, 175, 118, 127, 121, 155, 128, 7, 158, 75, 43, 189, 97, 127, 23, 135, 181, 152, 44, 186, 159, 187, 80, 112, 19, 75, 82, 163, 128, 133, 29, 131, 106, 135, 65, 129, 157, 84, 129, 99, 118, 79, 107])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(63+1) = _
  rw [pow_succ,basis_pow_63]
  exact checked_mul_residue 191 140 fTerms bases[63]! firstTerms q bases[64]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_65 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^65 =
    AdjoinRoot.mk f (polyValue 191 bases[65]!) := by
  let q : Terms := (denseTerms [145, 94, 158, 163, 46, 100, 133, 87, 114, 130, 112, 2, 68, 179, 4, 183, 50, 172, 91, 86, 70, 131, 133, 60, 29, 105, 7, 26, 79, 140, 188, 42, 156, 144, 69, 5, 107, 116, 165, 128, 60, 89, 39, 0, 190, 67, 78, 5, 121, 142, 180, 67, 186, 68, 155, 176, 15, 11, 110, 187, 121, 50, 135, 34, 155, 169, 159, 126])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(64+1) = _
  rw [pow_succ,basis_pow_64]
  exact checked_mul_residue 191 140 fTerms bases[64]! firstTerms q bases[65]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_66 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^66 =
    AdjoinRoot.mk f (polyValue 191 bases[66]!) := by
  let q : Terms := (denseTerms [78, 79, 90, 95, 92, 78, 72, 16, 108, 137, 37, 182, 111, 142, 92, 127, 18, 78, 148, 52, 116, 47, 68, 41, 93, 126, 157, 23, 71, 177, 27, 104, 12, 171, 7, 175, 105, 47, 155, 36, 151, 137, 111, 78, 102, 5, 188, 78, 160, 122, 167, 107, 159, 172, 136, 113, 125, 59, 84, 8, 108, 27, 4, 180, 118, 97, 46, 122])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(65+1) = _
  rw [pow_succ,basis_pow_65]
  exact checked_mul_residue 191 140 fTerms bases[65]! firstTerms q bases[66]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_67 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^67 =
    AdjoinRoot.mk f (polyValue 191 bases[67]!) := by
  let q : Terms := (denseTerms [162, 175, 124, 100, 173, 122, 82, 89, 28, 103, 131, 84, 49, 49, 96, 149, 57, 17, 169, 151, 172, 25, 181, 64, 83, 6, 98, 96, 21, 72, 113, 62, 42, 73, 71, 134, 123, 130, 158, 117, 150, 154, 106, 6, 169, 74, 156, 102, 181, 15, 138, 140, 39, 28, 128, 112, 17, 11, 35, 43, 71, 30, 109, 90, 159, 158, 58, 80])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(66+1) = _
  rw [pow_succ,basis_pow_66]
  exact checked_mul_residue 191 140 fTerms bases[66]! firstTerms q bases[67]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_68 : (AdjoinRoot.mk f (polyValue 191 firstTerms))^68 =
    AdjoinRoot.mk f (polyValue 191 bases[68]!) := by
  let q : Terms := (denseTerms [38, 32, 70, 118, 81, 116, 33, 52, 60, 61, 148, 189, 90, 113, 81, 90, 113, 95, 81, 188, 158, 117, 71, 5, 58, 57, 38, 74, 30, 172, 120, 177, 167, 185, 20, 91, 79, 104, 96, 93, 13, 162, 17, 83, 170, 139, 46, 105, 141, 149, 161, 10, 20, 184, 3, 139, 48, 150, 86, 6, 25, 30, 130, 21, 62, 145, 38, 97])
  change (AdjoinRoot.mk f (polyValue 191 firstTerms))^(67+1) = _
  rw [pow_succ,basis_pow_67]
  exact checked_mul_residue 191 140 fTerms bases[67]! firstTerms q bases[68]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_correct (i : ℕ) (hi : i < 69) :
    (AdjoinRoot.mk f (polyValue 191 firstTerms))^i = AdjoinRoot.mk f (polyValue 191 bases[i]!) := by
  have h (j : Fin 69) : (AdjoinRoot.mk f (polyValue 191 firstTerms))^j.val =
      AdjoinRoot.mk f (polyValue 191 bases[j.val]!) := by
    fin_cases j
    · exact basis_pow_0
    · exact basis_pow_1
    · exact basis_pow_2
    · exact basis_pow_3
    · exact basis_pow_4
    · exact basis_pow_5
    · exact basis_pow_6
    · exact basis_pow_7
    · exact basis_pow_8
    · exact basis_pow_9
    · exact basis_pow_10
    · exact basis_pow_11
    · exact basis_pow_12
    · exact basis_pow_13
    · exact basis_pow_14
    · exact basis_pow_15
    · exact basis_pow_16
    · exact basis_pow_17
    · exact basis_pow_18
    · exact basis_pow_19
    · exact basis_pow_20
    · exact basis_pow_21
    · exact basis_pow_22
    · exact basis_pow_23
    · exact basis_pow_24
    · exact basis_pow_25
    · exact basis_pow_26
    · exact basis_pow_27
    · exact basis_pow_28
    · exact basis_pow_29
    · exact basis_pow_30
    · exact basis_pow_31
    · exact basis_pow_32
    · exact basis_pow_33
    · exact basis_pow_34
    · exact basis_pow_35
    · exact basis_pow_36
    · exact basis_pow_37
    · exact basis_pow_38
    · exact basis_pow_39
    · exact basis_pow_40
    · exact basis_pow_41
    · exact basis_pow_42
    · exact basis_pow_43
    · exact basis_pow_44
    · exact basis_pow_45
    · exact basis_pow_46
    · exact basis_pow_47
    · exact basis_pow_48
    · exact basis_pow_49
    · exact basis_pow_50
    · exact basis_pow_51
    · exact basis_pow_52
    · exact basis_pow_53
    · exact basis_pow_54
    · exact basis_pow_55
    · exact basis_pow_56
    · exact basis_pow_57
    · exact basis_pow_58
    · exact basis_pow_59
    · exact basis_pow_60
    · exact basis_pow_61
    · exact basis_pow_62
    · exact basis_pow_63
    · exact basis_pow_64
    · exact basis_pow_65
    · exact basis_pow_66
    · exact basis_pow_67
    · exact basis_pow_68
  exact h ⟨i,hi⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem eval_step (i : ℕ)
    (hs : remainders[i]!.all (fun a => decide (a.1 < 69)) = true)
    (hEval : coefficientCheck 191 70 (evaluatedTerms remainders[i]! (fun j => bases[j]!))
      remainders[i+1]!) :
    (AdjoinRoot.mk f (polyValue 191 remainders[i]!))^191 =
      AdjoinRoot.mk f (polyValue 191 remainders[i+1]!) := by
  calc
    _ = aeval (AdjoinRoot.mk f (polyValue 191 firstTerms)) (polyValue 191 remainders[i]!) :=
      frobenius_transport first_eq
    _ = AdjoinRoot.mk f (polyValue 191 (evaluatedTerms remainders[i]! (fun j => bases[j]!))) :=
      eval_check _ _ basis_correct hs
    _ = _ := congrArg (AdjoinRoot.mk f) (coefficient_check_sound hEval)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_1 : AdjoinRoot.mk f (X^(191^1)) =
    AdjoinRoot.mk f (polyValue 191 remainders[1]!) := by
  change _ = AdjoinRoot.mk f (polyValue 191 firstTerms)
  simpa only [pow_one] using first_eq

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_2 : AdjoinRoot.mk f (X^(191^2)) =
    AdjoinRoot.mk f (polyValue 191 remainders[2]!) := by
  exact frobenius_succ frob_1 (eval_step 1 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_3 : AdjoinRoot.mk f (X^(191^3)) =
    AdjoinRoot.mk f (polyValue 191 remainders[3]!) := by
  exact frobenius_succ frob_2 (eval_step 2 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_4 : AdjoinRoot.mk f (X^(191^4)) =
    AdjoinRoot.mk f (polyValue 191 remainders[4]!) := by
  exact frobenius_succ frob_3 (eval_step 3 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_5 : AdjoinRoot.mk f (X^(191^5)) =
    AdjoinRoot.mk f (polyValue 191 remainders[5]!) := by
  exact frobenius_succ frob_4 (eval_step 4 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_6 : AdjoinRoot.mk f (X^(191^6)) =
    AdjoinRoot.mk f (polyValue 191 remainders[6]!) := by
  exact frobenius_succ frob_5 (eval_step 5 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_7 : AdjoinRoot.mk f (X^(191^7)) =
    AdjoinRoot.mk f (polyValue 191 remainders[7]!) := by
  exact frobenius_succ frob_6 (eval_step 6 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_8 : AdjoinRoot.mk f (X^(191^8)) =
    AdjoinRoot.mk f (polyValue 191 remainders[8]!) := by
  exact frobenius_succ frob_7 (eval_step 7 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_9 : AdjoinRoot.mk f (X^(191^9)) =
    AdjoinRoot.mk f (polyValue 191 remainders[9]!) := by
  exact frobenius_succ frob_8 (eval_step 8 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_10 : AdjoinRoot.mk f (X^(191^10)) =
    AdjoinRoot.mk f (polyValue 191 remainders[10]!) := by
  exact frobenius_succ frob_9 (eval_step 9 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_11 : AdjoinRoot.mk f (X^(191^11)) =
    AdjoinRoot.mk f (polyValue 191 remainders[11]!) := by
  exact frobenius_succ frob_10 (eval_step 10 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_12 : AdjoinRoot.mk f (X^(191^12)) =
    AdjoinRoot.mk f (polyValue 191 remainders[12]!) := by
  exact frobenius_succ frob_11 (eval_step 11 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_13 : AdjoinRoot.mk f (X^(191^13)) =
    AdjoinRoot.mk f (polyValue 191 remainders[13]!) := by
  exact frobenius_succ frob_12 (eval_step 12 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_14 : AdjoinRoot.mk f (X^(191^14)) =
    AdjoinRoot.mk f (polyValue 191 remainders[14]!) := by
  exact frobenius_succ frob_13 (eval_step 13 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_15 : AdjoinRoot.mk f (X^(191^15)) =
    AdjoinRoot.mk f (polyValue 191 remainders[15]!) := by
  exact frobenius_succ frob_14 (eval_step 14 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_16 : AdjoinRoot.mk f (X^(191^16)) =
    AdjoinRoot.mk f (polyValue 191 remainders[16]!) := by
  exact frobenius_succ frob_15 (eval_step 15 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_17 : AdjoinRoot.mk f (X^(191^17)) =
    AdjoinRoot.mk f (polyValue 191 remainders[17]!) := by
  exact frobenius_succ frob_16 (eval_step 16 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_18 : AdjoinRoot.mk f (X^(191^18)) =
    AdjoinRoot.mk f (polyValue 191 remainders[18]!) := by
  exact frobenius_succ frob_17 (eval_step 17 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_19 : AdjoinRoot.mk f (X^(191^19)) =
    AdjoinRoot.mk f (polyValue 191 remainders[19]!) := by
  exact frobenius_succ frob_18 (eval_step 18 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_20 : AdjoinRoot.mk f (X^(191^20)) =
    AdjoinRoot.mk f (polyValue 191 remainders[20]!) := by
  exact frobenius_succ frob_19 (eval_step 19 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_21 : AdjoinRoot.mk f (X^(191^21)) =
    AdjoinRoot.mk f (polyValue 191 remainders[21]!) := by
  exact frobenius_succ frob_20 (eval_step 20 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_22 : AdjoinRoot.mk f (X^(191^22)) =
    AdjoinRoot.mk f (polyValue 191 remainders[22]!) := by
  exact frobenius_succ frob_21 (eval_step 21 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_23 : AdjoinRoot.mk f (X^(191^23)) =
    AdjoinRoot.mk f (polyValue 191 remainders[23]!) := by
  exact frobenius_succ frob_22 (eval_step 22 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_24 : AdjoinRoot.mk f (X^(191^24)) =
    AdjoinRoot.mk f (polyValue 191 remainders[24]!) := by
  exact frobenius_succ frob_23 (eval_step 23 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_25 : AdjoinRoot.mk f (X^(191^25)) =
    AdjoinRoot.mk f (polyValue 191 remainders[25]!) := by
  exact frobenius_succ frob_24 (eval_step 24 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_26 : AdjoinRoot.mk f (X^(191^26)) =
    AdjoinRoot.mk f (polyValue 191 remainders[26]!) := by
  exact frobenius_succ frob_25 (eval_step 25 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_27 : AdjoinRoot.mk f (X^(191^27)) =
    AdjoinRoot.mk f (polyValue 191 remainders[27]!) := by
  exact frobenius_succ frob_26 (eval_step 26 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_28 : AdjoinRoot.mk f (X^(191^28)) =
    AdjoinRoot.mk f (polyValue 191 remainders[28]!) := by
  exact frobenius_succ frob_27 (eval_step 27 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_29 : AdjoinRoot.mk f (X^(191^29)) =
    AdjoinRoot.mk f (polyValue 191 remainders[29]!) := by
  exact frobenius_succ frob_28 (eval_step 28 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_30 : AdjoinRoot.mk f (X^(191^30)) =
    AdjoinRoot.mk f (polyValue 191 remainders[30]!) := by
  exact frobenius_succ frob_29 (eval_step 29 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_31 : AdjoinRoot.mk f (X^(191^31)) =
    AdjoinRoot.mk f (polyValue 191 remainders[31]!) := by
  exact frobenius_succ frob_30 (eval_step 30 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_32 : AdjoinRoot.mk f (X^(191^32)) =
    AdjoinRoot.mk f (polyValue 191 remainders[32]!) := by
  exact frobenius_succ frob_31 (eval_step 31 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_33 : AdjoinRoot.mk f (X^(191^33)) =
    AdjoinRoot.mk f (polyValue 191 remainders[33]!) := by
  exact frobenius_succ frob_32 (eval_step 32 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_34 : AdjoinRoot.mk f (X^(191^34)) =
    AdjoinRoot.mk f (polyValue 191 remainders[34]!) := by
  exact frobenius_succ frob_33 (eval_step 33 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_35 : AdjoinRoot.mk f (X^(191^35)) =
    AdjoinRoot.mk f (polyValue 191 remainders[35]!) := by
  exact frobenius_succ frob_34 (eval_step 34 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_36 : AdjoinRoot.mk f (X^(191^36)) =
    AdjoinRoot.mk f (polyValue 191 remainders[36]!) := by
  exact frobenius_succ frob_35 (eval_step 35 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_37 : AdjoinRoot.mk f (X^(191^37)) =
    AdjoinRoot.mk f (polyValue 191 remainders[37]!) := by
  exact frobenius_succ frob_36 (eval_step 36 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_38 : AdjoinRoot.mk f (X^(191^38)) =
    AdjoinRoot.mk f (polyValue 191 remainders[38]!) := by
  exact frobenius_succ frob_37 (eval_step 37 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_39 : AdjoinRoot.mk f (X^(191^39)) =
    AdjoinRoot.mk f (polyValue 191 remainders[39]!) := by
  exact frobenius_succ frob_38 (eval_step 38 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_40 : AdjoinRoot.mk f (X^(191^40)) =
    AdjoinRoot.mk f (polyValue 191 remainders[40]!) := by
  exact frobenius_succ frob_39 (eval_step 39 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_41 : AdjoinRoot.mk f (X^(191^41)) =
    AdjoinRoot.mk f (polyValue 191 remainders[41]!) := by
  exact frobenius_succ frob_40 (eval_step 40 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_42 : AdjoinRoot.mk f (X^(191^42)) =
    AdjoinRoot.mk f (polyValue 191 remainders[42]!) := by
  exact frobenius_succ frob_41 (eval_step 41 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_43 : AdjoinRoot.mk f (X^(191^43)) =
    AdjoinRoot.mk f (polyValue 191 remainders[43]!) := by
  exact frobenius_succ frob_42 (eval_step 42 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_44 : AdjoinRoot.mk f (X^(191^44)) =
    AdjoinRoot.mk f (polyValue 191 remainders[44]!) := by
  exact frobenius_succ frob_43 (eval_step 43 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_45 : AdjoinRoot.mk f (X^(191^45)) =
    AdjoinRoot.mk f (polyValue 191 remainders[45]!) := by
  exact frobenius_succ frob_44 (eval_step 44 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_46 : AdjoinRoot.mk f (X^(191^46)) =
    AdjoinRoot.mk f (polyValue 191 remainders[46]!) := by
  exact frobenius_succ frob_45 (eval_step 45 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_47 : AdjoinRoot.mk f (X^(191^47)) =
    AdjoinRoot.mk f (polyValue 191 remainders[47]!) := by
  exact frobenius_succ frob_46 (eval_step 46 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_48 : AdjoinRoot.mk f (X^(191^48)) =
    AdjoinRoot.mk f (polyValue 191 remainders[48]!) := by
  exact frobenius_succ frob_47 (eval_step 47 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_49 : AdjoinRoot.mk f (X^(191^49)) =
    AdjoinRoot.mk f (polyValue 191 remainders[49]!) := by
  exact frobenius_succ frob_48 (eval_step 48 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_50 : AdjoinRoot.mk f (X^(191^50)) =
    AdjoinRoot.mk f (polyValue 191 remainders[50]!) := by
  exact frobenius_succ frob_49 (eval_step 49 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_51 : AdjoinRoot.mk f (X^(191^51)) =
    AdjoinRoot.mk f (polyValue 191 remainders[51]!) := by
  exact frobenius_succ frob_50 (eval_step 50 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_52 : AdjoinRoot.mk f (X^(191^52)) =
    AdjoinRoot.mk f (polyValue 191 remainders[52]!) := by
  exact frobenius_succ frob_51 (eval_step 51 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_53 : AdjoinRoot.mk f (X^(191^53)) =
    AdjoinRoot.mk f (polyValue 191 remainders[53]!) := by
  exact frobenius_succ frob_52 (eval_step 52 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_54 : AdjoinRoot.mk f (X^(191^54)) =
    AdjoinRoot.mk f (polyValue 191 remainders[54]!) := by
  exact frobenius_succ frob_53 (eval_step 53 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_55 : AdjoinRoot.mk f (X^(191^55)) =
    AdjoinRoot.mk f (polyValue 191 remainders[55]!) := by
  exact frobenius_succ frob_54 (eval_step 54 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_56 : AdjoinRoot.mk f (X^(191^56)) =
    AdjoinRoot.mk f (polyValue 191 remainders[56]!) := by
  exact frobenius_succ frob_55 (eval_step 55 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_57 : AdjoinRoot.mk f (X^(191^57)) =
    AdjoinRoot.mk f (polyValue 191 remainders[57]!) := by
  exact frobenius_succ frob_56 (eval_step 56 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_58 : AdjoinRoot.mk f (X^(191^58)) =
    AdjoinRoot.mk f (polyValue 191 remainders[58]!) := by
  exact frobenius_succ frob_57 (eval_step 57 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_59 : AdjoinRoot.mk f (X^(191^59)) =
    AdjoinRoot.mk f (polyValue 191 remainders[59]!) := by
  exact frobenius_succ frob_58 (eval_step 58 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_60 : AdjoinRoot.mk f (X^(191^60)) =
    AdjoinRoot.mk f (polyValue 191 remainders[60]!) := by
  exact frobenius_succ frob_59 (eval_step 59 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_61 : AdjoinRoot.mk f (X^(191^61)) =
    AdjoinRoot.mk f (polyValue 191 remainders[61]!) := by
  exact frobenius_succ frob_60 (eval_step 60 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_62 : AdjoinRoot.mk f (X^(191^62)) =
    AdjoinRoot.mk f (polyValue 191 remainders[62]!) := by
  exact frobenius_succ frob_61 (eval_step 61 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_63 : AdjoinRoot.mk f (X^(191^63)) =
    AdjoinRoot.mk f (polyValue 191 remainders[63]!) := by
  exact frobenius_succ frob_62 (eval_step 62 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_64 : AdjoinRoot.mk f (X^(191^64)) =
    AdjoinRoot.mk f (polyValue 191 remainders[64]!) := by
  exact frobenius_succ frob_63 (eval_step 63 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_65 : AdjoinRoot.mk f (X^(191^65)) =
    AdjoinRoot.mk f (polyValue 191 remainders[65]!) := by
  exact frobenius_succ frob_64 (eval_step 64 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_66 : AdjoinRoot.mk f (X^(191^66)) =
    AdjoinRoot.mk f (polyValue 191 remainders[66]!) := by
  exact frobenius_succ frob_65 (eval_step 65 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_67 : AdjoinRoot.mk f (X^(191^67)) =
    AdjoinRoot.mk f (polyValue 191 remainders[67]!) := by
  exact frobenius_succ frob_66 (eval_step 66 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_68 : AdjoinRoot.mk f (X^(191^68)) =
    AdjoinRoot.mk f (polyValue 191 remainders[68]!) := by
  exact frobenius_succ frob_67 (eval_step 67 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_69 : AdjoinRoot.mk f (X^(191^69)) =
    AdjoinRoot.mk f (polyValue 191 remainders[69]!) := by
  exact frobenius_succ frob_68 (eval_step 68 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem coprime_23 : IsCoprime f (X^(191^23)-X) := by
  let r : Terms := (denseTerms [187, 188, 67, 39, 137, 137, 153, 183, 103, 69, 19, 13, 172, 178, 157, 109, 124, 81, 59, 61, 156, 181, 133, 131, 9, 142, 131, 8, 95, 2, 25, 46, 137, 165, 99, 96, 122, 113, 6, 66, 140, 42, 147, 50, 152, 144, 39, 146, 162, 66, 40, 165, 153, 108, 160, 29, 158, 37, 150, 190, 123, 69, 148, 66, 121, 67, 27, 151, 31])
  let u : Terms := (denseTerms [104, 43, 3, 59, 184, 18, 177, 179, 128, 48, 83, 124, 181, 56, 109, 65, 46, 76, 31, 11, 77, 44, 45, 85, 156, 132, 164, 99, 103, 70, 117, 36, 104, 5, 138, 177, 9, 40, 171, 10, 107, 184, 107, 179, 116, 24, 38, 167, 183, 106, 166, 130, 97, 116, 87, 120, 134, 16, 187, 33, 16, 113, 77, 66, 90, 174, 99, 138])
  let v : Terms := (denseTerms [69, 112, 132, 31, 176, 100, 115, 129, 44, 184, 61, 121, 112, 144, 1, 177, 53, 122, 153, 44, 164, 87, 143, 19, 59, 161, 90, 79, 190, 75, 52, 165, 39, 34, 3, 162, 148, 124, 146, 104, 164, 155, 13, 7, 189, 39, 175, 163, 134, 11, 13, 144, 123, 186, 171, 91, 4, 69, 83, 154, 186, 131, 14, 8, 22, 163, 163, 101, 51])
  apply coprime_of_remainder (r := polyValue 191 r)
  · have hAdd : polyValue 191 (r ++ [(1,1)]) = polyValue 191 remainders[23]! :=
      checked_poly 70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [map_sub,frob_23,← hAdd,poly_append,poly_X,map_add]
    abel
  · refine ⟨polyValue 191 u,polyValue 191 v,?_⟩
    have h : polyValue 191 (timesList u fTerms ++ timesList v r) =
        polyValue 191 [(0,1)] :=
      checked_poly 140 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [poly_append,poly_mul,poly_const,Nat.cast_one,f] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem coprime_3 : IsCoprime f (X^(191^3)-X) := by
  let r : Terms := (denseTerms [99, 146, 20, 86, 83, 173, 12, 189, 143, 121, 59, 114, 113, 186, 135, 158, 91, 155, 137, 100, 7, 45, 73, 3, 152, 7, 126, 137, 50, 86, 41, 153, 178, 175, 113, 14, 112, 113, 18, 71, 44, 177, 181, 1, 23, 76, 62, 59, 107, 89, 13, 134, 49, 100, 64, 157, 171, 182, 32, 27, 98, 126, 106, 152, 38, 9, 155, 133, 6])
  let u : Terms := (denseTerms [49, 18, 57, 167, 78, 136, 39, 162, 154, 147, 144, 152, 161, 59, 8, 30, 67, 145, 151, 73, 148, 4, 42, 155, 173, 140, 182, 125, 38, 114, 29, 69, 100, 16, 45, 34, 67, 106, 110, 123, 113, 107, 151, 113, 158, 162, 43, 143, 182, 69, 148, 73, 60, 59, 2, 86, 2, 33, 175, 167, 100, 24, 111, 25, 118, 134, 171, 116])
  let v : Terms := (denseTerms [101, 98, 188, 54, 85, 31, 37, 47, 167, 21, 78, 4, 36, 91, 64, 89, 7, 71, 166, 129, 30, 101, 167, 118, 186, 180, 65, 165, 108, 97, 101, 52, 134, 117, 23, 156, 149, 87, 78, 133, 23, 129, 32, 106, 62, 74, 157, 167, 96, 70, 105, 84, 133, 177, 134, 48, 1, 86, 27, 127, 87, 43, 96, 164, 133, 107, 190, 188, 108])
  apply coprime_of_remainder (r := polyValue 191 r)
  · have hAdd : polyValue 191 (r ++ [(1,1)]) = polyValue 191 remainders[3]! :=
      checked_poly 70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [map_sub,frob_3,← hAdd,poly_append,poly_X,map_add]
    abel
  · refine ⟨polyValue 191 u,polyValue 191 v,?_⟩
    have h : polyValue 191 (timesList u fTerms ++ timesList v r) =
        polyValue 191 [(0,1)] :=
      checked_poly 140 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [poly_append,poly_mul,poly_const,Nat.cast_one,f] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem reverse_eq : (sunReverse 69).map (Int.castRingHom (ZMod 191)) = f := by
  exact reverse_map_of_certificate (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem f_irred : Irreducible f := by
  have hMonic : f.Monic := reverse_eq ▸ Polynomial.Monic.map (Int.castRingHom (ZMod 191)) (sunReverse_monic 69)
  have hLead : (Int.castRingHom (ZMod 191)) (sunReverse 69).leadingCoeff ≠ 0 := by
    rw [show (sunReverse 69).leadingCoeff = 1 from sunReverse_monic 69,map_one]
    exact one_ne_zero
  have hDegree : f.natDegree = 69 := by
    rw [← reverse_eq,natDegree_map_of_leadingCoeff_ne_zero _ hLead,sunReverse_degree]
  have hLast : polyValue 191 remainders[69]! = (X : (ZMod 191)[X]) := by
    change polyValue 191 [(1,1)] = _
    exact poly_X _
  have hAll : f ∣ X^(191^69)-X := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,frob_69,hLast,sub_self]
  apply irreducible_of_frobenius_finite hMonic hDegree (by decide) hAll
  intro d hd hPos hBound
  have hTable : ∀ i : Fin 35, i.val ∣ 69 → 0 < i.val →
      i.val = 1 ∨ i.val = 3 ∨ i.val = 23 := by decide +kernel
  obtain rfl | rfl | rfl := hTable ⟨d,by omega⟩ hd hPos
  · exact ⟨23,by decide,coprime_23⟩
  · exact ⟨3,by decide,coprime_3⟩
  · exact ⟨23,by decide,coprime_23⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem certified : Irreducible (OMA.S_oeis_a002893.g 69) := by
  refine irreducible_from_reverse 69 (Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 191)) (sunReverse 69) (sunReverse_monic 69) ?_)
  rw [reverse_eq]
  exact f_irred

end A002893Rabin.Degree69

namespace A002893Rabin.Degree77

local instance : Fact (Nat.Prime 421) := ⟨by norm_num⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def fTerms : Terms := (denseTerms [81, 280, 149, 72, 317, 76, 394, 123, 235, 283, 331, 208, 367, 169, 394, 70, 317, 297, 43, 3, 31, 290, 356, 373, 100, 286, 346, 249, 381, 139, 192, 103, 247, 46, 38, 144, 359, 411, 143, 367, 418, 73, 301, 83, 329, 70, 56, 368, 363, 171, 176, 322, 198, 303, 285, 198, 105, 254, 180, 228, 293, 357, 294, 164, 111, 310, 160, 25, 365, 395, 192, 282, 101, 83, 347, 120, 70, 1])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private noncomputable def f : (ZMod 421)[X] := polyValue 421 fTerms

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def firstTerms : Terms := (denseTerms [194, 64, 144, 179, 400, 420, 416, 11, 420, 41, 272, 246, 141, 338, 95, 412, 181, 399, 92, 189, 392, 412, 399, 276, 270, 194, 398, 16, 79, 66, 14, 254, 87, 217, 222, 234, 123, 387, 336, 99, 189, 382, 116, 27, 31, 341, 206, 47, 42, 360, 384, 176, 3, 190, 254, 312, 139, 381, 131, 36, 59, 98, 239, 386, 383, 95, 242, 316, 159, 98, 246, 298, 411, 243, 312, 116, 366])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def bases : Array Terms := #[
  [(0, 1)],
  (denseTerms [194, 64, 144, 179, 400, 420, 416, 11, 420, 41, 272, 246, 141, 338, 95, 412, 181, 399, 92, 189, 392, 412, 399, 276, 270, 194, 398, 16, 79, 66, 14, 254, 87, 217, 222, 234, 123, 387, 336, 99, 189, 382, 116, 27, 31, 341, 206, 47, 42, 360, 384, 176, 3, 190, 254, 312, 139, 381, 131, 36, 59, 98, 239, 386, 383, 95, 242, 316, 159, 98, 246, 298, 411, 243, 312, 116, 366]),
  (denseTerms [383, 248, 129, 130, 154, 331, 49, 320, 333, 98, 177, 418, 370, 91, 145, 167, 254, 403, 403, 371, 42, 277, 352, 104, 238, 348, 126, 123, 314, 337, 221, 393, 417, 409, 19, 6, 301, 14, 139, 223, 155, 388, 173, 82, 346, 403, 365, 189, 345, 269, 35, 342, 409, 68, 215, 21, 358, 25, 393, 263, 222, 315, 264, 97, 359, 45, 153, 158, 149, 88, 148, 59, 276, 324, 152, 307, 213]),
  (denseTerms [319, 294, 185, 184, 2, 26, 266, 226, 411, 215, 121, 166, 317, 319, 130, 101, 91, 341, 71, 232, 261, 145, 117, 365, 405, 303, 412, 187, 11, 5, 333, 7, 323, 110, 159, 14, 385, 384, 205, 149, 352, 394, 411, 15, 136, 284, 20, 305, 174, 110, 155, 326, 370, 267, 229, 294, 343, 61, 31, 302, 381, 0, 157, 194, 379, 347, 163, 2, 184, 328, 29, 402, 112, 144, 106, 265, 3]),
  (denseTerms [392, 76, 3, 118, 174, 13, 408, 78, 54, 120, 203, 376, 239, 404, 121, 377, 186, 63, 188, 369, 300, 190, 67, 153, 250, 272, 404, 120, 274, 399, 249, 386, 329, 253, 313, 377, 388, 371, 329, 136, 180, 92, 117, 261, 105, 329, 208, 351, 63, 298, 292, 254, 89, 80, 77, 260, 329, 238, 267, 299, 345, 163, 292, 357, 123, 239, 107, 336, 159, 305, 391, 145, 201, 315, 338, 43, 182]),
  (denseTerms [165, 261, 253, 215, 354, 196, 190, 329, 335, 307, 221, 217, 394, 232, 352, 96, 185, 143, 190, 125, 385, 177, 336, 393, 286, 336, 222, 211, 323, 8, 31, 263, 307, 140, 99, 365, 378, 318, 38, 210, 71, 373, 298, 179, 332, 365, 243, 308, 317, 267, 254, 7, 230, 386, 111, 306, 236, 106, 22, 21, 35, 323, 218, 26, 86, 376, 271, 298, 259, 229, 99, 150, 284, 14, 191, 76, 85]),
  (denseTerms [318, 319, 114, 46, 265, 311, 265, 77, 78, 95, 24, 249, 186, 397, 333, 166, 284, 158, 256, 27, 128, 400, 102, 44, 155, 64, 419, 206, 410, 257, 6, 167, 43, 72, 264, 245, 62, 344, 230, 28, 212, 198, 91, 49, 68, 89, 224, 221, 249, 112, 106, 189, 176, 381, 45, 215, 130, 344, 392, 50, 189, 337, 143, 78, 63, 276, 290, 327, 326, 78, 108, 331, 197, 27, 131, 70, 377]),
  (denseTerms [41, 242, 167, 369, 277, 44, 383, 262, 185, 15, 292, 370, 156, 129, 295, 334, 129, 173, 269, 304, 92, 268, 132, 3, 48, 65, 301, 3, 199, 262, 365, 387, 191, 75, 128, 262, 208, 416, 22, 386, 211, 124, 246, 319, 59, 152, 5, 83, 79, 301, 172, 254, 73, 146, 89, 326, 132, 343, 313, 136, 150, 206, 73, 235, 102, 347, 151, 171, 348, 256, 277, 92, 236, 200, 262, 243, 204]),
  (denseTerms [187, 20, 194, 49, 255, 173, 364, 176, 320, 223, 144, 36, 418, 121, 254, 153, 213, 291, 40, 369, 412, 136, 89, 69, 45, 399, 141, 16, 186, 115, 240, 303, 408, 95, 270, 236, 399, 350, 151, 56, 73, 388, 383, 282, 417, 105, 2, 396, 224, 277, 299, 375, 38, 238, 267, 136, 306, 270, 134, 366, 24, 393, 204, 199, 88, 369, 144, 176, 334, 155, 162, 97, 324, 389, 55, 203, 287]),
  (denseTerms [36, 41, 404, 300, 383, 40, 170, 341, 327, 59, 172, 89, 293, 121, 199, 89, 411, 40, 170, 241, 122, 156, 326, 91, 6, 132, 413, 90, 349, 344, 0, 265, 298, 116, 12, 280, 221, 5, 370, 359, 242, 290, 296, 158, 215, 13, 326, 201, 404, 29, 97, 349, 319, 325, 101, 52, 240, 16, 279, 293, 381, 8, 63, 387, 141, 127, 104, 98, 51, 57, 213, 344, 30, 367, 312, 57, 407]),
  (denseTerms [213, 419, 140, 242, 231, 341, 350, 37, 5, 221, 399, 410, 336, 392, 261, 210, 362, 379, 320, 286, 9, 57, 353, 48, 236, 246, 126, 15, 33, 360, 172, 381, 162, 4, 262, 24, 137, 384, 90, 110, 332, 103, 22, 122, 262, 225, 218, 250, 203, 333, 160, 174, 32, 420, 133, 92, 19, 343, 176, 141, 133, 57, 268, 98, 385, 141, 180, 205, 80, 324, 200, 107, 143, 177, 121, 350, 31]),
  (denseTerms [46, 68, 320, 377, 414, 140, 413, 352, 122, 406, 266, 358, 221, 410, 285, 43, 144, 22, 286, 203, 162, 18, 276, 7, 188, 316, 103, 311, 322, 86, 122, 366, 208, 171, 128, 134, 340, 88, 116, 258, 381, 292, 163, 146, 214, 214, 287, 348, 371, 97, 180, 191, 361, 242, 404, 15, 122, 352, 307, 415, 251, 204, 100, 386, 337, 69, 319, 228, 374, 231, 334, 279, 191, 281, 334, 340, 250]),
  (denseTerms [120, 414, 185, 219, 335, 168, 295, 359, 187, 324, 120, 73, 310, 18, 75, 402, 293, 15, 235, 94, 125, 412, 156, 66, 250, 403, 70, 292, 387, 205, 37, 359, 194, 235, 384, 29, 103, 70, 168, 378, 265, 17, 265, 19, 104, 152, 364, 58, 98, 42, 132, 131, 143, 120, 228, 374, 92, 117, 57, 357, 67, 164, 264, 311, 74, 104, 239, 347, 88, 407, 9, 51, 328, 197, 37, 284, 141]),
  (denseTerms [255, 370, 22, 63, 258, 91, 226, 110, 196, 149, 250, 391, 170, 311, 224, 75, 134, 292, 135, 57, 75, 244, 250, 13, 115, 245, 202, 254, 283, 21, 379, 278, 170, 56, 277, 220, 232, 335, 199, 264, 353, 355, 350, 148, 188, 33, 406, 11, 328, 41, 307, 231, 242, 129, 206, 354, 239, 418, 187, 333, 363, 178, 256, 407, 2, 339, 72, 218, 257, 301, 293, 95, 45, 213, 210, 250, 348]),
  (denseTerms [227, 186, 350, 257, 397, 314, 313, 172, 62, 17, 68, 152, 221, 34, 185, 336, 190, 339, 265, 33, 376, 334, 221, 114, 139, 374, 151, 32, 286, 94, 370, 207, 10, 55, 56, 99, 246, 116, 101, 212, 317, 61, 97, 397, 7, 376, 300, 201, 70, 0, 368, 37, 44, 256, 30, 96, 276, 197, 257, 110, 254, 381, 171, 127, 386, 89, 187, 144, 13, 217, 103, 94, 384, 63, 294, 21, 142]),
  (denseTerms [142, 153, 314, 372, 102, 79, 407, 334, 153, 326, 153, 65, 17, 236, 155, 174, 30, 128, 140, 384, 16, 260, 56, 347, 67, 85, 22, 13, 69, 408, 272, 9, 140, 150, 223, 281, 372, 164, 125, 185, 96, 34, 163, 399, 192, 104, 111, 338, 144, 410, 79, 305, 275, 228, 402, 137, 4, 236, 174, 150, 248, 322, 28, 415, 258, 393, 340, 268, 46, 23, 290, 179, 46, 65, 173, 374, 45]),
  (denseTerms [110, 295, 121, 123, 210, 47, 108, 329, 143, 400, 268, 350, 58, 231, 324, 47, 212, 348, 241, 358, 354, 357, 1, 348, 13, 336, 201, 394, 186, 323, 35, 351, 280, 179, 70, 39, 117, 60, 69, 349, 350, 182, 120, 160, 141, 293, 311, 93, 295, 13, 339, 300, 360, 208, 204, 320, 363, 369, 89, 166, 11, 408, 169, 255, 200, 165, 61, 26, 192, 388, 134, 401, 247, 28, 373, 107, 63]),
  (denseTerms [346, 235, 259, 184, 144, 323, 142, 304, 254, 11, 189, 47, 289, 337, 261, 326, 351, 321, 385, 170, 322, 113, 183, 335, 60, 56, 311, 382, 370, 138, 365, 96, 57, 17, 400, 328, 94, 408, 342, 51, 71, 46, 56, 275, 317, 61, 389, 41, 78, 198, 331, 341, 46, 146, 365, 198, 98, 61, 326, 262, 123, 52, 368, 94, 107, 71, 169, 228, 180, 228, 141, 159, 295, 263, 18, 195, 185]),
  (denseTerms [34, 177, 68, 157, 132, 81, 418, 147, 183, 342, 387, 179, 131, 250, 376, 117, 78, 67, 213, 141, 290, 105, 305, 233, 38, 119, 252, 359, 340, 160, 180, 244, 345, 161, 354, 183, 122, 232, 290, 305, 190, 362, 220, 142, 86, 38, 153, 341, 186, 386, 398, 154, 46, 320, 406, 345, 336, 178, 287, 165, 197, 92, 93, 12, 197, 326, 104, 279, 270, 255, 243, 225, 179, 35, 402, 312, 391]),
  (denseTerms [387, 386, 265, 71, 236, 267, 127, 114, 274, 136, 61, 301, 58, 176, 350, 45, 381, 337, 125, 249, 126, 395, 13, 327, 114, 405, 401, 369, 46, 382, 192, 61, 69, 53, 408, 414, 265, 167, 353, 244, 254, 186, 250, 29, 386, 68, 250, 408, 206, 178, 26, 203, 52, 78, 155, 293, 84, 178, 338, 339, 282, 8, 380, 157, 132, 266, 81, 51, 413, 406, 185, 43, 278, 154, 274, 210, 157]),
  (denseTerms [192, 82, 85, 297, 62, 189, 38, 248, 338, 307, 418, 396, 65, 98, 313, 387, 179, 336, 23, 191, 213, 279, 65, 225, 82, 230, 418, 242, 145, 0, 125, 230, 213, 82, 367, 200, 310, 107, 396, 5, 274, 286, 349, 54, 31, 108, 233, 135, 19, 335, 11, 30, 350, 95, 104, 82, 233, 382, 407, 207, 14, 86, 19, 42, 8, 37, 106, 48, 59, 186, 222, 57, 259, 351, 152, 382, 131]),
  (denseTerms [125, 197, 136, 117, 273, 292, 129, 343, 365, 124, 364, 166, 392, 3, 314, 409, 44, 237, 37, 140, 400, 56, 51, 160, 198, 253, 78, 58, 378, 333, 412, 28, 237, 322, 159, 198, 324, 71, 0, 148, 88, 121, 395, 139, 3, 213, 363, 366, 116, 262, 57, 213, 366, 79, 217, 374, 166, 79, 248, 79, 264, 392, 177, 359, 83, 79, 34, 391, 343, 303, 350, 209, 396, 138, 283, 273, 363]),
  (denseTerms [186, 323, 183, 346, 128, 266, 164, 32, 172, 23, 321, 140, 250, 243, 36, 107, 134, 66, 419, 122, 331, 258, 301, 313, 97, 217, 380, 0, 72, 40, 211, 76, 375, 87, 353, 6, 218, 338, 207, 285, 362, 71, 274, 9, 168, 2, 105, 147, 280, 38, 159, 343, 121, 274, 55, 387, 357, 288, 55, 327, 25, 165, 376, 266, 7, 283, 132, 152, 262, 18, 341, 218, 241, 282, 144, 398, 355]),
  (denseTerms [180, 196, 129, 24, 24, 349, 280, 248, 210, 268, 408, 302, 253, 133, 244, 388, 130, 118, 252, 252, 182, 95, 340, 399, 265, 168, 179, 108, 255, 389, 222, 144, 320, 76, 107, 139, 350, 66, 164, 80, 134, 247, 311, 282, 229, 286, 316, 237, 253, 158, 381, 95, 357, 22, 269, 181, 320, 56, 39, 48, 410, 244, 219, 364, 418, 411, 321, 262, 58, 250, 367, 92, 4, 194, 203, 148, 100]),
  (denseTerms [158, 148, 405, 81, 148, 214, 252, 55, 231, 113, 392, 308, 326, 83, 325, 413, 323, 46, 375, 220, 131, 6, 41, 307, 144, 116, 286, 157, 356, 284, 76, 95, 281, 291, 282, 34, 229, 136, 192, 344, 61, 310, 151, 258, 72, 157, 271, 21, 112, 145, 104, 405, 313, 69, 162, 145, 91, 97, 295, 3, 311, 419, 73, 231, 417, 37, 38, 394, 15, 268, 266, 106, 81, 105, 119, 207, 133]),
  (denseTerms [103, 158, 391, 111, 98, 311, 98, 99, 308, 271, 221, 344, 291, 250, 127, 237, 105, 125, 46, 360, 388, 117, 170, 166, 168, 19, 343, 404, 23, 366, 241, 403, 58, 394, 156, 139, 355, 246, 218, 328, 29, 38, 373, 20, 138, 237, 403, 388, 240, 77, 118, 153, 250, 374, 381, 286, 173, 246, 418, 193, 326, 172, 321, 294, 54, 143, 203, 71, 100, 74, 117, 13, 258, 189, 260, 207, 268]),
  (denseTerms [111, 8, 118, 319, 416, 404, 362, 277, 178, 27, 354, 76, 361, 276, 333, 206, 279, 305, 50, 271, 88, 10, 193, 66, 212, 285, 373, 418, 398, 272, 36, 270, 316, 131, 59, 247, 373, 183, 400, 302, 247, 375, 316, 146, 238, 126, 34, 151, 46, 300, 69, 381, 321, 263, 207, 8, 79, 178, 179, 228, 39, 44, 44, 388, 154, 156, 24, 271, 51, 135, 123, 269, 119, 160, 378, 269, 152]),
  (denseTerms [250, 175, 341, 416, 139, 130, 19, 199, 86, 275, 211, 347, 243, 325, 18, 169, 267, 178, 345, 179, 200, 154, 1, 186, 344, 125, 408, 244, 305, 118, 231, 129, 259, 305, 110, 367, 283, 138, 397, 89, 226, 3, 147, 231, 403, 245, 179, 319, 65, 169, 154, 237, 219, 16, 135, 219, 287, 167, 167, 235, 4, 366, 41, 339, 259, 120, 38, 347, 157, 127, 278, 334, 98, 213, 401, 327, 330]),
  (denseTerms [419, 86, 153, 178, 90, 303, 269, 128, 108, 329, 264, 252, 280, 420, 191, 50, 364, 174, 336, 71, 387, 259, 241, 369, 267, 99, 405, 143, 416, 291, 326, 308, 312, 357, 412, 383, 56, 112, 83, 21, 149, 90, 199, 247, 343, 75, 279, 218, 20, 221, 97, 228, 90, 277, 214, 179, 339, 208, 259, 247, 377, 153, 62, 270, 134, 396, 66, 32, 300, 154, 58, 178, 10, 362, 350, 344, 157]),
  (denseTerms [82, 226, 292, 95, 163, 74, 245, 229, 420, 179, 217, 103, 208, 115, 301, 358, 263, 323, 78, 213, 158, 257, 216, 299, 358, 17, 370, 322, 225, 231, 73, 399, 280, 13, 396, 323, 160, 78, 133, 40, 155, 75, 119, 87, 319, 335, 264, 332, 3, 402, 242, 46, 100, 188, 289, 46, 208, 261, 174, 314, 384, 18, 121, 297, 293, 35, 314, 403, 264, 109, 284, 15, 10, 328, 419, 204, 16]),
  (denseTerms [197, 221, 240, 302, 93, 227, 53, 292, 173, 19, 243, 308, 310, 132, 174, 82, 39, 124, 24, 93, 53, 57, 213, 35, 122, 344, 333, 157, 28, 134, 52, 79, 16, 127, 324, 319, 327, 344, 205, 75, 136, 106, 18, 117, 50, 144, 5, 217, 40, 115, 377, 321, 316, 268, 172, 369, 98, 138, 204, 167, 407, 255, 122, 100, 181, 27, 335, 346, 134, 403, 273, 376, 291, 386, 145, 129, 21]),
  (denseTerms [280, 319, 414, 194, 14, 87, 319, 237, 308, 347, 315, 124, 89, 17, 63, 151, 384, 75, 174, 102, 319, 66, 284, 102, 61, 199, 393, 139, 364, 261, 128, 51, 231, 116, 306, 292, 111, 399, 97, 177, 305, 414, 122, 57, 410, 272, 403, 386, 194, 388, 69, 279, 415, 79, 45, 276, 8, 267, 71, 11, 120, 337, 202, 124, 0, 160, 183, 111, 327, 313, 372, 50, 4, 389, 282, 378, 148]),
  (denseTerms [317, 212, 175, 248, 302, 409, 255, 418, 93, 81, 109, 227, 335, 242, 89, 385, 39, 250, 392, 253, 277, 231, 394, 94, 292, 229, 32, 222, 387, 37, 49, 330, 34, 330, 310, 206, 153, 341, 354, 90, 163, 99, 384, 376, 130, 418, 51, 278, 33, 335, 41, 39, 379, 223, 11, 404, 100, 215, 397, 329, 89, 410, 32, 147, 224, 138, 81, 149, 199, 29, 113, 101, 214, 67, 343, 420, 88]),
  (denseTerms [90, 261, 169, 16, 187, 291, 43, 216, 6, 122, 205, 203, 142, 89, 152, 204, 28, 232, 191, 254, 250, 181, 188, 24, 396, 255, 355, 202, 261, 87, 85, 282, 271, 86, 363, 11, 42, 65, 180, 275, 300, 89, 365, 97, 138, 189, 309, 258, 72, 145, 128, 259, 172, 332, 156, 280, 369, 397, 365, 417, 145, 37, 193, 282, 287, 68, 61, 90, 278, 190, 91, 275, 269, 77, 270, 22, 295]),
  (denseTerms [183, 405, 417, 279, 351, 204, 240, 147, 182, 149, 220, 96, 225, 55, 380, 317, 384, 122, 311, 320, 300, 348, 391, 100, 113, 307, 163, 206, 386, 164, 44, 376, 199, 82, 287, 390, 404, 233, 413, 48, 129, 306, 399, 105, 31, 131, 72, 190, 271, 124, 63, 371, 418, 332, 319, 32, 258, 231, 394, 267, 208, 174, 77, 302, 54, 88, 78, 88, 104, 350, 37, 45, 262, 385, 149, 371, 272]),
  (denseTerms [98, 315, 186, 322, 419, 414, 92, 35, 152, 345, 202, 349, 380, 168, 215, 98, 234, 312, 143, 330, 352, 381, 103, 177, 190, 212, 383, 172, 173, 108, 158, 112, 260, 90, 65, 356, 270, 349, 106, 261, 333, 196, 165, 357, 222, 17, 50, 283, 124, 130, 108, 109, 275, 416, 378, 253, 159, 367, 145, 392, 110, 175, 354, 382, 227, 23, 192, 408, 13, 250, 98, 14, 154, 27, 113, 340, 272]),
  (denseTerms [120, 140, 352, 57, 344, 145, 134, 160, 236, 266, 320, 338, 2, 126, 119, 257, 155, 333, 331, 152, 242, 133, 60, 153, 118, 144, 105, 190, 37, 332, 24, 170, 288, 328, 363, 228, 59, 391, 140, 8, 171, 22, 204, 85, 281, 417, 58, 5, 417, 260, 147, 376, 364, 153, 393, 307, 275, 49, 150, 246, 249, 308, 21, 26, 42, 334, 311, 308, 318, 224, 190, 39, 189, 320, 375, 282, 321]),
  (denseTerms [182, 293, 2, 402, 43, 159, 116, 97, 49, 62, 221, 316, 72, 267, 382, 316, 129, 104, 116, 50, 54, 88, 283, 91, 151, 412, 291, 176, 196, 143, 218, 210, 176, 265, 11, 370, 357, 88, 198, 125, 123, 314, 247, 70, 242, 88, 329, 163, 4, 257, 210, 420, 52, 248, 274, 146, 225, 348, 370, 404, 152, 55, 276, 174, 399, 47, 156, 184, 142, 226, 310, 161, 349, 342, 10, 420, 260]),
  (denseTerms [104, 198, 31, 367, 159, 386, 1, 286, 125, 260, 369, 408, 213, 252, 356, 263, 417, 201, 180, 374, 313, 353, 57, 91, 345, 105, 178, 309, 101, 372, 105, 313, 109, 180, 372, 282, 23, 148, 268, 407, 245, 88, 371, 9, 145, 187, 367, 139, 217, 54, 277, 294, 349, 309, 120, 301, 363, 339, 152, 75, 373, 417, 78, 374, 298, 135, 322, 371, 409, 68, 136, 417, 96, 312, 156, 28, 92]),
  (denseTerms [198, 29, 135, 270, 170, 348, 304, 291, 352, 212, 120, 36, 332, 275, 217, 352, 402, 156, 273, 74, 58, 291, 370, 201, 267, 143, 34, 12, 214, 75, 44, 266, 375, 309, 258, 365, 38, 344, 409, 21, 348, 177, 214, 57, 176, 7, 213, 268, 179, 358, 320, 385, 396, 168, 221, 354, 157, 348, 251, 119, 366, 307, 180, 138, 58, 61, 393, 84, 296, 66, 126, 271, 122, 333, 215, 308, 166]),
  (denseTerms [287, 67, 256, 39, 280, 385, 211, 18, 402, 34, 211, 141, 211, 227, 182, 404, 418, 304, 272, 164, 130, 73, 345, 410, 102, 273, 311, 124, 39, 243, 348, 101, 314, 144, 374, 119, 293, 45, 185, 127, 0, 69, 44, 184, 259, 309, 119, 217, 188, 11, 155, 305, 417, 143, 254, 270, 286, 144, 322, 7, 108, 152, 320, 92, 319, 144, 372, 288, 355, 328, 237, 247, 108, 413, 394, 178, 367]),
  (denseTerms [323, 253, 149, 259, 355, 357, 38, 59, 290, 288, 345, 2, 371, 307, 349, 188, 153, 384, 246, 2, 363, 244, 231, 261, 139, 276, 151, 7, 121, 320, 172, 89, 22, 339, 86, 291, 105, 390, 138, 158, 362, 249, 227, 15, 249, 226, 175, 349, 132, 275, 296, 0, 9, 106, 232, 32, 296, 197, 29, 195, 281, 151, 206, 81, 417, 239, 229, 289, 89, 142, 156, 64, 27, 309, 289, 308, 101]),
  (denseTerms [135, 383, 420, 377, 373, 336, 262, 365, 79, 42, 33, 251, 143, 202, 115, 185, 412, 177, 208, 212, 397, 369, 342, 18, 24, 390, 268, 16, 157, 18, 181, 295, 0, 377, 111, 416, 92, 35, 26, 340, 120, 294, 314, 398, 404, 206, 330, 415, 80, 266, 401, 259, 25, 51, 344, 295, 162, 359, 295, 419, 416, 311, 348, 202, 281, 88, 214, 206, 279, 193, 246, 120, 243, 226, 374, 241, 222]),
  (denseTerms [389, 20, 172, 97, 7, 369, 15, 29, 128, 23, 370, 195, 65, 250, 56, 290, 6, 321, 229, 12, 343, 223, 332, 406, 369, 394, 416, 192, 243, 222, 118, 405, 294, 38, 312, 401, 355, 270, 399, 10, 70, 385, 383, 285, 246, 141, 17, 334, 75, 73, 270, 381, 255, 233, 375, 84, 294, 50, 326, 370, 321, 179, 328, 242, 386, 142, 371, 393, 9, 28, 99, 240, 351, 310, 181, 68, 91]),
  (denseTerms [329, 239, 95, 262, 348, 359, 163, 364, 173, 413, 39, 359, 415, 189, 196, 340, 350, 167, 271, 281, 154, 223, 100, 332, 162, 297, 155, 119, 55, 359, 399, 256, 297, 277, 43, 231, 183, 96, 305, 208, 143, 65, 16, 400, 66, 172, 53, 202, 384, 386, 80, 301, 330, 78, 404, 141, 198, 131, 335, 119, 154, 253, 345, 269, 209, 115, 292, 328, 155, 5, 124, 280, 217, 307, 337, 418, 209]),
  (denseTerms [136, 99, 154, 401, 314, 324, 362, 316, 210, 220, 321, 145, 223, 360, 365, 359, 378, 398, 17, 168, 197, 95, 375, 192, 14, 411, 395, 345, 212, 25, 210, 94, 408, 135, 197, 334, 409, 360, 95, 369, 375, 298, 15, 322, 21, 348, 174, 28, 408, 134, 334, 224, 312, 219, 320, 312, 390, 127, 57, 334, 263, 28, 333, 186, 6, 53, 119, 170, 284, 405, 229, 381, 167, 1, 49, 316, 317]),
  (denseTerms [118, 240, 396, 354, 290, 149, 315, 411, 152, 299, 169, 348, 101, 384, 418, 9, 8, 235, 71, 203, 216, 250, 93, 408, 255, 13, 413, 99, 167, 181, 76, 339, 23, 303, 209, 291, 59, 332, 363, 4, 8, 411, 161, 319, 258, 328, 167, 299, 224, 229, 316, 336, 167, 392, 117, 347, 115, 346, 199, 176, 396, 180, 340, 242, 135, 125, 369, 74, 95, 380, 257, 93, 146, 298, 311, 43, 112]),
  (denseTerms [340, 343, 384, 249, 382, 114, 213, 246, 271, 359, 402, 414, 333, 404, 296, 344, 307, 274, 87, 26, 4, 307, 109, 269, 294, 379, 388, 418, 310, 406, 383, 164, 329, 180, 60, 282, 273, 393, 259, 261, 48, 417, 281, 291, 381, 51, 362, 249, 401, 223, 156, 182, 133, 304, 45, 362, 76, 13, 358, 286, 76, 367, 35, 326, 147, 129, 418, 108, 226, 212, 378, 298, 414, 420, 276, 118, 171]),
  (denseTerms [377, 372, 151, 403, 114, 327, 26, 134, 222, 37, 310, 240, 270, 153, 251, 159, 85, 264, 191, 76, 147, 62, 303, 257, 117, 23, 226, 330, 360, 181, 165, 145, 399, 395, 176, 304, 96, 61, 255, 31, 197, 300, 194, 365, 332, 195, 368, 274, 260, 12, 279, 164, 235, 186, 114, 407, 278, 94, 350, 263, 191, 99, 412, 400, 386, 276, 52, 271, 75, 219, 155, 314, 231, 202, 278, 215, 158]),
  (denseTerms [205, 114, 83, 81, 205, 3, 350, 90, 117, 62, 154, 129, 263, 415, 221, 58, 76, 374, 312, 191, 119, 217, 312, 143, 162, 319, 294, 341, 365, 365, 252, 142, 132, 201, 204, 13, 33, 134, 268, 385, 304, 168, 46, 411, 126, 310, 292, 13, 224, 99, 371, 146, 405, 72, 18, 291, 347, 8, 250, 174, 212, 348, 131, 326, 177, 387, 305, 314, 199, 256, 343, 155, 365, 414, 37, 185, 317]),
  (denseTerms [205, 122, 339, 333, 248, 171, 291, 414, 118, 114, 52, 373, 178, 221, 152, 187, 283, 62, 328, 185, 227, 271, 279, 147, 299, 240, 391, 219, 404, 381, 269, 406, 354, 3, 163, 154, 131, 364, 179, 211, 135, 209, 35, 237, 101, 258, 307, 2, 234, 95, 69, 84, 160, 300, 13, 167, 29, 127, 365, 404, 270, 202, 244, 25, 157, 384, 19, 57, 324, 392, 265, 129, 396, 377, 53, 74, 100]),
  (denseTerms [185, 277, 26, 256, 70, 101, 268, 147, 320, 130, 151, 325, 376, 10, 331, 338, 65, 156, 369, 370, 319, 336, 227, 313, 403, 415, 284, 4, 184, 73, 308, 318, 178, 287, 188, 112, 177, 90, 399, 405, 330, 229, 237, 354, 61, 130, 165, 181, 58, 196, 218, 337, 82, 143, 265, 152, 304, 368, 267, 367, 85, 252, 335, 43, 346, 348, 227, 149, 98, 369, 80, 272, 332, 95, 347, 206, 299]),
  (denseTerms [391, 195, 296, 27, 338, 240, 192, 318, 289, 196, 102, 249, 297, 103, 155, 208, 188, 260, 197, 340, 353, 143, 282, 286, 300, 185, 319, 236, 269, 257, 192, 333, 265, 15, 21, 287, 8, 377, 312, 285, 163, 340, 123, 387, 346, 0, 308, 119, 293, 54, 185, 310, 211, 303, 63, 310, 288, 354, 322, 98, 389, 374, 332, 190, 127, 128, 187, 335, 341, 344, 206, 1, 95, 315, 16, 122, 58]),
  (denseTerms [93, 6, 15, 232, 220, 120, 289, 60, 121, 156, 88, 92, 73, 295, 238, 259, 193, 96, 191, 218, 26, 286, 399, 215, 270, 216, 72, 279, 259, 36, 233, 242, 58, 211, 366, 362, 0, 353, 37, 234, 247, 92, 394, 338, 239, 209, 66, 51, 311, 257, 270, 260, 207, 1, 83, 245, 44, 288, 339, 230, 189, 311, 157, 329, 222, 223, 201, 325, 334, 43, 48, 181, 184, 410, 204, 262, 70]),
  (denseTerms [59, 356, 100, 286, 361, 355, 284, 181, 244, 100, 302, 61, 128, 180, 37, 251, 385, 280, 251, 151, 135, 105, 268, 342, 129, 59, 308, 372, 237, 5, 67, 227, 82, 149, 394, 249, 76, 370, 87, 200, 119, 392, 198, 162, 284, 413, 319, 223, 1, 52, 89, 333, 331, 323, 332, 222, 373, 27, 245, 90, 213, 33, 289, 218, 161, 290, 342, 304, 248, 45, 78, 152, 352, 373, 286, 353, 295]),
  (denseTerms [44, 173, 301, 13, 39, 347, 10, 412, 257, 292, 115, 186, 228, 292, 27, 304, 311, 110, 126, 141, 357, 140, 129, 244, 134, 145, 414, 77, 195, 197, 405, 206, 323, 361, 333, 377, 128, 307, 407, 72, 194, 158, 87, 415, 278, 293, 304, 185, 144, 291, 201, 398, 168, 97, 244, 106, 323, 411, 169, 27, 33, 416, 238, 38, 272, 5, 368, 21, 411, 139, 258, 380, 39, 408, 58, 36, 4]),
  (denseTerms [158, 279, 94, 233, 325, 387, 180, 35, 45, 307, 166, 280, 159, 100, 386, 81, 0, 258, 127, 243, 280, 92, 107, 184, 191, 359, 352, 239, 139, 373, 242, 332, 349, 41, 299, 300, 182, 347, 13, 354, 295, 176, 358, 233, 103, 325, 151, 77, 81, 321, 138, 282, 208, 160, 397, 95, 151, 151, 311, 315, 344, 279, 310, 159, 303, 47, 374, 162, 343, 125, 347, 139, 290, 149, 253, 369, 150]),
  (denseTerms [279, 327, 284, 164, 132, 276, 396, 187, 268, 121, 196, 389, 379, 213, 319, 372, 106, 151, 151, 203, 31, 102, 107, 87, 395, 134, 159, 88, 132, 26, 413, 193, 159, 100, 368, 374, 44, 155, 293, 406, 332, 233, 280, 329, 67, 386, 184, 321, 370, 362, 16, 210, 242, 379, 343, 110, 179, 297, 56, 294, 378, 114, 38, 396, 91, 111, 106, 329, 257, 158, 354, 397, 389, 187, 247, 57, 17]),
  (denseTerms [376, 114, 215, 50, 243, 227, 244, 12, 380, 346, 359, 361, 99, 66, 243, 288, 256, 166, 210, 393, 94, 153, 345, 57, 33, 412, 346, 305, 186, 233, 348, 406, 208, 177, 257, 138, 192, 215, 324, 82, 3, 295, 115, 1, 331, 269, 404, 397, 313, 335, 83, 18, 367, 150, 231, 307, 406, 175, 345, 89, 83, 128, 19, 316, 240, 73, 226, 315, 53, 60, 328, 153, 132, 297, 131, 183, 8]),
  (denseTerms [413, 365, 284, 248, 342, 191, 288, 393, 414, 69, 327, 209, 142, 187, 241, 190, 370, 309, 159, 59, 225, 69, 75, 241, 420, 62, 20, 44, 80, 96, 113, 13, 38, 47, 124, 205, 14, 96, 0, 195, 87, 254, 73, 38, 330, 101, 14, 402, 418, 155, 64, 392, 102, 252, 381, 56, 371, 180, 20, 318, 113, 135, 288, 167, 381, 273, 71, 192, 35, 312, 118, 45, 189, 59, 16, 22, 95]),
  (denseTerms [63, 154, 189, 9, 300, 155, 59, 75, 49, 229, 245, 35, 89, 362, 272, 183, 342, 205, 275, 229, 19, 250, 224, 168, 223, 323, 39, 199, 390, 266, 189, 343, 273, 74, 244, 13, 152, 82, 42, 63, 243, 171, 83, 418, 201, 306, 214, 96, 294, 92, 29, 14, 413, 299, 362, 188, 338, 32, 349, 64, 220, 179, 155, 324, 270, 91, 249, 196, 265, 312, 53, 235, 391, 384, 417, 417, 126]),
  (denseTerms [78, 139, 385, 47, 23, 85, 268, 368, 205, 364, 367, 384, 289, 174, 279, 20, 188, 214, 89, 407, 218, 270, 162, 328, 16, 93, 72, 241, 287, 67, 300, 178, 412, 248, 11, 287, 392, 38, 400, 13, 411, 90, 313, 34, 371, 20, 232, 357, 125, 371, 132, 35, 63, 325, 383, 198, 279, 357, 320, 111, 161, 191, 81, 317, 404, 41, 375, 15, 286, 290, 106, 363, 282, 271, 182, 301, 338]),
  (denseTerms [318, 185, 352, 354, 195, 77, 303, 290, 64, 370, 404, 26, 200, 130, 248, 260, 260, 331, 215, 16, 102, 237, 114, 411, 253, 272, 117, 218, 17, 4, 238, 133, 47, 160, 244, 341, 207, 7, 44, 395, 303, 394, 365, 263, 144, 399, 204, 29, 224, 120, 367, 201, 36, 59, 297, 298, 216, 267, 420, 60, 289, 110, 257, 274, 160, 185, 236, 121, 396, 50, 97, 149, 8, 381, 175, 53, 321]),
  (denseTerms [371, 288, 360, 342, 150, 47, 254, 34, 408, 174, 333, 13, 409, 163, 41, 123, 98, 397, 181, 308, 353, 195, 266, 98, 14, 357, 258, 88, 192, 365, 377, 62, 241, 419, 11, 235, 401, 387, 186, 278, 365, 259, 44, 359, 80, 316, 369, 54, 133, 67, 393, 365, 9, 191, 356, 217, 187, 132, 115, 180, 221, 334, 396, 99, 163, 232, 359, 170, 373, 292, 84, 262, 1, 185, 339, 53, 287]),
  (denseTerms [190, 196, 143, 405, 354, 44, 192, 394, 175, 59, 283, 215, 116, 152, 257, 323, 317, 274, 243, 391, 226, 44, 8, 292, 141, 81, 328, 38, 388, 125, 64, 50, 102, 263, 7, 319, 357, 47, 258, 2, 95, 78, 398, 184, 420, 181, 217, 387, 136, 153, 12, 106, 364, 119, 292, 294, 119, 203, 22, 401, 241, 145, 87, 271, 194, 145, 40, 185, 243, 241, 412, 157, 270, 405, 25, 420, 174]),
  (denseTerms [358, 122, 77, 381, 151, 147, 236, 296, 417, 356, 370, 51, 273, 358, 321, 213, 346, 6, 275, 397, 128, 185, 218, 335, 366, 15, 379, 224, 382, 239, 58, 266, 191, 371, 313, 350, 322, 136, 146, 74, 203, 304, 100, 41, 238, 217, 203, 316, 373, 50, 108, 60, 372, 109, 84, 372, 258, 3, 320, 120, 51, 249, 384, 277, 51, 266, 35, 304, 74, 340, 237, 162, 84, 146, 158, 281, 342]),
  (denseTerms [324, 2, 222, 3, 25, 235, 16, 393, 152, 291, 353, 333, 176, 344, 312, 381, 235, 309, 287, 43, 333, 234, 14, 359, 123, 175, 6, 371, 86, 93, 88, 109, 243, 248, 326, 403, 109, 281, 24, 32, 117, 247, 26, 87, 99, 262, 120, 298, 87, 77, 315, 177, 396, 144, 217, 77, 86, 284, 196, 420, 239, 134, 386, 60, 380, 284, 353, 170, 44, 20, 308, 148, 132, 74, 313, 198, 146]),
  (denseTerms [240, 144, 51, 210, 281, 207, 272, 228, 194, 25, 323, 32, 415, 97, 11, 269, 77, 104, 11, 33, 81, 105, 27, 357, 155, 290, 245, 230, 281, 391, 378, 85, 256, 390, 156, 132, 21, 215, 412, 355, 247, 188, 357, 123, 153, 196, 36, 111, 87, 229, 86, 209, 193, 102, 248, 342, 370, 265, 352, 223, 232, 348, 347, 67, 231, 138, 385, 339, 396, 327, 86, 31, 5, 106, 125, 396, 93]),
  (denseTerms [101, 202, 345, 64, 383, 121, 205, 30, 124, 231, 108, 154, 160, 266, 162, 359, 102, 39, 15, 405, 66, 215, 339, 181, 327, 417, 364, 344, 294, 18, 45, 78, 70, 128, 405, 405, 399, 197, 96, 356, 186, 320, 108, 386, 202, 358, 363, 208, 38, 381, 146, 118, 354, 209, 27, 152, 387, 276, 408, 50, 380, 358, 229, 201, 419, 256, 108, 30, 413, 332, 372, 308, 125, 317, 131, 304, 186]),
  (denseTerms [165, 323, 305, 80, 186, 95, 212, 31, 363, 347, 8, 352, 85, 215, 58, 335, 382, 385, 255, 408, 343, 13, 377, 158, 167, 400, 312, 129, 146, 164, 211, 0, 375, 255, 284, 331, 39, 205, 68, 255, 418, 39, 97, 291, 357, 134, 74, 228, 288, 413, 93, 91, 270, 91, 382, 18, 73, 188, 263, 319, 173, 112, 29, 309, 237, 200, 284, 359, 382, 140, 93, 213, 237, 241, 291, 177, 285]),
  (denseTerms [352, 147, 157, 51, 62, 82, 263, 300, 390, 303, 376, 405, 142, 28, 342, 51, 323, 273, 88, 131, 320, 341, 298, 342, 319, 412, 322, 20, 260, 50, 318, 297, 209, 279, 414, 274, 31, 165, 40, 270, 155, 399, 40, 256, 407, 68, 80, 341, 34, 336, 412, 142, 243, 305, 158, 237, 392, 140, 272, 332, 30, 304, 356, 69, 379, 138, 203, 74, 396, 154, 416, 266, 116, 364, 224, 260, 159]),
  (denseTerms [365, 163, 220, 92, 207, 173, 58, 102, 316, 47, 14, 343, 307, 323, 160, 67, 182, 200, 35, 114, 190, 224, 353, 236, 116, 189, 191, 163, 285, 83, 242, 180, 114, 192, 28, 338, 238, 181, 373, 126, 72, 327, 136, 305, 309, 298, 46, 258, 318, 18, 25, 94, 135, 194, 267, 42, 65, 334, 165, 332, 4, 100, 320, 22, 145, 124, 49, 353, 144, 51, 272, 67, 54, 253, 291, 323, 247]),
  (denseTerms [387, 245, 176, 378, 336, 64, 349, 347, 410, 249, 310, 80, 325, 134, 23, 159, 68, 248, 202, 149, 273, 281, 25, 328, 322, 150, 37, 148, 224, 265, 371, 150, 412, 186, 351, 182, 75, 152, 53, 311, 5, 117, 111, 203, 286, 351, 121, 19, 120, 170, 285, 129, 84, 240, 328, 243, 329, 204, 113, 6, 389, 179, 92, 58, 44, 153, 317, 46, 73, 156, 130, 167, 155, 243, 294, 243, 217]),
  (denseTerms [65, 197, 328, 206, 335, 216, 192, 74, 137, 166, 353, 270, 109, 300, 307, 133, 340, 121, 392, 230, 41, 141, 122, 419, 52, 359, 11, 251, 165, 78, 186, 176, 248, 291, 383, 323, 160, 220, 136, 315, 343, 48, 250, 66, 303, 246, 372, 413, 61, 37, 186, 369, 126, 245, 222, 167, 406, 155, 26, 239, 321, 184, 204, 20, 63, 63, 232, 213, 106, 282, 375, 81, 255, 235, 178, 383, 152]),
  (denseTerms [14, 117, 372, 274, 311, 111, 351, 74, 322, 400, 248, 408, 133, 74, 191, 152, 413, 217, 186, 32, 246, 114, 217, 50, 224, 312, 104, 26, 276, 241, 142, 75, 47, 334, 230, 407, 260, 104, 242, 67, 337, 43, 23, 328, 49, 412, 99, 82, 34, 300, 362, 98, 384, 135, 92, 325, 364, 40, 304, 351, 176, 83, 9, 194, 337, 356, 236, 343, 242, 407, 187, 220, 114, 328, 316, 232, 400]),
  (denseTerms [350, 92, 230, 265, 168, 96, 316, 93, 124, 93, 122, 409, 139, 319, 377, 98, 276, 190, 160, 420, 383, 383, 397, 214, 47, 166, 4, 408, 290, 92, 275, 336, 206, 102, 117, 108, 52, 282, 325, 244, 173, 326, 80, 242, 145, 253, 116, 140, 178, 83, 74, 400, 136, 323, 38, 63, 61, 71, 189, 145, 50, 219, 114, 4, 217, 13, 87, 128, 353, 227, 216, 123, 284, 34, 420, 336, 12]),
  (denseTerms [76, 49, 111, 166, 60, 62, 173, 220, 372, 314, 12, 273, 347, 11, 333, 38, 51, 60, 397, 416, 43, 3, 402, 273, 280, 184, 303, 258, 278, 38, 308, 113, 301, 283, 38, 154, 329, 93, 98, 218, 375, 162, 326, 340, 11, 242, 267, 151, 274, 80, 49, 411, 87, 158, 147, 297, 83, 387, 32, 376, 233, 215, 351, 236, 367, 4, 12, 400, 371, 377, 139, 228, 66, 29, 108, 375, 134])
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private def remainders : Array Terms := #[
  [(1, 1)],
  (denseTerms [194, 64, 144, 179, 400, 420, 416, 11, 420, 41, 272, 246, 141, 338, 95, 412, 181, 399, 92, 189, 392, 412, 399, 276, 270, 194, 398, 16, 79, 66, 14, 254, 87, 217, 222, 234, 123, 387, 336, 99, 189, 382, 116, 27, 31, 341, 206, 47, 42, 360, 384, 176, 3, 190, 254, 312, 139, 381, 131, 36, 59, 98, 239, 386, 383, 95, 242, 316, 159, 98, 246, 298, 411, 243, 312, 116, 366]),
  (denseTerms [62, 414, 329, 67, 4, 69, 42, 385, 158, 129, 275, 414, 344, 374, 174, 318, 80, 225, 347, 53, 211, 414, 82, 335, 38, 340, 207, 57, 7, 163, 390, 347, 275, 76, 415, 251, 193, 363, 49, 379, 186, 375, 355, 212, 118, 290, 374, 202, 259, 23, 377, 236, 139, 269, 237, 309, 222, 202, 1, 235, 96, 87, 111, 379, 92, 37, 115, 283, 53, 253, 137, 394, 14, 394, 416, 215, 328]),
  (denseTerms [185, 413, 290, 257, 323, 202, 250, 64, 95, 149, 202, 51, 55, 236, 365, 54, 402, 68, 22, 282, 138, 399, 418, 183, 200, 311, 93, 201, 26, 99, 357, 82, 332, 276, 392, 70, 305, 369, 198, 306, 293, 42, 74, 207, 337, 315, 325, 227, 313, 314, 108, 66, 187, 221, 159, 71, 305, 239, 411, 399, 41, 134, 128, 24, 309, 328, 31, 393, 115, 406, 361, 189, 413, 142, 308, 350, 178]),
  (denseTerms [345, 76, 87, 259, 400, 264, 15, 330, 99, 244, 48, 316, 287, 115, 297, 72, 138, 115, 167, 15, 196, 109, 87, 278, 180, 192, 245, 164, 209, 271, 405, 387, 364, 399, 46, 411, 90, 293, 224, 418, 244, 117, 419, 148, 409, 410, 177, 171, 179, 187, 420, 27, 130, 304, 223, 121, 54, 303, 175, 128, 344, 336, 21, 245, 92, 353, 194, 149, 250, 196, 291, 211, 185, 82, 157, 94, 104]),
  (denseTerms [127, 292, 180, 169, 288, 336, 345, 127, 197, 396, 175, 123, 68, 85, 398, 262, 414, 263, 35, 291, 409, 219, 289, 131, 92, 18, 300, 393, 382, 36, 228, 309, 186, 233, 300, 310, 304, 28, 39, 349, 42, 17, 247, 57, 27, 106, 48, 283, 32, 65, 376, 364, 72, 298, 223, 83, 308, 132, 97, 243, 214, 392, 352, 350, 91, 5, 37, 174, 303, 153, 168, 210, 23, 404, 67, 149, 62]),
  (denseTerms [81, 230, 143, 117, 104, 191, 93, 175, 349, 375, 225, 185, 185, 310, 120, 374, 136, 169, 412, 61, 312, 396, 303, 80, 160, 67, 2, 306, 374, 164, 5, 59, 353, 329, 170, 334, 5, 84, 296, 55, 114, 412, 31, 20, 0, 157, 124, 347, 328, 370, 383, 78, 135, 350, 216, 362, 369, 164, 62, 302, 53, 180, 11, 357, 407, 376, 332, 102, 93, 72, 100, 133, 134, 243, 163, 343, 130]),
  (denseTerms [285, 308, 159, 236, 141, 240, 64, 165, 171, 345, 238, 80, 412, 367, 282, 29, 307, 213, 365, 51, 329, 275, 305, 178, 112, 133, 351, 89, 148, 395, 328, 376, 200, 338, 222, 0, 110, 240, 390, 18, 1, 79, 365, 1, 189, 48, 107, 35, 291, 274, 155, 25, 416, 386, 375, 408, 405, 60, 108, 115, 402, 374, 172, 7, 180, 129, 340, 91, 415, 24, 111, 336, 168, 124, 42, 244, 336]),
  (denseTerms [338, 416, 18, 249, 40, 374, 400, 343, 351, 99, 241, 100, 94, 203, 9, 244, 32, 345, 122, 85, 76, 253, 347, 25, 206, 299, 377, 271, 82, 254, 110, 124, 396, 260, 62, 267, 407, 340, 323, 345, 110, 236, 351, 194, 278, 67, 354, 53, 274, 7, 132, 349, 243, 145, 351, 205, 247, 196, 19, 401, 402, 381, 335, 196, 346, 318, 11, 261, 110, 274, 376, 270, 307, 252, 12, 302, 69]),
  (denseTerms [202, 99, 2, 322, 307, 179, 349, 160, 165, 417, 8, 154, 28, 254, 170, 86, 346, 257, 294, 406, 400, 377, 417, 185, 210, 239, 332, 18, 111, 145, 127, 373, 119, 0, 375, 187, 53, 193, 106, 87, 136, 204, 277, 353, 197, 208, 96, 216, 31, 326, 46, 263, 351, 192, 35, 286, 419, 364, 109, 395, 305, 80, 288, 333, 311, 107, 122, 4, 389, 396, 200, 248, 396, 358, 101, 16, 288]),
  (denseTerms [239, 301, 190, 188, 221, 199, 289, 25, 281, 230, 331, 233, 288, 67, 146, 354, 18, 50, 4, 283, 333, 324, 8, 227, 329, 119, 156, 342, 116, 392, 192, 302, 352, 82, 316, 34, 47, 310, 286, 236, 91, 408, 143, 191, 109, 203, 256, 97, 61, 182, 277, 118, 257, 290, 211, 335, 127, 197, 409, 226, 198, 359, 418, 166, 194, 89, 216, 40, 397, 72, 148, 290, 331, 324, 228, 104, 88]),
  (denseTerms [187, 153, 228, 130, 83, 71, 267, 152, 168, 195, 95, 51, 76, 282, 45, 94, 178, 391, 101, 28, 16, 239, 368, 113, 184, 83, 91, 399, 311, 112, 11, 380, 87, 359, 86, 207, 284, 330, 199, 389, 355, 91, 73, 18, 49, 117, 410, 65, 302, 130, 286, 129, 317, 164, 29, 188, 92, 238, 416, 188, 318, 267, 356, 419, 108, 417, 75, 322, 232, 415, 293, 188, 210, 379, 130, 251, 158]),
  (denseTerms [240, 111, 75, 306, 34, 131, 158, 291, 106, 261, 252, 210, 52, 273, 213, 170, 365, 117, 97, 291, 327, 143, 183, 95, 85, 55, 121, 236, 218, 356, 132, 22, 321, 139, 286, 354, 339, 385, 413, 273, 357, 198, 403, 68, 390, 374, 5, 124, 231, 28, 259, 298, 331, 58, 18, 316, 342, 21, 347, 54, 176, 360, 85, 314, 279, 52, 284, 9, 7, 71, 88, 318, 403, 371, 384, 56, 64]),
  (denseTerms [202, 344, 193, 401, 64, 143, 187, 56, 130, 158, 303, 28, 366, 398, 312, 182, 216, 408, 70, 341, 96, 221, 129, 0, 389, 183, 98, 106, 109, 266, 80, 404, 368, 78, 286, 44, 189, 307, 59, 340, 128, 33, 64, 214, 101, 397, 394, 405, 188, 360, 259, 7, 172, 143, 102, 95, 1, 71, 212, 270, 266, 345, 138, 365, 250, 346, 275, 112, 171, 74, 280, 94, 204, 391, 370, 378, 310]),
  (denseTerms [316, 13, 113, 217, 163, 212, 354, 167, 53, 168, 405, 37, 278, 11, 28, 383, 81, 97, 269, 388, 48, 273, 190, 82, 208, 55, 303, 174, 256, 296, 372, 158, 339, 347, 281, 356, 29, 360, 166, 69, 145, 145, 144, 196, 388, 269, 310, 288, 201, 12, 115, 333, 280, 352, 75, 164, 96, 81, 217, 127, 252, 51, 165, 118, 216, 132, 318, 72, 64, 420, 65, 62, 218, 246, 216, 359, 145]),
  (denseTerms [36, 354, 178, 297, 114, 30, 153, 304, 12, 224, 343, 38, 90, 252, 107, 5, 257, 160, 15, 343, 70, 312, 177, 136, 45, 273, 47, 130, 201, 294, 373, 47, 74, 234, 235, 68, 131, 379, 203, 333, 15, 9, 140, 98, 178, 191, 150, 158, 332, 246, 55, 264, 135, 222, 196, 102, 372, 153, 248, 267, 4, 139, 248, 88, 182, 205, 297, 57, 244, 315, 142, 133, 298, 104, 282, 215, 297]),
  (denseTerms [248, 311, 396, 362, 164, 346, 220, 116, 96, 136, 102, 276, 172, 215, 125, 200, 119, 134, 207, 9, 49, 136, 310, 98, 35, 391, 102, 29, 416, 44, 171, 226, 419, 174, 103, 215, 242, 283, 414, 182, 174, 292, 260, 133, 62, 102, 23, 156, 407, 56, 44, 342, 216, 355, 164, 404, 216, 232, 14, 263, 304, 271, 408, 228, 154, 412, 126, 126, 374, 245, 157, 181, 274, 395, 318, 146, 71]),
  (denseTerms [191, 331, 401, 27, 156, 247, 384, 63, 314, 199, 111, 200, 6, 54, 56, 275, 288, 281, 382, 197, 66, 6, 170, 93, 204, 39, 296, 32, 192, 225, 181, 244, 139, 347, 49, 68, 306, 22, 42, 319, 304, 210, 62, 287, 331, 357, 263, 330, 90, 321, 171, 165, 315, 248, 353, 416, 325, 52, 266, 373, 168, 180, 381, 188, 166, 97, 127, 88, 66, 337, 225, 302, 285, 73, 44, 369, 162]),
  (denseTerms [313, 295, 346, 143, 30, 297, 231, 345, 223, 110, 365, 74, 341, 138, 379, 8, 341, 105, 272, 178, 344, 28, 87, 342, 337, 343, 29, 119, 239, 74, 420, 34, 146, 121, 103, 201, 395, 271, 381, 131, 147, 191, 311, 108, 65, 2, 417, 87, 4, 69, 189, 101, 363, 184, 230, 301, 106, 176, 234, 333, 376, 370, 103, 132, 321, 245, 353, 261, 13, 378, 386, 261, 154, 115, 237, 7, 76]),
  (denseTerms [291, 117, 179, 356, 205, 110, 197, 149, 382, 201, 221, 126, 190, 355, 253, 43, 320, 247, 283, 186, 32, 203, 24, 8, 146, 107, 232, 374, 57, 377, 398, 42, 101, 70, 397, 150, 139, 84, 20, 124, 396, 62, 71, 45, 325, 269, 318, 295, 54, 384, 36, 290, 43, 252, 191, 279, 379, 419, 51, 244, 402, 388, 298, 375, 77, 390, 292, 274, 91, 27, 89, 21, 330, 50, 31, 180, 240]),
  (denseTerms [177, 356, 419, 360, 51, 378, 276, 268, 292, 78, 340, 332, 78, 13, 323, 199, 418, 260, 102, 180, 347, 11, 59, 395, 272, 182, 126, 93, 251, 102, 16, 187, 384, 141, 105, 212, 123, 417, 247, 69, 399, 376, 408, 176, 48, 144, 389, 339, 335, 340, 153, 32, 33, 90, 311, 162, 83, 296, 101, 254, 374, 404, 75, 356, 395, 338, 350, 24, 174, 9, 158, 188, 194, 110, 227, 74, 131]),
  (denseTerms [143, 353, 227, 337, 140, 370, 77, 67, 280, 244, 4, 204, 301, 200, 250, 352, 265, 14, 133, 311, 12, 202, 286, 139, 300, 148, 253, 305, 269, 405, 212, 100, 8, 371, 330, 350, 267, 208, 414, 45, 250, 67, 365, 402, 348, 202, 64, 6, 0, 108, 306, 36, 200, 263, 124, 137, 233, 320, 270, 358, 232, 298, 235, 272, 387, 174, 157, 88, 327, 194, 257, 0, 218, 403, 182, 45, 170]),
  (denseTerms [68, 22, 49, 31, 289, 230, 136, 417, 139, 89, 16, 390, 32, 363, 381, 157, 361, 372, 214, 288, 6, 248, 22, 303, 109, 72, 338, 389, 53, 362, 124, 225, 40, 325, 391, 218, 274, 114, 291, 235, 351, 335, 159, 353, 409, 12, 333, 84, 199, 338, 370, 412, 76, 162, 271, 133, 115, 159, 245, 369, 198, 219, 242, 330, 231, 234, 249, 83, 72, 68, 71, 361, 175, 408, 83, 112, 261]),
  (denseTerms [231, 144, 151, 178, 290, 375, 186, 56, 86, 336, 338, 313, 356, 100, 365, 113, 295, 353, 116, 42, 209, 74, 420, 84, 265, 361, 15, 40, 226, 89, 188, 7, 399, 272, 250, 44, 290, 107, 140, 407, 3, 369, 338, 394, 269, 42, 111, 394, 341, 157, 22, 248, 383, 409, 144, 63, 156, 183, 366, 17, 391, 68, 338, 48, 77, 354, 285, 202, 69, 288, 78, 148, 97, 28, 25, 248, 316]),
  (denseTerms [320, 348, 20, 328, 172, 300, 137, 97, 330, 151, 106, 234, 354, 212, 318, 367, 112, 18, 336, 360, 284, 375, 383, 345, 171, 272, 418, 272, 266, 407, 224, 235, 240, 283, 0, 414, 303, 251, 103, 87, 268, 199, 299, 339, 220, 228, 173, 105, 41, 413, 173, 187, 159, 305, 201, 158, 209, 115, 317, 310, 140, 412, 68, 128, 117, 353, 410, 131, 187, 13, 228, 316, 299, 254, 73, 123, 227]),
  (denseTerms [401, 396, 216, 147, 304, 12, 264, 154, 133, 406, 263, 143, 85, 316, 222, 408, 95, 408, 249, 126, 267, 37, 129, 388, 263, 309, 51, 5, 123, 76, 278, 400, 107, 37, 371, 58, 225, 213, 0, 67, 11, 177, 100, 201, 415, 353, 42, 82, 325, 9, 127, 44, 125, 387, 275, 313, 180, 157, 397, 378, 130, 356, 203, 271, 87, 6, 344, 372, 51, 340, 105, 394, 202, 303, 5, 359, 337]),
  (denseTerms [5, 52, 10, 392, 349, 250, 316, 33, 176, 180, 147, 270, 12, 137, 318, 290, 146, 402, 110, 381, 23, 126, 7, 17, 141, 22, 180, 68, 197, 154, 61, 300, 88, 257, 346, 195, 15, 303, 301, 237, 283, 140, 238, 407, 410, 149, 77, 178, 408, 286, 341, 259, 280, 111, 62, 41, 205, 159, 114, 267, 168, 140, 255, 115, 241, 383, 101, 414, 263, 184, 345, 384, 104, 313, 143, 333, 70]),
  (denseTerms [395, 307, 315, 259, 259, 201, 198, 410, 261, 277, 417, 352, 358, 138, 393, 218, 220, 234, 292, 133, 215, 360, 359, 104, 29, 170, 305, 217, 315, 361, 289, 8, 115, 199, 34, 302, 261, 102, 67, 37, 398, 218, 406, 117, 130, 212, 225, 324, 331, 29, 68, 406, 2, 225, 31, 90, 52, 51, 405, 289, 332, 176, 32, 36, 274, 314, 183, 205, 379, 383, 34, 54, 308, 281, 419, 307, 310]),
  (denseTerms [91, 212, 344, 35, 356, 408, 20, 217, 200, 337, 320, 269, 134, 7, 180, 127, 342, 282, 81, 409, 239, 17, 365, 8, 314, 386, 317, 66, 384, 283, 151, 53, 165, 41, 8, 159, 178, 142, 283, 113, 332, 136, 225, 93, 415, 113, 1, 362, 244, 281, 404, 265, 135, 345, 89, 408, 227, 3, 5, 253, 302, 115, 73, 76, 154, 295, 257, 348, 417, 315, 123, 260, 43, 379, 373, 257, 84]),
  (denseTerms [403, 325, 149, 371, 187, 380, 274, 352, 67, 58, 204, 154, 8, 266, 93, 312, 298, 93, 292, 413, 345, 38, 319, 84, 270, 174, 281, 403, 4, 190, 92, 65, 122, 130, 226, 277, 306, 211, 232, 84, 220, 289, 15, 417, 41, 401, 153, 3, 107, 88, 233, 285, 295, 57, 172, 13, 329, 3, 395, 118, 5, 190, 42, 272, 103, 21, 402, 257, 251, 126, 49, 344, 318, 290, 307, 69, 144]),
  (denseTerms [238, 395, 189, 110, 46, 332, 6, 285, 268, 303, 282, 8, 404, 371, 133, 236, 206, 322, 230, 400, 408, 270, 196, 312, 340, 4, 325, 2, 247, 206, 96, 128, 246, 278, 175, 382, 241, 113, 81, 178, 396, 134, 83, 3, 312, 320, 235, 314, 90, 70, 81, 188, 4, 417, 362, 371, 316, 177, 123, 417, 385, 111, 345, 270, 101, 92, 194, 120, 216, 99, 295, 332, 269, 154, 198, 135, 237]),
  (denseTerms [343, 47, 205, 32, 127, 340, 354, 119, 8, 146, 28, 226, 90, 250, 121, 15, 84, 408, 214, 411, 165, 45, 365, 104, 27, 367, 294, 143, 154, 25, 285, 34, 225, 152, 291, 26, 239, 16, 353, 160, 247, 265, 23, 314, 79, 222, 256, 347, 417, 1, 364, 0, 366, 238, 407, 163, 294, 91, 94, 76, 257, 207, 115, 54, 316, 376, 166, 327, 353, 47, 96, 225, 24, 271, 350, 233, 386]),
  (denseTerms [314, 242, 101, 164, 303, 122, 180, 91, 374, 186, 58, 353, 346, 211, 295, 393, 70, 416, 126, 236, 8, 61, 179, 225, 409, 241, 280, 133, 12, 17, 118, 349, 184, 79, 417, 273, 151, 368, 323, 177, 283, 195, 331, 130, 40, 369, 379, 34, 158, 238, 142, 400, 78, 360, 314, 191, 275, 52, 183, 110, 378, 308, 48, 357, 127, 328, 392, 225, 86, 14, 222, 255, 108, 198, 229, 138, 41]),
  (denseTerms [6, 398, 203, 39, 305, 40, 372, 164, 376, 13, 397, 222, 342, 286, 170, 187, 75, 69, 81, 412, 329, 335, 99, 223, 100, 63, 23, 412, 192, 104, 260, 400, 160, 336, 92, 363, 104, 292, 0, 142, 9, 342, 221, 381, 343, 69, 217, 261, 235, 4, 277, 61, 259, 118, 265, 14, 279, 3, 6, 269, 305, 342, 218, 93, 404, 377, 135, 297, 187, 118, 22, 313, 190, 218, 154, 369, 26]),
  (denseTerms [164, 19, 46, 254, 148, 184, 366, 93, 91, 294, 368, 231, 134, 268, 286, 333, 342, 107, 310, 306, 361, 221, 152, 49, 364, 103, 264, 240, 213, 148, 339, 117, 104, 269, 52, 290, 418, 101, 343, 7, 76, 145, 166, 243, 34, 210, 281, 401, 167, 327, 411, 58, 244, 120, 109, 361, 132, 309, 156, 173, 53, 378, 71, 194, 407, 411, 225, 140, 190, 364, 90, 250, 299, 111, 90, 372, 107]),
  (denseTerms [22, 191, 307, 251, 338, 220, 12, 175, 147, 71, 211, 56, 155, 166, 131, 45, 394, 9, 139, 327, 402, 227, 286, 30, 300, 78, 419, 35, 250, 137, 408, 406, 89, 93, 115, 300, 65, 113, 165, 115, 49, 34, 88, 218, 29, 114, 101, 111, 178, 392, 217, 16, 99, 317, 393, 40, 367, 131, 190, 25, 361, 21, 58, 179, 258, 6, 41, 309, 202, 335, 412, 229, 157, 2, 293, 194, 14]),
  (denseTerms [402, 377, 57, 167, 298, 328, 79, 395, 349, 68, 88, 255, 292, 253, 135, 62, 395, 231, 282, 266, 353, 341, 226, 85, 126, 128, 245, 111, 259, 270, 212, 52, 69, 241, 129, 130, 417, 282, 352, 368, 41, 235, 239, 87, 385, 43, 56, 212, 14, 371, 96, 125, 418, 308, 193, 32, 300, 9, 345, 242, 191, 373, 225, 21, 159, 418, 125, 5, 398, 159, 198, 80, 40, 100, 279, 230, 153]),
  (denseTerms [94, 18, 111, 335, 370, 353, 220, 345, 187, 255, 246, 363, 373, 14, 165, 316, 100, 349, 349, 135, 160, 76, 319, 155, 252, 228, 250, 10, 141, 35, 172, 317, 384, 420, 68, 125, 66, 15, 28, 326, 150, 219, 232, 252, 293, 386, 4, 335, 94, 108, 222, 233, 144, 276, 114, 198, 382, 228, 351, 294, 263, 108, 206, 62, 6, 382, 279, 394, 23, 224, 221, 109, 15, 54, 405, 325, 26]),
  (denseTerms [191, 80, 17, 32, 225, 225, 302, 75, 318, 339, 313, 214, 218, 100, 2, 60, 168, 40, 26, 102, 219, 125, 134, 240, 368, 371, 195, 291, 328, 336, 169, 420, 96, 311, 171, 220, 118, 370, 304, 36, 24, 90, 260, 154, 385, 413, 248, 175, 418, 216, 87, 266, 406, 22, 376, 380, 213, 214, 178, 188, 372, 339, 124, 306, 214, 211, 406, 285, 198, 5, 264, 357, 160, 379, 124, 55, 211]),
  (denseTerms [126, 84, 380, 222, 101, 407, 282, 291, 317, 51, 151, 375, 306, 254, 301, 364, 148, 34, 216, 282, 305, 111, 48, 97, 163, 58, 382, 370, 97, 75, 289, 35, 242, 368, 66, 233, 249, 378, 311, 378, 406, 221, 19, 173, 330, 17, 115, 418, 338, 358, 88, 45, 394, 246, 86, 328, 103, 128, 222, 193, 86, 152, 219, 45, 189, 162, 67, 173, 339, 140, 97, 271, 322, 251, 206, 239, 74]),
  (denseTerms [333, 364, 231, 230, 226, 141, 110, 400, 19, 370, 303, 407, 146, 276, 283, 384, 106, 174, 414, 140, 194, 237, 126, 405, 196, 30, 32, 142, 189, 65, 12, 40, 101, 335, 204, 354, 218, 323, 306, 374, 280, 391, 290, 117, 66, 265, 131, 360, 337, 338, 14, 362, 274, 242, 295, 170, 289, 225, 343, 272, 236, 397, 107, 63, 391, 374, 419, 361, 20, 282, 174, 62, 249, 234, 10, 375, 263]),
  (denseTerms [130, 194, 328, 297, 52, 393, 112, 411, 161, 72, 142, 213, 168, 103, 213, 399, 6, 181, 191, 258, 105, 245, 270, 100, 373, 182, 318, 178, 378, 237, 117, 408, 227, 118, 398, 312, 239, 24, 364, 209, 41, 189, 93, 211, 246, 368, 376, 391, 177, 171, 106, 35, 156, 294, 290, 288, 178, 112, 361, 364, 51, 188, 231, 147, 200, 199, 392, 279, 81, 383, 242, 407, 342, 302, 340, 376, 329]),
  (denseTerms [383, 393, 354, 168, 405, 178, 347, 191, 388, 144, 350, 351, 163, 11, 130, 266, 96, 29, 391, 45, 249, 164, 156, 413, 106, 65, 53, 1, 330, 356, 265, 242, 305, 262, 383, 292, 290, 194, 196, 211, 133, 286, 3, 288, 198, 140, 193, 168, 54, 69, 23, 251, 391, 114, 232, 32, 245, 173, 234, 363, 397, 410, 30, 77, 224, 112, 328, 396, 237, 199, 213, 78, 288, 350, 281, 353, 186]),
  (denseTerms [72, 417, 397, 224, 233, 73, 70, 82, 226, 388, 401, 45, 311, 221, 214, 47, 82, 405, 390, 183, 257, 378, 251, 215, 314, 281, 127, 197, 270, 134, 69, 26, 69, 159, 117, 357, 259, 355, 11, 75, 258, 210, 136, 374, 386, 242, 371, 80, 374, 244, 250, 245, 370, 347, 29, 274, 413, 374, 119, 310, 199, 177, 165, 56, 220, 13, 257, 136, 106, 261, 387, 274, 79, 119, 152, 393, 235]),
  (denseTerms [354, 1, 58, 290, 146, 4, 70, 13, 153, 192, 207, 382, 275, 219, 334, 173, 414, 125, 178, 83, 21, 108, 249, 90, 300, 314, 378, 385, 331, 341, 239, 234, 17, 199, 204, 235, 2, 172, 130, 353, 94, 219, 392, 24, 17, 371, 106, 135, 261, 231, 355, 228, 216, 41, 386, 218, 108, 231, 18, 327, 236, 385, 399, 371, 34, 398, 249, 139, 328, 268, 38, 222, 4, 257, 415, 298, 148]),
  (denseTerms [255, 420, 276, 396, 406, 142, 392, 302, 294, 313, 104, 88, 180, 241, 389, 275, 199, 318, 273, 54, 279, 203, 276, 159, 167, 122, 293, 207, 272, 219, 254, 262, 52, 20, 172, 216, 393, 5, 376, 132, 258, 158, 35, 388, 22, 74, 207, 61, 383, 387, 184, 9, 109, 195, 38, 97, 60, 359, 257, 160, 114, 290, 66, 313, 208, 370, 9, 262, 213, 233, 176, 347, 90, 146, 342, 154, 193]),
  (denseTerms [67, 132, 30, 155, 11, 10, 386, 46, 89, 69, 34, 399, 196, 263, 312, 94, 213, 302, 184, 117, 407, 345, 251, 230, 360, 109, 390, 111, 403, 12, 184, 144, 161, 200, 350, 351, 21, 1, 396, 92, 238, 374, 121, 385, 116, 244, 99, 6, 295, 8, 302, 140, 163, 169, 245, 28, 24, 348, 163, 386, 234, 293, 388, 49, 206, 88, 259, 207, 301, 272, 88, 21, 230, 220, 74, 162, 366]),
  (denseTerms [50, 366, 284, 189, 68, 417, 409, 343, 77, 122, 163, 300, 111, 10, 393, 255, 289, 414, 230, 163, 152, 146, 233, 292, 184, 380, 16, 14, 194, 160, 411, 412, 317, 323, 18, 386, 259, 113, 228, 288, 404, 165, 39, 117, 244, 21, 296, 416, 346, 38, 5, 319, 111, 55, 209, 302, 87, 302, 243, 264, 183, 235, 274, 145, 270, 34, 208, 211, 62, 321, 44, 50, 104, 7, 357, 85, 117]),
  (denseTerms [148, 18, 183, 203, 184, 287, 37, 99, 173, 5, 384, 360, 258, 152, 64, 335, 323, 139, 84, 310, 85, 8, 105, 165, 274, 109, 49, 413, 297, 15, 231, 325, 66, 82, 388, 128, 207, 234, 311, 240, 317, 391, 73, 244, 152, 117, 73, 158, 105, 108, 69, 285, 341, 179, 340, 279, 359, 127, 346, 368, 144, 249, 385, 340, 306, 146, 69, 67, 314, 227, 395, 202, 52, 314, 169, 385, 383]),
  (denseTerms [93, 32, 107, 142, 214, 164, 240, 39, 402, 235, 11, 5, 50, 379, 69, 256, 396, 403, 179, 121, 133, 118, 298, 258, 158, 173, 238, 129, 193, 224, 210, 315, 323, 101, 413, 403, 295, 48, 102, 82, 2, 310, 251, 135, 102, 91, 195, 307, 5, 242, 266, 326, 53, 217, 373, 74, 146, 275, 376, 295, 150, 247, 164, 177, 341, 120, 66, 342, 312, 205, 164, 226, 171, 117, 130, 178, 377]),
  (denseTerms [47, 110, 334, 258, 244, 195, 224, 374, 6, 372, 399, 243, 53, 242, 6, 109, 382, 319, 207, 137, 198, 329, 106, 299, 59, 120, 169, 172, 296, 349, 294, 68, 179, 404, 218, 355, 372, 383, 115, 104, 355, 44, 156, 20, 169, 85, 214, 152, 396, 133, 79, 188, 83, 307, 238, 3, 192, 100, 227, 83, 302, 256, 414, 210, 120, 300, 95, 66, 66, 220, 195, 4, 368, 227, 395, 186, 134]),
  (denseTerms [243, 363, 198, 47, 276, 109, 45, 91, 99, 417, 359, 139, 84, 419, 104, 258, 47, 375, 412, 172, 200, 327, 75, 334, 338, 291, 417, 71, 265, 210, 344, 61, 116, 5, 221, 8, 344, 210, 128, 29, 78, 416, 227, 107, 45, 406, 347, 72, 362, 229, 235, 99, 93, 272, 7, 262, 75, 173, 307, 184, 154, 23, 212, 142, 85, 332, 313, 312, 171, 361, 327, 183, 256, 48, 72, 33, 412]),
  (denseTerms [189, 407, 50, 9, 314, 66, 150, 109, 142, 401, 414, 299, 374, 146, 276, 21, 382, 71, 402, 96, 169, 195, 256, 298, 54, 143, 94, 222, 16, 244, 296, 343, 54, 260, 204, 54, 24, 240, 216, 265, 410, 129, 154, 100, 298, 223, 60, 150, 103, 172, 335, 248, 20, 348, 254, 182, 176, 406, 32, 211, 338, 307, 120, 282, 7, 306, 374, 100, 415, 214, 76, 296, 329, 95, 172, 260, 268]),
  (denseTerms [418, 290, 48, 398, 152, 272, 375, 34, 280, 210, 82, 357, 194, 229, 320, 294, 365, 291, 344, 80, 119, 305, 74, 283, 172, 47, 109, 128, 295, 175, 293, 95, 260, 210, 94, 274, 373, 350, 310, 300, 44, 382, 328, 420, 47, 59, 170, 71, 65, 240, 392, 75, 173, 305, 364, 9, 192, 43, 367, 208, 342, 401, 270, 79, 25, 85, 390, 63, 236, 33, 301, 273, 348, 242, 170, 94, 315]),
  (denseTerms [296, 121, 34, 231, 353, 119, 58, 21, 342, 286, 414, 322, 393, 403, 35, 297, 159, 231, 62, 345, 99, 333, 93, 357, 92, 243, 192, 81, 343, 137, 231, 12, 134, 56, 26, 319, 224, 220, 145, 241, 80, 241, 250, 102, 240, 312, 11, 234, 350, 275, 326, 416, 101, 362, 217, 127, 409, 182, 29, 389, 224, 394, 392, 5, 340, 258, 185, 10, 300, 354, 317, 37, 231, 354, 60, 20, 264]),
  (denseTerms [285, 352, 94, 2, 281, 127, 327, 128, 97, 235, 418, 26, 417, 409, 179, 215, 26, 258, 175, 31, 142, 96, 377, 193, 15, 87, 384, 307, 140, 74, 251, 158, 6, 49, 16, 9, 43, 293, 58, 24, 17, 161, 71, 246, 94, 129, 286, 8, 136, 19, 44, 283, 153, 373, 11, 374, 400, 206, 5, 50, 86, 269, 157, 235, 179, 399, 197, 251, 208, 288, 410, 239, 397, 317, 247, 327, 347]),
  (denseTerms [260, 25, 408, 333, 273, 120, 225, 158, 270, 290, 77, 132, 137, 103, 42, 194, 249, 194, 35, 177, 131, 25, 344, 251, 330, 204, 303, 367, 337, 147, 130, 296, 349, 105, 241, 403, 95, 255, 144, 216, 287, 185, 5, 6, 36, 95, 194, 141, 341, 106, 21, 177, 320, 341, 315, 121, 97, 370, 193, 125, 154, 141, 381, 0, 110, 13, 386, 401, 193, 17, 271, 152, 41, 33, 216, 369, 351]),
  (denseTerms [145, 413, 386, 305, 371, 319, 71, 128, 342, 94, 91, 233, 210, 332, 82, 46, 399, 224, 205, 191, 84, 299, 335, 383, 170, 371, 130, 322, 289, 145, 371, 109, 351, 103, 72, 222, 419, 48, 413, 104, 278, 63, 355, 352, 405, 193, 377, 364, 153, 92, 133, 138, 94, 97, 0, 63, 269, 141, 346, 303, 113, 324, 420, 390, 0, 46, 209, 172, 202, 354, 178, 407, 385, 316, 36, 163, 328]),
  (denseTerms [138, 27, 93, 117, 297, 248, 40, 394, 195, 203, 342, 315, 274, 249, 55, 45, 413, 53, 376, 151, 47, 130, 406, 260, 289, 326, 261, 307, 161, 220, 359, 305, 356, 225, 338, 57, 276, 224, 284, 307, 75, 370, 33, 308, 306, 368, 9, 65, 9, 174, 126, 112, 348, 419, 36, 217, 171, 208, 365, 114, 24, 25, 129, 266, 271, 310, 48, 197, 406, 133, 46, 235, 45, 325, 375, 306, 407]),
  (denseTerms [46, 336, 374, 32, 31, 227, 117, 98, 280, 40, 359, 291, 149, 150, 347, 38, 119, 199, 165, 0, 153, 409, 83, 283, 6, 390, 419, 163, 333, 162, 63, 189, 56, 115, 95, 61, 125, 37, 34, 203, 230, 131, 338, 189, 380, 343, 303, 262, 202, 126, 49, 143, 157, 204, 330, 338, 405, 394, 233, 294, 196, 162, 75, 273, 106, 29, 263, 210, 234, 233, 357, 57, 83, 143, 355, 78, 54]),
  (denseTerms [102, 287, 352, 360, 410, 42, 117, 398, 378, 52, 223, 373, 27, 350, 225, 110, 191, 274, 406, 149, 117, 231, 167, 275, 345, 116, 126, 96, 260, 402, 406, 84, 101, 161, 403, 250, 52, 374, 10, 147, 25, 356, 140, 161, 394, 418, 346, 299, 379, 120, 409, 127, 127, 143, 373, 315, 415, 164, 185, 138, 370, 225, 232, 268, 14, 96, 13, 418, 226, 164, 100, 399, 350, 12, 384, 138, 387]),
  (denseTerms [188, 249, 331, 198, 187, 81, 404, 12, 386, 378, 352, 105, 177, 301, 345, 378, 55, 380, 358, 231, 314, 358, 187, 409, 341, 175, 379, 208, 289, 231, 152, 183, 31, 260, 34, 185, 228, 401, 138, 68, 82, 260, 328, 124, 215, 306, 112, 238, 174, 401, 162, 144, 367, 69, 173, 357, 158, 308, 224, 58, 116, 76, 49, 244, 51, 308, 104, 144, 417, 247, 103, 27, 412, 54, 174, 397, 122]),
  (denseTerms [257, 357, 224, 352, 148, 354, 72, 127, 304, 81, 331, 336, 243, 68, 419, 27, 269, 128, 416, 72, 103, 164, 268, 89, 39, 373, 277, 185, 106, 389, 231, 364, 131, 387, 215, 157, 258, 252, 202, 318, 175, 233, 168, 199, 160, 155, 286, 260, 247, 194, 248, 74, 302, 260, 263, 68, 30, 60, 350, 60, 115, 89, 66, 389, 241, 122, 62, 274, 228, 380, 352, 279, 337, 344, 185, 182, 14]),
  (denseTerms [115, 250, 27, 157, 382, 147, 4, 274, 276, 235, 300, 9, 180, 44, 367, 113, 137, 270, 17, 332, 65, 161, 241, 117, 266, 419, 42, 42, 407, 199, 340, 334, 287, 114, 4, 202, 364, 53, 121, 150, 246, 203, 71, 38, 30, 67, 150, 187, 156, 233, 175, 120, 145, 90, 359, 247, 253, 238, 352, 62, 108, 378, 323, 52, 70, 192, 227, 229, 416, 11, 181, 61, 246, 146, 81, 310, 340]),
  (denseTerms [162, 52, 236, 39, 404, 208, 3, 21, 219, 207, 186, 131, 141, 319, 118, 389, 280, 190, 389, 103, 371, 361, 301, 196, 9, 263, 350, 46, 29, 325, 53, 294, 134, 271, 392, 343, 53, 190, 306, 290, 20, 387, 327, 47, 377, 373, 118, 360, 398, 247, 209, 101, 169, 385, 197, 124, 256, 68, 17, 217, 142, 130, 418, 172, 32, 277, 232, 257, 340, 31, 316, 390, 260, 389, 411, 283, 200]),
  (denseTerms [49, 51, 347, 274, 271, 79, 185, 246, 237, 108, 344, 140, 393, 109, 318, 76, 46, 402, 97, 225, 125, 56, 354, 397, 188, 392, 160, 246, 43, 28, 313, 78, 333, 78, 105, 333, 371, 128, 42, 117, 278, 257, 78, 133, 270, 236, 61, 258, 418, 2, 322, 4, 199, 247, 224, 157, 98, 312, 82, 388, 343, 8, 258, 191, 299, 359, 114, 3, 70, 285, 233, 127, 361, 56, 218, 401, 282]),
  (denseTerms [383, 37, 142, 375, 215, 364, 225, 7, 400, 16, 38, 107, 71, 327, 362, 113, 360, 229, 350, 385, 409, 82, 266, 21, 134, 199, 0, 196, 29, 298, 148, 381, 172, 376, 253, 253, 130, 121, 169, 143, 136, 308, 341, 104, 361, 367, 229, 315, 29, 72, 24, 347, 84, 399, 158, 347, 66, 355, 120, 265, 30, 101, 355, 329, 370, 57, 21, 5, 308, 368, 85, 197, 39, 44, 411, 250, 130]),
  (denseTerms [70, 153, 375, 342, 249, 272, 48, 73, 297, 374, 290, 174, 145, 94, 21, 94, 22, 303, 61, 15, 113, 410, 376, 76, 68, 418, 319, 185, 213, 319, 361, 182, 95, 97, 178, 224, 323, 5, 27, 207, 24, 371, 26, 13, 178, 374, 218, 372, 353, 413, 100, 143, 353, 406, 257, 234, 299, 270, 395, 408, 294, 129, 388, 97, 147, 301, 248, 337, 306, 107, 305, 1, 45, 355, 331, 312, 213]),
  (denseTerms [267, 305, 199, 294, 9, 346, 28, 326, 404, 9, 321, 361, 345, 225, 66, 224, 237, 213, 257, 111, 388, 161, 352, 126, 113, 407, 284, 405, 130, 69, 273, 236, 289, 224, 355, 190, 195, 248, 208, 290, 280, 130, 241, 47, 364, 181, 299, 258, 35, 263, 211, 227, 342, 284, 376, 20, 160, 25, 405, 307, 179, 47, 26, 136, 99, 60, 273, 284, 102, 34, 283, 205, 165, 170, 269, 192, 141]),
  (denseTerms [347, 246, 280, 68, 102, 315, 294, 60, 146, 290, 220, 131, 173, 19, 206, 302, 414, 211, 266, 163, 3, 251, 338, 195, 177, 285, 91, 123, 276, 304, 181, 175, 107, 399, 412, 297, 142, 417, 218, 343, 415, 177, 4, 379, 408, 405, 7, 137, 378, 58, 28, 56, 372, 301, 283, 333, 170, 158, 157, 174, 1, 255, 29, 53, 63, 217, 79, 244, 385, 362, 278, 306, 202, 177, 84, 362, 186]),
  (denseTerms [399, 148, 218, 280, 155, 291, 43, 308, 18, 409, 87, 49, 351, 21, 298, 64, 156, 399, 148, 11, 255, 262, 72, 359, 61, 17, 176, 409, 137, 133, 253, 319, 359, 133, 94, 79, 272, 378, 361, 403, 186, 365, 5, 268, 196, 239, 344, 131, 306, 411, 364, 316, 319, 172, 159, 307, 25, 256, 2, 20, 402, 390, 408, 91, 123, 226, 380, 243, 364, 6, 184, 405, 246, 283, 77, 10, 408]),
  (denseTerms [86, 334, 380, 64, 298, 283, 293, 355, 293, 306, 71, 338, 107, 297, 413, 328, 404, 285, 117, 391, 381, 277, 24, 148, 285, 86, 295, 201, 352, 247, 327, 31, 358, 418, 128, 346, 341, 311, 230, 326, 280, 152, 218, 347, 240, 357, 406, 306, 420, 314, 240, 379, 219, 119, 232, 199, 361, 347, 97, 52, 412, 86, 40, 101, 252, 38, 15, 275, 362, 237, 34, 304, 290, 55, 26, 184, 413]),
  (denseTerms [316, 397, 84, 265, 175, 85, 405, 186, 100, 75, 181, 146, 187, 257, 389, 17, 268, 207, 292, 208, 340, 191, 227, 293, 57, 396, 266, 56, 205, 15, 265, 54, 267, 321, 390, 295, 332, 215, 130, 376, 334, 318, 132, 25, 28, 253, 123, 91, 404, 18, 122, 20, 200, 106, 153, 197, 204, 4, 419, 51, 218, 372, 299, 187, 3, 409, 267, 1, 123, 407, 122, 249, 265, 379, 235, 103, 317]),
  (denseTerms [130, 363, 214, 337, 84, 124, 143, 238, 76, 221, 224, 244, 146, 48, 30, 243, 234, 122, 156, 350, 167, 329, 148, 159, 340, 5, 245, 59, 52, 337, 179, 99, 111, 261, 236, 24, 286, 290, 122, 317, 38, 335, 27, 275, 66, 69, 11, 137, 137, 414, 385, 388, 367, 9, 191, 205, 74, 238, 159, 44, 184, 127, 291, 279, 338, 164, 132, 51, 49, 107, 401, 230, 94, 269, 394, 168, 41]),
  (denseTerms [104, 352, 21, 159, 248, 366, 163, 285, 38, 88, 82, 129, 260, 72, 215, 252, 200, 415, 78, 279, 46, 30, 337, 159, 197, 147, 97, 0, 386, 5, 95, 384, 284, 163, 155, 109, 315, 298, 350, 317, 275, 240, 244, 250, 311, 187, 86, 281, 10, 394, 14, 364, 257, 245, 303, 256, 333, 378, 47, 152, 386, 255, 93, 40, 11, 403, 28, 375, 30, 363, 118, 77, 52, 93, 364, 273, 225]),
  (denseTerms [217, 404, 388, 127, 353, 7, 67, 13, 155, 323, 146, 345, 238, 147, 260, 386, 129, 345, 348, 293, 224, 407, 103, 75, 52, 12, 369, 260, 235, 325, 126, 184, 7, 60, 110, 127, 356, 70, 235, 38, 61, 257, 417, 396, 95, 145, 135, 15, 50, 281, 12, 161, 317, 71, 42, 405, 19, 37, 91, 342, 114, 386, 419, 13, 37, 350, 231, 321, 290, 297, 89, 414, 63, 265, 3, 383, 328]),
  (denseTerms [147, 328, 325, 376, 293, 349, 386, 392, 67, 409, 302, 67, 399, 70, 364, 341, 20, 139, 312, 208, 10, 249, 69, 121, 93, 281, 251, 198, 3, 93, 236, 143, 45, 262, 379, 298, 343, 216, 380, 158, 378, 408, 76, 365, 217, 320, 390, 260, 12, 71, 142, 67, 349, 96, 105, 416, 229, 299, 342, 254, 246, 367, 76, 318, 116, 382, 301, 401, 70, 83, 345, 388, 179, 386, 0, 186, 398]),
  [(1, 1)]
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_1 : (AdjoinRoot.mk f X)^1 = AdjoinRoot.mk f (polyValue 421 [(1,1)]) := by
  rw [pow_one,poly_X]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_2 : (AdjoinRoot.mk f X)^2 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(1+1) = _
  rw [pow_add, xpow_1]
  exact checked_mul_residue 421 156 fTerms [(1,1)] [(1,1)] q (denseTerms [0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_3 : (AdjoinRoot.mk f X)^3 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(2+1) = _
  rw [pow_add, xpow_2, xpow_1]
  exact checked_mul_residue 421 156 fTerms (denseTerms [0, 0, 1]) [(1,1)] q (denseTerms [0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_6 : (AdjoinRoot.mk f X)^6 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(3+3) = _
  rw [pow_add, xpow_3]
  exact checked_mul_residue 421 156 fTerms (denseTerms [0, 0, 0, 1]) (denseTerms [0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_12 : (AdjoinRoot.mk f X)^12 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(6+6) = _
  rw [pow_add, xpow_6]
  exact checked_mul_residue 421 156 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_13 : (AdjoinRoot.mk f X)^13 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(12+1) = _
  rw [pow_add, xpow_12, xpow_1]
  exact checked_mul_residue 421 156 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) [(1,1)] q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_26 : (AdjoinRoot.mk f X)^26 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(13+13) = _
  rw [pow_add, xpow_13]
  exact checked_mul_residue 421 156 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_52 : (AdjoinRoot.mk f X)^52 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) := by
  let q : Terms := []
  change (AdjoinRoot.mk f X)^(26+26) = _
  rw [pow_add, xpow_26]
  exact checked_mul_residue 421 156 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_104 : (AdjoinRoot.mk f X)^104 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [287, 142, 190, 260, 169, 210, 306, 12, 412, 25, 207, 339, 200, 188, 127, 258, 241, 189, 113, 385, 54, 341, 399, 110, 85, 343, 57, 224, 332, 397, 98, 262, 52, 308, 37, 131, 294, 171, 239, 77, 408, 27, 397, 119, 369, 100, 3, 171, 277, 398, 405, 226, 59, 362, 308, 222, 143, 53, 102, 419, 83, 253, 93, 286, 68, 327, 312, 300, 113, 408, 276, 15, 272, 217, 116, 274, 43])) := by
  let q : Terms := (denseTerms [116, 143, 28, 38, 419, 187, 414, 158, 7, 3, 350, 256, 212, 108, 93, 230, 5, 236, 56, 172, 112, 79, 206, 107, 149, 149, 351, 1])
  change (AdjoinRoot.mk f X)^(52+52) = _
  rw [pow_add, xpow_52]
  exact checked_mul_residue 421 156 fTerms (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (denseTerms [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) q (denseTerms [287, 142, 190, 260, 169, 210, 306, 12, 412, 25, 207, 339, 200, 188, 127, 258, 241, 189, 113, 385, 54, 341, 399, 110, 85, 343, 57, 224, 332, 397, 98, 262, 52, 308, 37, 131, 294, 171, 239, 77, 408, 27, 397, 119, 369, 100, 3, 171, 277, 398, 405, 226, 59, 362, 308, 222, 143, 53, 102, 419, 83, 253, 93, 286, 68, 327, 312, 300, 113, 408, 276, 15, 272, 217, 116, 274, 43]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_105 : (AdjoinRoot.mk f X)^105 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [306, 35, 50, 41, 101, 269, 108, 69, 11, 31, 106, 104, 135, 90, 86, 64, 99, 100, 24, 405, 315, 214, 189, 358, 20, 417, 200, 296, 260, 249, 140, 300, 166, 179, 358, 160, 271, 303, 337, 35, 206, 216, 135, 196, 286, 306, 218, 177, 139, 81, 408, 31, 132, 81, 316, 214, 338, 167, 312, 402, 29, 309, 241, 198, 144, 210, 183, 79, 182, 389, 151, 359, 303, 71, 31, 8, 211])) := by
  let q : Terms := [(0, 43)]
  change (AdjoinRoot.mk f X)^(104+1) = _
  rw [pow_add, xpow_104, xpow_1]
  exact checked_mul_residue 421 156 fTerms (denseTerms [287, 142, 190, 260, 169, 210, 306, 12, 412, 25, 207, 339, 200, 188, 127, 258, 241, 189, 113, 385, 54, 341, 399, 110, 85, 343, 57, 224, 332, 397, 98, 262, 52, 308, 37, 131, 294, 171, 239, 77, 408, 27, 397, 119, 369, 100, 3, 171, 277, 398, 405, 226, 59, 362, 308, 222, 143, 53, 102, 419, 83, 253, 93, 286, 68, 327, 312, 300, 113, 408, 276, 15, 272, 217, 116, 274, 43]) [(1,1)] q (denseTerms [306, 35, 50, 41, 101, 269, 108, 69, 11, 31, 106, 104, 135, 90, 86, 64, 99, 100, 24, 405, 315, 214, 189, 358, 20, 417, 200, 296, 260, 249, 140, 300, 166, 179, 358, 160, 271, 303, 337, 35, 206, 216, 135, 196, 286, 306, 218, 177, 139, 81, 408, 31, 132, 81, 316, 214, 338, 167, 312, 402, 29, 309, 241, 198, 144, 210, 183, 79, 182, 389, 151, 359, 303, 71, 31, 8, 211]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_210 : (AdjoinRoot.mk f X)^210 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [371, 267, 6, 118, 61, 11, 145, 416, 296, 371, 183, 323, 378, 10, 244, 146, 101, 369, 74, 270, 205, 24, 80, 95, 381, 95, 123, 50, 239, 87, 271, 311, 145, 228, 11, 342, 229, 339, 230, 71, 377, 234, 173, 8, 205, 252, 184, 73, 164, 295, 295, 18, 115, 22, 277, 181, 144, 193, 356, 165, 81, 134, 189, 409, 416, 238, 197, 295, 260, 399, 182, 388, 358, 80, 298, 98, 192])) := by
  let q : Terms := (denseTerms [351, 342, 119, 392, 155, 330, 32, 369, 188, 44, 406, 307, 164, 237, 363, 344, 16, 324, 98, 36, 54, 415, 1, 153, 156, 102, 150, 65, 191, 106, 341, 307, 244, 255, 182, 195, 331, 69, 273, 319, 140, 391, 56, 53, 265, 170, 329, 354, 106, 383, 98, 304, 276, 410, 301, 203, 369, 399, 81, 19, 263, 188, 339, 119, 340, 71, 303, 368, 87, 142, 305, 81, 93, 309, 201, 316])
  change (AdjoinRoot.mk f X)^(105+105) = _
  rw [pow_add, xpow_105]
  exact checked_mul_residue 421 156 fTerms (denseTerms [306, 35, 50, 41, 101, 269, 108, 69, 11, 31, 106, 104, 135, 90, 86, 64, 99, 100, 24, 405, 315, 214, 189, 358, 20, 417, 200, 296, 260, 249, 140, 300, 166, 179, 358, 160, 271, 303, 337, 35, 206, 216, 135, 196, 286, 306, 218, 177, 139, 81, 408, 31, 132, 81, 316, 214, 338, 167, 312, 402, 29, 309, 241, 198, 144, 210, 183, 79, 182, 389, 151, 359, 303, 71, 31, 8, 211]) (denseTerms [306, 35, 50, 41, 101, 269, 108, 69, 11, 31, 106, 104, 135, 90, 86, 64, 99, 100, 24, 405, 315, 214, 189, 358, 20, 417, 200, 296, 260, 249, 140, 300, 166, 179, 358, 160, 271, 303, 337, 35, 206, 216, 135, 196, 286, 306, 218, 177, 139, 81, 408, 31, 132, 81, 316, 214, 338, 167, 312, 402, 29, 309, 241, 198, 144, 210, 183, 79, 182, 389, 151, 359, 303, 71, 31, 8, 211]) q (denseTerms [371, 267, 6, 118, 61, 11, 145, 416, 296, 371, 183, 323, 378, 10, 244, 146, 101, 369, 74, 270, 205, 24, 80, 95, 381, 95, 123, 50, 239, 87, 271, 311, 145, 228, 11, 342, 229, 339, 230, 71, 377, 234, 173, 8, 205, 252, 184, 73, 164, 295, 295, 18, 115, 22, 277, 181, 144, 193, 356, 165, 81, 134, 189, 409, 416, 238, 197, 295, 260, 399, 182, 388, 358, 80, 298, 98, 192]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_420 : (AdjoinRoot.mk f X)^420 =
    AdjoinRoot.mk f (polyValue 421 (denseTerms [199, 73, 334, 410, 186, 200, 153, 195, 200, 394, 226, 130, 6, 300, 130, 191, 249, 15, 213, 219, 206, 300, 313, 228, 377, 219, 324, 180, 336, 287, 236, 379, 164, 105, 123, 48, 307, 217, 88, 165, 124, 419, 270, 137, 59, 233, 44, 420, 44, 108, 226, 324, 88, 8, 212, 137, 308, 308, 176, 298, 7, 65, 14, 8, 49, 259, 95, 132, 311, 98, 28, 377, 65, 141, 234, 84, 8])) := by
  let q : Terms := (denseTerms [44, 297, 130, 91, 267, 203, 183, 245, 11, 311, 214, 117, 131, 169, 304, 321, 211, 371, 152, 271, 388, 282, 318, 288, 106, 184, 188, 378, 56, 202, 214, 184, 155, 223, 144, 172, 178, 101, 116, 417, 271, 410, 419, 372, 21, 336, 199, 388, 179, 390, 86, 217, 22, 215, 22, 322, 142, 223, 60, 415, 369, 59, 311, 30, 10, 408, 280, 17, 54, 327, 356, 415, 299, 168, 413, 237])
  change (AdjoinRoot.mk f X)^(210+210) = _
  rw [pow_add, xpow_210]
  exact checked_mul_residue 421 156 fTerms (denseTerms [371, 267, 6, 118, 61, 11, 145, 416, 296, 371, 183, 323, 378, 10, 244, 146, 101, 369, 74, 270, 205, 24, 80, 95, 381, 95, 123, 50, 239, 87, 271, 311, 145, 228, 11, 342, 229, 339, 230, 71, 377, 234, 173, 8, 205, 252, 184, 73, 164, 295, 295, 18, 115, 22, 277, 181, 144, 193, 356, 165, 81, 134, 189, 409, 416, 238, 197, 295, 260, 399, 182, 388, 358, 80, 298, 98, 192]) (denseTerms [371, 267, 6, 118, 61, 11, 145, 416, 296, 371, 183, 323, 378, 10, 244, 146, 101, 369, 74, 270, 205, 24, 80, 95, 381, 95, 123, 50, 239, 87, 271, 311, 145, 228, 11, 342, 229, 339, 230, 71, 377, 234, 173, 8, 205, 252, 184, 73, 164, 295, 295, 18, 115, 22, 277, 181, 144, 193, 356, 165, 81, 134, 189, 409, 416, 238, 197, 295, 260, 399, 182, 388, 358, 80, 298, 98, 192]) q (denseTerms [199, 73, 334, 410, 186, 200, 153, 195, 200, 394, 226, 130, 6, 300, 130, 191, 249, 15, 213, 219, 206, 300, 313, 228, 377, 219, 324, 180, 336, 287, 236, 379, 164, 105, 123, 48, 307, 217, 88, 165, 124, 419, 270, 137, 59, 233, 44, 420, 44, 108, 226, 324, 88, 8, 212, 137, 308, 308, 176, 298, 7, 65, 14, 8, 49, 259, 95, 132, 311, 98, 28, 377, 65, 141, 234, 84, 8]) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem xpow_421 : (AdjoinRoot.mk f X)^421 =
    AdjoinRoot.mk f (polyValue 421 firstTerms) := by
  let q : Terms := [(0, 8)]
  change (AdjoinRoot.mk f X)^(420+1) = _
  rw [pow_add, xpow_420, xpow_1]
  exact checked_mul_residue 421 156 fTerms (denseTerms [199, 73, 334, 410, 186, 200, 153, 195, 200, 394, 226, 130, 6, 300, 130, 191, 249, 15, 213, 219, 206, 300, 313, 228, 377, 219, 324, 180, 336, 287, 236, 379, 164, 105, 123, 48, 307, 217, 88, 165, 124, 419, 270, 137, 59, 233, 44, 420, 44, 108, 226, 324, 88, 8, 212, 137, 308, 308, 176, 298, 7, 65, 14, 8, 49, 259, 95, 132, 311, 98, 28, 377, 65, 141, 234, 84, 8]) [(1,1)] q firstTerms (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem first_eq : AdjoinRoot.mk f (X^421) = AdjoinRoot.mk f (polyValue 421 firstTerms) := by
  rw [map_pow]
  exact xpow_421

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_0 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^0 =
    AdjoinRoot.mk f (polyValue 421 bases[0]!) := by
  change _ = AdjoinRoot.mk f (polyValue 421 [(0,1)])
  simp only [pow_zero,poly_const,Nat.cast_one,map_one]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_1 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^1 =
    AdjoinRoot.mk f (polyValue 421 bases[1]!) := by
  change _ = AdjoinRoot.mk f (polyValue 421 firstTerms)
  rw [pow_one]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_2 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^2 =
    AdjoinRoot.mk f (polyValue 421 bases[2]!) := by
  let q : Terms := (denseTerms [278, 13, 250, 286, 248, 70, 222, 393, 292, 177, 64, 214, 102, 297, 164, 270, 167, 203, 299, 75, 235, 306, 380, 102, 318, 290, 140, 36, 411, 66, 330, 303, 273, 130, 411, 203, 329, 391, 293, 13, 259, 66, 204, 399, 283, 187, 256, 321, 289, 132, 45, 420, 397, 8, 336, 266, 242, 331, 396, 92, 114, 128, 231, 211, 41, 175, 317, 127, 352, 176, 227, 194, 47, 279, 304, 78])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(1+1) = _
  rw [pow_succ,basis_pow_1]
  exact checked_mul_residue 421 156 fTerms bases[1]! firstTerms q bases[2]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_3 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^3 =
    AdjoinRoot.mk f (polyValue 421 bases[3]!) := by
  let q : Terms := (denseTerms [9, 129, 378, 401, 228, 244, 269, 60, 173, 308, 91, 249, 394, 210, 269, 112, 350, 85, 355, 343, 292, 325, 353, 131, 146, 290, 284, 19, 158, 47, 248, 80, 355, 366, 332, 404, 183, 77, 188, 59, 130, 123, 219, 169, 327, 63, 392, 263, 5, 284, 205, 355, 248, 160, 378, 206, 13, 81, 316, 356, 5, 29, 337, 83, 352, 274, 101, 278, 184, 127, 135, 210, 276, 288, 187, 73])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(2+1) = _
  rw [pow_succ,basis_pow_2]
  exact checked_mul_residue 421 156 fTerms bases[2]! firstTerms q bases[3]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_4 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^4 =
    AdjoinRoot.mk f (polyValue 421 bases[4]!) := by
  let q : Terms := (denseTerms [307, 367, 12, 309, 110, 172, 317, 98, 206, 27, 182, 168, 406, 334, 3, 392, 153, 245, 308, 391, 181, 258, 373, 361, 118, 53, 283, 360, 252, 121, 275, 327, 223, 408, 80, 356, 113, 197, 158, 122, 406, 375, 106, 316, 245, 92, 371, 256, 192, 273, 137, 363, 415, 222, 61, 284, 252, 389, 269, 237, 260, 387, 84, 261, 366, 375, 173, 207, 351, 344, 235, 277, 200, 223, 270, 256])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(3+1) = _
  rw [pow_succ,basis_pow_3]
  exact checked_mul_residue 421 156 fTerms bases[3]! firstTerms q bases[4]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_5 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^5 =
    AdjoinRoot.mk f (polyValue 421 bases[5]!) := by
  let q : Terms := (denseTerms [152, 171, 67, 275, 295, 170, 110, 279, 152, 307, 118, 384, 176, 265, 177, 161, 93, 231, 223, 261, 211, 332, 246, 140, 332, 244, 200, 8, 248, 326, 31, 256, 341, 57, 263, 22, 116, 70, 390, 64, 137, 317, 206, 234, 376, 261, 276, 246, 262, 14, 122, 336, 47, 214, 347, 399, 229, 358, 328, 185, 19, 163, 86, 44, 341, 141, 50, 45, 172, 164, 172, 249, 77, 320, 379, 94])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(4+1) = _
  rw [pow_succ,basis_pow_4]
  exact checked_mul_residue 421 156 fTerms bases[4]! firstTerms q bases[5]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_6 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^6 =
    AdjoinRoot.mk f (polyValue 421 bases[6]!) := by
  let q : Terms := (denseTerms [95, 314, 83, 43, 230, 141, 132, 87, 14, 397, 344, 410, 89, 333, 353, 297, 329, 266, 2, 89, 6, 257, 3, 28, 107, 278, 183, 278, 36, 202, 312, 13, 159, 104, 253, 238, 139, 55, 82, 66, 154, 35, 262, 108, 190, 317, 200, 247, 303, 184, 165, 225, 49, 214, 385, 208, 146, 397, 282, 334, 376, 37, 63, 321, 307, 380, 128, 344, 259, 90, 209, 251, 85, 417, 340, 377])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(5+1) = _
  rw [pow_succ,basis_pow_5]
  exact checked_mul_residue 421 156 fTerms bases[5]! firstTerms q bases[6]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_7 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^7 =
    AdjoinRoot.mk f (polyValue 421 bases[7]!) := by
  let q : Terms := (denseTerms [179, 248, 328, 153, 214, 236, 272, 64, 14, 247, 200, 208, 54, 246, 335, 246, 33, 135, 249, 325, 149, 407, 303, 416, 179, 5, 218, 242, 235, 402, 68, 334, 310, 380, 383, 413, 282, 197, 127, 112, 90, 315, 179, 311, 359, 340, 229, 285, 127, 146, 35, 332, 387, 369, 53, 293, 183, 111, 229, 303, 159, 230, 95, 174, 311, 307, 83, 333, 261, 55, 49, 88, 407, 353, 150, 315])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(6+1) = _
  rw [pow_succ,basis_pow_6]
  exact checked_mul_residue 421 156 fTerms bases[6]! firstTerms q bases[7]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_8 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^8 =
    AdjoinRoot.mk f (polyValue 421 bases[8]!) := by
  let q : Terms := (denseTerms [283, 226, 337, 395, 397, 277, 280, 6, 382, 357, 26, 74, 72, 100, 47, 244, 218, 169, 14, 403, 155, 115, 15, 363, 153, 63, 7, 183, 14, 262, 49, 358, 368, 280, 1, 175, 26, 1, 97, 100, 187, 267, 337, 130, 334, 331, 401, 210, 324, 33, 281, 335, 96, 92, 177, 212, 61, 29, 193, 252, 108, 351, 351, 142, 329, 169, 279, 138, 302, 74, 290, 41, 107, 216, 9, 147])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(7+1) = _
  rw [pow_succ,basis_pow_7]
  exact checked_mul_residue 421 156 fTerms bases[7]! firstTerms q bases[8]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_9 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^9 =
    AdjoinRoot.mk f (polyValue 421 bases[9]!) := by
  let q : Terms := (denseTerms [94, 312, 123, 210, 100, 75, 284, 414, 420, 384, 123, 218, 283, 93, 379, 259, 196, 116, 406, 313, 291, 212, 267, 226, 380, 131, 209, 55, 189, 55, 266, 157, 131, 115, 188, 11, 166, 316, 72, 406, 290, 214, 111, 238, 110, 360, 115, 16, 206, 279, 22, 361, 263, 208, 344, 272, 93, 97, 371, 188, 393, 418, 53, 189, 87, 399, 156, 69, 153, 68, 132, 355, 26, 317, 60, 213])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(8+1) = _
  rw [pow_succ,basis_pow_8]
  exact checked_mul_residue 421 156 fTerms bases[8]! firstTerms q bases[9]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_10 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^10 =
    AdjoinRoot.mk f (polyValue 421 bases[10]!) := by
  let q : Terms := (denseTerms [68, 323, 330, 317, 355, 384, 238, 76, 93, 182, 395, 73, 53, 172, 185, 190, 277, 278, 0, 203, 3, 222, 16, 241, 44, 67, 316, 413, 295, 342, 91, 49, 8, 335, 360, 235, 175, 285, 175, 214, 382, 48, 141, 71, 128, 282, 126, 393, 315, 263, 318, 405, 275, 122, 214, 190, 413, 317, 7, 247, 381, 298, 303, 141, 235, 393, 405, 64, 389, 247, 281, 81, 208, 156, 281, 349])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(9+1) = _
  rw [pow_succ,basis_pow_9]
  exact checked_mul_residue 421 156 fTerms bases[9]! firstTerms q bases[10]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_11 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^11 =
    AdjoinRoot.mk f (polyValue 421 bases[11]!) := by
  let q : Terms := (denseTerms [47, 416, 369, 224, 164, 206, 204, 382, 382, 57, 244, 201, 275, 320, 364, 299, 217, 106, 32, 298, 38, 184, 300, 99, 330, 19, 147, 81, 11, 61, 220, 46, 230, 77, 391, 363, 142, 37, 215, 227, 319, 240, 168, 330, 353, 66, 137, 217, 383, 17, 354, 399, 95, 232, 45, 235, 322, 418, 255, 237, 287, 413, 402, 351, 234, 269, 12, 371, 214, 165, 162, 392, 242, 410, 130, 400])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(10+1) = _
  rw [pow_succ,basis_pow_10]
  exact checked_mul_residue 421 156 fTerms bases[10]! firstTerms q bases[11]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_12 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^12 =
    AdjoinRoot.mk f (polyValue 421 bases[12]!) := by
  let q : Terms := (denseTerms [301, 6, 346, 270, 97, 361, 261, 419, 256, 37, 140, 32, 308, 134, 114, 285, 339, 133, 39, 406, 13, 47, 195, 262, 151, 326, 30, 256, 178, 394, 384, 292, 143, 292, 75, 399, 396, 94, 237, 62, 219, 227, 11, 269, 223, 101, 386, 149, 226, 37, 133, 17, 152, 47, 28, 252, 28, 149, 237, 172, 313, 181, 347, 86, 371, 7, 97, 309, 127, 331, 413, 237, 51, 144, 290, 143])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(11+1) = _
  rw [pow_succ,basis_pow_11]
  exact checked_mul_residue 421 156 fTerms bases[11]! firstTerms q bases[12]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_13 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^13 =
    AdjoinRoot.mk f (polyValue 421 bases[13]!) := by
  let q : Terms := (denseTerms [409, 37, 103, 109, 115, 2, 194, 3, 244, 384, 382, 311, 207, 219, 89, 359, 310, 190, 156, 257, 401, 274, 254, 255, 382, 261, 237, 383, 348, 277, 201, 297, 305, 47, 61, 217, 118, 118, 390, 48, 297, 166, 401, 274, 245, 365, 203, 0, 183, 14, 302, 188, 370, 131, 75, 69, 241, 145, 108, 8, 192, 160, 305, 305, 167, 98, 55, 322, 404, 58, 183, 371, 129, 376, 75, 244])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(12+1) = _
  rw [pow_succ,basis_pow_12]
  exact checked_mul_residue 421 156 fTerms bases[12]! firstTerms q bases[13]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_14 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^14 =
    AdjoinRoot.mk f (polyValue 421 bases[14]!) := by
  let q : Terms := (denseTerms [57, 301, 288, 379, 230, 374, 373, 21, 337, 302, 7, 355, 52, 326, 264, 52, 109, 411, 367, 87, 60, 5, 210, 253, 110, 220, 214, 190, 270, 93, 217, 385, 131, 357, 188, 98, 270, 107, 354, 348, 49, 259, 106, 385, 353, 130, 95, 297, 205, 23, 244, 1, 214, 79, 216, 336, 388, 129, 195, 210, 88, 134, 149, 152, 45, 354, 288, 342, 310, 42, 398, 178, 143, 227, 273, 226])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(13+1) = _
  rw [pow_succ,basis_pow_13]
  exact checked_mul_residue 421 156 fTerms bases[13]! firstTerms q bases[14]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_15 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^15 =
    AdjoinRoot.mk f (polyValue 421 bases[15]!) := by
  let q : Terms := (denseTerms [386, 193, 226, 282, 125, 84, 306, 84, 243, 275, 119, 3, 100, 262, 171, 247, 239, 325, 131, 255, 318, 95, 281, 102, 37, 275, 112, 228, 218, 186, 328, 284, 313, 314, 344, 359, 308, 131, 210, 114, 228, 413, 116, 249, 182, 109, 46, 366, 152, 133, 221, 18, 312, 332, 123, 278, 334, 325, 200, 176, 224, 254, 221, 132, 274, 83, 403, 347, 191, 330, 22, 14, 116, 309, 403, 189])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(14+1) = _
  rw [pow_succ,basis_pow_14]
  exact checked_mul_residue 421 156 fTerms bases[14]! firstTerms q bases[15]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_16 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^16 =
    AdjoinRoot.mk f (polyValue 421 bases[16]!) := by
  let q : Terms := (denseTerms [214, 255, 171, 343, 390, 327, 236, 173, 102, 331, 420, 162, 413, 377, 346, 402, 222, 340, 333, 294, 359, 373, 159, 324, 396, 177, 327, 23, 129, 83, 308, 363, 22, 131, 131, 322, 317, 257, 146, 86, 396, 43, 246, 245, 373, 265, 216, 341, 61, 367, 21, 374, 49, 358, 285, 29, 256, 163, 58, 169, 20, 142, 134, 29, 176, 130, 65, 149, 363, 159, 180, 358, 354, 44, 25, 51])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(15+1) = _
  rw [pow_succ,basis_pow_15]
  exact checked_mul_residue 421 156 fTerms bases[15]! firstTerms q bases[16]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_17 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^17 =
    AdjoinRoot.mk f (polyValue 421 bases[17]!) := by
  let q : Terms := (denseTerms [228, 18, 270, 293, 17, 18, 180, 342, 194, 200, 20, 313, 325, 355, 406, 149, 258, 409, 292, 68, 408, 321, 120, 67, 289, 171, 118, 271, 26, 72, 117, 190, 293, 363, 84, 147, 158, 33, 267, 277, 255, 50, 347, 10, 127, 123, 345, 185, 154, 167, 266, 5, 276, 231, 406, 128, 149, 272, 320, 252, 33, 17, 280, 303, 212, 188, 56, 151, 290, 337, 373, 240, 62, 214, 214, 324])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(16+1) = _
  rw [pow_succ,basis_pow_16]
  exact checked_mul_residue 421 156 fTerms bases[16]! firstTerms q bases[17]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_18 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^18 =
    AdjoinRoot.mk f (polyValue 421 bases[18]!) := by
  let q : Terms := (denseTerms [137, 59, 351, 273, 313, 411, 122, 370, 258, 73, 124, 80, 271, 44, 119, 286, 44, 250, 364, 184, 334, 63, 45, 148, 183, 75, 261, 14, 182, 414, 227, 306, 379, 389, 274, 76, 354, 17, 132, 56, 96, 93, 55, 266, 239, 414, 406, 333, 342, 334, 332, 364, 303, 374, 107, 347, 242, 116, 108, 214, 374, 145, 349, 390, 187, 209, 354, 312, 369, 107, 385, 215, 212, 183, 128, 350])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(17+1) = _
  rw [pow_succ,basis_pow_17]
  exact checked_mul_residue 421 156 fTerms bases[17]! firstTerms q bases[18]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_19 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^19 =
    AdjoinRoot.mk f (polyValue 421 bases[19]!) := by
  let q : Terms := (denseTerms [191, 160, 417, 384, 290, 288, 363, 352, 42, 337, 209, 327, 146, 2, 414, 186, 20, 36, 9, 163, 381, 350, 350, 134, 82, 398, 147, 94, 367, 33, 199, 68, 41, 183, 91, 415, 44, 330, 340, 372, 123, 29, 117, 57, 270, 328, 194, 41, 81, 287, 148, 203, 325, 52, 336, 78, 35, 122, 373, 66, 56, 356, 214, 231, 8, 361, 285, 276, 159, 247, 84, 350, 17, 5, 264, 387])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(18+1) = _
  rw [pow_succ,basis_pow_18]
  exact checked_mul_residue 421 156 fTerms bases[18]! firstTerms q bases[19]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_20 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^20 =
    AdjoinRoot.mk f (polyValue 421 bases[20]!) := by
  let q : Terms := (denseTerms [332, 92, 43, 88, 28, 379, 200, 209, 77, 303, 165, 324, 13, 308, 214, 346, 334, 132, 158, 150, 112, 163, 377, 14, 381, 149, 152, 45, 131, 84, 212, 365, 26, 203, 321, 145, 382, 273, 11, 124, 314, 380, 18, 60, 365, 377, 162, 295, 382, 242, 53, 38, 301, 119, 35, 384, 19, 79, 53, 389, 402, 406, 257, 272, 298, 190, 232, 366, 13, 209, 96, 91, 34, 265, 241, 206])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(19+1) = _
  rw [pow_succ,basis_pow_19]
  exact checked_mul_residue 421 156 fTerms bases[19]! firstTerms q bases[20]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_21 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^21 =
    AdjoinRoot.mk f (polyValue 421 bases[21]!) := by
  let q : Terms := (denseTerms [266, 185, 342, 321, 109, 198, 409, 178, 131, 379, 287, 128, 83, 130, 8, 89, 343, 13, 17, 156, 396, 36, 360, 282, 183, 123, 47, 413, 318, 256, 172, 20, 207, 352, 20, 5, 372, 189, 183, 249, 121, 359, 308, 377, 294, 137, 105, 217, 312, 401, 47, 61, 107, 149, 293, 169, 46, 263, 217, 263, 383, 332, 54, 293, 106, 28, 225, 208, 87, 409, 195, 405, 200, 80, 72, 373])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(20+1) = _
  rw [pow_succ,basis_pow_20]
  exact checked_mul_residue 421 156 fTerms bases[20]! firstTerms q bases[21]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_22 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^22 =
    AdjoinRoot.mk f (polyValue 421 bases[22]!) := by
  let q : Terms := (denseTerms [58, 179, 163, 24, 54, 341, 356, 19, 397, 230, 130, 21, 69, 249, 224, 104, 290, 102, 347, 375, 372, 203, 284, 371, 333, 153, 3, 399, 119, 8, 186, 7, 213, 321, 301, 124, 43, 267, 352, 413, 41, 362, 142, 12, 404, 315, 95, 10, 217, 10, 207, 196, 112, 179, 343, 302, 404, 208, 404, 60, 385, 110, 150, 87, 104, 177, 76, 21, 362, 346, 334, 380, 380, 208, 400, 243])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(21+1) = _
  rw [pow_succ,basis_pow_21]
  exact checked_mul_residue 421 156 fTerms bases[21]! firstTerms q bases[22]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_23 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^23 =
    AdjoinRoot.mk f (polyValue 421 bases[23]!) := by
  let q : Terms := (denseTerms [147, 410, 364, 49, 322, 342, 123, 388, 268, 354, 269, 24, 38, 407, 418, 78, 405, 396, 214, 76, 205, 235, 325, 86, 413, 85, 351, 93, 195, 175, 111, 287, 211, 59, 373, 120, 135, 393, 348, 97, 121, 57, 3, 86, 233, 172, 320, 93, 147, 224, 362, 314, 186, 208, 106, 178, 393, 28, 159, 175, 412, 419, 260, 134, 405, 278, 153, 255, 227, 122, 186, 420, 357, 127, 108, 262])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(22+1) = _
  rw [pow_succ,basis_pow_22]
  exact checked_mul_residue 421 156 fTerms bases[22]! firstTerms q bases[23]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_24 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^24 =
    AdjoinRoot.mk f (polyValue 421 bases[24]!) := by
  let q : Terms := (denseTerms [346, 209, 28, 173, 211, 206, 31, 138, 382, 135, 127, 26, 59, 206, 205, 189, 219, 159, 126, 295, 52, 129, 68, 313, 256, 347, 122, 90, 181, 76, 352, 336, 213, 64, 295, 379, 210, 286, 415, 96, 244, 157, 213, 71, 215, 303, 167, 79, 140, 221, 312, 39, 256, 86, 419, 331, 45, 386, 336, 313, 81, 336, 188, 211, 260, 306, 403, 131, 225, 10, 131, 271, 94, 217, 298, 394])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(23+1) = _
  rw [pow_succ,basis_pow_23]
  exact checked_mul_residue 421 156 fTerms bases[23]! firstTerms q bases[24]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_25 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^25 =
    AdjoinRoot.mk f (polyValue 421 bases[25]!) := by
  let q : Terms := (denseTerms [268, 263, 122, 319, 87, 200, 8, 43, 286, 41, 12, 175, 176, 354, 217, 385, 55, 109, 187, 370, 332, 241, 250, 390, 129, 359, 272, 412, 49, 55, 318, 260, 188, 105, 299, 186, 121, 12, 266, 228, 225, 182, 95, 289, 119, 299, 206, 407, 416, 48, 29, 275, 400, 243, 410, 210, 141, 202, 15, 399, 199, 194, 349, 389, 265, 120, 273, 160, 301, 318, 356, 258, 167, 380, 368, 263])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(24+1) = _
  rw [pow_succ,basis_pow_24]
  exact checked_mul_residue 421 156 fTerms bases[24]! firstTerms q bases[25]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_26 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^26 =
    AdjoinRoot.mk f (polyValue 421 bases[26]!) := by
  let q : Terms := (denseTerms [79, 223, 280, 104, 140, 111, 104, 313, 296, 161, 142, 257, 76, 276, 112, 312, 276, 133, 183, 107, 292, 357, 369, 186, 252, 67, 161, 410, 309, 11, 175, 369, 11, 100, 249, 173, 239, 71, 86, 337, 33, 0, 368, 69, 226, 337, 342, 148, 46, 108, 289, 59, 265, 243, 153, 410, 219, 393, 78, 129, 175, 359, 7, 82, 395, 109, 4, 69, 2, 65, 276, 316, 347, 370, 266, 416])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(25+1) = _
  rw [pow_succ,basis_pow_25]
  exact checked_mul_residue 421 156 fTerms bases[25]! firstTerms q bases[26]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_27 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^27 =
    AdjoinRoot.mk f (polyValue 421 bases[27]!) := by
  let q : Terms := (denseTerms [190, 108, 227, 370, 167, 282, 196, 317, 403, 180, 46, 266, 301, 390, 30, 114, 283, 92, 37, 96, 286, 43, 220, 260, 304, 186, 226, 390, 203, 334, 165, 13, 310, 53, 379, 220, 279, 136, 400, 173, 125, 378, 209, 210, 13, 152, 418, 404, 364, 195, 40, 289, 132, 71, 329, 114, 143, 355, 116, 57, 167, 351, 261, 150, 179, 191, 143, 237, 360, 24, 125, 7, 367, 382, 321, 60])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(26+1) = _
  rw [pow_succ,basis_pow_26]
  exact checked_mul_residue 421 156 fTerms bases[26]! firstTerms q bases[27]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_28 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^28 =
    AdjoinRoot.mk f (polyValue 421 bases[28]!) := by
  let q : Terms := (denseTerms [157, 260, 158, 38, 82, 349, 101, 66, 78, 269, 99, 396, 284, 174, 301, 101, 243, 26, 289, 404, 89, 295, 260, 154, 273, 264, 125, 343, 51, 307, 372, 13, 328, 254, 5, 200, 165, 263, 256, 371, 382, 241, 247, 177, 216, 64, 227, 5, 160, 378, 203, 373, 141, 327, 364, 167, 204, 85, 415, 94, 231, 163, 263, 325, 291, 151, 68, 224, 381, 192, 108, 110, 215, 73, 9, 374])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(27+1) = _
  rw [pow_succ,basis_pow_27]
  exact checked_mul_residue 421 156 fTerms bases[27]! firstTerms q bases[28]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_29 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^29 =
    AdjoinRoot.mk f (polyValue 421 bases[29]!) := by
  let q : Terms := (denseTerms [410, 302, 74, 210, 379, 194, 359, 108, 93, 367, 58, 38, 7, 411, 339, 0, 177, 111, 385, 194, 162, 102, 73, 357, 84, 165, 348, 420, 136, 370, 184, 25, 133, 166, 20, 98, 393, 190, 135, 121, 51, 327, 169, 245, 381, 39, 350, 151, 72, 388, 367, 337, 94, 328, 257, 118, 45, 351, 57, 114, 144, 140, 350, 196, 295, 51, 302, 414, 179, 310, 8, 255, 113, 16, 28, 206])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(28+1) = _
  rw [pow_succ,basis_pow_28]
  exact checked_mul_residue 421 156 fTerms bases[28]! firstTerms q bases[29]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_30 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^30 =
    AdjoinRoot.mk f (polyValue 421 bases[30]!) := by
  let q : Terms := (denseTerms [116, 114, 169, 338, 295, 130, 286, 309, 373, 124, 322, 363, 341, 218, 120, 257, 26, 240, 73, 48, 315, 26, 363, 215, 270, 36, 277, 82, 93, 403, 89, 234, 38, 79, 243, 363, 229, 70, 26, 294, 42, 13, 287, 382, 157, 221, 164, 416, 27, 97, 67, 52, 363, 253, 181, 47, 284, 39, 2, 67, 66, 392, 409, 205, 249, 306, 416, 127, 255, 159, 67, 368, 220, 353, 32, 383])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(29+1) = _
  rw [pow_succ,basis_pow_29]
  exact checked_mul_residue 421 156 fTerms bases[29]! firstTerms q bases[30]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_31 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^31 =
    AdjoinRoot.mk f (polyValue 421 bases[31]!) := by
  let q : Terms := (denseTerms [406, 52, 64, 219, 203, 96, 202, 7, 335, 120, 23, 403, 152, 161, 48, 417, 91, 44, 282, 387, 169, 71, 314, 285, 53, 393, 49, 83, 118, 353, 264, 332, 208, 413, 217, 96, 347, 123, 416, 195, 312, 352, 274, 143, 78, 420, 183, 136, 384, 267, 113, 26, 119, 139, 98, 39, 19, 318, 339, 116, 281, 417, 41, 1, 4, 300, 96, 228, 34, 116, 224, 179, 37, 18, 411, 108])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(30+1) = _
  rw [pow_succ,basis_pow_30]
  exact checked_mul_residue 421 156 fTerms bases[30]! firstTerms q bases[31]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_32 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^32 =
    AdjoinRoot.mk f (polyValue 421 bases[32]!) := by
  let q : Terms := (denseTerms [43, 413, 378, 213, 47, 234, 73, 370, 22, 327, 193, 375, 237, 264, 261, 47, 169, 4, 15, 127, 363, 45, 173, 334, 79, 317, 217, 392, 250, 19, 113, 247, 236, 135, 62, 182, 349, 154, 41, 400, 350, 37, 261, 212, 231, 155, 174, 220, 101, 336, 135, 358, 285, 220, 51, 368, 166, 258, 301, 44, 25, 135, 176, 182, 63, 186, 385, 250, 50, 114, 136, 320, 59, 136, 354, 280])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(31+1) = _
  rw [pow_succ,basis_pow_31]
  exact checked_mul_residue 421 156 fTerms bases[31]! firstTerms q bases[32]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_33 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^33 =
    AdjoinRoot.mk f (polyValue 421 bases[33]!) := by
  let q : Terms := (denseTerms [176, 157, 370, 106, 134, 409, 224, 8, 211, 346, 7, 64, 313, 252, 382, 250, 234, 346, 398, 354, 275, 134, 303, 68, 283, 52, 300, 50, 380, 420, 258, 196, 372, 295, 91, 266, 133, 139, 254, 129, 192, 246, 310, 172, 201, 115, 274, 7, 145, 47, 0, 89, 119, 114, 328, 377, 286, 13, 89, 419, 222, 295, 33, 157, 89, 9, 178, 414, 276, 145, 209, 50, 407, 305, 54, 212])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(32+1) = _
  rw [pow_succ,basis_pow_32]
  exact checked_mul_residue 421 156 fTerms bases[32]! firstTerms q bases[33]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_34 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^34 =
    AdjoinRoot.mk f (polyValue 421 bases[34]!) := by
  let q : Terms := (denseTerms [416, 90, 308, 224, 231, 305, 9, 7, 196, 115, 145, 276, 69, 130, 383, 128, 213, 413, 38, 176, 415, 146, 112, 342, 24, 107, 413, 67, 359, 0, 359, 47, 151, 37, 176, 337, 400, 376, 76, 72, 234, 301, 311, 193, 227, 415, 304, 259, 386, 130, 261, 85, 387, 198, 181, 216, 134, 114, 166, 310, 74, 180, 141, 392, 181, 226, 16, 43, 124, 213, 410, 177, 287, 199, 64, 194])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(33+1) = _
  rw [pow_succ,basis_pow_33]
  exact checked_mul_residue 421 156 fTerms bases[33]! firstTerms q bases[34]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_35 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^35 =
    AdjoinRoot.mk f (polyValue 421 bases[35]!) := by
  let q : Terms := (denseTerms [198, 130, 350, 332, 176, 75, 306, 371, 116, 315, 242, 252, 320, 355, 29, 236, 31, 133, 291, 163, 182, 43, 349, 79, 387, 409, 240, 24, 96, 96, 326, 307, 43, 178, 416, 229, 248, 139, 27, 251, 261, 66, 65, 338, 71, 2, 218, 330, 384, 230, 79, 51, 41, 280, 412, 260, 188, 210, 277, 332, 177, 39, 78, 391, 287, 199, 339, 347, 126, 350, 342, 320, 321, 119, 374, 196])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(34+1) = _
  rw [pow_succ,basis_pow_34]
  exact checked_mul_residue 421 156 fTerms bases[34]! firstTerms q bases[35]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_36 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^36 =
    AdjoinRoot.mk f (polyValue 421 bases[36]!) := by
  let q : Terms := (denseTerms [306, 131, 98, 203, 215, 10, 4, 251, 286, 313, 177, 15, 244, 384, 288, 260, 335, 76, 316, 243, 325, 407, 297, 84, 369, 321, 124, 301, 309, 392, 37, 261, 264, 237, 153, 167, 370, 325, 355, 233, 410, 324, 312, 87, 180, 102, 120, 139, 369, 76, 57, 191, 120, 312, 190, 326, 43, 237, 33, 388, 163, 42, 365, 89, 283, 213, 391, 186, 47, 195, 28, 337, 322, 401, 395, 196])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(35+1) = _
  rw [pow_succ,basis_pow_35]
  exact checked_mul_residue 421 156 fTerms bases[35]! firstTerms q bases[36]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_37 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^37 =
    AdjoinRoot.mk f (polyValue 421 bases[37]!) := by
  let q : Terms := (denseTerms [202, 222, 28, 317, 209, 182, 123, 364, 240, 234, 310, 259, 284, 128, 36, 141, 341, 205, 396, 313, 277, 302, 30, 67, 365, 132, 173, 243, 212, 364, 229, 238, 298, 185, 221, 173, 102, 216, 205, 76, 329, 117, 146, 292, 245, 314, 50, 159, 381, 331, 159, 118, 320, 72, 344, 166, 171, 81, 371, 185, 372, 361, 212, 7, 204, 384, 46, 111, 112, 178, 316, 415, 222, 319, 49, 27])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(36+1) = _
  rw [pow_succ,basis_pow_36]
  exact checked_mul_residue 421 156 fTerms bases[36]! firstTerms q bases[37]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_38 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^38 =
    AdjoinRoot.mk f (polyValue 421 bases[38]!) := by
  let q : Terms := (denseTerms [50, 400, 301, 83, 218, 245, 85, 365, 333, 336, 358, 38, 352, 92, 298, 19, 181, 80, 35, 196, 78, 230, 380, 73, 291, 160, 261, 90, 110, 380, 225, 381, 365, 148, 418, 221, 65, 188, 220, 74, 102, 275, 180, 119, 26, 14, 87, 354, 39, 128, 138, 275, 335, 312, 250, 10, 174, 172, 182, 95, 363, 293, 292, 326, 180, 104, 243, 39, 374, 269, 239, 131, 371, 78, 186, 14])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(37+1) = _
  rw [pow_succ,basis_pow_37]
  exact checked_mul_residue 421 156 fTerms bases[37]! firstTerms q bases[38]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_39 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^39 =
    AdjoinRoot.mk f (polyValue 421 bases[39]!) := by
  let q : Terms := (denseTerms [335, 266, 84, 233, 207, 403, 175, 312, 415, 159, 28, 125, 0, 194, 130, 392, 4, 187, 17, 273, 271, 376, 2, 47, 167, 420, 152, 107, 205, 226, 240, 40, 343, 391, 84, 323, 120, 143, 363, 219, 323, 21, 317, 337, 183, 200, 351, 97, 244, 72, 362, 283, 144, 124, 104, 37, 99, 312, 252, 393, 287, 218, 133, 310, 23, 408, 179, 377, 183, 344, 14, 189, 65, 126, 9, 413])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(38+1) = _
  rw [pow_succ,basis_pow_38]
  exact checked_mul_residue 421 156 fTerms bases[38]! firstTerms q bases[39]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_40 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^40 =
    AdjoinRoot.mk f (polyValue 421 bases[40]!) := by
  let q : Terms := (denseTerms [216, 336, 129, 329, 56, 28, 206, 138, 356, 12, 19, 26, 263, 65, 325, 113, 289, 56, 260, 361, 389, 117, 194, 351, 191, 356, 366, 368, 86, 207, 84, 373, 408, 306, 63, 301, 411, 418, 101, 240, 276, 315, 24, 164, 158, 103, 353, 285, 344, 148, 177, 332, 120, 298, 322, 163, 376, 405, 151, 358, 9, 80, 28, 414, 120, 232, 237, 415, 136, 230, 382, 250, 141, 182, 233, 132])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(39+1) = _
  rw [pow_succ,basis_pow_39]
  exact checked_mul_residue 421 156 fTerms bases[39]! firstTerms q bases[40]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_41 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^41 =
    AdjoinRoot.mk f (polyValue 421 bases[41]!) := by
  let q : Terms := (denseTerms [252, 355, 201, 290, 293, 393, 113, 308, 393, 275, 113, 295, 373, 396, 62, 289, 232, 211, 328, 71, 267, 153, 205, 410, 313, 307, 417, 316, 414, 346, 38, 63, 398, 16, 329, 357, 41, 97, 195, 213, 157, 25, 317, 101, 273, 70, 400, 283, 194, 158, 180, 17, 182, 344, 34, 97, 289, 348, 194, 210, 95, 215, 181, 68, 88, 392, 132, 134, 132, 325, 143, 245, 392, 2, 18, 23])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(40+1) = _
  rw [pow_succ,basis_pow_40]
  exact checked_mul_residue 421 156 fTerms bases[40]! firstTerms q bases[41]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_42 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^42 =
    AdjoinRoot.mk f (polyValue 421 bases[42]!) := by
  let q : Terms := (denseTerms [221, 264, 394, 92, 12, 128, 346, 316, 372, 348, 40, 232, 55, 43, 161, 87, 357, 315, 398, 205, 272, 11, 413, 306, 256, 362, 110, 372, 153, 195, 346, 47, 49, 362, 323, 338, 200, 275, 376, 326, 67, 363, 66, 184, 408, 165, 335, 330, 346, 66, 373, 93, 131, 273, 62, 118, 206, 22, 266, 159, 47, 94, 9, 291, 258, 379, 25, 86, 12, 320, 405, 170, 314, 226, 95, 339])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(41+1) = _
  rw [pow_succ,basis_pow_41]
  exact checked_mul_residue 421 156 fTerms bases[41]! firstTerms q bases[42]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_43 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^43 =
    AdjoinRoot.mk f (polyValue 421 bases[43]!) := by
  let q : Terms := (denseTerms [173, 223, 291, 14, 100, 2, 264, 192, 223, 56, 129, 271, 80, 193, 362, 337, 95, 374, 318, 8, 212, 224, 157, 38, 310, 417, 25, 190, 380, 370, 239, 315, 394, 208, 66, 360, 0, 36, 1, 245, 327, 363, 194, 144, 347, 387, 94, 91, 86, 277, 181, 239, 14, 286, 257, 47, 391, 231, 327, 233, 147, 43, 247, 65, 89, 157, 417, 195, 300, 392, 237, 205, 78, 348, 358, 420])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(42+1) = _
  rw [pow_succ,basis_pow_42]
  exact checked_mul_residue 421 156 fTerms bases[42]! firstTerms q bases[43]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_44 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^44 =
    AdjoinRoot.mk f (polyValue 421 bases[44]!) := by
  let q : Terms := (denseTerms [122, 310, 56, 206, 267, 167, 275, 0, 134, 259, 344, 19, 40, 187, 197, 146, 197, 131, 42, 384, 238, 394, 80, 151, 191, 333, 210, 373, 107, 114, 161, 119, 306, 5, 338, 213, 64, 186, 387, 74, 67, 155, 174, 321, 324, 383, 236, 405, 398, 162, 67, 12, 353, 65, 308, 365, 418, 44, 324, 395, 277, 250, 378, 120, 32, 392, 301, 281, 291, 339, 50, 218, 68, 363, 158, 47])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(43+1) = _
  rw [pow_succ,basis_pow_43]
  exact checked_mul_residue 421 156 fTerms bases[43]! firstTerms q bases[44]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_45 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^45 =
    AdjoinRoot.mk f (polyValue 421 bases[45]!) := by
  let q : Terms := (denseTerms [147, 323, 49, 420, 34, 226, 172, 413, 132, 259, 108, 301, 202, 71, 110, 283, 15, 46, 411, 151, 219, 176, 178, 36, 296, 418, 163, 168, 390, 183, 78, 14, 248, 178, 248, 265, 229, 95, 76, 40, 29, 139, 243, 391, 294, 246, 121, 137, 395, 325, 345, 207, 227, 223, 202, 381, 279, 268, 389, 165, 224, 218, 197, 418, 172, 47, 111, 296, 317, 409, 380, 313, 75, 97, 110, 293])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(44+1) = _
  rw [pow_succ,basis_pow_44]
  exact checked_mul_residue 421 156 fTerms bases[44]! firstTerms q bases[45]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_46 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^46 =
    AdjoinRoot.mk f (polyValue 421 bases[46]!) := by
  let q : Terms := (denseTerms [54, 25, 72, 359, 373, 416, 324, 130, 385, 284, 163, 109, 263, 167, 110, 335, 308, 314, 146, 291, 197, 411, 47, 221, 24, 346, 289, 270, 38, 382, 202, 308, 345, 125, 415, 230, 108, 18, 259, 288, 194, 419, 85, 406, 214, 253, 360, 64, 386, 157, 420, 225, 72, 218, 251, 265, 93, 324, 127, 198, 145, 28, 261, 222, 329, 416, 349, 313, 133, 84, 42, 77, 244, 290, 418, 247])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(45+1) = _
  rw [pow_succ,basis_pow_45]
  exact checked_mul_residue 421 156 fTerms bases[45]! firstTerms q bases[46]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_47 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^47 =
    AdjoinRoot.mk f (polyValue 421 bases[47]!) := by
  let q : Terms := (denseTerms [320, 67, 237, 88, 272, 384, 86, 35, 332, 100, 360, 378, 381, 365, 4, 4, 238, 346, 163, 401, 306, 356, 57, 157, 71, 246, 148, 230, 145, 329, 22, 297, 396, 32, 336, 230, 412, 53, 320, 132, 410, 329, 148, 242, 221, 184, 247, 208, 36, 403, 312, 258, 227, 56, 270, 20, 10, 27, 347, 134, 197, 138, 135, 397, 406, 385, 365, 79, 211, 158, 358, 405, 323, 50, 198, 155])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(46+1) = _
  rw [pow_succ,basis_pow_46]
  exact checked_mul_residue 421 156 fTerms bases[46]! firstTerms q bases[47]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_48 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^48 =
    AdjoinRoot.mk f (polyValue 421 bases[48]!) := by
  let q : Terms := (denseTerms [108, 338, 78, 333, 128, 234, 100, 132, 251, 386, 27, 221, 280, 355, 86, 397, 175, 378, 200, 60, 112, 237, 81, 98, 112, 4, 305, 365, 135, 5, 356, 88, 400, 119, 400, 84, 58, 417, 62, 404, 348, 420, 278, 167, 298, 170, 43, 374, 17, 177, 241, 152, 290, 162, 395, 359, 222, 171, 129, 262, 369, 4, 352, 38, 153, 314, 39, 76, 179, 312, 33, 251, 135, 220, 201, 278])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(47+1) = _
  rw [pow_succ,basis_pow_47]
  exact checked_mul_residue 421 156 fTerms bases[47]! firstTerms q bases[48]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_49 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^49 =
    AdjoinRoot.mk f (polyValue 421 bases[49]!) := by
  let q : Terms := (denseTerms [74, 152, 289, 350, 34, 384, 326, 45, 347, 154, 172, 105, 152, 215, 418, 197, 135, 93, 218, 17, 286, 281, 60, 261, 366, 167, 147, 353, 31, 233, 222, 400, 382, 85, 82, 370, 355, 351, 279, 100, 65, 146, 97, 151, 376, 214, 90, 118, 209, 279, 380, 48, 415, 156, 397, 161, 47, 261, 384, 327, 138, 88, 302, 398, 121, 239, 26, 191, 374, 71, 158, 4, 304, 83, 143, 151])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(48+1) = _
  rw [pow_succ,basis_pow_48]
  exact checked_mul_residue 421 156 fTerms bases[48]! firstTerms q bases[49]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_50 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^50 =
    AdjoinRoot.mk f (polyValue 421 bases[50]!) := by
  let q : Terms := (denseTerms [187, 390, 194, 17, 85, 129, 278, 37, 371, 198, 53, 374, 22, 266, 27, 340, 348, 344, 117, 195, 326, 307, 330, 135, 285, 259, 51, 111, 376, 34, 78, 352, 205, 244, 358, 312, 121, 52, 235, 240, 171, 122, 109, 148, 313, 164, 302, 366, 271, 301, 86, 101, 38, 288, 80, 297, 225, 344, 267, 10, 18, 24, 255, 348, 177, 12, 87, 155, 3, 356, 64, 56, 57, 76, 45, 247])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(49+1) = _
  rw [pow_succ,basis_pow_49]
  exact checked_mul_residue 421 156 fTerms bases[49]! firstTerms q bases[50]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_51 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^51 =
    AdjoinRoot.mk f (polyValue 421 bases[51]!) := by
  let q : Terms := (denseTerms [286, 117, 134, 181, 188, 239, 328, 175, 304, 61, 298, 189, 333, 228, 141, 142, 331, 236, 335, 357, 400, 104, 412, 77, 339, 276, 308, 160, 20, 5, 246, 72, 201, 281, 361, 226, 188, 20, 380, 313, 391, 89, 264, 63, 196, 253, 314, 166, 322, 292, 261, 160, 411, 171, 21, 321, 282, 394, 56, 374, 157, 11, 202, 84, 243, 142, 409, 65, 11, 220, 156, 298, 55, 0, 158, 394])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(50+1) = _
  rw [pow_succ,basis_pow_50]
  exact checked_mul_residue 421 156 fTerms bases[50]! firstTerms q bases[51]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_52 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^52 =
    AdjoinRoot.mk f (polyValue 421 bases[52]!) := by
  let q : Terms := (denseTerms [142, 176, 85, 401, 78, 226, 254, 52, 206, 1, 227, 88, 96, 335, 181, 413, 201, 293, 304, 116, 112, 122, 267, 420, 264, 276, 354, 13, 214, 344, 36, 201, 354, 336, 59, 109, 241, 17, 121, 395, 295, 60, 203, 316, 232, 327, 284, 292, 54, 232, 38, 324, 239, 43, 331, 366, 156, 223, 99, 379, 108, 302, 155, 360, 65, 317, 282, 315, 241, 372, 222, 189, 285, 305, 335, 395])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(51+1) = _
  rw [pow_succ,basis_pow_51]
  exact checked_mul_residue 421 156 fTerms bases[51]! firstTerms q bases[52]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_53 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^53 =
    AdjoinRoot.mk f (polyValue 421 bases[53]!) := by
  let q : Terms := (denseTerms [348, 285, 364, 137, 412, 322, 358, 283, 138, 57, 147, 331, 120, 257, 292, 406, 3, 301, 297, 377, 130, 276, 355, 289, 175, 15, 404, 163, 295, 137, 127, 126, 112, 243, 199, 165, 419, 192, 220, 309, 92, 362, 238, 26, 0, 326, 176, 7, 356, 183, 318, 382, 186, 63, 413, 118, 171, 92, 273, 343, 293, 382, 163, 186, 37, 403, 163, 235, 296, 29, 259, 135, 393, 216, 188, 178])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(52+1) = _
  rw [pow_succ,basis_pow_52]
  exact checked_mul_residue 421 156 fTerms bases[52]! firstTerms q bases[53]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_54 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^54 =
    AdjoinRoot.mk f (polyValue 421 bases[54]!) := by
  let q : Terms := (denseTerms [248, 11, 12, 77, 269, 415, 386, 291, 322, 343, 172, 59, 413, 84, 138, 116, 87, 345, 49, 103, 305, 399, 43, 90, 28, 354, 347, 402, 395, 392, 104, 319, 55, 365, 319, 396, 390, 10, 303, 383, 324, 393, 245, 94, 275, 143, 334, 57, 205, 23, 108, 141, 85, 223, 169, 181, 405, 127, 330, 304, 389, 58, 217, 418, 245, 166, 13, 394, 230, 122, 99, 348, 159, 282, 85, 360])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(53+1) = _
  rw [pow_succ,basis_pow_53]
  exact checked_mul_residue 421 156 fTerms bases[53]! firstTerms q bases[54]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_55 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^55 =
    AdjoinRoot.mk f (polyValue 421 bases[55]!) := by
  let q : Terms := (denseTerms [68, 371, 72, 369, 51, 154, 296, 116, 248, 87, 39, 135, 189, 14, 206, 248, 288, 334, 143, 385, 213, 367, 395, 245, 106, 101, 315, 283, 264, 199, 340, 346, 159, 112, 227, 144, 101, 131, 293, 219, 397, 318, 94, 35, 252, 20, 308, 388, 355, 168, 191, 322, 267, 279, 80, 374, 187, 335, 297, 290, 5, 308, 100, 289, 388, 128, 272, 324, 28, 211, 272, 317, 340, 229, 383, 194])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(54+1) = _
  rw [pow_succ,basis_pow_54]
  exact checked_mul_residue 421 156 fTerms bases[54]! firstTerms q bases[55]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_56 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^56 =
    AdjoinRoot.mk f (polyValue 421 bases[56]!) := by
  let q : Terms := (denseTerms [171, 182, 360, 291, 45, 131, 385, 186, 335, 400, 189, 119, 413, 86, 272, 358, 21, 311, 183, 311, 419, 255, 171, 394, 254, 8, 354, 61, 113, 248, 185, 72, 229, 290, 414, 114, 409, 403, 276, 49, 87, 358, 380, 385, 390, 274, 152, 351, 87, 169, 51, 52, 407, 44, 222, 110, 134, 99, 159, 153, 265, 51, 125, 352, 254, 274, 66, 258, 56, 29, 313, 197, 343, 215, 412, 201])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(55+1) = _
  rw [pow_succ,basis_pow_55]
  exact checked_mul_residue 421 156 fTerms bases[55]! firstTerms q bases[56]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_57 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^57 =
    AdjoinRoot.mk f (polyValue 421 bases[57]!) := by
  let q : Terms := (denseTerms [323, 265, 377, 380, 411, 277, 162, 218, 308, 346, 191, 73, 159, 167, 82, 269, 73, 406, 408, 275, 126, 216, 129, 241, 117, 196, 377, 247, 233, 48, 152, 392, 215, 334, 328, 216, 274, 88, 408, 191, 7, 274, 101, 17, 122, 275, 158, 22, 234, 144, 229, 69, 315, 215, 89, 82, 350, 370, 157, 182, 340, 400, 9, 333, 106, 98, 288, 324, 338, 51, 200, 157, 416, 128, 361, 170])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(56+1) = _
  rw [pow_succ,basis_pow_56]
  exact checked_mul_residue 421 156 fTerms bases[56]! firstTerms q bases[57]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_58 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^58 =
    AdjoinRoot.mk f (polyValue 421 bases[58]!) := by
  let q : Terms := (denseTerms [201, 323, 8, 120, 183, 8, 49, 93, 147, 76, 130, 151, 371, 13, 163, 174, 357, 114, 46, 86, 244, 137, 118, 163, 275, 186, 346, 177, 36, 336, 58, 334, 383, 309, 416, 179, 165, 234, 58, 81, 29, 48, 262, 169, 140, 103, 189, 403, 85, 413, 403, 293, 145, 124, 0, 417, 11, 19, 399, 188, 325, 35, 146, 353, 66, 318, 282, 49, 90, 287, 134, 251, 280, 208, 295, 328])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(57+1) = _
  rw [pow_succ,basis_pow_57]
  exact checked_mul_residue 421 156 fTerms bases[57]! firstTerms q bases[58]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_59 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^59 =
    AdjoinRoot.mk f (polyValue 421 bases[59]!) := by
  let q : Terms := (denseTerms [147, 203, 329, 53, 36, 175, 390, 314, 226, 302, 301, 188, 389, 169, 97, 7, 228, 4, 321, 69, 418, 339, 304, 68, 254, 398, 192, 289, 326, 56, 83, 334, 72, 154, 358, 56, 1, 373, 173, 137, 220, 196, 108, 209, 327, 355, 172, 418, 158, 252, 88, 213, 315, 8, 304, 24, 164, 315, 364, 61, 6, 131, 374, 359, 105, 68, 185, 361, 71, 55, 383, 281, 177, 307, 192, 402])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(58+1) = _
  rw [pow_succ,basis_pow_58]
  exact checked_mul_residue 421 156 fTerms bases[58]! firstTerms q bases[59]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_60 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^60 =
    AdjoinRoot.mk f (polyValue 421 bases[60]!) := by
  let q : Terms := (denseTerms [110, 335, 153, 139, 237, 166, 314, 316, 374, 4, 232, 146, 282, 321, 289, 117, 323, 78, 169, 63, 344, 77, 157, 15, 187, 206, 308, 278, 263, 19, 59, 129, 176, 18, 235, 78, 398, 47, 291, 338, 292, 343, 187, 188, 129, 147, 104, 405, 109, 251, 312, 186, 161, 173, 377, 265, 105, 67, 338, 120, 159, 326, 400, 198, 250, 53, 11, 308, 70, 372, 352, 29, 121, 13, 28, 248])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(59+1) = _
  rw [pow_succ,basis_pow_59]
  exact checked_mul_residue 421 156 fTerms bases[59]! firstTerms q bases[60]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_61 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^61 =
    AdjoinRoot.mk f (polyValue 421 bases[61]!) := by
  let q : Terms := (denseTerms [415, 105, 49, 39, 103, 4, 343, 386, 258, 297, 204, 129, 354, 194, 189, 356, 139, 79, 379, 217, 9, 38, 40, 394, 312, 145, 26, 78, 410, 304, 23, 282, 250, 379, 125, 375, 20, 353, 406, 219, 198, 172, 89, 138, 6, 46, 95, 420, 401, 313, 255, 286, 6, 270, 222, 358, 405, 249, 323, 207, 313, 328, 203, 263, 77, 71, 97, 25, 106, 165, 325, 97, 300, 145, 209, 227])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(60+1) = _
  rw [pow_succ,basis_pow_60]
  exact checked_mul_residue 421 156 fTerms bases[60]! firstTerms q bases[61]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_62 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^62 =
    AdjoinRoot.mk f (polyValue 421 bases[62]!) := by
  let q : Terms := (denseTerms [370, 54, 221, 279, 320, 64, 141, 415, 267, 230, 347, 239, 177, 193, 198, 372, 258, 322, 271, 337, 297, 227, 281, 31, 217, 66, 192, 219, 362, 269, 400, 350, 45, 11, 104, 233, 336, 383, 156, 309, 252, 100, 340, 39, 282, 375, 336, 45, 162, 362, 180, 153, 277, 89, 73, 180, 373, 333, 6, 182, 164, 310, 120, 344, 129, 408, 209, 200, 311, 213, 315, 103, 205, 319, 329, 355])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(61+1) = _
  rw [pow_succ,basis_pow_61]
  exact checked_mul_residue 421 156 fTerms bases[61]! firstTerms q bases[62]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_63 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^63 =
    AdjoinRoot.mk f (polyValue 421 bases[63]!) := by
  let q : Terms := (denseTerms [19, 17, 209, 21, 163, 5, 324, 402, 35, 10, 326, 406, 354, 9, 282, 182, 37, 319, 400, 271, 97, 344, 27, 382, 257, 145, 44, 289, 107, 200, 323, 267, 396, 180, 327, 135, 140, 179, 282, 231, 283, 249, 161, 15, 300, 348, 289, 273, 117, 236, 153, 332, 136, 322, 161, 129, 87, 376, 195, 88, 358, 161, 250, 10, 256, 229, 275, 263, 201, 264, 119, 123, 81, 256, 14, 27])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(62+1) = _
  rw [pow_succ,basis_pow_62]
  exact checked_mul_residue 421 156 fTerms bases[62]! firstTerms q bases[63]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_64 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^64 =
    AdjoinRoot.mk f (polyValue 421 bases[64]!) := by
  let q : Terms := (denseTerms [91, 89, 259, 251, 104, 314, 81, 245, 3, 159, 65, 191, 218, 349, 390, 188, 405, 371, 92, 419, 391, 341, 39, 49, 360, 176, 6, 411, 404, 287, 49, 162, 31, 4, 201, 51, 224, 139, 14, 131, 98, 50, 214, 370, 344, 15, 264, 196, 327, 81, 398, 324, 184, 334, 351, 141, 339, 378, 352, 172, 257, 145, 284, 407, 211, 268, 366, 266, 79, 341, 418, 182, 377, 247, 311, 213])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(63+1) = _
  rw [pow_succ,basis_pow_63]
  exact checked_mul_residue 421 156 fTerms bases[63]! firstTerms q bases[64]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_65 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^65 =
    AdjoinRoot.mk f (polyValue 421 bases[65]!) := by
  let q : Terms := (denseTerms [118, 101, 242, 262, 42, 205, 167, 114, 195, 219, 190, 285, 303, 85, 420, 173, 85, 6, 117, 148, 222, 380, 216, 410, 319, 300, 111, 221, 314, 312, 245, 401, 190, 249, 50, 12, 17, 297, 249, 57, 134, 204, 144, 327, 138, 314, 364, 150, 252, 300, 139, 315, 139, 248, 165, 150, 88, 110, 120, 301, 78, 355, 377, 112, 93, 173, 405, 141, 197, 283, 7, 342, 15, 104, 120, 113])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(64+1) = _
  rw [pow_succ,basis_pow_64]
  exact checked_mul_residue 421 156 fTerms bases[64]! firstTerms q bases[65]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_66 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^66 =
    AdjoinRoot.mk f (polyValue 421 bases[66]!) := by
  let q : Terms := (denseTerms [79, 198, 407, 114, 55, 319, 229, 74, 7, 402, 393, 177, 138, 173, 61, 355, 94, 31, 289, 23, 145, 396, 323, 64, 162, 153, 227, 262, 156, 156, 175, 127, 411, 187, 34, 131, 197, 59, 285, 71, 247, 89, 400, 73, 250, 418, 266, 333, 77, 49, 301, 258, 299, 63, 43, 94, 58, 368, 201, 358, 198, 20, 126, 304, 378, 333, 110, 72, 76, 391, 139, 140, 52, 184, 32, 135])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(65+1) = _
  rw [pow_succ,basis_pow_65]
  exact checked_mul_residue 421 156 fTerms bases[65]! firstTerms q bases[66]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_67 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^67 =
    AdjoinRoot.mk f (polyValue 421 bases[67]!) := by
  let q : Terms := (denseTerms [9, 20, 103, 322, 89, 409, 240, 30, 176, 382, 22, 384, 237, 380, 168, 68, 28, 190, 207, 306, 223, 158, 325, 312, 406, 415, 194, 180, 265, 385, 179, 361, 337, 375, 156, 409, 369, 412, 81, 45, 301, 157, 57, 98, 109, 11, 354, 353, 327, 194, 67, 293, 134, 259, 227, 208, 334, 315, 340, 390, 412, 359, 62, 420, 34, 216, 398, 166, 145, 390, 211, 392, 372, 261, 217, 390])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(66+1) = _
  rw [pow_succ,basis_pow_66]
  exact checked_mul_residue 421 156 fTerms bases[66]! firstTerms q bases[67]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_68 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^68 =
    AdjoinRoot.mk f (polyValue 421 bases[68]!) := by
  let q : Terms := (denseTerms [85, 233, 419, 395, 33, 28, 286, 202, 326, 101, 341, 62, 356, 48, 164, 272, 74, 65, 81, 309, 295, 176, 154, 5, 59, 22, 263, 112, 194, 342, 293, 414, 330, 242, 67, 341, 390, 312, 413, 22, 302, 322, 69, 189, 270, 141, 369, 358, 343, 403, 235, 188, 244, 4, 338, 163, 211, 372, 384, 240, 176, 189, 360, 37, 286, 186, 75, 241, 54, 37, 107, 341, 401, 23, 154, 358])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(67+1) = _
  rw [pow_succ,basis_pow_67]
  exact checked_mul_residue 421 156 fTerms bases[67]! firstTerms q bases[68]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_69 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^69 =
    AdjoinRoot.mk f (polyValue 421 bases[69]!) := by
  let q : Terms := (denseTerms [375, 360, 137, 89, 208, 265, 39, 98, 28, 401, 235, 297, 360, 308, 71, 7, 136, 188, 339, 377, 35, 258, 274, 255, 267, 141, 147, 53, 17, 349, 281, 101, 409, 305, 50, 360, 416, 237, 298, 419, 391, 282, 373, 99, 375, 345, 386, 123, 11, 290, 231, 296, 333, 127, 238, 135, 200, 246, 14, 101, 354, 175, 142, 85, 31, 318, 46, 382, 4, 230, 90, 311, 401, 205, 204, 295])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(68+1) = _
  rw [pow_succ,basis_pow_68]
  exact checked_mul_residue 421 156 fTerms bases[68]! firstTerms q bases[69]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_70 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^70 =
    AdjoinRoot.mk f (polyValue 421 bases[70]!) := by
  let q : Terms := (denseTerms [53, 194, 62, 160, 170, 387, 187, 182, 272, 146, 367, 32, 305, 11, 229, 120, 177, 35, 169, 168, 209, 297, 413, 138, 325, 223, 132, 218, 58, 28, 296, 165, 132, 420, 370, 365, 34, 223, 157, 294, 169, 359, 384, 143, 115, 120, 251, 137, 408, 415, 111, 159, 334, 286, 330, 336, 363, 201, 231, 228, 247, 357, 288, 282, 263, 81, 412, 21, 317, 390, 61, 213, 146, 6, 294, 323])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(69+1) = _
  rw [pow_succ,basis_pow_69]
  exact checked_mul_residue 421 156 fTerms bases[69]! firstTerms q bases[70]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_71 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^71 =
    AdjoinRoot.mk f (polyValue 421 bases[71]!) := by
  let q : Terms := (denseTerms [324, 319, 87, 379, 250, 124, 57, 146, 92, 7, 83, 149, 57, 267, 371, 247, 151, 89, 231, 210, 304, 135, 311, 52, 282, 284, 395, 205, 319, 406, 154, 20, 5, 200, 352, 224, 316, 261, 179, 386, 111, 10, 414, 122, 173, 170, 391, 349, 38, 145, 127, 7, 238, 326, 289, 104, 278, 293, 414, 147, 46, 79, 220, 156, 357, 137, 62, 141, 231, 21, 125, 377, 257, 67, 371, 96])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(70+1) = _
  rw [pow_succ,basis_pow_70]
  exact checked_mul_residue 421 156 fTerms bases[70]! firstTerms q bases[71]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_72 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^72 =
    AdjoinRoot.mk f (polyValue 421 bases[72]!) := by
  let q : Terms := (denseTerms [69, 115, 279, 181, 240, 289, 197, 410, 324, 362, 251, 140, 192, 368, 403, 92, 309, 90, 357, 399, 215, 141, 199, 412, 212, 222, 296, 75, 15, 221, 238, 404, 383, 220, 187, 198, 355, 332, 356, 175, 4, 351, 348, 398, 225, 194, 238, 209, 276, 127, 296, 409, 229, 366, 286, 363, 83, 222, 230, 323, 312, 59, 271, 386, 253, 269, 30, 262, 163, 118, 270, 25, 14, 357, 273, 308])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(71+1) = _
  rw [pow_succ,basis_pow_71]
  exact checked_mul_residue 421 156 fTerms bases[71]! firstTerms q bases[72]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_73 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^73 =
    AdjoinRoot.mk f (polyValue 421 bases[73]!) := by
  let q : Terms := (denseTerms [266, 33, 20, 168, 103, 238, 33, 348, 63, 188, 129, 306, 213, 326, 310, 396, 281, 241, 102, 378, 306, 353, 17, 89, 410, 126, 102, 93, 235, 134, 85, 375, 351, 358, 183, 268, 297, 387, 304, 367, 301, 108, 53, 371, 105, 148, 352, 112, 73, 75, 412, 173, 193, 9, 106, 324, 292, 6, 36, 351, 279, 382, 46, 280, 102, 386, 257, 13, 16, 283, 149, 128, 361, 75, 205, 274])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(72+1) = _
  rw [pow_succ,basis_pow_72]
  exact checked_mul_residue 421 156 fTerms bases[72]! firstTerms q bases[73]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_74 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^74 =
    AdjoinRoot.mk f (polyValue 421 bases[74]!) := by
  let q : Terms := (denseTerms [379, 90, 283, 412, 248, 290, 275, 169, 41, 365, 46, 193, 418, 238, 255, 259, 212, 185, 267, 137, 324, 277, 64, 110, 30, 107, 184, 136, 295, 352, 131, 3, 66, 324, 164, 386, 107, 315, 68, 4, 305, 206, 265, 360, 3, 351, 229, 115, 236, 414, 129, 60, 104, 80, 200, 366, 124, 392, 278, 306, 341, 32, 231, 315, 326, 278, 166, 94, 99, 279, 131, 81, 267, 406, 366, 60])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(73+1) = _
  rw [pow_succ,basis_pow_73]
  exact checked_mul_residue 421 156 fTerms bases[73]! firstTerms q bases[74]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_75 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^75 =
    AdjoinRoot.mk f (polyValue 421 bases[75]!) := by
  let q : Terms := (denseTerms [50, 346, 206, 271, 15, 60, 77, 370, 101, 349, 289, 29, 291, 72, 252, 278, 124, 98, 1, 227, 100, 246, 232, 118, 40, 398, 313, 177, 51, 202, 215, 213, 22, 322, 218, 213, 319, 202, 259, 184, 164, 176, 160, 32, 356, 223, 288, 124, 374, 271, 334, 278, 244, 162, 71, 317, 291, 37, 245, 175, 75, 65, 396, 316, 257, 80, 39, 172, 77, 86, 301, 416, 69, 213, 363, 313])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(74+1) = _
  rw [pow_succ,basis_pow_74]
  exact checked_mul_residue 421 156 fTerms bases[74]! firstTerms q bases[75]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_pow_76 : (AdjoinRoot.mk f (polyValue 421 firstTerms))^76 =
    AdjoinRoot.mk f (polyValue 421 bases[76]!) := by
  let q : Terms := (denseTerms [276, 405, 397, 28, 227, 94, 250, 375, 334, 65, 117, 174, 186, 99, 187, 372, 282, 289, 413, 28, 303, 83, 306, 340, 269, 34, 198, 208, 302, 171, 265, 193, 339, 18, 339, 322, 376, 192, 58, 27, 250, 306, 3, 265, 36, 410, 318, 303, 417, 304, 110, 44, 10, 74, 345, 99, 43, 413, 344, 414, 136, 262, 276, 42, 192, 192, 377, 54, 378, 266, 409, 180, 263, 106, 63, 182])
  change (AdjoinRoot.mk f (polyValue 421 firstTerms))^(75+1) = _
  rw [pow_succ,basis_pow_75]
  exact checked_mul_residue 421 156 fTerms bases[75]! firstTerms q bases[76]! (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem basis_correct (i : ℕ) (hi : i < 77) :
    (AdjoinRoot.mk f (polyValue 421 firstTerms))^i = AdjoinRoot.mk f (polyValue 421 bases[i]!) := by
  have h (j : Fin 77) : (AdjoinRoot.mk f (polyValue 421 firstTerms))^j.val =
      AdjoinRoot.mk f (polyValue 421 bases[j.val]!) := by
    fin_cases j
    · exact basis_pow_0
    · exact basis_pow_1
    · exact basis_pow_2
    · exact basis_pow_3
    · exact basis_pow_4
    · exact basis_pow_5
    · exact basis_pow_6
    · exact basis_pow_7
    · exact basis_pow_8
    · exact basis_pow_9
    · exact basis_pow_10
    · exact basis_pow_11
    · exact basis_pow_12
    · exact basis_pow_13
    · exact basis_pow_14
    · exact basis_pow_15
    · exact basis_pow_16
    · exact basis_pow_17
    · exact basis_pow_18
    · exact basis_pow_19
    · exact basis_pow_20
    · exact basis_pow_21
    · exact basis_pow_22
    · exact basis_pow_23
    · exact basis_pow_24
    · exact basis_pow_25
    · exact basis_pow_26
    · exact basis_pow_27
    · exact basis_pow_28
    · exact basis_pow_29
    · exact basis_pow_30
    · exact basis_pow_31
    · exact basis_pow_32
    · exact basis_pow_33
    · exact basis_pow_34
    · exact basis_pow_35
    · exact basis_pow_36
    · exact basis_pow_37
    · exact basis_pow_38
    · exact basis_pow_39
    · exact basis_pow_40
    · exact basis_pow_41
    · exact basis_pow_42
    · exact basis_pow_43
    · exact basis_pow_44
    · exact basis_pow_45
    · exact basis_pow_46
    · exact basis_pow_47
    · exact basis_pow_48
    · exact basis_pow_49
    · exact basis_pow_50
    · exact basis_pow_51
    · exact basis_pow_52
    · exact basis_pow_53
    · exact basis_pow_54
    · exact basis_pow_55
    · exact basis_pow_56
    · exact basis_pow_57
    · exact basis_pow_58
    · exact basis_pow_59
    · exact basis_pow_60
    · exact basis_pow_61
    · exact basis_pow_62
    · exact basis_pow_63
    · exact basis_pow_64
    · exact basis_pow_65
    · exact basis_pow_66
    · exact basis_pow_67
    · exact basis_pow_68
    · exact basis_pow_69
    · exact basis_pow_70
    · exact basis_pow_71
    · exact basis_pow_72
    · exact basis_pow_73
    · exact basis_pow_74
    · exact basis_pow_75
    · exact basis_pow_76
  exact h ⟨i,hi⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem eval_step (i : ℕ)
    (hs : remainders[i]!.all (fun a => decide (a.1 < 77)) = true)
    (hEval : coefficientCheck 421 78 (evaluatedTerms remainders[i]! (fun j => bases[j]!))
      remainders[i+1]!) :
    (AdjoinRoot.mk f (polyValue 421 remainders[i]!))^421 =
      AdjoinRoot.mk f (polyValue 421 remainders[i+1]!) := by
  calc
    _ = aeval (AdjoinRoot.mk f (polyValue 421 firstTerms)) (polyValue 421 remainders[i]!) :=
      frobenius_transport first_eq
    _ = AdjoinRoot.mk f (polyValue 421 (evaluatedTerms remainders[i]! (fun j => bases[j]!))) :=
      eval_check _ _ basis_correct hs
    _ = _ := congrArg (AdjoinRoot.mk f) (coefficient_check_sound hEval)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_1 : AdjoinRoot.mk f (X^(421^1)) =
    AdjoinRoot.mk f (polyValue 421 remainders[1]!) := by
  change _ = AdjoinRoot.mk f (polyValue 421 firstTerms)
  simpa only [pow_one] using first_eq

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_2 : AdjoinRoot.mk f (X^(421^2)) =
    AdjoinRoot.mk f (polyValue 421 remainders[2]!) := by
  exact frobenius_succ frob_1 (eval_step 1 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_3 : AdjoinRoot.mk f (X^(421^3)) =
    AdjoinRoot.mk f (polyValue 421 remainders[3]!) := by
  exact frobenius_succ frob_2 (eval_step 2 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_4 : AdjoinRoot.mk f (X^(421^4)) =
    AdjoinRoot.mk f (polyValue 421 remainders[4]!) := by
  exact frobenius_succ frob_3 (eval_step 3 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_5 : AdjoinRoot.mk f (X^(421^5)) =
    AdjoinRoot.mk f (polyValue 421 remainders[5]!) := by
  exact frobenius_succ frob_4 (eval_step 4 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_6 : AdjoinRoot.mk f (X^(421^6)) =
    AdjoinRoot.mk f (polyValue 421 remainders[6]!) := by
  exact frobenius_succ frob_5 (eval_step 5 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_7 : AdjoinRoot.mk f (X^(421^7)) =
    AdjoinRoot.mk f (polyValue 421 remainders[7]!) := by
  exact frobenius_succ frob_6 (eval_step 6 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_8 : AdjoinRoot.mk f (X^(421^8)) =
    AdjoinRoot.mk f (polyValue 421 remainders[8]!) := by
  exact frobenius_succ frob_7 (eval_step 7 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_9 : AdjoinRoot.mk f (X^(421^9)) =
    AdjoinRoot.mk f (polyValue 421 remainders[9]!) := by
  exact frobenius_succ frob_8 (eval_step 8 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_10 : AdjoinRoot.mk f (X^(421^10)) =
    AdjoinRoot.mk f (polyValue 421 remainders[10]!) := by
  exact frobenius_succ frob_9 (eval_step 9 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_11 : AdjoinRoot.mk f (X^(421^11)) =
    AdjoinRoot.mk f (polyValue 421 remainders[11]!) := by
  exact frobenius_succ frob_10 (eval_step 10 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_12 : AdjoinRoot.mk f (X^(421^12)) =
    AdjoinRoot.mk f (polyValue 421 remainders[12]!) := by
  exact frobenius_succ frob_11 (eval_step 11 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_13 : AdjoinRoot.mk f (X^(421^13)) =
    AdjoinRoot.mk f (polyValue 421 remainders[13]!) := by
  exact frobenius_succ frob_12 (eval_step 12 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_14 : AdjoinRoot.mk f (X^(421^14)) =
    AdjoinRoot.mk f (polyValue 421 remainders[14]!) := by
  exact frobenius_succ frob_13 (eval_step 13 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_15 : AdjoinRoot.mk f (X^(421^15)) =
    AdjoinRoot.mk f (polyValue 421 remainders[15]!) := by
  exact frobenius_succ frob_14 (eval_step 14 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_16 : AdjoinRoot.mk f (X^(421^16)) =
    AdjoinRoot.mk f (polyValue 421 remainders[16]!) := by
  exact frobenius_succ frob_15 (eval_step 15 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_17 : AdjoinRoot.mk f (X^(421^17)) =
    AdjoinRoot.mk f (polyValue 421 remainders[17]!) := by
  exact frobenius_succ frob_16 (eval_step 16 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_18 : AdjoinRoot.mk f (X^(421^18)) =
    AdjoinRoot.mk f (polyValue 421 remainders[18]!) := by
  exact frobenius_succ frob_17 (eval_step 17 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_19 : AdjoinRoot.mk f (X^(421^19)) =
    AdjoinRoot.mk f (polyValue 421 remainders[19]!) := by
  exact frobenius_succ frob_18 (eval_step 18 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_20 : AdjoinRoot.mk f (X^(421^20)) =
    AdjoinRoot.mk f (polyValue 421 remainders[20]!) := by
  exact frobenius_succ frob_19 (eval_step 19 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_21 : AdjoinRoot.mk f (X^(421^21)) =
    AdjoinRoot.mk f (polyValue 421 remainders[21]!) := by
  exact frobenius_succ frob_20 (eval_step 20 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_22 : AdjoinRoot.mk f (X^(421^22)) =
    AdjoinRoot.mk f (polyValue 421 remainders[22]!) := by
  exact frobenius_succ frob_21 (eval_step 21 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_23 : AdjoinRoot.mk f (X^(421^23)) =
    AdjoinRoot.mk f (polyValue 421 remainders[23]!) := by
  exact frobenius_succ frob_22 (eval_step 22 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_24 : AdjoinRoot.mk f (X^(421^24)) =
    AdjoinRoot.mk f (polyValue 421 remainders[24]!) := by
  exact frobenius_succ frob_23 (eval_step 23 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_25 : AdjoinRoot.mk f (X^(421^25)) =
    AdjoinRoot.mk f (polyValue 421 remainders[25]!) := by
  exact frobenius_succ frob_24 (eval_step 24 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_26 : AdjoinRoot.mk f (X^(421^26)) =
    AdjoinRoot.mk f (polyValue 421 remainders[26]!) := by
  exact frobenius_succ frob_25 (eval_step 25 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_27 : AdjoinRoot.mk f (X^(421^27)) =
    AdjoinRoot.mk f (polyValue 421 remainders[27]!) := by
  exact frobenius_succ frob_26 (eval_step 26 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_28 : AdjoinRoot.mk f (X^(421^28)) =
    AdjoinRoot.mk f (polyValue 421 remainders[28]!) := by
  exact frobenius_succ frob_27 (eval_step 27 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_29 : AdjoinRoot.mk f (X^(421^29)) =
    AdjoinRoot.mk f (polyValue 421 remainders[29]!) := by
  exact frobenius_succ frob_28 (eval_step 28 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_30 : AdjoinRoot.mk f (X^(421^30)) =
    AdjoinRoot.mk f (polyValue 421 remainders[30]!) := by
  exact frobenius_succ frob_29 (eval_step 29 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_31 : AdjoinRoot.mk f (X^(421^31)) =
    AdjoinRoot.mk f (polyValue 421 remainders[31]!) := by
  exact frobenius_succ frob_30 (eval_step 30 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_32 : AdjoinRoot.mk f (X^(421^32)) =
    AdjoinRoot.mk f (polyValue 421 remainders[32]!) := by
  exact frobenius_succ frob_31 (eval_step 31 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_33 : AdjoinRoot.mk f (X^(421^33)) =
    AdjoinRoot.mk f (polyValue 421 remainders[33]!) := by
  exact frobenius_succ frob_32 (eval_step 32 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_34 : AdjoinRoot.mk f (X^(421^34)) =
    AdjoinRoot.mk f (polyValue 421 remainders[34]!) := by
  exact frobenius_succ frob_33 (eval_step 33 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_35 : AdjoinRoot.mk f (X^(421^35)) =
    AdjoinRoot.mk f (polyValue 421 remainders[35]!) := by
  exact frobenius_succ frob_34 (eval_step 34 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_36 : AdjoinRoot.mk f (X^(421^36)) =
    AdjoinRoot.mk f (polyValue 421 remainders[36]!) := by
  exact frobenius_succ frob_35 (eval_step 35 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_37 : AdjoinRoot.mk f (X^(421^37)) =
    AdjoinRoot.mk f (polyValue 421 remainders[37]!) := by
  exact frobenius_succ frob_36 (eval_step 36 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_38 : AdjoinRoot.mk f (X^(421^38)) =
    AdjoinRoot.mk f (polyValue 421 remainders[38]!) := by
  exact frobenius_succ frob_37 (eval_step 37 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_39 : AdjoinRoot.mk f (X^(421^39)) =
    AdjoinRoot.mk f (polyValue 421 remainders[39]!) := by
  exact frobenius_succ frob_38 (eval_step 38 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_40 : AdjoinRoot.mk f (X^(421^40)) =
    AdjoinRoot.mk f (polyValue 421 remainders[40]!) := by
  exact frobenius_succ frob_39 (eval_step 39 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_41 : AdjoinRoot.mk f (X^(421^41)) =
    AdjoinRoot.mk f (polyValue 421 remainders[41]!) := by
  exact frobenius_succ frob_40 (eval_step 40 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_42 : AdjoinRoot.mk f (X^(421^42)) =
    AdjoinRoot.mk f (polyValue 421 remainders[42]!) := by
  exact frobenius_succ frob_41 (eval_step 41 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_43 : AdjoinRoot.mk f (X^(421^43)) =
    AdjoinRoot.mk f (polyValue 421 remainders[43]!) := by
  exact frobenius_succ frob_42 (eval_step 42 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_44 : AdjoinRoot.mk f (X^(421^44)) =
    AdjoinRoot.mk f (polyValue 421 remainders[44]!) := by
  exact frobenius_succ frob_43 (eval_step 43 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_45 : AdjoinRoot.mk f (X^(421^45)) =
    AdjoinRoot.mk f (polyValue 421 remainders[45]!) := by
  exact frobenius_succ frob_44 (eval_step 44 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_46 : AdjoinRoot.mk f (X^(421^46)) =
    AdjoinRoot.mk f (polyValue 421 remainders[46]!) := by
  exact frobenius_succ frob_45 (eval_step 45 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_47 : AdjoinRoot.mk f (X^(421^47)) =
    AdjoinRoot.mk f (polyValue 421 remainders[47]!) := by
  exact frobenius_succ frob_46 (eval_step 46 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_48 : AdjoinRoot.mk f (X^(421^48)) =
    AdjoinRoot.mk f (polyValue 421 remainders[48]!) := by
  exact frobenius_succ frob_47 (eval_step 47 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_49 : AdjoinRoot.mk f (X^(421^49)) =
    AdjoinRoot.mk f (polyValue 421 remainders[49]!) := by
  exact frobenius_succ frob_48 (eval_step 48 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_50 : AdjoinRoot.mk f (X^(421^50)) =
    AdjoinRoot.mk f (polyValue 421 remainders[50]!) := by
  exact frobenius_succ frob_49 (eval_step 49 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_51 : AdjoinRoot.mk f (X^(421^51)) =
    AdjoinRoot.mk f (polyValue 421 remainders[51]!) := by
  exact frobenius_succ frob_50 (eval_step 50 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_52 : AdjoinRoot.mk f (X^(421^52)) =
    AdjoinRoot.mk f (polyValue 421 remainders[52]!) := by
  exact frobenius_succ frob_51 (eval_step 51 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_53 : AdjoinRoot.mk f (X^(421^53)) =
    AdjoinRoot.mk f (polyValue 421 remainders[53]!) := by
  exact frobenius_succ frob_52 (eval_step 52 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_54 : AdjoinRoot.mk f (X^(421^54)) =
    AdjoinRoot.mk f (polyValue 421 remainders[54]!) := by
  exact frobenius_succ frob_53 (eval_step 53 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_55 : AdjoinRoot.mk f (X^(421^55)) =
    AdjoinRoot.mk f (polyValue 421 remainders[55]!) := by
  exact frobenius_succ frob_54 (eval_step 54 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_56 : AdjoinRoot.mk f (X^(421^56)) =
    AdjoinRoot.mk f (polyValue 421 remainders[56]!) := by
  exact frobenius_succ frob_55 (eval_step 55 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_57 : AdjoinRoot.mk f (X^(421^57)) =
    AdjoinRoot.mk f (polyValue 421 remainders[57]!) := by
  exact frobenius_succ frob_56 (eval_step 56 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_58 : AdjoinRoot.mk f (X^(421^58)) =
    AdjoinRoot.mk f (polyValue 421 remainders[58]!) := by
  exact frobenius_succ frob_57 (eval_step 57 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_59 : AdjoinRoot.mk f (X^(421^59)) =
    AdjoinRoot.mk f (polyValue 421 remainders[59]!) := by
  exact frobenius_succ frob_58 (eval_step 58 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_60 : AdjoinRoot.mk f (X^(421^60)) =
    AdjoinRoot.mk f (polyValue 421 remainders[60]!) := by
  exact frobenius_succ frob_59 (eval_step 59 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_61 : AdjoinRoot.mk f (X^(421^61)) =
    AdjoinRoot.mk f (polyValue 421 remainders[61]!) := by
  exact frobenius_succ frob_60 (eval_step 60 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_62 : AdjoinRoot.mk f (X^(421^62)) =
    AdjoinRoot.mk f (polyValue 421 remainders[62]!) := by
  exact frobenius_succ frob_61 (eval_step 61 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_63 : AdjoinRoot.mk f (X^(421^63)) =
    AdjoinRoot.mk f (polyValue 421 remainders[63]!) := by
  exact frobenius_succ frob_62 (eval_step 62 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_64 : AdjoinRoot.mk f (X^(421^64)) =
    AdjoinRoot.mk f (polyValue 421 remainders[64]!) := by
  exact frobenius_succ frob_63 (eval_step 63 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_65 : AdjoinRoot.mk f (X^(421^65)) =
    AdjoinRoot.mk f (polyValue 421 remainders[65]!) := by
  exact frobenius_succ frob_64 (eval_step 64 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_66 : AdjoinRoot.mk f (X^(421^66)) =
    AdjoinRoot.mk f (polyValue 421 remainders[66]!) := by
  exact frobenius_succ frob_65 (eval_step 65 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_67 : AdjoinRoot.mk f (X^(421^67)) =
    AdjoinRoot.mk f (polyValue 421 remainders[67]!) := by
  exact frobenius_succ frob_66 (eval_step 66 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_68 : AdjoinRoot.mk f (X^(421^68)) =
    AdjoinRoot.mk f (polyValue 421 remainders[68]!) := by
  exact frobenius_succ frob_67 (eval_step 67 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_69 : AdjoinRoot.mk f (X^(421^69)) =
    AdjoinRoot.mk f (polyValue 421 remainders[69]!) := by
  exact frobenius_succ frob_68 (eval_step 68 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_70 : AdjoinRoot.mk f (X^(421^70)) =
    AdjoinRoot.mk f (polyValue 421 remainders[70]!) := by
  exact frobenius_succ frob_69 (eval_step 69 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_71 : AdjoinRoot.mk f (X^(421^71)) =
    AdjoinRoot.mk f (polyValue 421 remainders[71]!) := by
  exact frobenius_succ frob_70 (eval_step 70 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_72 : AdjoinRoot.mk f (X^(421^72)) =
    AdjoinRoot.mk f (polyValue 421 remainders[72]!) := by
  exact frobenius_succ frob_71 (eval_step 71 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_73 : AdjoinRoot.mk f (X^(421^73)) =
    AdjoinRoot.mk f (polyValue 421 remainders[73]!) := by
  exact frobenius_succ frob_72 (eval_step 72 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_74 : AdjoinRoot.mk f (X^(421^74)) =
    AdjoinRoot.mk f (polyValue 421 remainders[74]!) := by
  exact frobenius_succ frob_73 (eval_step 73 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_75 : AdjoinRoot.mk f (X^(421^75)) =
    AdjoinRoot.mk f (polyValue 421 remainders[75]!) := by
  exact frobenius_succ frob_74 (eval_step 74 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_76 : AdjoinRoot.mk f (X^(421^76)) =
    AdjoinRoot.mk f (polyValue 421 remainders[76]!) := by
  exact frobenius_succ frob_75 (eval_step 75 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem frob_77 : AdjoinRoot.mk f (X^(421^77)) =
    AdjoinRoot.mk f (polyValue 421 remainders[77]!) := by
  exact frobenius_succ frob_76 (eval_step 76 (by decide +kernel)
    (by decide +kernel))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem coprime_11 : IsCoprime f (X^(421^11)-X) := by
  let r : Terms := (denseTerms [187, 152, 228, 130, 83, 71, 267, 152, 168, 195, 95, 51, 76, 282, 45, 94, 178, 391, 101, 28, 16, 239, 368, 113, 184, 83, 91, 399, 311, 112, 11, 380, 87, 359, 86, 207, 284, 330, 199, 389, 355, 91, 73, 18, 49, 117, 410, 65, 302, 130, 286, 129, 317, 164, 29, 188, 92, 238, 416, 188, 318, 267, 356, 419, 108, 417, 75, 322, 232, 415, 293, 188, 210, 379, 130, 251, 158])
  let u : Terms := (denseTerms [21, 86, 168, 22, 29, 332, 371, 310, 191, 275, 90, 414, 242, 27, 281, 98, 398, 117, 95, 300, 378, 188, 414, 209, 328, 99, 52, 31, 275, 71, 0, 267, 4, 50, 227, 359, 282, 393, 25, 161, 294, 144, 334, 162, 261, 356, 189, 353, 242, 17, 222, 220, 339, 215, 79, 310, 127, 137, 277, 125, 401, 242, 398, 295, 54, 381, 27, 41, 86, 17, 365, 304, 77, 179, 344, 371])
  let v : Terms := (denseTerms [144, 224, 131, 261, 142, 291, 177, 346, 250, 343, 298, 332, 9, 159, 59, 14, 59, 409, 362, 391, 12, 18, 154, 161, 207, 114, 89, 290, 366, 211, 337, 31, 209, 159, 147, 220, 323, 39, 136, 382, 405, 87, 43, 363, 335, 351, 245, 252, 76, 385, 303, 94, 267, 289, 354, 99, 367, 92, 417, 196, 37, 30, 90, 252, 384, 318, 13, 143, 159, 26, 53, 351, 253, 270, 343, 56, 400])
  apply coprime_of_remainder (r := polyValue 421 r)
  · have hAdd : polyValue 421 (r ++ [(1,1)]) = polyValue 421 remainders[11]! :=
      checked_poly 78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [map_sub,frob_11,← hAdd,poly_append,poly_X,map_add]
    abel
  · refine ⟨polyValue 421 u,polyValue 421 v,?_⟩
    have h : polyValue 421 (timesList u fTerms ++ timesList v r) =
        polyValue 421 [(0,1)] :=
      checked_poly 156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [poly_append,poly_mul,poly_const,Nat.cast_one,f] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem coprime_7 : IsCoprime f (X^(421^7)-X) := by
  let r : Terms := (denseTerms [285, 307, 159, 236, 141, 240, 64, 165, 171, 345, 238, 80, 412, 367, 282, 29, 307, 213, 365, 51, 329, 275, 305, 178, 112, 133, 351, 89, 148, 395, 328, 376, 200, 338, 222, 0, 110, 240, 390, 18, 1, 79, 365, 1, 189, 48, 107, 35, 291, 274, 155, 25, 416, 386, 375, 408, 405, 60, 108, 115, 402, 374, 172, 7, 180, 129, 340, 91, 415, 24, 111, 336, 168, 124, 42, 244, 336])
  let u : Terms := (denseTerms [394, 323, 382, 306, 398, 241, 304, 324, 244, 113, 209, 160, 31, 190, 21, 289, 231, 173, 387, 187, 85, 134, 81, 182, 273, 103, 268, 370, 316, 202, 112, 103, 94, 158, 201, 119, 357, 377, 332, 363, 270, 180, 86, 408, 291, 294, 348, 252, 305, 303, 420, 325, 419, 36, 16, 72, 334, 312, 323, 122, 226, 103, 358, 105, 300, 378, 227, 135, 344, 258, 142, 298, 30, 323, 105, 399])
  let v : Terms := (denseTerms [343, 391, 88, 89, 221, 231, 263, 317, 392, 156, 224, 30, 399, 38, 317, 189, 354, 86, 308, 164, 310, 404, 94, 38, 75, 61, 70, 154, 235, 106, 376, 98, 406, 174, 40, 226, 404, 154, 32, 86, 258, 350, 95, 201, 129, 291, 8, 32, 156, 219, 64, 347, 410, 259, 231, 103, 312, 299, 328, 1, 20, 413, 390, 204, 46, 79, 395, 30, 189, 96, 166, 81, 64, 259, 126, 28, 183])
  apply coprime_of_remainder (r := polyValue 421 r)
  · have hAdd : polyValue 421 (r ++ [(1,1)]) = polyValue 421 remainders[7]! :=
      checked_poly 78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [map_sub,frob_7,← hAdd,poly_append,poly_X,map_add]
    abel
  · refine ⟨polyValue 421 u,polyValue 421 v,?_⟩
    have h : polyValue 421 (timesList u fTerms ++ timesList v r) =
        polyValue 421 [(0,1)] :=
      checked_poly 156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [poly_append,poly_mul,poly_const,Nat.cast_one,f] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem reverse_eq : (sunReverse 77).map (Int.castRingHom (ZMod 421)) = f := by
  exact reverse_map_of_certificate (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem f_irred : Irreducible f := by
  have hMonic : f.Monic := reverse_eq ▸ Polynomial.Monic.map (Int.castRingHom (ZMod 421)) (sunReverse_monic 77)
  have hLead : (Int.castRingHom (ZMod 421)) (sunReverse 77).leadingCoeff ≠ 0 := by
    rw [show (sunReverse 77).leadingCoeff = 1 from sunReverse_monic 77,map_one]
    exact one_ne_zero
  have hDegree : f.natDegree = 77 := by
    rw [← reverse_eq,natDegree_map_of_leadingCoeff_ne_zero _ hLead,sunReverse_degree]
  have hLast : polyValue 421 remainders[77]! = (X : (ZMod 421)[X]) := by
    change polyValue 421 [(1,1)] = _
    exact poly_X _
  have hAll : f ∣ X^(421^77)-X := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,frob_77,hLast,sub_self]
  apply irreducible_of_frobenius_finite hMonic hDegree (by decide) hAll
  intro d hd hPos hBound
  have hTable : ∀ i : Fin 39, i.val ∣ 77 → 0 < i.val →
      i.val = 1 ∨ i.val = 7 ∨ i.val = 11 := by decide +kernel
  obtain rfl | rfl | rfl := hTable ⟨d,by omega⟩ hd hPos
  · exact ⟨11,by decide,coprime_11⟩
  · exact ⟨7,by decide,coprime_7⟩
  · exact ⟨11,by decide,coprime_11⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem certified : Irreducible (OMA.S_oeis_a002893.g 77) := by
  refine irreducible_from_reverse 77 (Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 421)) (sunReverse 77) (sunReverse_monic 77) ?_)
  rw [reverse_eq]
  exact f_irred

end A002893Rabin.Degree77

namespace OMA.R_oeis_a002893_R2_H3_R1_H2_R1_H1_R1

/-- Larger remaining degrees divisible by three. -/
def H1 : Prop := ∀ n : ℕ, 77 < n → n % 4 = 1 →
    (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ m : ℕ, 1 ≤ m → n ≠ 2 ^ m + 1) → 3 ∣ n →
    Irreducible (OMA.S_oeis_a002893.g n)

/-- Larger remaining degrees prime to three. -/
def H2 : Prop := ∀ n : ℕ, 77 < n → n % 4 = 1 →
    (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ m : ℕ, 1 ≤ m → n ≠ 2 ^ m + 1) → ¬ 3 ∣ n →
    Irreducible (OMA.S_oeis_a002893.g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R2_H3_R1_H2_R1.H1 := by
  intro hOne hTwo n hn hmod hPower hBinary
  by_cases hLarge : 77 < n
  · by_cases hThree : 3 ∣ n
    · exact hOne n hLarge hmod hPower hBinary hThree
    · exact hTwo n hLarge hmod hPower hBinary hThree
  · have hBound : n ≤ 77 := by omega
    interval_cases n <;> first
      | exact A002893Rabin.Degree45.certified
      | exact A002893Rabin.Degree57.certified
      | exact A002893Rabin.Degree69.certified
      | exact A002893Rabin.Degree77.certified
      | (exfalso; omega)
      | exact (hPower 29 0 (by decide) (by decide)).elim
      | exact (hBinary 5 (by decide) (by decide)).elim
      | exact (hPower 37 0 (by decide) (by decide)).elim
      | exact (hPower 41 0 (by decide) (by decide)).elim
      | exact (hPower 7 1 (by decide) (by decide)).elim
      | exact (hPower 53 0 (by decide) (by decide)).elim
      | exact (hPower 61 0 (by decide) (by decide)).elim
      | exact (hBinary 6 (by decide) (by decide)).elim
      | exact (hPower 73 0 (by decide) (by decide)).elim

end OMA.R_oeis_a002893_R2_H3_R1_H2_R1_H1_R1
