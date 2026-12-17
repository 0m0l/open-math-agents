import OMAReductions.R_oeis_a002893_R2_H3_R1_H2_R1
import Mathlib

/-!
Among the remaining degrees congruent to one modulo four through 56,
only 45 needs a certificate. We prove irreducibility using the reciprocal
polynomial modulo 227 and exact Frobenius and Bézout certificates.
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
    rw [if_pos hi, map_natCast]
    exact h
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

namespace OMA.R_oeis_a002893_R2_H3_R1_H2_R1_H1_R1

/-- Larger remaining degrees divisible by three. -/
def H1 : Prop := ∀ n : ℕ, 56 < n → n % 4 = 1 →
    (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ m : ℕ, 1 ≤ m → n ≠ 2 ^ m + 1) → 3 ∣ n →
    Irreducible (OMA.S_oeis_a002893.g n)

/-- Larger remaining degrees prime to three. -/
def H2 : Prop := ∀ n : ℕ, 56 < n → n % 4 = 1 →
    (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ m : ℕ, 1 ≤ m → n ≠ 2 ^ m + 1) → ¬ 3 ∣ n →
    Irreducible (OMA.S_oeis_a002893.g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R2_H3_R1_H2_R1.H1 := by
  intro hOne hTwo n hn hmod hPower hBinary
  by_cases hLarge : 56 < n
  · by_cases hThree : 3 ∣ n
    · exact hOne n hLarge hmod hPower hBinary hThree
    · exact hTwo n hLarge hmod hPower hBinary hThree
  · have hBound : n ≤ 56 := by omega
    have hCases : n = 29 ∨ n = 33 ∨ n = 37 ∨ n = 41 ∨ n = 45 ∨ n = 49 ∨ n = 53 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hPower 29 0 (by decide) (by decide)).elim
    · exact (hBinary 5 (by decide) (by decide)).elim
    · exact (hPower 37 0 (by decide) (by decide)).elim
    · exact (hPower 41 0 (by decide) (by decide)).elim
    · exact A002893Rabin.Degree45.certified
    · exact (hPower 7 1 (by decide) (by decide)).elim
    · exact (hPower 53 0 (by decide) (by decide)).elim

end OMA.R_oeis_a002893_R2_H3_R1_H2_R1_H1_R1
