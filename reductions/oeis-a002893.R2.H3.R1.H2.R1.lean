import OMAReductions.R_oeis_a002893_R2_H3_R1
import Mathlib

open Polynomial Finset

namespace A002893FiniteCertificates

/-- Every nontrivial factorization of a monic polynomial has an irreducible
factor of degree at most half the degree. A factor of degree d divides
X to the p^d minus X over the prime field. -/
private theorem irreducible_of_frobenius_coprime {p n : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hn : 0 < n)
    (hcheck : ∀ d : ℕ, 0 < d → d ≤ n / 2 →
      IsCoprime f (X ^ (p ^ d) - X)) : Irreducible f := by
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
  obtain ⟨g, hg, hgd⟩ := exists_irreducible_of_degree_pos hqPos
  have hqBound : q.natDegree ≤ n / 2 := by
    rw [← hdeg]
    exact natDegree_le_iff_degree_le.mpr hq
  have hgBound := (natDegree_le_of_dvd hgd hq0).trans hqBound
  have hgPos := hg.natDegree_pos
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hFrob : g ∣ (X ^ (p ^ g.natDegree) - X : (ZMod p)[X]) := by
    have hd := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp (dvd_refl _)
    simpa only [Nat.card_zmod] using hd
  exact hg.not_isUnit ((hcheck g.natDegree hgPos hgBound).isUnit_of_dvd' (hgd.trans hqd) hFrob)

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

end A002893FiniteCertificates

namespace A002893FiniteCertificates

-- The certificate arithmetic runs on lists of monomials with natural coefficients.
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

@[simp] private theorem polyValue_monomial_cons (p d c : ℕ) (s : Terms) :
    polyValue p ((d, c) :: s) = (c : (ZMod p)[X]) * X ^ d + polyValue p s := by
  rw [poly_cons]
  change monomial d (c : ZMod p) + polyValue p s = _
  rw [← C_mul_X_pow_eq_monomial, C_eq_natCast]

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

end A002893FiniteCertificates

namespace A002893FiniteCertificates.Degree15

local instance : Fact (Nat.Prime 61) := ⟨by decide⟩

private noncomputable def f : (ZMod 61)[X] :=
  10 + 35 * X + 47 * X ^ 2 + 10 * X ^ 3 + 50 * X ^ 4 + 14 * X ^ 5 + 27 * X ^ 6 + 15 * X ^ 7 + 4 * X ^ 8 + 20 * X ^ 9 + 43 * X ^ 10 + 3 * X ^ 11 + 3 * X ^ 12 + 26 * X ^ 13 + 23 * X ^ 14 + X ^ 15

private def fTerms : Terms :=
  [(0, 10), (1, 35), (2, 47), (3, 10), (4, 50), (5, 14), (6, 27), (7, 15), (8, 4), (9, 20), (10, 43), (11, 3), (12, 3), (13, 26), (14, 23), (15, 1)]

private theorem fValue : polyValue 61 fTerms = f := by
  simp [fTerms, f, add_assoc]

private noncomputable def basis2 : (ZMod 61)[X] :=
  X ^ 2

private def basis2Terms : Terms :=
  [(2, 1)]

private theorem basis2Value : polyValue 61 basis2Terms = basis2 := by
  simp [basis2Terms, basis2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis2 : (AdjoinRoot.mk f X) ^ 2 = AdjoinRoot.mk f basis2 := by
  change (AdjoinRoot.mk f X) ^ (1 + 1) = AdjoinRoot.mk f basis2
  rw [pow_add, pow_one]
  apply mul_residue f X X (polyValue 61 []) basis2
  have h : polyValue 61 (timesList [(1, 1)] [(1, 1)]) =
      polyValue 61 (timesList [] fTerms ++ basis2Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, poly_X, fValue, basis2Value] using h

private noncomputable def basis3 : (ZMod 61)[X] :=
  X ^ 3

private def basis3Terms : Terms :=
  [(3, 1)]

private theorem basis3Value : polyValue 61 basis3Terms = basis3 := by
  simp [basis3Terms, basis3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis3 : (AdjoinRoot.mk f X) ^ 3 = AdjoinRoot.mk f basis3 := by
  change (AdjoinRoot.mk f X) ^ (2 + 1) = AdjoinRoot.mk f basis3
  rw [pow_add, mk_basis2, pow_one]
  apply mul_residue f basis2 X (polyValue 61 []) basis3
  have h : polyValue 61 (timesList basis2Terms [(1, 1)]) =
      polyValue 61 (timesList [] fTerms ++ basis3Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis2Value, poly_X, fValue, basis3Value] using h

private noncomputable def basis6 : (ZMod 61)[X] :=
  X ^ 6

private def basis6Terms : Terms :=
  [(6, 1)]

private theorem basis6Value : polyValue 61 basis6Terms = basis6 := by
  simp [basis6Terms, basis6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis6 : (AdjoinRoot.mk f X) ^ 6 = AdjoinRoot.mk f basis6 := by
  change (AdjoinRoot.mk f X) ^ (3 + 3) = AdjoinRoot.mk f basis6
  rw [pow_add, mk_basis3]
  apply mul_residue f basis3 basis3 (polyValue 61 []) basis6
  have h : polyValue 61 (timesList basis3Terms basis3Terms) =
      polyValue 61 (timesList [] fTerms ++ basis6Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis3Value, fValue, basis6Value] using h

private noncomputable def basis7 : (ZMod 61)[X] :=
  X ^ 7

private def basis7Terms : Terms :=
  [(7, 1)]

private theorem basis7Value : polyValue 61 basis7Terms = basis7 := by
  simp [basis7Terms, basis7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis7 : (AdjoinRoot.mk f X) ^ 7 = AdjoinRoot.mk f basis7 := by
  change (AdjoinRoot.mk f X) ^ (6 + 1) = AdjoinRoot.mk f basis7
  rw [pow_add, mk_basis6, pow_one]
  apply mul_residue f basis6 X (polyValue 61 []) basis7
  have h : polyValue 61 (timesList basis6Terms [(1, 1)]) =
      polyValue 61 (timesList [] fTerms ++ basis7Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis6Value, poly_X, fValue, basis7Value] using h

private noncomputable def basis14 : (ZMod 61)[X] :=
  X ^ 14

private def basis14Terms : Terms :=
  [(14, 1)]

private theorem basis14Value : polyValue 61 basis14Terms = basis14 := by
  simp [basis14Terms, basis14]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis14 : (AdjoinRoot.mk f X) ^ 14 = AdjoinRoot.mk f basis14 := by
  change (AdjoinRoot.mk f X) ^ (7 + 7) = AdjoinRoot.mk f basis14
  rw [pow_add, mk_basis7]
  apply mul_residue f basis7 basis7 (polyValue 61 []) basis14
  have h : polyValue 61 (timesList basis7Terms basis7Terms) =
      polyValue 61 (timesList [] fTerms ++ basis14Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis7Value, fValue, basis14Value] using h

private noncomputable def basis15 : (ZMod 61)[X] :=
  51 + 26 * X + 14 * X ^ 2 + 51 * X ^ 3 + 11 * X ^ 4 + 47 * X ^ 5 + 34 * X ^ 6 + 46 * X ^ 7 + 57 * X ^ 8 + 41 * X ^ 9 + 18 * X ^ 10 + 58 * X ^ 11 + 58 * X ^ 12 + 35 * X ^ 13 + 38 * X ^ 14

private def basis15Terms : Terms :=
  [(0, 51), (1, 26), (2, 14), (3, 51), (4, 11), (5, 47), (6, 34), (7, 46), (8, 57), (9, 41), (10, 18), (11, 58), (12, 58), (13, 35), (14, 38)]

private theorem basis15Value : polyValue 61 basis15Terms = basis15 := by
  simp [basis15Terms, basis15, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis15 : (AdjoinRoot.mk f X) ^ 15 = AdjoinRoot.mk f basis15 := by
  change (AdjoinRoot.mk f X) ^ (14 + 1) = AdjoinRoot.mk f basis15
  rw [pow_add, mk_basis14, pow_one]
  apply mul_residue f basis14 X (polyValue 61 [(0, 1)]) basis15
  have h : polyValue 61 (timesList basis14Terms [(1, 1)]) =
      polyValue 61 (timesList [(0, 1)] fTerms ++ basis15Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis14Value, poly_X, fValue, basis15Value] using h

private noncomputable def basis30 : (ZMod 61)[X] :=
  32 + 46 * X + 13 * X ^ 2 + 3 * X ^ 3 + 60 * X ^ 4 + 55 * X ^ 5 + 8 * X ^ 6 + 8 * X ^ 7 + 7 * X ^ 8 + X ^ 9 + 51 * X ^ 11 + 45 * X ^ 12 + 47 * X ^ 13 + 12 * X ^ 14

private def basis30Terms : Terms :=
  [(0, 32), (1, 46), (2, 13), (3, 3), (4, 60), (5, 55), (6, 8), (7, 8), (8, 7), (9, 1), (11, 51), (12, 45), (13, 47), (14, 12)]

private theorem basis30Value : polyValue 61 basis30Terms = basis30 := by
  simp [basis30Terms, basis30, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis30 : (AdjoinRoot.mk f X) ^ 30 = AdjoinRoot.mk f basis30 := by
  change (AdjoinRoot.mk f X) ^ (15 + 15) = AdjoinRoot.mk f basis30
  rw [pow_add, mk_basis15]
  apply mul_residue f basis15 basis15 (polyValue 61 [(0, 19), (1, 5), (2, 23), (4, 6), (5, 11), (6, 13), (7, 4), (8, 36), (9, 34), (10, 2), (11, 29), (12, 9), (13, 41)]) basis30
  have h : polyValue 61 (timesList basis15Terms basis15Terms) =
      polyValue 61 (timesList [(0, 19), (1, 5), (2, 23), (4, 6), (5, 11), (6, 13), (7, 4), (8, 36), (9, 34), (10, 2), (11, 29), (12, 9), (13, 41)] fTerms ++ basis30Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis15Value, fValue, basis30Value] using h

private noncomputable def basis60 : (ZMod 61)[X] :=
  45 + 58 * X + 11 * X ^ 2 + 56 * X ^ 3 + 13 * X ^ 4 + 29 * X ^ 5 + 4 * X ^ 6 + 37 * X ^ 7 + 32 * X ^ 8 + 28 * X ^ 9 + 38 * X ^ 10 + 25 * X ^ 11 + 46 * X ^ 12 + 18 * X ^ 13 + 53 * X ^ 14

private def basis60Terms : Terms :=
  [(0, 45), (1, 58), (2, 11), (3, 56), (4, 13), (5, 29), (6, 4), (7, 37), (8, 32), (9, 28), (10, 38), (11, 25), (12, 46), (13, 18), (14, 53)]

private theorem basis60Value : polyValue 61 basis60Terms = basis60 := by
  simp [basis60Terms, basis60, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis60 : (AdjoinRoot.mk f X) ^ 60 = AdjoinRoot.mk f basis60 := by
  change (AdjoinRoot.mk f X) ^ (30 + 30) = AdjoinRoot.mk f basis60
  rw [pow_add, mk_basis30]
  apply mul_residue f basis30 basis30 (polyValue 61 [(0, 43), (1, 10), (2, 20), (3, 22), (4, 19), (5, 11), (6, 41), (7, 15), (8, 12), (9, 28), (10, 51), (11, 1), (12, 12), (13, 22)]) basis60
  have h : polyValue 61 (timesList basis30Terms basis30Terms) =
      polyValue 61 (timesList [(0, 43), (1, 10), (2, 20), (3, 22), (4, 19), (5, 11), (6, 41), (7, 15), (8, 12), (9, 28), (10, 51), (11, 1), (12, 12), (13, 22)] fTerms ++ basis60Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis30Value, fValue, basis60Value] using h

private noncomputable def r1 : (ZMod 61)[X] :=
  19 + 20 * X + 7 * X ^ 2 + 30 * X ^ 3 + 29 * X ^ 4 + 3 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 8 * X ^ 8 + 9 * X ^ 9 + 6 * X ^ 10 + X ^ 11 + 49 * X ^ 12 + 10 * X ^ 13 + 19 * X ^ 14

private def r1Terms : Terms :=
  [(0, 19), (1, 20), (2, 7), (3, 30), (4, 29), (5, 3), (6, 1), (7, 2), (8, 8), (9, 9), (10, 6), (11, 1), (12, 49), (13, 10), (14, 19)]

private theorem r1Value : polyValue 61 r1Terms = r1 := by
  simp [r1Terms, r1, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_r1 : (AdjoinRoot.mk f X) ^ 61 = AdjoinRoot.mk f r1 := by
  change (AdjoinRoot.mk f X) ^ (60 + 1) = AdjoinRoot.mk f r1
  rw [pow_add, mk_basis60, pow_one]
  apply mul_residue f basis60 X (polyValue 61 [(0, 53)]) r1
  have h : polyValue 61 (timesList basis60Terms [(1, 1)]) =
      polyValue 61 (timesList [(0, 53)] fTerms ++ r1Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis60Value, poly_X, fValue, r1Value] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob1 : AdjoinRoot.mk f (X ^ (61 ^ 1)) = AdjoinRoot.mk f r1 := by
  simpa only [pow_one, map_pow] using mk_r1

private noncomputable def basisPow2 : (ZMod 61)[X] :=
  46 + 55 * X + X ^ 2 + 56 * X ^ 3 + 22 * X ^ 4 + 30 * X ^ 5 + 45 * X ^ 6 + X ^ 7 + 30 * X ^ 8 + 19 * X ^ 9 + 15 * X ^ 10 + 56 * X ^ 11 + 34 * X ^ 12 + 14 * X ^ 13 + 49 * X ^ 14

private def basisPow2Terms : Terms :=
  [(0, 46), (1, 55), (2, 1), (3, 56), (4, 22), (5, 30), (6, 45), (7, 1), (8, 30), (9, 19), (10, 15), (11, 56), (12, 34), (13, 14), (14, 49)]

private theorem basisPow2Value : polyValue 61 basisPow2Terms = basisPow2 := by
  simp [basisPow2Terms, basisPow2, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow2 : (AdjoinRoot.mk f r1) ^ 2 = AdjoinRoot.mk f basisPow2 := by
  rw [pow_two]
  apply mul_residue f r1 r1 (polyValue 61 [(0, 1), (1, 6), (2, 53), (3, 1), (4, 12), (5, 17), (6, 60), (7, 41), (8, 1), (9, 18), (10, 53), (11, 40), (12, 7), (13, 56)]) basisPow2
  have h : polyValue 61 (timesList r1Terms r1Terms) =
      polyValue 61 (timesList [(0, 1), (1, 6), (2, 53), (3, 1), (4, 12), (5, 17), (6, 60), (7, 41), (8, 1), (9, 18), (10, 53), (11, 40), (12, 7), (13, 56)] fTerms ++ basisPow2Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, r1Value, fValue, basisPow2Value] using h

private noncomputable def basisPow3 : (ZMod 61)[X] :=
  35 + 56 * X + 10 * X ^ 2 + 19 * X ^ 3 + 33 * X ^ 4 + 34 * X ^ 5 + 22 * X ^ 6 + 30 * X ^ 7 + 8 * X ^ 8 + 44 * X ^ 9 + 49 * X ^ 10 + 28 * X ^ 11 + 27 * X ^ 12 + 29 * X ^ 13 + 51 * X ^ 14

private def basisPow3Terms : Terms :=
  [(0, 35), (1, 56), (2, 10), (3, 19), (4, 33), (5, 34), (6, 22), (7, 30), (8, 8), (9, 44), (10, 49), (11, 28), (12, 27), (13, 29), (14, 51)]

private theorem basisPow3Value : polyValue 61 basisPow3Terms = basisPow3 := by
  simp [basisPow3Terms, basisPow3, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow3 : (AdjoinRoot.mk f r1) ^ 3 = AdjoinRoot.mk f basisPow3 := by
  change (AdjoinRoot.mk f r1) ^ (2 + 1) = AdjoinRoot.mk f basisPow3
  rw [pow_add, pow_one, mk_basisPow2]
  apply mul_residue f basisPow2 r1 (polyValue 61 [(0, 29), (1, 4), (2, 5), (3, 53), (4, 55), (5, 56), (6, 21), (7, 44), (8, 34), (9, 35), (10, 54), (11, 8), (12, 22), (13, 16)]) basisPow3
  have h : polyValue 61 (timesList basisPow2Terms r1Terms) =
      polyValue 61 (timesList [(0, 29), (1, 4), (2, 5), (3, 53), (4, 55), (5, 56), (6, 21), (7, 44), (8, 34), (9, 35), (10, 54), (11, 8), (12, 22), (13, 16)] fTerms ++ basisPow3Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow2Value, r1Value, fValue, basisPow3Value] using h

private noncomputable def basisPow4 : (ZMod 61)[X] :=
  9 + 42 * X + 35 * X ^ 2 + 58 * X ^ 3 + 54 * X ^ 4 + 25 * X ^ 5 + 13 * X ^ 6 + 7 * X ^ 7 + 3 * X ^ 8 + 30 * X ^ 9 + 42 * X ^ 10 + 46 * X ^ 11 + 17 * X ^ 12 + 44 * X ^ 13 + 14 * X ^ 14

private def basisPow4Terms : Terms :=
  [(0, 9), (1, 42), (2, 35), (3, 58), (4, 54), (5, 25), (6, 13), (7, 7), (8, 3), (9, 30), (10, 42), (11, 46), (12, 17), (13, 44), (14, 14)]

private theorem basisPow4Value : polyValue 61 basisPow4Terms = basisPow4 := by
  simp [basisPow4Terms, basisPow4, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow4 : (AdjoinRoot.mk f r1) ^ 4 = AdjoinRoot.mk f basisPow4 := by
  change (AdjoinRoot.mk f r1) ^ (3 + 1) = AdjoinRoot.mk f basisPow4
  rw [pow_add, pow_one, mk_basisPow3]
  apply mul_residue f basisPow3 r1 (polyValue 61 [(0, 29), (1, 28), (2, 58), (3, 20), (4, 27), (5, 27), (6, 16), (7, 52), (8, 12), (9, 59), (10, 29), (11, 22), (12, 2), (13, 54)]) basisPow4
  have h : polyValue 61 (timesList basisPow3Terms r1Terms) =
      polyValue 61 (timesList [(0, 29), (1, 28), (2, 58), (3, 20), (4, 27), (5, 27), (6, 16), (7, 52), (8, 12), (9, 59), (10, 29), (11, 22), (12, 2), (13, 54)] fTerms ++ basisPow4Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow3Value, r1Value, fValue, basisPow4Value] using h

private noncomputable def basisPow5 : (ZMod 61)[X] :=
  19 + 38 * X + 15 * X ^ 3 + 29 * X ^ 4 + 32 * X ^ 5 + 60 * X ^ 6 + 10 * X ^ 7 + 36 * X ^ 8 + 8 * X ^ 9 + 42 * X ^ 10 + 27 * X ^ 11 + 59 * X ^ 12 + 14 * X ^ 13 + 57 * X ^ 14

private def basisPow5Terms : Terms :=
  [(0, 19), (1, 38), (3, 15), (4, 29), (5, 32), (6, 60), (7, 10), (8, 36), (9, 8), (10, 42), (11, 27), (12, 59), (13, 14), (14, 57)]

private theorem basisPow5Value : polyValue 61 basisPow5Terms = basisPow5 := by
  simp [basisPow5Terms, basisPow5, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow5 : (AdjoinRoot.mk f r1) ^ 5 = AdjoinRoot.mk f basisPow5 := by
  change (AdjoinRoot.mk f r1) ^ (4 + 1) = AdjoinRoot.mk f basisPow5
  rw [pow_add, pow_one, mk_basisPow4]
  apply mul_residue f basisPow4 r1 (polyValue 61 [(0, 3), (1, 53), (2, 6), (3, 23), (4, 57), (5, 47), (6, 23), (7, 11), (8, 15), (9, 14), (10, 31), (11, 10), (12, 43), (13, 22)]) basisPow5
  have h : polyValue 61 (timesList basisPow4Terms r1Terms) =
      polyValue 61 (timesList [(0, 3), (1, 53), (2, 6), (3, 23), (4, 57), (5, 47), (6, 23), (7, 11), (8, 15), (9, 14), (10, 31), (11, 10), (12, 43), (13, 22)] fTerms ++ basisPow5Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow4Value, r1Value, fValue, basisPow5Value] using h

private noncomputable def basisPow6 : (ZMod 61)[X] :=
  30 + 31 * X + 60 * X ^ 2 + 58 * X ^ 3 + 3 * X ^ 4 + 56 * X ^ 5 + 14 * X ^ 6 + 43 * X ^ 7 + 58 * X ^ 8 + 41 * X ^ 9 + 2 * X ^ 10 + 33 * X ^ 11 + 46 * X ^ 12 + 11 * X ^ 13 + 52 * X ^ 14

private def basisPow6Terms : Terms :=
  [(0, 30), (1, 31), (2, 60), (3, 58), (4, 3), (5, 56), (6, 14), (7, 43), (8, 58), (9, 41), (10, 2), (11, 33), (12, 46), (13, 11), (14, 52)]

private theorem basisPow6Value : polyValue 61 basisPow6Terms = basisPow6 := by
  simp [basisPow6Terms, basisPow6, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow6 : (AdjoinRoot.mk f r1) ^ 6 = AdjoinRoot.mk f basisPow6 := by
  change (AdjoinRoot.mk f r1) ^ (5 + 1) = AdjoinRoot.mk f basisPow6
  rw [pow_add, pow_one, mk_basisPow5]
  apply mul_residue f basisPow5 r1 (polyValue 61 [(0, 27), (1, 37), (2, 16), (3, 8), (4, 58), (5, 53), (6, 48), (7, 26), (8, 58), (9, 26), (10, 49), (11, 34), (12, 22), (13, 46)]) basisPow6
  have h : polyValue 61 (timesList basisPow5Terms r1Terms) =
      polyValue 61 (timesList [(0, 27), (1, 37), (2, 16), (3, 8), (4, 58), (5, 53), (6, 48), (7, 26), (8, 58), (9, 26), (10, 49), (11, 34), (12, 22), (13, 46)] fTerms ++ basisPow6Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow5Value, r1Value, fValue, basisPow6Value] using h

private noncomputable def basisPow7 : (ZMod 61)[X] :=
  27 + 49 * X + X ^ 2 + 58 * X ^ 3 + 38 * X ^ 5 + 13 * X ^ 6 + 14 * X ^ 7 + 16 * X ^ 8 + 47 * X ^ 9 + 35 * X ^ 10 + 32 * X ^ 11 + 44 * X ^ 12 + 40 * X ^ 13 + 13 * X ^ 14

private def basisPow7Terms : Terms :=
  [(0, 27), (1, 49), (2, 1), (3, 58), (5, 38), (6, 13), (7, 14), (8, 16), (9, 47), (10, 35), (11, 32), (12, 44), (13, 40), (14, 13)]

private theorem basisPow7Value : polyValue 61 basisPow7Terms = basisPow7 := by
  simp [basisPow7Terms, basisPow7, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow7 : (AdjoinRoot.mk f r1) ^ 7 = AdjoinRoot.mk f basisPow7 := by
  change (AdjoinRoot.mk f r1) ^ (6 + 1) = AdjoinRoot.mk f basisPow7
  rw [pow_add, pow_one, mk_basisPow6]
  apply mul_residue f basisPow6 r1 (polyValue 61 [(0, 36), (1, 49), (2, 27), (3, 18), (4, 59), (5, 22), (6, 34), (7, 43), (8, 24), (9, 57), (10, 13), (11, 60), (12, 26), (13, 12)]) basisPow7
  have h : polyValue 61 (timesList basisPow6Terms r1Terms) =
      polyValue 61 (timesList [(0, 36), (1, 49), (2, 27), (3, 18), (4, 59), (5, 22), (6, 34), (7, 43), (8, 24), (9, 57), (10, 13), (11, 60), (12, 26), (13, 12)] fTerms ++ basisPow7Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow6Value, r1Value, fValue, basisPow7Value] using h

private noncomputable def basisPow8 : (ZMod 61)[X] :=
  13 + 9 * X + 9 * X ^ 2 + 3 * X ^ 3 + 29 * X ^ 4 + 20 * X ^ 5 + 2 * X ^ 6 + 49 * X ^ 7 + 13 * X ^ 8 + 20 * X ^ 9 + 2 * X ^ 10 + 57 * X ^ 11 + 60 * X ^ 12 + 51 * X ^ 13 + 60 * X ^ 14

private def basisPow8Terms : Terms :=
  [(0, 13), (1, 9), (2, 9), (3, 3), (4, 29), (5, 20), (6, 2), (7, 49), (8, 13), (9, 20), (10, 2), (11, 57), (12, 60), (13, 51), (14, 60)]

private theorem basisPow8Value : polyValue 61 basisPow8Terms = basisPow8 := by
  simp [basisPow8Terms, basisPow8, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow8 : (AdjoinRoot.mk f r1) ^ 8 = AdjoinRoot.mk f basisPow8 := by
  change (AdjoinRoot.mk f r1) ^ (7 + 1) = AdjoinRoot.mk f basisPow8
  rw [pow_add, pow_one, mk_basisPow7]
  apply mul_residue f basisPow7 r1 (polyValue 61 [(0, 50), (1, 20), (2, 2), (3, 3), (4, 37), (5, 46), (6, 34), (7, 33), (8, 17), (9, 46), (10, 28), (11, 53), (12, 28), (13, 3)]) basisPow8
  have h : polyValue 61 (timesList basisPow7Terms r1Terms) =
      polyValue 61 (timesList [(0, 50), (1, 20), (2, 2), (3, 3), (4, 37), (5, 46), (6, 34), (7, 33), (8, 17), (9, 46), (10, 28), (11, 53), (12, 28), (13, 3)] fTerms ++ basisPow8Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow7Value, r1Value, fValue, basisPow8Value] using h

private noncomputable def basisPow9 : (ZMod 61)[X] :=
  19 + 60 * X + 28 * X ^ 2 + 23 * X ^ 3 + 58 * X ^ 4 + 54 * X ^ 5 + 27 * X ^ 6 + 21 * X ^ 7 + 51 * X ^ 8 + 31 * X ^ 9 + X ^ 10 + 50 * X ^ 11 + 27 * X ^ 12 + 54 * X ^ 13 + 4 * X ^ 14

private def basisPow9Terms : Terms :=
  [(0, 19), (1, 60), (2, 28), (3, 23), (4, 58), (5, 54), (6, 27), (7, 21), (8, 51), (9, 31), (10, 1), (11, 50), (12, 27), (13, 54), (14, 4)]

private theorem basisPow9Value : polyValue 61 basisPow9Terms = basisPow9 := by
  simp [basisPow9Terms, basisPow9, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow9 : (AdjoinRoot.mk f r1) ^ 9 = AdjoinRoot.mk f basisPow9 := by
  change (AdjoinRoot.mk f r1) ^ (8 + 1) = AdjoinRoot.mk f basisPow9
  rw [pow_add, pow_one, mk_basisPow8]
  apply mul_residue f basisPow8 r1 (polyValue 61 [(0, 35), (2, 5), (3, 2), (4, 55), (5, 28), (6, 19), (7, 53), (8, 35), (9, 23), (10, 51), (11, 60), (12, 54), (13, 42)]) basisPow9
  have h : polyValue 61 (timesList basisPow8Terms r1Terms) =
      polyValue 61 (timesList [(0, 35), (2, 5), (3, 2), (4, 55), (5, 28), (6, 19), (7, 53), (8, 35), (9, 23), (10, 51), (11, 60), (12, 54), (13, 42)] fTerms ++ basisPow9Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow8Value, r1Value, fValue, basisPow9Value] using h

private noncomputable def basisPow10 : (ZMod 61)[X] :=
  7 + 49 * X + 18 * X ^ 2 + 36 * X ^ 3 + 25 * X ^ 4 + 15 * X ^ 5 + 56 * X ^ 6 + 9 * X ^ 7 + 60 * X ^ 8 + 29 * X ^ 9 + 40 * X ^ 10 + 25 * X ^ 11 + 53 * X ^ 12 + 10 * X ^ 13 + 30 * X ^ 14

private def basisPow10Terms : Terms :=
  [(0, 7), (1, 49), (2, 18), (3, 36), (4, 25), (5, 15), (6, 56), (7, 9), (8, 60), (9, 29), (10, 40), (11, 25), (12, 53), (13, 10), (14, 30)]

private theorem basisPow10Value : polyValue 61 basisPow10Terms = basisPow10 := by
  simp [basisPow10Terms, basisPow10, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow10 : (AdjoinRoot.mk f r1) ^ 10 = AdjoinRoot.mk f basisPow10 := by
  change (AdjoinRoot.mk f r1) ^ (9 + 1) = AdjoinRoot.mk f basisPow10
  rw [pow_add, pow_one, mk_basisPow9]
  apply mul_residue f basisPow9 r1 (polyValue 61 [(0, 11), (1, 11), (2, 3), (3, 6), (4, 45), (5, 6), (6, 17), (7, 18), (8, 10), (9, 41), (10, 7), (11, 14), (12, 50), (13, 15)]) basisPow10
  have h : polyValue 61 (timesList basisPow9Terms r1Terms) =
      polyValue 61 (timesList [(0, 11), (1, 11), (2, 3), (3, 6), (4, 45), (5, 6), (6, 17), (7, 18), (8, 10), (9, 41), (10, 7), (11, 14), (12, 50), (13, 15)] fTerms ++ basisPow10Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow9Value, r1Value, fValue, basisPow10Value] using h

private noncomputable def basisPow11 : (ZMod 61)[X] :=
  42 + 29 * X + 44 * X ^ 2 + 27 * X ^ 3 + 28 * X ^ 4 + 4 * X ^ 5 + 43 * X ^ 6 + 47 * X ^ 7 + 35 * X ^ 8 + 25 * X ^ 9 + 43 * X ^ 10 + 28 * X ^ 11 + 60 * X ^ 12 + X ^ 13 + 6 * X ^ 14

private def basisPow11Terms : Terms :=
  [(0, 42), (1, 29), (2, 44), (3, 27), (4, 28), (5, 4), (6, 43), (7, 47), (8, 35), (9, 25), (10, 43), (11, 28), (12, 60), (13, 1), (14, 6)]

private theorem basisPow11Value : polyValue 61 basisPow11Terms = basisPow11 := by
  simp [basisPow11Terms, basisPow11, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow11 : (AdjoinRoot.mk f r1) ^ 11 = AdjoinRoot.mk f basisPow11 := by
  change (AdjoinRoot.mk f r1) ^ (10 + 1) = AdjoinRoot.mk f basisPow11
  rw [pow_add, pow_one, mk_basisPow10]
  apply mul_residue f basisPow10 r1 (polyValue 61 [(0, 3), (1, 51), (2, 56), (3, 5), (4, 17), (5, 7), (6, 21), (7, 18), (8, 31), (9, 5), (10, 55), (11, 40), (12, 7), (13, 21)]) basisPow11
  have h : polyValue 61 (timesList basisPow10Terms r1Terms) =
      polyValue 61 (timesList [(0, 3), (1, 51), (2, 56), (3, 5), (4, 17), (5, 7), (6, 21), (7, 18), (8, 31), (9, 5), (10, 55), (11, 40), (12, 7), (13, 21)] fTerms ++ basisPow11Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow10Value, r1Value, fValue, basisPow11Value] using h

private noncomputable def basisPow12 : (ZMod 61)[X] :=
  39 + 55 * X + 10 * X ^ 2 + 20 * X ^ 3 + 37 * X ^ 4 + 19 * X ^ 5 + 57 * X ^ 6 + 23 * X ^ 7 + 37 * X ^ 8 + 27 * X ^ 9 + 11 * X ^ 10 + 15 * X ^ 11 + 58 * X ^ 12 + 41 * X ^ 13 + 55 * X ^ 14

private def basisPow12Terms : Terms :=
  [(0, 39), (1, 55), (2, 10), (3, 20), (4, 37), (5, 19), (6, 57), (7, 23), (8, 37), (9, 27), (10, 11), (11, 15), (12, 58), (13, 41), (14, 55)]

private theorem basisPow12Value : polyValue 61 basisPow12Terms = basisPow12 := by
  simp [basisPow12Terms, basisPow12, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow12 : (AdjoinRoot.mk f r1) ^ 12 = AdjoinRoot.mk f basisPow12 := by
  change (AdjoinRoot.mk f r1) ^ (11 + 1) = AdjoinRoot.mk f basisPow12
  rw [pow_add, pow_one, mk_basisPow11]
  apply mul_residue f basisPow11 r1 (polyValue 61 [(0, 21), (1, 54), (2, 47), (3, 9), (4, 11), (5, 59), (6, 20), (7, 9), (8, 10), (9, 41), (10, 39), (11, 56), (12, 19), (13, 53)]) basisPow12
  have h : polyValue 61 (timesList basisPow11Terms r1Terms) =
      polyValue 61 (timesList [(0, 21), (1, 54), (2, 47), (3, 9), (4, 11), (5, 59), (6, 20), (7, 9), (8, 10), (9, 41), (10, 39), (11, 56), (12, 19), (13, 53)] fTerms ++ basisPow12Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow11Value, r1Value, fValue, basisPow12Value] using h

private noncomputable def basisPow13 : (ZMod 61)[X] :=
  37 + 6 * X + 42 * X ^ 2 + 44 * X ^ 3 + 41 * X ^ 4 + 27 * X ^ 5 + 50 * X ^ 6 + 45 * X ^ 7 + 52 * X ^ 8 + 20 * X ^ 9 + 47 * X ^ 10 + 51 * X ^ 11 + 49 * X ^ 12 + 11 * X ^ 13 + 24 * X ^ 14

private def basisPow13Terms : Terms :=
  [(0, 37), (1, 6), (2, 42), (3, 44), (4, 41), (5, 27), (6, 50), (7, 45), (8, 52), (9, 20), (10, 47), (11, 51), (12, 49), (13, 11), (14, 24)]

private theorem basisPow13Value : polyValue 61 basisPow13Terms = basisPow13 := by
  simp [basisPow13Terms, basisPow13, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow13 : (AdjoinRoot.mk f r1) ^ 13 = AdjoinRoot.mk f basisPow13 := by
  change (AdjoinRoot.mk f r1) ^ (12 + 1) = AdjoinRoot.mk f basisPow13
  rw [pow_add, pow_one, mk_basisPow12]
  apply mul_residue f basisPow12 r1 (polyValue 61 [(0, 46), (1, 27), (3, 24), (4, 32), (5, 57), (6, 3), (7, 54), (8, 41), (9, 50), (10, 22), (11, 51), (12, 47), (13, 8)]) basisPow13
  have h : polyValue 61 (timesList basisPow12Terms r1Terms) =
      polyValue 61 (timesList [(0, 46), (1, 27), (3, 24), (4, 32), (5, 57), (6, 3), (7, 54), (8, 41), (9, 50), (10, 22), (11, 51), (12, 47), (13, 8)] fTerms ++ basisPow13Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow12Value, r1Value, fValue, basisPow13Value] using h

private noncomputable def basisPow14 : (ZMod 61)[X] :=
  41 + 8 * X + 17 * X ^ 2 + 8 * X ^ 3 + 28 * X ^ 4 + 17 * X ^ 5 + 4 * X ^ 6 + 55 * X ^ 7 + 52 * X ^ 8 + 22 * X ^ 9 + 11 * X ^ 10 + 3 * X ^ 11 + 41 * X ^ 12 + 56 * X ^ 13 + 30 * X ^ 14

private def basisPow14Terms : Terms :=
  [(0, 41), (1, 8), (2, 17), (3, 8), (4, 28), (5, 17), (6, 4), (7, 55), (8, 52), (9, 22), (10, 11), (11, 3), (12, 41), (13, 56), (14, 30)]

private theorem basisPow14Value : polyValue 61 basisPow14Terms = basisPow14 := by
  simp [basisPow14Terms, basisPow14, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow14 : (AdjoinRoot.mk f r1) ^ 14 = AdjoinRoot.mk f basisPow14 := by
  change (AdjoinRoot.mk f r1) ^ (13 + 1) = AdjoinRoot.mk f basisPow14
  rw [pow_add, pow_one, mk_basisPow13]
  apply mul_residue f basisPow13 r1 (polyValue 61 [(0, 54), (1, 42), (2, 8), (3, 27), (4, 14), (5, 6), (6, 5), (7, 21), (8, 46), (9, 12), (10, 30), (11, 11), (12, 26), (13, 29)]) basisPow14
  have h : polyValue 61 (timesList basisPow13Terms r1Terms) =
      polyValue 61 (timesList [(0, 54), (1, 42), (2, 8), (3, 27), (4, 14), (5, 6), (6, 5), (7, 21), (8, 46), (9, 12), (10, 30), (11, 11), (12, 26), (13, 29)] fTerms ++ basisPow14Terms) :=
    checked_poly 32 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow13Value, r1Value, fValue, basisPow14Value] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime1 : IsCoprime f (X ^ (61 ^ 1) - X) := by
  refine coprime_of_remainder (r := r1 - X) ?_ ?_
  · simp only [map_sub, frob1]
  · refine ⟨polyValue 61 [(0, 10), (1, 13), (2, 44), (3, 46), (4, 19), (5, 54), (6, 49), (7, 37), (8, 20), (9, 39), (10, 10), (11, 27), (12, 60), (13, 60)], polyValue 61 [(0, 59), (1, 57), (2, 26), (3, 35), (4, 17), (5, 21), (6, 8), (7, 29), (8, 1), (9, 31), (10, 10), (11, 45), (12, 38), (13, 45), (14, 45)], ?_⟩
    have hCert : polyValue 61 (timesList [(0, 10), (1, 13), (2, 44), (3, 46), (4, 19), (5, 54), (6, 49), (7, 37), (8, 20), (9, 39), (10, 10), (11, 27), (12, 60), (13, 60)] fTerms ++
        timesList [(0, 59), (1, 57), (2, 26), (3, 35), (4, 17), (5, 21), (6, 8), (7, 29), (8, 1), (9, 31), (10, 10), (11, 45), (12, 38), (13, 45), (14, 45)] r1Terms) =
        polyValue 61 ([(0, 1)] ++ timesList [(0, 59), (1, 57), (2, 26), (3, 35), (4, 17), (5, 21), (6, 8), (7, 29), (8, 1), (9, 31), (10, 10), (11, 45), (12, 38), (13, 45), (14, 45)] [(1, 1)]) :=
      checked_poly 32 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r1Value] at hCert
    linear_combination hCert

private noncomputable def r2 : (ZMod 61)[X] :=
  41 + 21 * X + 19 * X ^ 3 + 52 * X ^ 4 + 54 * X ^ 5 + 48 * X ^ 6 + 41 * X ^ 7 + 50 * X ^ 8 + 56 * X ^ 9 + X ^ 10 + 26 * X ^ 11 + 53 * X ^ 12 + 5 * X ^ 13 + 39 * X ^ 14

private def r2Terms : Terms :=
  [(0, 41), (1, 21), (3, 19), (4, 52), (5, 54), (6, 48), (7, 41), (8, 50), (9, 56), (10, 1), (11, 26), (12, 53), (13, 5), (14, 39)]

private theorem r2Value : polyValue 61 r2Terms = r2 := by
  simp [r2Terms, r2, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step2 : (AdjoinRoot.mk f r1) ^ 61 = AdjoinRoot.mk f r2 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r1 = AdjoinRoot.mk f (19 + 20 * r1 + 7 * basisPow2 + 30 * basisPow3 + 29 * basisPow4 + 3 * basisPow5 + basisPow6 + 2 * basisPow7 + 8 * basisPow8 + 9 * basisPow9 + 6 * basisPow10 + basisPow11 + 49 * basisPow12 + 10 * basisPow13 + 19 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (19 + 20 * X + 7 * X ^ 2 + 30 * X ^ 3 + 29 * X ^ 4 + 3 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 8 * X ^ 8 + 9 * X ^ 9 + 6 * X ^ 10 + X ^ 11 + 49 * X ^ 12 + 10 * X ^ 13 + 19 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  have hCert : polyValue 61 (((((((((((((([(0, 19)] ++ timesList [(0, 20)] r1Terms) ++ timesList [(0, 7)] basisPow2Terms) ++ timesList [(0, 30)] basisPow3Terms) ++ timesList [(0, 29)] basisPow4Terms) ++ timesList [(0, 3)] basisPow5Terms) ++ basisPow6Terms) ++ timesList [(0, 2)] basisPow7Terms) ++ timesList [(0, 8)] basisPow8Terms) ++ timesList [(0, 9)] basisPow9Terms) ++ timesList [(0, 6)] basisPow10Terms) ++ basisPow11Terms) ++ timesList [(0, 49)] basisPow12Terms) ++ timesList [(0, 10)] basisPow13Terms) ++ timesList [(0, 19)] basisPow14Terms) =
      polyValue 61 r2Terms :=
    checked_poly 32 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, r2Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob2 : AdjoinRoot.mk f (X ^ (61 ^ 2)) = AdjoinRoot.mk f r2 := by
  exact frobenius_succ (k := 1) frob1 step2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime2 : IsCoprime f (X ^ (61 ^ 2) - X) := by
  refine coprime_of_remainder (r := r2 - X) ?_ ?_
  · simp only [map_sub, frob2]
  · refine ⟨polyValue 61 [(0, 40), (2, 7), (3, 37), (4, 39), (5, 23), (6, 55), (7, 54), (8, 34), (9, 30), (10, 1), (11, 55), (12, 2), (13, 42)], polyValue 61 [(0, 23), (1, 32), (2, 38), (3, 13), (4, 5), (5, 43), (6, 48), (7, 9), (8, 13), (9, 35), (10, 5), (11, 23), (12, 24), (13, 22), (14, 13)], ?_⟩
    have hCert : polyValue 61 (timesList [(0, 40), (2, 7), (3, 37), (4, 39), (5, 23), (6, 55), (7, 54), (8, 34), (9, 30), (10, 1), (11, 55), (12, 2), (13, 42)] fTerms ++
        timesList [(0, 23), (1, 32), (2, 38), (3, 13), (4, 5), (5, 43), (6, 48), (7, 9), (8, 13), (9, 35), (10, 5), (11, 23), (12, 24), (13, 22), (14, 13)] r2Terms) =
        polyValue 61 ([(0, 1)] ++ timesList [(0, 23), (1, 32), (2, 38), (3, 13), (4, 5), (5, 43), (6, 48), (7, 9), (8, 13), (9, 35), (10, 5), (11, 23), (12, 24), (13, 22), (14, 13)] [(1, 1)]) :=
      checked_poly 32 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r2Value] at hCert
    linear_combination hCert

private noncomputable def r3 : (ZMod 61)[X] :=
  37 + 7 * X + 23 * X ^ 2 + 22 * X ^ 3 + 6 * X ^ 4 + 23 * X ^ 5 + 34 * X ^ 7 + 6 * X ^ 8 + 28 * X ^ 9 + 24 * X ^ 10 + 46 * X ^ 11 + 49 * X ^ 12 + 13 * X ^ 13 + 19 * X ^ 14

private def r3Terms : Terms :=
  [(0, 37), (1, 7), (2, 23), (3, 22), (4, 6), (5, 23), (7, 34), (8, 6), (9, 28), (10, 24), (11, 46), (12, 49), (13, 13), (14, 19)]

private theorem r3Value : polyValue 61 r3Terms = r3 := by
  simp [r3Terms, r3, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step3 : (AdjoinRoot.mk f r2) ^ 61 = AdjoinRoot.mk f r3 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r2 = AdjoinRoot.mk f (41 + 21 * r1 + 19 * basisPow3 + 52 * basisPow4 + 54 * basisPow5 + 48 * basisPow6 + 41 * basisPow7 + 50 * basisPow8 + 56 * basisPow9 + basisPow10 + 26 * basisPow11 + 53 * basisPow12 + 5 * basisPow13 + 39 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (41 + 21 * X + 19 * X ^ 3 + 52 * X ^ 4 + 54 * X ^ 5 + 48 * X ^ 6 + 41 * X ^ 7 + 50 * X ^ 8 + 56 * X ^ 9 + X ^ 10 + 26 * X ^ 11 + 53 * X ^ 12 + 5 * X ^ 13 + 39 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  have hCert : polyValue 61 ((((((((((((([(0, 41)] ++ timesList [(0, 21)] r1Terms) ++ timesList [(0, 19)] basisPow3Terms) ++ timesList [(0, 52)] basisPow4Terms) ++ timesList [(0, 54)] basisPow5Terms) ++ timesList [(0, 48)] basisPow6Terms) ++ timesList [(0, 41)] basisPow7Terms) ++ timesList [(0, 50)] basisPow8Terms) ++ timesList [(0, 56)] basisPow9Terms) ++ basisPow10Terms) ++ timesList [(0, 26)] basisPow11Terms) ++ timesList [(0, 53)] basisPow12Terms) ++ timesList [(0, 5)] basisPow13Terms) ++ timesList [(0, 39)] basisPow14Terms) =
      polyValue 61 r3Terms :=
    checked_poly 32 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, r3Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob3 : AdjoinRoot.mk f (X ^ (61 ^ 3)) = AdjoinRoot.mk f r3 := by
  exact frobenius_succ (k := 2) frob2 step3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime3 : IsCoprime f (X ^ (61 ^ 3) - X) := by
  refine coprime_of_remainder (r := r3 - X) ?_ ?_
  · simp only [map_sub, frob3]
  · refine ⟨polyValue 61 [(0, 5), (1, 26), (2, 58), (3, 22), (4, 39), (5, 55), (6, 48), (7, 15), (8, 4), (9, 30), (10, 24), (11, 57), (12, 34), (13, 15)], polyValue 61 [(0, 30), (1, 18), (2, 6), (3, 10), (4, 7), (5, 28), (6, 3), (7, 31), (8, 1), (9, 36), (10, 6), (11, 59), (12, 13), (13, 47), (14, 57)], ?_⟩
    have hCert : polyValue 61 (timesList [(0, 5), (1, 26), (2, 58), (3, 22), (4, 39), (5, 55), (6, 48), (7, 15), (8, 4), (9, 30), (10, 24), (11, 57), (12, 34), (13, 15)] fTerms ++
        timesList [(0, 30), (1, 18), (2, 6), (3, 10), (4, 7), (5, 28), (6, 3), (7, 31), (8, 1), (9, 36), (10, 6), (11, 59), (12, 13), (13, 47), (14, 57)] r3Terms) =
        polyValue 61 ([(0, 1)] ++ timesList [(0, 30), (1, 18), (2, 6), (3, 10), (4, 7), (5, 28), (6, 3), (7, 31), (8, 1), (9, 36), (10, 6), (11, 59), (12, 13), (13, 47), (14, 57)] [(1, 1)]) :=
      checked_poly 32 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r3Value] at hCert
    linear_combination hCert

private noncomputable def r4 : (ZMod 61)[X] :=
  16 + 32 * X + 4 * X ^ 2 + 25 * X ^ 3 + 23 * X ^ 4 + 37 * X ^ 5 + 55 * X ^ 6 + 20 * X ^ 7 + 36 * X ^ 8 + 30 * X ^ 9 + 36 * X ^ 10 + 14 * X ^ 11 + 50 * X ^ 12 + 53 * X ^ 14

private def r4Terms : Terms :=
  [(0, 16), (1, 32), (2, 4), (3, 25), (4, 23), (5, 37), (6, 55), (7, 20), (8, 36), (9, 30), (10, 36), (11, 14), (12, 50), (14, 53)]

private theorem r4Value : polyValue 61 r4Terms = r4 := by
  simp [r4Terms, r4, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step4 : (AdjoinRoot.mk f r3) ^ 61 = AdjoinRoot.mk f r4 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r3 = AdjoinRoot.mk f (37 + 7 * r1 + 23 * basisPow2 + 22 * basisPow3 + 6 * basisPow4 + 23 * basisPow5 + 34 * basisPow7 + 6 * basisPow8 + 28 * basisPow9 + 24 * basisPow10 + 46 * basisPow11 + 49 * basisPow12 + 13 * basisPow13 + 19 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (37 + 7 * X + 23 * X ^ 2 + 22 * X ^ 3 + 6 * X ^ 4 + 23 * X ^ 5 + 34 * X ^ 7 + 6 * X ^ 8 + 28 * X ^ 9 + 24 * X ^ 10 + 46 * X ^ 11 + 49 * X ^ 12 + 13 * X ^ 13 + 19 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  have hCert : polyValue 61 ((((((((((((([(0, 37)] ++ timesList [(0, 7)] r1Terms) ++ timesList [(0, 23)] basisPow2Terms) ++ timesList [(0, 22)] basisPow3Terms) ++ timesList [(0, 6)] basisPow4Terms) ++ timesList [(0, 23)] basisPow5Terms) ++ timesList [(0, 34)] basisPow7Terms) ++ timesList [(0, 6)] basisPow8Terms) ++ timesList [(0, 28)] basisPow9Terms) ++ timesList [(0, 24)] basisPow10Terms) ++ timesList [(0, 46)] basisPow11Terms) ++ timesList [(0, 49)] basisPow12Terms) ++ timesList [(0, 13)] basisPow13Terms) ++ timesList [(0, 19)] basisPow14Terms) =
      polyValue 61 r4Terms :=
    checked_poly 32 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, r4Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob4 : AdjoinRoot.mk f (X ^ (61 ^ 4)) = AdjoinRoot.mk f r4 := by
  exact frobenius_succ (k := 3) frob3 step4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime4 : IsCoprime f (X ^ (61 ^ 4) - X) := by
  refine coprime_of_remainder (r := r4 - X) ?_ ?_
  · simp only [map_sub, frob4]
  · refine ⟨polyValue 61 [(0, 47), (1, 30), (2, 51), (3, 2), (4, 17), (5, 32), (6, 43), (7, 5), (8, 49), (9, 53), (10, 56), (11, 11), (12, 55), (13, 25)], polyValue 61 [(0, 5), (1, 6), (2, 7), (3, 48), (4, 31), (5, 33), (6, 13), (7, 42), (8, 44), (9, 8), (10, 50), (11, 21), (12, 22), (13, 33), (14, 26)], ?_⟩
    have hCert : polyValue 61 (timesList [(0, 47), (1, 30), (2, 51), (3, 2), (4, 17), (5, 32), (6, 43), (7, 5), (8, 49), (9, 53), (10, 56), (11, 11), (12, 55), (13, 25)] fTerms ++
        timesList [(0, 5), (1, 6), (2, 7), (3, 48), (4, 31), (5, 33), (6, 13), (7, 42), (8, 44), (9, 8), (10, 50), (11, 21), (12, 22), (13, 33), (14, 26)] r4Terms) =
        polyValue 61 ([(0, 1)] ++ timesList [(0, 5), (1, 6), (2, 7), (3, 48), (4, 31), (5, 33), (6, 13), (7, 42), (8, 44), (9, 8), (10, 50), (11, 21), (12, 22), (13, 33), (14, 26)] [(1, 1)]) :=
      checked_poly 32 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r4Value] at hCert
    linear_combination hCert

private noncomputable def r5 : (ZMod 61)[X] :=
  48 + 23 * X + 14 * X ^ 2 + 21 * X ^ 3 + 19 * X ^ 4 + 45 * X ^ 5 + 15 * X ^ 6 + 28 * X ^ 7 + 40 * X ^ 8 + 42 * X ^ 9 + 32 * X ^ 10 + 58 * X ^ 11 + 13 * X ^ 13 + 42 * X ^ 14

private def r5Terms : Terms :=
  [(0, 48), (1, 23), (2, 14), (3, 21), (4, 19), (5, 45), (6, 15), (7, 28), (8, 40), (9, 42), (10, 32), (11, 58), (13, 13), (14, 42)]

private theorem r5Value : polyValue 61 r5Terms = r5 := by
  simp [r5Terms, r5, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step5 : (AdjoinRoot.mk f r4) ^ 61 = AdjoinRoot.mk f r5 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r4 = AdjoinRoot.mk f (16 + 32 * r1 + 4 * basisPow2 + 25 * basisPow3 + 23 * basisPow4 + 37 * basisPow5 + 55 * basisPow6 + 20 * basisPow7 + 36 * basisPow8 + 30 * basisPow9 + 36 * basisPow10 + 14 * basisPow11 + 50 * basisPow12 + 53 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (16 + 32 * X + 4 * X ^ 2 + 25 * X ^ 3 + 23 * X ^ 4 + 37 * X ^ 5 + 55 * X ^ 6 + 20 * X ^ 7 + 36 * X ^ 8 + 30 * X ^ 9 + 36 * X ^ 10 + 14 * X ^ 11 + 50 * X ^ 12 + 53 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow14]
  rw [hEval]
  have hCert : polyValue 61 ((((((((((((([(0, 16)] ++ timesList [(0, 32)] r1Terms) ++ timesList [(0, 4)] basisPow2Terms) ++ timesList [(0, 25)] basisPow3Terms) ++ timesList [(0, 23)] basisPow4Terms) ++ timesList [(0, 37)] basisPow5Terms) ++ timesList [(0, 55)] basisPow6Terms) ++ timesList [(0, 20)] basisPow7Terms) ++ timesList [(0, 36)] basisPow8Terms) ++ timesList [(0, 30)] basisPow9Terms) ++ timesList [(0, 36)] basisPow10Terms) ++ timesList [(0, 14)] basisPow11Terms) ++ timesList [(0, 50)] basisPow12Terms) ++ timesList [(0, 53)] basisPow14Terms) =
      polyValue 61 r5Terms :=
    checked_poly 32 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow14Value, r5Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob5 : AdjoinRoot.mk f (X ^ (61 ^ 5)) = AdjoinRoot.mk f r5 := by
  exact frobenius_succ (k := 4) frob4 step5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime5 : IsCoprime f (X ^ (61 ^ 5) - X) := by
  refine coprime_of_remainder (r := r5 - X) ?_ ?_
  · simp only [map_sub, frob5]
  · refine ⟨polyValue 61 [(0, 35), (1, 41), (2, 18), (3, 38), (4, 12), (5, 60), (6, 18), (7, 16), (8, 9), (9, 34), (10, 12), (11, 56), (12, 26), (13, 42)], polyValue 61 [(0, 55), (1, 3), (2, 57), (3, 5), (4, 38), (5, 59), (6, 55), (7, 48), (8, 7), (9, 21), (10, 46), (11, 15), (12, 43), (13, 13), (14, 60)], ?_⟩
    have hCert : polyValue 61 (timesList [(0, 35), (1, 41), (2, 18), (3, 38), (4, 12), (5, 60), (6, 18), (7, 16), (8, 9), (9, 34), (10, 12), (11, 56), (12, 26), (13, 42)] fTerms ++
        timesList [(0, 55), (1, 3), (2, 57), (3, 5), (4, 38), (5, 59), (6, 55), (7, 48), (8, 7), (9, 21), (10, 46), (11, 15), (12, 43), (13, 13), (14, 60)] r5Terms) =
        polyValue 61 ([(0, 1)] ++ timesList [(0, 55), (1, 3), (2, 57), (3, 5), (4, 38), (5, 59), (6, 55), (7, 48), (8, 7), (9, 21), (10, 46), (11, 15), (12, 43), (13, 13), (14, 60)] [(1, 1)]) :=
      checked_poly 32 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r5Value] at hCert
    linear_combination hCert

private noncomputable def r6 : (ZMod 61)[X] :=
  29 + 58 * X + 33 * X ^ 2 + 59 * X ^ 3 + 46 * X ^ 5 + 35 * X ^ 6 + 20 * X ^ 7 + 2 * X ^ 8 + 40 * X ^ 9 + 40 * X ^ 10 + 24 * X ^ 11 + 22 * X ^ 12 + 48 * X ^ 13 + 27 * X ^ 14

private def r6Terms : Terms :=
  [(0, 29), (1, 58), (2, 33), (3, 59), (5, 46), (6, 35), (7, 20), (8, 2), (9, 40), (10, 40), (11, 24), (12, 22), (13, 48), (14, 27)]

private theorem r6Value : polyValue 61 r6Terms = r6 := by
  simp [r6Terms, r6, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step6 : (AdjoinRoot.mk f r5) ^ 61 = AdjoinRoot.mk f r6 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r5 = AdjoinRoot.mk f (48 + 23 * r1 + 14 * basisPow2 + 21 * basisPow3 + 19 * basisPow4 + 45 * basisPow5 + 15 * basisPow6 + 28 * basisPow7 + 40 * basisPow8 + 42 * basisPow9 + 32 * basisPow10 + 58 * basisPow11 + 13 * basisPow13 + 42 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (48 + 23 * X + 14 * X ^ 2 + 21 * X ^ 3 + 19 * X ^ 4 + 45 * X ^ 5 + 15 * X ^ 6 + 28 * X ^ 7 + 40 * X ^ 8 + 42 * X ^ 9 + 32 * X ^ 10 + 58 * X ^ 11 + 13 * X ^ 13 + 42 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  have hCert : polyValue 61 ((((((((((((([(0, 48)] ++ timesList [(0, 23)] r1Terms) ++ timesList [(0, 14)] basisPow2Terms) ++ timesList [(0, 21)] basisPow3Terms) ++ timesList [(0, 19)] basisPow4Terms) ++ timesList [(0, 45)] basisPow5Terms) ++ timesList [(0, 15)] basisPow6Terms) ++ timesList [(0, 28)] basisPow7Terms) ++ timesList [(0, 40)] basisPow8Terms) ++ timesList [(0, 42)] basisPow9Terms) ++ timesList [(0, 32)] basisPow10Terms) ++ timesList [(0, 58)] basisPow11Terms) ++ timesList [(0, 13)] basisPow13Terms) ++ timesList [(0, 42)] basisPow14Terms) =
      polyValue 61 r6Terms :=
    checked_poly 32 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow13Value, basisPow14Value, r6Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob6 : AdjoinRoot.mk f (X ^ (61 ^ 6)) = AdjoinRoot.mk f r6 := by
  exact frobenius_succ (k := 5) frob5 step6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime6 : IsCoprime f (X ^ (61 ^ 6) - X) := by
  refine coprime_of_remainder (r := r6 - X) ?_ ?_
  · simp only [map_sub, frob6]
  · refine ⟨polyValue 61 [(0, 24), (1, 31), (2, 29), (3, 11), (4, 18), (5, 55), (6, 15), (7, 23), (8, 56), (9, 13), (10, 17), (11, 35), (12, 60), (13, 31)], polyValue 61 [(0, 17), (1, 30), (2, 31), (3, 57), (4, 37), (5, 49), (6, 41), (7, 11), (8, 52), (9, 47), (10, 46), (11, 18), (12, 54), (13, 56), (14, 35)], ?_⟩
    have hCert : polyValue 61 (timesList [(0, 24), (1, 31), (2, 29), (3, 11), (4, 18), (5, 55), (6, 15), (7, 23), (8, 56), (9, 13), (10, 17), (11, 35), (12, 60), (13, 31)] fTerms ++
        timesList [(0, 17), (1, 30), (2, 31), (3, 57), (4, 37), (5, 49), (6, 41), (7, 11), (8, 52), (9, 47), (10, 46), (11, 18), (12, 54), (13, 56), (14, 35)] r6Terms) =
        polyValue 61 ([(0, 1)] ++ timesList [(0, 17), (1, 30), (2, 31), (3, 57), (4, 37), (5, 49), (6, 41), (7, 11), (8, 52), (9, 47), (10, 46), (11, 18), (12, 54), (13, 56), (14, 35)] [(1, 1)]) :=
      checked_poly 32 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r6Value] at hCert
    linear_combination hCert

private noncomputable def r7 : (ZMod 61)[X] :=
  44 * X + 35 * X ^ 2 + 36 * X ^ 3 + 23 * X ^ 4 + 48 * X ^ 5 + 12 * X ^ 6 + 5 * X ^ 7 + 31 * X ^ 8 + 25 * X ^ 9 + 12 * X ^ 10 + 3 * X ^ 11 + 4 * X ^ 12 + 23 * X ^ 13 + 37 * X ^ 14

private def r7Terms : Terms :=
  [(1, 44), (2, 35), (3, 36), (4, 23), (5, 48), (6, 12), (7, 5), (8, 31), (9, 25), (10, 12), (11, 3), (12, 4), (13, 23), (14, 37)]

private theorem r7Value : polyValue 61 r7Terms = r7 := by
  simp [r7Terms, r7, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step7 : (AdjoinRoot.mk f r6) ^ 61 = AdjoinRoot.mk f r7 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r6 = AdjoinRoot.mk f (29 + 58 * r1 + 33 * basisPow2 + 59 * basisPow3 + 46 * basisPow5 + 35 * basisPow6 + 20 * basisPow7 + 2 * basisPow8 + 40 * basisPow9 + 40 * basisPow10 + 24 * basisPow11 + 22 * basisPow12 + 48 * basisPow13 + 27 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (29 + 58 * X + 33 * X ^ 2 + 59 * X ^ 3 + 46 * X ^ 5 + 35 * X ^ 6 + 20 * X ^ 7 + 2 * X ^ 8 + 40 * X ^ 9 + 40 * X ^ 10 + 24 * X ^ 11 + 22 * X ^ 12 + 48 * X ^ 13 + 27 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  have hCert : polyValue 61 ((((((((((((([(0, 29)] ++ timesList [(0, 58)] r1Terms) ++ timesList [(0, 33)] basisPow2Terms) ++ timesList [(0, 59)] basisPow3Terms) ++ timesList [(0, 46)] basisPow5Terms) ++ timesList [(0, 35)] basisPow6Terms) ++ timesList [(0, 20)] basisPow7Terms) ++ timesList [(0, 2)] basisPow8Terms) ++ timesList [(0, 40)] basisPow9Terms) ++ timesList [(0, 40)] basisPow10Terms) ++ timesList [(0, 24)] basisPow11Terms) ++ timesList [(0, 22)] basisPow12Terms) ++ timesList [(0, 48)] basisPow13Terms) ++ timesList [(0, 27)] basisPow14Terms) =
      polyValue 61 r7Terms :=
    checked_poly 32 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, r7Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob7 : AdjoinRoot.mk f (X ^ (61 ^ 7)) = AdjoinRoot.mk f r7 := by
  exact frobenius_succ (k := 6) frob6 step7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime7 : IsCoprime f (X ^ (61 ^ 7) - X) := by
  refine coprime_of_remainder (r := r7 - X) ?_ ?_
  · simp only [map_sub, frob7]
  · refine ⟨polyValue 61 [(0, 55), (1, 45), (2, 55), (3, 40), (4, 29), (5, 40), (6, 24), (7, 20), (8, 58), (9, 46), (10, 14), (11, 53), (12, 25), (13, 44)], polyValue 61 [(0, 54), (1, 21), (2, 16), (3, 5), (4, 28), (5, 33), (6, 27), (7, 6), (8, 6), (9, 16), (10, 42), (11, 26), (12, 50), (13, 42), (14, 12)], ?_⟩
    have hCert : polyValue 61 (timesList [(0, 55), (1, 45), (2, 55), (3, 40), (4, 29), (5, 40), (6, 24), (7, 20), (8, 58), (9, 46), (10, 14), (11, 53), (12, 25), (13, 44)] fTerms ++
        timesList [(0, 54), (1, 21), (2, 16), (3, 5), (4, 28), (5, 33), (6, 27), (7, 6), (8, 6), (9, 16), (10, 42), (11, 26), (12, 50), (13, 42), (14, 12)] r7Terms) =
        polyValue 61 ([(0, 1)] ++ timesList [(0, 54), (1, 21), (2, 16), (3, 5), (4, 28), (5, 33), (6, 27), (7, 6), (8, 6), (9, 16), (10, 42), (11, 26), (12, 50), (13, 42), (14, 12)] [(1, 1)]) :=
      checked_poly 32 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r7Value] at hCert
    linear_combination hCert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_degree : f.natDegree = 15 := by
  unfold f
  compute_degree!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_monic : f.Monic := by
  unfold f
  monicity!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_irred : Irreducible f := by
  apply irreducible_of_frobenius_coprime (n := 15) cert_monic cert_degree (by decide)
  intro d hd hu
  have hu' : d ≤ 7 := hu
  interval_cases d
  · exact frob_coprime1
  · exact frob_coprime2
  · exact frob_coprime3
  · exact frob_coprime4
  · exact frob_coprime5
  · exact frob_coprime6
  · exact frob_coprime7

set_option maxRecDepth 8192 in
private theorem coeff_certificate : ∀ i : Fin 16,
    (sunCoefficient 15 (15 - i.val) : ZMod 61) =
      (#[ 10, 35, 47, 10, 50, 14, 27, 15, 4, 20, 43, 3, 3, 26, 23, 1 ] : Array (ZMod 61))[i.val]! := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem map_reverse : (sunReverse 15).map (Int.castRingHom (ZMod 61)) = f := by
  ext i
  rw [Polynomial.coeff_map, sunReverse_coeff]
  by_cases hi : i ≤ 15
  · rw [if_pos hi]
    change (((sunCoefficient 15 (15 - i) : ℤ) : ZMod 61)) = _
    rw [Int.cast_natCast, coeff_certificate ⟨i, by omega⟩]
    interval_cases i <;> norm_num [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · rw [if_neg hi, map_zero]
    have hz : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [cert_degree]; omega : f.natDegree < i)
    exact hz.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem certified : Irreducible (OMA.S_oeis_a002893.g 15) := by
  refine irreducible_from_reverse 15 (Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 61)) (sunReverse 15) (sunReverse_monic 15) ?_)
  rw [map_reverse]
  exact cert_irred

end A002893FiniteCertificates.Degree15

namespace A002893FiniteCertificates.Degree21

local instance : Fact (Nat.Prime 239) := ⟨by norm_num⟩

private noncomputable def f : (ZMod 239)[X] :=
  157 + 60 * X + 178 * X ^ 2 + 181 * X ^ 3 + 36 * X ^ 4 + 62 * X ^ 5 + 220 * X ^ 6 + 12 * X ^ 7 + 56 * X ^ 8 + 96 * X ^ 9 + 130 * X ^ 10 + 182 * X ^ 11 + 129 * X ^ 12 + 107 * X ^ 13 + 168 * X ^ 14 + 191 * X ^ 15 + 210 * X ^ 16 + 69 * X ^ 17 + 25 * X ^ 18 + 27 * X ^ 19 + 165 * X ^ 20 + X ^ 21

private def fTerms : Terms :=
  [(0, 157), (1, 60), (2, 178), (3, 181), (4, 36), (5, 62), (6, 220), (7, 12), (8, 56), (9, 96), (10, 130), (11, 182), (12, 129), (13, 107), (14, 168), (15, 191), (16, 210), (17, 69), (18, 25), (19, 27), (20, 165), (21, 1)]

private theorem fValue : polyValue 239 fTerms = f := by
  simp [fTerms, f, add_assoc]

private noncomputable def basis2 : (ZMod 239)[X] :=
  X ^ 2

private def basis2Terms : Terms :=
  [(2, 1)]

private theorem basis2Value : polyValue 239 basis2Terms = basis2 := by
  simp [basis2Terms, basis2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis2 : (AdjoinRoot.mk f X) ^ 2 = AdjoinRoot.mk f basis2 := by
  change (AdjoinRoot.mk f X) ^ (1 + 1) = AdjoinRoot.mk f basis2
  rw [pow_add, pow_one]
  apply mul_residue f X X (polyValue 239 []) basis2
  have h : polyValue 239 (timesList [(1, 1)] [(1, 1)]) =
      polyValue 239 (timesList [] fTerms ++ basis2Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, poly_X, fValue, basis2Value] using h

private noncomputable def basis3 : (ZMod 239)[X] :=
  X ^ 3

private def basis3Terms : Terms :=
  [(3, 1)]

private theorem basis3Value : polyValue 239 basis3Terms = basis3 := by
  simp [basis3Terms, basis3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis3 : (AdjoinRoot.mk f X) ^ 3 = AdjoinRoot.mk f basis3 := by
  change (AdjoinRoot.mk f X) ^ (2 + 1) = AdjoinRoot.mk f basis3
  rw [pow_add, mk_basis2, pow_one]
  apply mul_residue f basis2 X (polyValue 239 []) basis3
  have h : polyValue 239 (timesList basis2Terms [(1, 1)]) =
      polyValue 239 (timesList [] fTerms ++ basis3Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis2Value, poly_X, fValue, basis3Value] using h

private noncomputable def basis6 : (ZMod 239)[X] :=
  X ^ 6

private def basis6Terms : Terms :=
  [(6, 1)]

private theorem basis6Value : polyValue 239 basis6Terms = basis6 := by
  simp [basis6Terms, basis6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis6 : (AdjoinRoot.mk f X) ^ 6 = AdjoinRoot.mk f basis6 := by
  change (AdjoinRoot.mk f X) ^ (3 + 3) = AdjoinRoot.mk f basis6
  rw [pow_add, mk_basis3]
  apply mul_residue f basis3 basis3 (polyValue 239 []) basis6
  have h : polyValue 239 (timesList basis3Terms basis3Terms) =
      polyValue 239 (timesList [] fTerms ++ basis6Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis3Value, fValue, basis6Value] using h

private noncomputable def basis7 : (ZMod 239)[X] :=
  X ^ 7

private def basis7Terms : Terms :=
  [(7, 1)]

private theorem basis7Value : polyValue 239 basis7Terms = basis7 := by
  simp [basis7Terms, basis7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis7 : (AdjoinRoot.mk f X) ^ 7 = AdjoinRoot.mk f basis7 := by
  change (AdjoinRoot.mk f X) ^ (6 + 1) = AdjoinRoot.mk f basis7
  rw [pow_add, mk_basis6, pow_one]
  apply mul_residue f basis6 X (polyValue 239 []) basis7
  have h : polyValue 239 (timesList basis6Terms [(1, 1)]) =
      polyValue 239 (timesList [] fTerms ++ basis7Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis6Value, poly_X, fValue, basis7Value] using h

private noncomputable def basis14 : (ZMod 239)[X] :=
  X ^ 14

private def basis14Terms : Terms :=
  [(14, 1)]

private theorem basis14Value : polyValue 239 basis14Terms = basis14 := by
  simp [basis14Terms, basis14]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis14 : (AdjoinRoot.mk f X) ^ 14 = AdjoinRoot.mk f basis14 := by
  change (AdjoinRoot.mk f X) ^ (7 + 7) = AdjoinRoot.mk f basis14
  rw [pow_add, mk_basis7]
  apply mul_residue f basis7 basis7 (polyValue 239 []) basis14
  have h : polyValue 239 (timesList basis7Terms basis7Terms) =
      polyValue 239 (timesList [] fTerms ++ basis14Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis7Value, fValue, basis14Value] using h

private noncomputable def basis28 : (ZMod 239)[X] :=
  9 + 65 * X + 82 * X ^ 2 + 177 * X ^ 3 + 67 * X ^ 4 + 112 * X ^ 5 + 44 * X ^ 6 + 204 * X ^ 7 + 177 * X ^ 8 + 231 * X ^ 9 + 93 * X ^ 10 + 228 * X ^ 11 + 223 * X ^ 12 + 42 * X ^ 13 + 190 * X ^ 14 + 187 * X ^ 15 + 96 * X ^ 16 + 107 * X ^ 17 + 9 * X ^ 18 + 49 * X ^ 19 + 51 * X ^ 20

private def basis28Terms : Terms :=
  [(0, 9), (1, 65), (2, 82), (3, 177), (4, 67), (5, 112), (6, 44), (7, 204), (8, 177), (9, 231), (10, 93), (11, 228), (12, 223), (13, 42), (14, 190), (15, 187), (16, 96), (17, 107), (18, 9), (19, 49), (20, 51)]

private theorem basis28Value : polyValue 239 basis28Terms = basis28 := by
  simp [basis28Terms, basis28, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis28 : (AdjoinRoot.mk f X) ^ 28 = AdjoinRoot.mk f basis28 := by
  change (AdjoinRoot.mk f X) ^ (14 + 14) = AdjoinRoot.mk f basis28
  rw [pow_add, mk_basis14]
  apply mul_residue f basis14 basis14 (polyValue 239 [(0, 38), (1, 49), (2, 131), (3, 58), (4, 161), (5, 191), (6, 74), (7, 1)]) basis28
  have h : polyValue 239 (timesList basis14Terms basis14Terms) =
      polyValue 239 (timesList [(0, 38), (1, 49), (2, 131), (3, 58), (4, 161), (5, 191), (6, 74), (7, 1)] fTerms ++ basis28Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis14Value, fValue, basis28Value] using h

private noncomputable def basis29 : (ZMod 239)[X] :=
  119 + 56 * X + 69 * X ^ 2 + 172 * X ^ 3 + 14 * X ^ 4 + 12 * X ^ 5 + 125 * X ^ 6 + 149 * X ^ 7 + 216 * X ^ 8 + 61 * X ^ 9 + 54 * X ^ 10 + 132 * X ^ 11 + 102 * X ^ 12 + 24 * X ^ 13 + 78 * X ^ 14 + 9 * X ^ 15 + 232 * X ^ 16 + 162 * X ^ 17 + 27 * X ^ 18 + 66 * X ^ 19 + 238 * X ^ 20

private def basis29Terms : Terms :=
  [(0, 119), (1, 56), (2, 69), (3, 172), (4, 14), (5, 12), (6, 125), (7, 149), (8, 216), (9, 61), (10, 54), (11, 132), (12, 102), (13, 24), (14, 78), (15, 9), (16, 232), (17, 162), (18, 27), (19, 66), (20, 238)]

private theorem basis29Value : polyValue 239 basis29Terms = basis29 := by
  simp [basis29Terms, basis29, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis29 : (AdjoinRoot.mk f X) ^ 29 = AdjoinRoot.mk f basis29 := by
  change (AdjoinRoot.mk f X) ^ (28 + 1) = AdjoinRoot.mk f basis29
  rw [pow_add, mk_basis28, pow_one]
  apply mul_residue f basis28 X (polyValue 239 [(0, 51)]) basis29
  have h : polyValue 239 (timesList basis28Terms [(1, 1)]) =
      polyValue 239 (timesList [(0, 51)] fTerms ++ basis29Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis28Value, poly_X, fValue, basis29Value] using h

private noncomputable def basis58 : (ZMod 239)[X] :=
  113 + 16 * X + 41 * X ^ 2 + 20 * X ^ 3 + 146 * X ^ 4 + 137 * X ^ 5 + 226 * X ^ 6 + 152 * X ^ 7 + 104 * X ^ 8 + 124 * X ^ 9 + 191 * X ^ 10 + 186 * X ^ 11 + 64 * X ^ 12 + 70 * X ^ 13 + 9 * X ^ 14 + 46 * X ^ 15 + 15 * X ^ 16 + 110 * X ^ 17 + 189 * X ^ 18 + 26 * X ^ 19 + 64 * X ^ 20

private def basis58Terms : Terms :=
  [(0, 113), (1, 16), (2, 41), (3, 20), (4, 146), (5, 137), (6, 226), (7, 152), (8, 104), (9, 124), (10, 191), (11, 186), (12, 64), (13, 70), (14, 9), (15, 46), (16, 15), (17, 110), (18, 189), (19, 26), (20, 64)]

private theorem basis58Value : polyValue 239 basis58Terms = basis58 := by
  simp [basis58Terms, basis58, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis58 : (AdjoinRoot.mk f X) ^ 58 = AdjoinRoot.mk f basis58 := by
  change (AdjoinRoot.mk f X) ^ (29 + 29) = AdjoinRoot.mk f basis58
  rw [pow_add, mk_basis29]
  apply mul_residue f basis29 basis29 (polyValue 239 [(0, 91), (1, 15), (2, 90), (3, 152), (4, 7), (5, 212), (6, 110), (7, 3), (8, 227), (9, 134), (10, 161), (11, 212), (12, 227), (13, 238), (14, 120), (15, 20), (16, 177), (17, 222), (18, 181), (19, 1)]) basis58
  have h : polyValue 239 (timesList basis29Terms basis29Terms) =
      polyValue 239 (timesList [(0, 91), (1, 15), (2, 90), (3, 152), (4, 7), (5, 212), (6, 110), (7, 3), (8, 227), (9, 134), (10, 161), (11, 212), (12, 227), (13, 238), (14, 120), (15, 20), (16, 177), (17, 222), (18, 181), (19, 1)] fTerms ++ basis58Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis29Value, fValue, basis58Value] using h

private noncomputable def basis59 : (ZMod 239)[X] :=
  229 + 97 * X + 96 * X ^ 2 + 168 * X ^ 3 + 106 * X ^ 4 + 2 * X ^ 5 + 158 * X ^ 6 + 175 * X ^ 7 + 153 * X ^ 8 + 174 * X ^ 9 + 169 * X ^ 10 + 15 * X ^ 11 + 56 * X ^ 12 + 147 * X ^ 13 + 73 * X ^ 14 + 213 * X ^ 15 + 229 * X ^ 16 + 140 * X ^ 17 + 183 * X ^ 18 + 134 * X ^ 19 + 221 * X ^ 20

private def basis59Terms : Terms :=
  [(0, 229), (1, 97), (2, 96), (3, 168), (4, 106), (5, 2), (6, 158), (7, 175), (8, 153), (9, 174), (10, 169), (11, 15), (12, 56), (13, 147), (14, 73), (15, 213), (16, 229), (17, 140), (18, 183), (19, 134), (20, 221)]

private theorem basis59Value : polyValue 239 basis59Terms = basis59 := by
  simp [basis59Terms, basis59, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis59 : (AdjoinRoot.mk f X) ^ 59 = AdjoinRoot.mk f basis59 := by
  change (AdjoinRoot.mk f X) ^ (58 + 1) = AdjoinRoot.mk f basis59
  rw [pow_add, mk_basis58, pow_one]
  apply mul_residue f basis58 X (polyValue 239 [(0, 64)]) basis59
  have h : polyValue 239 (timesList basis58Terms [(1, 1)]) =
      polyValue 239 (timesList [(0, 64)] fTerms ++ basis59Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis58Value, poly_X, fValue, basis59Value] using h

private noncomputable def basis118 : (ZMod 239)[X] :=
  74 + 11 * X + 40 * X ^ 2 + 199 * X ^ 3 + 15 * X ^ 4 + 98 * X ^ 5 + 151 * X ^ 6 + 99 * X ^ 7 + 165 * X ^ 8 + 11 * X ^ 9 + 10 * X ^ 10 + 174 * X ^ 11 + 168 * X ^ 12 + 75 * X ^ 13 + 144 * X ^ 14 + 228 * X ^ 15 + 57 * X ^ 16 + 78 * X ^ 17 + 96 * X ^ 18 + 123 * X ^ 19 + X ^ 20

private def basis118Terms : Terms :=
  [(0, 74), (1, 11), (2, 40), (3, 199), (4, 15), (5, 98), (6, 151), (7, 99), (8, 165), (9, 11), (10, 10), (11, 174), (12, 168), (13, 75), (14, 144), (15, 228), (16, 57), (17, 78), (18, 96), (19, 123), (20, 1)]

private theorem basis118Value : polyValue 239 basis118Terms = basis118 := by
  simp [basis118Terms, basis118, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis118 : (AdjoinRoot.mk f X) ^ 118 = AdjoinRoot.mk f basis118 := by
  change (AdjoinRoot.mk f X) ^ (59 + 59) = AdjoinRoot.mk f basis118
  rw [pow_add, mk_basis59]
  apply mul_residue f basis59 basis59 (polyValue 239 [(0, 23), (1, 96), (2, 143), (3, 46), (4, 91), (5, 7), (6, 99), (7, 107), (8, 41), (9, 14), (10, 202), (12, 30), (13, 18), (14, 201), (15, 38), (16, 3), (17, 208), (18, 32), (19, 85)]) basis118
  have h : polyValue 239 (timesList basis59Terms basis59Terms) =
      polyValue 239 (timesList [(0, 23), (1, 96), (2, 143), (3, 46), (4, 91), (5, 7), (6, 99), (7, 107), (8, 41), (9, 14), (10, 202), (12, 30), (13, 18), (14, 201), (15, 38), (16, 3), (17, 208), (18, 32), (19, 85)] fTerms ++ basis118Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis59Value, fValue, basis118Value] using h

private noncomputable def basis119 : (ZMod 239)[X] :=
  82 + 14 * X + 72 * X ^ 2 + 98 * X ^ 3 + 163 * X ^ 4 + 192 * X ^ 5 + 117 * X ^ 6 + 139 * X ^ 7 + 43 * X ^ 8 + 69 * X ^ 9 + 120 * X ^ 10 + 67 * X ^ 11 + 45 * X ^ 12 + 61 * X ^ 13 + 146 * X ^ 14 + 192 * X ^ 15 + 18 * X ^ 16 + 227 * X ^ 17 + 53 * X ^ 18 + 69 * X ^ 19 + 197 * X ^ 20

private def basis119Terms : Terms :=
  [(0, 82), (1, 14), (2, 72), (3, 98), (4, 163), (5, 192), (6, 117), (7, 139), (8, 43), (9, 69), (10, 120), (11, 67), (12, 45), (13, 61), (14, 146), (15, 192), (16, 18), (17, 227), (18, 53), (19, 69), (20, 197)]

private theorem basis119Value : polyValue 239 basis119Terms = basis119 := by
  simp [basis119Terms, basis119, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis119 : (AdjoinRoot.mk f X) ^ 119 = AdjoinRoot.mk f basis119 := by
  change (AdjoinRoot.mk f X) ^ (118 + 1) = AdjoinRoot.mk f basis119
  rw [pow_add, mk_basis118, pow_one]
  apply mul_residue f basis118 X (polyValue 239 [(0, 1)]) basis119
  have h : polyValue 239 (timesList basis118Terms [(1, 1)]) =
      polyValue 239 (timesList [(0, 1)] fTerms ++ basis119Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis118Value, poly_X, fValue, basis119Value] using h

private noncomputable def basis238 : (ZMod 239)[X] :=
  28 + 81 * X + 158 * X ^ 2 + 69 * X ^ 3 + 127 * X ^ 4 + 232 * X ^ 5 + 174 * X ^ 6 + 143 * X ^ 7 + 229 * X ^ 8 + 178 * X ^ 9 + 54 * X ^ 10 + 33 * X ^ 11 + 47 * X ^ 12 + 165 * X ^ 13 + 203 * X ^ 14 + 117 * X ^ 15 + 118 * X ^ 16 + 140 * X ^ 17 + 197 * X ^ 18 + 155 * X ^ 19 + 172 * X ^ 20

private def basis238Terms : Terms :=
  [(0, 28), (1, 81), (2, 158), (3, 69), (4, 127), (5, 232), (6, 174), (7, 143), (8, 229), (9, 178), (10, 54), (11, 33), (12, 47), (13, 165), (14, 203), (15, 117), (16, 118), (17, 140), (18, 197), (19, 155), (20, 172)]

private theorem basis238Value : polyValue 239 basis238Terms = basis238 := by
  simp [basis238Terms, basis238, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis238 : (AdjoinRoot.mk f X) ^ 238 = AdjoinRoot.mk f basis238 := by
  change (AdjoinRoot.mk f X) ^ (119 + 119) = AdjoinRoot.mk f basis238
  rw [pow_add, mk_basis119]
  apply mul_residue f basis119 basis119 (polyValue 239 [(0, 169), (1, 187), (2, 196), (3, 178), (4, 196), (5, 167), (6, 122), (7, 55), (8, 167), (9, 45), (10, 42), (11, 194), (12, 15), (13, 163), (14, 130), (15, 189), (16, 202), (17, 105), (18, 221), (19, 91)]) basis238
  have h : polyValue 239 (timesList basis119Terms basis119Terms) =
      polyValue 239 (timesList [(0, 169), (1, 187), (2, 196), (3, 178), (4, 196), (5, 167), (6, 122), (7, 55), (8, 167), (9, 45), (10, 42), (11, 194), (12, 15), (13, 163), (14, 130), (15, 189), (16, 202), (17, 105), (18, 221), (19, 91)] fTerms ++ basis238Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis119Value, fValue, basis238Value] using h

private noncomputable def r1 : (ZMod 239)[X] :=
  3 + 224 * X + 57 * X ^ 2 + 96 * X ^ 3 + 91 * X ^ 4 + 218 * X ^ 5 + 154 * X ^ 6 + 22 * X ^ 7 + 71 * X ^ 8 + 208 * X ^ 9 + 45 * X ^ 10 + 59 * X ^ 11 + 72 * X ^ 12 + 46 * X ^ 13 + 188 * X ^ 14 + 94 * X ^ 15 + 86 * X ^ 16 + 200 * X ^ 17 + 142 * X ^ 18 + 94 * X ^ 19 + 216 * X ^ 20

private def r1Terms : Terms :=
  [(0, 3), (1, 224), (2, 57), (3, 96), (4, 91), (5, 218), (6, 154), (7, 22), (8, 71), (9, 208), (10, 45), (11, 59), (12, 72), (13, 46), (14, 188), (15, 94), (16, 86), (17, 200), (18, 142), (19, 94), (20, 216)]

private theorem r1Value : polyValue 239 r1Terms = r1 := by
  simp [r1Terms, r1, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_r1 : (AdjoinRoot.mk f X) ^ 239 = AdjoinRoot.mk f r1 := by
  change (AdjoinRoot.mk f X) ^ (238 + 1) = AdjoinRoot.mk f r1
  rw [pow_add, mk_basis238, pow_one]
  apply mul_residue f basis238 X (polyValue 239 [(0, 172)]) r1
  have h : polyValue 239 (timesList basis238Terms [(1, 1)]) =
      polyValue 239 (timesList [(0, 172)] fTerms ++ r1Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basis238Value, poly_X, fValue, r1Value] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob1 : AdjoinRoot.mk f (X ^ (239 ^ 1)) = AdjoinRoot.mk f r1 := by
  simpa only [pow_one, map_pow] using mk_r1

private noncomputable def basisPow2 : (ZMod 239)[X] :=
  218 + 182 * X + 178 * X ^ 2 + 42 * X ^ 3 + 26 * X ^ 4 + 73 * X ^ 5 + 56 * X ^ 6 + 153 * X ^ 7 + 52 * X ^ 8 + 189 * X ^ 9 + 54 * X ^ 10 + 162 * X ^ 11 + 34 * X ^ 12 + 203 * X ^ 13 + 170 * X ^ 14 + 70 * X ^ 15 + 129 * X ^ 16 + 105 * X ^ 18 + 212 * X ^ 19 + 6 * X ^ 20

private def basisPow2Terms : Terms :=
  [(0, 218), (1, 182), (2, 178), (3, 42), (4, 26), (5, 73), (6, 56), (7, 153), (8, 52), (9, 189), (10, 54), (11, 162), (12, 34), (13, 203), (14, 170), (15, 70), (16, 129), (18, 105), (19, 212), (20, 6)]

private theorem basisPow2Value : polyValue 239 basisPow2Terms = basisPow2 := by
  simp [basisPow2Terms, basisPow2, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow2 : (AdjoinRoot.mk f r1) ^ 2 = AdjoinRoot.mk f basisPow2 := by
  rw [pow_two]
  apply mul_residue f r1 r1 (polyValue 239 [(0, 192), (1, 103), (2, 228), (3, 199), (4, 236), (5, 230), (6, 148), (7, 111), (8, 182), (9, 115), (10, 80), (11, 197), (12, 53), (13, 3), (14, 65), (15, 33), (16, 84), (17, 140), (18, 167), (19, 51)]) basisPow2
  have h : polyValue 239 (timesList r1Terms r1Terms) =
      polyValue 239 (timesList [(0, 192), (1, 103), (2, 228), (3, 199), (4, 236), (5, 230), (6, 148), (7, 111), (8, 182), (9, 115), (10, 80), (11, 197), (12, 53), (13, 3), (14, 65), (15, 33), (16, 84), (17, 140), (18, 167), (19, 51)] fTerms ++ basisPow2Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, r1Value, fValue, basisPow2Value] using h

private noncomputable def basisPow3 : (ZMod 239)[X] :=
  227 + 52 * X + 66 * X ^ 2 + 9 * X ^ 3 + 22 * X ^ 4 + 225 * X ^ 5 + 140 * X ^ 6 + 112 * X ^ 7 + 24 * X ^ 8 + 50 * X ^ 9 + 134 * X ^ 10 + 84 * X ^ 11 + 11 * X ^ 12 + 107 * X ^ 13 + 73 * X ^ 14 + 224 * X ^ 15 + 190 * X ^ 16 + 226 * X ^ 17 + 3 * X ^ 18 + 214 * X ^ 19 + 73 * X ^ 20

private def basisPow3Terms : Terms :=
  [(0, 227), (1, 52), (2, 66), (3, 9), (4, 22), (5, 225), (6, 140), (7, 112), (8, 24), (9, 50), (10, 134), (11, 84), (12, 11), (13, 107), (14, 73), (15, 224), (16, 190), (17, 226), (18, 3), (19, 214), (20, 73)]

private theorem basisPow3Value : polyValue 239 basisPow3Terms = basisPow3 := by
  simp [basisPow3Terms, basisPow3, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow3 : (AdjoinRoot.mk f r1) ^ 3 = AdjoinRoot.mk f basisPow3 := by
  change (AdjoinRoot.mk f r1) ^ (2 + 1) = AdjoinRoot.mk f basisPow3
  rw [pow_add, pow_one, mk_basisPow2]
  apply mul_residue f basisPow2 r1 (polyValue 239 [(0, 56), (1, 69), (2, 188), (3, 209), (4, 70), (5, 54), (6, 90), (7, 26), (8, 151), (9, 25), (10, 190), (11, 170), (12, 169), (13, 55), (14, 53), (15, 90), (16, 133), (17, 110), (18, 55), (19, 101)]) basisPow3
  have h : polyValue 239 (timesList basisPow2Terms r1Terms) =
      polyValue 239 (timesList [(0, 56), (1, 69), (2, 188), (3, 209), (4, 70), (5, 54), (6, 90), (7, 26), (8, 151), (9, 25), (10, 190), (11, 170), (12, 169), (13, 55), (14, 53), (15, 90), (16, 133), (17, 110), (18, 55), (19, 101)] fTerms ++ basisPow3Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow2Value, r1Value, fValue, basisPow3Value] using h

private noncomputable def basisPow4 : (ZMod 239)[X] :=
  41 + 134 * X + 26 * X ^ 2 + 225 * X ^ 3 + 60 * X ^ 4 + 91 * X ^ 5 + 221 * X ^ 6 + 130 * X ^ 7 + 92 * X ^ 8 + 172 * X ^ 9 + 175 * X ^ 10 + 75 * X ^ 11 + 149 * X ^ 12 + 5 * X ^ 13 + 196 * X ^ 14 + 214 * X ^ 15 + 101 * X ^ 16 + 90 * X ^ 17 + 104 * X ^ 18 + 224 * X ^ 19 + 198 * X ^ 20

private def basisPow4Terms : Terms :=
  [(0, 41), (1, 134), (2, 26), (3, 225), (4, 60), (5, 91), (6, 221), (7, 130), (8, 92), (9, 172), (10, 175), (11, 75), (12, 149), (13, 5), (14, 196), (15, 214), (16, 101), (17, 90), (18, 104), (19, 224), (20, 198)]

private theorem basisPow4Value : polyValue 239 basisPow4Terms = basisPow4 := by
  simp [basisPow4Terms, basisPow4, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow4 : (AdjoinRoot.mk f r1) ^ 4 = AdjoinRoot.mk f basisPow4 := by
  change (AdjoinRoot.mk f r1) ^ (3 + 1) = AdjoinRoot.mk f basisPow4
  rw [pow_add, pow_one, mk_basisPow3]
  apply mul_residue f basisPow3 r1 (polyValue 239 [(0, 33), (1, 45), (2, 97), (3, 196), (4, 32), (5, 24), (6, 159), (7, 190), (8, 94), (9, 194), (10, 85), (11, 125), (12, 222), (13, 58), (14, 203), (15, 76), (16, 138), (17, 30), (18, 62), (19, 233)]) basisPow4
  have h : polyValue 239 (timesList basisPow3Terms r1Terms) =
      polyValue 239 (timesList [(0, 33), (1, 45), (2, 97), (3, 196), (4, 32), (5, 24), (6, 159), (7, 190), (8, 94), (9, 194), (10, 85), (11, 125), (12, 222), (13, 58), (14, 203), (15, 76), (16, 138), (17, 30), (18, 62), (19, 233)] fTerms ++ basisPow4Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow3Value, r1Value, fValue, basisPow4Value] using h

private noncomputable def basisPow5 : (ZMod 239)[X] :=
  7 + 127 * X + 138 * X ^ 2 + 8 * X ^ 3 + 25 * X ^ 4 + 237 * X ^ 5 + 17 * X ^ 6 + 125 * X ^ 7 + 218 * X ^ 8 + 44 * X ^ 9 + 170 * X ^ 10 + 193 * X ^ 11 + 193 * X ^ 12 + 206 * X ^ 13 + 219 * X ^ 14 + 180 * X ^ 15 + 183 * X ^ 16 + 3 * X ^ 17 + 165 * X ^ 18 + 65 * X ^ 19 + 90 * X ^ 20

private def basisPow5Terms : Terms :=
  [(0, 7), (1, 127), (2, 138), (3, 8), (4, 25), (5, 237), (6, 17), (7, 125), (8, 218), (9, 44), (10, 170), (11, 193), (12, 193), (13, 206), (14, 219), (15, 180), (16, 183), (17, 3), (18, 165), (19, 65), (20, 90)]

private theorem basisPow5Value : polyValue 239 basisPow5Terms = basisPow5 := by
  simp [basisPow5Terms, basisPow5, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow5 : (AdjoinRoot.mk f r1) ^ 5 = AdjoinRoot.mk f basisPow5 := by
  change (AdjoinRoot.mk f r1) ^ (4 + 1) = AdjoinRoot.mk f basisPow5
  rw [pow_add, pow_one, mk_basisPow4]
  apply mul_residue f basisPow4 r1 (polyValue 239 [(0, 121), (1, 116), (2, 149), (3, 87), (4, 40), (5, 133), (6, 78), (7, 102), (8, 136), (9, 40), (10, 195), (11, 143), (12, 33), (13, 226), (14, 92), (15, 145), (16, 44), (17, 209), (18, 70), (19, 226)]) basisPow5
  have h : polyValue 239 (timesList basisPow4Terms r1Terms) =
      polyValue 239 (timesList [(0, 121), (1, 116), (2, 149), (3, 87), (4, 40), (5, 133), (6, 78), (7, 102), (8, 136), (9, 40), (10, 195), (11, 143), (12, 33), (13, 226), (14, 92), (15, 145), (16, 44), (17, 209), (18, 70), (19, 226)] fTerms ++ basisPow5Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow4Value, r1Value, fValue, basisPow5Value] using h

private noncomputable def basisPow6 : (ZMod 239)[X] :=
  42 + 229 * X + 147 * X ^ 2 + 179 * X ^ 3 + 196 * X ^ 4 + 156 * X ^ 5 + 20 * X ^ 6 + 67 * X ^ 7 + 107 * X ^ 8 + 72 * X ^ 9 + 212 * X ^ 10 + 144 * X ^ 11 + 19 * X ^ 12 + 130 * X ^ 13 + 141 * X ^ 14 + 159 * X ^ 15 + 2 * X ^ 16 + 159 * X ^ 17 + 219 * X ^ 18 + 34 * X ^ 19 + 143 * X ^ 20

private def basisPow6Terms : Terms :=
  [(0, 42), (1, 229), (2, 147), (3, 179), (4, 196), (5, 156), (6, 20), (7, 67), (8, 107), (9, 72), (10, 212), (11, 144), (12, 19), (13, 130), (14, 141), (15, 159), (16, 2), (17, 159), (18, 219), (19, 34), (20, 143)]

private theorem basisPow6Value : polyValue 239 basisPow6Terms = basisPow6 := by
  simp [basisPow6Terms, basisPow6, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow6 : (AdjoinRoot.mk f r1) ^ 6 = AdjoinRoot.mk f basisPow6 := by
  change (AdjoinRoot.mk f r1) ^ (5 + 1) = AdjoinRoot.mk f basisPow6
  rw [pow_add, pow_one, mk_basisPow5]
  apply mul_residue f basisPow5 r1 (polyValue 239 [(0, 9), (1, 143), (2, 183), (3, 48), (4, 179), (5, 135), (6, 18), (7, 228), (8, 154), (9, 147), (10, 4), (11, 68), (12, 223), (13, 182), (14, 194), (15, 60), (16, 10), (17, 100), (18, 53), (19, 81)]) basisPow6
  have h : polyValue 239 (timesList basisPow5Terms r1Terms) =
      polyValue 239 (timesList [(0, 9), (1, 143), (2, 183), (3, 48), (4, 179), (5, 135), (6, 18), (7, 228), (8, 154), (9, 147), (10, 4), (11, 68), (12, 223), (13, 182), (14, 194), (15, 60), (16, 10), (17, 100), (18, 53), (19, 81)] fTerms ++ basisPow6Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow5Value, r1Value, fValue, basisPow6Value] using h

private noncomputable def basisPow7 : (ZMod 239)[X] :=
  92 + 44 * X + 31 * X ^ 2 + 152 * X ^ 3 + 90 * X ^ 4 + 102 * X ^ 5 + 173 * X ^ 6 + 171 * X ^ 7 + 27 * X ^ 8 + 121 * X ^ 9 + X ^ 10 + 37 * X ^ 11 + 19 * X ^ 12 + 178 * X ^ 13 + 83 * X ^ 14 + 109 * X ^ 15 + 46 * X ^ 16 + 72 * X ^ 17 + 231 * X ^ 18 + 197 * X ^ 19 + 99 * X ^ 20

private def basisPow7Terms : Terms :=
  [(0, 92), (1, 44), (2, 31), (3, 152), (4, 90), (5, 102), (6, 173), (7, 171), (8, 27), (9, 121), (10, 1), (11, 37), (12, 19), (13, 178), (14, 83), (15, 109), (16, 46), (17, 72), (18, 231), (19, 197), (20, 99)]

private theorem basisPow7Value : polyValue 239 basisPow7Terms = basisPow7 := by
  simp [basisPow7Terms, basisPow7, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow7 : (AdjoinRoot.mk f r1) ^ 7 = AdjoinRoot.mk f basisPow7 := by
  change (AdjoinRoot.mk f r1) ^ (6 + 1) = AdjoinRoot.mk f basisPow7
  rw [pow_add, pow_one, mk_basisPow6]
  apply mul_residue f basisPow6 r1 (polyValue 239 [(0, 122), (1, 127), (2, 176), (3, 30), (4, 234), (5, 2), (6, 201), (7, 195), (8, 89), (9, 139), (10, 73), (11, 238), (12, 44), (13, 236), (14, 170), (15, 177), (16, 167), (17, 154), (18, 148), (19, 57)]) basisPow7
  have h : polyValue 239 (timesList basisPow6Terms r1Terms) =
      polyValue 239 (timesList [(0, 122), (1, 127), (2, 176), (3, 30), (4, 234), (5, 2), (6, 201), (7, 195), (8, 89), (9, 139), (10, 73), (11, 238), (12, 44), (13, 236), (14, 170), (15, 177), (16, 167), (17, 154), (18, 148), (19, 57)] fTerms ++ basisPow7Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow6Value, r1Value, fValue, basisPow7Value] using h

private noncomputable def basisPow8 : (ZMod 239)[X] :=
  189 + 96 * X + 7 * X ^ 2 + 182 * X ^ 3 + 36 * X ^ 4 + 83 * X ^ 5 + 150 * X ^ 6 + 212 * X ^ 7 + 48 * X ^ 8 + 76 * X ^ 9 + 68 * X ^ 10 + 144 * X ^ 11 + 218 * X ^ 12 + 108 * X ^ 13 + 171 * X ^ 14 + 170 * X ^ 15 + 218 * X ^ 16 + 229 * X ^ 17 + 182 * X ^ 18 + 93 * X ^ 19 + 125 * X ^ 20

private def basisPow8Terms : Terms :=
  [(0, 189), (1, 96), (2, 7), (3, 182), (4, 36), (5, 83), (6, 150), (7, 212), (8, 48), (9, 76), (10, 68), (11, 144), (12, 218), (13, 108), (14, 171), (15, 170), (16, 218), (17, 229), (18, 182), (19, 93), (20, 125)]

private theorem basisPow8Value : polyValue 239 basisPow8Terms = basisPow8 := by
  simp [basisPow8Terms, basisPow8, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow8 : (AdjoinRoot.mk f r1) ^ 8 = AdjoinRoot.mk f basisPow8 := by
  change (AdjoinRoot.mk f r1) ^ (7 + 1) = AdjoinRoot.mk f basisPow8
  rw [pow_add, pow_one, mk_basisPow7]
  apply mul_residue f basisPow7 r1 (polyValue 239 [(0, 31), (1, 144), (2, 174), (3, 180), (4, 99), (5, 78), (6, 224), (7, 49), (8, 92), (9, 168), (10, 182), (11, 225), (12, 76), (13, 25), (14, 9), (15, 151), (16, 49), (17, 198), (18, 231), (19, 113)]) basisPow8
  have h : polyValue 239 (timesList basisPow7Terms r1Terms) =
      polyValue 239 (timesList [(0, 31), (1, 144), (2, 174), (3, 180), (4, 99), (5, 78), (6, 224), (7, 49), (8, 92), (9, 168), (10, 182), (11, 225), (12, 76), (13, 25), (14, 9), (15, 151), (16, 49), (17, 198), (18, 231), (19, 113)] fTerms ++ basisPow8Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow7Value, r1Value, fValue, basisPow8Value] using h

private noncomputable def basisPow9 : (ZMod 239)[X] :=
  20 + 19 * X + 41 * X ^ 2 + 217 * X ^ 3 + 37 * X ^ 4 + 172 * X ^ 5 + 206 * X ^ 6 + 99 * X ^ 7 + 89 * X ^ 8 + 19 * X ^ 9 + 171 * X ^ 10 + 194 * X ^ 11 + 200 * X ^ 12 + 138 * X ^ 13 + 107 * X ^ 14 + 109 * X ^ 15 + 86 * X ^ 16 + 142 * X ^ 17 + 113 * X ^ 18 + 22 * X ^ 19 + 133 * X ^ 20

private def basisPow9Terms : Terms :=
  [(0, 20), (1, 19), (2, 41), (3, 217), (4, 37), (5, 172), (6, 206), (7, 99), (8, 89), (9, 19), (10, 171), (11, 194), (12, 200), (13, 138), (14, 107), (15, 109), (16, 86), (17, 142), (18, 113), (19, 22), (20, 133)]

private theorem basisPow9Value : polyValue 239 basisPow9Terms = basisPow9 := by
  simp [basisPow9Terms, basisPow9, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow9 : (AdjoinRoot.mk f r1) ^ 9 = AdjoinRoot.mk f basisPow9 := by
  change (AdjoinRoot.mk f r1) ^ (8 + 1) = AdjoinRoot.mk f basisPow9
  rw [pow_add, pow_one, mk_basisPow8]
  apply mul_residue f basisPow8 r1 (polyValue 239 [(0, 107), (1, 232), (2, 99), (3, 163), (4, 7), (5, 28), (6, 78), (7, 192), (8, 45), (9, 5), (10, 80), (11, 45), (12, 94), (13, 85), (14, 168), (15, 129), (16, 216), (17, 126), (18, 11), (19, 232)]) basisPow9
  have h : polyValue 239 (timesList basisPow8Terms r1Terms) =
      polyValue 239 (timesList [(0, 107), (1, 232), (2, 99), (3, 163), (4, 7), (5, 28), (6, 78), (7, 192), (8, 45), (9, 5), (10, 80), (11, 45), (12, 94), (13, 85), (14, 168), (15, 129), (16, 216), (17, 126), (18, 11), (19, 232)] fTerms ++ basisPow9Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow8Value, r1Value, fValue, basisPow9Value] using h

private noncomputable def basisPow10 : (ZMod 239)[X] :=
  54 + 228 * X + 233 * X ^ 2 + 210 * X ^ 3 + 76 * X ^ 4 + 83 * X ^ 5 + 56 * X ^ 6 + 213 * X ^ 7 + 38 * X ^ 8 + 68 * X ^ 9 + 22 * X ^ 10 + 156 * X ^ 11 + 214 * X ^ 12 + 122 * X ^ 13 + 105 * X ^ 14 + 29 * X ^ 15 + 72 * X ^ 16 + 232 * X ^ 17 + 118 * X ^ 18 + 131 * X ^ 19 + 52 * X ^ 20

private def basisPow10Terms : Terms :=
  [(0, 54), (1, 228), (2, 233), (3, 210), (4, 76), (5, 83), (6, 56), (7, 213), (8, 38), (9, 68), (10, 22), (11, 156), (12, 214), (13, 122), (14, 105), (15, 29), (16, 72), (17, 232), (18, 118), (19, 131), (20, 52)]

private theorem basisPow10Value : polyValue 239 basisPow10Terms = basisPow10 := by
  simp [basisPow10Terms, basisPow10, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow10 : (AdjoinRoot.mk f r1) ^ 10 = AdjoinRoot.mk f basisPow10 := by
  change (AdjoinRoot.mk f r1) ^ (9 + 1) = AdjoinRoot.mk f basisPow10
  rw [pow_add, pow_one, mk_basisPow9]
  apply mul_residue f basisPow9 r1 (polyValue 239 [(0, 134), (1, 165), (2, 79), (3, 208), (4, 66), (5, 212), (6, 25), (7, 18), (8, 58), (9, 129), (10, 4), (11, 181), (12, 59), (13, 154), (14, 12), (15, 22), (16, 91), (17, 96), (18, 13), (19, 48)]) basisPow10
  have h : polyValue 239 (timesList basisPow9Terms r1Terms) =
      polyValue 239 (timesList [(0, 134), (1, 165), (2, 79), (3, 208), (4, 66), (5, 212), (6, 25), (7, 18), (8, 58), (9, 129), (10, 4), (11, 181), (12, 59), (13, 154), (14, 12), (15, 22), (16, 91), (17, 96), (18, 13), (19, 48)] fTerms ++ basisPow10Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow9Value, r1Value, fValue, basisPow10Value] using h

private noncomputable def basisPow11 : (ZMod 239)[X] :=
  233 + 38 * X + 215 * X ^ 2 + 23 * X ^ 3 + 165 * X ^ 4 + 175 * X ^ 6 + 121 * X ^ 7 + 134 * X ^ 8 + 163 * X ^ 9 + 205 * X ^ 10 + 93 * X ^ 11 + 50 * X ^ 12 + 200 * X ^ 13 + 192 * X ^ 14 + 197 * X ^ 15 + 171 * X ^ 16 + 114 * X ^ 17 + 55 * X ^ 18 + 162 * X ^ 19 + 110 * X ^ 20

private def basisPow11Terms : Terms :=
  [(0, 233), (1, 38), (2, 215), (3, 23), (4, 165), (6, 175), (7, 121), (8, 134), (9, 163), (10, 205), (11, 93), (12, 50), (13, 200), (14, 192), (15, 197), (16, 171), (17, 114), (18, 55), (19, 162), (20, 110)]

private theorem basisPow11Value : polyValue 239 basisPow11Terms = basisPow11 := by
  simp [basisPow11Terms, basisPow11, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow11 : (AdjoinRoot.mk f r1) ^ 11 = AdjoinRoot.mk f basisPow11 := by
  change (AdjoinRoot.mk f r1) ^ (10 + 1) = AdjoinRoot.mk f basisPow11
  rw [pow_add, pow_one, mk_basisPow10]
  apply mul_residue f basisPow10 r1 (polyValue 239 [(0, 167), (1, 165), (2, 21), (3, 203), (4, 26), (5, 46), (6, 98), (7, 188), (8, 217), (9, 22), (10, 115), (11, 50), (12, 88), (13, 27), (14, 226), (15, 113), (16, 199), (17, 193), (18, 128), (19, 238)]) basisPow11
  have h : polyValue 239 (timesList basisPow10Terms r1Terms) =
      polyValue 239 (timesList [(0, 167), (1, 165), (2, 21), (3, 203), (4, 26), (5, 46), (6, 98), (7, 188), (8, 217), (9, 22), (10, 115), (11, 50), (12, 88), (13, 27), (14, 226), (15, 113), (16, 199), (17, 193), (18, 128), (19, 238)] fTerms ++ basisPow11Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow10Value, r1Value, fValue, basisPow11Value] using h

private noncomputable def basisPow12 : (ZMod 239)[X] :=
  27 + 21 * X + 196 * X ^ 2 + 33 * X ^ 4 + 210 * X ^ 5 + 53 * X ^ 6 + 175 * X ^ 7 + 157 * X ^ 8 + 223 * X ^ 9 + 228 * X ^ 10 + 188 * X ^ 11 + 16 * X ^ 12 + 238 * X ^ 13 + 194 * X ^ 14 + 55 * X ^ 15 + 110 * X ^ 16 + 69 * X ^ 17 + 55 * X ^ 18 + 117 * X ^ 19 + 70 * X ^ 20

private def basisPow12Terms : Terms :=
  [(0, 27), (1, 21), (2, 196), (4, 33), (5, 210), (6, 53), (7, 175), (8, 157), (9, 223), (10, 228), (11, 188), (12, 16), (13, 238), (14, 194), (15, 55), (16, 110), (17, 69), (18, 55), (19, 117), (20, 70)]

private theorem basisPow12Value : polyValue 239 basisPow12Terms = basisPow12 := by
  simp [basisPow12Terms, basisPow12, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow12 : (AdjoinRoot.mk f r1) ^ 12 = AdjoinRoot.mk f basisPow12 := by
  change (AdjoinRoot.mk f r1) ^ (11 + 1) = AdjoinRoot.mk f basisPow12
  rw [pow_add, pow_one, mk_basisPow11]
  apply mul_residue f basisPow11 r1 (polyValue 239 [(0, 190), (1, 198), (2, 152), (3, 41), (4, 33), (5, 45), (6, 122), (7, 136), (8, 189), (9, 19), (10, 206), (11, 124), (12, 82), (13, 4), (14, 53), (15, 130), (16, 217), (17, 178), (18, 78), (19, 99)]) basisPow12
  have h : polyValue 239 (timesList basisPow11Terms r1Terms) =
      polyValue 239 (timesList [(0, 190), (1, 198), (2, 152), (3, 41), (4, 33), (5, 45), (6, 122), (7, 136), (8, 189), (9, 19), (10, 206), (11, 124), (12, 82), (13, 4), (14, 53), (15, 130), (16, 217), (17, 178), (18, 78), (19, 99)] fTerms ++ basisPow12Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow11Value, r1Value, fValue, basisPow12Value] using h

private noncomputable def basisPow13 : (ZMod 239)[X] :=
  206 + 179 * X + 136 * X ^ 3 + 44 * X ^ 4 + 235 * X ^ 5 + 186 * X ^ 6 + 104 * X ^ 7 + 237 * X ^ 8 + 28 * X ^ 9 + 167 * X ^ 10 + 221 * X ^ 11 + 88 * X ^ 12 + 198 * X ^ 13 + 40 * X ^ 14 + 41 * X ^ 15 + 173 * X ^ 16 + 216 * X ^ 17 + 181 * X ^ 18 + 119 * X ^ 19 + 9 * X ^ 20

private def basisPow13Terms : Terms :=
  [(0, 206), (1, 179), (3, 136), (4, 44), (5, 235), (6, 186), (7, 104), (8, 237), (9, 28), (10, 167), (11, 221), (12, 88), (13, 198), (14, 40), (15, 41), (16, 173), (17, 216), (18, 181), (19, 119), (20, 9)]

private theorem basisPow13Value : polyValue 239 basisPow13Terms = basisPow13 := by
  simp [basisPow13Terms, basisPow13, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow13 : (AdjoinRoot.mk f r1) ^ 13 = AdjoinRoot.mk f basisPow13 := by
  change (AdjoinRoot.mk f r1) ^ (12 + 1) = AdjoinRoot.mk f basisPow13
  rw [pow_add, pow_one, mk_basisPow12]
  apply mul_residue f basisPow12 r1 (polyValue 239 [(0, 156), (1, 1), (2, 224), (3, 219), (4, 4), (5, 147), (6, 25), (7, 41), (8, 203), (9, 101), (10, 10), (11, 141), (12, 180), (13, 147), (14, 140), (15, 127), (16, 165), (17, 188), (18, 186), (19, 63)]) basisPow13
  have h : polyValue 239 (timesList basisPow12Terms r1Terms) =
      polyValue 239 (timesList [(0, 156), (1, 1), (2, 224), (3, 219), (4, 4), (5, 147), (6, 25), (7, 41), (8, 203), (9, 101), (10, 10), (11, 141), (12, 180), (13, 147), (14, 140), (15, 127), (16, 165), (17, 188), (18, 186), (19, 63)] fTerms ++ basisPow13Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow12Value, r1Value, fValue, basisPow13Value] using h

private noncomputable def basisPow14 : (ZMod 239)[X] :=
  7 + 193 * X + 231 * X ^ 2 + 30 * X ^ 3 + 208 * X ^ 4 + 21 * X ^ 5 + 178 * X ^ 6 + 27 * X ^ 7 + 89 * X ^ 8 + 124 * X ^ 9 + 25 * X ^ 10 + 51 * X ^ 11 + 129 * X ^ 12 + 24 * X ^ 13 + 76 * X ^ 14 + 186 * X ^ 15 + 8 * X ^ 16 + 84 * X ^ 17 + 237 * X ^ 18 + 189 * X ^ 19 + 51 * X ^ 20

private def basisPow14Terms : Terms :=
  [(0, 7), (1, 193), (2, 231), (3, 30), (4, 208), (5, 21), (6, 178), (7, 27), (8, 89), (9, 124), (10, 25), (11, 51), (12, 129), (13, 24), (14, 76), (15, 186), (16, 8), (17, 84), (18, 237), (19, 189), (20, 51)]

private theorem basisPow14Value : polyValue 239 basisPow14Terms = basisPow14 := by
  simp [basisPow14Terms, basisPow14, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow14 : (AdjoinRoot.mk f r1) ^ 14 = AdjoinRoot.mk f basisPow14 := by
  change (AdjoinRoot.mk f r1) ^ (13 + 1) = AdjoinRoot.mk f basisPow14
  rw [pow_add, pow_one, mk_basisPow13]
  apply mul_residue f basisPow13 r1 (polyValue 239 [(0, 182), (1, 155), (2, 191), (3, 21), (4, 52), (5, 237), (6, 171), (7, 105), (8, 77), (9, 211), (10, 20), (11, 68), (12, 101), (13, 171), (14, 115), (15, 118), (16, 38), (17, 193), (18, 238), (19, 32)]) basisPow14
  have h : polyValue 239 (timesList basisPow13Terms r1Terms) =
      polyValue 239 (timesList [(0, 182), (1, 155), (2, 191), (3, 21), (4, 52), (5, 237), (6, 171), (7, 105), (8, 77), (9, 211), (10, 20), (11, 68), (12, 101), (13, 171), (14, 115), (15, 118), (16, 38), (17, 193), (18, 238), (19, 32)] fTerms ++ basisPow14Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow13Value, r1Value, fValue, basisPow14Value] using h

private noncomputable def basisPow15 : (ZMod 239)[X] :=
  154 + 202 * X + 180 * X ^ 2 + 20 * X ^ 3 + 84 * X ^ 4 + 235 * X ^ 6 + 182 * X ^ 7 + 201 * X ^ 8 + 216 * X ^ 9 + 15 * X ^ 10 + 29 * X ^ 11 + 117 * X ^ 12 + 44 * X ^ 13 + 168 * X ^ 14 + 32 * X ^ 15 + 178 * X ^ 16 + 140 * X ^ 17 + 197 * X ^ 18 + 8 * X ^ 19 + 19 * X ^ 20

private def basisPow15Terms : Terms :=
  [(0, 154), (1, 202), (2, 180), (3, 20), (4, 84), (6, 235), (7, 182), (8, 201), (9, 216), (10, 15), (11, 29), (12, 117), (13, 44), (14, 168), (15, 32), (16, 178), (17, 140), (18, 197), (19, 8), (20, 19)]

private theorem basisPow15Value : polyValue 239 basisPow15Terms = basisPow15 := by
  simp [basisPow15Terms, basisPow15, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow15 : (AdjoinRoot.mk f r1) ^ 15 = AdjoinRoot.mk f basisPow15 := by
  change (AdjoinRoot.mk f r1) ^ (14 + 1) = AdjoinRoot.mk f basisPow15
  rw [pow_add, pow_one, mk_basisPow14]
  apply mul_residue f basisPow14 r1 (polyValue 239 [(0, 57), (1, 120), (2, 192), (3, 79), (4, 31), (5, 157), (6, 43), (7, 219), (8, 150), (9, 66), (10, 192), (11, 192), (12, 168), (13, 143), (14, 72), (15, 170), (16, 108), (17, 194), (18, 163), (19, 22)]) basisPow15
  have h : polyValue 239 (timesList basisPow14Terms r1Terms) =
      polyValue 239 (timesList [(0, 57), (1, 120), (2, 192), (3, 79), (4, 31), (5, 157), (6, 43), (7, 219), (8, 150), (9, 66), (10, 192), (11, 192), (12, 168), (13, 143), (14, 72), (15, 170), (16, 108), (17, 194), (18, 163), (19, 22)] fTerms ++ basisPow15Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow14Value, r1Value, fValue, basisPow15Value] using h

private noncomputable def basisPow16 : (ZMod 239)[X] :=
  108 + 68 * X + 102 * X ^ 2 + 115 * X ^ 3 + 41 * X ^ 4 + 102 * X ^ 5 + 199 * X ^ 6 + 101 * X ^ 7 + 192 * X ^ 8 + 164 * X ^ 9 + 175 * X ^ 10 + 98 * X ^ 11 + 108 * X ^ 12 + 62 * X ^ 13 + 163 * X ^ 14 + 124 * X ^ 15 + 145 * X ^ 16 + 67 * X ^ 17 + 178 * X ^ 18 + 210 * X ^ 19 + 236 * X ^ 20

private def basisPow16Terms : Terms :=
  [(0, 108), (1, 68), (2, 102), (3, 115), (4, 41), (5, 102), (6, 199), (7, 101), (8, 192), (9, 164), (10, 175), (11, 98), (12, 108), (13, 62), (14, 163), (15, 124), (16, 145), (17, 67), (18, 178), (19, 210), (20, 236)]

private theorem basisPow16Value : polyValue 239 basisPow16Terms = basisPow16 := by
  simp [basisPow16Terms, basisPow16, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow16 : (AdjoinRoot.mk f r1) ^ 16 = AdjoinRoot.mk f basisPow16 := by
  change (AdjoinRoot.mk f r1) ^ (15 + 1) = AdjoinRoot.mk f basisPow16
  rw [pow_add, pow_one, mk_basisPow15]
  apply mul_residue f basisPow15 r1 (polyValue 239 [(0, 19), (1, 53), (2, 127), (3, 161), (4, 69), (5, 229), (6, 134), (7, 109), (8, 55), (9, 120), (10, 159), (11, 47), (12, 105), (13, 148), (14, 94), (15, 157), (16, 200), (17, 62), (18, 95), (19, 41)]) basisPow16
  have h : polyValue 239 (timesList basisPow15Terms r1Terms) =
      polyValue 239 (timesList [(0, 19), (1, 53), (2, 127), (3, 161), (4, 69), (5, 229), (6, 134), (7, 109), (8, 55), (9, 120), (10, 159), (11, 47), (12, 105), (13, 148), (14, 94), (15, 157), (16, 200), (17, 62), (18, 95), (19, 41)] fTerms ++ basisPow16Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow15Value, r1Value, fValue, basisPow16Value] using h

private noncomputable def basisPow17 : (ZMod 239)[X] :=
  192 + 236 * X + 100 * X ^ 2 + 106 * X ^ 3 + 41 * X ^ 4 + 39 * X ^ 5 + 221 * X ^ 6 + 112 * X ^ 7 + 184 * X ^ 8 + 162 * X ^ 9 + 208 * X ^ 10 + 228 * X ^ 11 + 66 * X ^ 12 + 83 * X ^ 13 + 133 * X ^ 14 + 148 * X ^ 15 + 191 * X ^ 16 + 180 * X ^ 17 + 71 * X ^ 18 + 155 * X ^ 19 + 208 * X ^ 20

private def basisPow17Terms : Terms :=
  [(0, 192), (1, 236), (2, 100), (3, 106), (4, 41), (5, 39), (6, 221), (7, 112), (8, 184), (9, 162), (10, 208), (11, 228), (12, 66), (13, 83), (14, 133), (15, 148), (16, 191), (17, 180), (18, 71), (19, 155), (20, 208)]

private theorem basisPow17Value : polyValue 239 basisPow17Terms = basisPow17 := by
  simp [basisPow17Terms, basisPow17, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow17 : (AdjoinRoot.mk f r1) ^ 17 = AdjoinRoot.mk f basisPow17 := by
  change (AdjoinRoot.mk f r1) ^ (16 + 1) = AdjoinRoot.mk f basisPow17
  rw [pow_add, pow_one, mk_basisPow16]
  apply mul_residue f basisPow16 r1 (polyValue 239 [(0, 80), (1, 102), (2, 154), (3, 70), (4, 206), (5, 94), (6, 212), (7, 166), (8, 129), (9, 181), (10, 24), (11, 136), (12, 97), (13, 130), (14, 165), (15, 204), (16, 107), (17, 7), (18, 233), (19, 69)]) basisPow17
  have h : polyValue 239 (timesList basisPow16Terms r1Terms) =
      polyValue 239 (timesList [(0, 80), (1, 102), (2, 154), (3, 70), (4, 206), (5, 94), (6, 212), (7, 166), (8, 129), (9, 181), (10, 24), (11, 136), (12, 97), (13, 130), (14, 165), (15, 204), (16, 107), (17, 7), (18, 233), (19, 69)] fTerms ++ basisPow17Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow16Value, r1Value, fValue, basisPow17Value] using h

private noncomputable def basisPow18 : (ZMod 239)[X] :=
  233 + 136 * X + 30 * X ^ 2 + 147 * X ^ 3 + 200 * X ^ 4 + 132 * X ^ 5 + 97 * X ^ 6 + 114 * X ^ 7 + 178 * X ^ 8 + 184 * X ^ 9 + 220 * X ^ 10 + 157 * X ^ 11 + 99 * X ^ 12 + 204 * X ^ 13 + 81 * X ^ 14 + 41 * X ^ 15 + 39 * X ^ 16 + 73 * X ^ 17 + 194 * X ^ 18 + 136 * X ^ 19 + 51 * X ^ 20

private def basisPow18Terms : Terms :=
  [(0, 233), (1, 136), (2, 30), (3, 147), (4, 200), (5, 132), (6, 97), (7, 114), (8, 178), (9, 184), (10, 220), (11, 157), (12, 99), (13, 204), (14, 81), (15, 41), (16, 39), (17, 73), (18, 194), (19, 136), (20, 51)]

private theorem basisPow18Value : polyValue 239 basisPow18Terms = basisPow18 := by
  simp [basisPow18Terms, basisPow18, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow18 : (AdjoinRoot.mk f r1) ^ 18 = AdjoinRoot.mk f basisPow18 := by
  change (AdjoinRoot.mk f r1) ^ (17 + 1) = AdjoinRoot.mk f basisPow18
  rw [pow_add, pow_one, mk_basisPow17]
  apply mul_residue f basisPow17 r1 (polyValue 239 [(0, 92), (1, 43), (2, 21), (3, 47), (4, 9), (5, 107), (6, 17), (7, 71), (8, 107), (9, 129), (10, 86), (11, 48), (12, 49), (13, 129), (14, 199), (15, 61), (16, 219), (17, 111), (18, 156), (19, 235)]) basisPow18
  have h : polyValue 239 (timesList basisPow17Terms r1Terms) =
      polyValue 239 (timesList [(0, 92), (1, 43), (2, 21), (3, 47), (4, 9), (5, 107), (6, 17), (7, 71), (8, 107), (9, 129), (10, 86), (11, 48), (12, 49), (13, 129), (14, 199), (15, 61), (16, 219), (17, 111), (18, 156), (19, 235)] fTerms ++ basisPow18Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow17Value, r1Value, fValue, basisPow18Value] using h

private noncomputable def basisPow19 : (ZMod 239)[X] :=
  120 + 50 * X + 8 * X ^ 2 + 212 * X ^ 3 + 176 * X ^ 4 + 58 * X ^ 5 + 195 * X ^ 6 + 231 * X ^ 7 + 136 * X ^ 8 + 20 * X ^ 9 + 28 * X ^ 10 + 40 * X ^ 11 + 57 * X ^ 12 + 213 * X ^ 13 + 50 * X ^ 14 + 14 * X ^ 15 + 33 * X ^ 16 + 149 * X ^ 17 + 152 * X ^ 18 + 130 * X ^ 19 + 162 * X ^ 20

private def basisPow19Terms : Terms :=
  [(0, 120), (1, 50), (2, 8), (3, 212), (4, 176), (5, 58), (6, 195), (7, 231), (8, 136), (9, 20), (10, 28), (11, 40), (12, 57), (13, 213), (14, 50), (15, 14), (16, 33), (17, 149), (18, 152), (19, 130), (20, 162)]

private theorem basisPow19Value : polyValue 239 basisPow19Terms = basisPow19 := by
  simp [basisPow19Terms, basisPow19, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow19 : (AdjoinRoot.mk f r1) ^ 19 = AdjoinRoot.mk f basisPow19 := by
  change (AdjoinRoot.mk f r1) ^ (18 + 1) = AdjoinRoot.mk f basisPow19
  rw [pow_add, pow_one, mk_basisPow18]
  apply mul_residue f basisPow18 r1 (polyValue 239 [(0, 25), (1, 7), (3, 73), (4, 138), (5, 62), (6, 67), (7, 95), (8, 171), (9, 125), (10, 8), (11, 200), (12, 14), (13, 26), (14, 197), (15, 53), (16, 230), (17, 128), (18, 187), (19, 22)]) basisPow19
  have h : polyValue 239 (timesList basisPow18Terms r1Terms) =
      polyValue 239 (timesList [(0, 25), (1, 7), (3, 73), (4, 138), (5, 62), (6, 67), (7, 95), (8, 171), (9, 125), (10, 8), (11, 200), (12, 14), (13, 26), (14, 197), (15, 53), (16, 230), (17, 128), (18, 187), (19, 22)] fTerms ++ basisPow19Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow18Value, r1Value, fValue, basisPow19Value] using h

private noncomputable def basisPow20 : (ZMod 239)[X] :=
  113 + 125 * X + 190 * X ^ 2 + 161 * X ^ 3 + 38 * X ^ 4 + 107 * X ^ 5 + 75 * X ^ 6 + 74 * X ^ 7 + 188 * X ^ 8 + 63 * X ^ 9 + 35 * X ^ 10 + 17 * X ^ 11 + 133 * X ^ 12 + 11 * X ^ 13 + 181 * X ^ 14 + 177 * X ^ 15 + 229 * X ^ 16 + 15 * X ^ 17 + 67 * X ^ 18 + 233 * X ^ 19 + 98 * X ^ 20

private def basisPow20Terms : Terms :=
  [(0, 113), (1, 125), (2, 190), (3, 161), (4, 38), (5, 107), (6, 75), (7, 74), (8, 188), (9, 63), (10, 35), (11, 17), (12, 133), (13, 11), (14, 181), (15, 177), (16, 229), (17, 15), (18, 67), (19, 233), (20, 98)]

private theorem basisPow20Value : polyValue 239 basisPow20Terms = basisPow20 := by
  simp [basisPow20Terms, basisPow20, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow20 : (AdjoinRoot.mk f r1) ^ 20 = AdjoinRoot.mk f basisPow20 := by
  change (AdjoinRoot.mk f r1) ^ (19 + 1) = AdjoinRoot.mk f basisPow20
  rw [pow_add, pow_one, mk_basisPow19]
  apply mul_residue f basisPow19 r1 (polyValue 239 [(0, 99), (1, 97), (2, 167), (3, 191), (4, 62), (5, 213), (6, 15), (7, 22), (8, 34), (9, 105), (10, 75), (11, 72), (12, 22), (13, 74), (14, 57), (15, 173), (16, 37), (17, 58), (18, 131), (19, 98)]) basisPow20
  have h : polyValue 239 (timesList basisPow19Terms r1Terms) =
      polyValue 239 (timesList [(0, 99), (1, 97), (2, 167), (3, 191), (4, 62), (5, 213), (6, 15), (7, 22), (8, 34), (9, 105), (10, 75), (11, 72), (12, 22), (13, 74), (14, 57), (15, 173), (16, 37), (17, 58), (18, 131), (19, 98)] fTerms ++ basisPow20Terms) :=
    checked_poly 44 (by decide) (by decide) (by decide)
  simpa only [poly_append, poly_mul, basisPow19Value, r1Value, fValue, basisPow20Value] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime1 : IsCoprime f (X ^ (239 ^ 1) - X) := by
  refine coprime_of_remainder (r := r1 - X) ?_ ?_
  · simp only [map_sub, frob1]
  · refine ⟨polyValue 239 [(0, 155), (1, 88), (2, 142), (3, 188), (4, 231), (5, 15), (6, 80), (7, 98), (8, 93), (9, 68), (10, 192), (11, 162), (12, 228), (13, 230), (14, 163), (15, 37), (16, 176), (17, 215), (18, 64), (19, 109)], polyValue 239 [(0, 174), (1, 74), (2, 131), (3, 172), (4, 128), (5, 14), (6, 175), (7, 141), (8, 151), (9, 77), (10, 87), (11, 8), (12, 185), (13, 71), (14, 199), (15, 37), (16, 154), (17, 236), (18, 214), (19, 60), (20, 171)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 155), (1, 88), (2, 142), (3, 188), (4, 231), (5, 15), (6, 80), (7, 98), (8, 93), (9, 68), (10, 192), (11, 162), (12, 228), (13, 230), (14, 163), (15, 37), (16, 176), (17, 215), (18, 64), (19, 109)] fTerms ++
        timesList [(0, 174), (1, 74), (2, 131), (3, 172), (4, 128), (5, 14), (6, 175), (7, 141), (8, 151), (9, 77), (10, 87), (11, 8), (12, 185), (13, 71), (14, 199), (15, 37), (16, 154), (17, 236), (18, 214), (19, 60), (20, 171)] r1Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 174), (1, 74), (2, 131), (3, 172), (4, 128), (5, 14), (6, 175), (7, 141), (8, 151), (9, 77), (10, 87), (11, 8), (12, 185), (13, 71), (14, 199), (15, 37), (16, 154), (17, 236), (18, 214), (19, 60), (20, 171)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r1Value] at hCert
    linear_combination hCert

private noncomputable def r2 : (ZMod 239)[X] :=
  217 + 121 * X + 14 * X ^ 2 + 237 * X ^ 3 + 2 * X ^ 4 + 25 * X ^ 5 + 200 * X ^ 6 + 173 * X ^ 7 + 8 * X ^ 8 + 43 * X ^ 9 + 195 * X ^ 10 + 129 * X ^ 11 + 2 * X ^ 12 + 159 * X ^ 13 + 85 * X ^ 14 + 8 * X ^ 15 + 196 * X ^ 16 + 122 * X ^ 17 + 94 * X ^ 18 + 100 * X ^ 19 + 176 * X ^ 20

private def r2Terms : Terms :=
  [(0, 217), (1, 121), (2, 14), (3, 237), (4, 2), (5, 25), (6, 200), (7, 173), (8, 8), (9, 43), (10, 195), (11, 129), (12, 2), (13, 159), (14, 85), (15, 8), (16, 196), (17, 122), (18, 94), (19, 100), (20, 176)]

private theorem r2Value : polyValue 239 r2Terms = r2 := by
  simp [r2Terms, r2, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step2 : (AdjoinRoot.mk f r1) ^ 239 = AdjoinRoot.mk f r2 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r1 = AdjoinRoot.mk f (3 + 224 * r1 + 57 * basisPow2 + 96 * basisPow3 + 91 * basisPow4 + 218 * basisPow5 + 154 * basisPow6 + 22 * basisPow7 + 71 * basisPow8 + 208 * basisPow9 + 45 * basisPow10 + 59 * basisPow11 + 72 * basisPow12 + 46 * basisPow13 + 188 * basisPow14 + 94 * basisPow15 + 86 * basisPow16 + 200 * basisPow17 + 142 * basisPow18 + 94 * basisPow19 + 216 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (3 + 224 * X + 57 * X ^ 2 + 96 * X ^ 3 + 91 * X ^ 4 + 218 * X ^ 5 + 154 * X ^ 6 + 22 * X ^ 7 + 71 * X ^ 8 + 208 * X ^ 9 + 45 * X ^ 10 + 59 * X ^ 11 + 72 * X ^ 12 + 46 * X ^ 13 + 188 * X ^ 14 + 94 * X ^ 15 + 86 * X ^ 16 + 200 * X ^ 17 + 142 * X ^ 18 + 94 * X ^ 19 + 216 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  have hCert : polyValue 239 (((((((((((((((((((([(0, 3)] ++ timesList [(0, 224)] r1Terms) ++ timesList [(0, 57)] basisPow2Terms) ++ timesList [(0, 96)] basisPow3Terms) ++ timesList [(0, 91)] basisPow4Terms) ++ timesList [(0, 218)] basisPow5Terms) ++ timesList [(0, 154)] basisPow6Terms) ++ timesList [(0, 22)] basisPow7Terms) ++ timesList [(0, 71)] basisPow8Terms) ++ timesList [(0, 208)] basisPow9Terms) ++ timesList [(0, 45)] basisPow10Terms) ++ timesList [(0, 59)] basisPow11Terms) ++ timesList [(0, 72)] basisPow12Terms) ++ timesList [(0, 46)] basisPow13Terms) ++ timesList [(0, 188)] basisPow14Terms) ++ timesList [(0, 94)] basisPow15Terms) ++ timesList [(0, 86)] basisPow16Terms) ++ timesList [(0, 200)] basisPow17Terms) ++ timesList [(0, 142)] basisPow18Terms) ++ timesList [(0, 94)] basisPow19Terms) ++ timesList [(0, 216)] basisPow20Terms) =
      polyValue 239 r2Terms :=
    checked_poly 44 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, basisPow15Value, basisPow16Value, basisPow17Value, basisPow18Value, basisPow19Value, basisPow20Value, r2Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob2 : AdjoinRoot.mk f (X ^ (239 ^ 2)) = AdjoinRoot.mk f r2 := by
  exact frobenius_succ (k := 1) frob1 step2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime2 : IsCoprime f (X ^ (239 ^ 2) - X) := by
  refine coprime_of_remainder (r := r2 - X) ?_ ?_
  · simp only [map_sub, frob2]
  · refine ⟨polyValue 239 [(0, 223), (1, 78), (2, 189), (3, 100), (4, 238), (5, 85), (6, 232), (7, 21), (8, 97), (9, 81), (10, 197), (11, 133), (12, 195), (13, 131), (14, 75), (15, 99), (16, 99), (17, 49), (18, 52), (19, 19)], polyValue 239 [(0, 27), (1, 204), (2, 9), (3, 232), (4, 113), (5, 28), (6, 233), (7, 114), (8, 44), (9, 44), (10, 98), (11, 175), (12, 238), (13, 37), (14, 189), (15, 25), (16, 150), (17, 230), (18, 99), (19, 155), (20, 61)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 223), (1, 78), (2, 189), (3, 100), (4, 238), (5, 85), (6, 232), (7, 21), (8, 97), (9, 81), (10, 197), (11, 133), (12, 195), (13, 131), (14, 75), (15, 99), (16, 99), (17, 49), (18, 52), (19, 19)] fTerms ++
        timesList [(0, 27), (1, 204), (2, 9), (3, 232), (4, 113), (5, 28), (6, 233), (7, 114), (8, 44), (9, 44), (10, 98), (11, 175), (12, 238), (13, 37), (14, 189), (15, 25), (16, 150), (17, 230), (18, 99), (19, 155), (20, 61)] r2Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 27), (1, 204), (2, 9), (3, 232), (4, 113), (5, 28), (6, 233), (7, 114), (8, 44), (9, 44), (10, 98), (11, 175), (12, 238), (13, 37), (14, 189), (15, 25), (16, 150), (17, 230), (18, 99), (19, 155), (20, 61)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r2Value] at hCert
    linear_combination hCert

private noncomputable def r3 : (ZMod 239)[X] :=
  99 + 10 * X + 42 * X ^ 2 + 173 * X ^ 3 + 189 * X ^ 4 + 56 * X ^ 5 + 55 * X ^ 6 + 121 * X ^ 7 + 119 * X ^ 8 + 96 * X ^ 9 + 227 * X ^ 10 + 101 * X ^ 11 + 184 * X ^ 12 + 199 * X ^ 13 + 225 * X ^ 14 + 49 * X ^ 15 + 68 * X ^ 16 + 96 * X ^ 17 + 52 * X ^ 18 + 184 * X ^ 19 + 114 * X ^ 20

private def r3Terms : Terms :=
  [(0, 99), (1, 10), (2, 42), (3, 173), (4, 189), (5, 56), (6, 55), (7, 121), (8, 119), (9, 96), (10, 227), (11, 101), (12, 184), (13, 199), (14, 225), (15, 49), (16, 68), (17, 96), (18, 52), (19, 184), (20, 114)]

private theorem r3Value : polyValue 239 r3Terms = r3 := by
  simp [r3Terms, r3, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step3 : (AdjoinRoot.mk f r2) ^ 239 = AdjoinRoot.mk f r3 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r2 = AdjoinRoot.mk f (217 + 121 * r1 + 14 * basisPow2 + 237 * basisPow3 + 2 * basisPow4 + 25 * basisPow5 + 200 * basisPow6 + 173 * basisPow7 + 8 * basisPow8 + 43 * basisPow9 + 195 * basisPow10 + 129 * basisPow11 + 2 * basisPow12 + 159 * basisPow13 + 85 * basisPow14 + 8 * basisPow15 + 196 * basisPow16 + 122 * basisPow17 + 94 * basisPow18 + 100 * basisPow19 + 176 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (217 + 121 * X + 14 * X ^ 2 + 237 * X ^ 3 + 2 * X ^ 4 + 25 * X ^ 5 + 200 * X ^ 6 + 173 * X ^ 7 + 8 * X ^ 8 + 43 * X ^ 9 + 195 * X ^ 10 + 129 * X ^ 11 + 2 * X ^ 12 + 159 * X ^ 13 + 85 * X ^ 14 + 8 * X ^ 15 + 196 * X ^ 16 + 122 * X ^ 17 + 94 * X ^ 18 + 100 * X ^ 19 + 176 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  have hCert : polyValue 239 (((((((((((((((((((([(0, 217)] ++ timesList [(0, 121)] r1Terms) ++ timesList [(0, 14)] basisPow2Terms) ++ timesList [(0, 237)] basisPow3Terms) ++ timesList [(0, 2)] basisPow4Terms) ++ timesList [(0, 25)] basisPow5Terms) ++ timesList [(0, 200)] basisPow6Terms) ++ timesList [(0, 173)] basisPow7Terms) ++ timesList [(0, 8)] basisPow8Terms) ++ timesList [(0, 43)] basisPow9Terms) ++ timesList [(0, 195)] basisPow10Terms) ++ timesList [(0, 129)] basisPow11Terms) ++ timesList [(0, 2)] basisPow12Terms) ++ timesList [(0, 159)] basisPow13Terms) ++ timesList [(0, 85)] basisPow14Terms) ++ timesList [(0, 8)] basisPow15Terms) ++ timesList [(0, 196)] basisPow16Terms) ++ timesList [(0, 122)] basisPow17Terms) ++ timesList [(0, 94)] basisPow18Terms) ++ timesList [(0, 100)] basisPow19Terms) ++ timesList [(0, 176)] basisPow20Terms) =
      polyValue 239 r3Terms :=
    checked_poly 44 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, basisPow15Value, basisPow16Value, basisPow17Value, basisPow18Value, basisPow19Value, basisPow20Value, r3Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob3 : AdjoinRoot.mk f (X ^ (239 ^ 3)) = AdjoinRoot.mk f r3 := by
  exact frobenius_succ (k := 2) frob2 step3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime3 : IsCoprime f (X ^ (239 ^ 3) - X) := by
  refine coprime_of_remainder (r := r3 - X) ?_ ?_
  · simp only [map_sub, frob3]
  · refine ⟨polyValue 239 [(0, 23), (1, 228), (2, 204), (3, 117), (4, 123), (5, 185), (6, 70), (7, 116), (8, 233), (9, 81), (10, 156), (11, 176), (12, 169), (13, 105), (14, 28), (15, 6), (16, 132), (17, 54), (18, 164), (19, 161)], polyValue 239 [(0, 77), (1, 81), (2, 17), (3, 133), (4, 3), (5, 96), (6, 236), (7, 99), (8, 28), (9, 10), (10, 186), (11, 190), (12, 45), (13, 176), (14, 29), (15, 60), (16, 27), (17, 130), (18, 162), (19, 113), (20, 51)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 23), (1, 228), (2, 204), (3, 117), (4, 123), (5, 185), (6, 70), (7, 116), (8, 233), (9, 81), (10, 156), (11, 176), (12, 169), (13, 105), (14, 28), (15, 6), (16, 132), (17, 54), (18, 164), (19, 161)] fTerms ++
        timesList [(0, 77), (1, 81), (2, 17), (3, 133), (4, 3), (5, 96), (6, 236), (7, 99), (8, 28), (9, 10), (10, 186), (11, 190), (12, 45), (13, 176), (14, 29), (15, 60), (16, 27), (17, 130), (18, 162), (19, 113), (20, 51)] r3Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 77), (1, 81), (2, 17), (3, 133), (4, 3), (5, 96), (6, 236), (7, 99), (8, 28), (9, 10), (10, 186), (11, 190), (12, 45), (13, 176), (14, 29), (15, 60), (16, 27), (17, 130), (18, 162), (19, 113), (20, 51)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r3Value] at hCert
    linear_combination hCert

private noncomputable def r4 : (ZMod 239)[X] :=
  158 + 216 * X + 177 * X ^ 2 + 165 * X ^ 3 + 78 * X ^ 4 + 73 * X ^ 5 + 228 * X ^ 6 + 106 * X ^ 7 + 195 * X ^ 8 + 104 * X ^ 9 + 144 * X ^ 10 + 112 * X ^ 11 + 90 * X ^ 12 + 49 * X ^ 13 + 60 * X ^ 14 + 186 * X ^ 15 + 212 * X ^ 16 + 78 * X ^ 17 + 12 * X ^ 18 + 142 * X ^ 19 + 170 * X ^ 20

private def r4Terms : Terms :=
  [(0, 158), (1, 216), (2, 177), (3, 165), (4, 78), (5, 73), (6, 228), (7, 106), (8, 195), (9, 104), (10, 144), (11, 112), (12, 90), (13, 49), (14, 60), (15, 186), (16, 212), (17, 78), (18, 12), (19, 142), (20, 170)]

private theorem r4Value : polyValue 239 r4Terms = r4 := by
  simp [r4Terms, r4, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step4 : (AdjoinRoot.mk f r3) ^ 239 = AdjoinRoot.mk f r4 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r3 = AdjoinRoot.mk f (99 + 10 * r1 + 42 * basisPow2 + 173 * basisPow3 + 189 * basisPow4 + 56 * basisPow5 + 55 * basisPow6 + 121 * basisPow7 + 119 * basisPow8 + 96 * basisPow9 + 227 * basisPow10 + 101 * basisPow11 + 184 * basisPow12 + 199 * basisPow13 + 225 * basisPow14 + 49 * basisPow15 + 68 * basisPow16 + 96 * basisPow17 + 52 * basisPow18 + 184 * basisPow19 + 114 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (99 + 10 * X + 42 * X ^ 2 + 173 * X ^ 3 + 189 * X ^ 4 + 56 * X ^ 5 + 55 * X ^ 6 + 121 * X ^ 7 + 119 * X ^ 8 + 96 * X ^ 9 + 227 * X ^ 10 + 101 * X ^ 11 + 184 * X ^ 12 + 199 * X ^ 13 + 225 * X ^ 14 + 49 * X ^ 15 + 68 * X ^ 16 + 96 * X ^ 17 + 52 * X ^ 18 + 184 * X ^ 19 + 114 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  have hCert : polyValue 239 (((((((((((((((((((([(0, 99)] ++ timesList [(0, 10)] r1Terms) ++ timesList [(0, 42)] basisPow2Terms) ++ timesList [(0, 173)] basisPow3Terms) ++ timesList [(0, 189)] basisPow4Terms) ++ timesList [(0, 56)] basisPow5Terms) ++ timesList [(0, 55)] basisPow6Terms) ++ timesList [(0, 121)] basisPow7Terms) ++ timesList [(0, 119)] basisPow8Terms) ++ timesList [(0, 96)] basisPow9Terms) ++ timesList [(0, 227)] basisPow10Terms) ++ timesList [(0, 101)] basisPow11Terms) ++ timesList [(0, 184)] basisPow12Terms) ++ timesList [(0, 199)] basisPow13Terms) ++ timesList [(0, 225)] basisPow14Terms) ++ timesList [(0, 49)] basisPow15Terms) ++ timesList [(0, 68)] basisPow16Terms) ++ timesList [(0, 96)] basisPow17Terms) ++ timesList [(0, 52)] basisPow18Terms) ++ timesList [(0, 184)] basisPow19Terms) ++ timesList [(0, 114)] basisPow20Terms) =
      polyValue 239 r4Terms :=
    checked_poly 44 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, basisPow15Value, basisPow16Value, basisPow17Value, basisPow18Value, basisPow19Value, basisPow20Value, r4Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob4 : AdjoinRoot.mk f (X ^ (239 ^ 4)) = AdjoinRoot.mk f r4 := by
  exact frobenius_succ (k := 3) frob3 step4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime4 : IsCoprime f (X ^ (239 ^ 4) - X) := by
  refine coprime_of_remainder (r := r4 - X) ?_ ?_
  · simp only [map_sub, frob4]
  · refine ⟨polyValue 239 [(0, 7), (1, 160), (2, 81), (3, 152), (4, 231), (5, 14), (6, 149), (7, 138), (8, 46), (9, 139), (10, 136), (11, 199), (12, 134), (13, 140), (14, 154), (15, 173), (16, 200), (17, 117), (18, 77), (19, 107)], polyValue 239 [(0, 226), (1, 30), (2, 230), (3, 23), (4, 230), (5, 95), (6, 95), (7, 92), (8, 203), (9, 207), (10, 236), (11, 165), (12, 111), (13, 75), (14, 209), (15, 106), (16, 41), (17, 90), (18, 62), (19, 27), (20, 102)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 7), (1, 160), (2, 81), (3, 152), (4, 231), (5, 14), (6, 149), (7, 138), (8, 46), (9, 139), (10, 136), (11, 199), (12, 134), (13, 140), (14, 154), (15, 173), (16, 200), (17, 117), (18, 77), (19, 107)] fTerms ++
        timesList [(0, 226), (1, 30), (2, 230), (3, 23), (4, 230), (5, 95), (6, 95), (7, 92), (8, 203), (9, 207), (10, 236), (11, 165), (12, 111), (13, 75), (14, 209), (15, 106), (16, 41), (17, 90), (18, 62), (19, 27), (20, 102)] r4Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 226), (1, 30), (2, 230), (3, 23), (4, 230), (5, 95), (6, 95), (7, 92), (8, 203), (9, 207), (10, 236), (11, 165), (12, 111), (13, 75), (14, 209), (15, 106), (16, 41), (17, 90), (18, 62), (19, 27), (20, 102)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r4Value] at hCert
    linear_combination hCert

private noncomputable def r5 : (ZMod 239)[X] :=
  95 + 108 * X + 147 * X ^ 2 + 190 * X ^ 3 + 194 * X ^ 4 + 17 * X ^ 5 + 141 * X ^ 6 + 85 * X ^ 7 + 190 * X ^ 8 + 60 * X ^ 9 + 202 * X ^ 10 + 128 * X ^ 11 + 125 * X ^ 12 + 211 * X ^ 13 + 70 * X ^ 14 + 118 * X ^ 15 + 56 * X ^ 16 + 207 * X ^ 17 + 195 * X ^ 18 + 132 * X ^ 19 + 183 * X ^ 20

private def r5Terms : Terms :=
  [(0, 95), (1, 108), (2, 147), (3, 190), (4, 194), (5, 17), (6, 141), (7, 85), (8, 190), (9, 60), (10, 202), (11, 128), (12, 125), (13, 211), (14, 70), (15, 118), (16, 56), (17, 207), (18, 195), (19, 132), (20, 183)]

private theorem r5Value : polyValue 239 r5Terms = r5 := by
  simp [r5Terms, r5, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step5 : (AdjoinRoot.mk f r4) ^ 239 = AdjoinRoot.mk f r5 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r4 = AdjoinRoot.mk f (158 + 216 * r1 + 177 * basisPow2 + 165 * basisPow3 + 78 * basisPow4 + 73 * basisPow5 + 228 * basisPow6 + 106 * basisPow7 + 195 * basisPow8 + 104 * basisPow9 + 144 * basisPow10 + 112 * basisPow11 + 90 * basisPow12 + 49 * basisPow13 + 60 * basisPow14 + 186 * basisPow15 + 212 * basisPow16 + 78 * basisPow17 + 12 * basisPow18 + 142 * basisPow19 + 170 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (158 + 216 * X + 177 * X ^ 2 + 165 * X ^ 3 + 78 * X ^ 4 + 73 * X ^ 5 + 228 * X ^ 6 + 106 * X ^ 7 + 195 * X ^ 8 + 104 * X ^ 9 + 144 * X ^ 10 + 112 * X ^ 11 + 90 * X ^ 12 + 49 * X ^ 13 + 60 * X ^ 14 + 186 * X ^ 15 + 212 * X ^ 16 + 78 * X ^ 17 + 12 * X ^ 18 + 142 * X ^ 19 + 170 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  have hCert : polyValue 239 (((((((((((((((((((([(0, 158)] ++ timesList [(0, 216)] r1Terms) ++ timesList [(0, 177)] basisPow2Terms) ++ timesList [(0, 165)] basisPow3Terms) ++ timesList [(0, 78)] basisPow4Terms) ++ timesList [(0, 73)] basisPow5Terms) ++ timesList [(0, 228)] basisPow6Terms) ++ timesList [(0, 106)] basisPow7Terms) ++ timesList [(0, 195)] basisPow8Terms) ++ timesList [(0, 104)] basisPow9Terms) ++ timesList [(0, 144)] basisPow10Terms) ++ timesList [(0, 112)] basisPow11Terms) ++ timesList [(0, 90)] basisPow12Terms) ++ timesList [(0, 49)] basisPow13Terms) ++ timesList [(0, 60)] basisPow14Terms) ++ timesList [(0, 186)] basisPow15Terms) ++ timesList [(0, 212)] basisPow16Terms) ++ timesList [(0, 78)] basisPow17Terms) ++ timesList [(0, 12)] basisPow18Terms) ++ timesList [(0, 142)] basisPow19Terms) ++ timesList [(0, 170)] basisPow20Terms) =
      polyValue 239 r5Terms :=
    checked_poly 44 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, basisPow15Value, basisPow16Value, basisPow17Value, basisPow18Value, basisPow19Value, basisPow20Value, r5Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob5 : AdjoinRoot.mk f (X ^ (239 ^ 5)) = AdjoinRoot.mk f r5 := by
  exact frobenius_succ (k := 4) frob4 step5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime5 : IsCoprime f (X ^ (239 ^ 5) - X) := by
  refine coprime_of_remainder (r := r5 - X) ?_ ?_
  · simp only [map_sub, frob5]
  · refine ⟨polyValue 239 [(0, 80), (1, 184), (2, 153), (3, 6), (4, 5), (5, 24), (6, 199), (7, 8), (8, 183), (9, 152), (10, 126), (11, 9), (12, 18), (13, 90), (14, 104), (15, 136), (16, 228), (17, 32), (18, 96), (19, 92)], polyValue 239 [(0, 59), (1, 67), (2, 225), (3, 8), (4, 105), (5, 163), (6, 64), (7, 178), (8, 177), (9, 166), (10, 95), (11, 213), (12, 228), (13, 30), (14, 51), (15, 143), (16, 75), (17, 161), (18, 203), (19, 34), (20, 87)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 80), (1, 184), (2, 153), (3, 6), (4, 5), (5, 24), (6, 199), (7, 8), (8, 183), (9, 152), (10, 126), (11, 9), (12, 18), (13, 90), (14, 104), (15, 136), (16, 228), (17, 32), (18, 96), (19, 92)] fTerms ++
        timesList [(0, 59), (1, 67), (2, 225), (3, 8), (4, 105), (5, 163), (6, 64), (7, 178), (8, 177), (9, 166), (10, 95), (11, 213), (12, 228), (13, 30), (14, 51), (15, 143), (16, 75), (17, 161), (18, 203), (19, 34), (20, 87)] r5Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 59), (1, 67), (2, 225), (3, 8), (4, 105), (5, 163), (6, 64), (7, 178), (8, 177), (9, 166), (10, 95), (11, 213), (12, 228), (13, 30), (14, 51), (15, 143), (16, 75), (17, 161), (18, 203), (19, 34), (20, 87)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r5Value] at hCert
    linear_combination hCert

private noncomputable def r6 : (ZMod 239)[X] :=
  202 + 22 * X + 56 * X ^ 2 + 236 * X ^ 3 + 79 * X ^ 4 + 100 * X ^ 5 + 159 * X ^ 6 + 22 * X ^ 7 + 177 * X ^ 8 + 158 * X ^ 9 + 82 * X ^ 10 + 231 * X ^ 11 + 39 * X ^ 12 + 24 * X ^ 13 + 230 * X ^ 14 + 96 * X ^ 15 + 96 * X ^ 16 + 206 * X ^ 18 + 162 * X ^ 19 + 22 * X ^ 20

private def r6Terms : Terms :=
  [(0, 202), (1, 22), (2, 56), (3, 236), (4, 79), (5, 100), (6, 159), (7, 22), (8, 177), (9, 158), (10, 82), (11, 231), (12, 39), (13, 24), (14, 230), (15, 96), (16, 96), (18, 206), (19, 162), (20, 22)]

private theorem r6Value : polyValue 239 r6Terms = r6 := by
  simp [r6Terms, r6, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step6 : (AdjoinRoot.mk f r5) ^ 239 = AdjoinRoot.mk f r6 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r5 = AdjoinRoot.mk f (95 + 108 * r1 + 147 * basisPow2 + 190 * basisPow3 + 194 * basisPow4 + 17 * basisPow5 + 141 * basisPow6 + 85 * basisPow7 + 190 * basisPow8 + 60 * basisPow9 + 202 * basisPow10 + 128 * basisPow11 + 125 * basisPow12 + 211 * basisPow13 + 70 * basisPow14 + 118 * basisPow15 + 56 * basisPow16 + 207 * basisPow17 + 195 * basisPow18 + 132 * basisPow19 + 183 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (95 + 108 * X + 147 * X ^ 2 + 190 * X ^ 3 + 194 * X ^ 4 + 17 * X ^ 5 + 141 * X ^ 6 + 85 * X ^ 7 + 190 * X ^ 8 + 60 * X ^ 9 + 202 * X ^ 10 + 128 * X ^ 11 + 125 * X ^ 12 + 211 * X ^ 13 + 70 * X ^ 14 + 118 * X ^ 15 + 56 * X ^ 16 + 207 * X ^ 17 + 195 * X ^ 18 + 132 * X ^ 19 + 183 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  have hCert : polyValue 239 (((((((((((((((((((([(0, 95)] ++ timesList [(0, 108)] r1Terms) ++ timesList [(0, 147)] basisPow2Terms) ++ timesList [(0, 190)] basisPow3Terms) ++ timesList [(0, 194)] basisPow4Terms) ++ timesList [(0, 17)] basisPow5Terms) ++ timesList [(0, 141)] basisPow6Terms) ++ timesList [(0, 85)] basisPow7Terms) ++ timesList [(0, 190)] basisPow8Terms) ++ timesList [(0, 60)] basisPow9Terms) ++ timesList [(0, 202)] basisPow10Terms) ++ timesList [(0, 128)] basisPow11Terms) ++ timesList [(0, 125)] basisPow12Terms) ++ timesList [(0, 211)] basisPow13Terms) ++ timesList [(0, 70)] basisPow14Terms) ++ timesList [(0, 118)] basisPow15Terms) ++ timesList [(0, 56)] basisPow16Terms) ++ timesList [(0, 207)] basisPow17Terms) ++ timesList [(0, 195)] basisPow18Terms) ++ timesList [(0, 132)] basisPow19Terms) ++ timesList [(0, 183)] basisPow20Terms) =
      polyValue 239 r6Terms :=
    checked_poly 44 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, basisPow15Value, basisPow16Value, basisPow17Value, basisPow18Value, basisPow19Value, basisPow20Value, r6Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob6 : AdjoinRoot.mk f (X ^ (239 ^ 6)) = AdjoinRoot.mk f r6 := by
  exact frobenius_succ (k := 5) frob5 step6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime6 : IsCoprime f (X ^ (239 ^ 6) - X) := by
  refine coprime_of_remainder (r := r6 - X) ?_ ?_
  · simp only [map_sub, frob6]
  · refine ⟨polyValue 239 [(0, 134), (1, 169), (2, 112), (3, 6), (4, 14), (5, 69), (6, 114), (7, 190), (8, 233), (9, 161), (10, 178), (11, 197), (12, 53), (13, 78), (14, 97), (15, 228), (16, 238), (17, 216), (18, 154), (19, 224)], polyValue 239 [(0, 181), (1, 23), (2, 79), (3, 3), (4, 146), (5, 150), (6, 50), (7, 164), (8, 39), (9, 165), (10, 130), (11, 3), (12, 177), (13, 123), (14, 112), (15, 177), (16, 138), (17, 168), (18, 66), (19, 59), (20, 55)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 134), (1, 169), (2, 112), (3, 6), (4, 14), (5, 69), (6, 114), (7, 190), (8, 233), (9, 161), (10, 178), (11, 197), (12, 53), (13, 78), (14, 97), (15, 228), (16, 238), (17, 216), (18, 154), (19, 224)] fTerms ++
        timesList [(0, 181), (1, 23), (2, 79), (3, 3), (4, 146), (5, 150), (6, 50), (7, 164), (8, 39), (9, 165), (10, 130), (11, 3), (12, 177), (13, 123), (14, 112), (15, 177), (16, 138), (17, 168), (18, 66), (19, 59), (20, 55)] r6Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 181), (1, 23), (2, 79), (3, 3), (4, 146), (5, 150), (6, 50), (7, 164), (8, 39), (9, 165), (10, 130), (11, 3), (12, 177), (13, 123), (14, 112), (15, 177), (16, 138), (17, 168), (18, 66), (19, 59), (20, 55)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r6Value] at hCert
    linear_combination hCert

private noncomputable def r7 : (ZMod 239)[X] :=
  191 + 61 * X + 112 * X ^ 2 + 205 * X ^ 3 + 47 * X ^ 4 + 95 * X ^ 5 + 47 * X ^ 6 + 201 * X ^ 7 + 116 * X ^ 8 + 225 * X ^ 9 + 116 * X ^ 10 + 84 * X ^ 11 + 105 * X ^ 12 + 39 * X ^ 13 + 46 * X ^ 14 + 69 * X ^ 15 + 91 * X ^ 16 + 111 * X ^ 17 + 97 * X ^ 18 + 203 * X ^ 19

private def r7Terms : Terms :=
  [(0, 191), (1, 61), (2, 112), (3, 205), (4, 47), (5, 95), (6, 47), (7, 201), (8, 116), (9, 225), (10, 116), (11, 84), (12, 105), (13, 39), (14, 46), (15, 69), (16, 91), (17, 111), (18, 97), (19, 203)]

private theorem r7Value : polyValue 239 r7Terms = r7 := by
  simp [r7Terms, r7, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step7 : (AdjoinRoot.mk f r6) ^ 239 = AdjoinRoot.mk f r7 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r6 = AdjoinRoot.mk f (202 + 22 * r1 + 56 * basisPow2 + 236 * basisPow3 + 79 * basisPow4 + 100 * basisPow5 + 159 * basisPow6 + 22 * basisPow7 + 177 * basisPow8 + 158 * basisPow9 + 82 * basisPow10 + 231 * basisPow11 + 39 * basisPow12 + 24 * basisPow13 + 230 * basisPow14 + 96 * basisPow15 + 96 * basisPow16 + 206 * basisPow18 + 162 * basisPow19 + 22 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (202 + 22 * X + 56 * X ^ 2 + 236 * X ^ 3 + 79 * X ^ 4 + 100 * X ^ 5 + 159 * X ^ 6 + 22 * X ^ 7 + 177 * X ^ 8 + 158 * X ^ 9 + 82 * X ^ 10 + 231 * X ^ 11 + 39 * X ^ 12 + 24 * X ^ 13 + 230 * X ^ 14 + 96 * X ^ 15 + 96 * X ^ 16 + 206 * X ^ 18 + 162 * X ^ 19 + 22 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  have hCert : polyValue 239 ((((((((((((((((((([(0, 202)] ++ timesList [(0, 22)] r1Terms) ++ timesList [(0, 56)] basisPow2Terms) ++ timesList [(0, 236)] basisPow3Terms) ++ timesList [(0, 79)] basisPow4Terms) ++ timesList [(0, 100)] basisPow5Terms) ++ timesList [(0, 159)] basisPow6Terms) ++ timesList [(0, 22)] basisPow7Terms) ++ timesList [(0, 177)] basisPow8Terms) ++ timesList [(0, 158)] basisPow9Terms) ++ timesList [(0, 82)] basisPow10Terms) ++ timesList [(0, 231)] basisPow11Terms) ++ timesList [(0, 39)] basisPow12Terms) ++ timesList [(0, 24)] basisPow13Terms) ++ timesList [(0, 230)] basisPow14Terms) ++ timesList [(0, 96)] basisPow15Terms) ++ timesList [(0, 96)] basisPow16Terms) ++ timesList [(0, 206)] basisPow18Terms) ++ timesList [(0, 162)] basisPow19Terms) ++ timesList [(0, 22)] basisPow20Terms) =
      polyValue 239 r7Terms :=
    checked_poly 44 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, basisPow15Value, basisPow16Value, basisPow18Value, basisPow19Value, basisPow20Value, r7Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob7 : AdjoinRoot.mk f (X ^ (239 ^ 7)) = AdjoinRoot.mk f r7 := by
  exact frobenius_succ (k := 6) frob6 step7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime7 : IsCoprime f (X ^ (239 ^ 7) - X) := by
  refine coprime_of_remainder (r := r7 - X) ?_ ?_
  · simp only [map_sub, frob7]
  · refine ⟨polyValue 239 [(0, 227), (1, 174), (2, 24), (3, 4), (4, 119), (5, 112), (6, 215), (7, 112), (8, 91), (9, 207), (10, 49), (11, 24), (12, 194), (13, 199), (14, 200), (15, 197), (16, 102), (17, 128), (18, 179)], polyValue 239 [(0, 135), (1, 215), (2, 178), (3, 226), (4, 155), (5, 165), (6, 43), (7, 187), (8, 120), (9, 149), (10, 79), (11, 81), (12, 185), (13, 199), (14, 139), (15, 39), (16, 134), (17, 170), (18, 98), (19, 191), (20, 78)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 227), (1, 174), (2, 24), (3, 4), (4, 119), (5, 112), (6, 215), (7, 112), (8, 91), (9, 207), (10, 49), (11, 24), (12, 194), (13, 199), (14, 200), (15, 197), (16, 102), (17, 128), (18, 179)] fTerms ++
        timesList [(0, 135), (1, 215), (2, 178), (3, 226), (4, 155), (5, 165), (6, 43), (7, 187), (8, 120), (9, 149), (10, 79), (11, 81), (12, 185), (13, 199), (14, 139), (15, 39), (16, 134), (17, 170), (18, 98), (19, 191), (20, 78)] r7Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 135), (1, 215), (2, 178), (3, 226), (4, 155), (5, 165), (6, 43), (7, 187), (8, 120), (9, 149), (10, 79), (11, 81), (12, 185), (13, 199), (14, 139), (15, 39), (16, 134), (17, 170), (18, 98), (19, 191), (20, 78)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r7Value] at hCert
    linear_combination hCert

private noncomputable def r8 : (ZMod 239)[X] :=
  152 + 118 * X + 228 * X ^ 2 + 115 * X ^ 3 + 170 * X ^ 4 + 79 * X ^ 5 + 202 * X ^ 6 + 39 * X ^ 7 + 76 * X ^ 8 + 229 * X ^ 9 + 198 * X ^ 10 + 143 * X ^ 11 + 89 * X ^ 12 + 162 * X ^ 13 + 149 * X ^ 14 + 74 * X ^ 15 + 31 * X ^ 16 + 130 * X ^ 17 + 118 * X ^ 18 + 139 * X ^ 19 + 169 * X ^ 20

private def r8Terms : Terms :=
  [(0, 152), (1, 118), (2, 228), (3, 115), (4, 170), (5, 79), (6, 202), (7, 39), (8, 76), (9, 229), (10, 198), (11, 143), (12, 89), (13, 162), (14, 149), (15, 74), (16, 31), (17, 130), (18, 118), (19, 139), (20, 169)]

private theorem r8Value : polyValue 239 r8Terms = r8 := by
  simp [r8Terms, r8, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step8 : (AdjoinRoot.mk f r7) ^ 239 = AdjoinRoot.mk f r8 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r7 = AdjoinRoot.mk f (191 + 61 * r1 + 112 * basisPow2 + 205 * basisPow3 + 47 * basisPow4 + 95 * basisPow5 + 47 * basisPow6 + 201 * basisPow7 + 116 * basisPow8 + 225 * basisPow9 + 116 * basisPow10 + 84 * basisPow11 + 105 * basisPow12 + 39 * basisPow13 + 46 * basisPow14 + 69 * basisPow15 + 91 * basisPow16 + 111 * basisPow17 + 97 * basisPow18 + 203 * basisPow19) := by
    change aeval (AdjoinRoot.mk f r1) (191 + 61 * X + 112 * X ^ 2 + 205 * X ^ 3 + 47 * X ^ 4 + 95 * X ^ 5 + 47 * X ^ 6 + 201 * X ^ 7 + 116 * X ^ 8 + 225 * X ^ 9 + 116 * X ^ 10 + 84 * X ^ 11 + 105 * X ^ 12 + 39 * X ^ 13 + 46 * X ^ 14 + 69 * X ^ 15 + 91 * X ^ 16 + 111 * X ^ 17 + 97 * X ^ 18 + 203 * X ^ 19) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19]
  rw [hEval]
  have hCert : polyValue 239 ((((((((((((((((((([(0, 191)] ++ timesList [(0, 61)] r1Terms) ++ timesList [(0, 112)] basisPow2Terms) ++ timesList [(0, 205)] basisPow3Terms) ++ timesList [(0, 47)] basisPow4Terms) ++ timesList [(0, 95)] basisPow5Terms) ++ timesList [(0, 47)] basisPow6Terms) ++ timesList [(0, 201)] basisPow7Terms) ++ timesList [(0, 116)] basisPow8Terms) ++ timesList [(0, 225)] basisPow9Terms) ++ timesList [(0, 116)] basisPow10Terms) ++ timesList [(0, 84)] basisPow11Terms) ++ timesList [(0, 105)] basisPow12Terms) ++ timesList [(0, 39)] basisPow13Terms) ++ timesList [(0, 46)] basisPow14Terms) ++ timesList [(0, 69)] basisPow15Terms) ++ timesList [(0, 91)] basisPow16Terms) ++ timesList [(0, 111)] basisPow17Terms) ++ timesList [(0, 97)] basisPow18Terms) ++ timesList [(0, 203)] basisPow19Terms) =
      polyValue 239 r8Terms :=
    checked_poly 44 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, basisPow15Value, basisPow16Value, basisPow17Value, basisPow18Value, basisPow19Value, r8Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob8 : AdjoinRoot.mk f (X ^ (239 ^ 8)) = AdjoinRoot.mk f r8 := by
  exact frobenius_succ (k := 7) frob7 step8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime8 : IsCoprime f (X ^ (239 ^ 8) - X) := by
  refine coprime_of_remainder (r := r8 - X) ?_ ?_
  · simp only [map_sub, frob8]
  · refine ⟨polyValue 239 [(0, 73), (1, 138), (2, 50), (3, 106), (4, 74), (5, 210), (6, 237), (7, 20), (8, 152), (9, 107), (10, 57), (11, 120), (12, 90), (13, 234), (14, 100), (15, 154), (16, 67), (17, 86), (18, 103), (19, 133)], polyValue 239 [(0, 107), (1, 229), (2, 99), (3, 54), (4, 135), (5, 29), (6, 49), (7, 26), (8, 92), (9, 61), (10, 179), (11, 58), (12, 218), (13, 38), (14, 5), (15, 200), (16, 226), (17, 125), (18, 57), (19, 203), (20, 217)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 73), (1, 138), (2, 50), (3, 106), (4, 74), (5, 210), (6, 237), (7, 20), (8, 152), (9, 107), (10, 57), (11, 120), (12, 90), (13, 234), (14, 100), (15, 154), (16, 67), (17, 86), (18, 103), (19, 133)] fTerms ++
        timesList [(0, 107), (1, 229), (2, 99), (3, 54), (4, 135), (5, 29), (6, 49), (7, 26), (8, 92), (9, 61), (10, 179), (11, 58), (12, 218), (13, 38), (14, 5), (15, 200), (16, 226), (17, 125), (18, 57), (19, 203), (20, 217)] r8Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 107), (1, 229), (2, 99), (3, 54), (4, 135), (5, 29), (6, 49), (7, 26), (8, 92), (9, 61), (10, 179), (11, 58), (12, 218), (13, 38), (14, 5), (15, 200), (16, 226), (17, 125), (18, 57), (19, 203), (20, 217)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r8Value] at hCert
    linear_combination hCert

private noncomputable def r9 : (ZMod 239)[X] :=
  147 + 104 * X + 112 * X ^ 2 + 114 * X ^ 3 + 138 * X ^ 4 + 154 * X ^ 5 + 203 * X ^ 6 + 235 * X ^ 7 + 114 * X ^ 8 + 94 * X ^ 9 + 94 * X ^ 10 + 154 * X ^ 11 + 146 * X ^ 12 + 171 * X ^ 13 + 168 * X ^ 14 + 124 * X ^ 15 + 134 * X ^ 16 + 154 * X ^ 17 + 5 * X ^ 18 + 6 * X ^ 19 + 111 * X ^ 20

private def r9Terms : Terms :=
  [(0, 147), (1, 104), (2, 112), (3, 114), (4, 138), (5, 154), (6, 203), (7, 235), (8, 114), (9, 94), (10, 94), (11, 154), (12, 146), (13, 171), (14, 168), (15, 124), (16, 134), (17, 154), (18, 5), (19, 6), (20, 111)]

private theorem r9Value : polyValue 239 r9Terms = r9 := by
  simp [r9Terms, r9, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step9 : (AdjoinRoot.mk f r8) ^ 239 = AdjoinRoot.mk f r9 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r8 = AdjoinRoot.mk f (152 + 118 * r1 + 228 * basisPow2 + 115 * basisPow3 + 170 * basisPow4 + 79 * basisPow5 + 202 * basisPow6 + 39 * basisPow7 + 76 * basisPow8 + 229 * basisPow9 + 198 * basisPow10 + 143 * basisPow11 + 89 * basisPow12 + 162 * basisPow13 + 149 * basisPow14 + 74 * basisPow15 + 31 * basisPow16 + 130 * basisPow17 + 118 * basisPow18 + 139 * basisPow19 + 169 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (152 + 118 * X + 228 * X ^ 2 + 115 * X ^ 3 + 170 * X ^ 4 + 79 * X ^ 5 + 202 * X ^ 6 + 39 * X ^ 7 + 76 * X ^ 8 + 229 * X ^ 9 + 198 * X ^ 10 + 143 * X ^ 11 + 89 * X ^ 12 + 162 * X ^ 13 + 149 * X ^ 14 + 74 * X ^ 15 + 31 * X ^ 16 + 130 * X ^ 17 + 118 * X ^ 18 + 139 * X ^ 19 + 169 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  have hCert : polyValue 239 (((((((((((((((((((([(0, 152)] ++ timesList [(0, 118)] r1Terms) ++ timesList [(0, 228)] basisPow2Terms) ++ timesList [(0, 115)] basisPow3Terms) ++ timesList [(0, 170)] basisPow4Terms) ++ timesList [(0, 79)] basisPow5Terms) ++ timesList [(0, 202)] basisPow6Terms) ++ timesList [(0, 39)] basisPow7Terms) ++ timesList [(0, 76)] basisPow8Terms) ++ timesList [(0, 229)] basisPow9Terms) ++ timesList [(0, 198)] basisPow10Terms) ++ timesList [(0, 143)] basisPow11Terms) ++ timesList [(0, 89)] basisPow12Terms) ++ timesList [(0, 162)] basisPow13Terms) ++ timesList [(0, 149)] basisPow14Terms) ++ timesList [(0, 74)] basisPow15Terms) ++ timesList [(0, 31)] basisPow16Terms) ++ timesList [(0, 130)] basisPow17Terms) ++ timesList [(0, 118)] basisPow18Terms) ++ timesList [(0, 139)] basisPow19Terms) ++ timesList [(0, 169)] basisPow20Terms) =
      polyValue 239 r9Terms :=
    checked_poly 44 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, basisPow15Value, basisPow16Value, basisPow17Value, basisPow18Value, basisPow19Value, basisPow20Value, r9Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob9 : AdjoinRoot.mk f (X ^ (239 ^ 9)) = AdjoinRoot.mk f r9 := by
  exact frobenius_succ (k := 8) frob8 step9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime9 : IsCoprime f (X ^ (239 ^ 9) - X) := by
  refine coprime_of_remainder (r := r9 - X) ?_ ?_
  · simp only [map_sub, frob9]
  · refine ⟨polyValue 239 [(0, 30), (1, 224), (2, 43), (3, 111), (4, 189), (5, 46), (6, 120), (7, 67), (8, 144), (9, 68), (10, 98), (11, 25), (12, 6), (13, 22), (14, 184), (15, 59), (16, 1), (17, 172), (18, 218), (19, 63)], polyValue 239 [(0, 33), (1, 166), (2, 184), (3, 34), (4, 32), (5, 78), (6, 9), (7, 157), (8, 235), (9, 94), (10, 187), (11, 41), (12, 91), (13, 152), (14, 194), (15, 186), (16, 72), (17, 138), (18, 142), (19, 144), (20, 148)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 30), (1, 224), (2, 43), (3, 111), (4, 189), (5, 46), (6, 120), (7, 67), (8, 144), (9, 68), (10, 98), (11, 25), (12, 6), (13, 22), (14, 184), (15, 59), (16, 1), (17, 172), (18, 218), (19, 63)] fTerms ++
        timesList [(0, 33), (1, 166), (2, 184), (3, 34), (4, 32), (5, 78), (6, 9), (7, 157), (8, 235), (9, 94), (10, 187), (11, 41), (12, 91), (13, 152), (14, 194), (15, 186), (16, 72), (17, 138), (18, 142), (19, 144), (20, 148)] r9Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 33), (1, 166), (2, 184), (3, 34), (4, 32), (5, 78), (6, 9), (7, 157), (8, 235), (9, 94), (10, 187), (11, 41), (12, 91), (13, 152), (14, 194), (15, 186), (16, 72), (17, 138), (18, 142), (19, 144), (20, 148)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r9Value] at hCert
    linear_combination hCert

private noncomputable def r10 : (ZMod 239)[X] :=
  96 + 162 * X + 192 * X ^ 2 + 145 * X ^ 3 + 5 * X ^ 4 + 177 * X ^ 5 + 66 * X ^ 6 + 51 * X ^ 7 + 216 * X ^ 8 + 157 * X ^ 9 + 167 * X ^ 10 + 44 * X ^ 11 + 53 * X ^ 12 + 146 * X ^ 13 + 102 * X ^ 14 + 50 * X ^ 15 + 70 * X ^ 16 + 123 * X ^ 17 + 117 * X ^ 18 + 145 * X ^ 19 + 217 * X ^ 20

private def r10Terms : Terms :=
  [(0, 96), (1, 162), (2, 192), (3, 145), (4, 5), (5, 177), (6, 66), (7, 51), (8, 216), (9, 157), (10, 167), (11, 44), (12, 53), (13, 146), (14, 102), (15, 50), (16, 70), (17, 123), (18, 117), (19, 145), (20, 217)]

private theorem r10Value : polyValue 239 r10Terms = r10 := by
  simp [r10Terms, r10, add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step10 : (AdjoinRoot.mk f r9) ^ 239 = AdjoinRoot.mk f r10 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r9 = AdjoinRoot.mk f (147 + 104 * r1 + 112 * basisPow2 + 114 * basisPow3 + 138 * basisPow4 + 154 * basisPow5 + 203 * basisPow6 + 235 * basisPow7 + 114 * basisPow8 + 94 * basisPow9 + 94 * basisPow10 + 154 * basisPow11 + 146 * basisPow12 + 171 * basisPow13 + 168 * basisPow14 + 124 * basisPow15 + 134 * basisPow16 + 154 * basisPow17 + 5 * basisPow18 + 6 * basisPow19 + 111 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (147 + 104 * X + 112 * X ^ 2 + 114 * X ^ 3 + 138 * X ^ 4 + 154 * X ^ 5 + 203 * X ^ 6 + 235 * X ^ 7 + 114 * X ^ 8 + 94 * X ^ 9 + 94 * X ^ 10 + 154 * X ^ 11 + 146 * X ^ 12 + 171 * X ^ 13 + 168 * X ^ 14 + 124 * X ^ 15 + 134 * X ^ 16 + 154 * X ^ 17 + 5 * X ^ 18 + 6 * X ^ 19 + 111 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  have hCert : polyValue 239 (((((((((((((((((((([(0, 147)] ++ timesList [(0, 104)] r1Terms) ++ timesList [(0, 112)] basisPow2Terms) ++ timesList [(0, 114)] basisPow3Terms) ++ timesList [(0, 138)] basisPow4Terms) ++ timesList [(0, 154)] basisPow5Terms) ++ timesList [(0, 203)] basisPow6Terms) ++ timesList [(0, 235)] basisPow7Terms) ++ timesList [(0, 114)] basisPow8Terms) ++ timesList [(0, 94)] basisPow9Terms) ++ timesList [(0, 94)] basisPow10Terms) ++ timesList [(0, 154)] basisPow11Terms) ++ timesList [(0, 146)] basisPow12Terms) ++ timesList [(0, 171)] basisPow13Terms) ++ timesList [(0, 168)] basisPow14Terms) ++ timesList [(0, 124)] basisPow15Terms) ++ timesList [(0, 134)] basisPow16Terms) ++ timesList [(0, 154)] basisPow17Terms) ++ timesList [(0, 5)] basisPow18Terms) ++ timesList [(0, 6)] basisPow19Terms) ++ timesList [(0, 111)] basisPow20Terms) =
      polyValue 239 r10Terms :=
    checked_poly 44 (by decide) (by decide) (by decide)
  exact congrArg (AdjoinRoot.mk f) (by
    simpa only [poly_append, poly_mul, poly_const, Nat.cast_ofNat, Nat.cast_one, r1Value, basisPow2Value, basisPow3Value, basisPow4Value, basisPow5Value, basisPow6Value, basisPow7Value, basisPow8Value, basisPow9Value, basisPow10Value, basisPow11Value, basisPow12Value, basisPow13Value, basisPow14Value, basisPow15Value, basisPow16Value, basisPow17Value, basisPow18Value, basisPow19Value, basisPow20Value, r10Value] using hCert)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob10 : AdjoinRoot.mk f (X ^ (239 ^ 10)) = AdjoinRoot.mk f r10 := by
  exact frobenius_succ (k := 9) frob9 step10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime10 : IsCoprime f (X ^ (239 ^ 10) - X) := by
  refine coprime_of_remainder (r := r10 - X) ?_ ?_
  · simp only [map_sub, frob10]
  · refine ⟨polyValue 239 [(0, 146), (1, 189), (2, 178), (3, 164), (4, 130), (5, 63), (6, 166), (7, 129), (8, 154), (9, 52), (10, 195), (11, 23), (12, 141), (13, 74), (14, 217), (15, 145), (16, 186), (17, 202), (18, 127), (19, 74)], polyValue 239 [(0, 177), (1, 214), (2, 81), (3, 230), (4, 115), (5, 89), (6, 87), (7, 173), (8, 160), (9, 58), (10, 228), (11, 147), (12, 210), (13, 60), (14, 167), (15, 72), (16, 102), (17, 144), (18, 86), (19, 180), (20, 112)], ?_⟩
    have hCert : polyValue 239 (timesList [(0, 146), (1, 189), (2, 178), (3, 164), (4, 130), (5, 63), (6, 166), (7, 129), (8, 154), (9, 52), (10, 195), (11, 23), (12, 141), (13, 74), (14, 217), (15, 145), (16, 186), (17, 202), (18, 127), (19, 74)] fTerms ++
        timesList [(0, 177), (1, 214), (2, 81), (3, 230), (4, 115), (5, 89), (6, 87), (7, 173), (8, 160), (9, 58), (10, 228), (11, 147), (12, 210), (13, 60), (14, 167), (15, 72), (16, 102), (17, 144), (18, 86), (19, 180), (20, 112)] r10Terms) =
        polyValue 239 ([(0, 1)] ++ timesList [(0, 177), (1, 214), (2, 81), (3, 230), (4, 115), (5, 89), (6, 87), (7, 173), (8, 160), (9, 58), (10, 228), (11, 147), (12, 210), (13, 60), (14, 167), (15, 72), (16, 102), (17, 144), (18, 86), (19, 180), (20, 112)] [(1, 1)]) :=
      checked_poly 44 (by decide) (by decide) (by decide)
    simp only [poly_append, poly_mul, poly_const, poly_X, Nat.cast_one, fValue, r10Value] at hCert
    linear_combination hCert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_degree : f.natDegree = 21 := by
  unfold f
  compute_degree!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_monic : f.Monic := by
  unfold f
  monicity!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_irred : Irreducible f := by
  apply irreducible_of_frobenius_coprime (n := 21) cert_monic cert_degree (by decide)
  intro d hd hu
  have hu' : d ≤ 10 := hu
  interval_cases d
  · exact frob_coprime1
  · exact frob_coprime2
  · exact frob_coprime3
  · exact frob_coprime4
  · exact frob_coprime5
  · exact frob_coprime6
  · exact frob_coprime7
  · exact frob_coprime8
  · exact frob_coprime9
  · exact frob_coprime10

set_option maxRecDepth 8192 in
private theorem coeff_certificate : ∀ i : Fin 22,
    (sunCoefficient 21 (21 - i.val) : ZMod 239) =
      (#[ 157, 60, 178, 181, 36, 62, 220, 12, 56, 96, 130, 182, 129, 107, 168, 191, 210, 69, 25, 27, 165, 1 ] : Array (ZMod 239))[i.val]! := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem map_reverse : (sunReverse 21).map (Int.castRingHom (ZMod 239)) = f := by
  ext i
  rw [Polynomial.coeff_map, sunReverse_coeff]
  by_cases hi : i ≤ 21
  · rw [if_pos hi]
    change (((sunCoefficient 21 (21 - i) : ℤ) : ZMod 239)) = _
    rw [Int.cast_natCast, coeff_certificate ⟨i, by omega⟩]
    interval_cases i <;> norm_num [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · rw [if_neg hi, map_zero]
    have hz : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [cert_degree]; omega : f.natDegree < i)
    exact hz.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem certified : Irreducible (OMA.S_oeis_a002893.g 21) := by
  refine irreducible_from_reverse 21 (Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 239)) (sunReverse 21) (sunReverse_monic 21) ?_)
  rw [map_reverse]
  exact cert_irred

end A002893FiniteCertificates.Degree21

namespace OMA.R_oeis_a002893_R2_H3_R1_H2_R1

/-- Larger odd composite degrees whose second binary digit is zero. -/
def H1 : Prop := ∀ n : ℕ, 27 < n → n % 4 = 1 →
    (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ m : ℕ, 1 ≤ m → n ≠ 2 ^ m + 1) →
    Irreducible (OMA.S_oeis_a002893.g n)

/-- Larger odd composite degrees whose second binary digit is one. -/
def H2 : Prop := ∀ n : ℕ, 27 < n → n % 4 = 3 →
    (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ m : ℕ, 1 ≤ m → n ≠ 2 ^ m + 1) →
    Irreducible (OMA.S_oeis_a002893.g n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a002893_R2_H3_R1.H2 := by
  intro hOne hThree n hnOdd hnLarge hnPower hnBinary
  have hnOdd' := Nat.odd_iff.mp hnOdd
  by_cases hn : 27 < n
  · rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with hmod | hmod
    · exact hOne n hn hmod hnPower hnBinary
    · exact hThree n hn hmod hnPower hnBinary
  · have hnle : n ≤ 27 := by omega
    interval_cases n <;> first
    | exact A002893FiniteCertificates.Degree15.certified
    | exact A002893FiniteCertificates.Degree21.certified
    | (exfalso; omega)
    | exact (hnPower 3 0 (by decide) (by decide)).elim
    | exact (hnPower 5 0 (by decide) (by decide)).elim
    | exact (hnPower 7 0 (by decide) (by decide)).elim
    | exact (hnPower 3 1 (by decide) (by decide)).elim
    | exact (hnPower 11 0 (by decide) (by decide)).elim
    | exact (hnPower 13 0 (by decide) (by decide)).elim
    | exact (hnPower 17 0 (by decide) (by decide)).elim
    | exact (hnPower 19 0 (by decide) (by decide)).elim
    | exact (hnPower 23 0 (by decide) (by decide)).elim
    | exact (hnPower 5 1 (by decide) (by decide)).elim
    | exact (hnPower 3 2 (by decide) (by decide)).elim

end OMA.R_oeis_a002893_R2_H3_R1_H2_R1
