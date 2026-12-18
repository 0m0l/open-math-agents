import OMAReductions.R_mo_296279_R1
import Mathlib

/-!
# The plane stable image theorem

We prove the two-variable case of the stable image theorem of Shpilrain and
Yu. In each iterated image choose a Jacobian pair P,Q minimizing the sum of
the graded lexicographic leading exponents. A shear rules out an integral
multiple of the smaller leading exponent.

In an expansion of H in P,Q the leading term can cancel. At a tie, let b be
the smallest Q-exponent among the terms at maximum weight. The operator
    H ↦ Q J(P,H) − b J(P,Q) H
kills those terms with Q-exponent b while preserving a term of maximum
weight. The gap between tied exponents absorbs the degree cost. This bounds
the smaller generator's degree by three times the degree of any nonconstant H.

Truncate at this bound for a nonconstant H of least degree common to all the
images. The truncated spaces stabilize. If the second generator stays large,
the first generator must be affine in H. In both cases two successive images
coincide, contradicting injectivity and failure of surjectivity.
-/

open OMA.S_mo_296279
open MvPolynomial MonomialOrder
open scoped MonomialOrder

noncomputable section
namespace Plane
variable {k : Type} [Field k] [CharZero k]

abbrev B (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev End₂ (k : Type) [Field k] := B k →ₐ[k] B k
abbrev Exp₂ := Fin 2 →₀ ℕ

def J (P Q : B k) : B k := pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q
def Good (P Q : B k) := ∃ c : k, c ≠ 0 ∧ J P Q = C c
def gen (P Q : B k) : End₂ k := aeval ![P,Q]
def Reduced (P Q : B k) :=
  Good P Q ∧ P.totalDegree ≤ Q.totalDegree ∧
  ∀ t : ℕ, degLex.degree Q ≠ t • degLex.degree P

def term (P Q : B k) (w : Exp₂) (c : k) : B k := C c * P ^ (w 0) * Q ^ (w 1)
def wt (P Q : B k) (w : Exp₂) :=
  degLex.toSyn ((w 0) • degLex.degree P + (w 1) • degLex.degree Q)

def small (P Q H : B k) : Prop :=
  P.totalDegree ≤ 3 * H.totalDegree ∧
  (3 * H.totalDegree < Q.totalDegree → H.totalDegree ≤ P.totalDegree →
    ∃ a b : k, a ≠ 0 ∧ H = C a * P + C b)

omit [CharZero k] in
@[simp] theorem gen_zero (P Q : B k) : gen P Q (X 0) = P := by simp [gen]
omit [CharZero k] in
@[simp] theorem gen_one (P Q : B k) : gen P Q (X 1) = Q := by simp [gen]

omit [CharZero k] in
theorem gen_self (f : End₂ k) : gen (f (X 0)) (f (X 1)) = f := by
  ext i
  fin_cases i <;> simp


-- The next four lemmas are adapted from the merged reduction, lines 165–244.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-296279.R1.lean#L165-L244
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the License).
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
private theorem pderiv_algHom {k : Type} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (p : MvPolynomial (Fin n) k) (i : Fin n) :
    pderiv i (f p) = ∑ j : Fin n, pderiv i (f (X j)) * f (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show f (C a) = C a from f.commutes a]
    simp
  | add p q hp hq =>
    simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, hp, map_add, mul_add, ← mul_assoc,
      ← Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    trans ∑ l : Fin n, if l = j then f p * pderiv i (f (X j)) else 0
    · simp
    · apply Finset.sum_congr rfl
      intro l _
      by_cases h : l = j
      · subst l
        simp [mul_comm]
      · simp [h, pderiv_X_of_ne (Ne.symm h)]

private theorem totalDegree_pderiv_lt {k : Type} [Field k] {n : ℕ}
    {p : MvPolynomial (Fin n) k} {i : Fin n} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun d : Fin n →₀ ℕ => d.sum fun _ e => e)
  have hc : coeff (a + Finsupp.single i 1) p ≠ 0 := by
    have hs := mem_support_iff.mp ha
    rw [coeff_pderiv] at hs
    exact left_ne_zero_of_mul hs
  have ht := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at ht
  change ((pderiv i p).support.sup _) < _
  rw [ha']
  omega

private theorem eq_constant_of_pderiv_zero {k : Type} [Field k] [CharZero k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (h : ∀ i, pderiv i p = 0) :
    p = C (coeff 0 p) := by
  classical
  ext a
  by_cases ha : a = 0
  · subst a
    simp
  · rw [coeff_C, if_neg (Ne.symm ha)]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hn
      exact ha (Finsupp.ext hn)
    let b := a - Finsupp.single i 1
    have hba : b + Finsupp.single i 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    have he := congrArg (coeff b) (h i)
    rw [coeff_pderiv, coeff_zero, hba] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero (b i))

private theorem injective_of_invertible_jacobian {k : Type} [Field k] [CharZero k] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hj : HasInvertibleJacobian f) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun p => ?_
  obtain ⟨c, hc, hj⟩ := hj
  have hu : IsUnit (jacobianMatrix f) := (Matrix.isUnit_iff_isUnit_det _).2
    (hj.symm ▸ (isUnit_iff_ne_zero.2 hc).map (C : k →+* MvPolynomial (Fin n) k))
  induction p using WellFounded.induction (measure totalDegree).wf with
  | h p ih =>
    intro hp
    have hd : (jacobianMatrix f).mulVec (fun i => f (pderiv i p)) = 0 := by
      ext i
      simp [jacobianMatrix, Matrix.mulVec, dotProduct, ← pderiv_algHom f p i, hp]
    have hdz := Matrix.mulVec_injective_of_isUnit hu (hd.trans (Matrix.mulVec_zero _).symm)
    have hderiv (i : Fin n) : pderiv i p = 0 := by
      by_contra h
      exact h (ih _ (totalDegree_pderiv_lt h) (congrFun hdz i))
    have he := eq_constant_of_pderiv_zero p hderiv
    rw [he, show f (C (coeff 0 p)) = C (coeff 0 p) from f.commutes _] at hp
    exact he.trans hp

omit [CharZero k] in
theorem good_pos {P Q : B k} (h : Good P Q) : 0 < P.totalDegree ∧ 0 < Q.totalDegree := by
  obtain ⟨c,hc,hJ⟩ := h
  have hn : J P Q ≠ 0 := by rw [hJ]; exact C_ne_zero.mpr hc
  constructor <;> apply Nat.pos_of_ne_zero <;> intro he
  · rw [totalDegree_eq_zero_iff_eq_C.mp he] at hn
    simp [J] at hn
  · rw [totalDegree_eq_zero_iff_eq_C.mp he] at hn
    simp [J] at hn

theorem good_inj (f : End₂ k) (h : Good (f (X 0)) (f (X 1))) : Function.Injective f := by
  obtain ⟨c,hc,hJ⟩ := h
  refine injective_of_invertible_jacobian f ⟨c,hc,?_⟩
  simpa only [jacobianMatrix,Matrix.det_fin_two,Matrix.of_apply,J,mul_comm] using hJ

omit [CharZero k] in
theorem J_map (f : End₂ k) (P Q : B k) : J (f P) (f Q) = J (f (X 0)) (f (X 1)) * f (J P Q) := by
  unfold J
  rw [pderiv_algHom f P 0, pderiv_algHom f P 1, pderiv_algHom f Q 0, pderiv_algHom f Q 1]
  simp only [Fin.sum_univ_two, map_mul, map_sub]
  ring

omit [CharZero k] in
theorem J_right (P Q H : B k) : J P (gen P Q H) = J P Q * gen P Q (pderiv 1 H) := by
  have h : J (X 0) H = pderiv 1 H := by simp [J]
  simpa only [gen_zero, gen_one, h] using J_map (gen P Q) (X 0) H



/- A swap and a triangular change of generators preserve the range. -/

omit [CharZero k] in
private theorem gen_range_le {P Q : B k} (f : End₂ k) (U V : B k)
    (hu : f U = P) (hv : f V = Q) : (gen P Q).range ≤ f.range := by
  have he : gen P Q = f.comp (gen U V) := by
    ext i
    fin_cases i <;> simp [hu, hv]
  rw [he]
  exact AlgHom.range_comp_le_range _ _

omit [CharZero k] in
private theorem swap_pair {P Q : B k} (h : Good P Q) :
    Good Q P ∧ (gen Q P).range = (gen P Q).range := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨⟨-c, neg_ne_zero.mpr hc, ?_⟩, le_antisymm ?_ ?_⟩
  · rw [map_neg, ← he]
    unfold J
    ring
  · exact gen_range_le _ (X 1) (X 0) (gen_one P Q) (gen_zero P Q)
  · exact gen_range_le _ (X 1) (X 0) (gen_one Q P) (gen_zero Q P)

omit [CharZero k] in
private theorem shear_pair {P Q : B k} (h : Good P Q) (a : k) (t : ℕ) :
    Good P (Q - C a * P ^ t) ∧ (gen P (Q - C a * P ^ t)).range = (gen P Q).range := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨⟨c, hc, ?_⟩, le_antisymm ?_ ?_⟩
  · rw [← he]
    simp only [J, map_sub, pderiv_C_mul, pderiv_pow]
    ring
  · refine gen_range_le _ (X 0) (X 1 - C a * X 0 ^ t) (gen_zero _ _) ?_
    simp [gen]
  · refine gen_range_le _ (X 0) (X 1 + C a * X 0 ^ t) (gen_zero _ _) ?_
    simp [gen]

omit [CharZero k] in
private theorem red_degree_lt {Q R : B k}
    (hne : Q - R ≠ 0) (hd : degLex.degree R = degLex.degree Q)
    (hc : degLex.leadingCoeff R = degLex.leadingCoeff Q) :
    degLex.toSyn (degLex.degree (Q - R)) < degLex.toSyn (degLex.degree Q) := by
  apply lt_of_le_of_ne
  · simpa only [hd, sup_idem] using degLex.degree_sub_le (f := Q) (g := R)
  · intro he
    have hn := degLex.coeff_degree_ne_zero_iff.mpr hne
    rw [degLex.toSyn.injective he, coeff_sub] at hn
    rw [leadingCoeff, leadingCoeff, hd] at hc
    exact hn (sub_eq_zero.mpr hc.symm)

/- Minimise the sum in the ordered copy of the exponent monoid. Swapping the
   generators preserves this sum, and a shear can lower either exponent. -/

omit [CharZero k] in
theorem reduced_pair (f : End₂ k) (h : Good (f (X 0)) (f (X 1))) :
    ∃ P Q : B k, Reduced P Q ∧ (gen P Q).range = f.range := by
  let d (P : B k) := degLex.toSyn (degLex.degree P)
  let S : Set (degLex (σ := Fin 2)).syn :=
    {m | ∃ P Q : B k, Good P Q ∧ (gen P Q).range = f.range ∧ d P + d Q = m}
  have hs : S.Nonempty :=
    ⟨_, f (X 0), f (X 1), h, by rw [gen_self], rfl⟩
  obtain ⟨m, ⟨U, V, hg, hr, hm⟩, hmin⟩ := wellFounded_lt.has_min S hs
  have hex : ∃ P Q : B k, Good P Q ∧ (gen P Q).range = f.range ∧
      d P + d Q = m ∧ P.totalDegree ≤ Q.totalDegree := by
    rcases le_total U.totalDegree V.totalDegree with huv | hvu
    · exact ⟨U, V, hg, hr, hm, huv⟩
    · obtain ⟨hg', hr'⟩ := swap_pair hg
      exact ⟨V, U, hg', hr'.trans hr, (add_comm _ _).trans hm, hvu⟩
  obtain ⟨P, Q, hPQ, hR, hM, hle⟩ := hex
  refine ⟨P, Q, ⟨hPQ, hle, ?_⟩, hR⟩
  intro t ht
  have hp : P ≠ 0 := by
    rintro rfl
    simpa using (good_pos hPQ).1
  have hq : Q ≠ 0 := by
    rintro rfl
    simpa using (good_pos hPQ).2
  let a := degLex.leadingCoeff Q / degLex.leadingCoeff P ^ t
  have hp' : degLex.leadingCoeff P ^ t ≠ 0 :=
    pow_ne_zero t (degLex.leadingCoeff_ne_zero_iff.mpr hp)
  have ha : a ≠ 0 := div_ne_zero (degLex.leadingCoeff_ne_zero_iff.mpr hq) hp'
  obtain ⟨hg', hr'⟩ := shear_pair hPQ a t
  apply hmin _ ⟨P, Q - C a * P ^ t, hg', hr'.trans hR, rfl⟩
  rw [← hM]
  apply add_lt_add_right
  apply red_degree_lt
  · intro he
    have := (good_pos hg').2
    simp [he] at this
  · rw [degree_mul (C_ne_zero.mpr ha) (pow_ne_zero _ hp), degree_C, zero_add,
      degree_pow, ht]
  · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
    exact div_mul_cancel₀ _ hp'



omit [CharZero k] in
theorem expand_gen (P Q H : B k) : gen P Q H = ∑ w ∈ H.support, term P Q w (coeff w H) := by
  conv_lhs => rw [H.as_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [monomial_fin_two, map_mul, map_mul, map_pow, map_pow, gen_zero, gen_one]
  rw [gen, aeval_C]
  rfl

omit [CharZero k] in
/-- Adding terms of strictly smaller weight leaves the leading exponent unchanged. -/
theorem unique_degree {P Q : B k} (hp : Good P Q) (s : Finset Exp₂) (a : Exp₂ → k)
    (ha : ∀ i ∈ s, a i ≠ 0) (w : Exp₂) (hw : w ∈ s)
    (hm : ∀ i ∈ s, i ≠ w → wt P Q i < wt P Q w) :
    (∑ i ∈ s, term P Q i (a i)).totalDegree = w 0 * P.totalDegree + w 1 * Q.totalDegree := by
  obtain ⟨hp₀, hq₀⟩ := good_pos hp
  have hnP : P ≠ 0 := by rintro rfl; simp at hp₀
  have hnQ : Q ≠ 0 := by rintro rfl; simp at hq₀
  have hdeg (i : Exp₂) (hi : i ∈ s) :
      degLex.degree (term P Q i (a i)) =
        (i 0) • degLex.degree P + (i 1) • degLex.degree Q := by
    have hc : (C (a i) : B k) ≠ 0 := C_ne_zero.mpr (ha i hi)
    have hu := pow_ne_zero (i 0) hnP
    rw [term, degLex.degree_mul (mul_ne_zero hc hu) (pow_ne_zero _ hnQ),
        degLex.degree_mul hc hu, degLex.degree_C, zero_add, degLex.degree_pow, degLex.degree_pow]
  have htop : degLex.degree (∑ i ∈ s, term P Q i (a i)) =
      degLex.degree (term P Q w (a w)) := by
    rw [← Finset.add_sum_erase _ _ hw]
    refine Finset.induction_on' (s.erase w) ?_ ?_
    · rw [Finset.sum_empty, add_zero]
    · intro i t hi _ hit ih
      obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
      rw [Finset.sum_insert hit, add_left_comm, degLex.degree_add_eq_right_of_lt, ih]
      rw [ih, hdeg i his, hdeg w hw]
      exact hm i his hne
  rw [← degree_degLexDegree, htop, hdeg w hw, map_add, map_nsmul, map_nsmul,
      degree_degLexDegree, degree_degLexDegree, smul_eq_mul, smul_eq_mul]


/- An elementary degree estimate for a reduced Keller pair. On a monomial
   PᵃQᵇ the operator Q J(P, ·) acts by c b. We can therefore remove a
   leading term of a chosen Q exponent without expanding P and Q. -/
-- The support calculation adapts totalDegree_pderiv_lt from reductions/mo-296279.R1.lean.
omit [CharZero k] in
private theorem tie_partial_bound (P : B k) (i : Fin 2) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro u hu
  have hc : coeff (u + Finsupp.single i 1) P ≠ 0 := by
    have hs := mem_support_iff.mp hu
    rw [coeff_pderiv] at hs
    exact left_ne_zero_of_mul hs
  have ht := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at ht
  exact (Nat.le_succ _).trans ht

omit [CharZero k] in
private theorem tie_degree_step (P Q H : B k) (b : k) :
    (Q * J P H - C b * H).totalDegree ≤ H.totalDegree + P.totalDegree + Q.totalDegree := by
  have hJ : (J P H).totalDegree ≤ P.totalDegree + H.totalDegree := by
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add (tie_partial_bound P _) (tie_partial_bound H _))
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add (tie_partial_bound P _) (tie_partial_bound H _))
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    omega
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C]
    omega

omit [CharZero k] in
private theorem tie_eigenvalue {P Q : B k} {c : k} (hj : J P Q = C c)
    (w : Exp₂) (a : k) :
    Q * J P (term P Q w a) = C (c * w 1) * term P Q w a := by
  rw [map_mul, ← hj, map_natCast]
  unfold J term
  simp only [pderiv_mul, pderiv_pow, pderiv_C]
  cases h : w 1 with
  | zero => simp only [Nat.cast_zero, pow_zero]; ring
  | succ b => simp only [Nat.succ_sub_one, pow_succ]; ring

omit [CharZero k] in
private theorem tie_apply {P Q : B k} {c : k} (hj : J P Q = C c)
    (s : Finset Exp₂) (a : Exp₂ → k) (b : ℕ) :
    (∑ i ∈ s.filter (fun i => i 1 ≠ b),
      term P Q i (c * ((i 1 : k) - b) * a i)) =
    Q * J P (∑ i ∈ s, term P Q i (a i)) - C (c * b) * (∑ i ∈ s, term P Q i (a i)) := by
  rw [Finset.sum_filter]
  have addJ : J P (∑ i ∈ s, term P Q i (a i)) = ∑ i ∈ s, J P (term P Q i (a i)) := by
    simp only [J, map_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [addJ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [tie_eigenvalue hj]
  by_cases hi : i 1 = b
  · simp [hi]
  · rw [if_pos hi]
    simp only [term, map_mul, map_sub]
    ring

omit [CharZero k] in
private theorem tie_weight_le {P Q : B k} {i j : Exp₂} (h : wt P Q i ≤ wt P Q j) :
    i 0 * P.totalDegree + i 1 * Q.totalDegree ≤ j 0 * P.totalDegree + j 1 * Q.totalDegree := by
  have hh : Finsupp.degree (i 0 • degLex.degree P + i 1 • degLex.degree Q) ≤
      Finsupp.degree (j 0 • degLex.degree P + j 1 • degLex.degree Q) :=
    Finsupp.DegLex.monotone_degree h
  simpa only [map_add, map_nsmul, degree_degLexDegree, smul_eq_mul] using hh

/- If two terms of the same weight have Q-exponents differing by r, then
   t times the leading exponent of P equals r times that of Q.
   Reducedness rules out r = 1 and t = r, giving t ≥ 3 and r ≥ 2. -/
omit [CharZero k] in
private theorem tie_gap {P Q : B k} (hp : Reduced P Q) {w i : Exp₂}
    (hi : wt P Q w = wt P Q i) (hne : i ≠ w) (hb : w 1 ≤ i 1) :
    w 1 < i 1 ∧ 3 * (w 1 * Q.totalDegree) + 3 * P.totalDegree + 4 * Q.totalDegree ≤
      3 * (i 1 * Q.totalDegree) := by
  obtain ⟨hm, hn⟩ := good_pos hp.1
  have heq := le_antisymm (tie_weight_le hi.le) (tie_weight_le hi.ge)
  have hlt : w 1 < i 1 := by
    refine lt_of_le_of_ne hb ?_
    intro e
    rw [e] at heq
    have e' : w 0 = i 0 := Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel heq)
    apply hne
    ext j
    fin_cases j
    · exact e'.symm
    · exact e.symm
  have hlt' : i 0 < w 0 := by
    apply Nat.lt_of_mul_lt_mul_right (a := P.totalDegree)
    have h := Nat.mul_lt_mul_of_pos_right hlt hn
    omega
  let t := w 0 - i 0
  let r := i 1 - w 1
  have hr : r ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
  have hvec : t • degLex.degree P = r • degLex.degree Q := by
    have hv : w 0 • degLex.degree P + w 1 • degLex.degree Q =
        i 0 • degLex.degree P + i 1 • degLex.degree Q := degLex.toSyn.injective hi
    have hs : t • degLex.degree P + (i 0 • degLex.degree P + w 1 • degLex.degree Q) =
        r • degLex.degree Q + (i 0 • degLex.degree P + w 1 • degLex.degree Q) := by
      rw [← add_assoc, ← add_smul, show t + i 0 = w 0 from Nat.sub_add_cancel hlt'.le,
        add_left_comm (r • _), ← add_smul, show r + w 1 = i 1 from Nat.sub_add_cancel hlt.le]
      exact hv
    exact add_right_cancel hs
  have hL : t * P.totalDegree = r * Q.totalDegree := by
    simp only [t, r, Nat.sub_mul]
    omega
  have hrt : r ≤ t := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [hL]
    exact Nat.mul_le_mul_left r hp.2.1
  have hr1 : r ≠ 1 := by
    intro e
    apply hp.2.2 t
    simpa only [e, one_smul] using hvec.symm
  have hne' : r ≠ t := by
    intro e
    rw [← e] at hvec
    apply hp.2.2 1
    rw [one_smul]
    exact nsmul_right_injective hr hvec.symm
  have h3 := Nat.mul_le_mul_right P.totalDegree (show 3 ≤ t by omega)
  have h2 := Nat.mul_le_mul_right Q.totalDegree (show 2 ≤ r by omega)
  have he : r * Q.totalDegree + w 1 * Q.totalDegree = i 1 * Q.totalDegree := by
    rw [← Nat.add_mul, show r + w 1 = i 1 from Nat.sub_add_cancel hlt.le]
  exact ⟨hlt, by omega⟩

omit [CharZero k] in
private theorem tie_select {P Q : B k} (s : Finset Exp₂) (v : Exp₂)
    (hv : v ∈ s) (hmax : ∀ i ∈ s, wt P Q i ≤ wt P Q v) :
    ∃ w ∈ s, wt P Q w = wt P Q v ∧ (∀ i ∈ s, wt P Q i ≤ wt P Q w) ∧
      ∀ i ∈ s, wt P Q i = wt P Q w → w 1 ≤ i 1 := by
  let t := s.filter (fun i => wt P Q i = wt P Q v)
  have ht : t.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image t (fun i => i 1) ht
  obtain ⟨hws, he⟩ := Finset.mem_filter.mp hw
  refine ⟨w, hws, he, ?_, ?_⟩
  · intro i hi
    rw [he]
    exact hmax i hi
  · intro i hi hiw
    exact hmin i (Finset.mem_filter.mpr ⟨hi, hiw.trans he⟩)

/- Select the least Q-exponent among terms attaining the maximum weight.
   Its contribution to total degree is a lower bound even with cancellation.
   In the tie case we retain enough slack to prove the second bound as well. -/
private theorem tie_bound_at {P Q : B k} (hp : Reduced P Q) (s : Finset Exp₂)
    (a : Exp₂ → k) (ha : ∀ i ∈ s, a i ≠ 0) (w : Exp₂) (hs : w ∈ s)
    (hmax : ∀ i ∈ s, wt P Q i ≤ wt P Q w)
    (hmin : ∀ i ∈ s, wt P Q i = wt P Q w → w 1 ≤ i 1) :
    w 1 * Q.totalDegree ≤ (∑ i ∈ s, term P Q i (a i)).totalDegree ∧
      ((∃ i ∈ s, 0 < i 1) → Q.totalDegree ≤ 3 * (∑ i ∈ s, term P Q i (a i)).totalDegree) := by
  induction s using Finset.strongInductionOn generalizing a w with
  | _ s ih =>
    by_cases hu : ∀ i ∈ s, i ≠ w → wt P Q i < wt P Q w
    · rw [unique_degree hp.1 s a ha w hs hu]
      refine ⟨by omega, ?_⟩
      rintro ⟨i, hi, hip⟩
      have hw := tie_weight_le (hmax i hi)
      have h := Nat.mul_le_mul_right Q.totalDegree (show 1 ≤ i 1 from hip)
      omega
    · push Not at hu
      obtain ⟨v, hv, hne, hge⟩ := hu
      have he := le_antisymm (hmax v hv) hge
      have hvgt := (tie_gap hp he.symm hne (hmin v hv he)).1
      obtain ⟨c, hc, hj⟩ := hp.1
      let t := s.filter (fun i => i 1 ≠ w 1)
      let a' : Exp₂ → k := fun i => c * ((i 1 : k) - (w 1 : k)) * a i
      have ht : t ⊂ s :=
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨w, hs, by simp⟩
      have hvt : v ∈ t := Finset.mem_filter.mpr ⟨hv, hvgt.ne'⟩
      have hmt : ∀ i ∈ t, wt P Q i ≤ wt P Q v := by
        intro i hi
        rw [he]
        exact hmax i (Finset.mem_filter.mp hi).1
      obtain ⟨u, hut, hue, hmaxt, hmint⟩ := tie_select t v hvt hmt
      obtain ⟨hus, hune⟩ := Finset.mem_filter.mp hut
      have huw := hue.trans he
      have hnu : u ≠ w := fun e => hune (congrArg (fun f : Exp₂ => f 1) e)
      have hgap := (tie_gap hp huw.symm hnu (hmin u hus huw)).2
      have ha' : ∀ i ∈ t, a' i ≠ 0 := by
        intro i hi
        obtain ⟨him, hib⟩ := Finset.mem_filter.mp hi
        exact mul_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr (by exact_mod_cast hib))) (ha i him)
      have ihb := (ih t ht a' ha' u hut hmaxt hmint).1
      unfold t a' at ihb
      rw [tie_apply hj] at ihb
      have bd := ihb.trans (tie_degree_step P Q _ _)
      exact ⟨by omega, fun _ => by omega⟩

theorem term_bound {P Q : B k} (hp : Reduced P Q) (s : Finset Exp₂)
    (a : Exp₂ → k) (ha : ∀ i ∈ s, a i ≠ 0) (hw : ∃ i ∈ s, 0 < i 1) :
    Q.totalDegree ≤ 3 * (∑ i ∈ s, term P Q i (a i)).totalDegree := by
  have hne : s.Nonempty := hw.imp (fun _ hi => hi.1)
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s (wt P Q) hne
  obtain ⟨w, hs, _, hmax', hmin⟩ := tie_select s v hv hmax
  exact (tie_bound_at hp s a ha w hs hmax' hmin).2 hw


/-- In a reduced generating pair, a small nonconstant element bounds the
first degree. If the second degree is too large for any term involving Q,
the element is affine in P as soon as its degree is at most that of P. -/
theorem small_gen {P Q H : B k} (hp : Reduced P Q) (hm : H ∈ (gen P Q).range)
    (hc : 0 < H.totalDegree) : small P Q H := by
  obtain ⟨G, rfl⟩ := hm
  change 0 < (gen P Q G).totalDegree at hc
  change small P Q (gen P Q G)
  have ha : ∀ i ∈ G.support, coeff i G ≠ 0 :=
    fun _ hi => mem_support_iff.mp hi
  by_cases hQ : ∃ i ∈ G.support, 0 < i 1
  · have h := term_bound hp G.support (fun i => coeff i G) ha hQ
    rw [← expand_gen P Q G] at h
    exact ⟨hp.2.1.trans h, fun hlt => (hlt.not_ge h).elim⟩
  have hz : ∀ i ∈ G.support, i 1 = 0 := by
    intro i hi
    exact Nat.eq_zero_of_not_pos fun h => hQ ⟨i,hi,h⟩
  have hne : G.support.Nonempty := by
    by_contra h
    rw [expand_gen P Q G, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty,
      totalDegree_zero] at hc
    exact Nat.lt_irrefl _ hc
  obtain ⟨w, hw, hmax⟩ := G.support.exists_max_image (fun w => w 0) hne
  have hlt : ∀ i ∈ G.support, i ≠ w → i 0 < w 0 := by
    intro i hi ine
    refine lt_of_le_of_ne (hmax i hi) fun he => ine ?_
    ext j
    fin_cases j
    · exact he
    · exact (hz i hi).trans (hz w hw).symm
  have hpos := (good_pos hp.1).1
  have hwgt : ∀ i ∈ G.support, i ≠ w → wt P Q i < wt P Q w := by
    intro i hi ine
    simp only [wt, hz i hi, hz w hw, zero_smul, add_zero]
    apply lt_of_not_ge
    intro h
    have hc' : Finsupp.degree (w 0 • degLex.degree P) ≤
        Finsupp.degree (i 0 • degLex.degree P) := Finsupp.DegLex.monotone_degree h
    simp only [map_nsmul, degree_degLexDegree, smul_eq_mul] at hc'
    exact (Nat.mul_lt_mul_of_pos_right (hlt i hi ine) hpos).not_ge hc'
  have hd := unique_degree hp.1 G.support (fun i => coeff i G) ha w hw hwgt
  rw [← expand_gen P Q G, hz w hw, zero_mul, add_zero] at hd
  have hwp : 0 < w 0 := (Nat.mul_pos_iff_of_pos_right hpos).mp (hd ▸ hc)
  have hlo : P.totalDegree ≤ (gen P Q G).totalDegree := by
    rw [hd]
    exact Nat.le_mul_of_pos_left _ hwp
  refine ⟨by omega, ?_⟩
  intro _ hle
  have hw1 : w 0 = 1 := by
    apply le_antisymm _ hwp
    by_contra! h
    have hgt := Nat.mul_lt_mul_of_pos_right h hpos
    rw [one_mul] at hgt
    omega
  have hsub : G.support ⊆ ({w,0} : Finset Exp₂) := by
    intro i hi
    by_cases h : i = w
    · simp [h]
    have hi0 := hlt i hi h
    have he : i = 0 := by
      ext j
      fin_cases j
      · exact (show i 0 = 0 by omega)
      · exact hz i hi
    simp [he]
  refine ⟨coeff w G, coeff 0 G, ha w hw, ?_⟩
  rw [expand_gen, Finset.sum_subset hsub]
  · have hwne : w ≠ 0 := fun h => by simp [h] at hw1
    simp [term, hwne, hw1, hz w hw]
  · intro i _ hi
    have he : coeff i G = 0 := by
      by_contra h
      exact hi (mem_support_iff.mpr h)
    simp [term, he]


private theorem mate_support {H : B k} (hD : pderiv 1 H = 0)
    {w : Exp₂} (hw : w ∈ H.support) : w 1 = 0 := by
  by_contra hn
  have he := coeff_pderiv (i := 1) H (w - Finsupp.single 1 1)
  have hc : Finsupp.single 1 1 ≤ w := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  rw [hD, coeff_zero, tsub_add_cancel_of_le hc] at he
  have hz (n : ℕ) : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (mem_support_iff.mp hw) ((mul_eq_zero.mp he.symm).resolve_right (hz _))

omit [CharZero k] in
private theorem mate_const (P Q : B k) (e : k) : gen P Q (C e) = C e := (gen P Q).commutes e

private theorem mate_in_range {P Q H : B k} {S : Subalgebra k (B k)}
    (hp : P ∈ S) (hD : pderiv 1 H = 0) : gen P Q H ∈ S := by
  rw [expand_gen]
  apply S.sum_mem
  intro w hw
  rw [term, mate_support hD hw, pow_zero, mul_one]
  exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hp _)

omit [CharZero k] in
private theorem mate_descalar {P : B k} {S : Subalgebra k (B k)} {a : k} (ha : a ≠ 0)
    (hp : C a * P ∈ S) : P ∈ S := by
  have hC : C a⁻¹ ∈ S := S.algebraMap_mem _
  have hh := S.mul_mem hC hp
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at hh

/-- Two Jacobian pairs with nested images and affinely related first generators
generate the same subalgebra. Here we prove the missing inclusion. -/
theorem mate {P Q P' Q' : B k} (hp : Good P Q) (hp' : Good P' Q')
    (hinc : (gen P' Q').range ≤ (gen P Q).range)
    (hlin : ∃ a b : k, a ≠ 0 ∧ P' = C a * P + C b) :
    (gen P Q).range ≤ (gen P' Q').range := by
  let S := (gen P' Q').range
  have hP' : P' ∈ S := ⟨X 0, gen_zero _ _⟩
  have hQ' : Q' ∈ S := ⟨X 1, gen_one _ _⟩
  obtain ⟨H, hH⟩ := hinc hQ'
  change gen P Q H = Q' at hH
  obtain ⟨a, b, ha, hlin⟩ := hlin
  have hP : P ∈ S := by
    apply mate_descalar ha
    rw [eq_sub_of_add_eq hlin.symm]
    exact S.sub_mem hP' (S.algebraMap_mem _)
  have hinj := good_inj (gen P Q) (by simpa only [gen_zero, gen_one] using hp)
  obtain ⟨c, hc, hJ⟩ := hp
  obtain ⟨d, hd, hJ'⟩ := hp'
  let e := d / (a * c)
  have he : e ≠ 0 := div_ne_zero hd (mul_ne_zero ha hc)
  have hA : J (C a * P + C b) (gen P Q H) = C a * J P (gen P Q H) := by
    simp only [J, map_add, pderiv_C_mul, pderiv_C, add_zero]
    ring
  rw [hlin, ← hH, hA, J_right, hJ, ← mul_assoc, ← map_mul] at hJ'
  -- The Jacobian identity and injectivity give the derivative of H in the second variable.
  have hdH : pderiv 1 H = C e := by
    apply hinj
    rw [mate_const]
    have hne : (C (a * c) : B k) ≠ 0 := C_ne_zero.mpr (mul_ne_zero ha hc)
    apply mul_left_cancel₀ hne
    rw [hJ', ← map_mul, show a * c * e = d by exact mul_div_cancel₀ d (mul_ne_zero ha hc)]
  -- Subtracting the linear term in the second variable leaves a polynomial in the first.
  have hD : pderiv 1 (H - C e * X 1) = 0 := by
    rw [map_sub, hdH, pderiv_C_mul, pderiv_X_self, mul_one, sub_self]
  have hQ : Q ∈ S := by
    have hGH := mate_in_range (Q := Q) hP hD
    rw [map_sub, map_mul, mate_const, hH, gen_one] at hGH
    apply mate_descalar he
    simpa only [sub_sub_cancel] using S.sub_mem hQ' hGH
  rintro _ ⟨F, rfl⟩
  change gen P Q F ∈ S
  rw [expand_gen]
  apply S.sum_mem
  intro w _
  exact S.mul_mem (S.mul_mem (S.algebraMap_mem _) (S.pow_mem hP _)) (S.pow_mem hQ _)


/- In a descending chain, the polynomials of any fixed bounded degree
stabilize. Choose the first space of smallest dimension in the truncation. -/
omit [CharZero k] in
theorem stabilize (A : ℕ → Subalgebra k (B k)) (ha : Antitone A) (d : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ P ∈ A i, P.totalDegree ≤ d → ∀ j, P ∈ A j := by
  classical
  let V := restrictTotalDegree (Fin 2) k d
  let W (i : ℕ) := (A i).toSubmodule.comap V.subtype
  have hex : ∃ n : ℕ, ∃ i, Module.finrank k (W i) = n := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  refine ⟨N, ?_⟩
  intro i hi P hP hd j
  have pmem : P ∈ A N := ha hi hP
  rcases le_total j N with h | h
  · exact ha h pmem
  have hsub : W j ≤ W N := fun _ hx => ha h hx
  have eq : W j = W N := Submodule.eq_of_le_of_finrank_le hsub (hN.trans_le (Nat.find_min' hex ⟨j, rfl⟩))
  let p : V := ⟨P, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have hp : p ∈ W j := eq.symm ▸ (show p ∈ W N from pmem)
  exact hp

omit [CharZero k] in
theorem both_gen {P Q : B k} {S : Subalgebra k (B k)} (hp : P ∈ S) (hq : Q ∈ S) :
    (gen P Q).range ≤ S := by
  rintro _ ⟨z, rfl⟩
  change gen P Q z ∈ S
  induction z using MvPolynomial.induction_on with
  | C a => rw [show gen P Q (C a) = C a from (gen P Q).commutes a]; exact S.algebraMap_mem a
  | add p q hi hj => rw [map_add]; exact S.add_mem hi hj
  | mul_X p i hi =>
    rw [map_mul]
    apply S.mul_mem hi
    fin_cases i
    · simpa only [Fin.zero_eta, gen_zero] using hp
    · simpa using hq

theorem good_pow (f : End₂ k) (hf : Good (f (X 0)) (f (X 1))) (i : ℕ) :
    Good ((f ^ i) (X 0)) ((f ^ i) (X 1)) := by
  induction i with
  | zero =>
    rw [pow_zero]
    change Good (X 0 : B k) (X 1)
    exact ⟨1, one_ne_zero, by simp [J]⟩
  | succ i ih =>
    obtain ⟨a, ha, e⟩ := hf
    obtain ⟨b, hb, e'⟩ := ih
    rw [pow_succ]
    refine ⟨b*a, mul_ne_zero hb ha, ?_⟩
    change J ((f^i) (f (X 0))) ((f^i) (f (X 1))) = _
    rw [J_map, e, e', show (f^i) (C a) = C a from (f^i).commutes a, map_mul]

omit [CharZero k] in
theorem strict_images (f : End₂ k) (hi : Function.Injective f) (hn : ¬ Function.Bijective f) :
    (∀ i : ℕ, (f^(i+1)).range < (f^i).range) := by
  intro i
  constructor
  · rintro _ ⟨x, rfl⟩
    exact ⟨f x, by rw [pow_succ]; rfl⟩
  · intro hs
    apply hn
    refine ⟨hi, fun z => ?_⟩
    obtain ⟨w, hw⟩ := hs (show (f^i) z ∈ (f^i).range from ⟨z, rfl⟩)
    change (f^(i+1)) w = (f^i) z at hw
    rw [AlgHom.coe_pow, AlgHom.coe_pow, Function.iterate_succ_apply] at hw
    exact ⟨w, hi.iterate i hw⟩


/-- The nonconstant element of least degree would force successive images
to be equal. Either both generators are in the stable small-degree subspace
or the first one is affine in the chosen element. -/
theorem stable_image (f : End₂ k) (hf : Good (f (X 0)) (f (X 1)))
    (hn : ¬ Function.Bijective f) :
    (⋂ i : ℕ, Set.range ((⇑f)^[i])) ⊆ Set.range (C : k → B k) := by
  classical
  let A (i : ℕ) := (f^i).range
  have strict : ∀ i, A (i+1) < A i := strict_images f (good_inj f hf) hn
  have anti : Antitone A := antitone_nat_of_succ_le (fun i => (strict i).le)
  intro z hz
  by_contra hc
  have hex : ∃ d : ℕ, ∃ H : B k, (∀ i, H ∈ A i) ∧ 0 < H.totalDegree ∧ H.totalDegree = d := by
    refine ⟨_, z, ?_, ?_, rfl⟩
    · intro i
      obtain ⟨w, hw⟩ := Set.mem_iInter.mp hz i
      exact ⟨w, by change (f^i) w = z; rw [AlgHom.coe_pow]; exact hw⟩
    · exact Nat.pos_of_ne_zero fun he => hc ⟨_, (totalDegree_eq_zero_iff_eq_C.mp he).symm⟩
  obtain ⟨H, hH, hd, he⟩ := Nat.find_spec hex
  obtain ⟨N, hs⟩ := stabilize A anti (3 * H.totalDegree)
  have pick (i : ℕ) (hi : N ≤ i) :
      ∃ P Q : B k, Good P Q ∧ (gen P Q).range = A i ∧
        ∃ a b : k, a ≠ 0 ∧ H = C a * P + C b := by
    obtain ⟨P,Q,hr,hrange⟩ := reduced_pair _ (good_pow f hf i)
    change (gen P Q).range = A i at hrange
    have mem : H ∈ (gen P Q).range := hrange.symm ▸ hH i
    obtain ⟨hP, hsmall⟩ := small_gen hr mem hd
    have hp : ∀ j, P ∈ A j :=
      hs i hi P (by rw [← hrange]; exact ⟨X 0, gen_zero _ _⟩) hP
    have hq : 3 * H.totalDegree < Q.totalDegree := by
      by_contra! hle
      have hq := hs i hi Q (by rw [← hrange]; exact ⟨X 1, gen_one _ _⟩) hle (i+1)
      apply (strict i).not_ge
      rw [← hrange]
      exact both_gen (hp _) hq
    have hmin : H.totalDegree ≤ P.totalDegree :=
      he.trans_le (Nat.find_min' hex ⟨P, hp, (good_pos hr.1).1, rfl⟩)
    exact ⟨P, Q, hr.1, hrange, hsmall hq hmin⟩
  obtain ⟨P,Q,hp,ep,a,b,ha,e⟩ := pick N le_rfl
  obtain ⟨P',Q',hp',ep',a',b',ha',e'⟩ := pick (N+1) (by omega)
  have lin : ∃ u v : k, u ≠ 0 ∧ P' = C u * P + C v := by
    refine ⟨a / a', (b-b') / a', div_ne_zero ha ha', ?_⟩
    have hh := e'.symm.trans e
    apply mul_left_cancel₀ (show C a' ≠ (0 : B k) by simp [ha'])
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, mul_div_cancel₀ _ ha',
      mul_div_cancel₀ _ ha', map_sub]
    linear_combination hh
  have h := strict N
  rw [← ep, ← ep'] at h
  exact h.not_ge (mate hp hp' h.le lin)

end Plane
end

open Plane in
theorem OMA.solution : OMA.R_mo_296279_R1.H1 := by
  intro k _ _ f hj hn
  apply stable_image f _ hn
  obtain ⟨c, hc, h⟩ := hj
  refine ⟨c, hc, ?_⟩
  rw [Matrix.det_fin_two] at h
  simp only [OMA.S_mo_296279.jacobianMatrix, Matrix.of_apply] at h
  rw [J, mul_comm (pderiv 1 (f (X 0)))]
  exact h
