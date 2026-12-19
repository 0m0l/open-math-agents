import OMAReductions.R_OeisA69191_conjecture_2_R2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Support

/-! # Hankel certificates for the cross-block rank of the prime-sum matrix

The odd columns, restricted to even rows, start with the square Hankel matrix
of the odd-prime indicator. Successive monic polynomials orthogonal to lower
moments certify nonsingularity by a two-step recurrence over a prime field.
The finite computation certifies all Hankel orders from 12 through 512.
Arbitrarily long zero blocks followed by an odd prime rule out any fixed
recurrence for the moments. Polynomial division then shows that nonsingular
Hankel orders are unbounded. The remaining hypotheses exclude a transition
from a singular matrix to a nonsingular one at two consecutive large orders.

Credit @perturbedmuffin for the parent reduction, @aysms for the Hankel
observation and the earlier rank checks, and Zhi-Wei Sun for the conjecture.
-/


namespace PrimeHankel

open Matrix
open scoped BigOperators

private def hankel {K : Type*} (s : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => s (i.val + j.val)

private def moment {K : Type*} [Ring K] (s : ℕ → K) (i : ℕ) : List K → K
  | [] => 0
  | c :: cs => c*s i + moment s (i+1) cs

private def subtractScaled {K : Type*} [Ring K] (a : K) : List K → List K → List K
  | [], [] => []
  | q :: qs, [] => q :: qs
  | [], r :: rs => -(a*r) :: subtractScaled a [] rs
  | q :: qs, r :: rs => (q-a*r) :: subtractScaled a qs rs

theorem length_subtractScaled {K : Type*} [Ring K] (a : K) (q r : List K) :
    (subtractScaled a q r).length = max q.length r.length := by
  induction r generalizing q with
  | nil => cases q <;> simp [subtractScaled]
  | cons r rs ih =>
    cases q <;> simp [subtractScaled,ih,Nat.succ_max_succ]

theorem moment_subtractScaled {K : Type*} [CommRing K] (s : ℕ → K) (a : K)
    (i : ℕ) (q r : List K) :
    moment s i (subtractScaled a q r) = moment s i q - a*moment s i r := by
  induction r generalizing q i with
  | nil => cases q <;> simp [subtractScaled,moment]
  | cons r rs ih =>
    cases q <;> simp [subtractScaled,moment,ih] <;> ring

private def nextPoly {K : Type*} [Field K] (s : ℕ → K) (j : ℕ) (prev curr : List K) : List K :=
  let h := moment s (j+1) curr
  let b := h / moment s j prev
  let a := (moment s (j+2) curr - b*moment s (j+1) prev) / h
  subtractScaled b (subtractScaled a (0 :: curr) curr) prev

theorem next_length {K : Type*} [Field K] (s : ℕ → K) (j : ℕ) (prev curr : List K)
    (hp : prev.length = j+1) (hc : curr.length = j+2) :
    (nextPoly s j prev curr).length = j+3 := by
  simp only [nextPoly, length_subtractScaled, List.length_cons, hp, hc]
  omega

theorem next_vanishes {K : Type*} [Field K] (s : ℕ → K) (j : ℕ) (prev curr : List K)
    (hprev : ∀ i < j, moment s i prev = 0)
    (hcurr : ∀ i < j+1, moment s i curr = 0)
    (hp : moment s j prev ≠ 0) (hc : moment s (j+1) curr ≠ 0) :
    ∀ i < j+2, moment s i (nextPoly s j prev curr) = 0 := by
  intro i hi
  simp only [nextPoly,moment_subtractScaled,moment,zero_mul,zero_add]
  by_cases hlt : i < j
  · rw [hprev i hlt, hcurr i (by omega), hcurr (i+1) (by omega)]
    simp
  by_cases he : i = j
  · subst i
    rw [hcurr j (by omega),mul_zero,sub_zero,div_mul_cancel₀ _ hp,sub_self]
  have he' : i = j+1 := by omega
  subst i
  rw [div_mul_cancel₀ _ hc]
  ring

theorem moment_sum {K : Type*} [CommRing K] (s : ℕ → K) (k : ℕ) (p : List K) :
    moment s k p = ∑ i ∈ Finset.range p.length, (p[i]?.getD 0)*s (k+i) := by
  induction p generalizing k with
  | nil => simp [moment]
  | cons p ps ih =>
    rw [moment,ih,List.length_cons,Finset.sum_range_succ']
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    congr 2 <;> omega

theorem nonsing_succ {K : Type*} [Field K] (s : ℕ → K) (j : ℕ) (p : List K)
    (hlen : p.length = j+1) (hPrev : (hankel s j).det ≠ 0)
    (hperp : ∀ i < j, moment s i p = 0) (hdiag : moment s j p ≠ 0) :
    (hankel s (j+1)).det ≠ 0 := by
  refine isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp ?_))
  have hPrevInj := Matrix.mulVec_injective_of_det_ne_zero hPrev
  suffices hK : ∀ w : Fin (j+1) → K, (hankel s (j+1)) *ᵥ w = 0 → w = 0 by
    intro u v h
    have he := hK (u-v) (by rw [Matrix.mulVec_sub,h,sub_self])
    exact sub_eq_zero.mp he
  intro w hw
  have hrows (i : Fin (j+1)) : ∑ t, s (i.val+t.val)*w t = 0 := by
    simpa [mulVec,dotProduct,hankel] using congrFun hw i
  have hm (i : ℕ) : moment s i p = ∑ t : Fin (j+1), (p[t.val]?.getD 0)*s (i+t.val) := by
    rw [moment_sum,hlen]
    exact (Fin.sum_univ_eq_sum_range (fun t : ℕ => (p[t]?.getD 0)*s (i+t)) (j+1)).symm
  have hz : ∑ i : Fin (j+1), moment s i.val p * w i = 0 := by
    simp_rw [hm,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Nat.add_comm _ (_ : ℕ), hrows, mul_zero,Finset.sum_const_zero]
  rw [Fin.sum_univ_castSucc] at hz
  have hz' : ∑ i : Fin j, moment s i.castSucc.val p * w i.castSucc = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change moment s i.val p * w i.castSucc = 0
    rw [hperp i.val i.isLt, zero_mul]
  rw [hz',zero_add,Fin.val_last] at hz
  have hlast := (mul_eq_zero.mp hz).resolve_left hdiag
  have hrest : (hankel s j) *ᵥ (fun i => w i.castSucc) = 0 := by
    ext i
    simpa [hankel,mulVec,dotProduct,Fin.sum_univ_castSucc,hlast] using hrows i.castSucc
  have he : (fun i : Fin j => w i.castSucc) = 0 :=
    hPrevInj (by simpa using hrest)
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · exact hlast
  · exact congrFun he k

end PrimeHankel


namespace PrimeHankel

open Polynomial Matrix

private noncomputable def polynomialMoment {K : Type*} [Field K]
    (s : ℕ → K) (i : ℕ) (P : K[X]) : K := P.sum (fun j a => a*s (i+j))

private theorem polyMoment_add {K : Type*} [Field K] (s : ℕ → K) (i : ℕ) (P Q : K[X]) :
    polynomialMoment s i (P+Q) = polynomialMoment s i P + polynomialMoment s i Q := by
  unfold polynomialMoment
  exact Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private theorem polyMoment_monomial {K : Type*} [Field K] (s : ℕ → K) (i j : ℕ) (c : K) :
    polynomialMoment s i (monomial j c) = c*s (i+j) := by
  unfold polynomialMoment
  exact Polynomial.sum_monomial_index _ _ (zero_mul _)

private theorem polyMoment_monomial_mul {K : Type*} [Field K] (s : ℕ → K)
    (i j : ℕ) (a : K) (P : K[X]) :
    polynomialMoment s i (monomial j a * P) = a * polynomialMoment s (i+j) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [mul_add, polyMoment_add, hp, hq, polyMoment_add, mul_add]
  | monomial k b => rw [monomial_mul_monomial, polyMoment_monomial, polyMoment_monomial,
      Nat.add_assoc, mul_assoc]

private theorem polyMoment_mul {K : Type*} [Field K] (s : ℕ → K) (i : ℕ) (P Q : K[X]) :
    polynomialMoment s i (P*Q) = P.sum (fun j a => a*polynomialMoment s (i+j) Q) := by
  induction P using Polynomial.induction_on' with
  | add P R hp hr =>
    rw [add_mul, polyMoment_add, hp, hr]
    symm
    exact Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  | monomial j a =>
    rw [polyMoment_monomial_mul]
    symm
    exact Polynomial.sum_monomial_index _ _ (zero_mul _)

private theorem polyMoment_mul_vanishes {K : Type*} [Field K] {s : ℕ → K} {i r : ℕ} {P Q : K[X]}
    (h : ∀ k < r, polynomialMoment s k P = 0) (hdeg : i+Q.natDegree < r) :
    polynomialMoment s i (Q*P) = 0 := by
  rw [polyMoment_mul, Polynomial.sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [h _ (by have := Polynomial.le_natDegree_of_mem_supp k hk; omega),mul_zero]

private theorem polyMoment_mul_pivot {K : Type*} [Field K] {s : ℕ → K} {i r : ℕ} {P Q : K[X]}
    (h : ∀ k < r, polynomialMoment s k P = 0) (hdeg : i+Q.natDegree = r) :
    polynomialMoment s i (Q*P) = Q.leadingCoeff*polynomialMoment s r P := by
  rw [polyMoment_mul, Q.sum_over_range (f:=fun j a => a*polynomialMoment s (i+j) P)
    (fun _ => zero_mul _), Finset.sum_range_succ]
  have hz : (∑ j ∈ Finset.range Q.natDegree, Q.coeff j*polynomialMoment s (i+j) P) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [h _ (by have := Finset.mem_range.mp hj; omega),mul_zero]
  rw [hz, zero_add, Polynomial.leadingCoeff, hdeg]

private noncomputable def vectorPoly {K : Type*} [Field K] {m : ℕ} (w : Fin m → K) : K[X] :=
  ∑ j : Fin m, monomial j.val (w j)

private theorem vectorPoly_coeff {K : Type*} [Field K] {m : ℕ} (w : Fin m → K) (j : Fin m) :
    (vectorPoly w).coeff j.val = w j := by
  unfold vectorPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · exact coeff_monomial_same _ _
  · intro i _ h
    exact coeff_monomial_of_ne _ (fun he => h (Fin.ext he.symm))
  · simp

private theorem vectorPoly_degree {K : Type*} [Field K] {m : ℕ} (w : Fin m → K) :
    (vectorPoly w).degree < m := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  rw [vectorPoly, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => coeff_monomial_of_ne _ (by omega : j ≠ i.val)

private theorem polyMoment_rows {K : Type*} [Field K] (s : ℕ → K) {m : ℕ} {P : K[X]}
    (hdeg : P.degree < m) (i : Fin m) :
    (hankel s m *ᵥ fun j => P.coeff j.val) i = polynomialMoment s i.val P := by
  unfold polynomialMoment
  rw [← Polynomial.sum_fin (fun j a => a*s (i.val+j)) (fun _ => zero_mul _) hdeg]
  simp only [Matrix.mulVec,dotProduct,hankel,mul_comm]

private theorem hankel_criterion {K : Type*} [Field K] (s : ℕ → K) (m : ℕ) :
    (hankel s m).det ≠ 0 ↔
      ∀ P : K[X], P.degree < m → (∀ i < m, polynomialMoment s i P = 0) → P = 0 := by
  constructor
  · intro h P hdeg hz
    have hinj := Matrix.mulVec_injective_of_det_ne_zero h
    have he : hankel s m *ᵥ (fun j => P.coeff j.val) = 0 := by
      funext i
      exact (polyMoment_rows s hdeg i).trans (hz i.val i.isLt)
    have hcoef : (fun j : Fin m => P.coeff j.val) = 0 := hinj (by simpa using he)
    ext j
    by_cases hj : j < m
    · exact congrFun hcoef ⟨j,hj⟩
    · exact (Polynomial.degree_lt_iff_coeff_zero _ _).mp hdeg j (by omega)
  · intro h
    refine isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp ?_))
    intro a b hab
    let w := a-b
    have hz : hankel s m *ᵥ w = 0 := by rw [show w=a-b from rfl, Matrix.mulVec_sub, hab, sub_self]
    have hwp := h (vectorPoly w) (vectorPoly_degree w) (fun i hi => by
      rw [← polyMoment_rows s (vectorPoly_degree w) ⟨i,hi⟩]
      simpa only [vectorPoly_coeff,Pi.zero_apply] using congrFun hz ⟨i,hi⟩)
    apply sub_eq_zero.mp
    funext j
    change w j = 0
    rw [← vectorPoly_coeff w j, hwp, coeff_zero]

private theorem exists_orthogonal_poly {K : Type*} [Field K] (s : ℕ → K) (m : ℕ)
    (h : (hankel s m).det ≠ 0) :
    ∃ P : K[X], P.Monic ∧ P.natDegree = m ∧ ∀ i < m, polynomialMoment s i P = 0 := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit (fun i => -s (i.val+m))
  let P := monomial m (1 : K) + vectorPoly w
  have hdegree : (monomial m (1 : K)).degree = m := degree_monomial _ one_ne_zero
  have hlt : (vectorPoly w).degree < (monomial m (1 : K)).degree := by rw [hdegree]; exact vectorPoly_degree w
  refine ⟨P, ?_, ?_, ?_⟩
  · unfold P Monic
    rw [leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_monomial]
  · unfold P
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_monomial_eq _ one_ne_zero]
  · intro i hi
    unfold P
    rw [polyMoment_add, polyMoment_monomial, one_mul,
      ← polyMoment_rows s (vectorPoly_degree w) ⟨i,hi⟩]
    have he := congrFun hw ⟨i,hi⟩
    simp only [vectorPoly_coeff] at he ⊢
    rw [he, add_neg_cancel]

private theorem jump_of_first_nonzero {K : Type*} [Field K] (s : ℕ → K) {m r : ℕ}
    (hmr : m ≤ r) (hm : (hankel s m).det ≠ 0) {P : K[X]} (hP : P.Monic) (hdegree : P.natDegree = m)
    (hbelow : ∀ i < r, polynomialMoment s i P = 0) (hpivot : polynomialMoment s r P ≠ 0) :
    (hankel s (r+1)).det ≠ 0 := by
  apply (hankel_criterion s (r+1)).mpr
  intro W hW hW0
  by_contra hne
  let Q := W /ₘ P
  let R := W %ₘ P
  have hsum : R + Q*P = W := by simpa only [mul_comm] using modByMonic_add_div W P
  have hPdeg : P.degree = m := by rw [degree_eq_natDegree hP.ne_zero, hdegree]
  have hR : R.degree < m := hPdeg ▸ degree_modByMonic_lt W hP
  have hWnat : W.natDegree ≤ r := by
    have hh := (natDegree_lt_iff_degree_lt hne).mpr hW
    omega
  have hQle : Q.natDegree ≤ r-m := by
    simpa only [Q,natDegree_divByMonic W hP,hdegree] using Nat.sub_le_sub_right hWnat m
  have hR0 : ∀ i < m, polynomialMoment s i R = 0 := by
    intro i hi
    have hz := hW0 i (by omega)
    rw [← hsum, polyMoment_add,
      polyMoment_mul_vanishes hbelow (by omega : i+Q.natDegree<r), add_zero] at hz
    exact hz
  have hRzero := (hankel_criterion s m).mp hm R hR hR0
  rw [hRzero, zero_add] at hsum
  have hQnz : Q ≠ 0 := by intro he; rw [he, zero_mul] at hsum; exact hne hsum.symm
  let i := r-Q.natDegree
  have hii : i+Q.natDegree = r := by dsimp [i]; omega
  have hz := hW0 i (by dsimp [i]; omega)
  rw [← hsum, polyMoment_mul_pivot hbelow hii] at hz
  exact (mul_ne_zero (mt leadingCoeff_eq_zero.mp hQnz) hpivot) hz

private theorem hankel_unbounded_of_moments {K : Type*} [Field K] (s : ℕ → K) {base : ℕ}
    (hbase : (hankel s base).det ≠ 0)
    (hnorec : ∀ P : K[X], P.Monic → ∃ i, polynomialMoment s i P ≠ 0) :
    ∀ B : ℕ, ∃ m > B, (hankel s m).det ≠ 0 := by
  have step : ∀ m, (hankel s m).det ≠ 0 → ∃ n > m, (hankel s n).det ≠ 0 := by
    intro m hm
    obtain ⟨P, hP, hdegree, hvanish⟩ := exists_orthogonal_poly s m hm
    classical
    let r := Nat.find (hnorec P hP)
    have hr : polynomialMoment s r P ≠ 0 := Nat.find_spec (hnorec P hP)
    have hmr : m ≤ r := by by_contra! h; exact hr (hvanish r h)
    refine ⟨r+1, by omega, jump_of_first_nonzero s hmr hm hP hdegree ?_ hr⟩
    intro i hi
    by_contra hne
    exact (Nat.find_min (hnorec P hP) hi) hne
  intro B
  induction B with
  | zero =>
    obtain ⟨n,hn,hdet⟩ := step base hbase
    exact ⟨n,by omega,hdet⟩
  | succ B ih =>
    obtain ⟨m,hm,hdet⟩ := ih
    obtain ⟨n,hn,hd⟩ := step m hdet
    exact ⟨n,by omega,hd⟩

private theorem prime_row_after_gap (m : ℕ) : ∃ r : ℕ,
    (∀ j < m, ¬ Nat.Prime (2*(r+j)+3)) ∧ Nat.Prime (2*(r+m)+3) := by
  let A := (2*m+2).factorial
  let t := A/2
  have hA0 : 0 < A := Nat.factorial_pos _
  have hEven : 2 ∣ A := Nat.dvd_factorial (by decide) (by omega)
  have hA : 2*t = A := Nat.mul_div_cancel' hEven
  have initialGap (j : ℕ) (hj : j < m) : ¬ Nat.Prime (2*(t+j)+3) := by
    have hdiv : 2*j+3 ∣ A := Nat.dvd_factorial (by omega) (by omega)
    have hEq : 2*(t+j)+3 = A+(2*j+3) := by omega
    intro hp
    have hds : 2*j+3 ∣ 2*(t+j)+3 := by rw [hEq]; exact dvd_add hdiv (dvd_refl _)
    have hc := (Nat.dvd_prime hp).mp hds
    omega
  have he : ∃ k, t+m ≤ k ∧ Nat.Prime (2*k+3) := by
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2*(t+m)+3)
    have ho : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
    refine ⟨(p-3)/2, by omega, ?_⟩
    convert hprime using 1
    omega
  let k := Nat.find he
  obtain ⟨hkt,hkp⟩ := Nat.find_spec he
  change t+m ≤ k at hkt
  change Nat.Prime (2*k+3) at hkp
  refine ⟨k-m, ?_, ?_⟩
  · intro j hj hprime
    let v := k-m+j
    have htv : t ≤ v := by dsimp [v]; omega
    by_cases hvm : v < t+m
    · have hc := initialGap (v-t) (by omega)
      have hv : t+(v-t)=v := by omega
      exact hc (by simpa only [hv] using hprime)
    · apply Nat.find_min he (m:=v) (by change v < k; dsimp [v]; omega)
      exact ⟨by omega, hprime⟩
  · have heq : k-m+m=k := by omega
    rwa [heq]

private theorem prime_hankel_unbounded {K : Type*} [Field K] (s : ℕ → K)
    (hprime : ∀ i, s i = if Nat.Prime (2*i+3) then 1 else 0) :
    ∀ B : ℕ, ∃ m > B, (hankel s m).det ≠ 0 := by
  apply hankel_unbounded_of_moments s (base:=0) (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
  intro P hP
  obtain ⟨r, hgap, hr⟩ := prime_row_after_gap P.natDegree
  refine ⟨r, ?_⟩
  unfold polynomialMoment
  rw [P.sum_over_range (f:=fun j a => a*s (r+j)) (fun _ => zero_mul _), Finset.sum_range_succ]
  have hz : (∑ j ∈ Finset.range P.natDegree, P.coeff j*s (r+j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hprime, if_neg (hgap j (Finset.mem_range.mp hj)), mul_zero]
  rw [hz, zero_add, hprime, if_pos hr, mul_one]
  change P.leadingCoeff ≠ 0
  rw [hP]
  exact one_ne_zero

end PrimeHankel


namespace PrimeHankel

private abbrev modulus : ℕ := 65521
private abbrev F := ZMod modulus

private instance : Fact (Nat.Prime modulus) := ⟨by norm_num [modulus]⟩

private def castList (cs : List Nat) : List F := cs.map fun (c : Nat) => (c : F)

private def sampled (bits : List Bool) (k : ℕ) : F :=
  if bits[k]?.getD false then 1 else 0

private def sumBits (bits : List Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if bits.headD false then x else 0) + sumBits bits.tail xs

private def fastMoment (bits : List Bool) (k : ℕ) (cs : List Nat) : Nat :=
  (sumBits (bits.drop k) cs) % modulus

private theorem cast_sumBits (bits : List Bool) (k : ℕ) (cs : List Nat) :
    (sumBits (bits.drop k) cs : F) = moment (sampled bits) k (castList cs) := by
  unfold castList
  induction cs generalizing k with
  | nil => simp [sumBits,moment]
  | cons x xs ih =>
    rw [sumBits, List.tail_drop, Nat.cast_add, ih, List.map_cons, moment]
    have he : (bits.drop k).headD false = bits[k]?.getD false := by
      rw [List.headD_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
    rw [he, sampled]
    split <;> simp

private theorem cast_moment (bits : List Bool) (k : ℕ) (cs : List Nat) :
    (fastMoment bits k cs : F) = moment (sampled bits) k (castList cs) := by
  rw [fastMoment, ZMod.natCast_mod, cast_sumBits]

private def minusTerm (a x y : Nat) : Nat := (x+modulus-(a*y)%modulus)%modulus

private theorem cast_minusTerm (a x y : Nat) : (minusTerm a x y : F) = x-(a : F)*y := by
  have h : (a*y)%modulus ≤ x+modulus :=
    (Nat.mod_lt (a*y) (by decide : 0 < modulus)).le.trans (Nat.le_add_left _ _)
  simp only [minusTerm,ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, add_zero]

private def fastSubtract (a : Nat) : List Nat → List Nat → List Nat
  | [], [] => []
  | q :: qs, [] => q :: qs
  | [], r :: rs => minusTerm a 0 r :: fastSubtract a [] rs
  | q :: qs, r :: rs => minusTerm a q r :: fastSubtract a qs rs

private theorem cast_fastSubtract (a : Nat) (q r : List Nat) :
    castList (fastSubtract a q r) = subtractScaled (a : F) (castList q) (castList r) := by
  unfold castList
  induction r generalizing q with
  | nil => cases q <;> rfl
  | cons r rs ih =>
    cases q <;> simp only [fastSubtract,subtractScaled,List.map_cons,List.map_nil,cast_minusTerm,
      Nat.cast_zero,zero_sub,ih]

private structure CertState where
  prev : List Nat
  curr : List Nat
  pivot : Nat
  nextMoment : Nat
  valid : Bool
  deriving DecidableEq

private def runStep (bits : List Bool) (j : ℕ) (st : CertState) (ab : Nat × Nat) : CertState :=
  let (a,b) := ab
  let h := fastMoment bits (j+1) st.curr
  let t := fastMoment bits (j+2) st.curr
  { prev := st.curr
    curr := fastSubtract b (fastSubtract a (0 :: st.curr) st.curr) st.prev
    pivot := h
    nextMoment := t
    valid := st.valid && (h != 0) && ((b*st.pivot)%modulus == h) &&
      ((a*h+b*st.nextMoment)%modulus == t) }

private structure CertSound (bits : List Bool) (j : Nat) (st : CertState) : Prop where
  prevLength : st.prev.length = j+1
  currLength : st.curr.length = j+2
  prevOrthogonal : ∀ i < j, moment (sampled bits) i (castList st.prev) = 0
  currOrthogonal : ∀ i < j+1, moment (sampled bits) i (castList st.curr) = 0
  prevPivot : (st.pivot : F) = moment (sampled bits) j (castList st.prev)
  prevNextMoment : (st.nextMoment : F) = moment (sampled bits) (j+1) (castList st.prev)
  prevNonzero : (st.pivot : F) ≠ 0
  nonsingular : (hankel (sampled bits) (j+1)).det ≠ 0

private theorem runStep_sound {bits : List Bool} {j : ℕ} {st : CertState} {ab : Nat × Nat}
    (hs : CertSound bits j st) (hv : (runStep bits j st ab).valid = true) :
    CertSound bits (j+1) (runStep bits j st ab) := by
  obtain ⟨a,b⟩ := ab
  let h := fastMoment bits (j+1) st.curr
  let t := fastMoment bits (j+2) st.curr
  change (st.valid && (h != 0) && ((b*st.pivot)%modulus == h) && ((a*h+b*st.nextMoment)%modulus == t)) = true at hv
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hv
  obtain ⟨⟨⟨-, hh⟩, hb⟩, ha⟩ := hv
  have hmod : h < modulus := Nat.mod_lt _ (by decide)
  have hhF : (h : F) ≠ 0 := by
    intro hz
    have he := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hmod] at he
    exact hh he
  have hcur : (h : F) = moment (sampled bits) (j+1) (castList st.curr) := cast_moment _ _ _
  have htop : (t : F) = moment (sampled bits) (j+2) (castList st.curr) := cast_moment _ _ _
  have hbe := congrArg (fun x : Nat => (x : F)) hb
  simp only [ZMod.natCast_mod, Nat.cast_mul, hs.prevPivot, hcur] at hbe
  have hae := congrArg (fun x : Nat => (x : F)) ha
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hs.prevNextMoment, hcur, htop] at hae
  have hbF : (b : F) = moment (sampled bits) (j+1) (castList st.curr) /
      moment (sampled bits) j (castList st.prev) :=
    (eq_div_iff (hs.prevPivot ▸ hs.prevNonzero)).mpr hbe
  have haF : (a : F) = (moment (sampled bits) (j+2) (castList st.curr) -
      (b : F)*moment (sampled bits) (j+1) (castList st.prev)) /
      moment (sampled bits) (j+1) (castList st.curr) :=
    (eq_div_iff (hcur ▸ hhF)).mpr (eq_sub_of_add_eq hae)
  have heq : castList (runStep bits j st (a,b)).curr =
      nextPoly (sampled bits) j (castList st.prev) (castList st.curr) := by
    change castList (fastSubtract b (fastSubtract a (0 :: st.curr) st.curr) st.prev) = _
    have hcast : castList (0 :: st.curr) = 0 :: castList st.curr := by simp [castList]
    rw [cast_fastSubtract,cast_fastSubtract,hcast,haF,hbF]
    rfl
  refine ⟨hs.currLength, ?_, hs.currOrthogonal, ?_, hcur, htop, hhF, ?_⟩
  · have hlen : (castList (runStep bits j st (a,b)).curr).length = (runStep bits j st (a,b)).curr.length := by
      simp [castList]
    rw [← hlen, heq]
    have hp : (castList st.prev).length = j+1 := by simpa [castList] using hs.prevLength
    have hc : (castList st.curr).length = j+2 := by simpa [castList] using hs.currLength
    simpa only [Nat.add_assoc] using next_length (sampled bits) j _ _ hp hc
  · rw [heq]
    exact next_vanishes _ _ _ _ hs.prevOrthogonal hs.currOrthogonal (hs.prevPivot ▸ hs.prevNonzero) (hcur ▸ hhF)
  · exact nonsing_succ _ _ _ (by simpa [castList] using hs.currLength) hs.nonsingular hs.currOrthogonal (hcur ▸ hhF)

private def runBatch (bits : List Bool) : ℕ → CertState → List (Nat × Nat) → CertState
  | _, st, [] => st
  | j, st, ab :: coeffs => runBatch bits (j+1) (runStep bits j st ab) coeffs

private theorem runBatch_true {bits : List Bool} (j : ℕ) (st : CertState) (coeffs : List (Nat × Nat))
    (h : (runBatch bits j st coeffs).valid = true) : st.valid = true := by
  induction coeffs generalizing j st with
  | nil => exact h
  | cons ab coeffs ih =>
    have he := ih (j+1) (runStep bits j st ab) h
    cases ab with
    | mk a b =>
      simp only [runStep,Bool.and_eq_true] at he
      exact he.1.1.1

private theorem runBatch_sound {bits : List Bool} (j : ℕ) (st : CertState) (coeffs : List (Nat × Nat))
    (hs : CertSound bits j st) (h : (runBatch bits j st coeffs).valid = true) :
    CertSound bits (j+coeffs.length) (runBatch bits j st coeffs) ∧
    ∀ n, j+1 ≤ n → n ≤ j+1+coeffs.length → (hankel (sampled bits) n).det ≠ 0 := by
  induction coeffs generalizing j st with
  | nil =>
    refine ⟨hs,fun n hl hu => ?_⟩
    have : n = j+1 := by simpa using le_antisymm (by simpa using hu) hl
    exact this ▸ hs.nonsingular
  | cons ab coeffs ih =>
    have hv := runBatch_true (j+1) (runStep bits j st ab) coeffs h
    obtain ⟨he, hdet⟩ := ih (j+1) (runStep bits j st ab) (runStep_sound hs hv) h
    refine ⟨?_, fun n hlow hhigh => ?_⟩
    · simpa only [runBatch,List.length_cons,← Nat.add_assoc,Nat.add_right_comm] using he
    · rcases eq_or_lt_of_le hlow with h | h'
      · exact h ▸ hs.nonsingular
      · exact hdet n (by omega) (by simp only [List.length_cons] at hhigh; omega)

end PrimeHankel

namespace PrimeHankel

private def fastPrime (p : ℕ) : Bool :=
  decide (1 < p) && (List.range (p.sqrt-1)).all (fun k => decide (p%(k+2) ≠ 0))

theorem fastPrime_iff (p : ℕ) : fastPrime p = true ↔ p.Prime := by
  rw [fastPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, ht⟩
    by_contra hn
    let d := p.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hdmin : 2 ≤ d := hd.two_le
    have hdmax : d ≤ p.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)
    have hddiv : d ∣ p := Nat.minFac_dvd p
    have htest := of_decide_eq_true (ht (d-2) (List.mem_range.mpr (by omega)))
    exact htest (by rw [Nat.sub_add_cancel hdmin, Nat.mod_eq_zero_of_dvd hddiv])
  · intro hp
    refine ⟨hp.one_lt, ?_⟩
    intro k hk
    have hlt := List.mem_range.mp hk
    have hmax : p.sqrt < p := Nat.sqrt_lt_self hp.one_lt
    apply decide_eq_true
    intro hm
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with hd | hd <;> omega

theorem fastPrime_eq_decide (p : ℕ) : fastPrime p = decide p.Prime := by
  by_cases hp : p.Prime
  · rw [decide_eq_true hp]
    exact (fastPrime_iff p).mpr hp
  · rw [decide_eq_false hp]
    cases he : fastPrime p
    · rfl
    · exact False.elim (hp ((fastPrime_iff p).mp he))

set_option maxRecDepth 15000 in
private def bits : List Bool := [true,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,false,true,false,false,true,false,false,false,true,false,true,true,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,false,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true,false,true,false,false,true,true,false,false,false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,false,true,true,false,false,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,true,true,false,true,false,false,false,true,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,true]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sample_correct : bits = (List.range 1026).map (fun k => fastPrime (2*k+3)) := by
  decide +kernel

private theorem sample_get {j : ℕ} (h : j < 1026) :
    sampled bits j = if Nat.Prime (2*j+3) then 1 else 0 := by
  rw [sampled, sample_correct, List.getElem?_map, List.getElem?_range h, Option.map_some,
    Option.getD_some, fastPrime_eq_decide]
  by_cases hP : Nat.Prime (2*j+3) <;> simp [hP]

private def inverseRows : List (List Nat) := [[17472, 30576, 52417, 34944, 43681, 52417, 17473, 48049, 34945, 4368, 48049, 52416], [30576, 4368, 26208, 61153, 43681, 26209, 30577, 34945, 61153, 56785, 34944, 26208], [52417, 26208, 58969, 39313, 32761, 58969, 52417, 13104, 6552, 45864, 13104, 58969], [34944, 61153, 39313, 37129, 54601, 39313, 2184, 63337, 37128, 8736, 63337, 6552], [43681, 43681, 32761, 54601, 43681, 32760, 10920, 54600, 21840, 10920, 54601, 0], [52417, 26209, 58969, 39313, 32760, 58969, 52416, 13104, 6552, 45865, 13104, 58969], [17473, 30577, 52417, 2184, 10920, 52416, 50232, 15288, 2184, 4368, 15288, 19657], [48049, 34945, 13104, 63337, 54600, 13104, 15288, 50233, 63337, 61153, 50233, 45865], [34945, 61153, 6552, 37128, 21840, 6552, 2184, 63337, 4368, 41497, 63337, 39313], [4368, 56785, 45864, 8736, 10920, 45865, 4368, 61153, 41497, 50233, 61153, 45865], [48049, 34944, 13104, 63337, 54601, 13104, 15288, 50233, 63337, 61153, 50233, 45865], [52416, 26208, 58969, 6552, 0, 58969, 19657, 45865, 39313, 45865, 45865, 26208]]

private def inverseMat : Matrix (Fin 12) (Fin 12) F :=
  fun i j => (((inverseRows[i.val]?.getD [])[j.val]?).getD 0 : F)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem inverseMat_entries : ∀ ij : Fin 12 × Fin 12,
    (inverseMat * hankel (sampled bits) 12) ij.1 ij.2 = (1 : Matrix (Fin 12) (Fin 12) F) ij.1 ij.2 := by
  decide +kernel

private theorem initialDet : (hankel (sampled bits) 12).det ≠ 0 :=
  (Matrix.isUnit_det_of_left_inverse (by ext i j; exact inverseMat_entries (i,j))).ne_zero

set_option maxRecDepth 30000 in
private def state12 : CertState :=
  ⟨[2, 1, 16380, 49141, 0, 16380, 49139, 49140, 65520, 49140, 49140, 1],
   [61152, 8736, 19657, 24024, 21841, 19656, 28393, 37128, 56785, 15288, 37129, 52416, 1], 32758, 65519, true⟩

private theorem initialLeft : ∀ i : Fin 11, fastMoment bits i.val state12.prev = 0 := by
  decide +kernel

private theorem initialRight : ∀ i : Fin 12, fastMoment bits i.val state12.curr = 0 := by
  decide +kernel

private theorem state12_sound : CertSound bits 11 state12 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, by decide +kernel, initialDet⟩
  · intro i hi; rw [← cast_moment, initialLeft ⟨i,hi⟩, Nat.cast_zero]
  · intro i hi; rw [← cast_moment, initialRight ⟨i,hi⟩, Nat.cast_zero]
  · rw [← cast_moment]; decide +kernel
  · rw [← cast_moment]; decide +kernel

set_option maxRecDepth 30000 in
private def state28 : CertState :=
  ⟨[59390, 27521, 62602, 56417, 48444, 11599, 9156, 42424, 16728, 49470, 16234, 20203, 11967, 26007, 49700, 10898, 42041, 15341, 55338, 14041, 23693, 32850, 3622, 41740, 49101, 41301, 63574, 1],
   [30092, 8664, 22236, 21242, 31576, 44855, 55779, 8995, 57385, 23194, 27699, 16003, 19871, 41872, 62569, 55974, 1518, 56775, 5353, 39879, 20698, 28834, 2401, 33021, 58378, 2950, 1485, 17878, 1], 29929, 39345, true⟩

private def coeffs12 : List (Nat × Nat) := [(27847, 20093), (24568, 33777), (0, 23253), (32762, 51631), (32757, 47771), (993, 57525), (25384, 9668), (60580, 41449), (43397, 63147), (23039, 32645), (14726, 3649), (45533, 15533), (14655, 35622), (15805, 23101), (19922, 40321), (45696, 32410)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check28 : runBatch bits 11 state12 coeffs12 = state28 := by
  decide +kernel

private theorem interval28 : CertSound bits 27 state28 ∧
    ∀ n, 12 ≤ n → n ≤ 28 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 11 state12 coeffs12).valid = true := by rw [check28]; rfl
  have hs := runBatch_sound 11 state12 coeffs12 state12_sound hv
  rwa [check28] at hs

set_option maxRecDepth 30000 in
private def state44 : CertState :=
  ⟨[64959, 45003, 64263, 10585, 59082, 41042, 48908, 35019, 380, 44751, 54597, 42379, 31253, 38213, 14902, 13034, 1154, 20274, 54253, 4234, 48147, 36915, 27483, 10701, 13714, 13481, 19858, 55661, 8054, 39298, 28907, 25704, 11125, 415, 9438, 42959, 10061, 35381, 20805, 8875, 57972, 58200, 23639, 1],
   [32553, 58478, 55444, 36795, 46829, 26036, 14857, 41557, 11240, 57105, 65098, 54183, 3296, 12337, 5402, 43289, 39815, 5564, 61688, 54983, 63577, 1755, 31512, 36269, 6000, 7166, 39045, 15976, 55577, 13996, 28031, 56407, 36498, 16192, 10329, 1870, 50114, 61484, 49827, 21013, 19363, 40257, 15705, 15495, 1], 14689, 13899, true⟩

private def coeffs28 : List (Nat × Nat) := [(22243, 30743), (62056, 3912), (21407, 45714), (18959, 13642), (9565, 55237), (14226, 38154), (14037, 51482), (24409, 1885), (31058, 15813), (50885, 7383), (33570, 1620), (13626, 47680), (45842, 24558), (65353, 15940), (25650, 59993), (8144, 27177)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check44 : runBatch bits 27 state28 coeffs28 = state44 := by
  decide +kernel

private theorem interval44 : CertSound bits 43 state44 ∧
    ∀ n, 28 ≤ n → n ≤ 44 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 27 state28 coeffs28).valid = true := by rw [check44]; rfl
  have hs := runBatch_sound 27 state28 coeffs28 interval28.1 hv
  rwa [check44] at hs

set_option maxRecDepth 30000 in
private def state60 : CertState :=
  ⟨[27072, 24739, 24160, 22816, 28117, 9594, 18917, 52343, 54555, 38140, 39339, 11928, 19232, 15606, 1141, 5384, 52753, 44848, 12146, 51462, 34189, 44106, 44755, 6828, 20021, 65152, 20232, 3596, 26564, 50646, 4808, 25556, 29524, 29560, 3328, 41993, 4034, 21420, 59757, 18006, 10027, 50132, 18922, 44605, 27415, 46042, 47489, 25055, 41377, 53414, 28415, 10558, 20255, 10451, 38737, 61709, 37399, 35164, 46163, 1],
   [3726, 14904, 25995, 48334, 59425, 27810, 46004, 32264, 5528, 40143, 24181, 35929, 22692, 7457, 14581, 11051, 59207, 31985, 57025, 61980, 27912, 22093, 12094, 54250, 15169, 11513, 29441, 30017, 5534, 40561, 29665, 22283, 24863, 27902, 27011, 12940, 16915, 56333, 39932, 57646, 3804, 19480, 33594, 27508, 13099, 2289, 5205, 60744, 8213, 54464, 46457, 22147, 2288, 29945, 8713, 48846, 16777, 44240, 21618, 1902, 1], 13206, 42252, true⟩

private def coeffs44 : List (Nat × Nat) := [(14111, 20169), (43934, 6336), (47110, 8512), (28991, 48015), (38397, 44116), (17514, 56649), (52490, 33754), (14778, 6055), (42172, 951), (32361, 45842), (40215, 11306), (61251, 41228), (35757, 20775), (4457, 31405), (19962, 32243), (44261, 65388)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check60 : runBatch bits 43 state44 coeffs44 = state60 := by
  decide +kernel

private theorem interval60 : CertSound bits 59 state60 ∧
    ∀ n, 44 ≤ n → n ≤ 60 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 43 state44 coeffs44).valid = true := by rw [check60]; rfl
  have hs := runBatch_sound 43 state44 coeffs44 interval44.1 hv
  rwa [check60] at hs

set_option maxRecDepth 30000 in
private def state76 : CertState :=
  ⟨[13210, 4174, 2943, 4033, 44380, 54686, 57191, 13224, 155, 55051, 40795, 21670, 5884, 55082, 5952, 55724, 6786, 50519, 45598, 54677, 32182, 37697, 48193, 26442, 29379, 62978, 37987, 39886, 6564, 11156, 36628, 28175, 31386, 64282, 31834, 56463, 54154, 26216, 48876, 43818, 54276, 11386, 56349, 60504, 63161, 37402, 45265, 63784, 53561, 58019, 20117, 39421, 29971, 26924, 19252, 62249, 14937, 49181, 59824, 39392, 47870, 47183, 1285, 5936, 52056, 2779, 34788, 13750, 27469, 26114, 13588, 14449, 11133, 32088, 7457, 1],
   [41090, 7368, 39882, 34760, 17043, 1985, 25922, 61008, 56674, 21, 19592, 27694, 10523, 51585, 11977, 59037, 64600, 19905, 60093, 59135, 46111, 10293, 18259, 16614, 55628, 24639, 27201, 57908, 39437, 57514, 2878, 53131, 47293, 54753, 12761, 42570, 6626, 15554, 9704, 12715, 28224, 23172, 34754, 38780, 63233, 14505, 38121, 59118, 5582, 24218, 3470, 15400, 58603, 47267, 58836, 7697, 58734, 53856, 50714, 43861, 5744, 13990, 62244, 64023, 12120, 31586, 54377, 13613, 25402, 9135, 44524, 24078, 57324, 60729, 52361, 63337, 1], 56697, 57079, true⟩

private def coeffs60 : List (Nat × Nat) := [(28772, 48001), (38720, 64807), (22791, 23262), (28934, 10712), (53154, 47743), (7578, 55794), (9148, 2448), (51012, 35306), (37262, 20154), (60777, 39049), (28273, 10458), (25534, 46116), (53981, 19273), (32016, 42662), (40661, 45227), (9641, 28848)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check76 : runBatch bits 59 state60 coeffs60 = state76 := by
  decide +kernel

private theorem interval76 : CertSound bits 75 state76 ∧
    ∀ n, 60 ≤ n → n ≤ 76 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 59 state60 coeffs60).valid = true := by rw [check76]; rfl
  have hs := runBatch_sound 59 state60 coeffs60 interval60.1 hv
  rwa [check76] at hs

set_option maxRecDepth 30000 in
private def state92 : CertState :=
  ⟨[25345, 41124, 50561, 23706, 36360, 12720, 60679, 49134, 26508, 7775, 55102, 7921, 1876, 50653, 8683, 18847, 51819, 10723, 46026, 42685, 64540, 21848, 14678, 59825, 49853, 9503, 22380, 2837, 45450, 60671, 38478, 27407, 63723, 1614, 60470, 22915, 52513, 34021, 10230, 25453, 44828, 58927, 54558, 53759, 25416, 53352, 52802, 41863, 50794, 55458, 59782, 57908, 52249, 3242, 24243, 27206, 11390, 30180, 11500, 3813, 58891, 34359, 54472, 38166, 9349, 63394, 45599, 60646, 45284, 45850, 61845, 19382, 48419, 55638, 58638, 37876, 17823, 41562, 57612, 2864, 2741, 22999, 40468, 48469, 57348, 16745, 3472, 8694, 60281, 26515, 46253, 1],
   [55175, 22798, 47079, 11591, 59774, 7655, 57520, 23089, 10310, 56109, 7145, 1846, 16578, 15374, 27194, 4837, 63669, 31057, 4136, 41911, 54841, 21731, 56043, 45882, 32336, 45179, 12428, 42275, 61289, 21494, 52729, 52341, 37535, 1803, 59486, 34317, 24684, 18970, 4234, 47641, 42903, 59793, 64854, 24723, 18524, 31707, 5067, 17709, 34206, 47138, 55706, 45890, 58764, 27282, 24668, 35160, 62058, 50908, 44163, 43785, 39294, 62308, 2932, 52331, 14045, 40429, 24498, 16504, 56375, 62898, 63365, 10060, 49689, 11782, 29879, 58676, 7916, 45550, 8008, 5902, 33744, 35924, 9472, 14627, 39221, 39971, 48064, 52868, 36336, 46987, 38015, 40254, 1], 51185, 37897, true⟩

private def coeffs76 : List (Nat × Nat) := [(2951, 34834), (6228, 24492), (31489, 10126), (44151, 40805), (48736, 25025), (49990, 48132), (42142, 4467), (40886, 43989), (35005, 63891), (19009, 48870), (51978, 17704), (12622, 8113), (40654, 56651), (59388, 4998), (56023, 64189), (5999, 63709)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check92 : runBatch bits 75 state76 coeffs76 = state92 := by
  decide +kernel

private theorem interval92 : CertSound bits 91 state92 ∧
    ∀ n, 76 ≤ n → n ≤ 92 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 75 state76 coeffs76).valid = true := by rw [check92]; rfl
  have hs := runBatch_sound 75 state76 coeffs76 interval76.1 hv
  rwa [check92] at hs

set_option maxRecDepth 30000 in
private def state108 : CertState :=
  ⟨[6962, 52944, 52499, 8202, 5177, 38874, 32358, 31340, 51918, 7106, 62501, 44405, 19025, 7256, 52750, 2490, 59127, 32566, 37948, 47410, 35854, 3188, 10202, 39306, 56108, 39100, 33440, 52323, 61393, 8521, 2795, 34550, 38030, 37116, 44706, 63424, 62805, 31110, 28043, 55054, 7359, 5919, 52646, 20186, 59688, 58385, 25689, 53393, 10941, 56931, 22113, 62255, 44685, 40899, 43084, 50420, 13062, 28985, 10367, 56263, 63339, 21082, 58882, 58183, 915, 28199, 41799, 62940, 4604, 11367, 39721, 55378, 24165, 35431, 26439, 33889, 1871, 41279, 37185, 41738, 1393, 7236, 63827, 29910, 5719, 5652, 43719, 45750, 22291, 10716, 39775, 7866, 22556, 1141, 60034, 36101, 47721, 60638, 44139, 49461, 33296, 13906, 24992, 48131, 35288, 44604, 15165, 1],
   [27397, 14322, 36489, 40317, 61477, 28992, 51122, 49402, 2648, 50241, 12641, 36741, 53101, 2039, 23, 47984, 63486, 9540, 58535, 20217, 24138, 28292, 57638, 23401, 17772, 32489, 42532, 49906, 7256, 52532, 41562, 50843, 28241, 60878, 1733, 57951, 13473, 60587, 29219, 5499, 15131, 40797, 58520, 54951, 61083, 12764, 51090, 54518, 27619, 54395, 12856, 21220, 39259, 63062, 40631, 16939, 43058, 3697, 27552, 14135, 59952, 58126, 18173, 55758, 24257, 46738, 63156, 8549, 8744, 12332, 63953, 49046, 4444, 41704, 31011, 33717, 33581, 2500, 9151, 62746, 54397, 5333, 29734, 43101, 22044, 37383, 34108, 224, 45681, 22903, 45986, 18464, 1500, 40779, 63182, 30529, 57386, 56772, 47887, 30901, 61892, 4809, 21529, 16925, 50561, 18049, 33160, 61329, 1], 48424, 9350, true⟩

private def coeffs92 : List (Nat × Nat) := [(19136, 40320), (21487, 64253), (58721, 10063), (39316, 30865), (46815, 28650), (37684, 49989), (43963, 50584), (60668, 21758), (2284, 61164), (17498, 41879), (36338, 62240), (62635, 48668), (39341, 40440), (5938, 33747), (57433, 23083), (19357, 62140)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check108 : runBatch bits 91 state92 coeffs92 = state108 := by
  decide +kernel

private theorem interval108 : CertSound bits 107 state108 ∧
    ∀ n, 92 ≤ n → n ≤ 108 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 91 state92 coeffs92).valid = true := by rw [check108]; rfl
  have hs := runBatch_sound 91 state92 coeffs92 interval92.1 hv
  rwa [check108] at hs

set_option maxRecDepth 30000 in
private def state124 : CertState :=
  ⟨[47702, 17179, 29707, 1790, 52202, 60253, 48286, 55614, 58642, 458, 61120, 54340, 55792, 21882, 57619, 27189, 32509, 17834, 7160, 36538, 30557, 21977, 63594, 12097, 52861, 17735, 36861, 61391, 60162, 40772, 43707, 11772, 33234, 47452, 17455, 39749, 39445, 26280, 53311, 56239, 28895, 28386, 8147, 64154, 56400, 14313, 15043, 62583, 25730, 4097, 2169, 15138, 42397, 22537, 49014, 35137, 52003, 47387, 39403, 30504, 63644, 149, 42355, 38389, 61194, 54716, 44408, 9590, 41004, 64983, 45084, 29335, 20084, 44138, 20024, 1034, 36325, 59912, 21438, 55633, 53098, 2060, 54888, 64186, 37101, 14487, 37432, 52144, 38689, 11550, 35933, 32126, 36843, 59932, 12778, 38096, 41970, 25679, 43939, 45642, 33999, 20861, 46996, 47494, 22584, 63542, 32973, 62855, 60222, 11561, 306, 12497, 14926, 47173, 60984, 19262, 7068, 9112, 4593, 19493, 20206, 27010, 52893, 1],
   [28960, 18603, 31638, 37551, 55086, 39435, 52053, 30980, 29574, 64421, 10096, 63648, 38933, 50626, 36392, 16951, 53738, 42464, 13483, 48810, 23006, 59124, 29143, 46650, 29583, 20629, 43864, 22762, 11836, 27993, 23332, 30552, 45939, 10530, 15999, 54325, 1139, 11520, 23554, 18012, 39389, 39619, 61796, 52202, 22775, 7581, 55233, 21039, 61085, 27003, 4096, 31586, 26432, 58717, 12281, 48938, 60480, 13709, 25375, 62228, 44616, 1376, 19535, 13384, 3288, 21216, 44837, 17786, 47864, 22046, 36861, 58951, 51122, 18669, 54361, 40016, 54563, 19963, 55553, 61344, 8233, 28445, 64269, 48474, 41889, 12119, 2685, 42613, 5959, 5094, 20544, 12458, 7265, 57851, 55581, 31134, 4436, 952, 32767, 20612, 61700, 55063, 20751, 4574, 29591, 13085, 8015, 58417, 53873, 45741, 28412, 34901, 43511, 50177, 40936, 43387, 55618, 24899, 42787, 49681, 12954, 42996, 37189, 52333, 1], 13985, 58086, true⟩

private def coeffs108 : List (Nat × Nat) := [(63378, 28106), (23622, 39061), (54391, 3682), (38942, 24415), (48117, 25870), (29061, 41724), (57030, 541), (50797, 33603), (4653, 1096), (19840, 38695), (39156, 8432), (22360, 47248), (59806, 24800), (3338, 26822), (18113, 32885), (560, 50754)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check124 : runBatch bits 107 state108 coeffs108 = state124 := by
  decide +kernel

private theorem interval124 : CertSound bits 123 state124 ∧
    ∀ n, 108 ≤ n → n ≤ 124 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 107 state108 coeffs108).valid = true := by rw [check124]; rfl
  have hs := runBatch_sound 107 state108 coeffs108 interval108.1 hv
  rwa [check124] at hs

set_option maxRecDepth 30000 in
private def state140 : CertState :=
  ⟨[40680, 27222, 42477, 47455, 5894, 8152, 36166, 51963, 23065, 557, 30826, 12038, 32019, 41722, 12980, 38846, 50079, 58497, 11372, 16534, 32959, 13465, 10139, 64824, 57765, 11081, 64136, 37877, 61805, 47490, 40105, 49819, 49315, 42187, 32916, 31215, 11086, 2911, 43982, 6696, 37258, 47349, 39899, 18937, 19864, 57047, 25873, 10849, 34438, 33382, 24143, 35442, 50374, 2454, 56492, 13987, 44889, 27251, 61726, 43316, 58590, 45093, 22417, 21079, 25265, 30543, 259, 18643, 29804, 14641, 54335, 55420, 5236, 61873, 16459, 26397, 22560, 35630, 62511, 35093, 27156, 28938, 58369, 33641, 23895, 47096, 5287, 61476, 40480, 2312, 61894, 13593, 16801, 21016, 63384, 60457, 64103, 19701, 63790, 739, 24959, 34264, 51604, 18954, 7868, 27299, 40361, 14816, 111, 6489, 34204, 26353, 52665, 48749, 21877, 48268, 8104, 55306, 62737, 17516, 37216, 39197, 18692, 20906, 12154, 20795, 11685, 43619, 10551, 64707, 37631, 36059, 23900, 10262, 28685, 3526, 17165, 30616, 31269, 1],
   [63744, 14385, 38240, 39499, 59888, 10460, 41243, 50653, 47513, 32821, 27883, 38106, 36736, 46794, 23070, 52175, 57479, 20804, 17287, 59769, 8130, 13757, 7130, 38652, 6789, 33779, 21866, 57824, 23351, 4940, 41867, 12184, 11429, 47042, 50462, 53789, 39387, 33101, 9195, 3476, 31849, 1522, 56444, 23077, 15129, 8162, 27021, 29305, 6321, 18872, 60236, 5377, 62936, 40098, 9267, 42273, 60726, 17093, 38359, 38921, 52711, 6986, 63520, 50001, 13317, 1997, 2857, 49885, 57965, 6727, 17938, 15298, 15248, 49450, 18222, 37971, 1654, 9350, 13888, 49669, 11323, 45876, 33527, 165, 64411, 32328, 55950, 27508, 12852, 5919, 30093, 10379, 1600, 53632, 25783, 21044, 16909, 14685, 58554, 54210, 16450, 1690, 28132, 9750, 36502, 2907, 50387, 19280, 14733, 15603, 64630, 58394, 19932, 54278, 8228, 784, 35408, 22964, 37966, 1279, 10877, 56191, 64188, 3380, 11393, 43760, 41208, 9214, 12056, 26710, 19791, 33166, 606, 35643, 51979, 11875, 50335, 6496, 29019, 32922, 1], 17273, 60574, true⟩

private def coeffs124 : List (Nat × Nat) := [(29227, 35456), (20608, 40021), (41826, 18338), (30747, 1482), (47981, 14720), (352, 53372), (27216, 12990), (48174, 10427), (23900, 15102), (56300, 18688), (41480, 12087), (33225, 60867), (4304, 47276), (6090, 53625), (2760, 25914), (63868, 58706)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check140 : runBatch bits 123 state124 coeffs124 = state140 := by
  decide +kernel

private theorem interval140 : CertSound bits 139 state140 ∧
    ∀ n, 124 ≤ n → n ≤ 140 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 123 state124 coeffs124).valid = true := by rw [check140]; rfl
  have hs := runBatch_sound 123 state124 coeffs124 interval124.1 hv
  rwa [check140] at hs

set_option maxRecDepth 30000 in
private def state156 : CertState :=
  ⟨[55630, 49481, 56546, 20630, 42346, 29640, 24560, 40247, 62097, 16720, 30805, 21856, 63392, 24975, 13714, 14732, 4958, 13997, 49911, 58735, 44227, 31990, 61593, 37921, 46007, 63685, 61667, 22076, 45858, 17181, 57361, 31852, 28279, 55679, 49540, 32129, 35268, 17254, 42228, 7969, 14417, 5416, 32881, 6827, 54580, 2061, 39752, 36349, 15228, 60851, 49109, 4298, 30577, 18340, 23573, 20732, 41471, 63755, 48374, 7866, 4086, 29090, 1668, 25272, 21580, 656, 21400, 6659, 64998, 1518, 8461, 61996, 6074, 59330, 62603, 12628, 4000, 17710, 17561, 4842, 42441, 65211, 12218, 353, 28578, 3078, 16028, 886, 62270, 28202, 54245, 33334, 8797, 49915, 26668, 38696, 58201, 51397, 19072, 56409, 31602, 15894, 22645, 26896, 19435, 47548, 63828, 17932, 58775, 55313, 21981, 28582, 35576, 60112, 63861, 42793, 31472, 19457, 47125, 2604, 29788, 21771, 2510, 56088, 37425, 11848, 15792, 61940, 17249, 36606, 47071, 51965, 36987, 19455, 61281, 12381, 10996, 18443, 22877, 50482, 53652, 43446, 19891, 26619, 37155, 55050, 37442, 40909, 57313, 10472, 15947, 48107, 30431, 8901, 9653, 1],
   [17947, 53437, 52389, 33810, 24644, 20441, 52323, 58152, 7472, 43128, 45670, 52697, 31285, 9726, 65471, 55081, 62349, 49628, 41793, 61860, 42933, 26746, 45164, 34241, 61320, 32094, 33989, 16913, 29013, 2087, 1983, 32812, 41326, 11926, 48269, 22393, 44295, 2189, 12106, 32127, 47203, 19044, 61385, 8911, 10657, 45274, 45489, 20477, 60582, 25932, 21475, 13405, 63738, 14200, 32119, 52679, 40825, 34597, 26836, 31072, 33416, 265, 4552, 63506, 20501, 26152, 19492, 5895, 3177, 33705, 63288, 44920, 28073, 449, 16810, 5982, 63821, 61762, 24789, 64584, 11681, 25030, 34348, 8171, 444, 34351, 33964, 29820, 41705, 35096, 40252, 29621, 60717, 40326, 45774, 9769, 45651, 55160, 7108, 56096, 31352, 25336, 14818, 25013, 51651, 30010, 30784, 32640, 23129, 20718, 29395, 36357, 53385, 63958, 454, 35370, 38160, 65347, 4752, 110, 49181, 3629, 20314, 1925, 55206, 59814, 18754, 6430, 21834, 52161, 41571, 60190, 16672, 57539, 29333, 32773, 16054, 45819, 36914, 63386, 21133, 64524, 50191, 48912, 41750, 64299, 64749, 61301, 20514, 55210, 53728, 31807, 40048, 49229, 51082, 62751, 1], 12011, 51323, true⟩

private def coeffs140 : List (Nat × Nat) := [(30722, 33491), (4485, 44912), (31882, 56853), (21952, 18389), (57913, 5981), (41240, 4042), (62684, 9454), (63639, 22976), (63835, 41894), (63301, 36800), (49288, 17402), (21480, 26990), (8960, 12356), (63189, 11537), (28388, 5869), (12423, 7551)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check156 : runBatch bits 139 state140 coeffs140 = state156 := by
  decide +kernel

private theorem interval156 : CertSound bits 155 state156 ∧
    ∀ n, 140 ≤ n → n ≤ 156 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 139 state140 coeffs140).valid = true := by rw [check156]; rfl
  have hs := runBatch_sound 139 state140 coeffs140 interval140.1 hv
  rwa [check156] at hs

set_option maxRecDepth 30000 in
private def state172 : CertState :=
  ⟨[7622, 21008, 840, 40778, 21760, 29805, 22988, 28570, 13478, 17007, 17411, 6203, 53912, 14246, 62325, 1142, 55172, 22049, 225, 33244, 55394, 22904, 22419, 37927, 30900, 58829, 17296, 45265, 17632, 19407, 2799, 10019, 29149, 50872, 17736, 40132, 4252, 42642, 18016, 38179, 22556, 59143, 8990, 64429, 57200, 21420, 55833, 24022, 2025, 56713, 47954, 52227, 5573, 21901, 18303, 13214, 34389, 20566, 58527, 6950, 56579, 47259, 56438, 28500, 15037, 11600, 36788, 15576, 31031, 48852, 61839, 59944, 29861, 56264, 48262, 55234, 13944, 40957, 16219, 62167, 62889, 50485, 23865, 32184, 40143, 13825, 48072, 23729, 52579, 45747, 43901, 28578, 11150, 59816, 37730, 10199, 11896, 24313, 51858, 60408, 26739, 51679, 47721, 8442, 50602, 15440, 29141, 35888, 62010, 37306, 60230, 1431, 40151, 65284, 16796, 11085, 23391, 19901, 62736, 25591, 29846, 44182, 58088, 4813, 54282, 8818, 12772, 16024, 59718, 36299, 18775, 10696, 20635, 13460, 5220, 29129, 30926, 38935, 39078, 39519, 22243, 51875, 51455, 36947, 26289, 24315, 52728, 64857, 19092, 46161, 47461, 30095, 7711, 41090, 63546, 63109, 26566, 9553, 13963, 47642, 35862, 21988, 3195, 12910, 46610, 1404, 62994, 29208, 60316, 905, 13866, 1],
   [38856, 20236, 37850, 19575, 11240, 28080, 2743, 24110, 4682, 31446, 18880, 28463, 18943, 51255, 40580, 6347, 1491, 8963, 6886, 23276, 2338, 8006, 59893, 13712, 61401, 6349, 65139, 37901, 20656, 28756, 57377, 39763, 52202, 61371, 36903, 44347, 51717, 16002, 20170, 62353, 40725, 57927, 12872, 13717, 244, 828, 43200, 61852, 52934, 14142, 45608, 38380, 43941, 14009, 19043, 15514, 4118, 64674, 40728, 14225, 54146, 12846, 7003, 21979, 58968, 53181, 14044, 44732, 2555, 3046, 53201, 30560, 8203, 3934, 57375, 32481, 46022, 42812, 24372, 14983, 46674, 63889, 13095, 60992, 29472, 50025, 52971, 43673, 43608, 54568, 7966, 3610, 18882, 33115, 29217, 58917, 45852, 37146, 48075, 3645, 42908, 40561, 6582, 14664, 48451, 149, 13391, 38954, 483, 65285, 10309, 23899, 62069, 38343, 32666, 31310, 14054, 29169, 22250, 38929, 31644, 43951, 51384, 63138, 26789, 546, 13666, 3729, 19932, 30998, 34076, 61990, 890, 5200, 51125, 10939, 7129, 13812, 28187, 7247, 42491, 33199, 50386, 183, 39048, 33075, 9794, 38568, 25555, 14716, 38402, 62665, 18984, 3211, 4227, 8260, 64333, 52928, 4885, 22266, 63400, 34792, 40796, 8947, 28111, 38922, 31349, 21601, 29110, 20286, 52682, 33752, 1], 43864, 14788, true⟩

private def coeffs156 : List (Nat × Nat) := [(15790, 9541), (42567, 44953), (40261, 13118), (63541, 49194), (49960, 15639), (15159, 35128), (1001, 37686), (20475, 19119), (17790, 63030), (16896, 56807), (28952, 42018), (27912, 29317), (48666, 52114), (52022, 13982), (1019, 62073), (45635, 40652)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check172 : runBatch bits 155 state156 coeffs156 = state172 := by
  decide +kernel

private theorem interval172 : CertSound bits 171 state172 ∧
    ∀ n, 156 ≤ n → n ≤ 172 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 155 state156 coeffs156).valid = true := by rw [check172]; rfl
  have hs := runBatch_sound 155 state156 coeffs156 interval156.1 hv
  rwa [check172] at hs

set_option maxRecDepth 30000 in
private def state188 : CertState :=
  ⟨[13912, 63618, 49299, 60037, 3777, 4320, 26314, 3402, 18975, 59655, 1418, 59740, 26897, 63539, 64084, 3477, 27509, 51283, 41854, 64378, 11585, 25347, 21744, 58263, 60130, 18409, 56948, 15634, 51353, 17227, 45920, 45354, 23833, 29415, 19316, 47026, 49202, 10620, 45310, 44959, 56450, 5674, 28804, 62328, 53527, 46271, 41709, 17331, 33322, 6245, 57632, 54504, 31359, 5827, 59832, 6678, 15790, 24326, 65353, 22797, 61497, 29654, 47532, 52104, 19954, 10411, 18948, 62675, 26564, 18035, 13264, 57159, 58718, 28100, 36848, 13847, 24624, 40960, 31520, 41556, 35898, 60562, 2029, 45972, 41418, 40123, 50075, 13018, 20922, 2659, 13000, 37856, 3818, 24426, 2985, 40761, 17720, 2800, 47707, 48825, 44779, 830, 14359, 65166, 41961, 28552, 12677, 37184, 36899, 30511, 32251, 55899, 11344, 52254, 57551, 5795, 55574, 54592, 27506, 159, 36377, 2288, 45408, 65178, 7027, 4836, 3606, 62482, 8408, 10390, 62597, 37559, 7145, 262, 47318, 29064, 26407, 65420, 7235, 14954, 40310, 15663, 30913, 42339, 16215, 13667, 7049, 57758, 43962, 29903, 12616, 41100, 2370, 17866, 48646, 29534, 49014, 52371, 3630, 37439, 40316, 35519, 25859, 697, 62573, 53960, 25072, 25133, 46465, 42781, 51358, 53604, 10669, 3543, 50894, 65007, 4683, 45036, 15345, 37796, 55340, 43414, 22246, 43177, 5757, 44795, 11505, 1],
   [28613, 29896, 35586, 39200, 57760, 50563, 44839, 12192, 59486, 31474, 32300, 33367, 52023, 39694, 43150, 41161, 21136, 53463, 28692, 44474, 37088, 34537, 8936, 47443, 54886, 44720, 14284, 36603, 28806, 31494, 1408, 53164, 27754, 5206, 28702, 48672, 36849, 17085, 2242, 17633, 60259, 19481, 7949, 44518, 20419, 57143, 17704, 36633, 62651, 21532, 14057, 16781, 56502, 64261, 41962, 32605, 15292, 11, 11644, 49481, 41659, 32861, 49308, 64956, 30163, 41499, 52590, 15796, 32236, 52183, 31067, 3725, 44631, 52461, 32101, 17731, 45215, 64070, 15246, 55797, 62211, 59962, 44621, 40816, 64955, 53279, 62892, 47671, 21374, 63214, 64240, 39475, 42947, 52310, 50811, 34911, 9947, 56024, 54544, 42520, 54703, 27325, 34624, 43673, 10084, 51730, 60615, 21366, 7973, 8252, 24528, 27146, 31798, 3404, 35632, 16886, 46622, 53665, 50130, 54008, 35551, 26345, 1893, 64359, 52682, 27341, 7692, 14328, 62128, 40500, 28783, 53822, 32090, 42413, 20280, 29845, 7492, 4138, 53022, 16240, 16086, 13255, 25684, 56837, 17812, 15776, 29749, 57476, 14479, 52598, 48345, 51500, 18369, 17647, 323, 47546, 22294, 56348, 45620, 34732, 23007, 13102, 46051, 52397, 24988, 47594, 15882, 45356, 29011, 27013, 56591, 50069, 31916, 41975, 42711, 56557, 50520, 63773, 51610, 25697, 43204, 59920, 51983, 14420, 39671, 64743, 52459, 47285, 1], 42255, 35220, true⟩

private def coeffs172 : List (Nat × Nat) := [(43684, 32343), (41737, 20472), (61015, 50001), (31625, 60806), (32557, 57715), (9025, 2575), (64001, 36975), (27489, 8718), (13544, 49617), (62412, 2187), (49238, 18177), (9526, 42598), (50307, 33498), (51915, 15419), (63861, 38956), (29741, 38314)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check188 : runBatch bits 171 state172 coeffs172 = state188 := by
  decide +kernel

private theorem interval188 : CertSound bits 187 state188 ∧
    ∀ n, 172 ≤ n → n ≤ 188 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 171 state172 coeffs172).valid = true := by rw [check188]; rfl
  have hs := runBatch_sound 171 state172 coeffs172 interval172.1 hv
  rwa [check188] at hs

set_option maxRecDepth 30000 in
private def state204 : CertState :=
  ⟨[36705, 6095, 52277, 15060, 17694, 14658, 64506, 25095, 20713, 31977, 49831, 6652, 57398, 48018, 32589, 2414, 15516, 42013, 28132, 61341, 47918, 6097, 14684, 39601, 59794, 47102, 22131, 50253, 10229, 63048, 61932, 57614, 51271, 11, 55587, 38723, 10034, 58408, 55546, 30558, 15193, 14665, 60942, 18439, 36535, 45764, 792, 33369, 5860, 46217, 4933, 33667, 6329, 24328, 10399, 23391, 59949, 22946, 27891, 42732, 56344, 58545, 11507, 10797, 27493, 10159, 10995, 28349, 26124, 41072, 43866, 57384, 37859, 39363, 60471, 35194, 17520, 14810, 23490, 21846, 942, 65451, 4355, 50662, 22406, 61376, 31769, 64932, 42628, 12820, 62456, 64458, 35884, 48770, 26071, 53140, 23986, 38109, 11672, 33118, 20389, 60698, 54053, 389, 7923, 15230, 47788, 41657, 53525, 61326, 24588, 63176, 19165, 16214, 60600, 39081, 21077, 4102, 8835, 8362, 39738, 19748, 8282, 42474, 7207, 8835, 30948, 29574, 49725, 3257, 59159, 11027, 30146, 44590, 57042, 15085, 61519, 60803, 17709, 34182, 34813, 20454, 40038, 64158, 42432, 17149, 64237, 65236, 6165, 64699, 26896, 46308, 60893, 6403, 3842, 63365, 24602, 31347, 29113, 14056, 51081, 49960, 19495, 12365, 19390, 10701, 36637, 38273, 47076, 45715, 65063, 1911, 52863, 20576, 19063, 23312, 52799, 56363, 48752, 2807, 57995, 29450, 32739, 57245, 26945, 43947, 43301, 23465, 56088, 43133, 36689, 23869, 48959, 41355, 32612, 22956, 54745, 30715, 63395, 59919, 44655, 37715, 22099, 1],
   [45035, 64115, 58504, 31382, 50602, 37512, 16679, 10399, 20613, 19135, 26384, 42957, 33557, 47024, 37386, 43116, 34664, 44069, 865, 302, 14531, 52011, 14798, 37741, 37566, 2422, 29961, 26589, 7179, 46646, 20765, 63132, 4015, 22774, 26180, 25598, 19746, 51680, 35757, 54850, 23695, 31659, 56546, 21802, 30245, 45757, 41916, 28570, 9480, 22382, 11416, 60539, 17605, 41188, 17723, 44165, 56531, 7788, 29236, 25803, 41342, 23678, 30019, 52066, 1450, 44053, 22668, 56013, 58812, 31784, 64410, 650, 51899, 35118, 50566, 19098, 44480, 9870, 42785, 54324, 21452, 35493, 28265, 54018, 19917, 34400, 28524, 19812, 39666, 37802, 25791, 16489, 2079, 14022, 53280, 54563, 19211, 42223, 65394, 54789, 30703, 42913, 25790, 23460, 42740, 27963, 55087, 63767, 26474, 46523, 26096, 5742, 29419, 27359, 29868, 20208, 3126, 24647, 15766, 26233, 9104, 42773, 40908, 52224, 47276, 11911, 35391, 39959, 19808, 28221, 11134, 58650, 15807, 21318, 8325, 9564, 26280, 11117, 53933, 7225, 64770, 17262, 21023, 64426, 1186, 46379, 55, 33424, 20525, 55619, 36519, 36820, 17163, 6542, 28597, 53875, 16060, 20450, 6272, 19934, 24677, 39204, 36515, 49697, 15589, 27305, 36254, 20070, 51630, 61034, 26118, 11319, 46036, 35879, 64309, 65006, 14035, 11146, 1956, 61850, 61792, 20046, 42079, 52954, 32835, 43333, 7230, 10282, 42231, 7056, 47121, 29322, 64131, 52580, 9032, 33926, 24615, 49362, 36213, 8160, 48332, 44818, 65049, 6200, 1], 12419, 54896, true⟩

private def coeffs188 : List (Nat × Nat) := [(6503, 27620), (52309, 62078), (23271, 9251), (34411, 60895), (22354, 18880), (35303, 63663), (34880, 9559), (5992, 32726), (4669, 53664), (22088, 20382), (10474, 31273), (63635, 43525), (20814, 9550), (2225, 27010), (13863, 23133), (15899, 9788)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check204 : runBatch bits 187 state188 coeffs188 = state204 := by
  decide +kernel

private theorem interval204 : CertSound bits 203 state204 ∧
    ∀ n, 188 ≤ n → n ≤ 204 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 187 state188 coeffs188).valid = true := by rw [check204]; rfl
  have hs := runBatch_sound 187 state188 coeffs188 interval188.1 hv
  rwa [check204] at hs

set_option maxRecDepth 30000 in
private def state220 : CertState :=
  ⟨[48779, 41405, 49550, 353, 37427, 15973, 59137, 26751, 13082, 44130, 6428, 57286, 35232, 48307, 39672, 64979, 22892, 35154, 49745, 14917, 61331, 20328, 46050, 58135, 39473, 31906, 28685, 11560, 36138, 40845, 4283, 37374, 3232, 4680, 11930, 36336, 5490, 8552, 31220, 15739, 56544, 64295, 13572, 29736, 64397, 17777, 24988, 24813, 61088, 54371, 1373, 50553, 2990, 31059, 23341, 53409, 23293, 18961, 20026, 1939, 47241, 1549, 64744, 18538, 28746, 14822, 3359, 17635, 38663, 30021, 64764, 13431, 63178, 42241, 13646, 37399, 56256, 1490, 38669, 42135, 31803, 19277, 12735, 38318, 40668, 64838, 15267, 45906, 60931, 65471, 29695, 45498, 34009, 29238, 8856, 57193, 33045, 49532, 32355, 7223, 64394, 52139, 35730, 18713, 40581, 35742, 42053, 43072, 37205, 29566, 2692, 29275, 5261, 30711, 59759, 18496, 37937, 37979, 29983, 17768, 48231, 55661, 28513, 6167, 13109, 21564, 26501, 39766, 7857, 44722, 19256, 38278, 12719, 29585, 39061, 45391, 12983, 63776, 30011, 64964, 40286, 10556, 49864, 49169, 23856, 36222, 51338, 28007, 22945, 52094, 64579, 63672, 28450, 61655, 7428, 38045, 38135, 6916, 51305, 15883, 63833, 31088, 41243, 19196, 51090, 46997, 18039, 43959, 55604, 4875, 43208, 25600, 39006, 18030, 7487, 37083, 6558, 11244, 63591, 29444, 49798, 63132, 31916, 64822, 30777, 5998, 264, 20174, 63535, 19436, 46838, 36487, 9998, 35373, 2167, 43260, 3364, 24907, 37190, 47702, 46787, 4505, 34108, 4612, 55331, 8636, 39968, 37299, 5426, 44622, 36000, 59045, 26090, 57404, 12334, 32078, 45128, 27553, 49819, 1],
   [49828, 27232, 26300, 61110, 39875, 35604, 53756, 36105, 41403, 34885, 41338, 33323, 29335, 38053, 38242, 19681, 16188, 45044, 60495, 5568, 15269, 32684, 46414, 11278, 57034, 21753, 47054, 41691, 15682, 49169, 47513, 42359, 21093, 17033, 8166, 42883, 11928, 14796, 16294, 31837, 26914, 42781, 38081, 15309, 51214, 14734, 46088, 19872, 47655, 22594, 16835, 48716, 16460, 44876, 47597, 51698, 35657, 40727, 49794, 62016, 26200, 13367, 28404, 57167, 53949, 860, 26215, 21312, 61967, 39192, 51214, 16038, 20407, 22658, 60708, 44187, 62759, 63922, 49721, 26291, 32469, 3941, 64335, 9976, 26635, 52383, 54134, 40443, 49316, 16351, 37328, 25820, 40292, 54866, 12056, 5892, 49223, 32352, 36879, 30971, 60584, 57304, 36872, 27284, 26168, 10874, 23613, 13957, 25899, 16101, 9817, 16884, 51599, 34355, 3725, 62488, 2223, 7121, 57923, 40460, 28853, 1757, 40632, 61615, 58951, 59749, 10157, 41647, 15262, 22313, 44789, 59406, 35249, 51842, 14124, 25833, 1385, 31035, 59040, 54998, 21795, 58361, 14266, 41304, 61525, 30177, 13494, 10668, 57927, 10586, 12471, 2281, 9807, 41750, 18792, 21059, 51759, 62350, 17008, 56720, 39852, 9733, 14220, 34668, 10388, 20784, 21780, 17793, 2113, 9481, 24582, 24259, 61808, 20895, 58673, 61149, 44202, 54147, 59973, 22407, 30536, 43532, 31218, 46085, 43098, 48883, 19532, 57881, 52845, 42408, 64594, 61713, 430, 32202, 2477, 15679, 44333, 12251, 32790, 3214, 64015, 4286, 41527, 62780, 27099, 20059, 51061, 53794, 19780, 12922, 44070, 19223, 27425, 50725, 8938, 33897, 7979, 316, 32391, 34783, 1], 43868, 57925, true⟩

private def coeffs204 : List (Nat × Nat) := [(2578, 44824), (39407, 5893), (22540, 41048), (30946, 56808), (52439, 47593), (29066, 48174), (19348, 39395), (37157, 46336), (47671, 46078), (17818, 18134), (9130, 41561), (37826, 62500), (40705, 8778), (2300, 29882), (26097, 8518), (15036, 18271)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check220 : runBatch bits 203 state204 coeffs204 = state220 := by
  decide +kernel

private theorem interval220 : CertSound bits 219 state220 ∧
    ∀ n, 204 ≤ n → n ≤ 220 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 203 state204 coeffs204).valid = true := by rw [check220]; rfl
  have hs := runBatch_sound 203 state204 coeffs204 interval204.1 hv
  rwa [check220] at hs

set_option maxRecDepth 30000 in
private def state236 : CertState :=
  ⟨[32422, 13626, 10313, 21330, 6237, 34192, 35117, 18964, 53581, 9282, 37033, 52110, 45558, 43110, 14003, 60487, 22208, 6524, 1581, 40836, 64507, 4426, 37883, 52807, 22618, 4577, 14992, 53176, 49021, 46943, 26519, 18899, 60153, 31063, 15520, 25643, 57191, 49063, 42199, 22175, 28925, 38218, 49778, 14230, 20520, 32186, 43121, 56002, 64756, 32921, 2405, 17555, 45559, 39498, 57004, 16500, 50152, 9367, 61826, 58143, 43467, 55462, 22425, 27826, 797, 27813, 29692, 22554, 4276, 8306, 12227, 28884, 5908, 45376, 6709, 26652, 38483, 50460, 40227, 17783, 58350, 10855, 33859, 30921, 20122, 38955, 46207, 41620, 63831, 27637, 20113, 18676, 11071, 52098, 48889, 37629, 51855, 13502, 36685, 54312, 13092, 61700, 37035, 38700, 31825, 34076, 12852, 56075, 50439, 37818, 52621, 32374, 26922, 61153, 8943, 45083, 4730, 45342, 4485, 8538, 38502, 58806, 32679, 1941, 60153, 51366, 40811, 61490, 5895, 41526, 5452, 39063, 10643, 28333, 40016, 34147, 19774, 55113, 17234, 38703, 42707, 8403, 30983, 19584, 32869, 57844, 9173, 61814, 17381, 13171, 50917, 3786, 3401, 62064, 42403, 51974, 63838, 41778, 33513, 11943, 19624, 15735, 33594, 1307, 16382, 31334, 31470, 33832, 19550, 18751, 62805, 43644, 56305, 29347, 61808, 22832, 40795, 26840, 52873, 27952, 43791, 38976, 31313, 11940, 26703, 31352, 54388, 10453, 12173, 8330, 22165, 25694, 20925, 8424, 25656, 14134, 14501, 63013, 40353, 62281, 36763, 21112, 5618, 34090, 18087, 58110, 2166, 56866, 15252, 63799, 23297, 33647, 21133, 12325, 22464, 32733, 30042, 60026, 38488, 45553, 8865, 43379, 25105, 54256, 53177, 41872, 38, 55290, 17881, 12434, 58767, 19893, 9981, 53632, 29250, 1],
   [29945, 24908, 47073, 46606, 18386, 38576, 28166, 58999, 51722, 27510, 64908, 18036, 56883, 33137, 4237, 30235, 5825, 2578, 54387, 820, 4350, 12663, 59898, 27671, 49281, 32878, 65390, 26762, 19299, 47804, 46829, 25158, 23143, 7810, 5488, 19789, 46481, 55668, 3758, 64193, 60315, 44741, 1284, 27140, 21642, 62475, 42637, 3119, 51718, 1229, 36903, 44019, 39185, 41158, 17577, 20667, 59398, 17360, 65255, 8120, 38629, 18090, 31219, 37241, 29364, 26770, 35495, 1021, 53377, 47216, 24660, 59796, 2929, 41170, 17699, 53532, 6775, 61621, 50665, 37437, 31915, 59472, 48297, 58972, 62154, 49199, 14205, 35865, 40102, 14160, 13327, 18080, 14641, 63164, 9992, 35332, 62138, 39417, 63156, 20935, 34098, 40573, 24087, 14095, 17431, 25623, 21184, 64485, 38562, 13118, 45405, 35232, 24748, 59070, 51329, 49282, 60117, 53601, 41514, 1384, 8512, 25198, 8830, 18662, 49489, 48622, 20060, 35331, 14079, 4357, 51496, 5295, 26401, 883, 9494, 54338, 23729, 47566, 5084, 52584, 63431, 24146, 23909, 8054, 49426, 36449, 30500, 3966, 5834, 24721, 43057, 13379, 40218, 35547, 62050, 39813, 43073, 44127, 51522, 55916, 57758, 48468, 43805, 2092, 60878, 8964, 17263, 15412, 40908, 4098, 12087, 18461, 14691, 40910, 38350, 18394, 48830, 20936, 27187, 2912, 61829, 30654, 49051, 25062, 62105, 42072, 63483, 40458, 54086, 10369, 27148, 53629, 8694, 49767, 58485, 13400, 53933, 42593, 43762, 47549, 40625, 45453, 20538, 18815, 42898, 64003, 58445, 59781, 61555, 24333, 22489, 26003, 19311, 61350, 33794, 54369, 9812, 5358, 8362, 52348, 54131, 48427, 51818, 64764, 39940, 25529, 44795, 42645, 41467, 32628, 54028, 64847, 45628, 597, 61214, 31507, 1], 62111, 49951, true⟩

private def coeffs220 : List (Nat × Nat) := [(63203, 25382), (31835, 42351), (6150, 13582), (38362, 60027), (45830, 61463), (56915, 58550), (7481, 56345), (44226, 33895), (35995, 1419), (26368, 22577), (12650, 9119), (26931, 18402), (63856, 27705), (7788, 20179), (62111, 3679), (63264, 30021)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check236 : runBatch bits 219 state220 coeffs220 = state236 := by
  decide +kernel

private theorem interval236 : CertSound bits 235 state236 ∧
    ∀ n, 220 ≤ n → n ≤ 236 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 219 state220 coeffs220).valid = true := by rw [check236]; rfl
  have hs := runBatch_sound 219 state220 coeffs220 interval220.1 hv
  rwa [check236] at hs

set_option maxRecDepth 30000 in
private def state252 : CertState :=
  ⟨[58773, 36283, 6549, 44509, 57626, 55181, 48285, 59041, 56853, 34125, 8124, 8721, 51514, 54062, 52981, 53247, 19856, 55555, 6312, 14486, 40559, 56730, 24090, 49343, 2422, 9350, 56721, 5267, 54678, 35629, 46336, 10942, 12649, 2030, 35023, 58325, 63763, 8372, 23133, 55852, 49861, 51375, 13421, 58641, 28209, 1865, 20580, 27772, 6826, 4419, 16150, 18891, 18566, 35583, 60737, 38350, 52778, 48994, 45212, 35080, 41078, 46142, 38397, 25879, 20568, 51329, 39024, 5971, 52763, 63843, 42712, 32307, 64475, 2580, 25808, 36125, 47147, 12200, 7429, 61559, 4639, 45076, 28542, 18542, 47416, 48032, 3285, 7285, 59175, 49597, 44434, 51734, 32571, 11781, 94, 11020, 57483, 43287, 25180, 12810, 28953, 37226, 51473, 32761, 7349, 37514, 43564, 22967, 6593, 47109, 61394, 13014, 59608, 65144, 54529, 25800, 46120, 59327, 2310, 37118, 57865, 53732, 3589, 45944, 51629, 1009, 7177, 228, 8647, 9544, 35647, 27909, 28668, 34019, 6803, 9564, 49463, 13819, 10758, 1920, 48362, 59857, 19140, 32902, 26470, 26578, 10742, 18986, 47897, 30205, 17494, 20680, 47763, 12207, 41730, 8717, 61572, 29591, 8752, 18051, 9069, 63957, 53645, 46358, 9529, 3262, 23641, 40704, 14090, 18951, 56072, 31581, 41538, 41083, 8028, 56178, 7159, 56463, 10164, 3644, 56738, 59373, 415, 37934, 28179, 12962, 40066, 57722, 65514, 43653, 30512, 48739, 50866, 54078, 10734, 56681, 31872, 63150, 33142, 45513, 11511, 50056, 8632, 60798, 39769, 8386, 2820, 59003, 60247, 10985, 51316, 27573, 47647, 35817, 56416, 58845, 19376, 33284, 26543, 45419, 5386, 34590, 19219, 4620, 6935, 56469, 19141, 53147, 25130, 29122, 64670, 45893, 50195, 53928, 15241, 16117, 34952, 13031, 41436, 38951, 14479, 8957, 16869, 47275, 5113, 65119, 7280, 11631, 16850, 6042, 20752, 1],
   [15439, 44347, 40854, 44416, 34185, 35241, 23764, 3706, 52289, 43892, 25981, 40274, 12786, 27327, 18985, 22659, 32292, 25360, 541, 10120, 27625, 26139, 40400, 8487, 39066, 53516, 6028, 36675, 36609, 5739, 24756, 35952, 29630, 33981, 2451, 41904, 2069, 59681, 33013, 64158, 6716, 2604, 9041, 20531, 13094, 43384, 3522, 54364, 23288, 56438, 17237, 41634, 26074, 25382, 17997, 49420, 57819, 11436, 23762, 13231, 34658, 20870, 60994, 10324, 34457, 60114, 32785, 64735, 46440, 31928, 6906, 38896, 4632, 17069, 65195, 32811, 16419, 28760, 14591, 44865, 52490, 19513, 30330, 24020, 16024, 14997, 35120, 59072, 54144, 22689, 15963, 32050, 64207, 48387, 13828, 31127, 26309, 9817, 33354, 34531, 62851, 12633, 34864, 48538, 26420, 22797, 64581, 25044, 32211, 9486, 43782, 7085, 56385, 12200, 43250, 38708, 4725, 11165, 10422, 22582, 61932, 9145, 17751, 54408, 39219, 28755, 57801, 23739, 25162, 52796, 5213, 60186, 11957, 43364, 49081, 39339, 48321, 7007, 1277, 24242, 27526, 34518, 26141, 35533, 8409, 16894, 46934, 48610, 5962, 52000, 4880, 24895, 13829, 9790, 63585, 14969, 63909, 21316, 44877, 33096, 53587, 51927, 57507, 54640, 48589, 36017, 54926, 7944, 33734, 35851, 12593, 6144, 26402, 44539, 34600, 38163, 58943, 59529, 55141, 34542, 34355, 15728, 28480, 63629, 35366, 47606, 23615, 29678, 36983, 64541, 35553, 22625, 48622, 47020, 37030, 56772, 56440, 38979, 3995, 26975, 60217, 13529, 31640, 53595, 34041, 47848, 10951, 50679, 38630, 63414, 17202, 5164, 30932, 44515, 22177, 35723, 32127, 3826, 19576, 23200, 52739, 24326, 14267, 61793, 3410, 34918, 8130, 25165, 3299, 46282, 4485, 9333, 941, 58103, 54069, 59171, 24694, 3828, 41483, 19351, 20130, 24422, 30550, 54382, 48992, 8432, 371, 54660, 55846, 43643, 59451, 7107, 1], 17992, 27848, true⟩

private def coeffs236 : List (Nat × Nat) := [(40168, 17964), (3023, 15134), (31708, 53958), (15642, 22921), (16224, 36188), (4986, 2445), (61248, 20957), (36837, 46176), (22979, 31626), (26325, 12543), (28752, 9044), (60221, 27977), (53596, 17365), (53838, 18927), (13855, 4895), (13645, 32834)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check252 : runBatch bits 235 state236 coeffs236 = state252 := by
  decide +kernel

private theorem interval252 : CertSound bits 251 state252 ∧
    ∀ n, 236 ≤ n → n ≤ 252 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 235 state236 coeffs236).valid = true := by rw [check252]; rfl
  have hs := runBatch_sound 235 state236 coeffs236 interval236.1 hv
  rwa [check252] at hs

set_option maxRecDepth 30000 in
private def state268 : CertState :=
  ⟨[8060, 56313, 10860, 16185, 5178, 5963, 37417, 594, 56918, 40357, 57440, 54467, 58275, 1968, 38635, 59228, 61039, 3480, 63670, 65107, 3103, 30790, 9066, 24947, 38089, 45534, 65468, 65180, 19287, 30626, 37596, 6913, 22895, 637, 42838, 52805, 17936, 53867, 59192, 63562, 13859, 23380, 32725, 52452, 18327, 50686, 16081, 12429, 41922, 46744, 49332, 18490, 24206, 64473, 24709, 34369, 33690, 26343, 61224, 47033, 49309, 54450, 21579, 758, 25020, 57962, 33998, 798, 23113, 49143, 29900, 35132, 3278, 55781, 54652, 7938, 50382, 23728, 51581, 46391, 43289, 33182, 1412, 64371, 55459, 58446, 41786, 35117, 56594, 29656, 36885, 50486, 52619, 9368, 47223, 23241, 53234, 49850, 12934, 18809, 15814, 48810, 59265, 42221, 35206, 29536, 60974, 27726, 23124, 18688, 49331, 42686, 12452, 26047, 59902, 12105, 46602, 54519, 34428, 13221, 10919, 65016, 159, 12045, 28569, 12043, 32342, 15775, 32744, 27848, 29688, 54883, 11097, 9994, 45967, 14926, 15591, 41980, 18323, 37149, 25112, 2957, 36160, 55172, 63273, 49107, 38427, 25489, 47925, 54672, 41647, 57149, 63548, 9859, 26881, 43122, 7109, 54791, 39456, 4511, 1936, 30838, 59237, 25043, 1179, 6844, 8448, 50964, 51487, 44150, 54497, 60831, 30451, 46572, 364, 25772, 34500, 34693, 12452, 1719, 63689, 18336, 23070, 54317, 11767, 13629, 19497, 62988, 40061, 53555, 11308, 61438, 28899, 40506, 27396, 22538, 1286, 783, 9592, 36697, 33545, 40795, 51825, 40018, 108, 35279, 23317, 48228, 39719, 26465, 57984, 58368, 41357, 56636, 63652, 42628, 20511, 26906, 52163, 52714, 56923, 2426, 42395, 17213, 55988, 63604, 17074, 57681, 13750, 61137, 57259, 56367, 30750, 54168, 16854, 23820, 14493, 171, 33658, 22225, 8128, 53608, 27465, 28535, 34859, 58467, 461, 15215, 48545, 8831, 25058, 42279, 1765, 15727, 54851, 57952, 62094, 39840, 6281, 34324, 36326, 50520, 64367, 42574, 2856, 42171, 39977, 1],
   [39073, 4703, 46858, 48787, 61213, 6209, 38142, 52319, 7451, 55252, 2825, 60994, 10966, 6765, 54416, 24484, 2088, 6966, 17157, 6566, 41668, 9746, 25631, 5746, 14180, 49859, 37840, 20400, 22904, 39869, 26760, 19635, 52337, 50502, 1588, 36717, 49921, 58283, 809, 29985, 24031, 20816, 25883, 50873, 32036, 63356, 3141, 60945, 12673, 36022, 10216, 63511, 54480, 48860, 45598, 24725, 26190, 25209, 2997, 49250, 11416, 34334, 23472, 50598, 51395, 9475, 43871, 47738, 43369, 43486, 130, 19405, 40866, 38452, 64561, 36865, 47556, 18725, 20594, 43224, 2909, 30222, 46557, 6305, 28230, 27287, 45148, 41465, 5396, 65116, 23506, 45831, 49863, 48137, 33173, 44282, 2390, 1503, 46517, 15934, 10399, 35733, 19134, 34527, 61066, 4639, 63826, 48883, 18506, 61049, 26255, 31673, 59175, 38335, 20522, 45221, 28046, 33743, 3649, 14834, 59030, 3250, 28139, 28637, 24257, 52210, 30865, 7301, 4487, 14995, 12621, 17611, 44204, 6784, 5951, 1216, 16124, 20597, 34297, 28330, 5471, 25204, 792, 20656, 12614, 20719, 3415, 17757, 54819, 12829, 39475, 65269, 58612, 62242, 52572, 44482, 20166, 2892, 4822, 38639, 13822, 61656, 17864, 64480, 35371, 39177, 59721, 42564, 38200, 43118, 62183, 21280, 48360, 51902, 51598, 44749, 34850, 14130, 42206, 15261, 62265, 14495, 45799, 31723, 33319, 30157, 52993, 26270, 23591, 21402, 48894, 53772, 31224, 15004, 30023, 38531, 34336, 22304, 7779, 2381, 60874, 51893, 3811, 13140, 32018, 2735, 25523, 42380, 41249, 48615, 61084, 31605, 29858, 7824, 27979, 39229, 29430, 39083, 62141, 56274, 44587, 50292, 15923, 20026, 43494, 19745, 53223, 38679, 21636, 43234, 17852, 64831, 16653, 31322, 57118, 47179, 26565, 29521, 24890, 11109, 61917, 5944, 47433, 52782, 54006, 42868, 61521, 47132, 16086, 23681, 4869, 59454, 12608, 56704, 14017, 44848, 64724, 54705, 29931, 21892, 10467, 1177, 61394, 51665, 5454, 17588, 53753, 64920, 1], 64833, 45159, true⟩

private def coeffs252 : List (Nat × Nat) := [(8644, 42682), (40287, 24616), (44054, 64795), (8189, 41520), (34842, 53549), (16588, 15684), (58174, 32898), (51214, 24968), (33656, 5633), (41170, 63043), (51812, 59657), (44932, 24306), (60340, 63194), (58394, 9805), (4523, 29537), (40578, 36151)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check268 : runBatch bits 251 state252 coeffs252 = state268 := by
  decide +kernel

private theorem interval268 : CertSound bits 267 state268 ∧
    ∀ n, 252 ≤ n → n ≤ 268 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 251 state252 coeffs252).valid = true := by rw [check268]; rfl
  have hs := runBatch_sound 251 state252 coeffs252 interval252.1 hv
  rwa [check268] at hs

set_option maxRecDepth 30000 in
private def state284 : CertState :=
  ⟨[16296, 34333, 46209, 39775, 56036, 43328, 55133, 63696, 53547, 1788, 41718, 18194, 44175, 56753, 12472, 27175, 22278, 9548, 21764, 30682, 47678, 12142, 32428, 26814, 16391, 24757, 62398, 25874, 12478, 45880, 43430, 41791, 53077, 48426, 54262, 26101, 5449, 22297, 4411, 30568, 63106, 35126, 31624, 21167, 14130, 11998, 21490, 32201, 8027, 40577, 56369, 64619, 17874, 43079, 39984, 15206, 18408, 56010, 49576, 36504, 43508, 51288, 4226, 25992, 60131, 49996, 37920, 57503, 5703, 41219, 25632, 49376, 33946, 19571, 14107, 14797, 63429, 18519, 61897, 11716, 27647, 42515, 52806, 50386, 1772, 14109, 18124, 17891, 4294, 57771, 57116, 61636, 60183, 45971, 17526, 38364, 29518, 18666, 33348, 3965, 4546, 5484, 34975, 4036, 49012, 43281, 16704, 44909, 4347, 53316, 64360, 56406, 63282, 49821, 29108, 33302, 33092, 11428, 44873, 9718, 9044, 44027, 33670, 40821, 3447, 22760, 45384, 40928, 35590, 21657, 59681, 61527, 16322, 34054, 14597, 49004, 15135, 39688, 26381, 2758, 29502, 20977, 12810, 61838, 37100, 35726, 64712, 47103, 4588, 26196, 17585, 13405, 20046, 17589, 59102, 65076, 35657, 42312, 18070, 23126, 48710, 36151, 51239, 17361, 13753, 3923, 42598, 9938, 15683, 5206, 53692, 17234, 45046, 15391, 64280, 47738, 17335, 28319, 26507, 19343, 47082, 51590, 21084, 59904, 13898, 14266, 57875, 10215, 60251, 51354, 33466, 49164, 19702, 26374, 31136, 39062, 62729, 29463, 24340, 17889, 268, 15075, 30828, 41656, 27380, 24579, 27099, 17314, 54894, 36163, 25791, 61475, 5201, 32888, 51459, 28522, 39781, 12404, 27570, 55775, 10826, 62960, 18469, 64895, 239, 45143, 5376, 21329, 39610, 28450, 51662, 25723, 24726, 60359, 11838, 56690, 56941, 37148, 11634, 14156, 41782, 7992, 44485, 16123, 8759, 41190, 18270, 15504, 65219, 41579, 15821, 63424, 58960, 8555, 62692, 19090, 10670, 18194, 59435, 26645, 60319, 53171, 39756, 64223, 9957, 9142, 53138, 19632, 61476, 4232, 8112, 14045, 55881, 31939, 26805, 36261, 17771, 25692, 34061, 56157, 15686, 63845, 2893, 1],
   [30736, 4593, 28311, 20175, 34774, 60922, 51384, 20856, 40985, 36789, 48024, 28692, 35886, 57842, 51391, 59503, 49423, 34551, 30437, 52061, 18442, 43575, 56146, 43937, 44748, 49184, 44923, 10560, 19118, 49612, 46728, 19674, 21267, 17353, 51971, 18144, 53026, 61770, 18167, 20008, 34884, 19481, 20829, 39952, 50632, 27863, 35795, 14936, 59955, 44215, 4276, 48743, 64616, 6090, 63805, 59842, 30158, 22354, 15720, 41644, 36325, 19730, 42597, 47284, 47598, 2817, 10167, 14609, 53657, 50884, 63484, 55831, 47389, 11212, 60031, 35646, 36770, 49827, 5503, 62738, 58675, 25146, 7363, 52364, 44821, 56567, 34188, 63200, 3551, 53879, 36663, 63513, 20480, 30918, 32652, 2602, 58290, 24176, 39441, 5978, 31906, 45933, 12292, 31453, 6077, 33244, 37808, 55615, 47919, 26738, 28291, 48370, 29276, 43181, 24437, 27325, 34689, 4378, 58960, 16377, 30324, 42623, 44828, 7981, 5162, 36446, 17705, 59611, 43432, 47818, 55768, 102, 64580, 21226, 37659, 44728, 49569, 4722, 19338, 12293, 46529, 1045, 38360, 57489, 49366, 48485, 37014, 2296, 30504, 45181, 47431, 62975, 29285, 26132, 8428, 39830, 45437, 63333, 61624, 61349, 62559, 35251, 11000, 21064, 7172, 64487, 54549, 56752, 37833, 44272, 58630, 17153, 763, 11859, 39826, 46981, 21549, 61605, 56329, 27041, 57810, 7854, 24701, 8478, 2575, 60401, 56559, 30685, 61992, 11820, 48472, 23445, 2949, 63808, 31372, 8028, 19127, 34522, 56929, 34671, 51853, 60967, 33057, 7537, 30723, 602, 46805, 18113, 18309, 58870, 36193, 14639, 46428, 47984, 18681, 24771, 37017, 57425, 52924, 12808, 57546, 36159, 2940, 48019, 64581, 25927, 18442, 1168, 35099, 61162, 24675, 63061, 18612, 2343, 56000, 14416, 33373, 54716, 37564, 22079, 41147, 34183, 24763, 44575, 3006, 65267, 61678, 30935, 15093, 50879, 3915, 413, 13760, 28846, 52008, 5936, 21216, 29648, 60294, 51023, 64820, 5297, 14897, 43131, 25074, 54791, 41270, 56223, 11192, 56437, 14959, 50099, 1010, 47175, 57922, 5378, 25883, 33268, 30674, 42155, 2172, 18587, 34300, 13835, 1], 12009, 16741, true⟩

private def coeffs268 : List (Nat × Nat) := [(60097, 10421), (53310, 31890), (50662, 18234), (10060, 34422), (49424, 24920), (15214, 25165), (28598, 10592), (16271, 405), (27374, 15439), (39431, 63249), (9228, 62232), (35401, 44395), (13694, 41454), (1888, 4788), (44501, 51748), (54579, 38108)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check284 : runBatch bits 267 state268 coeffs268 = state284 := by
  decide +kernel

private theorem interval284 : CertSound bits 283 state284 ∧
    ∀ n, 268 ≤ n → n ≤ 284 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 267 state268 coeffs268).valid = true := by rw [check284]; rfl
  have hs := runBatch_sound 267 state268 coeffs268 interval268.1 hv
  rwa [check284] at hs

set_option maxRecDepth 30000 in
private def state300 : CertState :=
  ⟨[21912, 16724, 62237, 20912, 59097, 44803, 31134, 61619, 11544, 63686, 18290, 13229, 3977, 49179, 17540, 20479, 45746, 45159, 11493, 8908, 5363, 24670, 10400, 39351, 30844, 3515, 6615, 14059, 27694, 12848, 25656, 32017, 56064, 53718, 45268, 12428, 35603, 38614, 45431, 60213, 50821, 37128, 64005, 47703, 14982, 687, 26912, 29038, 21293, 27910, 17565, 56424, 28268, 16062, 48121, 21250, 22086, 43846, 43, 39433, 35753, 2837, 20143, 1872, 17972, 36734, 28135, 42675, 40191, 58150, 19076, 10408, 24754, 49949, 46130, 15698, 50751, 44593, 50906, 26400, 29073, 11009, 58561, 12387, 23756, 30186, 50829, 56765, 56204, 56223, 8557, 20521, 47638, 4546, 28146, 1740, 3599, 53730, 14243, 47544, 54852, 21808, 48219, 62093, 10839, 37026, 20503, 17616, 10593, 64071, 13396, 52313, 4996, 60214, 37493, 24711, 27936, 54070, 41940, 20835, 26747, 52435, 53441, 29602, 65060, 37667, 20824, 8362, 12951, 57441, 21356, 50838, 38761, 63084, 63998, 12122, 44717, 64418, 37867, 34603, 55776, 35807, 43104, 48354, 63202, 43725, 8482, 20806, 10479, 38785, 29449, 26684, 6363, 18990, 23113, 6451, 33084, 52391, 54315, 34990, 17880, 45530, 28896, 62581, 17235, 54511, 1035, 16145, 22754, 43094, 13483, 64517, 51246, 53288, 40157, 21791, 49520, 48087, 9993, 10509, 55808, 48226, 64858, 31409, 49745, 21184, 52191, 45590, 61268, 43404, 6088, 47178, 35731, 60863, 15718, 27660, 23183, 60568, 64418, 46233, 62604, 56193, 5915, 63121, 19143, 9933, 24680, 9209, 38085, 8384, 7410, 53789, 15285, 46464, 59310, 52072, 55518, 30439, 8752, 64456, 54879, 45197, 601, 49213, 60431, 58518, 65390, 12149, 64501, 2814, 58914, 2076, 237, 16810, 42163, 36240, 46287, 16929, 18891, 6923, 32302, 9092, 59029, 51060, 32519, 57379, 38127, 45572, 34727, 37971, 31253, 24344, 35517, 46400, 10478, 9423, 5298, 16620, 19235, 59845, 6344, 65443, 6308, 30721, 39808, 17392, 37810, 57524, 17086, 40801, 10725, 57781, 33366, 11041, 18683, 17481, 31328, 19815, 24023, 64019, 31687, 55773, 28595, 38307, 536, 62867, 16432, 37977, 58900, 60948, 11381, 20081, 20943, 8390, 60055, 28157, 2225, 6824, 14337, 1],
   [35820, 8445, 58432, 16925, 9123, 447, 62869, 37593, 64531, 12499, 27325, 35672, 11741, 22257, 57488, 54263, 11159, 26464, 28766, 63600, 34609, 47842, 131, 37096, 39801, 33367, 36790, 56068, 59820, 55941, 19550, 57178, 63207, 58843, 49556, 8146, 52622, 12812, 59835, 3204, 13055, 59178, 39355, 23760, 46111, 52741, 41238, 45667, 14571, 58044, 29835, 32698, 62334, 64134, 7960, 37485, 22561, 60838, 18787, 62482, 43916, 47729, 25363, 45866, 20120, 6366, 13496, 2054, 39808, 34168, 15395, 43989, 10499, 45383, 43581, 53535, 11816, 28058, 6879, 58003, 47993, 64073, 63590, 30225, 6704, 3140, 2506, 7911, 12317, 35662, 28353, 38611, 61921, 23775, 14989, 48470, 32670, 40252, 23475, 19574, 65297, 30860, 12036, 266, 29728, 11153, 21764, 53311, 64021, 20435, 37978, 23272, 48384, 2010, 42912, 17171, 42973, 44171, 13042, 37713, 38672, 51437, 5504, 22404, 16140, 27902, 48114, 64934, 46152, 39792, 18311, 9068, 8899, 3876, 27428, 45306, 14415, 43755, 13201, 38153, 13518, 56034, 27675, 55251, 49882, 36532, 20269, 17496, 51970, 21377, 56544, 52433, 4988, 20818, 27391, 2804, 64165, 52406, 45205, 23394, 1948, 24605, 50623, 46175, 13738, 52948, 54978, 22088, 10223, 51958, 26998, 59607, 50025, 3799, 25615, 64072, 29290, 59777, 34277, 56465, 5303, 28966, 21784, 31116, 29907, 53407, 1088, 36803, 6772, 9854, 36529, 53494, 15219, 13344, 56012, 10892, 19464, 5236, 64196, 19687, 11463, 36993, 4262, 8616, 27765, 2035, 58838, 50937, 1037, 8034, 21340, 61197, 4008, 47502, 53269, 28015, 51569, 55014, 61416, 36462, 60271, 25411, 12015, 21045, 21984, 55623, 36329, 13316, 23103, 60653, 29936, 64941, 22563, 59942, 56629, 36343, 46083, 53125, 15742, 8978, 39763, 52083, 64534, 56772, 58324, 51436, 20456, 21296, 6180, 36477, 14430, 46507, 7060, 35354, 27375, 37674, 19330, 26319, 32046, 12675, 31792, 50444, 14987, 59387, 52943, 27071, 54411, 19115, 13385, 56222, 50780, 5813, 34831, 7782, 56279, 3419, 63647, 31948, 40786, 3897, 4130, 13891, 52018, 11351, 10745, 52953, 26304, 51325, 62480, 42941, 49720, 55002, 41432, 56108, 21033, 27601, 46321, 1296, 5540, 39039, 1], 49485, 41770, true⟩

private def coeffs284 : List (Nat × Nat) := [(57018, 41149), (56371, 27875), (56475, 17788), (10977, 14637), (38365, 7818), (61556, 28664), (10817, 23094), (54856, 47635), (23688, 62594), (4833, 3826), (5930, 24006), (46596, 1738), (2100, 6772), (53887, 45766), (40197, 17789), (40819, 12853)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check300 : runBatch bits 283 state284 coeffs284 = state300 := by
  decide +kernel

private theorem interval300 : CertSound bits 299 state300 ∧
    ∀ n, 284 ≤ n → n ≤ 300 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 283 state284 coeffs284).valid = true := by rw [check300]; rfl
  have hs := runBatch_sound 283 state284 coeffs284 interval284.1 hv
  rwa [check300] at hs

set_option maxRecDepth 30000 in
private def state316 : CertState :=
  ⟨[15686, 12814, 17201, 58897, 47896, 10850, 14224, 6656, 10695, 55272, 53973, 44543, 42883, 6505, 34370, 45770, 40085, 20728, 32567, 54285, 31701, 22723, 42109, 50241, 26025, 55086, 11195, 11282, 19493, 61609, 13393, 5478, 49116, 15791, 42751, 26843, 3491, 54719, 5443, 12965, 19449, 63641, 37554, 31983, 35291, 12704, 24846, 53779, 30937, 22140, 62496, 18665, 56992, 40667, 47014, 38218, 20764, 50449, 2356, 29178, 19509, 1658, 46627, 19454, 29596, 12744, 63541, 26430, 36581, 23460, 56454, 61469, 49720, 23356, 5175, 61272, 19819, 42715, 34142, 62702, 18130, 1959, 30032, 36523, 10773, 1537, 53803, 6617, 35595, 58241, 2389, 57150, 42890, 59770, 47363, 56414, 28345, 44150, 51763, 34966, 58852, 3407, 61438, 19425, 64876, 37420, 36811, 52214, 29841, 52232, 31555, 13744, 48365, 42966, 44119, 30933, 5513, 2715, 16336, 6256, 5341, 65317, 45418, 19795, 29406, 61655, 56214, 28229, 39052, 8328, 60695, 32903, 50091, 47151, 6383, 20076, 35095, 33592, 26350, 29693, 61105, 43758, 23265, 16205, 55459, 10960, 12971, 12479, 8238, 45119, 19064, 15489, 47543, 61543, 39909, 1046, 3844, 12018, 65473, 24659, 12854, 35070, 6109, 59554, 43823, 22936, 6374, 41457, 56787, 12093, 61075, 60319, 48189, 56662, 49228, 28407, 6553, 41829, 29328, 15496, 48058, 34726, 380, 29553, 55760, 46887, 21940, 64715, 23980, 48947, 22491, 5790, 49184, 41659, 53879, 3498, 60082, 64690, 63731, 36502, 58835, 64640, 38471, 48933, 64061, 36215, 20127, 36878, 64399, 34091, 50191, 21201, 16622, 54521, 58941, 20389, 59343, 19828, 30816, 46785, 2504, 49709, 19644, 51295, 21527, 65013, 60202, 40868, 54666, 34366, 49460, 9939, 14289, 20358, 53326, 57142, 43299, 34863, 24286, 11426, 6230, 49791, 15665, 58542, 12879, 32244, 37834, 5942, 51512, 6216, 23628, 37891, 40723, 18691, 8090, 21422, 12950, 20885, 53236, 41668, 36084, 7218, 40955, 12551, 19914, 16085, 25061, 30833, 48211, 20252, 19620, 13706, 30709, 35336, 47445, 1916, 15365, 22590, 36006, 10853, 54749, 33673, 24555, 13539, 31070, 56995, 47169, 43103, 22594, 47260, 17995, 9895, 21726, 51060, 20563, 25532, 31296, 28698, 10506, 56805, 26390, 59597, 6573, 3635, 57455, 43861, 10477, 37486, 1382, 16930, 65192, 12998, 14897, 41111, 1339, 1],
   [40870, 55801, 33578, 28637, 51810, 19648, 37327, 55547, 13136, 54353, 49986, 11716, 479, 2061, 12183, 21269, 64962, 27177, 20863, 6426, 58053, 60729, 46806, 32386, 26434, 43108, 35295, 2898, 16909, 48768, 45424, 62071, 231, 10816, 60330, 65125, 10378, 35526, 54946, 30954, 64630, 50534, 19156, 31857, 60825, 25748, 28661, 1857, 5191, 15870, 61325, 9878, 49609, 26412, 54144, 50578, 44365, 51765, 18907, 11983, 59266, 54428, 6971, 37513, 5007, 35139, 23615, 63323, 34198, 14522, 25068, 57033, 64178, 39934, 25028, 21021, 62136, 58435, 63866, 841, 63078, 37446, 2838, 57056, 48700, 8682, 29505, 36144, 39160, 20567, 7883, 5017, 64303, 11069, 36010, 53609, 59162, 35212, 28604, 22651, 47977, 33790, 37791, 16080, 14761, 18243, 9212, 48367, 62950, 53148, 19411, 2974, 61625, 51842, 49048, 43429, 47637, 48370, 29409, 46181, 17715, 49456, 63266, 63084, 46397, 17215, 40704, 63085, 62348, 4276, 41934, 8091, 8620, 1780, 17175, 37741, 33525, 3913, 61508, 51757, 6503, 53516, 20160, 32514, 60522, 23794, 41016, 38897, 54107, 58432, 3622, 13695, 14678, 31294, 19157, 32487, 7593, 40390, 8091, 61409, 10915, 35103, 1895, 36637, 12804, 44615, 15822, 25184, 53309, 10486, 29951, 50985, 40700, 59674, 26070, 26191, 9006, 6599, 7657, 30261, 62882, 16197, 43394, 10950, 17499, 64171, 40449, 61336, 35518, 7907, 37269, 9439, 27737, 19911, 41896, 53628, 38173, 9369, 13170, 35854, 39695, 60595, 40551, 58325, 33713, 18357, 12561, 1058, 12920, 29294, 54650, 23262, 62300, 60050, 10221, 23062, 30599, 4039, 4698, 42124, 51019, 54760, 62919, 46330, 50732, 752, 36539, 30686, 63098, 50642, 36870, 37536, 22761, 61022, 5920, 58615, 2615, 58712, 24482, 1436, 5290, 56084, 34832, 61287, 12668, 6336, 64319, 45501, 41398, 49588, 944, 42217, 26810, 43409, 27454, 21497, 10024, 50246, 26227, 46192, 55751, 63287, 32113, 20186, 2929, 15237, 63892, 50549, 29000, 57331, 49285, 30852, 36532, 56530, 63118, 33035, 20697, 19162, 39863, 65479, 46175, 31609, 30316, 27137, 14656, 54625, 19928, 36582, 53180, 20838, 4161, 58659, 5289, 46510, 42332, 11331, 38024, 48897, 37903, 18672, 391, 22043, 14806, 48856, 39467, 9992, 35748, 10476, 18398, 43587, 63472, 63468, 4424, 46044, 35533, 42502, 1], 61660, 35638, true⟩

private def coeffs300 : List (Nat × Nat) := [(57470, 3659), (57592, 50226), (14925, 61039), (4468, 28758), (56602, 35525), (36453, 1673), (39275, 48884), (14796, 50020), (13234, 3888), (34471, 39120), (64755, 58845), (45861, 9733), (43835, 18619), (39662, 55321), (38469, 30376), (24358, 19674)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check316 : runBatch bits 299 state300 coeffs300 = state316 := by
  decide +kernel

private theorem interval316 : CertSound bits 315 state316 ∧
    ∀ n, 300 ≤ n → n ≤ 316 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 299 state300 coeffs300).valid = true := by rw [check316]; rfl
  have hs := runBatch_sound 299 state300 coeffs300 interval300.1 hv
  rwa [check316] at hs

set_option maxRecDepth 30000 in
private def state332 : CertState :=
  ⟨[12105, 46021, 12560, 55334, 38018, 10295, 11837, 60499, 53809, 44183, 18336, 60424, 29218, 56028, 22772, 59485, 29332, 51133, 8007, 3379, 24973, 20939, 37488, 48350, 42392, 48021, 12766, 61590, 14149, 55988, 42368, 28649, 21198, 33102, 51788, 47629, 4550, 8342, 47649, 19074, 36537, 34512, 14941, 12683, 54850, 25995, 2297, 46642, 46228, 49947, 2693, 24552, 56183, 36619, 56915, 35546, 10037, 42300, 5947, 29852, 35365, 64882, 33768, 20463, 14821, 19043, 52449, 12631, 27678, 30858, 40656, 11947, 30759, 53714, 22632, 31070, 11349, 42419, 39615, 56792, 24932, 6965, 27961, 22107, 12681, 22272, 61683, 53726, 16528, 9164, 60549, 55986, 35150, 34380, 58035, 38156, 64137, 60079, 35394, 1007, 53272, 14266, 33830, 48700, 53258, 64313, 64058, 28265, 56861, 65452, 23294, 31181, 22196, 36440, 60050, 48007, 39593, 63986, 5226, 9959, 49144, 48251, 17025, 39819, 47472, 7990, 64322, 8824, 20404, 32833, 23360, 7933, 38713, 3876, 55073, 25049, 13149, 53596, 4445, 13829, 56977, 34649, 18127, 37961, 9720, 62697, 2526, 52849, 27974, 33625, 45292, 27327, 9892, 30017, 10127, 49136, 31438, 2073, 39006, 20925, 29392, 6520, 24165, 65072, 27031, 46879, 56413, 54421, 48628, 29874, 63955, 41196, 17431, 32646, 57251, 58227, 62720, 9347, 44484, 55694, 21060, 12990, 39193, 3363, 35289, 3801, 11596, 31100, 16382, 33034, 46883, 10619, 52704, 44598, 38006, 58253, 16630, 24057, 44721, 60620, 21492, 47582, 16354, 53681, 22747, 32138, 62420, 20844, 9690, 41045, 64103, 44256, 33962, 61048, 46922, 19459, 29704, 51018, 3563, 45138, 20551, 61013, 61267, 65243, 45053, 64744, 22415, 5818, 9388, 51977, 60250, 42963, 4737, 7165, 20428, 19398, 40886, 32260, 59988, 28665, 27306, 51992, 8678, 10647, 39330, 8905, 47514, 56634, 41888, 16556, 24312, 53745, 12952, 4379, 9172, 49096, 40781, 42889, 22629, 28922, 21380, 22176, 40460, 59335, 45815, 58479, 4164, 21127, 12764, 23216, 63771, 55073, 37247, 48729, 30414, 63714, 11963, 62472, 31006, 51682, 50035, 31562, 2911, 38979, 51888, 7415, 59959, 33845, 45612, 60322, 35344, 4597, 22414, 34015, 19526, 16563, 21905, 29656, 61267, 16225, 65217, 40460, 38341, 14811, 27510, 43492, 54855, 56962, 1056, 47124, 58948, 50642, 47205, 22954, 54030, 64348, 60760, 27824, 37817, 1206, 63283, 64072, 235, 63388, 31170, 7032, 36922, 3381, 12198, 51503, 12103, 1],
   [55043, 55155, 14750, 40806, 40030, 3433, 17288, 53221, 2497, 21715, 7928, 55077, 45762, 12992, 18213, 60277, 61016, 18124, 10691, 29577, 36481, 46743, 55842, 44493, 38836, 63395, 62812, 6415, 60263, 21914, 23144, 35473, 50048, 52797, 17702, 60389, 50682, 11815, 37106, 57399, 59922, 13669, 36107, 26890, 42923, 51488, 57861, 61002, 13958, 37423, 15453, 30449, 49080, 53463, 37200, 13620, 64114, 60692, 10298, 23650, 10470, 64903, 15011, 11128, 60215, 54040, 43060, 33852, 22352, 53050, 46272, 26489, 27318, 56765, 9278, 49346, 35101, 27133, 1655, 31916, 61689, 5096, 18977, 56228, 27297, 46683, 60811, 40932, 56551, 3007, 1937, 62040, 10792, 8908, 58403, 21, 3623, 29587, 65384, 2068, 29651, 58181, 25637, 36407, 39397, 3940, 45548, 21126, 11858, 16885, 47553, 44249, 10532, 35928, 37246, 14945, 39000, 15103, 31714, 18536, 15749, 60784, 19333, 30351, 29509, 48595, 18227, 48729, 5819, 33196, 49107, 63913, 7614, 17401, 56860, 28828, 64853, 45559, 26387, 15663, 24871, 20348, 50902, 62904, 57397, 47768, 30844, 39207, 36613, 6831, 10568, 41628, 30600, 61670, 20308, 19469, 3272, 18114, 38237, 38253, 42133, 52931, 14365, 55625, 30347, 41222, 32835, 18986, 13216, 41250, 64556, 21920, 41262, 14766, 10315, 59045, 48441, 24144, 47141, 22032, 2442, 57317, 43573, 16516, 6365, 46912, 46928, 50680, 11176, 31497, 19332, 31716, 1911, 33338, 50889, 65201, 5369, 18339, 42465, 20163, 3286, 46653, 62838, 12684, 15140, 47661, 1327, 19599, 52812, 17397, 34305, 304, 21153, 20021, 40565, 28844, 42618, 62890, 50509, 15294, 42001, 13457, 16459, 34564, 2847, 1584, 4538, 7974, 34587, 16783, 58659, 33608, 47924, 4984, 24683, 13247, 2542, 26417, 12492, 11318, 23597, 17981, 36876, 14326, 44598, 36598, 12640, 65147, 53914, 51236, 4080, 9629, 10307, 42812, 30376, 16316, 13746, 23341, 9122, 10497, 37227, 33291, 64270, 53868, 27185, 34110, 31744, 22746, 42348, 43933, 1017, 3978, 62131, 37069, 60799, 64506, 57480, 56297, 3413, 36872, 32157, 57858, 59889, 1303, 53565, 11453, 22283, 60483, 17380, 31358, 12321, 62484, 29146, 58891, 40088, 64212, 16728, 915, 49306, 40905, 40559, 51277, 10899, 6667, 56722, 3228, 18325, 53527, 52473, 45083, 62833, 23282, 32353, 59993, 29468, 60606, 59491, 27549, 9329, 35423, 24609, 8705, 60172, 33666, 55257, 13917, 9410, 21603, 60061, 14589, 21916, 55405, 1], 29709, 56938, true⟩

private def coeffs316 : List (Nat × Nat) := [(45827, 39808), (2736, 33255), (21264, 45276), (55319, 35333), (7247, 15836), (25341, 52485), (23510, 63446), (28055, 14966), (22514, 56919), (64331, 19638), (61621, 41295), (45767, 56698), (47313, 32973), (20280, 34578), (17921, 37260), (22219, 11214)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check332 : runBatch bits 315 state316 coeffs316 = state332 := by
  decide +kernel

private theorem interval332 : CertSound bits 331 state332 ∧
    ∀ n, 316 ≤ n → n ≤ 332 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 315 state316 coeffs316).valid = true := by rw [check332]; rfl
  have hs := runBatch_sound 315 state316 coeffs316 interval316.1 hv
  rwa [check332] at hs

set_option maxRecDepth 30000 in
private def state348 : CertState :=
  ⟨[19190, 21309, 6264, 27959, 39048, 56546, 8051, 35618, 61344, 45528, 40629, 25880, 45797, 60024, 23947, 17967, 7765, 51588, 51874, 44593, 36126, 29439, 55807, 15167, 43092, 2334, 50698, 58783, 1380, 33798, 22165, 53974, 30627, 46654, 38518, 41495, 24078, 7985, 65285, 16699, 64434, 61265, 59118, 16271, 63533, 33486, 60506, 41426, 10547, 25794, 54174, 47870, 1251, 27588, 148, 51672, 58873, 27389, 52239, 39070, 58984, 38355, 11046, 31142, 5000, 13787, 25127, 35391, 56566, 19485, 59960, 2696, 42423, 29088, 61577, 52093, 50841, 65416, 7149, 53877, 48328, 52126, 18332, 42673, 11204, 14140, 39884, 50767, 57588, 8562, 41167, 63378, 1291, 45561, 40994, 21952, 29360, 41955, 15855, 62140, 34052, 35001, 40246, 33190, 64902, 24840, 62715, 48435, 25819, 45260, 42353, 21420, 568, 36573, 45068, 14438, 46496, 41543, 13736, 27253, 44425, 40160, 14200, 16866, 12794, 2435, 14277, 54378, 29380, 59950, 15580, 56488, 60989, 18366, 56116, 48561, 45003, 60163, 23407, 5744, 38839, 8749, 8543, 36812, 131, 16515, 36517, 42253, 18560, 61782, 10163, 21951, 46820, 44069, 24449, 6820, 46602, 15944, 13492, 59361, 5073, 39533, 30027, 10941, 35181, 41015, 30832, 23833, 33866, 16154, 54746, 48658, 55307, 50553, 47657, 6412, 10179, 50777, 39110, 32012, 30989, 33045, 10039, 18473, 62313, 54199, 36184, 23937, 35102, 63525, 57741, 25618, 17206, 3378, 59080, 43189, 61374, 12547, 40373, 2832, 5779, 24519, 39048, 31306, 31304, 9583, 38586, 54708, 17930, 42950, 5115, 62338, 26381, 44740, 59914, 59256, 41526, 5, 63584, 49364, 27557, 12731, 35767, 60390, 13071, 22019, 50593, 45055, 21742, 25017, 54499, 13890, 22638, 44353, 61491, 14357, 65122, 13428, 41008, 13035, 24250, 16186, 33755, 32295, 61339, 23339, 43442, 38926, 17948, 26851, 8908, 55893, 53415, 34607, 15755, 34120, 61364, 51175, 62444, 37348, 57823, 64243, 15747, 38801, 58580, 20046, 24458, 35775, 22153, 22476, 10339, 55826, 63830, 3408, 55693, 8937, 65070, 62230, 15608, 56636, 17467, 3284, 9735, 58086, 52240, 55318, 34224, 24946, 63955, 45976, 32522, 25278, 23529, 62185, 56176, 62624, 43077, 17922, 12888, 11458, 7100, 53078, 20034, 13313, 48989, 44038, 14141, 21844, 10481, 58029, 30658, 35395, 33992, 36078, 11927, 63674, 59818, 40234, 4517, 16322, 3691, 41772, 12885, 47857, 31025, 36802, 32540, 24104, 39124, 18529, 65394, 11797, 19222, 29954, 25865, 11490, 33692, 3000, 37657, 33013, 58932, 41975, 60816, 54849, 142, 34611, 17977, 1],
   [39352, 27313, 24559, 51, 26072, 15483, 44460, 6187, 495, 47969, 25870, 38987, 61690, 31476, 56296, 45187, 37210, 38365, 22589, 43541, 51377, 39826, 40581, 33038, 26380, 54574, 3273, 11727, 44909, 34300, 31906, 1029, 11675, 47120, 57890, 35226, 19558, 56026, 57389, 55782, 52704, 61630, 49994, 53178, 41648, 47907, 11519, 4704, 6062, 63281, 55344, 13604, 65216, 576, 22858, 16396, 28553, 30591, 31323, 26330, 62415, 49398, 10016, 6667, 24587, 54437, 13794, 32089, 52852, 6956, 50278, 41425, 56885, 65427, 55200, 61361, 23964, 14657, 46204, 22919, 22288, 37711, 8423, 30387, 27006, 61436, 17404, 18544, 13225, 15745, 43902, 9002, 14239, 64437, 51362, 10096, 32995, 40406, 43450, 41816, 19986, 42328, 16699, 51486, 59047, 5443, 23741, 5921, 19511, 21183, 19543, 34207, 45962, 6897, 7844, 38313, 33437, 38418, 3640, 12616, 16472, 32565, 48112, 20948, 63843, 47915, 35224, 37739, 11397, 37603, 1186, 55960, 37721, 57944, 58717, 62168, 60745, 39208, 26247, 27690, 33350, 22798, 41185, 7586, 53209, 45616, 31794, 15316, 24194, 63004, 58720, 62589, 36627, 11359, 38210, 65140, 22374, 29929, 20913, 31507, 21413, 26118, 43638, 57353, 54073, 5371, 42030, 65029, 59598, 31051, 43892, 59672, 40356, 10640, 43468, 32884, 46317, 35089, 29168, 11186, 8808, 24748, 35782, 61102, 38178, 3127, 51892, 28365, 13535, 5929, 14144, 16745, 16249, 31840, 6907, 22075, 36660, 15082, 46958, 54819, 26344, 12597, 9007, 11067, 4822, 31991, 40150, 11852, 29452, 22841, 26676, 52888, 9809, 44142, 16524, 44694, 4337, 20074, 31120, 61465, 43508, 14186, 58427, 41117, 29118, 28629, 45199, 32535, 31700, 49133, 11650, 46947, 11167, 48862, 520, 38155, 55518, 88, 53947, 55725, 56884, 54054, 32102, 54120, 61725, 63733, 2768, 17068, 59140, 2006, 22959, 20026, 56574, 6341, 28256, 36234, 22164, 15762, 3150, 22536, 61679, 46121, 36325, 2486, 63131, 41720, 24197, 2180, 42598, 50463, 17284, 29480, 57934, 30268, 19278, 34602, 60279, 16930, 51662, 61926, 2723, 60698, 26527, 15158, 16741, 44268, 5452, 17334, 52539, 32256, 9734, 1897, 43678, 27114, 5227, 25907, 54614, 44025, 8618, 31730, 62495, 35315, 13724, 10287, 35925, 51987, 10555, 16569, 17727, 16805, 12485, 1307, 57637, 34744, 64575, 7896, 18535, 54308, 758, 32704, 54452, 14713, 11698, 49438, 34447, 33867, 25632, 16845, 17030, 58269, 32372, 47614, 12759, 25892, 34959, 9137, 4146, 47546, 20459, 32350, 32899, 4658, 15222, 53395, 35902, 30455, 43429, 23673, 1], 31571, 17764, true⟩

private def coeffs332 : List (Nat × Nat) := [(60903, 20010), (50589, 49699), (55217, 19676), (47886, 4622), (43434, 27674), (36329, 36462), (45802, 58824), (9190, 64619), (59158, 19047), (32765, 33718), (8137, 2031), (11967, 43344), (32876, 43032), (54669, 8892), (12674, 20905), (59825, 44372)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check348 : runBatch bits 331 state332 coeffs332 = state348 := by
  decide +kernel

private theorem interval348 : CertSound bits 347 state348 ∧
    ∀ n, 332 ≤ n → n ≤ 348 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 331 state332 coeffs332).valid = true := by rw [check348]; rfl
  have hs := runBatch_sound 331 state332 coeffs332 interval332.1 hv
  rwa [check348] at hs

set_option maxRecDepth 30000 in
private def state364 : CertState :=
  ⟨[55149, 27019, 31726, 569, 28804, 46072, 45074, 1521, 5028, 441, 22622, 22302, 60301, 62803, 39655, 61246, 917, 46572, 32531, 65360, 57557, 44839, 3141, 16195, 21797, 30037, 33335, 37009, 13231, 4466, 49157, 48975, 57961, 46054, 3759, 25989, 19939, 5310, 33185, 27346, 26792, 7380, 27765, 19807, 56753, 24511, 41897, 41410, 40495, 45040, 3381, 48634, 39517, 40203, 8484, 18673, 12911, 17001, 39196, 31948, 63589, 63597, 3950, 24984, 61395, 13208, 31044, 47940, 47026, 63409, 43763, 31649, 62265, 52852, 50469, 35647, 30245, 1756, 23003, 59310, 38109, 42873, 42500, 14593, 842, 62889, 41276, 42889, 41156, 12764, 20346, 26598, 15798, 59391, 55910, 15961, 5901, 34872, 2177, 58105, 1386, 46614, 15637, 2805, 23870, 57574, 29096, 59778, 56367, 39788, 35213, 23877, 63381, 6270, 25904, 31149, 40321, 4111, 48684, 5075, 19594, 53181, 22069, 45824, 11778, 2265, 12837, 34255, 7206, 1150, 24294, 59139, 4862, 55062, 54383, 4525, 59381, 27038, 41887, 57671, 11792, 47079, 21012, 44861, 49402, 5163, 9754, 62627, 6073, 43107, 5848, 477, 57406, 64556, 54178, 61633, 53719, 44509, 7352, 1130, 35508, 54494, 24316, 15910, 17037, 53394, 9799, 1945, 47593, 31605, 44045, 57803, 52413, 5669, 20229, 64196, 1584, 46028, 6366, 46617, 24278, 7687, 58565, 3903, 47221, 9938, 55614, 34601, 46072, 35038, 32565, 37245, 9470, 18046, 10702, 22141, 58858, 5236, 46136, 40305, 18060, 2980, 9373, 57403, 56284, 21132, 55140, 52477, 17240, 27347, 30325, 19271, 56421, 35982, 12419, 56087, 13034, 22823, 27082, 4851, 38740, 13348, 26580, 9031, 41205, 36847, 461, 39948, 58048, 58891, 8277, 23233, 55164, 62267, 33763, 9767, 3603, 7403, 5213, 29593, 22111, 35197, 62318, 37957, 59615, 48516, 2670, 46792, 20295, 57719, 25513, 51173, 1307, 1783, 31661, 9833, 13264, 48284, 58944, 63249, 22289, 23675, 22263, 1427, 39777, 60344, 12159, 38892, 36213, 16133, 38733, 34242, 11483, 28430, 29654, 53599, 7485, 4538, 63505, 18774, 4252, 61825, 44365, 28034, 57691, 55723, 35725, 21350, 20779, 14095, 33487, 20711, 42207, 31696, 40222, 56198, 42467, 58806, 6537, 9306, 33669, 28057, 38229, 32710, 50117, 7882, 30755, 34387, 47026, 36272, 7000, 37184, 23918, 39881, 10186, 12098, 5539, 4816, 62148, 44962, 12593, 5274, 4525, 31705, 28260, 19680, 20040, 13357, 11000, 20032, 207, 55101, 30771, 51793, 1853, 23872, 29958, 56090, 1865, 60279, 34737, 6586, 46932, 6216, 3698, 61033, 706, 23263, 23016, 37536, 46690, 62360, 10488, 41862, 6939, 32996, 3827, 31743, 28560, 13531, 20597, 32072, 54928, 1],
   [15513, 51755, 64519, 32294, 45674, 38729, 62199, 38044, 28848, 52333, 43504, 46665, 24469, 61664, 15251, 48075, 10075, 62599, 20587, 3506, 55210, 45365, 123, 57704, 46753, 62735, 26098, 37729, 27460, 54810, 19136, 39612, 39553, 65139, 55423, 34390, 36439, 34298, 1644, 9641, 50707, 2331, 58803, 1568, 2449, 22474, 56647, 34394, 61555, 64298, 21160, 62547, 62624, 61440, 34176, 16621, 51570, 52760, 57077, 26158, 50034, 54403, 24342, 3664, 45672, 56675, 33841, 45606, 53031, 63204, 47315, 57904, 47104, 42037, 46092, 25327, 19039, 1625, 58974, 23698, 28131, 23310, 35983, 1145, 65262, 22004, 14115, 47424, 8423, 56740, 9264, 36062, 8837, 1454, 65127, 38716, 59111, 11531, 36822, 29417, 49581, 21541, 53177, 63891, 34861, 1395, 35263, 43881, 37870, 25634, 60430, 44935, 34883, 49836, 30310, 33908, 43306, 24929, 27905, 8556, 17761, 14215, 14823, 34764, 24282, 1866, 17824, 1397, 29483, 38590, 57043, 57604, 31151, 61725, 9938, 32153, 24038, 35714, 42729, 64089, 26379, 40272, 36761, 29860, 26555, 19035, 29163, 25621, 9965, 41867, 42469, 11526, 54522, 51800, 17320, 54556, 28295, 3236, 10792, 56296, 26836, 50189, 28588, 54492, 54580, 53758, 32364, 58555, 55159, 22256, 835, 239, 39093, 16465, 24418, 53631, 2064, 54722, 5340, 28503, 19420, 45454, 41998, 19204, 323, 17946, 6055, 28154, 34460, 49711, 45418, 29203, 11133, 24620, 15348, 58761, 53769, 36649, 34640, 37145, 58791, 64600, 1962, 64658, 6881, 5, 8973, 5571, 44202, 42901, 22068, 39772, 36134, 37258, 17658, 65196, 43240, 41382, 26622, 4719, 29146, 28876, 44411, 64926, 65404, 21836, 18610, 33096, 19241, 61177, 25640, 48900, 57034, 17351, 46407, 24126, 46403, 50425, 47916, 47425, 39902, 38129, 34123, 17173, 16222, 52731, 44524, 45149, 48344, 63618, 5634, 33314, 19919, 62504, 60666, 58480, 54503, 35952, 64544, 32124, 33782, 48514, 55390, 18534, 64751, 11309, 42143, 63438, 34990, 50387, 6738, 51409, 24196, 23339, 27861, 47452, 9975, 5815, 43362, 41803, 13437, 2663, 43749, 38548, 19489, 7911, 59533, 31515, 10021, 24605, 42400, 37138, 30601, 5594, 36980, 7901, 35918, 52759, 7098, 52004, 30901, 8405, 12532, 37173, 65314, 4624, 43353, 60794, 31223, 11619, 20457, 25406, 15798, 43491, 20611, 14158, 12286, 60295, 28868, 34731, 1123, 4549, 56718, 9204, 16343, 21787, 19784, 12249, 49525, 64296, 28089, 23088, 62053, 61439, 23943, 59355, 15032, 47861, 59068, 16384, 61854, 9807, 5149, 61784, 29436, 38872, 64785, 4659, 60740, 64606, 51218, 46880, 29260, 1607, 41089, 49039, 41631, 17403, 5887, 30110, 10993, 41525, 42841, 20565, 1], 20499, 179, true⟩

private def coeffs348 : List (Nat × Nat) := [(26981, 26359), (42404, 22301), (5626, 38201), (33064, 49210), (39842, 61641), (19664, 7333), (58150, 58141), (28487, 52955), (39369, 11807), (46849, 7791), (21804, 41498), (13830, 65466), (32330, 49859), (42464, 6318), (42049, 63745), (34363, 27335)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check364 : runBatch bits 347 state348 coeffs348 = state364 := by
  decide +kernel

private theorem interval364 : CertSound bits 363 state364 ∧
    ∀ n, 348 ≤ n → n ≤ 364 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 347 state348 coeffs348).valid = true := by rw [check364]; rfl
  have hs := runBatch_sound 347 state348 coeffs348 interval348.1 hv
  rwa [check364] at hs

set_option maxRecDepth 30000 in
private def state380 : CertState :=
  ⟨[30669, 64946, 8313, 6288, 30983, 63978, 34414, 53882, 10343, 55771, 3223, 23623, 42487, 5241, 54104, 41209, 32792, 33915, 57588, 43541, 7567, 22232, 17214, 25254, 4713, 27485, 24480, 10768, 35283, 23560, 6869, 65448, 15223, 5464, 35026, 51473, 10713, 53391, 41848, 56713, 45322, 5827, 17919, 9900, 64252, 55920, 53368, 58930, 19278, 57177, 12120, 42099, 34819, 6312, 26290, 29535, 47384, 26091, 6919, 44056, 47156, 38569, 51640, 54966, 33601, 8810, 40815, 59806, 42896, 33877, 43726, 28309, 18063, 52241, 44188, 21457, 65304, 56392, 11439, 14976, 63524, 13392, 55471, 63766, 53804, 43720, 61696, 3981, 32160, 11562, 22365, 26399, 95, 59322, 10731, 7536, 37272, 32477, 36839, 819, 47903, 22575, 52653, 10187, 63449, 4541, 64406, 60270, 1531, 777, 24970, 5231, 26124, 5748, 667, 315, 8891, 39937, 54045, 6852, 59644, 6299, 10343, 29499, 2264, 65310, 43464, 30896, 59977, 3142, 50444, 16293, 56975, 55675, 65228, 14451, 60898, 17517, 41992, 37680, 1102, 44978, 58734, 17938, 36500, 22364, 47226, 31621, 46417, 45439, 52244, 50992, 7386, 31741, 41760, 6611, 65223, 51121, 12885, 26486, 23546, 16860, 4344, 39366, 18642, 3690, 26135, 45572, 6986, 41815, 35447, 3148, 20989, 53618, 386, 31684, 37643, 9249, 46919, 25291, 29724, 37236, 17318, 19971, 17369, 39023, 26783, 65430, 252, 10240, 5184, 24033, 50830, 46686, 17979, 32791, 44031, 52504, 61743, 13451, 63563, 40066, 47058, 42188, 6710, 58181, 47930, 32410, 42973, 17849, 10732, 37743, 47927, 30818, 55105, 35047, 61781, 1810, 37161, 53461, 63381, 65490, 16423, 55444, 59304, 55818, 14231, 58389, 1596, 34375, 24949, 6432, 24912, 46605, 52490, 41156, 21508, 43515, 22730, 37072, 58386, 55864, 64635, 63988, 48524, 39065, 29599, 25232, 17910, 25100, 37674, 1675, 25129, 4687, 16679, 26885, 39562, 30728, 55978, 47047, 3514, 55987, 33890, 6799, 40691, 24432, 25188, 49002, 45149, 20424, 1841, 26197, 31816, 48254, 34165, 28050, 59513, 18326, 34240, 9822, 31793, 7603, 33298, 28364, 53678, 21993, 4837, 53790, 12930, 17122, 54392, 5586, 15201, 9676, 15209, 61292, 7094, 22025, 63346, 6402, 20480, 4924, 43083, 46321, 12390, 50236, 10582, 35242, 63859, 30460, 57555, 6363, 62879, 31208, 13071, 19752, 17828, 51023, 41417, 20906, 39537, 60569, 45203, 10816, 34144, 64142, 47972, 30859, 48611, 31779, 62549, 51816, 34242, 63436, 44468, 17783, 56568, 11063, 4975, 1429, 47792, 15455, 5076, 2093, 14224, 25549, 41542, 46256, 35444, 31899, 10095, 48633, 32102, 45171, 46587, 24136, 15070, 12474, 41318, 18196, 62432, 4456, 5613, 58274, 48086, 44542, 28076, 6640, 21202, 14901, 36099, 34701, 58971, 16902, 60159, 22582, 39785, 55379, 21165, 1],
   [64685, 46644, 31882, 47446, 1590, 38135, 57518, 55880, 17957, 57500, 21327, 47211, 42537, 51675, 52345, 17377, 37736, 25071, 34083, 42902, 19451, 27751, 26800, 59347, 13812, 13502, 32444, 50296, 58295, 11597, 60376, 19676, 56344, 21591, 50467, 39653, 48951, 13826, 5748, 12909, 49738, 28629, 23815, 34983, 43296, 63586, 30707, 18804, 41531, 35891, 26820, 42532, 7799, 45818, 12917, 54501, 58853, 48874, 47418, 13499, 46575, 38815, 2491, 28172, 17070, 34156, 19023, 4262, 4614, 55049, 65212, 18166, 3021, 22881, 14672, 16036, 59916, 21452, 43084, 13672, 62453, 24235, 27592, 18788, 31466, 2468, 31210, 45806, 1410, 1184, 46412, 36325, 64584, 9620, 62552, 62360, 6222, 34018, 15665, 62298, 6777, 58051, 17907, 7161, 49843, 65385, 22898, 25219, 53243, 20463, 38785, 16280, 47518, 49939, 30437, 18625, 3843, 14347, 60355, 419, 41554, 8777, 53132, 54484, 12956, 13231, 40269, 60773, 52387, 63602, 9103, 9536, 46700, 34034, 41720, 63541, 55540, 42739, 26577, 65281, 41587, 28529, 46364, 56944, 36743, 60158, 12574, 13912, 53702, 65367, 61525, 175, 57168, 35517, 63247, 4748, 46169, 60537, 19417, 6131, 40469, 36194, 56796, 40391, 27476, 60437, 42029, 48575, 63783, 29848, 51016, 3028, 46205, 44631, 20773, 46390, 2549, 22747, 48171, 57484, 30450, 31817, 25230, 15927, 6579, 60921, 17021, 62375, 3298, 59017, 52199, 6072, 51885, 55273, 8478, 52248, 16891, 16037, 13421, 14033, 18932, 22174, 53491, 40571, 40446, 25298, 57812, 52474, 20304, 44367, 61722, 17158, 42908, 24382, 5285, 9942, 60610, 14505, 27667, 10191, 5644, 20025, 48388, 34101, 26498, 30564, 40567, 1881, 1361, 19190, 40875, 27431, 41698, 17713, 21510, 22420, 63239, 40600, 53489, 6361, 52077, 58318, 27402, 40196, 64037, 58210, 62819, 41685, 16337, 17906, 61617, 42941, 42416, 48801, 26822, 56524, 653, 13058, 14037, 46436, 55419, 9590, 26427, 50799, 44389, 44276, 26815, 6854, 20388, 56492, 50933, 5635, 58829, 4653, 63451, 38964, 34051, 42388, 63602, 17105, 37301, 59903, 17784, 43490, 3059, 62766, 7184, 31753, 60375, 58626, 38070, 24955, 48866, 12516, 49735, 26258, 16289, 38563, 43487, 9890, 1958, 2927, 31127, 32523, 4336, 3384, 53288, 37189, 19391, 16762, 40637, 31077, 9197, 15102, 18929, 31192, 1480, 16322, 23695, 57813, 28066, 12613, 54877, 44557, 12285, 28954, 13853, 5989, 1686, 31775, 61884, 15840, 48753, 22292, 31016, 16373, 53011, 18278, 52061, 27452, 10269, 15032, 4958, 43525, 15855, 64157, 24840, 5777, 18759, 41375, 19783, 53511, 14547, 31871, 3265, 25695, 61766, 48729, 38234, 55906, 7927, 50683, 38472, 46082, 45652, 57725, 49908, 34233, 17773, 42299, 23276, 36682, 24918, 35834, 10661, 26033, 48469, 13924, 25034, 4332, 1], 46785, 49354, true⟩

private def coeffs364 : List (Nat × Nat) := [(39256, 29471), (1015, 39744), (6176, 63743), (60069, 5436), (47693, 22374), (64254, 18711), (27602, 37779), (38771, 48357), (45821, 36459), (38799, 10878), (2581, 15299), (26692, 26387), (59212, 48958), (39388, 37982), (26239, 41597), (16833, 63098)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check380 : runBatch bits 363 state364 coeffs364 = state380 := by
  decide +kernel

private theorem interval380 : CertSound bits 379 state380 ∧
    ∀ n, 364 ≤ n → n ≤ 380 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 363 state364 coeffs364).valid = true := by rw [check380]; rfl
  have hs := runBatch_sound 363 state364 coeffs364 interval364.1 hv
  rwa [check380] at hs

set_option maxRecDepth 30000 in
private def state396 : CertState :=
  ⟨[42063, 31027, 35669, 31415, 20024, 45242, 14247, 1231, 50132, 17759, 44844, 18657, 64000, 33912, 62255, 3673, 7455, 46619, 64347, 50410, 15163, 42671, 37329, 31744, 19574, 49567, 49049, 526, 10713, 26731, 28704, 61498, 33412, 7015, 63234, 31013, 25627, 39302, 25358, 55574, 37765, 61415, 45456, 47704, 9526, 10579, 55860, 36869, 46050, 49860, 3080, 49155, 33379, 32920, 56592, 58352, 53683, 7046, 13919, 2564, 31104, 57612, 20561, 3241, 18692, 53351, 37689, 48685, 12800, 62927, 58532, 13491, 18684, 25021, 7287, 55014, 493, 502, 57477, 31905, 17414, 33521, 55984, 6711, 55844, 56336, 16358, 52283, 62350, 27416, 41887, 48078, 52382, 32161, 35073, 27875, 42909, 47938, 41877, 13697, 9449, 26945, 17029, 19796, 20519, 52463, 13872, 48785, 15559, 60639, 61216, 63435, 8823, 1752, 40868, 37024, 8420, 25411, 44401, 30498, 37074, 62519, 19215, 16848, 9887, 47620, 19798, 21016, 1609, 24765, 64890, 7119, 27758, 37539, 65231, 44735, 32119, 53308, 49906, 7932, 38868, 29072, 12382, 20912, 53937, 35344, 37218, 10622, 22957, 13363, 5049, 8324, 994, 7330, 44068, 15323, 3725, 31104, 38687, 28456, 57138, 27587, 47775, 25, 51364, 24106, 27731, 8707, 47839, 48013, 49288, 7561, 22992, 6519, 35530, 48917, 11521, 45777, 13536, 11152, 12684, 12988, 38089, 14665, 8619, 38401, 64859, 9013, 11296, 21592, 64892, 28196, 62009, 29311, 35524, 1357, 2685, 21725, 37173, 56843, 24843, 58026, 57634, 51127, 25913, 48060, 29123, 48245, 994, 14688, 8735, 60110, 11607, 57308, 61947, 8130, 25646, 52992, 11655, 7178, 2770, 41323, 32628, 2630, 29502, 24893, 14658, 30145, 50063, 43038, 23334, 8336, 43390, 42681, 60493, 36945, 47869, 40321, 31282, 25130, 46029, 28397, 1572, 64391, 39776, 46263, 47227, 57462, 4393, 65136, 18943, 25749, 21140, 34367, 65465, 21909, 3015, 53911, 35347, 60375, 5151, 54642, 59582, 50172, 21071, 30595, 55840, 25789, 57103, 39853, 29053, 48801, 29992, 14207, 57543, 45173, 45466, 44207, 64496, 49143, 18378, 42241, 20196, 59258, 48828, 35380, 49064, 50072, 47930, 59257, 21561, 17060, 12242, 41331, 48918, 25533, 53526, 63466, 25393, 49093, 28343, 52534, 8520, 59335, 9597, 25867, 23662, 41684, 12950, 60234, 61354, 16319, 10797, 26663, 6371, 22016, 52048, 49807, 58264, 53406, 19465, 11054, 54759, 23980, 28696, 54353, 22349, 5752, 61452, 39047, 252, 38724, 52675, 50260, 48803, 37088, 25043, 19275, 57867, 39554, 55151, 18518, 18293, 46643, 40473, 56882, 21507, 31599, 61121, 39679, 5021, 715, 52742, 34035, 12342, 25134, 30841, 55446, 65079, 37533, 25911, 45493, 64252, 2944, 46261, 13750, 10584, 18217, 10079, 10888, 43359, 42264, 9673, 25476, 27409, 34237, 40694, 9339, 49461, 16269, 27272, 33411, 63482, 20829, 15932, 38224, 52078, 35779, 29282, 40692, 31887, 48201, 46691, 33525, 58199, 1],
   [41178, 45680, 41223, 46907, 54681, 51941, 19930, 46214, 58448, 55833, 35537, 28402, 26113, 15945, 40385, 3595, 2310, 36519, 9396, 52552, 15124, 39401, 33936, 26792, 7819, 8898, 63056, 28165, 30763, 45445, 64845, 61779, 18034, 47154, 193, 56131, 58992, 28224, 14877, 8165, 54322, 17821, 54079, 33386, 22171, 24587, 31542, 63225, 6658, 34295, 58676, 59270, 37657, 6996, 56433, 61429, 57284, 16717, 13063, 62504, 55460, 56955, 45630, 27746, 50112, 55208, 30272, 45139, 47225, 64483, 54525, 26798, 9012, 41072, 52801, 16948, 45478, 28767, 33401, 35112, 9766, 57202, 38071, 7152, 58837, 2171, 2365, 25339, 20229, 39979, 15754, 30959, 65038, 3962, 11913, 23334, 53804, 3284, 37702, 44284, 5405, 22638, 29887, 37918, 51541, 6963, 35912, 31272, 20102, 42635, 22370, 49678, 30640, 30031, 49491, 16979, 49237, 59268, 47747, 5642, 41683, 31006, 47213, 29640, 59477, 16038, 62973, 26748, 4794, 59249, 20671, 37105, 54181, 2256, 7447, 50009, 1000, 39965, 31850, 65491, 32882, 1605, 30644, 3330, 26295, 27227, 56500, 57905, 53241, 45104, 48499, 2883, 47807, 812, 16630, 4383, 28771, 7136, 47415, 28074, 26372, 14557, 13846, 2106, 52969, 39976, 5864, 3633, 31715, 51812, 37145, 7782, 29092, 29585, 16765, 34344, 29064, 21001, 9193, 54069, 6058, 49408, 46610, 7169, 2429, 18970, 15541, 17029, 9564, 63249, 12792, 13513, 37289, 55949, 46103, 64132, 59913, 23151, 59108, 48074, 4091, 39274, 18713, 23906, 53894, 60456, 53063, 41296, 37185, 37947, 56663, 3182, 15057, 27108, 33961, 55004, 21781, 110, 3492, 58650, 8448, 29025, 20562, 22461, 1595, 64997, 29921, 964, 20747, 63868, 64939, 40905, 52363, 53137, 46540, 11224, 22578, 35135, 43750, 11133, 9331, 10126, 9410, 52252, 3459, 43681, 27439, 54502, 33555, 45142, 61129, 48599, 51584, 2932, 16607, 32027, 11124, 6399, 46389, 11356, 55635, 4005, 37572, 51942, 31812, 47803, 52998, 18945, 18689, 29600, 60161, 13335, 50057, 29893, 14735, 4583, 14947, 9808, 51835, 26217, 49941, 44290, 44099, 29385, 39640, 19104, 5859, 54181, 7790, 49310, 58975, 8995, 55292, 2482, 33576, 49056, 64023, 50123, 35678, 1285, 26491, 9177, 63350, 21465, 52933, 14315, 56864, 43899, 36937, 55400, 15550, 30416, 32632, 17049, 55648, 13255, 12176, 6975, 22225, 37033, 33888, 55581, 54662, 37354, 4055, 2719, 5841, 8106, 10068, 25341, 46719, 51252, 5388, 4003, 10934, 24764, 9836, 18398, 55505, 26537, 5438, 61258, 26102, 53537, 63116, 21658, 12439, 37704, 33913, 6375, 64732, 38252, 11391, 34455, 26858, 39638, 49572, 27891, 8174, 23742, 48585, 53695, 61310, 14203, 61409, 33196, 4364, 51391, 58539, 47531, 2040, 43402, 31100, 43533, 17873, 34353, 25520, 42641, 35852, 53233, 12718, 4566, 60238, 30451, 49757, 25186, 10044, 60398, 1698, 56766, 64186, 10922, 34811, 56213, 34921, 9737, 1], 47164, 821, true⟩

private def coeffs380 : List (Nat × Nat) := [(21798, 25835), (62675, 60441), (37539, 45065), (7437, 49916), (50148, 45938), (20168, 10408), (21533, 61657), (61225, 13175), (50298, 1410), (4652, 17037), (61807, 16889), (26864, 56603), (20087, 45757), (25684, 47742), (63907, 7850), (48462, 41153)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check396 : runBatch bits 379 state380 coeffs380 = state396 := by
  decide +kernel

private theorem interval396 : CertSound bits 395 state396 ∧
    ∀ n, 380 ≤ n → n ≤ 396 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 379 state380 coeffs380).valid = true := by rw [check396]; rfl
  have hs := runBatch_sound 379 state380 coeffs380 interval380.1 hv
  rwa [check396] at hs

set_option maxRecDepth 30000 in
private def state412 : CertState :=
  ⟨[48334, 64342, 47015, 49360, 57551, 36475, 50310, 17522, 39452, 41526, 10285, 42475, 6261, 24255, 45178, 43100, 64784, 29785, 49436, 5601, 49069, 58109, 43822, 54100, 8740, 43969, 40012, 28085, 45196, 27827, 52106, 5533, 39159, 3957, 48751, 51742, 4731, 44756, 13110, 41353, 17370, 22991, 22562, 18542, 45328, 28335, 13168, 58621, 24428, 43597, 58539, 34971, 22786, 11665, 64472, 59986, 9087, 1316, 40697, 9810, 40387, 52140, 2671, 16733, 22797, 27897, 15271, 40110, 36284, 56571, 21960, 31260, 44248, 14928, 28821, 19666, 60658, 2334, 28191, 33315, 59882, 19065, 48320, 9869, 45786, 59541, 10456, 14541, 14210, 64922, 55176, 47563, 41926, 17823, 31103, 9046, 39705, 26364, 60417, 34879, 9102, 15247, 62598, 19000, 30791, 38594, 48654, 23673, 24592, 3076, 21502, 37402, 412, 46619, 32802, 40056, 16201, 52583, 31270, 34917, 42668, 31313, 23310, 60501, 37736, 38594, 17324, 59385, 35846, 10500, 12489, 32217, 18078, 39218, 47223, 37915, 4277, 56312, 3204, 19322, 14964, 48744, 31727, 1136, 36953, 46994, 60661, 35993, 33261, 62523, 48324, 63361, 628, 39377, 61996, 28234, 19188, 43252, 21422, 58563, 49837, 59792, 39898, 18239, 53025, 59586, 23650, 6995, 51051, 342, 36280, 64998, 59285, 63060, 47193, 23261, 33950, 60697, 8486, 58352, 1097, 1543, 1235, 58338, 59444, 49176, 2891, 30225, 7487, 22384, 33402, 51553, 36644, 1891, 3168, 42088, 58840, 14747, 63416, 553, 28913, 28322, 59658, 64390, 41579, 62363, 18988, 13123, 7095, 38633, 40167, 57329, 64253, 60278, 32144, 9616, 43802, 12400, 44073, 35838, 46044, 27011, 10417, 47103, 13639, 34617, 25692, 21826, 18492, 41999, 32378, 38537, 60669, 58644, 6853, 552, 45070, 29613, 27541, 5803, 13245, 40117, 64162, 38819, 4388, 12431, 15436, 39928, 52954, 8007, 52591, 10849, 33571, 63533, 45152, 10805, 26045, 51554, 33929, 21619, 36872, 35605, 34050, 46574, 60269, 21363, 18308, 8172, 21221, 62236, 49454, 36755, 6953, 42334, 6871, 61502, 1122, 38091, 62682, 47829, 46355, 65361, 28804, 13949, 47331, 19931, 59355, 48360, 9141, 22960, 52967, 54638, 15714, 4814, 13584, 59932, 11481, 55908, 28868, 4155, 30751, 1563, 2926, 63467, 46362, 24822, 35923, 32467, 64709, 43885, 13794, 55722, 45524, 13806, 9838, 44680, 5991, 60979, 57062, 25914, 31956, 19205, 26694, 7772, 50059, 57969, 47228, 62926, 27218, 31357, 25942, 49678, 63802, 5394, 49686, 55892, 32064, 40846, 39780, 2314, 5874, 50610, 55433, 25140, 5358, 20795, 28815, 41824, 15772, 39966, 51808, 48261, 33474, 23163, 50124, 62243, 16049, 29967, 36568, 17621, 16990, 23697, 63271, 50198, 27486, 23956, 41385, 46560, 21330, 34844, 55251, 25486, 11512, 29821, 49108, 9364, 44055, 9103, 48517, 32932, 23069, 63760, 1922, 42658, 10320, 63483, 34847, 19143, 13224, 32823, 41827, 50657, 61021, 6703, 27319, 40484, 40464, 9553, 10823, 19849, 32878, 23552, 25436, 58914, 9460, 13335, 33096, 61091, 45375, 47543, 18641, 1],
   [55755, 643, 26858, 38273, 54210, 20625, 56996, 46168, 141, 52136, 579, 1580, 32799, 35645, 16258, 7299, 19098, 49188, 54989, 18617, 32073, 39801, 55094, 22168, 61552, 56830, 19886, 60920, 34161, 41322, 59387, 9685, 22330, 28135, 64365, 62627, 56455, 64473, 23880, 21980, 18312, 3722, 36426, 37842, 929, 22666, 9004, 18117, 12810, 34568, 18552, 55909, 28290, 16368, 3119, 10854, 24149, 12073, 13009, 26246, 26980, 32528, 51273, 25169, 9629, 49663, 47328, 20130, 9498, 56471, 15420, 38147, 18009, 2025, 24036, 33932, 54893, 4268, 47510, 40284, 5193, 45721, 47585, 12157, 12624, 45975, 31070, 32555, 58750, 59999, 56654, 3317, 63727, 7215, 48940, 8312, 38459, 28257, 40855, 45193, 32509, 512, 53541, 14925, 33369, 8032, 56995, 39086, 14895, 38381, 44832, 39063, 53306, 45519, 61608, 5651, 4610, 26676, 59378, 54725, 14587, 57672, 45139, 22664, 5701, 17898, 9991, 29752, 18338, 52178, 50632, 37293, 44757, 15884, 39910, 57510, 61182, 14767, 44502, 44807, 61139, 55808, 20672, 51306, 16142, 44828, 38924, 40203, 4856, 54254, 45125, 50214, 38063, 52534, 6518, 858, 8117, 15864, 12044, 35496, 46566, 22277, 7868, 56349, 51770, 13364, 52285, 14828, 14393, 14638, 20256, 25410, 53034, 43072, 17628, 14386, 45098, 5213, 16716, 21113, 57920, 54443, 6247, 33876, 29804, 56880, 21644, 10742, 25841, 41139, 40803, 30635, 1515, 17635, 61419, 4320, 6772, 15625, 35270, 29002, 48363, 21177, 1052, 51973, 1943, 62975, 12810, 16010, 34870, 54968, 18792, 14780, 26507, 8091, 27740, 9949, 57413, 55957, 38892, 45112, 6631, 49194, 52984, 17001, 4149, 30917, 26821, 38253, 29167, 2137, 64033, 23706, 41359, 10803, 35259, 61084, 39873, 54402, 18375, 22930, 47775, 53052, 12575, 60057, 48332, 2057, 6420, 24048, 34731, 20516, 56537, 38929, 54202, 37652, 38693, 49338, 32020, 30433, 21477, 52743, 32665, 44556, 186, 29853, 14994, 25127, 45344, 62144, 7679, 51589, 50326, 27902, 6276, 50750, 1919, 37296, 27704, 24146, 19790, 60725, 63061, 8720, 53323, 49123, 58668, 51252, 15482, 23338, 61457, 62962, 516, 9929, 26144, 23758, 42654, 52707, 59428, 2420, 48078, 32983, 16056, 27502, 38880, 33295, 57758, 5486, 25473, 1357, 33942, 10741, 37185, 31980, 7628, 25468, 38323, 15113, 48674, 49890, 31253, 30132, 20145, 36585, 61035, 61715, 23297, 45905, 25953, 63167, 24966, 29288, 52561, 60748, 22148, 9702, 31569, 24757, 32081, 37490, 33871, 29385, 38751, 41333, 53320, 40378, 11904, 2412, 3852, 33584, 47581, 7355, 54616, 62283, 63086, 12293, 26160, 22738, 63765, 5230, 4578, 57023, 42357, 10281, 54154, 15883, 36074, 11650, 49491, 53101, 17222, 45056, 29307, 14303, 30491, 47379, 10438, 40468, 11203, 20441, 49487, 24001, 41279, 29535, 56599, 25050, 40625, 58294, 12966, 42970, 39963, 21388, 58926, 2192, 56599, 56252, 11576, 17609, 34996, 23268, 64304, 54419, 20960, 2962, 64737, 53936, 21627, 40705, 14610, 34738, 16821, 23058, 25927, 41732, 1], 18753, 48149, true⟩

private def coeffs396 : List (Nat × Nat) := [(64799, 49258), (26204, 22167), (41924, 22476), (32305, 62977), (60283, 8161), (24696, 47775), (17793, 26894), (12460, 7522), (53727, 26465), (10089, 45872), (23458, 16771), (13709, 28908), (52824, 50127), (12666, 48344), (2806, 29921), (42430, 53498)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check412 : runBatch bits 395 state396 coeffs396 = state412 := by
  decide +kernel

private theorem interval412 : CertSound bits 411 state412 ∧
    ∀ n, 396 ≤ n → n ≤ 412 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 395 state396 coeffs396).valid = true := by rw [check412]; rfl
  have hs := runBatch_sound 395 state396 coeffs396 interval396.1 hv
  rwa [check412] at hs

set_option maxRecDepth 30000 in
private def state428 : CertState :=
  ⟨[46347, 3945, 28962, 10418, 56449, 59961, 27029, 47826, 35760, 52846, 33201, 25852, 47787, 47247, 32953, 3561, 55498, 15249, 8267, 39288, 24003, 59838, 23789, 41807, 35790, 978, 40727, 63552, 61413, 957, 25964, 37928, 39943, 54508, 43507, 24593, 6572, 14315, 13025, 17378, 751, 49383, 23615, 2201, 28320, 29685, 44547, 2951, 21550, 56442, 884, 13313, 34929, 61462, 52061, 57259, 42622, 9196, 4510, 43681, 12720, 38776, 27618, 31075, 5791, 64452, 2294, 60152, 23607, 33400, 46827, 63581, 63040, 31225, 22059, 43801, 25961, 23919, 40932, 27679, 50724, 16151, 48585, 47657, 65294, 19713, 55091, 52929, 20609, 30155, 40233, 65303, 17396, 59602, 39899, 3037, 7560, 20394, 17014, 14713, 13358, 45226, 48650, 14609, 51612, 26233, 64376, 43795, 4802, 11094, 45103, 49526, 58734, 4521, 41957, 31698, 7286, 2424, 42204, 43467, 15383, 13964, 28052, 10672, 40249, 53483, 60782, 5595, 15963, 11077, 18778, 56992, 3506, 33439, 45251, 58681, 30289, 31943, 23243, 13686, 60426, 40269, 52519, 12167, 28973, 56436, 35022, 5077, 23412, 47562, 4981, 20641, 20699, 2830, 29876, 57852, 58105, 20483, 35881, 46090, 16404, 62346, 34498, 55299, 17033, 55130, 20838, 31909, 9618, 36886, 14758, 48613, 1855, 17797, 2006, 27350, 10790, 15965, 49667, 45873, 51953, 36821, 40702, 40837, 6960, 1723, 56728, 40533, 8075, 829, 19608, 10525, 60543, 41863, 21448, 35398, 41960, 36116, 20699, 27062, 10283, 15987, 6183, 17220, 293, 31438, 45290, 28025, 26179, 22546, 47876, 60731, 57995, 33902, 6833, 16573, 38670, 35400, 7567, 55001, 61625, 6443, 4272, 18195, 56372, 45283, 50555, 39236, 27830, 38228, 34799, 61815, 21692, 1856, 2767, 55620, 2650, 62749, 40945, 8744, 38615, 9250, 16862, 12210, 56843, 64610, 44808, 33465, 53605, 56008, 21495, 62423, 51465, 34358, 13686, 47776, 60260, 52755, 21882, 41956, 46122, 9489, 65491, 46984, 31586, 976, 10012, 22323, 52769, 59449, 61445, 11232, 26778, 26122, 56043, 56434, 28433, 49268, 9595, 19099, 45810, 2022, 37997, 17543, 51885, 17239, 30484, 30808, 39926, 46713, 4247, 58557, 4254, 4448, 42967, 7484, 58717, 12752, 19548, 45056, 56903, 26704, 19660, 65476, 18169, 50921, 23126, 59099, 26135, 25394, 49965, 20852, 3907, 9104, 13421, 34779, 161, 44435, 14528, 30844, 63739, 34186, 24533, 45645, 2627, 51377, 29572, 34030, 11870, 45408, 45294, 19890, 13295, 29782, 60456, 61298, 2641, 39729, 43327, 50855, 28256, 199, 24859, 36041, 60735, 8688, 7633, 62356, 46415, 7286, 35591, 36200, 1478, 8297, 1792, 25151, 51464, 37429, 23417, 61908, 21366, 10761, 28825, 29627, 59706, 18888, 37381, 44496, 48241, 65179, 1482, 54639, 57925, 57972, 44541, 55022, 24269, 10855, 50667, 19102, 56496, 21190, 31126, 53532, 62557, 45280, 41606, 57138, 42217, 54031, 9284, 54745, 4250, 7145, 33761, 40136, 54350, 53176, 64009, 59477, 51440, 17153, 22904, 25200, 48705, 52215, 35232, 26793, 52679, 10791, 55415, 30894, 48858, 65504, 25562, 58430, 25303, 19415, 23735, 62547, 33136, 51489, 41147, 26241, 13846, 65235, 7565, 1],
   [20617, 62623, 23872, 59347, 23274, 21063, 365, 30132, 789, 19510, 42313, 43333, 6245, 28525, 15579, 58830, 32127, 5616, 51380, 1136, 40215, 63278, 55842, 49656, 15082, 12258, 37328, 12543, 36178, 9686, 41496, 108, 36919, 42392, 54279, 19932, 1776, 7451, 33315, 17226, 24633, 149, 49543, 40376, 58766, 20810, 56954, 60963, 6625, 33092, 10087, 38238, 2620, 17609, 2630, 22196, 4418, 49226, 54143, 53235, 51488, 41979, 51522, 7434, 41251, 22868, 56064, 57266, 64021, 62965, 57750, 65035, 23139, 61125, 28691, 47580, 21226, 3790, 62444, 40947, 10253, 65125, 20654, 57848, 47663, 204, 39580, 31209, 44533, 48044, 37328, 20031, 30714, 12561, 41637, 44164, 52292, 40747, 17289, 6724, 31058, 45915, 52731, 27785, 3006, 19921, 6629, 36573, 54282, 48807, 35650, 48954, 28859, 1406, 54231, 30135, 24883, 12507, 23443, 33793, 1344, 51860, 60957, 6801, 51719, 61337, 43406, 14330, 31780, 22242, 8093, 31998, 21055, 11456, 31206, 7058, 21959, 36364, 965, 32440, 37496, 14466, 56858, 64852, 40829, 20283, 61308, 50219, 46370, 34732, 63268, 9308, 22185, 41087, 34061, 39646, 59034, 41922, 15167, 22811, 24941, 2870, 19517, 27753, 11817, 59374, 5090, 58594, 50433, 25913, 42643, 3841, 46752, 22833, 62558, 12362, 27203, 25504, 57165, 23858, 15591, 21189, 56492, 14211, 8665, 9784, 58608, 1428, 49875, 13864, 40151, 56888, 20189, 59149, 54627, 39080, 55273, 567, 12087, 62775, 23308, 9702, 9780, 2966, 17491, 33401, 1992, 53461, 49347, 15430, 32756, 58417, 38570, 6012, 20859, 30229, 45733, 35677, 47016, 16212, 22264, 4050, 6127, 13229, 11062, 49093, 28824, 12298, 10522, 28504, 55951, 170, 43023, 63598, 29251, 59349, 51118, 27482, 32700, 60806, 30444, 55648, 32389, 34782, 31231, 20231, 21592, 24048, 33229, 20342, 24766, 55036, 44184, 53284, 54217, 12164, 60866, 44569, 59985, 915, 33803, 44619, 51126, 4450, 7922, 61445, 24425, 10935, 6490, 26720, 17281, 23933, 12761, 64867, 21315, 18055, 32845, 37552, 41999, 57763, 31475, 9010, 1030, 64389, 19115, 49211, 52575, 49825, 60469, 60652, 52809, 14701, 20098, 34219, 7809, 33016, 42241, 32139, 29444, 11360, 7992, 18239, 878, 8147, 4482, 8592, 45294, 41838, 44183, 38726, 50416, 20033, 22870, 5613, 13020, 48662, 24957, 40185, 44417, 58803, 32122, 64293, 908, 53930, 44201, 26840, 31684, 51095, 22230, 34486, 45315, 33614, 15305, 474, 38464, 8643, 64319, 11580, 48353, 45224, 35724, 46687, 19313, 27151, 49532, 62113, 17553, 60089, 27535, 19856, 47848, 53968, 59058, 19909, 34051, 37378, 29410, 999, 38740, 48044, 27237, 43408, 7233, 36092, 53813, 19533, 36541, 51753, 36510, 64225, 27196, 27120, 54359, 17543, 35747, 47392, 8781, 19438, 31879, 58086, 45772, 22830, 36081, 5387, 34248, 5719, 5744, 415, 26384, 38656, 12787, 44622, 38111, 57271, 64811, 56280, 16988, 29126, 43990, 16055, 19684, 58697, 51017, 57587, 24050, 50641, 44214, 42472, 61755, 40398, 33900, 61992, 3249, 49508, 60411, 18681, 11191, 45966, 56133, 737, 62594, 10825, 65284, 9180, 46738, 28275, 7896, 40909, 1], 7989, 62268, true⟩

private def coeffs412 : List (Nat × Nat) := [(34985, 17212), (60490, 25959), (61463, 55362), (46560, 41749), (23805, 44157), (55525, 29628), (4899, 50249), (63658, 27769), (3555, 20085), (44136, 46759), (50179, 39123), (24334, 59173), (21700, 34700), (29846, 8917), (33200, 10071), (32177, 48849)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check428 : runBatch bits 411 state412 coeffs412 = state428 := by
  decide +kernel

private theorem interval428 : CertSound bits 427 state428 ∧
    ∀ n, 412 ≤ n → n ≤ 428 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 411 state412 coeffs412).valid = true := by rw [check428]; rfl
  have hs := runBatch_sound 411 state412 coeffs412 interval412.1 hv
  rwa [check428] at hs

set_option maxRecDepth 30000 in
private def state444 : CertState :=
  ⟨[16110, 32810, 42504, 20225, 61175, 9603, 48898, 58026, 43111, 7039, 7236, 36872, 13272, 49667, 60266, 25748, 37424, 9440, 19155, 52223, 6761, 10037, 27188, 45987, 55946, 26646, 40495, 5773, 13217, 48235, 28970, 34762, 2943, 44177, 6480, 5949, 22158, 57664, 63410, 48722, 54645, 56686, 17816, 11261, 49625, 53185, 811, 46717, 60349, 9484, 53630, 4889, 14228, 55225, 10575, 60128, 18663, 18694, 14047, 59997, 53887, 46545, 14860, 63468, 8763, 37794, 45153, 25384, 55864, 14275, 57224, 4508, 29164, 34869, 20747, 6874, 18698, 8062, 24401, 9571, 24688, 34533, 61033, 58567, 50850, 19477, 27566, 7367, 45952, 53395, 55148, 497, 1935, 60696, 16090, 43590, 49008, 18019, 22120, 60549, 5878, 43757, 62034, 5424, 32244, 55722, 57042, 21477, 51352, 34291, 61922, 732, 7342, 52921, 7702, 584, 18379, 18194, 6999, 47510, 17540, 43759, 42209, 50565, 4411, 17904, 53960, 58481, 14422, 40464, 15412, 17352, 20935, 42702, 24800, 3555, 34318, 11296, 2282, 5792, 43114, 13905, 1590, 40717, 2647, 51805, 41971, 25856, 33553, 63021, 24639, 48309, 48733, 27467, 24873, 8180, 30872, 51284, 61347, 26779, 16953, 64565, 61081, 13502, 23249, 21018, 25042, 56794, 41625, 40203, 11055, 34635, 11818, 44242, 8356, 42419, 18084, 18827, 9423, 55850, 56451, 7670, 34174, 9975, 48601, 32832, 49589, 58182, 51451, 11583, 9115, 24733, 48999, 53061, 49726, 25148, 24278, 22934, 41179, 14744, 22884, 788, 22836, 41210, 4992, 14164, 64973, 23294, 51266, 19259, 46145, 16302, 25563, 14291, 54484, 53929, 25538, 29065, 33104, 60968, 6101, 48988, 63425, 62850, 32586, 60037, 13707, 33209, 50088, 59434, 24995, 561, 33897, 48947, 5716, 27931, 11341, 39519, 29466, 54661, 47652, 8580, 62282, 55512, 62515, 42659, 56048, 46624, 42614, 2364, 33289, 18119, 30398, 56006, 54487, 54968, 13152, 36539, 44338, 17264, 45302, 48633, 6016, 22367, 49748, 24121, 1096, 1941, 50634, 7394, 678, 14466, 41422, 25426, 42226, 33419, 59094, 36803, 1769, 55912, 30425, 35901, 39270, 19549, 29079, 633, 48321, 1517, 43150, 26974, 14563, 53004, 2650, 18320, 37563, 64732, 44259, 59098, 7772, 28914, 30894, 56032, 17388, 60884, 42774, 57827, 45728, 30415, 24261, 11983, 6983, 53424, 25066, 64172, 60672, 1255, 58889, 10244, 32081, 25579, 15152, 17435, 6489, 50237, 11775, 9438, 51399, 34402, 61647, 43065, 57867, 38982, 6644, 34480, 17867, 49352, 14078, 50570, 53858, 35377, 45172, 9129, 36782, 49042, 18007, 49179, 64477, 5430, 57212, 11139, 22581, 3700, 47562, 48950, 11054, 24815, 29650, 33508, 8527, 11553, 6468, 52001, 48070, 21574, 52476, 33417, 12643, 22586, 43593, 32272, 20548, 37525, 15762, 47073, 64708, 53459, 57913, 7184, 18321, 50237, 41231, 28017, 57255, 51593, 32827, 49699, 7902, 20540, 41857, 23505, 46243, 6456, 4017, 13761, 47699, 24645, 60957, 26169, 1642, 31601, 393, 46122, 18868, 23227, 4952, 38154, 54358, 46527, 14641, 28780, 19583, 63460, 46784, 42707, 19604, 1944, 47657, 31431, 20695, 63832, 59644, 20947, 54463, 65502, 6100, 57194, 55675, 23149, 13787, 28551, 57474, 21361, 32017, 24606, 27502, 9853, 29371, 13745, 39249, 1907, 17199, 2974, 39382, 1],
   [18677, 10340, 29314, 27194, 41448, 13572, 58828, 32456, 42046, 22199, 29209, 9802, 63597, 7151, 18682, 62076, 30564, 59219, 45032, 65343, 19765, 35214, 16890, 2315, 4587, 19802, 13623, 31088, 22071, 54571, 25435, 28966, 47612, 53339, 27139, 18822, 7614, 31443, 35017, 47113, 15591, 49470, 16122, 20170, 37317, 26683, 7691, 42071, 16984, 46758, 28559, 20172, 12689, 48524, 2644, 25586, 62663, 37864, 6419, 59631, 8953, 599, 9914, 32862, 27057, 13162, 42437, 12344, 30386, 40906, 59891, 24180, 40418, 20600, 24135, 44825, 30891, 8317, 28303, 50831, 53970, 56729, 52520, 9237, 30644, 18334, 62737, 56976, 15250, 43845, 63561, 54953, 47364, 56409, 36933, 12659, 46174, 46379, 13495, 3020, 60856, 46573, 23745, 48120, 38445, 27557, 41786, 26394, 31725, 23340, 30838, 53007, 9369, 32229, 20888, 61155, 59946, 39993, 2227, 38362, 906, 54879, 37267, 47877, 32935, 31390, 16980, 40295, 7122, 8034, 13814, 58974, 12395, 34414, 62047, 45669, 50684, 45579, 46808, 49204, 24332, 8335, 46326, 4994, 13316, 6323, 60972, 44421, 14985, 9821, 23397, 9594, 61742, 45992, 34699, 64287, 2594, 17864, 2540, 55883, 47218, 38484, 2099, 19779, 61089, 59536, 16689, 58424, 47844, 61106, 26926, 40337, 19129, 27098, 40720, 31200, 38771, 32669, 28559, 13124, 51806, 1174, 10150, 17249, 18918, 13952, 15379, 17754, 22021, 17005, 53660, 60849, 39173, 58019, 25704, 45760, 9849, 41809, 25799, 51352, 3640, 29834, 22988, 41073, 49508, 23775, 62528, 42172, 36453, 50037, 7063, 47485, 42579, 30608, 30907, 7367, 900, 15690, 60090, 40519, 10683, 54241, 62766, 12187, 44980, 42435, 40882, 54916, 59696, 38047, 27539, 15203, 6596, 6561, 54417, 42318, 62736, 23163, 44072, 8284, 43300, 64638, 40133, 46360, 44941, 16034, 32684, 10630, 39275, 51824, 45744, 50978, 51366, 20983, 30603, 65160, 25441, 19752, 37161, 51013, 20891, 53495, 44444, 17145, 41384, 16861, 15168, 10881, 5563, 15125, 50570, 3150, 63014, 48558, 373, 14518, 47523, 44985, 7624, 31292, 28004, 58099, 29007, 55474, 52612, 34330, 20180, 54062, 27274, 24084, 8317, 9982, 31525, 760, 61585, 45794, 50009, 39919, 41772, 64137, 19216, 47147, 19117, 8566, 54326, 35011, 2668, 652, 14409, 65261, 29426, 26966, 10927, 55091, 22851, 12131, 39001, 12369, 7012, 55661, 60811, 23637, 40500, 55348, 40186, 30535, 53199, 54062, 47727, 7564, 60068, 38719, 8567, 40318, 42096, 6930, 60411, 40178, 9630, 3774, 29940, 1241, 18261, 44153, 31636, 33392, 50386, 35416, 56554, 51715, 29232, 63543, 64573, 43466, 55564, 27869, 12655, 39523, 9536, 20855, 23577, 10927, 52717, 19508, 53500, 34655, 6247, 7857, 10282, 23905, 19752, 46704, 28831, 33605, 59172, 44877, 47098, 28046, 32930, 23481, 29347, 424, 26296, 47329, 21262, 48275, 20017, 18327, 55763, 53214, 1749, 16327, 34157, 24020, 13571, 45156, 41441, 36479, 8634, 41582, 48259, 36341, 53465, 35929, 48680, 14838, 25614, 59312, 19506, 45197, 28699, 29932, 64802, 4449, 16673, 20726, 50842, 15114, 56848, 10792, 25715, 50970, 38869, 20580, 52236, 46808, 39850, 38556, 15919, 23834, 24149, 57112, 51950, 27717, 42569, 43453, 63792, 57479, 59123, 16325, 53206, 18146, 45224, 3320, 1], 50160, 23182, true⟩

private def coeffs428 : List (Nat × Nat) := [(39625, 40814), (48426, 21094), (17449, 61933), (39985, 8029), (63861, 21234), (47640, 38388), (38871, 50973), (33311, 62756), (35027, 12067), (14228, 40789), (14089, 64271), (9781, 32083), (18243, 38266), (3595, 55568), (36043, 54144), (36062, 62783)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check444 : runBatch bits 427 state428 coeffs428 = state444 := by
  decide +kernel

private theorem interval444 : CertSound bits 443 state444 ∧
    ∀ n, 428 ≤ n → n ≤ 444 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 427 state428 coeffs428).valid = true := by rw [check444]; rfl
  have hs := runBatch_sound 427 state428 coeffs428 interval428.1 hv
  rwa [check444] at hs

set_option maxRecDepth 30000 in
private def state460 : CertState :=
  ⟨[2094, 57644, 13494, 32554, 28888, 9901, 13713, 64596, 44293, 53874, 64471, 13306, 51870, 33057, 5011, 24416, 39967, 4211, 14113, 8853, 4021, 31330, 51535, 26657, 18374, 34911, 14656, 58438, 60305, 10675, 18658, 17117, 9084, 32532, 4182, 57200, 460, 21231, 52319, 4034, 3882, 43190, 7548, 6902, 12881, 40830, 973, 4617, 7664, 48933, 32464, 10571, 10574, 58699, 63897, 44443, 39944, 382, 64176, 29741, 43482, 18396, 1520, 31816, 51290, 42895, 29432, 49527, 16901, 19080, 27015, 63854, 40235, 37357, 21370, 44079, 53330, 33976, 26232, 20230, 50099, 27810, 23752, 7835, 25478, 39036, 63334, 36060, 28971, 65276, 60719, 60214, 55495, 11316, 35254, 57266, 39613, 35412, 18748, 21358, 8097, 49047, 54008, 37385, 13541, 25667, 44166, 32150, 60296, 48747, 29184, 58213, 55199, 51897, 31167, 8431, 61414, 49072, 48129, 34595, 50418, 34559, 52580, 15018, 22596, 33428, 57308, 23771, 29327, 22635, 34113, 20928, 59931, 23362, 30630, 60393, 27492, 58390, 33847, 58322, 48054, 61341, 49138, 31951, 11356, 14411, 64111, 41903, 23162, 40036, 6596, 1520, 55302, 31263, 54597, 35642, 10896, 48124, 11259, 13829, 26847, 33490, 46494, 49725, 36394, 64916, 24066, 62025, 35785, 36997, 8811, 4757, 40159, 16197, 45432, 9433, 35961, 43056, 19658, 21596, 47123, 8853, 43372, 36288, 44060, 36348, 42743, 57626, 51760, 38398, 4655, 43898, 56420, 38705, 23314, 26645, 54145, 57002, 12784, 27079, 59515, 44131, 47657, 19576, 40292, 59819, 39752, 49876, 36913, 29115, 17658, 49109, 39628, 56949, 44391, 15723, 47237, 31392, 26011, 57368, 40091, 59536, 47301, 61724, 47545, 59752, 52357, 29828, 55794, 59823, 50474, 46097, 33177, 23038, 19932, 55493, 32271, 6553, 31686, 7020, 13367, 15299, 27175, 41323, 30437, 44943, 53081, 21051, 38948, 22596, 3847, 39707, 43927, 44332, 27298, 29005, 64746, 22638, 62314, 29354, 62005, 34082, 44216, 38899, 51825, 53320, 18437, 41588, 22962, 50153, 47455, 49947, 46669, 49030, 29162, 55234, 42798, 56197, 54594, 23030, 10747, 653, 30266, 26075, 17012, 18883, 13199, 9896, 12396, 56356, 4949, 29718, 27795, 59651, 57483, 44032, 51274, 47082, 21215, 37737, 28099, 38417, 60110, 24052, 64141, 42210, 10543, 44497, 56283, 33324, 64212, 43090, 29747, 61537, 16591, 28617, 23596, 8873, 30816, 62764, 48188, 782, 45719, 39828, 58487, 11154, 26823, 10640, 44348, 56147, 55594, 8568, 4888, 46302, 31417, 46019, 21882, 42989, 16821, 13026, 18785, 16800, 15126, 9842, 48263, 9983, 29455, 18677, 8001, 20024, 6437, 62858, 45106, 29011, 5908, 61294, 43371, 46988, 28110, 38897, 45144, 20371, 29932, 50373, 52606, 61331, 19287, 7194, 4887, 15813, 55726, 32180, 51299, 50127, 45609, 2550, 4554, 34843, 24391, 488, 17598, 51466, 58717, 41728, 39159, 31171, 11346, 21636, 61647, 37337, 29593, 9160, 22819, 33332, 53640, 58890, 62938, 5180, 2836, 61620, 48414, 25993, 10639, 45408, 44186, 52103, 15810, 52223, 33813, 22225, 40814, 17802, 65099, 18759, 50240, 11873, 62423, 45355, 50278, 20238, 44654, 39456, 27410, 7585, 16961, 49316, 65206, 24464, 52450, 33770, 11837, 45905, 15791, 10354, 9001, 9514, 8249, 64603, 29131, 42398, 5008, 30247, 2771, 42989, 28517, 20168, 29195, 56977, 58536, 63783, 30570, 48922, 22780, 62484, 27674, 48000, 51393, 30551, 11956, 1],
   [2013, 34110, 53179, 181, 42012, 63837, 63286, 42742, 46413, 16454, 28932, 24616, 8559, 57958, 22880, 49625, 30860, 30560, 47263, 36463, 31342, 22392, 46156, 56869, 784, 15223, 61844, 16878, 12161, 53559, 57873, 41697, 56652, 42518, 37423, 24527, 32242, 2823, 35261, 26003, 45593, 16922, 52080, 25078, 63427, 54378, 26076, 15695, 9022, 65045, 31859, 12449, 21419, 59040, 19385, 356, 23082, 50251, 53054, 21008, 62987, 2341, 63655, 62158, 47681, 62538, 43692, 44103, 16256, 2421, 65450, 26545, 24335, 30909, 24766, 64103, 43207, 30050, 38931, 5168, 14111, 53806, 13305, 33474, 57620, 4646, 7959, 9390, 15526, 57909, 53303, 2065, 59461, 28120, 26115, 5921, 49536, 16736, 60379, 30793, 59851, 65485, 37998, 43318, 32174, 808, 50621, 50216, 63662, 21444, 59600, 43315, 59294, 28394, 62172, 31561, 42919, 64082, 16272, 49858, 15385, 33009, 51569, 6830, 44305, 24013, 39082, 7870, 41248, 57468, 43020, 47772, 44488, 61237, 40370, 33617, 57860, 18713, 50542, 45145, 44266, 64991, 39805, 6645, 18739, 28502, 39643, 40773, 51356, 3298, 44117, 33563, 40459, 57258, 2392, 63727, 4569, 36087, 8603, 33443, 41571, 59540, 17042, 45528, 31957, 25142, 26911, 29661, 62295, 56526, 50787, 36238, 25286, 3230, 23026, 11034, 36880, 55422, 33387, 42311, 13292, 849, 3403, 40225, 35191, 29399, 266, 58420, 42574, 58320, 18887, 18649, 56623, 56742, 49392, 11844, 49183, 961, 8748, 55404, 15269, 23547, 20987, 50380, 79, 43426, 35750, 51573, 53429, 12137, 63947, 62794, 33506, 40558, 59100, 35485, 36799, 43341, 32225, 59639, 53264, 42762, 30387, 13651, 30092, 42905, 36992, 13076, 19799, 5268, 17122, 5990, 50390, 28783, 6411, 47839, 35680, 39607, 19385, 61122, 55966, 18540, 24614, 864, 55872, 64118, 29944, 52313, 7491, 28614, 30517, 5587, 41854, 20737, 656, 56710, 44278, 20545, 40603, 13587, 26148, 63284, 29338, 55480, 15230, 22863, 20713, 10758, 37605, 39595, 34226, 38006, 9301, 50724, 35763, 54028, 35236, 28662, 25044, 37086, 44207, 876, 22376, 18209, 9475, 6878, 17888, 4549, 3174, 45720, 19431, 24476, 32738, 51978, 32853, 50376, 39624, 10973, 26064, 18292, 30374, 8973, 28421, 56003, 8862, 33345, 45834, 47443, 6392, 61134, 47982, 55032, 15453, 9807, 60594, 36127, 45328, 53634, 4552, 20555, 59322, 9199, 29381, 4453, 54016, 40005, 30531, 29843, 61188, 46194, 55791, 35940, 18063, 14576, 47224, 53000, 17046, 11307, 45203, 27399, 63272, 16753, 62385, 13790, 56695, 39564, 28896, 49722, 39825, 46376, 35941, 57872, 13005, 46672, 38870, 32693, 32841, 23768, 23217, 45030, 15873, 18178, 19817, 34270, 60542, 44941, 20834, 53476, 38396, 20654, 42929, 39804, 43345, 34251, 48019, 39680, 51367, 1218, 56372, 3407, 32387, 58707, 57307, 40314, 50013, 55718, 27244, 61729, 22454, 12694, 14103, 31773, 56971, 14925, 22613, 14013, 62015, 35530, 27146, 57755, 37961, 4166, 26709, 17691, 36682, 30511, 43857, 28688, 20373, 62313, 2803, 47983, 63823, 47701, 50768, 6079, 26607, 60425, 15326, 21993, 8981, 34657, 51429, 42023, 3100, 61983, 34879, 52028, 20212, 14966, 15346, 59555, 33372, 41587, 15668, 11989, 43646, 49512, 827, 15832, 29759, 15007, 36908, 26995, 16529, 27911, 64476, 63801, 53695, 36680, 5185, 51613, 48503, 23429, 8395, 46955, 26095, 42267, 56151, 36634, 1], 57664, 65106, true⟩

private def coeffs444 : List (Nat × Nat) := [(33827, 32638), (61048, 25230), (8977, 29408), (63450, 48485), (3771, 55991), (53003, 16534), (28638, 61900), (45192, 54820), (17418, 4567), (39437, 18380), (47980, 49333), (3635, 56078), (5201, 53550), (10819, 40946), (27615, 60812), (40843, 49026)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check460 : runBatch bits 443 state444 coeffs444 = state460 := by
  decide +kernel

private theorem interval460 : CertSound bits 459 state460 ∧
    ∀ n, 444 ≤ n → n ≤ 460 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 443 state444 coeffs444).valid = true := by rw [check460]; rfl
  have hs := runBatch_sound 443 state444 coeffs444 interval444.1 hv
  rwa [check460] at hs

set_option maxRecDepth 30000 in
private def state476 : CertState :=
  ⟨[9907, 22372, 18425, 16817, 47829, 20139, 59140, 62305, 19083, 18601, 22252, 26938, 45195, 2004, 25136, 20239, 13864, 2499, 34774, 25909, 36844, 44990, 991, 12540, 19938, 25614, 24733, 63837, 45540, 21681, 15073, 64929, 63486, 5598, 14477, 36494, 19010, 19698, 49679, 29604, 12321, 17912, 20034, 53593, 19867, 48191, 15869, 53796, 11305, 22753, 23396, 13093, 49933, 51404, 30871, 60535, 1220, 2683, 44400, 43996, 50868, 5111, 9756, 1451, 63110, 47473, 50730, 33964, 1784, 2663, 31612, 58659, 29393, 41637, 20574, 40464, 42666, 24325, 17741, 24530, 49276, 52494, 19732, 64860, 26116, 9909, 64350, 45251, 60508, 25426, 28081, 45422, 8939, 30347, 39662, 54540, 51071, 45346, 33896, 62956, 48706, 50370, 60526, 12716, 21711, 65432, 63518, 23560, 16851, 1337, 49041, 17063, 18069, 54451, 35013, 46168, 61007, 15924, 32394, 62076, 61386, 63209, 29768, 43443, 29470, 49358, 65148, 14308, 1002, 4795, 10389, 14225, 59726, 53288, 26161, 38170, 32407, 50019, 23020, 24149, 2743, 30895, 8169, 7078, 11669, 63970, 38840, 60515, 38456, 1090, 31123, 40404, 52068, 22814, 29310, 5379, 49140, 47673, 13728, 53150, 17192, 15191, 28174, 13456, 58075, 44780, 1558, 27419, 13608, 30034, 21758, 9653, 49306, 60572, 39614, 60630, 12041, 32867, 46609, 23282, 49660, 63461, 49557, 5050, 15530, 49158, 10878, 63398, 11602, 51478, 43055, 31653, 3507, 57516, 16417, 22407, 5016, 25018, 65134, 6831, 16875, 19444, 35421, 60778, 62548, 19765, 51160, 51147, 55630, 27295, 40156, 50156, 53148, 27450, 6711, 63811, 50349, 27909, 24103, 31035, 60302, 44940, 34849, 10481, 12168, 61404, 25722, 58003, 38560, 30262, 8131, 31974, 22658, 6968, 29975, 4321, 49921, 2737, 48675, 47418, 9549, 20692, 34263, 38901, 3563, 20440, 18681, 39298, 52492, 34509, 61949, 31533, 27265, 28983, 21161, 10666, 14366, 10448, 26385, 13782, 6886, 53480, 64084, 65078, 48211, 49459, 35328, 47025, 56499, 62557, 4912, 14187, 50480, 24754, 30212, 876, 44412, 57138, 6938, 37202, 17265, 24475, 11365, 12871, 14214, 18621, 57372, 4998, 49513, 59910, 3572, 61105, 28072, 39250, 5130, 34566, 15955, 57984, 49402, 20767, 58624, 55918, 10845, 58583, 44771, 31521, 56476, 14031, 56412, 31625, 9885, 27054, 22646, 57034, 12183, 55329, 17106, 6470, 8713, 15098, 60864, 21966, 27152, 18610, 19426, 50440, 56969, 25190, 20302, 13135, 33955, 46711, 17536, 15136, 8739, 50609, 30561, 9377, 29099, 34595, 15177, 37216, 17131, 30306, 45881, 32945, 4142, 19272, 61464, 5418, 7902, 38358, 39854, 8375, 24984, 54823, 35388, 23967, 54984, 3405, 42975, 23259, 11906, 11615, 38392, 26899, 24522, 35857, 19111, 18572, 32939, 64770, 16816, 25357, 42941, 19776, 65248, 30748, 23321, 59862, 56203, 24450, 45887, 37448, 14648, 37820, 29072, 56946, 38946, 52346, 15483, 8808, 8972, 2306, 45509, 20282, 59423, 62256, 39859, 57473, 31372, 63240, 39765, 8753, 38442, 10944, 53670, 7017, 54910, 54208, 28415, 1388, 41071, 13296, 60510, 39453, 64217, 32243, 636, 57015, 24604, 17394, 47345, 24314, 32549, 23396, 61821, 13032, 21846, 60408, 25653, 3825, 47974, 4997, 4933, 7117, 15851, 57731, 48646, 17667, 30560, 59319, 45139, 61102, 16233, 33065, 11586, 3580, 40419, 55092, 16236, 24973, 13724, 53245, 25467, 43674, 20645, 36741, 44635, 56773, 41635, 30282, 7312, 55708, 46884, 30391, 36957, 47049, 63137, 16776, 42973, 14701, 42654, 35835, 45241, 1],
   [30899, 51686, 34451, 6562, 22072, 25996, 28683, 31318, 59836, 40463, 15508, 63890, 37422, 7238, 34482, 38363, 43938, 4007, 65009, 42347, 29216, 40448, 32561, 56065, 1123, 9285, 8560, 44059, 30912, 10088, 64545, 13865, 4881, 15632, 5417, 33487, 10506, 37113, 21089, 26560, 58820, 8437, 44682, 25541, 49429, 36974, 15639, 47585, 62056, 58021, 21890, 47270, 47368, 57197, 57771, 36690, 42197, 30785, 20234, 49612, 3414, 54940, 60938, 59462, 11158, 847, 22953, 31210, 29733, 39452, 23568, 7219, 13823, 5533, 21753, 42007, 5456, 19106, 50276, 65305, 15519, 32135, 47474, 11712, 6718, 33868, 55965, 17764, 29432, 14415, 8527, 34575, 4668, 43441, 9921, 28215, 2356, 1809, 50182, 135, 27159, 42651, 20476, 23980, 50733, 43160, 18330, 10614, 29519, 12751, 59395, 15614, 2715, 56001, 63646, 13103, 494, 23082, 7531, 7183, 63832, 28339, 52442, 58008, 35337, 27931, 13856, 12228, 20270, 41800, 58293, 55072, 47908, 939, 31537, 56792, 13350, 15091, 23704, 35351, 52584, 26098, 59791, 22447, 10519, 30460, 60457, 28549, 29922, 40637, 53734, 41813, 11923, 9970, 17099, 61460, 38956, 53606, 29595, 47990, 63222, 41463, 29825, 9680, 25387, 14727, 57397, 47771, 46472, 37386, 56713, 12574, 8563, 17353, 26702, 38463, 8131, 24898, 3490, 56235, 6964, 36312, 56514, 44959, 56974, 58115, 15445, 38872, 13782, 3728, 7464, 13978, 62015, 8765, 35856, 16185, 53342, 18046, 3305, 65484, 12792, 63784, 44009, 7971, 63557, 43355, 10246, 54897, 62390, 47224, 5402, 47976, 13387, 23153, 25038, 12272, 19799, 58543, 35680, 23484, 56396, 54431, 12133, 29333, 32170, 37970, 48561, 2276, 6790, 34975, 46349, 26144, 44183, 57214, 35481, 31394, 47298, 3828, 51707, 2703, 43155, 970, 30244, 54364, 45969, 53783, 42506, 32981, 38226, 26483, 12879, 58085, 32897, 23378, 1599, 61191, 18751, 51047, 680, 58558, 29670, 36148, 10111, 39581, 43251, 17861, 26372, 18905, 38683, 26826, 967, 15895, 13012, 46159, 48982, 35930, 35031, 61483, 19578, 24681, 57407, 57147, 4240, 26190, 64013, 31201, 44909, 62904, 11318, 48168, 47566, 40626, 9271, 63103, 21491, 5955, 29856, 50545, 27229, 5174, 37731, 16313, 58520, 33057, 44951, 25214, 2708, 26296, 12283, 14337, 1085, 47257, 41505, 3416, 27857, 49331, 54712, 53490, 32942, 42076, 34969, 5545, 6314, 31436, 19286, 2244, 13127, 30364, 15607, 47236, 24121, 36788, 12229, 6967, 39264, 31782, 54303, 30550, 21490, 42252, 51384, 14333, 34708, 34328, 39637, 60404, 11042, 11840, 23793, 15564, 47156, 30918, 4918, 54494, 59350, 51103, 51981, 47157, 14603, 7082, 53043, 20586, 65204, 25734, 20178, 7736, 2022, 32522, 14255, 41978, 3633, 19443, 16602, 58506, 36004, 50209, 25076, 12164, 13512, 29251, 48847, 24574, 54384, 42644, 44977, 46909, 17178, 10410, 761, 9011, 35503, 15640, 24584, 53447, 41955, 19546, 53181, 31170, 20973, 20233, 41757, 61971, 22869, 33214, 55291, 23694, 20671, 39305, 44115, 1713, 57479, 5283, 52500, 59098, 44970, 34940, 36428, 29063, 31368, 53384, 7392, 11380, 52518, 53555, 55348, 30629, 21617, 48936, 59904, 17592, 21831, 378, 4259, 32587, 56985, 40203, 15752, 8996, 63849, 27481, 16482, 5738, 47416, 18274, 35444, 65285, 15764, 31670, 11793, 53407, 29226, 57274, 20162, 2844, 23503, 23962, 59053, 45879, 29178, 64383, 65114, 20404, 36281, 32144, 52360, 15505, 42319, 38419, 12716, 52370, 10806, 13915, 58349, 52045, 45493, 52368, 1], 18086, 43928, true⟩

private def coeffs460 : List (Nat × Nat) := [(16588, 10519), (33587, 6930), (58509, 52397), (59124, 36463), (28881, 41031), (39438, 22521), (52867, 42846), (49213, 9246), (44927, 21991), (54478, 34688), (49848, 25243), (26298, 20398), (7172, 14543), (38891, 27064), (21261, 20144), (58394, 59629)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check476 : runBatch bits 459 state460 coeffs460 = state476 := by
  decide +kernel

private theorem interval476 : CertSound bits 475 state476 ∧
    ∀ n, 460 ≤ n → n ≤ 476 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 459 state460 coeffs460).valid = true := by rw [check476]; rfl
  have hs := runBatch_sound 459 state460 coeffs460 interval460.1 hv
  rwa [check476] at hs

set_option maxRecDepth 30000 in
private def state492 : CertState :=
  ⟨[5482, 51694, 46672, 33598, 6100, 3219, 52507, 5094, 7112, 33717, 55867, 63540, 55352, 55249, 6607, 35182, 21235, 35153, 9752, 33526, 17804, 49094, 19688, 22051, 33460, 50198, 60936, 7793, 14152, 24193, 7536, 11789, 55398, 2489, 17949, 41493, 63488, 58447, 45348, 9799, 24556, 51763, 27489, 49972, 48687, 5565, 16662, 11717, 65454, 48072, 48987, 52082, 56093, 27940, 48126, 12183, 54307, 29974, 21930, 63553, 6937, 63383, 64403, 33100, 24038, 42001, 33680, 31206, 44895, 27484, 58666, 46028, 30388, 24127, 63217, 3085, 46757, 64630, 42361, 52745, 9561, 1883, 64375, 18644, 57634, 62530, 16975, 60028, 21707, 32649, 19156, 29240, 47680, 56098, 21063, 29828, 40596, 43594, 1009, 31381, 34571, 44115, 51070, 165, 8776, 37719, 5512, 46484, 47323, 50440, 57481, 62794, 2434, 14400, 46038, 43044, 12229, 32566, 3875, 49509, 13220, 3403, 9876, 47405, 46522, 3627, 68, 2930, 40645, 34813, 969, 64725, 24148, 26193, 2052, 47528, 45480, 3196, 24201, 60836, 49257, 42647, 51460, 11993, 14658, 20067, 13143, 61178, 55425, 18301, 11543, 36590, 49670, 23634, 14179, 5524, 27448, 59455, 13225, 1233, 55115, 6737, 28274, 51175, 51399, 4962, 44821, 24960, 24695, 27143, 28199, 31332, 45509, 57384, 522, 27837, 26328, 152, 37202, 48480, 33554, 34409, 10957, 58909, 25499, 24564, 3178, 39147, 60203, 16119, 40433, 44101, 15731, 56521, 13155, 17349, 64001, 60379, 17469, 26686, 15291, 4926, 9985, 23894, 17812, 46942, 34316, 47971, 55453, 33808, 58306, 51134, 64196, 32852, 14622, 56518, 25739, 62928, 48897, 20074, 47817, 57311, 48498, 6587, 25293, 40439, 11475, 56474, 14364, 36339, 23163, 23012, 16886, 43060, 931, 35119, 2784, 3867, 24457, 64765, 59817, 15686, 63421, 57965, 34971, 43321, 22464, 9550, 52532, 34215, 30831, 4849, 64628, 2659, 51718, 59906, 32678, 63255, 22326, 15042, 39288, 44394, 35705, 39434, 7942, 49970, 55491, 16339, 39658, 56350, 42973, 54398, 14178, 55840, 62041, 43167, 15230, 22238, 42391, 21406, 25230, 23646, 12005, 7537, 28903, 8638, 16985, 46951, 3433, 24146, 33081, 58549, 30752, 49992, 54795, 37497, 39474, 26284, 257, 22900, 3922, 19532, 54780, 57691, 26153, 12051, 46086, 56196, 8290, 39525, 48466, 61058, 65084, 14416, 36319, 30535, 54089, 19186, 34044, 506, 19711, 64169, 26552, 63603, 64921, 35530, 21426, 2323, 7954, 38808, 32245, 676, 29046, 17989, 41708, 59218, 64534, 4874, 45976, 63245, 18085, 9055, 5154, 33137, 17415, 61993, 48236, 64559, 59000, 21061, 62221, 7571, 49362, 6268, 61754, 35582, 18839, 33947, 39419, 51261, 22602, 21610, 61615, 8511, 25774, 50506, 55025, 58460, 9928, 55421, 44611, 56706, 9306, 1246, 57527, 10040, 36362, 373, 12936, 15220, 58495, 14494, 8042, 62828, 9975, 19307, 35566, 58114, 31662, 23215, 51633, 26038, 33023, 36819, 21087, 2942, 44012, 7901, 47260, 13815, 1990, 49969, 27113, 22911, 31052, 54205, 17899, 57398, 13067, 35495, 35284, 57740, 41866, 23038, 21801, 25325, 22437, 17920, 49052, 33554, 8733, 51941, 32438, 30247, 27407, 34829, 38025, 59797, 43676, 35638, 2762, 3378, 579, 28337, 23574, 60311, 12593, 61820, 61968, 64035, 27271, 29123, 1216, 22922, 35055, 35026, 36336, 57291, 5055, 5919, 65355, 12190, 41185, 58732, 58156, 38742, 44861, 12423, 50373, 12419, 62323, 23603, 37394, 49634, 58819, 26897, 2166, 10730, 40116, 64350, 39698, 51756, 51782, 40573, 63689, 27201, 959, 7800, 37981, 56366, 13116, 63135, 52960, 30685, 35227, 29204, 17446, 34773, 42167, 19610, 35166, 1],
   [12252, 16676, 14068, 21444, 2600, 12584, 60244, 57218, 27470, 59134, 4062, 28185, 45891, 16949, 14421, 23703, 47065, 2708, 19194, 30533, 13879, 60532, 9884, 4284, 6333, 31174, 9860, 58226, 55714, 48907, 27361, 5844, 9247, 47517, 37685, 43203, 39008, 40106, 4670, 23728, 11097, 29778, 52828, 44319, 40815, 34220, 19191, 3028, 46101, 60338, 18900, 1690, 16300, 2361, 37668, 38074, 35536, 59832, 41101, 1210, 52074, 41902, 28386, 4747, 4925, 856, 57825, 58888, 40832, 59682, 32300, 2855, 30368, 18625, 65303, 22803, 21930, 18107, 64628, 33346, 18213, 9542, 1037, 57072, 55082, 20415, 59116, 4183, 55564, 59833, 3397, 10968, 31279, 44167, 64634, 52188, 61207, 50172, 4184, 6400, 4391, 49282, 35655, 12503, 30712, 19793, 62612, 40206, 7734, 57505, 26011, 28158, 8451, 50943, 34919, 23644, 18171, 53394, 19644, 27814, 62657, 13879, 9445, 49260, 3118, 42314, 54495, 4895, 49923, 37025, 2702, 10049, 36378, 39297, 42468, 19817, 2498, 56100, 25899, 35934, 49243, 4467, 57968, 27653, 53711, 12134, 22008, 864, 61515, 24651, 31193, 57990, 25795, 5981, 16249, 25900, 22561, 42661, 58959, 57708, 3348, 38434, 62670, 61364, 34555, 21530, 21938, 11637, 45468, 14455, 15835, 21680, 43196, 36193, 8971, 43405, 34886, 16057, 19855, 60403, 15051, 25126, 50434, 23772, 13577, 34745, 55915, 35201, 18650, 55971, 26292, 26669, 23707, 19895, 16071, 16402, 44406, 29486, 32534, 41656, 43122, 45140, 6792, 14312, 56988, 61701, 47471, 9408, 18034, 58662, 57250, 3725, 31692, 13207, 38016, 21862, 19832, 7951, 47507, 44014, 36389, 32359, 55327, 53560, 7734, 14139, 25680, 46696, 47002, 51183, 40902, 61112, 46641, 57987, 63760, 19685, 5244, 59670, 32739, 1968, 32515, 63576, 22560, 41333, 62438, 16527, 18702, 48638, 7300, 23013, 2235, 31912, 1701, 39487, 44451, 46466, 32674, 55420, 23231, 2415, 50486, 51359, 16572, 19520, 25139, 59709, 21346, 31104, 45672, 10690, 44678, 1372, 46316, 51167, 35827, 5420, 19324, 23555, 49563, 54976, 65251, 8598, 4551, 15041, 49002, 64980, 26165, 405, 13223, 49172, 29553, 32584, 13342, 49602, 37599, 63224, 28938, 57137, 44322, 22347, 41866, 2490, 12807, 4956, 974, 60127, 8589, 27661, 9098, 10196, 44474, 20780, 45566, 19302, 20259, 45980, 9232, 38190, 4599, 53724, 41061, 35368, 50045, 44947, 5257, 20237, 35340, 41674, 11026, 40466, 51619, 48893, 45789, 41047, 50928, 40494, 41731, 12045, 64878, 6619, 53448, 22011, 12632, 34889, 3443, 44948, 34456, 10988, 39106, 31214, 14181, 29787, 16192, 40070, 26247, 55939, 39622, 10415, 56629, 41649, 16785, 60371, 18302, 59717, 25658, 7407, 49423, 17604, 898, 15517, 8298, 17251, 31835, 18331, 57999, 18123, 59976, 44808, 49312, 24808, 31745, 37938, 37049, 64542, 36214, 33332, 60762, 60831, 19842, 40027, 41994, 45900, 22202, 63641, 61049, 28487, 19230, 174, 12459, 60070, 44375, 1144, 16495, 43335, 19419, 11551, 37370, 1241, 18541, 11510, 8685, 21324, 1074, 59936, 33248, 22247, 62305, 35812, 42614, 5825, 49891, 61435, 56351, 52718, 51105, 57117, 39398, 61867, 14640, 48844, 63644, 44522, 38117, 10688, 48690, 39542, 48499, 35338, 38988, 14162, 50880, 5792, 15655, 63028, 56506, 28051, 10027, 721, 49751, 11229, 8732, 3014, 53566, 48727, 17617, 24219, 52577, 36791, 2917, 2143, 12098, 21381, 5686, 43816, 14346, 46540, 29112, 25642, 51912, 4756, 14598, 49633, 34073, 2393, 58302, 19155, 16118, 2686, 59626, 30966, 61420, 10685, 35943, 23664, 63187, 18022, 52449, 29525, 42804, 12444, 60639, 34519, 1], 40449, 59000, true⟩

private def coeffs476 : List (Nat × Nat) := [(29810, 6653), (15359, 64899), (3435, 17128), (32897, 30767), (55264, 63957), (7697, 42223), (16092, 4249), (48140, 47092), (35138, 1681), (13795, 52812), (27053, 20093), (5041, 25612), (52269, 18501), (34857, 45795), (33481, 34605), (647, 7877)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check492 : runBatch bits 475 state476 coeffs476 = state492 := by
  decide +kernel

private theorem interval492 : CertSound bits 491 state492 ∧
    ∀ n, 476 ≤ n → n ≤ 492 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 475 state476 coeffs476).valid = true := by rw [check492]; rfl
  have hs := runBatch_sound 475 state476 coeffs476 interval476.1 hv
  rwa [check492] at hs

set_option maxRecDepth 30000 in
private def state508 : CertState :=
  ⟨[4290, 9745, 48835, 49972, 52110, 12032, 33413, 56689, 38009, 24896, 41504, 39139, 27343, 10113, 32719, 3272, 38503, 44054, 58240, 153, 39818, 65213, 50199, 50971, 18694, 43953, 35056, 2409, 63577, 48517, 24410, 12666, 46740, 13217, 6814, 12772, 22091, 7555, 22930, 7860, 62621, 59911, 46105, 14496, 40430, 48566, 1139, 64964, 63008, 19266, 33207, 42324, 15129, 46412, 9780, 11660, 22599, 14129, 31613, 12328, 20925, 50585, 51103, 58633, 28724, 65112, 16603, 15725, 55797, 51004, 27264, 52157, 9011, 46751, 38188, 64043, 44581, 27456, 49280, 22883, 51044, 57522, 12721, 5768, 41599, 7623, 16627, 31562, 44646, 6094, 13961, 49592, 58908, 21354, 38991, 27129, 48071, 29829, 47880, 59955, 55281, 27344, 34038, 36143, 36318, 28013, 1526, 58415, 37000, 39089, 26373, 47136, 34077, 46847, 15682, 3857, 17763, 25752, 57497, 55307, 62140, 3457, 42329, 42582, 3930, 39293, 58465, 13835, 2635, 34412, 16320, 25387, 52645, 8093, 58518, 15194, 31577, 36450, 53936, 60770, 16870, 16347, 25807, 24173, 14855, 11367, 19236, 63963, 61733, 46774, 28116, 56029, 1550, 10665, 2519, 18809, 56952, 29412, 49926, 31616, 32576, 56729, 36799, 7995, 21562, 10571, 36345, 31622, 26889, 6176, 48104, 14351, 35924, 61015, 37282, 9265, 17253, 54180, 31370, 30577, 38927, 38692, 20725, 18707, 47705, 3866, 32348, 20040, 20430, 42855, 22662, 21500, 63974, 47986, 55025, 48989, 37297, 40516, 57362, 1391, 9335, 35844, 48140, 689, 23562, 52897, 39077, 24148, 6238, 1267, 2840, 37650, 52436, 44862, 36798, 53531, 31516, 53028, 32379, 38337, 12954, 37718, 39992, 48413, 51306, 10899, 33603, 53349, 35453, 45086, 27183, 30940, 55178, 19737, 10920, 56126, 5521, 55979, 21677, 40571, 20750, 12549, 47620, 63434, 59858, 27370, 9861, 13, 12369, 1943, 28640, 43287, 43073, 12722, 8225, 25533, 9825, 13575, 18199, 1610, 30621, 10206, 2925, 38374, 51260, 46300, 15385, 37590, 9444, 2665, 44477, 54753, 7491, 58978, 51178, 31643, 4867, 8223, 26013, 49546, 62630, 8504, 49076, 24955, 27703, 54087, 11120, 20265, 62148, 7530, 25624, 58425, 3105, 62611, 37354, 2161, 12897, 17836, 58294, 19772, 23329, 62349, 36049, 1757, 38792, 15117, 34996, 63728, 60510, 3369, 57244, 58286, 15073, 14138, 22566, 50274, 55066, 23788, 14114, 60638, 62063, 64254, 32584, 14558, 40551, 21943, 33906, 63373, 31721, 19868, 51265, 46435, 9245, 55712, 56413, 57794, 33953, 15141, 56916, 24547, 21932, 64590, 4497, 23996, 63126, 9188, 41766, 43868, 42878, 37305, 60946, 24442, 47566, 14499, 10348, 58381, 11838, 39480, 7484, 30062, 14937, 15101, 39080, 13759, 43283, 39209, 50800, 60308, 65280, 48179, 57473, 43107, 5356, 12018, 24151, 18148, 15997, 1927, 4907, 24667, 59073, 17458, 57868, 59160, 1925, 48190, 23635, 18774, 56755, 23248, 35755, 56465, 36539, 17597, 4109, 21890, 25632, 7065, 46645, 49967, 57527, 49395, 52879, 35003, 35260, 25468, 58319, 45548, 33191, 58627, 11643, 20273, 20715, 37286, 43239, 325, 32523, 56136, 60051, 10693, 20549, 3843, 17156, 37688, 48866, 42792, 32630, 35203, 19857, 44140, 14155, 19270, 13788, 26012, 12648, 626, 27568, 62277, 32550, 28894, 43357, 61415, 52543, 24341, 303, 27012, 38794, 54930, 21679, 3204, 34706, 9861, 31638, 3388, 16574, 33319, 58475, 46184, 48358, 55362, 6554, 49889, 15511, 11225, 55277, 1468, 43216, 15376, 7733, 12178, 34879, 36193, 64724, 27635, 5514, 4850, 31893, 56028, 36235, 56430, 1923, 28993, 54859, 8339, 42819, 43544, 40598, 62562, 17223, 38439, 52152, 54468, 50575, 47680, 59598, 24546, 32738, 63195, 64778, 41892, 44847, 34407, 45051, 24104, 23086, 8510, 28820, 1],
   [7895, 52230, 18273, 15415, 61653, 17548, 35274, 18661, 13528, 40326, 32210, 15127, 25555, 31563, 9950, 29741, 7570, 28717, 64055, 50423, 27029, 30596, 22397, 32846, 3273, 63972, 50473, 61336, 44365, 59339, 61735, 64491, 41092, 15080, 46685, 19079, 23795, 11300, 54515, 54149, 28330, 17192, 40191, 61647, 58360, 51774, 38985, 19433, 24489, 25535, 5841, 22847, 31997, 43628, 49574, 59255, 20349, 58738, 14563, 16772, 24477, 57947, 24243, 7752, 19767, 52088, 17636, 52741, 56082, 59209, 57380, 55703, 10948, 1524, 3026, 26298, 3676, 62590, 53873, 42935, 9604, 53325, 2033, 40414, 23214, 46726, 53639, 34261, 6760, 19470, 37938, 15975, 39293, 20298, 20111, 47520, 41279, 57811, 7521, 91, 23187, 52684, 52325, 47906, 17717, 33270, 20427, 41915, 42224, 39790, 55474, 50207, 33727, 15954, 13224, 42238, 41024, 33844, 26500, 51109, 54855, 41068, 26675, 28562, 6017, 42970, 22677, 45795, 15629, 17129, 34588, 13194, 15894, 22685, 5368, 49070, 2988, 47510, 59981, 52248, 33374, 26034, 16258, 21667, 44647, 48399, 6342, 35431, 45856, 30012, 36947, 34339, 24804, 58862, 47674, 5423, 57235, 40608, 39717, 4259, 23942, 64940, 5294, 40490, 25771, 1585, 35116, 15851, 24402, 8484, 35989, 53874, 11483, 13752, 36424, 30390, 55949, 57866, 24501, 17070, 8217, 15664, 55495, 37936, 15025, 10359, 19767, 6157, 60030, 47190, 49472, 23836, 50643, 55016, 56306, 45900, 20687, 62955, 37689, 58240, 42282, 36352, 58755, 64087, 10970, 34947, 41528, 57343, 24454, 65338, 18126, 49500, 42594, 37732, 58738, 43591, 49863, 46403, 55920, 63642, 2671, 11820, 40315, 25634, 7086, 61039, 60067, 9167, 53484, 37975, 13312, 24114, 13954, 41178, 54797, 11420, 39977, 51068, 29581, 46898, 59626, 19600, 49250, 27146, 7790, 43639, 51148, 51444, 36758, 47840, 32581, 46734, 56559, 62807, 21565, 61804, 63360, 45061, 23443, 33110, 6674, 64056, 23899, 45657, 47004, 32314, 51047, 52594, 62107, 28744, 1563, 181, 36182, 62654, 28735, 43299, 54447, 18733, 45895, 8382, 56713, 55613, 50080, 44881, 25859, 7963, 12613, 12441, 58231, 50563, 51842, 5545, 24207, 36071, 32295, 4095, 34277, 28730, 38099, 2627, 4820, 9991, 65194, 12678, 29165, 33966, 8151, 15785, 40417, 26624, 42297, 28152, 49933, 29469, 15933, 52695, 11334, 57089, 27383, 52338, 37943, 63008, 33011, 44046, 10526, 55172, 39509, 24639, 1046, 4713, 6186, 39500, 12275, 57017, 58875, 60469, 15455, 49507, 65510, 54208, 53793, 45321, 65393, 4031, 10286, 55142, 4288, 39402, 10169, 5133, 28741, 59078, 57351, 12452, 61449, 43348, 22410, 45545, 5130, 38472, 32595, 7178, 53269, 19227, 55325, 59208, 3578, 61279, 22927, 13798, 6099, 3272, 23925, 49311, 17122, 64162, 12333, 45299, 50891, 51652, 13511, 24886, 34285, 20073, 32222, 24536, 8281, 18430, 10471, 62289, 30247, 46420, 26746, 33433, 10229, 8499, 52089, 25090, 64132, 35673, 49032, 57672, 15515, 42997, 34058, 23726, 60857, 28374, 51979, 56362, 62821, 37272, 47951, 43729, 56182, 8498, 60058, 31156, 50017, 23876, 17456, 21661, 52993, 33848, 24836, 44749, 62029, 53910, 59047, 12564, 14627, 43147, 26336, 13277, 4886, 3868, 15535, 56985, 6019, 50109, 25128, 27813, 1685, 62758, 59309, 26017, 13855, 52513, 20186, 17360, 34470, 12949, 1357, 44955, 11802, 14517, 5652, 55229, 5058, 62522, 38717, 17636, 27650, 1302, 2809, 39441, 2180, 53165, 35341, 49308, 35100, 25986, 29269, 16325, 7199, 26143, 31256, 47140, 54259, 26434, 20958, 56583, 16757, 48809, 84, 16472, 12045, 53439, 34860, 25605, 24571, 65459, 11039, 2898, 36143, 5282, 36508, 65254, 49160, 15296, 48721, 22303, 64902, 17215, 25135, 33593, 30141, 36810, 1], 27771, 8132, true⟩

private def coeffs492 : List (Nat × Nat) := [(64665, 16094), (40266, 30536), (16700, 56065), (42744, 8582), (57328, 30074), (6646, 13084), (61389, 59941), (7809, 51892), (20634, 29011), (16020, 62559), (46431, 14400), (12105, 55627), (5742, 17663), (13933, 46426), (51934, 11378), (57531, 9375)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check508 : runBatch bits 491 state492 coeffs492 = state508 := by
  decide +kernel

private theorem interval508 : CertSound bits 507 state508 ∧
    ∀ n, 492 ≤ n → n ≤ 508 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 491 state492 coeffs492).valid = true := by rw [check508]; rfl
  have hs := runBatch_sound 491 state492 coeffs492 interval492.1 hv
  rwa [check508] at hs

set_option maxRecDepth 30000 in
private def state512 : CertState :=
  ⟨[14178, 1911, 17887, 43184, 58600, 43119, 1098, 62754, 59796, 55723, 21888, 8629, 56303, 33310, 11405, 7050, 40902, 30422, 8107, 52450, 41261, 10790, 41816, 17660, 2835, 43445, 19854, 56329, 24631, 52704, 24953, 3615, 52569, 48252, 8469, 1029, 42137, 51899, 3158, 9104, 1682, 44365, 22987, 1695, 53809, 15444, 53220, 11939, 28767, 31627, 21863, 57075, 139, 4600, 27008, 62670, 42802, 31050, 58328, 64902, 16621, 54173, 49025, 5770, 9043, 1390, 17752, 38190, 57341, 43060, 33211, 58237, 51205, 57534, 16435, 40437, 28290, 39339, 48437, 9101, 15047, 29671, 34744, 46375, 38491, 65480, 45722, 20601, 29, 13537, 57952, 9994, 16232, 26638, 39310, 24831, 28243, 61556, 41599, 39476, 57704, 32620, 55270, 14002, 42887, 30324, 60860, 10852, 56552, 48379, 47217, 4194, 63489, 3973, 23255, 46923, 57974, 64381, 24843, 44030, 4139, 31795, 49252, 55803, 40200, 4355, 10174, 47234, 48488, 61531, 29300, 10621, 1069, 9390, 5602, 40326, 3129, 38190, 19818, 15129, 52064, 36776, 35442, 46200, 41406, 3228, 62674, 23580, 20818, 55082, 19759, 61228, 20551, 53999, 32291, 37179, 2388, 58330, 64430, 50290, 3034, 14883, 44634, 2285, 32211, 20756, 40291, 38124, 61887, 1499, 55318, 38243, 5512, 54544, 20939, 25266, 27416, 36889, 17984, 60373, 50967, 47612, 33294, 29168, 45639, 53086, 22610, 24872, 5314, 6295, 31772, 9270, 31345, 10405, 30296, 19380, 61285, 52995, 17103, 26295, 64869, 42541, 35670, 27536, 3752, 48402, 2871, 13958, 53356, 34947, 44996, 15984, 36303, 4832, 16902, 36225, 27161, 64523, 6605, 30157, 62836, 64984, 42997, 11955, 64958, 18371, 27849, 62073, 14780, 13515, 46719, 37745, 21331, 51141, 28955, 6741, 8323, 57489, 43411, 61941, 33802, 30163, 43894, 50477, 607, 29957, 23027, 31767, 7627, 40683, 50182, 4609, 28301, 45778, 17837, 62012, 41044, 37783, 8524, 16979, 17229, 45131, 30417, 60453, 18818, 26496, 28537, 16695, 50844, 51388, 57774, 5205, 11472, 37237, 57864, 50999, 37440, 45048, 23313, 12033, 49908, 42955, 26284, 62975, 54293, 17800, 23231, 60653, 13229, 17172, 32857, 28493, 24201, 4602, 64739, 61294, 38015, 39395, 63121, 58924, 23359, 30042, 46505, 50096, 1995, 16133, 62512, 26549, 41528, 17445, 16670, 31526, 15862, 15919, 64547, 62882, 33213, 53894, 54675, 29984, 17649, 24392, 41207, 38712, 25698, 60049, 61240, 12692, 10301, 33108, 21189, 36099, 14157, 57534, 45454, 8180, 3746, 8246, 1997, 27332, 42993, 11476, 30531, 6291, 42205, 63762, 32086, 21862, 60211, 47565, 4653, 46805, 17571, 5282, 40974, 18375, 40267, 16199, 32211, 3008, 42365, 30153, 39173, 11638, 16112, 47555, 62499, 33944, 7966, 21228, 64379, 2223, 34546, 16528, 46391, 7018, 28677, 8899, 1679, 4171, 32268, 23971, 53703, 39244, 55907, 1654, 35044, 4253, 53370, 51465, 26749, 35373, 48426, 10166, 43329, 5712, 61394, 45729, 56125, 48920, 25359, 52397, 529, 26679, 32657, 1551, 48555, 44498, 53568, 30766, 7899, 26182, 51622, 29293, 49321, 56425, 35801, 15305, 62405, 47988, 47613, 30726, 30635, 51110, 663, 41921, 60039, 14680, 64105, 28896, 59093, 31371, 15791, 57025, 47884, 11335, 4185, 51471, 23689, 47169, 50894, 51562, 38417, 42204, 39964, 40564, 24187, 10180, 5851, 7781, 20601, 20417, 45420, 63526, 6824, 20431, 8071, 37926, 54100, 36320, 19138, 45388, 60838, 39947, 37908, 27904, 43842, 32573, 14569, 33230, 8659, 10223, 61448, 1616, 9220, 59019, 25890, 5116, 35103, 61730, 48343, 53259, 18529, 59165, 24484, 39481, 35022, 16574, 57617, 12209, 1484, 3290, 58130, 51591, 31633, 24266, 46288, 11372, 31095, 11395, 31706, 34953, 16150, 21221, 49426, 46481, 59217, 38916, 28363, 42832, 20630, 1],
   [8697, 62396, 25706, 49879, 29493, 11692, 39570, 45340, 34834, 5102, 11263, 2734, 43609, 55011, 27179, 60289, 14, 44779, 38892, 30574, 12235, 29523, 25912, 778, 26533, 3122, 50414, 60081, 23830, 49629, 26090, 41071, 16020, 32376, 2839, 1496, 1133, 34928, 64910, 18389, 37883, 28646, 60337, 20467, 39225, 10050, 62672, 31273, 48001, 50352, 19433, 19611, 56993, 57888, 41040, 59526, 62330, 2717, 56109, 47201, 12586, 48991, 18279, 63539, 37065, 55823, 59828, 9583, 24610, 46068, 53382, 7571, 15207, 47049, 55378, 57621, 46099, 45691, 11581, 3438, 30140, 35594, 45711, 33003, 62129, 26554, 50134, 26339, 43980, 56139, 5867, 52386, 39415, 9274, 64337, 24782, 12215, 8944, 43293, 33541, 5873, 43384, 2894, 50002, 39515, 36454, 40293, 13964, 41150, 61929, 44252, 676, 19574, 44799, 2690, 26093, 13469, 34407, 8526, 57187, 7694, 30723, 11357, 62215, 59249, 64046, 19761, 6256, 59977, 19793, 53452, 49802, 24664, 33935, 53793, 42837, 22524, 17188, 42247, 55119, 62168, 21388, 32982, 33305, 39287, 60881, 3383, 54337, 15735, 57803, 27318, 18693, 64714, 5897, 4150, 48797, 45309, 25099, 10637, 8921, 46229, 9322, 3880, 39964, 35502, 4619, 32701, 23443, 24236, 62877, 5506, 34885, 17740, 16795, 30726, 8013, 45800, 2365, 5378, 63928, 50000, 32163, 29992, 29049, 48596, 27145, 61327, 37966, 7018, 53804, 60111, 59444, 20316, 28628, 22546, 59471, 4324, 64898, 19352, 45721, 30475, 10681, 58246, 39824, 62968, 64676, 19386, 9002, 65431, 13702, 4157, 60796, 51637, 10065, 50395, 48760, 45675, 44917, 25636, 55717, 1020, 879, 6601, 34508, 53980, 17000, 3496, 57014, 41093, 11779, 3828, 62867, 32350, 46883, 59171, 61599, 20184, 9560, 55921, 15269, 38439, 2944, 47275, 65152, 14699, 3783, 6357, 27676, 19237, 4807, 31014, 32508, 6775, 59877, 49874, 52237, 28648, 25960, 1279, 31668, 39471, 7271, 22746, 59582, 58335, 8108, 4876, 9941, 17005, 19871, 2570, 20160, 29571, 39068, 51606, 21313, 55767, 44131, 20558, 131, 54820, 4270, 50032, 53292, 61262, 44474, 39560, 22334, 23287, 41332, 13840, 32476, 24004, 19209, 4425, 42613, 32830, 16705, 48651, 38634, 45486, 9793, 22608, 14855, 14257, 11380, 62570, 10158, 52056, 42163, 54468, 26134, 43372, 40303, 31492, 27304, 11405, 17706, 6120, 32885, 40941, 55598, 6903, 41848, 9629, 4180, 6237, 34564, 621, 6523, 37411, 19586, 29161, 44101, 21642, 836, 43778, 26726, 32265, 47728, 48198, 46274, 40387, 5412, 36107, 28833, 20626, 13245, 27820, 31920, 43723, 50374, 50375, 13679, 33816, 738, 22112, 63762, 3358, 1762, 44834, 28088, 48030, 63629, 24408, 49889, 13538, 3672, 62292, 35407, 46175, 57171, 26800, 12324, 4368, 34927, 7796, 33166, 3457, 36301, 51353, 22176, 23435, 34557, 51869, 29396, 37668, 21755, 48091, 65262, 13009, 13308, 37843, 47217, 871, 13150, 37240, 27764, 6801, 57074, 39002, 29, 31706, 24995, 39104, 54379, 7506, 15449, 48998, 48403, 50727, 6532, 3162, 16962, 33304, 51830, 508, 11063, 13282, 53088, 5056, 12826, 41757, 2388, 11352, 18309, 41966, 55068, 19450, 30870, 21275, 45794, 58868, 2065, 37545, 5456, 11939, 13611, 29952, 25727, 62261, 21577, 62778, 61117, 20545, 24860, 61925, 31971, 60292, 59204, 6524, 33519, 64110, 62568, 34845, 339, 23214, 28328, 6750, 34450, 2203, 12545, 56992, 64775, 49878, 37563, 5793, 16915, 12932, 7858, 34791, 60492, 13378, 40247, 41798, 2089, 49527, 16608, 53800, 58273, 45530, 17138, 32253, 22006, 40359, 44385, 39928, 30964, 35009, 58549, 62988, 53685, 54363, 39314, 48866, 41760, 353, 14290, 35730, 15452, 26288, 11956, 29138, 53700, 29439, 12884, 30537, 17591, 11279, 5486, 30326, 23431, 1], 51788, 4292, true⟩

private def coeffs508 : List (Nat × Nat) := [(22196, 55722), (32785, 48401), (26720, 14410), (62720, 7614)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem check512 : runBatch bits 507 state508 coeffs508 = state512 := by
  decide +kernel

private theorem interval512 : CertSound bits 511 state512 ∧
    ∀ n, 508 ≤ n → n ≤ 512 → (hankel (sampled bits) n).det ≠ 0 := by
  have hv : (runBatch bits 507 state508 coeffs508).valid = true := by rw [check512]; rfl
  have hs := runBatch_sound 507 state508 coeffs508 interval508.1 hv
  rwa [check512] at hs

private theorem finiteDet {n : ℕ} (hlo : 12 ≤ n) (hhi : n ≤ 512) :
    (hankel (sampled bits) n).det ≠ 0 := by
  by_cases h : n ≤ 28
  · exact interval28.2 n (by omega) h
  by_cases h : n ≤ 44
  · exact interval44.2 n (by omega) h
  by_cases h : n ≤ 60
  · exact interval60.2 n (by omega) h
  by_cases h : n ≤ 76
  · exact interval76.2 n (by omega) h
  by_cases h : n ≤ 92
  · exact interval92.2 n (by omega) h
  by_cases h : n ≤ 108
  · exact interval108.2 n (by omega) h
  by_cases h : n ≤ 124
  · exact interval124.2 n (by omega) h
  by_cases h : n ≤ 140
  · exact interval140.2 n (by omega) h
  by_cases h : n ≤ 156
  · exact interval156.2 n (by omega) h
  by_cases h : n ≤ 172
  · exact interval172.2 n (by omega) h
  by_cases h : n ≤ 188
  · exact interval188.2 n (by omega) h
  by_cases h : n ≤ 204
  · exact interval204.2 n (by omega) h
  by_cases h : n ≤ 220
  · exact interval220.2 n (by omega) h
  by_cases h : n ≤ 236
  · exact interval236.2 n (by omega) h
  by_cases h : n ≤ 252
  · exact interval252.2 n (by omega) h
  by_cases h : n ≤ 268
  · exact interval268.2 n (by omega) h
  by_cases h : n ≤ 284
  · exact interval284.2 n (by omega) h
  by_cases h : n ≤ 300
  · exact interval300.2 n (by omega) h
  by_cases h : n ≤ 316
  · exact interval316.2 n (by omega) h
  by_cases h : n ≤ 332
  · exact interval332.2 n (by omega) h
  by_cases h : n ≤ 348
  · exact interval348.2 n (by omega) h
  by_cases h : n ≤ 364
  · exact interval364.2 n (by omega) h
  by_cases h : n ≤ 380
  · exact interval380.2 n (by omega) h
  by_cases h : n ≤ 396
  · exact interval396.2 n (by omega) h
  by_cases h : n ≤ 412
  · exact interval412.2 n (by omega) h
  by_cases h : n ≤ 428
  · exact interval428.2 n (by omega) h
  by_cases h : n ≤ 444
  · exact interval444.2 n (by omega) h
  by_cases h : n ≤ 460
  · exact interval460.2 n (by omega) h
  by_cases h : n ≤ 476
  · exact interval476.2 n (by omega) h
  by_cases h : n ≤ 492
  · exact interval492.2 n (by omega) h
  by_cases h : n ≤ 508
  · exact interval508.2 n (by omega) h
  exact interval512.2 n (by omega) hhi

end PrimeHankel

namespace PrimeHankel

open Matrix OeisA69191

private def primeEntry {R : Type*} [Zero R] [One R] (k : ℕ) : R :=
  if Nat.Prime (2*k+3) then 1 else 0

private theorem map_primeEntry {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (m : ℕ) :
    (hankel (primeEntry (R:=R)) m).map f = hankel (primeEntry (R:=S)) m := by
  ext i j
  simp only [Matrix.map_apply,hankel,primeEntry]
  split <;> simp

private theorem nonsing_int_of_sample {m bound : ℕ} {samples : List Bool}
    (hb : 2*m ≤ bound)
    (hs : ∀ k < bound, sampled samples k = primeEntry (R:=F) k)
    (hn : (hankel (sampled samples) m).det ≠ 0) : (hankel (primeEntry (R:=ℤ)) m).det ≠ 0 := by
  intro hz
  have hm : hankel (sampled samples) m = hankel (primeEntry (R:=F)) m := by
    ext i j
    exact hs (i.val+j.val) (by omega)
  apply hn
  rw [hm, ← map_primeEntry (Int.castRingHom F)]
  change ((hankel (primeEntry (R:=ℤ)) m).map (fun z : ℤ => (z : F))).det = 0
  rw [← Int.cast_det, hz, Int.cast_zero]

private theorem nonsing_real_of_int {m : ℕ} (h : (hankel (primeEntry (R:=ℤ)) m).det ≠ 0) :
    (hankel (primeEntry (R:=ℝ)) m).det ≠ 0 := by
  rw [← map_primeEntry (Int.castRingHom ℝ)]
  change ((hankel (primeEntry (R:=ℤ)) m).map (fun z : ℤ => (z : ℝ))).det ≠ 0
  rw [← Int.cast_det]
  intro hz
  apply h
  exact_mod_cast hz

private def odds (n : ℕ) : Fin (n/2) ↪ Fin n :=
  ⟨fun i => ⟨2*i.val+1,by omega⟩, fun i j h => Fin.ext (by
    have he : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val h
    omega)⟩

private theorem odds_parity {n : ℕ} (i : Fin (n/2)) : ((odds n) i).val%2 = 1 := by
  change (2*i.val+1)%2 = 1
  omega

private theorem odds_surj {n : ℕ} {x : Fin n} (hx : x.val%2 = 1) :
    ∃ j : Fin (n/2), odds n j = x := by
  refine ⟨⟨x.val/2,by omega⟩, Fin.ext ?_⟩
  change 2*(x.val/2)+1 = x.val
  omega

private theorem crossblock_of_hankel {n : ℕ} (hn : 24 ≤ n)
    (hdet : (hankel (primeEntry (R:=ℝ)) (n/2)).det ≠ 0)
    (v : Fin n → ℝ) (hv : ∀ i : Fin n, i.val%2 = 0 → v i = 0)
    (hm : ∀ i : Fin n, i.val%2 = 0 →
      ((primeMatrix ℝ n - Matrix.single (⟨0,by omega⟩ : Fin n) ⟨0,by omega⟩ 1) *ᵥ v) i = 0) :
    v = 0 := by
  classical
  let k : Fin n := ⟨0,by omega⟩
  let B := primeMatrix ℝ n - Matrix.single k k 1
  let w (j : Fin (n/2)) := v (odds n j)
  have hw : hankel (primeEntry (R:=ℝ)) (n/2) *ᵥ w = 0 := by
    ext i
    let row : Fin n := ⟨2*i.val,by omega⟩
    have hrow : row.val % 2 = 0 := by
      change (2*i.val)%2 = 0
      omega
    have hs : ∑ x : Fin n, B row x * v x = 0 := by
      simpa only [Matrix.mulVec,dotProduct,B,k] using hm row hrow
    have hsum : ∑ x ∈ (Finset.univ : Finset (Fin (n/2))).map (odds n), B row x * v x = 0 := by
      rw [← hs]
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      have hEven : x.val%2 = 0 := by
        by_contra! hne
        obtain ⟨y, hy⟩ := odds_surj (x:=x) (by omega)
        exact hx (Finset.mem_map.mpr ⟨y,Finset.mem_univ _,hy⟩)
      rw [hv x hEven, mul_zero]
    simp only [Finset.sum_map] at hsum
    change ∑ j : Fin (n/2), primeEntry (R:=ℝ) (i.val+j.val)*w j = 0
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro j _
    have hne : k ≠ odds n j := by
      intro h
      have := congrArg Fin.val h
      change 0 = 2*j.val+1 at this
      omega
    have hidx : row.val+(odds n j).val+2 = 2*(i.val+j.val)+3 := by
      change 2*i.val+(2*j.val+1)+2 = _
      omega
    simp [w,B,Matrix.single_apply_of_col_ne _ _ hne,primeMatrix,primeEntry,hidx]
  have hwzero : w = 0 := (Matrix.mulVec_injective_of_det_ne_zero hdet) (by simpa using hw)
  funext x
  by_cases hx : x.val%2 = 0
  · exact hv x hx
  obtain ⟨j,rfl⟩ := odds_surj (x:=x) (by omega)
  exact congrFun hwzero j

end PrimeHankel

namespace OMA.R_OeisA69191_conjecture_2_R2_H2_R1

open PrimeHankel

/-- There are nonsingular leading Hankel matrices of arbitrarily large order. -/
theorem unbounded_integral_hankel_orders (B : ℕ) :
    ∃ m > B, (hankel (primeEntry (R:=ℤ)) m).det ≠ 0 := by
  obtain ⟨m,hm,hdet⟩ := prime_hankel_unbounded (primeEntry (R:=ℚ)) (fun _ => rfl) B
  refine ⟨m,hm,?_⟩
  intro hz
  apply hdet
  rw [← map_primeEntry (Int.castRingHom ℚ)]
  change ((hankel (primeEntry (R:=ℤ)) m).map (fun z : ℤ => (z : ℚ))).det = 0
  rw [← Int.cast_det,hz,Int.cast_zero]

def H1 : Prop := ∀ m : ℕ, 512 < m → Even m →
  (hankel (primeEntry (R:=ℤ)) m).det = 0 → (hankel (primeEntry (R:=ℤ)) (m+1)).det = 0

def H2 : Prop := ∀ m : ℕ, 512 < m → Odd m →
  (hankel (primeEntry (R:=ℤ)) m).det = 0 → (hankel (primeEntry (R:=ℤ)) (m+1)).det = 0

theorem main : H1 → H2 → OMA.R_OeisA69191_conjecture_2_R2.H2 := by
  intro he ho n hn
  have hdet : (hankel (primeEntry (R:=ℤ)) (n/2)).det ≠ 0 := by
    by_cases hf : n/2 ≤ 512
    · apply nonsing_int_of_sample (samples:=bits) (bound:=1026) (by omega)
      · intro j hj; exact sample_get hj
      · exact finiteDet (by omega) hf
    · by_contra! hz
      have hlarge : 512 < n/2 := Nat.lt_of_not_ge hf
      have hzeros : ∀ d : ℕ, (hankel (primeEntry (R:=ℤ)) (n/2+d)).det = 0 := by
        intro d
        induction d with
        | zero => simpa only [Nat.add_zero] using hz
        | succ d ih =>
          have hl : 512 < n/2+d := hlarge.trans_le (Nat.le_add_right _ _)
          rcases Nat.even_or_odd (n/2+d) with h | h
          · exact he _ hl h ih
          · exact ho _ hl h ih
      obtain ⟨j,hj,hdet⟩ := unbounded_integral_hankel_orders (n/2)
      have hzero := hzeros (j-n/2)
      have hjEq : n/2+(j-n/2)=j := by omega
      rw [hjEq] at hzero
      exact hdet hzero
  exact crossblock_of_hankel hn (nonsing_real_of_int hdet)

end OMA.R_OeisA69191_conjecture_2_R2_H2_R1
