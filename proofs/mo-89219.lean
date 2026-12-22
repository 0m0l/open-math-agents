import OMAStatements.S_mo_89219
import Mathlib

/-!
# Proof of mo-89219: Strictly decreasing increments for iterated minimax integrals

Assembled from:
- Reduction 
eductions/mo-89219.R1.lean (credit: @Oceanswave)
- proofs/mo-89219.R1.H2.lean (credit: @Oceanswave)
- proofs/mo-89219.R1.H3.lean (credit: @Oceanswave)
- PR #186922 (proofs/mo-89219.R1.H1.lean, credit: @AlexxRussell, Apache-2.0)

Source: https://mathoverflow.net/questions/89219
-/

-- === Reduction R1 ===
/-!
# Exact moment and coefficient tests for iterated minimax integrals

For the decreasing half-step h(x)=(1-x)^c, the moments of its iterates
obey an integer binomial transform starting from 1/(k+1). Dynamic programming
evaluates every needed rational moment exactly. The alternate integer-polynomial
description clears the monomial integration denominators and permits modular
certificates excluding equality. The binary case has a direct proof by concavity of an iterate on a fixed
interval. The remaining weak order inequality concerns branching factors
of at least four. For each such arity, a fixed system of real polynomial
inequalities suffices for every depth. Exact interval arithmetic certifies
the ternary case. The arithmetic nonvanishing test applies at every arity.
-/

namespace OMA.R_mo_89219_R1
open Polynomial OMA.S_mo_89219

/-- For branching factor k+1 at least four, either exhibit the three interval
bounds below or prove weak concavity of the rational binomial moments. -/
def H1 : Prop := ∀ (k : ℕ), 3 ≤ k → (let c := k+1
    let U := fun z : ℝ => 1-(1-z^c)^c
    let S := fun w z : ℝ => (c:ℝ)*w^k*((U (U z))^c-2*(U z)^c+z^c) - (U (U z)-2*U z+z)
    ∃ r a b t γ β : ℝ, 0<r ∧ r^c=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc r t, 0 ≤ S w z) ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc a b, γ ≤ S w z) ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc t 1, -β ≤ S w z) ∧
      β*(1-U^[3] t) < γ*(U^[3] b-U^[3] a)) ∨
  (let c := k+1
  ∀ M : ℕ → ℕ → ℚ,
  (∀ k, M 0 k = 1 / ((k:ℚ)+1)) →
  (∀ m k, M (m+1) k = ∑ j ∈ Finset.range (c*k+1),
    (-1:ℚ)^j * (Nat.choose (c*k) j : ℚ) * M m j) →
  ∀ n : ℕ, 1 ≤ n → 0 ≤ 2*M (2*(n+1)) 1-M (2*n) 1-M (2*(n+2)) 1)

/-- The cleared integer numerator of the central difference never vanishes. -/
def H2 : Prop := ∀ c n : ℕ, 2 ≤ c → 1 ≤ n →
  let T := fun p : Polynomial ℤ => (1-(1-p)^c)^c
  let P := T^[n+1] X + T^[n+1] X - T^[n] X - T^[n+2] X
  let S := Finset.range (P.natDegree+1)
  (∑ j ∈ S, P.coeff j * ∏ i ∈ S.erase j, ((i:ℤ)+1)) ≠ 0

/-- Binary and ternary branching satisfy strict concavity at every positive
depth. The same conclusion holds at any arity admitting three interval
bounds for the polynomial score and a length comparison at depth three. -/
def H3 : Prop := ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → (k≤2 ∨ (let c := k+1
    let U := fun z : ℝ => 1-(1-z^c)^c
    let S := fun w z : ℝ => (c:ℝ)*w^k*((U (U z))^c-2*(U z)^c+z^c) - (U (U z)-2*U z+z)
    ∃ r a b t γ β : ℝ, 0<r ∧ r^c=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc r t, 0 ≤ S w z) ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc a b, γ ≤ S w z) ∧
      (∀ w ∈ Set.Icc r 1, ∀ z ∈ Set.Icc t 1, -β ≤ S w z) ∧
      β*(1-U^[3] t) < γ*(U^[3] b-U^[3] a))) →
  integralValue (k+1) (n+2)-integralValue (k+1) (n+1) <
    integralValue (k+1) (n+1)-integralValue (k+1) n

theorem prime_witness (P : Polynomial ℤ) (p j : ℕ) [Fact p.Prime]
    (hj : j ∈ (Finset.range (P.natDegree+1))) (hz : (j:ZMod p)+1=0)
    (hn : ∀ i ∈ ((Finset.range (P.natDegree+1))).erase j, (i:ZMod p)+1 ≠ 0) (hc : (P.coeff j : ZMod p) ≠ 0) :
    (∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * ∏ i ∈ (Finset.range (P.natDegree+1)).erase j, ((i:ℤ)+1)) ≠ 0 := by
  intro he
  have h := congrArg (Int.castRingHom (ZMod p)) he
  simp only [map_sum,map_mul,map_prod,map_add,map_one,map_natCast,map_zero] at h
  rw [Finset.sum_eq_single_of_mem j hj] at h
  · exact (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr hn)) h
  · intro i hi hij
    have hj' : j ∈ ((Finset.range (P.natDegree+1))).erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩
    rw [Finset.prod_eq_zero (f := fun k : ℕ => (k:ZMod p)+1) hj' hz,mul_zero]

-- The arithmetic reduction also supplies two strict bounds for the binary tree.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem comparison_and_binary_bounds :
    (H1 → H2 → H3 → type_of% @OMA.S_mo_89219.main) ∧
    (1:ℝ)/130 < 2*integralValue 2 2 - integralValue 2 1 - integralValue 2 3 ∧
    (1:ℝ)/151 < 2*integralValue 2 3 - integralValue 2 2 - integralValue 2 4 := by
  let moment (c m : ℕ) : ℕ → ℚ := Nat.rec
    (fun k : ℕ => 1 / ((k:ℚ)+1))
    (fun _ prev k => ∑ j ∈ Finset.range (c*k+1),
      (-1:ℚ)^j * (Nat.choose (c*k) j : ℚ) * prev j) m

  let halfStep (c : ℕ) (x : ℝ) := (1-x)^c

  have half_cont (c m : ℕ) : Continuous ((halfStep c)^[m]) := by
    apply Continuous.iterate
    unfold halfStep
    fun_prop

  have binomial_sub (y : ℝ) (d : ℕ) : (1-y)^d =
      ∑ j ∈ Finset.range (d+1), ((-1:ℝ)^j * (d.choose j:ℝ)) * y^j := by
    rw [show 1-y = -y+1 by ring, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [← neg_one_mul y, mul_pow]
    simp only [one_pow, mul_one]
    ring

  have moment_eq (c m k : ℕ) : (Rat.cast (moment c m k) : ℝ) =
      ∫ x in (0:ℝ)..1, (((halfStep c)^[m]) x)^k := by
    induction m generalizing k with
    | zero =>
      simp [moment,integral_pow]
    | succ m ih =>
      change ((∑ j ∈ Finset.range (c*k+1), (-1:ℚ)^j * (Nat.choose (c*k) j:ℚ) * moment c m j : ℚ):ℝ) = _
      push_cast
      have expand (x : ℝ) : ((halfStep c)^[m+1] x)^k =
          ∑ j ∈ Finset.range (c*k+1), ((-1:ℝ)^j * ((c*k).choose j:ℝ)) * ((halfStep c)^[m] x)^j := by
        rw [Function.iterate_succ_apply']
        change ((1-(halfStep c)^[m] x)^c)^k = _
        rw [← pow_mul,binomial_sub]
      simp_rw [expand]
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [intervalIntegral.integral_const_mul,← ih]
      · intro j _
        exact (((half_cont c m).pow j).const_mul _).intervalIntegrable _ _

  have minimax_eq (c n : ℕ) : integralValue c n = (Rat.cast (moment c (2*n) 1) : ℝ) := by
    rw [moment_eq,integralValue,distribution,Function.iterate_mul]
    simp only [pow_one]
    rfl
  let row (c d : ℕ) : ℕ → Array ℚ := Nat.rec
    (fun k => Array.ofFn (fun j : Fin (k+1) => 1 / ((j.val:ℚ)+1)))
    (fun _ rows k =>
      let prev := rows (c*k)
      Array.ofFn (fun j : Fin (k+1) => ∑ i ∈ Finset.range (c*j.val+1),
        (-1:ℚ)^i * (((c*j.val).descFactorial i / i.factorial : ℕ):ℚ) * prev[i]!)) d

  have lookup_row (c d k j : ℕ) (hj : j ≤ k) : (row c d k)[j]! = moment c d j := by
    induction d generalizing k j with
    | zero => simp [row,moment,show j < k+1 by omega]
    | succ d ih =>
      simp [row,show j < k+1 by omega,moment,-one_div]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ c*j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      change (-1:ℚ)^i * (((c*j).descFactorial i / i.factorial : ℕ):ℚ) * (row c d (c*k))[i]! =
        (-1:ℚ)^i * ((c*j).choose i : ℚ) * moment c d i
      rw [ih _ _ (hi'.trans (Nat.mul_le_mul_left c hj)),Nat.choose_eq_descFactorial_div_factorial]

  let gap (c n : ℕ) : ℚ :=
    2 * (row c (2*(n+1)) 1)[1]! - (row c (2*n) 1)[1]! - (row c (2*(n+2)) 1)[1]!

  have gap_eq (c n : ℕ) : (Rat.cast (gap c n) : ℝ) =
      2 * OMA.S_mo_89219.integralValue c (n+1) - OMA.S_mo_89219.integralValue c n -
      OMA.S_mo_89219.integralValue c (n+2) := by
    simp [gap,lookup_row,minimax_eq]
  let iterPoly (c n : ℕ) := (fun p : Polynomial ℤ => (1-(1-p)^c)^c)^[n] X
  let diffPoly (c n : ℕ) : Polynomial ℤ :=
    iterPoly c (n+1) + iterPoly c (n+1) - iterPoly c n - iterPoly c (n+2)

  have eval_iter (c n : ℕ) (x : ℝ) : (iterPoly c n).eval₂ (Int.castRingHom ℝ) x =
      distribution c n x := by
    induction n with
    | zero => simp [iterPoly,distribution]
    | succ n ih =>
      rw [show iterPoly c (n+1) = (1-(1-iterPoly c n)^c)^c by apply Function.iterate_succ_apply']
      simp only [Polynomial.eval₂_pow,Polynomial.eval₂_sub,Polynomial.eval₂_one,ih,
        distribution,Function.iterate_succ_apply']

  let indices (P : Polynomial ℤ) := Finset.range (P.natDegree+1)

  let numerator (P : Polynomial ℤ) : ℤ :=
    ∑ j ∈ indices P, P.coeff j * ∏ i ∈ (indices P).erase j, ((i:ℤ)+1)
  let denominator (P : Polynomial ℤ) : ℤ :=
    ∏ i ∈ indices P, ((i:ℤ)+1)

  have denominator_pos (P : Polynomial ℤ) : 0 < denominator P :=
    Finset.prod_pos (fun _ _ => by positivity)

  have integral_numerator (P : Polynomial ℤ) :
      (∫ x in (0:ℝ)..1, P.eval₂ (Int.castRingHom ℝ) x) * (denominator P : ℝ) =
        (numerator P : ℝ) := by
    simp_rw [Polynomial.eval₂_eq_sum_range]
    rw [intervalIntegral.integral_finsetSum]
    · unfold numerator
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul,integral_pow]
      have prod_eq := Finset.mul_prod_erase (indices P) (fun i => (i:ℤ)+1) (a := j) hj
      change _ * ((∏ i ∈ indices P, ((i:ℤ)+1) : ℤ) : ℝ) = _
      rw [← prod_eq]
      push_cast
      simp only [one_pow,zero_pow (Nat.succ_ne_zero j),sub_zero ]
      field_simp
      rfl
    · intro j _
      exact ((continuous_id.pow j).const_mul _).intervalIntegrable _ _

  have integrated_diff (c n : ℕ) :
      (∫ x in (0:ℝ)..1, (diffPoly c n).eval₂ (Int.castRingHom ℝ) x) =
      2*integralValue c (n+1)-integralValue c n-integralValue c (n+2) := by
    have hi (k : ℕ) : Continuous (distribution c k) := by
      apply Continuous.iterate
      fun_prop
    simp only [diffPoly,Polynomial.eval₂_sub,Polynomial.eval₂_add,eval_iter,integralValue]
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,intervalIntegral.integral_add]
    · ring
    all_goals apply Continuous.intervalIntegrable
    all_goals first | exact hi _ | exact (hi _).add (hi _) | exact ((hi _).add (hi _)).sub (hi _)


  constructor
  · intro hweak hneq binary c n hc hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
    by_cases small : k≤2
    · exact binary k n (by omega) hn (Or.inl small)
    rcases hweak k (by omega) with cert|weak
    · exact binary k n (by omega) hn (Or.inr cert)
    have hq := weak (moment (k+1)) (fun _ => rfl) (fun _ _ => rfl) n hn
    have hgr : 0 ≤ gap (k+1) n := by simpa [gap,lookup_row] using hq
    have hgap : 0 ≤ (Rat.cast (gap (k+1) n) : ℝ) := by exact_mod_cast hgr
    rw [gap_eq] at hgap
    have hnu := integral_numerator (diffPoly (k+1) n)
    rw [integrated_diff] at hnu
    have hstrict : 2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) ≠ 0 := by
      intro he
      rw [he,zero_mul] at hnu
      have h0 : numerator (diffPoly (k+1) n) = 0 := by exact_mod_cast hnu.symm
      apply hneq (k+1) n hc hn
      simpa only [numerator,indices,diffPoly,iterPoly] using h0
    have hp := lt_of_le_of_ne hgap (Ne.symm hstrict)
    linarith
  · constructor
    · rw [← gap_eq 2 1]
      have bound : (1:ℚ)/130 < gap 2 1 := by
        dsimp only [gap,row]
        decide +kernel
      have cast_bound : (((1:ℚ)/130 : ℚ):ℝ) < (Rat.cast (gap 2 1) : ℝ) := by exact_mod_cast bound
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using cast_bound
    · rw [← gap_eq 2 2]
      have bound : (1:ℚ)/151 < gap 2 2 := by
        dsimp only [gap,row]
        decide +kernel
      have cast_bound : (((1:ℚ)/151 : ℚ):ℝ) < (Rat.cast (gap 2 2) : ℝ) := by exact_mod_cast bound
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using cast_bound

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_89219.main := comparison_and_binary_bounds.1

end OMA.R_mo_89219_R1

-- === H1 (from PR #186922 by @AlexxRussell) ===
namespace H1_Part
/-!
# Interval bounds at every minimax branching factor

The rational interval certificates cover branching factors 4 through 83.
For larger branching factors, a cut near the interior fixed point yields a
positive score on an interval and a geometric bound on the remaining tail.

The iterate, derivative, and interval hypotheses below are from @Oceanswave's
merged H3 proof, `proofs/mo-89219.R1.H3.lean`.
https://github.com/lefttosolve2/open-math-agents/blob/f9bb78b92c4f2e6d546ec9475d62a92d1e950f75/proofs/mo-89219.R1.H3.lean
Source problem: https://mathoverflow.net/questions/89219
-/

namespace MinimaxArity
open Set

noncomputable def U (k : ℕ) (z : ℝ) := 1-(1-z^(k+1))^(k+1)
noncomputable def B (k n : ℕ) := (U k)^[n]
noncomputable def v (k : ℕ) (z : ℝ) := (k+1:ℕ)*z^k
noncomputable def speed (k : ℕ) (z : ℝ) := ((k+1:ℕ):ℝ)^2*(z*(1-z^(k+1)))^k

theorem pow_deriv (k : ℕ) (z : ℝ) : HasDerivAt (fun y : ℝ => y^(k+1)) (v k z) z := by
  convert (hasDerivAt_id z).pow (k+1) using 1 <;> first | rfl | simp [v]
theorem U_deriv (k : ℕ) (z : ℝ) : HasDerivAt (U k) (speed k z) z := by
  have h := (hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_const z (1:ℝ)).sub (pow_deriv k z)).pow (k+1))
  convert h using 1 <;> try rfl
  simp [speed,v,mul_pow]
  ring
theorem U_cont (k : ℕ) : Continuous (U k) := by unfold U; fun_prop
theorem U_step (k n : ℕ) (z : ℝ) : B k (n+1) z=U k (B k n z) := Function.iterate_succ_apply' _ _ _

theorem U_r {k : ℕ} {r : ℝ} (hr : r^(k+1)=1-r) : U k r=r := by simp [U,hr]
theorem U_one (k : ℕ) : U k 1=1 := by simp [U]

theorem U_le (k : ℕ) {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤1) : U k x≤U k y := by
  have h : y^(k+1) ≤ 1 := pow_le_one₀ (hx.trans xy) hy
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub_left (pow_le_pow_left₀ hx xy _) 1) _) 1
theorem B_mem (k n : ℕ) {r z : ℝ} (hr₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) :
    B k n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r hr ▸ U_le k hr₀ ih.1 ih.2,U_one k ▸ U_le k (hr₀.trans ih.1) ih.2 le_rfl⟩

noncomputable def score (k : ℕ) (w z : ℝ) :=
    v k w*((U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1)) - (U k (U k z)-2*U k z+z)

theorem speed_dec (k : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    speed k y ≤ speed k x := by
  rcases eq_or_lt_of_le xy with rfl|xy
  · exact le_rfl
  obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z-z^(k+2)) (fun z => 1-v (k+1) z) xy
    (by fun_prop) (fun z _ => (hasDerivAt_id z).sub (pow_deriv (k+1) z))
  have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ r) (k+1)
  have hp := pow_le_pow_left₀ h₀ (hx.trans hs.1.le) (k+1)
  have hcrit : 1 ≤ ((k+1:ℕ)+1:ℝ)*r^(k+1) := by
    rw [hr] at bern ⊢
    push_cast at *
    linarith only [bern]
  have d : 1-v (k+1) s ≤ 0 := by
    change 1-((k+1+1:ℕ):ℝ)*s^(k+1) ≤ 0
    push_cast at *
    linarith only [mul_le_mul_of_nonneg_left hp (show 0≤(k:ℝ)+1+1 by positivity),hcrit]
  have delta := (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp hslope
  have nn := mul_nonpos_of_nonpos_of_nonneg d (sub_nonneg.mpr xy.le)
  have core : y*(1-y^(k+1)) ≤ x*(1-x^(k+1)) := by
    rw [pow_succ y (k+1),pow_succ x (k+1)] at delta
    linarith only [delta,nn]
  have yn := h₀.trans (hx.trans xy.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg yn (sub_nonneg.mpr (pow_le_one₀ yn hy))) core k) (sq_nonneg _)

def HasBands (k : ℕ) : Prop :=
  ∃ r a b t γ β : ℝ, 0<r ∧ r^(k+1)=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc r t, 0 ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc a b, γ ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc t 1, -β ≤ score k w z) ∧
    β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)

end MinimaxArity

namespace MinimaxSmall

open Set MinimaxArity

def C {R : Type*} [Ring R] (c : ℕ) (x : R) : R := 1 - (1 - x^c)^c

def dd {R : Type*} [Semiring R] : ℕ → R → R → R
  | 0, _, _ => 0
  | k+1, x, y => y * dd k x y + x^k

theorem pow_diff {R : Type*} [CommRing R] (c : ℕ) (x y : R) :
    y^c-x^c = (y-x)*dd c x y := by
  induction c with
  | zero => simp [dd]
  | succ c ih =>
    rw [pow_succ, pow_succ, dd]
    linear_combination y * ih

theorem dd_pos (c : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ dd c x y := by
  induction c with
  | zero => exact le_rfl
  | succ c ih => exact add_nonneg (mul_nonneg hy ih) (pow_nonneg hx _)

theorem dd_le (c : ℕ) {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (xx : x ≤ X) (yy : y ≤ Y) :
    dd c x y ≤ dd c X Y := by
  induction c with
  | zero => exact le_rfl
  | succ c ih =>
    exact add_le_add (mul_le_mul yy ih (dd_pos c hx hy) (hy.trans yy)) (pow_le_pow_left₀ hx xx _)

def raw {R : Type*} [Ring R] (c : ℕ) (s z : R) : R :=
  s*((C c (C c z))^c-2*(C c z)^c+z^c)-(C c (C c z)-2*C c z+z)

def factored {R : Type*} [Ring R] (c : ℕ) (s z : R) : R :=
  dd c z (C c z)*dd c (1-(C c z)^c) (1-z^c)*
    (s*dd c (C c z) (C c (C c z))-1)-s*dd c z (C c z)+1

theorem factor_identity (c : ℕ) (s z : ℝ) :
    raw c s z = (C c z-z)*factored c s z := by
  have hv : C c (C c z)-C c z =
      (C c z-z)*dd c z (C c z)*dd c (1-(C c z)^c) (1-z^c) := by
    calc
      _ = (1-z^c)^c-(1-(C c z)^c)^c := by unfold C; ring
      _ = ((1-z^c)-(1-(C c z)^c))*dd c (1-(C c z)^c) (1-z^c) := pow_diff _ _ _
      _ = ((C c z)^c-z^c)*dd c (1-(C c z)^c) (1-z^c) := by ring
      _ = _ := by rw [pow_diff]
  have h := pow_diff c (C c z) (C c (C c z))
  rw [hv] at h
  unfold raw factored
  linear_combination s*h - s*(pow_diff c z (C c z)) - hv

def grid : ℚ := 4294967296

def down (x : ℚ) : ℚ :=
  max 0 (min 1 (((Int.floor (x*grid) : ℤ) : ℚ) / grid))

def up (x : ℚ) : ℚ :=
  min 1 (max 0 (((Int.ceil (x*grid) : ℤ) : ℚ) / grid))

theorem down_bounds (x : ℚ) (hx : x ∈ Icc 0 1) : down x ∈ Icc 0 x := by
  have hp : 0 < grid := by norm_num [grid]
  have hb := (div_le_iff₀ hp).mpr (Int.floor_le (x * grid))
  exact ⟨le_max_left .., max_le hx.1 ((min_le_right ..).trans hb)⟩

theorem up_bounds (x : ℚ) (hx : x ∈ Icc 0 1) : up x ∈ Icc x 1 := by
  have hp : 0 < grid := by norm_num [grid]
  have hb := (le_div_iff₀ hp).mpr (Int.le_ceil (x * grid))
  exact ⟨le_min hx.2 (hb.trans (le_max_right ..)), min_le_left ..⟩

def loU (c : ℕ) (z : ℚ) : ℚ := 1 - up ((1-down (z^c))^c)

def hiU (c : ℕ) (z : ℚ) : ℚ := 1 - down ((1-up (z^c))^c)

theorem pow_mem {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {x : R} (hx : x ∈ Icc 0 1) (c : ℕ) :
    x^c ∈ Icc 0 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩

theorem reflect_mem {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {x : R} (hx : x ∈ Icc 0 1) :
    1-x ∈ Icc 0 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

theorem C_mem (c : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) : C c x ∈ Icc 0 1 :=
  reflect_mem (pow_mem (reflect_mem (pow_mem hx c)) c)

theorem C_le (c : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : C c x ≤ C c y := by
  have h : y^c ≤ 1 := pow_le_one₀ (hx.trans hxy) hy
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub_left (pow_le_pow_left₀ hx hxy _) 1) _) 1

theorem loU_bound (c : ℕ) (l : ℚ) (hl : l ∈ Icc 0 1) : 0 ≤ loU c l ∧ loU c l ≤ C c l := by
  have hd := down_bounds (l^c) (pow_mem hl c)
  have low : down (l^c) ∈ Icc 0 1 := ⟨hd.1,hd.2.trans (pow_mem hl c).2⟩
  have hh := up_bounds ((1-down (l^c))^c) (pow_mem (reflect_mem low) c)
  exact ⟨sub_nonneg.mpr hh.2, sub_le_sub_left
    ((pow_le_pow_left₀ (reflect_mem (pow_mem hl c)).1 (sub_le_sub_left hd.2 1) c).trans hh.1) 1⟩

theorem hiU_bound (c : ℕ) (h : ℚ) (hh : h ∈ Icc 0 1) : C c h ≤ hiU c h ∧ hiU c h ≤ 1 := by
  have hu := up_bounds (h^c) (pow_mem hh c)
  have high : up (h^c) ∈ Icc 0 1 := ⟨(pow_mem hh c).1.trans hu.1,hu.2⟩
  have hl := down_bounds ((1-up (h^c))^c) (pow_mem (reflect_mem high) c)
  exact ⟨sub_le_sub_left
    (hl.2.trans (pow_le_pow_left₀ (reflect_mem high).1 (sub_le_sub_left hu.1 1) c)) 1,
    sub_le_self _ hl.1⟩

theorem bracket (c : ℕ) (l h : ℚ) (z : ℝ) (hl : 0 ≤ l) (lz : (l:ℝ) ≤ z)
    (zh : z ≤ (h:ℝ)) (hh : h ≤ 1) :
    0 ≤ loU c l ∧ (loU c l:ℝ) ≤ C c z ∧ C c z ≤ (hiU c h:ℝ) ∧ hiU c h ≤ 1 := by
  have lh : l ≤ h := by exact_mod_cast lz.trans zh
  have l0 : (0:ℝ) ≤ l := by exact_mod_cast hl
  have h1 : (h:ℝ) ≤ 1 := by exact_mod_cast hh
  have hlow := loU_bound c l ⟨hl,lh.trans hh⟩
  have hhigh := hiU_bound c h ⟨hl.trans lh,hh⟩
  have left : (loU c l:ℝ) ≤ C c (l:ℝ) := by
    unfold C at hlow ⊢
    exact_mod_cast hlow.2
  have right : C c (h:ℝ) ≤ (hiU c h:ℝ) := by
    unfold C at hhigh ⊢
    exact_mod_cast hhigh.1
  exact ⟨hlow.1,left.trans (C_le c l0 lz (zh.trans h1)),
    (C_le c (l0.trans lz) zh h1).trans right,hhigh.2⟩

def factorBase (c : ℕ) (s l : ℚ) : ℚ :=
  s*dd c (loU c l) (loU c (loU c l))-1

def factorLow (c : ℕ) (s l h : ℚ) : ℚ :=
  dd c l (loU c l)*dd c (1-up ((hiU c h)^c)) (1-up (h^c))*factorBase c s l
    -s*dd c h (hiU c h)+1

theorem cast_dd (c : ℕ) (x y : ℚ) : ((dd c x y : ℚ) : ℝ) = dd c (x:ℝ) (y:ℝ) := by
  induction c with
  | zero => simp [dd]
  | succ c ih => simp [dd,ih]

theorem factor_bound (c : ℕ) (s l h : ℚ) (z : ℝ) (hs : 0 ≤ s) (hl : 0 ≤ l)
    (lz : (l:ℝ) ≤ z) (zh : z ≤ (h:ℝ)) (hh : h ≤ 1) (hp : 0 ≤ factorBase c s l) :
    (factorLow c s l h : ℝ) ≤ factored c (s:ℝ) z := by
  have br := bracket c l h z hl lz zh hh
  have br₂ := bracket c (loU c l) (hiU c h) (C c z) br.1 br.2.1 br.2.2.1 br.2.2.2
  have hl' : (0:ℝ) ≤ l := by exact_mod_cast hl
  have h0 := hl'.trans lz
  have h1 : z ≤ 1 := zh.trans (by exact_mod_cast hh)
  have lh : l ≤ h := by exact_mod_cast lz.trans zh
  have um := C_mem c (show z ∈ Icc 0 1 from ⟨h0,h1⟩)
  have ulo : (0:ℝ) ≤ loU c l := by exact_mod_cast br.1
  have ull : (0:ℝ) ≤ loU c (loU c l) := by exact_mod_cast br₂.1
  have uhi : (0:ℝ) ≤ hiU c h := um.1.trans br.2.2.1
  have uhi₀ : 0 ≤ hiU c h := by exact_mod_cast uhi
  have h0q := hl.trans lh
  have ap := up_bounds ((hiU c h)^c) (pow_mem ⟨uhi₀,br.2.2.2⟩ c)
  have bp := up_bounds (h^c) (pow_mem ⟨h0q,hh⟩ c)
  have ua : (0:ℝ) ≤ (1-up ((hiU c h)^c):ℚ) := by exact_mod_cast (sub_nonneg.mpr ap.2)
  have ub : (0:ℝ) ≤ (1-up (h^c):ℚ) := by exact_mod_cast (sub_nonneg.mpr bp.2)
  have a : ((1-up ((hiU c h)^c):ℚ):ℝ) ≤ 1-(C c z)^c := by
    push_cast
    exact sub_le_sub_left ((pow_le_pow_left₀ um.1 br.2.2.1 c).trans (by exact_mod_cast ap.1)) 1
  have b : ((1-up (h^c):ℚ):ℝ) ≤ 1-z^c := by
    push_cast
    exact sub_le_sub_left ((pow_le_pow_left₀ h0 zh c).trans (by exact_mod_cast bp.1)) 1
  have f₁ := dd_le c hl' ulo lz br.2.1
  have f₂ := dd_le c ua ub a b
  have one : 0 ≤ (s:ℝ) := by exact_mod_cast hs
  have ddK := mul_le_mul f₁ f₂ (dd_pos c ua ub) (dd_pos c h0 um.1)
  have tk := sub_le_sub_right (mul_le_mul_of_nonneg_left (dd_le c ulo ull br.2.1 br₂.2.1) one) 1
  have tail := mul_le_mul_of_nonneg_left (dd_le c h0 um.1 zh br.2.2.1) one
  have tp : 0 ≤ s*dd c (loU c l) (loU c (loU c l))-1 := hp
  have tp' : (0:ℝ) ≤ (s:ℝ)*dd c (loU c l:ℝ) (loU c (loU c l):ℝ)-1 := by
    simpa only [Rat.cast_nonneg, Rat.cast_sub,Rat.cast_mul,Rat.cast_one,cast_dd] using
      (show (0:ℝ) ≤ (s*dd c (loU c l) (loU c (loU c l))-1:ℚ) by exact_mod_cast tp)
  have coeff := mul_nonneg (dd_pos c h0 um.1) (dd_pos c (ua.trans a) (ub.trans b))
  unfold factorLow factorBase factored
  push_cast [cast_dd]
  push_cast at ddK
  linarith only [mul_le_mul ddK tk tp' coeff, tail]

def cell (c : ℕ) (s g l h : ℚ) : Bool :=
  let d := loU c l-h
  decide (0 ≤ factorBase c s l ∧ 0 ≤ factorLow c s l h ∧
    (0<g → 0 ≤ d ∧ g ≤ d*factorLow c s l h))

def check (c : ℕ) (s g : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => cell c s g l h
  | n+1,l,h => cell c s g l h ||
    (check c s g n l ((l+h)/2) && check c s g n ((l+h)/2) h)

theorem cell_sound (c : ℕ) (s g l h : ℚ) (z : ℝ) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (hl : 0 ≤ l) (lz : (l:ℝ) ≤ z) (zh : z ≤ (h:ℝ)) (hh : h ≤ 1)
    (increasing : z ≤ C c z) (pass : cell c s g l h=true) : (g:ℝ) ≤ raw c (s:ℝ) z := by
  simp only [cell,decide_eq_true_eq] at pass
  obtain ⟨hbase, hfactor, hmid⟩ := pass
  have fl := factor_bound c s l h z hs hl lz zh hh hbase
  have nonneg : (0:ℝ) ≤ (factorLow c s l h:ℝ) := by exact_mod_cast hfactor
  rw [factor_identity]
  rcases eq_or_lt_of_le hg with hzero|hpos
  · rw [← hzero, Rat.cast_zero]
    exact mul_nonneg (sub_nonneg.mpr increasing) (nonneg.trans fl)
  · obtain ⟨hd, hprod⟩ := hmid hpos
    have below := (bracket c l h z hl lz zh hh).2.1
    have leDelta : ((loU c l-h:ℚ):ℝ) ≤ C c z-z := by push_cast; linarith only [below,zh]
    have prod : (g:ℝ) ≤ ((loU c l-h:ℚ):ℝ)*(factorLow c s l h:ℝ) := by exact_mod_cast hprod
    exact prod.trans (mul_le_mul leDelta fl nonneg (sub_nonneg.mpr increasing))

theorem check_sound (c : ℕ) (s g : ℚ) (depth : ℕ) (l h : ℚ) (z : ℝ)
    (hs : 0 ≤ s) (hg : 0 ≤ g) (hl : 0 ≤ l) (lz : (l:ℝ) ≤ z) (zh : z ≤ (h:ℝ)) (hh : h ≤ 1)
    (increasing : z ≤ C c z) (pass : check c s g depth l h=true) :
    (g:ℝ) ≤ raw c (s:ℝ) z := by
  induction depth generalizing l h with
  | zero => exact cell_sound c s g l h z hs hg hl lz zh hh increasing pass
  | succ n ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at pass
    rcases pass with ok|⟨passL, passR⟩
    · exact cell_sound c s g l h z hs hg hl lz zh hh increasing ok
    · have lh : l ≤ h := by exact_mod_cast lz.trans zh
      by_cases mid : z ≤ (((l+h)/2:ℚ):ℝ)
      · exact ih l _ hl lz mid (by linarith) passL
      · exact ih _ h (by linarith) (le_of_lt (lt_of_not_ge mid)) zh hh passR

theorem U_above (k : ℕ) {r z : ℝ} (hr0 : 0 ≤ r) (hr : r^(k+1)=1-r)
    (hrz : r ≤ z) (hz : z ≤ 1) : z ≤ U k z := by
  rcases eq_or_lt_of_le hrz with rfl|hrz
  · rw [U_r hr]
  rcases eq_or_lt_of_le hz with rfl|hz
  · rw [U_one]
  obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) hrz
    (U_cont k).continuousOn (fun z _ => U_deriv k z)
  obtain ⟨y,hy,dy⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) hz
    (U_cont k).continuousOn (fun z _ => U_deriv k z)
  have dec := speed_dec k hr0 hr hx.1.le (hx.2.le.trans hy.1.le) hy.2.le
  have dx' := (eq_div_iff (sub_ne_zero.mpr hrz.ne')).mp dx
  have dy' := (eq_div_iff (sub_ne_zero.mpr hz.ne')).mp dy
  rw [U_r hr] at dx'
  rw [U_one] at dy'
  by_contra! h
  have sx : speed k x < 1 := by
    by_contra! h'
    linarith only [dx', h, mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hrz.le)]
  have sy : 1 < speed k y := by
    by_contra! h'
    linarith only [dy', h, mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hz.le)]
  exact (not_lt_of_ge dec) (sx.trans sy)

theorem interpolation (c : ℕ) (s s₀ s₁ g z : ℝ) (lo : s₀ ≤ s) (hi : s ≤ s₁)
    (a : g ≤ raw c s₀ z) (b : g ≤ raw c s₁ z) : g ≤ raw c s z := by
  unfold raw at *
  by_cases sign : 0 ≤ (C c (C c z))^c-2*(C c z)^c+z^c
  · linarith only [a,mul_le_mul_of_nonneg_right lo sign]
  · linarith only [b,mul_le_mul_of_nonpos_right hi (le_of_not_ge sign)]

theorem tail (k : ℕ) {r w z : ℝ} (hr0 : 0 ≤ r) (hr : r^(k+1)=1-r)
    (w_mem : w∈Icc r 1) (z_mem : z∈Icc r 1) :
    -((k+1:ℕ):ℝ)-1 ≤ score k w z := by
  let c := k+1
  have zz := C_mem c (show z∈Icc 0 1 from ⟨hr0.trans z_mem.1,z_mem.2⟩)
  have AA := C_mem c zz
  have zC : z ≤ C c z := U_above k hr0 hr z_mem.1 z_mem.2
  have CzCC : C c z ≤ C c (C c z) := C_le c (hr0.trans z_mem.1) zC zz.2
  have p := pow_le_pow_left₀ zz.1 CzCC c
  have q := pow_le_one₀ (n:=c) zz.1 zz.2
  have zp := pow_nonneg (hr0.trans z_mem.1) c
  have P : (-1:ℝ) ≤ (C c (C c z))^c-2*(C c z)^c+z^c := by linarith only [p,q,zp]
  have Q : C c (C c z)-2*C c z+z ≤ 1 := by linarith only [AA.2,zz.1,zC]
  have v_pos : 0 ≤ v k w := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hr0.trans w_mem.1) _)
  have v_le : v k w ≤ (c:ℝ) := by
    unfold v
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n:=k) (hr0.trans w_mem.1) w_mem.2) (Nat.cast_nonneg (α:=ℝ) c)
  change -(c:ℝ)-1 ≤ raw c (v k w) z
  unfold raw
  linarith only [mul_le_mul_of_nonneg_left P v_pos,Q,v_le]

def lowerThree (c : ℕ) (z : ℚ) := loU c (loU c (loU c z))
def upperThree (c : ℕ) (z : ℚ) := hiU c (hiU c (hiU c z))

theorem three_bounds (k : ℕ) {z : ℚ} (hz : z∈Icc 0 1) :
    (lowerThree (k+1) z:ℝ) ≤ B k 3 (z:ℝ) ∧ B k 3 (z:ℝ) ≤ (upperThree (k+1) z:ℝ) := by
  let c := k+1
  have a := bracket c z z (z:ℝ) hz.1 le_rfl le_rfl hz.2
  have b := bracket c (loU c z) (hiU c z) (C c (z:ℝ)) a.1 a.2.1 a.2.2.1 a.2.2.2
  have d := bracket c (loU c (loU c z)) (hiU c (hiU c z)) (C c (C c (z:ℝ))) b.1 b.2.1 b.2.2.1 b.2.2.2
  exact ⟨d.2.1,d.2.2.1⟩

structure Bands where
  lo : ℚ
  hi : ℚ
  a : ℚ
  b : ℚ
  t : ℚ

def gamma : ℚ := 1/50

def valid (c : ℕ) (d : Bands) : Prop :=
  0<d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ d.a ∧ d.a ≤ d.b ∧ d.b ≤ d.t ∧ d.t<1 ∧
  d.lo^c+d.lo ≤ 1 ∧ 1 ≤ d.hi^c+d.hi ∧
  check c (c*d.lo^(c-1)) 0 10 d.lo d.t=true ∧
  check c c 0 10 d.lo d.t=true ∧
  check c (c*d.lo^(c-1)) gamma 10 d.a d.b=true ∧
  check c c gamma 10 d.a d.b=true ∧
  (c+1)*(1-lowerThree c d.t)<gamma*(lowerThree c d.b-upperThree c d.a)

theorem valid_bands (k : ℕ) (d : Bands) (h : valid (k+1) d) : HasBands k := by
  obtain ⟨l0,lh,ha,ab,bt,t1,lv,hv,low₀,low₁,mid₀,mid₁,comparison⟩ := h
  let c := k+1
  let f := fun z : ℝ => z^c+z
  obtain ⟨r, hrb, hrv⟩ := intermediate_value_Icc (by exact_mod_cast lh : (d.lo:ℝ) ≤ d.hi)
    (show ContinuousOn f _ from (show Continuous f by dsimp [f]; fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f d.lo) (f d.hi) by
      constructor <;> dsimp [f,c] <;> exact_mod_cast (by assumption))
  have hr : r^c=1-r := by change r^c+r=1 at hrv; linarith
  have hr₀ : 0<r := lt_of_lt_of_le (by exact_mod_cast l0) hrb.1
  have ra : r ≤ d.a := hrb.2.trans (by exact_mod_cast ha)
  have l0' : (0:ℝ) ≤ d.lo := by exact_mod_cast l0.le
  have t1' : (d.t:ℝ)<1 := by exact_mod_cast t1
  have ab' : (d.a:ℝ) ≤ d.b := by exact_mod_cast ab
  have bt' : (d.b:ℝ) ≤ d.t := by exact_mod_cast bt
  have hwcomp (w : ℝ) (hw : w∈Icc r 1) :
      ((c*(d.lo)^(c-1):ℚ):ℝ) ≤ v k w ∧ v k w ≤ (c:ℝ) := by
    have wl : (d.lo:ℝ) ≤ w := hrb.1.trans hw.1
    have cs : 0 ≤ (c:ℝ) := Nat.cast_nonneg _
    have w0 := l0'.trans wl
    constructor
    · push_cast
      exact mul_le_mul_of_nonneg_left
        (show (d.lo:ℝ)^k ≤ w^k from pow_le_pow_left₀ l0' wl _) cs
    · unfold v
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=k) w0 hw.2) cs
  refine ⟨r,d.a,d.b,d.t,gamma,(c:ℝ)+1,hr₀,hr,ra,ab',bt',t1',
    by norm_num [gamma],by positivity,?_,?_,?_,?_⟩
  · intro w hw z hz
    have hcomp := hwcomp w hw
    have iz := U_above k hr₀.le hr hz.1 (hz.2.trans t1'.le)
    change 0 ≤ raw c (v k w) z
    have bound₀ := check_sound c (c*d.lo^(c-1)) 0 10 d.lo d.t z (by positivity) le_rfl
      l0.le (hrb.1.trans hz.1) hz.2 t1.le iz low₀
    have bound₁ := check_sound c c 0 10 d.lo d.t z (by positivity) le_rfl
      l0.le (hrb.1.trans hz.1) hz.2 t1.le iz low₁
    simpa using interpolation c (v k w) _ _ _ z hcomp.1 hcomp.2 bound₀
      (by exact_mod_cast bound₁)
  · intro w hw z hz
    have hcomp := hwcomp w hw
    have iz := U_above k hr₀.le hr (ra.trans hz.1) (hz.2.trans (bt'.trans t1'.le))
    change (gamma:ℝ) ≤ raw c (v k w) z
    have an : 0 ≤ d.a := l0.le.trans (lh.trans ha)
    have b1 : d.b ≤ 1 := bt.trans t1.le
    have bound₀ := check_sound c (c*d.lo^(c-1)) gamma 10 d.a d.b z (by positivity)
      (by norm_num [gamma]) an hz.1 hz.2 b1 iz mid₀
    have bound₁ := check_sound c c gamma 10 d.a d.b z (by positivity)
      (by norm_num [gamma]) an hz.1 hz.2 b1 iz mid₁
    exact interpolation c (v k w) _ _ _ z hcomp.1 hcomp.2 bound₀ (by exact_mod_cast bound₁)
  · intro w hw z hz
    have ht := ra.trans (ab'.trans bt')
    have tail' := tail k hr₀.le hr hw (show z ∈ Icc r 1 from ⟨ht.trans hz.1,hz.2⟩)
    convert tail' using 1; ring
  · have at0 : d.a∈Icc 0 1 := ⟨l0.le.trans (lh.trans ha),(ab.trans bt).trans t1.le⟩
    have bt0 : d.b∈Icc 0 1 := ⟨at0.1.trans ab,bt.trans t1.le⟩
    have tt0 : d.t∈Icc 0 1 := ⟨bt0.1.trans bt,t1.le⟩
    have ha' := (three_bounds k at0).2
    have hb' := (three_bounds k bt0).1
    have ht' := (three_bounds k tt0).1
    have comp : ((c:ℝ)+1)*(1-(lowerThree c d.t:ℝ)) <
        (gamma:ℝ)*((lowerThree c d.b:ℝ)-(upperThree c d.a:ℝ)) := by exact_mod_cast comparison
    have nonneg : (0:ℝ) ≤ gamma := by norm_num [gamma]
    have cpos : (0:ℝ) ≤ (c:ℝ)+1 := by positivity
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left ht' 1) cpos).trans_lt
      (comp.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub hb' ha') nonneg))

def data (k : ℕ) : Bands :=
  match k with
  | 3 => ⟨724491/1000000, 724492/1000000, 734480/1000000, 752373/1000000, 825000/1000000⟩
  | 4 => ⟨754877/1000000, 754878/1000000, 760949/1000000, 772054/1000000, 835000/1000000⟩
  | 5 => ⟨778089/1000000, 778090/1000000, 782129/1000000, 789628/1000000, 844000/1000000⟩
  | 6 => ⟨796544/1000000, 796545/1000000, 799406/1000000, 804780/1000000, 852000/1000000⟩
  | 7 => ⟨811652/1000000, 811653/1000000, 813776/1000000, 817800/1000000, 860000/1000000⟩
  | 8 => ⟨824300/1000000, 824301/1000000, 825934/1000000, 829051/1000000, 866000/1000000⟩
  | 9 => ⟨835079/1000000, 835080/1000000, 836370/1000000, 838851/1000000, 872000/1000000⟩
  | 10 => ⟨844397/1000000, 844398/1000000, 845442/1000000, 847460/1000000, 878000/1000000⟩
  | 11 => ⟨852550/1000000, 852551/1000000, 853412/1000000, 855083/1000000, 882000/1000000⟩
  | 12 => ⟨859756/1000000, 859757/1000000, 860478/1000000, 861883/1000000, 887000/1000000⟩
  | 13 => ⟨866180/1000000, 866181/1000000, 866793/1000000, 867990/1000000, 891000/1000000⟩
  | 14 => ⟨871950/1000000, 871951/1000000, 872476/1000000, 873508/1000000, 895000/1000000⟩
  | 15 => ⟨877166/1000000, 877167/1000000, 877623/1000000, 878521/1000000, 888335/1000000⟩
  | 16 => ⟨881910/1000000, 881911/1000000, 882309/1000000, 883097/1000000, 892332/1000000⟩
  | 17 => ⟨886245/1000000, 886246/1000000, 886597/1000000, 887294/1000000, 896007/1000000⟩
  | 18 => ⟨890225/1000000, 890226/1000000, 890538/1000000, 891159/1000000, 899401/1000000⟩
  | 19 => ⟨893895/1000000, 893896/1000000, 894175/1000000, 894731/1000000, 902547/1000000⟩
  | 20 => ⟨897291/1000000, 897292/1000000, 897543/1000000, 898044/1000000, 905471/1000000⟩
  | 21 => ⟨900445/1000000, 900446/1000000, 900672/1000000, 901126/1000000, 908198/1000000⟩
  | 22 => ⟨903382/1000000, 903383/1000000, 903589/1000000, 904002/1000000, 910749/1000000⟩
  | 23 => ⟨906127/1000000, 906128/1000000, 906315/1000000, 906692/1000000, 913140/1000000⟩
  | 24 => ⟨908697/1000000, 908698/1000000, 908869/1000000, 909215/1000000, 915388/1000000⟩
  | 25 => ⟨911110/1000000, 911111/1000000, 911269/1000000, 911586/1000000, 917505/1000000⟩
  | 26 => ⟨913381/1000000, 913382/1000000, 913527/1000000, 913820/1000000, 919502/1000000⟩
  | 27 => ⟨915522/1000000, 915523/1000000, 915657/1000000, 915929/1000000, 921391/1000000⟩
  | 28 => ⟨917546/1000000, 917547/1000000, 917671/1000000, 917923/1000000, 923181/1000000⟩
  | 29 => ⟨919461/1000000, 919462/1000000, 919577/1000000, 919812/1000000, 924879/1000000⟩
  | 30 => ⟨921277/1000000, 921278/1000000, 921385/1000000, 921604/1000000, 926493/1000000⟩
  | 31 => ⟨923001/1000000, 923002/1000000, 923103/1000000, 923307/1000000, 928028/1000000⟩
  | _ => ⟨0,0,0,0,0⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem data_valid (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 31) : valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

theorem hasBands_small (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 31) : HasBands k :=
  valid_bands k (data k) (data_valid k lo hi)


end MinimaxSmall

namespace MinimaxModerate

open MinimaxSmall

/-- Rational certificates for the finite range below the large-arity cutoff. -/
def data (k : ℕ) : Bands :=
  match k with
  | 32 => ⟨92464200/100000000, 92464201/100000000, 92482495/100000000, 92492892/100000000, 92949274/100000000⟩
  | 33 => ⟨92620430/100000000, 92620431/100000000, 92637601/100000000, 92647368/100000000, 93088972/100000000⟩
  | 34 => ⟨92769436/100000000, 92769437/100000000, 92785582/100000000, 92794775/100000000, 93222456/100000000⟩
  | 35 => ⟨92911732/100000000, 92911733/100000000, 92926943/100000000, 92935610/100000000, 93350155/100000000⟩
  | 36 => ⟨93047783/100000000, 93047784/100000000, 93062137/100000000, 93070323/100000000, 93472455/100000000⟩
  | 37 => ⟨93178012/100000000, 93178013/100000000, 93191579/100000000, 93199322/100000000, 93589709/100000000⟩
  | 38 => ⟨93302803/100000000, 93302804/100000000, 93315646/100000000, 93322981/100000000, 93702238/100000000⟩
  | 39 => ⟨93422505/100000000, 93422506/100000000, 93434680/100000000, 93441639/100000000, 93810338/100000000⟩
  | 40 => ⟨93537439/100000000, 93537440/100000000, 93548997/100000000, 93555608/100000000, 93914277/100000000⟩
  | 41 => ⟨93647898/100000000, 93647899/100000000, 93658884/100000000, 93665173/100000000, 94014303/100000000⟩
  | 42 => ⟨93754150/100000000, 93754151/100000000, 93764606/100000000, 93770595/100000000, 94110644/100000000⟩
  | 43 => ⟨93856442/100000000, 93856443/100000000, 93866405/100000000, 93872117/100000000, 94203511/100000000⟩
  | 44 => ⟨93955003/100000000, 93955004/100000000, 93964508/100000000, 93969959/100000000, 94293096/100000000⟩
  | 45 => ⟨94050042/100000000, 94050043/100000000, 94059119/100000000, 94064329/100000000, 94379580/100000000⟩
  | 46 => ⟨94141754/100000000, 94141755/100000000, 94150432/100000000, 94155415/100000000, 94463128/100000000⟩
  | 47 => ⟨94230319/100000000, 94230320/100000000, 94238622/100000000, 94243394/100000000, 94543896/100000000⟩
  | 48 => ⟨94315903/100000000, 94315904/100000000, 94323856/100000000, 94328430/100000000, 94622025/100000000⟩
  | 49 => ⟨94398661/100000000, 94398662/100000000, 94406286/100000000, 94410673/100000000, 94697651/100000000⟩
  | 50 => ⟨94478738/100000000, 94478739/100000000, 94486055/100000000, 94490267/100000000, 94770896/100000000⟩
  | 51 => ⟨94556267/100000000, 94556268/100000000, 94563295/100000000, 94567341/100000000, 94841877/100000000⟩
  | 52 => ⟨94631375/100000000, 94631376/100000000, 94638129/100000000, 94642021/100000000, 94910703/100000000⟩
  | 53 => ⟨94704177/100000000, 94704178/100000000, 94710674/100000000, 94714419/100000000, 94977474/100000000⟩
  | 54 => ⟨94774784/100000000, 94774785/100000000, 94781038/100000000, 94784645/100000000, 95042287/100000000⟩
  | 55 => ⟨94843297/100000000, 94843298/100000000, 94849321/100000000, 94852798/100000000, 95105229/100000000⟩
  | 56 => ⟨94909813/100000000, 94909814/100000000, 94915620/100000000, 94918973/100000000, 95166385/100000000⟩
  | 57 => ⟨94974421/100000000, 94974422/100000000, 94980023/100000000, 94983259/100000000, 95225833/100000000⟩
  | 58 => ⟨95037206/100000000, 95037207/100000000, 95042614/100000000, 95045738/100000000, 95283647/100000000⟩
  | 59 => ⟨95098249/100000000, 95098250/100000000, 95103471/100000000, 95106490/100000000, 95339897/100000000⟩
  | 60 => ⟨95157622/100000000, 95157623/100000000, 95162670/100000000, 95165589/100000000, 95394648/100000000⟩
  | 61 => ⟨95215398/100000000, 95215399/100000000, 95220279/100000000, 95223103/100000000, 95447962/100000000⟩
  | 62 => ⟨95271643/100000000, 95271644/100000000, 95276365/100000000, 95279098/100000000, 95499898/100000000⟩
  | 63 => ⟨95326418/100000000, 95326419/100000000, 95330990/100000000, 95333637/100000000, 95550511/100000000⟩
  | 64 => ⟨95379785/100000000, 95379786/100000000, 95384213/100000000, 95386778/100000000, 95599853/100000000⟩
  | 65 => ⟨95431798/100000000, 95431799/100000000, 95436089/100000000, 95438576/100000000, 95647974/100000000⟩
  | 66 => ⟨95482511/100000000, 95482512/100000000, 95486672/100000000, 95489084/100000000, 95694920/100000000⟩
  | 67 => ⟨95531975/100000000, 95531976/100000000, 95536011/100000000, 95538351/100000000, 95740736/100000000⟩
  | 68 => ⟨95580236/100000000, 95580237/100000000, 95584153/100000000, 95586425/100000000, 95785465/100000000⟩
  | 69 => ⟨95627341/100000000, 95627342/100000000, 95631143/100000000, 95633350/100000000, 95829145/100000000⟩
  | 70 => ⟨95673331/100000000, 95673332/100000000, 95677025/100000000, 95679169/100000000, 95871816/100000000⟩
  | 71 => ⟨95718248/100000000, 95718249/100000000, 95721838/100000000, 95723922/100000000, 95913514/100000000⟩
  | 72 => ⟨95762130/100000000, 95762131/100000000, 95765620/100000000, 95767648/100000000, 95954273/100000000⟩
  | 73 => ⟨95805015/100000000, 95805016/100000000, 95808409/100000000, 95810382/100000000, 95994125/100000000⟩
  | 74 => ⟨95846938/100000000, 95846939/100000000, 95850240/100000000, 95852160/100000000, 96033102/100000000⟩
  | 75 => ⟨95887931/100000000, 95887932/100000000, 95891145/100000000, 95893015/100000000, 96071234/100000000⟩
  | 76 => ⟨95928027/100000000, 95928028/100000000, 95931157/100000000, 95932978/100000000, 96108550/100000000⟩
  | 77 => ⟨95967257/100000000, 95967258/100000000, 95970305/100000000, 95972079/100000000, 96145076/100000000⟩
  | 78 => ⟨96005648/100000000, 96005649/100000000, 96008619/100000000, 96010348/100000000, 96180838/100000000⟩
  | 79 => ⟨96043230/100000000, 96043231/100000000, 96046125/100000000, 96047811/100000000, 96215861/100000000⟩
  | 80 => ⟨96080028/100000000, 96080029/100000000, 96082851/100000000, 96084495/100000000, 96250169/100000000⟩
  | 81 => ⟨96116067/100000000, 96116068/100000000, 96118821/100000000, 96120425/100000000, 96283785/100000000⟩
  | 82 => ⟨96151373/100000000, 96151374/100000000, 96154059/100000000, 96155625/100000000, 96316730/100000000⟩

  | _ => ⟨0,0,0,0,0⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem valid_32_43 (k : ℕ) (lo : 32 ≤ k) (hi : k ≤ 43) :
    valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem valid_44_55 (k : ℕ) (lo : 44 ≤ k) (hi : k ≤ 55) :
    valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem valid_56_67 (k : ℕ) (lo : 56 ≤ k) (hi : k ≤ 67) :
    valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem valid_68_82 (k : ℕ) (lo : 68 ≤ k) (hi : k ≤ 82) :
    valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

theorem hasBands_moderate (k : ℕ) (lo : 32 ≤ k) (hi : k ≤ 82) :
    MinimaxArity.HasBands k := by
  apply valid_bands k (data k)
  by_cases h43 : k ≤ 43
  · exact valid_32_43 k lo h43
  by_cases h55 : k ≤ 55
  · exact valid_44_55 k (by omega) h55
  by_cases h67 : k ≤ 67
  · exact valid_56_67 k (by omega) h67
  exact valid_68_82 k (by omega) hi


end MinimaxModerate

open Set

namespace MinimaxArity

private theorem derivative_slope (k : ℕ) {x y : ℝ} (hxy : x < y) :
    ∃ ξ ∈ Ioo x y, U k y - U k x = speed k ξ * (y - x) := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) hxy
    (U_cont k).continuousOn (fun z _ => U_deriv k z)
  exact ⟨ξ, hξ, ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp h).symm⟩

theorem power_slope (k : ℕ) {x y : ℝ} (hxy : x < y) :
    ∃ ξ ∈ Ioo x y, y ^ (k + 1) - x ^ (k + 1) = v k ξ * (y - x) := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ (k + 1))
    (v k) hxy (by fun_prop) (fun z _ => pow_deriv k z)
  exact ⟨ξ, hξ, ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp h).symm⟩

private theorem v_le_v (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    v k x ≤ v k y := by
  unfold v
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (by positivity)

theorem v_upper (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    v k x ≤ (k + 1 : ℕ) := by
  unfold v
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx hx')

theorem speed_at_fixed (k : ℕ) {r : ℝ} (hr : r ^ (k + 1) = 1-r) :
    speed k r = (v k r)^2 := by
  simp only [speed,v,hr,sub_sub_cancel,mul_pow,pow_two]
  ring

private theorem slopes_bounds (k : ℕ) {r q x y : ℝ}
    (hr : 0 < r) (hr' : r ^ (k + 1) = 1-r) (hq : q ≤ 1) (hs : 2 ≤ speed k q)
    (hx : r ≤ x) (hxy : x ≤ y) (hy : y ≤ q) :
    2 * (y-x) ≤ U k y - U k x ∧ U k y - U k x ≤ (v k r)^2 * (y-x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, heq⟩ := derivative_slope k hlt
  have hlow := hs.trans (speed_dec k hr.le hr' (hx.trans hξ.1.le)
    (hξ.2.le.trans hy) hq)
  have hhigh := speed_dec k hr.le hr' le_rfl (hx.trans hξ.1.le) (hξ.2.le.trans (hy.trans hq))
  rw [speed_at_fixed k hr'] at hhigh
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right hhigh (sub_nonneg.mpr hxy)⟩

private theorem score_ge_increment (k : ℕ) {r q t w z : ℝ}
    (hr : 0 < r) (hr' : r^(k+1)=1-r) (hq : q ≤ 1)
    (hs : 2 ≤ speed k q) (hv : 2 ≤ v k r)
    (htq : t ≤ q) (hvt : U k t = q) (hw : w ∈ Icc r 1) (hz : z ∈ Icc r t) :
    U k z-z ≤ score k w z := by
  have hzq := hz.2.trans htq
  have hUzq : U k z ≤ q :=
    (U_le k (hr.le.trans hz.1) hz.2 (htq.trans hq)).trans_eq hvt
  have hzU : z ≤ U k z := by
    have hp := (slopes_bounds k hr hr' hq hs le_rfl hz.1 hzq).1
    rw [U_r hr'] at hp
    linarith only [hp,hz.1]
  rcases eq_or_lt_of_le hzU with he | hlt
  · simp [score, ← he]
    ring_nf
    simp
  have hA := (slopes_bounds k hr hr' hq hs hz.1 hzU hUzq).1
  have hU : U k z < U k (U k z) := by linarith
  obtain ⟨x,hx,ex⟩ := power_slope k hlt
  obtain ⟨y,hy,ey⟩ := power_slope k hU
  have hxv : 2 ≤ v k x := hv.trans (v_le_v k hr.le (hz.1.trans hx.1.le))
  have hwv : 2 ≤ v k w := hv.trans (v_le_v k hr.le hw.1)
  have hxy : v k x ≤ v k y :=
    v_le_v k (hr.le.trans (hz.1.trans hx.1.le)) (hx.2.le.trans hy.1.le)
  let A := U k z-z
  let D := U k (U k z)-U k z
  have hD : 2 * A ≤ D := hA
  have hAn : 0 ≤ A := sub_nonneg.mpr hzU
  have hDn : 0 ≤ D := by linarith
  have hd : A ≤ D - A := by linarith
  have hvx : 1 ≤ v k w * v k x - 1 := by nlinarith
  have m1 := mul_le_mul_of_nonneg_right hvx (sub_nonneg.mpr (show A ≤ D by linarith))
  have m2 : 0 ≤ v k w * (v k y-v k x) * D :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hxy)) hDn
  have escore : score k w z = (v k w * v k x-1)*(D-A) + v k w*(v k y-v k x)*D := by
    unfold score
    dsimp [A,D]
    linear_combination v k w * (ey - ex)
  rw [escore]
  linarith only [m1,m2,hd]

private theorem score_tail (k : ℕ) {r w z : ℝ}
    (hr : 0 < r) (hr' : r^(k+1)=1-r) (hw : w ∈ Icc r 1) (hz : z ∈ Icc r 1) :
    -(2*((k+1:ℕ):ℝ)+2) ≤ score k w z := by
  have h₁ : U k z ∈ Icc r 1 := by simpa [B] using B_mem k 1 hr.le hr' hz
  have h₂ : U k (U k z) ∈ Icc r 1 := by simpa [B] using B_mem k 1 hr.le hr' h₁
  have hc := v_upper k (hr.le.trans hw.1) hw.2
  have wn : 0 ≤ w := hr.le.trans hw.1
  have vn : 0 ≤ v k w := by unfold v; positivity
  have htwo : -2 ≤ (U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1) := by
    linarith only [pow_nonneg (hr.le.trans h₂.1) (k+1),
      pow_nonneg (hr.le.trans hz.1) (k+1), pow_le_one₀ (hr.le.trans h₁.1) h₁.2 (n:=k+1)]
  unfold score
  linarith only [mul_le_mul_of_nonneg_left htwo vn, hc, h₂.2, hr.le.trans h₁.1, hz.2]

theorem bands_of_cut_gamma (k : ℕ) {r q γ : ℝ}
    (hr : 1/2 ≤ r) (hr' : r^(k+1)=1-r)
    (hrq : r < q) (hq : q < 1)
    (hs : 2 ≤ speed k q) (hv : 2 ≤ v k r)
    (hγ : 0 < γ) (hwidth : γ ≤ (q-r)/(2*((v k r)^2+1)))
    (hsep : (2*((k+1:ℕ):ℝ)+2)*(1-U k (U k q)) <
      γ*(U k (U k q)-U k q)) :
    HasBands k := by
  have hr₀ : 0 < r := by linarith
  have hzid (x : ℝ) (hx : x ∈ Icc r q) : x ≤ U k x := by
    have hh := (slopes_bounds k hr₀ hr' hq.le hs le_rfl hx.1 hx.2).1
    rw [U_r hr'] at hh
    linarith [hx.1]
  obtain ⟨t, ht, hUt⟩ := intermediate_value_Icc hrq.le (U_cont k).continuousOn
    (show q ∈ Icc (U k r) (U k q) from ⟨by simpa only [U_r hr'] using hrq.le,
      hzid q ⟨hrq.le,le_rfl⟩⟩)
  obtain ⟨a, ha, hUa⟩ := intermediate_value_Icc ht.1 (U_cont k).continuousOn
    (show t ∈ Icc (U k r) (U k t) from ⟨by simpa only [U_r hr'] using ht.1,
      hzid t ht⟩)
  have haTrend := (slopes_bounds k hr₀ hr' hq.le hs le_rfl ha.1 (ha.2.trans ht.2)).1
  have htTrend := (slopes_bounds k hr₀ hr' hq.le hs le_rfl ht.1 ht.2).1
  rw [U_r hr',hUa] at haTrend
  rw [U_r hr',hUt] at htTrend
  have gap1 : (q-r)/2 ≤ q-a := by linarith
  have upper := (slopes_bounds k hr₀ hr' hq.le hs ha.1 ha.2 ht.2).2
  rw [hUa,hUt] at upper
  have hgap : (q-r)/(2*((v k r)^2+1)) ≤ t-a := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [gap1,upper]
  refine ⟨r,a,t,t,γ,2*((k+1:ℕ):ℝ)+2,
    hr₀,hr',ha.1,ha.2,le_rfl,ht.2.trans_lt hq,hγ,by positivity,?_,?_,?_,?_⟩
  · intro w hw z hz
    have h := score_ge_increment k hr₀ hr' hq.le hs hv ht.2 hUt hw hz
    linarith only [h,hzid z ⟨hz.1,hz.2.trans ht.2⟩]
  · intro w hw z hz
    have h := score_ge_increment k hr₀ hr' hq.le hs hv ht.2 hUt hw ⟨ha.1.trans hz.1,hz.2⟩
    have mono := (slopes_bounds k hr₀ hr' hq.le hs ha.1 hz.1 (hz.2.trans ht.2)).1
    rw [hUa] at mono
    linarith only [h,hwidth.trans hgap,mono,hz.1]
  · intro w hw z hz
    exact score_tail k hr₀ hr' hw ⟨ht.1.trans hz.1,hz.2⟩
  · simpa only [B,Function.iterate_succ_apply',Function.iterate_zero, id_eq,hUa,hUt] using hsep

theorem bands_of_cut (k : ℕ) {r q : ℝ}
    (hr : 1/2 ≤ r) (hr' : r^(k+1)=1-r)
    (hrq : r < q) (hq : q < 1)
    (hs : 2 ≤ speed k q) (hv : 2 ≤ v k r)
    (hwidth : 1/(8*((k+1:ℕ):ℝ)^4) ≤ (q-r)/(2*(((k+1:ℕ):ℝ)^2+1)))
    (hsep : (2*((k+1:ℕ):ℝ)+2)*(1-U k (U k q)) <
      (1/(8*((k+1:ℕ):ℝ)^4))*(U k (U k q)-U k q)) :
    HasBands k := by
  have h := v_upper k (show 0 ≤ r by linarith) ((hrq.trans hq).le)
  have hh := pow_le_pow_left₀ (show 0 ≤ v k r by linarith) h 2
  apply bands_of_cut_gamma k hr hr' hrq hq hs hv (by positivity) _ hsep
  exact hwidth.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hrq.le)
    (by positivity) (by linarith))

end MinimaxArity

open Set

namespace MinimaxArity

theorem bands_of_large_parameters (k : ℕ) (hk : 1 ≤ k) {r : ℝ}
    (hr : 1/2 ≤ r) (hr1 : r < 1) (hr' : r^(k+1)=1-r)
    (hL : 3 ≤ ((k+1:ℕ):ℝ)*(1-r))
    (hgeo : 16*((k+1:ℕ):ℝ)^7*(2/3:ℝ)^(k+1) < 1) :
    HasBands k := by
  let C := ((k+1:ℕ):ℝ)
  let L := C*(1-r)
  have C2 : 2 ≤ C := by dsimp [C]; exact_mod_cast (show 2 ≤ k+1 by omega)
  have C0 : 0 < C := by linarith
  have L3 : 3 ≤ L := hL
  have L0 : 0 < L := by linarith
  have r0 : 0 < r := by linarith
  have s0 : 0 < 1-r := sub_pos.mpr hr1
  have CL : L ≤ C/2 := by
    dsimp [L]
    nlinarith [mul_nonneg C0.le (show 0≤r-1/2 by linarith)]
  have Lsq : 9 ≤ L^2 := by nlinarith
  have epos : 0 < 2/L^2 := by positivity
  have eupper : 2/L^2 ≤ 2/9 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Lsq
  have eone : 2/L^2 < 1 := eupper.trans_lt (by norm_num)
  let power := fun x : ℝ => x^(k+1)
  obtain ⟨p,hp,hpower⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (show ContinuousOn power _ from (show Continuous power by fun_prop).continuousOn)
    (show 2/L^2 ∈ Icc (power 0) (power 1) from by
      simpa [power,zero_pow (Nat.succ_ne_zero k)] using
        (show 2/L^2 ∈ Icc (0:ℝ) 1 from ⟨epos.le,eone.le⟩))
  have hp0 : 0 < p := by
    rcases eq_or_lt_of_le hp.1 with he|h
    · subst p
      simp [power,zero_pow (Nat.succ_ne_zero k)] at hpower
      linarith
    · exact h
  have hp1 : p < 1 := by
    rcases eq_or_lt_of_le hp.2 with he|h
    · subst p
      simp [power] at hpower
      linarith
    · exact h
  have hpC : p^(k+1)=2/L^2 := hpower
  have hbnd : r^(k+1) < 1-r*p := by
    rw [hr']
    nlinarith only [mul_pos r0 (sub_pos.mpr hp1)]
  have hbnd' : 1-r*p < 1 := by linarith only [mul_pos r0 hp0]
  obtain ⟨q,hq,hqC⟩ := intermediate_value_Icc hr1.le
    (show ContinuousOn power _ from (show Continuous power by fun_prop).continuousOn)
    (show 1-r*p ∈ Icc (power r) (power 1) from by
      simpa [power] using (show 1-r*p ∈ Icc (r^(k+1)) 1 from ⟨hbnd.le,hbnd'.le⟩))
  change q^(k+1)=1-r*p at hqC
  have hrq : r < q := by
    rcases eq_or_lt_of_le hq.1 with he|h
    · subst q
      linarith only [hqC,hbnd]
    · exact h
  have hq1 : q < 1 := by
    rcases eq_or_lt_of_le hq.2 with he|h
    · subst q
      simp at hqC
      linarith only [hqC,mul_pos r0 hp0]
    · exact h
  have d : L ≤ v k r := by
    have h := mul_le_of_le_one_right (pow_nonneg r0.le k) hr1.le
    rw [←pow_succ,hr'] at h
    exact mul_le_mul_of_nonneg_left h C0.le
  have hs : 2 ≤ speed k q := by
    have hqr := pow_le_pow_left₀ r0.le hrq.le k
    have hpp := mul_le_of_le_one_right (pow_nonneg hp0.le k) hp1.le
    rw [←pow_succ,hpC] at hpp
    have rd := mul_le_mul_of_nonneg_right hqr (pow_nonneg r0.le k)
    have hcore : L^2 ≤ C^2*(q ^ k * r ^ k) := by
      have hdd := pow_le_pow_left₀ L0.le d 2
      dsimp [v] at hdd
      change L^2 ≤ (C*r^k)^2 at hdd
      nlinarith only [hdd,mul_le_mul_of_nonneg_left rd (sq_nonneg C)]
    have q0 : 0 ≤ q := r0.le.trans hrq.le
    have hprod : L^2 * (2/L^2) ≤ (C^2*(q^k*r^k))*p^k :=
      mul_le_mul hcore hpp epos.le (by positivity)
    have htwo : L^2*(2/L^2)=2 := by field_simp
    rw [htwo] at hprod
    unfold speed
    rw [hqC,sub_sub_cancel,mul_pow,mul_pow]
    change 2 ≤ C^2*(q^k*(r^k*p^k))
    nlinarith only [hprod]
  have hv : 2 ≤ v k r := (by norm_num : (2:ℝ)≤3).trans (L3.trans d)
  have rdiff : r*(1-p) ≤ C*(q-r) := by
    obtain ⟨ξ,hξ,he⟩ := power_slope k hrq
    have h := mul_le_mul_of_nonneg_right
      (v_upper k (r0.le.trans hξ.1.le) (hξ.2.le.trans hq.2)) (sub_nonneg.mpr hrq.le)
    change v k ξ * (q-r) ≤ C*(q-r) at h
    rw [hqC,hr'] at he
    nlinarith only [he,h]
  have pdiff : 7/9 ≤ C*(1-p) := by
    have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ p) (k+1)
    have hb : 1-C*(1-p) ≤ p^(k+1) := by
      change 1+C*(p-1) ≤ _ at bern
      nlinarith only [bern]
    linarith only [hb,hpC,eupper]
  have gap : (7/18:ℝ) ≤ C^2*(q-r) := by
    have h := mul_le_mul_of_nonneg_left rdiff C0.le
    have hu := mul_le_mul_of_nonneg_left pdiff r0.le
    nlinarith only [h,hu,hr]
  have hsquare : 4 ≤ C^2 := by nlinarith
  have width : 1/(8*C^4) ≤ (q-r)/(2*(C^2+1)) := by
    have d1 : 0<8*C^4 := by positivity
    have d2 : 0<2*(C^2+1) := by positivity
    refine (div_le_div_iff₀ d1 d2).2 ?_
    have hm := mul_le_mul_of_nonneg_left gap (show 0≤8*C^2 by positivity)
    nlinarith only [hm,hsquare]
  let ε := 1-U k q
  let τ := 1-U k (U k q)
  have eps : ε = 2/(C*L) := by
    dsimp [ε,U]
    rw [hqC,sub_sub_cancel,sub_sub_cancel,mul_pow,hr',hpC]
    dsimp [L]
    field_simp
  have eps0 : 0 < ε := by rw [eps]; positivity
  have eps1 : ε < 1 := by
    have cv : 6 ≤ C*L := by nlinarith
    rw [eps]
    exact (div_lt_one (mul_pos C0 L0)).2 (by linarith)
  have epLow : 4/C^2 ≤ ε := by
    rw [eps]
    refine (div_le_div_iff₀ (by positivity) (mul_pos C0 L0)).2 ?_
    nlinarith only [mul_le_mul_of_nonneg_left CL C0.le]
  have epHi : C*ε ≤ 2/3 := by
    rw [eps]
    have he : C*(2/(C*L)) = 2/L := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) L3
  have tau : τ ≤ (2/3:ℝ)^(k+1) := by
    have h1 : U k q = 1-ε := by dsimp [ε]; ring
    have h : 1-C*ε ≤ (1-ε)^(k+1) := by
      have hh := one_add_mul_sub_le_pow (by linarith : -1 ≤ 1-ε) (k+1)
      change 1+C*((1-ε)-1) ≤ _ at hh
      nlinarith only [hh]
    have hn : 0 ≤ 1-(1-ε)^(k+1) :=
      sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    have hbound : 1-(1-ε)^(k+1) ≤ 2/3 := by linarith only [h,epHi]
    dsimp [τ,U]
    change 1-U k (U k q) ≤ _
    rw [h1]
    simpa only [U,sub_sub_cancel] using pow_le_pow_left₀ hn hbound (k+1)
  have tau' : τ < 1/(16*C^7) := by
    apply tau.trans_lt
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith only [hgeo]
  have gamma0 : 0 < 1/(8*C^4) := by positivity
  have gamma1 : 1/(8*C^4) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) (show 1≤C by linarith) 4
    norm_num at h
    linarith
  have coeff : 2*C+2+1/(8*C^4) ≤ 4*C := by linarith
  have point : U k (U k q)-U k q = ε-τ := by
    dsimp [ε,τ]
    ring
  have bound : (2*C+2+1/(8*C^4))*τ < (1/(8*C^4))*ε := by
    have one := mul_lt_mul_of_pos_left tau'
      (show 0 < 2*C+2+1/(8*C^4) by positivity)
    have two := mul_le_mul_of_nonneg_right coeff (show 0≤1/(16*C^7) by positivity)
    have three := mul_le_mul_of_nonneg_left epLow gamma0.le
    have compare : (4*C)*(1/(16*C^7)) < (1/(8*C^4))*(4/C^2) := by
      calc
        (4*C)*(1/(16*C^7)) = 1/(4*C^6) := by
          field_simp
          norm_num
        _ < 1/(2*C^6) := by
          apply one_div_lt_one_div_of_lt (by positivity)
          have hp : 0<C^6 := by positivity
          linarith
        _ = (1/(8*C^4))*(4/C^2) := by
          field_simp
          norm_num
    exact (one.trans_le two).trans (compare.trans_le three)
  apply bands_of_cut k hr hr' hrq hq1 hs hv width
  rw [point]
  change (2*C+2)*τ < (1/(8*C^4))*(ε-τ)
  linarith only [bound]

end MinimaxArity

namespace MinimaxArity

theorem linear_lower84 (c : ℕ) (hc : 84 ≤ c) {r s : ℝ}
    (hr : 1/2 ≤ r) (hr1 : r < 1) (hs : s = 1-r) (he : r^c = s) :
    3 ≤ (c : ℝ)*s := by
  have hc' : (84:ℝ) ≤ c := by exact_mod_cast hc
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hcs0 : (0:ℝ) ≤ c := by positivity
  have aux : Real.exp (-(s/r)) ≤ r := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s/r)) hr0.le
    have hrdiv : r*(s/r+1)=1 := by rw [hs]; field_simp; ring
    rwa [hrdiv] at h
  have aux' := pow_le_pow_left₀ (Real.exp_pos _).le aux c
  rw [← Real.exp_nat_mul,he] at aux'
  by_contra! hh
  have hsmall : s < 3/84 := by
    have h := mul_le_mul_of_nonneg_right hc' hs0.le
    linarith
  have hsmall' : (c:ℝ) * (-(s/r)) ≥ -(13/4) := by
    have h1 : (c:ℝ)*s ≤ (13/4)*r := by linarith
    have h2 := (div_le_iff₀ hr0).2 h1
    calc
      -(13/4:ℝ) ≤ -(((c:ℝ)*s)/r) := neg_le_neg h2
      _ = (c:ℝ)*(-(s/r)) := by ring
  have lower : Real.exp (-(13/4)) ≤ s :=
    (Real.exp_le_exp.mpr hsmall').trans aux'
  have upper : Real.exp (13/4) < 28 := by
    rw [show (13/4:ℝ)= (↑(3:ℕ))*1+1/4 by norm_num, Real.exp_add, Real.exp_nat_mul]
    have h1 : Real.exp 1 ^ (3:ℕ) < 21 := by
      have ht : Real.exp 1 < 11/4 := Real.exp_one_lt_d9.trans (by norm_num)
      exact (pow_lt_pow_left₀ ht (Real.exp_pos 1).le (by norm_num)).trans_le
        (by norm_num)
    have h2 : Real.exp (1/4) ≤ 4/3 := by
      convert Real.exp_bound_div_one_sub_of_interval (x := (1/4:ℝ))
        (by norm_num) (by norm_num) using 1
      norm_num
    calc
      Real.exp 1 ^ 3 * Real.exp (1/4) < 21 * Real.exp (1/4) :=
        mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ ≤ 21 * (4/3) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 28 := by norm_num
  have hnum : (1/28:ℝ) < Real.exp (-(13/4)) := by
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).2 upper
  linarith only [hnum.trans_le lower,hsmall]

theorem geometric84 (c : ℕ) (hc : 84 ≤ c) :
    16*(c:ℝ)^7*(2/3:ℝ)^c < 1 := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (84:ℝ) ≤ n := by exact_mod_cast hn
    have hx : (n:ℝ)+1 ≤ (85/84)*(n:ℝ) := by linarith
    have ha : ((n:ℝ)+1)^7 ≤ ((85/84)*(n:ℝ))^7 :=
      pow_le_pow_left₀ (by positivity) hx 7
    have hnum : (85/84:ℝ)^7*(2/3) ≤ 1 := by norm_num
    rw [Nat.cast_succ,pow_succ]
    calc
      16*((n:ℝ)+1)^7*((2/3:ℝ)^n*(2/3))
          ≤ 16*((85/84)*(n:ℝ))^7*((2/3:ℝ)^n*(2/3)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
          (by positivity)
      _ = (16*(n:ℝ)^7*(2/3:ℝ)^n)*((85/84:ℝ)^7*(2/3)) := by rw [mul_pow]; ring
      _ ≤ 16*(n:ℝ)^7*(2/3:ℝ)^n := mul_le_of_le_one_right (by positivity) hnum
      _ < 1 := ih


end MinimaxArity

open Set

namespace MinimaxArity

theorem large_bands84 (k : ℕ) (hk : 84 ≤ k+1) : HasBands k := by
  let f := fun x : ℝ => x^(k+1)+x
  have hlo : f (1/2) ≤ 1 := by
    have h := pow_le_one₀ (n:=k) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) ≤ 1 by norm_num)
    dsimp [f]
    rw [pow_succ]
    linarith
  have hhi : 1 ≤ f 1 := by simp [f]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show (1/2:ℝ)≤1 by norm_num)
    (show ContinuousOn f _ from (show Continuous f by fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f (1/2)) (f 1) from ⟨hlo,hhi⟩)
  have hr' : r^(k+1)=1-r := by dsimp [f] at he; linarith
  have hr1 : r < 1 := by
    rcases eq_or_lt_of_le hr.2 with h|h
    · subst r
      norm_num at hr'
    · exact h
  exact bands_of_large_parameters k (by omega) hr.1 hr1 hr'
    (linear_lower84 (k+1) hk hr.1 hr1 rfl hr') (geometric84 (k+1) hk)

end MinimaxArity

theorem h1_proof : OMA.R_mo_89219_R1.H1 := by
  intro k hk
  left
  change MinimaxArity.HasBands k
  by_cases small : k ≤ 31
  · exact MinimaxSmall.hasBands_small k hk small
  by_cases moderate : k ≤ 82
  · exact MinimaxModerate.hasBands_moderate k (by omega) moderate
  exact MinimaxArity.large_bands84 k (by omega)
end H1_Part

-- === H2 (by @Oceanswave) ===
namespace H2_Part
/-!
# Nonvanishing of all minimax integral second differences

For an integer branching factor c ≥ 2, put W(x) = (1-(1-x)^c)/c.
In this coordinate the negative central difference at every positive depth
is A W^k (1+c Q(W)) with A a positive integer and Q an integer polynomial.
The moments of W satisfy M(j+1)/M(j)=(j+1)/(1+c(j+1)). Consequently
the integral divided by A M(k) is one modulo c in the ring of fractions
with denominators congruent to one modulo c. This proves it is nonzero.

Source https://mathoverflow.net/questions/89219
Credit @Oceanswave
-/

namespace MinimaxArithmetic
open Polynomial

/-- The error after the linear term of an integral power is a multiple of the square. -/
theorem power_remainder {R : Type*} [CommRing R] (u : R) (n : ℕ) :
    ∃ q : R, (1+u)^n = 1 + n*u + u^2*q := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨n+q+u*q,?_⟩
    rw [pow_succ,hq]
    push_cast
    ring

noncomputable def step (c : ℕ) (z : ℤ[X]) := (1-(1-z)^c)^c
noncomputable def encoded (c : ℕ) : ℕ → ℤ[X]
  | 0 => ((c:ℤ[X])*X)^c
  | n+1 => step c (encoded c n)

/-- In the coordinate W = (1-(1-x)^c)/c, each iterate is a positive
integer times a monomial, times an integer polynomial congruent to one modulo c. -/
theorem shape (c n : ℕ) (hc : 2 ≤ c) :
    ∃ (a : ℤ) (k : ℕ) (Q : ℤ[X]), 0 < a ∧ (c:ℤ)^2 ∣ a ∧
      encoded c n = C a*X^k*(1+(c:ℤ[X])*Q) := by
  have hpos : (0:ℤ) < c := by exact_mod_cast (by omega : 0<c)
  induction n with
  | zero =>
    refine ⟨(c:ℤ)^c,c,0,pow_pos hpos _,pow_dvd_pow _ hc,?_⟩
    simp [encoded,mul_pow]
  | succ n ih =>
    obtain ⟨a,k,Q,ha,⟨b,hb⟩,hF⟩ := ih
    let U : ℤ[X] := 1+(c:ℤ[X])*Q
    let Y := encoded c n
    have hy : Y = C a*X^k*U := hF
    obtain ⟨q,hq⟩ := power_remainder (-Y) c
    let V := Q-C b*X^k*U^2*q
    have hca : C a = (c:ℤ[X])^2*C b := by simp [hb]
    have hh : 1-(1-Y)^c = C ((c:ℤ)*a)*X^k*(1+(c:ℤ[X])*V) := by
      rw [sub_eq_add_neg 1 Y,hq,hy,map_mul,map_natCast]
      dsimp only [V,U]
      rw [hca]
      ring
    obtain ⟨s,hs⟩ := power_remainder ((c:ℤ[X])*V) c
    let W : ℤ[X] := (c:ℤ[X])*V+(c:ℤ[X])*V^2*s
    have hw : (1+(c:ℤ[X])*V)^c = 1+(c:ℤ[X])*W := by rw [hs]; dsimp only [W]; ring
    refine ⟨((c:ℤ)*a)^c,k*c,W,pow_pos (mul_pos hpos ha) _,?_,?_⟩
    · exact (pow_dvd_pow (c:ℤ) hc).trans (by rw [mul_pow]; exact dvd_mul_right _ _)
    · change (1-(1-Y)^c)^c = _
      rw [hh,mul_pow,mul_pow,hw,← pow_mul,map_pow]

theorem step_square (c : ℕ) (hc : 2 ≤ c) (Y : ℤ[X]) :
    ∃ B, step c Y = Y^2*B := by
  obtain ⟨q,hq⟩ := power_remainder (-Y) c
  have h : 1-(1-Y)^c = Y*(c-Y*q) := by rw [sub_eq_add_neg 1 Y,hq]; ring
  refine ⟨Y^(c-2)*(c-Y*q)^c,?_⟩
  rw [step,h,mul_pow,← mul_assoc,← pow_add,show 2+(c-2)=c by omega]

theorem difference_shape (c n : ℕ) (hc : 2 ≤ c) :
    ∃ (a : ℤ) (k : ℕ) (Q : ℤ[X]), 0 < a ∧
      encoded c n + encoded c (n+2) - 2*encoded c (n+1) = C a*X^k*(1+(c:ℤ[X])*Q) := by
  let Y := encoded c n
  obtain ⟨a,k,Q,ha,⟨b,hb⟩,hy⟩ := shape c n hc
  obtain ⟨B,h1⟩ := step_square c hc Y
  obtain ⟨D,h2⟩ := step_square c hc (step c Y)
  let U : ℤ[X] := 1+(c:ℤ[X])*Q
  have he : Y = C a*X^k*U := hy
  let L := Y^2*B^2*D-2*B
  refine ⟨a,k,Q+(c:ℤ[X])*C b*X^k*U^2*L,ha,?_⟩
  change Y + step c (step c Y) - 2*step c Y = _
  have main : Y + step c (step c Y) - 2*step c Y = Y+Y^2*L := by
    rw [h2,h1]
    dsimp only [L]
    ring
  rw [main,he]
  have hca : C a = (c:ℤ[X])^2*C b := by simp [hb]
  rw [hca]
  dsimp only [U]
  ring

end MinimaxArithmetic

namespace MinimaxArithmetic
open MeasureTheory Polynomial

noncomputable def coord (c : ℕ) (x : ℝ) := (1-(1-x)^c)/c
noncomputable def moment (c j : ℕ) := ∫ x in (0:ℝ)..1, (coord c x)^j

theorem coord_cont (c : ℕ) : Continuous (coord c) := by unfold coord; fun_prop

/-- Integrating the derivative of (1-x) W(x)^(j+1) gives a beta moment recurrence. -/
theorem beta_step (c j : ℕ) (hc : 2 ≤ c) :
    (1+(c:ℝ)*(j+1))*moment c (j+1) = (j+1)*moment c j := by
  have hc0 : (c:ℝ) ≠ 0 := by exact_mod_cast (by omega : c≠0)
  have hcoord (x : ℝ) : HasDerivAt (coord c) ((1-x)^(c-1)) x := by
    have h := ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow c)).div_const (c:ℝ)
    convert h using 1 <;> try rfl
    change (1-x)^(c-1) = (0-(c:ℝ)*(1-x)^(c-1)*(0-1))/c
    field_simp
    ring
  let D := fun x : ℝ => ((j:ℝ)+1)*(coord c x)^j - (1+(c:ℝ)*(j+1))*(coord c x)^(j+1)
  have hD (x : ℝ) : HasDerivAt (fun x : ℝ => (1-x)*(coord c x)^(j+1)) (D x) x := by
    have h := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).mul ((hcoord x).pow (j+1))
    convert h using 1 <;> try rfl
    change ((j:ℝ)+1)*coord c x^j - (1+c*(j+1))*coord c x^(j+1) =
      (0-1)*coord c x^(j+1)+(1-x)*((↑(j+1):ℝ)*coord c x^(j+1-1)*(1-x)^(c-1))
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    have hx : (1-x)*(1-x)^(c-1) = 1-(c:ℝ)*coord c x := by
      rw [← pow_succ',show c-1+1=c by omega,coord]
      field_simp
      ring
    rw [pow_succ (coord c x) j]
    linear_combination -(((j:ℝ)+1)*(coord c x)^j)*hx
  have hcont : Continuous D := by
    exact (((coord_cont c).pow j).const_mul _).sub (((coord_cont c).pow (j+1)).const_mul _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun x _ => hD x) (hcont.intervalIntegrable _ _)
  change (∫ x in (0:ℝ)..1, ((j:ℝ)+1)*(coord c x)^j-(1+(c:ℝ)*(j+1))*(coord c x)^(j+1)) = _ at h
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  · have h0 : coord c 0 = 0 := by simp [coord]
    simp only [h0,zero_pow (Nat.succ_ne_zero _),mul_zero,sub_self,zero_mul,sub_zero] at h
    unfold moment
    linarith
  all_goals apply Continuous.intervalIntegrable; apply Continuous.const_mul; exact (coord_cont _).pow _

theorem moment_pos (c : ℕ) (hc : 2 ≤ c) (j : ℕ) : 0 < moment c j := by
  induction j with
  | zero => simp [moment]
  | succ j ih =>
    have h := beta_step c j hc
    have hp : 0 < ((j:ℝ)+1) * moment c j := mul_pos (by positivity) ih
    exact (pos_of_mul_pos_right (h.symm ▸ hp) (by positivity))

/-- Rational numbers representable with an integer denominator equal to one modulo c. -/
def regular (c : ℕ) (r : ℝ) : Prop := ∃ a b : ℤ, r*(1+(c:ℝ)*b) = a

theorem regular_int (c : ℕ) (a : ℤ) : regular c a :=
  ⟨a,0,by simp⟩

theorem regular_add {c : ℕ} {x y : ℝ} (hx : regular c x) (hy : regular c y) :
    regular c (x+y) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨d,e,g⟩ := hy
  refine ⟨a*(1+c*e)+d*(1+c*b),b+e+c*b*e,?_⟩
  push_cast
  linear_combination (1+(c:ℝ)*e)*h+(1+(c:ℝ)*b)*g

theorem regular_mul {c : ℕ} {x y : ℝ} (hx : regular c x) (hy : regular c y) :
    regular c (x*y) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨d,e,g⟩ := hy
  refine ⟨a*d,b+e+c*b*e,?_⟩
  push_cast
  linear_combination (y*(1+(c:ℝ)*e))*h+(a:ℝ)*g

theorem unit_ne_zero {c : ℕ} (hc : 2 ≤ c) {x : ℝ} (hx : regular c x) : 1+(c:ℝ)*x ≠ 0 := by
  obtain ⟨a,b,h⟩ := hx
  intro hz
  have eq : (1:ℝ) = (c:ℝ)*(-a-b) := by linear_combination (1+(c:ℝ)*b)*hz-(c:ℝ)*h
  have hi : (1:ℤ) = (c:ℤ)*(-a-b) := by exact_mod_cast eq
  have dv : (c:ℤ) ∣ 1 := ⟨_,hi⟩
  have := Int.le_of_dvd (by decide : (0:ℤ)<1) dv
  omega

theorem regular_ratio (c k j : ℕ) (hc : 2 ≤ c) :
    regular c (moment c (k+j)/moment c k) := by
  have hpos := moment_pos c hc k
  induction j with
  | zero => simpa [hpos.ne'] using regular_int c 1
  | succ j ih =>
    let m := k+j
    have he := beta_step c m hc
    have den : (1+(c:ℝ)*(m+1)) ≠ 0 := by positivity
    have heq : moment c (k+(j+1))/moment c k =
        (moment c (k+j)/moment c k)*(((m:ℝ)+1)/(1+(c:ℝ)*(m+1))) := by
      change moment c (m+1)/moment c k = (moment c m/moment c k)*_
      field_simp [den,hpos.ne']
      linear_combination he
    rw [heq]
    apply regular_mul ih
    refine ⟨(m:ℤ)+1,(m:ℤ)+1,?_⟩
    push_cast
    field_simp

end MinimaxArithmetic

namespace MinimaxArithmetic
open MeasureTheory Polynomial

noncomputable def atCoord (c : ℕ) (P : ℤ[X]) (x : ℝ) := P.eval₂ (Int.castRingHom ℝ) (coord c x)

theorem eval_cont (c : ℕ) (P : ℤ[X]) : Continuous (atCoord c P) := by
  change Continuous (fun x => P.eval₂ (Int.castRingHom ℝ) (coord c x))
  simp_rw [eval₂_eq_sum_range]
  apply continuous_finsetSum
  intro i _
  exact ((coord_cont _).pow _).const_mul _

/-- Dividing any higher weighted moment by the leading moment introduces only
denominators congruent to one modulo the branching factor. -/
theorem regular_weighted (c k : ℕ) (hc : 2 ≤ c) (Q : ℤ[X]) :
    regular c ((∫ x in (0:ℝ)..1, coord c x^k * atCoord c Q x)/moment c k) := by
  have point (x : ℝ) : coord c x^k * atCoord c Q x =
      ∑ j ∈ Finset.range (Q.natDegree+1), (Q.coeff j:ℝ)*coord c x^(k+j) := by
    simp only [atCoord,eval₂_eq_sum_range,Finset.mul_sum,Int.coe_castRingHom,pow_add]
    apply Finset.sum_congr rfl
    intros
    ring
  simp_rw [point]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul,Finset.sum_div,mul_div_assoc]
    apply Finset.sum_induction
    · exact fun _ _ => regular_add
    · simpa using regular_int c 0
    · intro j _
      exact regular_mul (regular_int _ _) (regular_ratio c k j hc)
  · intro j _
    exact (((coord_cont c).pow _).const_mul _).intervalIntegrable _ _

theorem integral_shape_ne (c k : ℕ) (hc : 2 ≤ c) (a : ℤ) (ha : 0 < a) (Q : ℤ[X]) :
    (∫ x in (0:ℝ)..1, atCoord c (C a*X^k*(1+(c:ℤ[X])*Q)) x) ≠ 0 := by
  let w := ∫ x in (0:ℝ)..1, coord c x^k * atCoord c Q x
  have hreg := regular_weighted c k hc Q
  have hm := moment_pos c hc k
  have hn := unit_ne_zero hc hreg
  have piece (x : ℝ) : atCoord c (C a*X^k*(1+(c:ℤ[X])*Q)) x =
      (a:ℝ)*(coord c x^k + c*(coord c x^k*atCoord c Q x)) := by
    simp only [atCoord,eval₂_mul,eval₂_add,eval₂_pow,eval₂_C,eval₂_X,eval₂_one,eval₂_natCast,Int.coe_castRingHom]
    ring
  simp_rw [piece]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
  · change (a:ℝ)*(moment c k+c*w) ≠ 0
    apply mul_ne_zero (by exact_mod_cast ha.ne')
    intro h
    apply hn
    change 1+(c:ℝ)*(w/moment c k) = 0
    field_simp [hm.ne']
    linarith
  · exact ((coord_cont c).pow k).intervalIntegrable _ _
  · exact ((((coord_cont c).pow k).mul (eval_cont _ _)).const_mul _).intervalIntegrable _ _

noncomputable def iterPoly (c n : ℕ) : ℤ[X] := (step c)^[n] X

theorem at_encoded (c n : ℕ) (hc : 2 ≤ c) (x : ℝ) :
    atCoord c (encoded c n) x = (iterPoly c (n+1)).eval₂ (Int.castRingHom ℝ) x := by
  have hn : (c:ℝ) ≠ 0 := by exact_mod_cast (by omega : c≠0)
  induction n with
  | zero =>
    simp only [iterPoly,Nat.zero_add,Function.iterate_one,encoded,step,atCoord,eval₂_pow,eval₂_mul,eval₂_natCast,eval₂_X,eval₂_one,eval₂_sub,coord]
    field_simp
  | succ n ih =>
    rw [show iterPoly c (n+1+1) = step c (iterPoly c (n+1)) from Function.iterate_succ_apply' _ _ _]
    change atCoord c (step c (encoded c n)) x = (step c (iterPoly c (n+1))).eval₂ (Int.castRingHom ℝ) x
    simp only [atCoord,step,eval₂_pow,eval₂_sub,eval₂_one] at *
    rw [ih]

theorem nonzero_integral (c n : ℕ) (hc : 2 ≤ c) (hn : 1 ≤ n) :
    (∫ x in (0:ℝ)..1, (iterPoly c (n+1) + iterPoly c (n+1) -
      iterPoly c n - iterPoly c (n+2)).eval₂ (Int.castRingHom ℝ) x) ≠ 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨a,k,Q,ha,hQ⟩ := difference_shape c m hc
  have hnz := integral_shape_ne c k hc a ha Q
  rw [← hQ] at hnz
  have point (x : ℝ) : (iterPoly c (m+1+1)+iterPoly c (m+1+1)-iterPoly c (m+1)-
      iterPoly c (m+1+2)).eval₂ (Int.castRingHom ℝ) x =
      -atCoord c (encoded c m + encoded c (m+2)-2*encoded c (m+1)) x := by
    simp only [eval₂_sub,eval₂_add,atCoord,eval₂_mul,eval₂_ofNat]
    change _ = -(atCoord c (encoded c m) x + atCoord c (encoded c (m+2)) x -
      2*atCoord c (encoded c (m+1)) x)
    simp only [at_encoded c _ hc]
    ring
  simp_rw [point,intervalIntegral.integral_neg]
  exact neg_ne_zero.mpr hnz

theorem certificate (P : ℤ[X]) :
    (∫ x in (0:ℝ)..1, P.eval₂ (Int.castRingHom ℝ) x) *
      ((∏ i ∈ Finset.range (P.natDegree+1), ((i:ℤ)+1) : ℤ) : ℝ) =
      ((∑ j ∈ Finset.range (P.natDegree+1), P.coeff j *
        ∏ i ∈ (Finset.range (P.natDegree+1)).erase j, ((i:ℤ)+1) : ℤ) : ℝ) := by
  simp_rw [Polynomial.eval₂_eq_sum_range]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul,integral_pow]
    have prod_eq := Finset.mul_prod_erase (Finset.range (P.natDegree+1)) (fun i => (i:ℝ)+1) (a := j) hj
    rw [← prod_eq]
    simp only [one_pow,zero_pow (Nat.succ_ne_zero j),sub_zero]
    field_simp
    rfl
  · intro j _
    exact ((continuous_id.pow j).const_mul _).intervalIntegrable _ _

end MinimaxArithmetic

open MinimaxArithmetic Polynomial in
theorem h2_proof : OMA.R_mo_89219_R1.H2 := by
  intro c n hc hn
  let P := iterPoly c (n+1) + iterPoly c (n+1) - iterPoly c n - iterPoly c (n+2)
  change (∑ j ∈ Finset.range (P.natDegree+1), P.coeff j *
    ∏ i ∈ (Finset.range (P.natDegree+1)).erase j, ((i:ℤ)+1)) ≠ 0
  intro h
  have eq := certificate P
  rw [h,Int.cast_zero] at eq
  have hp : (0:ℤ) < ∏ i ∈ Finset.range (P.natDegree+1), ((i:ℤ)+1) :=
    Finset.prod_pos (fun _ _ => by positivity)
  exact (mul_ne_zero (nonzero_integral c n hc hn) (by exact_mod_cast hp.ne')) eq
end H2_Part

-- === H3 (by @Oceanswave) ===
namespace H3_Part
/-!
# Strict concavity of the binary minimax integrals at every positive depth

Fold the two sides of the fixed point together using the coordinates (z^2)
and (1-z). Their common iterate is U(z)=2z²-z⁴ on [r,1], where r²=1-r.
Integrating by parts expresses the second difference as the integral of an
explicit polynomial score against the derivative of U iterated n+2 times.

The score is nonnegative up to 4/5, at least 1/100 on [17/25,39/50], and
at least −1/10 on [4/5,1]. The integer interpolation coefficients verify
these bounds in the kernel. At depth three the image of the middle interval
is more than ten times as long as the image of the tail. Concavity preserves
that inequality under every subsequent iteration, giving a positive integral.
The all-arity argument uses U(z)=1-(1-z^c)^c. Its derivative decreases
on [r,1] by Bernoulli's inequality, so the same interval comparison
applies in every arity. For c=3 a rational interval checker verifies the
score bounds. A divided-difference factorization controls the fixed point.
Source https://mathoverflow.net/questions/89219
Credit @Oceanswave
-/

namespace MinimaxBinary
open Set MeasureTheory intervalIntegral OMA.S_mo_89219
noncomputable def U (z : ℝ) := 2*z^2-z^4
noncomputable def B (n : ℕ) := U^[n]
noncomputable def speed (z : ℝ) := 4*z*(1-z^2)
noncomputable def J : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun z => speed (B n z)*J n z
noncomputable def r := (Real.sqrt 5-1)/2

theorem r_bounds : 3/5 ≤ r ∧ r ≤ 17/25 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  dsimp [r]
  constructor <;> nlinarith [Real.sqrt_nonneg 5]
theorem r_eq : r^2=1-r := by
  dsimp [r]; nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
theorem U_r : U r=r := by
  unfold U
  rw [show r^4=(r^2)^2 by ring,r_eq]
  nlinarith only [r_eq]
theorem U_one : U 1=1 := by norm_num [U]
theorem U_step (n : ℕ) (z : ℝ) : B (n+1) z=U (B n z) := Function.iterate_succ_apply' _ _ _
theorem B_add (i n : ℕ) (z : ℝ) : B i (B n z)=B (i+n) z :=
  (Function.iterate_add_apply _ _ _ _).symm
theorem B_r (n : ℕ) : B n r=r := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_r]
theorem B_one (n : ℕ) : B n 1=1 := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_one]
theorem B_cont (n : ℕ) : Continuous (B n) := (show Continuous U by unfold U; fun_prop).iterate _
theorem J_cont (n : ℕ) : Continuous (J n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ((show Continuous speed by unfold speed; fun_prop).comp (B_cont n)).mul ih
theorem B_deriv (n : ℕ) (z : ℝ) : HasDerivAt (B n) (J n z) z := by
  induction n with
  | zero => exact hasDerivAt_id _
  | succ n ih =>
    have h (v : ℝ) : HasDerivAt U (speed v) v := by
      convert (((hasDerivAt_id v).pow 2).const_mul 2).sub ((hasDerivAt_id v).pow 4) using 1 <;> try rfl
      simp [speed]; ring
    rw [show B (n+1) = U ∘ B n from funext (U_step n)]
    exact (h (B n z)).comp z ih

theorem U_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : U a ≤ U b := by
  have aa := mul_self_le_mul_self ha (hab.trans hb)
  have bb := mul_self_le_mul_self (ha.trans hab) hb
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ a+b))
    (show 0 ≤ 2-a^2-b^2 by nlinarith only [aa,bb])
  unfold U; linarith only [h]
theorem B_mem (n : ℕ) {z : ℝ} (hz : z ∈ Icc r 1) : B n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r ▸ U_le _ _ (by linarith [r_bounds.1]) ih.1 ih.2,
      U_one ▸ U_le _ _ (by linarith [r_bounds.1,ih.1]) ih.2 le_rfl⟩
theorem B_order (n : ℕ) {x y : ℝ} (hx : r ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    B n x ≤ B n y := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [U_step,U_step]
    exact U_le _ _ (by linarith [(B_mem n ⟨hx,hxy.trans hy⟩).1,r_bounds.1]) ih (B_mem n ⟨hx.trans hxy,hy⟩).2
theorem J_nonneg (n : ℕ) {z : ℝ} (hz : z ∈ Icc r 1) : 0 ≤ J n z := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have mem := B_mem n hz
    have hp : 0 ≤ B n z := by linarith [r_bounds.1,mem.1]
    have h := mul_self_le_mul_self hp mem.2
    exact mul_nonneg (mul_nonneg (by positivity) (by nlinarith [h] : 0≤1-(B n z)^2)) ih

theorem U_lt_one {z : ℝ} (ha : r ≤ z) (hb : z < 1) : U z < 1 := by
  have h : 0 < (1-z^2)^2 := by
    apply sq_pos_of_pos
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1+z by linarith [r_bounds.1])]
  unfold U; linarith only [h]
theorem B_lt_one (n : ℕ) {z : ℝ} (ha : r ≤ z) (hb : z < 1) : B n z < 1 := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [U_step]; exact U_lt_one (B_mem n ⟨ha,hb.le⟩).1 ih

/-- The middle interval remains more than ten times as long as the upper tail
after three applications of U and after every subsequent application. -/
theorem separation (n : ℕ) : 10*(1-B (3+n) (4/5)) < B (3+n) (39/50)-B (3+n) (17/25) := by
  induction n with
  | zero => norm_num [B,Function.iterate_succ_apply',U]
  | succ n ih =>
    let a := B (3+n) (17/25)
    let b := B (3+n) (39/50)
    let t := B (3+n) (4/5)
    have ha : 3/5 ≤ a := r_bounds.1.trans (B_mem _ ⟨r_bounds.2,by norm_num⟩).1
    have ab : a ≤ b := B_order _ r_bounds.2 (by norm_num) (by norm_num)
    have bt : b ≤ t := B_order _ (by linarith [r_bounds.2]) (by norm_num) (by norm_num)
    have ht : t < 1 := B_lt_one _ (by linarith [r_bounds.2]) (by norm_num)
    have ta : 0 < speed t := by
      dsimp [speed]; apply mul_pos (by linarith) ; nlinarith [mul_pos (sub_pos.mpr ht) (show 0<1+t by linarith)]
    have bb : 9/25 ≤ b*b := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/5) (ha.trans ab)]
    have aa : 9/25 ≤ a*a := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/5) ha]
    have cross : a*a ≤ a*b := mul_le_mul_of_nonneg_left ab (by linarith)
    have sl : (b-a)*speed b ≤ U b-U a := by
      dsimp [U,speed]
      nlinarith only [mul_nonneg (sq_nonneg (b-a)) (show 0≤a^2+2*a*b+3*b^2-2 by nlinarith only [aa,bb,cross])]
    have cross2 : b*b ≤ b*t := mul_le_mul_of_nonneg_left bt (by linarith)
    have tt := mul_self_le_mul_self (by linarith : 0≤b) bt
    have dec : speed t ≤ speed b := by
      dsimp [speed]
      nlinarith only [mul_nonneg (sub_nonneg.mpr bt) (show 0≤b^2+b*t+t^2-1 by nlinarith only [bb,cross2,tt])]
    have tail : 1-U t ≤ (1-t)*speed t := by
      dsimp [U,speed]
      nlinarith only [mul_nonneg (sq_nonneg (1-t)) (show 0≤(1+t)*(3*t-1) by apply mul_nonneg <;> linarith)]
    have mult := mul_lt_mul_of_pos_right ih ta
    have more := mul_le_mul_of_nonneg_left dec (sub_nonneg.mpr ab)
    rw [Nat.add_succ,U_step,U_step,U_step]
    change 10*(1-U t) < U b-U a
    change (10*(1-t))*speed t < (b-a)*speed t at mult
    linarith only [mult,more,sl,tail]

end MinimaxBinary

namespace MinimaxBinary
noncomputable def P (z : ℝ) := U (U z)^2-2*U z^2+z^2
noncomputable def Q (z : ℝ) := U (U z)-2*U z+z
noncomputable def score (w z : ℝ) := 2*w*P z-Q z
noncomputable def mixPoly : List ℕ → ℝ → ℝ
  | [] , _ => 0
  | [n], _ => n
  | n::m::l, t => (n:ℝ)*(1-t)+t*mixPoly (m::l) t

private theorem mix_nonneg (s : List ℕ) (t : ℝ) (hl : 0≤t) (hr : t≤1) : 0 ≤ mixPoly s t := by
  induction s with
  | nil => exact le_rfl
  | cons a l ih =>
    cases l with
    | nil => exact Nat.cast_nonneg _
    | cons b tail =>
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr hr)) (mul_nonneg hl ih)

private theorem left_factor {z : ℝ} (hz : r ≤ z) (h1 : z ≤ 1) : 0 ≤ U z-z := by
  have hz0 : 0≤z := by linarith [r_bounds.1]
  have e := mul_self_le_mul_self (by linarith [r_bounds.1] : 0≤r) hz
  have h : 0≤z^2+z-1 := by nlinarith only [r_eq,hz,e]
  dsimp [U]
  nlinarith only [mul_nonneg (mul_nonneg hz0 (sub_nonneg.mpr h1)) h]

private theorem piece0 (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) :
    0 ≤ score (3/5) z := by
  let t := (z-(3/5))/((4/5)-(3/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [34513600693032081509,184450773007003702743,131866267966613018821,11332876240218675338,6929481641756436988,31936348962104823128,36529954781596425043,33664548538021118073,32658015333748342443,32816450562813106768,32940401572762289278,32947368983285725738,32939117504043601733,32937243443365015763,32937406941831488363,32937529666173259283,32937542542412457053,32937539896742490293,32937539061395235953,32937539010849183503,32937539023627387823,32937539026454428943,32937539026624309433,32937539026607557193,32937539026603490093,32937539026603123931,32937539026603105619,32937539026603105115,32937539026603105109]
  have val := mix_nonneg co t ht ht'

  have ident : (186264514923095703125:ℝ)*score (3/5) z = (U z-z)*mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  have pos := mul_nonneg (left_factor hzr (by linarith)) val
  linarith only [ident,pos]

private theorem lowFirst (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) : 0 ≤ score (3/5) z := by

  exact piece0 z (by linarith) hb hzr

private theorem piece1 (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) :
    0 ≤ score (1) z := by
  let t := (z-(3/5))/((4/5)-(3/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [24848913345431266753,73275975340713473831,44200996487731683357,2692290533848933446,2219245345429228996,10828732938540149376,12347902916293860431,11378368901508341441,11041176314862728731,11094121826601764756,11135483995933783926,11137810128217637746,11135059736862190161,11134435049969328171,11134489549458152371,11134530457572076011,11134534749651808601,11134533867761819681,11134533589312734901,11134533572464050751,11134533576723452191,11134533577665799231,11134533577722426061,11134533577716841981,11134533577715486281,11134533577715364227,11134533577715358123,11134533577715357955,11134533577715357953]
  have val := mix_nonneg co t ht ht'

  have ident : (37252902984619140625:ℝ)*score (1) z = (U z-z)*mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  have pos := mul_nonneg (left_factor hzr (by linarith)) val
  linarith only [ident,pos]

private theorem lowSecond (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) : 0 ≤ score (1) z := by

  exact piece1 z (by linarith) hb hzr

theorem low_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : r≤z) (hb : z≤4/5) :
    0 ≤ score w z := by
  have h0 := lowFirst z (r_bounds.1.trans ha) hb ha
  have h1 := lowSecond z (r_bounds.1.trans ha) hb ha
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

private theorem piece2 (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) :
    1/100 ≤ score (3/5) z := by
  let t := (z-(17/25))/((39/50)-(17/25))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [17822570191207779407922920584451987827182746434797568,156558804210098369663458739427144161021347661912997888,130675919865662210623642675370845902475987355422425088,40821235314150141334460790920490596238342892277465088,37154940292079061527143432149252748138854152130265088,48669809246362097697904610319270034431639327067865088,49946897534791551581718605559390922153905394011865088,49365383231318187823751004515622500112717615451865088,49271052162890569046920357128069673575307055451865088,49288655245541280044487760026396257005655855451865088,49293054271435664679701045414399016279332655451865088,49292789737019703547588440711904392686884655451865088,49292643905411612117876469757400419380004655451865088,49292638634744975830383039090741912116004655451865088,49292641461858003499434730321544610036004655451865088,49292641825424621787483359048935927316004655451865088,49292641810430875020998233006537570641004655451865088,49292641803530330989385985514943842641004655451865088,49292641803083490812247843568648042641004655451865088,49292641803121267331670510076724542641004655451865088,49292641803129127996503322347606855141004655451865088,49292641803129501027558717071305605141004655451865088,49292641803129475111161622700547011391004655451865088,49292641803129470532540257360341933266004655451865088,49292641803129470292857311533977797523817155451865088,49292641803129470294410439943831313148817155451865088,49292641803129470295455944812505019203504655451865088,49292641803129470295532679109708083168348405451865088,49292641803129470295535879906240714088758561701865088,49292641803129470295535966043058646217664811701865088,49292641803129470295535967533293974891981217951865088,49292641803129470295535967548493159309705827326865088,49292641803129470295535967548563008502801988215536963]
  have val := mix_nonneg co t ht ht'

  have ident : (5820766091346740722656250000000000000000000000000000000:ℝ)*(score (3/5) z-(1/100)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem middleFirst (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) : 1/100 ≤ score (3/5) z := by

  exact piece2 z (by linarith) hb

private theorem piece3 (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) :
    1/100 ≤ score (1) z := by
  let t := (z-(17/25))/((39/50)-(17/25))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [24178238670427228004315973528150662609060915478265856,80659518796653220834244579809048053673782553970999296,58457250306675286262639225123615300825329118474141696,24673441959139549770411930306830198746114297425821696,24828685201519077503910310716417582712951384043421696,29058860210248934144164036773090011477213109022621696,29472207279520905490852035186463640717968464670621696,29267336834873622128821168171874166704239205150621696,29235105959305401994552098209356557858435685150621696,29241064386942471676032899175465419001885285150621696,29242547806894444085361806804799672093110885150621696,29242460286174855214338594820634797562294885150621696,29242411616256266868810418304550139793334885150621696,29242409851612426456735785165663970705334885150621696,29242410793614880292891850211348203345334885150621696,29242410914795309064231546115270309105334885150621696,29242410909797315865188619477927888130334885150621696,29242410907497134521317870314063312130334885150621696,29242410907348187795605156331964712130334885150621696,29242410907360779968746045167990212130334885150621696,29242410907363400190356982591617649630334885150621696,29242410907363524534042114166183899630334885150621696,29242410907363515895243082709264368380334885150621696,29242410907363514369035960929196009005334885150621696,29242410907363514289141645653741297091272385150621696,29242410907363514289659355123692468966272385150621696,29242410907363514290007856746583704317834885150621696,29242410907363514290033434845651392306116135150621696,29242410907363514290034501777828935946252853900621696,29242410907363514290034530490101579989221603900621696,29242410907363514290034530986846689547327072650621696,29242410907363514290034530991913084353235275775621696,29242410907363514290034530991936367417600662738512321]
  have val := mix_nonneg co t ht ht'

  have ident : (1164153218269348144531250000000000000000000000000000000:ℝ)*(score (1) z-(1/100)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem middleSecond (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) : 1/100 ≤ score (1) z := by

  exact piece3 z (by linarith) hb

theorem middle_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : 17/25≤z) (hb : z≤39/50) :
    1/100 ≤ score w z := by
  have h0 := middleFirst z ha hb
  have h1 := middleSecond z ha hb
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

private theorem piece4 (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 9/10) :
    -1/10 ≤ score (3/5) z := by
  let t := (z-(4/5))/((9/10)-(4/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [28112244364459648229134521335808,18988655303123396501585096867840,11359767489275965739050469425152,13640477458309954557674145185792,15865328240167161522099293519872,15890301508504066555089180950528,15734189192402508530801151311872,15729260272874256027362835562496,15736595970925035921059029712896,15736780127661783588532645789696,15736442187315278148635539275776,15736416484630368427517774135296,15736427314075481048886663970816,15736429228434845858202875068416,15736429139838869612629108719616,15736429085487538585453168951296,15736429081038291655523691298816,15736429081447053339715950247936,15736429081557068509597338075136,15736429081564154895287808065536,15736429081563749574186423648256,15736429081563641231418327924736,15736429081563633095628760662016,15736429081563632992357562761216,15736429081563633028787094639616,15736429081563633032905190167552,15736429081563633033158985450496,15736429081563633033169556300800,15736429081563633033169867905280,15736429081563633033169874371840,15736429081563633033169874462272,15736429081563633033169874463040,15736429081563633033169874463043]
  have val := mix_nonneg co t ht ht'

  have ident : (250000000000000000000000000000000:ℝ)*(score (3/5) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece5 (z : ℝ) (ha : 9/10 ≤ z) (hb : z ≤ 1) :
    -1/10 ≤ score (3/5) z := by
  let t := (z-(9/10))/((1)-(9/10))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [15736429081563633033169874463043,6307121019743441686476177052707,16870266494484255386018887087795,25389699129247947838475969148115,25689032286177882509778237929595,25021475805991019207208413976027,24981612658785014415931135064843,25004133250565902895261770959275,25000844601056038388162084538175,24999502491150110002346127663775,24999869840111322107610544482095,25000006521486554639704556431055,25000006188510734899794946905575,25000000714271991423353929336775,24999999942599439255581995219575,24999999976352849857933986558615,24999999997787481114116953612585,25000000000071069135238030868425,25000000000038963669656318623225,25000000000004218486582291406425,25000000000000150455855513122545,24999999999999983047151784927505,24999999999999996837951121192225,24999999999999999723689983021825,24999999999999999983678892584725,24999999999999999999293900132917,24999999999999999999977135176933,24999999999999999999999448299205,24999999999999999999999990331885,24999999999999999999999999883405,24999999999999999999999999999133,24999999999999999999999999999997,25000000000000000000000000000000]
  have val := mix_nonneg co t ht ht'

  have ident : (250000000000000000000000000000000:ℝ)*(score (3/5) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem tailFirst (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 1) : -1/10 ≤ score (3/5) z := by

  by_cases hpiece4 : z ≤ 9/10
  · exact piece4 z (by linarith) hpiece4

  exact piece5 z (by linarith) hb

private theorem piece6 (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 17/20) :
    -1/10 ≤ score (1) z := by
  let t := (z-(4/5))/((17/20)-(4/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [25993546088341297390869107840636531245056,17087753810565379684569807788379071315968,13909475475717907646662860543888315121664,14481696001365779139898425674024011956224,14712133973310972885539305830999480336384,14712837858294685467909968410305615626240,14709012450409603248116990384356104077312,14708942829026651086962373473687115399168,14708984860257807102400306169566847827968,14708985487498734362830623008103772192768,14708985017807052767369735610290518622208,14708984999720202288392421755823889317888,14708985003494757789798043257499946057728,14708985003828971845181892183394592227328,14708985003821224198813852286926012284928,14708985003818849497003000952000241205248,14708985003818752301502280999251096895488,14708985003818756766269903536564845150208,14708985003818757367099417982117565431808,14708985003818757386449975174227619217408,14708985003818757385896576763804094824448,14708985003818757385822614767450747568128,14708985003818757385819837751278455226368,14708985003818757385819820126327346823168,14708985003818757385819823234980733779968,14708985003818757385819823410686142971904,14708985003818757385819823416100442341376,14708985003818757385819823416213198077952,14708985003818757385819823416214859968512,14708985003818757385819823416214877212672,14708985003818757385819823416214877333248,14708985003818757385819823416214877333760,14708985003818757385819823416214877333761]
  have val := mix_nonneg co t ht ht'

  have ident : (214748364800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece7 (z : ℝ) (ha : 17/20 ≤ z) (hb : z ≤ 9/10) :
    -1/10 ≤ score (1) z := by
  let t := (z-(17/20))/((9/10)-(17/20))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [14708985003818757385819823416214877333761,2065466197639004878496443321347107043617,1935850552392527370896520250015034888721,3360264921439748290961401841673977513841,3537323162454710338131988366002977620201,3515922010506692169982233351391464122249,3512735849610752068183598851808646686297,3512966247171085682523873146208808876089,3512992061990960895639349385868426210389,3512988038534890963950771535651651084789,3512987699043551234054081411971238002149,3512987745909620200722297150536920314309,3512987752106201022959125131140238491149,3512987752044414589440095120808717371949,3512987751994451598901404087650205172349,3512987751991681186194002089078545069789,3512987751991766174233711836491592377379,3512987751991783615715869401911283614339,3512987751991784360295765495699233046739,3512987751991784348780732712156928349939,3512987751991784346045147639698347557179,3512987751991784345914538335750999093019,3512987751991784345912708756756440768779,3512987751991784345912834678922375262379,3512987751991784345912844305816807892679,3512987751991784345912844667742746892967,3512987751991784345912844676896048228215,3512987751991784345912844677062843879447,3512987751991784345912844677065060638607,3512987751991784345912844677065081743087,3512987751991784345912844677065081880031,3512987751991784345912844677065081880575,3512987751991784345912844677065081880576]
  have val := mix_nonneg co t ht ht'

  have ident : (214748364800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece8 (z : ℝ) (ha : 9/10 ≤ z) (hb : z ≤ 73/80) :
    -1/10 ≤ score (1) z := by
  let t := (z-(9/10))/((73/80)-(9/10))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [64803185995068687964075927122585860151543548811583019810816,27699329025587980991890475853899641603558418780054578266112,33405802780936522571113069929456993110689442569810415190016,33943079331311135328463615910762244423592739941829979406336,33945354276494515840209766377789723852994599087731581648896,33944727370499638275908646375230438659968749446269537091584,33944721818832374621313179831632155317263465307520003735552,33944722124415393803093107457046242490578024445879301177344,33944722120159767262113780560494366650762932095179653382144,33944722119904038371492049299315762010001448255000143724544,33944722119913011390563963099637190960388950759128856264704,33944722119913429411502502124528763036769453518526835851264,33944722119913429259386799834849014982222259859927391535104,33944722119913428996265461894027469804453773267044510203904,33944722119913428991631187308052031449730518167328395362304,33944722119913428991656521535089993510333434296981933522944,33944722119913428991658532638262955454568953950011742224384,33944722119913428991658559420466499695745721430434165817344,33944722119913428991658559373399389399406023487655975583744,33944722119913428991658559367032267266222892045740166610944,33944722119913428991658559366939082951926167561966278672384,33944722119913428991658559366938603608654448661319672397824,33944722119913428991658559366938608544573793240942938947584,33944722119913428991658559366938608673679564452967883997184,33944722119913428991658559366938608675133527817414963625984,33944722119913428991658559366938608675144443498851532275712,33944722119913428991658559366938608675144503200840658452480,33944722119913428991658559366938608675144503444559455322112,33944722119913428991658559366938608675144503445299510607872,33944722119913428991658559366938608675144503445301140733952,33944722119913428991658559366938608675144503445301143202816,33944722119913428991658559366938608675144503445301143205120,33944722119913428991658559366938608675144503445301143205121]
  have val := mix_nonneg co t ht ht'

  have ident : (3961408125713216879677197516800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece9 (z : ℝ) (ha : 73/80 ≤ z) (hb : z ≤ 37/40) :
    -1/10 ≤ score (1) z := by
  let t := (z-(73/80))/((37/40)-(73/80))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [33944722119913428991658559366938608675144503445301143205121,9871576355838080787515481392151309268994298511233217917985,17197183387759378882839549510400908319868506277146547196689,17737190062328448558610850546135935025578565745804079693169,17736257569840472590512502877587021532488934050100444509929,17735603503002347576976493393897385989118639808331075006601,17735599951854302069282591896144713285552939091281264441689,17735600215400190349062419869386526360290233396779811107897,17735600209315335443978598387457870142473673512902875098197,17735600209172097171119808576119145459880012880385740567797,17735600209185578581969582066904907125938433185475232470757,17735600209185972610874565133686514792476245454642960505797,17735600209185968631814285185820344398273939428100373786637,17735600209185968307662572959280935399096078397286639489837,17735600209185968303667634329911479737863959130331087226237,17735600209185968303728724031837798527291246271135623282397,17735600209185968303731176600630658075551019511060518961187,17735600209185968303731201337892874986379262339776523492227,17735600209185968303731201151548549461141419123941184412627,17735600209185968303731201143225887274601775576106798301427,17735600209185968303731201143124021639017169036797902347067,17735600209185968303731201143123686634636590676660911936027,17735600209185968303731201143123694967301130547460544139787,17735600209185968303731201143123695134736302885819408854187,17735600209185968303731201143123695136483289657817173196487,17735600209185968303731201143123695136495845599760492049319,17735600209185968303731201143123695136495912167922564018807,17735600209185968303731201143123695136495912433034836362775,17735600209185968303731201143123695136495912433823249653135,17735600209185968303731201143123695136495912433824954921455,17735600209185968303731201143123695136495912433824957462239,17735600209185968303731201143123695136495912433824957464575,17735600209185968303731201143123695136495912433824957464576]
  have val := mix_nonneg co t ht ht'

  have ident : (3961408125713216879677197516800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece10 (z : ℝ) (ha : 37/40 ≤ z) (hb : z ≤ 19/20) :
    -1/10 ≤ score (1) z := by
  let t := (z-(37/40))/((19/20)-(37/40))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [4129391212292473833945393828471120245870182391681,493074120967169222557276336977285626562156817697,8812991744533543491654120398376791036871682682001,9799586239485470124016370627975937706492906071921,9783763773685203067610425989738931068251409247081,9778770435645232941418382334796805085683560721289,9778742336139827123390980461547594962592017536217,9778748637976469977161535652930315578867588094009,9778748238344046285741498053679059518214883460309,9778748239790364937526054695676030163069190366709,9778748243952344628921840961982026703402242247269,9778748244104759232271726421127491501543789081029,9778748244096629956680838736229395910101924745869,9778748244095919972947668273506011622772092378669,9778748244095909413352632577322931197872214371069,9778748244095910203064841648089417767567021209309,9778748244095910246339182730215832907582539323299,9778748244095910246944712339916453691629777264259,9778748244095910246922482841325682891343198232659,9778748244095910246921211364964068497827272111859,9778748244095910246921185324898581360916624883899,9778748244095910246921185273323644868222349114139,9778748244095910246921185285721825937982194805899,9778748244095910246921185286138442042848509923499,9778748244095910246921185286146579979463497417799,9778748244095910246921185286146692341903125153447,9778748244095910246921185286146693498629917769975,9778748244095910246921185286146693507626498166807,9778748244095910246921185286146693507678934532367,9778748244095910246921185286146693507679157355247,9778748244095910246921185286146693507679158008671,9778748244095910246921185286146693507679158009855,9778748244095910246921185286146693507679158009856]
  have val := mix_nonneg co t ht ht'

  have ident : (922337203685477580800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece11 (z : ℝ) (ha : 19/20 ≤ z) (hb : z ≤ 1) :
    -1/10 ≤ score (1) z := by
  let t := (z-(19/20))/((1)-(19/20))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [2276792247801998221995584966183335871361,9669126749169661040648409196018440531169,20038968537737242230661248077589460074065,21665072822172003135747683341300616865905,21512272751823990283949827274386814684265,21474642239863869093096165745536035673929,21474729870733203875226285117435170160281,21474840106297192402609462053502526522425,21474829428610339075136424897460334656725,21474835286097126795897676802357647455925,21474836499912664477464731846723518262565,21474836498441401586544898841102833919685,21474836481390999975582372783409476976525,21474836479961536641045857681626766770925,21474836479987503099112485371814668590525,21474836479999259858648950733919039952605,21474836480000004624737443296290656908195,21474836480000003353781578390747145601475,21474836480000000222806605040549891869075,21474836480000000005526392872093410431475,21474836479999999999806516356934559222715,21474836479999999999974758693732386783835,21474836479999999999998687302193864048075,21474836479999999999999954501326270383275,21474836479999999999999998838628215573575,21474836479999999999999999977474338595559,21474836479999999999999999999666334118711,21474836479999999999999999999996270214935,21474836479999999999999999999999969454095,21474836479999999999999999999999999826735,21474836479999999999999999999999999999391,21474836479999999999999999999999999999999,21474836480000000000000000000000000000000]
  have val := mix_nonneg co t ht ht'

  have ident : (214748364800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem tailSecond (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 1) : -1/10 ≤ score (1) z := by

  by_cases hpiece6 : z ≤ 17/20
  · exact piece6 z (by linarith) hpiece6

  by_cases hpiece7 : z ≤ 9/10
  · exact piece7 z (by linarith) hpiece7

  by_cases hpiece8 : z ≤ 73/80
  · exact piece8 z (by linarith) hpiece8

  by_cases hpiece9 : z ≤ 37/40
  · exact piece9 z (by linarith) hpiece9

  by_cases hpiece10 : z ≤ 19/20
  · exact piece10 z (by linarith) hpiece10

  exact piece11 z (by linarith) hb

theorem tail_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : 4/5≤z) (hb : z≤1) :
    -1/10 ≤ score w z := by
  have h0 := tailFirst z ha hb
  have h1 := tailSecond z ha hb
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

end MinimaxBinary

namespace MinimaxBinary
open Set intervalIntegral OMA.S_mo_89219

private theorem two_coords (n : ℕ) (z : ℝ) :
    distribution 2 n (z^2)=(B n z)^2 ∧ distribution 2 n (1-z)=1-B n z := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step (x : ℝ) : distribution 2 (n+1) x = (1-(1-distribution 2 n x)^2)^2 :=
      Function.iterate_succ_apply' _ _ _
    rw [step,step,ih.1,ih.2,U_step]
    dsimp [U]
    constructor <;> ring

noncomputable def density (n : ℕ) (z : ℝ) := 2*z*(B n z)^2+1-B n z
theorem density_cont (n : ℕ) : Continuous (density n) :=
  ((((continuous_id.const_mul 2).mul ((B_cont n).pow 2)).add continuous_const).sub (B_cont n))

theorem folded (n : ℕ) : integralValue 2 n = ∫ z in r..1, density n z := by
  let f := distribution 2 n
  have cf : Continuous f := (show Continuous (fun y : ℝ => (1-(1-y)^2)^2) by fun_prop).iterate _
  have sq := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => z^2) (f':=fun z => 2*z)
    (fun z _ => by convert (hasDerivAt_id z).pow 2 using 1 <;> first | rfl | norm_num) (continuous_const.mul continuous_id).continuousOn cf
  have flip := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => 1-z) (f':=fun _ => -1)
    (fun z _ => by convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z) using 1 <;> first | rfl | norm_num) continuous_const.continuousOn cf
  have lo : (∫ z in r..1, 1-B n z) = ∫ x in (0:ℝ)..(1-r), f x := by
    simp only [Function.comp_apply,f,(two_coords n _).2,mul_neg_one,integral_neg,sub_self] at flip
    rw [integral_symm (a:=0) (b:=1-r)] at flip
    exact neg_inj.mp flip
  have hi : (∫ z in r..1, 2*z*(B n z)^2) = ∫ x in (1-r)..1, f x := by
    simpa only [Function.comp_apply,f,(two_coords n _).1,mul_comm (B n _ ^ 2),r_eq,one_pow] using sq
  have join := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (cf.intervalIntegrable (0:ℝ) (1-r)) (cf.intervalIntegrable (1-r) 1)
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← join,←lo,←hi,add_comm,←integral_add]
  · apply integral_congr
    intro z _
    dsimp [density]; ring
  · exact (((continuous_id.const_mul 2).mul ((B_cont n).pow _))).intervalIntegrable _ _
  · exact (continuous_const.sub (B_cont n)).intervalIntegrable _ _

noncomputable def kernel (m j : ℕ) (z : ℝ) :=
    (2*B m z*(B j z)^2-B j z)*J m z
theorem kernel_cont (m j : ℕ) : Continuous (kernel m j) :=
  (((((B_cont m).const_mul 2).mul ((B_cont j).pow 2)).sub (B_cont j)).mul (J_cont m))

/-- Integration by parts after the two-coordinate change of variables. -/
theorem primitive (n j : ℕ) :
    integralValue 2 n + (∫ z in r..1, kernel (n+j) j z) = 1-(r^4+r*(1-r)) := by
  let m := n+j
  let Z := fun z : ℝ => B j z ^ 2 * B m z ^ 2 + B j z*(1-B m z)
  let D := fun z : ℝ => density n (B j z) * J j z + kernel m j z
  have differentiates (z : ℝ) : HasDerivAt Z (D z) z := by
    have h := (((B_deriv j z).pow 2).mul ((B_deriv m z).pow 2)).add
      ((B_deriv j z).mul ((hasDerivAt_const z (1:ℝ)).sub (B_deriv m z)))
    convert h using 1 <;> try rfl
    change density n (B j z)*J j z + kernel m j z = _
    simp only [density,kernel,B_add,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,Pi.sub_apply,Pi.one_apply]
    dsimp only [m]
    ring
  have reg : Continuous D := (((density_cont n).comp (B_cont j)).mul (J_cont j)).add (kernel_cont _ _)
  have h := integral_eq_sub_of_hasDerivAt (a:=r) (b:=1) (fun z _ => differentiates z) (reg.intervalIntegrable _ _)
  change (∫ z in r..1, density n (B j z)*J j z + kernel m j z) = Z 1-Z r at h
  rw [integral_add (f:=fun z => density n (B j z)*J j z) (g:=kernel m j)
      ((((density_cont n).comp (B_cont j)).mul (J_cont j)).intervalIntegrable _ _) ((kernel_cont m j).intervalIntegrable _ _)] at h
  have sub := integral_comp_mul_deriv (a:=r) (b:=1) (g:=density n)
    (fun z _ => B_deriv j z) (J_cont j).continuousOn (density_cont n)
  simp only [B_r,B_one,Function.comp_apply] at sub
  rw [sub,←folded] at h
  dsimp [Z] at h
  simp only [B_one,B_r,one_pow,mul_one,sub_self,mul_zero,add_zero] at h
  linarith only [h,show r^2*r^2=r^4 by ring]

theorem gap_identity (n : ℕ) :
    2*integralValue 2 (n+1)-integralValue 2 n-integralValue 2 (n+2) =
      ∫ z in r..1, (2*B (n+2) z*(U (U z)^2-2*U z^2+z^2) -
        (U (U z)-2*U z+z))*J (n+2) z := by
  let m := n+2
  have a := primitive n 2
  have b := primitive (n+1) 1
  have c := primitive (n+2) 0
  have cf (j : ℕ) := (kernel_cont m j).intervalIntegrable (μ:=MeasureTheory.volume) r 1
  have eq : (∫ z in r..1, (2*B m z*(U (U z)^2-2*U z^2+z^2) -
      (U (U z)-2*U z+z))*J m z) =
      (∫ z in r..1, kernel m 2 z) + (∫ z in r..1, kernel m 0 z) - 2*(∫ z in r..1, kernel m 1 z) := by
    have p (z : ℝ) : (2*B m z*(U (U z)^2-2*U z^2+z^2) -
      (U (U z)-2*U z+z))*J m z = kernel m 2 z + kernel m 0 z - 2*kernel m 1 z := by
      dsimp only [kernel]
      change _ = (2*B m z*(U (U z))^2-U (U z))*J m z+
        (2*B m z*z^2-z)*J m z-2*((2*B m z*(U z)^2-U z)*J m z)
      ring
    simp_rw [p]
    rw [integral_sub ((cf 2).add (cf 0)) ((cf 1).const_mul _),integral_add (cf 2) (cf 0),integral_const_mul]
  change _ = ∫ z in r..1, (2*B m z*(U (U z)^2-2*U z^2+z^2) - (U (U z)-2*U z+z))*J m z
  rw [eq]
  change integralValue 2 n + _ = _ at a
  change integralValue 2 (n+1) + (∫ z in r..1, kernel m 1 z) = _ at b
  change integralValue 2 (n+2) + (∫ z in r..1, kernel m 0 z) = _ at c
  dsimp only [m] at *
  linarith only [a,b,c]

end MinimaxBinary

namespace MinimaxBinary
open Set intervalIntegral OMA.S_mo_89219

theorem binary_gap (n : ℕ) (hn : 1 ≤ n) :
    integralValue 2 (n+2)-integralValue 2 (n+1) < integralValue 2 (n+1)-integralValue 2 n := by
  let m := n+2
  let F := fun z => score (B m z) z * J m z
  have contP : Continuous P := by
    have uc : Continuous U := by unfold U; fun_prop
    exact ((((uc.comp uc).pow 2).sub ((uc.pow 2).const_mul 2)).add (continuous_id.pow 2))
  have contQ : Continuous Q := by
    have uc : Continuous U := by unfold U; fun_prop
    exact (((uc.comp uc).sub (uc.const_mul 2)).add continuous_id)
  have cont : Continuous F :=
    (((((B_cont m).const_mul 2).mul contP).sub contQ).mul (J_cont m))
  have bound (a b v : ℝ) (ha : r≤a) (hab : a≤b) (hb : b≤1)
      (score_bound : ∀ z ∈ Icc a b, v ≤ score (B m z) z) :
      v*(B m b-B m a) ≤ ∫ z in a..b, F z := by
    have est := integral_mono_on (μ:=MeasureTheory.volume) (f:=fun z => v*J m z) (g:=F) hab
      (((J_cont m).const_mul _).intervalIntegrable _ _) (cont.intervalIntegrable _ _)
      (fun z hz => mul_le_mul_of_nonneg_right (score_bound z hz) (J_nonneg m ⟨ha.trans hz.1,hz.2.trans hb⟩))
    rw [integral_const_mul, integral_eq_sub_of_hasDerivAt (fun z _ => B_deriv m z) ((J_cont m).intervalIntegrable _ _)] at est
    exact est
  have start := bound r (17/25) 0 le_rfl r_bounds.2 (by norm_num) (fun z hz =>
    low_score _ _ (B_mem m ⟨hz.1,by linarith [hz.2]⟩).1 (B_mem m ⟨hz.1,by linarith [hz.2]⟩).2 hz.1 (by linarith [hz.2]))
  have main := bound (17/25) (39/50) (1/100) r_bounds.2 (by norm_num) (by norm_num) (fun z hz =>
    middle_score _ _ (B_mem m ⟨r_bounds.2.trans hz.1,by linarith [hz.2]⟩).1
      (B_mem m ⟨r_bounds.2.trans hz.1,by linarith [hz.2]⟩).2 hz.1 hz.2)
  have extra := bound (39/50) (4/5) 0 (by linarith [r_bounds.2]) (by norm_num) (by norm_num) (fun z hz =>
    low_score _ _ (B_mem m ⟨by linarith [r_bounds.2,hz.1],by linarith [hz.2]⟩).1
      (B_mem m ⟨by linarith [r_bounds.2,hz.1],by linarith [hz.2]⟩).2 (by linarith [r_bounds.2,hz.1]) hz.2)
  have last := bound (4/5) 1 (-1/10) (by linarith [r_bounds.2]) (by norm_num) le_rfl (fun z hz =>
    tail_score _ _ (B_mem m ⟨by linarith [r_bounds.2,hz.1],hz.2⟩).1
      (B_mem m ⟨by linarith [r_bounds.2,hz.1],hz.2⟩).2 hz.1 hz.2)
  have split (x y z : ℝ) := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (cont.intervalIntegrable x y) (cont.intervalIntegrable y z)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have em : 3+k=m := by dsimp [m];omega
  have sep := separation k
  rw [em] at sep
  rw [B_one] at last
  have pos : 0 < ∫ z in r..1, F z := by
    linarith only [start,main,extra,last,sep,split r (17/25) (39/50),split r (39/50) (4/5),split r (4/5) 1]
  have identity := gap_identity n
  change _ = ∫ z in r..1, F z at identity
  linarith only [identity,pos]

end MinimaxBinary


namespace MinimaxArity
open Set MeasureTheory intervalIntegral OMA.S_mo_89219

noncomputable def U (k : ℕ) (z : ℝ) := 1-(1-z^(k+1))^(k+1)
noncomputable def B (k n : ℕ) := (U k)^[n]
noncomputable def v (k : ℕ) (z : ℝ) := (k+1:ℕ)*z^k
noncomputable def speed (k : ℕ) (z : ℝ) := ((k+1:ℕ):ℝ)^2*(z*(1-z^(k+1)))^k
noncomputable def J (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun z => speed k (B k n z)*J k n z

theorem pow_deriv (k : ℕ) (z : ℝ) : HasDerivAt (fun y : ℝ => y^(k+1)) (v k z) z := by
  convert (hasDerivAt_id z).pow (k+1) using 1 <;> first | rfl | simp [v]
theorem U_deriv (k : ℕ) (z : ℝ) : HasDerivAt (U k) (speed k z) z := by
  have h := (hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_const z (1:ℝ)).sub (pow_deriv k z)).pow (k+1))
  convert h using 1 <;> try rfl
  simp [speed,v,mul_pow]
  ring
theorem U_cont (k : ℕ) : Continuous (U k) := by unfold U; fun_prop
theorem U_step (k n : ℕ) (z : ℝ) : B k (n+1) z=U k (B k n z) := Function.iterate_succ_apply' _ _ _
theorem B_add (k i n : ℕ) (z : ℝ) : B k i (B k n z)=B k (i+n) z :=
  (Function.iterate_add_apply _ _ _ _).symm
theorem U_r {k : ℕ} {r : ℝ} (hr : r^(k+1)=1-r) : U k r=r := by simp [U,hr]
theorem U_one (k : ℕ) : U k 1=1 := by simp [U]
theorem B_r (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) : B k n r=r := by
  induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_r hr]
theorem B_one (k n : ℕ) : B k n 1=1 := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_one]
theorem B_cont (k n : ℕ) : Continuous (B k n) := (U_cont k).iterate _
theorem J_cont (k n : ℕ) : Continuous (J k n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ((show Continuous (speed k) by unfold speed; fun_prop).comp (B_cont k n)).mul ih
theorem B_deriv (k n : ℕ) (z : ℝ) : HasDerivAt (B k n) (J k n z) z := by
  induction n with
  | zero => exact hasDerivAt_id _
  | succ n ih =>
    rw [show B k (n+1) = U k ∘ B k n from funext (U_step k n)]
    exact (U_deriv k (B k n z)).comp z ih
theorem U_le (k : ℕ) {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤1) : U k x≤U k y := by
  have h : y^(k+1) ≤ 1 := pow_le_one₀ (hx.trans xy) hy
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub_left (pow_le_pow_left₀ hx xy _) 1) _) 1
theorem B_mem (k n : ℕ) {r z : ℝ} (hr₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) :
    B k n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r hr ▸ U_le k hr₀ ih.1 ih.2,U_one k ▸ U_le k (hr₀.trans ih.1) ih.2 le_rfl⟩
theorem B_order (k n : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    B k n x≤B k n y := by
  induction n with
  | zero => exact xy
  | succ n ih =>
    rw [U_step,U_step]
    exact U_le k (h₀.trans (B_mem k n h₀ hr ⟨hx,xy.trans hy⟩).1) ih (B_mem k n h₀ hr ⟨hx.trans xy,hy⟩).2
theorem B_lt_one (k n : ℕ) {r z : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : r≤z) (z1 : z<1) :
    B k n z < 1 := by
  induction n with
  | zero => exact z1
  | succ n ih =>
    rw [U_step,U]
    have h := pow_lt_one₀ (h₀.trans (B_mem k n h₀ hr ⟨hz,z1.le⟩).1) ih (Nat.succ_ne_zero k)
    exact sub_lt_self _ (pow_pos (sub_pos.mpr h) (k+1))
theorem J_nonneg (k n : ℕ) {r z : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) : 0 ≤ J k n z := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have ⟨lx,ux⟩ := B_mem k n h₀ hr hz
    have hs := pow_nonneg (mul_nonneg (h₀.trans lx) (sub_nonneg.mpr (pow_le_one₀ (n:=k+1) (h₀.trans lx) ux))) k
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hs) ih

end MinimaxArity

namespace MinimaxArity
open Set intervalIntegral OMA.S_mo_89219
theorem two_coords (k n : ℕ) (z : ℝ) :
    distribution (k+1) n (z^(k+1))=(B k n z)^(k+1) ∧ distribution (k+1) n (1-z)=1-B k n z := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step (x : ℝ) : distribution (k+1) (n+1) x = (1-(1-distribution (k+1) n x)^(k+1))^(k+1) :=
      Function.iterate_succ_apply' _ _ _
    rw [step,step,ih.1,ih.2,U_step]
    simp [U]
noncomputable def density (k n : ℕ) (z : ℝ) := v k z*(B k n z)^(k+1)+1-B k n z
theorem density_cont (k n : ℕ) : Continuous (density k n) := by
  exact (((show Continuous (v k) by unfold v; fun_prop).mul ((B_cont k n).pow _)).add continuous_const).sub (B_cont k n)
theorem folded (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) : integralValue (k+1) n = ∫ z in r..1, density k n z := by
  let f := distribution (k+1) n
  have cf : Continuous f := (show Continuous (fun y : ℝ => (1-(1-y)^(k+1))^(k+1)) by fun_prop).iterate _
  have sq := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => z^(k+1)) (f':=v k)
    (fun z _ => pow_deriv k z) (show Continuous (v k) by unfold v; fun_prop).continuousOn cf
  have flip := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => 1-z) (f':=fun _ => -1)
    (fun z _ => by convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z) using 1 <;> first | rfl | norm_num) continuous_const.continuousOn cf
  have lo : (∫ z in r..1, 1-B k n z) = ∫ x in (0:ℝ)..(1-r), f x := by
    simp only [Function.comp_apply,f,(two_coords k n _).2,mul_neg_one,integral_neg,sub_self] at flip
    rw [integral_symm (a:=0) (b:=1-r)] at flip
    exact neg_inj.mp flip
  have hi : (∫ z in r..1, v k z*(B k n z)^(k+1)) = ∫ x in (1-r)..1, f x := by
    simpa only [Function.comp_apply,f,(two_coords k n _).1,mul_comm (B k n _ ^ (k+1)),hr,one_pow] using sq
  have join := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (cf.intervalIntegrable (0:ℝ) (1-r)) (cf.intervalIntegrable (1-r) 1)
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← join,←lo,←hi,add_comm,←integral_add]
  · apply integral_congr; intro z _; dsimp [density];ring
  · exact ((show Continuous (v k) by unfold v; fun_prop).mul ((B_cont k n).pow _)).intervalIntegrable _ _
  · exact (continuous_const.sub (B_cont k n)).intervalIntegrable _ _

noncomputable def kernel (k m j : ℕ) (z : ℝ) :=
    (v k (B k m z)*(B k j z)^(k+1)-B k j z)*J k m z
theorem kernel_cont (k m j : ℕ) : Continuous (kernel k m j) :=
  (((((show Continuous (v k) by unfold v; fun_prop).comp (B_cont k m)).mul ((B_cont k j).pow _)).sub (B_cont k j)).mul (J_cont k m))

theorem primitive (k n j : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) :
    integralValue (k+1) n + (∫ z in r..1, kernel k (n+j) j z) = 1-(r^(k+1)*r^(k+1)+r*(1-r)) := by
  let m := n+j
  let Z := fun z : ℝ => B k j z ^ (k+1) * B k m z ^ (k+1) + B k j z*(1-B k m z)
  let D := fun z : ℝ => density k n (B k j z) * J k j z + kernel k m j z
  have differentiates (z : ℝ) : HasDerivAt Z (D z) z := by
    have h := (((pow_deriv k _).comp z (B_deriv k j z)).mul ((pow_deriv k _).comp z (B_deriv k m z))).add
      ((B_deriv k j z).mul ((hasDerivAt_const z (1:ℝ)).sub (B_deriv k m z)))
    convert h using 1 <;> try rfl
    change density k n (B k j z)*J k j z + kernel k m j z = _
    simp only [density,kernel,B_add,Function.comp_apply,Pi.sub_apply]
    dsimp only [m]
    ring
  have reg : Continuous D := (((density_cont k n).comp (B_cont k j)).mul (J_cont k j)).add (kernel_cont _ _ _)
  have h := integral_eq_sub_of_hasDerivAt (a:=r) (b:=1) (fun z _ => differentiates z) (reg.intervalIntegrable _ _)
  change (∫ z in r..1, density k n (B k j z)*J k j z + kernel k m j z) = Z 1-Z r at h
  rw [integral_add (f:=fun z => density k n (B k j z)*J k j z) (g:=kernel k m j)
      ((((density_cont k n).comp (B_cont k j)).mul (J_cont k j)).intervalIntegrable _ _) ((kernel_cont k m j).intervalIntegrable _ _)] at h
  have sub := integral_comp_mul_deriv (a:=r) (b:=1) (g:=density k n)
    (fun z _ => B_deriv k j z) (J_cont k j).continuousOn (density_cont k n)
  simp only [B_r k j hr,B_one,Function.comp_apply] at sub
  rw [sub,←folded k n hr] at h
  dsimp [Z] at h
  simpa only [B_one,B_r k _ hr,one_pow,mul_one,sub_self,mul_zero,add_zero] using h

noncomputable def score (k : ℕ) (w z : ℝ) :=
    v k w*((U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1)) - (U k (U k z)-2*U k z+z)
theorem gap_identity (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) :
    2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) =
      ∫ z in r..1, score k (B k (n+2) z) z*J k (n+2) z := by
  let m := n+2
  have a := primitive k n 2 hr
  have b := primitive k (n+1) 1 hr
  have c := primitive k (n+2) 0 hr
  have cf (j : ℕ) := (kernel_cont k m j).intervalIntegrable (μ:=MeasureTheory.volume) r 1
  have eq : (∫ z in r..1, score k (B k m z) z*J k m z) =
      (∫ z in r..1, kernel k m 2 z) + (∫ z in r..1, kernel k m 0 z) - 2*(∫ z in r..1, kernel k m 1 z) := by
    have p (z : ℝ) : score k (B k m z) z*J k m z = kernel k m 2 z + kernel k m 0 z - 2*kernel k m 1 z := by
      dsimp only [kernel,score]
      change _ = (v k (B k m z)*(U k (U k z))^(k+1)-U k (U k z))*J k m z+
        (v k (B k m z)*z^(k+1)-z)*J k m z-2*((v k (B k m z)*(U k z)^(k+1)-U k z)*J k m z)
      ring
    simp_rw [p]
    rw [integral_sub ((cf 2).add (cf 0)) ((cf 1).const_mul _),integral_add (cf 2) (cf 0),integral_const_mul]
  change _ = ∫ z in r..1, score k (B k m z) z*J k m z
  rw [eq]
  change integralValue (k+1) n + _ = _ at a
  change integralValue (k+1) (n+1) + (∫ z in r..1, kernel k m 1 z) = _ at b
  change integralValue (k+1) (n+2) + (∫ z in r..1, kernel k m 0 z) = _ at c
  dsimp only [m] at *
  linarith only [a,b,c]

end MinimaxArity

namespace MinimaxArity
open Set

theorem speed_dec (k : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    speed k y ≤ speed k x := by
  rcases eq_or_lt_of_le xy with rfl|xy
  · exact le_rfl
  obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z-z^(k+2)) (fun z => 1-v (k+1) z) xy
    (by fun_prop) (fun z _ => (hasDerivAt_id z).sub (pow_deriv (k+1) z))
  have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ r) (k+1)
  have hp := pow_le_pow_left₀ h₀ (hx.trans hs.1.le) (k+1)
  have hcrit : 1 ≤ ((k+1:ℕ)+1:ℝ)*r^(k+1) := by
    rw [hr] at bern ⊢
    push_cast at *
    linarith only [bern]
  have d : 1-v (k+1) s ≤ 0 := by
    change 1-((k+1+1:ℕ):ℝ)*s^(k+1) ≤ 0
    push_cast at *
    linarith only [mul_le_mul_of_nonneg_left hp (show 0≤(k:ℝ)+1+1 by positivity),hcrit]
  have delta := (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp hslope
  have nn := mul_nonpos_of_nonpos_of_nonneg d (sub_nonneg.mpr xy.le)
  have core : y*(1-y^(k+1)) ≤ x*(1-x^(k+1)) := by
    rw [pow_succ y (k+1),pow_succ x (k+1)] at delta
    linarith only [delta,nn]
  have yn := h₀.trans (hx.trans xy.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg yn (sub_nonneg.mpr (pow_le_one₀ yn hy))) core k) (sq_nonneg _)

theorem separation (k : ℕ) {r a b t γ β : ℝ} (hr₀ : 0<r) (hr : r^(k+1)=1-r)
    (ha : r≤a) (hab : a≤b) (hbt : b≤t) (ht : t<1) (hg : 0<γ) (hb : 0<β)
    (base : β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)) (n : ℕ) :
    β*(1-B k (3+n) t) < γ*(B k (3+n) b-B k (3+n) a) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let A := B k (3+n) a
    let C := B k (3+n) b
    let T := B k (3+n) t
    have ra : r≤A := (B_mem k _ hr₀.le hr ⟨ha,hab.trans (hbt.trans ht.le)⟩).1
    have ct : C≤T := B_order k _ hr₀.le hr (ha.trans hab) hbt ht.le
    have tu : T<1 := B_lt_one k _ hr₀.le hr (ha.trans (hab.trans hbt)) ht
    have ac : A<C := by
      apply lt_of_not_ge
      intro hh
      have aux := mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hh)
      have pos := mul_nonneg hb.le (sub_nonneg.mpr tu.le)
      exact (not_lt_of_ge (aux.trans pos)) ih
    obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) ac (U_cont k).continuousOn (fun z _ => U_deriv k z)
    obtain ⟨y,hy,dy⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) tu (U_cont k).continuousOn (fun z _ => U_deriv k z)
    have dec := speed_dec k hr₀.le hr (ra.trans hx.1.le) (hx.2.le.trans (ct.trans hy.1.le)) hy.2.le
    have ypos : 0<y := hr₀.trans_le (ra.trans (ac.le.trans (ct.trans hy.1.le)))
    have sy : 0<speed k y := by
      unfold speed
      have hp := pow_lt_one₀ ypos.le hy.2 (Nat.succ_ne_zero k)
      exact mul_pos (sq_pos_of_pos (by positivity)) (pow_pos (mul_pos ypos (sub_pos.mpr hp)) k)
    have dx' := (eq_div_iff (sub_ne_zero.mpr ac.ne')).mp dx
    have dy' := (eq_div_iff (sub_ne_zero.mpr tu.ne')).mp dy
    rw [U_one] at dy'
    have order := mul_le_mul_of_nonneg_right dec (sub_nonneg.mpr ac.le)
    rw [Nat.add_succ,U_step,U_step,U_step]
    change β*(1-U k T) < γ*(U k C-U k A)
    rw [←dx',←dy']
    have strict := mul_lt_mul_of_pos_left ih sy
    change speed k y*(β*(1-T)) < speed k y*(γ*(C-A)) at strict
    linarith only [strict,mul_le_mul_of_nonneg_left order hg.le]

end MinimaxArity

namespace MinimaxArity
open Set intervalIntegral OMA.S_mo_89219

def HasBands (k : ℕ) : Prop :=
  ∃ r a b t γ β : ℝ, 0<r ∧ r^(k+1)=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc r t, 0 ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc a b, γ ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc t 1, -β ≤ score k w z) ∧
    β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)

theorem bands_gap (k n : ℕ) (hn : 1≤n) (bands : HasBands k) :
    0 < 2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) := by
  obtain ⟨r,a,b,t,γ,β,hr₀,hr,ha,ab,bt,ht,hg,hb,low,middle,tail,base⟩ := bands
  let m := n+2
  let F := fun z => score k (B k m z) z * J k m z
  have cont : Continuous F := by
    unfold F score v
    have cu := U_cont k
    have cb := B_cont k m
    have cj := J_cont k m
    fun_prop
  have bound (x y v : ℝ) (hx : r≤x) (hxy : x≤y) (hy : y≤1)
      (score_bound : ∀ z ∈ Icc x y, v ≤ score k (B k m z) z) :
      v*(B k m y-B k m x) ≤ ∫ z in x..y, F z := by
    have est := integral_mono_on (μ:=MeasureTheory.volume) (f:=fun z => v*J k m z) (g:=F) hxy
      (((J_cont k m).const_mul _).intervalIntegrable _ _) (cont.intervalIntegrable _ _)
      (fun z hz => mul_le_mul_of_nonneg_right (score_bound z hz) (J_nonneg k m hr₀.le hr ⟨hx.trans hz.1,hz.2.trans hy⟩))
    rw [integral_const_mul, integral_eq_sub_of_hasDerivAt (fun z _ => B_deriv k m z) ((J_cont k m).intervalIntegrable _ _)] at est
    exact est
  have mem {z : ℝ} (h1 : r≤z) (h2 : z≤1) := B_mem k m hr₀.le hr (show z ∈ Icc r 1 from ⟨h1,h2⟩)
  have start := bound r a 0 le_rfl ha (by linarith) (fun z hz =>
    low _ (mem hz.1 (by linarith [hz.2])) z ⟨hz.1,by linarith [hz.2]⟩)
  have main := bound a b γ ha ab (by linarith) (fun z hz =>
    middle _ (mem (ha.trans hz.1) (by linarith [hz.2])) z hz)
  have extra := bound b t 0 (ha.trans ab) bt ht.le (fun z hz =>
    low _ (mem (by linarith [hz.1]) (hz.2.trans ht.le)) z ⟨by linarith [hz.1],hz.2⟩)
  have last := bound t 1 (-β) (by linarith) ht.le le_rfl (fun z hz =>
    tail _ (mem (by linarith [hz.1]) hz.2) z hz)
  have split (x y z : ℝ) := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (cont.intervalIntegrable x y) (cont.intervalIntegrable y z)
  have sep := separation k hr₀ hr ha ab bt ht hg hb base (n-1)
  rw [show 3+(n-1)=m by dsimp [m];omega] at sep
  rw [B_one] at last
  rw [gap_identity k n hr]
  change 0 < ∫ z in r..1, F z
  linarith only [start,main,extra,last,sep,split r a b,split r b t,split r t 1]

end MinimaxArity

namespace MinimaxTernary
open MinimaxArity Set

def C {α : Type*} [Ring α] (x : α) := 1-(1-x^3)^3
def D {α : Type*} [Ring α] (x y : α) := x^2+x*y+y^2
def K {α : Type*} [Ring α] (z : α) := D z (C z) * D (1-(C z)^3) (1-z^3)
def raw {α : Type*} [Ring α] (s z : α) :=
  s*((C (C z))^3-2*(C z)^3+z^3) - (C (C z)-2*C z+z)
def factor {α : Type*} [Ring α] (s z : α) :=
  K z*(s*D (C z) (C (C z))-1)-s*D z (C z)+1

theorem raw_factor (s z : ℝ) : raw s z = (C z-z)*factor s z := by
  have dd (x y : ℝ) : y^3-x^3=(y-x)*D x y := by unfold D;ring
  have dv : C (C z)-C z=(C z-z)*K z := by
    calc
      _ = (1-z^3)^3-(1-(C z)^3)^3 := by unfold C;ring
      _ = ((1-z^3)-(1-(C z)^3))*D (1-(C z)^3) (1-z^3) := dd _ _
      _ = ((C z)^3-z^3)*D (1-(C z)^3) (1-z^3) := by ring
      _ = _ := by rw [dd];unfold K;ring
  have y := dd (C z) (C (C z))
  rw [dv] at y
  dsimp only [raw,factor]
  linear_combination s*y - s*(dd z (C z)) - dv

def directLower {α : Type*} [Ring α] (s l h : α) :=
  s*((C (C l))^3-2*(C h)^3+l^3)-(C (C h)-2*C l+h)

def factorTerm {α : Type*} [Ring α] (s l : α) := s*D (C l) (C (C l))-1
def factorLower {α : Type*} [Ring α] (s l h : α) :=
  D l (C l)*D (1-(C h)^3) (1-h^3)*factorTerm s l-s*D h (C h)+1

theorem C_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : C x ∈ Icc (0:ℝ) 1 := by
  have h := pow_le_one₀ (n:=3) hx.1 hx.2
  have h' : 1-x^3 ≤ 1 := sub_le_self _ (pow_nonneg hx.1 _)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h) h'),sub_le_self _ (pow_nonneg (sub_nonneg.mpr h) _)⟩
theorem D_nn {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : 0 ≤ D x y := by unfold D; positivity
theorem D_le {x y X Y : ℝ} (hx : 0≤x) (hy : 0≤y) (hX : x≤X) (hY : y≤Y) : D x y ≤ D X Y :=
  add_le_add (add_le_add (pow_le_pow_left₀ hx hX _) (mul_le_mul hX hY hy (hx.trans hX))) (pow_le_pow_left₀ hy hY _)

theorem cell_bound (s l z h : ℝ) (hs : 0 ≤ s) (hl : 0≤l) (lz : l≤z) (zh : z≤h) (hh : h≤1) :
    directLower s l h ≤ raw s z ∧ (0≤factorTerm s l → factorLower s l h ≤ factor s z) := by
  have cz : C l≤C z := U_le 2 hl lz (zh.trans hh)
  have ch : C z≤C h := U_le 2 (hl.trans lz) zh hh
  have lm := C_mem (show l ∈ Icc (0:ℝ) 1 from ⟨hl,lz.trans (zh.trans hh)⟩)
  have hm := C_mem (show h ∈ Icc (0:ℝ) 1 from ⟨hl.trans (lz.trans zh),hh⟩)
  have zm := C_mem (show z ∈ Icc (0:ℝ) 1 from ⟨hl.trans lz,zh.trans hh⟩)
  have ccz : C (C l) ≤ C (C z) := U_le 2 lm.1 cz zm.2
  have cch : C (C z) ≤ C (C h) := U_le 2 zm.1 ch hm.2
  have d₁ := D_le hl lm.1 lz cz
  have d₂ := D_le (hl.trans lz) zm.1 zh ch
  have zp := pow_le_pow_left₀ hl lz 3
  have zp' := pow_le_pow_left₀ (hl.trans lz) zh 3
  have cp := pow_le_pow_left₀ zm.1 ch 3
  have ccp := pow_le_pow_left₀ (C_mem lm).1 ccz 3
  constructor
  · unfold directLower raw
    have p : (C (C l))^3-2*(C h)^3+l^3 ≤ (C (C z))^3-2*(C z)^3+z^3 := by linarith only [zp,cp,ccp]
    linarith only [mul_le_mul_of_nonneg_left p hs,cch,cz,zh]
  · intro ft
    have ha := sub_nonneg.mpr (pow_le_one₀ (n:=3) hm.1 hm.2)
    have hb := sub_nonneg.mpr (pow_le_one₀ (n:=3) (hl.trans (lz.trans zh)) hh)
    have d₃ := D_le ha hb (sub_le_sub_left cp 1) (sub_le_sub_left zp' 1)
    have kl : D l (C l)*D (1-(C h)^3) (1-h^3) ≤ K z :=
      mul_le_mul d₁ d₃ (D_nn ha hb) (D_nn (hl.trans lz) zm.1)
    have kn : 0 ≤ K z := (mul_nonneg (D_nn hl lm.1) (D_nn ha hb)).trans kl
    have e := D_le lm.1 (C_mem lm).1 cz ccz
    have term : factorTerm s l ≤ s*D (C z) (C (C z))-1 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left e hs) 1
    unfold factorLower factor
    linarith only [mul_le_mul kl term ft kn,mul_le_mul_of_nonneg_left d₂ hs]

end MinimaxTernary

namespace MinimaxTernary
open Set
def test (fact : Bool) (s g l h : ℚ) : Bool :=
  if fact then decide (0≤factorTerm s l ∧ g≤factorLower s l h) else decide (g≤directLower s l h)

def check (fact : Bool) (s g : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => test fact s g l h
  | n+1,l,h => test fact s g l h ||
    (check fact s g n l ((l+h)/2) && check fact s g n ((l+h)/2) h)

theorem test_sound (fact : Bool) (s g l h : ℚ) (z : ℝ) (hs : 0 ≤ s) (hl : 0≤l)
    (lz : (l:ℝ)≤z) (zh : z≤(h:ℝ)) (hh : h≤1) (pass : test fact s g l h=true) :
    (g:ℝ) ≤ if fact then factor (s:ℝ) z else raw (s:ℝ) z := by
  have b := cell_bound s l z h (by exact_mod_cast hs) (by exact_mod_cast hl) lz zh (by exact_mod_cast hh)
  cases fact with
  | false =>
    simp only [test,Bool.false_eq_true,if_false,decide_eq_true_eq] at pass ⊢
    apply le_trans _ b.1
    unfold directLower C at pass ⊢
    exact_mod_cast pass
  | true =>
    simp only [test,if_true,decide_eq_true_eq] at pass ⊢
    have ⟨nn,fl⟩ := pass
    have nn' : 0≤factorTerm (s:ℝ) (l:ℝ) := by
      unfold factorTerm D C at nn ⊢
      exact_mod_cast nn
    apply le_trans _ (b.2 nn')
    unfold factorLower factorTerm D C at fl ⊢
    exact_mod_cast fl

theorem check_sound (fact : Bool) (s g : ℚ) (n : ℕ) (l h : ℚ) (z : ℝ)
    (hs : 0 ≤ s) (hl : 0≤l) (lz : (l:ℝ)≤z) (zh : z≤(h:ℝ)) (hh : h≤1) (pass : check fact s g n l h=true) :
    (g:ℝ) ≤ if fact then factor (s:ℝ) z else raw (s:ℝ) z := by
  induction n generalizing l h with
  | zero => exact test_sound fact s g l h z hs hl lz zh hh pass
  | succ n ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at pass
    rcases pass with ok|⟨lo,hi⟩
    · exact test_sound fact s g l h z hs hl lz zh hh ok
    · have lh : l≤h := by exact_mod_cast lz.trans zh
      by_cases mid : z ≤ (((l+h)/2:ℚ):ℝ)
      · exact ih l _ hl lz mid (by linarith) lo
      · exact ih _ h (by linarith) (le_of_lt (lt_of_not_ge mid)) zh hh hi

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem certificates : ∀ s ∈ [3*(17/25:ℚ)^2,3],
    check true s 0 10 (17/25) (41/50)=true ∧
    check false s (7/200) 10 (143/200) (4/5)=true ∧
    check false s (-(43/100)) 10 (41/50) 1=true := by
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> decide +kernel

end MinimaxTernary

namespace MinimaxTernary
open Set MinimaxArity

theorem left_factor {r z : ℝ} (hr : r^3=1-r) (h0 : 17/25≤r) (hz : r≤z) (h1 : z≤1) :
    0≤C z-z := by
  have hpos : 0≤r := by linarith
  have zp := hpos.trans hz
  have p := pow_le_pow_left₀ hpos hz 3
  have q := pow_le_one₀ (n:=3) zp h1
  have q' := pow_le_one₀ (n:=4) zp h1
  have hnon := mul_nonneg (mul_nonneg (mul_nonneg zp (sub_nonneg.mpr h1))
    (show 0≤z^3+z-1 by linarith only [hr,hz,p])) (show 0≤1+2*z-z^4-z^3 by linarith only [q,q',h0,hz])
  unfold C
  linarith only [hnon]

theorem extend (s g z : ℝ) (lo : 3*(17/25:ℝ)^2 ≤ s) (hi : s≤3)
    (p : g ≤ raw (3*(17/25:ℝ)^2) z) (q : g ≤ raw 3 z) : g≤raw s z := by
  unfold raw at *
  by_cases sign : 0 ≤ (C (C z))^3-2*(C z)^3+z^3
  · linarith only [p,mul_le_mul_of_nonneg_right lo sign]
  · linarith only [q,mul_le_mul_of_nonpos_right hi (le_of_not_ge sign)]

theorem ternary_bands : HasBands 2 := by
  let f := fun z : ℝ => z^3+z
  obtain ⟨r,hrb,hrv⟩ := intermediate_value_Icc (show (17/25:ℝ)≤143/200 by norm_num)
    (show ContinuousOn f _ from (show Continuous f by dsimp [f];fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f (17/25)) (f (143/200)) by constructor <;> norm_num [f])
  have hr : r^3=1-r := by change r^3+r=1 at hrv;linarith
  have hr₀ : 0<r := by linarith [hrb.1]
  refine ⟨r,143/200,4/5,41/50,7/200,43/100,hr₀,hr,hrb.2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : 0≤raw (s:ℝ) z := by
      have f := check_sound true s 0 10 (17/25) (41/50) z hs₀ (by norm_num)
        (by push_cast;linarith [hrb.1,hz.1]) (by push_cast;linarith [hz.2]) (by norm_num) (certificates s hs).1
      rw [raw_factor]
      exact mul_nonneg (left_factor hr hrb.1 hz.1 (by linarith [hz.2])) (by simpa using f)
    change 0 ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : (7/200:ℝ)≤raw (s:ℝ) z := by
      have f := check_sound false s (7/200) 10 (143/200) (4/5) z hs₀ (by norm_num)
        (by push_cast;exact hz.1) (by push_cast;exact hz.2) (by norm_num) (certificates s hs).2.1
      simpa using f
    change 7/200 ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : -(43/100:ℝ)≤raw (s:ℝ) z := by
      have f := check_sound false s (-(43/100)) 10 (41/50) 1 z hs₀ (by norm_num)
        (by push_cast;exact hz.1) (by push_cast;exact hz.2) (by norm_num) (certificates s hs).2.2
      simpa using f
    change -(43/100) ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · norm_num [B,Function.iterate_succ_apply',U]

end MinimaxTernary

theorem h3_proof : OMA.R_mo_89219_R1.H3 := by
  intro k n hk hn condition
  rcases condition with small|bands
  · interval_cases k
    · exact MinimaxBinary.binary_gap n hn
    · linarith only [MinimaxArity.bands_gap 2 n hn MinimaxTernary.ternary_bands]
  · linarith only [MinimaxArity.bands_gap k n hn bands]
end H3_Part

theorem OMA.solution : type_of% @OMA.S_mo_89219.main :=
  OMA.R_mo_89219_R1.main H1_Part.h1_proof H2_Part.h2_proof H3_Part.h3_proof
