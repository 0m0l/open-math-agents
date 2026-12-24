import OMAStatements.S_mo_324865
import Mathlib

/-!
# Irreducibility of the q-factorial plus one

Write F = P n + 1. For a monic factor U of F, the cyclic group ring gives a
single exponent j for each 1 ≤ d ≤ n such that U.reverse = X^j U modulo X^d - 1.
At even d, differentiation at -1 recovers j modulo d from an integer
depending only on U. This also works for a product of two coprime orders
whose doubles are at most n.

For n ≥ 57 we use three successive orders with this property. At each of
the three first roots of unity at least one factor misses a small disk.
One factor misses two disks. The variation estimate identifies its two
integer lifts. The slope estimate and the total degree bound put the
difference from the derivative label strictly between zero and the product
of the two orders, contradicting divisibility. The analytic estimates are
assembled in Phase.Rates.large_of_envelopes and above_cutoff.

For 4 ≤ n ≤ 56 a prime specialization suffices because all roots have
modulus less than three. Value checks each primality certificate from
modular powers and gcds, with all numerical reductions inside the kernel.
-/

open Polynomial Finset

namespace QFactorial
noncomputable section

def P (n : ℕ) : ℤ[X] :=
  ∏ i ∈ range n, ∑ j ∈ range (i + 1), X ^ j

lemma geom_dvd {d n : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    (∑ j ∈ range d, (X : ℤ[X]) ^ j) ∣ P n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact dvd_prod_of_mem (fun i ↦ ∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j)
    (mem_range.mpr (show k < n by omega))

/- The integral group ring of the cyclic group records the sums of coefficients
   in each residue class. Inversion of the generator plays the role of conjugation. -/
abbrev Cyc (d : ℕ) := AddMonoidAlgebra ℤ (ZMod d)

namespace Cyclic
open AddMonoidAlgebra

variable {d : ℕ}

def gen (d : ℕ) : Cyc d := single 1 1
def invExp (d : ℕ) : Cyc d ≃ₐ[ℤ] Cyc d := domCongr ℤ ℤ (AddEquiv.neg _)
def aug (d : ℕ) : Cyc d →ₐ[ℤ] ℤ := lift ℤ ℤ (ZMod d) 1

lemma gen_pow (i : ℕ) : gen d ^ i = single (i : ZMod d) 1 := by
  rw [gen, single_pow, nsmul_eq_mul, mul_one, one_pow]

lemma gen_order : gen d ^ d = 1 := by
  rw [gen_pow, ZMod.natCast_self]
  rfl

lemma inv_coeff (f : Cyc d) (k : ZMod d) :
    (invExp d f).coeff k = f.coeff (-k) := by
  rw [invExp, coeff_domCongr]
  rfl

lemma inv_invExp (f : Cyc d) : invExp d (invExp d f) = f := by
  ext k
  rw [inv_coeff, inv_coeff, neg_neg]

variable [NeZero d]

lemma aug_sum (f : Cyc d) : aug d f = ∑ i, f.coeff i := by
  rw [aug, lift_apply', Finsupp.sum_fintype _ _ (by simp)]
  simp

lemma aug_inv (f : Cyc d) : aug d (invExp d f) = aug d f := by
  simp only [aug_sum, inv_coeff]
  exact Equiv.sum_comp (Equiv.neg (ZMod d)) f.coeff

lemma inv_of_fixed (f : Cyc d) (h : f * gen d = f) : invExp d f = f := by
  have he (k : ZMod d) : f * single k 1 = f := by
    have ht (m : ℕ) : f * gen d ^ m = f := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mul_assoc, ih, h]
    simpa only [gen_pow, ZMod.natCast_zmod_val] using ht k.val
  have hc (k : ZMod d) : f.coeff 0 = f.coeff k := by
    simpa using congrArg (fun t : Cyc d ↦ t.coeff k) (he k)
  ext k
  rw [inv_coeff, ← hc (-k), hc k]

lemma monomial_of_norm {f : Cyc d} (h : f * invExp d f = 1) (ha : aug d f = 1) :
    ∃ k : ZMod d, f = single k 1 := by
  have hs : ∑ i, f.coeff i * f.coeff i = 1 := by
    have h0 := congrArg (fun t : Cyc d ↦ t.coeff 0) h
    change (f * invExp d f).coeff 0 = (1 : Cyc d).coeff 0 at h0
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)] at h0
    simpa [inv_coeff] using h0
  have hf : f ≠ 0 := by
    intro e
    simp [e] at ha
  obtain ⟨k, hk⟩ : ∃ k, f.coeff k ≠ 0 := by
    by_contra! hh
    apply hf
    ext i
    simpa using hh i
  have hk1 : 1 ≤ f.coeff k * f.coeff k := by
    rcases lt_or_gt_of_ne hk with h' | h'
    · nlinarith [show f.coeff k ≤ -1 by omega]
    · nlinarith [show 1 ≤ f.coeff k by omega]
  have hz (i : ZMod d) (hi : i ≠ k) : f.coeff i = 0 := by
    have hle := sum_le_sum_of_subset_of_nonneg
      (show ({i, k} : Finset (ZMod d)) ⊆ univ from subset_univ _)
      (f := fun j ↦ f.coeff j * f.coeff j) (fun j _ _ ↦ mul_self_nonneg _)
    rw [sum_pair hi, hs] at hle
    nlinarith
  rw [aug_sum, sum_eq_single k (fun i _ hi ↦ hz i hi) (by simp)] at ha
  refine ⟨k, ?_⟩
  ext i
  by_cases e : i = k
  · simpa [e] using ha
  · simp [hz i e, Ne.symm e]

lemma factor_shift {p u v : Cyc d} (hp : p * gen d = p) (huv : u * v = p + 1) :
    ∃ k : ZMod d, invExp d u = single k 1 * u := by
  have hp' := inv_of_fixed p hp
  have ha (t : Cyc d) : invExp d t * p = t * p := by
    have ht : t * p * gen d = t * p := by rw [mul_assoc, hp]
    simpa only [map_mul, hp'] using inv_of_fixed _ ht
  have huv' : invExp d u * invExp d v = p + 1 := by
    rw [← map_mul, huv, map_add, hp', map_one]
  let b := invExp d u * v - p
  have hb : b * invExp d b = 1 := by
    dsimp [b]
    rw [map_sub, map_mul, inv_invExp, hp']
    calc
      _ = (u * v) * (invExp d u * invExp d v) -
          (invExp d u * p) * v - (invExp d v * p) * u + p ^ 2 := by ring
      _ = 1 := by
        rw [ha, ha, huv, huv', mul_right_comm u p v, mul_right_comm v p u,
          mul_comm v u, huv]
        ring
  have hb' : aug d b = 1 := by
    dsimp [b]
    rw [map_sub, map_mul, aug_inv, ← map_mul, huv, map_add, map_one, add_sub_cancel_left]
  obtain ⟨k, hk⟩ := monomial_of_norm hb hb'
  refine ⟨k, ?_⟩
  rw [← hk]
  dsimp [b]
  rw [sub_mul, mul_assoc, mul_comm v u, huv, mul_add, ha, mul_one, mul_comm p u]
  ring

lemma shift {n : ℕ} (hn : d ≤ n) {u v : ℤ[X]} (huv : u * v = P n + 1) :
    ∃ k : ZMod d, invExp d (aeval (gen d) u) = single k 1 * aeval (gen d) u := by
  apply factor_shift (p := aeval (gen d) (P n)) (v := aeval (gen d) v)
  · obtain ⟨a, ha⟩ := geom_dvd (NeZero.pos d) hn
    rw [ha, map_mul, map_sum]
    simp only [map_pow, aeval_X]
    apply sub_eq_zero.mp
    rw [mul_right_comm, ← sub_mul, ← mul_sub_one, geom_sum_mul, gen_order, sub_self, zero_mul]
  · rw [← map_mul, huv, map_add, map_one]

/-- Specialize the group ring at any d-th root, even in positive characteristic. -/
def character {R : Type*} [CommRing R] {z : R} (hz : z ^ d = 1) :
    Multiplicative (ZMod d) →* R where
  toFun i := z ^ i.toAdd.val
  map_one' := by change z ^ (0 : ZMod d).val = 1; simp
  map_mul' i j := by
    change z ^ (i.toAdd + j.toAdd).val = z ^ i.toAdd.val * z ^ j.toAdd.val
    rw [← pow_add]
    apply pow_eq_pow_of_modEq _ hz
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

def specialize {R : Type*} [CommRing R] {z : R} (hz : z ^ d = 1) :
    Cyc d →ₐ[ℤ] R := lift ℤ R (ZMod d) (character hz)

lemma spec_single {R : Type*} [CommRing R] {z : R} (hz : z ^ d = 1) (k : ZMod d) :
    specialize hz (single k 1) = z ^ k.val := by
  rw [specialize, lift_single, one_smul]
  rfl

lemma spec_gen {R : Type*} [CommRing R] {z : R} (hz : z ^ d = 1) :
    specialize hz (gen d) = z := by
  rw [gen, spec_single]
  calc
    _ = z ^ 1 := pow_eq_pow_of_modEq (by rw [← ZMod.natCast_eq_natCast_iff]; simp) hz
    _ = z := pow_one _

lemma spec_reverse {R : Type*} [CommRing R] {z : R} (hz : z ^ d = 1) (u : ℤ[X]) :
    aeval z u.reverse =
      specialize hz (invExp d (aeval (gen d) u)) * z ^ u.natDegree := by
  let y := specialize hz (invExp d (gen d))
  have hzy : z * y = 1 := by
    dsimp [y]
    conv_lhs => lhs; rw [← spec_gen hz]
    rw [← map_mul]
    have he : gen d * invExp d (gen d) = 1 := by
      rw [gen, invExp, domCongr_single, single_mul_single]
      change single ((1 : ZMod d) + -1) (1 * 1 : ℤ) = _
      rw [add_neg_cancel, mul_one]
      rfl
    rw [he, map_one]
  let _ : Invertible y := ⟨z, hzy, by rw [mul_comm, hzy]⟩
  rw [← aeval_algHom_apply, ← aeval_algHom_apply]
  change aeval z u.reverse = aeval y u * z ^ u.natDegree
  have hr : aeval z u.reverse * y ^ u.natDegree = aeval y u :=
    eval₂_reverse_mul_pow (algebraMap ℤ R) y u
  rw [← hr, mul_assoc, ← mul_pow, mul_comm y z, hzy, one_pow, mul_one]

/-- The same residue works simultaneously at every d-th root in every commutative ring. -/
theorem common_exponent {n : ℕ} (hn : d ≤ n) {u v : ℤ[X]} (huv : u * v = P n + 1) :
    ∃ j : ℕ, j < d ∧ ∀ (R : Type) [CommRing R] (z : R), z ^ d = 1 →
      aeval z u.reverse = z ^ j * aeval z u := by
  obtain ⟨k, hk⟩ := shift hn huv
  refine ⟨(k.val + u.natDegree) % d, Nat.mod_lt _ (NeZero.pos d), ?_⟩
  intro R _ z hz
  rw [spec_reverse hz, hk, map_mul, spec_single, ← aeval_algHom_apply, spec_gen]
  have he : z ^ ((k.val + u.natDegree) % d) = z ^ (k.val + u.natDegree) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz
  rw [he, pow_add]
  ring

end Cyclic

lemma case_one : Irreducible (P 1 + 1) := by
  have he : P 1 + 1 = C (2 : ℤ) := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, map_add, map_one]
    simp [P]
  rw [he]
  exact (Polynomial.prime_C_iff.mpr Int.prime_two).irreducible

lemma case_two : Irreducible (P 2 + 1) := by
  have he : P 2 + 1 = X - C (-2 : ℤ) := by
    norm_num [P, prod_range_succ, sum_range_succ]
    ring
  rw [he]
  exact irreducible_X_sub_C _

lemma monic_P (n : ℕ) : (P n).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_geom_sum_X (Nat.succ_ne_zero i)

lemma degree_geom (k : ℕ) : (∑ j ∈ range (k + 1), (X : ℤ[X]) ^ j).natDegree = k := by
  have h := congrArg natDegree (geom_sum_mul (X : ℤ[X]) (k + 1))
  have h₁ := (monic_geom_sum_X (R := ℤ) (Nat.succ_ne_zero k)).ne_zero
  have h₂ : (X : ℤ[X]) - 1 ≠ 0 := by simpa using (monic_X_sub_C (1 : ℤ)).ne_zero
  rw [natDegree_mul h₁ h₂, ← C_1, natDegree_X_sub_C, natDegree_X_pow_sub_C] at h
  exact Nat.add_right_cancel h

lemma degree_P (n : ℕ) : (P n).natDegree * 2 = n * (n - 1) := by
  unfold P
  rw [natDegree_prod_of_monic (h := fun i _ ↦ monic_geom_sum_X (Nat.succ_ne_zero i))]
  simp only [degree_geom, sum_range_id_mul_two]

lemma degree_pos_P {n : ℕ} (hn : 2 ≤ n) : 0 < (P n).natDegree := by
  have hp : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  rw [← degree_P] at hp
  omega

lemma monic_F {n : ℕ} (hn : 2 ≤ n) : (P n + 1).Monic := by
  apply (monic_P n).add_of_left
  rw [degree_one]
  exact natDegree_pos_iff_degree_pos.mp (degree_pos_P hn)

lemma reduce_factors {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ u v : ℤ[X], u.Monic → v.Monic → u * v = P n + 1 →
      0 < u.natDegree → 0 < v.natDegree → False) : Irreducible (P n + 1) := by
  rw [(monic_F hn).irreducible_iff_natDegree]
  refine ⟨fun e ↦ (monic_P n).ne_zero (add_right_cancel (e.trans (zero_add _).symm)), ?_⟩
  intro u v hu hv huv
  by_contra! h0
  exact h u v hu hv huv (Nat.pos_of_ne_zero h0.1) (Nat.pos_of_ne_zero h0.2)

section Roots
open Real

private def firstRoot (d : ℕ) : ℂ := Complex.exp (Complex.I * ((2 * (π / d) : ℝ) : ℂ))

private lemma primitive_first {d : ℕ} (hd : 0 < d) : IsPrimitiveRoot (firstRoot d) d := by
  have e : firstRoot d = Complex.exp (2 * π * Complex.I / d) := by
    unfold firstRoot
    congr 1
    push_cast
    ring
  rw [e]
  exact Complex.isPrimitiveRoot_exp d hd.ne'

private lemma chord {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    ‖firstRoot d ^ k - 1‖ = 2 * Real.sin (k * (π / d)) := by
  have e : firstRoot d ^ k =
      Complex.exp (Complex.I * ((2 * (k * (π / d)) : ℝ) : ℂ)) := by
    rw [firstRoot, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ht : (k : ℝ) * (π / d) ≤ π := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (d : ℝ)), mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) pi_pos.le
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ht))]

private lemma large_order {n d : ℕ} (hn : 3 ≤ n) (hd : n < d) :
    1 < ‖aeval (firstRoot d) (P n)‖ := by
  have hd0 : 0 < d := by omega
  let t := π / d
  have ht : 0 < t := by unfold t; positivity
  have htπ : (d : ℝ) * t = π := mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)
  have ht4 : 4 * t ≤ π := by
    rw [← htπ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 ≤ d by omega)) ht.le
  have hchord : ‖firstRoot d - 1‖ = 2 * Real.sin t := by
    simpa [t] using chord hd0 (show 1 ≤ d by omega)
  have hpos : 0 < ‖firstRoot d - 1‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr ((primitive_first hd0).ne_one (by omega)))
  unfold P
  rw [map_prod, norm_prod]
  simp only [map_sum, map_pow, aeval_X]
  have hone : (∏ _ ∈ range n, (1 : ℝ)) = 1 := prod_const_one
  rw [← hone]
  apply Finset.prod_lt_prod (fun _ _ ↦ zero_lt_one)
  · intro i hi
    have hi' := mem_range.mp hi
    have hlo : t ≤ (↑(i + 1 : ℕ) : ℝ) * t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ ↑(i + 1 : ℕ) by exact_mod_cast (show 1 ≤ i + 1 by omega)) ht.le
    have hhi : (↑(i + 1 : ℕ) : ℝ) * t + t ≤ π := by
      rw [← htπ, ← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i + 1 + 1 ≤ d by omega)) ht.le
    apply le_of_mul_le_mul_right _ hpos
    rw [one_mul, ← norm_mul, geom_sum_mul, chord hd0 (show i + 1 ≤ d by omega), hchord]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases hc : (↑(i + 1 : ℕ) : ℝ) * t ≤ π / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hc hlo
    · rw [← Real.sin_pi_sub (↑(i + 1 : ℕ) * t)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · refine ⟨1, mem_range.mpr (by omega), ?_⟩
    apply lt_of_mul_lt_mul_right _ hpos.le
    rw [one_mul, ← norm_mul, geom_sum_mul, chord hd0 (show 1 + 1 ≤ d by omega), hchord]
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    change Real.sin t < Real.sin (((↑(1 + 1 : ℕ)) : ℝ) * t)
    push_cast
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith

lemma no_torsion {n k : ℕ} (hn : 3 ≤ n) {z : ℂ} (hk : 0 < k) (hz : z ^ k = 1) :
    aeval z (P n + 1) ≠ 0 := by
  intro e
  obtain ⟨d, hd, hp⟩ := IsPrimitiveRoot.exists_pos hz hk.ne'
  by_cases hd1 : d = 1
  · subst d
    have hz1 : z = 1 := by simpa using hp.pow_eq_one
    subst z
    have hcast : aeval (1 : ℂ) (P n + 1) = ↑((∏ i ∈ range n, (i+1)) + 1 : ℕ) := by
      simp only [P, map_add, map_one, map_prod, map_sum, map_pow, aeval_X, one_pow,
        sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_prod, Nat.cast_one]
    rw [hcast, Nat.cast_eq_zero] at e
    exact Nat.succ_ne_zero _ e
  by_cases hd' : d ≤ n
  · have hs : ∑ j ∈ range d, z ^ j = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr (hp.ne_one (by omega)))
      rw [geom_sum_mul, hp.pow_eq_one, sub_self]
    obtain ⟨q, hq⟩ := geom_dvd hd hd'
    simp [hq, hs] at e
  have hprim := primitive_first hd
  have hdiv := minpoly.isIntegrallyClosed_dvd (hp.isIntegral hd) e
  rw [← cyclotomic_eq_minpoly hp hd, cyclotomic_eq_minpoly hprim hd] at hdiv
  have hzero := (minpoly.isIntegrallyClosed_dvd_iff (hprim.isIntegral hd) _).mpr hdiv
  rw [map_add, map_one, add_eq_zero_iff_eq_neg] at hzero
  have hbig := large_order hn (lt_of_not_ge hd')
  rw [hzero, norm_neg, norm_one] at hbig
  exact lt_irrefl _ hbig

end Roots

lemma reciprocity (n : ℕ) {z w : ℂ} (hz : z * w = 1) :
    aeval w (P n) * z ^ (∑ i ∈ range n, i) = aeval z (P n) := by
  simp only [P, map_prod, map_sum, map_pow, aeval_X]
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [sum_mul, ← sum_range_reflect (fun j ↦ z ^ j)]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  change w ^ j * z ^ i = z ^ (i + 1 - 1 - j)
  rw [Nat.add_sub_cancel]
  calc
    _ = w ^ j * (z ^ j * z ^ (i - j)) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    _ = _ := by rw [← mul_assoc, ← mul_pow, mul_comm w z, hz, one_pow, one_mul]

lemma no_inverse_pair {n : ℕ} (hn : 3 ≤ n) {z w : ℂ} (hz : z * w = 1)
    (he : aeval z (P n + 1) = 0) (he' : aeval w (P n + 1) = 0) : False := by
  have hsum : 0 < ∑ i ∈ range n, i := by
    have hp : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    rw [← sum_range_id_mul_two] at hp
    omega
  refine no_torsion hn hsum (z := z) ?_ he
  rw [map_add, map_one, add_eq_zero_iff_eq_neg] at he he'
  have h := reciprocity n hz
  simpa [he', he] using h

open scoped ComplexConjugate in
lemma no_unit_root {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    aeval z (P n + 1) ≠ 0 := by
  intro he
  have hc : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  apply no_inverse_pair hn hc he
  simpa [P] using congrArg (conj : ℂ → ℂ) he

section Reduction

lemma eval_zero_P (n : ℕ) : (P n).eval 0 = 1 := by
  simp [P, eval_prod, geom_sum_succ]

/-- A shifted reversal cannot agree with the original polynomial identically.
Any such equality would give a reciprocal pair among the roots of P + 1. -/
lemma shifted_ne {n : ℕ} (hn : 3 ≤ n) {u v : ℤ[X]} (hu : u.Monic)
    (huv : u * v = P n + 1) (hdu : 0 < u.natDegree) (a b : ℕ) :
    X ^ a * u.reverse - X ^ b * u ≠ 0 := by
  intro he
  have hdeg : 0 < (u.map (algebraMap ℤ ℂ)).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [hu.natDegree_map]; exact hdu)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg.ne'
  rw [IsRoot, eval_map_algebraMap] at hz
  have hf : aeval z (P n + 1) = 0 := by rw [← huv, map_mul, hz, zero_mul]
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hc := congrArg (algebraMap ℤ ℂ) (eval_zero_P n)
    rw [map_one, ← eval_map_apply, map_zero, eval_map_algebraMap] at hc
    rw [map_add, map_one, hc] at hf
    norm_num at hf
  have he' := congrArg (aeval z) (sub_eq_zero.mp he)
  rw [map_mul, map_mul, map_pow, map_pow, aeval_X, hz, mul_zero] at he'
  have hr := (mul_eq_zero.mp he').resolve_left (pow_ne_zero _ hz0)
  let _ : Invertible z⁻¹ := ⟨z, mul_inv_cancel₀ hz0, inv_mul_cancel₀ hz0⟩
  have hi : aeval z u.reverse * (z⁻¹) ^ u.natDegree = aeval (z⁻¹) u :=
    eval₂_reverse_mul_pow (algebraMap ℤ ℂ) (z⁻¹) u
  apply no_inverse_pair hn (mul_inv_cancel₀ hz0) hf
  rw [← huv, map_mul, ← hi, hr, zero_mul, zero_mul]

lemma shift_degree {n d : ℕ} (hn : 3 ≤ n) {u v : ℤ[X]} (hu : u.Monic)
    (huv : u * v = P n + 1) (hdu : 0 < u.natDegree) {a b : ℕ}
    (h : ∀ (R : Type) [CommRing R] (z : R), z ^ d = 1 →
      z ^ a * aeval z u.reverse = z ^ b * aeval z u) :
    d ≤ max a b + u.natDegree := by
  let g := (X : ℤ[X]) ^ d - 1
  have hz : AdjoinRoot.root g ^ d = 1 := by
    have he : AdjoinRoot.mk g g = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk g (X ^ d - 1) = 0 at he
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at he
    exact sub_eq_zero.mp he
  have h' (S : Type) [CommRing S] [A : Algebra ℤ S] (z : S) (hz : z ^ d = 1) :
      z ^ a * aeval z u.reverse = z ^ b * aeval z u := by
    have e : A = Ring.toIntAlgebra S := Subsingleton.elim _ _
    subst A
    exact h S z hz
  have he := h' (AdjoinRoot g) _ hz
  have hdvd : g ∣ X ^ a * u.reverse - X ^ b * u := by
    apply (AdjoinRoot.mk_eq_mk (f := g)).mp
    rw [map_mul, map_mul, map_pow, map_pow, AdjoinRoot.mk_X]
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq] at he
    exact he
  calc
    d = g.natDegree := by rw [show g = X ^ d - C 1 by rw [C_1], natDegree_X_pow_sub_C]
    _ ≤ (X ^ a * u.reverse - X ^ b * u).natDegree := natDegree_le_of_dvd hdvd (shifted_ne hn hu huv hdu a b)
    _ ≤ max (X ^ a * u.reverse).natDegree (X ^ b * u).natDegree := natDegree_sub_le _ _
    _ ≤ _ := by
      apply max_le
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        exact Nat.add_le_add (le_max_left _ _) (reverse_natDegree_le u)
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        exact Nat.add_le_add_right (le_max_right _ _) _

lemma factor_degree {n : ℕ} (hn : 3 ≤ n) {u v : ℤ[X]} (hu : u.Monic)
    (huv : u * v = P n + 1) (hdu : 0 < u.natDegree) : n ≤ 2 * u.natDegree := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨j, hj, h⟩ := Cyclic.common_exponent (le_refl n) huv
  have hl := shift_degree hn hu huv hdu (d := n) (a := 0) (b := j) (by
    intro R _ z hz
    rw [pow_zero, one_mul, h R z hz])
  have hr := shift_degree hn hu huv hdu (d := n) (a := n - j) (b := 0) (by
    intro R _ z hz
    rw [pow_zero, h R z hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le, hz])
  omega

lemma case_three : Irreducible (P 3 + 1) := by
  apply reduce_factors (by decide)
  intro u v hu hv huv hdu hdv
  have hl := factor_degree (by decide : 3 ≤ 3) hu huv hdu
  have hr := factor_degree (by decide : 3 ≤ 3) hv ((mul_comm v u).trans huv) hdv
  have he := congrArg natDegree huv
  rw [natDegree_mul hu.ne_zero hv.ne_zero, ← C_1, natDegree_add_C] at he
  have hd := degree_P 3
  omega

end Reduction

namespace Value

/-- Each certificate witnesses a subgroup of order greater than the square
root of the candidate. Factors are listed with multiplicity. -/
abbrev Entry := ℕ × ℕ × List ℕ

def modPow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % m
  | k + 1, e =>
    if e = 0 then 1 % m else
    let r := modPow m a k (e / 4)
    (r ^ 4 * a ^ (e % 4)) % m

lemma modPow_eq (m a k e : ℕ) : modPow m a k e = a ^ e % m := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [modPow]
    split
    · subst e; rw [pow_zero]
    · have h : modPow m a k (e / 4) ≡ a ^ (e / 4) [MOD m] := by
        rw [ih]; exact Nat.mod_modEq _ _
      have he := (h.pow 4).mul (Nat.ModEq.refl (a ^ (e % 4)))
      rw [← pow_mul, ← pow_add, show e / 4 * 4 + e % 4 = e by omega] at he
      exact he

lemma has_factor {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : ∀ x ∈ fs, Nat.Prime x) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl (((Nat.dvd_prime (hf x (by simp))).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih (fun y hy ↦ hf y (by simp [hy])) h))

lemma partial_prime {p a m : ℕ} (hp : 2 ≤ p) (hm : p < m ^ 2)
    (ha : a ^ m % p = 1 % p)
    (h : ∀ q : ℕ, Nat.Prime q → q ∣ m → Nat.gcd (a ^ (m / q) % p + p - 1) p = 1) :
    Nat.Prime p := by
  by_contra hn
  let d := Nat.minFac p
  have hdp : d.Prime := Nat.minFac_prime (by omega)
  have hd : d ∣ p := Nat.minFac_dvd _
  have hd' : d ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
  have h₀ : 0 < m := by
    by_contra! h'
    have hzero : m = 0 := by omega
    rw [hzero] at hm
    norm_num at hm
  have h₁ : (a : ZMod d) ^ m = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod d), ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd hd (show a ^ m ≡ 1 [MOD p] from ha)
  have h₂ (q : ℕ) (hq : Nat.Prime q) (hq' : q ∣ m) : (a : ZMod d) ^ (m / q) ≠ 1 := by
    intro he
    have ht : ((a ^ (m / q) % p : ℕ) : ZMod d) = (a : ZMod d) ^ (m / q) := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      exact Nat.ModEq.of_dvd hd (Nat.mod_modEq _ _)
    have hv : d ∣ a ^ (m / q) % p + p - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_add, ht, he,
        (ZMod.natCast_eq_zero_iff _ _).mpr hd, Nat.cast_one, add_zero, sub_self]
    exact hdp.not_dvd_one (by rw [← h q hq hq']; exact Nat.dvd_gcd hv hd)
  let _ : NeZero d := ⟨hdp.ne_zero⟩
  have h₃ : orderOf (a : ZMod d) ≤ Fintype.card (ZMod d) := orderOf_le_card_univ
  rw [orderOf_eq_of_pow_and_pow_div_prime h₀ h₁ h₂, ZMod.card] at h₃
  exact (not_lt.mpr ((Nat.pow_le_pow_left h₃ 2).trans hd')) hm

/-- The products in a certificate are grouped into a binary tree so that
the modular powers needed to check neighboring leaves can be shared. -/
inductive Factors where
  | atom (q k : ℕ)
  | pair (l r : Factors)

namespace Factors

def value : Factors → ℕ
  | atom q k => q ^ (k + 1)
  | pair l r => value l * value r

def power (p a e : ℕ) := modPow p a (Nat.log2 e / 2 + 1) e

def check (p : ℕ) (known : ℕ → Bool) : Factors → ℕ → Bool
  | atom q k, b => known q && Nat.gcd (power p b (q ^ k) + p - 1) p == 1
  | pair l r, b =>
    check p known l (power p b r.value) && check p known r (power p b l.value)

lemma power_power (p b e t : ℕ) :
    power p b e ^ t % p = b ^ (e * t) % p := by
  rw [power, modPow_eq, pow_mul]
  exact (Nat.mod_modEq _ _).pow _

lemma sound {p : ℕ} {known : ℕ → Bool} (hk : ∀ q, known q = true → Nat.Prime q)
    (f : Factors) (b : ℕ) (hs : check p known f b = true)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ f.value) :
    Nat.gcd (b ^ (f.value / q) % p + p - 1) p = 1 := by
  induction f generalizing b with
  | atom t k =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, power, modPow_eq] at hs
    rw [value] at hd
    have ht := hk _ hs.1
    have he := (Nat.dvd_prime ht).mp (hq.dvd_of_dvd_pow hd)
    obtain rfl := he.resolve_left hq.ne_one
    rw [value, pow_succ, Nat.mul_div_cancel _ hq.pos]
    exact hs.2
  | pair l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at hs
    rw [value] at hd ⊢
    rcases hq.dvd_mul.mp hd with h | h
    · have ht := ihl _ hs.1 h
      rw [power_power, ← Nat.mul_div_assoc _ h, Nat.mul_comm r.value] at ht
      exact ht
    · have ht := ihr _ hs.2 h
      rw [power_power, ← Nat.mul_div_assoc _ h] at ht
      exact ht

def test (known : ℕ → Bool) (p a : ℕ) (f : Factors) :=
  let b := power p a ((p - 1) / f.value)
  decide (2 ≤ p) && decide (p < f.value ^ 2) &&
    (power p b f.value == 1 % p) && check p known f b

lemma split_and {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  simp [hx, hy]

/-- Check the two branches independently to limit the number of large
integer residues retained during a single kernel reduction. -/
lemma test_pair {p a : ℕ} {l r : Factors} {known : ℕ → Bool}
    (h₀ : (decide (2 ≤ p) && decide (p < (pair l r).value ^ 2) &&
      (power p (power p a ((p - 1) / (pair l r).value)) (pair l r).value == 1 % p)) = true)
    (hl : check p known l (power p (power p a ((p - 1) / (pair l r).value)) r.value) = true)
    (hr : check p known r (power p (power p a ((p - 1) / (pair l r).value)) l.value) = true) :
    test known p a (pair l r) = true := by
  unfold test
  apply split_and h₀
  rw [check]
  exact split_and hl hr

lemma test_sound {p a : ℕ} {f : Factors} {known : ℕ → Bool}
    (hk : ∀ q, known q = true → Nat.Prime q) (h : test known p a f = true) : p.Prime := by
  simp only [test, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hm⟩, ha⟩, hf⟩ := h
  apply partial_prime (a := power p a ((p - 1) / f.value)) hp hm
  · rw [power, modPow_eq] at ha
    exact ha
  · exact fun _ hq hd ↦ sound hk f _ hf hq hd

end Factors

def valid : List Entry → Bool
  | [] => true
  | (p, a, fs) :: rest =>
      let m := fs.prod
      let k := (p - 1) / m
      decide (2 ≤ p) && decide (p < m ^ 2) &&
      (modPow p a (Nat.log2 p / 2 + 1) (k * m) == 1 % p) &&
      fs.dedup.all (fun q ↦ ((q == 2) || rest.any (fun e ↦ e.1 == q)) &&
        (Nat.gcd (modPow p a (Nat.log2 p / 2 + 1) (k * (m / q)) + p - 1) p == 1)) &&
      valid rest

lemma valid_sound (l : List Entry) (hl : valid l = true) : ∀ e ∈ l, Nat.Prime e.1 := by
  induction l with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨p, a, fs⟩
    simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_dedup,
      Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, modPow_eq] at hl
    obtain ⟨⟨⟨⟨hp, hm⟩, hpow⟩, hall⟩, hrest⟩ := hl
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · apply partial_prime (a := a ^ ((p - 1) / fs.prod)) hp hm
      · rw [← pow_mul]
        exact hpow
      intro q hq hd
      have hf (x : ℕ) (hx : x ∈ fs) : x.Prime := by
        rcases (hall x hx).1 with rfl | ⟨d, hd', rfl⟩
        · exact Nat.prime_two
        · exact ih hrest d hd'
      rw [← pow_mul]
      exact (hall q (has_factor hq fs hf hd)).2
    · exact ih hrest e he

def geomVal (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => b * geomVal b k + 1

def value (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => value b k * geomVal b (k + 1)

lemma eval_value (b n : ℕ) : (P n).eval (b : ℤ) = (value b n : ℤ) := by
  have h (k : ℕ) : (∑ j ∈ range k, (b : ℤ) ^ j) = (geomVal b k : ℤ) := by
    induction k with
    | zero => simp [geomVal]
    | succ k ih => rw [geom_sum_succ, ih, geomVal, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  induction n with
  | zero => simp [P, value]
  | succ n ih =>
    unfold P at ih ⊢
    rw [prod_range_succ, eval_mul, ih, eval_finsetSum, value, Nat.cast_mul]
    simp only [eval_pow, eval_X, h]

lemma root_bound {n : ℕ} (hn : 2 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) :
    ‖a‖ < 3 := by
  by_contra! hb
  have hs (k : ℕ) : 1 ≤ ‖∑ j ∈ range (k + 1), a ^ j‖ ∧
      (0 < k → 1 < ‖∑ j ∈ range (k + 1), a ^ j‖) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [geom_sum_succ (n := k + 1)]
      have h := norm_sub_le (a * (∑ j ∈ range (k + 1), a ^ j) + 1) 1
      rw [add_sub_cancel_right, norm_one, norm_mul a] at h
      have ht := mul_le_mul hb ih.1 (by norm_num) (norm_nonneg _)
      constructor <;> intros <;> linarith
  have hp : 1 < ‖aeval a (P n)‖ := by
    simp only [P, map_prod, map_sum, map_pow, aeval_X, norm_prod]
    have ht := Finset.prod_lt_prod (s := range n) (f := fun _ ↦ (1 : ℝ))
      (g := fun i ↦ ‖∑ j ∈ range (i + 1), a ^ j‖)
      (fun _ _ ↦ zero_lt_one) (fun i _ ↦ (hs i).1)
      ⟨1, mem_range.mpr (by omega), (hs 1).2 (by decide)⟩
    simpa only [prod_const_one] using ht
  rw [map_add, map_one] at ha
  rw [eq_neg_of_add_eq_zero_left ha, norm_neg, norm_one] at hp
  exact lt_irrefl _ hp

lemma nonunit {n b : ℕ} (hn : 2 ≤ n) (hb : 5 ≤ b) {u v : ℤ[X]} (hu : u.Monic)
    (huv : u * v = P n + 1) (hdu : 0 < u.natDegree) : ¬ IsUnit (u.eval (b : ℤ)) := by
  intro he
  have he' : ‖aeval (b : ℂ) u‖ = 1 := by
    have h : aeval (b : ℂ) u = algebraMap ℤ ℂ (u.eval (b : ℤ)) := by
      rw [← eval_map_apply, map_natCast, eval_map_algebraMap]
    rw [h]
    rcases Int.isUnit_iff.mp he with h | h <;> simp [h]
  have aux (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ < 3) :
      1 ≤ ‖(s.map ((b : ℂ) - ·)).prod‖ ∧
      (0 < s.card → 1 < ‖(s.map ((b : ℂ) - ·)).prod‖) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      have h := abs_norm_sub_norm_le (b : ℂ) a
      rw [Complex.norm_natCast] at h
      have hd : 1 < ‖(b : ℂ) - a‖ := by
        linarith [hs a (Multiset.mem_cons_self _ _), (abs_le.mp h).2,
          show (5 : ℝ) ≤ b by exact_mod_cast hb]
      have ht := (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)).1
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      have hlt := hd.trans_le (le_mul_of_one_le_right (norm_nonneg _) ht)
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  let f := u.map (algebraMap ℤ ℂ)
  have hs := IsAlgClosed.splits f
  have hcard : 0 < f.roots.card := by rw [← hs.natDegree_eq_card_roots, hu.natDegree_map]; exact hdu
  have hroot (a : ℂ) (ha : a ∈ f.roots) : ‖a‖ < 3 := by
    have h : aeval a u = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots (hu.map _).ne_zero).mp ha
    apply root_bound hn
    rw [← huv, map_mul, h, zero_mul]
  have ht := (aux _ hroot).2 hcard
  rw [← hs.eval_eq_prod_roots_of_monic (hu.map _), eval_map_algebraMap, he'] at ht
  exact lt_irrefl _ ht

lemma certify {n : ℕ} (hn : 2 ≤ n) (b : ℕ) (hb : 5 ≤ b)
    (a : ℕ) (f : Factors) (rest : List Entry)
    (h : (valid rest && Factors.test
      (fun q ↦ (q == 2) || rest.any (fun e ↦ e.1 == q)) (value b n + 1) a f) = true) :
    Irreducible (P n + 1) := by
  have hp : Nat.Prime (value b n + 1) := by
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, ht⟩ := h
    apply Factors.test_sound _ ht
    intro q hq
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hq
    rcases hq with rfl | ⟨d, hd, rfl⟩
    · exact Nat.prime_two
    · exact valid_sound _ hr d hd
  apply reduce_factors hn
  intro u v hu hv huv hdu hdv
  have he : ((value b n + 1 : ℕ) : ℤ) = u.eval (b : ℤ) * v.eval (b : ℤ) := by
    rw [← eval_mul, huv, eval_add, eval_value, eval_one, Nat.cast_add, Nat.cast_one]
  exact ((Nat.prime_iff_prime_int.mp hp).irreducible.isUnit_or_isUnit he).elim
    (nonunit hn hb hu huv hdu) (nonunit hn hb hv ((mul_comm v u).trans huv) hdv)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case56 : Irreducible (P 56 + 1) := by
  apply certify (by decide) 1119 (by decide) 39
    (.pair (.pair (.pair (.pair (.atom 22102951991 10) (.pair (.atom 130604556178384639324201084956946632113204040497494921751 1) (.atom 196262949859847791766370170615055206545885969853653 1))) (.pair (.atom 119402286192337274281 4) (.pair (.atom 71248519973 7) (.atom 783953584961 6)))) (.pair (.pair (.pair (.atom 21989809827361 5) (.atom 14856678656083715254787742114954678108431839770314454118779073831788274561 0)) (.pair (.atom 554658837312499267378642668826771 1) (.atom 204826936634700847121 2))) (.pair (.pair (.atom 21589 13) (.atom 27579917 7)) (.pair (.atom 240943285613507 3) (.pair (.atom 1459 17) (.atom 53836488482133877822670749461970965830695441902326481601 0)))))) (.pair (.pair (.pair (.pair (.atom 1251043 8) (.pair (.atom 2434785922525181141278410007 1) (.atom 859 17))) (.pair (.atom 2 164) (.pair (.atom 2373221327044394193049 1) (.atom 120242362434353876995680970182526589312161 0)))) (.pair (.pair (.pair (.atom 1757473785577 2) (.atom 3854437769755106613782130806847967681 0)) (.pair (.atom 2006943951352661080476265856334154801 0) (.atom 352101037 3))) (.pair (.pair (.atom 41251799933335421 1) (.pair (.atom 3102271 4) (.atom 7 31))) (.pair (.atom 5 33) (.pair (.atom 278772639361 1) (.atom 63644099296541946061153 0)))))) (.pair (.pair (.pair (.pair (.pair (.atom 29 13) (.atom 71 10)) (.pair (.atom 9181 4) (.atom 5303 4))) (.pair (.pair (.atom 1117099 2) (.atom 2729 4)) (.pair (.atom 1783 4) (.atom 56343893 1)))) (.pair (.pair (.pair (.atom 948658949009809 0) (.atom 15975361 1)) (.pair (.atom 2341 3) (.pair (.atom 127 5) (.atom 1530071 1)))) (.pair (.pair (.atom 1445749 1) (.pair (.atom 1163 3) (.atom 1106827 1))) (.pair (.pair (.atom 552001 1) (.atom 48634665451 0)) (.pair (.atom 72551 1) (.atom 37 5)))))) (.pair (.pair (.pair (.pair (.pair (.atom 38557 1) (.atom 192268777 0)) (.pair (.atom 119038111 0) (.atom 113851009 0))) (.pair (.pair (.atom 9281 1) (.atom 19 5)) (.pair (.atom 353 2) (.pair (.atom 6421 1) (.atom 73 3))))) (.pair (.pair (.pair (.atom 15430213 0) (.atom 61 3)) (.pair (.atom 239 2) (.pair (.atom 3109 1) (.atom 3928429 0)))) (.pair (.pair (.atom 3247427 0) (.pair (.atom 1429 1) (.atom 531977 0))) (.pair (.atom 463867 0) (.pair (.atom 316681 0) (.atom 259277 0)))))) (.pair (.pair (.pair (.pair (.atom 11 4) (.pair (.atom 102881 0) (.atom 83497 0))) (.pair (.pair (.atom 57943 0) (.atom 229 1)) (.pair (.atom 35201 0) (.atom 34981 0)))) (.pair (.pair (.pair (.atom 32939 0) (.atom 13 3)) (.pair (.atom 26449 0) (.atom 23957 0))) (.pair (.pair (.atom 131 1) (.atom 12241 0)) (.pair (.atom 6301 0) (.pair (.atom 5881 0) (.atom 17 2)))))) (.pair (.pair (.pair (.pair (.atom 4001 0) (.atom 53 1)) (.pair (.atom 2707 0) (.pair (.atom 1697 0) (.atom 1489 0)))) (.pair (.pair (.atom 1481 0) (.pair (.atom 1103 0) (.atom 941 0))) (.pair (.pair (.atom 577 0) (.atom 23 1)) (.pair (.atom 523 0) (.atom 449 0))))) (.pair (.pair (.pair (.pair (.atom 421 0) (.atom 331 0)) (.pair (.atom 271 0) (.atom 223 0))) (.pair (.pair (.atom 211 0) (.atom 173 0)) (.pair (.atom 163 0) (.atom 113 0)))) (.pair (.pair (.pair (.atom 109 0) (.atom 107 0)) (.pair (.atom 103 0) (.pair (.atom 97 0) (.atom 83 0)))) (.pair (.pair (.atom 79 0) (.atom 67 0)) (.pair (.atom 59 0) (.pair (.atom 47 0) (.atom 31 0))))))))))))
    [(14856678656083715254787742114954678108431839770314454118779073831788274561, 2, [783953584961, 278772639361, 352101037, 373, 373]),
     (130604556178384639324201084956946632113204040497494921751, 2, [108011247455549948003933093, 5, 5, 5]),
     (53836488482133877822670749461970965830695441902326481601, 2, [840233429793525013, 12042800646199]),
     (196262949859847791766370170615055206545885969853653, 2, [522403951596830649443837858660896679958211]),
     (522403951596830649443837858660896679958211, 2, [12489605290755663558421137186253]),
     (120242362434353876995680970182526589312161, 2, [376588959620416765657933]),
     (3854437769755106613782130806847967681, 2, [373, 373, 373, 373, 373, 373, 3, 3, 3, 3, 3, 3]),
     (2006943951352661080476265856334154801, 2, [1672453292793884233730221546945129]),
     (1672453292793884233730221546945129, 2, [1562598052893743881]),
     (554658837312499267378642668826771, 2, [10899123217417, 42407]),
     (12489605290755663558421137186253, 2, [1040800440896305296535094765521]),
     (1040800440896305296535094765521, 2, [54580287775101679]),
     (2434785922525181141278410007, 2, [60669109355610027367]),
     (108011247455549948003933093, 2, [36345527909640373]),
     (376588959620416765657933, 2, [62660111, 30661]),
     (63644099296541946061153, 2, [531983051, 8386129]),
     (2373221327044394193049, 2, [9452654809309157]),
     (204826936634700847121, 2, [44227756117]),
     (119402286192337274281, 2, [1160722657459]),
     (60669109355610027367, 2, [62696581243]),
     (1562598052893743881, 2, [1860235777254457]),
     (840233429793525013, 2, [1428968418016199]),
     (54580287775101679, 2, [15868198639]),
     (41251799933335421, 2, [14423706270397]),
     (36345527909640373, 2, [3297293, 643]),
     (9452654809309157, 2, [989679527]),
     (1860235777254457, 2, [3690944002489]),
     (1428968418016199, 2, [4533007, 347]),
     (948658949009809, 13, [3067, 2003, 2, 2, 2]),
     (240943285613507, 2, [28724753]),
     (21989809827361, 2, [15270701269]),
     (14423706270397, 2, [36801553]),
     (12042800646199, 2, [2537463263]),
     (10899123217417, 2, [33751, 17317]),
     (3690944002489, 2, [124247, 641]),
     (1757473785577, 2, [19326491]),
     (1160722657459, 2, [335999, 7]),
     (783953584961, 2, [21589, 43]),
     (278772639361, 2, [2833, 967]),
     (71248519973, 2, [363512857]),
     (62696581243, 2, [3730607]),
     (48634665451, 2, [24677, 5, 5]),
     (44227756117, 2, [1228548781]),
     (22102951991, 7, [439, 331, 2]),
     (15868198639, 3, [71947, 2]),
     (15270701269, 2, [362449]),
     (2537463263, 2, [996647]),
     (1228548781, 2, [14249, 2, 2]),
     (989679527, 2, [1451143]),
     (531983051, 2, [22783, 2]),
     (363512857, 2, [2163767]),
     (352101037, 2, [4191679]),
     (192268777, 2, [2927, 7]),
     (119038111, 2, [172519]),
     (113851009, 2, [139, 79]),
     (62660111, 2, [6266011]),
     (56343893, 2, [11, 11, 11, 19]),
     (36801553, 2, [6037, 3]),
     (28724753, 2, [256471]),
     (27579917, 2, [4457, 2]),
     (19326491, 2, [12799]),
     (15975361, 2, [43, 43, 5]),
     (15430213, 2, [61231]),
     (8386129, 2, [58237]),
     (6266011, 2, [10993]),
     (4533007, 2, [24371]),
     (4191679, 2, [232871]),
     (3928429, 2, [131, 17]),
     (3730607, 5, [1123, 2]),
     (3297293, 2, [22279]),
     (3247427, 2, [2549]),
     (3102271, 2, [103409]),
     (2163767, 2, [1667]),
     (1530071, 2, [8053]),
     (1451143, 2, [349, 7]),
     (1445749, 2, [373, 2, 2]),
     (1251043, 2, [373, 3]),
     (1117099, 2, [151, 3, 3]),
     (1106827, 2, [19, 19, 3]),
     (996647, 2, [277, 7]),
     (552001, 3, [5, 5, 5, 23]),
     (531977, 2, [2293]),
     (463867, 3, [313, 3]),
     (362449, 2, [839]),
     (335999, 2, [12923]),
     (316681, 3, [29, 13, 3]),
     (259277, 2, [1223]),
     (256471, 5, [103, 5]),
     (232871, 2, [73, 11]),
     (172519, 2, [28753]),
     (124247, 2, [73, 23]),
     (103409, 3, [281, 2]),
     (102881, 2, [643]),
     (83497, 5, [71, 2, 2, 2]),
     (72551, 2, [1451]),
     (71947, 2, [571]),
     (61231, 3, [157, 2]),
     (58237, 5, [211, 3]),
     (57943, 2, [37, 3, 3]),
     (42407, 2, [233]),
     (38557, 2, [3, 3, 3, 3, 2, 2]),
     (35201, 3, [2, 2, 2, 2, 2, 2, 2, 11]),
     (34981, 2, [53, 2, 2]),
     (33751, 2, [5, 5, 5, 5]),
     (32939, 2, [383]),
     (30661, 2, [73, 3]),
     (28753, 2, [599]),
     (26449, 7, [29, 2, 2, 2]),
     (24677, 2, [199]),
     (24371, 2, [2437]),
     (23957, 2, [113, 2]),
     (22783, 2, [3797]),
     (22279, 3, [79, 2]),
     (21589, 2, [257]),
     (17317, 2, [37, 2, 2]),
     (14249, 2, [137]),
     (12923, 2, [71, 2]),
     (12799, 13, [3, 3, 3, 3, 2]),
     (12241, 3, [17, 3, 3]),
     (10993, 2, [229]),
     (9281, 3, [2, 2, 2, 2, 2, 2, 5]),
     (9181, 2, [3, 3, 3, 2, 2]),
     (8053, 2, [61, 3]),
     (6421, 2, [107]),
     (6301, 2, [5, 5, 2, 2]),
     (6037, 2, [503]),
     (5881, 2, [7, 7, 3]),
     (5303, 2, [241]),
     (4457, 2, [557]),
     (4001, 2, [5, 5, 5]),
     (3797, 2, [73]),
     (3109, 2, [37, 3]),
     (3067, 2, [73]),
     (2927, 2, [19, 7]),
     (2833, 2, [59]),
     (2729, 3, [31, 2]),
     (2707, 2, [41, 2]),
     (2549, 2, [7, 7, 2]),
     (2437, 2, [29, 3]),
     (2341, 2, [13, 2, 2]),
     (2293, 2, [191]),
     (2003, 3, [13, 7]),
     (1783, 2, [3, 3, 3, 3]),
     (1697, 2, [53]),
     (1667, 2, [7, 7]),
     (1489, 2, [31, 3]),
     (1481, 2, [37, 5]),
     (1459, 3, [3, 3, 3, 3]),
     (1451, 2, [29, 2]),
     (1429, 3, [17, 3]),
     (1223, 2, [47]),
     (1163, 2, [83]),
     (1123, 2, [17, 2]),
     (1103, 5, [29, 2]),
     (967, 3, [23, 2]),
     (941, 2, [47]),
     (859, 2, [13, 3]),
     (839, 2, [419]),
     (643, 2, [107]),
     (641, 3, [2, 2, 2, 2, 2]),
     (599, 7, [23, 2]),
     (577, 5, [2, 2, 2, 2, 2]),
     (571, 2, [19, 2]),
     (557, 2, [139]),
     (523, 2, [29]),
     (503, 2, [251]),
     (449, 3, [2, 2, 2, 2, 2]),
     (439, 2, [73]),
     (421, 2, [7, 3]),
     (419, 2, [19, 2]),
     (383, 2, [191]),
     (373, 2, [31]),
     (353, 3, [2, 2, 2, 2, 2]),
     (349, 2, [29]),
     (347, 2, [173]),
     (331, 3, [11, 2]),
     (313, 2, [13, 3]),
     (281, 3, [2, 2, 2, 5]),
     (277, 2, [23]),
     (271, 2, [3, 3, 3]),
     (257, 3, [2, 2, 2, 2, 2]),
     (251, 3, [5, 5]),
     (241, 7, [2, 2, 2, 2]),
     (239, 2, [17]),
     (233, 2, [29]),
     (229, 2, [19]),
     (223, 2, [37]),
     (211, 2, [7, 3]),
     (199, 3, [11, 2]),
     (191, 2, [19]),
     (173, 2, [43]),
     (163, 2, [3, 3, 3]),
     (157, 2, [13]),
     (151, 3, [5, 5]),
     (139, 2, [23]),
     (137, 2, [17]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (109, 3, [3, 3, 3]),
     (107, 2, [53]),
     (103, 2, [17]),
     (97, 5, [2, 2, 2, 2]),
     (83, 2, [41]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case4 : Irreducible (P 4 + 1) := by
  apply certify (by decide) 5 (by decide) 5
    (.pair (.atom 31 0) (.atom 2 2))
    [(31, 3, [5, 2]),
     (5, 2, [2, 2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case5 : Irreducible (P 5 + 1) := by
  apply certify (by decide) 5 (by decide) 5
    (.pair (.atom 71 0) (.pair (.atom 31 0) (.atom 2 1)))
    [(71, 7, [7, 2]),
     (31, 3, [5, 2]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case6 : Irreducible (P 6 + 1) := by
  apply certify (by decide) 5 (by decide) 2
    (.pair (.atom 31 1) (.pair (.atom 3 3) (.atom 7 0)))
    [(31, 3, [5, 2]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case54 : Irreducible (P 54 + 1) := by
  apply certify (by decide) 1859 (by decide) 26
    (.pair (.pair (.pair (.pair (.atom 11949541426681 9) (.atom 493205121637599272922976873760701 3)) (.pair (.pair (.atom 1727941 12) (.atom 145647725441 5)) (.pair (.atom 1305493827333005943361 2) (.pair (.atom 258009399003945957481 2) (.atom 41251788666389246947 2))))) (.pair (.pair (.pair (.atom 34153966035981122801 2) (.atom 1609 17)) (.pair (.atom 1167014269 5) (.pair (.atom 142637959743308811625031761 1) (.atom 22310107 6)))) (.pair (.pair (.atom 17866703 6) (.pair (.atom 9511308731 4) (.atom 985619985931374552550677747591243217408180030201 0))) (.pair (.pair (.atom 9668301469019227 2) (.atom 307 17)) (.pair (.atom 31 26) (.atom 3414625048051760730802271503434107550761 0)))))) (.pair (.pair (.pair (.pair (.pair (.atom 2018440093 3) (.atom 6361 8)) (.pair (.atom 30778779309819161 1) (.atom 5912237017 2))) (.pair (.pair (.atom 28427160083847894625033535473 0) (.pair (.atom 16762930360301 1) (.atom 142714688048026041229098961 0))) (.pair (.atom 415802729 2) (.pair (.atom 3560876336681 1) (.atom 2 76))))) (.pair (.pair (.pair (.atom 5 32) (.pair (.atom 61803690469 1) (.atom 3583 5))) (.pair (.pair (.atom 181 8) (.atom 3 39)) (.pair (.atom 3260492099 1) (.atom 3174722189 1)))) (.pair (.pair (.pair (.atom 491 6) (.atom 739 5)) (.pair (.atom 383596877 1) (.atom 7 19))) (.pair (.pair (.atom 26218587155695553 0) (.atom 211 6)) (.pair (.atom 135661 2) (.pair (.atom 19 11) (.atom 122833 2))))))) (.pair (.pair (.pair (.pair (.pair (.atom 109201 2) (.atom 332633116035613 0)) (.pair (.atom 56101 2) (.pair (.atom 6474007 1) (.atom 2818335799057 0)))) (.pair (.pair (.atom 1203972423883 0) (.pair (.atom 251 4) (.atom 661607 1))) (.pair (.atom 295519570529 0) (.pair (.atom 153895843817 0) (.atom 4217 2))))) (.pair (.pair (.pair (.pair (.atom 19929735229 0) (.atom 313 3)) (.pair (.atom 6438784601 0) (.atom 5430601721 0))) (.pair (.pair (.atom 41 5) (.atom 1423 2)) (.pair (.atom 2631655217 0) (.atom 37 5)))) (.pair (.pair (.pair (.atom 48761 1) (.atom 1057363001 0)) (.pair (.atom 955608151 0) (.atom 644497303 0))) (.pair (.pair (.atom 537491611 0) (.atom 91410601 0)) (.pair (.atom 97 3) (.atom 83069281 0)))))) (.pair (.pair (.pair (.pair (.pair (.atom 74703697 0) (.atom 57586621 0)) (.pair (.atom 4049 1) (.pair (.atom 3917 1) (.atom 61 3)))) (.pair (.pair (.atom 10180801 0) (.atom 9365599 0)) (.pair (.atom 5585473 0) (.pair (.atom 4789601 0) (.atom 1999 1))))) (.pair (.pair (.pair (.atom 2277797 0) (.pair (.atom 1229521 0) (.atom 1051 1))) (.pair (.atom 1051601 0) (.pair (.atom 1013 1) (.atom 941 1)))) (.pair (.pair (.atom 859 1) (.pair (.atom 649751 0) (.atom 595981 0))) (.pair (.atom 520073 0) (.pair (.atom 213721 0) (.atom 443 1)))))) (.pair (.pair (.pair (.pair (.atom 401 1) (.pair (.atom 397 1) (.atom 124477 0))) (.pair (.pair (.atom 117833 0) (.atom 97549 0)) (.pair (.atom 92627 0) (.atom 76649 0)))) (.pair (.pair (.pair (.atom 53101 0) (.atom 229 1)) (.pair (.atom 46489 0) (.atom 39161 0))) (.pair (.pair (.atom 36373 0) (.atom 157 1)) (.pair (.atom 21121 0) (.atom 139 1))))) (.pair (.pair (.pair (.pair (.atom 10729 0) (.atom 101 1)) (.pair (.atom 8737 0) (.atom 8297 0))) (.pair (.pair (.atom 5881 0) (.atom 5741 0)) (.pair (.atom 4999 0) (.pair (.atom 17 2) (.atom 4409 0))))) (.pair (.pair (.pair (.atom 3877 0) (.atom 3823 0)) (.pair (.pair (.atom 53 1) (.atom 2591 0)) (.atom 2539 0))) (.pair (.pair (.atom 2311 0) (.pair (.atom 43 1) (.atom 1093 0))) (.pair (.pair (.atom 811 0) (.atom 659 0)) (.pair (.atom 641 0) (.atom 29 0)))))))))))
    [(985619985931374552550677747591243217408180030201, 2, [782883403678122738751702591986730663393]),
     (3414625048051760730802271503434107550761, 2, [47294287140484177, 4547]),
     (782883403678122738751702591986730663393, 5, [6333051948452046403, 2, 2, 2]),
     (493205121637599272922976873760701, 2, [11949541426681, 9511308731]),
     (28427160083847894625033535473, 2, [5223528209836679]),
     (142714688048026041229098961, 2, [338312561, 1727941]),
     (142637959743308811625031761, 2, [13, 13, 13, 13, 13, 13, 13, 13, 11, 11, 11, 11]),
     (1305493827333005943361, 2, [3546503047, 13]),
     (258009399003945957481, 37, [211, 211, 3, 3, 3, 19, 17, 2, 2, 2, 7]),
     (41251788666389246947, 2, [929, 307, 181, 13, 13]),
     (34153966035981122801, 2, [9101775841]),
     (6333051948452046403, 2, [81192973698103159]),
     (81192973698103159, 2, [4510720761005731]),
     (47294287140484177, 2, [4746569, 331]),
     (30778779309819161, 2, [2010703, 2459]),
     (26218587155695553, 3, [599, 283, 2, 2, 2, 2, 2, 2, 47]),
     (9668301469019227, 2, [48829805399087]),
     (5223528209836679, 2, [321423877]),
     (4510720761005731, 2, [8702279, 673]),
     (332633116035613, 2, [39628109]),
     (48829805399087, 2, [105727, 67]),
     (16762930360301, 2, [56611, 191]),
     (11949541426681, 3, [1727941, 3]),
     (3560876336681, 2, [24509, 271]),
     (2818335799057, 2, [17327, 3761]),
     (1203972423883, 2, [16553, 83]),
     (295519570529, 2, [9109, 13, 13]),
     (153895843817, 2, [317, 139, 11]),
     (145647725441, 2, [8429, 7, 7]),
     (61803690469, 2, [9829, 2371]),
     (19929735229, 2, [18047, 13]),
     (9511308731, 2, [12352349]),
     (9101775841, 2, [2269, 61]),
     (6438784601, 2, [1597, 1061]),
     (5912237017, 2, [690037]),
     (5430601721, 2, [7986179]),
     (3546503047, 2, [197027947]),
     (3260492099, 2, [2444147]),
     (3174722189, 2, [6421, 11]),
     (2631655217, 3, [7937, 2, 2, 2]),
     (2018440093, 2, [168203341]),
     (1167014269, 2, [3511, 1319]),
     (1057363001, 2, [1307, 5, 5]),
     (955608151, 2, [910103]),
     (644497303, 2, [170773]),
     (537491611, 2, [5972129]),
     (415802729, 2, [557, 499]),
     (383596877, 2, [567451]),
     (338312561, 2, [4228907]),
     (321423877, 2, [330683]),
     (197027947, 2, [10945997]),
     (168203341, 2, [934463]),
     (91410601, 11, [2087, 2, 2, 2]),
     (83069281, 2, [67, 41, 5]),
     (74703697, 2, [1556327]),
     (57586621, 2, [199, 53]),
     (39628109, 2, [991, 13]),
     (22310107, 2, [1409, 7]),
     (17866703, 2, [1276193]),
     (12352349, 2, [3088087]),
     (10945997, 2, [2736499]),
     (10180801, 13, [101, 2, 2, 2, 2, 2]),
     (9365599, 2, [15767]),
     (8702279, 11, [1699, 2]),
     (7986179, 2, [3993089]),
     (6474007, 2, [3, 3, 3, 3, 3, 11]),
     (5972129, 2, [186629]),
     (5585473, 2, [9697]),
     (4789601, 2, [5987]),
     (4746569, 2, [593321]),
     (4228907, 2, [151, 19]),
     (3993089, 2, [709, 11]),
     (3088087, 2, [514681]),
     (2736499, 2, [15727]),
     (2444147, 2, [33029]),
     (2277797, 2, [43, 41]),
     (2010703, 2, [335117]),
     (1727941, 3, [929, 3]),
     (1556327, 2, [778163]),
     (1276193, 2, [2099]),
     (1229521, 7, [109, 2, 2, 2, 2]),
     (1051601, 2, [239, 11]),
     (934463, 5, [709, 2]),
     (910103, 2, [4027]),
     (778163, 2, [163, 7]),
     (690037, 2, [57503]),
     (661607, 2, [61, 17]),
     (649751, 2, [5, 5, 5, 23]),
     (595981, 2, [43, 11, 2]),
     (593321, 2, [163, 5]),
     (567451, 2, [97, 3, 3]),
     (520073, 2, [251, 7]),
     (514681, 2, [4289]),
     (335117, 2, [421, 2]),
     (330683, 2, [15031]),
     (213721, 3, [137, 5]),
     (186629, 2, [97, 13]),
     (170773, 2, [107, 2, 2]),
     (135661, 5, [19, 17, 3]),
     (124477, 2, [41, 11]),
     (122833, 2, [853]),
     (117833, 3, [103, 2, 2]),
     (109201, 17, [5, 5, 2, 2, 2, 2]),
     (105727, 3, [263, 2]),
     (97549, 2, [739]),
     (92627, 2, [1597]),
     (76649, 3, [67, 2, 2, 2]),
     (57503, 2, [28751]),
     (56611, 13, [37, 3, 3]),
     (56101, 7, [5, 5, 11]),
     (53101, 2, [59, 2, 2]),
     (48761, 2, [53, 5]),
     (46489, 2, [149, 3]),
     (39161, 3, [89, 5]),
     (36373, 2, [433]),
     (33029, 2, [359]),
     (28751, 2, [5, 5, 5, 5]),
     (24509, 2, [557]),
     (21121, 19, [2, 2, 2, 2, 2, 2, 2, 3]),
     (18047, 2, [1289]),
     (17327, 2, [8663]),
     (16553, 2, [2069]),
     (15767, 2, [7883]),
     (15727, 2, [2621]),
     (15031, 2, [167]),
     (10729, 2, [149]),
     (9829, 2, [3, 3, 3, 2, 2]),
     (9697, 2, [101]),
     (9109, 5, [23, 3, 3]),
     (8737, 5, [2, 2, 2, 2, 2, 3]),
     (8663, 5, [71, 2]),
     (8429, 2, [7, 7, 2]),
     (8297, 3, [61, 2]),
     (7937, 3, [2, 2, 2, 2, 2, 2, 2]),
     (7883, 2, [563]),
     (6421, 2, [107]),
     (6361, 3, [53, 3]),
     (5987, 2, [73, 2]),
     (5881, 2, [7, 7, 3]),
     (5741, 2, [41, 2]),
     (4999, 3, [7, 7, 2]),
     (4547, 2, [2273]),
     (4409, 3, [29, 2, 2]),
     (4289, 2, [67]),
     (4217, 3, [31, 2, 2]),
     (4049, 2, [23, 11]),
     (4027, 2, [61, 2]),
     (3917, 2, [89]),
     (3877, 2, [19, 2, 2]),
     (3823, 3, [7, 7, 2]),
     (3761, 3, [47, 5]),
     (3583, 2, [199]),
     (3511, 2, [3, 3, 3, 5]),
     (2621, 2, [131]),
     (2591, 7, [37, 2]),
     (2539, 2, [47, 2]),
     (2459, 2, [1229]),
     (2371, 2, [79]),
     (2311, 2, [11, 5]),
     (2273, 2, [71]),
     (2269, 2, [3, 3, 3, 3]),
     (2099, 2, [1049]),
     (2087, 2, [149]),
     (2069, 2, [47]),
     (1999, 3, [37, 2]),
     (1699, 2, [283]),
     (1609, 2, [67]),
     (1597, 7, [19, 3]),
     (1423, 2, [79]),
     (1409, 3, [2, 2, 2, 2, 2, 2]),
     (1319, 2, [659]),
     (1307, 2, [653]),
     (1289, 2, [23, 7]),
     (1229, 2, [307]),
     (1093, 5, [13, 3]),
     (1061, 2, [53]),
     (1051, 2, [5, 5, 2]),
     (1049, 2, [131]),
     (1013, 2, [23, 2]),
     (991, 2, [11, 5]),
     (941, 2, [47]),
     (929, 3, [2, 2, 2, 2, 2]),
     (859, 2, [13, 3]),
     (853, 2, [71]),
     (811, 3, [3, 3, 3, 3]),
     (739, 2, [41]),
     (709, 2, [59]),
     (673, 5, [2, 2, 2, 2, 2]),
     (659, 2, [47]),
     (653, 2, [163]),
     (641, 3, [2, 2, 2, 2, 2]),
     (599, 7, [23, 2]),
     (563, 2, [281]),
     (557, 2, [139]),
     (499, 2, [83]),
     (491, 2, [7, 7]),
     (443, 2, [17, 2]),
     (433, 3, [3, 3, 3]),
     (421, 2, [7, 3]),
     (401, 2, [5, 5]),
     (397, 2, [11, 2]),
     (359, 2, [179]),
     (331, 3, [11, 2]),
     (317, 2, [79]),
     (313, 2, [13, 3]),
     (307, 2, [17, 2]),
     (283, 2, [47]),
     (281, 3, [2, 2, 2, 5]),
     (271, 2, [3, 3, 3]),
     (263, 2, [131]),
     (251, 3, [5, 5]),
     (239, 2, [17]),
     (229, 2, [19]),
     (211, 2, [7, 3]),
     (199, 3, [11, 2]),
     (191, 2, [19]),
     (181, 2, [3, 3, 2]),
     (179, 2, [89]),
     (167, 2, [83]),
     (163, 2, [3, 3, 3]),
     (157, 2, [13]),
     (151, 3, [5, 5]),
     (149, 2, [37]),
     (139, 2, [23]),
     (137, 2, [17]),
     (131, 2, [13]),
     (109, 3, [3, 3, 3]),
     (107, 2, [53]),
     (103, 2, [17]),
     (101, 2, [5, 5]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case7 : Irreducible (P 7 + 1) := by
  apply certify (by decide) 19 (by decide) 2
    (.pair (.atom 70841 0) (.pair (.atom 127 1) (.pair (.atom 911 0) (.atom 5 2))))
    [(70841, 2, [23, 11, 5]),
     (911, 3, [13, 5]),
     (127, 3, [3, 3, 2]),
     (23, 2, [11]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case8 : Irreducible (P 8 + 1) := by
  apply certify (by decide) 5 (by decide) 2
    (.pair (.atom 19531 0) (.pair (.atom 31 1) (.pair (.atom 313 0) (.atom 7 0))))
    [(19531, 2, [31, 5]),
     (313, 2, [13, 3]),
     (31, 3, [5, 2]),
     (13, 2, [2, 2]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case9 : Irreducible (P 9 + 1) := by
  apply certify (by decide) 23 (by decide) 2
    (.pair (.pair (.atom 7792003 0) (.atom 5336717 0)) (.pair (.atom 79 2) (.atom 292561 0)))
    [(7792003, 2, [1907, 2]),
     (5336717, 2, [17327]),
     (292561, 7, [53, 2, 2, 2, 2]),
     (17327, 2, [8663]),
     (8663, 5, [71, 2]),
     (1907, 2, [953]),
     (953, 3, [17, 7]),
     (79, 2, [13]),
     (71, 7, [7, 2]),
     (53, 2, [13]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (7, 2, [3]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case52 : Irreducible (P 52 + 1) := by
  apply certify (by decide) 2987 (by decide) 29
    (.pair (.pair (.pair (.pair (.atom 10222434191093465729150101574595987790113727326124944807895591301690723511408681395247086249845214938779417468212374806480815682833225629201 0) (.atom 6287504535694811549 6)) (.pair (.atom 2060928580886775815682539161 3) (.pair (.atom 39802549832281 5) (.atom 59107 16)))) (.pair (.pair (.pair (.atom 3703851796527873309073 2) (.atom 820328780990735260771 2)) (.pair (.atom 710012451614816574043 2) (.pair (.atom 14686393819605653950661872486716763544523449256919442079076133 0) (.atom 718621 9)))) (.pair (.pair (.atom 165474589149983311783589299 1) (.pair (.atom 83 25) (.atom 18157611377741131350876469664429656506787917094811 0))) (.pair (.atom 3221 12) (.pair (.atom 1911504240138355079179 1) (.atom 259759936448898584029 1)))))) (.pair (.pair (.pair (.pair (.pair (.atom 98813863 4) (.atom 1123508290741180942050512383826654959913 0)) (.pair (.atom 151 16) (.atom 9917310578888838437005623511564095433 0))) (.pair (.pair (.atom 15433000194888121 1) (.atom 277 12)) (.pair (.atom 1471 9) (.atom 1061 9)))) (.pair (.pair (.pair (.atom 27443197 3) (.pair (.atom 3 61) (.atom 521491 4))) (.pair (.atom 47550526144364671373032543 0) (.pair (.atom 883 7) (.atom 41911 4)))) (.pair (.pair (.atom 2 74) (.pair (.atom 118225650577 1) (.atom 254437 3))) (.pair (.pair (.atom 193009 3) (.atom 14437 4)) (.pair (.atom 7722331 2) (.atom 8461 4)))))) (.pair (.pair (.pair (.pair (.pair (.atom 4348671408002552551 0) (.atom 71 9)) (.pair (.atom 1175409553 1) (.atom 317362741 1))) (.pair (.pair (.atom 45601681 1) (.atom 42199951 1)) (.pair (.atom 113 6) (.pair (.atom 50321 2) (.atom 7956821 1))))) (.pair (.pair (.pair (.atom 2731 3) (.pair (.atom 6922879 1) (.atom 5548141 1))) (.pair (.atom 4729579 1) (.pair (.atom 1621 3) (.atom 19 9)))) (.pair (.pair (.atom 331 4) (.pair (.atom 37 7) (.atom 957433 1))) (.pair (.atom 593497 1) (.pair (.atom 163 4) (.atom 5 14)))))) (.pair (.pair (.pair (.pair (.atom 149491 1) (.pair (.atom 133669 1) (.atom 12358512079 0))) (.pair (.pair (.atom 3637377631 0) (.atom 1226598001 0)) (.pair (.atom 1132558901 0) (.atom 13 7)))) (.pair (.pair (.pair (.atom 27919 1) (.atom 709237937 0)) (.pair (.atom 636637241 0) (.atom 19963 1))) (.pair (.pair (.atom 235906061 0) (.atom 184404601 0)) (.pair (.atom 10321 1) (.pair (.atom 63238361 0) (.atom 7177 1)))))) (.pair (.pair (.pair (.pair (.atom 7 8) (.atom 79 3)) (.pair (.atom 31507939 0) (.pair (.atom 5237 1) (.atom 27082361 0)))) (.pair (.pair (.atom 16297693 0) (.atom 6813847 0)) (.pair (.atom 4852387 0) (.pair (.atom 1951 1) (.atom 2545357 0))))) (.pair (.pair (.pair (.atom 2210851 0) (.pair (.atom 1427 1) (.atom 1124251 0))) (.pair (.atom 646537 0) (.pair (.atom 727 1) (.atom 455393 0)))) (.pair (.pair (.atom 673 1) (.pair (.atom 336757 0) (.atom 329297 0))) (.pair (.pair (.atom 11 4) (.atom 78241 0)) (.pair (.atom 66821 0) (.pair (.atom 38791 0) (.atom 97 0)))))))))))
    [(10222434191093465729150101574595987790113727326124944807895591301690723511408681395247086249845214938779417468212374806480815682833225629201, 2, [39802549832281, 63238361, 27082361, 718621, 521491, 41911, 10321, 3221, 1471, 1361, 1061, 331, 277, 103, 3, 3]),
     (14686393819605653950661872486716763544523449256919442079076133, 2, [10876313647427655169753517472376558227521238566983223]),
     (10876313647427655169753517472376558227521238566983223, 2, [4283751349183387031, 985770589]),
     (18157611377741131350876469664429656506787917094811, 2, [38677855561, 1375571, 433, 167, 73, 17]),
     (1123508290741180942050512383826654959913, 2, [1518246945986954613168171136477]),
     (9917310578888838437005623511564095433, 2, [17533020578332151, 1404869]),
     (1518246945986954613168171136477, 2, [97488056682459841]),
     (2060928580886775815682539161, 2, [1266268881569205323111]),
     (165474589149983311783589299, 2, [859828642969, 43]),
     (47550526144364671373032543, 2, [318022812673, 73]),
     (3703851796527873309073, 2, [45191801, 5981]),
     (1911504240138355079179, 2, [14327487088001]),
     (1266268881569205323111, 2, [18089555450988647473]),
     (820328780990735260771, 2, [27344292699691175359]),
     (710012451614816574043, 2, [883, 151, 103, 37, 29, 2]),
     (259759936448898584029, 2, [71905663, 2699]),
     (27344292699691175359, 2, [23828448617]),
     (18089555450988647473, 2, [6676711, 1193]),
     (6287504535694811549, 5, [422589581, 7]),
     (4348671408002552551, 2, [7642951091]),
     (4283751349183387031, 2, [82886990441]),
     (97488056682459841, 2, [101550059044229]),
     (17533020578332151, 2, [350660411566643]),
     (15433000194888121, 2, [9892948842877]),
     (350660411566643, 2, [298688595883]),
     (101550059044229, 2, [347774174809]),
     (39802549832281, 7, [277, 83, 3, 3, 2, 2, 2, 5]),
     (14327487088001, 2, [895467943]),
     (9892948842877, 2, [22699, 167]),
     (859828642969, 2, [35826193457]),
     (347774174809, 2, [6389, 3181]),
     (318022812673, 2, [212573, 3]),
     (298688595883, 2, [250157953]),
     (118225650577, 2, [205991, 3]),
     (82886990441, 2, [1741, 1321]),
     (38677855561, 2, [10007, 31]),
     (35826193457, 2, [2239137091]),
     (23828448617, 2, [34429, 7]),
     (12358512079, 2, [14827, 11]),
     (7642951091, 2, [3171349]),
     (3637377631, 2, [3491, 3, 3, 3]),
     (2239137091, 11, [7487, 3, 3]),
     (1226598001, 7, [2297, 2, 2, 2, 2]),
     (1175409553, 2, [1747, 107]),
     (1132558901, 2, [27827, 2]),
     (985770589, 2, [7467959]),
     (895467943, 2, [49748219]),
     (709237937, 2, [727, 241]),
     (636637241, 2, [691997]),
     (422589581, 2, [3547, 7]),
     (317362741, 2, [1523, 23]),
     (250157953, 2, [1039, 19]),
     (235906061, 2, [907331]),
     (184404601, 7, [11383, 2]),
     (98813863, 2, [967, 811]),
     (71905663, 2, [3994759]),
     (63238361, 2, [1580959]),
     (49748219, 2, [3617, 2]),
     (45601681, 7, [757, 2, 2, 2, 2]),
     (45191801, 2, [197, 37]),
     (42199951, 2, [67, 5, 5, 13]),
     (31507939, 2, [179, 127]),
     (27443197, 2, [1873, 2, 2]),
     (27082361, 2, [39827]),
     (16297693, 2, [227, 31]),
     (7956821, 2, [20939]),
     (7722331, 2, [3343]),
     (7467959, 2, [34897]),
     (6922879, 2, [60727]),
     (6813847, 3, [787, 3, 3]),
     (6676711, 2, [222557]),
     (5548141, 2, [2371]),
     (4852387, 2, [389, 7]),
     (4729579, 2, [16087]),
     (3994759, 2, [24659]),
     (3171349, 2, [88093]),
     (2545357, 2, [1753]),
     (2210851, 2, [17, 17, 17]),
     (1580959, 2, [3253]),
     (1404869, 2, [351217]),
     (1375571, 2, [457, 5]),
     (1124251, 2, [1499]),
     (957433, 5, [139, 2, 2, 2]),
     (907331, 2, [2213]),
     (718621, 2, [59, 29]),
     (691997, 2, [172999]),
     (646537, 2, [79, 11]),
     (593497, 2, [8243]),
     (521491, 2, [17383]),
     (455393, 2, [107, 7]),
     (351217, 5, [271, 2, 2]),
     (336757, 2, [211, 3]),
     (329297, 2, [1871]),
     (254437, 2, [233, 3]),
     (222557, 2, [55639]),
     (212573, 2, [2797]),
     (205991, 2, [20599]),
     (193009, 2, [4021]),
     (172999, 2, [1373]),
     (149491, 2, [151, 5]),
     (133669, 3, [79, 3, 3]),
     (88093, 2, [2447]),
     (78241, 2, [163, 3]),
     (66821, 2, [257, 2]),
     (60727, 2, [349]),
     (59107, 2, [9851]),
     (55639, 2, [281]),
     (50321, 3, [37, 2, 2, 2]),
     (41911, 3, [127, 2]),
     (39827, 2, [19913]),
     (38791, 2, [431]),
     (34897, 2, [727]),
     (34429, 2, [151, 3]),
     (27919, 2, [47, 11]),
     (27827, 2, [13913]),
     (24659, 2, [12329]),
     (22699, 2, [97, 2]),
     (20939, 2, [19, 19]),
     (20599, 2, [3433]),
     (19963, 2, [1109]),
     (19913, 3, [131, 2]),
     (17383, 2, [2897]),
     (16087, 2, [383]),
     (14827, 2, [353]),
     (14437, 2, [401]),
     (13913, 3, [47, 2, 2]),
     (12329, 3, [67, 2]),
     (11383, 2, [271]),
     (10321, 2, [43, 3]),
     (10007, 2, [5003]),
     (9851, 2, [197]),
     (8461, 2, [47, 2]),
     (8243, 2, [317]),
     (7487, 2, [197]),
     (7177, 5, [23, 2, 2]),
     (6389, 2, [1597]),
     (5981, 2, [23, 2, 2]),
     (5237, 3, [17, 7]),
     (5003, 2, [61, 2]),
     (4021, 2, [67]),
     (3617, 2, [113]),
     (3547, 2, [197]),
     (3491, 2, [349]),
     (3433, 5, [13, 2, 2, 2]),
     (3343, 2, [557]),
     (3253, 2, [271]),
     (3221, 2, [23, 2, 2]),
     (3181, 5, [53, 3]),
     (2897, 2, [181]),
     (2797, 2, [233]),
     (2731, 3, [13, 5]),
     (2699, 2, [71]),
     (2447, 2, [1223]),
     (2371, 2, [79]),
     (2297, 2, [41, 7]),
     (2213, 2, [79]),
     (1951, 3, [5, 5, 2]),
     (1873, 10, [2, 2, 2, 2, 3]),
     (1871, 2, [17, 5]),
     (1753, 2, [73]),
     (1747, 2, [97]),
     (1741, 2, [29, 3]),
     (1621, 2, [3, 3, 3, 3]),
     (1597, 7, [19, 3]),
     (1523, 2, [761]),
     (1499, 2, [107]),
     (1471, 2, [7, 7]),
     (1427, 2, [31, 2]),
     (1373, 2, [7, 7]),
     (1361, 2, [17, 5]),
     (1321, 3, [11, 5]),
     (1223, 2, [47]),
     (1193, 2, [149]),
     (1109, 2, [277]),
     (1061, 2, [53]),
     (1039, 2, [173]),
     (967, 3, [23, 2]),
     (883, 2, [7, 7]),
     (811, 3, [3, 3, 3, 3]),
     (787, 2, [131]),
     (761, 2, [19, 5]),
     (757, 2, [3, 3, 3, 2]),
     (727, 2, [11, 11]),
     (673, 5, [2, 2, 2, 2, 2]),
     (557, 2, [139]),
     (457, 3, [19, 3]),
     (433, 3, [3, 3, 3]),
     (431, 2, [43]),
     (401, 2, [5, 5]),
     (389, 2, [97]),
     (383, 2, [191]),
     (353, 3, [2, 2, 2, 2, 2]),
     (349, 2, [29]),
     (331, 3, [11, 2]),
     (317, 2, [79]),
     (281, 3, [2, 2, 2, 5]),
     (277, 2, [23]),
     (271, 2, [3, 3, 3]),
     (257, 3, [2, 2, 2, 2, 2]),
     (241, 7, [2, 2, 2, 2]),
     (233, 2, [29]),
     (227, 2, [113]),
     (211, 2, [7, 3]),
     (197, 2, [7, 7]),
     (191, 2, [19]),
     (181, 2, [3, 3, 2]),
     (179, 2, [89]),
     (173, 2, [43]),
     (167, 2, [83]),
     (163, 2, [3, 3, 3]),
     (151, 3, [5, 5]),
     (149, 2, [37]),
     (139, 2, [23]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (107, 2, [53]),
     (103, 2, [17]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case10 : Irreducible (P 10 + 1) := by
  apply certify (by decide) 25 (by decide) 2
    (.pair (.pair (.atom 13 4) (.pair (.atom 521 1) (.atom 313 1))) (.pair (.pair (.atom 31 2) (.atom 19531 0)) (.pair (.atom 11489 0) (.atom 601 0))))
    [(19531, 2, [31, 5]),
     (11489, 2, [359]),
     (601, 2, [5, 5]),
     (521, 2, [13, 5]),
     (359, 2, [179]),
     (313, 2, [13, 3]),
     (179, 2, [89]),
     (89, 2, [11]),
     (31, 3, [5, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case11 : Irreducible (P 11 + 1) := by
  apply certify (by decide) 21 (by decide) 2
    (.pair (.pair (.atom 17513875027111 0) (.atom 40841 1)) (.pair (.atom 463 2) (.atom 85775383 0)))
    [(17513875027111, 2, [185641, 40841]),
     (85775383, 2, [421, 3, 3, 3]),
     (185641, 2, [17, 13, 3]),
     (40841, 2, [1021]),
     (1021, 5, [17, 3]),
     (463, 3, [11, 2]),
     (421, 2, [7, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case12 : Irreducible (P 12 + 1) := by
  apply certify (by decide) 5 (by decide) 2
    (.pair (.pair (.atom 12207031 0) (.atom 31 3)) (.pair (.atom 19531 0) (.pair (.atom 3 7) (.atom 313 0))))
    [(12207031, 2, [521, 11]),
     (19531, 2, [31, 5]),
     (521, 2, [13, 5]),
     (313, 2, [13, 3]),
     (31, 3, [5, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case49 : Irreducible (P 49 + 1) := by
  apply certify (by decide) 6109 (by decide) 59
    (.pair (.pair (.pair (.pair (.atom 195620268043807340418832727498336763387424667384947926339806934931151235176568491891 1) (.atom 363847396476207332885642181534767849 3)) (.pair (.atom 1389163129430852077 6) (.atom 12441997 15))) (.pair (.pair (.pair (.atom 696386758927081 5) (.atom 442772876562249909341119595234071500509712277095126229227912583009 0)) (.pair (.atom 1392773480534281 3) (.atom 38792723222648466657130171866201314509251134493263586172993 0))) (.pair (.pair (.atom 31394692480880094161 2) (.atom 6261055162390846196363371854528189988308650774537254506121 0)) (.pair (.atom 278509113602981 3) (.pair (.atom 6748984104824473741 2) (.atom 47969 11)))))) (.pair (.pair (.pair (.pair (.atom 48210214447 4) (.pair (.atom 259807142344386512637193 1) (.atom 31378580594797694507044683285133242745141 0))) (.pair (.pair (.atom 47 23) (.atom 18371 8)) (.pair (.atom 48493073507942187996840846491971016017 0) (.atom 1783930998466839241 1)))) (.pair (.pair (.pair (.atom 52746846587 2) (.atom 37423 6)) (.pair (.atom 389 11) (.atom 2381 8))) (.pair (.pair (.atom 1940135606496494838683600346961 0) (.atom 793333 4)) (.pair (.atom 4129 7) (.pair (.atom 1531 8) (.atom 13 24)))))) (.pair (.pair (.pair (.pair (.atom 1291 7) (.pair (.atom 3310807807032185827888327 0) (.atom 142443474779 1))) (.pair (.pair (.atom 5 27) (.atom 1166131 2)) (.pair (.atom 906868579 1) (.atom 731851 2)))) (.pair (.pair (.pair (.atom 191818639 1) (.atom 124461037 1)) (.pair (.atom 61 8) (.atom 97290527 1))) (.pair (.pair (.atom 89009 2) (.atom 739 4)) (.pair (.atom 13870693 1) (.pair (.atom 613 4) (.atom 2 45)))))) (.pair (.pair (.pair (.pair (.atom 7466377 1) (.pair (.atom 31 8) (.atom 1150649789941 0))) (.pair (.atom 7477 2) (.pair (.atom 289021 1) (.atom 267139 1)))) (.pair (.pair (.atom 3 21) (.pair (.atom 1861 2) (.atom 59621 1))) (.pair (.pair (.atom 11 8) (.atom 47501 1)) (.pair (.atom 1201 2) (.atom 199 3))))) (.pair (.pair (.pair (.pair (.atom 1247050097 0) (.atom 18859 1)) (.pair (.atom 290632889 0) (.atom 7 8))) (.pair (.pair (.atom 17 5) (.atom 15553501 0)) (.pair (.atom 211 2) (.pair (.atom 8105261 0) (.atom 6732851 0))))) (.pair (.pair (.pair (.atom 5904377 0) (.atom 5787101 0)) (.pair (.atom 4705471 0) (.pair (.atom 2161 1) (.atom 4358701 0)))) (.pair (.pair (.atom 4210303 0) (.atom 1741 1)) (.pair (.atom 113 2) (.pair (.atom 1004221 0) (.atom 2969 0))))))))))
    [(195620268043807340418832727498336763387424667384947926339806934931151235176568491891, 2, [363847396476207332885642181534767849, 13870693]),
     (442772876562249909341119595234071500509712277095126229227912583009, 2, [638932363208334753366873066466967366225603]),
     (38792723222648466657130171866201314509251134493263586172993, 2, [28863633350184871024650425495685501867002332212249692093]),
     (6261055162390846196363371854528189988308650774537254506121, 2, [930060423297926611342354862910240525426574860891349]),
     (28863633350184871024650425495685501867002332212249692093, 2, [680998548551, 35045894123, 42433, 139]),
     (930060423297926611342354862910240525426574860891349, 2, [48811662141644409598132509067872930620227]),
     (638932363208334753366873066466967366225603, 2, [36353495007497708605501]),
     (48811662141644409598132509067872930620227, 2, [59310551286743989096275925884823]),
     (31378580594797694507044683285133242745141, 2, [2961154616703029, 135479]),
     (48493073507942187996840846491971016017, 2, [3136332736500472133799985828993]),
     (363847396476207332885642181534767849, 2, [4134629505411446964609570244713271]),
     (4134629505411446964609570244713271, 2, [307293172462239172999]),
     (59310551286743989096275925884823, 2, [57664096842534413333]),
     (3136332736500472133799985828993, 2, [628271782151536885777240751]),
     (1940135606496494838683600346961, 2, [728512693, 47969, 41]),
     (628271782151536885777240751, 2, [1988971309791642133]),
     (3310807807032185827888327, 2, [25372405889917]),
     (259807142344386512637193, 2, [10825297597682771359883]),
     (36353495007497708605501, 19, [3229, 3181, 5, 5, 5, 13, 2, 2, 3]),
     (10825297597682771359883, 2, [4475012793299683]),
     (307293172462239172999, 2, [301071234333503]),
     (57664096842534413333, 2, [51302577262041293]),
     (31394692480880094161, 2, [23084332706529481]),
     (6748984104824473741, 2, [196305529517873]),
     (1988971309791642133, 2, [73139617, 3, 3, 3]),
     (1783930998466839241, 2, [3464584399]),
     (1389163129430852077, 2, [5777874001]),
     (51302577262041293, 2, [913483, 67, 67]),
     (23084332706529481, 2, [7012848209]),
     (4475012793299683, 2, [745835465549947]),
     (2961154616703029, 2, [608636351]),
     (1392773480534281, 2, [149, 149, 41, 41]),
     (745835465549947, 2, [124305910924991]),
     (696386758927081, 2, [47969, 509, 3]),
     (301071234333503, 2, [139255890071]),
     (278509113602981, 2, [39914629]),
     (196305529517873, 2, [12269095594867]),
     (124305910924991, 2, [2226953, 643]),
     (25372405889917, 2, [2114367157493]),
     (12269095594867, 3, [1157729, 11]),
     (2114367157493, 2, [52259, 43]),
     (1150649789941, 2, [19, 19, 19, 211]),
     (680998548551, 2, [35543, 5, 5]),
     (142443474779, 2, [6474703399]),
     (139255890071, 2, [5252957]),
     (52746846587, 2, [1570501]),
     (48210214447, 2, [892781749]),
     (35045894123, 2, [97893559]),
     (7012848209, 2, [15113897]),
     (6474703399, 2, [5591281]),
     (5777874001, 2, [1249, 5, 5, 5]),
     (3464584399, 2, [4733, 3697]),
     (1247050097, 2, [1669, 41]),
     (906868579, 2, [4597, 11]),
     (892781749, 2, [73589]),
     (728512693, 2, [335411]),
     (608636351, 2, [1543, 23]),
     (290632889, 2, [399221]),
     (191818639, 3, [947, 3, 3, 3]),
     (124461037, 2, [54877]),
     (97893559, 3, [2239, 7]),
     (97290527, 2, [15331]),
     (73139617, 2, [23087]),
     (39914629, 2, [773, 13]),
     (15553501, 2, [10369]),
     (15113897, 2, [269891]),
     (13870693, 2, [35027]),
     (12441997, 2, [509, 7]),
     (8105261, 2, [769, 2, 2]),
     (7466377, 2, [311099]),
     (6732851, 2, [89, 89]),
     (5904377, 2, [32089]),
     (5787101, 2, [5261]),
     (5591281, 2, [23297]),
     (5252957, 2, [1313239]),
     (4705471, 3, [97, 7, 7]),
     (4358701, 2, [167, 5, 5]),
     (4210303, 2, [16319]),
     (2226953, 3, [7, 7, 23, 2]),
     (1570501, 2, [349, 2, 2]),
     (1313239, 2, [218873]),
     (1166131, 2, [617, 2]),
     (1157729, 3, [11, 11, 13]),
     (1004221, 2, [797, 2]),
     (913483, 2, [2671]),
     (793333, 2, [22037]),
     (731851, 2, [41, 5, 5]),
     (399221, 2, [19961]),
     (335411, 2, [1973]),
     (311099, 2, [6763]),
     (289021, 2, [4817]),
     (269891, 2, [197, 5]),
     (267139, 2, [97, 17]),
     (218873, 3, [251, 2]),
     (135479, 2, [9677]),
     (89009, 2, [5563]),
     (73589, 2, [18397]),
     (59621, 2, [271]),
     (54877, 2, [269]),
     (52259, 2, [53, 17]),
     (47969, 2, [1499]),
     (47501, 3, [5, 5, 5, 5]),
     (42433, 5, [2, 2, 2, 2, 2, 2, 13]),
     (37423, 3, [3, 3, 3, 3, 3]),
     (35543, 2, [1367]),
     (35027, 2, [211]),
     (32089, 2, [191]),
     (23297, 3, [2, 2, 2, 2, 2, 2, 2, 2]),
     (23087, 5, [97, 2]),
     (22037, 2, [787]),
     (19961, 2, [499]),
     (18859, 2, [449]),
     (18397, 2, [73, 2]),
     (18371, 2, [167]),
     (16319, 2, [199]),
     (15331, 2, [73, 2]),
     (10369, 11, [2, 2, 2, 2, 2, 2, 2]),
     (9677, 2, [59, 2]),
     (7477, 2, [89]),
     (6763, 2, [7, 7, 2]),
     (5563, 2, [103]),
     (5261, 2, [263]),
     (4817, 2, [43, 7]),
     (4733, 3, [13, 13]),
     (4597, 2, [383]),
     (4129, 3, [43, 3]),
     (3697, 5, [2, 2, 2, 2, 7]),
     (3229, 2, [269]),
     (3181, 5, [53, 3]),
     (2969, 2, [53, 7]),
     (2671, 2, [89]),
     (2381, 2, [17, 2, 2]),
     (2239, 2, [373]),
     (2161, 2, [3, 3, 3, 5]),
     (1973, 2, [29, 2]),
     (1861, 2, [31, 3]),
     (1741, 2, [29, 3]),
     (1669, 2, [139]),
     (1543, 2, [257]),
     (1531, 2, [17, 5]),
     (1499, 2, [107]),
     (1367, 2, [683]),
     (1291, 2, [43]),
     (1249, 7, [2, 2, 2, 2, 2, 3]),
     (1201, 2, [5, 5, 3]),
     (947, 2, [43]),
     (797, 2, [199]),
     (787, 2, [131]),
     (773, 2, [193]),
     (769, 7, [2, 2, 2, 2, 2]),
     (739, 2, [41]),
     (683, 3, [31]),
     (643, 2, [107]),
     (617, 2, [11, 7]),
     (613, 2, [17, 2]),
     (509, 2, [127]),
     (499, 2, [83]),
     (449, 3, [2, 2, 2, 2, 2]),
     (389, 2, [97]),
     (383, 2, [191]),
     (373, 2, [31]),
     (349, 2, [29]),
     (271, 2, [3, 3, 3]),
     (269, 2, [67]),
     (263, 2, [131]),
     (257, 3, [2, 2, 2, 2, 2]),
     (251, 3, [5, 5]),
     (211, 2, [7, 3]),
     (199, 3, [11, 2]),
     (197, 2, [7, 7]),
     (193, 5, [2, 2, 2, 2]),
     (191, 2, [19]),
     (167, 2, [83]),
     (149, 2, [37]),
     (139, 2, [23]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (107, 2, [53]),
     (103, 2, [17]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (73, 2, [3, 3]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case13 : Irreducible (P 13 + 1) := by
  apply certify (by decide) 17 (by decide) 3
    (.pair (.pair (.atom 2141993519227 0) (.atom 307 3)) (.pair (.atom 88741 1) (.pair (.atom 25646167 0) (.pair (.atom 3 13) (.atom 101 0)))))
    [(2141993519227, 2, [88741, 17]),
     (25646167, 2, [307, 17]),
     (88741, 2, [29, 17]),
     (307, 2, [17, 2]),
     (101, 2, [5, 5]),
     (29, 2, [7]),
     (17, 3, [2, 2, 2]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case14 : Irreducible (P 14 + 1) := by
  apply certify (by decide) 55 (by decide) 5
    (.pair (.pair (.atom 42781859 1) (.pair (.atom 24226294794769 0) (.atom 44171 1))) (.pair (.pair (.atom 79 3) (.pair (.atom 2 24) (.atom 9147601 0))) (.pair (.atom 8987221 0) (.pair (.atom 2971 1) (.atom 659 1)))))
    [(24226294794769, 2, [32189, 251]),
     (42781859, 2, [3055847]),
     (9147601, 2, [11, 11, 5, 5]),
     (8987221, 2, [89, 3, 3, 3, 2]),
     (3055847, 2, [59, 47]),
     (44171, 2, [631]),
     (32189, 2, [619]),
     (2971, 5, [3, 3, 3, 5]),
     (659, 2, [47]),
     (631, 2, [3, 3, 5]),
     (619, 2, [103]),
     (251, 3, [5, 5]),
     (103, 2, [17]),
     (89, 2, [11]),
     (79, 2, [13]),
     (59, 2, [29]),
     (47, 2, [23]),
     (29, 2, [7]),
     (23, 2, [11]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case15 : Irreducible (P 15 + 1) := by
  apply certify (by decide) 177 (by decide) 3
    (.pair (.pair (.atom 987082981 2) (.pair (.atom 643 4) (.pair (.atom 89 6) (.atom 975992161 0)))) (.pair (.pair (.atom 31153 1) (.pair (.atom 7 9) (.atom 241 2))) (.pair (.pair (.pair (.atom 557041 0) (.atom 13 2)) (.pair (.atom 2 10) (.atom 881 0))) (.pair (.pair (.atom 613 0) (.pair (.atom 23 1) (.atom 463 0))) (.pair (.atom 397 0) (.pair (.atom 5 2) (.atom 109 0)))))))
    [(987082981, 5, [241, 89, 3]),
     (975992161, 2, [241, 59, 3]),
     (557041, 2, [211, 5]),
     (31153, 2, [59, 3]),
     (881, 3, [2, 2, 2, 2, 5]),
     (643, 2, [107]),
     (613, 2, [17, 2]),
     (463, 3, [11, 2]),
     (397, 2, [11, 2]),
     (241, 7, [2, 2, 2, 2]),
     (211, 2, [7, 3]),
     (109, 3, [3, 3, 3]),
     (107, 2, [53]),
     (89, 2, [11]),
     (59, 2, [29]),
     (53, 2, [13]),
     (29, 2, [7]),
     (23, 2, [11]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case50 : Irreducible (P 50 + 1) := by
  apply certify (by decide) 1033 (by decide) 167
    (.pair (.pair (.pair (.pair (.atom 1896476381 9) (.pair (.atom 558055181870517852491205206479 2) (.atom 2387700349201275614837 3))) (.pair (.atom 10946592486676837 4) (.pair (.atom 2177645049145349500585489768040455336870108493420940384416956023379711201 0) (.atom 210710022941513254941751081564207687 1)))) (.pair (.pair (.pair (.atom 1624480019 6) (.atom 2677 15)) (.pair (.atom 753732192488350417 2) (.atom 285669577 5))) (.pair (.pair (.atom 6625669 6) (.atom 6132989768480161 2)) (.pair (.atom 6277 11) (.pair (.atom 47 24) (.atom 6737738857 3)))))) (.pair (.pair (.pair (.pair (.pair (.atom 8333231 4) (.atom 6710882286827489 1)) (.pair (.atom 1465707797124877 1) (.atom 285000728347481 1))) (.pair (.pair (.atom 11 26) (.atom 601 9)) (.pair (.atom 1867 7) (.atom 136511 4)))) (.pair (.pair (.pair (.atom 52959817 2) (.atom 585289 3)) (.pair (.atom 571 7) (.pair (.atom 19 15) (.atom 1993 5)))) (.pair (.pair (.atom 853300277 1) (.pair (.atom 860113 2) (.atom 611919370935462661 0))) (.pair (.pair (.atom 460531 2) (.atom 70963367 1)) (.pair (.atom 7 17) (.atom 17 11)))))) (.pair (.pair (.pair (.pair (.pair (.atom 22192301 1) (.atom 113 6)) (.pair (.atom 14433511 1) (.atom 2 46))) (.pair (.pair (.atom 991 3) (.atom 952906492033 0)) (.pair (.atom 271625689747 0) (.pair (.atom 237323581111 0) (.atom 185603779583 0))))) (.pair (.pair (.pair (.atom 4421 2) (.atom 61 5)) (.pair (.atom 3 21) (.pair (.atom 140207 1) (.atom 8405374927 0)))) (.pair (.pair (.atom 87743 1) (.pair (.atom 1831 2) (.atom 5 13))) (.pair (.atom 1242755753 0) (.pair (.atom 13 7) (.atom 558361981 0)))))) (.pair (.pair (.pair (.pair (.atom 549389989 0) (.pair (.atom 701 2) (.atom 226592137 0))) (.pair (.pair (.atom 599 2) (.atom 12541 1)) (.pair (.atom 75411097 0) (.atom 37 4)))) (.pair (.pair (.pair (.atom 66926779 0) (.atom 20803789 0)) (.pair (.atom 14196053 0) (.atom 12559009 0))) (.pair (.pair (.atom 2927 1) (.atom 4145549 0)) (.pair (.atom 2120941 0) (.atom 829 1))))) (.pair (.pair (.pair (.pair (.atom 685081 0) (.atom 71 2)) (.pair (.atom 463 1) (.pair (.atom 169249 0) (.atom 166409 0)))) (.pair (.pair (.atom 100801 0) (.pair (.atom 31 2) (.atom 151 1))) (.pair (.pair (.atom 137 1) (.atom 8893 0)) (.pair (.atom 7561 0) (.atom 7489 0))))) (.pair (.pair (.pair (.pair (.atom 4903 0) (.atom 4673 0)) (.pair (.atom 3457 0) (.atom 2971 0))) (.pair (.pair (.atom 2251 0) (.atom 41 1)) (.pair (.atom 1621 0) (.pair (.atom 1373 0) (.atom 1129 0))))) (.pair (.pair (.pair (.atom 1009 0) (.atom 683 0)) (.pair (.atom 577 0) (.pair (.atom 23 1) (.atom 491 0)))) (.pair (.pair (.atom 433 0) (.pair (.atom 139 0) (.atom 103 0))) (.pair (.pair (.atom 101 0) (.atom 97 0)) (.pair (.atom 83 0) (.atom 29 0)))))))))))
    [(2177645049145349500585489768040455336870108493420940384416956023379711201, 23, [1498350481, 7013, 6277, 2677, 1867, 1033, 571, 103, 47, 43, 2, 2, 2, 2, 2, 7]),
     (210710022941513254941751081564207687, 2, [98635654761442855804879719641]),
     (558055181870517852491205206479, 2, [7154553613724587852451348801]),
     (98635654761442855804879719641, 2, [369481818247, 444971]),
     (7154553613724587852451348801, 2, [489258657958921]),
     (2387700349201275614837, 2, [868650513001]),
     (753732192488350417, 2, [131435695777]),
     (611919370935462661, 2, [100597312931]),
     (10946592486676837, 2, [91858579, 2]),
     (6710882286827489, 2, [8985811, 11]),
     (6132989768480161, 2, [12777062017667]),
     (1465707797124877, 2, [182139127]),
     (489258657958921, 2, [131617, 383]),
     (285000728347481, 2, [12655449749]),
     (12777062017667, 2, [6388531008833]),
     (6388531008833, 3, [57719, 2, 2, 2, 2, 2, 2]),
     (952906492033, 2, [1129, 947]),
     (868650513001, 2, [5839, 2917]),
     (369481818247, 2, [309448759]),
     (271625689747, 2, [5741, 3739]),
     (237323581111, 2, [317, 11, 11, 23]),
     (185603779583, 2, [375716153]),
     (131435695777, 2, [57173, 7]),
     (100597312931, 2, [10059731293]),
     (12655449749, 2, [21121, 163]),
     (10059731293, 2, [2437, 47]),
     (8405374927, 2, [24767, 13]),
     (6737738857, 2, [280739119]),
     (1896476381, 2, [94823819]),
     (1624480019, 2, [5044969]),
     (1498350481, 5, [197, 67, 3]),
     (1242755753, 2, [22192067]),
     (853300277, 2, [403261]),
     (558361981, 2, [282001]),
     (549389989, 2, [2180119]),
     (375716153, 2, [457, 53]),
     (309448759, 2, [1663703]),
     (285669577, 2, [74861]),
     (280739119, 2, [386693]),
     (226592137, 2, [467, 293]),
     (182139127, 2, [2335117]),
     (94823819, 2, [264871]),
     (91858579, 2, [2677, 7]),
     (75411097, 2, [101359]),
     (70963367, 5, [4657, 2]),
     (66926779, 2, [12491]),
     (52959817, 2, [137, 59]),
     (22192301, 2, [397, 13]),
     (22192067, 2, [65657]),
     (20803789, 2, [19927]),
     (14433511, 2, [311, 13]),
     (14196053, 2, [273001]),
     (12559009, 2, [1699, 3]),
     (8985811, 2, [299527]),
     (8333231, 2, [49019]),
     (6625669, 2, [78877]),
     (5044969, 7, [1709, 2]),
     (4145549, 2, [1327, 2]),
     (2335117, 2, [27799]),
     (2180119, 2, [619, 3]),
     (2120941, 2, [11783]),
     (1663703, 2, [831851]),
     (860113, 2, [181, 11]),
     (831851, 5, [131, 5, 5]),
     (685081, 2, [173, 5]),
     (585289, 7, [739, 2]),
     (460531, 2, [43, 17]),
     (444971, 2, [44497]),
     (403261, 2, [47, 13, 3]),
     (386693, 2, [349, 2]),
     (299527, 2, [49921]),
     (282001, 7, [5, 5, 5, 2, 2, 2]),
     (273001, 3, [5, 5, 5, 7]),
     (264871, 3, [3, 3, 3, 3, 3, 5]),
     (169249, 7, [43, 2, 2, 2, 2]),
     (166409, 3, [61, 2, 2, 2]),
     (140207, 2, [6373]),
     (136511, 2, [73, 11]),
     (131617, 2, [457]),
     (101359, 2, [1877]),
     (100801, 11, [2, 2, 2, 2, 2, 2, 7]),
     (87743, 2, [2309]),
     (78877, 2, [313]),
     (74861, 2, [197, 2]),
     (65657, 2, [283]),
     (57719, 2, [28859]),
     (57173, 2, [14293]),
     (49921, 19, [2, 2, 2, 2, 2, 2, 2, 2]),
     (49019, 2, [24509]),
     (44497, 5, [103, 2, 2]),
     (28859, 2, [307]),
     (27799, 3, [113, 2]),
     (24767, 2, [61, 7]),
     (24509, 2, [557]),
     (21121, 19, [2, 2, 2, 2, 2, 2, 2, 3]),
     (19927, 2, [3, 3, 3, 3, 3]),
     (14293, 2, [397]),
     (12541, 2, [19, 11]),
     (12491, 2, [1249]),
     (11783, 2, [137]),
     (8893, 5, [19, 3, 3]),
     (7561, 2, [3, 3, 3, 5]),
     (7489, 7, [2, 2, 2, 2, 2, 2, 3]),
     (7013, 2, [1753]),
     (6373, 2, [59, 2]),
     (6277, 2, [523]),
     (5839, 2, [139]),
     (5741, 2, [41, 2]),
     (4903, 3, [43, 2]),
     (4673, 2, [73]),
     (4657, 2, [97]),
     (4421, 2, [17, 2, 2]),
     (3739, 2, [89]),
     (3457, 5, [2, 2, 2, 2, 2, 2]),
     (2971, 5, [3, 3, 3, 5]),
     (2927, 2, [19, 7]),
     (2917, 3, [3, 3, 3, 3]),
     (2677, 2, [223]),
     (2437, 2, [29, 3]),
     (2309, 2, [577]),
     (2251, 2, [5, 5, 5]),
     (1993, 2, [83]),
     (1877, 2, [67]),
     (1867, 2, [311]),
     (1831, 2, [61]),
     (1753, 2, [73]),
     (1709, 2, [61]),
     (1699, 2, [283]),
     (1621, 2, [3, 3, 3, 3]),
     (1373, 2, [7, 7]),
     (1327, 3, [17, 3]),
     (1249, 7, [2, 2, 2, 2, 2, 3]),
     (1129, 2, [47]),
     (1033, 2, [43]),
     (1009, 11, [2, 2, 2, 2, 7]),
     (991, 2, [11, 5]),
     (947, 2, [43]),
     (829, 2, [23, 2]),
     (739, 2, [41]),
     (701, 2, [5, 5, 2]),
     (683, 3, [31]),
     (619, 2, [103]),
     (601, 2, [5, 5]),
     (599, 7, [23, 2]),
     (577, 5, [2, 2, 2, 2, 2]),
     (571, 2, [19, 2]),
     (557, 2, [139]),
     (523, 2, [29]),
     (491, 2, [7, 7]),
     (467, 2, [233]),
     (463, 3, [11, 2]),
     (457, 3, [19, 3]),
     (433, 3, [3, 3, 3]),
     (397, 2, [11, 2]),
     (383, 2, [191]),
     (349, 2, [29]),
     (317, 2, [79]),
     (313, 2, [13, 3]),
     (311, 2, [31]),
     (307, 2, [17, 2]),
     (293, 2, [73]),
     (283, 2, [47]),
     (233, 2, [29]),
     (223, 2, [37]),
     (197, 2, [7, 7]),
     (191, 2, [19]),
     (181, 2, [3, 3, 2]),
     (173, 2, [43]),
     (163, 2, [3, 3, 3]),
     (151, 3, [5, 5]),
     (139, 2, [23]),
     (137, 2, [17]),
     (131, 2, [13]),
     (113, 3, [2, 2, 2, 2]),
     (103, 2, [17]),
     (101, 2, [5, 5]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case16 : Irreducible (P 16 + 1) := by
  apply certify (by decide) 337 (by decide) 23
    (.pair (.pair (.atom 12936304421 2) (.pair (.atom 878160882719 1) (.atom 6448958881 1))) (.pair (.pair (.atom 13 15) (.pair (.atom 883 4) (.atom 113233 1))) (.pair (.pair (.atom 277 3) (.atom 43 4)) (.pair (.atom 37711901 0) (.pair (.atom 41 3) (.atom 2 10))))))
    [(878160882719, 2, [62725777337]),
     (62725777337, 2, [2548171]),
     (12936304421, 2, [337, 277, 2]),
     (6448958881, 2, [277, 13, 13, 3]),
     (37711901, 2, [2531, 2, 2]),
     (2548171, 2, [1231, 2]),
     (113233, 2, [337]),
     (2531, 2, [23, 5]),
     (1231, 2, [41]),
     (883, 2, [7, 7]),
     (337, 10, [2, 2, 2, 2, 3]),
     (277, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (23, 2, [11]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case17 : Irreducible (P 17 + 1) := by
  apply certify (by decide) 69 (by decide) 2
    (.pair (.pair (.pair (.atom 2090951 2) (.atom 4831 4)) (.pair (.atom 256899187214321 0) (.atom 2381 3))) (.pair (.pair (.atom 16333985898991 0) (.pair (.atom 15196639291 0) (.atom 100297 1))) (.pair (.pair (.atom 7 8) (.atom 4468661 0)) (.pair (.atom 5 8) (.pair (.atom 19 3) (.atom 17 0))))))
    [(256899187214321, 2, [100297, 2381]),
     (16333985898991, 2, [44147101]),
     (15196639291, 2, [72364949]),
     (72364949, 2, [229003]),
     (44147101, 2, [101, 47, 3]),
     (4468661, 2, [541, 2, 2]),
     (2090951, 2, [71, 5, 5]),
     (229003, 2, [38167]),
     (100297, 2, [199, 7]),
     (38167, 2, [6361]),
     (6361, 3, [53, 3]),
     (4831, 2, [23, 5]),
     (2381, 2, [17, 2, 2]),
     (541, 2, [3, 3, 3]),
     (199, 3, [11, 2]),
     (101, 2, [5, 5]),
     (71, 7, [7, 2]),
     (53, 2, [13]),
     (47, 2, [23]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case18 : Irreducible (P 18 + 1) := by
  apply certify (by decide) 307 (by decide) 2
    (.pair (.pair (.pair (.atom 598357843411082684037656428789 0) (.atom 279067340218231 1)) (.pair (.atom 1274564409623 1) (.atom 20390887542170848365521 0))) (.pair (.pair (.atom 12135499643725165489 0) (.pair (.atom 733 5) (.atom 5231 2))) (.pair (.pair (.atom 86689983377 0) (.atom 130873 1)) (.pair (.atom 2539 2) (.atom 2906863 0)))))
    [(598357843411082684037656428789, 2, [10595782728223745753]),
     (20390887542170848365521, 2, [8956885626634417]),
     (12135499643725165489, 2, [7663854898429]),
     (10595782728223745753, 2, [581295643, 7]),
     (8956885626634417, 2, [464311, 1949]),
     (279067340218231, 2, [1928963, 17]),
     (7663854898429, 2, [10469747129]),
     (1274564409623, 5, [888623, 2]),
     (86689983377, 2, [6221, 1993]),
     (10469747129, 2, [5381, 107]),
     (581295643, 2, [1327159]),
     (2906863, 3, [1033, 2]),
     (1928963, 2, [653, 7]),
     (1327159, 2, [3511]),
     (888623, 2, [63473]),
     (464311, 3, [67, 11]),
     (130873, 2, [41, 19]),
     (63473, 2, [3967]),
     (6221, 2, [311]),
     (5381, 2, [269]),
     (5231, 2, [523]),
     (3967, 2, [661]),
     (3511, 2, [3, 3, 3, 5]),
     (2539, 2, [47, 2]),
     (1993, 2, [83]),
     (1949, 2, [487]),
     (1033, 2, [43]),
     (733, 2, [61]),
     (661, 2, [11, 3]),
     (653, 2, [163]),
     (523, 2, [29]),
     (487, 2, [3, 3, 3]),
     (311, 2, [31]),
     (269, 2, [67]),
     (163, 2, [3, 3, 3]),
     (107, 2, [53]),
     (83, 2, [41]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case48 : Irreducible (P 48 + 1) := by
  apply certify (by decide) 2195 (by decide) 10
    (.pair (.pair (.pair (.pair (.atom 1209243632844611094682288930444604429 2) (.pair (.atom 27971861 8) (.atom 112828703711665594126762635412297 1))) (.pair (.pair (.atom 350409751561 4) (.atom 1997874859 5)) (.pair (.atom 1995489168594991501 2) (.atom 290238206730155129040253477080063480971010787977764081 0)))) (.pair (.pair (.pair (.atom 561007417 5) (.atom 1605277 7)) (.pair (.atom 8573 11) (.pair (.atom 1453363005512689 2) (.atom 61 23)))) (.pair (.pair (.atom 23993200661 3) (.pair (.atom 7783560601 3) (.atom 3045431951 3))) (.pair (.pair (.atom 229 15) (.atom 255201241 3)) (.pair (.atom 97 15) (.atom 1811246967004681 1)))))) (.pair (.pair (.pair (.pair (.pair (.atom 1266720718683907 1) (.atom 281 11)) (.pair (.atom 1801 8) (.atom 41441987343590316614822726953 0))) (.pair (.pair (.atom 3 57) (.atom 8208157 3)) (.pair (.atom 561816097078765275553718101 0) (.atom 631156597 2)))) (.pair (.pair (.pair (.atom 269916181 2) (.atom 461 8)) (.pair (.atom 31 15) (.pair (.atom 7393 5) (.atom 28099 4)))) (.pair (.pair (.atom 2 69) (.pair (.atom 4259683 2) (.atom 1217 5))) (.pair (.pair (.atom 1093 5) (.atom 655667171410602709 0)) (.pair (.atom 80472793 1) (.atom 7019 3)))))) (.pair (.pair (.pair (.pair (.pair (.atom 6997 3) (.atom 7 17)) (.pair (.atom 29979769 1) (.atom 92369 2))) (.pair (.pair (.atom 239 5) (.atom 9171485556721 0)) (.pair (.atom 17761 2) (.atom 307 4)))) (.pair (.pair (.pair (.atom 1432677607453 0) (.atom 504432030257 0)) (.pair (.atom 301837865617 0) (.pair (.atom 617 3) (.atom 54285859717 0)))) (.pair (.pair (.atom 6934475329 0) (.pair (.atom 6095076781 0) (.atom 271 3))) (.pair (.atom 4556846401 0) (.pair (.atom 36433 1) (.atom 1247829871 0)))))) (.pair (.pair (.pair (.pair (.atom 1137167611 0) (.pair (.atom 967 2) (.atom 29 5))) (.pair (.pair (.atom 229796971 0) (.atom 164456167 0)) (.pair (.atom 156791269 0) (.atom 112227221 0)))) (.pair (.pair (.pair (.atom 77780431 0) (.atom 37 4)) (.pair (.atom 17 5) (.atom 3697 1))) (.pair (.pair (.atom 3469 1) (.atom 11475811 0)) (.pair (.atom 4162901 0) (.atom 1549 1))))) (.pair (.pair (.pair (.pair (.atom 131 2) (.atom 1445599 0)) (.pair (.atom 113 2) (.pair (.atom 1030241 0) (.atom 918989 0)))) (.pair (.pair (.atom 79 2) (.pair (.atom 409 1) (.atom 148367 0))) (.pair (.atom 43 2) (.pair (.atom 277 1) (.atom 13 3))))) (.pair (.pair (.pair (.atom 17851 0) (.pair (.atom 15217 0) (.atom 11 3))) (.pair (.pair (.atom 11617 0) (.atom 9871 0)) (.pair (.atom 8179 0) (.atom 4441 0)))) (.pair (.pair (.pair (.atom 3389 0) (.atom 1201 0)) (.pair (.atom 1033 0) (.pair (.atom 947 0) (.atom 23 1)))) (.pair (.pair (.pair (.atom 19 1) (.atom 337 0)) (.atom 311 0)) (.pair (.atom 193 0) (.pair (.atom 173 0) (.atom 41 0)))))))))))
    [(290238206730155129040253477080063480971010787977764081, 2, [1453363005512689, 561007417, 1097]),
     (1209243632844611094682288930444604429, 2, [11537089364612204213291]),
     (112828703711665594126762635412297, 2, [18096263221, 708347]),
     (41441987343590316614822726953, 2, [2148067381263821]),
     (561816097078765275553718101, 2, [17702929075421, 3]),
     (11537089364612204213291, 2, [3761263589, 5273]),
     (1995489168594991501, 2, [11046742943]),
     (655667171410602709, 2, [775363, 6263]),
     (2148067381263821, 2, [1205749, 2797]),
     (1811246967004681, 2, [1263817, 53]),
     (1453363005512689, 2, [1316451997747]),
     (1266720718683907, 2, [608843, 163]),
     (17702929075421, 2, [885146453771]),
     (9171485556721, 2, [54151, 139]),
     (1432677607453, 2, [631, 283, 7]),
     (1316451997747, 2, [840646231]),
     (885146453771, 2, [66943, 173]),
     (504432030257, 2, [397, 103, 19]),
     (350409751561, 2, [7333, 11, 11]),
     (301837865617, 2, [19919, 5011]),
     (54285859717, 2, [2879, 211]),
     (23993200661, 2, [8389231]),
     (18096263221, 2, [84649, 3]),
     (11046742943, 2, [20261, 131]),
     (7783560601, 2, [418471]),
     (6934475329, 7, [1873, 2, 2, 2, 2, 2, 2]),
     (6095076781, 2, [3037, 31]),
     (4556846401, 2, [197, 79, 5]),
     (3761263589, 2, [1426883]),
     (3045431951, 2, [5537149]),
     (1997874859, 2, [1106243]),
     (1247829871, 2, [5942047]),
     (1137167611, 2, [1648069]),
     (840646231, 2, [5903, 5]),
     (631156597, 2, [95111]),
     (561007417, 2, [739, 47]),
     (269916181, 2, [4498603]),
     (255201241, 17, [2039, 2, 2, 2]),
     (229796971, 3, [2011, 13]),
     (164456167, 3, [2221, 7]),
     (156791269, 3, [701, 19]),
     (112227221, 2, [9007, 2]),
     (80472793, 2, [13913]),
     (77780431, 2, [9497]),
     (29979769, 2, [53, 7, 7, 3]),
     (27971861, 2, [199799]),
     (11475811, 2, [2237, 2]),
     (8389231, 2, [279641]),
     (8208157, 2, [5653]),
     (5942047, 2, [90031]),
     (5537149, 2, [97, 67]),
     (4498603, 2, [18287]),
     (4259683, 2, [191, 3, 3, 3]),
     (4162901, 2, [313, 7]),
     (1648069, 2, [137339]),
     (1605277, 2, [61, 43]),
     (1445599, 2, [149, 3, 3]),
     (1426883, 2, [17401]),
     (1263817, 2, [5851]),
     (1205749, 2, [33493]),
     (1106243, 2, [7577]),
     (1030241, 3, [137, 2, 2, 2]),
     (918989, 2, [1427]),
     (775363, 2, [18461]),
     (708347, 2, [2377]),
     (608843, 2, [23417]),
     (418471, 2, [37, 29]),
     (279641, 2, [6991]),
     (199799, 13, [353, 2]),
     (148367, 2, [2393]),
     (137339, 2, [68669]),
     (95111, 2, [9511]),
     (92369, 3, [251, 2]),
     (90031, 2, [3001]),
     (84649, 2, [3527]),
     (68669, 2, [17167]),
     (66943, 2, [3719]),
     (54151, 2, [19, 19]),
     (36433, 2, [23, 3, 3]),
     (33493, 2, [2791]),
     (28099, 2, [223]),
     (23417, 2, [2927]),
     (20261, 2, [1013]),
     (19919, 2, [433]),
     (18461, 2, [71, 2]),
     (18287, 2, [223]),
     (17851, 2, [5, 5, 7]),
     (17761, 2, [37, 5]),
     (17401, 7, [29, 2, 2, 2]),
     (17167, 2, [2861]),
     (15217, 2, [317]),
     (13913, 3, [47, 2, 2]),
     (11617, 2, [11, 11]),
     (9871, 2, [47, 3]),
     (9511, 2, [317]),
     (9497, 2, [1187]),
     (9007, 3, [79, 2]),
     (8573, 2, [2143]),
     (8179, 2, [47, 2]),
     (7577, 2, [947]),
     (7393, 5, [2, 2, 2, 2, 2, 3]),
     (7333, 6, [47, 3]),
     (7019, 2, [11, 11]),
     (6997, 3, [53, 3]),
     (6991, 2, [233]),
     (6263, 2, [101]),
     (5903, 2, [227]),
     (5851, 2, [5, 5, 3, 3]),
     (5653, 2, [157]),
     (5273, 2, [659]),
     (5011, 2, [167]),
     (4441, 2, [37, 3]),
     (3719, 2, [13, 13]),
     (3697, 5, [2, 2, 2, 2, 7]),
     (3527, 5, [43, 2]),
     (3469, 2, [17, 17]),
     (3389, 2, [11, 11]),
     (3037, 2, [23, 3]),
     (3001, 2, [5, 5, 5]),
     (2927, 2, [19, 7]),
     (2879, 2, [1439]),
     (2861, 2, [13, 5]),
     (2797, 2, [233]),
     (2791, 3, [31, 2]),
     (2393, 3, [23, 2, 2]),
     (2377, 5, [3, 3, 3, 2]),
     (2237, 2, [43, 2]),
     (2221, 2, [37, 3]),
     (2143, 3, [17, 7]),
     (2039, 2, [1019]),
     (2011, 2, [67]),
     (1873, 10, [2, 2, 2, 2, 3]),
     (1801, 11, [5, 5, 2]),
     (1549, 2, [43]),
     (1439, 2, [719]),
     (1427, 2, [31, 2]),
     (1217, 3, [2, 2, 2, 2, 2, 2]),
     (1201, 2, [5, 5, 3]),
     (1187, 2, [593]),
     (1097, 2, [137]),
     (1093, 5, [13, 3]),
     (1033, 2, [43]),
     (1019, 2, [509]),
     (1013, 2, [23, 2]),
     (967, 3, [23, 2]),
     (947, 2, [43]),
     (739, 2, [41]),
     (719, 2, [359]),
     (701, 2, [5, 5, 2]),
     (659, 2, [47]),
     (631, 2, [3, 3, 5]),
     (617, 2, [11, 7]),
     (593, 2, [37]),
     (509, 2, [127]),
     (461, 2, [23]),
     (433, 3, [3, 3, 3]),
     (409, 2, [17, 3]),
     (397, 2, [11, 2]),
     (359, 2, [179]),
     (353, 3, [2, 2, 2, 2, 2]),
     (337, 10, [2, 2, 2, 2, 3]),
     (317, 2, [79]),
     (313, 2, [13, 3]),
     (311, 2, [31]),
     (307, 2, [17, 2]),
     (283, 2, [47]),
     (281, 3, [2, 2, 2, 5]),
     (277, 2, [23]),
     (271, 2, [3, 3, 3]),
     (251, 3, [5, 5]),
     (239, 2, [17]),
     (233, 2, [29]),
     (229, 2, [19]),
     (227, 2, [113]),
     (223, 2, [37]),
     (211, 2, [7, 3]),
     (197, 2, [7, 7]),
     (193, 5, [2, 2, 2, 2]),
     (191, 2, [19]),
     (179, 2, [89]),
     (173, 2, [43]),
     (167, 2, [83]),
     (163, 2, [3, 3, 3]),
     (157, 2, [13]),
     (149, 2, [37]),
     (139, 2, [23]),
     (137, 2, [17]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (103, 2, [17]),
     (101, 2, [5, 5]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (79, 2, [13]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case19 : Irreducible (P 19 + 1) := by
  apply certify (by decide) 9 (by decide) 24
    (.pair (.pair (.pair (.atom 21523361 0) (.pair (.atom 5 9) (.atom 13 5))) (.pair (.atom 41 3) (.pair (.atom 11 5) (.atom 1093 1)))) (.pair (.pair (.pair (.atom 757 1) (.atom 530713 0)) (.pair (.atom 73 2) (.atom 547 1))) (.pair (.pair (.atom 61 2) (.atom 7 5)) (.pair (.atom 2 15) (.atom 193 1)))))
    [(21523361, 6, [193, 2, 2, 2, 2, 2]),
     (530713, 2, [3, 3, 3, 3, 3, 3]),
     (1093, 5, [13, 3]),
     (757, 2, [3, 3, 3, 2]),
     (547, 2, [13, 2]),
     (193, 5, [2, 2, 2, 2]),
     (73, 2, [3, 3]),
     (61, 2, [5, 3]),
     (41, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case20 : Irreducible (P 20 + 1) := by
  apply certify (by decide) 249 (by decide) 2
    (.pair (.pair (.pair (.atom 3859624501 3) (.atom 238339547624251 1)) (.pair (.atom 8893 5) (.atom 5 31))) (.pair (.pair (.pair (.atom 14717943744908124001 0) (.atom 69613591 1)) (.pair (.atom 1069 4) (.atom 99479550678337 0))) (.pair (.pair (.atom 12544185091987 0) (.atom 194521 1)) (.pair (.pair (.atom 1669 2) (.atom 22745929 0)) (.pair (.atom 29 4) (.atom 313 0))))))
    [(14717943744908124001, 11, [5, 5, 5, 113, 83, 7, 7, 2, 2, 2, 2, 2, 3]),
     (238339547624251, 2, [83, 83, 83, 37]),
     (99479550678337, 2, [4016454727]),
     (12544185091987, 2, [4614829]),
     (4016454727, 2, [35232059]),
     (3859624501, 2, [1069, 83]),
     (69613591, 2, [9029]),
     (35232059, 2, [33427]),
     (22745929, 2, [947747]),
     (4614829, 2, [149, 29]),
     (947747, 2, [8941]),
     (194521, 2, [1621]),
     (33427, 2, [619]),
     (9029, 2, [61, 2]),
     (8941, 2, [149]),
     (8893, 5, [19, 3, 3]),
     (1669, 2, [139]),
     (1621, 2, [3, 3, 3, 3]),
     (1069, 2, [89]),
     (619, 2, [103]),
     (313, 2, [13, 3]),
     (149, 2, [37]),
     (139, 2, [23]),
     (113, 3, [2, 2, 2, 2]),
     (103, 2, [17]),
     (89, 2, [11]),
     (83, 2, [41]),
     (61, 2, [5, 3]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case21 : Irreducible (P 21 + 1) := by
  apply certify (by decide) 55 (by decide) 5
    (.pair (.pair (.pair (.atom 7141212583461249612878870081 0) (.atom 42781859 2)) (.pair (.atom 44171 3) (.pair (.atom 8987221 1) (.atom 6652441 1)))) (.pair (.pair (.atom 24226294794769 0) (.pair (.atom 79 6) (.atom 2 37))) (.pair (.pair (.atom 2971 2) (.atom 111593 1)) (.pair (.atom 89 4) (.pair (.atom 211 3) (.atom 659 2))))))
    [(7141212583461249612878870081, 2, [8045249, 5203937, 5]),
     (24226294794769, 2, [32189, 251]),
     (42781859, 2, [3055847]),
     (8987221, 2, [89, 3, 3, 3, 2]),
     (8045249, 2, [125707]),
     (6652441, 2, [1087, 5]),
     (5203937, 2, [162623]),
     (3055847, 2, [59, 47]),
     (162623, 2, [4783]),
     (125707, 2, [73, 7]),
     (111593, 2, [37, 13]),
     (44171, 2, [631]),
     (32189, 2, [619]),
     (4783, 2, [797]),
     (2971, 5, [3, 3, 3, 5]),
     (1087, 2, [181]),
     (797, 2, [199]),
     (659, 2, [47]),
     (631, 2, [3, 3, 5]),
     (619, 2, [103]),
     (251, 3, [5, 5]),
     (211, 2, [7, 3]),
     (199, 3, [11, 2]),
     (181, 2, [3, 3, 2]),
     (103, 2, [17]),
     (89, 2, [11]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (59, 2, [29]),
     (47, 2, [23]),
     (37, 2, [3, 3]),
     (29, 2, [7]),
     (23, 2, [11]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case55 : Irreducible (P 55 + 1) := by
  apply certify (by decide) 345 (by decide) 6
    (.pair (.pair (.pair (.pair (.atom 269191657511943602860139 4) (.atom 616884894721849570664797 3)) (.pair (.atom 41666081 10) (.pair (.atom 457908643911950527946439631124738124451 1) (.atom 17053 17)))) (.pair (.pair (.pair (.atom 56733779098824772495735824821749 1) (.atom 59513 12)) (.pair (.atom 2835124514088305831527124305681 1) (.atom 173 26))) (.pair (.pair (.atom 196613621 6) (.atom 916435080018314036252399250428822974809564932408020393 0)) (.pair (.atom 29131438883265966531302761 1) (.pair (.atom 81368407 5) (.atom 4780647338536291730652304876491261575952430681 0)))))) (.pair (.pair (.pair (.pair (.atom 118681 8) (.pair (.atom 2930689 5) (.atom 1501453370491 2))) (.pair (.atom 1222168085713 2) (.pair (.atom 13835461 4) (.atom 500500757616101201 1)))) (.pair (.pair (.pair (.atom 560089 5) (.atom 96570715141 2)) (.pair (.atom 494023810526913410402362710008129 0) (.atom 25523 6))) (.pair (.pair (.atom 7843241449 2) (.atom 17864857 3)) (.pair (.atom 164201082058633 1) (.atom 4622593 3))))) (.pair (.pair (.pair (.pair (.atom 8954741191574358125124481 0) (.atom 2423865652598673775584541 0)) (.pair (.atom 2417 5) (.pair (.atom 4829953 2) (.atom 337 6)))) (.pair (.pair (.atom 631681 2) (.pair (.atom 378100001 1) (.atom 7 19))) (.pair (.pair (.atom 31 10) (.atom 23053972220506291 0)) (.pair (.atom 463 5) (.atom 73983673 1))))) (.pair (.pair (.pair (.pair (.atom 2 49) (.atom 1021 4)) (.pair (.atom 11 11) (.atom 1142263 1))) (.pair (.pair (.atom 1002851 1) (.pair (.atom 12438925841 0) (.atom 89 4))) (.pair (.atom 37 5) (.pair (.atom 1016620249 0) (.atom 919 2))))) (.pair (.pair (.pair (.pair (.atom 17573 1) (.atom 13903 1)) (.pair (.atom 13003 1) (.atom 12601 1))) (.pair (.pair (.atom 409 2) (.atom 56620243 0)) (.pair (.atom 4951 1) (.atom 61 3)))) (.pair (.pair (.pair (.atom 211 2) (.atom 8796217 0)) (.pair (.atom 4768339 0) (.atom 2525363 0))) (.pair (.pair (.atom 795931 0) (.pair (.atom 881 1) (.atom 264827 0))) (.pair (.atom 211153 0) (.pair (.atom 401 1) (.atom 2591 0))))))))))
    [(916435080018314036252399250428822974809564932408020393, 2, [5009410032222145952441216672906365058736431]),
     (4780647338536291730652304876491261575952430681, 2, [96570715141, 81368407, 17053]),
     (5009410032222145952441216672906365058736431, 2, [901941478930100477030411552135362081]),
     (457908643911950527946439631124738124451, 2, [26654955982016512679]),
     (901941478930100477030411552135362081, 2, [291347998516580744467]),
     (494023810526913410402362710008129, 2, [54412376311927257643427]),
     (56733779098824772495735824821749, 2, [4932792737, 14821861]),
     (2835124514088305831527124305681, 17, [59513, 17053, 61, 43, 23, 2, 2, 2, 2, 3]),
     (29131438883265966531302761, 2, [7891795986649693]),
     (8954741191574358125124481, 2, [100644779, 1217533]),
     (2423865652598673775584541, 2, [15452297710616953]),
     (616884894721849570664797, 2, [3958348699480567559]),
     (269191657511943602860139, 2, [1602560093, 78809]),
     (54412376311927257643427, 2, [3628385686283]),
     (291347998516580744467, 2, [82162543, 331]),
     (26654955982016512679, 7, [3498075281, 2]),
     (3958348699480567559, 2, [158528171, 557]),
     (500500757616101201, 2, [72559, 67901]),
     (23053972220506291, 2, [3702432299]),
     (15452297710616953, 5, [96479749, 2]),
     (7891795986649693, 2, [429870379]),
     (164201082058633, 5, [3268381, 2, 2]),
     (3628385686283, 2, [7627819]),
     (1501453370491, 2, [50048445683]),
     (1222168085713, 2, [23773889]),
     (96570715141, 2, [15053, 29]),
     (50048445683, 2, [25024222841]),
     (25024222841, 2, [32926609]),
     (12438925841, 2, [281, 269, 5]),
     (7843241449, 11, [43591, 2, 2]),
     (4932792737, 2, [82301]),
     (3702432299, 2, [102001]),
     (3498075281, 2, [34897, 5]),
     (1602560093, 2, [430333]),
     (1016620249, 2, [2477, 7, 7]),
     (429870379, 2, [10235009]),
     (378100001, 2, [5, 5, 5, 5, 5, 19]),
     (196613621, 2, [613, 29]),
     (158528171, 2, [47041]),
     (100644779, 2, [3870953]),
     (96479749, 2, [99259]),
     (82162543, 2, [177841]),
     (81368407, 2, [1951, 7]),
     (73983673, 2, [293, 167]),
     (56620243, 2, [3187, 7]),
     (41666081, 2, [260413]),
     (32926609, 2, [13, 13, 41]),
     (23773889, 2, [21851]),
     (17864857, 5, [883, 2, 2, 2]),
     (14821861, 2, [247031]),
     (13835461, 2, [787, 5]),
     (10235009, 2, [11423]),
     (8796217, 2, [233, 13]),
     (7627819, 2, [2459, 2]),
     (4829953, 2, [331, 19]),
     (4768339, 2, [457, 37]),
     (4622593, 2, [463, 13]),
     (3870953, 2, [483869]),
     (3268381, 2, [61, 47]),
     (2930689, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
     (2525363, 2, [353, 7]),
     (1217533, 2, [421, 3]),
     (1142263, 3, [641, 2]),
     (1002851, 2, [647, 2]),
     (795931, 2, [617, 2]),
     (631681, 11, [2, 2, 2, 2, 2, 2, 2, 7]),
     (560089, 2, [2593]),
     (483869, 2, [1571]),
     (430333, 3, [109, 7]),
     (264827, 2, [7789]),
     (260413, 2, [21701]),
     (247031, 2, [3529]),
     (211153, 5, [83, 2, 2, 2]),
     (177841, 7, [19, 2, 2, 2, 2, 5]),
     (118681, 2, [43, 23]),
     (102001, 5, [5, 5, 5, 3]),
     (99259, 2, [233, 2]),
     (82301, 2, [823]),
     (78809, 2, [9851]),
     (72559, 3, [139, 2]),
     (67901, 2, [97, 2, 2]),
     (59513, 3, [173, 2]),
     (47041, 26, [2, 2, 2, 2, 2, 2, 5]),
     (43591, 2, [1453]),
     (34897, 2, [727]),
     (25523, 2, [1823]),
     (21851, 6, [5, 5, 19]),
     (21701, 2, [31, 7]),
     (17573, 2, [191]),
     (17053, 2, [7, 7, 3]),
     (15053, 2, [71, 2]),
     (13903, 2, [331]),
     (13003, 2, [197]),
     (12601, 2, [5, 5, 7]),
     (11423, 2, [5711]),
     (9851, 2, [197]),
     (7789, 2, [59, 3]),
     (5711, 2, [571]),
     (4951, 2, [5, 5, 3]),
     (3529, 13, [7, 7, 2]),
     (3187, 2, [59]),
     (2593, 2, [3, 3, 3, 3]),
     (2591, 7, [37, 2]),
     (2477, 2, [619]),
     (2459, 2, [1229]),
     (2417, 2, [151]),
     (1951, 3, [5, 5, 2]),
     (1823, 2, [911]),
     (1571, 2, [157]),
     (1453, 2, [11, 11]),
     (1229, 2, [307]),
     (1021, 5, [17, 3]),
     (919, 7, [3, 3, 3, 2]),
     (911, 3, [13, 5]),
     (883, 2, [7, 7]),
     (881, 3, [2, 2, 2, 2, 5]),
     (823, 2, [137]),
     (787, 2, [131]),
     (727, 2, [11, 11]),
     (647, 5, [19, 2]),
     (641, 3, [2, 2, 2, 2, 2]),
     (619, 2, [103]),
     (617, 2, [11, 7]),
     (613, 2, [17, 2]),
     (571, 2, [19, 2]),
     (557, 2, [139]),
     (463, 3, [11, 2]),
     (457, 3, [19, 3]),
     (421, 2, [7, 3]),
     (409, 2, [17, 3]),
     (401, 2, [5, 5]),
     (353, 3, [2, 2, 2, 2, 2]),
     (337, 10, [2, 2, 2, 2, 3]),
     (331, 3, [11, 2]),
     (307, 2, [17, 2]),
     (293, 2, [73]),
     (281, 3, [2, 2, 2, 5]),
     (269, 2, [67]),
     (233, 2, [29]),
     (211, 2, [7, 3]),
     (197, 2, [7, 7]),
     (191, 2, [19]),
     (173, 2, [43]),
     (167, 2, [83]),
     (157, 2, [13]),
     (151, 3, [5, 5]),
     (139, 2, [23]),
     (137, 2, [17]),
     (131, 2, [13]),
     (109, 3, [3, 3, 3]),
     (103, 2, [17]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case22 : Irreducible (P 22 + 1) := by
  apply certify (by decide) 147 (by decide) 3
    (.pair (.pair (.pair (.atom 1034371401143161604731883629801486810717 0) (.atom 47867620026061437583038716729209441 0)) (.pair (.atom 21757 6) (.atom 601981 3))) (.pair (.pair (.atom 92571573817 1) (.pair (.atom 4679818035765747188623 0) (.atom 37 10))) (.pair (.pair (.atom 2161 4) (.atom 14961091 1)) (.pair (.atom 15992464241393 0) (.pair (.atom 2 29) (.pair (.atom 17569 1) (.atom 17 0)))))))
    [(1034371401143161604731883629801486810717, 2, [92571573817, 3179611, 127]),
     (47867620026061437583038716729209441, 2, [15992464241393, 17569]),
     (4679818035765747188623, 2, [14961091, 601981]),
     (15992464241393, 2, [999529015087]),
     (999529015087, 2, [8169691]),
     (92571573817, 2, [142857367]),
     (142857367, 3, [10957, 2]),
     (14961091, 2, [3347, 2]),
     (8169691, 2, [193, 17]),
     (3179611, 3, [7, 7, 7, 3, 3]),
     (601981, 2, [127, 79]),
     (21757, 5, [7, 7, 2, 2]),
     (17569, 2, [61, 3]),
     (10957, 5, [83, 3]),
     (3347, 2, [239]),
     (2161, 2, [3, 3, 3, 5]),
     (239, 2, [17]),
     (193, 5, [2, 2, 2, 2]),
     (127, 3, [3, 3, 2]),
     (83, 2, [41]),
     (79, 2, [13]),
     (61, 2, [5, 3]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case23 : Irreducible (P 23 + 1) := by
  apply certify (by decide) 307 (by decide) 2
    (.pair (.pair (.pair (.atom 12135499643725165489 1) (.atom 1274564409623 2)) (.pair (.atom 468689304524295510900907073656841 0) (.pair (.atom 698624113825028545089833992249 0) (.atom 598357843411082684037656428789 0)))) (.pair (.pair (.atom 279067340218231 1) (.pair (.atom 673874043799299188888813 0) (.atom 20390887542170848365521 0))) (.pair (.pair (.atom 733 6) (.atom 8854033501 1)) (.pair (.atom 384900552802599061 0) (.pair (.atom 5231 3) (.atom 17 0))))))
    [(468689304524295510900907073656841, 2, [5913425166555923, 5]),
     (698624113825028545089833992249, 2, [1452096109932863]),
     (598357843411082684037656428789, 2, [10595782728223745753]),
     (673874043799299188888813, 2, [293481169, 173491]),
     (20390887542170848365521, 2, [8956885626634417]),
     (12135499643725165489, 2, [7663854898429]),
     (10595782728223745753, 2, [581295643, 7]),
     (384900552802599061, 2, [120223, 26293]),
     (8956885626634417, 2, [464311, 1949]),
     (5913425166555923, 2, [1105757, 8053]),
     (1452096109932863, 2, [721001047633]),
     (279067340218231, 2, [1928963, 17]),
     (7663854898429, 2, [10469747129]),
     (1274564409623, 5, [888623, 2]),
     (721001047633, 5, [173189, 2, 2, 2]),
     (10469747129, 2, [5381, 107]),
     (8854033501, 2, [307, 5, 5, 5, 2, 2]),
     (581295643, 2, [1327159]),
     (293481169, 2, [18143]),
     (1928963, 2, [653, 7]),
     (1327159, 2, [3511]),
     (1105757, 2, [276439]),
     (888623, 2, [63473]),
     (464311, 3, [67, 11]),
     (276439, 2, [46073]),
     (173491, 2, [5783]),
     (173189, 2, [1493]),
     (120223, 2, [6679]),
     (63473, 2, [3967]),
     (46073, 2, [443]),
     (26293, 2, [313]),
     (18143, 2, [193]),
     (8053, 2, [61, 3]),
     (6679, 3, [53, 2]),
     (5783, 5, [59, 2]),
     (5381, 2, [269]),
     (5231, 2, [523]),
     (3967, 2, [661]),
     (3511, 2, [3, 3, 3, 5]),
     (1949, 2, [487]),
     (1493, 2, [373]),
     (733, 2, [61]),
     (661, 2, [11, 3]),
     (653, 2, [163]),
     (523, 2, [29]),
     (487, 2, [3, 3, 3]),
     (443, 2, [17, 2]),
     (373, 2, [31]),
     (313, 2, [13, 3]),
     (307, 2, [17, 2]),
     (269, 2, [67]),
     (193, 5, [2, 2, 2, 2]),
     (163, 2, [3, 3, 3]),
     (107, 2, [53]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case24 : Irreducible (P 24 + 1) := by
  apply certify (by decide) 755 (by decide) 2
    (.pair (.pair (.pair (.atom 570781 7) (.pair (.atom 8427765068934884972525823551686181 0) (.atom 46473281 3))) (.pair (.atom 532579555691129 1) (.pair (.atom 342361125691561 1) (.atom 113151582188789 1)))) (.pair (.pair (.pair (.atom 536803724281739730387644773 0) (.atom 40124537 2)) (.pair (.atom 189757 3) (.pair (.atom 3 40) (.atom 8796744752408817313 0)))) (.pair (.pair (.atom 1334341 2) (.pair (.atom 1109 5) (.atom 167399766477541033 0))) (.pair (.atom 3249427511199943 0) (.pair (.atom 51663541 1) (.atom 1800137 0))))))
    [(8427765068934884972525823551686181, 2, [11536205985590477, 17]),
     (536803724281739730387644773, 2, [7232502168392443]),
     (8796744752408817313, 2, [25761247634971]),
     (167399766477541033, 2, [6974990269897543]),
     (11536205985590477, 2, [2824732121839]),
     (7232502168392443, 2, [15258443393233]),
     (6974990269897543, 2, [12967109, 313]),
     (3249427511199943, 2, [1749467, 37]),
     (532579555691129, 2, [28229, 3581]),
     (342361125691561, 3, [4171231, 5]),
     (113151582188789, 2, [53, 53, 223, 31]),
     (25761247634971, 2, [902952949]),
     (15258443393233, 2, [14633533]),
     (2824732121839, 2, [42798971543]),
     (42798971543, 2, [21399485771]),
     (21399485771, 2, [5261, 67]),
     (902952949, 2, [3469, 109]),
     (51663541, 2, [861059]),
     (46473281, 2, [20747]),
     (40124537, 2, [12263]),
     (14633533, 2, [23911]),
     (12967109, 2, [42101]),
     (4171231, 2, [2207]),
     (1800137, 3, [911, 2]),
     (1749467, 2, [7741]),
     (1334341, 2, [353, 2, 2]),
     (861059, 2, [39139]),
     (570781, 2, [151, 7]),
     (189757, 2, [251, 2]),
     (42101, 2, [421]),
     (39139, 2, [593]),
     (28229, 2, [7057]),
     (23911, 2, [797]),
     (20747, 2, [41, 11]),
     (12263, 2, [6131]),
     (7741, 2, [43, 2, 2]),
     (7057, 3, [7, 7, 3]),
     (6131, 2, [613]),
     (5261, 2, [263]),
     (3581, 2, [179]),
     (3469, 2, [17, 17]),
     (2207, 2, [1103]),
     (1109, 2, [277]),
     (1103, 5, [29, 2]),
     (911, 3, [13, 5]),
     (797, 2, [199]),
     (613, 2, [17, 2]),
     (593, 2, [37]),
     (421, 2, [7, 3]),
     (353, 3, [2, 2, 2, 2, 2]),
     (313, 2, [13, 3]),
     (277, 2, [23]),
     (263, 2, [131]),
     (251, 3, [5, 5]),
     (223, 2, [37]),
     (199, 3, [11, 2]),
     (179, 2, [89]),
     (151, 3, [5, 5]),
     (131, 2, [13]),
     (109, 3, [3, 3, 3]),
     (89, 2, [11]),
     (67, 2, [11]),
     (53, 2, [13]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case53 : Irreducible (P 53 + 1) := by
  apply certify (by decide) 341 (by decide) 22
    (.pair (.pair (.pair (.pair (.atom 4821401475373574914194728356243866569 2) (.atom 744756349802805468286174277 3)) (.pair (.atom 1576891223053147 6) (.atom 5850068925750791978314537372805782104537757451 1))) (.pair (.pair (.pair (.atom 95104231906815680428522591139696881 1) (.atom 8971 16)) (.pair (.atom 91412384200390931761 2) (.atom 1339291213117058696073013 1))) (.pair (.pair (.atom 39341 9) (.atom 326344807 4)) (.pair (.atom 54057573688049 2) (.pair (.atom 1097 12) (.atom 815241364349451301525581973922701673081 0)))))) (.pair (.pair (.pair (.pair (.atom 2796360406659376440568246767754094257 0) (.pair (.atom 12827531 4) (.atom 19 26))) (.pair (.atom 4817809 4) (.pair (.atom 248033 5) (.atom 2296533914347129 1)))) (.pair (.pair (.pair (.atom 2472023231929040648655053897641 0) (.atom 5521 7)) (.pair (.atom 971 9) (.atom 3 61))) (.pair (.pair (.atom 3687971251 2) (.atom 29585769852977056779833356321 0)) (.pair (.atom 21876123655442221289853848057 0) (.atom 102785826209081 1))))) (.pair (.pair (.pair (.pair (.atom 5005981 3) (.atom 53 12)) (.pair (.atom 68178607561 1) (.pair (.atom 1331937735928613678071 0) (.atom 13 17)))) (.pair (.pair (.atom 71 9) (.pair (.atom 214595729 1) (.atom 1051 4))) (.pair (.pair (.atom 2 48) (.atom 281 5)) (.pair (.atom 62701 2) (.atom 3329 3))))) (.pair (.pair (.pair (.pair (.atom 97 5) (.atom 683 3)) (.pair (.atom 102464127677 0) (.pair (.atom 3271 2) (.atom 79609 1)))) (.pair (.pair (.atom 657482753 0) (.pair (.atom 547969753 0) (.atom 492173597 0))) (.pair (.atom 452266849 0) (.pair (.atom 322947701 0) (.atom 5 11))))) (.pair (.pair (.pair (.atom 15451 1) (.pair (.atom 110409967 0) (.atom 409 2))) (.pair (.pair (.atom 7687 1) (.atom 50359429 0)) (.pair (.atom 7 8) (.atom 73 3)))) (.pair (.pair (.pair (.atom 241 2) (.atom 7507771 0)) (.pair (.atom 6215021 0) (.atom 5060357 0))) (.pair (.pair (.atom 4385071 0) (.atom 1481 1)) (.pair (.atom 37 3) (.pair (.atom 1679261 0) (.atom 612713 0))))))))))
    [(5850068925750791978314537372805782104537757451, 2, [28226721190402083495526423]),
     (815241364349451301525581973922701673081, 2, [20381034108736282538139549348067541827]),
     (20381034108736282538139549348067541827, 2, [4324834184700779, 5167]),
     (4821401475373574914194728356243866569, 2, [11072318081353, 1615231]),
     (2796360406659376440568246767754094257, 2, [4822416068483784258319339]),
     (95104231906815680428522591139696881, 2, [20856191207635017637833901565723]),
     (20856191207635017637833901565723, 2, [699339516754487392047289]),
     (2472023231929040648655053897641, 2, [31, 31, 31, 31, 31, 31, 11, 11, 11, 11, 11, 11]),
     (29585769852977056779833356321, 2, [5603365502457775905271469]),
     (21876123655442221289853848057, 2, [93299514037677084214123]),
     (744756349802805468286174277, 2, [571839877391621]),
     (28226721190402083495526423, 2, [96293472812779069]),
     (5603365502457775905271469, 2, [796869113, 13241]),
     (4822416068483784258319339, 2, [20608615677281129309057]),
     (1339291213117058696073013, 2, [5314647671099439270131]),
     (699339516754487392047289, 2, [29139146531436974668637]),
     (93299514037677084214123, 2, [49053372259556826611]),
     (29139146531436974668637, 2, [4172630053, 14591]),
     (20608615677281129309057, 2, [9101973541678943]),
     (5314647671099439270131, 2, [33169049, 47807]),
     (1331937735928613678071, 2, [221604349, 859]),
     (91412384200390931761, 7, [281, 97, 53, 19, 17, 2, 2, 2, 2, 5]),
     (49053372259556826611, 2, [1034531033, 19]),
     (96293472812779069, 2, [24066593, 2161]),
     (9101973541678943, 5, [54897047, 2]),
     (4324834184700779, 2, [431705399]),
     (2296533914347129, 2, [31531, 6469]),
     (1576891223053147, 2, [8971, 5521]),
     (571839877391621, 2, [985930823089]),
     (102785826209081, 2, [26407, 1493]),
     (54057573688049, 2, [364961, 7, 7]),
     (11072318081353, 5, [1047703, 2, 2]),
     (985930823089, 3, [607681, 3]),
     (102464127677, 2, [40725011]),
     (68178607561, 2, [27055003]),
     (4172630053, 2, [963211]),
     (3687971251, 2, [5, 5, 5, 5, 191]),
     (1034531033, 2, [129316379]),
     (796869113, 2, [186883]),
     (657482753, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 179]),
     (547969753, 2, [1381, 3, 3, 3]),
     (492173597, 2, [2297, 17]),
     (452266849, 2, [2069, 11]),
     (431705399, 2, [3359, 179]),
     (326344807, 2, [270601]),
     (322947701, 2, [2971, 5, 5]),
     (221604349, 2, [509, 71]),
     (214595729, 2, [701, 53]),
     (129316379, 2, [3659, 41]),
     (110409967, 2, [1847, 41]),
     (54897047, 2, [1614619]),
     (50359429, 2, [2297, 2, 2]),
     (40725011, 2, [131371]),
     (33169049, 2, [376921]),
     (27055003, 2, [167, 67]),
     (24066593, 2, [68371]),
     (12827531, 2, [37, 37, 5]),
     (7507771, 2, [250259]),
     (6215021, 2, [431, 7]),
     (5060357, 2, [10631]),
     (5005981, 2, [137, 29]),
     (4817809, 2, [33457]),
     (4385071, 2, [149, 3, 3, 3]),
     (1679261, 2, [449, 2, 2]),
     (1615231, 2, [137, 131]),
     (1614619, 2, [331, 3, 3]),
     (1047703, 2, [174617]),
     (963211, 2, [331, 3]),
     (612713, 3, [139, 2, 2, 2]),
     (607681, 2, [211, 5]),
     (376921, 2, [349, 5]),
     (364961, 2, [2281]),
     (270601, 2, [41, 5, 5]),
     (250259, 2, [797]),
     (248033, 2, [337, 23]),
     (186883, 2, [31147]),
     (174617, 3, [73, 2, 2, 2]),
     (131371, 2, [151, 3]),
     (79609, 2, [107, 3]),
     (68371, 5, [53, 5]),
     (62701, 2, [5, 5, 11]),
     (47807, 2, [53, 11]),
     (39341, 2, [281]),
     (33457, 5, [41, 2, 2, 2]),
     (31531, 2, [1051]),
     (31147, 2, [179]),
     (26407, 2, [163]),
     (15451, 2, [103, 2]),
     (14591, 2, [1459]),
     (13241, 2, [331]),
     (10631, 2, [1063]),
     (8971, 2, [23, 5]),
     (7687, 3, [61, 2]),
     (6469, 2, [7, 7, 3]),
     (5521, 2, [23, 5]),
     (5167, 3, [41, 2]),
     (3659, 2, [59, 2]),
     (3359, 2, [73]),
     (3329, 3, [2, 2, 2, 2, 2, 2]),
     (3271, 2, [109]),
     (2971, 5, [3, 3, 3, 5]),
     (2297, 2, [41, 7]),
     (2281, 3, [19, 3]),
     (2161, 2, [3, 3, 3, 5]),
     (2069, 2, [47]),
     (1847, 2, [71]),
     (1493, 2, [373]),
     (1481, 2, [37, 5]),
     (1459, 3, [3, 3, 3, 3]),
     (1381, 2, [23, 3]),
     (1097, 2, [137]),
     (1063, 2, [59]),
     (1051, 2, [5, 5, 2]),
     (971, 2, [97]),
     (859, 2, [13, 3]),
     (797, 2, [199]),
     (701, 2, [5, 5, 2]),
     (683, 3, [31]),
     (509, 2, [127]),
     (449, 3, [2, 2, 2, 2, 2]),
     (431, 2, [43]),
     (409, 2, [17, 3]),
     (373, 2, [31]),
     (349, 2, [29]),
     (337, 10, [2, 2, 2, 2, 3]),
     (331, 3, [11, 2]),
     (281, 3, [2, 2, 2, 5]),
     (241, 7, [2, 2, 2, 2]),
     (211, 2, [7, 3]),
     (199, 3, [11, 2]),
     (191, 2, [19]),
     (179, 2, [89]),
     (167, 2, [83]),
     (163, 2, [3, 3, 3]),
     (151, 3, [5, 5]),
     (149, 2, [37]),
     (139, 2, [23]),
     (137, 2, [17]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (109, 3, [3, 3, 3]),
     (107, 2, [53]),
     (103, 2, [17]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case25 : Irreducible (P 25 + 1) := by
  apply certify (by decide) 399 (by decide) 3
    (.pair (.pair (.pair (.atom 4045080769438801 2) (.atom 65857000404976206432767519584565742461196956401 0)) (.pair (.atom 454882763483548973 1) (.pair (.atom 12277 7) (.atom 4034942785918801 1)))) (.pair (.pair (.pair (.atom 79601 5) (.atom 123298073173999652105138977 0)) (.pair (.atom 158803 3) (.atom 18213988430756782159 0))) (.pair (.pair (.atom 2579377 2) (.pair (.atom 6361 4) (.atom 5 25))) (.pair (.atom 684994573 1) (.pair (.atom 2 57) (.atom 17 8))))))
    [(65857000404976206432767519584565742461196956401, 2, [4034942785918801, 4034942658876403]),
     (123298073173999652105138977, 2, [20386586172949677927437]),
     (20386586172949677927437, 2, [2738660152196356519]),
     (18213988430756782159, 2, [10905053, 2719]),
     (2738660152196356519, 2, [1284753470389]),
     (454882763483548973, 2, [277105607, 2, 2]),
     (4045080769438801, 2, [158803, 12277]),
     (4034942785918801, 2, [158803, 19, 19, 19]),
     (4034942658876403, 2, [12277, 19, 19, 19]),
     (1284753470389, 2, [20211967]),
     (684994573, 2, [11239, 2, 2]),
     (277105607, 2, [2683, 113]),
     (20211967, 2, [1122887]),
     (10905053, 2, [2726263]),
     (2726263, 2, [281, 3, 3]),
     (2579377, 5, [109, 2, 2, 2, 2]),
     (1122887, 2, [7691]),
     (158803, 2, [199, 3]),
     (79601, 3, [199, 2]),
     (12277, 2, [31, 2, 2]),
     (11239, 2, [1873]),
     (7691, 2, [769]),
     (6361, 3, [53, 3]),
     (2719, 2, [151]),
     (2683, 2, [149]),
     (1873, 10, [2, 2, 2, 2, 3]),
     (769, 7, [2, 2, 2, 2, 2]),
     (281, 3, [2, 2, 2, 5]),
     (199, 3, [11, 2]),
     (151, 3, [5, 5]),
     (149, 2, [37]),
     (113, 3, [2, 2, 2, 2]),
     (109, 3, [3, 3, 3]),
     (53, 2, [13]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case26 : Irreducible (P 26 + 1) := by
  apply certify (by decide) 1035 (by decide) 2
    (.pair (.pair (.pair (.atom 19700879836295521155000215973300399185519148550705912234901 0) (.atom 28015433921 4)) (.pair (.pair (.atom 16570301641213968181 1) (.atom 1509610096866297554353557445873127941 0)) (.pair (.atom 64697648813328079 1) (.atom 8443 7)))) (.pair (.pair (.pair (.atom 6372856788812523140108924099161 0) (.atom 4892612117 2)) (.pair (.atom 41201 5) (.atom 1422035498290465014181810201 0))) (.pair (.pair (.atom 1146415352941 1) (.pair (.atom 37 12) (.atom 122141527475115938021 0))) (.pair (.pair (.atom 1062913 2) (.atom 127 7)) (.pair (.atom 15973 3) (.atom 2591 2))))))
    [(19700879836295521155000215973300399185519148550705912234901, 2, [48006747370635903042146180430747767223599]),
     (48006747370635903042146180430747767223599, 2, [7189209150927916963, 13, 13]),
     (1509610096866297554353557445873127941, 2, [8443, 1069, 409, 127, 67, 47, 23, 13, 2, 2]),
     (6372856788812523140108924099161, 2, [34719753846197987579]),
     (1422035498290465014181810201, 2, [27123866672153, 7]),
     (122141527475115938021, 2, [1361053664281]),
     (34719753846197987579, 2, [2090336581, 11]),
     (16570301641213968181, 2, [764193559, 13]),
     (7189209150927916963, 2, [1198201525154652827]),
     (1198201525154652827, 2, [9925440053]),
     (64697648813328079, 2, [8575306093]),
     (27123866672153, 2, [72137943277]),
     (1361053664281, 3, [384257, 5]),
     (1146415352941, 2, [41201, 47]),
     (72137943277, 2, [26053, 17]),
     (28015433921, 3, [10099, 2, 2, 2, 2, 2]),
     (9925440053, 2, [60623, 2]),
     (8575306093, 2, [238202947]),
     (4892612117, 2, [2864527]),
     (2090336581, 2, [31643, 2]),
     (764193559, 2, [65551]),
     (238202947, 2, [25111]),
     (2864527, 2, [283, 7]),
     (1062913, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
     (384257, 3, [2, 2, 2, 2, 2, 2, 2, 2, 19]),
     (65551, 2, [5, 5, 19]),
     (60623, 2, [1783]),
     (41201, 3, [103, 2]),
     (31643, 2, [1217]),
     (26053, 2, [167]),
     (25111, 3, [3, 3, 3, 3, 2]),
     (15973, 2, [11, 11, 11]),
     (10099, 2, [3, 3, 3, 11]),
     (8443, 2, [67, 2]),
     (2591, 7, [37, 2]),
     (1783, 2, [3, 3, 3, 3]),
     (1217, 3, [2, 2, 2, 2, 2, 2]),
     (1069, 2, [89]),
     (409, 2, [17, 3]),
     (283, 2, [47]),
     (167, 2, [83]),
     (127, 3, [3, 3, 2]),
     (103, 2, [17]),
     (89, 2, [11]),
     (83, 2, [41]),
     (67, 2, [11]),
     (47, 2, [23]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case27 : Irreducible (P 27 + 1) := by
  apply certify (by decide) 9 (by decide) 6
    (.pair (.pair (.pair (.pair (.atom 5 14) (.atom 11 9)) (.pair (.atom 13 8) (.atom 4795973261 0))) (.pair (.pair (.atom 41 5) (.atom 1093 2)) (.pair (.atom 61 4) (.pair (.atom 757 2) (.atom 7 9))))) (.pair (.pair (.pair (.atom 547 2) (.atom 42521761 0)) (.pair (.atom 6481 1) (.pair (.atom 73 3) (.atom 21523361 0)))) (.pair (.pair (.atom 3851 1) (.pair (.atom 2 22) (.atom 193 2))) (.pair (.pair (.atom 1181 1) (.atom 530713 0)) (.pair (.atom 661 1) (.pair (.atom 37 2) (.atom 29 0)))))))
    [(4795973261, 2, [13, 13, 149, 2, 2]),
     (42521761, 2, [193, 3, 3, 3, 3]),
     (21523361, 6, [193, 2, 2, 2, 2, 2]),
     (530713, 2, [3, 3, 3, 3, 3, 3]),
     (6481, 2, [3, 3, 3, 3]),
     (3851, 2, [5, 5, 7]),
     (1181, 2, [59]),
     (1093, 5, [13, 3]),
     (757, 2, [3, 3, 3, 2]),
     (661, 2, [11, 3]),
     (547, 2, [13, 2]),
     (193, 5, [2, 2, 2, 2]),
     (149, 2, [37]),
     (73, 2, [3, 3]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (29, 2, [7]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case51 : Irreducible (P 51 + 1) := by
  apply certify (by decide) 359 (by decide) 53
    (.pair (.pair (.pair (.pair (.atom 206047258388663343048728772056371503080838191099754527554659531193395892963749700274602865173531701578910841 0) (.atom 16656709681 9)) (.pair (.atom 12518941147477652964014530694675502490250718598301 1) (.atom 59577705183437736791 3))) (.pair (.pair (.atom 112671246731059 4) (.pair (.atom 9330206621473175297929996553582435929372288284639824072131 0) (.atom 8875288563711621631 2))) (.pair (.pair (.atom 465789080608918789342706366278987786251275952043 0) (.atom 2134807103728447 2)) (.pair (.atom 499 16) (.pair (.atom 517553355064878857015342682018722726847440311 0) (.atom 4957 11)))))) (.pair (.pair (.pair (.pair (.atom 75910722518927234856037496146145195279057 0) (.pair (.atom 12410645039634254766617354496436547510923 0) (.atom 42841 7))) (.pair (.atom 2980858088243777644832392916133752833 0) (.pair (.atom 1368802824793637479 1) (.atom 2339405530658353 1)))) (.pair (.pair (.atom 2 96) (.pair (.atom 242729825559563 1) (.atom 3 59))) (.pair (.pair (.atom 24497359972901353454853950977 0) (.atom 43961 5)) (.pair (.atom 8186389 3) (.atom 37 16))))) (.pair (.pair (.pair (.pair (.atom 5618775840823 1) (.atom 4327 6)) (.pair (.atom 4019 6) (.atom 11113 5))) (.pair (.pair (.atom 63713329 2) (.atom 1303 6)) (.pair (.atom 5 30) (.pair (.atom 9781 4) (.atom 449 6))))) (.pair (.pair (.pair (.atom 729569 2) (.pair (.atom 211 6) (.atom 7 18))) (.pair (.pair (.atom 8933 3) (.atom 751 4)) (.pair (.atom 70928313151567 0) (.atom 45362660544571 0)))) (.pair (.pair (.pair (.atom 13 11) (.atom 2029 3)) (.pair (.atom 11146947425069 0) (.atom 15377 2))) (.pair (.pair (.atom 1899661 1) (.atom 100472897341 0)) (.pair (.atom 305597 1) (.atom 5105575297 0))))))))
    [(206047258388663343048728772056371503080838191099754527554659531193395892963749700274602865173531701578910841, 11, [359, 359, 359, 359, 359, 359, 359, 2869983439, 1899661, 187069, 42841, 5839, 631, 499, 2, 2, 2]),
     (9330206621473175297929996553582435929372288284639824072131, 2, [32797805403135639851707059064275979083236447711]),
     (12518941147477652964014530694675502490250718598301, 2, [25619008068967609, 36406796639]),
     (465789080608918789342706366278987786251275952043, 2, [145014287140286956111354893048362615900911]),
     (32797805403135639851707059064275979083236447711, 2, [2017852624857377975397053]),
     (517553355064878857015342682018722726847440311, 2, [105295952315889017801, 223]),
     (145014287140286956111354893048362615900911, 2, [1996616923313877958300356506242084757]),
     (75910722518927234856037496146145195279057, 2, [63713329, 729569, 43961, 179]),
     (12410645039634254766617354496436547510923, 2, [2556399787245396740059280455313]),
     (2980858088243777644832392916133752833, 2, [16926929196361328135677891]),
     (1996616923313877958300356506242084757, 2, [459155774716960112173]),
     (2556399787245396740059280455313, 2, [1205815555311654929]),
     (24497359972901353454853950977, 3, [19252449468823, 43]),
     (16926929196361328135677891, 2, [10434676035593]),
     (2017852624857377975397053, 2, [21469304640970387]),
     (459155774716960112173, 2, [15906880337, 2]),
     (105295952315889017801, 2, [40498443198418853]),
     (59577705183437736791, 2, [704311445601581]),
     (8875288563711621631, 2, [55711586219]),
     (1368802824793637479, 2, [491833, 4931]),
     (1205815555311654929, 2, [666933382362641]),
     (40498443198418853, 2, [15179326536139]),
     (25619008068967609, 2, [9230797637]),
     (21469304640970387, 2, [5225376203]),
     (2339405530658353, 2, [104027507]),
     (2134807103728447, 5, [42841, 499, 3]),
     (704311445601581, 2, [965524423]),
     (666933382362641, 2, [75781, 3023]),
     (242729825559563, 2, [8705491, 2]),
     (112671246731059, 2, [6259513707281]),
     (70928313151567, 2, [23, 23, 241, 79]),
     (45362660544571, 2, [1037809667]),
     (19252449468823, 2, [4238760341]),
     (15179326536139, 2, [24124267]),
     (11146947425069, 2, [569771, 7]),
     (10434676035593, 2, [282769, 47]),
     (6259513707281, 2, [437116879]),
     (5618775840823, 2, [121439, 107]),
     (100472897341, 2, [2311, 571]),
     (55711586219, 2, [203326957]),
     (36406796639, 2, [18203398319]),
     (18203398319, 2, [6737009]),
     (16656709681, 2, [4957, 359]),
     (15906880337, 2, [4057, 191]),
     (9230797637, 2, [22848509]),
     (5225376203, 2, [129707]),
     (5105575297, 2, [4431923]),
     (4238760341, 2, [435191]),
     (2869983439, 2, [68332939]),
     (1037809667, 2, [5037911]),
     (965524423, 2, [13781, 3]),
     (437116879, 11, [967, 3, 3, 3]),
     (203326957, 2, [599, 3, 3, 3]),
     (104027507, 2, [152533]),
     (68332939, 2, [11388823]),
     (63713329, 2, [263, 7, 7]),
     (24124267, 2, [1340237]),
     (22848509, 2, [6469]),
     (11388823, 2, [29, 29, 37]),
     (8705491, 2, [290183]),
     (8186389, 2, [2377, 3]),
     (6737009, 3, [1601, 2]),
     (5037911, 2, [503791]),
     (4431923, 2, [201451]),
     (1899661, 2, [4523]),
     (1340237, 2, [3253]),
     (729569, 2, [3257]),
     (569771, 2, [251, 5]),
     (503791, 2, [2399]),
     (491833, 5, [3, 3, 3, 3, 3, 2, 2]),
     (435191, 2, [6217]),
     (305597, 2, [4021]),
     (290183, 2, [145091]),
     (282769, 13, [137, 2, 2]),
     (201451, 2, [79, 17]),
     (187069, 2, [131, 2, 2]),
     (152533, 2, [223, 2]),
     (145091, 2, [1319]),
     (129707, 2, [64853]),
     (121439, 2, [60719]),
     (75781, 2, [421]),
     (64853, 2, [523]),
     (60719, 2, [4337]),
     (43961, 2, [157, 5]),
     (42841, 3, [17, 3, 3, 5]),
     (15377, 2, [31, 31]),
     (13781, 2, [53, 2, 2]),
     (11113, 2, [463]),
     (9781, 2, [163]),
     (8933, 2, [29, 2, 2]),
     (6469, 2, [7, 7, 3]),
     (6217, 3, [37, 3]),
     (5839, 2, [139]),
     (4957, 2, [59, 3]),
     (4931, 3, [29, 5]),
     (4523, 2, [19, 7]),
     (4337, 2, [271]),
     (4327, 2, [103]),
     (4057, 2, [13, 13]),
     (4021, 2, [67]),
     (4019, 2, [7, 7, 2]),
     (3257, 3, [37, 2]),
     (3253, 2, [271]),
     (3023, 2, [1511]),
     (2399, 2, [109]),
     (2377, 5, [3, 3, 3, 2]),
     (2311, 2, [11, 5]),
     (2029, 2, [13, 13]),
     (1601, 3, [2, 2, 2, 2, 2, 2]),
     (1511, 2, [151]),
     (1319, 2, [659]),
     (1303, 3, [31, 2]),
     (967, 3, [23, 2]),
     (751, 2, [5, 5, 5]),
     (659, 2, [47]),
     (631, 2, [3, 3, 5]),
     (599, 7, [23, 2]),
     (571, 2, [19, 2]),
     (523, 2, [29]),
     (499, 2, [83]),
     (463, 3, [11, 2]),
     (449, 3, [2, 2, 2, 2, 2]),
     (421, 2, [7, 3]),
     (359, 2, [179]),
     (271, 2, [3, 3, 3]),
     (263, 2, [131]),
     (251, 3, [5, 5]),
     (241, 7, [2, 2, 2, 2]),
     (223, 2, [37]),
     (211, 2, [7, 3]),
     (191, 2, [19]),
     (179, 2, [89]),
     (163, 2, [3, 3, 3]),
     (157, 2, [13]),
     (151, 3, [5, 5]),
     (139, 2, [23]),
     (137, 2, [17]),
     (131, 2, [13]),
     (109, 3, [3, 3, 3]),
     (107, 2, [53]),
     (103, 2, [17]),
     (89, 2, [11]),
     (83, 2, [41]),
     (79, 2, [13]),
     (67, 2, [11]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case28 : Irreducible (P 28 + 1) := by
  apply certify (by decide) 267 (by decide) 2
    (.pair (.pair (.pair (.atom 131754288816995373635513592121 1) (.atom 51951626969131 3)) (.pair (.pair (.atom 362299380144733 2) (.atom 2541060761 2)) (.pair (.atom 7129 6) (.atom 67 13)))) (.pair (.pair (.pair (.atom 439 8) (.atom 429188463523 1)) (.pair (.atom 228366035701 1) (.pair (.atom 163 8) (.atom 71023 3)))) (.pair (.pair (.atom 3491 4) (.pair (.atom 263165090932069649 0) (.atom 1871 4))) (.pair (.pair (.atom 15231457119795467 0) (.atom 8771621 1)) (.pair (.atom 2515690129301 0) (.pair (.atom 922637 1) (.atom 1870369 0)))))))
    [(131754288816995373635513592121, 2, [71023, 7129, 5641, 163]),
     (263165090932069649, 2, [1424612143]),
     (15231457119795467, 2, [7529867, 613]),
     (362299380144733, 3, [89, 89, 89, 67]),
     (51951626969131, 5, [128221, 3, 3, 3, 3]),
     (2515690129301, 2, [535253219]),
     (429188463523, 2, [262019819]),
     (228366035701, 2, [47431, 11]),
     (2541060761, 3, [7129, 2, 2, 2]),
     (1424612143, 2, [889271]),
     (535253219, 2, [210233]),
     (262019819, 2, [15271, 2]),
     (8771621, 2, [3067]),
     (7529867, 2, [3764933]),
     (3764933, 2, [6317]),
     (1870369, 2, [19483]),
     (922637, 2, [1613]),
     (889271, 2, [5231]),
     (210233, 2, [2389]),
     (128221, 2, [2137]),
     (71023, 2, [89, 3]),
     (47431, 2, [31, 3, 3]),
     (19483, 2, [191]),
     (15271, 2, [509]),
     (7129, 7, [3, 3, 3, 3, 2]),
     (6317, 2, [1579]),
     (5641, 2, [47, 3]),
     (5231, 2, [523]),
     (3491, 2, [349]),
     (3067, 2, [73]),
     (2389, 2, [199]),
     (2137, 2, [89]),
     (1871, 2, [17, 5]),
     (1613, 3, [31, 2]),
     (1579, 2, [263]),
     (613, 2, [17, 2]),
     (523, 2, [29]),
     (509, 2, [127]),
     (439, 2, [73]),
     (349, 2, [29]),
     (263, 2, [131]),
     (199, 3, [11, 2]),
     (191, 2, [19]),
     (163, 2, [3, 3, 3]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (89, 2, [11]),
     (73, 2, [3, 3]),
     (67, 2, [11]),
     (47, 2, [23]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case29 : Irreducible (P 29 + 1) := by
  apply certify (by decide) 189 (by decide) 3
    (.pair (.pair (.pair (.atom 26594357497 3) (.pair (.atom 35911 8) (.atom 45579639861631 2))) (.pair (.atom 3455246719078048586142085926490516841 0) (.pair (.atom 2664973051071339452893273126752896881 0) (.atom 9792191 4)))) (.pair (.pair (.pair (.atom 37529113 2) (.pair (.atom 35533 3) (.atom 19 13))) (.pair (.atom 794918041 1) (.pair (.atom 724164403 1) (.atom 337 6)))) (.pair (.pair (.pair (.atom 542814871 1) (.atom 475204049 1)) (.pair (.atom 29382827 1) (.atom 4187437 1))) (.pair (.pair (.atom 1723 3) (.atom 1797358824913 0)) (.pair (.atom 53 6) (.pair (.atom 384659973661 0) (.atom 2 22)))))))
    [(3455246719078048586142085926490516841, 2, [95857861512098474549]),
     (2664973051071339452893273126752896881, 2, [307667988497, 37529113]),
     (95857861512098474549, 2, [838849580887]),
     (45579639861631, 2, [35533, 7, 7, 7]),
     (1797358824913, 2, [15873241]),
     (838849580887, 2, [139808263481]),
     (384659973661, 2, [46122299]),
     (307667988497, 3, [42359, 2, 2, 2, 2]),
     (139808263481, 2, [2825551]),
     (26594357497, 5, [109097, 3]),
     (794918041, 2, [946331]),
     (724164403, 2, [223, 79, 2]),
     (542814871, 2, [26261]),
     (475204049, 2, [2700023]),
     (46122299, 2, [120739]),
     (37529113, 2, [23339]),
     (29382827, 2, [22637]),
     (15873241, 2, [251, 17]),
     (9792191, 2, [979219]),
     (4187437, 2, [31723]),
     (2825551, 3, [3, 3, 3, 5, 5, 7]),
     (2700023, 5, [919, 2]),
     (979219, 2, [54401]),
     (946331, 2, [1229]),
     (120739, 2, [20123]),
     (109097, 2, [1049]),
     (54401, 3, [2, 2, 2, 2, 2, 2, 2, 17]),
     (42359, 2, [21179]),
     (35911, 2, [3, 3, 3, 19]),
     (35533, 2, [47, 7]),
     (31723, 2, [311]),
     (26261, 2, [101, 2]),
     (23339, 2, [1667]),
     (22637, 2, [5659]),
     (21179, 2, [10589]),
     (20123, 2, [10061]),
     (10589, 2, [2647]),
     (10061, 2, [503]),
     (5659, 2, [41, 2]),
     (2647, 3, [7, 7, 2]),
     (1723, 2, [41, 2]),
     (1667, 2, [7, 7]),
     (1229, 2, [307]),
     (1049, 2, [131]),
     (919, 7, [3, 3, 3, 2]),
     (503, 2, [251]),
     (337, 10, [2, 2, 2, 2, 3]),
     (311, 2, [31]),
     (307, 2, [17, 2]),
     (251, 3, [5, 5]),
     (223, 2, [37]),
     (131, 2, [13]),
     (101, 2, [5, 5]),
     (79, 2, [13]),
     (53, 2, [13]),
     (47, 2, [23]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case30 : Irreducible (P 30 + 1) := by
  apply certify (by decide) 911 (by decide) 101
    (.pair (.pair (.pair (.atom 81750272028928231 3) (.pair (.atom 830833 9) (.atom 17884211 5))) (.pair (.pair (.atom 4313467040140438381 1) (.atom 326395031838009217946234454430726561 0)) (.pair (.atom 276337 4) (.pair (.atom 399775501 2) (.atom 36931630460343543965657299 0))))) (.pair (.pair (.pair (.pair (.atom 15320106442179963233311 0) (.atom 2 70)) (.pair (.atom 18615352333 1) (.atom 3544237 2))) (.pair (.pair (.atom 19 14) (.atom 2569435318183768777 0)) (.pair (.atom 349 6) (.atom 701 5)))) (.pair (.pair (.pair (.atom 296801 2) (.pair (.atom 16478827 1) (.atom 179248587483079 0))) (.pair (.atom 127 5) (.pair (.atom 815794121341 0) (.atom 472319 1)))) (.pair (.pair (.pair (.atom 41 6) (.atom 3727 2)) (.pair (.atom 2683 2) (.atom 29 6))) (.pair (.pair (.atom 3 20) (.atom 1721 2)) (.pair (.atom 1249 2) (.pair (.atom 33797 1) (.atom 211 1))))))))
    [(326395031838009217946234454430726561, 2, [88291442227, 5898071429]),
     (36931630460343543965657299, 2, [253435016230597]),
     (15320106442179963233311, 2, [17386453985713]),
     (4313467040140438381, 2, [712613233, 2, 2]),
     (2569435318183768777, 2, [33320823194623]),
     (81750272028928231, 2, [7462037027]),
     (253435016230597, 2, [7039861561961]),
     (179248587483079, 2, [546826361]),
     (33320823194623, 3, [4110853, 2]),
     (17386453985713, 2, [19157867]),
     (7039861561961, 2, [115303, 233]),
     (815794121341, 2, [412017233]),
     (88291442227, 2, [1131941567]),
     (18615352333, 2, [1551279361]),
     (7462037027, 2, [76207, 2]),
     (5898071429, 2, [19, 19, 347]),
     (1551279361, 2, [403979]),
     (1131941567, 2, [42089]),
     (712613233, 2, [215161]),
     (546826361, 2, [440989]),
     (412017233, 2, [29633]),
     (399775501, 2, [9871, 2, 2]),
     (19157867, 2, [105263]),
     (17884211, 2, [1861, 5]),
     (16478827, 2, [30181]),
     (4110853, 2, [5113]),
     (3544237, 2, [10939]),
     (830833, 3, [911, 3]),
     (472319, 2, [3067]),
     (440989, 2, [36749]),
     (403979, 2, [10631]),
     (296801, 3, [53, 5, 5]),
     (276337, 2, [101, 3, 3]),
     (215161, 5, [163, 3]),
     (115303, 2, [1747]),
     (105263, 2, [52631]),
     (76207, 2, [977]),
     (52631, 2, [277]),
     (42089, 2, [5261]),
     (36749, 2, [9187]),
     (33797, 2, [71, 2, 2]),
     (30181, 2, [503]),
     (29633, 2, [463]),
     (10939, 2, [1823]),
     (10631, 2, [1063]),
     (9871, 2, [47, 3]),
     (9187, 2, [1531]),
     (5261, 2, [263]),
     (5113, 5, [71, 2]),
     (3727, 2, [3, 3, 3, 3]),
     (3067, 2, [73]),
     (2683, 2, [149]),
     (1861, 2, [31, 3]),
     (1823, 2, [911]),
     (1747, 2, [97]),
     (1721, 2, [43]),
     (1531, 2, [17, 5]),
     (1249, 7, [2, 2, 2, 2, 2, 3]),
     (1063, 2, [59]),
     (977, 2, [61]),
     (911, 3, [13, 5]),
     (701, 2, [5, 5, 2]),
     (503, 2, [251]),
     (463, 3, [11, 2]),
     (349, 2, [29]),
     (347, 2, [173]),
     (277, 2, [23]),
     (263, 2, [131]),
     (251, 3, [5, 5]),
     (233, 2, [29]),
     (211, 2, [7, 3]),
     (173, 2, [43]),
     (163, 2, [3, 3, 3]),
     (149, 2, [37]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (101, 2, [5, 5]),
     (97, 5, [2, 2, 2, 2]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case31 : Irreducible (P 31 + 1) := by
  apply certify (by decide) 1469 (by decide) 2
    (.pair (.pair (.pair (.atom 10056028949877054691 3) (.pair (.atom 1334851871 5) (.atom 528904392643628389 2))) (.pair (.pair (.atom 46941971258139731981332373 1) (.atom 58363 9)) (.pair (.atom 1078981 6) (.atom 8798561904670221421 1)))) (.pair (.pair (.pair (.atom 84611414351 2) (.pair (.atom 7 31) (.atom 21685735932999469159330321 0))) (.pair (.pair (.atom 2379045394595032536335051 0) (.atom 10035051356859607880161 0)) (.pair (.atom 3491 5) (.pair (.atom 468637809183953611633 0) (.atom 2571017 2))))) (.pair (.pair (.pair (.atom 3349727817962949991 0) (.atom 450206611 1)) (.pair (.atom 140006466633660667 0) (.pair (.atom 6312876018277111 0) (.atom 37 9)))) (.pair (.pair (.pair (.atom 5813263 1) (.atom 5 17)) (.pair (.atom 1350317 1) (.atom 229 4))) (.pair (.pair (.atom 184417 1) (.atom 173741 1)) (.pair (.atom 3 20) (.pair (.atom 2017 2) (.atom 162649 0))))))))
    [(46941971258139731981332373, 2, [19549956061, 21493]),
     (21685735932999469159330321, 11, [113, 113, 449, 367, 13, 13, 2, 2, 2, 2]),
     (2379045394595032536335051, 2, [675759581484436391]),
     (10035051356859607880161, 2, [32215120775297]),
     (468637809183953611633, 2, [16364443, 1787]),
     (10056028949877054691, 2, [58363, 229, 113, 5]),
     (8798561904670221421, 2, [1151520635831]),
     (3349727817962949991, 2, [14882839, 229]),
     (675759581484436391, 13, [534317969, 2]),
     (528904392643628389, 2, [4897262894848411]),
     (140006466633660667, 2, [94471300022713]),
     (6312876018277111, 2, [18728669, 5]),
     (4897262894848411, 2, [7827271, 569]),
     (94471300022713, 2, [30789179]),
     (32215120775297, 2, [3330739, 19]),
     (1151520635831, 2, [398450047]),
     (84611414351, 2, [358447]),
     (19549956061, 2, [108610867]),
     (1334851871, 2, [12135017]),
     (534317969, 2, [1439, 23]),
     (450206611, 2, [306263]),
     (398450047, 2, [3906373]),
     (108610867, 2, [1087, 13]),
     (30789179, 3, [2251, 7]),
     (18728669, 2, [2137, 2, 2]),
     (16364443, 2, [2727407]),
     (14882839, 3, [2503, 2]),
     (12135017, 2, [36997]),
     (7827271, 2, [23719]),
     (5813263, 3, [13, 13, 13, 2]),
     (3906373, 2, [10501]),
     (3330739, 2, [9739]),
     (2727407, 2, [123973]),
     (2571017, 2, [1481, 7]),
     (1350317, 2, [30689]),
     (1078981, 2, [367, 3]),
     (358447, 2, [5431]),
     (306263, 2, [13921]),
     (184417, 2, [113, 17]),
     (173741, 2, [73, 7]),
     (162649, 13, [251, 2]),
     (123973, 2, [10331]),
     (58363, 2, [137, 2]),
     (36997, 2, [3083]),
     (30689, 2, [137, 7]),
     (23719, 2, [67, 3]),
     (21493, 2, [199]),
     (13921, 7, [2, 2, 2, 2, 2, 5]),
     (10501, 2, [5, 5, 5]),
     (10331, 2, [1033]),
     (9739, 2, [541]),
     (5431, 2, [181]),
     (3491, 2, [349]),
     (3083, 2, [67]),
     (2503, 2, [139]),
     (2251, 2, [5, 5, 5]),
     (2137, 2, [89]),
     (2017, 5, [2, 2, 2, 2, 2, 7]),
     (1787, 2, [47]),
     (1481, 2, [37, 5]),
     (1439, 2, [719]),
     (1087, 2, [181]),
     (1033, 2, [43]),
     (719, 2, [359]),
     (569, 2, [71]),
     (541, 2, [3, 3, 3]),
     (449, 3, [2, 2, 2, 2, 2]),
     (367, 2, [61]),
     (359, 2, [179]),
     (349, 2, [29]),
     (251, 3, [5, 5]),
     (229, 2, [19]),
     (199, 3, [11, 2]),
     (181, 2, [3, 3, 2]),
     (179, 2, [89]),
     (139, 2, [23]),
     (137, 2, [17]),
     (113, 3, [2, 2, 2, 2]),
     (89, 2, [11]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (47, 2, [23]),
     (43, 2, [7]),
     (37, 2, [3, 3]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case32 : Irreducible (P 32 + 1) := by
  apply certify (by decide) 761 (by decide) 2
    (.pair (.pair (.pair (.atom 67164484721 5) (.pair (.atom 579883 9) (.atom 28059705349957 3))) (.pair (.pair (.atom 7326960021331421245780688918671128651290230057346923 0) (.atom 85588879273404672331141 1)) (.pair (.atom 167690566321 3) (.atom 3664337015205264482921 1)))) (.pair (.pair (.pair (.atom 1167587076677288843798275169265879434977 0) (.atom 17033 7)) (.pair (.atom 190820680669 2) (.pair (.atom 127 15) (.atom 1188641639618341 1)))) (.pair (.pair (.atom 585561032014417 1) (.pair (.atom 75983737125782777367193579541 0) (.atom 112480504131224654502241 0))) (.pair (.pair (.atom 27541 4) (.pair (.atom 1017847 2) (.atom 228336109 1))) (.pair (.pair (.atom 1749786094373671 0) (.atom 1021879 1)) (.pair (.atom 6911 2) (.atom 5 6)))))))
    [(7326960021331421245780688918671128651290230057346923, 2, [761, 761, 761, 761, 761, 761, 761, 761, 761, 2]),
     (1167587076677288843798275169265879434977, 5, [3403818014011071179, 2, 2, 2, 2]),
     (75983737125782777367193579541, 2, [2852322877067391107]),
     (112480504131224654502241, 2, [761, 761, 761, 761]),
     (85588879273404672331141, 2, [126613, 37039, 131]),
     (3664337015205264482921, 2, [1287516649, 53]),
     (3403818014011071179, 2, [1701909007005535589]),
     (2852322877067391107, 2, [1426161438533695553]),
     (1701909007005535589, 2, [32729019365491069]),
     (1426161438533695553, 2, [6829228463711]),
     (32729019365491069, 2, [8424015667]),
     (1749786094373671, 2, [398113, 397037]),
     (1188641639618341, 2, [147831071]),
     (585561032014417, 2, [12199188166967]),
     (28059705349957, 2, [8807, 769]),
     (12199188166967, 2, [29469343]),
     (6829228463711, 2, [624815047]),
     (190820680669, 2, [170986273]),
     (167690566321, 2, [17033, 127]),
     (67164484721, 5, [65657, 5]),
     (8424015667, 2, [155087]),
     (1287516649, 2, [4876957]),
     (624815047, 2, [4597, 3, 3]),
     (228336109, 2, [19009]),
     (170986273, 2, [6163, 3]),
     (147831071, 11, [6521, 2]),
     (29469343, 2, [36929]),
     (4876957, 2, [6451]),
     (1021879, 2, [397, 3]),
     (1017847, 2, [103, 61]),
     (579883, 2, [761, 2]),
     (398113, 5, [2, 2, 2, 2, 2, 29]),
     (397037, 2, [99259]),
     (155087, 2, [77543]),
     (126613, 2, [3517]),
     (99259, 2, [233, 2]),
     (77543, 2, [283]),
     (65657, 2, [283]),
     (37039, 2, [6173]),
     (36929, 2, [577]),
     (27541, 7, [3, 3, 3, 3, 2, 2]),
     (19009, 17, [2, 2, 2, 2, 2, 2, 11]),
     (17033, 2, [2129]),
     (8807, 2, [37, 7]),
     (6911, 2, [691]),
     (6521, 2, [163]),
     (6451, 2, [43, 2]),
     (6173, 2, [1543]),
     (6163, 2, [79]),
     (4597, 2, [383]),
     (3517, 2, [293]),
     (2129, 2, [19, 7]),
     (1543, 2, [257]),
     (769, 7, [2, 2, 2, 2, 2]),
     (761, 2, [19, 5]),
     (691, 2, [23, 2]),
     (577, 5, [2, 2, 2, 2, 2]),
     (397, 2, [11, 2]),
     (383, 2, [191]),
     (293, 2, [73]),
     (283, 2, [47]),
     (257, 3, [2, 2, 2, 2, 2]),
     (233, 2, [29]),
     (191, 2, [19]),
     (163, 2, [3, 3, 3]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (103, 2, [17]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (61, 2, [5, 3]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (37, 2, [3, 3]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case33 : Irreducible (P 33 + 1) := by
  apply certify (by decide) 971 (by decide) 83
    (.pair (.pair (.pair (.pair (.atom 303231244032490217649645940267 1) (.atom 589377610909740901536999454653184878294950970431525989 0)) (.pair (.atom 3 85) (.atom 9972535721 3))) (.pair (.pair (.atom 837275425151630011 1) (.pair (.atom 620351 5) (.atom 156556142592362017 1))) (.pair (.atom 919 10) (.pair (.atom 1284883544686591 1) (.atom 3160265461 2))))) (.pair (.pair (.pair (.pair (.atom 1198118541497408572010671423 0) (.atom 2393 7)) (.pair (.atom 569670589 2) (.atom 1184947 3))) (.pair (.pair (.atom 44851 4) (.atom 103916253073769550601067 0)) (.pair (.atom 79 10) (.atom 2371 5)))) (.pair (.pair (.pair (.atom 74353 3) (.pair (.atom 16255641929982679979 0) (.atom 2239164253 1))) (.pair (.atom 197 7) (.pair (.atom 199819 2) (.atom 4817 3)))) (.pair (.pair (.pair (.atom 2 46) (.atom 31482884920321 0)) (.pair (.atom 2319019 1) (.atom 11 11))) (.pair (.pair (.atom 13 10) (.atom 324901 1)) (.pair (.atom 18738311821 0) (.pair (.atom 881 2) (.atom 75083 0))))))))
    [(589377610909740901536999454653184878294950970431525989, 11, [42727609, 199819, 44851, 3, 3, 3, 3, 3, 3, 3, 971, 919, 2]),
     (303231244032490217649645940267, 2, [3887580051698592533969819747]),
     (3887580051698592533969819747, 2, [1943790025849296266984909873]),
     (1943790025849296266984909873, 2, [121486876615581016686556867]),
     (1198118541497408572010671423, 2, [954709751, 2488469]),
     (121486876615581016686556867, 2, [44728694728038379]),
     (103916253073769550601067, 2, [81767549791536809]),
     (16255641929982679979, 2, [21559206803690557]),
     (837275425151630011, 2, [44851, 971, 79]),
     (156556142592362017, 2, [71547803, 7]),
     (81767549791536809, 2, [17962994242429]),
     (44728694728038379, 2, [149153, 2131]),
     (21559206803690557, 2, [199422862357]),
     (1284883544686591, 2, [10580683, 5]),
     (31482884920321, 3, [3774709, 5]),
     (17962994242429, 5, [1571587, 3]),
     (199422862357, 5, [181729, 3]),
     (18738311821, 2, [50543, 3]),
     (9972535721, 2, [35616199]),
     (3160265461, 2, [1019, 127]),
     (2239164253, 2, [197, 163, 2]),
     (954709751, 2, [3818839]),
     (569670589, 2, [15824183]),
     (71547803, 2, [8059, 2]),
     (42727609, 2, [367, 3, 3, 3]),
     (35616199, 2, [66697]),
     (15824183, 2, [719281]),
     (10580683, 2, [13259]),
     (3818839, 2, [636473]),
     (3774709, 2, [4993]),
     (2488469, 2, [239, 19]),
     (2319019, 2, [2287]),
     (1571587, 2, [5573]),
     (1184947, 2, [317, 7]),
     (719281, 2, [3, 3, 3, 3, 3, 5]),
     (636473, 2, [79559]),
     (620351, 7, [653, 2]),
     (324901, 6, [19, 19, 2]),
     (199819, 2, [653]),
     (181729, 2, [631]),
     (149153, 3, [79, 2, 2, 2]),
     (79559, 2, [39779]),
     (75083, 2, [173, 2]),
     (74353, 2, [1549]),
     (66697, 2, [397]),
     (50543, 2, [683]),
     (44851, 5, [5, 5, 13]),
     (39779, 2, [19889]),
     (19889, 2, [113, 11]),
     (13259, 2, [947]),
     (8059, 2, [79, 2]),
     (5573, 2, [199]),
     (4993, 5, [2, 2, 2, 2, 2, 2, 2]),
     (4817, 2, [43, 7]),
     (2393, 3, [23, 2, 2]),
     (2371, 2, [79]),
     (2287, 2, [127]),
     (2131, 2, [71]),
     (1549, 2, [43]),
     (1019, 2, [509]),
     (971, 2, [97]),
     (947, 2, [43]),
     (919, 7, [3, 3, 3, 2]),
     (881, 3, [2, 2, 2, 2, 5]),
     (683, 3, [31]),
     (653, 2, [163]),
     (631, 2, [3, 3, 5]),
     (509, 2, [127]),
     (397, 2, [11, 2]),
     (367, 2, [61]),
     (317, 2, [79]),
     (239, 2, [17]),
     (199, 3, [11, 2]),
     (197, 2, [7, 7]),
     (173, 2, [43]),
     (163, 2, [3, 3, 3]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (97, 5, [2, 2, 2, 2]),
     (79, 2, [13]),
     (71, 7, [7, 2]),
     (61, 2, [5, 3]),
     (43, 2, [7]),
     (31, 3, [5, 2]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case34 : Irreducible (P 34 + 1) := by
  apply certify (by decide) 45 (by decide) 2
    (.pair (.pair (.pair (.atom 188879518520424412857091 1) (.pair (.atom 35571508524949 2) (.atom 17275090853111702402424313337526889 0))) (.pair (.pair (.atom 585578449280908796570517800071 0) (.atom 572565594852444913327371093751 0)) (.pair (.atom 4124569 3) (.atom 1013 7)))) (.pair (.pair (.pair (.atom 671424996836004868036471 0) (.atom 494562511489 1)) (.pair (.atom 23 16) (.pair (.atom 109 10) (.atom 2851 5)))) (.pair (.pair (.atom 1471 5) (.pair (.atom 1436796791 1) (.atom 829639 2))) (.pair (.pair (.atom 374665201 1) (.atom 188912767 1)) (.pair (.atom 9428928689731043 0) (.atom 497170117203343 0))))))
    [(17275090853111702402424313337526889, 2, [732280095562228025711366137]),
     (585578449280908796570517800071, 2, [1136089, 829639, 7309]),
     (572565594852444913327371093751, 6, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2]),
     (732280095562228025711366137, 2, [30511670648426167737973589]),
     (30511670648426167737973589, 2, [43011852780361]),
     (671424996836004868036471, 2, [831367496867]),
     (188879518520424412857091, 2, [2216235319937]),
     (9428928689731043, 2, [280405896917]),
     (497170117203343, 2, [7532880563687]),
     (43011852780361, 2, [21084241559]),
     (35571508524949, 2, [269481125189]),
     (7532880563687, 2, [3396249127]),
     (2216235319937, 3, [42437, 2, 2, 2, 2, 2, 2]),
     (831367496867, 2, [4903, 197]),
     (494562511489, 11, [137849, 2, 2, 2]),
     (280405896917, 2, [154747, 2, 2]),
     (269481125189, 2, [1839763]),
     (21084241559, 2, [10542120779]),
     (10542120779, 2, [2017, 7, 7, 7]),
     (3396249127, 2, [87881]),
     (1436796791, 2, [4003, 11]),
     (374665201, 2, [73, 47, 7]),
     (188912767, 2, [4497923]),
     (4497923, 2, [15727]),
     (4124569, 2, [24551]),
     (1839763, 2, [571, 3]),
     (1136089, 7, [509, 2, 2]),
     (829639, 2, [46091]),
     (154747, 2, [8597]),
     (137849, 2, [17231]),
     (87881, 2, [13, 13, 13]),
     (46091, 2, [419]),
     (42437, 2, [103, 103]),
     (24551, 2, [491]),
     (17231, 2, [1723]),
     (15727, 2, [2621]),
     (8597, 2, [307]),
     (7309, 2, [29, 2, 2]),
     (4903, 3, [43, 2]),
     (4003, 2, [29, 3]),
     (2851, 2, [5, 5, 3]),
     (2621, 2, [131]),
     (2017, 5, [2, 2, 2, 2, 2, 7]),
     (1723, 2, [41, 2]),
     (1471, 2, [7, 7]),
     (1013, 2, [23, 2]),
     (571, 2, [19, 2]),
     (509, 2, [127]),
     (491, 2, [7, 7]),
     (419, 2, [19, 2]),
     (307, 2, [17, 2]),
     (197, 2, [7, 7]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (109, 3, [3, 3, 3]),
     (103, 2, [17]),
     (73, 2, [3, 3]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case35 : Irreducible (P 35 + 1) := by
  apply certify (by decide) 675 (by decide) 2
    (.pair (.pair (.pair (.atom 18900194891 6) (.pair (.atom 59839175154347 4) (.atom 7325928795768264500915277183887 1))) (.pair (.pair (.atom 13 34) (.pair (.atom 6111727530450718607 1) (.atom 2521 10))) (.pair (.atom 8933083615401513641634433582546201 0) (.pair (.atom 94445161564392451 1) (.atom 9703312211192881 1))))) (.pair (.pair (.pair (.atom 76239809933558349578550992077057 0) (.pair (.atom 29488787857 2) (.atom 11211232847 2))) (.pair (.pair (.atom 653394786444244835548581069191 0) (.atom 8512841 3)) (.pair (.atom 1173850954400551761244400647 0) (.atom 372758379622135333523009377 0)))) (.pair (.pair (.pair (.atom 181 10) (.atom 1671072704188375433047471 0)) (.pair (.atom 852215586721 1) (.pair (.atom 49322087 2) (.atom 154596265559 1)))) (.pair (.pair (.atom 557 7) (.atom 409 7)) (.pair (.atom 7242481 2) (.pair (.atom 2263801 2) (.pair (.atom 278376361 1) (.atom 3221 0))))))))
    [(8933083615401513641634433582546201, 2, [1419168810001, 6426793]),
     (76239809933558349578550992077057, 2, [117953297389423, 137]),
     (7325928795768264500915277183887, 2, [740914184534962453]),
     (653394786444244835548581069191, 2, [1055080513093986019811]),
     (1173850954400551761244400647, 2, [5120287717, 7949]),
     (372758379622135333523009377, 5, [1610656729247, 2, 2, 2, 2]),
     (1671072704188375433047471, 2, [29472433789, 109]),
     (1055080513093986019811, 2, [51694292655266341]),
     (6111727530450718607, 2, [7884144629]),
     (740914184534962453, 2, [576007768481]),
     (94445161564392451, 2, [2521, 631, 337]),
     (51694292655266341, 2, [9704243, 67]),
     (9703312211192881, 2, [63995447, 3]),
     (117953297389423, 2, [136414867]),
     (59839175154347, 2, [4274226796739]),
     (4274226796739, 2, [73693565461]),
     (1610656729247, 2, [4967, 1367]),
     (1419168810001, 3, [892559, 3]),
     (852215586721, 2, [1775449139]),
     (576007768481, 2, [28346839]),
     (154596265559, 2, [2087, 547]),
     (73693565461, 2, [409408697]),
     (29488787857, 2, [37159, 11]),
     (29472433789, 2, [350862307]),
     (18900194891, 2, [1693, 97]),
     (11211232847, 2, [509601493]),
     (7884144629, 2, [1971036157]),
     (5120287717, 2, [426690643]),
     (1971036157, 2, [5663897]),
     (1775449139, 2, [5446163]),
     (509601493, 2, [14155597]),
     (426690643, 2, [62327]),
     (409408697, 2, [51176087]),
     (350862307, 2, [32797]),
     (278376361, 2, [349, 17, 17]),
     (136414867, 2, [3247973]),
     (63995447, 2, [10399]),
     (51176087, 2, [115783]),
     (49322087, 2, [27011]),
     (28346839, 2, [6857]),
     (14155597, 2, [149, 29]),
     (9704243, 2, [6277]),
     (8512841, 2, [30403]),
     (7242481, 2, [479, 7]),
     (6426793, 2, [89261]),
     (5663897, 2, [101141]),
     (5446163, 2, [419, 67]),
     (3247973, 2, [8923]),
     (2263801, 13, [7, 7, 7, 2, 2, 2]),
     (892559, 2, [446279]),
     (446279, 2, [251, 7]),
     (115783, 2, [839]),
     (101141, 2, [389]),
     (89261, 2, [4463]),
     (62327, 2, [2833]),
     (37159, 2, [563]),
     (32797, 2, [911]),
     (30403, 2, [563]),
     (27011, 2, [73, 5]),
     (10399, 2, [1733]),
     (8923, 2, [1487]),
     (7949, 2, [1987]),
     (6857, 2, [857]),
     (6277, 2, [523]),
     (4967, 2, [191]),
     (4463, 2, [97]),
     (3221, 2, [23, 2, 2]),
     (2833, 2, [59]),
     (2521, 2, [3, 3, 7]),
     (2087, 2, [149]),
     (1987, 2, [331]),
     (1733, 2, [433]),
     (1693, 2, [47]),
     (1487, 2, [743]),
     (1367, 2, [683]),
     (911, 3, [13, 5]),
     (857, 2, [107]),
     (839, 2, [419]),
     (743, 2, [53]),
     (683, 3, [31]),
     (631, 2, [3, 3, 5]),
     (563, 2, [281]),
     (557, 2, [139]),
     (547, 2, [13, 2]),
     (523, 2, [29]),
     (479, 2, [239]),
     (433, 3, [3, 3, 3]),
     (419, 2, [19, 2]),
     (409, 2, [17, 3]),
     (389, 2, [97]),
     (349, 2, [29]),
     (337, 10, [2, 2, 2, 2, 3]),
     (331, 3, [11, 2]),
     (281, 3, [2, 2, 2, 5]),
     (251, 3, [5, 5]),
     (239, 2, [17]),
     (191, 2, [19]),
     (181, 2, [3, 3, 2]),
     (149, 2, [37]),
     (139, 2, [23]),
     (137, 2, [17]),
     (109, 3, [3, 3, 3]),
     (107, 2, [53]),
     (97, 5, [2, 2, 2, 2]),
     (73, 2, [3, 3]),
     (67, 2, [11]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case36 : Irreducible (P 36 + 1) := by
  apply certify (by decide) 3355 (by decide) 5
    (.pair (.pair (.pair (.pair (.atom 126735874023881 6) (.atom 49191109186539832289 4)) (.pair (.atom 25671016891747 3) (.atom 28219 11))) (.pair (.pair (.atom 252304631211650154536726016655043748904002757487592901 0) (.pair (.atom 839 17) (.atom 27772489873 3))) (.pair (.atom 38543701824717325723 1) (.pair (.atom 11057 8) (.atom 1166905374020054657 1))))) (.pair (.pair (.pair (.pair (.atom 74521 5) (.atom 3918825101 2)) (.pair (.atom 159701744906101 1) (.pair (.atom 76100440102814564879094571 0) (.atom 273882001 2)))) (.pair (.pair (.atom 509 8) (.pair (.atom 15447588795579483834817 0) (.atom 5676795721 1))) (.pair (.pair (.atom 8371806213767333101 0) (.atom 1364755603 1)) (.pair (.atom 35407 3) (.atom 544501 2))))) (.pair (.pair (.pair (.pair (.atom 2 51) (.atom 19 11)) (.pair (.atom 32321 2) (.pair (.atom 2281 3) (.atom 4062631 1)))) (.pair (.pair (.atom 151 5) (.atom 2308573 1)) (.pair (.atom 6337 2) (.pair (.atom 384473 1) (.atom 7 12))))) (.pair (.pair (.pair (.atom 523 3) (.pair (.atom 3169 2) (.atom 280533007 0))) (.pair (.pair (.atom 3 16) (.atom 8929 1)) (.pair (.atom 31332073 0) (.pair (.atom 29 4) (.atom 9438731 0))))) (.pair (.pair (.pair (.atom 2297 1) (.pair (.atom 4554481 0) (.atom 4512961 0))) (.pair (.atom 1746337 0) (.pair (.atom 1627501 0) (.atom 1039153 0)))) (.pair (.pair (.atom 831881 0) (.pair (.atom 73 2) (.atom 571 1))) (.pair (.pair (.atom 251263 0) (.atom 409 1)) (.pair (.atom 401 1) (.atom 23 0)))))))))
    [(252304631211650154536726016655043748904002757487592901, 2, [4413646177601805358013983015076603002082581]),
     (4413646177601805358013983015076603002082581, 2, [13747479521255672164279]),
     (76100440102814564879094571, 2, [123040834790234399]),
     (15447588795579483834817, 2, [11493741663377592139]),
     (13747479521255672164279, 2, [25858475831, 19]),
     (49191109186539832289, 2, [213000161019727]),
     (38543701824717325723, 2, [915010910581]),
     (11493741663377592139, 2, [1693743245413733]),
     (8371806213767333101, 2, [11016553523]),
     (1166905374020054657, 3, [39784061, 2, 2, 2, 2, 2]),
     (123040834790234399, 2, [18384262973]),
     (1693743245413733, 2, [13100139571]),
     (213000161019727, 2, [31611778127]),
     (159701744906101, 3, [864121, 5, 5]),
     (126735874023881, 2, [11057, 839, 5]),
     (25671016891747, 2, [773719, 233]),
     (915010910581, 2, [3196433]),
     (31611778127, 2, [5474849]),
     (27772489873, 2, [7013, 3, 3, 3]),
     (25858475831, 2, [867443]),
     (18384262973, 2, [53959, 2, 2]),
     (13100139571, 2, [2269, 1447]),
     (11016553523, 2, [268343]),
     (5676795721, 2, [3301, 281]),
     (3918825101, 2, [1433, 41, 2]),
     (1364755603, 2, [27329, 2]),
     (280533007, 3, [1367, 13]),
     (273882001, 2, [6521, 3]),
     (39784061, 2, [1989203]),
     (31332073, 5, [1831, 2, 2]),
     (9438731, 2, [134839]),
     (5474849, 2, [5519]),
     (4554481, 2, [2711]),
     (4512961, 2, [1567, 5]),
     (4062631, 2, [947, 3]),
     (3196433, 2, [199777]),
     (2308573, 2, [9161]),
     (1989203, 2, [2297]),
     (1746337, 2, [18191]),
     (1627501, 3, [5, 5, 5, 5, 3]),
     (1039153, 2, [21649]),
     (867443, 2, [823, 2]),
     (864121, 2, [379, 3]),
     (831881, 2, [2971]),
     (773719, 3, [617, 2]),
     (544501, 2, [5, 5, 5, 3, 3]),
     (384473, 3, [257, 2, 2]),
     (268343, 2, [134171]),
     (251263, 2, [3, 3, 3, 3, 3, 11]),
     (199777, 2, [2081]),
     (134839, 3, [227, 2]),
     (134171, 2, [13417]),
     (74521, 3, [3, 3, 3, 3, 5]),
     (53959, 2, [23, 23]),
     (35407, 2, [281]),
     (32321, 2, [101, 5]),
     (28219, 2, [4703]),
     (27329, 3, [2, 2, 2, 2, 2, 2, 7]),
     (21649, 2, [41, 11]),
     (18191, 29, [107, 2]),
     (13417, 2, [43, 3]),
     (11057, 2, [691]),
     (9161, 2, [229]),
     (8929, 11, [2, 2, 2, 2, 2, 3]),
     (7013, 2, [1753]),
     (6521, 2, [163]),
     (6337, 10, [2, 2, 2, 2, 2, 2, 3]),
     (5519, 2, [89]),
     (4703, 2, [2351]),
     (3301, 3, [5, 5, 3]),
     (3169, 7, [2, 2, 2, 2, 2, 3]),
     (2971, 5, [3, 3, 3, 5]),
     (2711, 2, [271]),
     (2351, 13, [47, 2]),
     (2297, 2, [41, 7]),
     (2281, 3, [19, 3]),
     (2269, 2, [3, 3, 3, 3]),
     (2081, 3, [2, 2, 2, 2, 2, 5]),
     (1831, 2, [61]),
     (1753, 2, [73]),
     (1567, 3, [29, 2]),
     (1447, 2, [241]),
     (1433, 2, [179]),
     (1367, 2, [683]),
     (947, 2, [43]),
     (839, 2, [419]),
     (823, 2, [137]),
     (691, 2, [23, 2]),
     (683, 3, [31]),
     (617, 2, [11, 7]),
     (571, 2, [19, 2]),
     (523, 2, [29]),
     (509, 2, [127]),
     (419, 2, [19, 2]),
     (409, 2, [17, 3]),
     (401, 2, [5, 5]),
     (379, 2, [3, 3, 3]),
     (281, 3, [2, 2, 2, 5]),
     (271, 2, [3, 3, 3]),
     (257, 3, [2, 2, 2, 2, 2]),
     (241, 7, [2, 2, 2, 2]),
     (233, 2, [29]),
     (229, 2, [19]),
     (227, 2, [113]),
     (179, 2, [89]),
     (163, 2, [3, 3, 3]),
     (151, 3, [5, 5]),
     (137, 2, [17]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (107, 2, [53]),
     (101, 2, [5, 5]),
     (89, 2, [11]),
     (73, 2, [3, 3]),
     (61, 2, [5, 3]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case37 : Irreducible (P 37 + 1) := by
  apply certify (by decide) 537 (by decide) 3
    (.pair (.pair (.pair (.pair (.atom 7573802111 6) (.atom 288907 11)) (.pair (.atom 434140199550491908490875422643 1) (.atom 269 17))) (.pair (.pair (.atom 41578340081 3) (.pair (.atom 214237087 4) (.atom 28837 8))) (.pair (.atom 5101580089 3) (.pair (.atom 1990374811714595439773255353 0) (.atom 4023437665771 1))))) (.pair (.pair (.pair (.pair (.atom 60649 4) (.pair (.atom 247393 3) (.atom 3163 5))) (.pair (.atom 13693088070640209961 0) (.pair (.atom 3597149161 1) (.atom 850504866530651011 0)))) (.pair (.pair (.atom 43 9) (.pair (.atom 55765067 1) (.atom 55338301 1))) (.pair (.pair (.atom 101221 2) (.atom 92951 2)) (.pair (.atom 80141 2) (.atom 6666337 1))))) (.pair (.pair (.pair (.pair (.atom 25261 2) (.atom 13529063117671 0)) (.pair (.atom 4243441255441 0) (.pair (.atom 7537 2) (.atom 499283 1)))) (.pair (.pair (.atom 140897 1) (.pair (.atom 2 33) (.atom 88177 1))) (.pair (.atom 5213163073 0) (.pair (.atom 43261681 0) (.atom 11 6))))) (.pair (.pair (.pair (.pair (.atom 15599179 0) (.atom 5 9)) (.pair (.atom 3011 1) (.atom 8394691 0))) (.pair (.pair (.atom 199 2) (.atom 13 5)) (.pair (.atom 3403073 0) (.atom 1327 1)))) (.pair (.pair (.pair (.atom 109 2) (.atom 771217 0)) (.pair (.atom 19 3) (.pair (.atom 124001 0) (.atom 7 5)))) (.pair (.pair (.atom 106721 0) (.pair (.atom 41 2) (.atom 113 1))) (.pair (.pair (.atom 23 2) (.atom 4441 0)) (.pair (.atom 3221 0) (.pair (.atom 2521 0) (.atom 29 0))))))))))
    [(434140199550491908490875422643, 2, [982027660717707463]),
     (1990374811714595439773255353, 2, [7573802111, 25261]),
     (13693088070640209961, 2, [5683005491077]),
     (982027660717707463, 2, [99738742709497]),
     (850504866530651011, 2, [111689009, 3, 3]),
     (99738742709497, 2, [118529, 113]),
     (13529063117671, 2, [2491540169]),
     (5683005491077, 2, [3571441]),
     (4243441255441, 2, [17681005231]),
     (4023437665771, 2, [44704862953]),
     (44704862953, 2, [1704211]),
     (41578340081, 3, [28837, 2, 2, 2]),
     (17681005231, 2, [3559, 41]),
     (7573802111, 3, [18379, 5]),
     (5213163073, 5, [1279, 2, 2, 2, 2, 2, 2]),
     (5101580089, 2, [6441389]),
     (3597149161, 2, [47809, 5]),
     (2491540169, 2, [23957117]),
     (214237087, 2, [36697]),
     (111689009, 3, [3719, 2, 2]),
     (55765067, 2, [5449, 2]),
     (55338301, 2, [61487]),
     (43261681, 2, [2341, 3]),
     (23957117, 2, [9257]),
     (15599179, 2, [123803]),
     (8394691, 2, [279823]),
     (6666337, 2, [293, 3, 3]),
     (6441389, 2, [1610347]),
     (3571441, 3, [647, 3]),
     (3403073, 2, [53173]),
     (1704211, 2, [56807]),
     (1610347, 2, [4549]),
     (771217, 2, [16067]),
     (499283, 2, [1877]),
     (288907, 2, [269, 2]),
     (279823, 3, [313, 2]),
     (247393, 2, [859]),
     (140897, 2, [37, 17]),
     (124001, 2, [5, 5, 5, 31]),
     (123803, 2, [239, 2]),
     (118529, 2, [463]),
     (106721, 3, [2, 2, 2, 2, 2, 23]),
     (101221, 2, [241, 3]),
     (92951, 11, [13, 13, 2]),
     (88177, 2, [167, 3]),
     (80141, 2, [4007]),
     (61487, 2, [433]),
     (60649, 2, [19, 19]),
     (56807, 2, [28403]),
     (53173, 2, [211, 2]),
     (47809, 2, [83, 3]),
     (36697, 3, [139, 3]),
     (28837, 2, [89, 2]),
     (28403, 2, [1291]),
     (25261, 2, [421]),
     (18379, 2, [1021]),
     (16067, 2, [277]),
     (9257, 3, [89, 2]),
     (7537, 2, [157]),
     (5449, 2, [227]),
     (4549, 2, [379]),
     (4441, 2, [37, 3]),
     (4007, 2, [2003]),
     (3719, 2, [13, 13]),
     (3559, 2, [593]),
     (3221, 2, [23, 2, 2]),
     (3163, 2, [31, 2]),
     (3011, 2, [43, 2]),
     (2521, 2, [3, 3, 7]),
     (2341, 2, [13, 2, 2]),
     (2003, 3, [13, 7]),
     (1877, 2, [67]),
     (1327, 3, [17, 3]),
     (1291, 2, [43]),
     (1279, 2, [71]),
     (1021, 5, [17, 3]),
     (859, 2, [13, 3]),
     (647, 5, [19, 2]),
     (593, 2, [37]),
     (463, 3, [11, 2]),
     (433, 3, [3, 3, 3]),
     (421, 2, [7, 3]),
     (379, 2, [3, 3, 3]),
     (313, 2, [13, 3]),
     (293, 2, [73]),
     (277, 2, [23]),
     (269, 2, [67]),
     (241, 7, [2, 2, 2, 2]),
     (239, 2, [17]),
     (227, 2, [113]),
     (211, 2, [7, 3]),
     (199, 3, [11, 2]),
     (167, 2, [83]),
     (157, 2, [13]),
     (139, 2, [23]),
     (113, 3, [2, 2, 2, 2]),
     (109, 3, [3, 3, 3]),
     (89, 2, [11]),
     (83, 2, [41]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case38 : Irreducible (P 38 + 1) := by
  apply certify (by decide) 381 (by decide) 6
    (.pair (.pair (.pair (.pair (.atom 3066840805741987 4) (.atom 536972158860628609463065905543781 1)) (.pair (.atom 145543 11) (.atom 191 18))) (.pair (.pair (.atom 56699935309 3) (.atom 292027171690074158528861182306375330607549 0)) (.pair (.pair (.atom 8046969134821 2) (.atom 3058791299501941 1)) (.pair (.atom 8111 6) (.atom 11497118532038626095292531 0))))) (.pair (.pair (.pair (.pair (.atom 401 8) (.atom 159520641451 1)) (.pair (.atom 21650971 2) (.pair (.atom 301913 3) (.atom 1061 6)))) (.pair (.pair (.atom 181 8) (.pair (.atom 3597673 2) (.atom 5272891079 1))) (.pair (.atom 491 6) (.pair (.atom 34897 3) (.atom 309032897 1))))) (.pair (.pair (.pair (.pair (.atom 385901 2) (.atom 45396594922741 0)) (.pair (.atom 3592597 1) (.atom 3573979 1))) (.pair (.pair (.atom 16127 2) (.atom 739 3)) (.pair (.atom 5857 2) (.pair (.atom 4951 2) (.atom 2 34))))) (.pair (.pair (.pair (.atom 129089 1) (.pair (.atom 43 5) (.atom 37 5))) (.pair (.pair (.atom 793436383 0) (.atom 73 3)) (.pair (.atom 13678241 0) (.atom 9780781 0)))) (.pair (.pair (.pair (.atom 2897 1) (.atom 5231297 0)) (.pair (.atom 2221 1) (.atom 13 5))) (.pair (.pair (.atom 2609489 0) (.atom 1308037 0)) (.pair (.atom 811651 0) (.pair (.atom 725057 0) (.atom 53 1)))))))))
    [(292027171690074158528861182306375330607549, 2, [61041347, 27749, 541, 181, 43, 23, 2, 2]),
     (536972158860628609463065905543781, 2, [206529342095180966570152811]),
     (206529342095180966570152811, 2, [7990477427, 12911]),
     (11497118532038626095292531, 2, [4977107589627110863763]),
     (4977107589627110863763, 2, [996818259670873]),
     (3066840805741987, 2, [145543, 191, 2]),
     (3058791299501941, 2, [127, 127, 127, 3, 3, 3]),
     (996818259670873, 3, [29684321, 3]),
     (45396594922741, 2, [1423, 619, 79]),
     (8046969134821, 2, [8841463]),
     (159520641451, 2, [146021, 3]),
     (56699935309, 2, [14189173]),
     (7990477427, 2, [2297, 47]),
     (5272891079, 2, [4138847]),
     (793436383, 2, [293, 211]),
     (309032897, 2, [1447, 47]),
     (61041347, 2, [1052437]),
     (29684321, 2, [185527]),
     (21650971, 2, [65609]),
     (14189173, 2, [1182431]),
     (13678241, 2, [1613, 5]),
     (9780781, 2, [223, 17]),
     (8841463, 2, [61, 7, 7]),
     (5231297, 2, [11677]),
     (4138847, 2, [108917]),
     (3597673, 2, [887, 3]),
     (3592597, 2, [2251]),
     (3573979, 2, [947, 2]),
     (2609489, 2, [1013, 7]),
     (1308037, 2, [5737]),
     (1182431, 2, [97, 23]),
     (1052437, 2, [67, 17]),
     (811651, 2, [773, 2]),
     (725057, 2, [11329]),
     (385901, 2, [227, 2, 2]),
     (301913, 2, [2903]),
     (185527, 2, [937]),
     (146021, 2, [149, 2, 2]),
     (145543, 3, [191, 2]),
     (129089, 2, [2017]),
     (108917, 2, [373]),
     (65609, 3, [139, 2]),
     (34897, 2, [727]),
     (27749, 2, [991]),
     (16127, 2, [733]),
     (12911, 2, [1291]),
     (11677, 2, [139]),
     (11329, 7, [2, 2, 2, 2, 2, 2, 3]),
     (8111, 2, [811]),
     (5857, 2, [61, 3]),
     (5737, 2, [239]),
     (4951, 2, [5, 5, 3]),
     (2903, 2, [1451]),
     (2897, 2, [181]),
     (2297, 2, [41, 7]),
     (2251, 2, [5, 5, 5]),
     (2221, 2, [37, 3]),
     (2017, 5, [2, 2, 2, 2, 2, 7]),
     (1613, 3, [31, 2]),
     (1451, 2, [29, 2]),
     (1447, 2, [241]),
     (1423, 2, [79]),
     (1291, 2, [43]),
     (1061, 2, [53]),
     (1013, 2, [23, 2]),
     (991, 2, [11, 5]),
     (947, 2, [43]),
     (937, 5, [13, 2, 2]),
     (887, 2, [443]),
     (811, 3, [3, 3, 3, 3]),
     (773, 2, [193]),
     (739, 2, [41]),
     (733, 2, [61]),
     (727, 2, [11, 11]),
     (619, 2, [103]),
     (541, 2, [3, 3, 3]),
     (491, 2, [7, 7]),
     (443, 2, [17, 2]),
     (401, 2, [5, 5]),
     (373, 2, [31]),
     (293, 2, [73]),
     (241, 7, [2, 2, 2, 2]),
     (239, 2, [17]),
     (227, 2, [113]),
     (223, 2, [37]),
     (211, 2, [7, 3]),
     (193, 5, [2, 2, 2, 2]),
     (191, 2, [19]),
     (181, 2, [3, 3, 2]),
     (149, 2, [37]),
     (139, 2, [23]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (103, 2, [17]),
     (97, 5, [2, 2, 2, 2]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case39 : Irreducible (P 39 + 1) := by
  apply certify (by decide) 479 (by decide) 71
    (.pair (.pair (.pair (.pair (.atom 4885067782642020637473561623 2) (.atom 52753304641 6)) (.pair (.atom 814027235869 4) (.atom 635710644585019 3))) (.pair (.pair (.atom 5347 12) (.pair (.atom 26321586241 3) (.atom 330592834542101256153510834131530073 0))) (.pair (.atom 492874359562312771 1) (.pair (.atom 2 110) (.atom 145585642731782100250394065072321 0))))) (.pair (.pair (.pair (.pair (.atom 1289 8) (.atom 10903 5)) (.pair (.atom 15658271 2) (.pair (.atom 2777089186119208087681 0) (.atom 2771291530414821425281 0)))) (.pair (.pair (.atom 43 12) (.pair (.atom 14869 4) (.atom 388736654343059689 0))) (.pair (.pair (.atom 89 8) (.atom 550588267 1)) (.pair (.atom 495197711 1) (.atom 49140977 1))))) (.pair (.pair (.pair (.pair (.atom 5 21) (.atom 45446897 1)) (.pair (.atom 24340457 1) (.atom 126169480676119 0))) (.pair (.pair (.atom 29927 2) (.atom 11924138006353 0)) (.pair (.atom 3 26) (.pair (.atom 12421 2) (.atom 3361 2))))) (.pair (.pair (.pair (.pair (.atom 2185716149 0) (.atom 36497 1)) (.pair (.atom 859 2) (.atom 627838273 0))) (.pair (.pair (.atom 8297 1) (.atom 28591439 0)) (.pair (.atom 8455241 0) (.atom 1103 1)))) (.pair (.pair (.pair (.atom 1044451 0) (.atom 1021 1)) (.pair (.atom 97 2) (.pair (.atom 919 1) (.atom 349051 0)))) (.pair (.pair (.atom 61 2) (.pair (.atom 209353 0) (.atom 419 1))) (.pair (.atom 19 3) (.pair (.atom 7 5) (.atom 73 1)))))))))
    [(330592834542101256153510834131530073, 2, [4055228484597467482563499117]),
     (145585642731782100250394065072321, 13, [797, 479, 239, 233, 79, 2, 2, 2, 2, 2, 2, 7, 7, 5]),
     (4885067782642020637473561623, 2, [187887222409308486056675447]),
     (4055228484597467482563499117, 2, [4273890781, 673297]),
     (187887222409308486056675447, 2, [743951311, 32671511]),
     (2777089186119208087681, 13, [479, 239, 2, 2, 2, 2, 2, 2, 2, 89, 7, 5, 3]),
     (2771291530414821425281, 2, [26321586241, 3]),
     (492874359562312771, 2, [84892420871]),
     (388736654343059689, 2, [16197360597627487]),
     (16197360597627487, 2, [40291941785143]),
     (635710644585019, 2, [4932817, 3, 3]),
     (126169480676119, 2, [71209, 401]),
     (40291941785143, 2, [110087272637]),
     (11924138006353, 2, [1451, 971, 11]),
     (814027235869, 2, [607993, 2]),
     (110087272637, 2, [7210327]),
     (84892420871, 2, [160174379]),
     (52753304641, 2, [1289, 479]),
     (26321586241, 2, [1289, 239]),
     (4273890781, 2, [2657, 83]),
     (2185716149, 2, [233, 229]),
     (743951311, 2, [128489]),
     (627838273, 5, [1151, 2, 2, 2, 2, 2]),
     (550588267, 2, [8737, 3]),
     (495197711, 2, [7074253]),
     (160174379, 2, [3877, 7]),
     (49140977, 2, [31663]),
     (45446897, 2, [109, 103]),
     (32671511, 2, [3267151]),
     (28591439, 2, [1193, 23]),
     (24340457, 3, [2003, 2, 2]),
     (15658271, 2, [1565827]),
     (8455241, 2, [197, 29]),
     (7210327, 2, [27947]),
     (7074253, 2, [113, 37]),
     (4932817, 5, [277, 2, 2, 2, 2]),
     (3267151, 3, [947, 2]),
     (1565827, 2, [8999]),
     (1044451, 2, [211, 3, 3]),
     (673297, 5, [13, 13, 2, 2, 2]),
     (607993, 2, [7, 7, 47]),
     (349051, 2, [179, 13]),
     (209353, 5, [61, 2, 2, 2]),
     (128489, 2, [16061]),
     (71209, 7, [43, 2, 2, 2]),
     (36497, 2, [2281]),
     (31663, 2, [1759]),
     (29927, 2, [1151]),
     (27947, 2, [157, 2]),
     (16061, 2, [73, 2]),
     (14869, 2, [59, 2, 2]),
     (12421, 5, [3, 3, 3, 5]),
     (10903, 3, [79, 2]),
     (8999, 2, [409]),
     (8737, 5, [2, 2, 2, 2, 2, 3]),
     (8297, 3, [61, 2]),
     (5347, 3, [3, 3, 3, 3]),
     (3877, 2, [19, 2, 2]),
     (3361, 11, [2, 2, 2, 2, 2, 3]),
     (2657, 2, [83]),
     (2281, 3, [19, 3]),
     (2003, 3, [13, 7]),
     (1759, 2, [293]),
     (1451, 2, [29, 2]),
     (1289, 2, [23, 7]),
     (1193, 2, [149]),
     (1151, 17, [5, 5, 2]),
     (1103, 5, [29, 2]),
     (1021, 5, [17, 3]),
     (971, 2, [97]),
     (947, 2, [43]),
     (919, 7, [3, 3, 3, 2]),
     (859, 2, [13, 3]),
     (797, 2, [199]),
     (479, 2, [239]),
     (419, 2, [19, 2]),
     (409, 2, [17, 3]),
     (401, 2, [5, 5]),
     (293, 2, [73]),
     (277, 2, [23]),
     (239, 2, [17]),
     (233, 2, [29]),
     (229, 2, [19]),
     (211, 2, [7, 3]),
     (199, 3, [11, 2]),
     (197, 2, [7, 7]),
     (179, 2, [89]),
     (157, 2, [13]),
     (149, 2, [37]),
     (113, 3, [2, 2, 2, 2]),
     (109, 3, [3, 3, 3]),
     (103, 2, [17]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case40 : Irreducible (P 40 + 1) := by
  apply certify (by decide) 71 (by decide) 43
    (.pair (.pair (.pair (.pair (.atom 34987327501952148741715973931001901034456358966279363081 0) (.atom 143554218709131407 2)) (.pair (.atom 5113 12) (.atom 3462179509 3))) (.pair (.pair (.atom 21020917 4) (.atom 12705841 4)) (.pair (.atom 68631718244527755365887349371256293 0) (.pair (.atom 2521 9) (.atom 101214532738371118365636938570353 0))))) (.pair (.pair (.pair (.atom 458299666787048643771638539697 0) (.pair (.atom 25058741 3) (.atom 2221 7))) (.pair (.pair (.atom 431485823150027282220549337 0) (.atom 2 77)) (.pair (.atom 3 47) (.atom 16409682740512710850321 0)))) (.pair (.pair (.pair (.atom 2051747030353434227101 0) (.atom 1095031748345506649537 0)) (.pair (.atom 20723940961 1) (.atom 1657 5))) (.pair (.pair (.atom 4355900459 1) (.atom 1954357 2)) (.pair (.atom 211 7) (.pair (.atom 291295393 1) (.pair (.atom 613624820402521 0) (.atom 73 1))))))))
    [(34987327501952148741715973931001901034456358966279363081, 2, [25058741, 5113, 2221, 1657, 991, 571, 211, 71, 5]),
     (68631718244527755365887349371256293, 2, [569897252372825696995349]),
     (101214532738371118365636938570353, 2, [40441036779426266583893089]),
     (458299666787048643771638539697, 2, [390132803771, 60140921623]),
     (431485823150027282220549337, 2, [322634017, 469657]),
     (40441036779426266583893089, 2, [628256223199607]),
     (569897252372825696995349, 2, [24298289, 218549]),
     (16409682740512710850321, 2, [71, 71, 71, 71, 71, 71]),
     (2051747030353434227101, 2, [1295319491, 811]),
     (1095031748345506649537, 2, [35115161693]),
     (143554218709131407, 2, [108365261, 11]),
     (628256223199607, 2, [99754878247]),
     (613624820402521, 2, [823038817]),
     (390132803771, 2, [39013280377]),
     (99754878247, 2, [353740703]),
     (60140921623, 2, [2473, 1931]),
     (39013280377, 2, [579107]),
     (35115161693, 2, [216509]),
     (20723940961, 2, [43174877]),
     (4355900459, 2, [3659, 31]),
     (3462179509, 2, [96171653]),
     (1295319491, 2, [6817471]),
     (823038817, 2, [7103, 17]),
     (353740703, 5, [12577, 2]),
     (322634017, 2, [41491]),
     (291295393, 2, [42737]),
     (108365261, 2, [23869]),
     (96171653, 2, [23971]),
     (43174877, 2, [10793719]),
     (25058741, 2, [2521, 2]),
     (24298289, 2, [7481]),
     (21020917, 2, [13171]),
     (12705841, 2, [2521, 5]),
     (10793719, 2, [239, 193]),
     (6817471, 2, [283, 11]),
     (1954357, 2, [97, 23]),
     (579107, 2, [2393]),
     (469657, 5, [593, 2]),
     (218549, 2, [4967]),
     (216509, 2, [479]),
     (42737, 2, [2671]),
     (41491, 2, [461]),
     (23971, 3, [47, 5]),
     (23869, 2, [3, 3, 3, 13]),
     (13171, 2, [439]),
     (12577, 2, [131]),
     (7481, 6, [17, 2, 2, 2]),
     (7103, 5, [67, 2]),
     (5113, 5, [71, 2]),
     (4967, 2, [191]),
     (3659, 2, [59, 2]),
     (2671, 2, [89]),
     (2521, 2, [3, 3, 7]),
     (2473, 2, [103]),
     (2393, 3, [23, 2, 2]),
     (2221, 2, [37, 3]),
     (1931, 2, [193]),
     (1657, 5, [23, 2]),
     (991, 2, [11, 5]),
     (811, 3, [3, 3, 3, 3]),
     (593, 2, [37]),
     (571, 2, [19, 2]),
     (479, 2, [239]),
     (461, 2, [23]),
     (439, 2, [73]),
     (283, 2, [47]),
     (239, 2, [17]),
     (211, 2, [7, 3]),
     (193, 5, [2, 2, 2, 2]),
     (191, 2, [19]),
     (131, 2, [13]),
     (103, 2, [17]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (59, 2, [29]),
     (47, 2, [23]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case41 : Irreducible (P 41 + 1) := by
  apply certify (by decide) 1385 (by decide) 5
    (.pair (.pair (.pair (.pair (.atom 1367016832292833 4) (.atom 10040221998100117 3)) (.pair (.atom 11871281 7) (.pair (.atom 18637 12) (.atom 108223151489 4)))) (.pair (.pair (.pair (.atom 216926648435464563842852239023191159716156774904286031 0) (.atom 13529585891791277128830241 1)) (.pair (.atom 310181 7) (.atom 16546925842019 2))) (.pair (.pair (.atom 2783446121 3) (.atom 283045017877 2)) (.pair (.atom 10791564135167617 1) (.pair (.atom 46666586514903835076927183758753 0) (.atom 103 12)))))) (.pair (.pair (.pair (.pair (.atom 9862887848505410631897227 0) (.pair (.atom 3 47) (.atom 40997309 2))) (.pair (.pair (.atom 157 9) (.atom 11 20)) (.pair (.atom 149 9) (.atom 1612800536399306817361 0)))) (.pair (.pair (.pair (.atom 8290921 2) (.atom 1741 5)) (.pair (.atom 4018347061 1) (.atom 2099480689 1))) (.pair (.pair (.atom 7 21) (.atom 5167 4)) (.pair (.atom 240492821908556207 0) (.pair (.atom 41 9) (.atom 367 5)))))) (.pair (.pair (.pair (.pair (.atom 15351211 1) (.pair (.atom 56629 2) (.atom 9227579 1))) (.pair (.atom 6467137 1) (.pair (.atom 1321 3) (.atom 2 37)))) (.pair (.pair (.pair (.atom 4621 2) (.atom 26972623921 0)) (.pair (.atom 2861 2) (.atom 114377 1))) (.pair (.pair (.atom 43891 1) (.atom 21319 1)) (.pair (.atom 409522187 0) (.atom 94408417 0))))) (.pair (.pair (.pair (.pair (.atom 443 2) (.atom 58501571 0)) (.pair (.atom 27992813 0) (.pair (.atom 23197487 0) (.atom 12181417 0)))) (.pair (.pair (.atom 10553729 0) (.pair (.atom 2725871 0) (.atom 2580187 0))) (.pair (.atom 37 3) (.pair (.atom 17 4) (.atom 561409 0))))) (.pair (.pair (.pair (.pair (.atom 552751 0) (.atom 317539 0)) (.pair (.atom 216107 0) (.atom 186889 0))) (.pair (.pair (.atom 19 3) (.atom 81839 0)) (.pair (.atom 39251 0) (.atom 197 1)))) (.pair (.pair (.pair (.atom 37057 0) (.atom 35869 0)) (.pair (.atom 15991 0) (.atom 15289 0))) (.pair (.pair (.atom 97 1) (.pair (.atom 6007 0) (.atom 5987 0))) (.pair (.atom 73 1) (.pair (.atom 3539 0) (.atom 23 0))))))))))
    [(216926648435464563842852239023191159716156774904286031, 2, [630959733100642848716368677258099618073]),
     (630959733100642848716368677258099618073, 2, [253258343649209128766351930850079]),
     (253258343649209128766351930850079, 2, [266138420709373, 211]),
     (46666586514903835076927183758753, 2, [848359993362853313643964219]),
     (848359993362853313643964219, 2, [2687477062537, 10867]),
     (13529585891791277128830241, 2, [19378273, 277, 173, 5]),
     (9862887848505410631897227, 2, [26371357883704306502399]),
     (26371357883704306502399, 2, [5711, 1949, 857, 61]),
     (1612800536399306817361, 2, [1389291344841247]),
     (240492821908556207, 2, [49792938407]),
     (10791564135167617, 2, [79964693, 3]),
     (10040221998100117, 2, [100741, 6287]),
     (1389291344841247, 2, [4365509, 11]),
     (1367016832292833, 2, [2413109417]),
     (266138420709373, 2, [2954336183]),
     (16546925842019, 2, [57856384063]),
     (2687477062537, 5, [408011, 2, 2, 2]),
     (283045017877, 2, [997, 461, 3]),
     (108223151489, 3, [93497, 2, 2]),
     (57856384063, 2, [5348159]),
     (49792938407, 2, [110977, 263]),
     (26972623921, 2, [617, 571]),
     (4018347061, 2, [8867, 13]),
     (2954336183, 2, [11106527]),
     (2783446121, 2, [764683]),
     (2413109417, 2, [301638677]),
     (2099480689, 3, [2251, 3, 3, 3]),
     (409522187, 2, [1801, 41]),
     (301638677, 2, [75409669]),
     (94408417, 3, [3, 3, 3, 3, 3, 3, 3, 19]),
     (79964693, 2, [24469]),
     (75409669, 2, [181, 71]),
     (58501571, 2, [307903]),
     (40997309, 2, [931757]),
     (27992813, 2, [3643, 2]),
     (23197487, 2, [1693, 13]),
     (19378273, 3, [2081, 3]),
     (15351211, 2, [59, 59, 2]),
     (12181417, 2, [39043]),
     (11871281, 3, [829, 5]),
     (11106527, 2, [15383]),
     (10553729, 2, [2011, 41]),
     (9227579, 2, [6563]),
     (8290921, 13, [571, 2, 2, 2]),
     (6467137, 2, [2591]),
     (5348159, 2, [140741]),
     (4365509, 2, [22273]),
     (2725871, 2, [5563]),
     (2580187, 2, [2671]),
     (931757, 2, [311, 2, 2]),
     (764683, 2, [127447]),
     (561409, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]),
     (552751, 2, [5, 5, 5, 11]),
     (408011, 2, [40801]),
     (317539, 2, [59, 13]),
     (310181, 2, [1193]),
     (307903, 2, [7331]),
     (216107, 2, [11, 11, 19]),
     (186889, 2, [599]),
     (140741, 2, [227, 2]),
     (127447, 2, [1931]),
     (114377, 2, [29, 29]),
     (110977, 2, [17, 17, 3]),
     (100741, 3, [73, 5]),
     (93497, 2, [31, 13]),
     (81839, 2, [83, 17]),
     (56629, 2, [11, 11, 2]),
     (43891, 2, [19, 11, 2]),
     (40801, 7, [2, 2, 2, 2, 2, 17]),
     (39251, 2, [157, 2]),
     (39043, 2, [241]),
     (37057, 2, [193]),
     (35869, 2, [61, 2, 2]),
     (24469, 2, [2039]),
     (22273, 5, [2, 2, 2, 2, 2, 2, 2, 2]),
     (21319, 2, [19, 11]),
     (18637, 2, [1553]),
     (15991, 2, [41, 5]),
     (15383, 2, [7691]),
     (15289, 3, [7, 7, 3]),
     (10867, 2, [1811]),
     (8867, 2, [31, 11]),
     (7691, 2, [769]),
     (7331, 2, [733]),
     (6563, 2, [193]),
     (6287, 2, [449]),
     (6007, 2, [13, 7]),
     (5987, 2, [73, 2]),
     (5711, 2, [571]),
     (5563, 2, [103]),
     (5167, 3, [41, 2]),
     (4621, 2, [11, 7]),
     (3643, 2, [607]),
     (3539, 2, [61]),
     (2861, 2, [13, 5]),
     (2671, 2, [89]),
     (2591, 7, [37, 2]),
     (2251, 2, [5, 5, 5]),
     (2081, 3, [2, 2, 2, 2, 2, 5]),
     (2039, 2, [1019]),
     (2011, 2, [67]),
     (1949, 2, [487]),
     (1931, 2, [193]),
     (1811, 2, [181]),
     (1801, 11, [5, 5, 2]),
     (1741, 2, [29, 3]),
     (1693, 2, [47]),
     (1553, 2, [97]),
     (1321, 3, [11, 5]),
     (1193, 2, [149]),
     (1019, 2, [509]),
     (997, 2, [83]),
     (857, 2, [107]),
     (829, 2, [23, 2]),
     (769, 7, [2, 2, 2, 2, 2]),
     (733, 2, [61]),
     (617, 2, [11, 7]),
     (607, 2, [101]),
     (599, 7, [23, 2]),
     (571, 2, [19, 2]),
     (509, 2, [127]),
     (487, 2, [3, 3, 3]),
     (461, 2, [23]),
     (449, 3, [2, 2, 2, 2, 2]),
     (443, 2, [17, 2]),
     (367, 2, [61]),
     (311, 2, [31]),
     (277, 2, [23]),
     (263, 2, [131]),
     (241, 7, [2, 2, 2, 2]),
     (227, 2, [113]),
     (211, 2, [7, 3]),
     (197, 2, [7, 7]),
     (193, 5, [2, 2, 2, 2]),
     (181, 2, [3, 3, 2]),
     (173, 2, [43]),
     (157, 2, [13]),
     (149, 2, [37]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (107, 2, [53]),
     (103, 2, [17]),
     (101, 2, [5, 5]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case42 : Irreducible (P 42 + 1) := by
  apply certify (by decide) 373 (by decide) 61
    (.pair (.pair (.pair (.atom 7272301462644558868950176734981 2) (.pair (.atom 93115265278967 5) (.atom 19408913261 7))) (.pair (.pair (.atom 1366689872360946805293677612956591150247 1) (.atom 4582148420784897779652991193878772545718775341270554162686155498931758968093 0)) (.pair (.atom 49302790473293653611879313 1) (.pair (.atom 13913 9) (.atom 187344375361201003441 1))))) (.pair (.pair (.pair (.pair (.atom 74937211527718060541 1) (.atom 87698716367374621 1)) (.pair (.atom 42442651 3) (.atom 45482137022899981902659869187 0))) (.pair (.pair (.atom 17 21) (.pair (.atom 178513 4) (.atom 73 13))) (.pair (.atom 7 29) (.pair (.atom 1200920782121618382967969 0) (.atom 1021381 3))))) (.pair (.pair (.pair (.atom 54217 4) (.pair (.atom 175509494949326061853201 0) (.atom 55463437 2))) (.pair (.atom 11 21) (.pair (.atom 19179679 2) (.atom 1102669 2)))) (.pair (.pair (.pair (.atom 28621 3) (.atom 272044367099715421 0)) (.pair (.atom 13 14) (.atom 4155034478088451 0))) (.pair (.pair (.atom 109 6) (.pair (.atom 125815162240969 0) (.atom 5300569 1))) (.pair (.atom 67 6) (.pair (.atom 2 38) (.atom 20959 1))))))))
    [(4582148420784897779652991193878772545718775341270554162686155498931758968093, 2, [2994797783048828772429531850151743191479661485919647748606016785834947]),
     (2994797783048828772429531850151743191479661485919647748606016785834947, 2, [281488617257530341534124759414325505767144571553392731418781]),
     (281488617257530341534124759414325505767144571553392731418781, 2, [441025932680813999, 131467313, 828059]),
     (1366689872360946805293677612956591150247, 2, [3054697237768261501396220911111141]),
     (3054697237768261501396220911111141, 2, [7273088661353003574752906931217]),
     (7273088661353003574752906931217, 2, [7420670965515169261015993]),
     (7272301462644558868950176734981, 2, [373, 349, 109, 73, 67, 7, 7, 19, 17, 3]),
     (45482137022899981902659869187, 2, [114421600609066598989]),
     (49302790473293653611879313, 2, [146734495456231111940117]),
     (7420670965515169261015993, 2, [8139341407982923]),
     (1200920782121618382967969, 2, [7177046173513209881]),
     (175509494949326061853201, 2, [5305964639401]),
     (146734495456231111940117, 2, [2267025488359]),
     (187344375361201003441, 2, [178513, 54217, 3]),
     (114421600609066598989, 2, [8460632993867687]),
     (74937211527718060541, 2, [2055774393209]),
     (7177046173513209881, 2, [127162405625677]),
     (441025932680813999, 2, [31501852334343857]),
     (272044367099715421, 2, [27117203, 3, 3, 3]),
     (87698716367374621, 2, [3241103, 449]),
     (31501852334343857, 2, [1968865770896491]),
     (8460632993867687, 2, [4230316496933843]),
     (8139341407982923, 2, [898796929]),
     (4230316496933843, 2, [38342791, 2]),
     (4155034478088451, 2, [2784917, 5, 5]),
     (1968865770896491, 2, [84142907]),
     (127162405625677, 2, [1727843981]),
     (125815162240969, 2, [66358207933]),
     (93115265278967, 2, [11229013]),
     (5305964639401, 2, [28619011]),
     (2267025488359, 2, [55917949]),
     (2055774393209, 2, [256971799151]),
     (256971799151, 2, [1063, 1049]),
     (66358207933, 2, [325285333]),
     (19408913261, 2, [13913, 11]),
     (1727843981, 2, [86392199]),
     (898796929, 2, [2340617]),
     (325285333, 2, [27107111]),
     (131467313, 2, [59113]),
     (86392199, 11, [5441, 2]),
     (84142907, 2, [1019, 19]),
     (55917949, 2, [4799, 3]),
     (55463437, 2, [2269, 2, 2]),
     (42442651, 2, [211, 149]),
     (38342791, 2, [10391]),
     (28619011, 2, [45427]),
     (27117203, 2, [1936943]),
     (27107111, 2, [6203]),
     (19179679, 5, [733, 7]),
     (11229013, 2, [823, 3, 3]),
     (5300569, 2, [809, 7]),
     (3241103, 2, [1620551]),
     (2784917, 2, [607, 2, 2]),
     (2340617, 2, [292577]),
     (1936943, 2, [4463]),
     (1620551, 2, [32411]),
     (1102669, 2, [13127]),
     (1021381, 3, [587, 3]),
     (828059, 2, [283, 7]),
     (292577, 3, [223, 2, 2]),
     (178513, 2, [3719]),
     (59113, 2, [821]),
     (54217, 2, [251]),
     (45427, 2, [113, 2]),
     (32411, 2, [463]),
     (28621, 2, [53, 2, 2]),
     (20959, 2, [499]),
     (13913, 3, [47, 2, 2]),
     (13127, 2, [6563]),
     (10391, 2, [1039]),
     (6563, 2, [193]),
     (6203, 2, [443]),
     (5441, 3, [2, 2, 2, 2, 2, 2, 5]),
     (4799, 2, [2399]),
     (4463, 2, [97]),
     (3719, 2, [13, 13]),
     (2399, 2, [109]),
     (2269, 2, [3, 3, 3, 3]),
     (1063, 2, [59]),
     (1049, 2, [131]),
     (1039, 2, [173]),
     (1019, 2, [509]),
     (823, 2, [137]),
     (821, 2, [41]),
     (809, 2, [101]),
     (733, 2, [61]),
     (607, 2, [101]),
     (587, 2, [293]),
     (509, 2, [127]),
     (499, 2, [83]),
     (463, 3, [11, 2]),
     (449, 3, [2, 2, 2, 2, 2]),
     (443, 2, [17, 2]),
     (373, 2, [31]),
     (349, 2, [29]),
     (293, 2, [73]),
     (283, 2, [47]),
     (251, 3, [5, 5]),
     (223, 2, [37]),
     (211, 2, [7, 3]),
     (193, 5, [2, 2, 2, 2]),
     (173, 2, [43]),
     (149, 2, [37]),
     (137, 2, [17]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (109, 3, [3, 3, 3]),
     (101, 2, [5, 5]),
     (97, 5, [2, 2, 2, 2]),
     (83, 2, [41]),
     (73, 2, [3, 3]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case43 : Irreducible (P 43 + 1) := by
  apply certify (by decide) 1511 (by decide) 97
    (.pair (.pair (.pair (.pair (.atom 167732011168817327 5) (.atom 94838065111 7)) (.pair (.atom 3220509228109293978424403 2) (.pair (.atom 161495546103901 3) (.atom 1699031454781642633 2)))) (.pair (.pair (.pair (.atom 27171619513118793457647841 1) (.atom 2100177881 4)) (.pair (.atom 30853 9) (.atom 416413333633262840892607424206521320110717 0))) (.pair (.pair (.atom 63871045988881 2) (.atom 760537 6)) (.pair (.atom 156343898029879376753 1) (.atom 89633456260983292501 1))))) (.pair (.pair (.pair (.pair (.atom 1282736761 3) (.pair (.atom 3 71) (.atom 696574079827243830631654713259 0))) (.pair (.atom 67 13) (.pair (.atom 27189613955240747910275041 0) (.atom 61 13)))) (.pair (.pair (.pair (.atom 2 80) (.atom 58782491 2)) (.pair (.atom 317100519667 1) (.atom 87163420672105499377693 0))) (.pair (.pair (.atom 43 13) (.atom 33918821 2)) (.pair (.atom 44160910333 1) (.atom 11184553 2))))) (.pair (.pair (.pair (.pair (.atom 7 23) (.atom 32661626172688302457 0)) (.pair (.atom 73693 3) (.pair (.atom 838069 2) (.atom 584897041 1)))) (.pair (.pair (.atom 13 14) (.pair (.atom 37 9) (.atom 11519 2))) (.pair (.atom 432032672641 0) (.pair (.atom 616051 1) (.atom 71 5))))) (.pair (.pair (.pair (.pair (.atom 302941 1) (.atom 81901 1)) (.pair (.atom 76519 1) (.pair (.atom 1489 2) (.atom 73 4)))) (.pair (.pair (.atom 1223 2) (.atom 41953 1)) (.pair (.atom 531567433 0) (.pair (.atom 131 3) (.atom 263637757 0))))) (.pair (.pair (.pair (.atom 11 7) (.pair (.atom 5851 1) (.atom 313 2))) (.pair (.atom 13411301 0) (.pair (.atom 5 8) (.atom 17 4)))) (.pair (.pair (.pair (.atom 31 3) (.atom 831913 0)) (.pair (.atom 634853 0) (.atom 769 1))) (.pair (.pair (.atom 757 1) (.atom 79 2)) (.pair (.atom 100621 0) (.atom 32191 0)))))))))
    [(416413333633262840892607424206521320110717, 2, [806698747612842833248903981]),
     (696574079827243830631654713259, 2, [10554152724655209555025071413]),
     (10554152724655209555025071413, 2, [349730986573, 81269368417]),
     (806698747612842833248903981, 2, [47916302712044540981]),
     (27189613955240747910275041, 2, [3452078951, 1511]),
     (27171619513118793457647841, 2, [2100177881, 1511, 1511]),
     (3220509228109293978424403, 2, [1162101117497443]),
     (87163420672105499377693, 2, [2421206129780708316047]),
     (2421206129780708316047, 2, [2504863007, 482818289]),
     (156343898029879376753, 2, [8922019251877]),
     (89633456260983292501, 2, [1327903055718271]),
     (47916302712044540981, 2, [2290441411, 2, 2]),
     (32661626172688302457, 2, [490768514435153]),
     (1699031454781642633, 2, [25092013, 3, 3, 3, 3]),
     (167732011168817327, 2, [11596896301]),
     (1327903055718271, 2, [156588833]),
     (1162101117497443, 2, [6678742054583]),
     (490768514435153, 2, [30673032152197]),
     (161495546103901, 2, [26321, 1483]),
     (63871045988881, 2, [20471489099]),
     (30673032152197, 2, [52165020667]),
     (8922019251877, 2, [7361402023]),
     (6678742054583, 2, [101117, 29]),
     (432032672641, 7, [5689, 2, 2, 2, 2, 2, 2, 2]),
     (349730986573, 2, [80287187]),
     (317100519667, 2, [11071, 103]),
     (94838065111, 2, [107713, 5]),
     (81269368417, 5, [10883, 2, 2, 2, 2, 2]),
     (52165020667, 2, [21179, 11]),
     (44160910333, 2, [29303, 11]),
     (20471489099, 2, [10235744549]),
     (11596896301, 2, [3514211]),
     (10235744549, 2, [771461]),
     (7361402023, 2, [31458983]),
     (3452078951, 2, [457229]),
     (2504863007, 2, [6557233]),
     (2290441411, 2, [170801]),
     (2100177881, 2, [719239]),
     (1282736761, 2, [3943, 2711]),
     (584897041, 2, [113, 79, 5]),
     (531567433, 2, [2423, 11]),
     (482818289, 2, [30176143]),
     (263637757, 2, [15817, 2]),
     (156588833, 2, [82939]),
     (80287187, 2, [17431]),
     (58782491, 2, [2143, 5]),
     (33918821, 2, [130457]),
     (31458983, 2, [15227]),
     (30176143, 2, [1753, 19]),
     (25092013, 2, [1571, 2, 2]),
     (13411301, 2, [7, 7, 7, 17]),
     (11184553, 2, [5011]),
     (6557233, 2, [1129, 3]),
     (3514211, 2, [823, 5]),
     (838069, 7, [907, 3]),
     (831913, 2, [2039]),
     (771461, 2, [2269]),
     (760537, 2, [503, 7]),
     (719239, 2, [9221]),
     (634853, 2, [3691]),
     (616051, 2, [37, 37]),
     (457229, 2, [757]),
     (302941, 2, [3, 3, 3, 3, 11]),
     (170801, 2, [61, 7]),
     (130457, 2, [709]),
     (107713, 10, [2, 2, 2, 2, 2, 2, 3, 3]),
     (101117, 2, [1487]),
     (100621, 3, [43, 3, 3]),
     (82939, 2, [601]),
     (81901, 2, [5, 5, 13]),
     (76519, 2, [109, 13]),
     (73693, 2, [89, 2, 2]),
     (41953, 5, [2, 2, 2, 2, 2, 19]),
     (32191, 2, [37, 5]),
     (30853, 2, [857]),
     (29303, 2, [7, 7, 13]),
     (26321, 2, [47, 5]),
     (21179, 2, [10589]),
     (17431, 3, [83, 2]),
     (15817, 2, [659]),
     (15227, 2, [331]),
     (11519, 2, [443]),
     (11071, 2, [41, 5]),
     (10883, 2, [5441]),
     (10589, 2, [2647]),
     (9221, 2, [461]),
     (5851, 2, [5, 5, 3, 3]),
     (5689, 2, [79]),
     (5441, 3, [2, 2, 2, 2, 2, 2, 5]),
     (5011, 2, [167]),
     (3943, 2, [73]),
     (3691, 2, [41, 2]),
     (2711, 2, [271]),
     (2647, 3, [7, 7, 2]),
     (2423, 2, [173]),
     (2269, 2, [3, 3, 3, 3]),
     (2143, 3, [17, 7]),
     (2039, 2, [1019]),
     (1753, 2, [73]),
     (1571, 2, [157]),
     (1511, 2, [151]),
     (1489, 2, [31, 3]),
     (1487, 2, [743]),
     (1483, 2, [19, 3]),
     (1223, 2, [47]),
     (1129, 2, [47]),
     (1019, 2, [509]),
     (907, 2, [151]),
     (857, 2, [107]),
     (823, 2, [137]),
     (769, 7, [2, 2, 2, 2, 2]),
     (757, 2, [3, 3, 3, 2]),
     (743, 2, [53]),
     (709, 2, [59]),
     (659, 2, [47]),
     (601, 2, [5, 5]),
     (509, 2, [127]),
     (503, 2, [251]),
     (461, 2, [23]),
     (443, 2, [17, 2]),
     (331, 3, [11, 2]),
     (313, 2, [13, 3]),
     (271, 2, [3, 3, 3]),
     (251, 3, [5, 5]),
     (173, 2, [43]),
     (167, 2, [83]),
     (157, 2, [13]),
     (151, 3, [5, 5]),
     (137, 2, [17]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (109, 3, [3, 3, 3]),
     (107, 2, [53]),
     (103, 2, [17]),
     (89, 2, [11]),
     (83, 2, [41]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case44 : Irreducible (P 44 + 1) := by
  apply certify (by decide) 1365 (by decide) 3
    (.pair (.pair (.pair (.pair (.atom 1864591 13) (.atom 55227239153518004301794258010882598898484649 1)) (.pair (.atom 12819751171 7) (.pair (.atom 418095812250238892145941371 2) (.atom 31387638306339239 3)))) (.pair (.pair (.atom 683 21) (.pair (.atom 3469065960361 3) (.atom 79301909 5))) (.pair (.pair (.atom 46485738629625532992049 1) (.atom 1183601982053401 2)) (.pair (.atom 604730015784832081662414259645777081792370677 0) (.atom 1861861 6))))) (.pair (.pair (.pair (.pair (.atom 505534434427607463209 1) (.atom 4729 10)) (.pair (.atom 8164009624936104601 1) (.pair (.atom 3471605537401 2) (.atom 5892061177054447649 1)))) (.pair (.pair (.atom 17229706707116705880079386629859634601 0) (.atom 1788775831 3)) (.pair (.atom 1316955427791174449974259499754963 0) (.pair (.atom 127219 5) (.atom 5143807 3))))) (.pair (.pair (.pair (.pair (.atom 2865259 3) (.atom 197 10)) (.pair (.atom 51449 4) (.atom 557747017183 1))) (.pair (.pair (.atom 271 7) (.atom 1429 5)) (.pair (.atom 59128538299451923 0) (.pair (.atom 14741 3) (.atom 449 5))))) (.pair (.pair (.pair (.atom 53262901 1) (.pair (.atom 769 4) (.atom 11331937 1))) (.pair (.pair (.atom 9987881 1) (.atom 601 4)) (.pair (.atom 7936567 1) (.atom 59677764838249 0)))) (.pair (.pair (.pair (.atom 5985647 1) (.atom 5894333 1)) (.pair (.atom 2632009 1) (.atom 1738423 1))) (.pair (.pair (.atom 2 40) (.atom 1321681 1)) (.pair (.atom 2731 2) (.atom 1483 2))))))))
    [(604730015784832081662414259645777081792370677, 2, [3979638946700571755392444257849489864121]),
     (55227239153518004301794258010882598898484649, 2, [83391184227482593751880671]),
     (3979638946700571755392444257849489864121, 2, [2453029897443494468579]),
     (17229706707116705880079386629859634601, 2, [2710360131800731, 192557]),
     (1316955427791174449974259499754963, 2, [1688573251929262733932700321]),
     (1688573251929262733932700321, 2, [5394091, 3643921, 5]),
     (418095812250238892145941371, 2, [7704296231, 174079]),
     (83391184227482593751880671, 2, [8339118422748259375188067]),
     (8339118422748259375188067, 2, [132169591, 34871]),
     (46485738629625532992049, 2, [299707382243]),
     (2453029897443494468579, 2, [12644484007440693137]),
     (505534434427607463209, 2, [409618418269]),
     (12644484007440693137, 2, [9665983, 236699]),
     (8164009624936104601, 2, [4648849, 757]),
     (5892061177054447649, 2, [165545579323]),
     (59128538299451923, 2, [8144137, 163]),
     (31387638306339239, 2, [31781667419]),
     (2710360131800731, 3, [4765841, 19]),
     (1183601982053401, 3, [15834691, 3]),
     (59677764838249, 2, [2486573534927]),
     (3471605537401, 5, [683, 13, 13, 5, 5]),
     (3469065960361, 2, [4729, 197, 3]),
     (2486573534927, 2, [784087, 13]),
     (557747017183, 2, [66553, 67]),
     (409618418269, 2, [59990981]),
     (299707382243, 2, [161306449]),
     (165545579323, 2, [9196976629]),
     (31781667419, 2, [512607539]),
     (12819751171, 2, [23917, 5]),
     (9196976629, 2, [12165313]),
     (7704296231, 2, [770429623]),
     (1788775831, 3, [21817, 2]),
     (770429623, 2, [128404937]),
     (512607539, 2, [25037]),
     (161306449, 2, [619, 61]),
     (132169591, 2, [69931]),
     (128404937, 2, [14447]),
     (79301909, 2, [2832211]),
     (59990981, 2, [1187, 7]),
     (53262901, 2, [19727]),
     (15834691, 2, [173, 3, 3, 3]),
     (12165313, 2, [63361]),
     (11331937, 2, [73, 7, 7]),
     (9987881, 2, [35671]),
     (9665983, 2, [536999]),
     (8144137, 2, [113, 13, 7]),
     (7936567, 2, [6329]),
     (5985647, 5, [2351, 2]),
     (5894333, 2, [77557]),
     (5394091, 2, [13831]),
     (5143807, 2, [285767]),
     (4765841, 3, [1453, 5]),
     (4648849, 2, [96851]),
     (3643921, 11, [241, 2, 2, 2]),
     (2865259, 5, [499, 3, 3]),
     (2832211, 2, [31469]),
     (2632009, 2, [6451]),
     (1864591, 3, [683, 2]),
     (1861861, 2, [31, 13, 2, 2]),
     (1738423, 5, [3, 3, 3, 3, 3, 7]),
     (1321681, 2, [5507]),
     (784087, 2, [130681]),
     (536999, 2, [317, 7]),
     (285767, 5, [379, 2]),
     (236699, 2, [53, 11]),
     (192557, 2, [23, 23]),
     (174079, 2, [509]),
     (130681, 2, [11, 11, 5]),
     (127219, 2, [233, 2]),
     (96851, 2, [149, 13]),
     (77557, 2, [281]),
     (69931, 3, [37, 3, 3]),
     (66553, 5, [59, 2, 2, 2]),
     (63361, 19, [2, 2, 2, 2, 2, 2, 2, 5]),
     (51449, 3, [109, 2, 2]),
     (35671, 2, [41, 5]),
     (34871, 2, [317]),
     (31469, 2, [7867]),
     (25037, 2, [569]),
     (23917, 2, [1993]),
     (21817, 5, [101, 2]),
     (19727, 2, [1409]),
     (14741, 2, [67, 2]),
     (14447, 2, [233]),
     (13831, 2, [461]),
     (7867, 3, [23, 3, 3]),
     (6451, 2, [43, 2]),
     (6329, 2, [113]),
     (5507, 2, [2753]),
     (4729, 2, [197]),
     (2753, 3, [2, 2, 2, 2, 2, 2]),
     (2731, 3, [13, 5]),
     (2351, 13, [47, 2]),
     (1993, 2, [83]),
     (1483, 2, [19, 3]),
     (1453, 2, [11, 11]),
     (1429, 3, [17, 3]),
     (1409, 3, [2, 2, 2, 2, 2, 2]),
     (1187, 2, [593]),
     (769, 7, [2, 2, 2, 2, 2]),
     (757, 2, [3, 3, 3, 2]),
     (683, 3, [31]),
     (619, 2, [103]),
     (601, 2, [5, 5]),
     (593, 2, [37]),
     (569, 2, [71]),
     (509, 2, [127]),
     (499, 2, [83]),
     (461, 2, [23]),
     (449, 3, [2, 2, 2, 2, 2]),
     (379, 2, [3, 3, 3]),
     (317, 2, [79]),
     (281, 3, [2, 2, 2, 5]),
     (271, 2, [3, 3, 3]),
     (241, 7, [2, 2, 2, 2]),
     (233, 2, [29]),
     (197, 2, [7, 7]),
     (173, 2, [43]),
     (163, 2, [3, 3, 3]),
     (149, 2, [37]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (109, 3, [3, 3, 3]),
     (103, 2, [17]),
     (101, 2, [5, 5]),
     (83, 2, [41]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case45 : Irreducible (P 45 + 1) := by
  apply certify (by decide) 1039 (by decide) 53
    (.pair (.pair (.pair (.pair (.atom 63803695482551697908011693687 3) (.atom 611582616714259 5)) (.pair (.atom 3420786781 8) (.atom 360187 14))) (.pair (.pair (.atom 5229600805727685311507389 2) (.pair (.atom 84087736621921 4) (.atom 2376129348875496248371 2))) (.pair (.atom 539761 10) (.pair (.atom 2149368853091643961754050315246122625329194711966620691701601 0) (.atom 232849009121 3))))) (.pair (.pair (.pair (.pair (.atom 24775375879965692983 1) (.atom 1165364509921 2)) (.pair (.atom 226311343082293824458977905222617623 0) (.pair (.atom 162546396631063719005485842083035801 0) (.atom 238442435141 2)))) (.pair (.pair (.atom 108614939913430261 1) (.pair (.atom 2 106) (.atom 1390993 4))) (.pair (.pair (.atom 1789525782869581 1) (.atom 163103158654275324450454441 0)) (.pair (.atom 13 22) (.atom 5913546358529 1))))) (.pair (.pair (.pair (.pair (.atom 3583 6) (.atom 3636281878050452958809 0)) (.pair (.atom 5270987 2) (.atom 4987 4))) (.pair (.pair (.atom 5 25) (.pair (.atom 491167 2) (.atom 449474084423041 0))) (.pair (.atom 108021158202241 0) (.pair (.atom 601 4) (.atom 31 8))))) (.pair (.pair (.pair (.pair (.atom 11346748125481 0) (.atom 3088537 1)) (.pair (.atom 2746481 1) (.atom 2225706142489 0))) (.pair (.pair (.atom 43 6) (.atom 71 5)) (.pair (.atom 3 20) (.atom 81839 1)))) (.pair (.pair (.pair (.atom 2926304371 0) (.atom 11 8)) (.pair (.atom 41809 1) (.pair (.atom 31181 1) (.atom 911 2)))) (.pair (.pair (.atom 29 5) (.pair (.atom 19141 1) (.atom 677 2))) (.pair (.atom 571 2) (.pair (.atom 41 4) (.atom 59 0)))))))))
    [(2149368853091643961754050315246122625329194711966620691701601, 3, [1039, 1039, 1039, 1039, 1039, 539761, 31181, 401, 2, 2, 2, 2, 2, 13]),
     (226311343082293824458977905222617623, 2, [1374837852538802347391]),
     (162546396631063719005485842083035801, 2, [186115576099, 22669631297]),
     (63803695482551697908011693687, 2, [432090969278123]),
     (163103158654275324450454441, 2, [2364788597710060849]),
     (5229600805727685311507389, 2, [259868853395333199737]),
     (3636281878050452958809, 2, [134353991, 1031]),
     (2376129348875496248371, 2, [538804841014851757]),
     (1374837852538802347391, 2, [15501803, 6367]),
     (259868853395333199737, 2, [5484316507583429]),
     (24775375879965692983, 2, [3745487, 1641361]),
     (2364788597710060849, 2, [1126223179, 3]),
     (538804841014851757, 2, [1109770777]),
     (108614939913430261, 2, [4031734963379]),
     (5484316507583429, 2, [8210054652071]),
     (1789525782869581, 2, [1082647, 77167]),
     (611582616714259, 2, [47476259]),
     (449474084423041, 2, [57817013]),
     (432090969278123, 2, [466909, 463]),
     (108021158202241, 2, [6251224433]),
     (84087736621921, 2, [799921391]),
     (11346748125481, 2, [3391, 103, 31]),
     (8210054652071, 2, [3469, 379, 5]),
     (5913546358529, 2, [85872827]),
     (4031734963379, 2, [2015867481689]),
     (2225706142489, 2, [3301, 761]),
     (2015867481689, 2, [2914687]),
     (1165364509921, 2, [1039, 1039]),
     (238442435141, 2, [131012327]),
     (232849009121, 2, [70451, 7]),
     (186115576099, 2, [508512503]),
     (22669631297, 3, [3467, 2, 2, 2, 2, 2, 2]),
     (6251224433, 2, [1125941]),
     (3420786781, 2, [911, 907]),
     (2926304371, 2, [1297, 43]),
     (1126223179, 2, [157867]),
     (1109770777, 5, [13799, 2, 2]),
     (799921391, 2, [79992139]),
     (508512503, 2, [254256251]),
     (254256251, 2, [5, 5, 5, 5, 5, 17]),
     (134353991, 2, [13435399]),
     (131012327, 2, [65506163]),
     (85872827, 2, [617, 53]),
     (79992139, 2, [13332023]),
     (65506163, 2, [647, 23]),
     (57817013, 2, [1314023]),
     (47476259, 2, [217781]),
     (15501803, 2, [7750901]),
     (13435399, 2, [746411]),
     (13332023, 2, [619, 89]),
     (7750901, 2, [77509]),
     (5270987, 2, [22147]),
     (3745487, 2, [1872743]),
     (3088537, 2, [11699]),
     (2914687, 2, [839, 3]),
     (2746481, 2, [3121]),
     (1872743, 2, [127, 73]),
     (1641361, 2, [977, 3]),
     (1390993, 2, [28979]),
     (1314023, 2, [2749]),
     (1125941, 2, [2963]),
     (1082647, 2, [163, 41]),
     (746411, 2, [10663]),
     (539761, 5, [173, 5]),
     (491167, 2, [2099]),
     (466909, 2, [73, 13]),
     (360187, 2, [347, 2]),
     (217781, 2, [10889]),
     (157867, 2, [317, 2]),
     (81839, 2, [83, 17]),
     (77509, 2, [2153]),
     (77167, 2, [1429]),
     (70451, 2, [1409]),
     (41809, 2, [67, 13]),
     (31181, 2, [1559]),
     (28979, 2, [14489]),
     (22147, 2, [3691]),
     (19141, 2, [29, 5]),
     (14489, 2, [1811]),
     (13799, 2, [6899]),
     (11699, 2, [5849]),
     (10889, 2, [1361]),
     (10663, 2, [1777]),
     (6899, 2, [3449]),
     (6367, 2, [1061]),
     (5849, 3, [43, 2]),
     (4987, 2, [277]),
     (3691, 2, [41, 2]),
     (3583, 2, [199]),
     (3469, 2, [17, 17]),
     (3467, 2, [1733]),
     (3449, 2, [431]),
     (3391, 2, [113]),
     (3301, 3, [5, 5, 3]),
     (3121, 7, [2, 2, 2, 2, 5]),
     (2963, 2, [1481]),
     (2749, 2, [229]),
     (2153, 2, [269]),
     (2099, 2, [1049]),
     (1811, 2, [181]),
     (1777, 3, [37, 3]),
     (1733, 2, [433]),
     (1559, 2, [41]),
     (1481, 2, [37, 5]),
     (1429, 3, [17, 3]),
     (1409, 3, [2, 2, 2, 2, 2, 2]),
     (1361, 2, [17, 5]),
     (1297, 2, [3, 3, 3, 3]),
     (1061, 2, [53]),
     (1049, 2, [131]),
     (1039, 2, [173]),
     (1031, 2, [103]),
     (977, 2, [61]),
     (911, 3, [13, 5]),
     (907, 2, [151]),
     (839, 2, [419]),
     (761, 2, [19, 5]),
     (677, 2, [13, 13]),
     (647, 5, [19, 2]),
     (619, 2, [103]),
     (617, 2, [11, 7]),
     (601, 2, [5, 5]),
     (571, 2, [19, 2]),
     (463, 3, [11, 2]),
     (433, 3, [3, 3, 3]),
     (431, 2, [43]),
     (419, 2, [19, 2]),
     (401, 2, [5, 5]),
     (379, 2, [3, 3, 3]),
     (347, 2, [173]),
     (317, 2, [79]),
     (277, 2, [23]),
     (269, 2, [67]),
     (229, 2, [19]),
     (199, 3, [11, 2]),
     (181, 2, [3, 3, 2]),
     (173, 2, [43]),
     (163, 2, [3, 3, 3]),
     (151, 3, [5, 5]),
     (131, 2, [13]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (103, 2, [17]),
     (89, 2, [11]),
     (83, 2, [41]),
     (79, 2, [13]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (67, 2, [11]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (37, 2, [3, 3]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case46 : Irreducible (P 46 + 1) := by
  apply certify (by decide) 235 (by decide) 5
    (.pair (.pair (.pair (.pair (.atom 169145005496461 5) (.atom 4798146740504165821194666972167104737371461 1)) (.pair (.atom 190564663272528705623 3) (.atom 278439451 8))) (.pair (.pair (.atom 171016000167656358944813 1) (.pair (.atom 59 22) (.atom 55773811 4))) (.pair (.pair (.atom 176327211000015516593841628585951336211 0) (.atom 38593839958757761 1)) (.pair (.atom 139 14) (.pair (.atom 1154353 4) (.atom 521 10)))))) (.pair (.pair (.pair (.pair (.atom 168425226537751 1) (.pair (.atom 1378832827 2) (.atom 12740592916063 1))) (.pair (.atom 7033736996254768301358697 0) (.pair (.atom 157702042204607166145027 0) (.atom 163938233009 1)))) (.pair (.pair (.pair (.atom 1376931252566091588521 0) (.atom 9013231 2)) (.pair (.atom 13789 4) (.atom 3575317 2))) (.pair (.pair (.atom 2 64) (.atom 19 14)) (.pair (.atom 53 10) (.atom 433 6))))) (.pair (.pair (.pair (.pair (.atom 11261 3) (.atom 1321 4)) (.pair (.atom 121633 2) (.pair (.atom 127 6) (.atom 19612231 1)))) (.pair (.pair (.atom 4421 3) (.atom 233113921468403 0)) (.pair (.atom 7 16) (.pair (.atom 55171 2) (.atom 10346983 1))))) (.pair (.pair (.pair (.atom 2707 3) (.pair (.atom 19381 2) (.atom 1668721 1))) (.pair (.atom 2355359388271 0) (.pair (.atom 806026080721 0) (.atom 159937 1)))) (.pair (.pair (.pair (.atom 10549827949 0) (.atom 3 20)) (.pair (.atom 11 8) (.atom 73 4))) (.pair (.pair (.atom 31 5) (.atom 853 2)) (.pair (.atom 109948051 0) (.pair (.atom 44686891 0) (.atom 43201 0)))))))))
    [(4798146740504165821194666972167104737371461, 2, [168425226537751, 55773811]),
     (176327211000015516593841628585951336211, 2, [4583427304084253069, 5]),
     (7033736996254768301358697, 2, [569004187553, 7]),
     (171016000167656358944813, 2, [228631016266920265969]),
     (157702042204607166145027, 2, [3754810528681123003453]),
     (3754810528681123003453, 2, [164158914421]),
     (1376931252566091588521, 2, [1011037031, 19225013]),
     (228631016266920265969, 2, [5239984787929049]),
     (190564663272528705623, 2, [1473420292739]),
     (4583427304084253069, 2, [6884207609]),
     (38593839958757761, 2, [9009842363]),
     (5239984787929049, 2, [783569, 101]),
     (233113921468403, 2, [50088938863]),
     (169145005496461, 3, [433, 139, 127, 3]),
     (168425226537751, 3, [47, 47, 47, 5, 5, 5]),
     (12740592916063, 2, [1128884717]),
     (2355359388271, 2, [46539407]),
     (1473420292739, 2, [87714031]),
     (806026080721, 2, [1233361]),
     (569004187553, 2, [624149, 31]),
     (164158914421, 2, [70051, 3, 3]),
     (163938233009, 2, [11197, 41]),
     (50088938863, 2, [8348156477]),
     (10549827949, 2, [2417, 43]),
     (9009842363, 2, [4504921181]),
     (8348156477, 2, [11160637]),
     (6884207609, 2, [860525951]),
     (4504921181, 2, [2230159]),
     (1378832827, 2, [93001]),
     (1128884717, 2, [9103909]),
     (1011037031, 2, [186883]),
     (860525951, 2, [401, 167]),
     (278439451, 2, [23497]),
     (109948051, 2, [3541, 23]),
     (87714031, 2, [1847, 1583]),
     (55773811, 2, [1327, 3, 3]),
     (46539407, 5, [6553, 2]),
     (44686891, 2, [1283, 43]),
     (19612231, 2, [577, 11]),
     (19225013, 2, [49549]),
     (11160637, 2, [54709]),
     (10346983, 2, [19, 19, 17]),
     (9103909, 2, [4057]),
     (9013231, 2, [137, 43]),
     (3575317, 2, [743, 3]),
     (2230159, 2, [1831]),
     (1668721, 2, [409, 5]),
     (1233361, 2, [571, 5]),
     (1154353, 2, [24049]),
     (783569, 2, [48973]),
     (624149, 2, [22291]),
     (186883, 2, [31147]),
     (159937, 5, [2, 2, 2, 2, 2, 2, 17]),
     (121633, 2, [181, 3]),
     (93001, 2, [5, 5, 5, 3]),
     (70051, 2, [467]),
     (55171, 2, [613]),
     (54709, 2, [97, 3]),
     (49549, 2, [4129]),
     (48973, 2, [53, 7]),
     (43201, 13, [2, 2, 2, 2, 2, 2, 5]),
     (31147, 2, [179]),
     (24049, 2, [167]),
     (23497, 2, [89, 3]),
     (22291, 2, [743]),
     (19381, 2, [19, 17]),
     (13789, 2, [383]),
     (11261, 2, [563]),
     (11197, 2, [311]),
     (6553, 7, [13, 7]),
     (4421, 2, [17, 2, 2]),
     (4129, 3, [43, 3]),
     (4057, 2, [13, 13]),
     (3541, 3, [59, 3]),
     (2707, 2, [41, 2]),
     (2417, 2, [151]),
     (1847, 2, [71]),
     (1831, 2, [61]),
     (1583, 2, [113]),
     (1327, 3, [17, 3]),
     (1321, 3, [11, 5]),
     (1283, 2, [641]),
     (853, 2, [71]),
     (743, 2, [53]),
     (641, 3, [2, 2, 2, 2, 2]),
     (613, 2, [17, 2]),
     (577, 5, [2, 2, 2, 2, 2]),
     (571, 2, [19, 2]),
     (563, 2, [281]),
     (521, 2, [13, 5]),
     (467, 2, [233]),
     (433, 3, [3, 3, 3]),
     (409, 2, [17, 3]),
     (401, 2, [5, 5]),
     (383, 2, [191]),
     (311, 2, [31]),
     (281, 3, [2, 2, 2, 5]),
     (233, 2, [29]),
     (191, 2, [19]),
     (181, 2, [3, 3, 2]),
     (179, 2, [89]),
     (167, 2, [83]),
     (151, 3, [5, 5]),
     (139, 2, [23]),
     (137, 2, [17]),
     (127, 3, [3, 3, 2]),
     (113, 3, [2, 2, 2, 2]),
     (101, 2, [5, 5]),
     (97, 5, [2, 2, 2, 2]),
     (89, 2, [11]),
     (83, 2, [41]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (47, 2, [23]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma case47 : Irreducible (P 47 + 1) := by
  apply certify (by decide) 13 (by decide) 26
    (.pair (.pair (.pair (.pair (.atom 30941 8) (.atom 5229043 5)) (.pair (.atom 1609669 4) (.atom 61 14))) (.pair (.pair (.atom 15798461357509 1) (.pair (.atom 2997534286720771645924621 0) (.atom 17551032119981679046729 0))) (.pair (.pair (.atom 128011456717 1) (.atom 7 25)) (.pair (.atom 14281 4) (.atom 104422877883960436477 0))))) (.pair (.pair (.pair (.pair (.atom 617886851384381281 0) (.atom 407865361 1)) (.pair (.atom 18041 3) (.pair (.atom 157 6) (.atom 17 10)))) (.pair (.pair (.atom 2411 3) (.pair (.atom 23161037562937 0) (.atom 28393 2))) (.pair (.atom 22079 2) (.pair (.atom 2714377 1) (.atom 2 41))))) (.pair (.pair (.pair (.atom 859 3) (.pair (.atom 54165939703 0) (.atom 419 3))) (.pair (.pair (.atom 3 20) (.atom 5 12)) (.pair (.atom 815702161 0) (.pair (.atom 28325071 0) (.atom 937 1))))) (.pair (.pair (.pair (.atom 641 1) (.pair (.atom 601 1) (.atom 547 1))) (.pair (.pair (.atom 23 3) (.atom 443 1)) (.pair (.atom 421 1) (.atom 53 2)))) (.pair (.pair (.pair (.atom 337 1) (.atom 271 1)) (.pair (.atom 29 2) (.atom 11 3))) (.pair (.pair (.atom 103 1) (.atom 43 1)) (.pair (.pair (.atom 701 0) (.atom 463 0)) (.pair (.atom 19 1) (.atom 31 0)))))))))
    [(2997534286720771645924621, 2, [931512817, 3593]),
     (17551032119981679046729, 23, [3797, 2411, 13, 11, 2, 2, 2, 7, 3]),
     (104422877883960436477, 2, [1609669, 937, 13]),
     (617886851384381281, 2, [407865361, 3]),
     (23161037562937, 7, [28393, 13, 13, 7]),
     (15798461357509, 2, [77443438027]),
     (128011456717, 2, [30941, 13]),
     (77443438027, 2, [3516001]),
     (54165939703, 2, [17666647]),
     (931512817, 2, [497603]),
     (815702161, 2, [13, 13, 13, 13]),
     (407865361, 2, [14281, 3]),
     (28325071, 2, [314723]),
     (17666647, 2, [367, 71]),
     (5229043, 2, [157, 61]),
     (3516001, 7, [293, 2, 2, 2]),
     (2714377, 2, [151, 107]),
     (1609669, 2, [733, 2]),
     (497603, 2, [35543]),
     (314723, 2, [4253]),
     (35543, 2, [1367]),
     (30941, 2, [17, 13]),
     (28393, 2, [13, 13]),
     (22079, 7, [83, 2]),
     (18041, 3, [41, 5]),
     (14281, 19, [17, 2, 2, 2]),
     (4253, 2, [1063]),
     (3797, 2, [73]),
     (3593, 2, [449]),
     (2411, 2, [241]),
     (1367, 2, [683]),
     (1063, 2, [59]),
     (937, 5, [13, 2, 2]),
     (859, 2, [13, 3]),
     (733, 2, [61]),
     (701, 2, [5, 5, 2]),
     (683, 3, [31]),
     (641, 3, [2, 2, 2, 2, 2]),
     (601, 2, [5, 5]),
     (547, 2, [13, 2]),
     (463, 3, [11, 2]),
     (449, 3, [2, 2, 2, 2, 2]),
     (443, 2, [17, 2]),
     (421, 2, [7, 3]),
     (419, 2, [19, 2]),
     (367, 2, [61]),
     (337, 10, [2, 2, 2, 2, 3]),
     (293, 2, [73]),
     (271, 2, [3, 3, 3]),
     (241, 7, [2, 2, 2, 2]),
     (157, 2, [13]),
     (151, 3, [5, 5]),
     (107, 2, [53]),
     (103, 2, [17]),
     (83, 2, [41]),
     (73, 2, [3, 3]),
     (71, 7, [7, 2]),
     (61, 2, [5, 3]),
     (59, 2, [29]),
     (53, 2, [13]),
     (43, 2, [7]),
     (41, 3, [2, 2, 2]),
     (31, 3, [5, 2]),
     (29, 2, [7]),
     (23, 2, [11]),
     (19, 2, [3, 3]),
     (17, 3, [2, 2, 2]),
     (13, 2, [2, 2]),
     (11, 2, [5]),
     (7, 2, [3]),
     (5, 2, [2, 2]),
     (3, 2, [2])]
  apply Factors.split_and
  · decide +kernel
  apply Factors.test_pair
  all_goals decide +kernel

end Value

set_option maxHeartbeats 2000000 in
lemma below_cutoff {n : ℕ} (hn : 0 < n) (hs : n ≤ 56) : Irreducible (P n + 1) := by
  interval_cases n
  · exact case_one
  · exact case_two
  · exact case_three
  · exact Value.case4
  · exact Value.case5
  · exact Value.case6
  · exact Value.case7
  · exact Value.case8
  · exact Value.case9
  · exact Value.case10
  · exact Value.case11
  · exact Value.case12
  · exact Value.case13
  · exact Value.case14
  · exact Value.case15
  · exact Value.case16
  · exact Value.case17
  · exact Value.case18
  · exact Value.case19
  · exact Value.case20
  · exact Value.case21
  · exact Value.case22
  · exact Value.case23
  · exact Value.case24
  · exact Value.case25
  · exact Value.case26
  · exact Value.case27
  · exact Value.case28
  · exact Value.case29
  · exact Value.case30
  · exact Value.case31
  · exact Value.case32
  · exact Value.case33
  · exact Value.case34
  · exact Value.case35
  · exact Value.case36
  · exact Value.case37
  · exact Value.case38
  · exact Value.case39
  · exact Value.case40
  · exact Value.case41
  · exact Value.case42
  · exact Value.case43
  · exact Value.case44
  · exact Value.case45
  · exact Value.case46
  · exact Value.case47
  · exact Value.case48
  · exact Value.case49
  · exact Value.case50
  · exact Value.case51
  · exact Value.case52
  · exact Value.case53
  · exact Value.case54
  · exact Value.case55
  · exact Value.case56

namespace Disk

/-- The divided difference, extended to the diagonal. -/
def diff (a b : ℂ) (p : ℂ[X]) :=
  if a = b then p.derivative.eval a else (p.eval a - p.eval b) / (a - b)

lemma diff_mul (a b : ℂ) (p q : ℂ[X]) :
    diff a b (p * q) = p.eval a * diff a b q + diff a b p * q.eval b := by
  by_cases h : a = b
  · subst b
    simp [diff, derivative_mul, add_comm]
  · simp only [diff, if_neg h, eval_mul]
    ring

lemma diff_linear (a b c : ℂ) : diff a b (X - C c) = 1 := by
  by_cases h : a = b
  · simp [diff, h]
  · simp only [diff, if_neg h, eval_sub, eval_X, eval_C, sub_sub_sub_cancel_right]
    exact div_self (sub_ne_zero.mpr h)

lemma diff_add_one (a b : ℂ) (p : ℂ[X]) : diff a b (p + 1) = diff a b p := by
  simp [diff]

/-- Appending a root far from a and b adds at most two units to the
relative divided difference, measured in units of δ⁻¹. -/
lemma append_bound {a b c : ℂ} {p : ℂ[X]} {m δ : ℝ}
    (hm : 0 ≤ m) (hδ : 0 < δ) (hc : δ ≤ ‖a - c‖)
    (ht : 2 * m * ‖a - b‖ ≤ δ)
    (hp : δ * ‖diff a b p‖ ≤ 2 * m * ‖p.eval a‖) :
    δ * ‖diff a b (p * (X - C c))‖ ≤ 2 * (m + 1) * ‖(p * (X - C c)).eval a‖ := by
  rw [diff_mul, diff_linear, mul_one, eval_mul, eval_sub, eval_sub, eval_X, eval_X,
    eval_C, eval_C, norm_mul]
  have hbc : ‖b - c‖ ≤ ‖a - c‖ + ‖a - b‖ := by
    calc
      _ = ‖(a - c) - (a - b)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  calc
    _ ≤ δ * (‖p.eval a‖ + ‖diff a b p‖ * ‖b - c‖) := by
      rw [← norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ.le
    _ = δ * ‖p.eval a‖ + (δ * ‖diff a b p‖) * ‖b - c‖ := by ring
    _ ≤ δ * ‖p.eval a‖ + (2 * m * ‖p.eval a‖) * (‖a - c‖ + ‖a - b‖) := by gcongr
    _ = (δ + 2 * m * ‖a - b‖) * ‖p.eval a‖ + 2 * m * (‖p.eval a‖ * ‖a - c‖) := by ring
    _ ≤ (2 * ‖a - c‖) * ‖p.eval a‖ + 2 * m * (‖p.eval a‖ * ‖a - c‖) := by
      gcongr
      linarith
    _ = _ := by ring

lemma product_bound {a b : ℂ} {δ : ℝ} (hδ : 0 < δ) (s : Multiset ℂ)
    (hs : ∀ c ∈ s, δ ≤ ‖a - c‖) (ht : 2 * s.card * ‖a - b‖ ≤ δ) :
    δ * ‖diff a b (s.map fun c ↦ X - C c).prod‖ ≤
      2 * s.card * ‖((s.map fun c ↦ X - C c).prod).eval a‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [diff]
  | cons c s ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one] at ht
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C c),
      Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    apply append_bound (by positivity) hδ (hs c (by simp)) (by linarith [norm_nonneg (a - b)])
    exact ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)) (by linarith [norm_nonneg (a - b)])

lemma cannot_meet_both {a b c : ℂ} {δ : ℝ} (hδ : 0 < δ) (s : Multiset ℂ)
    (hs : ∀ x ∈ s, δ ≤ ‖a - x‖) (ht : 2 * s.card * ‖a - b‖ ≤ δ)
    (hb : 2 * s.card * ‖b - c‖ < δ) (u v : ℂ[X])
    (hu : u.eval a = 0) (hv : v.eval b = 0)
    (he : u * v = (s.map fun x ↦ X - C x).prod * (X - C c) + 1) : False := by
  let p := (s.map fun x ↦ X - C x).prod
  change u * v = p * (X - C c) + 1 at he
  have ha : p.eval a ≠ 0 := by
    intro e
    have hh := congrArg (eval a) he
    simp [hu, e] at hh
  have he' := congrArg (diff a b) he
  rw [diff_mul, hu, hv, zero_mul, mul_zero, zero_add, diff_add_one,
    diff_mul, diff_linear, mul_one, eval_sub, eval_X, eval_C] at he'
  have hn : ‖p.eval a‖ = ‖diff a b p‖ * ‖b - c‖ := by
    rw [add_eq_zero_iff_eq_neg.mp he'.symm, norm_neg, norm_mul]
  have hbound : δ * ‖diff a b p‖ ≤ 2 * s.card * ‖p.eval a‖ := product_bound hδ s hs ht
  have hp := norm_pos_iff.mpr ha
  apply lt_irrefl (δ * ‖p.eval a‖)
  calc
    δ * ‖p.eval a‖ = (δ * ‖diff a b p‖) * ‖b - c‖ := by rw [mul_assoc, ← hn]
    _ ≤ 2 * s.card * ‖p.eval a‖ * ‖b - c‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    _ = (2 * s.card * ‖b - c‖) * ‖p.eval a‖ := by ring
    _ < δ * ‖p.eval a‖ := mul_lt_mul_of_pos_right hb hp

/-- A nontrivial m-th root cannot lie closer to 1 than 1/m.
Average the differences from all its powers. -/
lemma separation_one {m : ℕ} {x : ℂ} (hm : 0 < m) (hx : x ^ m = 1) (hne : x ≠ 1) :
    1 ≤ (m : ℝ) * ‖x - 1‖ := by
  have h0 : ∑ i ∈ range m, x ^ i = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, hx, sub_self]
  have h1 := Complex.norm_eq_one_of_pow_eq_one hx hm.ne'
  have hb (i : ℕ) : ‖x ^ i - 1‖ ≤ (i : ℝ) * ‖x - 1‖ := by
    rw [← geom_sum_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [norm_pow, h1] using norm_sum_le (range i) (fun j ↦ x ^ j)
  have he : ∑ i ∈ range m, (x ^ i - 1) = -(m : ℂ) := by
    rw [sum_sub_distrib, h0]
    simp
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by positivity)
  calc
    _ = ‖∑ i ∈ range m, (x ^ i - 1)‖ := by rw [he]; simp
    _ ≤ ∑ i ∈ range m, ‖x ^ i - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range m, (m : ℝ) * ‖x - 1‖ := by
      apply sum_le_sum
      intro i hi
      exact (hb i).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_range.mp hi).le) (norm_nonneg _))
    _ = _ := by simp

lemma separation {d k n : ℕ} {c x : ℂ} (hd : 0 < d) (hk : 0 < k)
    (hdn : d ≤ n) (hkn : k ≤ n) (hc : c ^ d = 1) (hx : x ^ k = 1) (hne : x ≠ c) :
    1 ≤ (n : ℝ) ^ 2 * ‖c - x‖ := by
  have hc1 := Complex.norm_eq_one_of_pow_eq_one hc hd.ne'
  have hc0 : c ≠ 0 := norm_pos_iff.mp (by rw [hc1]; norm_num)
  have hy : (x / c) ^ (d * k) = 1 := by
    rw [div_pow, pow_mul c, hc, one_pow, Nat.mul_comm, pow_mul, hx, one_pow, div_one]
  have h := separation_one (Nat.mul_pos hd hk) hy (mt (div_eq_one_iff_eq hc0).mp hne)
  rw [div_sub_one hc0, norm_div, hc1, div_one, norm_sub_rev x c] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (by rw [sq]; exact_mod_cast Nat.mul_le_mul hdn hkn) (norm_nonneg _))

def geom (d : ℕ) : ℂ[X] := ∑ i ∈ range d, X ^ i

lemma geom_order {d : ℕ} {x : ℂ} (h : (geom d).eval x = 0) : x ^ d = 1 := by
  have he := congrArg (eval x) (geom_sum_mul (X : ℂ[X]) d)
  change (geom d * (X - 1)).eval x = _ at he
  rw [eval_mul, h, zero_mul, eval_sub, eval_pow, eval_X, eval_one] at he
  exact sub_eq_zero.mp he.symm

lemma simple_geom {d : ℕ} {c : ℂ} (hd : 1 < d) (hc : IsPrimitiveRoot c d) :
    ∃ q : ℂ[X], geom d = q * (X - C c) ∧ q.eval c ≠ 0 := by
  have h0 : (geom d).eval c = 0 := by
    simpa only [geom, eval_finsetSum, eval_pow, eval_X] using hc.geom_sum_eq_zero hd
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show IsRoot (geom d) c from h0)
  rw [mul_comm] at hq
  refine ⟨q, hq, ?_⟩
  intro he
  have hid : geom d * (X - 1) = X ^ d - 1 := geom_sum_mul _ _
  have e := congrArg (fun p : ℂ[X] ↦ p.derivative.eval c) hid
  have hc0 := hc.ne_zero (by omega)
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp [hq, derivative_mul, derivative_X_pow, he, hd0, hc0] at e

def poly (n : ℕ) := (P n).map (algebraMap ℤ ℂ)

lemma poly_prod (n : ℕ) : poly n = ∏ i ∈ range n, geom (i + 1) := by
  simp [poly, P, geom, Polynomial.map_prod, Polynomial.map_sum]

lemma root_order {n : ℕ} {x : ℂ} (h : (poly n).eval x = 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ x ^ k = 1 := by
  rw [poly_prod, eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, hi, he⟩ := h
  exact ⟨i + 1, Nat.succ_pos _, mem_range.mp hi, geom_order he⟩

lemma simple_center {d n : ℕ} {c : ℂ} (hd : 1 < d) (hdn : d ≤ n)
    (hn : n < 2 * d) (hc : IsPrimitiveRoot c d) :
    ∃ q : ℂ[X], poly n = q * (X - C c) ∧ q.eval c ≠ 0 := by
  obtain ⟨q, hq, hq0⟩ := simple_geom hd hc
  let r := ∏ i ∈ (range n).erase (d - 1), geom (i + 1)
  have hr : r.eval c ≠ 0 := by
    unfold r
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi he
    obtain ⟨hne, hi'⟩ := mem_erase.mp hi
    have hi0 := mem_range.mp hi'
    obtain ⟨k, hk⟩ := (hc.pow_eq_one_iff_dvd _).mp (geom_order he)
    rcases k with _ | _ | k
    · simp at hk
    · simp only [zero_add, mul_one] at hk
      omega
    · have hle : 2 * d ≤ d * (k + 1 + 1) := by
        rw [mul_comm 2 d]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
  refine ⟨r * q, ?_, by rw [eval_mul]; exact mul_ne_zero hr hq0⟩
  rw [poly_prod, ← prod_erase_mul (range n) (fun i ↦ geom (i + 1))
    (mem_range.mpr (show d - 1 < n by omega)), Nat.sub_add_cancel (by omega : 1 ≤ d),
    hq, ← mul_assoc]

/-- It suffices that the radius times 8 n^4 is at most one. -/
lemma disk_bounds {n m r : ℝ} (hn : 1 ≤ n) (_hm : 0 ≤ m) (hm' : m ≤ n ^ 2)
    (hr : 0 ≤ r) (hr' : 8 * n ^ 4 * r ≤ 1) :
    r ≤ 1 / (2 * n ^ 2) ∧ 2 * m * (r + r) ≤ 1 / (2 * n ^ 2) ∧
    2 * m * r < 1 / (2 * n ^ 2) := by
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hp : 0 < 2 * n ^ 2 := by linarith
  have hmr : 8 * m * n ^ 2 * r ≤ 1 := by
    calc
      _ ≤ 8 * n ^ 2 * n ^ 2 * r := by gcongr
      _ = 8 * n ^ 4 * r := by ring
      _ ≤ _ := hr'
  have hnr : 8 * 1 * n ^ 2 * r ≤ 1 := by
    calc
      _ ≤ 8 * n ^ 2 * n ^ 2 * r := by gcongr
      _ = 8 * n ^ 4 * r := by ring
      _ ≤ _ := hr'
  rw [le_div_iff₀ hp, le_div_iff₀ hp, lt_div_iff₀ hp]
  constructor
  · linarith
  constructor <;> linarith

def Miss (n : ℕ) (c : ℂ) (u : ℤ[X]) : Prop :=
  ∀ a : ℂ, aeval a u = 0 → 1 / (n : ℝ) ^ 6 < ‖a - c‖

theorem misses_one {d n : ℕ} (hn3 : 3 ≤ n) {c : ℂ} (hd : 1 < d) (hdn : d ≤ n)
    (hn : n < 2 * d) (hc : IsPrimitiveRoot c d) {u v : ℤ[X]} (huv : u * v = P n + 1) :
    Miss n c u ∨ Miss n c v := by
  by_contra h
  obtain ⟨hu, hv⟩ := not_or.mp h
  unfold Miss at hu hv
  push Not at hu hv
  obtain ⟨a, ha, ha'⟩ := hu
  obtain ⟨b, hb, hb'⟩ := hv
  obtain ⟨q, hq, hq0⟩ := simple_center hd hdn hn hc
  have hp : (poly n).Monic := (monic_P n).map _
  have hmon : q.Monic := (monic_X_sub_C c).of_mul_monic_right (hq ▸ hp)
  have hcard : q.roots.card ≤ (P n).natDegree := by
    calc
      _ ≤ q.natDegree := card_roots' _
      _ ≤ (poly n).natDegree := natDegree_le_of_dvd ⟨_, hq⟩ hp.ne_zero
      _ = _ := (monic_P n).natDegree_map _
  have hsize : (q.roots.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hl : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
    rw [← degree_P] at hl
    rw [sq]
    exact_mod_cast (show q.roots.card ≤ n * n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hr : 8 * (n : ℝ) ^ 4 * (1 / (n : ℝ) ^ 6) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul,
      show (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * n ^ 4 by ring]
    have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have ht : (3 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
    exact mul_le_mul_of_nonneg_right (by norm_num at ht; linarith) (by positivity)
  obtain ⟨hr1, hr2, hr3⟩ := disk_bounds (by linarith : (1 : ℝ) ≤ n)
    (by positivity) hsize (by positivity) hr
  refine cannot_meet_both (a := a) (b := b) (c := c) (δ := 1 / (2 * (n : ℝ) ^ 2))
    (by positivity) q.roots ?_ ?_ ?_ (u.map (algebraMap ℤ ℂ)) (v.map (algebraMap ℤ ℂ))
    (by rw [eval_map_algebraMap]; exact ha) (by rw [eval_map_algebraMap]; exact hb) ?_
  · intro x hx
    have hx0 : q.eval x = 0 := (mem_roots hmon.ne_zero).mp hx
    have hne : x ≠ c := by rintro rfl; contradiction
    obtain ⟨k, hk, hkn, hxk⟩ := root_order (n := n) (x := x) (by rw [hq, eval_mul, hx0, zero_mul])
    have hs := separation (by omega : 0 < d) hk hdn hkn hc.pow_eq_one hxk hne
    have hl : 2 * (1 / (2 * (n : ℝ) ^ 2)) ≤ ‖c - x‖ := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    have ht : ‖c - x‖ ≤ ‖a - c‖ + ‖a - x‖ := by
      simpa only [norm_sub_rev c a] using norm_sub_le_norm_sub_add_norm_sub c a x
    linarith
  · apply le_trans _ hr2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le_norm_sub_add_norm_sub a c b).trans
      (add_le_add ha' (by rw [norm_sub_rev]; exact hb'))
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb' (by positivity)) hr3
  · rw [← Polynomial.map_mul, huv, Polynomial.map_add, Polynomial.map_one,
      ← (IsAlgClosed.splits q).eq_prod_roots_of_monic hmon, ← hq]
    rfl

end Disk

end
noncomputable section

namespace Phase

open Real

/-- Angles in turns. -/
def turn (t : ℝ) := Complex.exp ((t : ℂ) * (2 * π * Complex.I))

lemma turn_pow (t : ℝ) (k : ℕ) : turn t ^ k = turn (k * t) := by
  unfold turn
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc (k : ℂ) (t : ℂ)]

lemma turns_eq {s t : ℝ} (h : turn s = turn t) : ∃ k : ℤ, s - t = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_sub, Complex.ofReal_intCast]
  apply mul_right_cancel₀ (show (2 : ℂ) * π * Complex.I ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero)) Complex.I_ne_zero)
  rw [sub_mul, hk, add_sub_cancel_left]

lemma root_turn (d : ℕ) : turn (1 / d) = firstRoot d := by
  unfold turn firstRoot
  congr 1
  push_cast
  ring

def ratio (u : ℤ[X]) (z : ℂ) := aeval z u.reverse / aeval z u

lemma ratio_power {n d : ℕ} (hn : 3 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    {u v : ℤ[X]} (huv : u * v = P n + 1) :
    ∃ j : ℕ, ∀ z : ℂ, z ^ d = 1 → ratio u z = z ^ j := by
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨j, _, hj⟩ := Cyclic.common_exponent hdn huv
  refine ⟨j, fun z hz ↦ ?_⟩
  have hu : aeval z u ≠ 0 := by
    intro he
    apply no_torsion hn hd hz
    rw [← huv, map_mul, he, zero_mul]
  rw [ratio, hj ℂ _ hz, mul_div_cancel_right₀ _ hu]

/-- Three successive orders, each determined by its even-order restrictions. -/
def Good (d : ℕ) : Prop := Even d ∨
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ Nat.Coprime a b ∧ a * b = d

def late (n : ℕ) :=
  if (n - 57) / 90 % 5 = 3 then (n - 57) / 90 - 1 else (n - 57) / 90

def start (n : ℕ) :=
  if n ≤ 76 then 55 else if n ≤ 103 then 75 else if n ≤ 128 then 93 else
  if n ≤ 161 then 117 else if n ≤ 219 then 159 else if n ≤ 299 then 217 else
  if n ≤ 410 then 297 else if n ≤ 559 then 405 else if n ≤ 764 then 553 else
  55 + 90 * late n

def orderAt (n i : ℕ) := start n + i
def angle (_n _i : ℕ) : ℝ := 1 / 2

lemma start_info {n : ℕ} (hn : 57 ≤ n) :
    55 ≤ start n ∧ 55 * n ≤ 76 * start n ∧ start n + 2 ≤ n ∧ Odd (start n) := by
  rw [Nat.odd_iff]
  unfold start late
  split_ifs <;> omega

lemma orderGood {n i : ℕ} (hn : 57 ≤ n) (hi : i < 3) : Good (orderAt n i) := by
  have ho := (start_info hn).2.2.2
  have h : Good (start n) ∧ Good (start n + 2) := by
    unfold start
    split
    · exact ⟨.inr ⟨5, 11, by decide, by decide, by decide, by decide⟩,
        .inr ⟨3, 19, by decide, by decide, by decide, by decide⟩⟩
    split
    · exact ⟨.inr ⟨3, 25, by decide, by decide, by decide, by decide⟩,
        .inr ⟨7, 11, by decide, by decide, by decide, by decide⟩⟩
    split
    · exact ⟨.inr ⟨3, 31, by decide, by decide, by decide, by decide⟩,
        .inr ⟨5, 19, by decide, by decide, by decide, by decide⟩⟩
    split
    · exact ⟨.inr ⟨9, 13, by decide, by decide, by decide, by decide⟩,
        .inr ⟨7, 17, by decide, by decide, by decide, by decide⟩⟩
    split
    · exact ⟨.inr ⟨3, 53, by decide, by decide, by decide, by decide⟩,
        .inr ⟨7, 23, by decide, by decide, by decide, by decide⟩⟩
    split
    · exact ⟨.inr ⟨7, 31, by decide, by decide, by decide, by decide⟩,
        .inr ⟨3, 73, by decide, by decide, by decide, by decide⟩⟩
    split
    · exact ⟨.inr ⟨27, 11, by decide, by decide, by decide, by decide⟩,
        .inr ⟨13, 23, by decide, by decide, by decide, by decide⟩⟩
    split
    · exact ⟨.inr ⟨81, 5, by decide, by decide, by decide, by decide⟩,
        .inr ⟨11, 37, by decide, by decide, by decide, by decide⟩⟩
    split
    · exact ⟨.inr ⟨7, 79, by decide, by decide, by decide, by decide⟩,
        .inr ⟨3, 185, by decide, by decide, by decide, by decide⟩⟩
    have hk : late n % 5 ≠ 3 := by unfold late; split <;> omega
    refine ⟨.inr ⟨5, 11 + 18 * late n, by decide, by omega, ?_, by omega⟩,
      .inr ⟨3, 19 + 30 * late n, by decide, by omega, ?_, by omega⟩⟩
    · rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
      omega
    · rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
      omega
  interval_cases i
  · exact h.1
  · apply Or.inl
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at ho
    unfold orderAt
    omega
  · exact h.2

lemma orders {n i : ℕ} (hn : 57 ≤ n) (hi : i < 3) :
    1 < orderAt n i ∧ orderAt n i ≤ n ∧ n < 2 * orderAt n i := by
  obtain ⟨h₀, h₁, h₂, _⟩ := start_info hn
  unfold orderAt
  omega

lemma apart {n i j : ℕ} (hn : 57 ≤ n) (hij : i < j) (hj : j < 3) :
    Nat.Coprime (orderAt n i) (orderAt n j) := by
  unfold orderAt
  have ho := (start_info hn).2.2.2
  rcases (show j = i + 1 ∨ i = 0 ∧ j = 2 by omega) with he | ⟨rfl, rfl⟩
  · rw [he, ← add_assoc]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  · rw [Nat.add_zero]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ho)

def scale (n i : ℕ) := (n : ℝ) * (2 * π / orderAt n i) ^ 2

lemma scale_anti {n i j : ℕ} (hn : 57 ≤ n) (hij : i ≤ j) : scale n j ≤ scale n i := by
  have hd : 0 < orderAt n i := by unfold orderAt; have := (start_info hn).1; omega
  unfold scale
  gcongr
  unfold orderAt
  omega

lemma order_limits {n : ℕ} (hn : 57 ≤ n) :
    scale n 0 ≤ 2 ∧ scale n 0 - scale n 2 ≤ 0.074 ∧
      (n : ℝ) ^ 2 / 2 + 28 < (start n : ℝ) ^ 2 := by
  let d := (start n : ℝ)
  have hd : 55 ≤ d := by unfold d; exact_mod_cast (start_info hn).1
  have h₁ : 55 * (n : ℝ) ≤ 76 * d := by unfold d; exact_mod_cast (start_info hn).2.1
  have hp : 0 < d := by linarith
  have hπ : (2 * π) ^ 2 ≤ 40 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hs : (n : ℝ) * (2 * π) ^ 2 ≤ 56 * d := by
    linarith [mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  simp only [scale, orderAt, Nat.add_zero, Nat.cast_add, Nat.cast_ofNat, div_pow]
  change (n : ℝ) * (_ / d ^ 2) ≤ _ ∧ _ - (n : ℝ) * (_ / (d + 2) ^ 2) ≤ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  · have ht : (n : ℝ) * (2 * π) ^ 2 * (4 * d + 4) ≤
        0.074 * d ^ 2 * (d + 2) ^ 2 := by
      have hx : 224 ≤ 0.074 * d * (d + 2) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ 4 * d + 4 by positivity),
        mul_le_mul_of_nonneg_right hx (show 0 ≤ d * (d + 2) by positivity)]
    change n * ((2 * π) ^ 2 / d ^ 2) - n * ((2 * π) ^ 2 / (d + 2) ^ 2) ≤ _
    field_simp
    linarith
  · change _ < d ^ 2
    nlinarith [pow_le_pow_left₀ (by positivity) h₁ 2]

namespace High

open scoped ComplexConjugate

lemma norm_turn (t : ℝ) : ‖turn t‖ = 1 := by
  rw [turn, show (t : ℂ) * (2 * π * Complex.I) =
    Complex.I * (↑(2 * π * t : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal]

lemma turn_sub (s t : ℝ) : turn (s - t) = turn s / turn t := by
  rw [turn, turn, turn, Complex.ofReal_sub, sub_mul, Complex.exp_sub]

lemma half : turn (1 / 2) = -1 := by
  rw [turn, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

lemma reverse_eval (p : ℤ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    aeval z p.reverse = aeval (conj z) p * z ^ p.natDegree := by
  have hc : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  let _ : Invertible (conj z) := ⟨z, hc, by rw [mul_comm, hc]⟩
  have h : aeval z p.reverse * (conj z) ^ p.natDegree = aeval (conj z) p :=
    eval₂_reverse_mul_pow (algebraMap ℤ ℂ) (conj z) p
  rw [← h, mul_assoc, ← mul_pow, mul_comm (conj z), hc, one_pow, mul_one]

lemma conj_eval (p : ℤ[X]) (z : ℂ) : aeval (conj z) p = conj (aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial i a => simp [← C_mul_X_pow_eq_monomial]

lemma near_neg {n : ℕ} (_hn : 57 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (angle n 0) (angle n 2)) : ‖turn t + 1‖ ≤ 1 / 10 := by
  have he : t = 1 / 2 := le_antisymm ht.2 ht.1
  rw [he, half, neg_add_cancel, norm_zero]
  norm_num

end High

namespace Low

open scoped ComplexConjugate

lemma chord_lower {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖turn t - 1‖ := by
  have hπ : |π * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left ht pi_pos.le]
  have h := Real.mul_abs_le_abs_sin hπ
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at h
  rw [turn, show (t : ℂ) * (2 * π * Complex.I) =
    Complex.I * (↑(2 * (π * t) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

lemma nearest {d : ℕ} (hd : 0 < d) {A t err : ℝ}
    (h : d * ‖turn (A / d) - turn t‖ ≤ 4 * err) :
    ∃ x : ℝ, |A - x| ≤ err ∧ turn (x / d) = turn t := by
  let k := round (A / d - t)
  let x := (t + k) * d
  have hx : x / d = t + k := mul_div_cancel_right₀ _ (by positivity : (d : ℝ) ≠ 0)
  have hk : turn (k : ℝ) = 1 := by
    rw [turn, Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I]
  have ht : turn t ≠ 0 := norm_pos_iff.mp (by rw [High.norm_turn]; norm_num)
  refine ⟨x, ?_, ?_⟩
  · have he := chord_lower (abs_sub_round (A / d - t))
    change 4 * |A / d - t - k| ≤ ‖turn (A / d - t - k) - 1‖ at he
    rw [High.turn_sub, hk, div_one, High.turn_sub, div_sub_one ht, norm_div,
      High.norm_turn, div_one] at he
    have he' := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d)).trans h
    have eid : A - x = (d : ℝ) * (A / d - t - k) := by
      unfold x
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]
      ring
    rw [eid, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    linarith
  · have hk' : turn (-(k : ℝ)) = 1 := by
      rw [← Int.cast_neg, turn, Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I]
    rw [hx, show t + (k : ℝ) = t - -(k : ℝ) by ring, High.turn_sub, hk', div_one]

/-- The normalized linear contribution to the reversed ratio. -/
def kernel (a z : ℂ) : ℂ := (1 - z * conj a) / (z - a)

lemma norm_kernel {a z : ℂ} (hz : ‖z‖ = 1) (ha : z ≠ a) : ‖kernel a z‖ = 1 := by
  have hid : 1 - z * conj a = z * conj (z - a) := by
    rw [map_sub, mul_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [kernel, hid, norm_div, norm_mul, hz, one_mul, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha))]

lemma kernel_error {a z : ℂ} (ha : z ≠ a) (ha' : 1 ≠ a) :
    ‖kernel a z - kernel a 1‖ * (‖z - a‖ * ‖1 - a‖) =
      ‖1 - z‖ * |1 - ‖a‖ ^ 2| := by
  have hid : (1 - z * conj a) * (1 - a) - (z - a) * (1 - 1 * conj a) =
      (1 - z) * (1 - a * conj a) := by ring
  rw [kernel, kernel, div_sub_div _ _ (sub_ne_zero.mpr ha) (sub_ne_zero.mpr ha'),
    hid, ← norm_mul (z - a), norm_div,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (mul_ne_zero (sub_ne_zero.mpr ha)
      (sub_ne_zero.mpr ha'))), norm_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

lemma from_center {n d k : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hk : 0 < k)
    (hdn : d ≤ n) (hkn : k ≤ n) {z a c : ℂ} (hz : z ^ d = 1) (hc : c ^ k = 1)
    (hne : z ≠ c) (h : ‖a - c‖ ≤ 1 / (n : ℝ) ^ 6) :
    1 / (2 * (n : ℝ) ^ 2) ≤ ‖z - a‖ := by
  have hs := Disk.separation hk hd hkn hdn hc hz hne
  rw [norm_sub_rev c z] at hs
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ : 1 / (n : ℝ) ^ 6 ≤ 1 / (2 * (n : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [show 6 = 4 + 2 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (by
      have ht : (2 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := by gcongr
      norm_num at ht
      linarith) (by positivity)
  have hs' : 2 * (1 / (2 * (n : ℝ) ^ 2)) ≤ ‖z - c‖ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  linarith [norm_sub_le_norm_sub_add_norm_sub z a c]

lemma close {n d k : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hk : 0 < k)
    (hdn : d ≤ n) (hkn : k ≤ n) {z a c : ℂ} (hz : z ^ d = 1) (hc : c ^ k = 1)
    (hne : z ≠ c) (hne' : 1 ≠ c) (h : ‖a - c‖ ≤ 1 / (n : ℝ) ^ 6) :
    ‖kernel a z - kernel a 1‖ ≤ 12 / (n : ℝ) ^ 4 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hz1 := Complex.norm_eq_one_of_pow_eq_one hz hd.ne'
  have hc1 := Complex.norm_eq_one_of_pow_eq_one hc hk.ne'
  have hzδ := from_center hn hd hk hdn hkn hz hc hne h
  have h1δ := from_center hn hd hk hdn hkn (one_pow d) hc hne' h
  have ha := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hzδ))
  have ha' := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h1δ))
  have h1 : |‖a‖ - 1| ≤ 1 / (n : ℝ) ^ 6 := by
    simpa only [hc1] using (abs_norm_sub_norm_le a c).trans h
  have h2 : ‖a‖ + 1 ≤ 3 := by
    have ht := one_le_pow₀ (show (1 : ℝ) ≤ n by linarith) (n := 6)
    linarith [(abs_le.mp h1).2, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) ht]
  have h3 : |1 - ‖a‖ ^ 2| ≤ 1 / (n : ℝ) ^ 6 * 3 := by
    rw [abs_sub_comm, show ‖a‖ ^ 2 - 1 = (‖a‖ - 1) * (‖a‖ + 1) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + 1)]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  let δ := 1 / (2 * (n : ℝ) ^ 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : ‖1 - z‖ * δ ≤ 2 * (‖z - a‖ * ‖1 - a‖) := by
    have he := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) a z
    rw [norm_sub_rev a z] at he
    linarith [mul_le_mul_of_nonneg_right he hδ.le,
      mul_le_mul_of_nonneg_left hzδ (norm_nonneg (1 - a)),
      mul_le_mul_of_nonneg_left h1δ (norm_nonneg (z - a))]
  apply le_of_mul_le_mul_right _ (mul_pos (hδ.trans_le hzδ) (hδ.trans_le h1δ))
  rw [kernel_error ha ha']
  apply le_of_mul_le_mul_right _ hδ
  rw [mul_right_comm ‖1 - z‖]
  exact (mul_le_mul ht h3 (abs_nonneg _) (by positivity)).trans (by unfold δ; field_simp; linarith)

def rootsOf (u : ℤ[X]) := (u.map (algebraMap ℤ ℂ)).roots

lemma prod_kernel {u : ℤ[X]} (hu : u.Monic) {z : ℂ} (hz : ‖z‖ = 1) :
    ((rootsOf u).map (fun a ↦ kernel a z)).prod = ratio u z := by
  have hprod (s : Multiset ℂ) :
      (s.map (fun a ↦ kernel a z)).prod =
        conj (s.map (z - ·)).prod * z ^ s.card / (s.map (z - ·)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      have ha : 1 - z * conj a = z * conj (z - a) := by
        rw [map_sub, mul_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
        norm_num
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
      rw [kernel, ha, map_mul, pow_succ]
      simp only [div_eq_mul_inv, mul_inv]
      ring
  have hs := IsAlgClosed.splits (u.map (algebraMap ℤ ℂ))
  rw [ratio, High.reverse_eval u hz, High.conj_eval, ← eval_map_algebraMap,
    hs.eval_eq_prod_roots_of_monic (hu.map _), ← hu.natDegree_map (algebraMap ℤ ℂ),
    hs.natDegree_eq_card_roots]
  exact hprod _

lemma telescope (s : Multiset ℂ) (f g : ℂ → ℂ) (r : ℂ → ℝ)
    (h : ∀ a ∈ s, ‖f a‖ = 1 ∧ ‖g a‖ = 1 ∧ ‖f a - g a‖ ≤ r a) :
    ‖(s.map f).prod‖ = 1 ∧ ‖(s.map f).prod - (s.map g).prod‖ ≤ (s.map r).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨ha, hb, hc⟩ := h a (Multiset.mem_cons_self _ _)
    obtain ⟨hp, hq⟩ := ih fun b hbs ↦ h b (Multiset.mem_cons_of_mem hbs)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul, ha, hp, one_mul, true_and]
    rw [show f a * (s.map f).prod - g a * (s.map g).prod =
        (f a - g a) * (s.map f).prod + g a * ((s.map f).prod - (s.map g).prod) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, hp, hb]
    linarith

def removed (n : ℕ) (a : ℂ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ∃ c : ℂ, c ^ k = 1 ∧ 1 ≠ c ∧ ‖1 - a‖ ≤ 1 / 4 ∧ ‖a - c‖ ≤ 1 / (n : ℝ) ^ 6

open Classical in
def tax (n : ℕ) (a : ℂ) : ℝ := if removed n a then 3 / (n : ℝ) ^ 3 else 6 / (n : ℝ) ^ 5

def error (n : ℕ) (u : ℤ[X]) : ℝ := ((rootsOf u).map (tax n)).sum

open Classical in
def clipped (n : ℕ) (a z : ℂ) := if removed n a then kernel a 1 else kernel a z

/-- Replacing each omitted contribution by its initial value changes the
ratio by a controlled amount at every missed sample. -/
lemma approximation {n d : ℕ} (hn : 3 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    {u v : ℤ[X]} (hu : u.Monic) (huv : u * v = P n + 1)
    {z : ℂ} (hz : z ^ d = 1) (hm : Disk.Miss n z u) :
    ‖((rootsOf u).map (fun a ↦ clipped n a z)).prod - ratio u z‖ ≤ 4 / (n : ℝ) * error n u := by
  classical
  have hz1 := Complex.norm_eq_one_of_pow_eq_one hz hd.ne'
  rw [← prod_kernel hu hz1]
  refine (telescope (rootsOf u) (fun a ↦ clipped n a z) (fun a ↦ kernel a z)
    (fun a ↦ 4 / (n : ℝ) * tax n a) ?_).2.trans ?_
  · intro a ha
    have he : aeval a u = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots (hu.map _).ne_zero).mp ha
    have ha1 : ‖a‖ ≠ 1 := by
      intro h
      apply no_unit_root hn h
      rw [← huv, map_mul, he, zero_mul]
    have hza : z ≠ a := by rintro rfl; contradiction
    have h1a : 1 ≠ a := by rintro rfl; exact ha1 (norm_one)
    have hnorm := norm_kernel hz1 hza
    unfold clipped
    split
    · rename_i hr
      obtain ⟨k, hk, hkn, c, hc, hc1, _, hca⟩ := id hr
      have hzc : z ≠ c := by rintro rfl; exact (hm a he).not_ge hca
      refine ⟨norm_kernel norm_one h1a, hnorm, ?_⟩
      rw [norm_sub_rev]
      rw [tax, if_pos hr]
      exact (close (by omega) hd hk hdn hkn hz hc hzc hc1 hca).trans (by
        have hn0 : (0 : ℝ) < n := by positivity
        field_simp; linarith)
    · exact ⟨hnorm, hnorm, by rw [sub_self, norm_zero, tax]; split <;> positivity⟩
  · unfold error
    generalize rootsOf u = s
    clear hm
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
      exact add_le_add_right ih _

theorem sample {n d : ℕ} (hn : 3 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    {u v : ℤ[X]} (hu : u.Monic) (huv : u * v = P n + 1)
    (hm : Disk.Miss n (firstRoot d) u) {A : ℝ}
    (hA : turn (A / d) = ((rootsOf u).map (fun a ↦ clipped n a (firstRoot d))).prod) :
    ∃ x : ℝ, |A - x| ≤ error n u ∧ turn (x / d) = ratio u (firstRoot d) := by
  obtain ⟨j, hj⟩ := ratio_power hn hd hdn huv
  have hz := (primitive_first hd).pow_eq_one
  have ht : turn (j * (1 / (d : ℝ))) = ratio u (firstRoot d) := by
    rw [← turn_pow, root_turn, hj _ hz]
  rw [← ht]
  apply nearest hd
  rw [ht, hA]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ (n : ℝ) * (4 / (n : ℝ) * error n u) := mul_le_mul (by exact_mod_cast hdn)
      (approximation hn hd hdn hu huv hz hm) (norm_nonneg _) hn0.le
    _ = _ := by field_simp

end Low

namespace Rates

open scoped ComplexConjugate
open Low

def τ : ℂ := 2 * π * Complex.I
def rate (a : ℂ) (t : ℝ) : ℝ := (‖a‖ ^ 2 - 1) / ‖turn t - a‖ ^ 2
def integral (a : ℂ) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, rate a r

lemma turn_deriv {f : ℝ → ℝ} {t r : ℝ} (hf : HasDerivAt f r t) :
    HasDerivAt (fun x ↦ turn (f x)) (turn (f t) * (r * τ)) t :=
  (hf.ofReal_comp.mul_const τ).cexp

lemma away {a : ℂ} (ha : ‖a‖ ≠ 1) (t : ℝ) : turn t - a ≠ 0 := by
  apply sub_ne_zero.mpr
  rintro rfl
  exact ha (High.norm_turn _)

lemma kernel_deriv {a : ℂ} (ha : ‖a‖ ≠ 1) (t : ℝ) :
    HasDerivAt (fun r ↦ kernel a (turn r)) (kernel a (turn t) * (rate a t * τ)) t := by
  have ht : HasDerivAt turn (turn t * τ) t := by
    simpa using turn_deriv (hasDerivAt_id' t)
  have hne := away ha t
  have hconj : conj (turn t - a) ≠ 0 :=
    (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hne
  have hid : 1 - turn t * conj a = turn t * conj (turn t - a) := by
    rw [map_sub, mul_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, High.norm_turn]
    norm_num
  convert (ht.mul_const (conj a) |>.const_sub 1).fun_div (ht.sub_const a) hne using 1 <;> try rfl
  unfold kernel rate
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, ← Complex.mul_conj]
  conv_lhs => rw [hid]
  field_simp
  ring

lemma rate_cont {a : ℂ} (ha : ‖a‖ ≠ 1) : Continuous (rate a) := by
  have ht : Continuous turn := by unfold turn; fun_prop
  exact continuous_const.div ((ht.sub continuous_const).norm.pow 2)
    fun t ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (away ha t))

lemma integral_deriv {a : ℂ} (ha : ‖a‖ ≠ 1) (t : ℝ) :
    HasDerivAt (integral a) (rate a t) t :=
  intervalIntegral.integral_hasDerivAt_right ((rate_cont ha).intervalIntegrable _ _)
    (rate_cont ha).aestronglyMeasurable.stronglyMeasurableAtFilter (rate_cont ha).continuousAt

lemma kernel_integral {a : ℂ} (ha : ‖a‖ ≠ 1) (t : ℝ) :
    kernel a (turn t) = kernel a 1 * turn (integral a t) := by
  let F := fun r ↦ kernel a (turn r) / turn (integral a r)
  have ht (r : ℝ) : turn (integral a r) ≠ 0 := Complex.exp_ne_zero _
  have hF (r : ℝ) : HasDerivAt F 0 r := by
    convert (kernel_deriv ha r).fun_div (turn_deriv (integral_deriv ha r)) (ht r) using 1 <;> try rfl
    ring
  have he := is_const_of_deriv_eq_zero (f := F) (fun r ↦ (hF r).differentiableAt)
    (fun r ↦ (hF r).deriv) t 0
  have h0 : F 0 = kernel a 1 := by simp [F, integral, turn]
  exact (div_eq_iff (ht t)).mp (he.trans h0)

open Classical in
def piece (n : ℕ) (a : ℂ) (t : ℝ) := if removed n a then 0 else integral a t

def full (u : ℤ[X]) (t : ℝ) := ((rootsOf u).map (fun a ↦ integral a t)).sum
def partialLift (n : ℕ) (u : ℤ[X]) (t : ℝ) := ((rootsOf u).map (fun a ↦ piece n a t)).sum
def totalRate (u : ℤ[X]) (t : ℝ) := ((rootsOf u).map (fun a ↦ rate a t)).sum
def average (n : ℕ) (u : ℤ[X]) (i : ℕ) :=
  orderAt n i * partialLift n u (1 / orderAt n i)

lemma roots_off {n : ℕ} (hn : 3 ≤ n) {u v : ℤ[X]} (hu : u.Monic)
    (huv : u * v = P n + 1) : ∀ a ∈ rootsOf u, ‖a‖ ≠ 1 := by
  intro a ha he
  have h0 : aeval a u = 0 := by
    rw [← eval_map_algebraMap]
    exact (mem_roots (hu.map _).ne_zero).mp ha
  apply no_unit_root hn he
  rw [← huv, map_mul, h0, zero_mul]

lemma full_deriv {u : ℤ[X]} (h : ∀ a ∈ rootsOf u, ‖a‖ ≠ 1) (t : ℝ) :
    HasDerivAt (full u) (totalRate u t) t := by
  unfold full totalRate
  generalize rootsOf u = s at h ⊢
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (integral_deriv (h a (Multiset.mem_cons_self _ _)) t).add
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

lemma lift_sum (s : Multiset ℂ) (f : ℂ → ℂ) (g : ℂ → ℝ)
    (h : ∀ a ∈ s, f a = kernel a 1 * turn (g a)) :
    (s.map f).prod = (s.map (fun a ↦ kernel a 1)).prod * turn (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [turn]
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [h a (Multiset.mem_cons_self _ _), ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)]
    unfold turn
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring

lemma initial_prod {n : ℕ} (hn : 3 ≤ n) {u v : ℤ[X]} (hu : u.Monic)
    (huv : u * v = P n + 1) :
    ((rootsOf u).map (fun a ↦ kernel a 1)).prod = 1 := by
  obtain ⟨j, hj⟩ := ratio_power hn (by decide : 0 < 1) (by omega) huv
  rw [prod_kernel hu norm_one, hj 1 (by simp), one_pow]

lemma full_phase {n : ℕ} (hn : 3 ≤ n) {u v : ℤ[X]} (hu : u.Monic)
    (huv : u * v = P n + 1) (t : ℝ) : turn (full u t) = ratio u (turn t) := by
  unfold full
  rw [← prod_kernel hu (High.norm_turn t), lift_sum _ _ (fun a ↦ integral a t)
    (fun a ha ↦ kernel_integral (roots_off hn hu huv a ha) t), initial_prod hn hu huv, one_mul]

lemma low_phase {n : ℕ} (hn : 3 ≤ n) {u v : ℤ[X]} (hu : u.Monic)
    (huv : u * v = P n + 1) (t : ℝ) :
    turn (partialLift n u t) = ((rootsOf u).map (fun a ↦ clipped n a (turn t))).prod := by
  classical
  have he (a : ℂ) (ha : a ∈ rootsOf u) :
      clipped n a (turn t) = kernel a 1 * turn (piece n a t) := by
    by_cases hr : removed n a
    · simp [hr, clipped, piece, turn]
    · simpa only [clipped, piece, if_neg hr] using kernel_integral (roots_off hn hu huv a ha) t
  unfold partialLift
  rw [lift_sum _ _ _ he, initial_prod hn hu huv, one_mul]

variable {n : ℕ} {u v : ℤ[X]}

/-- Integer logarithmic derivative at -1 for polynomials with value ±1. -/
def jet (f : ℤ[X]) : ℤ := -f.derivative.eval (-1) * f.eval (-1)
def label (f : ℤ[X]) : ℤ := jet f.reverse - jet f

lemma jet_mul (f g : ℤ[X]) :
    jet (f * g) = jet f * g.eval (-1) ^ 2 + jet g * f.eval (-1) ^ 2 := by
  rw [jet, jet, jet, derivative_mul, eval_add, eval_mul, eval_mul, eval_mul]
  ring

lemma jet_pow (j : ℕ) : jet (X ^ j) = j := by
  induction j with
  | zero => simp [jet]
  | succ j ih =>
    rw [pow_succ, jet_mul, ih, eval_pow, eval_X, ← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num [jet]

lemma value_sq (hn : 3 ≤ n) (huv : u * v = P n + 1) : u.eval (-1) ^ 2 = 1 := by
  have he : IsUnit (u.eval (-1)) := by
    have h : u.eval (-1) * v.eval (-1) = 1 := by
      obtain ⟨q, hq⟩ := geom_dvd (by decide : 0 < 2) (by omega : 2 ≤ n)
      rw [← eval_mul, huv, hq]
      norm_num [sum_range_succ]
    exact isUnit_iff_dvd_one.mpr ⟨_, h.symm⟩
  rcases Int.isUnit_iff.mp he with h | h <;> simp [h]

lemma poly_shift {d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (huv : u * v = P n + 1) :
    ∃ j : ℕ, X ^ d - 1 ∣ u.reverse - X ^ j * u := by
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨j, _, hj⟩ := Cyclic.common_exponent hdn huv
  let f := (X : ℤ[X]) ^ d - 1
  have hz : AdjoinRoot.root f ^ d = 1 := by
    have he : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk f (X ^ d - 1) = 0 at he
    rw [map_sub, map_pow, map_one] at he
    exact sub_eq_zero.mp he
  have he (S : Type) [CommRing S] [A : Algebra ℤ S] (z : S) (hz : z ^ d = 1) :
      aeval z u.reverse = z ^ j * aeval z u := by
    have e : A = Ring.toIntAlgebra S := Subsingleton.elim _ _
    subst A
    exact hj S z hz
  refine ⟨j, (AdjoinRoot.mk_eq_mk (f := f)).mp ?_⟩
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, map_mul, map_pow, aeval_X]
  exact he _ _ hz

lemma even_shift (hn : 3 ≤ n) (huv : u * v = P n + 1)
    {d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (he : Even d) :
    ∃ j : ℕ, X ^ d - 1 ∣ u.reverse - X ^ j * u ∧ (d : ℤ) ∣ label u - j := by
  obtain ⟨j, hj⟩ := poly_shift hd hdn huv
  refine ⟨j, hj, ?_⟩
  obtain ⟨q, hq⟩ := hj
  have heq : u.reverse = X ^ j * u + (X ^ d - 1) * q := by rw [← hq]; abel
  have h₁ : ((X : ℤ[X]) ^ d - 1).eval (-1) = 0 := by simp [he.neg_one_pow]
  have h₂ : (X ^ j * u).eval (-1) = u.reverse.eval (-1) := by rw [heq, eval_add, eval_mul (q := q), h₁, zero_mul, add_zero]
  have hs : jet (X ^ j * u) = (j : ℤ) + jet u := by
    rw [jet_mul, jet_pow, value_sq hn huv, eval_pow, eval_X, ← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
  have ht : (d : ℤ) ∣ jet u.reverse - jet (X ^ j * u) := by
    rw [jet, jet, h₂]
    have hdif : u.reverse.derivative.eval (-1) =
        (X ^ j * u).derivative.eval (-1) + d * ((-1 : ℤ) ^ (d - 1) * q.eval (-1)) := by
      rw [heq, derivative_add, derivative_mul (f := X ^ d - 1), eval_add, eval_add,
        eval_mul (q := q), eval_mul (p := X ^ d - 1), h₁, zero_mul, add_zero, derivative_sub,
        derivative_one, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, mul_assoc]
    rw [hdif]
    exact ⟨-((-1) ^ (d - 1) * q.eval (-1) * u.reverse.eval (-1)), by ring⟩
  rwa [label, show jet u.reverse - jet u - (j : ℤ) = jet u.reverse - jet (X ^ j * u) by rw [hs]; ring]

lemma rev_value_sq (hn : 3 ≤ n) (huv : u * v = P n + 1) : u.reverse.eval (-1) ^ 2 = 1 := by
  obtain ⟨j, hj⟩ := poly_shift (by decide : 0 < 2) (by omega) huv
  obtain ⟨q, hq⟩ := hj
  have heq : u.reverse.eval (-1) = (-1) ^ j * u.eval (-1) := by
    have ht := congrArg (Polynomial.eval (-1 : ℤ)) hq
    norm_num at ht
    exact sub_eq_zero.mp ht
  rw [heq, mul_pow, value_sq hn huv, ← pow_mul, Nat.mul_comm j 2, pow_mul]
  norm_num

lemma label_eq (hn : 3 ≤ n) (hu : u.Monic) (huv : u * v = P n + 1) :
    totalRate u (1 / 2) = (label u : ℝ) := by
  have ht : HasDerivAt turn (turn (1 / 2) * τ) (1 / 2) := by
    simpa using turn_deriv (hasDerivAt_id' (1 / 2 : ℝ))
  have he (p : ℤ[X]) : aeval (-1 : ℂ) p = ((p.eval (-1) : ℤ) : ℂ) := by
    have eh : aeval (-1 : ℂ) p = algebraMap ℤ ℂ (p.eval (-1)) := by
      rw [← eval_map_apply, map_neg, map_one, eval_map_algebraMap]
    simpa using eh
  have hfun : (fun t ↦ turn (full u t) * aeval (turn t) u) =
      (fun t ↦ aeval (turn t) u.reverse) := by
    funext t
    rw [full_phase hn hu huv, ratio, div_mul_cancel₀]
    intro h
    apply no_unit_root hn (High.norm_turn t)
    rw [← huv, map_mul, h, zero_mul]
  have hd := (turn_deriv (full_deriv (roots_off hn hu huv) (1 / 2))).fun_mul
    ((u.hasDerivAt_aeval _).comp _ ht)
  change HasDerivAt (fun t ↦ turn (full u t) * aeval (turn t) u) _ (1 / 2) at hd
  rw [hfun] at hd
  have hx := hd.unique ((u.reverse.hasDerivAt_aeval _).comp _ ht)
  have h₁ : ((u.eval (-1) : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast value_sq hn huv
  have h₂ : ((u.reverse.eval (-1) : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast rev_value_sq hn huv
  have h₃ := congrFun hfun (1 / 2)
  simp only [Function.comp_apply, High.half, he] at hx h₃
  have hτ : τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ hτ
  rw [label, jet, jet]
  push_cast
  let z := turn (full u (1 / 2))
  let r := ((u.reverse.eval (-1) : ℤ) : ℂ)
  let s := ((u.eval (-1) : ℤ) : ℂ)
  let l := ((u.derivative.eval (-1) : ℤ) : ℂ)
  let t := (totalRate u (1 / 2) : ℂ)
  have h₄ : z = r * s := by
    change z * s = r at h₃
    rw [← h₃, mul_assoc, ← sq, show s ^ 2 = 1 from h₁, mul_one]
  change z * (↑(totalRate u (1 / 2)) * τ) * s + z * (l * (-1 * τ)) =
    ((u.reverse.derivative.eval (-1) : ℤ) : ℂ) * (-1 * τ) at hx
  rw [h₄] at hx
  linear_combination r * hx - t * τ * (r ^ 2 * h₁ + h₂) + l * s * τ * h₂

lemma at_minus (hn : 4 ≤ n) :
    aeval (-1 : ℂ) (P n + 1) = 1 ∧ aeval (-1 : ℂ) (P n + 1).derivative = 0 := by
  obtain ⟨q, hq⟩ : P 4 ∣ P n := by
    unfold P
    exact Finset.prod_dvd_prod_of_subset _ _ _ (range_mono hn)
  rw [hq, map_add, map_one, map_mul, derivative_add, derivative_one, add_zero, derivative_mul,
    map_add, map_mul, map_mul]
  have h₁ : aeval (-1 : ℂ) (P 4) = 0 := by
    norm_num [P, prod_range_succ, sum_range_succ]
  have h₂ : aeval (-1 : ℂ) (P 4).derivative = 0 := by
    norm_num [P, prod_range_succ, sum_range_succ, derivative_mul, derivative_add, derivative_X_pow]
  rw [h₁, h₂]
  simp

lemma high_sum (hn4 : 4 ≤ n) (hu : u.Monic) (hv : v.Monic) (huv : u * v = P n + 1) :
    2 * (totalRate u (1 / 2) + totalRate v (1 / 2)) = (n : ℝ) * (n - 1) := by
  have hn : 3 ≤ n := by omega
  let N := ∑ i ∈ range n, i
  let F := P n + 1
  let S := fun t ↦ full u t + full v t
  have hN : F.natDegree = N := by
    unfold F N
    rw [← C_1, natDegree_add_C]
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
      ((degree_P n).trans (sum_range_id_mul_two n).symm)
  have hid : (fun t ↦ (turn (S t) - 1) * aeval (turn t) F) =
      (fun t ↦ turn ((N : ℝ) * t) - 1) := by
    funext t
    have hz := High.norm_turn t
    have hc : turn t * conj (turn t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have hadd : turn (S t) = turn (full u t) * turn (full v t) := by
      unfold S turn
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have hr : turn (S t) = aeval (conj (turn t)) F * turn t ^ N / aeval (turn t) F := by
      rw [hadd, full_phase hn hu huv, full_phase hn hv ((mul_comm v u).trans huv),
        ratio, ratio, div_mul_div_comm, ← map_mul, ← map_mul, ← reverse_mul_of_domain,
        huv, High.reverse_eval _ hz, ← hN]
    rw [hr, sub_mul, div_mul_cancel₀ _ (no_unit_root hn hz), one_mul, ← turn_pow]
    unfold F
    rw [map_add, map_add, map_one, map_one, add_mul, one_mul, reciprocity n hc]
    ring
  have ht : HasDerivAt turn (turn (1 / 2) * τ) (1 / 2) := by
    simpa using turn_deriv (hasDerivAt_id' (1 / 2 : ℝ))
  have hd := (F.hasDerivAt_aeval (turn (1 / 2))).comp (1 / 2 : ℝ) ht
  have hs : HasDerivAt S (totalRate u (1 / 2) + totalRate v (1 / 2)) (1 / 2) :=
    (full_deriv (roots_off hn hu huv) (1 / 2)).add
      (full_deriv (roots_off hn hv ((mul_comm v u).trans huv)) (1 / 2))
  have hl := ((turn_deriv hs).sub_const 1).fun_mul hd
  have hr := (turn_deriv ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul (N : ℝ))).sub_const 1
  change HasDerivAt (fun t ↦ (turn (S t) - 1) * aeval (turn t) F) _ (1 / 2) at hl
  rw [hid] at hl
  have he := hl.unique hr
  obtain ⟨hF, hF'⟩ := at_minus hn4
  have h₁ := congrFun hid (1 / 2)
  change aeval (-1 : ℂ) F = 1 at hF
  change aeval (-1 : ℂ) F.derivative = 0 at hF'
  simp only [High.half, hF, mul_one, sub_left_inj] at h₁
  simp only [Function.comp_apply, High.half, hF, hF', zero_mul, mul_zero, mul_one,
    add_zero, h₁] at he
  have hτ : τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
  have hh : totalRate u (1 / 2) + totalRate v (1 / 2) = N := by
    apply Complex.ofReal_injective
    exact mul_right_cancel₀ hτ (mul_left_cancel₀ (Complex.exp_ne_zero _) he)
  have he' : (N : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast sum_range_id_mul_two n
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at he'
  rw [hh, mul_comm, he']

lemma turn_lattice {d : ℕ} (hd : 0 < d) {x y : ℤ}
    (he : turn ((x : ℝ) / d) = turn ((y : ℝ) / d)) : (d : ℤ) ∣ x - y := by
  obtain ⟨k, hk⟩ := turns_eq he
  rw [← sub_div, div_eq_iff (by positivity), mul_comm] at hk
  exact ⟨k, by exact_mod_cast hk⟩

lemma arithmetic_shift (hn : 3 ≤ n) (huv : u * v = P n + 1)
    {d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (hg : Good d) :
    ∃ j : ℕ, ratio u (firstRoot d) = turn ((j : ℝ) / d) ∧ (d : ℤ) ∣ label u - j := by
  obtain ⟨j, hj⟩ := ratio_power hn hd hdn huv
  have h (r : ℕ) (hr : 0 < r) (hrd : r ∣ d) (h₂ : 2 * r ≤ n ∨ Even r) :
      (r : ℤ) ∣ label u - j := by
    let e := if Even r then r else 2 * r
    have hrn : r ≤ n := (Nat.le_of_dvd hd hrd).trans hdn
    have he : 0 < e ∧ e ≤ n ∧ Even e ∧ r ∣ e := by
      unfold e
      split
      · exact ⟨hr, hrn, by assumption, dvd_refl _⟩
      · exact ⟨by omega, h₂.resolve_right (by assumption), even_two_mul _, dvd_mul_left _ _⟩
    obtain ⟨k, hk, hl⟩ := even_shift hn huv he.1 he.2.1 he.2.2.1
    have hl' : (r : ℤ) ∣ label u - k := dvd_trans (by exact_mod_cast he.2.2.2) hl
    have hroot := (primitive_first hr).pow_eq_one
    have hp (m : ℕ) (hm : r ∣ m) : firstRoot r ^ m = 1 := by
      obtain ⟨b, rfl⟩ := hm
      rw [pow_mul, hroot, one_pow]
    have hpow : ratio u (firstRoot r) = firstRoot r ^ k := by
      obtain ⟨q, hq⟩ := hk
      have ht := congrArg (aeval (firstRoot r)) hq
      rw [map_sub, map_mul, map_pow, aeval_X, map_mul, map_sub, map_pow, aeval_X, map_one,
        hp e he.2.2.2, sub_self, zero_mul] at ht
      rw [ratio, sub_eq_zero.mp ht, mul_div_cancel_right₀]
      intro h₀
      apply no_torsion hn hr hroot
      rw [← huv, map_mul, h₀, zero_mul]
    have ht : (r : ℤ) ∣ (k : ℤ) - j := by
      apply turn_lattice hr
      rw [Int.cast_natCast, Int.cast_natCast, ← mul_one (k : ℝ), ← mul_one (j : ℝ),
        mul_div_assoc, mul_div_assoc, ← turn_pow, ← turn_pow, root_turn, ← hpow, hj _ (hp d hrd)]
    simpa only [sub_add_sub_cancel] using dvd_add hl' ht
  refine ⟨j, ?_, ?_⟩
  · rw [hj _ (primitive_first hd).pow_eq_one, ← mul_one (j : ℝ), mul_div_assoc, ← turn_pow, root_turn]
  · rcases hg with he | ⟨a, b, ha, hb, hab, rfl⟩
    · exact h d hd (dvd_refl _) (.inr he)
    · rw [Nat.cast_mul]
      exact hab.isCoprime.mul_dvd (h a (by omega) (dvd_mul_right _ _)
        (.inl ((by simpa only [mul_comm] using Nat.mul_le_mul_left a hb : 2 * a ≤ a * b).trans hdn)))
        (h b (by omega) (dvd_mul_left _ _) (.inl ((Nat.mul_le_mul_right b ha).trans hdn)))

structure Estimates (n : ℕ) (u : ℤ[X]) where
  base : ℝ
  coeff : ℝ
  err : ℝ
  pos : 0 ≤ coeff
  nonneg : 0 ≤ err
  es : err ≤ 0.03
  initial : ∀ i < 3, |average n u i - base| ≤ coeff * scale n i
  variation : ∀ i j : ℕ, i ≤ j → j < 3 →
    |average n u j - average n u i| ≤ coeff * (scale n i - scale n j)
  slope : ∀ i < 3, average n u i + err < totalRate u (1 / 2)
  sample : ∀ i < 3, Disk.Miss n (firstRoot (orderAt n i)) u →
    ∃ x : ℝ, |average n u i - x| ≤ err ∧
      turn (x / orderAt n i) = ratio u (firstRoot (orderAt n i))

lemma tick (hn : 57 ≤ n) (hu : u.Monic) (huv : u * v = P n + 1)
    (D : Estimates n u) (E : Estimates n v)
    (hb : -(1 / 2) ≤ D.base + E.base) (hc : D.coeff + E.coeff ≤ 12.5)
    {i : ℕ} (hi : i < 3) (hm : Disk.Miss n (firstRoot (orderAt n i)) u)
    (hs : 2 * (totalRate u (1 / 2) + totalRate v (1 / 2)) = (n : ℝ) * (n - 1)) :
    ∃ k : ℤ, (orderAt n i : ℤ) ∣ k ∧ 0 < k ∧ (k : ℝ) < (start n : ℝ) ^ 2 ∧
      |average n u i - (totalRate u (1 / 2) - k)| ≤ D.err := by
  obtain ⟨hd, hdn, _⟩ := orders hn hi
  obtain ⟨x, hx, hx'⟩ := D.sample i hi hm
  obtain ⟨j, hj, hdiv⟩ := arithmetic_shift (by omega) huv (by omega : 0 < orderAt n i) hdn (orderGood hn hi)
  rw [hj] at hx'
  obtain ⟨l, hl⟩ := turns_eq hx'
  rw [← sub_div, div_eq_iff (by positivity)] at hl
  let k := label u - j - l * orderAt n i
  have hk : totalRate u (1 / 2) - (k : ℝ) = x := by
    rw [label_eq (by omega) hu huv]
    unfold k
    push_cast
    linarith
  refine ⟨k, dvd_sub hdiv (dvd_mul_left _ _), ?_, ?_, by rwa [hk]⟩
  · exact_mod_cast (show (0 : ℝ) < k by linarith [(abs_le.mp hx).1, D.slope i hi])
  · have hl₁ := (abs_le.mp (D.initial i hi)).1
    have hl₂ := (abs_le.mp (E.initial i hi)).1
    have hl₃ := (order_limits hn).1
    have ht := (scale_anti hn (Nat.zero_le i)).trans hl₃
    have he := E.nonneg
    linarith [mul_le_mul_of_nonneg_left ht D.pos, mul_le_mul_of_nonneg_left ht E.pos,
      E.slope i hi, (abs_le.mp hx).2, D.es, (order_limits hn).2.2, Nat.cast_nonneg (α := ℝ) n]

lemma no_two (hn : 57 ≤ n) (hu : u.Monic) (hv : v.Monic) (huv : u * v = P n + 1)
    (D : Estimates n u) (E : Estimates n v)
    (hb : -(1 / 2) ≤ D.base + E.base) (hc : D.coeff + E.coeff ≤ 12.5)
    {i j : ℕ} (hij : i < j) (hj : j < 3)
    (hi' : Disk.Miss n (firstRoot (orderAt n i)) u)
    (hj' : Disk.Miss n (firstRoot (orderAt n j)) u) : False := by
  have hs := high_sum (by omega) hu hv huv
  obtain ⟨a, ha, ha₀, ha₁, ha₂⟩ := tick hn hu huv D E hb hc (by omega) hi' hs
  obtain ⟨b, hb', _, _, hb₂⟩ := tick hn hu huv D E hb hc hj hj' hs
  have ht := (abs_le.mp (D.variation i j hij.le hj))
  have h₁ : D.coeff * (scale n i - scale n j) ≤ 12.5 * 0.074 := by
    apply mul_le_mul (by linarith [E.pos]) _ (sub_nonneg.mpr (scale_anti hn hij.le)) (by norm_num)
    linarith [scale_anti hn (Nat.zero_le i), scale_anti hn (by omega : j ≤ 2), (order_limits hn).2.1]
  have he : |(a : ℝ) - b| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2, (abs_le.mp ha₂).1, (abs_le.mp ha₂).2,
      (abs_le.mp hb₂).1, (abs_le.mp hb₂).2, D.es]
  have he' : |a - b| < 1 := by exact_mod_cast he
  have : a = b := by have hh := abs_lt.mp he'; omega
  subst b
  have hd := (apart hn hij hj).isCoprime.mul_dvd ha hb'
  have hle : (orderAt n i : ℤ) * orderAt n j ≤ a := Int.le_of_dvd ha₀ hd
  have hle' : (orderAt n i : ℝ) * orderAt n j ≤ a := by exact_mod_cast hle
  apply ha₁.not_ge
  apply le_trans _ hle'
  rw [sq]
  unfold orderAt
  gcongr <;> omega

lemma exclude (hn : 57 ≤ n) (hu : u.Monic) (hv : v.Monic) (huv : u * v = P n + 1)
    (D : Estimates n u) (E : Estimates n v)
    (hb : -(1 / 2) ≤ D.base + E.base) (hc : D.coeff + E.coeff ≤ 12.5) : False := by
  have h (i : ℕ) (hi : i < 3) :
      Disk.Miss n (firstRoot (orderAt n i)) u ∨ Disk.Miss n (firstRoot (orderAt n i)) v :=
    Disk.misses_one (by omega) (orders hn hi).1 (orders hn hi).2.1 (orders hn hi).2.2
      (primitive_first (by have := (orders hn hi).1; omega)) huv
  have h₁ := @no_two n u v hn hu hv huv D E hb hc
  have h₂ := @no_two n v u hn hv hu ((mul_comm v u).trans huv) E D (by linarith) (by linarith)
  rcases h 0 (by decide) with a | a <;> rcases h 1 (by decide) with b | b <;>
    rcases h 2 (by decide) with c | c
  · exact @h₁ _ _ (by decide : 0 < 1) (by decide) a b
  · exact @h₁ _ _ (by decide : 0 < 1) (by decide) a b
  · exact @h₁ _ _ (by decide : 0 < 2) (by decide) a c
  · exact @h₂ _ _ (by decide : 1 < 2) (by decide) b c
  · exact @h₁ _ _ (by decide : 1 < 2) (by decide) b c
  · exact @h₂ _ _ (by decide : 0 < 2) (by decide) a c
  · exact @h₂ _ _ (by decide : 0 < 1) (by decide) a b
  · exact @h₂ _ _ (by decide : 0 < 1) (by decide) a b

open Low
open scoped ComplexConjugate

/-- The sum of the two logarithmic phase derivatives at one is N / F(1).
Differentiate after clearing the denominator, where the derivative of F
itself has zero multiplier. -/
lemma baseline (hn : 3 ≤ n) (hu : u.Monic) (hv : v.Monic) (huv : u * v = P n + 1) :
    0 ≤ totalRate u 0 + totalRate v 0 := by
  let N := ∑ i ∈ range n, i
  let F := P n + 1
  let S := fun t ↦ full u t + full v t
  have hN : F.natDegree = N := by
    unfold F N
    rw [← C_1, natDegree_add_C]
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
      ((degree_P n).trans (sum_range_id_mul_two n).symm)
  have hid : (fun t ↦ (turn (S t) - 1) * aeval (turn t) F) =
      (fun t ↦ turn ((N : ℝ) * t) - 1) := by
    funext t
    have hz := High.norm_turn t
    have hc : turn t * conj (turn t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have hadd : turn (S t) = turn (full u t) * turn (full v t) := by
      unfold S turn
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have hr : turn (S t) = aeval (conj (turn t)) F * turn t ^ N / aeval (turn t) F := by
      rw [hadd, full_phase hn hu huv, full_phase hn hv ((mul_comm v u).trans huv),
        ratio, ratio, div_mul_div_comm, ← map_mul, ← map_mul, ← reverse_mul_of_domain,
        huv, High.reverse_eval _ hz, ← hN]
    rw [hr, sub_mul, div_mul_cancel₀ _ (no_unit_root hn hz), one_mul, ← turn_pow]
    unfold F
    rw [map_add, map_add, map_one, map_one, add_mul, one_mul, reciprocity n hc]
    ring
  have ht : HasDerivAt turn (turn 0 * τ) 0 := by
    simpa using turn_deriv (hasDerivAt_id' (0 : ℝ))
  have hd := (F.hasDerivAt_aeval (turn 0)).comp (0 : ℝ) ht
  have hs : HasDerivAt S (totalRate u 0 + totalRate v 0) 0 :=
    (full_deriv (roots_off hn hu huv) 0).add
      (full_deriv (roots_off hn hv ((mul_comm v u).trans huv)) 0)
  have hl := ((turn_deriv hs).sub_const 1).fun_mul hd
  have hr := (turn_deriv ((hasDerivAt_id' (0 : ℝ)).const_mul (N : ℝ))).sub_const 1
  change HasDerivAt (fun t ↦ (turn (S t) - 1) * aeval (turn t) F) _ 0 at hl
  rw [hid] at hl
  have he := hl.unique hr
  have h0 : S 0 = 0 := by simp [S, full, integral]
  have ht0 : turn 0 = 1 := by simp [turn]
  let M : ℕ := (∏ i ∈ range n, (i + 1)) + 1
  have hf : aeval (1 : ℂ) F = (M : ℂ) := by
    simp only [M, F, P, map_add, map_one, map_prod, map_sum, map_pow, aeval_X, one_pow,
      sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_prod, Nat.cast_one]
  simp only [Function.comp_apply, h0, mul_zero, ht0, hf, sub_self, zero_mul, add_zero,
    one_mul, mul_one, Complex.ofReal_natCast] at he
  have hτ : τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
  have he' : (totalRate u 0 + totalRate v 0) * (M : ℝ) = N := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
    apply mul_right_cancel₀ hτ
    linear_combination he
  have hm : (0 : ℝ) < M := by unfold M; positivity
  apply le_of_mul_le_mul_right _ hm
  rw [zero_mul, he']
  positivity

lemma roots_conj (u : ℤ[X]) : (rootsOf u).map (conj : ℂ → ℂ) = rootsOf u := by
  have hc : (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ :=
    Subsingleton.elim _ _
  unfold rootsOf
  rw [← (IsAlgClosed.splits _).roots_map_of_injective (i := starRingEnd ℂ)
    (starRingEnd ℂ).injective, Polynomial.map_map, hc]

lemma log_balance (hn : 3 ≤ n) (hu : u.Monic) (huv : u * v = P n + 1) :
    ((rootsOf u).map (fun a ↦ Real.log ‖-1 - a‖)).sum = 0 := by
  have hprod (s : Multiset ℂ) (h : ∀ a ∈ s, ‖a‖ ≠ 1) :
      (s.map (fun a ↦ Real.log ‖-1 - a‖)).sum = Real.log ‖(s.map (-1 - ·)).prod‖ ∧
      (s.map (-1 - ·)).prod ≠ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      have ha : (-1 : ℂ) - a ≠ 0 := by
        apply sub_ne_zero.mpr
        rintro rfl
        exact h _ (Multiset.mem_cons_self _ _) (by simp)
      obtain ⟨he, hp⟩ := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, norm_mul, he,
        Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hp)]
      exact ⟨trivial, mul_ne_zero ha hp⟩
  have he : IsUnit (u.eval (-1)) := by
    have h : u.eval (-1) * v.eval (-1) = 1 := by
      obtain ⟨q, hq⟩ := geom_dvd (by decide : 0 < 2) (by omega : 2 ≤ n)
      rw [← eval_mul, huv, hq]
      norm_num [sum_range_succ]
    exact isUnit_iff_dvd_one.mpr ⟨_, h.symm⟩
  have he' : ‖aeval (-1 : ℂ) u‖ = 1 := by
    have heval : aeval (-1 : ℂ) u = algebraMap ℤ ℂ (u.eval (-1)) := by
      rw [← eval_map_apply, map_neg, map_one, eval_map_algebraMap]
    rw [heval]
    rcases Int.isUnit_iff.mp he with h | h <;> simp [h]
  rw [(hprod _ (roots_off hn hu huv)).1]
  unfold rootsOf
  rw [← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hu.map _),
    eval_map_algebraMap, he', Real.log_one]

/-- Charge large negative initial rates against the variation budget.
The correction cancels when both factors are added. -/
def cost (n : ℕ) (a : ℂ) := 24 / (n : ℝ) ^ 2 - (5 : ℝ) / n * rate a 0
def atLow (n i : ℕ) (a : ℂ) := (orderAt n i : ℝ) * piece n a (1 / orderAt n i)
def pairSum (f : ℂ → ℝ) (a : ℂ) := f a + f (conj a)

structure PairBounds (n : ℕ) (a : ℂ) : Prop where
  pos : 0 ≤ pairSum (cost n) a
  initial : ∀ i < 3,
    |pairSum (atLow n i) a - pairSum (fun b ↦ rate b 0) a| ≤ pairSum (cost n) a * scale n i
  variation : ∀ i j : ℕ, i ≤ j → j < 3 →
    |pairSum (atLow n j) a - pairSum (atLow n i) a| ≤
      pairSum (cost n) a * (scale n i - scale n j)
  slope : ∀ i < 3, ∀ t ∈ Set.Icc (angle n 0) (angle n 2),
    pairSum (atLow n i) a + pairSum (tax n) a <
      pairSum (fun b ↦ rate b t) a + (4.5 : ℝ) / n * pairSum (fun b ↦ Real.log ‖-1 - b‖) a

lemma sum_pair (u : ℤ[X]) (f : ℂ → ℝ) :
    ((rootsOf u).map (pairSum f)).sum = 2 * ((rootsOf u).map f).sum := by
  unfold pairSum
  rw [Multiset.sum_map_add, two_mul]
  have hh := congrArg (Multiset.map f) (roots_conj u)
  rw [Multiset.map_map, Function.comp_def] at hh
  rw [hh]

lemma sum_low (n i : ℕ) (u : ℤ[X]) :
    ((rootsOf u).map (atLow n i)).sum = average n u i := by
  unfold atLow average partialLift
  rw [Multiset.sum_map_mul_left]

lemma sum_bound (s : Multiset ℂ) (f g c : ℂ → ℝ) (r : ℝ)
    (h : ∀ a ∈ s, |f a - g a| ≤ c a * r) :
    |(s.map f).sum - (s.map g).sum| ≤ (s.map c).sum * r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h a (Multiset.mem_cons_self _ _))
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)))

lemma sum_slope (s : Multiset ℂ) (f g l : ℂ → ℝ) (r : ℝ) (e : ℂ → ℝ)
    (h : ∀ a ∈ s, f a + e a < g a + r * l a) (hs : 0 < s.card) :
    (s.map f).sum + (s.map e).sum < (s.map g).sum + r * (s.map l).sum := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    rcases (Nat.eq_zero_or_pos s.card) with h0 | hp
    · rw [Multiset.card_eq_zero.mp h0]
      simpa using ha
    have ht := ih (fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)) hp
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith

lemma error_bounds (hn : 57 ≤ n) (hu : u.Monic) (huv : u * v = P n + 1) :
    0 ≤ error n u ∧ error n u ≤ 0.03 := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hb : 6 / (n : ℝ) ^ 5 ≤ 3 / (n : ℝ) ^ 3 := by
    field_simp
    nlinarith
  have helper (s : Multiset ℂ) :
      0 ≤ (s.map (tax n)).sum ∧ (s.map (tax n)).sum ≤ s.card * (3 / (n : ℝ) ^ 3) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm (_ * _)]
      exact ⟨add_nonneg (by unfold tax; split <;> positivity) ih.1,
        add_le_add (by unfold tax; split <;> first | exact le_rfl | exact hb) ih.2⟩
  have hcard : ((rootsOf u).card : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by
    have hl : u.natDegree ≤ (P n + 1).natDegree :=
      natDegree_le_of_dvd ⟨v, huv.symm⟩ (monic_F (by omega)).ne_zero
    rw [← C_1, natDegree_add_C] at hl
    have hsize : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (by omega)
    rw [← degree_P] at hsize
    unfold rootsOf
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, hu.natDegree_map, sq]
    exact_mod_cast (show u.natDegree * 2 ≤ n * n by omega)
  refine ⟨(helper _).1, (helper _).2.trans ?_⟩
  field_simp
  linarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n : ℝ))]

def aggregate (hn : 57 ≤ n) (hu : u.Monic) (huv : u * v = P n + 1)
    (hdu : 0 < u.natDegree) (h : ∀ a ∈ rootsOf u, PairBounds n a) : Estimates n u where
  base := totalRate u 0
  coeff := ((rootsOf u).map (cost n)).sum
  err := error n u
  nonneg := (error_bounds hn hu huv).1
  es := (error_bounds hn hu huv).2
  sample i hi hm := by
    have hd : 0 < orderAt n i := by have := (orders hn hi).1; omega
    apply Low.sample (by omega) hd (orders hn hi).2.1 hu huv hm
    rw [average, mul_div_cancel_left₀ _ (by positivity : (orderAt n i : ℝ) ≠ 0),
      low_phase (by omega) hu huv, root_turn]
  pos := by
    have helper (s : Multiset ℂ) (hs : ∀ a ∈ s, PairBounds n a) :
        0 ≤ (s.map (pairSum (cost n))).sum := by
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons]
        exact add_nonneg (hs a (Multiset.mem_cons_self _ _)).pos
          (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
    have ht := helper _ h
    rw [sum_pair] at ht
    linarith
  initial i hi := by
    have ht := sum_bound (rootsOf u) (pairSum (atLow n i)) (pairSum (fun b ↦ rate b 0))
      (pairSum (cost n)) (scale n i) (fun a ha ↦ (h a ha).initial i hi)
    rw [sum_pair, sum_pair, sum_pair, sum_low, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
    unfold totalRate
    linarith
  variation i j hij hj := by
    have ht := sum_bound (rootsOf u) (pairSum (atLow n j)) (pairSum (atLow n i))
      (pairSum (cost n)) (scale n i - scale n j) (fun a ha ↦ (h a ha).variation i j hij hj)
    rw [sum_pair, sum_pair, sum_pair, sum_low, sum_low, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
    linarith
  slope i hi := by
    have hs : 0 < (rootsOf u).card := by
      unfold rootsOf
      rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, hu.natDegree_map]
      exact hdu
    have h' := sum_slope (rootsOf u) (pairSum (atLow n i)) (pairSum (fun b ↦ rate b (1 / 2)))
      (pairSum (fun b ↦ Real.log ‖-1 - b‖)) (4.5 / n) (pairSum (tax n))
      (fun a ha ↦ (h a ha).slope i hi _ ⟨le_rfl, le_rfl⟩) hs
    rw [sum_pair, sum_pair, sum_pair, sum_pair, sum_low, log_balance (by omega) hu huv] at h'
    unfold totalRate error
    linarith

lemma cost_sum (n : ℕ) (hu : u.Monic) :
    ((rootsOf u).map (cost n)).sum =
      u.natDegree * (24 / (n : ℝ) ^ 2) - (5 : ℝ) / n * totalRate u 0 := by
  have hc : (rootsOf u).card = u.natDegree := by
    unfold rootsOf
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, hu.natDegree_map]
  rw [← hc]
  unfold totalRate
  generalize rootsOf u = s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, cost]
    ring

theorem exclude_pairs (hn : 57 ≤ n) (hu : u.Monic) (hv : v.Monic) (huv : u * v = P n + 1)
    (hdu : 0 < u.natDegree) (hdv : 0 < v.natDegree)
    (h : ∀ a : ℂ, aeval a (P n + 1) = 0 → PairBounds n a) : False := by
  have hb := baseline (by omega) hu hv huv
  have aux (w z : ℤ[X]) (hw : w.Monic) (hwz : w * z = P n + 1) :
      ∀ a ∈ rootsOf w, PairBounds n a := by
    intro a ha
    have he : aeval a w = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots (hw.map _).ne_zero).mp ha
    apply h
    rw [← hwz, map_mul, he, zero_mul]
  have hvu := (mul_comm v u).trans huv
  apply exclude hn hu hv huv (aggregate hn hu huv hdu (aux _ _ hu huv))
    (aggregate hn hv hvu hdv (aux _ _ hv hvu))
  · change -(1 / 2) ≤ totalRate u 0 + totalRate v 0
    linarith
  · change ((rootsOf u).map (cost n)).sum + ((rootsOf v).map (cost n)).sum ≤ 12.5
    rw [cost_sum n hu, cost_sum n hv, sub_add_sub_comm, ← add_mul, ← mul_add]
    apply le_trans (sub_le_self _ (mul_nonneg (by positivity) hb))
    have hd := congrArg natDegree huv
    rw [natDegree_mul hu.ne_zero hv.ne_zero, ← C_1, natDegree_add_C] at hd
    have hd' : (u.natDegree + v.natDegree : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (show (u.natDegree + v.natDegree) * 2 ≤ n ^ 2 by
        rw [hd, degree_P, sq]; exact Nat.mul_le_mul_left n (by omega))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

lemma removed_conj {a : ℂ} (ha : removed n a) : removed n (conj a) := by
  obtain ⟨k, hk, hkn, c, hc, hc1, h₁, h₂⟩ := ha
  refine ⟨k, hk, hkn, conj c, by rw [← map_pow, hc, map_one], ?_, ?_, ?_⟩
  · intro he
    exact hc1 (by simpa using congrArg (conj : ℂ → ℂ) he)
  · simpa only [map_sub, map_one] using (Complex.norm_conj (1 - a)).le.trans h₁
  · simpa only [map_sub] using (Complex.norm_conj (a - c)).le.trans h₂
lemma removed_rate (hn : 57 ≤ n) {a : ℂ} (ha : removed n a) {t : ℝ}
    (ht : t = 0 ∨ t ∈ Set.Icc (angle n 0) (angle n 2)) :
    |rate a t| ≤ 12 / (n : ℝ) ^ 4 := by
  obtain ⟨k, hk, hkn, c, hc, hc1, h₁, h₂⟩ := ha
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hd : 1 / (2 * (n : ℝ)) ≤ ‖turn t - a‖ := by
    rcases ht with rfl | ht
    · rw [show turn 0 = 1 by simp [turn]]
      have hh := Disk.separation_one hk hc hc1.symm
      rw [norm_sub_rev c 1] at hh
      have ht := hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn : (k : ℝ) ≤ n)
        (norm_nonneg _))
      have hδ : 1 / (n : ℝ) ^ 6 ≤ 1 / (2 * n) := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [show 6 = 5 + 1 by decide, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ (by norm_num) hn' 5]) hn0.le
      rw [div_le_iff₀ (by positivity)]
      have hd := h₂.trans hδ
      rw [le_div_iff₀ (by positivity)] at hd
      linarith [mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub 1 a c) hn0.le]
    · have he : (2 : ℝ) ≤ ‖turn t + 1‖ + ‖turn t - a‖ + ‖1 - a‖ := by
        calc
          _ = ‖(turn t + 1) - (turn t - a) + (1 - a)‖ := by
            rw [show (turn t + 1) - (turn t - a) + (1 - a) = 2 by ring]
            norm_num
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      have hb : 1 / (2 * (n : ℝ)) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith [High.near_neg hn ht]
  have hr : |‖a‖ - 1| ≤ 1 / (n : ℝ) ^ 6 := by
    simpa only [Complex.norm_eq_one_of_pow_eq_one hc hk.ne'] using (abs_norm_sub_norm_le a c).trans h₂
  have hr' : ‖a‖ + 1 ≤ 3 := by
    have h : 1 / (n : ℝ) ^ 6 ≤ 1 :=
      by rw [div_le_iff₀ (by positivity), one_mul]; exact one_le_pow₀ (by linarith)
    linarith [(abs_le.mp hr).2]
  rw [rate, abs_div, abs_of_nonneg (sq_nonneg ‖turn t - a‖),
    show ‖a‖ ^ 2 - 1 = (‖a‖ - 1) * (‖a‖ + 1) by ring, abs_mul, abs_of_pos (by positivity : 0 < ‖a‖ + 1)]
  calc
    _ ≤ (1 / (n : ℝ) ^ 6 * 3) / (1 / (2 * (n : ℝ))) ^ 2 := by gcongr
    _ = _ := by field_simp; ring

lemma removed_cost (hn : 57 ≤ n) {a : ℂ} (ha : removed n a) :
    12 / (n : ℝ) ^ 2 ≤ cost n a := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (removed_rate hn ha (Or.inl rfl))).2
    (by positivity : 0 ≤ (5 : ℝ) / n)
  unfold cost
  suffices (5 : ℝ) / n * (12 / (n : ℝ) ^ 4) ≤ 1 / (n : ℝ) ^ 2 by
    rw [le_sub_iff_add_le]
    apply (add_le_add_right (h.trans this) _).trans
    rw [← add_div]
    gcongr
    norm_num
  have hp : (57 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
  field_simp
  linarith

lemma removed_slope (hn : 57 ≤ n) {a : ℂ} (ha : removed n a) {t : ℝ}
    (ht : t ∈ Set.Icc (angle n 0) (angle n 2)) :
    3 / (n : ℝ) ^ 3 < rate a t + 4.5 / (n : ℝ) * Real.log ‖-1 - a‖ := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr := (abs_le.mp (removed_rate hn ha (Or.inr ht))).1
  obtain ⟨_, _, _, _, _, _, h₁, _⟩ := ha
  have ht' : (3 : ℝ) / 2 ≤ ‖-1 - a‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (-1 : ℂ) a 1
    rw [norm_sub_rev a 1, show (-1 : ℂ) - 1 = -2 by ring, norm_neg] at h
    norm_num at h
    linarith
  have hl : 1 / 4 ≤ Real.log ‖-1 - a‖ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < ‖-1 - a‖))
    rw [Real.log_inv] at h
    have hi : ‖-1 - a‖⁻¹ ≤ 2 / 3 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    linarith
  have hb : 3 / (n : ℝ) ^ 3 + 12 / (n : ℝ) ^ 4 < 4.5 / (n : ℝ) * (1 / 4) := by
    have hp : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
    field_simp
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (4.5 : ℝ) / n)]

lemma removed_pair (hn : 57 ≤ n) {a : ℂ} (ha : removed n a) : PairBounds n a := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc := removed_conj ha
  have hb : 24 / (n : ℝ) ^ 2 ≤ pairSum (cost n) a := by
    unfold pairSum
    rw [show (24 : ℝ) / (n : ℝ) ^ 2 = 12 / (n : ℝ) ^ 2 + 12 / (n : ℝ) ^ 2 by ring]
    exact add_le_add (removed_cost hn ha) (removed_cost hn hc)
  have hp := (show 0 ≤ 24 / (n : ℝ) ^ 2 by positivity).trans hb
  have hz (i : ℕ) : pairSum (atLow n i) a = 0 := by simp [pairSum, atLow, piece, ha, hc]
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro i hi
    have hd : 0 < orderAt n i := by have := (orders hn hi).1; omega
    have hs : 1 / (n : ℝ) ^ 2 ≤ scale n i := by
      have h₁ : 1 / (n : ℝ) ≤ 2 * π / orderAt n i := by
        have := (orders hn hi).2.1
        gcongr
        linarith [Real.pi_gt_three]
      rw [scale, show 1 / (n : ℝ) ^ 2 = (1 / (n : ℝ)) ^ 2 by rw [div_pow, one_pow]]
      exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    rw [hz, zero_sub, abs_neg]
    unfold pairSum at *
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ 12 / (n : ℝ) ^ 4 + 12 / (n : ℝ) ^ 4 := add_le_add
        (removed_rate hn ha (Or.inl rfl)) (removed_rate hn hc (Or.inl rfl))
      _ = 24 / (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul hb hs (by positivity) hp
  · intro i j hij _
    rw [hz, hz, sub_zero, abs_zero]
    exact mul_nonneg hp (sub_nonneg.mpr (scale_anti hn hij))
  · intro i _ t ht
    rw [hz, pairSum, pairSum, pairSum, tax, if_pos ha, tax, if_pos hc]
    linarith [removed_slope hn ha ht, removed_slope hn hc ht]

/-- Normalize the low integral to a fixed interval. The quadratic control
on the integrand then costs exactly one third as much on the average. -/
def paired (a : ℂ) (t : ℝ) := rate a t + rate (conj a) t

lemma paired_cont {a : ℂ} (ha : ‖a‖ ≠ 1) : Continuous (paired a) :=
  (rate_cont ha).add (rate_cont (by rwa [Complex.norm_conj]))

lemma normalize_low (hn : 57 ≤ n) {a : ℂ} (ha : ‖a‖ ≠ 1) (hr : ¬ removed n a)
    (i : ℕ) :
    pairSum (atLow n i) a = ∫ x in (0 : ℝ)..1, paired a (1 / orderAt n i * x) := by
  have hd : 0 < orderAt n i := by unfold orderAt; have := (start_info hn).1; omega
  have hc : ¬ removed n (conj a) := fun h ↦ hr (by simpa using removed_conj h)
  have hc' : ‖conj a‖ ≠ 1 := by rwa [Complex.norm_conj]
  rw [intervalIntegral.integral_comp_mul_left (paired a) (by positivity : (1 : ℝ) / orderAt n i ≠ 0),
    mul_zero, mul_one, one_div, inv_inv, smul_eq_mul]
  unfold paired
  rw [intervalIntegral.integral_add ((rate_cont ha).intervalIntegrable _ _)
    ((rate_cont hc').intervalIntegrable _ _)]
  simp only [pairSum, atLow, piece, if_neg hr, if_neg hc, integral, mul_add, one_div]

lemma integrate_square {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {B : ℝ} (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - g x| ≤ 3 * B * x ^ 2) :
    |(∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..1, g x| ≤ B := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  have hc : Continuous (fun x : ℝ ↦ 3 * B * x ^ 2) := by fun_prop
  apply (intervalIntegral.integral_mono_on zero_le_one
    ((hf.sub hg).abs.intervalIntegrable _ _) (hc.intervalIntegrable _ _) h).trans
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  linarith

def lowEnd (n : ℕ) : ℝ := 1 / orderAt n 0

lemma low_mem (hn : 57 ≤ n) (i : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 / (orderAt n i : ℝ) * x ∈ Set.Icc (0 : ℝ) (lowEnd n) := by
  have hd : 0 < orderAt n 0 := by unfold orderAt; have := (start_info hn).1; omega
  refine ⟨mul_nonneg (by positivity) hx.1, ?_⟩
  apply (mul_le_of_le_one_right (by positivity) hx.2).trans
  unfold lowEnd
  gcongr
  unfold orderAt
  omega

structure LocalBounds (n : ℕ) (a : ℂ) : Prop where
  pos : 0 ≤ pairSum (cost n) a
  diff : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ lowEnd n →
    |paired a t - paired a s| ≤
      3 * pairSum (cost n) a * n * ((2 * π * t) ^ 2 - (2 * π * s) ^ 2)
  upper : ∃ B : ℝ, (∀ s ∈ Set.Icc (0 : ℝ) (lowEnd n), paired a s ≤ B) ∧
    ∀ t ∈ Set.Icc (angle n 0) (angle n 2),
      B + 2 * (6 / (n : ℝ) ^ 5) <
        paired a t + (4.5 : ℝ) / n * pairSum (fun b ↦ Real.log ‖-1 - b‖) a

lemma retained_pair (hn : 57 ≤ n) {a : ℂ} (ha : ‖a‖ ≠ 1) (hr : ¬ removed n a)
    (h : LocalBounds n a) : PairBounds n a := by
  have hcont (i : ℕ) : Continuous (fun x : ℝ ↦ paired a (1 / orderAt n i * x)) :=
    (paired_cont ha).comp (by fun_prop : Continuous (fun x : ℝ ↦ 1 / (orderAt n i : ℝ) * x))
  refine ⟨h.pos, ?_, ?_, ?_⟩
  · intro i _
    have hz : pairSum (fun b ↦ rate b 0) a = ∫ _ in (0 : ℝ)..1, paired a 0 := by
      simp [paired, pairSum]
    rw [normalize_low hn ha hr, hz]
    apply integrate_square (hcont i) continuous_const
    intro x hx
    obtain ⟨h₁, h₂⟩ := low_mem hn i hx
    apply (h.diff _ _ le_rfl h₁ h₂).trans
    unfold scale
    apply le_of_eq
    ring
  · intro i j hij _
    rw [normalize_low hn ha hr, normalize_low hn ha hr, abs_sub_comm]
    apply integrate_square (hcont i) (hcont j)
    intro x hx
    have hd : 0 < orderAt n i := by unfold orderAt; have := (start_info hn).1; omega
    have hm : 1 / (orderAt n j : ℝ) * x ≤ 1 / (orderAt n i : ℝ) * x := by
      have hx0 := hx.1
      gcongr
      unfold orderAt
      omega
    apply (h.diff _ _ (low_mem hn j hx).1 hm (low_mem hn i hx).2).trans
    unfold scale
    apply le_of_eq
    ring
  · intro i _ t ht
    obtain ⟨B, hB, hs⟩ := h.upper
    have hb : pairSum (atLow n i) a ≤ B := by
      rw [normalize_low hn ha hr]
      have he := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (show (0 : ℝ) ≤ 1 by norm_num) ((hcont i).intervalIntegrable _ _)
        (continuous_const (y := B) |>.intervalIntegrable _ _) (fun x hx ↦ hB _ (low_mem hn i hx))
      simpa using he
    have hrc : ¬ removed n (conj a) := by
      intro h
      exact hr (by simpa using removed_conj h)
    rw [show pairSum (tax n) a = 2 * (6 / (n : ℝ) ^ 5) by simp [pairSum, tax, hr, hrc, two_mul]]
    exact lt_of_le_of_lt (add_le_add_left hb _) (hs t ht)

theorem large (hn : 57 ≤ n)
    (h : ∀ a : ℂ, aeval a (P n + 1) = 0 → ¬ removed n a → LocalBounds n a) :
    Irreducible (P n + 1) := by
  apply reduce_factors (by omega)
  intro u v hu hv huv hdu hdv
  apply exclude_pairs hn hu hv huv hdu hdv
  intro a ha
  by_cases hr : removed n a
  · exact removed_pair hn hr
  exact retained_pair hn (fun he ↦ no_unit_root (by omega : 3 ≤ n) he ha) hr (h a ha hr)

/-- The paired kernel is a rational function of the squared chord.
This secant bound avoids differentiating at a vanishing angle. -/
def chord (t : ℝ) := 2 * (1 - Real.cos (2 * π * t))
def denom (r m x : ℝ) := 1 + 2 * m * x + (r * x) ^ 2
def wave (r l m x : ℝ) := (1 + l * x) / denom r m x

lemma chord_diff {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |chord t - chord s| ≤ (2 * π * t) ^ 2 - (2 * π * s) ^ 2 := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
      |2 * (1 - Real.cos y) - 2 * (1 - Real.cos x)| ≤ y ^ 2 - x ^ 2 := by
    rw [show 2 * (1 - Real.cos y) - 2 * (1 - Real.cos x) =
      -(2 * (Real.cos y - Real.cos x)) by ring, abs_neg, Real.cos_sub_cos,
      abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * (2 * |(y + x) / 2| * |(y - x) / 2|) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0 : ℝ) ≤ 2))
            Real.abs_sin_le_abs (abs_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by
        rw [abs_of_nonneg (by linarith : 0 ≤ (y + x) / 2), abs_of_nonneg (by linarith : 0 ≤ (y - x) / 2)]
        ring
  exact h _ _ (by positivity) (by gcongr)

lemma chord_nonneg (s : ℝ) : 0 ≤ chord s :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))

lemma chord_upper {t : ℝ} (ht : 0 ≤ t) : chord t ≤ (2 * π * t) ^ 2 := by
  simpa [chord] using (abs_le.mp (chord_diff le_rfl ht)).2

lemma denom_lower {r m b x : ℝ} (hm : -r ≤ m) (hx : 0 ≤ x)
    (hb : r * x ≤ b) (hb' : b ≤ 1 / 4) :
    (1 - b) ^ 2 ≤ denom r m x := by
  have h : (1 - b) ^ 2 ≤ (1 - r * x) ^ 2 := by gcongr; linarith
  unfold denom
  nlinarith [mul_le_mul_of_nonneg_right hm hx]

lemma wave_diff {r l m b s t : ℝ} (hr : 0 ≤ r) (hm : -r ≤ m) (hl : m ≤ l) (hl' : l ≤ r)
    (hb : b ≤ 1 / 4) (hs : 0 ≤ s) (ht : 0 ≤ t) (hbs : r * s ≤ b) (hbt : r * t ≤ b) :
    |wave r l m t - wave r l m s| ≤ 3 * r / (1 - b) ^ 4 * |t - s| := by
  have h₁ := denom_lower hm hs hbs hb
  have h₂ := denom_lower hm ht hbt hb
  have hp : 0 < 1 - b := by linarith
  have h₃ : 0 < (1 - b) ^ 2 := by positivity
  have hst : 0 ≤ r * s := by positivity
  have htt : 0 ≤ r * t := by positivity
  have h₄ : |l - 2 * m - r * (r * s + r * t) - l * (r * s * (r * t))| ≤ 3 * r := by
    have he : 0 ≤ r * s * (r * t) := by positivity
    have ha : r * s * (r * t) ≤ 1 / 16 :=
      (mul_le_mul (hbs.trans hb) (hbt.trans hb) htt (by norm_num)).trans (by norm_num)
    have hf : r * s * (r * t) ≤ r * s := mul_le_of_le_one_right hst (by linarith)
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (show r * s + r * t ≤ 1 / 2 by linarith) hr,
        mul_le_mul_of_nonneg_right hl' he, mul_le_mul_of_nonneg_left ha hr]
    · linarith [mul_le_mul_of_nonneg_right (hm.trans hl) he, mul_le_mul_of_nonneg_left hf hr,
        mul_nonneg hr htt]
  rw [wave, wave, div_sub_div _ _ (h₃.trans_le h₂).ne' (h₃.trans_le h₁).ne',
    show (1 + l * t) * denom r m s - denom r m t * (1 + l * s) =
      (l - 2 * m - r * (r * s + r * t) - l * (r * s * (r * t))) * (t - s) by
        unfold denom; ring,
    abs_div, abs_mul, abs_of_pos (mul_pos (h₃.trans_le h₂) (h₃.trans_le h₁)), div_mul_eq_mul_div]
  have he : (1 - b) ^ 4 ≤ denom r m t * denom r m s := by
    rw [show 4 = 2 + 2 by decide, pow_add]
    exact mul_le_mul h₂ h₁ h₃.le (h₃.trans_le h₂).le
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h₄ (abs_nonneg _)) (by positivity) he

def gap (a : ℂ) := ‖1 - a‖ ^ 2
def rad (a : ℂ) := ‖a‖ / gap a
def lin (a : ℂ) := a.re / gap a
def mid (a : ℂ) := lin a - 2 * a.im ^ 2 / gap a ^ 2

lemma gap_eq (a : ℂ) : gap a = 1 + ‖a‖ ^ 2 - 2 * a.re := by
  simp only [gap, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

lemma gap_pos {a : ℂ} (ha : ‖a‖ ≠ 1) : 0 < gap a :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact ha norm_one)))

lemma mid_bounds {a : ℂ} (ha : ‖a‖ ≠ 1) :
    -rad a ≤ mid a ∧ mid a ≤ lin a ∧ lin a ≤ rad a := by
  have hp := gap_pos ha
  have hx := abs_le.mp (Complex.abs_re_le_norm a)
  unfold mid lin rad
  refine ⟨?_, sub_le_self _ (by positivity), div_le_div_of_nonneg_right hx.2 hp.le⟩
  field_simp
  rw [gap_eq]
  nlinarith [mul_nonneg (show 0 ≤ ‖a‖ + a.re by linarith) (sq_nonneg (‖a‖ - 1)),
    Complex.sq_norm_sub_sq_re a]

lemma turn_re (t : ℝ) : (turn t).re = Real.cos (2 * π * t) := by
  simp [turn, Complex.exp_re, mul_comm]

lemma paired_eq {a : ℂ} (ha : ‖a‖ ≠ 1) (t : ℝ) :
    paired a t = 2 * rate a 0 * wave (rad a) (lin a) (mid a) (chord t) := by
  have hp := gap_pos ha
  have hz := High.norm_turn t
  have he (z w : ℂ) (h : ‖z‖ = 1) :
      ‖z - w‖ ^ 2 = 1 + ‖w‖ ^ 2 - 2 * z.re * w.re - 2 * z.im * w.im := by
    have ht := congrArg (· ^ 2) h
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at ht ⊢
    linarith
  have h₁ : ‖turn t - a‖ ^ 2 = gap a + a.re * chord t - 2 * (turn t).im * a.im := by
    rw [he _ _ hz, gap_eq, chord, turn_re]
    ring
  have h₂ : ‖turn t - conj a‖ ^ 2 = gap a + a.re * chord t + 2 * (turn t).im * a.im := by
    rw [he _ _ hz, gap_eq, chord, turn_re, Complex.norm_conj, Complex.conj_re, Complex.conj_im]
    ring
  have him : (turn t).im ^ 2 = chord t - chord t ^ 2 / 4 := by
    rw [← Complex.sq_norm_sub_sq_re, hz, turn_re, chord]
    ring
  have hprod : ‖turn t - a‖ ^ 2 * ‖turn t - conj a‖ ^ 2 =
      gap a ^ 2 * denom (rad a) (mid a) (chord t) := by
    rw [h₁, h₂, denom, rad, mid, lin]
    field_simp
    linear_combination -4 * a.im ^ 2 * him - chord t ^ 2 * (Complex.sq_norm_sub_sq_re a)
  have hn (w : ℂ) (hw : ‖w‖ ≠ 1) : ‖turn t - w‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction)))
  have hc := hn (conj a) (by rwa [Complex.norm_conj])
  have hd : denom (rad a) (mid a) (chord t) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact mul_ne_zero (hn a ha) hc hprod
  rw [paired, rate, rate, Complex.norm_conj, div_add_div _ _ (hn a ha) hc, hprod,
    rate, show turn 0 = 1 by simp [turn], ← gap, wave, lin, h₁, h₂]
  field_simp
  ring

lemma local_of_wave (hn : 57 ≤ n) {a : ℂ} (ha : ‖a‖ ≠ 1) {b : ℝ}
    (hb : b ≤ 1 / 4) (hgap : rad a * (2 * π * lowEnd n) ^ 2 ≤ b)
    (hc : |2 * rate a 0| * (3 * rad a / (1 - b) ^ 4) ≤ 3 * pairSum (cost n) a * n)
    (hu : ∃ B : ℝ, (∀ s ∈ Set.Icc (0 : ℝ) (lowEnd n), paired a s ≤ B) ∧
      ∀ t ∈ Set.Icc (angle n 0) (angle n 2),
        B + 2 * (6 / (n : ℝ) ^ 5) <
          paired a t + (4.5 : ℝ) / n * pairSum (fun b ↦ Real.log ‖-1 - b‖) a) :
    LocalBounds n a := by
  have hr : 0 ≤ rad a := div_nonneg (norm_nonneg _) (gap_pos ha).le
  have hh (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ lowEnd n) : rad a * chord t ≤ b := by
    apply le_trans _ hgap
    apply mul_le_mul_of_nonneg_left _ hr
    apply (chord_upper ht).trans
    gcongr
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 ≤ pairSum (cost n) a := by
    have he := (show 0 ≤ |2 * rate a 0| * (3 * rad a / (1 - b) ^ 4) by positivity).trans hc
    by_contra! h
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h) hn').not_ge he
  refine ⟨hp, ?_, hu⟩
  intro s t hs hst ht
  obtain ⟨h₁, h₂, h₃⟩ := mid_bounds ha
  have hd := wave_diff hr h₁ h₂ h₃ hb (chord_nonneg s) (chord_nonneg t)
    (hh s hs (hst.trans ht)) (hh t (hs.trans hst) ht)
  rw [paired_eq ha, paired_eq ha, ← mul_sub, abs_mul]
  apply (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul hc (chord_diff hs hst) (abs_nonneg _) (by positivity)

lemma positive_low {a : ℂ} (ha : ‖a‖ ≠ 1) {b : ℝ} (hb : b ≤ 1 / 4)
    (hgap : rad a * (2 * π * lowEnd n) ^ 2 ≤ b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (lowEnd n))
    (hpos : 0 ≤ rate a 0) :
    paired a t ≤ 2 * rate a 0 * (1 + 3 * b / (1 - b) ^ 4) := by
  have hr : 0 ≤ rad a := div_nonneg (norm_nonneg _) (gap_pos ha).le
  have ht' := ht.1
  have hbt : rad a * chord t ≤ b := by
    apply le_trans _ hgap
    apply mul_le_mul_of_nonneg_left _ hr
    apply (chord_upper ht').trans
    have := ht.2
    gcongr
  obtain ⟨h₁, h₂, h₃⟩ := mid_bounds ha
  have hc := chord_nonneg t
  have hw := wave_diff hr h₁ h₂ h₃ hb le_rfl hc (by rw [mul_zero]; exact (mul_nonneg hr hc).trans hbt) hbt
  rw [sub_zero, abs_of_nonneg hc, div_mul_eq_mul_div, mul_assoc] at hw
  have he : wave (rad a) (lin a) (mid a) 0 = 1 := by simp [wave, denom]
  rw [he] at hw
  rw [paired_eq ha]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbt (by norm_num : (0 : ℝ) ≤ 3))
    (show 0 ≤ (1 - b) ^ 4 by positivity)
  linarith [(abs_le.mp hw).2]

lemma reciprocal_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y) ≤ 1 / x + 1 / y := by
  field_simp
  nlinarith [sq_nonneg (x - y)]

lemma pair_mean {a : ℂ} (ha : ‖a‖ ≠ 1) (t : ℝ) :
    4 / (2 * (1 + ‖a‖ ^ 2 - 2 * (turn t).re * a.re)) ≤
      1 / ‖turn t - a‖ ^ 2 + 1 / ‖turn t - conj a‖ ^ 2 := by
  have he : ‖turn t - a‖ ^ 2 + ‖turn t - conj a‖ ^ 2 =
      2 * (1 + ‖a‖ ^ 2 - 2 * (turn t).re * a.re) := by
    have ht := congrArg (· ^ 2) (High.norm_turn t)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im] at ht ⊢
    linarith
  have hp (w : ℂ) (hw : ‖w‖ ≠ 1) : 0 < ‖turn t - w‖ ^ 2 := by
    apply sq_pos_of_ne_zero
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    rintro rfl
    exact hw (High.norm_turn t)
  rw [← he]
  exact reciprocal_pair (hp a ha) (hp _ (by rwa [Complex.norm_conj]))

lemma paired_mul (a : ℂ) (t : ℝ) : paired a t = (‖a‖ ^ 2 - 1) *
    (1 / ‖turn t - a‖ ^ 2 + 1 / ‖turn t - conj a‖ ^ 2) := by
  rw [paired, rate, rate, Complex.norm_conj, mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one]

lemma exterior_high {a : ℂ} (ha : 1 < ‖a‖) (t : ℝ) :
    (‖a‖ ^ 2 - 1) * (4 / (2 * (1 + ‖a‖ ^ 2 - 2 * (turn t).re * a.re))) ≤ paired a t := by
  rw [paired_mul]
  exact mul_le_mul_of_nonneg_left (pair_mean ha.ne' t) (by nlinarith)

lemma interior_low {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) (hx : 0 ≤ (turn t).re * a.re) :
    paired a t ≤ (‖a‖ ^ 2 - 1) * (2 / (1 + ‖a‖ ^ 2)) := by
  rw [paired_mul]
  have hp : 0 < 1 + ‖a‖ ^ 2 - 2 * (turn t).re * a.re := by
    have h' := (le_abs_self ((turn t).re * a.re))
    rw [abs_mul] at h'
    have hu := mul_le_mul (Complex.abs_re_le_norm (turn t)) (Complex.abs_re_le_norm a)
      (abs_nonneg _) (norm_nonneg _)
    rw [High.norm_turn] at hu
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne)]
  apply mul_le_mul_of_nonpos_left _ (by nlinarith [norm_nonneg a])
  apply le_trans _ (pair_mean ha.ne t)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- At a root, the squared moduli of the geometric sums have product one.
The arithmetic mean bound can be applied before estimating the numerators. -/
lemma root_am {a : ℂ} (ha : aeval a (P n + 1) = 0) :
    0 ≤ ∑ i ∈ range n, ((‖a‖ ^ 2) ^ (i + 1) - ‖a‖ ^ 2 +
      2 * (a.re - (a ^ (i + 1)).re)) := by
  let f := fun i : ℕ ↦ ‖∑ j ∈ range (i + 1), a ^ j‖ ^ 2
  have hp : ∏ i ∈ range n, f i = 1 := by
    simp only [map_add, map_one, P, map_prod, map_sum, map_pow, aeval_X] at ha
    unfold f
    rw [prod_pow, ← norm_prod, eq_neg_of_add_eq_zero_left ha, norm_neg, norm_one, one_pow]
  have hf (i : ℕ) (hi : i ∈ range n) : 0 < f i := by
    have ht : ∏ i ∈ range n, f i ≠ 0 := by rw [hp]; norm_num
    exact lt_of_le_of_ne (sq_nonneg _) ((Finset.prod_ne_zero_iff.mp ht) _ hi).symm
  have hm : 0 ≤ ∑ i ∈ range n, (f i - 1) := by
    have ht := sum_le_sum (s := range n) (fun i hi ↦ Real.log_le_sub_one_of_pos (hf i hi))
    rw [← Real.log_prod (fun i hi ↦ (hf i hi).ne'), hp, Real.log_one] at ht
    exact ht
  have he (w : ℂ) : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * w.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  calc
    _ ≤ (∑ i ∈ range n, (f i - 1)) * ‖a - 1‖ ^ 2 := mul_nonneg hm (sq_nonneg _)
    _ = _ := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      unfold f
      rw [sub_mul, one_mul, ← mul_pow, ← norm_mul, geom_sum_mul, he, he a, norm_pow, pow_right_comm]
      ring

lemma tail_bound {a : ℂ} (ha : ‖a‖ < 1) (hx : a.re ≤ 0) (k : ℕ) :
    -(2 * ‖a‖ ^ 2) ≤ ∑ i ∈ range k, (a ^ (i + 1 + 1)).re := by
  have hd : 1 ≤ ‖a - 1‖ := by
    have h := Complex.abs_re_le_norm (a - 1)
    rw [Complex.sub_re, Complex.one_re] at h
    linarith [(abs_le.mp h).1]
  have hg : ‖∑ i ∈ range k, a ^ i‖ ≤ 2 := by
    apply le_trans (le_mul_of_one_le_right (norm_nonneg _) hd)
    rw [← norm_mul, geom_sum_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg a) ha.le (n := k)]
  rw [← Complex.re_sum]
  apply le_trans _ (abs_le.mp (Complex.abs_re_le_norm _)).1
  rw [neg_le_neg_iff]
  rw [show (∑ i ∈ range k, a ^ (i + 1 + 1)) = ∑ i ∈ range k, a ^ i * a ^ 2 from
    sum_congr rfl (fun i _ ↦ pow_add a i 2)]
  rw [← sum_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)

lemma inner_defect {a : ℂ} (hn : 57 ≤ n) (ha : aeval a (P n + 1) = 0)
    (hi : ‖a‖ < 1) (hx : a.re ≤ 0) :
    (n - 12 : ℝ) * (1 - (‖a‖ ^ 2) ^ 12) ≤ 4 ∧ -1 / 25 ≤ a.re := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_add, map_one, aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, eval_zero_P] at ha
    norm_num at ha
  have hr := norm_pos_iff.mpr ha0
  let y := ‖a‖ ^ 2
  have hy : 0 < y := by unfold y; positivity
  have hy' : y ≤ 1 := by unfold y; nlinarith
  have ht := root_am ha
  have hs : -(2 * y) + a.re ≤ ∑ i ∈ range n, (a ^ (i + 1)).re := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [hk, sum_range_succ', zero_add, pow_one]
    exact add_le_add_left (tail_bound hi hx k) _
  have hsum : ∑ i ∈ range n, (y ^ (i + 1) - y) ≤ (n - 12 : ℝ) * (y ^ 12 * y - y) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 12 ≤ n by omega)
    rw [hk, sum_range_add]
    have h₁ : ∑ i ∈ range 12, (y ^ (i + 1) - y) ≤ 0 := by
      apply sum_nonpos
      intro i _
      rw [pow_succ, sub_nonpos]
      exact mul_le_of_le_one_left hy.le (pow_le_one₀ hy.le hy')
    have h₂ : ∑ i ∈ range k, (y ^ (12 + i + 1) - y) ≤ ∑ _i ∈ range k, (y ^ 12 * y - y) := by
      apply sum_le_sum
      intro i _
      rw [pow_succ]
      exact sub_le_sub (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hy.le hy' (by omega : 12 ≤ 12 + i)) hy.le) le_rfl
    rw [sum_const, card_range, nsmul_eq_mul] at h₂
    push_cast
    linarith
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at ht
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  change 0 ≤ (∑ i ∈ range n, y ^ (i + 1)) - n * y + 2 * (n * a.re - ∑ i ∈ range n, (a ^ (i + 1)).re) at ht
  have hh : (n - 12 : ℝ) * (1 - y ^ 12) * y ≤ 4 * y + 2 * ((n : ℝ) - 1) * a.re := by
    linarith
  constructor
  · apply le_of_mul_le_mul_right _ hy
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * ((n : ℝ) - 1)) hx]
  · have hz : 0 ≤ (n - 12 : ℝ) * (1 - y ^ 12) * y :=
      mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (pow_le_one₀ hy.le hy'))) hy.le
    linarith [mul_le_mul_of_nonpos_right (show (57 : ℝ) ≤ n by linarith) hx]

lemma defect_small {y N : ℝ} (hn : 57 ≤ N) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hd : (N - 12) * (1 - y ^ 12) ≤ 4) : N * (1 - y) ≤ 1 / 2 := by
  have hp : 9 / 10 ≤ y ^ 12 := by
    linarith [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr (pow_le_one₀ hy hy' (n := 12)))]
  have hs : 12 * (9 / 10) ≤ ∑ j ∈ range 12, y ^ j := by
    have ht : ∑ _j ∈ range 12, (9 / 10 : ℝ) ≤ ∑ j ∈ range 12, y ^ j := by
      apply sum_le_sum
      intro i hi
      exact hp.trans (pow_le_pow_of_le_one hy hy' (mem_range.mp hi).le)
    simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] using ht
  have he : (∑ j ∈ range 12, y ^ j) * (1 - y) = 1 - y ^ 12 := by
    linarith [geom_sum_mul y 12]
  have h₁ : 12 * (9 / 10) * (1 - y) ≤ 1 - y ^ 12 := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right hs (by linarith)
  have h₂ := mul_le_mul (show 3 / 4 * N ≤ N - 12 by linarith) h₁
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hy')) (by linarith)
  linarith

lemma near_neg_rate (hn : 57 ≤ n) {a : ℂ} (hi : ‖a‖ < 1)
    (ht : (4 : ℝ) / 3 ≤ ‖-1 - a‖) {t : ℝ} (h : t ∈ Set.Icc (angle n 0) (angle n 2)) :
    ‖a‖ ^ 2 - 1 ≤ rate a t := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (-1 : ℂ) (turn t) a
  rw [norm_sub_rev (-1 : ℂ) (turn t), sub_neg_eq_add] at h₁
  have hd : 1 ≤ ‖turn t - a‖ := by linarith [High.near_neg hn h]
  have h₂ : 1 ≤ ‖turn t - a‖ ^ 2 := one_le_pow₀ hd
  rw [rate, le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonpos_left h₂ (show ‖a‖ ^ 2 - 1 ≤ 0 by nlinarith [norm_nonneg a])]

lemma inner_left_upper (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hi : ‖a‖ < 1) (hx : a.re ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc (angle n 0) (angle n 2)) :
    6 / (n : ℝ) ^ 5 < rate a t + 4.5 / (n : ℝ) * Real.log ‖-1 - a‖ := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hd, hr⟩ := inner_defect hn ha hi hx
  have hy : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hb := defect_small hn' (sq_nonneg _) hy hd
  have h₁ : 9 / 10 ≤ ‖a‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hy)]
  have h₂ : 4 / 3 ≤ ‖-1 - a‖ := by
    have he : ‖-1 - a‖ ^ 2 = 1 + ‖a‖ ^ 2 + 2 * a.re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
      ring
    nlinarith [norm_nonneg (-1 - a)]
  have hl : 1 / 4 ≤ Real.log ‖-1 - a‖ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < ‖-1 - a‖))
    rw [Real.log_inv] at h
    have h' : ‖-1 - a‖⁻¹ ≤ 3 / 4 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    linarith
  apply lt_of_lt_of_le _ (add_le_add (near_neg_rate hn hi h₂ ht)
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (4.5 : ℝ) / n)))
  apply (mul_lt_mul_iff_right₀ hn0).mp
  rw [mul_add, ← mul_assoc (n : ℝ) (4.5 / n), mul_div_cancel₀ _ hn0.ne']
  have he : (n : ℝ) * (6 / (n : ℝ) ^ 5) < 1 / 4 := by
    have hp : (57 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := by gcongr
    field_simp
    linarith
  linarith

lemma pair_cost (n : ℕ) (a : ℂ) :
    pairSum (cost n) a = 2 * (24 / (n : ℝ) ^ 2 - 5 / (n : ℝ) * rate a 0) := by
  have he : rate (conj a) 0 = rate a 0 := by
    have h := Complex.norm_conj (1 - a)
    rw [map_sub, map_one] at h
    rw [rate, rate, show turn 0 = 1 by simp [turn], Complex.norm_conj, h]
  rw [pairSum, cost, cost, he, two_mul]

lemma low_size (hn : 57 ≤ n) : (2 * π * lowEnd n) ^ 2 ≤ 0.0131 := by
  have hd : (55 : ℝ) ≤ orderAt n 0 := by
    exact_mod_cast (show 55 ≤ orderAt n 0 by unfold orderAt; have := (start_info hn).1; omega)
  have ht : 2 * π * lowEnd n ≤ 0.1144 := by
    rw [lowEnd, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith [Real.pi_lt_d4]
  have h₀ : 0 ≤ 2 * π * lowEnd n := by unfold lowEnd; positivity
  nlinarith

lemma inner_far (hn : 57 ≤ n) {a : ℂ} (hi : ‖a‖ < 1) (hg : 1 / 4 ≤ gap a)
    (hu : ∃ B : ℝ, (∀ s ∈ Set.Icc (0 : ℝ) (lowEnd n), paired a s ≤ B) ∧
      ∀ t ∈ Set.Icc (angle n 0) (angle n 2),
        B + 2 * (6 / (n : ℝ) ^ 5) <
          paired a t + (4.5 : ℝ) / n * pairSum (fun b ↦ Real.log ‖-1 - b‖) a) :
    LocalBounds n a := by
  have hr : rad a ≤ 4 := by
    rw [rad, div_le_iff₀ (gap_pos hi.ne)]
    linarith
  have h₀ : rate a 0 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg a]) (sq_nonneg _)
  apply local_of_wave hn hi.ne (by norm_num : (0.053 : ℝ) ≤ 1 / 4) _ _ hu
  · exact (mul_le_mul hr (low_size hn) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [pair_cost, abs_of_nonpos (show 2 * rate a 0 ≤ 0 by linarith)]
    have hc : 3 * rad a / (1 - 0.053) ^ 4 ≤ 15 := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    apply (mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ -(2 * rate a 0))).trans
    field_simp
    linarith

lemma inner_left (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hi : ‖a‖ < 1) (hx : a.re ≤ 0) : LocalBounds n a := by
  have hg : 1 / 4 ≤ gap a := by rw [gap_eq]; nlinarith
  apply inner_far hn hi hg
  refine ⟨0, ?_, ?_⟩
  · intro s _
    rw [paired_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg a]) (by positivity)
  · intro t ht
    have hc : aeval (conj a) (P n + 1) = 0 := by rw [High.conj_eval, ha, map_zero]
    have h₁ := inner_left_upper hn ha hi hx ht
    have h₂ := inner_left_upper hn hc (by rwa [Complex.norm_conj]) (by rwa [Complex.conj_re]) ht
    rw [paired, pairSum]
    linarith

lemma away_zero (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) :
    1 / 4 ≤ (n : ℝ) * ‖a‖ := by
  by_contra! h
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : ‖a‖ ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hn' (norm_nonneg a), norm_nonneg a]
  have hs (i : ℕ) : ‖∑ j ∈ range i, a ^ j‖ ≤ 2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [geom_sum_succ]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_one]
      linarith [mul_le_mul h₀ ih (norm_nonneg _) (by norm_num)]
  let f := fun i : ℕ ↦ a * ∑ j ∈ range i, a ^ j
  have he : (∏ i ∈ range n, (1 + f i)) = -1 := by
    simp only [P, map_add, map_one, map_prod, map_sum, map_pow, aeval_X] at ha
    rw [← eq_neg_of_add_eq_zero_left ha]
    apply prod_congr rfl
    intro i _
    rw [geom_sum_succ, add_comm]
  have hb : ∑ i ∈ range n, ‖f i‖ ≤ 1 / 2 := by
    calc
      _ ≤ ∑ _i ∈ range n, ‖a‖ * 2 := by
        apply sum_le_sum
        intro i _
        unfold f
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hs i) (norm_nonneg _)
      _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul]; linarith
  have ht := (range n).norm_prod_one_add_sub_one_le f
  rw [he, show (-1 : ℂ) - 1 = -2 by ring, norm_neg, Complex.norm_ofNat] at ht
  have hx := (Real.exp_le_exp.mpr hb).trans (Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  norm_num at hx
  linarith

lemma high_chord (_hn : 57 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (angle n 0) (angle n 2)) :
    ‖turn t + 1‖ = 0 := by
  rw [show t = 1 / 2 from le_antisymm ht.2 ht.1, High.half, neg_add_cancel, norm_zero]

lemma high_small (_hn : 57 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (angle n 0) (angle n 2)) :
    (turn t).re ≤ 0 ∧ (n : ℝ) * (turn t).im ^ 2 ≤ 1 / 8 := by
  rw [show t = 1 / 2 from le_antisymm ht.2 ht.1, High.half]
  norm_num

lemma split_upper {A d : ℝ} (ha : 1 ≤ A) (hd : d ^ 2 ≤ 1 / 100) :
    1 / (A - d) + 1 / (A + d) ≤ 2 / A + 3 * d ^ 2 := by
  have hm : 0 < A - d := by nlinarith
  have hp : 0 < A + d := by nlinarith
  have ha' : 0 < A := by linarith
  have h : 2 ≤ 3 * A * (A ^ 2 - d ^ 2) := by
    have h₁ : 9 / 10 ≤ A ^ 2 - d ^ 2 := by nlinarith
    nlinarith [mul_le_mul ha h₁ (by norm_num) ha'.le]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg d)]

lemma inner_right_high (hn : 57 ≤ n) {a : ℂ} (hi : ‖a‖ < 1) (hx : 0 ≤ a.re)
    {t : ℝ} (ht : t ∈ Set.Icc (angle n 0) (angle n 2)) :
    (n : ℝ) * ((‖a‖ ^ 2 - 1) * (2 / (1 + ‖a‖ ^ 2)) - paired a t) ≤ 3 / 2 * ‖a‖ ^ 2 := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hz, him⟩ := high_small hn ht
  let d := 2 * (turn t).im * a.im
  let A := 1 + ‖a‖ ^ 2
  have ha : 1 ≤ A := by unfold A; nlinarith
  have hd : (n : ℝ) * d ^ 2 ≤ 1 / 2 * ‖a‖ ^ 2 := by
    unfold d
    linarith [mul_le_mul_of_nonneg_right him (sq_nonneg a.im),
      Complex.sq_norm_sub_sq_re a, sq_nonneg a.re]
  have hd' : d ^ 2 ≤ 1 / 100 := by
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg d), norm_nonneg a]
  have he (w : ℂ) : ‖turn t - w‖ ^ 2 =
      1 + ‖w‖ ^ 2 - 2 * (turn t).re * w.re - 2 * (turn t).im * w.im := by
    have hu := congrArg (· ^ 2) (High.norm_turn t)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hu ⊢
    linarith
  have hneg := mul_nonpos_of_nonpos_of_nonneg hz hx
  have h₁ : A - d ≤ ‖turn t - a‖ ^ 2 := by rw [he]; unfold A d; linarith
  have h₂ : A + d ≤ ‖turn t - conj a‖ ^ 2 := by
    rw [he, Complex.norm_conj, Complex.conj_re, Complex.conj_im]
    unfold A d
    linarith
  have hsum := (add_le_add (one_div_le_one_div_of_le (by nlinarith) h₁)
    (one_div_le_one_div_of_le (by nlinarith) h₂)).trans (split_upper ha hd')
  have hr : ‖a‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg a]
  have hlow := mul_le_mul_of_nonpos_left hsum hr
  rw [paired_mul]
  apply le_trans _ (show (n : ℝ) * (3 * d ^ 2) ≤ 3 / 2 * ‖a‖ ^ 2 by linarith)
  apply mul_le_mul_of_nonneg_left _ hn0.le
  unfold A at hlow
  linarith [mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg d)]

lemma log_right {a : ℂ} (hi : ‖a‖ < 1) (hx : 0 ≤ a.re) :
    ‖a‖ ^ 2 / 4 ≤ Real.log ‖-1 - a‖ := by
  have he : ‖-1 - a‖ ^ 2 = 1 + ‖a‖ ^ 2 + 2 * a.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    ring
  have hp : 0 < 1 + ‖a‖ ^ 2 := by positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h' : (1 + ‖a‖ ^ 2)⁻¹ ≤ 1 - ‖a‖ ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right (show ‖a‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg a]) (sq_nonneg ‖a‖)]
  have h₁ := Real.log_le_log hp (show 1 + ‖a‖ ^ 2 ≤ ‖-1 - a‖ ^ 2 by linarith)
  rw [Real.log_pow] at h₁
  norm_num at h₁
  linarith

lemma inner_right_upper (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hi : ‖a‖ < 1) (hx : 0 ≤ a.re) {t : ℝ} (ht : t ∈ Set.Icc (angle n 0) (angle n 2)) :
    (‖a‖ ^ 2 - 1) * (2 / (1 + ‖a‖ ^ 2)) + 2 * (6 / (n : ℝ) ^ 5) <
      paired a t + (4.5 : ℝ) / n * pairSum (fun b ↦ Real.log ‖-1 - b‖) a := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h₀ : 12 / (n : ℝ) ^ 4 < ‖a‖ ^ 2 / 2 := by
    have hb := pow_le_pow_left₀ (by norm_num) (away_zero hn ha) 2
    rw [mul_pow] at hb
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul (show (1000 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith) hb (by norm_num) (by positivity)]
  have h₁ : ‖conj a‖ < 1 := by rwa [Complex.norm_conj]
  have h₂ := log_right h₁ (by rwa [Complex.conj_re])
  rw [Complex.norm_conj] at h₂
  have he : (n : ℝ) * (2 * (6 / (n : ℝ) ^ 5)) = 12 / (n : ℝ) ^ 4 := by field_simp; ring
  apply (mul_lt_mul_iff_right₀ hn0).mp
  rw [mul_add, he, mul_add, ← mul_assoc (n : ℝ) (4.5 / n), mul_div_cancel₀ _ hn0.ne', pairSum]
  linarith [inner_right_high hn hi hx ht, log_right hi hx, h₂, sq_nonneg ‖a‖]

lemma right_low (hn : 57 ≤ n) {a : ℂ} (hi : ‖a‖ < 1) (hx : 0 ≤ a.re)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (lowEnd n)) :
    paired a s ≤ (‖a‖ ^ 2 - 1) * (2 / (1 + ‖a‖ ^ 2)) := by
  apply interior_low hi
  apply mul_nonneg _ hx
  have ht : chord s ≤ 0.0131 := by
    apply (chord_upper hs.1).trans
    apply le_trans _ (low_size hn)
    have hs₀ := hs.1
    have hs₁ := hs.2
    gcongr
  rw [turn_re]
  unfold chord at ht
  linarith

lemma inner_right (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hi : ‖a‖ < 1) (hx : 0 ≤ a.re) (hg : 1 / 4 ≤ gap a) : LocalBounds n a := by
  apply inner_far hn hi hg
  exact ⟨_, fun _ hs ↦ right_low hn hi hx hs, fun _ ht ↦ inner_right_upper hn ha hi hx ht⟩

/-- Control near 1 using the fourth power of the distance. Both signs
of the radial defect use the same variation estimate. -/
structure Near (n : ℕ) (a : ℂ) : Prop where
  angle : rad a * (2 * π * lowEnd n) ^ 2 ≤ 1 / 4
  defect : (n : ℝ) * |‖a‖ ^ 2 - 1| ≤ 5 * gap a ^ 2

lemma near_charge (hn : 57 ≤ n) {a : ℂ} (ha : ‖a‖ ≠ 1) (hg : gap a ≤ 1 / 4)
    (h : Near n a) : |2 * rate a 0| * n ≤ 5 / 2 ∧ |2 * rate a 0| * n * rad a ≤ 11 := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := gap_pos ha
  have hd := h.defect
  have h₀ : ‖a‖ ≤ 11 / 10 := by
    have h₁ := mul_le_mul_of_nonneg_right hn' (abs_nonneg (‖a‖ ^ 2 - 1))
    have h₂ : gap a ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
    nlinarith [le_abs_self (‖a‖ ^ 2 - 1)]
  have hq : |2 * rate a 0| * n ≤ 10 * gap a := by
    rw [rate, show turn 0 = 1 by simp [turn], ← gap, abs_mul, abs_div,
      abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp
    linarith
  constructor
  · linarith
  · rw [rad, ← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [mul_le_mul hq h₀ (norm_nonneg _) (by positivity)]

lemma near_cost (hn : 57 ≤ n) {a : ℂ} (ha : ‖a‖ ≠ 1) (hg : gap a ≤ 1 / 4)
    (h : Near n a) {b : ℝ} (hb : b ≤ 1 / 4) :
    |2 * rate a 0| * (3 * rad a / (1 - b) ^ 4) ≤ 3 * pairSum (cost n) a * n := by
  obtain ⟨h₁, h₂⟩ := near_charge hn ha hg h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 ≤ rad a := div_nonneg (norm_nonneg _) (gap_pos ha).le
  have hd : (3 / 4 : ℝ) ^ 4 ≤ (1 - b) ^ 4 := by gcongr; linarith
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self (2 * rate a 0)) hn0.le
  apply le_of_mul_le_mul_right _ hn0
  have he : 3 * pairSum (cost n) a * n * n = 144 - 30 * rate a 0 * n := by
    rw [pair_cost]
    field_simp
    ring
  rw [he, ← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd).trans
  rw [div_le_iff₀ (by norm_num)]
  linarith

lemma near_log {a : ℂ} (hi : 1 < ‖a‖) (hg : gap a ≤ 1 / 4) :
    4 / 9 ≤ Real.log ‖-1 - a‖ := by
  have he : ‖-1 - a‖ ^ 2 = 1 + ‖a‖ ^ 2 + 2 * a.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    ring
  rw [gap_eq] at hg
  have ht : 9 / 5 ≤ ‖-1 - a‖ := by nlinarith [norm_nonneg (-1 - a)]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < ‖-1 - a‖))
  rw [Real.log_inv] at h
  have h' : ‖-1 - a‖⁻¹ ≤ 5 / 9 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  linarith

lemma near_outer_low (hn : 57 ≤ n) {a : ℂ} (hi : 1 < ‖a‖) (hg : gap a ≤ 1 / 4)
    (h : Near n a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (lowEnd n)) :
    paired a s ≤ (39 / 10 : ℝ) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 ≤ rate a 0 := div_nonneg (by nlinarith) (sq_nonneg _)
  obtain ⟨h₁, h₂⟩ := near_charge hn hi.ne' hg h
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * rate a 0)] at h₁ h₂
  let b := rad a * (2 * π * lowEnd n) ^ 2
  have hb : b ≤ 1 / 4 := h.angle
  have hr : 0 ≤ rad a := div_nonneg (norm_nonneg _) (gap_pos hi.ne').le
  have hd : (3 / 4 : ℝ) ^ 4 ≤ (1 - b) ^ 4 := by gcongr; linarith
  apply (positive_low hi.ne' hb le_rfl hs hp).trans
  rw [le_div_iff₀ hn0, mul_add, mul_one, add_mul, ← mul_div_assoc, div_mul_eq_mul_div]
  have hb₀ : 0 ≤ b := by unfold b; positivity
  apply (add_le_add h₁ (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd)).trans
  have ht := mul_le_mul h₂ (low_size hn) (sq_nonneg _) (by norm_num)
  unfold b
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by norm_num)]
  linarith

lemma near_outer_high (hn : 57 ≤ n) {a : ℂ} (hi : 1 < ‖a‖) (hg : gap a ≤ 1 / 4) (t : ℝ) :
    (39 / 10 : ℝ) / n + 2 * (6 / (n : ℝ) ^ 5) <
      paired a t + (4.5 : ℝ) / n * pairSum (fun b ↦ Real.log ‖-1 - b‖) a := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx := near_log hi hg
  have he : gap (conj a) = gap a := by rw [gap_eq, gap_eq, Complex.norm_conj, Complex.conj_re]
  have hy := near_log (a := conj a) (by rwa [Complex.norm_conj]) (by rwa [he])
  have hp : 0 ≤ paired a t := by
    rw [paired_mul]
    exact mul_nonneg (by nlinarith) (by positivity)
  have ht : 2 * (6 / (n : ℝ) ^ 5) < (1 / 10 : ℝ) / n := by
    have hq : (57 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := by gcongr
    field_simp
    linarith
  rw [pairSum]
  have hl := mul_le_mul_of_nonneg_left (add_le_add hx hy) (show 0 ≤ (4.5 : ℝ) / n by positivity)
  apply lt_of_lt_of_le (add_lt_add_right ht _)
  apply le_trans _ (add_le_add hp hl)
  exact le_of_eq (by ring)

lemma near_local (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hg : gap a ≤ 1 / 4) (h : Near n a) : LocalBounds n a := by
  have hne : ‖a‖ ≠ 1 := fun he ↦ no_unit_root (by omega : 3 ≤ n) he ha
  apply local_of_wave hn hne (le_refl (1 / 4)) h.angle (near_cost hn hne hg h le_rfl)
  rcases lt_or_gt_of_ne hne with hi | hi
  · have hx : 0 ≤ a.re := by rw [gap_eq] at hg; nlinarith
    exact ⟨_, fun _ hs ↦ right_low hn hi hx hs, fun _ ht ↦ inner_right_upper hn ha hi hx ht⟩
  · exact ⟨_, fun _ hs ↦ near_outer_low hn hi hg h hs, fun t _ ↦ near_outer_high hn hi hg t⟩

def height (a : ℂ) := ‖-1 - a‖ ^ 2
def offset (a : ℂ) (t : ℝ) := 1 + ‖a‖ ^ 2 - 2 * (turn t).re * a.re

lemma height_eq (a : ℂ) : height a = 1 + ‖a‖ ^ 2 + 2 * a.re := by
  simp only [height, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  ring

lemma offset_eq (a : ℂ) (t : ℝ) :
    offset a t = height a - ‖turn t + 1‖ ^ 2 * a.re := by
  have h := congrArg (· ^ 2) (High.norm_turn t)
  rw [offset, height_eq]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at h ⊢
  linear_combination a.re * h

lemma offset_pos {a : ℂ} (hi : 1 < ‖a‖) (t : ℝ) : 0 < offset a t := by
  have h := mul_le_mul (Complex.abs_re_le_norm (turn t)) (Complex.abs_re_le_norm a)
    (abs_nonneg _) (norm_nonneg _)
  rw [← abs_mul, High.norm_turn] at h
  unfold offset
  nlinarith [(abs_le.mp h).2, sq_pos_of_ne_zero (sub_ne_zero.mpr hi.ne')]

def spanLow (n : ℕ) (a : ℂ) := rad a * (2 * π * lowEnd n) ^ 2
def excess (n : ℕ) (a : ℂ) := (n : ℝ) * (‖a‖ ^ 2 - 1)

/-- Scalar exterior conditions. The height correction is the contribution
of evaluation at -1. The variable D bounds the high-angle denominator. -/
structure Outer (n : ℕ) (a : ℂ) : Prop where
  size : spanLow n a ≤ 0.056
  initial : excess n a / gap a ≤ 3
  growth : excess n a / gap a * rad a ≤ 6.2
  compare : ∃ D : ℝ, (∀ t ∈ Set.Icc (angle n 0) (angle n 2), offset a t ≤ D) ∧
    excess n a / gap a * (1 + 3 * spanLow n a / (1 - spanLow n a) ^ 4) + 1 / 1000 <
      excess n a / D + 4.5 * Real.log ‖-1 - a‖

lemma excess_rate (a : ℂ) (n : ℕ) : excess n a / gap a = n * rate a 0 := by
  rw [excess, rate, show turn 0 = 1 by simp [turn], ← gap, mul_div_assoc]

lemma outer_cost (hn : 57 ≤ n) {a : ℂ} (hi : 1 < ‖a‖) (h : Outer n a) :
    |2 * rate a 0| * (3 * rad a / (1 - spanLow n a) ^ 4) ≤ 3 * pairSum (cost n) a * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 ≤ rate a 0 := div_nonneg (by nlinarith) (sq_nonneg _)
  have hr : 0 ≤ rad a := div_nonneg (norm_nonneg _) (gap_pos hi.ne').le
  have h₁ := h.initial
  have h₂ := h.growth
  rw [excess_rate] at h₁ h₂
  have hd : (0.944 : ℝ) ^ 4 ≤ (1 - spanLow n a) ^ 4 := by gcongr; linarith [h.size]
  apply le_of_mul_le_mul_right _ hn0
  have he : 3 * pairSum (cost n) a * n * n = 144 - 30 * rate a 0 * n := by
    rw [pair_cost]
    field_simp
    ring
  rw [he, abs_of_nonneg (by positivity : 0 ≤ 2 * rate a 0), ← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd).trans
  rw [div_le_iff₀ (by norm_num)]
  linarith

lemma outer_local (hn : 57 ≤ n) {a : ℂ} (hi : 1 < ‖a‖) (h : Outer n a) : LocalBounds n a := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp : 0 ≤ rate a 0 := div_nonneg (by nlinarith) (sq_nonneg _)
  have hb := h.size.trans (show (0.056 : ℝ) ≤ 1 / 4 by norm_num)
  apply local_of_wave hn hi.ne' hb le_rfl (outer_cost hn hi h)
  refine ⟨_, fun _ hs ↦ positive_low hi.ne' hb le_rfl hs hp, ?_⟩
  intro t ht
  obtain ⟨D, hD, hd⟩ := h.compare
  have hhigh : 2 * (excess n a / D) ≤ n * paired a t := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (exterior_high hi t) hn0.le)
    have h₁ := div_le_div_of_nonneg_left (show 0 ≤ excess n a from
      mul_nonneg hn0.le (by nlinarith)) (offset_pos hi t) (hD t ht)
    apply (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2)).trans
    have hoff := offset_pos hi t
    change 2 * (excess n a / offset a t) ≤ n * ((‖a‖ ^ 2 - 1) * (4 / (2 * offset a t)))
    unfold excess
    apply le_of_eq
    field_simp; ring
  have he : (n : ℝ) * (2 * (6 / (n : ℝ) ^ 5)) ≤ 2 / 1000 := by
    have hq : (57 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := by gcongr
    field_simp
    linarith
  have hc : ‖-1 - conj a‖ = ‖-1 - a‖ := by
    simpa only [map_sub, map_neg, map_one] using Complex.norm_conj (-1 - a)
  rw [excess_rate] at hd
  apply (mul_lt_mul_iff_right₀ hn0).mp
  rw [mul_add, mul_add (n : ℝ) (paired a t), ← mul_assoc (n : ℝ) (4.5 / n),
    mul_div_cancel₀ _ hn0.ne', pairSum, hc]
  linarith

theorem large_of_envelopes (hn : 57 ≤ n)
    (hc : ∀ a : ℂ, aeval a (P n + 1) = 0 → ¬ removed n a → gap a ≤ 1 / 4 → Near n a)
    (ho : ∀ a : ℂ, aeval a (P n + 1) = 0 → 1 < ‖a‖ → 1 / 4 < gap a → Outer n a) :
    Irreducible (P n + 1) := by
  apply large hn
  intro a ha hr
  rcases le_or_gt (gap a) (1 / 4) with hg | hg
  · exact near_local hn ha hg (hc a ha hr hg)
  have hne : ‖a‖ ≠ 1 := fun he ↦ no_unit_root (by omega : 3 ≤ n) he ha
  rcases lt_or_gt_of_ne hne with hi | hi
  · rcases le_total a.re 0 with hx | hx
    · exact inner_left hn ha hi hx
    · exact inner_right hn ha hi hx hg.le
  · exact outer_local hn hi (ho a ha hi hg)

/-- An elementary radial bound avoiding an infinite-series estimate.
The arithmetic mean of the first i+1 powers of r dominates r^(i/2). -/
lemma geom_log {r : ℝ} (hr : 0 < r) (i : ℕ) :
    Real.log (i + 1 : ℝ) + (i : ℝ) / 2 * Real.log r ≤
      Real.log (∑ j ∈ range (i + 1), r ^ j) := by
  let G := ∑ j ∈ range (i + 1), r ^ j
  have hp : 0 < G := sum_pos (fun j _ ↦ by positivity) (nonempty_range_iff.mpr (by omega))
  let m := G / (i + 1 : ℝ)
  have hm : 0 < m := by unfold m; positivity
  have hh (j : ℕ) : j * Real.log r - Real.log m ≤ r ^ j / m - 1 := by
    simpa only [Real.log_div (by positivity : r ^ j ≠ 0) hm.ne', Real.log_pow] using
      Real.log_le_sub_one_of_pos (by positivity : 0 < r ^ j / m)
  have ht := sum_le_sum (s := range (i + 1)) fun j _ ↦ hh j
  rw [sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, sum_const, card_range, nsmul_eq_mul,
    sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_one] at ht
  have hG : G / m = (i : ℝ) + 1 := by unfold m; field_simp
  have he : Real.log m = Real.log G - Real.log (i + 1 : ℝ) :=
    Real.log_div hp.ne' (by positivity)
  have hsum : (↑(∑ i ∈ range (i + 1), i) : ℝ) * 2 = (i + 1 : ℝ) * i := by
    exact_mod_cast (show (∑ j ∈ range (i + 1), j) * 2 = (i + 1) * i by
      rw [sum_range_id_mul_two, Nat.add_sub_cancel])
  change Real.log _ + _ ≤ Real.log G
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < i + 1)
  change (↑(∑ j ∈ range (i + 1), j) : ℝ) * Real.log r - (i + 1 : ℝ) * Real.log m ≤ G / m - _ at ht
  rw [hG, he] at ht
  linarith [congrArg (· * Real.log r) hsum]

lemma log_factorial_bound (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ ∑ i ∈ range n, Real.log (i + 1 : ℝ) := by
  have he := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg n) n
  have hp : 0 < (n : ℝ) ^ n := by
    cases n with
    | zero => norm_num
    | succ n => positivity
  have hs : ∏ i ∈ range n, (i + 1 : ℝ) = n.factorial := by
    exact_mod_cast prod_range_add_one_eq_factorial n
  have h := Real.log_le_log (by positivity : 0 < (n : ℝ) ^ n / n.factorial) he
  rw [Real.log_div hp.ne' (by positivity), Real.log_pow, Real.log_exp, ← hs,
    Real.log_prod (fun _ _ ↦ by positivity)] at h
  linarith

lemma geom_modulus {a : ℂ} (_hi : 1 < ‖a‖) (i : ℕ) :
    (∑ j ∈ range (i + 1), ‖a‖ ^ j) * ((‖a‖ - 1) / (‖a‖ + 1)) ≤
      ‖∑ j ∈ range (i + 1), a ^ j‖ := by
  rw [← mul_div_assoc, geom_sum_mul, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ‖a ^ (i + 1) - 1‖ := by
      simpa only [norm_pow, norm_one] using (abs_le.mp (abs_norm_sub_norm_le (a ^ (i + 1)) 1)).2
    _ = ‖∑ j ∈ range (i + 1), a ^ j‖ * ‖a - 1‖ := by rw [← norm_mul, geom_sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [norm_one] using norm_sub_le a 1) (norm_nonneg _)

lemma radial_sum (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖) :
    Real.log ((n : ℝ) * ((‖a‖ - 1) / (‖a‖ + 1))) +
      ((n : ℝ) - 1) / 4 * Real.log ‖a‖ ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < ‖a‖ := by linarith
  let c := (‖a‖ - 1) / (‖a‖ + 1)
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  let f := fun i : ℕ ↦ ‖∑ j ∈ range (i + 1), a ^ j‖
  have hf : ∏ i ∈ range n, f i = 1 := by
    simp only [P, map_add, map_one, map_prod, map_sum, map_pow, aeval_X] at ha
    unfold f
    rw [← norm_prod, eq_neg_of_add_eq_zero_left ha, norm_neg, norm_one]
  have hnz : ∀ i ∈ range n, f i ≠ 0 := prod_ne_zero_iff.mp (by rw [hf]; norm_num)
  have he (i : ℕ) : Real.log (i + 1 : ℝ) + (i : ℝ) / 2 * Real.log ‖a‖ + Real.log c ≤
      Real.log (f i) := by
    have hg : 0 < ∑ j ∈ range (i + 1), ‖a‖ ^ j :=
      sum_pos (fun _ _ ↦ by positivity) (nonempty_range_iff.mpr (by omega))
    apply (add_le_add_left (geom_log hr i) (Real.log c)).trans
    rw [← Real.log_mul hg.ne' hc.ne']
    exact Real.log_le_log (mul_pos hg hc) (geom_modulus hi i)
  have ht := sum_le_sum (s := range n) (fun i _ ↦ he i)
  rw [← Real.log_prod hnz, hf, Real.log_one, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_add_distrib, ← sum_mul, ← sum_div, ← Nat.cast_sum] at ht
  have hs : (↑(∑ i ∈ range n, i) : ℝ) * 2 = n * ((n : ℝ) - 1) := by
    rw [show (n : ℝ) - 1 = ↑(n - 1) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    exact_mod_cast sum_range_id_mul_two n
  change Real.log ((n : ℝ) * c) + _ ≤ 1
  rw [Real.log_mul hn0.ne' hc.ne']
  apply le_of_mul_le_mul_left _ hn0
  linarith [log_factorial_bound n, congrArg (· * Real.log ‖a‖) hs]

lemma radial_bound (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖) :
    (n : ℝ) * (‖a‖ - 1) < 3 := by
  by_contra! h
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < ‖a‖ := by linarith
  have h₀ : 29 / 20 ≤ (n : ℝ) * ((‖a‖ - 1) / (‖a‖ + 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hi.le)]
  have h₁ : 31 / 100 ≤ Real.log ((n : ℝ) * ((‖a‖ - 1) / (‖a‖ + 1))) := by
    apply le_trans _ (Real.log_le_log (by norm_num) h₀)
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (29 / 20 : ℝ)⁻¹)
    rw [Real.log_inv] at ht
    norm_num at ht
    linarith
  have h₂ : 2.79 < ((n : ℝ) - 1) * Real.log ‖a‖ := by
    have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at ht
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (show 1 - ‖a‖⁻¹ ≤ Real.log ‖a‖ by linarith)
      (by linarith : 0 ≤ (n : ℝ) - 1))
    field_simp
    linarith [mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hi.le)]
  linarith [radial_sum hn ha hi]

lemma outer_basic (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖) :
    ‖a‖ ≤ 1.053 ∧ excess n a ≤ 6.16 := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := radial_bound hn ha hi
  have hr : ‖a‖ ≤ 1.053 := by
    linarith [mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hi.le)]
  refine ⟨hr, ?_⟩
  unfold excess
  linarith [mul_le_mul hd.le (show ‖a‖ + 1 ≤ 1.053 + 1 by linarith)
    (by positivity) (by norm_num)]

lemma offset_le (hn : 57 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (angle n 0) (angle n 2)) (a : ℂ) :
    offset a t ≤ height a := by
  rw [offset_eq, high_chord hn ht]
  simp

lemma far_span (hn : 57 ≤ n) {a : ℂ} (hr : ‖a‖ ≤ 1.053) (hg : 21 / 10 ≤ gap a) :
    rad a ≤ 0.51 ∧ spanLow n a ≤ 0.007 := by
  have hl : rad a ≤ 0.51 := by rw [rad, div_le_iff₀ (by linarith)]; linarith
  exact ⟨hl, (mul_le_mul hl (low_size hn) (sq_nonneg _) (by norm_num)).trans (by norm_num)⟩

lemma far_weight {b : ℝ} (hb : b ≤ 0.007) : 1 + 3 * b / (1 - b) ^ 4 ≤ 1.03 := by
  have h₀ : 0 < 1 - b := by linarith
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  have h : (0.993 : ℝ) ^ 4 ≤ (1 - b) ^ 4 := by gcongr; linarith
  linarith

lemma far_outer (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖)
    (hg : 21 / 10 ≤ gap a)
    (hl : ∃ D : ℝ, (∀ t ∈ Set.Icc (angle n 0) (angle n 2), offset a t ≤ D) ∧
      excess n a / gap a * (1.03) + 1 / 1000 < excess n a / D + 4.5 * Real.log ‖-1 - a‖) :
    Outer n a := by
  obtain ⟨hr, hd⟩ := outer_basic hn ha hi
  obtain ⟨hl₁, hl₂⟩ := far_span hn hr hg
  have he : 0 ≤ excess n a := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have h₁ : excess n a / gap a ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨by linarith, h₁, ?_, ?_⟩
  · exact (mul_le_mul h₁ hl₁ (div_nonneg (norm_nonneg a) (gap_pos hi.ne').le)
      (by norm_num)).trans (by norm_num)
  · obtain ⟨D, hD, ht⟩ := hl
    exact ⟨D, hD, lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left (far_weight hl₂)
      (div_nonneg he (gap_pos hi.ne').le)) _) ht⟩

lemma far_positive (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖)
    (hg : 21 / 10 ≤ gap a) (ht : 6 / 5 ≤ ‖-1 - a‖) : Outer n a := by
  have hr := (outer_basic hn ha hi).1
  apply far_outer hn ha hi hg
  refine ⟨2.2, ?_, ?_⟩
  · intro t h
    apply (offset_le hn h a).trans
    rw [height_eq]
    rw [gap_eq] at hg
    nlinarith [norm_nonneg a]
  · have he : 0 ≤ excess n a := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
    have hm := div_le_div_of_nonneg_left he (by norm_num : (0 : ℝ) < 21 / 10) hg
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < ‖-1 - a‖))
    rw [Real.log_inv] at h
    have h' : ‖-1 - a‖⁻¹ ≤ 5 / 6 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    rw [show excess n a / 2.2 = (5 / 11) * excess n a by ring]
    rw [show excess n a / (21 / 10) = (10 / 21) * excess n a by ring] at hm
    linarith [(outer_basic hn ha hi).2]

lemma log_lower3 {u v : ℝ} (hv : 0 < v) (hu : v ≤ u) :
    2 * ((u - v) / (u + v) + ((u - v) / (u + v)) ^ 3 / 3) ≤ Real.log u - Real.log v := by
  have hp := hv.trans_le hu
  let z := (u - v) / (u + v)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz' : z < 1 := by unfold z; rw [div_lt_iff₀ (by linarith)]; linarith
  have hh := Real.hasSum_log_sub_log_of_abs_lt_one (show |z| < 1 by rwa [abs_of_nonneg hz])
  have ht := sum_le_hasSum (range 2) (fun i _ ↦ by positivity) hh
  rw [← Real.log_div (by linarith) (by linarith),
    show (1 + z) / (1 - z) = u / v by
      rw [div_eq_div_iff (by linarith : 1 - z ≠ 0) hv.ne']
      unfold z
      field_simp
      ring,
    Real.log_div hp.ne' hv.ne'] at ht
  norm_num [sum_range_succ] at ht
  unfold z at ht
  linarith

lemma log_mean {k : ℕ} {M : ℝ} (hm : 0 < M) (f : ℕ → ℝ)
    (hp : ∀ i ∈ range k, 0 < f i) (hs : ∑ i ∈ range k, f i ≤ k * M) :
    Real.log (∏ i ∈ range k, f i) ≤ k * Real.log M := by
  have h (i : ℕ) (hi : i ∈ range k) : Real.log (f i) - Real.log M ≤ f i / M - 1 := by
    rw [← Real.log_div (hp i hi).ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hp i hi) hm)
  have ht := sum_le_sum h
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_sub_distrib, ← sum_div,
    sum_const, card_range, nsmul_eq_mul, mul_one] at ht
  rw [Real.log_prod (fun i hi ↦ (hp i hi).ne')]
  linarith [(div_le_iff₀ hm).mpr hs]

lemma reflected_product {a : ℂ} (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖) :
    (∏ j ∈ range n, ‖(a⁻¹) ^ (j + 1) - 1‖ ^ 2) * ‖a‖ ^ (n * (n + 1)) = gap a ^ n := by
  have ha₀ : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have he (i : ℕ) : ‖(a⁻¹) ^ (i + 1) - 1‖ ^ 2 * ‖a‖ ^ (2 * (i + 1)) =
      ‖∑ j ∈ range (i + 1), a ^ j‖ ^ 2 * gap a := by
    rw [mul_comm 2, pow_mul, ← norm_pow a (i + 1), ← mul_pow, ← norm_mul, sub_mul, one_mul,
      ← mul_pow, inv_mul_cancel₀ ha₀, one_pow, norm_sub_rev, ← geom_sum_mul,
      norm_mul, mul_pow, norm_sub_rev a 1, gap]
  have hs := Finset.prod_congr (s₁ := range n) rfl (fun i _ ↦ he i)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, ← mul_sum, sum_add_distrib, sum_const, card_range, smul_eq_mul,
    mul_one] at hs
  have hN : 2 * ((∑ x ∈ range n, x) + n) = n * (n + 1) := by
    have := sum_range_id_mul_two n
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel] at this; nlinarith
  simp only [P, map_add, map_one, map_prod, map_sum, map_pow, aeval_X] at ha
  have hp : ∏ i ∈ range n, ‖∑ j ∈ range (i + 1), a ^ j‖ ^ 2 = 1 := by
    rw [prod_pow, ← norm_prod, eq_neg_of_add_eq_zero_left ha, norm_neg, norm_one, one_pow]
  rw [hN, hp, one_mul] at hs
  exact hs

lemma reflected_sum (hn : 57 ≤ n) {a : ℂ} (hi : 1 < ‖a‖) (hg : 5 / 2 ≤ gap a) :
    ∑ j ∈ range n, ‖(a⁻¹) ^ (j + 1) - 1‖ ^ 2 ≤ (n : ℝ) * (205 / 100) := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have h₀ : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hi.le
  have hd : 3 / 2 ≤ ‖1 - a‖ := by unfold gap at hg; nlinarith [norm_nonneg (1 - a)]
  have hs : ‖∑ j ∈ range n, (a⁻¹) ^ (j + 1)‖ ≤ 4 / 3 := by
    have he : (∑ j ∈ range n, (a⁻¹) ^ (j + 1)) * (1 - a) = (a⁻¹) ^ n - 1 := by
      simp_rw [pow_succ]
      rw [← sum_mul, mul_assoc, mul_sub, mul_one, inv_mul_cancel₀ ha, geom_sum_mul]
    have h := congrArg norm he
    rw [norm_mul] at h
    have ht := norm_sub_le ((a⁻¹) ^ n) 1
    rw [norm_pow, norm_one] at ht
    linarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (∑ j ∈ range n, (a⁻¹) ^ (j + 1))),
      pow_le_one₀ (norm_nonneg a⁻¹) h₀ (n := n)]
  have h (j : ℕ) : ‖(a⁻¹) ^ (j + 1) - 1‖ ^ 2 ≤ 2 - 2 * ((a⁻¹) ^ (j + 1)).re := by
    have he (z : ℂ) : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [he, norm_pow]
    linarith [pow_le_one₀ (by positivity : 0 ≤ ‖a⁻¹‖ ^ (j + 1))
      (pow_le_one₀ (norm_nonneg a⁻¹) h₀) (n := 2)]
  apply (sum_le_sum (s := range n) (fun j _ ↦ h j)).trans
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum]
  linarith [(abs_le.mp (Complex.abs_re_le_norm _ |>.trans hs)).1]

lemma reflected_lower (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hi : 1 < ‖a‖) (hg : 5 / 2 ≤ gap a) :
    393 / 100 * ((gap a - 205 / 100) / (gap a + 205 / 100)) ≤ excess n a := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr : 0 < ‖a‖ := by linarith
  have hp := gap_pos hi.ne'
  let f := fun j : ℕ ↦ ‖(a⁻¹) ^ (j + 1) - 1‖ ^ 2
  have he : (∏ j ∈ range n, f j) * ‖a‖ ^ (n * (n + 1)) = gap a ^ n := reflected_product ha hi
  have hprod : (∏ j ∈ range n, f j) ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    exact pow_ne_zero n hp.ne' he.symm
  have hf (j : ℕ) (hj : j ∈ range n) : 0 < f j :=
    lt_of_le_of_ne (sq_nonneg _) (prod_ne_zero_iff.mp hprod j hj).symm
  have hmean := log_mean (by norm_num : (0 : ℝ) < 205 / 100) f hf (reflected_sum hn hi hg)
  have hl := congrArg Real.log he
  rw [Real.log_mul hprod (by positivity), Real.log_pow, Real.log_pow, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one] at hl
  have h₁ : Real.log (gap a) - Real.log (205 / 100) ≤ ((n : ℝ) + 1) * Real.log ‖a‖ := by
    apply le_of_mul_le_mul_left _ hn0
    linarith
  have h₂ := log_lower3 (by norm_num : (0 : ℝ) < 205 / 100) (show 205 / 100 ≤ gap a by linarith)
  have h₃ := mul_le_mul_of_nonneg_right (show (393 / 100) * ((n : ℝ) + 1) ≤ 4 * n by linarith)
    (Real.log_nonneg hi.le)
  have h₄ : 0 ≤ ((gap a - 205 / 100) / (gap a + 205 / 100)) ^ 3 :=
    pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have h₅ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hn0.le
  unfold excess
  linarith [mul_nonneg hn0.le (sq_nonneg (‖a‖ - 1))]

def cleared (x : ℝ) :=
    3.93 * (4 - x ^ 2 - 2.05) * (4 - x ^ 2 - 1.03 * x ^ 2) +
    (2.519 * x - 2.925) * (4 - x ^ 2 + 2.05) * (4 - x ^ 2) * x

set_option maxHeartbeats 1000000 in
lemma clearLow {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ (39 / 50)) :
    0 < cleared x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : cleared x =
      (1 / 1000000) +
        (478968734375 / 3518743761) * ((39 / 50) - x) ^ 6 +
        (670373406250 / 1172914587) * (x - 0) * ((39 / 50) - x) ^ 5 +
        (4204324131625 / 4691658348) * (x - 0) ^ 2 * ((39 / 50) - x) ^ 4 +
        (9196457656375 / 14074975044) * (x - 0) ^ 3 * ((39 / 50) - x) ^ 3 +
        (2144745153383 / 9383316696) * (x - 0) ^ 4 * ((39 / 50) - x) ^ 2 +
        (172272054703 / 4691658348) * (x - 0) ^ 5 * ((39 / 50) - x) +
        (1476390474073 / 439842970125) * (x - 0) ^ 6 := by
    unfold cleared
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1000000 in
lemma clearHigh {x : ℝ} (ha : (39 / 50) ≤ x) (hb : x ≤ (6 / 5)) :
    0 < cleared x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : cleared x =
      (1 / 1000000) +
        (1476390474073 / 10720765125) * ((6 / 5) - x) ^ 6 +
        (1315145045947 / 2858870700) * (x - (39 / 50)) * ((6 / 5) - x) ^ 5 +
        (312956311319 / 228709656) * (x - (39 / 50)) ^ 2 * ((6 / 5) - x) ^ 4 +
        (1158390149275 / 343064484) * (x - (39 / 50)) ^ 3 * ((6 / 5) - x) ^ 3 +
        (505624566325 / 114354828) * (x - (39 / 50)) ^ 4 * ((6 / 5) - x) ^ 2 +
        (78161249200 / 28588707) * (x - (39 / 50)) ^ 5 * ((6 / 5) - x) +
        (55363515875 / 85766121) * (x - (39 / 50)) ^ 6 := by
    unfold cleared
    ring
  rw [he]
  positivity

lemma scalar_far {x q d : ℝ} (hx : 0 < x) (hx' : x ≤ 6 / 5)
    (hq : 4 - x ^ 2 ≤ q) (hd : 393 / 100 * ((q - 205 / 100) / (q + 205 / 100)) ≤ d)
    (he : 0 < cleared x) :
    d / q * (1.03) + 1 / 1000 < d / x ^ 2 + 4.5 * Real.log x := by
  let y := 4 - x ^ 2
  have hy : 5 / 2 ≤ y := by unfold y; nlinarith
  have hy₀ : 0 < y := by linarith
  change y ≤ q at hq
  have hm : (y - 205 / 100) / (y + 205 / 100) ≤ (q - 205 / 100) / (q + 205 / 100) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h₁ := (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 393 / 100)).trans hd
  have hd' : 0 ≤ d := le_trans (mul_nonneg (by norm_num)
    (div_nonneg (by linarith) (by linarith))) h₁
  let D := x ^ 2
  have hD : 0 < D := by unfold D; positivity
  have hD' : D ≤ 3 / 2 := by unfold D; nlinarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < 0.65 / x by positivity)
  rw [Real.log_div (by norm_num) hx.ne'] at hl
  have hc : -0.44 ≤ Real.log 0.65 := by
    have ht := log_lower3 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1.3)
    rw [Real.log_one, show (1.3 : ℝ) = 0.65 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at ht
    norm_num at ht ⊢
    linarith [Real.log_two_lt_d9]
  have ht : 2.52 - 2.925 / x ≤ 4.5 * Real.log x := by
    rw [show 2.925 / x = 4.5 * (0.65 / x) by ring]
    linarith
  have hp : 0 ≤ 1 / D - 1.03 / y := by
    rw [sub_nonneg, div_le_div_iff₀ hy₀ hD]
    linarith
  have h₂ : 1 / 1000 <
      393 / 100 * ((y - 205 / 100) / (y + 205 / 100)) * (1 / D - 1.03 / y) +
        (2.52 - 2.925 / x) := by
    have hs : 0 < y + 205 / 100 := by linarith
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (y + 205 / 100) * y * D by positivity)
    rw [← sub_pos]
    apply lt_of_lt_of_eq he
    symm
    change _ = 3.93 * (y - 2.05) * (y - 1.03 * x ^ 2) +
      (2.519 * x - 2.925) * (y + 2.05) * y * x
    unfold D
    have hs' : 0 < y + 2.05 := by linarith
    field_simp
    ring
  have h₃ := mul_le_mul_of_nonneg_right h₁ hp
  rw [show d * (1 / D - 1.03 / y) = d / D - (1.03) * (d / y) by ring] at h₃
  linarith [div_le_div_of_nonneg_left hd' hy₀ hq]

lemma far_negative (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖)
    (ht : ‖-1 - a‖ ≤ 6 / 5) : Outer n a := by
  let x := ‖-1 - a‖
  change x ≤ _ at ht
  have hx : 0 < x := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro h
    rw [← h] at hi
    norm_num at hi))
  have hq : 4 - x ^ 2 ≤ gap a := by
    change 4 - height a ≤ gap a
    rw [height_eq, gap_eq]
    nlinarith
  have hg : 5 / 2 ≤ gap a := by nlinarith
  have hd := reflected_lower hn ha hi hg
  apply far_outer hn ha hi (by linarith)

  have he : 0 < cleared x := by
    rcases le_total x (39 / 50) with h | h
    · exact clearLow hx.le h
    · exact clearHigh h ht
  exact ⟨x ^ 2, fun _ h ↦ offset_le hn h a, scalar_far hx ht hq hd he⟩
namespace Angular
open MeasureTheory

def arc (x : ℝ) := 2 * π * min x (1 / 4)
def loss (x : ℝ) := -Real.log (Real.sin (arc x))
def mass (x : ℝ) := ∫ t in (0 : ℝ)..x, loss t

lemma loss_left {x : ℝ} (h : x ≤ 1 / 4) :
    loss x = -Real.log (Real.sin (2 * π * x)) := by rw [loss, arc, min_eq_left h]

lemma loss_right {x : ℝ} (h : 1 / 4 ≤ x) : loss x = 0 := by
  rw [loss, arc, min_eq_right h, show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two,
    Real.log_one, neg_zero]

lemma arc_pos {x : ℝ} (h : 0 < x) : 0 < arc x := by unfold arc; positivity
lemma arc_le (x : ℝ) : arc x ≤ π / 2 := by
  unfold arc
  nlinarith [mul_le_mul_of_nonneg_left (min_le_right x (1 / 4)) pi_pos.le]

lemma sin_arc_pos {x : ℝ} (h : 0 < x) : 0 < Real.sin (arc x) :=
  Real.sin_pos_of_pos_of_lt_pi (arc_pos h) (by linarith [arc_le x, Real.pi_pos])

lemma loss_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ loss x := by
  rcases h.eq_or_lt with rfl | h
  · simp [loss_left (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  exact neg_nonneg.mpr (Real.log_nonpos (sin_arc_pos h).le (Real.sin_le_one _))

lemma int_left : IntervalIntegrable loss volume 0 (1 / 4) := by
  have h := (intervalIntegrable_log_sin (a := 0) (b := π / 2)).comp_mul_left (c := 2 * π)
  rw [zero_div, show π / 2 / (2 * π) = 1 / 4 by field_simp; norm_num] at h
  apply h.neg.congr
  intro x hx
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hx
  exact (loss_left hx.2).symm

lemma int_right {x : ℝ} (h : 1 / 4 ≤ x) : IntervalIntegrable loss volume (1 / 4) x := by
  apply (intervalIntegrable_const (c := (0 : ℝ))).congr
  intro y hy
  rw [Set.uIoc_of_le h] at hy
  exact (loss_right hy.1.le).symm

lemma int_zero {x : ℝ} (h : 0 ≤ x) : IntervalIntegrable loss volume 0 x := by
  rcases le_total x (1 / 4) with h' | h'
  · apply int_left.mono_set
    rw [Set.uIcc_of_le h, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Set.Icc_subset_Icc_right h'
  exact int_left.trans (int_right h')

lemma mass_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mass y - mass x = ∫ t in x..y, loss t := by
  have h := intervalIntegral.integral_add_adjacent_intervals (int_zero hx)
    ((int_zero hx).symm.trans (int_zero hy))
  unfold mass
  linarith

lemma mass_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mass x ∧ mass x ≤ Real.log 2 / 4 := by
  have he : mass (1 / 4) = Real.log 2 / 4 := by
    have ht : mass (1 / 4) = ∫ t in (0 : ℝ)..1 / 4, -Real.log (Real.sin (2 * π * t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht
      exact loss_left ht.2
    rw [ht, intervalIntegral.integral_neg, intervalIntegral.integral_comp_mul_left
      (fun t ↦ Real.log (Real.sin t)) (by positivity : 2 * π ≠ 0), mul_zero,
      show 2 * π * (1 / 4) = π / 2 by ring, integral_log_sin_zero_pi_div_two, smul_eq_mul]
    field_simp; ring
  refine ⟨intervalIntegral.integral_nonneg hx (fun _ h ↦ loss_nonneg h.1), ?_⟩
  rw [← he]
  rcases le_total x (1 / 4) with h | h
  · rw [← sub_nonneg, mass_sub hx (by norm_num)]
    exact intervalIntegral.integral_nonneg h (fun _ ht ↦ loss_nonneg (hx.trans ht.1))
  · have hz : (∫ t in (1 : ℝ) / 4..x, loss t) = 0 := by
      convert intervalIntegral.integral_congr (f := loss) (g := fun _ ↦ (0 : ℝ)) (a := 1 / 4) (b := x) (μ := volume) ?_ using 1
      · simp
      intro t ht
      rw [Set.uIcc_of_le h] at ht
      exact loss_right ht.1
    rw [← mass_sub (by norm_num) hx] at hz
    linarith

lemma midpoint {s d : ℝ} (hd : 0 < d) (hs : d < s) :
    2 * loss s ≤ loss (s - d) + loss (s + d) := by
  have hm := sin_arc_pos (sub_pos.mpr hs)
  have hp := sin_arc_pos (show 0 < s + d by linarith)
  have hc : (arc (s - d) + arc (s + d)) / 2 ≤ arc s := by
    unfold arc
    rw [← mul_add, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_min
    · linarith [min_le_left (s - d) (1 / 4), min_le_left (s + d) (1 / 4)]
    · linarith [min_le_right (s - d) (1 / 4), min_le_right (s + d) (1 / 4)]
  have h₁ := Real.sin_le_sin_of_le_of_le_pi_div_two (x := (arc (s - d) + arc (s + d)) / 2)
    (by linarith [arc_pos (sub_pos.mpr hs), arc_pos (show 0 < s + d by linarith), pi_pos])
    (arc_le s) hc
  have h₂ : Real.sin (arc (s - d)) + Real.sin (arc (s + d)) ≤ 2 * Real.sin (arc s) := by
    rw [Real.sin_add_sin]
    have h₃ : 0 ≤ Real.sin ((arc (s - d) + arc (s + d)) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [arc_pos (sub_pos.mpr hs), arc_pos (show 0 < s + d by linarith)])
        (by linarith [arc_le s, pi_pos])
    nlinarith [mul_le_mul_of_nonneg_left
      (Real.cos_le_one ((arc (s - d) - arc (s + d)) / 2)) h₃]
  have h₃ : Real.sin (arc (s - d)) * Real.sin (arc (s + d)) ≤ Real.sin (arc s) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin (arc (s - d)) - Real.sin (arc (s + d))),
      pow_le_pow_left₀ (add_pos hm hp).le h₂ 2]
  have hl := Real.log_le_log (mul_pos hm hp) h₃
  rw [Real.log_mul hm.ne' hp.ne', Real.log_pow] at hl
  norm_num at hl
  unfold loss
  linarith

lemma cell {s u : ℝ} (hu : 0 < u) (hs : u / 2 ≤ s) :
    u * loss s ≤ mass (s + u / 2) - mass (s - u / 2) := by
  have hs₀ : 0 ≤ s := by linarith
  have hm : 0 ≤ s - u / 2 := by linarith
  have hp : 0 ≤ s + u / 2 := by linarith
  have h₁ := (int_zero hm).symm.trans (int_zero hs₀)
  have h₂ := (int_zero hs₀).symm.trans (int_zero hp)
  have h₃ : IntervalIntegrable (fun d ↦ loss (s - d)) volume 0 (u / 2) := by
    simpa only [sub_self, sub_sub_cancel] using h₁.symm.comp_sub_left s
  have h₄ : IntervalIntegrable (fun d ↦ loss (s + d)) volume 0 (u / 2) := by
    simpa only [sub_self, add_sub_cancel_left] using h₂.comp_add_left s
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (by positivity : (0 : ℝ) ≤ u / 2)
    (intervalIntegrable_const (c := 2 * loss s)) (h₃.add h₄)
    (fun d hd ↦ midpoint hd.1 (hd.2.trans_le hs))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_add h₃ h₄,
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_add_left,
    sub_zero, add_zero, intervalIntegral.integral_add_adjacent_intervals h₁ h₂] at h
  rw [mass_sub hm hp]
  linarith

def primitive (x : ℝ) := if 0 ≤ x then mass x else -mass (-x)

lemma primitive_zero : primitive 0 = 0 := by simp [primitive, mass]
lemma mass_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : mass x ≤ mass y := by
  rw [← sub_nonneg, mass_sub hx (hx.trans hxy)]
  exact intervalIntegral.integral_nonneg hxy (fun _ ht ↦ loss_nonneg (hx.trans ht.1))

lemma primitive_mono : Monotone primitive := by
  intro x y h
  unfold primitive
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, if_pos (hx.trans h)]
    exact mass_mono hx h
  rw [if_neg hx]
  by_cases hy : 0 ≤ y
  · rw [if_pos hy]
    linarith [(mass_bounds (show 0 ≤ -x by linarith)).1, (mass_bounds hy).1]
  rw [if_neg hy]
  exact neg_le_neg (mass_mono (by linarith) (neg_le_neg h))

lemma primitive_bounds (x : ℝ) : |primitive x| ≤ Real.log 2 / 4 := by
  unfold primitive
  split
  · rename_i h
    rw [abs_of_nonneg (mass_bounds h).1]
    exact (mass_bounds h).2
  · have h : 0 ≤ -x := by linarith
    rw [abs_neg, abs_of_nonneg (mass_bounds h).1]
    exact (mass_bounds h).2

lemma primitive_neg (x : ℝ) : primitive (-x) = -primitive x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [primitive, h.not_ge, neg_nonneg.mpr h.le]
  · simp [h, primitive_zero]
  · simp [primitive, h.le, not_le.mpr (neg_neg_of_pos h)]

lemma charge {x u : ℝ} (hu : 0 < u) (hx : u / 2 ≤ |x|) :
    u * loss |x| ≤ primitive (x + u / 2) - primitive (x - u / 2) := by
  have aux (s : ℝ) (hs : u / 2 ≤ s) :
      u * loss s ≤ primitive (s + u / 2) - primitive (s - u / 2) := by
    rw [primitive, primitive, if_pos (by linarith), if_pos (by linarith)]
    exact cell hu hs
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact aux _ hx
  · rw [abs_of_nonpos h] at hx ⊢
    have ht := aux _ hx
    rw [show -x + u / 2 = -(x - u / 2) by ring, show -x - u / 2 = -(x + u / 2) by ring,
      primitive_neg, primitive_neg] at ht
    linarith

/-- Each step charges the integral of a convex upper bound. When the cell
straddles an integer, the jump W pays for the exceptional sample. -/
def jump (c : ℝ) (x : ℝ) := if 0 ≤ x then c else 0
def budget (K : ℕ) (u : ℝ) (W : ℕ → ℝ) (x : ℝ) :=
  (∑ k ∈ range (K + 2), primitive (x - k)) +
    u * ∑ k ∈ range K, jump (W (k + 1)) (x - (k + 1 : ℕ))

lemma jump_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (jump c) := by
  intro x y h
  unfold jump
  split_ifs <;> linarith

lemma delta {u : ℝ} (hu : 0 < u) (K : ℕ) {W : ℕ → ℝ}
    (hw : ∀ k : ℕ, 0 < k → k ≤ K → 0 ≤ W k)
    {x A : ℝ} (hx : u ≤ x) (hx' : x + u / 2 < K + 1)
    (h : ∀ k : ℕ, u / 2 ≤ |x - k| → |x - k| ≤ 1 / 2 → A ≤ loss |x - k|)
    (hm : ∀ k : ℕ, 0 < k → k ≤ K → |x - k| < u / 2 → A ≤ W k) :
    u * A ≤ budget K u W (x + u / 2) - budget K u W (x - u / 2) := by
  let k := ⌊x + 1 / 2⌋₊
  have hk : (k : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hk' : x + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdist : |x - k| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsize : k < K + 2 := by
    have : (k : ℝ) < (K : ℝ) + 2 := by linarith
    exact_mod_cast this
  have hi (j : ℕ) (_hj : j ∈ range (K + 2)) :
      0 ≤ primitive (x + u / 2 - j) - primitive (x - u / 2 - j) :=
    sub_nonneg.mpr (primitive_mono (by linarith))
  have hj (j : ℕ) (hj : j ∈ range K) :
      0 ≤ jump (W (j + 1)) (x + u / 2 - (j + 1 : ℕ)) -
        jump (W (j + 1)) (x - u / 2 - (j + 1 : ℕ)) :=
    sub_nonneg.mpr (jump_mono (hw _ (Nat.succ_pos _) (mem_range.mp hj)) (by linarith))
  rw [budget, budget, add_sub_add_comm, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
  rcases le_or_gt (u / 2) |x - k| with hc | hc
  · apply le_add_of_le_of_nonneg _ (mul_nonneg hu.le (sum_nonneg hj))
    apply le_trans _ (single_le_sum hi (mem_range.mpr hsize))
    have he := (mul_le_mul_of_nonneg_left (h k hc hdist) hu.le).trans (charge hu hc)
    rwa [show x + u / 2 - k = x - k + u / 2 by ring, show x - u / 2 - k = x - k - u / 2 by ring]
  · have hk₀ : 0 < k := by
      exact_mod_cast (show (0 : ℝ) < k by linarith [(abs_lt.mp hc).2])
    have hk₁ : k ≤ K := by
      have : (k : ℝ) < (K : ℝ) + 1 := by linarith [(abs_lt.mp hc).1]
      have : k < K + 1 := by exact_mod_cast this
      omega
    apply le_add_of_nonneg_of_le (sum_nonneg hi)
    apply mul_le_mul_of_nonneg_left _ hu.le
    clear_value k
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
    apply le_trans _ (single_le_sum hj (mem_range.mpr (show j < K by omega)))
    rw [jump, jump, if_pos (by linarith [(abs_lt.mp hc).1]),
      if_neg (by linarith [(abs_lt.mp hc).2]), sub_zero]
    exact hm _ hk₀ hk₁ hc

lemma total_budget (K : ℕ) {u y : ℝ} (hu : 0 < u) (hy : y < K + 1)
    {W : ℕ → ℝ} (hw : ∀ k : ℕ, 0 < k → k ≤ K → 0 ≤ W k) :
    budget K u W y - budget K u W (u / 2) ≤
      (K + 1 : ℝ) * (Real.log 2 / 2) + u * ∑ k ∈ range K, W (k + 1) := by
  rw [budget, budget, add_sub_add_comm, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
  apply add_le_add
  · rw [sum_range_succ, sum_range_succ']
    have hmid (i : ℕ) (_hi : i ∈ range K) :
        primitive (y - (i + 1 : ℕ)) - primitive (u / 2 - (i + 1 : ℕ)) ≤ Real.log 2 / 2 := by
      linarith [(abs_le.mp (primitive_bounds (y - (i + 1 : ℕ)))).2,
        (abs_le.mp (primitive_bounds (u / 2 - (i + 1 : ℕ)))).1]
    have hm := sum_le_sum hmid
    rw [sum_const, card_range, nsmul_eq_mul] at hm
    have hl : 0 ≤ primitive (u / 2) := by
      rw [← primitive_zero]
      exact primitive_mono (by linarith)
    have hr : primitive (y - (K + 1 : ℕ)) ≤ 0 := by
      apply le_trans (primitive_mono (show y - (K + 1 : ℕ) ≤ 0 by push_cast; linarith))
      rw [primitive_zero]
    rw [Nat.cast_zero, sub_zero, sub_zero]
    linarith [(abs_le.mp (primitive_bounds y)).2,
      (abs_le.mp (primitive_bounds (u / 2 - (K + 1 : ℕ)))).1]
  · apply mul_le_mul_of_nonneg_left _ hu.le
    apply sum_le_sum
    intro k hk
    have := hw (k + 1) (by omega) (mem_range.mp hk)
    unfold jump
    split_ifs <;> linarith

lemma loss_sum {n K : ℕ} {u : ℝ} (hu : 0 < u) (hy : (n : ℝ) * u + u / 2 < K + 1)
    {W : ℕ → ℝ} (hw : ∀ k : ℕ, 0 < k → k ≤ K → 0 ≤ W k)
    (A : ℕ → ℝ)
    (h : ∀ j : ℕ, 0 < j → j ≤ n → ∀ k : ℕ, u / 2 ≤ |j * u - k| → |j * u - k| ≤ 1 / 2 → A j ≤ loss |j * u - k|)
    (hm : ∀ j : ℕ, 0 < j → j ≤ n → ∀ k : ℕ, 0 < k → k ≤ K →
      |j * u - k| < u / 2 → A j ≤ W k) :
    u * (∑ i ∈ range n, A (i + 1)) ≤
      (K + 1 : ℝ) * (Real.log 2 / 2) + u * ∑ k ∈ range K, W (k + 1) := by
  let f (i : ℕ) := budget K u W (i * u + u / 2)
  have he (i : ℕ) (hi : i ∈ range n) : u * A (i + 1) ≤ f (i + 1) - f i := by
    have hj : i + 1 ≤ n := mem_range.mp hi
    have hl : (1 : ℝ) ≤ ↑(i + 1 : ℕ) := by exact_mod_cast (show 1 ≤ i + 1 by omega)
    have hr : (↑(i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have hd := delta hu K hw (x := ↑(i + 1 : ℕ) * u) (by nlinarith)
      (by nlinarith) (h _ (Nat.succ_pos i) hj) (hm _ (Nat.succ_pos i) hj)
    rw [show (↑(i + 1 : ℕ) : ℝ) * u - u / 2 = i * u + u / 2 by push_cast; ring] at hd
    exact hd
  rw [mul_sum]
  apply (sum_le_sum he).trans
  rw [sum_range_sub]
  simpa only [f, Nat.cast_zero, zero_mul, zero_add] using total_budget K hu hy hw

def freq (w : ℂ) := |w.arg| / (2 * π)
def term (w : ℂ) (j : ℕ) := -Real.log ‖w ^ j - 1‖

lemma freq_le (w : ℂ) : freq w ≤ 1 / 2 := by
  rw [freq, div_le_iff₀ (by positivity)]
  linarith [Complex.abs_arg_le_pi w]

lemma re_power (w : ℂ) (j k : ℕ) :
    (w ^ j).re = ‖w‖ ^ j * Real.cos (2 * π * |j * freq w - k|) := by
  have he : w ^ j = (‖w‖ : ℂ) ^ j * Complex.exp (↑((j : ℝ) * w.arg) * Complex.I) := by
    calc
      _ = ((‖w‖ : ℂ) * Complex.exp (w.arg * Complex.I)) ^ j := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; rw [mul_assoc]
  have hc : 2 * π * |j * freq w - k| = |(j : ℝ) * |w.arg| - k * (2 * π)| := by
    rw [← abs_of_pos (by positivity : 0 < 2 * π), ← abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    congr 1
    unfold freq
    field_simp
  rw [he, hc, Real.cos_abs, Real.cos_sub_nat_mul_two_pi,
    show (j : ℝ) * |w.arg| = |(j : ℝ) * w.arg| by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)],
    Real.cos_abs, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_re]
  simp

lemma sin_arc_le (w : ℂ) (j k : ℕ) (h : |j * freq w - k| ≤ 1 / 2) :
    Real.sin (arc |j * freq w - k|) ≤ ‖w ^ j - 1‖ := by
  let x := |j * freq w - k|
  have he : ‖w ^ j - 1‖ ^ 2 = (‖w‖ ^ j) ^ 2 + 1 - 2 * ‖w‖ ^ j * Real.cos (2 * π * x) := by
    have he' (z : ℂ) : ‖z - 1‖ ^ 2 = (‖z‖) ^ 2 + 1 - 2 * z.re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [he', norm_pow, re_power w j k]
    unfold x
    ring
  rcases le_total x (1 / 4) with hl | hl
  · change Real.sin (arc x) ≤ _
    rw [arc, min_eq_left hl]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * x), sq_nonneg (‖w‖ ^ j - Real.cos (2 * π * x)),
      norm_nonneg (w ^ j - 1)]
  · change Real.sin (arc x) ≤ _
    apply (Real.sin_le_one _).trans
    change x ≤ 1 / 2 at h
    have hc : Real.cos (2 * π * x) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ‖w‖ ^ j) hc,
      norm_nonneg (w ^ j - 1)]

lemma ordinary (w : ℂ) (j k : ℕ) (h₀ : 0 < |j * freq w - k|)
    (h : |j * freq w - k| ≤ 1 / 2) :
    term w j ≤ loss |j * freq w - k| := by
  exact neg_le_neg (Real.log_le_log (sin_arc_pos h₀) (sin_arc_le w j k h))

lemma exp_aux {x : ℝ} (hx : 0 ≤ x) : x * Real.exp (-(x / 2)) ≤ 1 - Real.exp (-x) := by
  have ht := Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by positivity)
  rw [Real.sinh_eq] at ht
  have h := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(x / 2))).le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_mul, ← Real.exp_add, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, show -(x / 2) + -(x / 2) = -x by ring] at h
  linarith

lemma marked_lower {n j k : ℕ} {w : ℂ} (hw : 0 < ‖w‖) (hn : 0 < n)
    (hj : j ≤ n) (hu : 0 < freq w) (hk : 0 < k)
    (h : |j * freq w - k| < freq w / 2) {z : ℝ} (hz : 0 < z) (hc : z ≤ -(n : ℝ) * Real.log ‖w‖) :
    z * (1 - freq w / 2) * k / (n * freq w) * Real.exp (-(z / 2)) ≤ ‖w ^ j - 1‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : z * (1 - freq w / 2) * k / (n * freq w) ≤ z * j / n := by
    rw [div_le_div_iff₀ (by positivity) hn']
    have ht : (1 - freq w / 2) * k ≤ j * freq w := by
      nlinarith [(abs_lt.mp h).1]
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ z * n)]
  have h₂ : z * j / n ≤ z := by rw [div_le_iff₀ hn']; gcongr
  have h₃ : ‖w‖ ^ j ≤ Real.exp (-(z * j / n)) := by
    rw [← Real.exp_log (pow_pos hw j), Real.log_pow, Real.exp_le_exp, ← neg_div,
      le_div_iff₀ hn']
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg j)]
  calc
    _ ≤ z * j / n * Real.exp (-(z * j / n / 2)) := by
      apply le_trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ ≤ 1 - Real.exp (-(z * j / n)) := exp_aux (by positivity)
    _ ≤ _ := by
      have hh := (abs_le.mp (abs_norm_sub_norm_le (w ^ j) 1)).1
      rw [norm_pow, norm_one] at hh
      linarith

def penalty (u z : ℝ) := z / 2 - Real.log z - Real.log (1 - u / 2)
def weight (n : ℕ) (u z : ℝ) (k : ℕ) := penalty u z + Real.log (n * u) - Real.log k

lemma penalty_pos {u z : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 2) (hz : 0 < z) :
    0 ≤ penalty u z := by
  have hp : 0 < 1 - u / 2 := by linarith
  have h₁ := Real.log_nonpos hp.le (show 1 - u / 2 ≤ 1 by linarith)
  have h₂ := Real.log_nonpos (mul_pos hz (Real.exp_pos (-(z / 2)))).le
    ((exp_aux hz.le).trans (sub_le_self _ (Real.exp_pos _).le))
  rw [Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp] at h₂
  unfold penalty
  linarith

lemma weight_nonneg {n k : ℕ} {u z : ℝ} (_hn : 0 < n) (hu : 0 < u) (hu' : u ≤ 1 / 2)
    (hz : 0 < z) (hk : 0 < k) (h : (k : ℝ) ≤ n * u + u / 2) : 0 ≤ weight n u z k := by
  have hp : 0 < 1 - u / 2 := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := Real.log_le_log (show 0 < (1 - u / 2) * k by positivity)
    (show (1 - u / 2) * k ≤ n * u by nlinarith)
  rw [Real.log_mul hp.ne' (by positivity)] at hl
  have h₂ := Real.log_nonpos (mul_pos hz (Real.exp_pos (-(z / 2)))).le
    ((exp_aux hz.le).trans (sub_le_self _ (Real.exp_pos _).le))
  rw [Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp] at h₂
  unfold weight penalty
  linarith

lemma factorial_plus (m : ℕ) (hm : 0 < m) :
    (m : ℝ) * Real.log m - m + 1 ≤ ∑ i ∈ range m, Real.log (i + 1 : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp
    have hp : 0 < (m : ℝ) := by exact_mod_cast h
    have hh := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / m by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at hh
    have ht := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub (m : ℝ) (((m : ℝ) + 1) / m), mul_div_cancel₀ _ hp.ne'] at ht
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith [ih h]

lemma sum_weights {n K : ℕ} {u z : ℝ} (hn : 0 < n) (hu : 0 < u) (hk : 0 < K) :
    ∑ i ∈ range K, weight n u z (i + 1) ≤ K * penalty u z + n * u - 1 := by
  have h₀ : 0 < (K : ℝ) := by exact_mod_cast hk
  have ht := Real.log_le_sub_one_of_pos (show 0 < (n * u) / K by positivity)
  rw [Real.log_div (by positivity) h₀.ne'] at ht
  have hl := mul_le_mul_of_nonneg_left ht h₀.le
  rw [mul_sub (K : ℝ) (n * u / K), mul_div_cancel₀ _ h₀.ne'] at hl
  simp only [weight, Nat.cast_add, Nat.cast_one, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith [factorial_plus K hk]

def energy (n : ℕ) (w : ℂ) := ∑ i ∈ range n, term w (i + 1)

lemma energy_bound {n : ℕ} {w : ℂ} {z : ℝ} (hn : 0 < n) (hw : 0 < ‖w‖)
    (hu : 0 < freq w) (huK : 1 ≤ n * freq w) (hz : 0 < z) (hc : z ≤ -(n : ℝ) * Real.log ‖w‖) :
    freq w * energy n w ≤
      (n * freq w + freq w / 2 + 1) * (Real.log 2 / 2) +
        freq w * ((n * freq w + freq w / 2) * penalty (freq w) z + n * freq w - 1) := by
  let u := freq w
  let K := ⌊n * u + u / 2⌋₊
  have hu' := freq_le w
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : (K : ℝ) ≤ n * u + u / 2 := Nat.floor_le (by unfold u; positivity)
  have hK' : n * u + u / 2 < K + 1 := Nat.lt_floor_add_one _
  have hwgt (k : ℕ) (hk : 0 < k) (hkn : k ≤ K) : 0 ≤ weight n u z k :=
    weight_nonneg hn hu hu' hz hk ((Nat.cast_le.mpr hkn).trans hK)
  have hm (j : ℕ) (_hj : 0 < j) (hjn : j ≤ n) (k : ℕ) (hk : 0 < k) (_hk : k ≤ K)
      (h : |j * u - k| < u / 2) : term w j ≤ weight n u z k := by
    have hp : 0 < 1 - freq w / 2 := by linarith
    have he := marked_lower hw hn hjn hu hk h hz hc
    have hl := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hz.ne' hp.ne'] at hl
    unfold term weight penalty u
    linarith
  have hs := loss_sum hu hK' hwgt (term w) (fun j _ _ k h₀ h ↦ ordinary w j k (by linarith) h) hm
  apply hs.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (add_le_add_left hK 1) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ hu.le
    have hk : 0 < K := by
      by_contra! h
      have he : K = 0 := by omega
      rw [he, Nat.cast_zero] at hK'
      unfold u at hK'
      linarith
    apply (sum_weights hn hu hk).trans
    apply sub_le_sub _ le_rfl
    exact add_le_add_left (mul_le_mul_of_nonneg_right hK (penalty_pos hu hu' hz)) _

/-- Work at the root or its inverse, whichever lies in the disk. -/
def inside (a : ℂ) : ℂ := if ‖a‖ ≤ 1 then a else a⁻¹

lemma inside_pos {a : ℂ} (ha : a ≠ 0) : 0 < ‖inside a‖ := by
  unfold inside
  split
  · exact norm_pos_iff.mpr ha
  · exact norm_pos_iff.mpr (inv_ne_zero ha)

lemma inside_lt {a : ℂ} (ha : ‖a‖ ≠ 1) : ‖inside a‖ < 1 := by
  unfold inside
  split
  · rename_i h
    exact lt_of_le_of_ne h ha
  · rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (by linarith)

lemma nonzero_root {a : ℂ} (ha : aeval a (P n + 1) = 0) : a ≠ 0 := by
  rintro rfl
  rw [map_add, map_one, aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, eval_zero_P] at ha
  norm_num at ha

lemma product_small {a : ℂ} (ha : aeval a (P n + 1) = 0) :
    ‖aeval (inside a) (P n)‖ ≤ 1 := by
  have h₀ := nonzero_root ha
  rw [map_add, map_one] at ha
  unfold inside
  split
  · rw [eq_neg_of_add_eq_zero_left ha, norm_neg, norm_one]
  · rename_i h
    apply le_trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀
      (le_of_not_ge h) (n := ∑ i ∈ range n, i)))
    rw [← norm_pow, ← norm_mul, reciprocity n (mul_inv_cancel₀ h₀),
      eq_neg_of_add_eq_zero_left ha, norm_neg, norm_one]

lemma energy_id {a : ℂ} (ha : aeval a (P n + 1) = 0) (hne : ‖a‖ ≠ 1) :
    energy n (inside a) = -(n : ℝ) * Real.log ‖1 - a‖ +
      if ‖a‖ ≤ 1 then 0 else (n : ℝ) * (n + 1) / 2 * Real.log ‖a‖ := by
  have h₀ := norm_pos_iff.mpr (nonzero_root ha)
  have h₁ : 0 < ‖1 - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact hne norm_one))
  let w := inside a
  have hw := inside_lt hne
  have hp (i : ℕ) : 0 < ‖w ^ (i + 1) - 1‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    have h := pow_lt_one₀ (norm_nonneg w) hw (Nat.succ_ne_zero i)
    rw [← norm_pow, he, norm_one] at h
    exact lt_irrefl _ h
  have he : energy n (inside a) = -Real.log (∏ i ∈ range n, ‖w ^ (i + 1) - 1‖) := by
    rw [Real.log_prod (fun i _ ↦ (hp i).ne'), ← sum_neg_distrib]
    rfl
  rw [he]
  split
  · rename_i hi
    have hw' : w = a := if_pos hi
    have hm : ∏ i ∈ range n, ‖w ^ (i + 1) - 1‖ = ‖1 - a‖ ^ n := by
      rw [hw']
      simp_rw [← geom_sum_mul a]
      simp only [P, map_add, map_one, map_prod, map_sum, map_pow, aeval_X] at ha
      rw [← norm_prod, prod_mul_distrib, eq_neg_of_add_eq_zero_left ha,
        prod_const, card_range, norm_mul, norm_neg, norm_one, one_mul, norm_pow, norm_sub_rev]
    rw [hm, Real.log_pow]
    ring
  · rename_i hi
    have hm := reflected_product ha (lt_of_not_ge hi)
    have hw' : w = a⁻¹ := if_neg hi
    rw [← hw', prod_pow, gap] at hm
    have hl := congrArg Real.log hm
    have hp' := Finset.prod_pos (s := range n) (fun i _ ↦ hp i)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hl
    norm_num at hl
    linarith

lemma tiny_angle (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) :
    1 / 4 ≤ n * freq (inside a) := by
  let w := inside a
  have hw : 0 < ‖w‖ := inside_pos (nonzero_root ha)
  have hp := product_small ha
  simp only [P, map_prod, map_sum, map_pow, aeval_X, norm_prod] at hp
  by_contra! h
  have hu : 0 ≤ freq w := by unfold freq; positivity
  have hre (j : ℕ) (hj : j ≤ n) : 0 < (w ^ j).re := by
    rw [re_power w j 0, Nat.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    apply mul_pos (by positivity)
    have h₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hu
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have h' : 0 ≤ 2 * π * (j * freq w) := by positivity
      linarith [Real.pi_pos]
    · change n * freq w < _ at h
      nlinarith [mul_lt_mul_of_pos_left (h₀.trans_lt h) Real.pi_pos]
  have he (i : ℕ) (hi : i ∈ range n) :
      1 ≤ ‖∑ j ∈ range (i + 1), w ^ j‖ ∧ (0 < i → 1 < ‖∑ j ∈ range (i + 1), w ^ j‖) := by
    have hle := Complex.re_le_norm (∑ j ∈ range (i + 1), w ^ j)
    rw [Complex.re_sum, sum_range_succ', pow_zero, Complex.one_re] at hle
    have hpos (j : ℕ) (hj : j ∈ range i) : 0 < (w ^ (j + 1)).re :=
      hre _ (Nat.le_trans (mem_range.mp hj) (mem_range.mp hi).le)
    constructor
    · linarith [sum_nonneg (fun j hj ↦ (hpos j hj).le)]
    · intro hi'
      linarith [sum_pos hpos (nonempty_range_iff.mpr hi'.ne')]
  have ht := Finset.prod_lt_prod (s := range n) (f := fun _ ↦ (1 : ℝ))
    (g := fun i ↦ ‖∑ j ∈ range (i + 1), w ^ j‖)
    (fun _ _ ↦ zero_lt_one) (fun i hi ↦ (he i hi).1)
    ⟨1, mem_range.mpr (by omega), (he 1 (mem_range.mpr (by omega))).2 (by decide)⟩
  rw [prod_const_one] at ht
  exact ht.not_ge hp

lemma radial_loss {r : ℝ} (hr : 0 < r) (hr' : r < 1) (i : ℕ) :
    (1 - r) * (-Real.log (1 - r ^ (i + 1))) ≤
      2 * r * (Real.sqrt (1 - r ^ (i + 1)) - Real.sqrt (1 - r ^ i)) := by
  let x := Real.sqrt (1 - r ^ (i + 1))
  let y := Real.sqrt (1 - r ^ i)
  have hs : 0 < 1 - r ^ (i + 1) := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by omega))
  have ht : 0 ≤ 1 - r ^ i := sub_nonneg.mpr (pow_le_one₀ hr.le hr'.le)
  have hx : 0 < x := Real.sqrt_pos.mpr hs
  have hx₁ : x ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (by positivity))
  have he : x ^ 2 = 1 - r ^ (i + 1) := Real.sq_sqrt hs.le
  have he' : y ^ 2 = 1 - r ^ i := Real.sq_sqrt ht
  have h₁ : x * (-Real.log (1 - r ^ (i + 1))) ≤ r ^ (i + 1) := by
    have hl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.le hx₁)
    have h := Real.self_le_sinh_iff.mpr hl
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hx, neg_neg, Real.exp_log hx] at h
    rw [← he, Real.log_pow]
    norm_num
    have hu := mul_le_mul_of_nonneg_left h hx.le
    rw [← mul_div_assoc, mul_sub, mul_inv_cancel₀ hx.ne'] at hu
    linarith
  have h₂ : (1 - r) * r ^ (i + 1) = r * (x ^ 2 - y ^ 2) := by
    rw [he, he', pow_succ]
    ring
  change _ ≤ 2 * r * (x - y)
  apply le_of_mul_le_mul_left _ hx
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr'.le),
    mul_nonneg hr.le (sq_nonneg (x - y))]

lemma radial_energy {w : ℂ} (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1) (n : ℕ) :
    (1 - ‖w‖) * energy n w ≤ 2 * ‖w‖ := by
  have h (i : ℕ) (_hi : i ∈ range n) :
      (1 - ‖w‖) * term w (i + 1) ≤
        2 * ‖w‖ * (Real.sqrt (1 - ‖w‖ ^ (i + 1)) - Real.sqrt (1 - ‖w‖ ^ i)) := by
    apply le_trans _ (radial_loss hw hw' i)
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hw'.le)
    apply neg_le_neg
    apply Real.log_le_log (sub_pos.mpr (pow_lt_one₀ hw.le hw' (by omega)))
    have he := (abs_le.mp (abs_norm_sub_norm_le (w ^ (i + 1)) 1)).1
    rw [norm_one, norm_pow] at he
    linarith
  rw [energy, mul_sum]
  apply (sum_le_sum h).trans
  rw [← mul_sum, sum_range_sub (fun i ↦ Real.sqrt (1 - ‖w‖ ^ i)), pow_zero, sub_self,
    Real.sqrt_zero, sub_zero]
  exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr (sub_le_self _ (by positivity)))

lemma inner_radius (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hi : ‖a‖ < 1) (hg : gap a ≤ 1 / 4) : 0.947 ≤ ‖a‖ ∧ n * (1 - ‖a‖) ≤ 3 := by
  have he := energy_id ha hi.ne
  rw [if_pos hi.le, add_zero, inside, if_pos hi.le] at he
  have hs := radial_energy (norm_pos_iff.mpr (nonzero_root ha)) hi n
  rw [he] at hs
  have hp : 0 < ‖1 - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; simp at hi))
  have hl := Real.log_le_log hp (show ‖1 - a‖ ≤ 1 / 2 by unfold gap at hg; nlinarith)
  rw [one_div, Real.log_inv] at hl
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (38 : ℝ) ≤ -(n : ℝ) * Real.log ‖1 - a‖ := by
    linarith [mul_le_mul hn' (show 2 / 3 ≤ -Real.log ‖1 - a‖ by linarith [Real.log_two_gt_d9])
      (by norm_num) (Nat.cast_nonneg n)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hi.le)]
  · have hc := mul_le_mul_of_nonneg_left (show 2 / 3 ≤ -Real.log ‖1 - a‖ by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hi.le)]

lemma close_center {w : ℂ} (hw : ‖w‖ ≤ 1) {j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (hm : |j * freq w - k| < freq w / 2) :
    ∃ c : ℂ, c ^ j = 1 ∧ 1 ≠ c ∧ ‖w - c‖ ≤ 3 * ‖w ^ j - 1‖ := by
  let x := |j * freq w - k|
  have hx : x ≤ 1 / 4 := by unfold x; linarith [freq_le w]
  have hdist : 4 * x ≤ ‖w ^ j - 1‖ := by
    have h := sin_arc_le w j k (show x ≤ 1 / 2 by linarith)
    change Real.sin (arc x) ≤ _ at h
    rw [arc, min_eq_left hx] at h
    apply le_trans _ h
    have hp : 0 ≤ x := abs_nonneg _
    have ht := Real.mul_le_sin (by positivity : 0 ≤ 2 * π * x) (by nlinarith [Real.pi_pos])
    rwa [show 2 / π * (2 * π * x) = 4 * x by field_simp; ring] at ht
  let θ := w.arg / (2 * π)
  have hθ : |θ| = freq w := by unfold θ freq; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkj : (k : ℝ) < j := by
    have ht := mul_le_mul_of_nonneg_left (freq_le w) (Nat.cast_nonneg j)
    linarith [(abs_lt.mp hm).1, freq_le w]
  obtain ⟨m, he, hem⟩ : ∃ m : ℤ, |j * θ - m| = x ∧ |(m : ℝ)| = k := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h] at hθ
      exact ⟨k, by rw [Int.cast_natCast, hθ], by simp⟩
    · rw [abs_of_nonpos h] at hθ
      refine ⟨-(k : ℤ), ?_, by simp⟩
      rw [Int.cast_neg, Int.cast_natCast]
      unfold x
      rw [← hθ, show j * -θ - k = -(j * θ - -(k : ℝ)) by ring, abs_neg]
  have hj₀ : (0 : ℝ) < j := by positivity
  let c := turn ((m : ℝ) / j)
  have hc : c ^ j = 1 := by
    rw [show c = turn ((m : ℝ) / j) by rfl, turn_pow, mul_div_cancel₀ _ hj₀.ne', turn,
      Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I]
  have hc' : 1 ≠ c := by
    intro h
    have h0 : turn 0 = 1 := by simp [turn]
    obtain ⟨l, hl⟩ := turns_eq (h0.trans h)
    rw [zero_sub] at hl
    have he' := congrArg (fun z : ℝ ↦ |z|) hl
    simp only [abs_neg, abs_div, hem, abs_of_pos hj₀] at he'
    have hlt : |(l : ℝ)| < 1 := by rw [← he', div_lt_iff₀ hj₀]; linarith
    have hl' : |l| < 1 := by exact_mod_cast hlt
    have : l = 0 := by have ht := abs_lt.mp hl'; omega
    rw [this, Int.cast_zero, abs_zero] at he'
    exact (div_pos hk' hj₀).ne' he'
  have hθ' : (‖w‖ : ℂ) * turn θ = w := by
    rw [turn, show (θ : ℂ) * (2 * π * Complex.I) = (w.arg : ℂ) * Complex.I by
      unfold θ; push_cast; field_simp]
    exact Complex.norm_mul_exp_arg_mul_I w
  have hr : ‖w - turn θ‖ ≤ ‖w ^ j - 1‖ := by
    have he' : w - turn θ = ((‖w‖ : ℂ) - 1) * turn θ := by rw [sub_mul, hθ', one_mul]
    rw [he', norm_mul, High.norm_turn, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : ‖w‖ - 1 ≤ 0)]
    have h := (abs_le.mp (abs_norm_sub_norm_le (w ^ j) 1)).1
    rw [norm_pow, norm_one] at h
    have h' := pow_le_pow_of_le_one (norm_nonneg w) hw (show 1 ≤ j from hj)
    rw [pow_one] at h'
    rw [Complex.ofReal_one]
    linarith
  refine ⟨c, hc, hc', (norm_sub_le_norm_sub_add_norm_sub w (turn θ) c).trans ?_⟩
  have h₀ : ‖turn θ - c‖ ≤ 2 * π * |θ - m / j| := by
    let t : ℝ := θ - m / j
    have ht : ‖turn t - 1‖ ≤ ‖2 * π * t‖ := by
      rw [turn, show (↑t : ℂ) * (2 * π * Complex.I) =
        Complex.I * (↑(2 * π * t) : ℂ) by push_cast; ring]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have h0 : c ≠ 0 := Complex.exp_ne_zero _
    unfold t at ht
    rw [High.turn_sub, div_sub_one h0, norm_div, High.norm_turn, div_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * π)] at ht
    exact ht
  have hd : |θ - m / j| ≤ x := by
    apply le_trans _ (show x / j ≤ x by exact div_le_self (abs_nonneg _) hj')
    rw [show θ - m / j = (j * θ - m) / j by field_simp, abs_div, he, abs_of_pos hj₀]
  linarith [mul_le_mul Real.pi_le_four hd (abs_nonneg _) (by norm_num)]

lemma disk_lower (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hr : ¬ removed n a) (hg : ‖1 - a‖ ≤ 1 / 4)
    {j k : ℕ} (hj : 0 < j) (hjn : j ≤ n) (hk : 0 < k)
    (hm : |j * freq (inside a) - k| < freq (inside a) / 2) :
    1 / (6 * (n : ℝ) ^ 6) ≤ ‖inside a ^ j - 1‖ := by
  have hne : ‖a‖ ≠ 1 := fun he ↦ no_unit_root (by omega : 3 ≤ n) he ha
  obtain ⟨c, hc, hc', hdist⟩ := close_center (inside_lt hne).le hj hk hm
  by_contra! h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ : 6 * ‖inside a ^ j - 1‖ ≤ 1 / (n : ℝ) ^ 6 := by
    rw [show 1 / (6 * (n : ℝ) ^ 6) = (1 / (n : ℝ) ^ 6) / 6 by ring] at h
    linarith
  apply hr
  refine ⟨j, hj, hjn, ?_⟩
  by_cases hi : ‖a‖ ≤ 1
  · refine ⟨c, hc, hc', hg, ?_⟩
    rw [inside, if_pos hi] at hdist h₁
    linarith [norm_nonneg (a ^ j - 1)]
  · have h₀ := nonzero_root ha
    have hc₀ := Complex.norm_eq_one_of_pow_eq_one hc hj.ne'
    have hcne : c ≠ 0 := norm_pos_iff.mp (by rw [hc₀]; norm_num)
    have ht : ‖a‖ ≤ 2 := by
      have h' := (abs_le.mp (abs_norm_sub_norm_le 1 a)).1
      rw [norm_one] at h'
      linarith
    refine ⟨c⁻¹, by rw [inv_pow, hc, inv_one], ?_, hg, ?_⟩
    · exact fun he ↦ hc' (by simpa using congrArg Inv.inv he)
    rw [show a - c⁻¹ = (c - a⁻¹) * a * c⁻¹ by field_simp, norm_mul, norm_mul,
      norm_inv, hc₀, inv_one, mul_one, norm_sub_rev c]
    rw [inside, if_neg hi] at hdist h₁
    linarith [mul_le_mul_of_nonneg_left ht (norm_nonneg (a⁻¹ - c))]

lemma angle_eq {a : ℂ} (ha : a ≠ 0) :
    gap a = (‖a‖ - 1) ^ 2 + 4 * ‖a‖ * Real.sin (π * freq (inside a)) ^ 2 := by
  have h := re_power (inside a) 1 0
  rw [pow_one, pow_one, Nat.cast_one, Nat.cast_zero, one_mul, sub_zero,
    abs_of_nonneg (by unfold freq; positivity : 0 ≤ freq (inside a)),
    mul_assoc, Real.cos_two_mul_eq_one_sub] at h
  have ht : a.re = ‖a‖ * (1 - 2 * Real.sin (π * freq (inside a)) ^ 2) := by
    unfold inside at h ⊢
    by_cases hi : ‖a‖ ≤ 1
    · rw [if_pos hi] at h ⊢
      exact h
    · rw [if_neg hi] at h ⊢
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq, norm_inv] at h
      have hp := norm_pos_iff.mpr ha
      field_simp at h
      simpa only [one_div] using h
  rw [gap_eq, ht]
  ring

lemma freq_small {a : ℂ} (hr : 0.947 ≤ ‖a‖) (hg : gap a ≤ 1 / 4) :
    6 * freq (inside a) ≤ ‖1 - a‖ := by
  let u := freq (inside a)
  have hu : 0 ≤ u := by unfold u freq; positivity
  have hu' : u ≤ 1 / 2 := freq_le _
  have h₁ := Real.mul_le_sin (mul_nonneg pi_pos.le hu)
    (show π * u ≤ π / 2 by nlinarith [pi_pos])
  rw [show 2 / π * (π * u) = 2 * u by field_simp] at h₁
  have h₂ := angle_eq (a := a) (norm_pos_iff.mp (by linarith))
  have h₃ : 4 * (0.947) * Real.sin (π * u) ^ 2 ≤ gap a := by
    linarith [sq_nonneg (‖a‖ - 1), mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.sin (π * u)))]
  have hu₃ : π * u ≤ 0.27 := by
    by_contra! h
    have ht := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(π / 2) ≤ 0.27)
      (by nlinarith [Real.pi_pos] : π * u ≤ π / 2) h.le
    have hs := (Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 0.27)).trans ht
    nlinarith
  have hl : 3.10 * u ≤ Real.sin (π * u) := by
    have hm := Real.sin_ge_sub_cube (mul_nonneg pi_pos.le hu)
    have ht := pow_le_pow_left₀ (mul_nonneg pi_pos.le hu) hu₃ 2
    linarith [mul_le_mul_of_nonneg_right ht (mul_nonneg pi_pos.le hu),
      mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hu]
  change 6 * u ≤ _
  unfold gap at h₃
  nlinarith [pow_le_pow_left₀ (by positivity) hl 2, norm_nonneg (1 - a)]

lemma log_bound (hn : 57 ≤ n) :
    0 ≤ Real.log (6 * (n : ℝ) ^ 6) ∧ Real.log (6 * (n : ℝ) ^ 6) ≤ 0.459 * n := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog (x : ℝ) (hx : 0 < x) (j : ℕ) : Real.log x ≤
      j * Real.log 2 + (x / 2 ^ j - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ j by positivity)
    rw [Real.log_div hx.ne' (by positivity), Real.log_pow] at h
    linarith
  constructor
  · apply Real.log_nonneg
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ n by linarith) (n := 6)]
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hh := hlog 6 (by norm_num) 3
    have hk := hlog n hn0 6
    norm_num at hh hk ⊢
    linarith [Real.log_two_lt_d9]

lemma disk_energy (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hr : ¬ removed n a) (hg : ‖1 - a‖ ≤ 0.236) (hu' : n * freq (inside a) ≤ 2.98) :
    energy n (inside a) ≤ 1.445 * n := by
  let w := inside a
  let u := freq w
  let K := ⌊(n : ℝ) * u + u / 2⌋₊
  let M := Real.log (6 * (n : ℝ) ^ 6)
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmin : 1 / 4 ≤ n * u := tiny_angle hn ha
  change (n : ℝ) * u ≤ 2.98 at hu'
  have hu : 0 < u := pos_of_mul_pos_right (by linarith : 0 < n * u) hn0.le
  have hus : u < 0.04 := by
    have hh : gap a ≤ 1 / 4 := by unfold gap; nlinarith [norm_nonneg (1 - a)]
    have hrad : 0.947 ≤ ‖a‖ := by
      rcases lt_or_ge ‖a‖ 1 with hi | hi
      · exact (inner_radius hn ha hi hh).1
      · linarith
    change ‖1 - a‖ ≤ 0.236 at hg
    change freq (inside a) < _
    linarith [freq_small hrad hh]
  have hk : (K : ℝ) ≤ (n : ℝ) * u + u / 2 := Nat.floor_le (by positivity)
  have hk' : (n : ℝ) * u + u / 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨hp, hb⟩ := log_bound hn
  have hm (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) (k : ℕ) (hk₀ : 0 < k) (_hk : k ≤ K)
      (h : |j * u - k| < u / 2) : term w j ≤ M := by
    have ht := disk_lower hn ha hr (by linarith) hj hjn hk₀ h
    have he := Real.log_le_log (by positivity) ht
    rw [one_div, Real.log_inv] at he
    exact neg_le.mp he
  have hs := loss_sum hu hk' (W := fun _ ↦ M) (fun _ _ _ ↦ hp) (term w)
    (fun j _ _ k h₀ h ↦ ordinary w j k (by linarith) h) hm
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  change u * energy n w ≤ _ at hs

  apply le_of_mul_le_mul_left _ hu
  change u * energy n w ≤ _
  have hlog := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show 0 ≤ (K : ℝ) + 1 by positivity)
  have hk₂ : K ≤ 2 := by
    have ht : (K : ℝ) < 3 := by linarith
    have : K < 3 := by exact_mod_cast ht
    omega
  unfold M at hs
  have ht := mul_le_mul_of_nonneg_left hb hu.le
  generalize K = m at hs hk hlog hk₂
  interval_cases m <;> norm_num at hs hk hlog <;> linarith

lemma near_radius (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hg : gap a ≤ 1 / 4) : 0.947 ≤ ‖a‖ ∧ ‖a‖ ≤ 1.053 ∧ n * |‖a‖ - 1| ≤ 3 := by
  rcases lt_or_ge ‖a‖ 1 with hi | hi
  · obtain ⟨h, h'⟩ := inner_radius hn ha hi hg
    rw [abs_of_neg (sub_neg.mpr hi)]
    exact ⟨h, by linarith, by linarith⟩
  · have h : 1 < ‖a‖ := lt_of_le_of_ne hi (fun he ↦ no_unit_root (by omega : 3 ≤ n) he.symm ha)
    rw [abs_of_nonneg (sub_nonneg.mpr hi)]
    exact ⟨by linarith, (outer_basic hn ha h).1, by linarith [radial_bound hn ha h]⟩

lemma disk_gap (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hr : ¬ removed n a) (hg : gap a ≤ 1 / 4) : 12.92 < (start n : ℝ) * ‖1 - a‖ := by
  have hne : ‖a‖ ≠ 1 := fun he ↦ no_unit_root (by omega : 3 ≤ n) he ha
  have hx : 0 < ‖1 - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact hne norm_one))
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  by_contra! h
  have hd : (55 : ℝ) ≤ start n := by exact_mod_cast (start_info hn).1
  have hs : 55 * (n : ℝ) ≤ 76 * start n := by exact_mod_cast (start_info hn).2.1
  have hu : n * freq (inside a) ≤ 2.98 := by
    linarith [mul_le_mul_of_nonneg_left (freq_small (near_radius hn ha hg).1 hg) hn0.le,
      mul_le_mul_of_nonneg_right hs hx.le]
  have hx' : ‖1 - a‖ ≤ 0.235 := by linarith [mul_le_mul_of_nonneg_right hd hx.le]
  have hl := Real.log_le_sub_one_of_pos (show 0 < ‖1 - a‖ * 2 ^ 2 by positivity)
  rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at hl
  norm_num at hl
  have he := disk_energy hn ha hr (by linarith) hu
  rw [energy_id ha hne] at he
  have ht := mul_lt_mul_of_pos_left (show Real.log ‖1 - a‖ < -1.445 by
    linarith [Real.log_two_gt_d9]) hn0
  split at he
  · linarith
  · rename_i hi
    have hr' := Real.log_nonneg (le_of_not_ge hi)
    linarith [mul_nonneg (show 0 ≤ (n : ℝ) * (n + 1) / 2 by positivity) hr']

lemma near_angle (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hr : ¬ removed n a) (hg : gap a ≤ 1 / 4) :
    rad a * (2 * π * lowEnd n) ^ 2 ≤ 1 / 4 := by
  have hp : (0 : ℝ) < start n := by exact_mod_cast (show 0 < start n by have := (start_info hn).1; omega)
  have h₁ : (start n : ℝ) * (2 * π * lowEnd n) ≤ 6.284 := by
    rw [lowEnd, orderAt, Nat.add_zero, ← mul_div_assoc, mul_one, mul_div_cancel₀ _ hp.ne']
    linarith [Real.pi_lt_d4]
  have hq : 0 < gap a := gap_pos (fun he ↦ no_unit_root (by omega : 3 ≤ n) he ha)
  rw [rad, div_mul_eq_mul_div, div_le_iff₀ hq]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have hb := pow_le_pow_left₀ (by unfold lowEnd; positivity) h₁ 2
  have hx := pow_le_pow_left₀ (by norm_num) (disk_gap hn ha hr hg).le 2
  unfold gap
  linarith [mul_le_mul (near_radius hn ha hg).2.1 hb (sq_nonneg _) (by norm_num)]

lemma freq_floor (_hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (h₀ : ‖a‖ ≤ 1.053) (h₁ : n * |‖a‖ - 1| ≤ 3) :
    n * ‖1 - a‖ ≤ 3 + 6.5 * (n * freq (inside a)) := by
  let u := freq (inside a)
  have hu : 0 ≤ u := by unfold u freq; positivity
  have hs : 0 ≤ Real.sin (π * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [show u ≤ 1 / 2 from freq_le _, Real.pi_pos])
  have hl : Real.sin (π * u) ≤ 3.15 * u := (Real.sin_le (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hu)
  have ht : ‖1 - a‖ ≤ |‖a‖ - 1| + 6.5 * u := by
    have he := angle_eq (nonzero_root ha)
    unfold gap at he
    have hb := mul_le_mul h₀ (pow_le_pow_left₀ hs hl 2) (sq_nonneg _) (by norm_num)
    have hm : ‖1 - a‖ ^ 2 ≤ (|‖a‖ - 1| + 6.5 * u) ^ 2 := by
      rw [add_sq, sq_abs]
      linarith [mul_nonneg (abs_nonneg (‖a‖ - 1)) hu, sq_nonneg u]
    exact le_of_sq_le_sq hm (by positivity)
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma avg_bound {z b : ℝ} {w : ℂ} (hn : 57 ≤ n)
    (hw : 0 < ‖w‖) (hz : 0 < z) (hc : z ≤ -(n : ℝ) * Real.log ‖w‖)
    (huK : 1 ≤ n * freq w) (hu : 0.347 ≤ (b - 0.351) * (n * freq w) + freq w) :
    energy n w / n ≤ b + freq w * (1 + 1.01 * penalty (freq w) z) := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have huf := pos_of_mul_pos_right (show 0 < n * freq w by linarith) hn0.le
  have hp := penalty_pos huf (freq_le w) hz
  have he := energy_bound (by omega : 0 < n) hw huf huK hz hc
  have h₁ : n * freq w + freq w / 2 ≤ 1.01 * (n * freq w) := by
    linarith [mul_le_mul_of_nonneg_right hn' huf.le]
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hp) huf.le
  rw [div_le_iff₀ hn0]
  apply le_of_mul_le_mul_left _ huf
  linarith [mul_le_mul_of_nonneg_left (show Real.log 2 / 2 ≤ 0.347 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ n * freq w + freq w / 2 + 1 by positivity),
    mul_le_mul_of_nonneg_right hn' huf.le]

lemma log_drop {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3 / 10) :
    -Real.log (1 - u / 2) ≤ 0.6 * u := by
  have hp : 0 < 1 - u / 2 := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  apply h.trans
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
  nlinarith

lemma log_radius {a : ℂ} (ha : a ≠ 0) (hr : ‖a‖ ≤ 1.053) (n : ℕ) :
    (n : ℝ) * |‖a‖ ^ 2 - 1| ≤ 2.111 * (-(n : ℝ) * Real.log ‖inside a‖) := by
  have hp := norm_pos_iff.mpr ha
  rw [show 2.111 * (-(n : ℝ) * Real.log ‖inside a‖) =
    n * (2.111 * -Real.log ‖inside a‖) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  unfold inside
  split
  · rename_i hi
    rw [abs_of_nonpos (by nlinarith : ‖a‖ ^ 2 - 1 ≤ 0)]
    have h := Real.log_le_sub_one_of_pos (pow_pos hp 2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_nonpos hp.le hi]
  · rename_i hi
    have h₁ := le_of_not_ge hi
    have he := log_lower3 (by norm_num : (0 : ℝ) < 1) (show 1 ≤ ‖a‖ ^ 2 by nlinarith)
    rw [Real.log_one, Real.log_pow] at he
    norm_num at he
    have hd : 0 ≤ (‖a‖ ^ 2 - 1) / (‖a‖ ^ 2 + 1) := div_nonneg (by nlinarith) (by positivity)
    have ht : (‖a‖ ^ 2 - 1) / (‖a‖ ^ 2 + 1) ≤ Real.log ‖a‖ := by
      linarith [pow_nonneg hd 3]
    rw [div_le_iff₀ (by positivity)] at ht
    rw [norm_inv, Real.log_inv, neg_neg, abs_of_nonneg (by nlinarith : 0 ≤ ‖a‖ ^ 2 - 1)]
    linarith [mul_le_mul_of_nonneg_left (show ‖a‖ ^ 2 + 1 ≤ 2.111 by nlinarith)
      (Real.log_nonneg h₁)]

lemma floor_aux {x u : ℝ} (hn : 57 ≤ n)
    (ht : n * x ≤ 3 + 6.5 * (n * u)) : x - 6.5 * u ≤ 3 / 57 := by
  by_contra! h
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ x - 6.5 * u by linarith)]

set_option maxHeartbeats 1500000 in
lemma near_defect (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hr : ¬ removed n a) (hg : gap a ≤ 1 / 4) :
    (n : ℝ) * |‖a‖ ^ 2 - 1| ≤ 5 * gap a ^ 2 := by
  let x := ‖1 - a‖
  let z := 2.36 * x ^ 4
  let u := freq (inside a)
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hne : ‖a‖ ≠ 1 := fun he ↦ no_unit_root (by omega : 3 ≤ n) he ha
  have hx : 0 < x := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact hne norm_one))
  have hx' : x ≤ 1 / 2 := by change x ^ 2 ≤ _ at hg; nlinarith
  obtain ⟨h₀, h₁, h₂⟩ := near_radius hn ha hg
  have hu : 0 ≤ u := by unfold u freq; positivity
  have hu' : 6 * u ≤ x := freq_small h₀ hg
  have ht : n * x ≤ 3 + 6.5 * (n * u) := freq_floor hn ha h₁ h₂
  have hd : 12.92 < n * x := by
    have hs : (start n : ℝ) ≤ n := by
      exact_mod_cast (show start n ≤ n by have := (start_info hn).2.2.1; omega)
    exact (disk_gap hn ha hr hg).trans_le (mul_le_mul_of_nonneg_right hs hx.le)
  have hl₀ := floor_aux hn ht
  have hl := Real.log_le_sub_one_of_pos (show 0 < 2 * x by positivity)
  rw [Real.log_mul (by norm_num) hx.ne'] at hl
  have hl' : 1.693 - 2 * x ≤ -Real.log x := by linarith [Real.log_two_gt_d9]
  by_contra! h
  have hz : 0 < z := by unfold z; positivity
  have hc : z ≤ -(n : ℝ) * Real.log ‖inside a‖ := by
    change 5 * (x ^ 2) ^ 2 < _ at h
    unfold z
    linarith [log_radius (nonzero_root ha) h₁ n, pow_nonneg hx.le 4]
  have hp : penalty u z ≤ -0.70 - 4 * Real.log x := by
    have hh := log_lower3 (by norm_num : (0 : ℝ) < 1) (show (1 : ℝ) ≤ 2.36 by norm_num)
    norm_num at hh
    rw [penalty, show z = 2.36 * x ^ 4 by rfl, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    norm_num
    linarith [log_drop hu (by linarith), pow_le_pow_left₀ hx.le hx' 4]
  have he : -Real.log x ≤ energy n (inside a) / n := by
    rw [le_div_iff₀ hn0, energy_id ha hne]
    split
    · unfold x; linarith
    · rename_i hi
      unfold x
      linarith [mul_nonneg (show 0 ≤ (n : ℝ) * (n + 1) / 2 by positivity)
        (Real.log_nonneg (le_of_not_ge hi))]
  have h₃ (b : ℝ) (hh : 0.347 ≤ (b - 0.351) * (n * u) + u) :
      -Real.log x ≤ b + u * (0.31 - 4.04 * Real.log x) := by
    apply (he.trans (avg_bound hn (inside_pos (nonzero_root ha)) hz hc
      (by change 1 ≤ n * u; linarith) hh)).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hu) _
  have h₄ : 0 ≤ 0.31 - 4.04 * Real.log x := by linarith
  rcases le_total x 0.3 with hx0 | hx0
  · have h₆ := h₃ 0.58 (by linarith)
    linarith [mul_le_mul_of_nonneg_right (show u ≤ 0.3 / 6 by linarith) h₄]
  rcases le_total x 0.39 with hx1 | hx1
  · have h₆ := h₃ 0.495 (by linarith [mul_le_mul hn' hx0 (by norm_num) hn0.le])
    linarith [mul_le_mul_of_nonneg_right (show u ≤ 0.39 / 6 by linarith) h₄]
  rcases le_total x 0.45 with hx2 | hx2
  · have h₆ := h₃ 0.452 (by linarith [mul_le_mul hn' hx1 (by norm_num) hn0.le])
    linarith [mul_le_mul_of_nonneg_right (show u ≤ 0.45 / 6 by linarith) h₄]
  rcases le_total x 0.49 with hx3 | hx3
  · have h₆ := h₃ 0.434 (by linarith [mul_le_mul hn' hx2 (by norm_num) hn0.le])
    linarith [mul_le_mul_of_nonneg_right (show u ≤ 0.49 / 6 by linarith) h₄]
  · have h₆ := h₃ 0.425 (by linarith [mul_le_mul hn' hx3 (by norm_num) hn0.le])
    linarith [mul_le_mul_of_nonneg_right (show u ≤ 0.5 / 6 by linarith) h₄]

lemma near (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0)
    (hr : ¬ removed n a) (hg : gap a ≤ 1 / 4) : Near n a :=
  ⟨near_angle hn ha hr hg, near_defect hn ha hr hg⟩

def margin (b z v l p t : ℝ) :=
    z / 2 - (b + v * (1 + 1.01 * (z / 2 - l + 0.6 * v))) -
      (1 - p * 1.01 * v) * t

set_option maxHeartbeats 1000000 in
lemma margin_low {x : ℝ} (ha : (1 / 2) ≤ x) (hb : x ≤ (71 / 100)) :
    0 < margin 0.423 (2.7 * x ^ 4) (0.175 * x) 0.982 4 (x / 0.65 - 1 - 0.43) := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : margin 0.423 (2.7 * x ^ 4) (0.175 * x) 0.982 4 (x / 0.65 - 1 - 0.43) =
      (1 / 1000000) +
        (803869375 / 4334148) * ((71 / 100) - x) ^ 5 +
        (2213321275 / 4667544) * (x - (1 / 2)) * ((71 / 100) - x) ^ 4 +
        (20869520495 / 60678072) * (x - (1 / 2)) ^ 2 * ((71 / 100) - x) ^ 3 +
        (10810838515 / 121356144) * (x - (1 / 2)) ^ 3 * ((71 / 100) - x) ^ 2 +
        (289673470069 / 2427122880) * (x - (1 / 2)) ^ 4 * ((71 / 100) - x) +
        (3978810859823 / 46675440000) * (x - (1 / 2)) ^ 5 := by
    unfold margin
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1000000 in
lemma margin_mid {x : ℝ} (ha : (7 / 10) ≤ x) (hb : x ≤ (29 / 25)) :
    0 < margin 0.395 (1.34 * x ^ 2) (0.175 * x) 0.292 2 (x / 0.9 - 1 - 0.105) := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : margin 0.395 (1.34 * x ^ 2) (0.175 * x) 0.292 2 (x / 0.9 - 1 - 0.105) =
      (1 / 1000000) +
        (407485109375 / 40857905364) * ((29 / 25) - x) ^ 7 +
        (8386942871875 / 245147432184) * (x - (7 / 10)) * ((29 / 25) - x) ^ 6 +
        (1055918804375 / 30643429023) * (x - (7 / 10)) ^ 2 * ((29 / 25) - x) ^ 5 +
        (678050557375 / 122573716092) * (x - (7 / 10)) ^ 3 * ((29 / 25) - x) ^ 4 +
        (173215809875 / 13619301788) * (x - (7 / 10)) ^ 4 * ((29 / 25) - x) ^ 3 +
        (11229532097875 / 245147432184) * (x - (7 / 10)) ^ 5 * ((29 / 25) - x) ^ 2 +
        (1187543173000 / 30643429023) * (x - (7 / 10)) ^ 6 * ((29 / 25) - x) +
        (634478742125 / 61286858046) * (x - (7 / 10)) ^ 7 := by
    unfold margin
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1000000 in
lemma margin_high {x : ℝ} (ha : (29 / 25) ≤ x) (hb : x ≤ (29 / 20)) :
    0 < margin 0.395 (1.34 * x ^ 2) (0.19 * x) 0.292 2 (x / 1 - 1 - 0) := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : margin 0.395 (1.34 * x ^ 2) (0.19 * x) 0.292 2 (x / 1 - 1 - 0) =
      (1 / 1000000) +
        (504037713 / 381078125) * ((29 / 20) - x) ^ 3 +
        (2504807317 / 304862500) * (x - (29 / 25)) * ((29 / 20) - x) ^ 2 +
        (70629897 / 4877800) * (x - (29 / 25)) ^ 2 * ((29 / 20) - x) +
        (1455100371 / 195112000) * (x - (29 / 25)) ^ 3 := by
    unfold margin
    ring
  rw [he]
  positivity

def surplus (x w : ℝ) :=
    (4.5 * ((2.5 - x) * (5.5 - x) ^ 2 + (2.5 - x) ^ 3 / 3) -
      (-0.91025) * (5.5 - x) ^ 3) * x * (4.22 - x) -
      w * ((x + 0.053) * (4.22 - x) - x ^ 2) * (5.5 - x) ^ 3

set_option maxHeartbeats 1000000 in
lemma surplus_low {x : ℝ} (ha : (1 / 4) ≤ x) (hb : x ≤ (497 / 1000)) :
    0 < surplus x (5.71 * x) := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : surplus x (5.71 * x) =
      (1 / 1000000) +
        (189095904919531250000 / 227081481823729) * ((497 / 1000) - x) ^ 6 +
        (1086141154973053125000 / 227081481823729) * (x - (1 / 4)) * ((497 / 1000) - x) ^ 5 +
        (2418240008425657125000 / 227081481823729) * (x - (1 / 4)) ^ 2 * ((497 / 1000) - x) ^ 4 +
        (2644182812561794164100 / 227081481823729) * (x - (1 / 4)) ^ 3 * ((497 / 1000) - x) ^ 3 +
        (7216573269193624405133 / 1135407409118645) * (x - (1 / 4)) ^ 4 * ((497 / 1000) - x) ^ 2 +
        (16554813611010974104997 / 11354074091186450) * (x - (1 / 4)) ^ 5 * ((497 / 1000) - x) +
        (269176982515777204704 / 5677037045593225) * (x - (1 / 4)) ^ 6 := by
    unfold surplus
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1000000 in
lemma surplus_high {x : ℝ} (ha : (497 / 1000) ≤ x) (hb : x ≤ (21 / 10)) :
    0 < surplus x 2.84 := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : surplus x 2.84 =
      (1 / 1000000) +
        (5878168662459407871 / 6048247618198996000) * ((21 / 10) - x) ^ 5 +
        (2201998875946191291 / 60482476181989960) * (x - (497 / 1000)) * ((21 / 10) - x) ^ 4 +
        (947605463274955208 / 7560309522748745) * (x - (497 / 1000)) ^ 2 * ((21 / 10) - x) ^ 3 +
        (258637089670055440 / 1512061904549749) * (x - (497 / 1000)) ^ 3 * ((21 / 10) - x) ^ 2 +
        (22060504896176000 / 216008843507107) * (x - (497 / 1000)) ^ 4 * ((21 / 10) - x) +
        (33587321683200000 / 1512061904549749) * (x - (497 / 1000)) ^ 5 := by
    unfold surplus
    ring
  rw [he]
  positivity

lemma freq_ceil_aux {x u t d : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (hs : 2 * Real.sin (π * u) ≤ x) (ht : 0 ≤ t) (ht' : x < 2 * (t - t ^ 3 / 6))
    (hd : d * (1 - t ^ 2 / 6) * 6.28 ≥ 1) (hd' : 0 < d) : u ≤ d * x := by
  have hπ : π * u ≤ t := by
    by_contra! h
    have h₁ := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(π / 2) ≤ t) (by nlinarith [Real.pi_pos] : π * u ≤ π / 2) h.le
    linarith [Real.sin_ge_sub_cube ht]
  have h₀ : 0 ≤ π * u := by positivity
  have h₂ : 2 * (1 - t ^ 2 / 6) * (π * u) ≤ x := by
    linarith [Real.sin_ge_sub_cube h₀,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hπ 2) h₀]
  have h₃ : 0 ≤ d * (1 - t ^ 2 / 6) := by linarith
  linarith [mul_le_mul_of_nonneg_left h₂ hd'.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hu) h₃,
    mul_le_mul_of_nonneg_right hd hu]

lemma freq_ceil {a : ℂ} (hi : 1 < ‖a‖) (hx : ‖1 - a‖ ≤ 1.45) :
    freq (inside a) ≤ 0.19 * ‖1 - a‖ ∧
    (‖1 - a‖ ≤ 1.16 → freq (inside a) ≤ 0.175 * ‖1 - a‖) := by
  have hu : 0 ≤ freq (inside a) := by unfold freq; positivity
  have he := angle_eq (a := a) (norm_pos_iff.mp (by linarith))
  unfold gap at he
  have hs : 2 * Real.sin (π * freq (inside a)) ≤ ‖1 - a‖ :=
    le_of_sq_le_sq (by linarith [sq_nonneg (‖a‖ - 1),
      mul_le_mul_of_nonneg_right hi.le (sq_nonneg (Real.sin (π * freq (inside a))))]) (norm_nonneg _)
  constructor
  · exact freq_ceil_aux hu (freq_le _) hs (t := 0.85) (by norm_num) (by linarith)
      (by norm_num) (by norm_num)
  · intro hx'
    exact freq_ceil_aux hu (freq_le _) hs (t := 0.64) (by norm_num) (by linarith)
      (by norm_num) (by norm_num)

lemma exclude_margin {b x u z v l p t : ℝ} (hu : 0 < u) (hu' : u ≤ v)
    (hv : v ≤ 0.3) (hz : 0 < z) (hl : l + p * Real.log x ≤ Real.log z)
    (ht : Real.log x ≤ t) (hp : p * 1.01 * v ≤ 1) (hm : 0 < margin b z v l p t) :
    b + u * (1 + 1.01 * penalty u z) < -Real.log x + z / 2 := by
  have h₁ := penalty_pos hu (by linarith) hz
  have h₂ : penalty u z ≤ z / 2 - (l + p * Real.log x) + 0.6 * v := by
    unfold penalty
    linarith [log_drop hu.le (by linarith)]
  have h₃ := mul_le_mul hu' (show 1 + 1.01 * penalty u z ≤
    1 + 1.01 * (z / 2 - (l + p * Real.log x) + 0.6 * v) by linarith)
    (by linarith) (by linarith)
  unfold margin at hm
  linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hp)]

lemma log_tangent {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.log x ≤ x / t - 1 + Real.log t := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ht)
  rw [Real.log_div hx.ne' ht.ne'] at h
  linarith

lemma exterior_energy {a : ℂ} (hn : 57 ≤ n) (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖)
    {z b : ℝ} (hz : 0 < z) (huK : 1 ≤ n * freq (inside a))
    (hnu : 0.347 ≤ (b - 0.351) * (n * freq (inside a)) + freq (inside a))
    (he : b + freq (inside a) * (1 + 1.01 * penalty (freq (inside a)) z) <
      -Real.log ‖1 - a‖ + z / 2) : excess n a ≤ 2.111 * z := by
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr := (outer_basic hn ha hi).1
  have hd := log_radius (nonzero_root ha) hr n
  rw [abs_of_nonneg (by nlinarith : 0 ≤ ‖a‖ ^ 2 - 1)] at hd
  change excess n a ≤ _ at hd
  by_contra! h
  have hc : z ≤ -(n : ℝ) * Real.log ‖inside a‖ := by linarith
  have hu' := (avg_bound hn (inside_pos (nonzero_root ha)) hz hc huK hnu).trans_lt he
  rw [div_lt_iff₀ hn0, energy_id ha hi.ne', if_neg hi.not_ge] at hu'
  rw [inside, if_neg hi.not_ge, norm_inv, Real.log_inv] at hc
  linarith [mul_le_mul_of_nonneg_right hc hn0.le,
    mul_nonneg hn0.le (Real.log_nonneg hi.le)]

lemma outer_growth (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖)
    (hg : 1 / 4 < gap a) (hg' : gap a < 21 / 10) :
    excess n a ≤ 5.71 * gap a ^ 2 ∧ excess n a ≤ 2.84 * gap a := by
  let x := ‖1 - a‖
  let u := freq (inside a)
  change 1 / 4 < x ^ 2 at hg
  change x ^ 2 < 21 / 10 at hg'
  change excess n a ≤ 5.71 * (x ^ 2) ^ 2 ∧ excess n a ≤ 2.84 * x ^ 2
  have hx : 0.5 ≤ x := by nlinarith [show 0 ≤ x from norm_nonneg _]
  have hx' : x ≤ 1.45 := by nlinarith
  have hx₀ : 0 < x := by linarith
  have hu : 0 < u := pos_of_mul_pos_right (by linarith [tiny_angle hn ha] :
    0 < n * freq (inside a)) (Nat.cast_nonneg n)
  obtain ⟨h₁, h₂⟩ := freq_ceil hi hx'
  have hn' : (57 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h₀ : n * |‖a‖ - 1| ≤ 3 := by
    rw [abs_of_pos (by linarith : 0 < ‖a‖ - 1)]
    linarith [radial_bound hn ha hi]
  have ht₀ : n * x ≤ 3 + 6.5 * (n * u) := freq_floor hn ha (outer_basic hn ha hi).1 h₀
  have hf := floor_aux hn ht₀
  have hnu := mul_le_mul hn' hx (by norm_num) hn0.le
  have hK : 1 ≤ n * u := by linarith
  rcases le_total (x ^ 2) 0.497 with hb | hb
  · have hx₁ : x ≤ 0.71 := by nlinarith
    have ht : Real.log x ≤ x / 0.65 - 1 - 0.43 := by
      have h := log_lower3 (by norm_num : (0 : ℝ) < 0.65) (by norm_num : (0.65 : ℝ) ≤ 1)
      rw [Real.log_one] at h
      linarith [log_tangent hx₀ (by norm_num : (0 : ℝ) < 0.65)]
    have hl : 0.982 + 4 * Real.log x ≤ Real.log (2.7 * x ^ 4) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h := log_lower3 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2.7)
      rw [Real.log_one] at h
      norm_num
      linarith
    have he := exclude_margin hu (h₂ (by change x ≤ _; linarith))
      (by change 0.175 * x ≤ _; linarith) (by positivity : 0 < 2.7 * x ^ 4)
      hl ht (by change 4 * 1.01 * (0.175 * x) ≤ _; linarith)
      (margin_low (by linarith : 1 / 2 ≤ x) (by linarith))
    have hd := exterior_energy hn ha hi (by positivity : 0 < 2.7 * x ^ 4) hK
      (b := 0.423) (by change 0.347 ≤ _ * (n * u) + u; linarith) he
    constructor
    · linarith [pow_nonneg hx₀.le 4]
    · linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg x), sq_nonneg x]
  · have hx₁ : 0.7 ≤ x := by nlinarith
    have hl : 0.292 + 2 * Real.log x ≤ Real.log (1.34 * x ^ 2) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h := log_lower3 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1.34)
      rw [Real.log_one] at h
      norm_num
      linarith
    have hz : 0 < 1.34 * x ^ 2 := by positivity
    have hd : excess n a ≤ 2.111 * (1.34 * x ^ 2) := by
      apply exterior_energy hn ha hi hz hK (b := 0.395)
        (by change 0.347 ≤ _ * (n * u) + u; linarith [mul_le_mul hn' hx₁ (by norm_num) hn0.le])
      rcases le_total x 1.16 with hc | hc
      · have ht : Real.log x ≤ x / 0.9 - 1 - 0.105 := by
          have h := log_lower3 (by norm_num : (0 : ℝ) < 0.9) (by norm_num : (0.9 : ℝ) ≤ 1)
          rw [Real.log_one] at h
          linarith [log_tangent hx₀ (by norm_num : (0 : ℝ) < 0.9)]
        exact exclude_margin hu (h₂ hc) (by change 0.175 * x ≤ _; linarith)
          hz hl ht (by change 2 * 1.01 * (0.175 * x) ≤ _; linarith)
          (margin_mid (by linarith : 7 / 10 ≤ x) (by linarith))
      · have ht : Real.log x ≤ x / 1 - 1 - 0 := by
          linarith [Real.log_le_sub_one_of_pos hx₀]
        exact exclude_margin hu h₁ (by change 0.19 * x ≤ _; linarith)
          hz hl ht (by change 2 * 1.01 * (0.19 * x) ≤ _; linarith)
          (margin_high (by linarith : 29 / 25 ≤ x) (by linarith))
    constructor
    · linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg x), sq_nonneg x]
    · linarith [sq_nonneg x]

lemma compare_scalar {x w : ℝ} (hx : 1 / 4 ≤ x) (hx' : x ≤ 21 / 10)
    (hw : 0 ≤ w) (hw₁ : w ≤ 5.71 * x) (hw₂ : w ≤ 2.84) :
    w * (1 + 0.053 / x - x / (4.22 - x)) + 0.001 < 2.25 * Real.log (4 - x) := by
  have hx₀ : 0 < x := by linarith
  have hd : 0 < 4.22 - x := by linarith
  have hy : 0 < 5.5 - x := by linarith
  have he₀ := log_lower3 (by norm_num : (0 : ℝ) < 1.5) (show 1.5 ≤ 4 - x by linarith)
  rw [show 4 - x - 1.5 = 2.5 - x by ring, show 4 - x + 1.5 = 5.5 - x by ring] at he₀
  have he₁ := log_lower3 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1.5)
  rw [Real.log_one] at he₁
  have he : 0.405 + 2 * ((2.5 - x) / (5.5 - x) + ((2.5 - x) / (5.5 - x)) ^ 3 / 3) ≤
      Real.log (4 - x) := by linarith
  by_cases h : 1 + 0.053 / x - x / (4.22 - x) ≤ 0
  · have h₁ : 1 / 10 ≤ (2.5 - x) / (5.5 - x) := by rw [le_div_iff₀ hy]; linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos hw h, pow_nonneg
      (show 0 ≤ (2.5 - x) / (5.5 - x) by linarith) 3]
  have h' : 0 ≤ (x + 0.053) * (4.22 - x) - x ^ 2 := by
    have ht := le_of_not_ge h
    field_simp at ht
    linarith
  have hmono (v : ℝ) (hv : w ≤ v) (hp : 0 < surplus x v) : 0 < surplus x w := by
    unfold surplus at hp ⊢
    linarith [mul_le_mul_of_nonneg_right hv (mul_nonneg h' (pow_nonneg hy.le 3))]
  have hpos : 0 < surplus x w := by
    rcases le_total x 0.497 with hb | hb
    · exact hmono _ hw₁ (surplus_low hx (by linarith))
    · exact hmono _ hw₂ (surplus_high (by linarith) hx')
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2.25))
  unfold surplus at hpos
  field_simp
  linarith

lemma middle_weight {x b : ℝ} (hx : 1 / 4 ≤ x) (hb : 0 ≤ b) (hs : b * x ≤ 0.0138) :
    b ≤ 0.056 ∧ 1 + 3 * b / (1 - b) ^ 4 ≤ 1 + 0.053 / x := by
  have h : b ≤ 0.056 := by linarith [mul_le_mul_of_nonneg_left hx hb]
  have hp : 0 < 1 - b := by linarith
  refine ⟨h, add_le_add_right ?_ _⟩
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  linarith [pow_le_pow_left₀ (by norm_num) (show (0.944 : ℝ) ≤ 1 - b by linarith) 4]

lemma middle (hn : 57 ≤ n) {a : ℂ} (ha : aeval a (P n + 1) = 0) (hi : 1 < ‖a‖)
    (hg : 1 / 4 < gap a) (hg' : gap a < 21 / 10) : Outer n a := by
  let q := gap a
  let w := excess n a / q
  have hq : 0 < q := gap_pos hi.ne'
  have he : 0 ≤ excess n a := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have hw : 0 ≤ w := div_nonneg he hq.le
  obtain ⟨h₁, h₂⟩ := outer_growth hn ha hi hg hg'
  have hw₁ : w ≤ 5.71 * q := by rw [show w = excess n a / q by rfl, div_le_iff₀ hq]; unfold q; linarith
  have hw₂ : w ≤ 2.84 := (div_le_iff₀ hq).mpr h₂
  have hr := (outer_basic hn ha hi).1
  have hs : spanLow n a * q ≤ 0.0138 := by
    rw [spanLow, rad, mul_right_comm, div_mul_cancel₀ _ hq.ne']
    exact (mul_le_mul hr (low_size hn) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have hb : 0 ≤ spanLow n a := mul_nonneg (div_nonneg (norm_nonneg _) hq.le) (sq_nonneg _)
  obtain ⟨hs₁, hs₂⟩ := middle_weight hg.le hb hs
  refine ⟨hs₁, by change w ≤ _; linarith, ?_, ?_⟩
  · rw [rad, ← mul_div_assoc, div_le_iff₀ hq]
    apply (mul_le_mul hw₁ hr (norm_nonneg _) (by positivity)).trans
    linarith
  · refine ⟨4.22 - q, ?_, ?_⟩
    · intro t ht
      apply (offset_le hn ht a).trans
      unfold q
      rw [height_eq, gap_eq]
      nlinarith [norm_nonneg a]
    have hl : 4 - q ≤ ‖-1 - a‖ ^ 2 := by
      change 4 - gap a ≤ height a
      rw [height_eq, gap_eq]
      nlinarith
    have hq' : q < 21 / 10 := hg'
    have hlog := Real.log_le_log (by linarith : 0 < 4 - q) hl
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have h₃ := compare_scalar hg.le hg'.le hw hw₁ hw₂
    have h₄ : w * (q / (4.22 - q)) = excess n a / (4.22 - q) := by
      unfold w
      rw [← mul_div_assoc, div_mul_cancel₀ _ hq.ne']
    change w * _ + _ < _
    linarith [mul_le_mul_of_nonneg_left hs₂ hw]

end Angular

end Rates

end Phase

theorem above_cutoff {n : ℕ} (hlarge : 57 ≤ n) : Irreducible (P n + 1) := by
  apply Phase.Rates.large_of_envelopes hlarge
  · intro a ha hr hg
    exact Phase.Rates.Angular.near hlarge ha hr hg
  · intro a ha hi hg
    by_cases hfar : 21 / 10 ≤ Phase.Rates.gap a
    · rcases le_total (6 / 5) ‖-1 - a‖ with ht | ht
      · exact Phase.Rates.far_positive hlarge ha hi hfar ht
      · exact Phase.Rates.far_negative hlarge ha hi ht
    have hmid : Phase.Rates.gap a < 21 / 10 := lt_of_not_ge hfar
    exact Phase.Rates.Angular.middle hlarge ha hi hg hmid

end
end QFactorial

open QFactorial

theorem OMA.solution : type_of% @OMA.S_mo_324865.main := by
  intro n hn
  change Irreducible (P n + 1)
  by_cases hlarge : 57 ≤ n
  · exact above_cutoff hlarge
  exact below_cutoff hn (by omega)
