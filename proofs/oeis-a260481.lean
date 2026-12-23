import OMAStatements.S_oeis_a260481
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RamificationInertia.Basic

-- Problem: oeis-a260481 (statement written in this run, statements/oeis-a260481.lean)
-- Credit: @julianibarz

open Function OMA.S_oeis_a260481 Polynomial
open scoped NumberField

namespace OMA.A260481

private theorem x_pos (n : ℕ) : 0 < x n := by
  induction n with
  | zero => norm_num [x]
  | succ n ih => rw [x]; positivity

private theorem x_quad (n : ℕ) : x (n + 1) ^ 2 - x n * x (n + 1) - 1 = 0 := by
  rw [x]
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show 0 ≤ x n ^ 2 + 4 by positivity)

private theorem x_prev (n : ℕ) : x (n + 1) - (x (n + 1))⁻¹ = x n := by
  have h : x (n + 1) ≠ 0 := (x_pos (n + 1)).ne'
  field_simp
  linear_combination x_quad n

private theorem tower_le (n : ℕ) : K n ≤ K (n + 1) := by
  apply IntermediateField.adjoin_simple_le_iff.mpr
  rw [← x_prev]
  have h := IntermediateField.mem_adjoin_simple_self ℚ (x (n + 1))
  exact (K (n + 1)).sub_mem h ((K (n + 1)).inv_mem h)

private noncomputable def quadratic {R : Type*} [CommRing R] (a : R) : R[X] :=
  X ^ 2 - (C a * X + 1)

private theorem quadratic_monic {R : Type*} [CommRing R] (a : R) : (quadratic a).Monic := by
  apply monic_X_pow_sub
  have h : (C a * X + 1 : R[X]).degree ≤ (1 : ℕ) := by
    apply degree_add_le_of_degree_le
    · exact degree_C_mul_X_le a
    · exact degree_one_le.trans (by norm_num)
  exact h.trans_lt (by norm_num)

private theorem quadratic_degree {R : Type*} [CommRing R] (a : R) : (quadratic a).natDegree ≤ 2 := by
  have h : quadratic a = C 1 * X ^ 2 + C (-a) * X + C (-1) := by
    simp [quadratic]
    ring
  rw [h]
  exact natDegree_quadratic_le

private theorem x_integral (n : ℕ) : IsIntegral ℤ (x n) := by
  induction n with
  | zero => rw [x]; exact isIntegral_one
  | succ n ih =>
    let a : integralClosure ℤ ℝ := ⟨x n, ih⟩
    apply isIntegral_trans (A := integralClosure ℤ ℝ)
    refine ⟨quadratic a, quadratic_monic a, ?_⟩
    change aeval (x (n + 1)) (quadratic a) = 0
    simp only [quadratic, map_sub, map_pow, aeval_X, map_add, map_mul, aeval_C, map_one]
    change x (n + 1) ^ 2 - (x n * x (n + 1) + 1) = 0
    linear_combination x_quad n

private noncomputable abbrev stepAlgebra (n : ℕ) : Algebra (K n) (K (n + 1)) :=
  (IntermediateField.inclusion (tower_le n)).toAlgebra

private theorem step_le_two (n : ℕ) :
    letI : Algebra (K n) (K (n + 1)) := stepAlgebra n
    letI : Module (K n) (K (n + 1)) := Algebra.toModule
    Module.finrank (K n) (K (n + 1)) ≤ 2 := by
  let : Algebra (K n) (K (n + 1)) := stepAlgebra n
  let : SMul (K n) (K (n + 1)) := Algebra.toSMul
  let : Module (K n) (K (n + 1)) := Algebra.toModule
  let : Algebra ℚ (K (n + 1)) := (K (n + 1)).algebra'
  have : IsScalarTower ℚ (K n) (K (n + 1)) := IsScalarTower.of_algebraMap_eq' rfl
  let v : K (n + 1) := ⟨x (n + 1), IntermediateField.mem_adjoin_simple_self ℚ _⟩
  let a : K n := ⟨x n, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have htop : IntermediateField.adjoin ℚ {v} = ⊤ := by
    apply (K (n + 1)).lift_injective
    exact (IntermediateField.lift_adjoin_simple (F := ℚ) (K (n + 1)) v).trans
      (IntermediateField.lift_top (F := ℚ) (K (n + 1))).symm
  have htop' : IntermediateField.adjoin (K n) {v} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ htop
  have hv : aeval v (quadratic a) = 0 := by
    apply (K (n + 1)).val.injective
    simp only [quadratic, map_sub, map_pow, aeval_X, map_add, map_mul, aeval_C, map_one,
      map_zero]
    change x (n + 1) ^ 2 - (x n * x (n + 1) + 1) = 0
    linear_combination x_quad n
  have hvint : IsIntegral (K n) v := ⟨quadratic a, quadratic_monic a, hv⟩
  have hdim := IntermediateField.adjoin.finrank hvint
  rw [htop', IntermediateField.finrank_top'] at hdim
  rw [hdim]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ hv) (quadratic_monic a).ne_zero).trans
    (quadratic_degree a)

private theorem degree_upper (n : ℕ) : Module.finrank ℚ (K n) ≤ 2 ^ n := by
  induction n with
  | zero =>
    change Module.finrank ℚ (IntermediateField.adjoin ℚ {x 0}) ≤ 2 ^ 0
    rw [x, IntermediateField.adjoin_one, IntermediateField.finrank_bot]
    simp
  | succ n ih =>
    let : Algebra (K n) (K (n + 1)) := stepAlgebra n
    let : SMul (K n) (K (n + 1)) := Algebra.toSMul
    let : Module (K n) (K (n + 1)) := Algebra.toModule
    have : IsScalarTower ℚ (K n) (K (n + 1)) := IsScalarTower.of_algebraMap_eq' rfl
    rw [← Module.finrank_mul_finrank ℚ (K n) (K (n + 1)), pow_succ]
    exact Nat.mul_le_mul ih (step_le_two n)

variable {F : Type*} [Field F] [CharP F 2]

-- This sum is the finite field trace whenever a has Frobenius period d.
private def orbitSum (d : ℕ) (a : F) : F :=
  ∑ i ∈ Finset.range d, iterateFrobenius F 2 i a

private theorem orbitSum_add (d : ℕ) (a b : F) :
    orbitSum d (a + b) = orbitSum d a + orbitSum d b := by
  simp only [orbitSum, map_add, Finset.sum_add_distrib]

private theorem orbitSum_frob (d : ℕ) (a : F) (h : iterateFrobenius F 2 d a = a) :
    orbitSum d (frobenius F 2 a) = orbitSum d a := by
  apply add_left_cancel (a := a)
  calc
    _ = ∑ i ∈ Finset.range (d + 1), iterateFrobenius F 2 i a := by
      rw [Finset.sum_range_succ']
      simp only [orbitSum, iterateFrobenius_zero_apply, iterateFrobenius_add_apply,
        iterateFrobenius_one, add_comm a]
    _ = _ := by rw [Finset.sum_range_succ, h, orbitSum, add_comm]

private theorem orbitSum_double (d : ℕ) (a : F) :
    orbitSum (d + d) a = orbitSum d (a + iterateFrobenius F 2 d a) := by
  rw [orbitSum, Finset.sum_range_add, orbitSum_add]
  simp only [orbitSum, iterateFrobenius_add_apply, add_comm d]

private theorem two_zero : (2 : F) = 0 := by
  exact_mod_cast (CharP.cast_eq_zero F 2)

private theorem frobenius_step (d : ℕ) {z w : F} (hz : z ≠ 0) (hw : w ≠ 0)
    (hrel : w + w⁻¹ = z) (hfix : iterateFrobenius F 2 d z = z)
    (hsum : orbitSum d z⁻¹ = 1) : iterateFrobenius F 2 d w = w⁻¹ := by
  have hi : iterateFrobenius F 2 d z⁻¹ = z⁻¹ := by rw [map_inv₀, hfix]
  have hquad : ∀ v : F, v ≠ 0 → v + v⁻¹ = z → v ^ 2 - z * v + 1 = 0 := by
    intro v hv hvz
    have h := congrArg (fun a : F => a * v) hvz
    simp only [add_mul, inv_mul_cancel₀ hv] at h
    linear_combination h
  let v := iterateFrobenius F 2 d w
  have hv : v ≠ 0 := (map_ne_zero (iterateFrobenius F 2 d)).2 hw
  have hvz : v + v⁻¹ = z := by
    simpa only [v, map_add, map_inv₀, hfix] using
      congrArg (iterateFrobenius F 2 d) hrel
  have hprod : (v - w) * (v - w⁻¹) = 0 := by
    calc
      _ = v ^ 2 - (w + w⁻¹) * v + w * w⁻¹ := by ring
      _ = 0 := by rw [hrel, mul_inv_cancel₀ hw, hquad v hv hvz]
  rcases mul_eq_zero.mp hprod with h | h
  · have heq : v = w := sub_eq_zero.mp h
    -- A fixed w would make the trace of z⁻² vanish by telescoping.
    have hufix : iterateFrobenius F 2 d (w / z) = w / z := by
      rw [map_div₀, hfix, ← show v = iterateFrobenius F 2 d w from rfl, heq]
    have hc : w ^ 2 + z * w = 1 := by
      have hz' : z * w + z * w = 0 := by rw [← two_mul, two_zero, zero_mul]
      linear_combination hquad w hw hrel + hz' - two_zero (F := F)
    have hnorm : frobenius F 2 (w / z) + w / z = frobenius F 2 z⁻¹ := by
      simp only [frobenius_def]
      field_simp
      linear_combination hc
    have hs := congrArg (orbitSum d) hnorm
    rw [orbitSum_add, orbitSum_frob d _ hufix, orbitSum_frob d _ hi, hsum,
      ← two_mul, two_zero, zero_mul] at hs
    exact (zero_ne_one hs).elim
  · exact sub_eq_zero.mp h

private theorem orbit_properties (N : ℕ) (a : ℕ → F) (ha : a 0 = 1)
    (hnz : ∀ n ≤ N, a n ≠ 0) (hrel : ∀ n < N, a (n + 1) + (a (n + 1))⁻¹ = a n) :
    ∀ n ≤ N, iterateFrobenius F 2 (2 ^ n) (a n) = a n ∧
      orbitSum (2 ^ n) (a n) = 1 ∧ orbitSum (2 ^ n) (a n)⁻¹ = 1 ∧
      ∀ m, n = m + 1 → iterateFrobenius F 2 (2 ^ m) (a n) ≠ a n := by
  intro n
  induction n with
  | zero => simp [ha, orbitSum]
  | succ n ih =>
    intro hn
    have hn' : n < N := by omega
    rcases ih (by omega) with ⟨hfix, hs, hi, _⟩
    have h := frobenius_step (2 ^ n) (hnz n (by omega)) (hnz (n + 1) hn) (hrel n hn') hfix hi
    have hinv : iterateFrobenius F 2 (2 ^ n) (a (n + 1))⁻¹ = a (n + 1) := by
      rw [map_inv₀, h, inv_inv]
    rw [pow_succ, Nat.mul_two]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [iterateFrobenius_add_apply, h, hinv]
    · rw [orbitSum_double, h, hrel n hn', hs]
    · rw [orbitSum_double, hinv, add_comm, hrel n hn', hs]
    · intro m hm heq
      have hm' : m = n := by omega
      subst m
      have hh : (a (n + 1))⁻¹ = a (n + 1) := h.symm.trans heq
      exact hnz n (by omega) (by rw [← hrel n hn', hh, ← two_mul, two_zero, zero_mul])

private theorem orbit_period (N : ℕ) (a : ℕ → F) (ha : a 0 = 1)
    (hnz : ∀ n ≤ N, a n ≠ 0) (hrel : ∀ n < N, a (n + 1) + (a (n + 1))⁻¹ = a n) :
    minimalPeriod (frobenius F 2) (a N) = 2 ^ N := by
  obtain ⟨hfix, _, _, hnot⟩ := orbit_properties N a ha hnz hrel N le_rfl
  have hp : IsPeriodicPt (frobenius F 2) (2 ^ N) (a N) := by
    rw [IsPeriodicPt, IsFixedPt, ← coe_iterateFrobenius]
    exact hfix
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp.minimalPeriod_dvd
  suffices k = N by simpa only [this] using he
  by_contra hne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have hp' : IsPeriodicPt (frobenius F 2) (2 ^ m) (a (m + 1)) :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (he ▸ pow_dvd_pow 2 (show k ≤ m by omega))
  exact hnot m rfl (by simpa only [IsPeriodicPt, IsFixedPt, ← coe_iterateFrobenius] using hp')

private theorem degree_from_residue {L : Type*} [Field L] [NumberField L]
    (N : ℕ) (a : ℕ → 𝓞 L) (ha : a 0 = 1)
    (hq : ∀ n < N, a (n + 1) ^ 2 - a n * a (n + 1) - 1 = 0) :
    2 ^ N ≤ Module.finrank ℚ L := by
  classical
  let p : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : p.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, hmax, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  have : P.IsPrime := hmax.isPrime
  let F := (𝓞 L) ⧸ P
  let : Field F := Ideal.Quotient.field P
  let red : 𝓞 L →+* F := Ideal.Quotient.mk P
  have htwo_mem : (2 : 𝓞 L) ∈ P := by
    rw [← map_ofNat (algebraMap ℤ (𝓞 L))]
    change (2 : ℤ) ∈ P.under ℤ
    rw [← (Ideal.liesOver_iff P p).mp hover]
    exact Ideal.mem_span_singleton_self _
  have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by
    change (2 : F) = 0
    rw [← map_ofNat red]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr htwo_mem)
  let b : ℕ → F := fun n => red (a n)
  have hb : b 0 = 1 := by simp [b, ha]
  have hbq : ∀ n < N, b (n + 1) ^ 2 - b n * b (n + 1) - 1 = 0 := by
    intro n hn
    simpa only [b, map_sub, map_pow, map_mul, map_one, map_zero] using congrArg red (hq n hn)
  have hbnz : ∀ n ≤ N, b n ≠ 0 := by
    intro n hn
    cases n with
    | zero => simp [hb]
    | succ n =>
      intro he
      have h := hbq n (by omega)
      simp [he] at h
  have hbr : ∀ n < N, b (n + 1) + (b (n + 1))⁻¹ = b n := by
    intro n hn
    have hne := hbnz (n + 1) (by omega)
    apply mul_right_cancel₀ hne
    rw [add_mul, inv_mul_cancel₀ hne]
    linear_combination hbq n hn + two_zero (F := F)
  have hperiod := orbit_period N b hb hbnz hbr
  have hcard : Nat.card F = 2 ^ P.inertiaDeg ℤ := by
    exact (Ideal.pow_inertiaDeg 2 P).symm
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  let : Fintype F := Fintype.ofFinite F
  have hpow : IsPeriodicPt (frobenius F 2) (P.inertiaDeg ℤ) (b N) := by
    rw [IsPeriodicPt, IsFixedPt, ← coe_iterateFrobenius, iterateFrobenius_def, ← hcard,
      Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  have hdvd := hpow.minimalPeriod_dvd
  rw [hperiod] at hdvd
  let : Fintype (p.primesOver (𝓞 L)) := Fintype.ofFinite _
  let Q : p.primesOver (𝓞 L) := ⟨P, ‹P.IsPrime›, hover⟩
  have hle := Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
    q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  rw [Ideal.sum_ramification_inertia_eq_finrank, NumberField.RingOfIntegers.rank] at hle
  exact (Nat.le_of_dvd (P.inertiaDeg_pos ℤ) hdvd).trans
    ((Nat.le_mul_of_pos_left _ (P.ramificationIdx_pos ℤ)).trans hle)

private theorem degree_lower (n : ℕ) : 2 ^ n ≤ Module.finrank ℚ (K n) := by
  let f := (K n).val.toRingHom.comp (algebraMap (𝓞 (K n)) (K n))
  have hinj : Function.Injective f :=
    (K n).val.injective.comp NumberField.RingOfIntegers.coe_injective
  let a (m : ℕ) : 𝓞 (K n) :=
    ⟨⟨x (min m n), (monotone_nat_of_le_succ tower_le (min_le_right m n))
      (IntermediateField.mem_adjoin_simple_self ℚ _)⟩,
      (isIntegral_algebraMap_iff (K n).val.injective).mp (x_integral _)⟩
  have hf (m : ℕ) (hm : m ≤ n) : f (a m) = x m := by
    change x (min m n) = x m
    rw [min_eq_left hm]
  apply degree_from_residue n a
  · apply hinj
    rw [hf 0 (Nat.zero_le n), map_one, x]
  · intro m hm
    apply hinj
    rw [map_sub, map_sub, map_pow, map_mul, map_one, map_zero,
      hf m (by omega), hf (m + 1) (by omega)]
    exact x_quad m

end OMA.A260481

open OMA.S_oeis_a260481 OMA.A260481

theorem OMA.solution : type_of% @OMA.S_oeis_a260481.main := by
  intro n _
  let : Algebra (K n) (K (n + 1)) := stepAlgebra n
  let : SMul (K n) (K (n + 1)) := Algebra.toSMul
  let : Module (K n) (K (n + 1)) := Algebra.toModule
  have : IsScalarTower ℚ (K n) (K (n + 1)) := IsScalarTower.of_algebraMap_eq' rfl
  have hdeg (m : ℕ) : Module.finrank ℚ (K m) = 2 ^ m :=
    le_antisymm (degree_upper m) (degree_lower m)
  have hmul := Module.finrank_mul_finrank ℚ (K n) (K (n + 1))
  rw [hdeg n, hdeg (n + 1), pow_succ] at hmul
  have hstep : Module.finrank (K n) (K (n + 1)) = 2 :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow,
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      (K n) (𝓞 (K n)) (K (n + 1)) (𝓞 (K (n + 1))), hstep]
  exact dvd_mul_left _ _
