import OMAStatements.S_mo_487738
import Mathlib
-- Credit: @pankajarm
-- Counterexample: f = (xy(x-y)(x-2iy), x^5+y^5); its local algebra admits no conjugate-linear
-- ring automorphism (the quartic xy(x-y)(x-2iy) is not projectively equivalent to its conjugate),
-- so it is not isomorphic to the local algebra of any germ with real equations.

open MvPowerSeries Complex

namespace OMA.X487738

open OMA.S_mo_487738

abbrev R2 := MvPowerSeries (Fin 2) ℂ

/-- the ideal of power series of order at least `k` -/
noncomputable def J (k : ℕ) : Ideal R2 where
  carrier := {r | ((k : ℕ∞)) ≤ r.order}
  add_mem' {r s} hr hs := le_trans (le_min hr hs) MvPowerSeries.min_order_le_add
  zero_mem' := by simp [MvPowerSeries.order_zero]
  smul_mem' c r hr := by
    show ((k : ℕ∞)) ≤ (c * r).order
    exact le_trans hr (le_trans le_add_self MvPowerSeries.le_order_mul)

lemma mem_J {k : ℕ} {r : R2} : r ∈ J k ↔ ∀ d : Fin 2 →₀ ℕ, d.degree < k → coeff d r = 0 := by
  constructor
  · intro h d hd
    apply MvPowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast hd) h
  · intro h
    exact MvPowerSeries.nat_le_order h

lemma J_mul {i j : ℕ} {r s : R2} (hr : r ∈ J i) (hs : s ∈ J j) : r * s ∈ J (i + j) := by
  show (((i + j : ℕ) : ℕ∞)) ≤ (r * s).order
  push_cast
  exact le_trans (add_le_add hr hs) MvPowerSeries.le_order_mul

lemma J_anti {i j : ℕ} (h : i ≤ j) : J j ≤ J i := by
  intro r hr
  show ((i : ℕ∞)) ≤ r.order
  exact le_trans (by exact_mod_cast h) (show ((j : ℕ∞)) ≤ r.order from hr)

lemma J_zero (r : R2) : r ∈ J 0 := by
  show ((0:ℕ) : ℕ∞) ≤ r.order
  simp

lemma J_pow {k : ℕ} {r : R2} (hr : r ∈ J 1) : r ^ k ∈ J k := by
  induction k with
  | zero => exact J_zero _
  | succ n ih =>
    rw [pow_succ]
    exact J_mul ih hr

lemma X_mem (i : Fin 2) : (X i : R2) ∈ J 1 := by
  rw [mem_J]
  intro d hd
  have : d.degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at this
  subst this
  rw [MvPowerSeries.coeff_X, if_neg]
  intro h
  have := congrArg (fun f => f i) h
  simp at this

lemma C_mul_mem {k : ℕ} (z : ℂ) {r : R2} (hr : r ∈ J k) : C z * r ∈ J k :=
  (J k).mul_mem_left _ hr

end OMA.X487738
namespace OMA.X487738

lemma cert_x {S : Type*} [CommRing S] (x y c : S) :
    2 * (c ^ 5 + 1) * x ^ 8 = (-c^4*x^4 - c^4*x^3*y - c^4*x^2*y^2 + c^4*x*y^3 + c^4*y^4 - c^3*x^4 - c^3*x^3*y + c^3*x^2*y^2 + c^3*x*y^3 + c^3*y^4 - c^2*x^4 + c^2*x^3*y + c^2*x^2*y^2 + c^2*x*y^3 + c^2*y^4 + c*x^4 + c*x^3*y + c*x^2*y^2 + c*x*y^3 + c*y^4 + x^4 + x^3*y + x^2*y^2 + x*y^3 - y^4) * (x * y * (x - y) * (x - c * y))
      + (2*c^5*x^3 - c^5*x*y^2 + c^4*x^2*y - c^4*x*y^2 + c^3*x^2*y - c^3*x*y^2 + c^2*x^2*y - c^2*x*y^2 - c*x^2*y + c*x*y^2 + 2*x^3 - x^2*y) * (x ^ 5 + y ^ 5) := by ring

lemma cert_y {S : Type*} [CommRing S] (x y c : S) :
    2 * (c ^ 5 + 1) * y ^ 8 = (-c^4*x^4 + c^4*x^3*y + c^4*x^2*y^2 + c^4*x*y^3 + c^4*y^4 + c^3*x^4 + c^3*x^3*y + c^3*x^2*y^2 + c^3*x*y^3 + c^3*y^4 + c^2*x^4 + c^2*x^3*y + c^2*x^2*y^2 + c^2*x*y^3 - c^2*y^4 + c*x^4 + c*x^3*y + c*x^2*y^2 - c*x*y^3 - c*y^4 + x^4 + x^3*y - x^2*y^2 - x*y^3 - y^4) * (x * y * (x - y) * (x - c * y))
      + (-c^5*x*y^2 + 2*c^5*y^3 + c^4*x^2*y - c^4*x*y^2 - c^3*x^2*y + c^3*x*y^2 - c^2*x^2*y + c^2*x*y^2 - c*x^2*y + c*x*y^2 - x^2*y + 2*y^3) * (x ^ 5 + y ^ 5) := by ring

open OMA.S_mo_487738

lemma decomp {k : ℕ} {s : R2} (hs : s ∈ J (k + 1)) :
    ∃ u w : R2, u ∈ J k ∧ w ∈ J k ∧ s = X 0 * u + X 1 * w := by
  classical
  let v : R2 := fun d => if d 0 = 0 then coeff d s else 0
  have hv : ∀ d, coeff d v = if d 0 = 0 then coeff d s else 0 := fun d => rfl
  have hs' := mem_J.mp hs
  have h1 : (X 0 : R2) ∣ s - v := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    rw [map_sub, hv, if_pos hm, sub_self]
  have h2 : (X 1 : R2) ∣ v := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    rw [hv]
    split_ifs with h0
    · have : m = 0 := by
        ext i; fin_cases i
        · exact h0
        · exact hm
      subst this
      exact hs' 0 (by simp)
    · rfl
  obtain ⟨u, hu⟩ := h1
  obtain ⟨w, hw⟩ := h2
  refine ⟨u, w, ?_, ?_, ?_⟩
  · rw [mem_J]
    intro d hd
    have := congrArg (coeff (Finsupp.single 0 1 + d)) hu
    rw [MvPowerSeries.X_def, coeff_add_monomial_mul, one_mul, map_sub, hv, if_neg] at this
    · rw [← this, hs' _ (by rw [map_add, Finsupp.degree_single]; omega), sub_zero]
    · simp
  · rw [mem_J]
    intro d hd
    have := congrArg (coeff (Finsupp.single 1 1 + d)) hw
    rw [MvPowerSeries.X_def, coeff_add_monomial_mul, one_mul, hv] at this
    rw [← this]
    split_ifs
    · exact hs' _ (by rw [map_add, Finsupp.degree_single]; omega)
    · rfl
  · rw [← hu, ← hw]; ring

lemma J15_le {K : Ideal R2} (hx : (X 0 : R2) ^ 8 ∈ K) (hy : (X 1 : R2) ^ 8 ∈ K) : J 15 ≤ K := by
  have key : ∀ j : ℕ, ∀ s ∈ J j, ∀ a b : ℕ, a + b + j = 15 → (X 0 : R2) ^ a * X 1 ^ b * s ∈ K := by
    intro j
    induction j with
    | zero =>
      intro s _ a b hab
      by_cases ha : 8 ≤ a
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
        rw [pow_add, mul_assoc, mul_assoc]
        exact K.mul_mem_right _ hx
      · have hb : 8 ≤ b := by omega
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
        have : (X 0 : R2) ^ a * X 1 ^ (8 + t) * s = X 1 ^ 8 * (X 0 ^ a * X 1 ^ t * s) := by ring
        rw [this]
        exact K.mul_mem_right _ hy
    | succ n ih =>
      intro s hs a b hab
      obtain ⟨u, w, hu, hw, rfl⟩ := decomp hs
      have e : (X 0 : R2) ^ a * X 1 ^ b * (X 0 * u + X 1 * w)
          = X 0 ^ (a + 1) * X 1 ^ b * u + X 0 ^ a * X 1 ^ (b + 1) * w := by ring
      rw [e]
      exact K.add_mem (ih u hu (a + 1) b (by omega)) (ih w hw a (b + 1) (by omega))
  intro s hs
  have := key 15 s hs 0 0 (by norm_num)
  simpa using this

noncomputable def fP : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 - MvPolynomial.X 1) *
      (MvPolynomial.X 0 - MvPolynomial.C (2 * I) * MvPolynomial.X 1),
    MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5]

noncomputable def ff : Fin 2 → R2 := fun i => ((fP i : MvPolynomial (Fin 2) ℂ) : R2)

lemma ff0 : ff 0 = X 0 * X 1 * (X 0 - X 1) * (X 0 - C (2 * I) * X 1) := by
  simp only [ff, fP, Matrix.cons_val_zero, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    map_mul, map_sub]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, MvPolynomial.coe_C]

lemma ff1 : ff 1 = X 0 ^ 5 + X 1 ^ 5 := by
  simp [ff, fP]

noncomputable abbrev II : Ideal R2 := Ideal.span (Set.range ff)

lemma ff_mem (i : Fin 2) : ff i ∈ II := Ideal.subset_span ⟨i, rfl⟩

lemma II_le_J4 : II ≤ J 4 := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · show ff 0 ∈ J 4
    rw [ff0]
    exact J_mul (J_mul (J_mul (X_mem 0) (X_mem 1)) (sub_mem (X_mem 0) (X_mem 1)))
      (sub_mem (X_mem 0) (C_mul_mem _ (X_mem 1)))
  · show ff 1 ∈ J 4
    rw [ff1]
    exact J_anti (by norm_num) (add_mem (J_pow (X_mem 0)) (J_pow (X_mem 1)))

lemma kappa_ne : (2 * ((2 * I) ^ 5 + 1) : ℂ) ≠ 0 := by
  have : (2 * I) ^ 5 = 32 * I := by
    have h : I ^ 5 = I := by rw [pow_succ, Complex.I_pow_four, one_mul]
    rw [mul_pow, h]; norm_num
  rw [this]
  intro h
  have := congrArg Complex.re h
  simp at this

lemma x8_mem : (X 0 : R2) ^ 8 ∈ II := by
  have h := cert_x (X 0 : R2) (X 1) (C (2 * I))
  have hC : (2 * ((C (2 * I) : R2) ^ 5 + 1)) = C (2 * ((2 * I) ^ 5 + 1)) := by
    symm; rw [map_mul, map_add, map_pow, map_one, map_ofNat]
  rw [hC, ← ff0, ← ff1] at h
  have hm : C (2 * ((2 * I) ^ 5 + 1)) * (X 0 : R2) ^ 8 ∈ II := by
    rw [h]; exact add_mem (II.mul_mem_left _ (ff_mem 0)) (II.mul_mem_left _ (ff_mem 1))
  have := II.mul_mem_left (C (2 * ((2 * I) ^ 5 + 1))⁻¹) hm
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ kappa_ne, map_one, one_mul] at this

lemma y8_mem : (X 1 : R2) ^ 8 ∈ II := by
  have h := cert_y (X 0 : R2) (X 1) (C (2 * I))
  have hC : (2 * ((C (2 * I) : R2) ^ 5 + 1)) = C (2 * ((2 * I) ^ 5 + 1)) := by
    symm; rw [map_mul, map_add, map_pow, map_one, map_ofNat]
  rw [hC, ← ff0, ← ff1] at h
  have hm : C (2 * ((2 * I) ^ 5 + 1)) * (X 1 : R2) ^ 8 ∈ II := by
    rw [h]; exact add_mem (II.mul_mem_left _ (ff_mem 0)) (II.mul_mem_left _ (ff_mem 1))
  have := II.mul_mem_left (C (2 * ((2 * I) ^ 5 + 1))⁻¹) hm
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ kappa_ne, map_one, one_mul] at this

lemma J15_le_II : J 15 ≤ II := J15_le x8_mem y8_mem

end OMA.X487738
namespace OMA.X487738

open OMA.S_mo_487738

lemma ff_conv (i : Fin 2) : IsConvergent (ff i) := by
  refine ⟨1, one_pos, ?_⟩
  apply summable_of_ne_finset_zero (s := (fP i).support)
  intro α hα
  simp only [ff, MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hα, norm_zero, zero_mul]

lemma ff_const (i : Fin 2) : constantCoeff (ff i) = 0 := by
  fin_cases i
  · show constantCoeff (ff 0) = 0
    rw [ff0]; simp
  · show constantCoeff (ff 1) = 0
    rw [ff1]; simp

lemma coeff_trunc_sub (r : R2) : r - ((MvPowerSeries.truncTotal 15 r : MvPolynomial (Fin 2) ℂ) : R2) ∈ J 15 := by
  rw [mem_J]
  intro d hd
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hd, sub_self]

lemma ff_finite : Module.Finite ℂ (LocalAlgebra ff) := by
  classical
  let S : Set (Fin 2 →₀ ℕ) := {d | d.degree < 15}
  have hS : S.Finite := Finsupp.finite_of_degree_lt 15
  let T : Set (LocalAlgebra ff) :=
    (fun d => Ideal.Quotient.mkₐ ℂ II (monomial d (1:ℂ))) '' S
  have hT : T.Finite := hS.image _
  refine ⟨⟨hT.toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  rintro z -
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h1 : Ideal.Quotient.mk II r = Ideal.Quotient.mkₐ ℂ II
      ((MvPowerSeries.truncTotal 15 r : MvPolynomial (Fin 2) ℂ) : R2) := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact J15_le_II (coeff_trunc_sub r)
  rw [h1]
  set p := MvPowerSeries.truncTotal 15 r
  have hp : ∀ d ∈ p.support, d.degree < 15 := by
    intro d hd
    by_contra hc
    rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hc)] at hd
    exact hd rfl
  rw [MvPolynomial.as_sum p, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, map_sum]
  refine Submodule.sum_mem _ (fun d hd => ?_)
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
  have : (monomial d (MvPolynomial.coeff d p) : R2) = MvPolynomial.coeff d p • monomial d (1:ℂ) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [this, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hp d hd, rfl⟩)

lemma ff_rank : 2 ≤ Module.finrank ℂ (LocalAlgebra ff) := by
  have := ff_finite
  have hli : LinearIndependent ℂ ![(1 : LocalAlgebra ff), Ideal.Quotient.mk II (X 0)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e : s • (1 : LocalAlgebra ff) + t • Ideal.Quotient.mk II (X 0)
        = Ideal.Quotient.mkₐ ℂ II (s • (1 : R2) + t • X 0) := by
      rw [map_add, map_smul, map_smul, map_one]
      rfl
    rw [e, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hst
    have hJ := mem_J.mp (II_le_J4 hst)
    have h0 := hJ 0 (by simp)
    have h1 := hJ (Finsupp.single 0 1) (by simp)
    simp [MvPowerSeries.coeff_one, MvPowerSeries.coeff_X] at h0 h1
    exact ⟨h0, h1⟩
  have := hli.fintype_card_le_finrank
  simpa using this

lemma ff_sing : IsSingularZeroDimICIS ff :=
  ⟨ff_conv, ff_const, ff_finite, ff_rank⟩

end OMA.X487738
namespace OMA.X487738

open OMA.S_mo_487738

lemma deg_fin2 (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

lemma deg2_cases (d : Fin 2 →₀ ℕ) (hd : d.degree < 2) :
    d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
  rw [deg_fin2] at hd
  have h0 : d 0 = 0 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 0 ∨ d 0 = 0 ∧ d 1 = 1 := by omega
  rcases h0 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; ext i; fin_cases i <;> simp [h0, h1]

lemma J1_iff {r : R2} : r ∈ J 1 ↔ constantCoeff r = 0 := by
  rw [mem_J]
  constructor
  · intro h
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h 0 (by simp)
  · intro h d hd
    have : d.degree = 0 := by omega
    rw [Finsupp.degree_eq_zero_iff] at this
    subst this
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h

lemma lin_mem (a b : ℂ) : C a * X 0 + C b * X 1 ∈ J 1 :=
  add_mem (C_mul_mem _ (X_mem 0)) (C_mul_mem _ (X_mem 1))

lemma lin_decomp {r : R2} (hr : r ∈ J 1) :
    r - (C (coeff (Finsupp.single 0 1) r) * X 0 + C (coeff (Finsupp.single 1 1) r) * X 1) ∈ J 2 := by
  classical
  rw [mem_J]
  intro d hd
  have h0 := (mem_J.mp hr)
  rcases deg2_cases d hd with rfl | rfl | rfl
  · rw [map_sub, h0 0 (by simp)]
    simp [MvPowerSeries.coeff_X]
  · simp [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]
  · simp [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]

lemma prod4 {A1 A2 A3 A4 B1 B2 B3 B4 : R2} (ha2 : A2 ∈ J 1) (ha3 : A3 ∈ J 1) (ha4 : A4 ∈ J 1)
    (hb1 : B1 ∈ J 1) (hb2 : B2 ∈ J 1) (hb3 : B3 ∈ J 1)
    (h1 : A1 - B1 ∈ J 2) (h2 : A2 - B2 ∈ J 2) (h3 : A3 - B3 ∈ J 2) (h4 : A4 - B4 ∈ J 2) :
    A1 * A2 * A3 * A4 - B1 * B2 * B3 * B4 ∈ J 5 := by
  have e : A1 * A2 * A3 * A4 - B1 * B2 * B3 * B4 = (A1 - B1) * A2 * A3 * A4 + B1 * (A2 - B2) * A3 * A4
      + B1 * B2 * (A3 - B3) * A4 + B1 * B2 * B3 * (A4 - B4) := by ring
  rw [e]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact J_mul (J_mul (J_mul h1 ha2) ha3) ha4
  · exact J_mul (J_mul (J_mul hb1 h2) ha3) ha4
  · exact J_mul (J_mul (J_mul hb1 hb2) h3) ha4
  · exact J_mul (J_mul (J_mul hb1 hb2) hb3) h4

noncomputable def mono (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

lemma mono_deg (i j : ℕ) : (mono i j).degree = i + j := by
  rw [deg_fin2]; simp [mono]

lemma mono_eq_iff (i j i' j' : ℕ) : mono i j = mono i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp [mono] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma coeff_CXX (k : ℂ) (i j i' j' : ℕ) :
    coeff (mono i' j') (C k * (X 0 : R2) ^ i * X 1 ^ j) = if i' = i ∧ j' = j then k else 0 := by
  classical
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, mul_assoc, MvPowerSeries.monomial_mul_monomial,
    one_mul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
  have : (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) = mono i j := rfl
  rw [this]
  by_cases h : i' = i ∧ j' = j
  · rw [if_pos ((mono_eq_iff _ _ _ _).mpr h), if_pos h, mul_one]
  · rw [if_neg (fun h' => h ((mono_eq_iff _ _ _ _).mp h')), if_neg h, mul_zero]

end OMA.X487738
namespace OMA.X487738

open OMA.S_mo_487738

lemma quart_coeffs (k0 k1 k2 k3 k4 : ℂ)
    (hQ : C k0 * (X 0 : R2) ^ 4 * X 1 ^ 0 + C k1 * (X 0 : R2) ^ 3 * X 1 ^ 1 + C k2 * (X 0 : R2) ^ 2 * X 1 ^ 2
      + C k3 * (X 0 : R2) ^ 1 * X 1 ^ 3 + C k4 * (X 0 : R2) ^ 0 * X 1 ^ 4 ∈ J 5) :
    k0 = 0 ∧ k1 = 0 ∧ k2 = 0 ∧ k3 = 0 ∧ k4 = 0 := by
  have h := mem_J.mp hQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h (mono 4 0) (by rw [mono_deg]; norm_num)
    simp only [map_add, coeff_CXX] at this
    norm_num at this
    exact this
  · have := h (mono 3 1) (by rw [mono_deg]; norm_num)
    simp only [map_add, coeff_CXX] at this
    norm_num at this
    exact this
  · have := h (mono 2 2) (by rw [mono_deg]; norm_num)
    simp only [map_add, coeff_CXX] at this
    norm_num at this
    exact this
  · have := h (mono 1 3) (by rw [mono_deg]; norm_num)
    simp only [map_add, coeff_CXX] at this
    norm_num at this
    exact this
  · have := h (mono 0 4) (by rw [mono_deg]; norm_num)
    simp only [map_add, coeff_CXX] at this
    norm_num at this
    exact this

lemma Q_expand (a b c d u w v : ℂ) :
    ((C a * X 0 + C b * X 1) * (C c * X 0 + C d * X 1) * ((C a * X 0 + C b * X 1) - (C c * X 0 + C d * X 1)) * ((C a * X 0 + C b * X 1) - C w * (C c * X 0 + C d * X 1)) - C u * (X 0 * X 1 * (X 0 - X 1) * (X 0 - C v * X 1)) : R2) =
    C (a^3*c - a^2*c^2*w - a^2*c^2 + a*c^3*w) * (X 0 : R2) ^ 4 * X 1 ^ 0 + C (a^3*d + 3*a^2*b*c - 2*a^2*c*d*w - 2*a^2*c*d - 2*a*b*c^2*w - 2*a*b*c^2 + 3*a*c^2*d*w + b*c^3*w - u) * (X 0 : R2) ^ 3 * X 1 ^ 1 + C (3*a^2*b*d - a^2*d^2*w - a^2*d^2 + 3*a*b^2*c - 4*a*b*c*d*w - 4*a*b*c*d + 3*a*c*d^2*w - b^2*c^2*w - b^2*c^2 + 3*b*c^2*d*w + u*v + u) * (X 0 : R2) ^ 2 * X 1 ^ 2 + C (3*a*b^2*d - 2*a*b*d^2*w - 2*a*b*d^2 + a*d^3*w + b^3*c - 2*b^2*c*d*w - 2*b^2*c*d + 3*b*c*d^2*w - u*v) * (X 0 : R2) ^ 1 * X 1 ^ 3 + C (b^3*d - b^2*d^2*w - b^2*d^2 + b*d^3*w) * (X 0 : R2) ^ 0 * X 1 ^ 4 := by
  simp only [map_add, map_mul, map_sub, map_pow, map_neg, map_ofNat]
  ring

lemma Q_coeffs (a b c d u w v : ℂ) (hQ : ((C a * X 0 + C b * X 1) * (C c * X 0 + C d * X 1) * ((C a * X 0 + C b * X 1) - (C c * X 0 + C d * X 1)) * ((C a * X 0 + C b * X 1) - C w * (C c * X 0 + C d * X 1)) - C u * (X 0 * X 1 * (X 0 - X 1) * (X 0 - C v * X 1)) : R2) ∈ J 5) :
    (a^3*c - a^2*c^2*w - a^2*c^2 + a*c^3*w) = 0 ∧ (a^3*d + 3*a^2*b*c - 2*a^2*c*d*w - 2*a^2*c*d - 2*a*b*c^2*w - 2*a*b*c^2 + 3*a*c^2*d*w + b*c^3*w - u) = 0 ∧ (3*a^2*b*d - a^2*d^2*w - a^2*d^2 + 3*a*b^2*c - 4*a*b*c*d*w - 4*a*b*c*d + 3*a*c*d^2*w - b^2*c^2*w - b^2*c^2 + 3*b*c^2*d*w + u*v + u) = 0 ∧ (3*a*b^2*d - 2*a*b*d^2*w - 2*a*b*d^2 + a*d^3*w + b^3*c - 2*b^2*c*d*w - 2*b^2*c*d + 3*b*c*d^2*w - u*v) = 0 ∧ (b^3*d - b^2*d^2*w - b^2*d^2 + b*d^3*w) = 0 := by
  rw [Q_expand] at hQ
  exact quart_coeffs _ _ _ _ _ hQ

lemma final_alg (a b c d u w v : ℂ) (hdet : a * d - b * c ≠ 0)
    (hk : (a^3*c - a^2*c^2*w - a^2*c^2 + a*c^3*w) = 0 ∧ (a^3*d + 3*a^2*b*c - 2*a^2*c*d*w - 2*a^2*c*d - 2*a*b*c^2*w - 2*a*b*c^2 + 3*a*c^2*d*w + b*c^3*w - u) = 0 ∧ (3*a^2*b*d - a^2*d^2*w - a^2*d^2 + 3*a*b^2*c - 4*a*b*c*d*w - 4*a*b*c*d + 3*a*c*d^2*w - b^2*c^2*w - b^2*c^2 + 3*b*c^2*d*w + u*v + u) = 0 ∧ (3*a*b^2*d - 2*a*b*d^2*w - 2*a*b*d^2 + a*d^3*w + b^3*c - 2*b^2*c*d*w - 2*b^2*c*d + 3*b*c*d^2*w - u*v) = 0 ∧ (b^3*d - b^2*d^2*w - b^2*d^2 + b*d^3*w) = 0)
    (hw : w = -(2 * I)) (hv : v = 2 * I) : False := by
  obtain ⟨k0, k1, k2, k3, k4⟩ := hk
  have h1 : a * c * (a - c) * (a - w * c) = 0 := by linear_combination k0
  have h2 : b * d * (b - d) * (b - w * d) = 0 := by linear_combination k4
  have h3 : (a + b) * (c + d) * ((a + b) - (c + d)) * ((a + b) - w * (c + d)) = 0 := by
    linear_combination k0 + k1 + k2 + k3 + k4
  have h4 : (v * a + b) * (v * c + d) * ((v * a + b) - (v * c + d)) * ((v * a + b) - w * (v * c + d)) = 0 := by
    linear_combination v ^ 4 * k0 + v ^ 3 * k1 + v ^ 2 * k2 + v * k3 + k4
  have hI : I * I = -1 := I_mul_I
  subst hw hv
  simp only [mul_eq_zero] at h1 h2 h3 h4
  rcases h1 with ((h1 | h1) | h1) | h1 <;> rcases h2 with ((h2 | h2) | h2) | h2 <;>
  rcases h3 with ((h3 | h3) | h3) | h3 <;> rcases h4 with ((h4 | h4) | h4) | h4 <;>
  grind

end OMA.X487738
namespace OMA.X487738

open OMA.S_mo_487738

lemma no_semilinear (σ : LocalAlgebra ff →+* LocalAlgebra ff)
    (hσ : ∀ z : ℂ, σ (algebraMap ℂ (LocalAlgebra ff) z) =
      algebraMap ℂ (LocalAlgebra ff) (starRingEnd ℂ z))
    (hs : Function.Surjective σ) : False := by
  have hC : ∀ z : ℂ, σ (Ideal.Quotient.mk II (C z)) = Ideal.Quotient.mk II (C (starRingEnd ℂ z)) :=
    fun z => hσ z
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (σ (Ideal.Quotient.mk II (X 0)))
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (σ (Ideal.Quotient.mk II (X 1)))
  have hJ1 : ∀ {r t : R2}, Ideal.Quotient.mk II r = σ (Ideal.Quotient.mk II t) → t ^ 8 ∈ II →
      r ∈ J 1 := by
    intro r t hrt ht
    have h1 : Ideal.Quotient.mk II (r ^ 8) = 0 := by
      rw [map_pow, hrt, ← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    have h2 := (mem_J.mp (II_le_J4 h1)) 0 (by simp)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow] at h2
    exact J1_iff.mpr (pow_eq_zero_iff (by norm_num) |>.mp h2)
  have hpJ : p ∈ J 1 := hJ1 hp x8_mem
  have hqJ : q ∈ J 1 := hJ1 hq y8_mem
  set a := coeff (Finsupp.single 0 1) p with ha
  set b := coeff (Finsupp.single 1 1) p with hb
  set c := coeff (Finsupp.single 0 1) q with hc
  set d := coeff (Finsupp.single 1 1) q with hd
  have hpl := lin_decomp hpJ
  have hql := lin_decomp hqJ
  set w := starRingEnd ℂ (2 * I) with hw
  -- the image of the first equation
  have hP : p * q * (p - q) * (p - C w * q) ∈ II := by
    have h0 : σ (Ideal.Quotient.mk II (ff 0)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (ff_mem 0), map_zero]
    have e : Ideal.Quotient.mk II (p * q * (p - q) * (p - C w * q)) =
        σ (Ideal.Quotient.mk II (ff 0)) := by
      have hCw : σ (Ideal.Quotient.mk II (C (2 * I))) = Ideal.Quotient.mk II (C w) := hC _
      rw [ff0]
      generalize (C (2 * I) : R2) = Z at hCw ⊢
      simp only [map_mul, map_sub, hp, hq, hCw]
    rw [← Ideal.Quotient.eq_zero_iff_mem, e, h0]
  have hPP1 : p * q * (p - q) * (p - C w * q) -
      (C a * X 0 + C b * X 1) * (C c * X 0 + C d * X 1) *
        ((C a * X 0 + C b * X 1) - (C c * X 0 + C d * X 1)) *
        ((C a * X 0 + C b * X 1) - C w * (C c * X 0 + C d * X 1)) ∈ J 5 := by
    apply prod4 hqJ (sub_mem hpJ hqJ) (sub_mem hpJ (C_mul_mem _ hqJ)) (lin_mem a b) (lin_mem c d)
      (sub_mem (lin_mem a b) (lin_mem c d)) hpl hql
    · have e : p - q - ((C a * X 0 + C b * X 1) - (C c * X 0 + C d * X 1)) =
          (p - (C a * X 0 + C b * X 1)) - (q - (C c * X 0 + C d * X 1)) := by ring
      rw [e]; exact sub_mem hpl hql
    · have e : p - C w * q - ((C a * X 0 + C b * X 1) - C w * (C c * X 0 + C d * X 1)) =
          (p - (C a * X 0 + C b * X 1)) - C w * (q - (C c * X 0 + C d * X 1)) := by ring
      rw [e]; exact sub_mem hpl (C_mul_mem _ hql)
  obtain ⟨cc, hcc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hP
  rw [Fin.sum_univ_two] at hcc
  set u0 := constantCoeff (cc 0) with hu0
  have hff1 : ff 1 ∈ J 5 := by
    rw [ff1]; exact add_mem (J_pow (X_mem 0)) (J_pow (X_mem 1))
  have hff0 : ff 0 ∈ J 4 := II_le_J4 (ff_mem 0)
  have hPu : p * q * (p - q) * (p - C w * q) - C u0 * ff 0 ∈ J 5 := by
    rw [← hcc]
    have e : cc 0 * ff 0 + cc 1 * ff 1 - C u0 * ff 0 = (cc 0 - C u0) * ff 0 + cc 1 * ff 1 := by ring
    rw [e]
    refine add_mem ?_ ((J 5).mul_mem_left _ hff1)
    have h1 : cc 0 - C u0 ∈ J 1 := J1_iff.mpr (by rw [map_sub, MvPowerSeries.constantCoeff_C, hu0, sub_self])
    exact J_mul h1 hff0
  have hQ : (C a * X 0 + C b * X 1) * (C c * X 0 + C d * X 1) *
        ((C a * X 0 + C b * X 1) - (C c * X 0 + C d * X 1)) *
        ((C a * X 0 + C b * X 1) - C w * (C c * X 0 + C d * X 1)) - C u0 * ff 0 ∈ J 5 := by
    have := sub_mem hPu hPP1
    convert this using 1
    ring
  rw [ff0] at hQ
  have hk := Q_coeffs a b c d u0 w (2 * I) hQ
  -- invertibility of the linear part
  have hσJ1 : ∀ y ∈ J 1, ∃ s ∈ J 1, σ (Ideal.Quotient.mk II y) = Ideal.Quotient.mk II s := by
    intro y hy
    obtain ⟨u, v, -, -, rfl⟩ := decomp (k := 0) hy
    obtain ⟨t1, ht1⟩ := Ideal.Quotient.mk_surjective (σ (Ideal.Quotient.mk II u))
    obtain ⟨t2, ht2⟩ := Ideal.Quotient.mk_surjective (σ (Ideal.Quotient.mk II v))
    refine ⟨p * t1 + q * t2, add_mem ((J 1).mul_mem_right _ hpJ) ((J 1).mul_mem_right _ hqJ), ?_⟩
    simp only [map_add, map_mul, hp, hq, ht1, ht2]
  have hσJ2 : ∀ y ∈ J 2, ∃ s ∈ J 2, σ (Ideal.Quotient.mk II y) = Ideal.Quotient.mk II s := by
    intro y hy
    obtain ⟨u, v, hu, hv, rfl⟩ := decomp (k := 1) hy
    obtain ⟨s1, hs1, e1⟩ := hσJ1 u hu
    obtain ⟨s2, hs2, e2⟩ := hσJ1 v hv
    refine ⟨p * s1 + q * s2, add_mem (J_mul hpJ hs1) (J_mul hqJ hs2), ?_⟩
    simp only [map_add, map_mul, hp, hq, e1, e2]
  have key : ∀ t target : R2, σ (Ideal.Quotient.mk II t) = Ideal.Quotient.mk II target →
      ∃ e f : ℂ, coeff (Finsupp.single 0 1) target = e * a + f * c ∧
        coeff (Finsupp.single 1 1) target = e * b + f * d := by
    intro t target ht
    set r0 := constantCoeff t with hr0
    have ht1 : t - C r0 ∈ J 1 := J1_iff.mpr (by rw [map_sub, MvPowerSeries.constantCoeff_C, hr0, sub_self])
    have ht2 := lin_decomp ht1
    set e := coeff (Finsupp.single 0 1) (t - C r0)
    set f := coeff (Finsupp.single 1 1) (t - C r0)
    obtain ⟨s, hs, hse⟩ := hσJ2 _ ht2
    have et : t = C r0 + C e * X 0 + C f * X 1 + ((t - C r0) - (C e * X 0 + C f * X 1)) := by ring
    generalize ((t - C r0) - (C e * X 0 + C f * X 1)) = y at et hse
    have hσt : σ (Ideal.Quotient.mk II t) = Ideal.Quotient.mk II
        (C (starRingEnd ℂ r0) + C (starRingEnd ℂ e) * p + C (starRingEnd ℂ f) * q + s) := by
      rw [et]; simp only [map_add, map_mul, hC, hse, hp, hq]
    rw [ht, Ideal.Quotient.eq] at hσt
    have hJ := mem_J.mp (J_anti (i := 2) (j := 4) (by norm_num) (II_le_J4 hσt))
    have hsJ := mem_J.mp hs
    refine ⟨starRingEnd ℂ e, starRingEnd ℂ f, ?_, ?_⟩
    · have h1 := hJ (Finsupp.single 0 1) (by simp)
      have h2 := hsJ (Finsupp.single 0 1) (by simp)
      simp only [map_sub, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C, h2] at h1
      rw [if_neg (by simp)] at h1
      linear_combination h1
    · have h1 := hJ (Finsupp.single 1 1) (by simp)
      have h2 := hsJ (Finsupp.single 1 1) (by simp)
      simp only [map_sub, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C, h2] at h1
      rw [if_neg (by simp)] at h1
      linear_combination h1
  obtain ⟨z1, hz1⟩ := hs (Ideal.Quotient.mk II (X 0))
  obtain ⟨t1, rfl⟩ := Ideal.Quotient.mk_surjective z1
  obtain ⟨z2, hz2⟩ := hs (Ideal.Quotient.mk II (X 1))
  obtain ⟨t2, rfl⟩ := Ideal.Quotient.mk_surjective z2
  obtain ⟨e1, f1, h11, h12⟩ := key t1 (X 0) hz1
  obtain ⟨e2, f2, h21, h22⟩ := key t2 (X 1) hz2
  simp [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff] at h11 h12 h21 h22
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    have : (e1 * f2 - f1 * e2) * (a * d - b * c) = 1 := by
      linear_combination -(e2 * b + f2 * d) * h11 - h22 + (e2 * a + f2 * c) * h12
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  exact final_alg a b c d u0 w (2 * I) hdet hk (by rw [hw, map_mul, Complex.conj_I, map_ofNat]; ring) rfl

end OMA.X487738
namespace OMA.X487738

open OMA.S_mo_487738

lemma conj_complexify {m : ℕ} (P : MvPowerSeries (Fin m) ℝ) :
    MvPowerSeries.map (starRingEnd ℂ) (complexify P) = complexify P := by
  ext d
  simp [complexify, MvPowerSeries.coeff_map]

lemma exists_semilinear {m : ℕ} (g : Fin m → MvPowerSeries (Fin m) ℝ)
    (e : LocalAlgebra ff ≃ₐ[ℂ] LocalAlgebra fun i => complexify (g i)) :
    ∃ σ : LocalAlgebra ff →+* LocalAlgebra ff,
      (∀ z : ℂ, σ (algebraMap ℂ (LocalAlgebra ff) z) =
        algebraMap ℂ (LocalAlgebra ff) (starRingEnd ℂ z)) ∧ Function.Surjective σ := by
  set K : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range fun i => complexify (g i)) with hKdef
  let cm : MvPowerSeries (Fin m) ℂ →+* MvPowerSeries (Fin m) ℂ := MvPowerSeries.map (starRingEnd ℂ)
  have hK : K ≤ K.comap cm := by
    rw [hKdef, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    show cm (complexify (g i)) ∈ K
    rw [show cm (complexify (g i)) = complexify (g i) from conj_complexify _]
    exact Ideal.subset_span ⟨i, rfl⟩
  let τ : (MvPowerSeries (Fin m) ℂ ⧸ K) →+* (MvPowerSeries (Fin m) ℂ ⧸ K) := Ideal.quotientMap K cm hK
  have hτ : ∀ x, τ (Ideal.Quotient.mk K x) = Ideal.Quotient.mk K (cm x) := fun x => Ideal.quotientMap_mk
  have hcc : ∀ x, cm (cm x) = x := by
    intro x; ext d; simp [cm, MvPowerSeries.coeff_map]
  have hττ : ∀ y, τ (τ y) = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hτ, hτ, hcc]
  have hτa : ∀ z : ℂ, τ (algebraMap ℂ (MvPowerSeries (Fin m) ℂ ⧸ K) z) =
      algebraMap ℂ (MvPowerSeries (Fin m) ℂ ⧸ K) (starRingEnd ℂ z) := by
    intro z
    show τ (Ideal.Quotient.mk K (C z)) = Ideal.Quotient.mk K (C (starRingEnd ℂ z))
    rw [hτ]
    simp [cm, MvPowerSeries.map_C]
  refine ⟨(e.symm : (MvPowerSeries (Fin m) ℂ ⧸ K) →+* LocalAlgebra ff).comp
    (τ.comp (e : LocalAlgebra ff →+* (MvPowerSeries (Fin m) ℂ ⧸ K))), ?_, ?_⟩
  · intro z
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
    rw [AlgEquiv.commutes, hτa, AlgEquiv.commutes]
  · intro y
    refine ⟨e.symm (τ (e y)), ?_⟩
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, AlgEquiv.apply_symm_apply,
      hττ, AlgEquiv.symm_apply_apply]

theorem refuted : ¬ (type_of% @OMA.S_mo_487738.main) := by
  intro h
  obtain ⟨m, g, -, -, ⟨e⟩, -⟩ := h 2 ff ff_sing
  obtain ⟨σ, hσ, hs⟩ := exists_semilinear g e
  exact no_semilinear σ hσ hs

end OMA.X487738

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487738.main) := OMA.X487738.refuted
