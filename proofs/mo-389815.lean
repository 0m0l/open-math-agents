import OMAStatements.S_mo_389815

/-!
# Proof of `OMA.S_mo_389815.main`

We prove Sheffer's classification of A-type 0 orthogonal polynomials:
1. Formal logarithmic differentiation of `F(t, x) = A(t) exp(x H(t))` gives
   `X * F = α(t) F'(t) - β(t) F` with `α = (H')⁻¹` and `β = A' / (A H')`.
2. Extracting coefficients yields monicity (`natDegree P_n = n`, `P_0 = 1`) and expands
   `X * P_n` in the polynomial basis `(P_m)_{m ≤ n+1}`.
3. Linear independence of `(P_m)` shows that a three-term recurrence holds iff `α` has degree
   `≤ 2` and `β` has degree `≤ 1`, equivalently `ShefferODE A H d f g h` with `(d, f, g, h)`
   determined explicitly by `(a₁, a₂, h₂, h₃)`.
4. Over `ℝ`, differentiating the five closed-form expressions for `(H, A)` and applying
   connected-open-interval constancy (`IsOpen.is_const_of_deriv_eq_zero`) yields existence and
   uniqueness across all five Sheffer families.
-/

namespace OMA.P_mo_389815

open OMA.S_mo_389815 PowerSeries Polynomial

section PowerSeriesPart

lemma constantCoeff_map' (f : ℝ →+* Polynomial ℝ) (φ : PowerSeries ℝ) :
    PowerSeries.constantCoeff (PowerSeries.map f φ) = f (PowerSeries.constantCoeff φ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]

private def addEmb (k : ℕ) : ℕ ↪ ℕ :=
  ⟨fun j => j + k, fun _ _ h => Nat.add_right_cancel h⟩

private lemma addEmb_apply (k j : ℕ) : addEmb k j = j + k := rfl

lemma coeff_mul_zero (p q : PowerSeries ℝ) :
    PowerSeries.coeff 0 (p * q) = PowerSeries.coeff 0 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]

lemma coeff_mul_one (p q : PowerSeries ℝ) :
    PowerSeries.coeff 1 (p * q) =
      PowerSeries.coeff 0 p * PowerSeries.coeff 1 q +
      PowerSeries.coeff 1 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i p * PowerSeries.coeff j q) 1]
  simp [Finset.sum_range_succ]

lemma coeff_mul_two (p q : PowerSeries ℝ) :
    PowerSeries.coeff 2 (p * q) =
      PowerSeries.coeff 0 p * PowerSeries.coeff 2 q +
      PowerSeries.coeff 1 p * PowerSeries.coeff 1 q +
      PowerSeries.coeff 2 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i p * PowerSeries.coeff j q) 2]
  simp [Finset.sum_range_succ]

lemma deriv_mul' {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.derivative R (f * g) =
      f * PowerSeries.derivative R g + g * PowerSeries.derivative R f := by
  ext n
  rw [map_add, PowerSeries.coeff_derivative]
  simp only [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j (PowerSeries.derivative R g)) n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i g * PowerSeries.coeff j (PowerSeries.derivative R f)) n]
  simp only [PowerSeries.coeff_derivative]
  have hflip : ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k g * (PowerSeries.coeff (n - k + 1) f * (((n - k : ℕ) : R) + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - k) g * ((k : R) + 1) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro k hk; rw [Finset.mem_range] at hk; exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hsub : n - (n - k) = k := by omega
      rw [hsub]; ring
  rw [hflip]
  rw [Finset.sum_range_succ (fun k => PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) (n + 1)]
  rw [Finset.sum_range_succ' (fun k => PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) n]
  rw [Finset.sum_range_succ' (fun x => PowerSeries.coeff x f *
    (PowerSeries.coeff (n - x + 1) g * (((n - x : ℕ) : R) + 1))) n]
  rw [Finset.sum_range_succ (fun k =>
    PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - k) g * ((k : R) + 1)) n]
  simp only [Nat.sub_zero, Nat.sub_self, add_mul, Finset.sum_mul]
  have hmatch : ∑ x ∈ Finset.range n,
      PowerSeries.coeff (x + 1) f * PowerSeries.coeff (n + 1 - (x + 1)) g * ((n : R) + 1) =
      ∑ x ∈ Finset.range n,
        (PowerSeries.coeff (x + 1) f *
          (PowerSeries.coeff (n - (x + 1) + 1) g * (((n - (x + 1) : ℕ) : R) + 1)) +
         PowerSeries.coeff (x + 1) f * PowerSeries.coeff (n - x) g * ((x : R) + 1)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have h1 : n + 1 - (x + 1) = n - x := by omega
    have h2 : n - (x + 1) + 1 = n - x := by omega
    have hcast : ((n - (x + 1) : ℕ) : R) + 1 + ((x : R) + 1) = (n : R) + 1 := by
      have : ((n - (x + 1) : ℕ) : R) = (n : R) - ((x : R) + 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add_one]
      rw [this]; ring
    rw [h1, h2]
    calc
      PowerSeries.coeff (x + 1) f * PowerSeries.coeff (n - x) g * ((n : R) + 1)
          = PowerSeries.coeff (x + 1) f * PowerSeries.coeff (n - x) g *
              (((n - (x + 1) : ℕ) : R) + 1 + ((x : R) + 1)) := by rw [hcast]
      _ = _ := by ring
  calc
    (∑ k ∈ Finset.range n,
        PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n + 1 - (k + 1)) g * ((n : R) + 1)) +
      PowerSeries.coeff 0 f * PowerSeries.coeff (n + 1) g * ((n : R) + 1) +
      PowerSeries.coeff (n + 1) f * PowerSeries.coeff 0 g * ((n : R) + 1)
        = (∑ x ∈ Finset.range n,
            (PowerSeries.coeff (x + 1) f *
              (PowerSeries.coeff (n - (x + 1) + 1) g * (((n - (x + 1) : ℕ) : R) + 1)) +
             PowerSeries.coeff (x + 1) f * PowerSeries.coeff (n - x) g * ((x : R) + 1))) +
          (PowerSeries.coeff 0 f * (PowerSeries.coeff (n + 1) g * ((n : R) + 1)) +
           PowerSeries.coeff (n + 1) f * PowerSeries.coeff 0 g * ((n : R) + 1)) := by
        rw [hmatch]; ring
    _ = _ := by
        rw [Finset.sum_add_distrib]; abel

lemma coeff_mul_range {R : Type*} [CommSemiring R] (n : ℕ) (φ ψ : R⟦X⟧) :
    PowerSeries.coeff n (φ * ψ) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k φ * PowerSeries.coeff (n - k) ψ := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i φ * PowerSeries.coeff j ψ) n

lemma hasSubst_X_mul_map_H {H : PowerSeries ℝ} (hH0 : PowerSeries.constantCoeff H = 0) :
    PowerSeries.HasSubst (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  simp [map_mul, constantCoeff_map', hH0]

lemma derivative_map_C (φ : PowerSeries ℝ) :
    PowerSeries.derivative (Polynomial ℝ) (PowerSeries.map Polynomial.C φ) =
      PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ φ) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

lemma coeff_shefferSeries_zero {A H : PowerSeries ℝ}
    (hA : PowerSeries.constantCoeff A = 1) (hH0 : PowerSeries.constantCoeff H = 0) :
    PowerSeries.coeff 0 (shefferSeries A H) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, shefferSeries, map_mul,
    constantCoeff_map', hA, map_one, one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_subst' (hasSubst_X_mul_map_H hH0)]
  have hconst_g : PowerSeries.constantCoeff
      (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) = 0 := by
    simp [map_mul, constantCoeff_map', hH0]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_exp]
  · intro d hd
    have hcd : PowerSeries.coeff 0 ((PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) ^ d) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hconst_g, zero_pow hd]
    simp [hcd]

lemma derivative_shefferSeries (A H : PowerSeries ℝ) (hH0 : PowerSeries.constantCoeff H = 0) :
    PowerSeries.derivative (Polynomial ℝ) (shefferSeries A H) =
      (PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) +
        PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C A *
          PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H)) *
      (PowerSeries.exp (Polynomial ℝ)).subst
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) := by
  have hg : PowerSeries.HasSubst (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) :=
    hasSubst_X_mul_map_H hH0
  have hd_g : PowerSeries.derivative (Polynomial ℝ)
      (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) =
      PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H) := by
    rw [deriv_mul', PowerSeries.derivative_C, mul_zero, add_zero, derivative_map_C]
  have hd_exp : PowerSeries.derivative (Polynomial ℝ)
      ((PowerSeries.exp (Polynomial ℝ)).subst
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)) =
      (PowerSeries.exp (Polynomial ℝ)).subst
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) *
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H)) := by
    rw [PowerSeries.derivative_subst hg, PowerSeries.derivative_exp, hd_g]
  unfold shefferSeries
  rw [deriv_mul', derivative_map_C, hd_exp]
  ring

lemma poly_linear_independent (P : ℕ → Polynomial ℝ)
    (hdeg : ∀ m, (P m).natDegree = m ∧ P m ≠ 0) :
    ∀ N (r : ℕ → ℝ), (∑ m ∈ Finset.range N, Polynomial.C (r m) * P m = 0) →
      ∀ m < N, r m = 0 := by
  intro N
  induction N with
  | zero => intro r _ m hm; exact absurd hm (Nat.not_lt_zero m)
  | succ N ih =>
    intro r hsum m hm
    rw [Finset.sum_range_succ] at hsum
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff N) hsum
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_C_mul] at hcoeff
    have hlow : (∑ k ∈ Finset.range N, Polynomial.C (r k) * P k).coeff N = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hdeg k).1]; exact hk),
        mul_zero]
    rw [hlow, zero_add] at hcoeff
    have hlc : (P N).coeff N ≠ 0 := by
      have hne0 := Polynomial.leadingCoeff_ne_zero.mpr (hdeg N).2
      rwa [Polynomial.leadingCoeff, (hdeg N).1] at hne0
    have hrN : r N = 0 := (mul_eq_zero.mp hcoeff).resolve_right hlc
    rw [hrN, map_zero, zero_mul, add_zero] at hsum
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
    · exact ih r hsum m hm'
    · exact hrN

lemma sheffer_rec_identity {A H : PowerSeries ℝ}
    (hA : PowerSeries.constantCoeff A = 1)
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hH1 : PowerSeries.coeff 1 H = 1) :
    ∃ α β : PowerSeries ℝ,
      PowerSeries.constantCoeff α = 1 ∧
      α * PowerSeries.derivative ℝ H = 1 ∧
      β * A * PowerSeries.derivative ℝ H = PowerSeries.derivative ℝ A ∧
      ∀ n : ℕ,
        Polynomial.X * shefferPoly A H n =
          shefferPoly A H (n + 1) +
          Polynomial.C ((n : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β) *
            shefferPoly A H n +
          ∑ j ∈ Finset.Icc 1 n,
            Polynomial.C (((Nat.factorial n : ℝ) / (Nat.factorial (n - j) : ℝ)) *
              (((n - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
              shefferPoly A H (n - j) := by
  have hH'_unit : IsUnit (PowerSeries.derivative ℝ H) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_derivative]
    simp [hH1]
  have hA_unit : IsUnit A := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hA]; exact isUnit_one)
  let α : PowerSeries ℝ := (hH'_unit.unit⁻¹ : (PowerSeries ℝ)ˣ)
  let β : PowerSeries ℝ := PowerSeries.derivative ℝ A * (hA_unit.unit⁻¹ : (PowerSeries ℝ)ˣ) * α
  have hA_inv : ((hA_unit.unit⁻¹ : (PowerSeries ℝ)ˣ) : PowerSeries ℝ) * A = 1 :=
    (congrArg (((hA_unit.unit⁻¹ : (PowerSeries ℝ)ˣ) : PowerSeries ℝ) * ·)
      hA_unit.unit_spec).symm.trans (Units.inv_mul hA_unit.unit)
  have hαH' : α * PowerSeries.derivative ℝ H = 1 :=
    (congrArg (α * ·) hH'_unit.unit_spec).symm.trans (Units.inv_mul hH'_unit.unit)
  have hα0 : PowerSeries.constantCoeff α = 1 := by
    have hc := congrArg PowerSeries.constantCoeff hαH'
    have hch : PowerSeries.constantCoeff (PowerSeries.derivative ℝ H) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative]
      simp [hH1]
    rw [map_mul, hch, mul_one, map_one] at hc
    exact hc
  have hβAH' : β * A * PowerSeries.derivative ℝ H = PowerSeries.derivative ℝ A := by
    calc
      β * A * PowerSeries.derivative ℝ H
          = PowerSeries.derivative ℝ A * ((hA_unit.unit⁻¹ : (PowerSeries ℝ)ˣ) * A) *
              (α * PowerSeries.derivative ℝ H) := by ring
      _ = PowerSeries.derivative ℝ A * 1 * 1 := by
            rw [hA_inv, hαH']
      _ = PowerSeries.derivative ℝ A := by ring
  have hseries :
      PowerSeries.C Polynomial.X * shefferSeries A H =
        PowerSeries.map Polynomial.C α * PowerSeries.derivative (Polynomial ℝ) (shefferSeries A H) -
        PowerSeries.map Polynomial.C β * shefferSeries A H := by
    have hE := derivative_shefferSeries A H hH0
    have hmul : PowerSeries.map Polynomial.C α *
        PowerSeries.derivative (Polynomial ℝ) (shefferSeries A H) =
        PowerSeries.map Polynomial.C (α * PowerSeries.derivative ℝ A) *
          (PowerSeries.exp (Polynomial ℝ)).subst
            (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) +
        PowerSeries.C Polynomial.X * shefferSeries A H := by
      rw [hE]
      have h1 : PowerSeries.map Polynomial.C α *
          PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H) = 1 := by
        rw [← map_mul, hαH', map_one]
      have h2 : PowerSeries.map Polynomial.C α *
          PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) =
          PowerSeries.map Polynomial.C (α * PowerSeries.derivative ℝ A) := by
        rw [← map_mul]
      calc
        PowerSeries.map Polynomial.C α *
            ((PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A) +
              PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C A *
                PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H)) *
              (PowerSeries.exp (Polynomial ℝ)).subst
                (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H))
            = (PowerSeries.map Polynomial.C α *
                PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ A)) *
                (PowerSeries.exp (Polynomial ℝ)).subst
                  (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H) +
              PowerSeries.C Polynomial.X *
                (PowerSeries.map Polynomial.C A *
                  (PowerSeries.exp (Polynomial ℝ)).subst
                    (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)) *
                (PowerSeries.map Polynomial.C α *
                  PowerSeries.map Polynomial.C (PowerSeries.derivative ℝ H)) := by ring
        _ = _ := by rw [h1, mul_one, h2]; rfl
    have hβA : α * PowerSeries.derivative ℝ A = β * A := by
      calc
        α * PowerSeries.derivative ℝ A
            = α * (PowerSeries.derivative ℝ A * ((hA_unit.unit⁻¹ : (PowerSeries ℝ)ˣ) * A)) := by
                rw [hA_inv, mul_one]
        _ = β * A := by dsimp [β]; ring
    rw [hmul, hβA, map_mul]
    unfold shefferSeries
    ring
  refine ⟨α, β, hα0, hαH', hβAH', fun n => ?_⟩
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [PowerSeries.coeff_C_mul, map_sub, coeff_mul_range, coeff_mul_range] at hcoeff
  have hmul_fac := congrArg (fun p : Polynomial ℝ => (Nat.factorial n : ℝ) • p) hcoeff
  simp only [Polynomial.smul_eq_C_mul, ← mul_assoc] at hmul_fac
  have hLHS : Polynomial.C (Nat.factorial n : ℝ) *
      (Polynomial.X * PowerSeries.coeff n (shefferSeries A H)) =
      Polynomial.X * shefferPoly A H n := by
    unfold shefferPoly
    rw [Polynomial.smul_eq_C_mul]
    ring
  have hP_eq : ∀ m, PowerSeries.coeff m (shefferSeries A H) =
      Polynomial.C ((Nat.factorial m : ℝ)⁻¹) * shefferPoly A H m := by
    intro m
    unfold shefferPoly
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, one_mul]
  have hsum1 :
      Polynomial.C (Nat.factorial n : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (PowerSeries.map Polynomial.C α) *
          PowerSeries.coeff (n - k) (PowerSeries.derivative (Polynomial ℝ) (shefferSeries A H)) =
      shefferPoly A H (n + 1) +
      Polynomial.C ((n : ℝ) * PowerSeries.coeff 1 α) * shefferPoly A H n +
      ∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (((Nat.factorial n : ℝ) / (Nat.factorial (n - j) : ℝ)) *
          ((n - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α) * shefferPoly A H (n - j) := by
    rw [Finset.mul_sum, Finset.sum_range_succ']
    have h0 :
        Polynomial.C (Nat.factorial n : ℝ) *
          (PowerSeries.coeff 0 (PowerSeries.map Polynomial.C α) *
            PowerSeries.coeff (n - 0) (PowerSeries.derivative (Polynomial ℝ) (shefferSeries A H))) =
          shefferPoly A H (n + 1) := by
      rw [Nat.sub_zero, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hα0,
        map_one, one_mul, PowerSeries.coeff_derivative]
      unfold shefferPoly
      rw [Polynomial.smul_eq_C_mul, Nat.factorial_succ, Nat.cast_mul, map_mul]
      have : ((n : Polynomial ℝ) + 1) = Polynomial.C ((n + 1 : ℕ) : ℝ) := by simp
      rw [this]; ring
    rw [h0]
    cases n with
    | zero =>
      simp
    | succ m =>
      rw [Finset.sum_range_succ']
      have h1 :
          Polynomial.C (Nat.factorial (m + 1) : ℝ) *
            (PowerSeries.coeff (0 + 1) (PowerSeries.map Polynomial.C α) *
              PowerSeries.coeff (m + 1 - (0 + 1))
                (PowerSeries.derivative (Polynomial ℝ) (shefferSeries A H))) =
            Polynomial.C (((m + 1 : ℕ) : ℝ) * PowerSeries.coeff 1 α) *
              shefferPoly A H (m + 1) := by
        simp only [Nat.zero_add, Nat.add_sub_cancel, PowerSeries.coeff_map,
          PowerSeries.coeff_derivative, hP_eq (m + 1)]
        have hmul_c : ((m : Polynomial ℝ) + 1) = Polynomial.C ((m + 1 : ℕ) : ℝ) := by simp
        rw [hmul_c]
        have hm1 : (Nat.factorial (m + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac : (Nat.factorial (m + 1) : ℝ) * (PowerSeries.coeff 1 α *
            ((Nat.factorial (m + 1) : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ))) =
            ((m + 1 : ℕ) : ℝ) * PowerSeries.coeff 1 α := by
          field_simp [hm1]
        calc
          Polynomial.C (Nat.factorial (m + 1) : ℝ) *
              (Polynomial.C (PowerSeries.coeff 1 α) *
                (Polynomial.C (Nat.factorial (m + 1) : ℝ)⁻¹ * shefferPoly A H (m + 1) *
                  Polynomial.C ((m + 1 : ℕ) : ℝ)))
              = Polynomial.C ((Nat.factorial (m + 1) : ℝ) * (PowerSeries.coeff 1 α *
                  ((Nat.factorial (m + 1) : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ)))) *
                  shefferPoly A H (m + 1) := by
                simp only [map_mul]; ring
          _ = Polynomial.C (((m + 1 : ℕ) : ℝ) * PowerSeries.coeff 1 α) *
                shefferPoly A H (m + 1) := by rw [hfac]
      have hrest :
          ∑ j ∈ Finset.range m,
            Polynomial.C (Nat.factorial (m + 1) : ℝ) *
              (PowerSeries.coeff (j + 1 + 1) (PowerSeries.map Polynomial.C α) *
                PowerSeries.coeff (m + 1 - (j + 1 + 1))
                  (PowerSeries.derivative (Polynomial ℝ) (shefferSeries A H))) =
          ∑ j ∈ Finset.Icc 1 (m + 1),
            Polynomial.C (((Nat.factorial (m + 1) : ℝ) / (Nat.factorial (m + 1 - j) : ℝ)) *
              ((m + 1 - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α) *
              shefferPoly A H (m + 1 - j) := by
        have hIcc : Finset.Icc 1 (m + 1) =
            insert (m + 1) ((Finset.range m).map (addEmb 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range,
            addEmb_apply]
          constructor
          · intro ⟨hlo, hhi⟩
            by_cases hlast : j = m + 1
            · exact Or.inl hlast
            · exact Or.inr ⟨j - 1, by omega, by omega⟩
          · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
        rw [hIcc, Finset.sum_insert (by
            simp only [Finset.mem_map, Finset.mem_range, addEmb_apply]
            rintro ⟨k, hk, heq⟩; omega), Finset.sum_map]
        simp only [addEmb_apply, Nat.sub_self, Nat.cast_zero, mul_zero,
          zero_mul, map_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hsub : m + 1 - (j + 1 + 1) + 1 = m + 1 - (j + 1) := by omega
        rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative]
        have hcast : ((m + 1 - (j + 1 + 1) : ℕ) : Polynomial ℝ) + 1 =
            Polynomial.C ((m + 1 - (j + 1) : ℕ) : ℝ) := by
          calc
            ((m + 1 - (j + 1 + 1) : ℕ) : Polynomial ℝ) + 1
                = (((m + 1 - (j + 1 + 1) + 1 : ℕ) : Polynomial ℝ)) := by push_cast; rfl
            _ = ((m + 1 - (j + 1) : ℕ) : Polynomial ℝ) := by rw [hsub]
            _ = Polynomial.C ((m + 1 - (j + 1) : ℕ) : ℝ) := by simp
        rw [hsub, hP_eq (m + 1 - (j + 1)), hcast]
        have hm1 : (Nat.factorial (m + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmj : (Nat.factorial (m + 1 - (j + 1)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac : (Nat.factorial (m + 1) : ℝ) * (PowerSeries.coeff (j + 1 + 1) α *
            ((Nat.factorial (m + 1 - (j + 1)) : ℝ)⁻¹ * ((m + 1 - (j + 1) : ℕ) : ℝ))) =
            (Nat.factorial (m + 1) : ℝ) / (Nat.factorial (m + 1 - (j + 1)) : ℝ) *
              ((m + 1 - (j + 1) : ℕ) : ℝ) * PowerSeries.coeff (j + 1 + 1) α := by
          field_simp [hm1, hmj]
        calc
          Polynomial.C (Nat.factorial (m + 1) : ℝ) *
              (Polynomial.C (PowerSeries.coeff (j + 1 + 1) α) *
                (Polynomial.C (Nat.factorial (m + 1 - (j + 1)) : ℝ)⁻¹ *
                  shefferPoly A H (m + 1 - (j + 1)) *
                  Polynomial.C ((m + 1 - (j + 1) : ℕ) : ℝ)))
              = Polynomial.C ((Nat.factorial (m + 1) : ℝ) * (PowerSeries.coeff (j + 1 + 1) α *
                  ((Nat.factorial (m + 1 - (j + 1)) : ℝ)⁻¹ * ((m + 1 - (j + 1) : ℕ) : ℝ)))) *
                  shefferPoly A H (m + 1 - (j + 1)) := by
                simp only [map_mul]; ring
          _ = Polynomial.C ((Nat.factorial (m + 1) : ℝ) / (Nat.factorial (m + 1 - (j + 1)) : ℝ) *
                  ((m + 1 - (j + 1) : ℕ) : ℝ) * PowerSeries.coeff (j + 1 + 1) α) *
                  shefferPoly A H (m + 1 - (j + 1)) := by rw [hfac]
      rw [h1, hrest]
      ring
  have hsum2 :
      Polynomial.C (Nat.factorial n : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (PowerSeries.map Polynomial.C β) *
          PowerSeries.coeff (n - j) (shefferSeries A H) =
      Polynomial.C (PowerSeries.coeff 0 β) * shefferPoly A H n +
      ∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (((Nat.factorial n : ℝ) / (Nat.factorial (n - j) : ℝ)) *
          PowerSeries.coeff j β) * shefferPoly A H (n - j) := by
    rw [Finset.mul_sum, Finset.sum_range_succ']
    have h0 :
        Polynomial.C (Nat.factorial n : ℝ) *
          (PowerSeries.coeff 0 (PowerSeries.map Polynomial.C β) *
            PowerSeries.coeff (n - 0) (shefferSeries A H)) =
          Polynomial.C (PowerSeries.coeff 0 β) * shefferPoly A H n := by
      rw [Nat.sub_zero, PowerSeries.coeff_map, hP_eq n]
      simp only [← mul_assoc, ← map_mul]
      congr 2
      have hn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn]
    rw [h0, add_comm]
    have hIcc : Finset.Icc 1 n = (Finset.range n).map (addEmb 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addEmb_apply]
      constructor
      · intro ⟨hlo, hhi⟩; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIcc, Finset.sum_map]
    simp only [addEmb_apply]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [PowerSeries.coeff_map, hP_eq (n - (j + 1))]
    simp only [← mul_assoc, ← map_mul]
    congr 2
    ring
  rw [mul_assoc, mul_sub] at hmul_fac
  rw [hLHS, hsum1, hsum2] at hmul_fac
  have hsum_diff :
      ∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (↑n.factorial / ↑(n - j).factorial * ↑(n - j) * PowerSeries.coeff (j + 1) α) *
          shefferPoly A H (n - j) -
      ∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (↑n.factorial / ↑(n - j).factorial * PowerSeries.coeff j β) *
          shefferPoly A H (n - j) =
      ∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (↑n.factorial / ↑(n - j).factorial *
          (↑(n - j) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
          shefferPoly A H (n - j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_mul, ← Polynomial.C_sub]
    congr 2; ring
  rw [hmul_fac]
  calc
    shefferPoly A H (n + 1) + Polynomial.C (↑n * PowerSeries.coeff 1 α) * shefferPoly A H n +
        ∑ j ∈ Finset.Icc 1 n,
          Polynomial.C (↑n.factorial / ↑(n - j).factorial * ↑(n - j) * PowerSeries.coeff (j + 1) α) *
            shefferPoly A H (n - j) -
        (Polynomial.C (PowerSeries.coeff 0 β) * shefferPoly A H n +
          ∑ j ∈ Finset.Icc 1 n,
            Polynomial.C (↑n.factorial / ↑(n - j).factorial * PowerSeries.coeff j β) *
              shefferPoly A H (n - j))
        = shefferPoly A H (n + 1) +
            (Polynomial.C (↑n * PowerSeries.coeff 1 α) * shefferPoly A H n -
              Polynomial.C (PowerSeries.coeff 0 β) * shefferPoly A H n) +
            (∑ j ∈ Finset.Icc 1 n,
              Polynomial.C (↑n.factorial / ↑(n - j).factorial * ↑(n - j) *
                PowerSeries.coeff (j + 1) α) * shefferPoly A H (n - j) -
            ∑ j ∈ Finset.Icc 1 n,
              Polynomial.C (↑n.factorial / ↑(n - j).factorial * PowerSeries.coeff j β) *
                shefferPoly A H (n - j)) := by abel
    _ = shefferPoly A H (n + 1) +
            Polynomial.C (↑n * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β) * shefferPoly A H n +
          ∑ j ∈ Finset.Icc 1 n,
            Polynomial.C (↑n.factorial / ↑(n - j).factorial *
              (↑(n - j) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
              shefferPoly A H (n - j) := by
        rw [hsum_diff, ← sub_mul, ← Polynomial.C_sub]

lemma shefferPoly_monic_deg {A H : PowerSeries ℝ}
    (hA : PowerSeries.constantCoeff A = 1)
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hH1 : PowerSeries.coeff 1 H = 1) :
    shefferPoly A H 0 = 1 ∧
      ∀ n : ℕ, (shefferPoly A H n).Monic ∧ (shefferPoly A H n).natDegree = n := by
  have h0 : shefferPoly A H 0 = 1 := by
    unfold shefferPoly
    rw [Nat.factorial_zero, Nat.cast_one, one_smul, coeff_shefferSeries_zero hA hH0]
  refine ⟨h0, ?_⟩
  obtain ⟨α, β, _, _, _, hid⟩ := sheffer_rec_identity hA hH0 hH1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h0]; exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    | succ m =>
      have him := ih m (Nat.lt_succ_self m)
      have hrec := hid m
      have hP_succ : shefferPoly A H (m + 1) =
          (Polynomial.X - Polynomial.C ((m : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β)) *
            shefferPoly A H m -
          ∑ j ∈ Finset.Icc 1 m,
            Polynomial.C (((Nat.factorial m : ℝ) / (Nat.factorial (m - j) : ℝ)) *
              (((m - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
              shefferPoly A H (m - j) := by
        linear_combination -hrec
      have hlead_monic :
          ((Polynomial.X - Polynomial.C ((m : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β)) *
            shefferPoly A H m).Monic :=
        (Polynomial.monic_X_sub_C _).mul him.1
      have hlead_deg :
          ((Polynomial.X - Polynomial.C ((m : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β)) *
            shefferPoly A H m).natDegree = m + 1 := by
        rw [Polynomial.natDegree_mul' (by
            rw [(Polynomial.monic_X_sub_C _).leadingCoeff, him.1.leadingCoeff, one_mul]
            exact one_ne_zero),
          Polynomial.natDegree_X_sub_C, him.2, add_comm]
      have htail_deg :
          (∑ j ∈ Finset.Icc 1 m,
            Polynomial.C (((Nat.factorial m : ℝ) / (Nat.factorial (m - j) : ℝ)) *
              (((m - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
              shefferPoly A H (m - j)).natDegree < m + 1 := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨Nat.zero_lt_succ m, fun j hj => ?_⟩
        rw [Finset.mem_Icc] at hj
        have hlt : m - j < m + 1 := by omega
        have hdeg_mj := (ih (m - j) hlt).2
        refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [hdeg_mj]; exact hlt
      rw [hP_succ]
      have hdeg_lt :
          (∑ j ∈ Finset.Icc 1 m,
            Polynomial.C (((Nat.factorial m : ℝ) / (Nat.factorial (m - j) : ℝ)) *
              (((m - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
              shefferPoly A H (m - j)).degree <
          ((Polynomial.X - Polynomial.C ((m : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β)) *
            shefferPoly A H m).degree :=
        Polynomial.degree_lt_degree (by rw [hlead_deg]; exact htail_deg)
      refine ⟨Polynomial.Monic.sub_of_left hlead_monic hdeg_lt, ?_⟩
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hlead_deg]; exact htail_deg),
        hlead_deg]

lemma sheffer_threeTerm_iff {A H : PowerSeries ℝ}
    (hA : PowerSeries.constantCoeff A = 1)
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hH1 : PowerSeries.coeff 1 H = 1)
    (c lam : ℕ → ℝ) :
    IsThreeTermRec (shefferPoly A H) c lam ↔
      let a₁ := PowerSeries.coeff 1 A
      let a₂ := PowerSeries.coeff 2 A
      let h₂ := PowerSeries.coeff 2 H
      let h₃ := PowerSeries.coeff 3 H
      let d := -2 * h₂
      let f := -a₁
      let g := 4 * h₂ ^ 2 - 3 * h₃
      let h := a₁ ^ 2 + 2 * a₁ * h₂ - 2 * a₂ - 4 * h₂ ^ 2 + 3 * h₃
      (∀ n : ℕ, c n = d * (n : ℝ) + f) ∧
      (∀ n ≥ 1, lam n = (n : ℝ) * (g * (n : ℝ) + h)) ∧
      ShefferODE A H d f g h := by
  obtain ⟨h0, hdeg⟩ := shefferPoly_monic_deg hA hH0 hH1
  have hne : ∀ m, (shefferPoly A H m).natDegree = m ∧ shefferPoly A H m ≠ 0 :=
    fun m => ⟨(hdeg m).2, (hdeg m).1.ne_zero⟩
  obtain ⟨α, β, hα0, hαH', hβAH', hid⟩ := sheffer_rec_identity hA hH0 hH1
  have hparams : ∀ d f g h : ℝ,
      ShefferODE A H d f g h →
      let a₁ := PowerSeries.coeff 1 A
      let a₂ := PowerSeries.coeff 2 A
      let h₂ := PowerSeries.coeff 2 H
      let h₃ := PowerSeries.coeff 3 H
      d = -2 * h₂ ∧ f = -a₁ ∧ g = 4 * h₂ ^ 2 - 3 * h₃ ∧
      h = a₁ ^ 2 + 2 * a₁ * h₂ - 2 * a₂ - 4 * h₂ ^ 2 + 3 * h₃ := by
    intro d f g h ⟨hH_ode, hA_ode⟩
    have h1 := congrArg (PowerSeries.coeff 1) hH_ode
    have h2 := congrArg (PowerSeries.coeff 2) hH_ode
    have ha0 := congrArg (PowerSeries.coeff 0) hA_ode
    have ha1 := congrArg (PowerSeries.coeff 1) hA_ode
    rw [coeff_mul_one] at h1
    rw [coeff_mul_two] at h2
    rw [coeff_mul_zero, coeff_mul_zero] at ha0
    rw [coeff_mul_one, coeff_mul_one] at ha1
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_derivative] at h1 h2 ha0 ha1
    have hA0 : PowerSeries.coeff 0 A = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hA]
    simp only [hA0, hH1] at h1 h2 ha0 ha1
    norm_num at h1 h2 ha0 ha1
    have hd : d = -2 * PowerSeries.coeff 2 H := by linarith
    have hf : f = -PowerSeries.coeff 1 A := by linarith
    have hg : g = 4 * PowerSeries.coeff 2 H ^ 2 - 3 * PowerSeries.coeff 3 H := by
      rw [hd] at h2; linarith
    have hh : h = PowerSeries.coeff 1 A ^ 2 + 2 * PowerSeries.coeff 1 A * PowerSeries.coeff 2 H -
        2 * PowerSeries.coeff 2 A - 4 * PowerSeries.coeff 2 H ^ 2 + 3 * PowerSeries.coeff 3 H := by
      rw [hd, hf, hg] at ha1; linarith
    exact ⟨hd, hf, hg, hh⟩
  constructor
  · intro ⟨_, h1, hrec⟩
    have hc0 : c 0 = -PowerSeries.coeff 0 β := by
      have hid0 := hid 0
      simp only [Nat.cast_zero, zero_mul, zero_sub, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
        Finset.sum_empty, add_zero, h0, mul_one] at hid0
      have heq : Polynomial.C (c 0 + PowerSeries.coeff 0 β) * shefferPoly A H 0 = 0 := by
        rw [h0, mul_one, map_add]
        rw [h1] at hid0
        rw [map_neg] at hid0
        linear_combination hid0
      have hz := poly_linear_independent (shefferPoly A H) hne 1
        (fun _ => c 0 + PowerSeries.coeff 0 β) (by simpa using heq) 0 (by omega)
      linarith
    have hcoeff_all : ∀ n ≥ 1,
        c n = (n : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β ∧
        lam n = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * PowerSeries.coeff 2 α - PowerSeries.coeff 1 β) ∧
        (∀ j ∈ Finset.Icc 2 n,
          ((n - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β = 0) := by
      intro n hn
      have hdiff :
          Polynomial.C (c n - ((n : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β)) *
            shefferPoly A H n +
          Polynomial.C (lam n - (n : ℝ) * (((n - 1 : ℕ) : ℝ) * PowerSeries.coeff 2 α - PowerSeries.coeff 1 β)) *
            shefferPoly A H (n - 1) -
          ∑ j ∈ Finset.Icc 2 n,
            Polynomial.C (((Nat.factorial n : ℝ) / (Nat.factorial (n - j) : ℝ)) *
              (((n - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
              shefferPoly A H (n - j) = 0 := by
        have hr1 := hrec n hn
        have hr2 := hid n
        have hIcc_split : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc_split, Finset.sum_insert (by simp)] at hr2
        have hfac1 : (Nat.factorial n : ℝ) / (Nat.factorial (n - 1) : ℝ) = n := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
          rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hm]
        rw [hfac1] at hr2
        have hsub : shefferPoly A H (n + 1) =
            Polynomial.X * shefferPoly A H n -
              Polynomial.C ((n : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β) *
                shefferPoly A H n -
              Polynomial.C ((n : ℝ) * (((n - 1 : ℕ) : ℝ) * PowerSeries.coeff 2 α - PowerSeries.coeff 1 β)) *
                shefferPoly A H (n - 1) -
              ∑ j ∈ Finset.Icc 2 n,
                Polynomial.C (((Nat.factorial n : ℝ) / (Nat.factorial (n - j) : ℝ)) *
                  (((n - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
                  shefferPoly A H (n - j) := by
          linear_combination -hr2
        rw [hr1] at hsub
        simp only [map_sub, sub_mul, map_add, add_mul] at hsub ⊢
        linear_combination -hsub
      let r : ℕ → ℝ := fun m =>
        if m = n then c n - ((n : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β)
        else if m = n - 1 then
          lam n - (n : ℝ) * (((n - 1 : ℕ) : ℝ) * PowerSeries.coeff 2 α - PowerSeries.coeff 1 β)
        else -(((Nat.factorial n : ℝ) / (Nat.factorial m : ℝ)) *
          ((m : ℝ) * PowerSeries.coeff (n - m + 1) α - PowerSeries.coeff (n - m) β))
      have hsum_eq : ∑ m ∈ Finset.range (n + 1), Polynomial.C (r m) * shefferPoly A H m = 0 := by
        have hrange_split : Finset.range (n + 1) =
            insert n (insert (n - 1) (Finset.range (n - 1))) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert]; omega
        rw [hrange_split, Finset.sum_insert (by
            simp only [Finset.mem_insert, Finset.mem_range]; omega),
          Finset.sum_insert (by simp only [Finset.mem_range]; omega)]
        have hr_n : r n = c n - ((n : ℝ) * PowerSeries.coeff 1 α - PowerSeries.coeff 0 β) := by
          simp [r]
        have hr_n1 : r (n - 1) =
            lam n - (n : ℝ) * (((n - 1 : ℕ) : ℝ) * PowerSeries.coeff 2 α - PowerSeries.coeff 1 β) := by
          simp [r, show n - 1 ≠ n by omega]
        have hsum_rest :
            ∑ m ∈ Finset.range (n - 1), Polynomial.C (r m) * shefferPoly A H m =
            -(∑ j ∈ Finset.Icc 2 n,
              Polynomial.C (((Nat.factorial n : ℝ) / (Nat.factorial (n - j) : ℝ)) *
                (((n - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
                shefferPoly A H (n - j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun m _ => n - m) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
          · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
          · intro j hj; rw [Finset.mem_Icc] at hj
            refine ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro m hm
            rw [Finset.mem_range] at hm
            have hmn : m ≠ n := by omega
            have hmn1 : m ≠ n - 1 := by omega
            have hnnm : n - (n - m) = m := by omega
            simp only [r, if_neg hmn, if_neg hmn1, hnnm, map_neg, neg_mul]
        rw [hr_n, hr_n1, hsum_rest]
        linear_combination hdiff
      have hzero := poly_linear_independent (shefferPoly A H) hne (n + 1) r hsum_eq
      refine ⟨?_, ?_, ?_⟩
      · have := hzero n (by omega)
        simp only [r, ↓reduceIte] at this
        linarith
      · have := hzero (n - 1) (by omega)
        simp [r, show n - 1 ≠ n by omega] at this
        linarith
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have := hzero (n - j) (by omega)
        have h1 : n - j ≠ n := by omega
        have h2 : n - j ≠ n - 1 := by omega
        have h3 : n - (n - j) = j := by omega
        simp only [r, if_neg h1, if_neg h2, h3, neg_eq_zero, mul_eq_zero] at this
        have hfac_ne : (Nat.factorial n : ℝ) / (Nat.factorial (n - j) : ℝ) ≠ 0 := by
          apply div_ne_zero <;> exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm := this.resolve_left hfac_ne
        simpa using hm
    have hβ_zero : ∀ j ≥ 2, PowerSeries.coeff j β = 0 := by
      intro j hj
      have hj_mem : j ∈ Finset.Icc 2 j := Finset.mem_Icc.mpr ⟨hj, le_rfl⟩
      have h0j := (hcoeff_all j (by omega)).2.2 j hj_mem
      simpa using h0j
    have hα_zero : ∀ k ≥ 3, PowerSeries.coeff k α = 0 := by
      intro k hk
      have hk1 : k - 1 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h1k := (hcoeff_all k (by omega)).2.2 (k - 1) hk1
      have hk_eq : k - (k - 1) = 1 := by omega
      have hk_eq2 : k - 1 + 1 = k := by omega
      rw [hk_eq, hk_eq2, hβ_zero (k - 1) (by omega)] at h1k
      simpa using h1k
    let d := PowerSeries.coeff 1 α
    let f := -PowerSeries.coeff 0 β
    let g := PowerSeries.coeff 2 α
    let h := -PowerSeries.coeff 2 α - PowerSeries.coeff 1 β
    have hα_poly : α = 1 + PowerSeries.C d * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2 := by
      ext k
      rcases k with _ | _ | _ | k
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hα0, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow]
      · simp [d, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      · simp [g, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      · have hk3 := hα_zero (k + 3) (by omega)
        rw [hk3]
        simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
    have hβ_poly : β = -PowerSeries.C f - PowerSeries.C (g + h) * PowerSeries.X := by
      ext j
      rcases j with _ | _ | j
      · simp [f, PowerSeries.coeff_C_mul]
      · simp [g, h, PowerSeries.coeff_C_mul]
      · have hj2 := hβ_zero (j + 2) (by omega)
        rw [hj2]
        simp [PowerSeries.coeff_C_mul]
    have hODE : ShefferODE A H d f g h := by
      refine ⟨?_, ?_⟩
      · rw [← hα_poly]; exact hαH'
      · calc
          (1 + PowerSeries.C d * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2) *
              PowerSeries.derivative ℝ A
              = α * (β * A * PowerSeries.derivative ℝ H) := by rw [← hα_poly, hβAH']
          _ = β * A * (α * PowerSeries.derivative ℝ H) := by ring
          _ = (-PowerSeries.C f - PowerSeries.C (g + h) * PowerSeries.X) * A := by
                rw [hαH', mul_one, hβ_poly]
    obtain ⟨hd, hf, hg, hh⟩ := hparams d f g h hODE
    refine ⟨?_, ?_, ?_⟩
    · intro n
      rcases n with _ | n
      · rw [hc0]; dsimp only [f] at hf; rw [hf]; ring
      · have hc := (hcoeff_all (n + 1) (by omega)).1
        rw [hc]
        have hα1 : PowerSeries.coeff 1 α = d := rfl
        have hβ0 : PowerSeries.coeff 0 β = -f := by dsimp [f]; ring
        rw [hα1, hβ0, hd, hf]
        push_cast; ring
    · intro n hn
      have hl := (hcoeff_all n hn).2.1
      rw [hl]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn
      rw [hcast, show PowerSeries.coeff 2 α = g from rfl,
        show (n : ℝ) * (((n : ℝ) - 1) * g - PowerSeries.coeff 1 β) =
          (n : ℝ) * (g * (n : ℝ) + h) by dsimp [h]; ring, hg, hh]
    · dsimp only [d, f, g, h] at hd hf hg hh hODE
      rw [← hd, ← hf, ← hg, ← hh]
      exact hODE
  · rintro ⟨hc, hlam, hODE⟩
    obtain ⟨hd, hf, hg, hh⟩ := hparams _ _ _ _ hODE
    let d := -2 * PowerSeries.coeff 2 H
    let f := -PowerSeries.coeff 1 A
    let g := 4 * PowerSeries.coeff 2 H ^ 2 - 3 * PowerSeries.coeff 3 H
    let h := PowerSeries.coeff 1 A ^ 2 + 2 * PowerSeries.coeff 1 A * PowerSeries.coeff 2 H -
      2 * PowerSeries.coeff 2 A - 4 * PowerSeries.coeff 2 H ^ 2 + 3 * PowerSeries.coeff 3 H
    have hODE' : ShefferODE A H d f g h := by
      dsimp only [d, f, g, h]
      rw [← hd, ← hf, ← hg, ← hh]
      exact hODE
    have hH'_unit : IsUnit (PowerSeries.derivative ℝ H) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_derivative]
      simp [hH1]
    have hα_eq : α = 1 + PowerSeries.C d * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2 := by
      apply hH'_unit.mul_right_cancel
      rw [hαH', hODE'.1]
    have hβ_eq : β = -PowerSeries.C f - PowerSeries.C (g + h) * PowerSeries.X := by
      have hA_unit : IsUnit A := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hA]; exact isUnit_one)
      apply hA_unit.mul_right_cancel
      calc
        β * A = β * A * (PowerSeries.derivative ℝ H * α) := by rw [mul_comm _ α, hαH', mul_one]
        _ = (β * A * PowerSeries.derivative ℝ H) * α := by ring
        _ = PowerSeries.derivative ℝ A * α := by rw [hβAH']
        _ = (1 + PowerSeries.C d * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2) *
              PowerSeries.derivative ℝ A := by rw [hα_eq]; ring
        _ = (-PowerSeries.C f - PowerSeries.C (g + h) * PowerSeries.X) * A := hODE'.2
    have hα1 : PowerSeries.coeff 1 α = d := by
      rw [hα_eq]; simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have hα2 : PowerSeries.coeff 2 α = g := by
      rw [hα_eq]; simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have hα_ge3 : ∀ k ≥ 3, PowerSeries.coeff k α = 0 := by
      intro k hk
      rw [hα_eq]
      rcases k with _ | _ | _ | k
      · omega
      · omega
      · omega
      · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
    have hβ0 : PowerSeries.coeff 0 β = -f := by
      rw [hβ_eq]; simp [PowerSeries.coeff_C_mul]
    have hβ1 : PowerSeries.coeff 1 β = -(g + h) := by
      rw [hβ_eq]; simp [PowerSeries.coeff_C_mul]
    have hβ_ge2 : ∀ j ≥ 2, PowerSeries.coeff j β = 0 := by
      intro j hj
      rw [hβ_eq]
      rcases j with _ | _ | j
      · omega
      · omega
      · simp [PowerSeries.coeff_C_mul]
    refine ⟨h0, ?_, ?_⟩
    · have hid0 := hid 0
      simp only [Nat.cast_zero, zero_mul, hβ0, sub_neg_eq_add, zero_add,
        Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero, h0, mul_one] at hid0
      have hc0 : c 0 = f := by simpa using hc 0
      rw [hc0]
      linear_combination -hid0
    · intro n hn
      have hidn := hid n
      have hIcc_split : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_split, Finset.sum_insert (by simp)] at hidn
      have hsum_zero : ∑ j ∈ Finset.Icc 2 n,
          Polynomial.C (((Nat.factorial n : ℝ) / (Nat.factorial (n - j) : ℝ)) *
            (((n - j : ℕ) : ℝ) * PowerSeries.coeff (j + 1) α - PowerSeries.coeff j β)) *
            shefferPoly A H (n - j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hα_ge3 (j + 1) (by omega), hβ_ge2 j hj.1]
        simp
      have hfac1 : (Nat.factorial n : ℝ) / (Nat.factorial (n - 1) : ℝ) = n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn
      rw [hsum_zero, add_zero, hα1, hα2, hβ0, hβ1, hfac1, hcast] at hidn
      rw [hc n, hlam n hn]
      have hidn' : Polynomial.X * shefferPoly A H n =
          shefferPoly A H (n + 1) +
            Polynomial.C (d * (n : ℝ) + f) * shefferPoly A H n +
            Polynomial.C ((n : ℝ) * (g * (n : ℝ) + h)) * shefferPoly A H (n - 1) := by
        convert hidn using 2 <;> [congr 1; congr 1] <;> ring
      linear_combination -hidn'

end PowerSeriesPart

section AnalyticPart

lemma hasDerivAt_rpow_comp {u : ℝ → ℝ} {u' t p : ℝ}
    (hu : HasDerivAt u u' t) (hpos : 0 < u t) :
    HasDerivAt (fun s => (u s) ^ p) (p * (u t) ^ (p - 1) * u') t :=
  HasDerivAt.comp t
    (Real.hasDerivAt_rpow_const (x := u t) (p := p) (Or.inl hpos.ne')) hu

lemma rpow_cancel_div {u u_num p : ℝ} (hu : 0 < u) :
    (u_num / u) * u ^ p = u_num * u ^ (p - 1) := by
  have hpm : u ^ (p - 1) * u = u ^ p := by
    rw [← Real.rpow_add_one hu.ne', sub_add_cancel]
  rw [← hpm]
  have hne : u ≠ 0 := hu.ne'
  field_simp [hne]

lemma analytic_ode_unique (d f g h r : ℝ) (hr : 0 < r)
    (Hsol Asol H₀ A₀ : ℝ → ℝ)
    (hQpos : ∀ t ∈ Set.Ioo (-r) r, 0 < 1 + d * t + g * t ^ 2)
    (hApos : ∀ t ∈ Set.Ioo (-r) r, 0 < Asol t)
    (hHsol0 : Hsol 0 = 0) (hAsol0 : Asol 0 = 1)
    (hH₀0 : H₀ 0 = 0) (hA₀0 : A₀ 0 = 1)
    (hHsol_d : ∀ t ∈ Set.Ioo (-r) r, HasDerivAt Hsol (1 / (1 + d * t + g * t ^ 2)) t)
    (hAsol_d : ∀ t ∈ Set.Ioo (-r) r,
      HasDerivAt Asol (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * Asol t) t)
    (hode : ∀ t ∈ Set.Ioo (-r) r, ∃ H' A',
      HasDerivAt H₀ H' t ∧ HasDerivAt A₀ A' t ∧
      (1 + d * t + g * t ^ 2) * H' = 1 ∧
      (1 + d * t + g * t ^ 2) * A' = (-f - (g + h) * t) * A₀ t) :
    ∀ t ∈ Set.Ioo (-r) r, H₀ t = Hsol t ∧ A₀ t = Asol t := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hH_const : ∀ t ∈ Set.Ioo (-r) r, H₀ t - Hsol t = H₀ 0 - Hsol 0 := by
    refine fun t ht => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f := fun s => H₀ s - Hsol s) ?_ ?_ ht h0_mem
    · intro x hx
      obtain ⟨H', _, hH', _, _, _⟩ := hode x hx
      exact (hH'.sub (hHsol_d x hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨H', _, hH', _, hQ, _⟩ := hode x hx
      have hQne : 1 + d * x + g * x ^ 2 ≠ 0 := (hQpos x hx).ne'
      have hH'_eq : H' = 1 / (1 + d * x + g * x ^ 2) :=
        eq_div_of_mul_eq hQne (by rw [mul_comm]; exact hQ)
      have hsub := hH'.sub (hHsol_d x hx)
      rw [hH'_eq, sub_self] at hsub
      exact hsub.deriv
  have hA_const : ∀ t ∈ Set.Ioo (-r) r, A₀ t / Asol t = A₀ 0 / Asol 0 := by
    refine fun t ht => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f := fun s => A₀ s / Asol s) ?_ ?_ ht h0_mem
    · intro x hx
      obtain ⟨_, A', _, hA', _, _⟩ := hode x hx
      exact (hA'.div (hAsol_d x hx) (hApos x hx).ne').differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_, A', _, hA', _, hQ⟩ := hode x hx
      have hQne : 1 + d * x + g * x ^ 2 ≠ 0 := (hQpos x hx).ne'
      have hAne : Asol x ≠ 0 := (hApos x hx).ne'
      have hdiv := hA'.div (hAsol_d x hx) hAne
      have hA'_eq : A' = ((-f - (g + h) * x) / (1 + d * x + g * x ^ 2)) * A₀ x := by
        have hdiv_eq : A' = ((-f - (g + h) * x) * A₀ x) / (1 + d * x + g * x ^ 2) :=
          eq_div_of_mul_eq hQne (by rw [mul_comm]; exact hQ)
        rw [hdiv_eq]; ring
      have hzero : (A' * Asol x - A₀ x * (((-f - (g + h) * x) / (1 + d * x + g * x ^ 2)) * Asol x)) /
          Asol x ^ 2 = 0 := by
        rw [hA'_eq]; ring
      rw [hzero] at hdiv
      exact hdiv.deriv
  intro t ht
  have hH_t := hH_const t ht
  rw [hH₀0, hHsol0, sub_zero] at hH_t
  have hA_t := hA_const t ht
  rw [hA₀0, hAsol0, div_one] at hA_t
  exact ⟨sub_eq_zero.mp hH_t, (div_eq_one_iff_eq (hApos t ht).ne').mp hA_t⟩

lemma sheffer_analytic_exists (d f g h : ℝ) : ∃ r > (0 : ℝ),
    (∀ t ∈ Set.Ioo (-r) r,
      0 < 1 + d * t + g * t ^ 2 ∧
      0 < shefferExplicitA d f g h t ∧
      HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t ∧
      HasDerivAt (shefferExplicitA d f g h)
        (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * shefferExplicitA d f g h t) t) ∧
    shefferExplicitH d g 0 = 0 ∧
    shefferExplicitA d f g h 0 = 1 := by
  by_cases hgd : g = 0 ∧ d = 0
  · refine ⟨1, zero_lt_one, ?_, ?_, ?_⟩
    · intro t _
      have hQ : 1 + d * t + g * t ^ 2 = 1 := by simp [hgd.1, hgd.2]
      have hH_eq : shefferExplicitH d g = fun s => s := by
        ext s; simp [shefferExplicitH, hgd]
      have hA_eq : shefferExplicitA d f g h = fun s => Real.exp (-f * s - (h / 2) * s ^ 2) := by
        ext s; simp [shefferExplicitA, hgd]
      rw [hH_eq, hA_eq, hQ]
      refine ⟨zero_lt_one, Real.exp_pos _, ?_, ?_⟩
      · exact (hasDerivAt_id' t).congr_deriv (by ring)
      · have hd_lin : HasDerivAt (fun s : ℝ => -f * s - (h / 2) * s ^ 2) (-f - (0 + h) * t) t := by
          have h1 := (hasDerivAt_id' t).const_mul (-f)
          have h2 := (hasDerivAt_pow 2 t).const_mul (h / 2)
          exact (h1.sub h2).congr_deriv (by ring)
        exact hd_lin.exp.congr_deriv (by rw [hgd.1]; ring)
    · simp [shefferExplicitH, hgd]
    · simp [shefferExplicitA, hgd]
  · by_cases hg0 : g = 0
    · have hd0 : d ≠ 0 := fun h0 => hgd ⟨hg0, h0⟩
      refine ⟨1 / (2 * |d|), by positivity, ?_, ?_, ?_⟩
      · intro t ht
        have hdt_abs : |d * t| < 1 / 2 := by
          rw [abs_mul]
          have ht_abs : |t| < 1 / (2 * |d|) := abs_lt.mpr ht
          calc |d| * |t| < |d| * (1 / (2 * |d|)) := mul_lt_mul_of_pos_left ht_abs (abs_pos.mpr hd0)
            _ = 1 / 2 := by field_simp [abs_ne_zero.mpr hd0]
        have hpos : 0 < 1 + d * t := by
          have := (abs_lt.mp hdt_abs).1
          linarith
        have hQ : 1 + d * t + g * t ^ 2 = 1 + d * t := by simp [hg0]
        have hH_eq : shefferExplicitH d g = fun s => (1 / d) * Real.log (1 + d * s) := by
          ext s; simp [shefferExplicitH, hg0, hd0]
        have hA_eq : shefferExplicitA d f g h =
            fun s => Real.exp (-(h / d) * s) * (1 + d * s) ^ ((h - d * f) / d ^ 2) := by
          ext s; simp [shefferExplicitA, hg0, hd0]
        rw [hH_eq, hA_eq, hQ]
        refine ⟨hpos, mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hpos _), ?_, ?_⟩
        · have hl : HasDerivAt (fun s => 1 + d * s) d t :=
            (((hasDerivAt_id' t).const_mul d).const_add 1).congr_deriv (mul_one d)
          exact ((hl.log hpos.ne').const_mul (1 / d)).congr_deriv (by field_simp [hd0])
        · have hl : HasDerivAt (fun s => 1 + d * s) d t :=
            (((hasDerivAt_id' t).const_mul d).const_add 1).congr_deriv (mul_one d)
          have hrpow : HasDerivAt (fun s => (1 + d * s) ^ ((h - d * f) / d ^ 2))
              (((h - d * f) / d ^ 2) * (1 + d * t) ^ ((h - d * f) / d ^ 2 - 1) * d) t :=
            hasDerivAt_rpow_comp hl hpos
          have hexp : HasDerivAt (fun s => Real.exp (-(h / d) * s))
              (Real.exp (-(h / d) * t) * -(h / d)) t :=
            (((hasDerivAt_id' t).const_mul (-(h / d))).exp).congr_deriv (by ring)
          refine (hexp.mul hrpow).congr_deriv ?_
          have hne : 1 + d * t ≠ 0 := hpos.ne'
          have hrat : (-f - (g + h) * t) / (1 + d * t) =
              -(h / d) + (((h - d * f) / d ^ 2) * d) / (1 + d * t) := by
            rw [hg0]
            calc
              (-f - (0 + h) * t) / (1 + d * t)
                  = (-(h / d) * (1 + d * t) + ((h - d * f) / d ^ 2) * d) / (1 + d * t) := by
                      congr 1; field_simp [hd0]; ring
              _ = -(h / d) + (((h - d * f) / d ^ 2) * d) / (1 + d * t) := by
                      rw [add_div, mul_div_cancel_right₀ _ hne]
          have hc := rpow_cancel_div (u_num := ((h - d * f) / d ^ 2) * d)
            (p := (h - d * f) / d ^ 2) hpos
          rw [hrat]
          linear_combination -Real.exp (-(h / d) * t) * hc
      · simp [shefferExplicitH, hg0, hd0]
      · simp [shefferExplicitA, hg0, hd0]
    · by_cases hdisc : d ^ 2 - 4 * g = 0
      · have hd0 : d ≠ 0 := fun h0 => hg0 (by rw [h0] at hdisc; linarith)
        have hg_val : g = d ^ 2 / 4 := by linarith
        refine ⟨1 / |d|, by positivity, ?_, ?_, ?_⟩
        · intro t ht
          have hdt_abs : |(d / 2) * t| < 1 / 2 := by
            rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
            have ht_abs : |t| < 1 / |d| := abs_lt.mpr ht
            calc (|d| / 2) * |t| < (|d| / 2) * (1 / |d|) := by
                    exact mul_lt_mul_of_pos_left ht_abs (by positivity)
              _ = 1 / 2 := by field_simp [abs_ne_zero.mpr hd0]
          have hupos : 0 < 1 + (d / 2) * t := by linarith [(abs_lt.mp hdt_abs).1]
          have hQ : 1 + d * t + g * t ^ 2 = (1 + (d / 2) * t) ^ 2 := by
            rw [hg_val]; ring
          have hH_eq : shefferExplicitH d g = fun s => s / (1 + (d / 2) * s) := by
            ext s; simp [shefferExplicitH, hg0, hdisc]
          have hA_eq : shefferExplicitA d f g h =
              fun s => (1 + (d / 2) * s) ^ (-(1 + h / g)) *
                Real.exp ((2 * (g + h) / d - f) * (s / (1 + (d / 2) * s))) := by
            ext s; simp [shefferExplicitA, hg0, hdisc]
          rw [hH_eq, hA_eq, hQ]
          refine ⟨sq_pos_of_pos hupos,
            mul_pos (Real.rpow_pos_of_pos hupos _) (Real.exp_pos _), ?_, ?_⟩
          · have hu : HasDerivAt (fun s => 1 + (d / 2) * s) (d / 2) t :=
              (((hasDerivAt_id' t).const_mul (d / 2)).const_add 1).congr_deriv (mul_one _)
            exact ((hasDerivAt_id' t).div hu hupos.ne').congr_deriv (by ring)
          · have hu : HasDerivAt (fun s => 1 + (d / 2) * s) (d / 2) t :=
              (((hasDerivAt_id' t).const_mul (d / 2)).const_add 1).congr_deriv (mul_one _)
            have hrpow : HasDerivAt (fun s => (1 + (d / 2) * s) ^ (-(1 + h / g)))
                ((-(1 + h / g)) * (1 + (d / 2) * t) ^ (-(1 + h / g) - 1) * (d / 2)) t :=
              hasDerivAt_rpow_comp hu hupos
            have hH_d : HasDerivAt (fun s => s / (1 + (d / 2) * s))
                (1 / (1 + (d / 2) * t) ^ 2) t :=
              ((hasDerivAt_id' t).div hu hupos.ne').congr_deriv (by ring)
            have hexp := (hH_d.const_mul (2 * (g + h) / d - f)).exp
            refine (hrpow.mul hexp).congr_deriv ?_
            have hune : 1 + (d / 2) * t ≠ 0 := hupos.ne'
            have hrat : (-f - (g + h) * t) / (1 + (d / 2) * t) ^ 2 =
                (-(1 + h / g) * (d / 2)) / (1 + (d / 2) * t) +
                (2 * (g + h) / d - f) * (1 / (1 + (d / 2) * t) ^ 2) := by
              have hnum : (-f - (g + h) * t) =
                  (-(1 + h / g) * (d / 2)) * (1 + (d / 2) * t) + (2 * (g + h) / d - f) := by
                field_simp [hg0, hd0]
                rw [hg_val]; ring
              calc
                (-f - (g + h) * t) / (1 + (d / 2) * t) ^ 2
                    = ((-(1 + h / g) * (d / 2)) * (1 + (d / 2) * t) + (2 * (g + h) / d - f)) /
                        (1 + (d / 2) * t) ^ 2 := by rw [hnum]
                _ = (-(1 + h / g) * (d / 2)) / (1 + (d / 2) * t) +
                      (2 * (g + h) / d - f) * (1 / (1 + (d / 2) * t) ^ 2) := by
                    rw [add_div, sq, mul_div_mul_right _ _ hune, mul_one_div]
            have hc := rpow_cancel_div (u_num := -(1 + h / g) * (d / 2))
              (p := -(1 + h / g)) hupos
            rw [hrat]
            linear_combination -Real.exp ((2 * (g + h) / d - f) * (t / (1 + (d / 2) * t))) * hc
        · simp [shefferExplicitH, hg0, hdisc]
        · simp [shefferExplicitA, hg0, hdisc]
      · by_cases hpos_disc : 0 < d ^ 2 - 4 * g
        · let delta := Real.sqrt (d ^ 2 - 4 * g)
          let r1 := (-d + delta) / 2
          let r2 := (-d - delta) / 2
          have hdelta_pos : 0 < delta := Real.sqrt_pos.mpr hpos_disc
          have hdelta_sq : delta ^ 2 = d ^ 2 - 4 * g := Real.sq_sqrt hpos_disc.le
          have hr_prod : r1 * r2 = g := by
            dsimp [r1, r2]; nlinarith [hdelta_sq]
          have hr_sum : r1 + r2 = -d := by dsimp [r1, r2]; ring
          have hr_diff : r1 - r2 = delta := by dsimp [r1, r2]; ring
          have hr1_ne : r1 ≠ 0 := fun h0 => hg0 (by rw [← hr_prod, h0, zero_mul])
          have hr2_ne : r2 ≠ 0 := fun h0 => hg0 (by rw [← hr_prod, h0, mul_zero])
          let r := min (1 / (2 * |r1|)) (1 / (2 * |r2|))
          have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
          refine ⟨r, hr_pos, ?_, ?_, ?_⟩
          · intro t ht
            have ht_abs : |t| < r := abs_lt.mpr ht
            have h1pos : 0 < 1 - r1 * t := by
              have hle : |t| < 1 / (2 * |r1|) := lt_of_lt_of_le ht_abs (min_le_left _ _)
              have habs : |r1 * t| < 1 / 2 := by
                rw [abs_mul]
                calc |r1| * |t| < |r1| * (1 / (2 * |r1|)) :=
                        mul_lt_mul_of_pos_left hle (abs_pos.mpr hr1_ne)
                  _ = 1 / 2 := by field_simp [abs_ne_zero.mpr hr1_ne]
              linarith [(abs_lt.mp habs).2]
            have h2pos : 0 < 1 - r2 * t := by
              have hle : |t| < 1 / (2 * |r2|) := lt_of_lt_of_le ht_abs (min_le_right _ _)
              have habs : |r2 * t| < 1 / 2 := by
                rw [abs_mul]
                calc |r2| * |t| < |r2| * (1 / (2 * |r2|)) :=
                        mul_lt_mul_of_pos_left hle (abs_pos.mpr hr2_ne)
                  _ = 1 / 2 := by field_simp [abs_ne_zero.mpr hr2_ne]
              linarith [(abs_lt.mp habs).2]
            have hQ : 1 + d * t + g * t ^ 2 = (1 - r1 * t) * (1 - r2 * t) := by
              calc 1 + d * t + g * t ^ 2 = 1 - (r1 + r2) * t + (r1 * r2) * t ^ 2 := by
                      rw [hr_sum, hr_prod]; ring
                _ = (1 - r1 * t) * (1 - r2 * t) := by ring
            have hH_eq : shefferExplicitH d g =
                fun s => (Real.log (1 - r2 * s) - Real.log (1 - r1 * s)) / (r1 - r2) := by
              ext s; simp [shefferExplicitH, hg0, hdisc, hpos_disc, delta, r1, r2]
            let c1 := (f * r1 + g + h) / (r1 * (r1 - r2))
            let c2 := -(f * r2 + g + h) / (r2 * (r1 - r2))
            have hA_eq : shefferExplicitA d f g h =
                fun s => (1 - r1 * s) ^ c1 * (1 - r2 * s) ^ c2 := by
              ext s; simp [shefferExplicitA, hg0, hdisc, hpos_disc, delta, r1, r2, c1, c2]
            rw [hH_eq, hA_eq, hQ]
            refine ⟨mul_pos h1pos h2pos,
              mul_pos (Real.rpow_pos_of_pos h1pos _) (Real.rpow_pos_of_pos h2pos _), ?_, ?_⟩
            · have hl1 : HasDerivAt (fun s => 1 - r1 * s) (-r1) t :=
                (((hasDerivAt_id' t).const_mul r1).const_sub 1).congr_deriv (by ring)
              have hl2 : HasDerivAt (fun s => 1 - r2 * s) (-r2) t :=
                (((hasDerivAt_id' t).const_mul r2).const_sub 1).congr_deriv (by ring)
              refine (((hl2.log h2pos.ne').sub (hl1.log h1pos.ne')).div_const (r1 - r2)).congr_deriv ?_
              have hne1 : 1 - r1 * t ≠ 0 := h1pos.ne'
              have hne2 : 1 - r2 * t ≠ 0 := h2pos.ne'
              have hne_d : r1 - r2 ≠ 0 := by rw [hr_diff]; exact hdelta_pos.ne'
              rw [div_sub_div _ _ hne2 hne1, div_div]
              have hnum : -r2 * (1 - r1 * t) - (1 - r2 * t) * -r1 = (r1 - r2) * 1 := by ring
              have hden : (1 - r2 * t) * (1 - r1 * t) * (r1 - r2) =
                  (r1 - r2) * ((1 - r1 * t) * (1 - r2 * t)) := by ring
              rw [hnum, hden, mul_div_mul_left _ _ hne_d]
            · have hl1 : HasDerivAt (fun s => 1 - r1 * s) (-r1) t :=
                (((hasDerivAt_id' t).const_mul r1).const_sub 1).congr_deriv (by ring)
              have hl2 : HasDerivAt (fun s => 1 - r2 * s) (-r2) t :=
                (((hasDerivAt_id' t).const_mul r2).const_sub 1).congr_deriv (by ring)
              have hp1 : HasDerivAt (fun s => (1 - r1 * s) ^ c1)
                  (c1 * (1 - r1 * t) ^ (c1 - 1) * (-r1)) t :=
                hasDerivAt_rpow_comp hl1 h1pos
              have hp2 : HasDerivAt (fun s => (1 - r2 * s) ^ c2)
                  (c2 * (1 - r2 * t) ^ (c2 - 1) * (-r2)) t :=
                hasDerivAt_rpow_comp hl2 h2pos
              refine (hp1.mul hp2).congr_deriv ?_
              have hne1 : 1 - r1 * t ≠ 0 := h1pos.ne'
              have hne2 : 1 - r2 * t ≠ 0 := h2pos.ne'
              have hne_d : r1 - r2 ≠ 0 := by rw [hr_diff]; exact hdelta_pos.ne'
              have hc1 : c1 * (-r1) = -(f * r1 + g + h) / (r1 - r2) := by
                dsimp only [c1]; field_simp [hr1_ne, hne_d]
              have hc2 : c2 * (-r2) = (f * r2 + g + h) / (r1 - r2) := by
                dsimp only [c2]; field_simp [hr2_ne, hne_d]
              have hnum : c1 * (-r1) * (1 - r2 * t) + (1 - r1 * t) * (c2 * (-r2)) =
                  -f - (g + h) * t := by
                rw [hc1, hc2]
                calc
                  -(f * r1 + g + h) / (r1 - r2) * (1 - r2 * t) +
                      (1 - r1 * t) * ((f * r2 + g + h) / (r1 - r2))
                      = (-(f * r1 + g + h) * (1 - r2 * t) + (1 - r1 * t) * (f * r2 + g + h)) /
                          (r1 - r2) := by ring
                  _ = (-f - (g + h) * t) * (r1 - r2) / (r1 - r2) := by congr 1; ring
                  _ = -f - (g + h) * t := mul_div_cancel_right₀ _ hne_d
              have hrat : (-f - (g + h) * t) / ((1 - r1 * t) * (1 - r2 * t)) =
                  (c1 * (-r1)) / (1 - r1 * t) + (c2 * (-r2)) / (1 - r2 * t) := by
                rw [div_add_div _ _ hne1 hne2, hnum]
              have hp1_c := rpow_cancel_div (u_num := c1 * (-r1)) (p := c1) h1pos
              have hp2_c := rpow_cancel_div (u_num := c2 * (-r2)) (p := c2) h2pos
              rw [hrat]
              linear_combination -((1 - r2 * t) ^ c2) * hp1_c - ((1 - r1 * t) ^ c1) * hp2_c
          · simp [shefferExplicitH, hg0, hdisc, hpos_disc]
          · simp [shefferExplicitA, hg0, hdisc, hpos_disc]
        · have hneg_disc : d ^ 2 - 4 * g < 0 := lt_of_le_of_ne (not_lt.mp hpos_disc) hdisc
          have hpos_4g : 0 < 4 * g - d ^ 2 := by linarith
          have hg_pos : 0 < g := by nlinarith [sq_nonneg d]
          let delta := Real.sqrt (4 * g - d ^ 2)
          have hdelta_pos : 0 < delta := Real.sqrt_pos.mpr hpos_4g
          have hdelta_sq : delta ^ 2 = 4 * g - d ^ 2 := Real.sq_sqrt hpos_4g.le
          refine ⟨1, zero_lt_one, ?_, ?_, ?_⟩
          · intro t _
            have hQ_pos : 0 < 1 + d * t + g * t ^ 2 := by
              have h4 : 4 * g * (1 + d * t + g * t ^ 2) = (2 * g * t + d) ^ 2 + delta ^ 2 := by
                rw [hdelta_sq]; ring
              nlinarith [sq_nonneg (2 * g * t + d), sq_pos_of_pos hdelta_pos]
            have hH_eq : shefferExplicitH d g = fun s =>
                (2 / delta) * (Real.arctan ((2 * g * s + d) / delta) - Real.arctan (d / delta)) := by
              ext s; simp [shefferExplicitH, hg0, hdisc, not_lt.mpr hneg_disc.le, delta]
            have hA_eq : shefferExplicitA d f g h = fun s =>
                (1 + d * s + g * s ^ 2) ^ (-(g + h) / (2 * g)) *
                  Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) *
                    ((2 / delta) * (Real.arctan ((2 * g * s + d) / delta) -
                      Real.arctan (d / delta)))) := by
              ext s; simp [shefferExplicitA, hg0, hdisc, not_lt.mpr hneg_disc.le, delta]
            rw [hH_eq, hA_eq]
            have hne_Q : 1 + d * t + g * t ^ 2 ≠ 0 := hQ_pos.ne'
            have hne_d : delta ≠ 0 := hdelta_pos.ne'
            have h4 : 4 * g * (1 + d * t + g * t ^ 2) = (2 * g * t + d) ^ 2 + delta ^ 2 := by
              rw [hdelta_sq]; ring
            have hden_eq : 1 + ((2 * g * t + d) / delta) ^ 2 =
                ((2 * g * t + d) ^ 2 + delta ^ 2) / delta ^ 2 := by
              field_simp [hne_d]; ring
            have hH_d : HasDerivAt (fun s => (2 / delta) *
                (Real.arctan ((2 * g * s + d) / delta) - Real.arctan (d / delta)))
                (1 / (1 + d * t + g * t ^ 2)) t := by
              have hin : HasDerivAt (fun s => (2 * g * s + d) / delta) (2 * g / delta) t :=
                ((((hasDerivAt_id' t).const_mul (2 * g)).add_const d).div_const delta).congr_deriv
                  (by ring)
              refine ((hin.arctan.sub_const (Real.arctan (d / delta))).const_mul
                (2 / delta)).congr_deriv ?_
              rw [hden_eq]
              have hden_ne : (2 * g * t + d) ^ 2 + delta ^ 2 ≠ 0 := by positivity
              calc
                2 / delta * (1 / (((2 * g * t + d) ^ 2 + delta ^ 2) / delta ^ 2) * (2 * g / delta))
                    = (4 * g) / ((2 * g * t + d) ^ 2 + delta ^ 2) := by
                        field_simp [hne_d, hden_ne]; ring
                _ = 1 / (1 + d * t + g * t ^ 2) := by
                        rw [← h4]
                        calc
                          (4 * g) / (4 * g * (1 + d * t + g * t ^ 2))
                              = (4 * g * 1) / (4 * g * (1 + d * t + g * t ^ 2)) := by rw [mul_one]
                          _ = 1 / (1 + d * t + g * t ^ 2) :=
                                mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hg_pos.ne')
            refine ⟨hQ_pos, mul_pos (Real.rpow_pos_of_pos hQ_pos _) (Real.exp_pos _), hH_d, ?_⟩
            have hQ_d : HasDerivAt (fun s => 1 + d * s + g * s ^ 2) (d + 2 * g * t) t :=
              ((((hasDerivAt_id' t).const_mul d).const_add 1).add
                ((hasDerivAt_pow 2 t).const_mul g)).congr_deriv (by ring)
            have hrpow : HasDerivAt (fun s => (1 + d * s + g * s ^ 2) ^ (-(g + h) / (2 * g)))
                ((-(g + h) / (2 * g)) * (1 + d * t + g * t ^ 2) ^ (-(g + h) / (2 * g) - 1) *
                  (d + 2 * g * t)) t :=
              hasDerivAt_rpow_comp hQ_d hQ_pos
            have hexp := (hH_d.const_mul ((d * (g + h) - 2 * g * f) / (2 * g))).exp
            refine (hrpow.mul hexp).congr_deriv ?_
            have hrat : (-f - (g + h) * t) / (1 + d * t + g * t ^ 2) =
                ((-(g + h) / (2 * g)) * (d + 2 * g * t)) / (1 + d * t + g * t ^ 2) +
                ((d * (g + h) - 2 * g * f) / (2 * g)) * (1 / (1 + d * t + g * t ^ 2)) := by
              have hnum : (-f - (g + h) * t) =
                  (-(g + h) / (2 * g)) * (d + 2 * g * t) + ((d * (g + h) - 2 * g * f) / (2 * g)) := by
                field_simp [hg_pos.ne']; ring
              rw [hnum, add_div, mul_one_div]
            have hc := rpow_cancel_div (u_num := (-(g + h) / (2 * g)) * (d + 2 * g * t))
              (p := -(g + h) / (2 * g)) hQ_pos
            rw [hrat]
            linear_combination
              -Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) *
                ((2 / delta) * (Real.arctan ((2 * g * t + d) / delta) -
                  Real.arctan (d / delta)))) * hc
          · simp [shefferExplicitH, hg0, hdisc, not_lt.mpr hneg_disc.le]
          · simp [shefferExplicitA, hg0, hdisc, not_lt.mpr hneg_disc.le]

end AnalyticPart

end OMA.P_mo_389815

open OMA.S_mo_389815 OMA.P_mo_389815 in
theorem OMA.solution : type_of% @OMA.S_mo_389815.main := by
  refine ⟨?_, ?_⟩
  · intro A H hA hH0 hH1
    exact ⟨shefferPoly_monic_deg hA hH0 hH1, sheffer_threeTerm_iff hA hH0 hH1⟩
  · intro d f g h
    obtain ⟨r, hr, hsol, hH0, hA0⟩ := sheffer_analytic_exists d f g h
    refine ⟨r, hr, hsol, hH0, hA0, fun H₀ A₀ hH₀0 hA₀0 hode => ?_⟩
    exact analytic_ode_unique d f g h r hr (shefferExplicitH d g) (shefferExplicitA d f g h) H₀ A₀
      (fun t ht => (hsol t ht).1) (fun t ht => (hsol t ht).2.1) hH0 hA0 hH₀0 hA₀0
      (fun t ht => (hsol t ht).2.2.1) (fun t ht => (hsol t ht).2.2.2) hode

