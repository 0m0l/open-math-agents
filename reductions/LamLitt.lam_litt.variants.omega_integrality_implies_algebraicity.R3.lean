import FormalConjectures.LittProblems.«1»
import Mathlib

/-!
# The homogeneous constant-coefficient case of the Lam–Litt implication

A large prime obstructs ω-integrality for every nonconstant solution of `f′ = af`.
-/

-- Credit: @bigdegenenergy
namespace OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R3

open LamLitt PowerSeries

/-- The homogeneous constant-coefficient case needs no assumption on the supplied ODE. -/
def H1 : Prop :=
  ∀ (f : PowerSeries ℚ) (a : ℚ) (ω : Nat.Primes → ℤ),
    derivative ℚ f = C a * f →
    omegaSuperlinear ω → omegaIntegral ω (PowerSeries.coeff · f) →
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N

/-- The open remainder retains the regularity at the origin in the source ODE condition. -/
def H2 : Prop :=
  ∀ {n : ℕ} (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ)
    (ω : Nat.Primes → ℤ),
    IsSolutionOfAlgebraicODE n f g →
    (¬ ∃ a : ℚ, derivative ℚ f = C a * f) →
    (omegaSuperlinear ω ∧ omegaIntegral ω (PowerSeries.coeff · f)) →
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N

theorem main : H1 → H2 →
    type_of% @LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity := by
  intro h1 h2 n f g hODE ω hω
  by_cases h : ∃ a : ℚ, derivative ℚ f = C a * f
  · obtain ⟨a, ha⟩ := h
    exact h1 f a ω ha hω.1 hω.2
  · exact h2 f g ω hODE h hω

private lemma factorial_mul_coeff {f : PowerSeries ℚ} {a : ℚ}
    (h : derivative ℚ f = C a * f) (j : ℕ) :
    (Nat.factorial j : ℚ) * coeff j f = coeff 0 f * a ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj := congrArg (fun s : PowerSeries ℚ => coeff j s) h
    simp only [coeff_derivative, coeff_C_mul, ← Nat.cast_succ] at hj
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc
      _ = (Nat.factorial j : ℚ) * (coeff (j + 1) f * ((j + 1 : ℕ) : ℚ)) := by ring
      _ = a * ((Nat.factorial j : ℚ) * coeff j f) := by rw [hj]; ring
      _ = _ := by rw [ih]; ring

private lemma mul_den_coprime {p : ℕ} {x y : ℚ}
    (hx : Nat.Coprime x.den p) (hy : Nat.Coprime y.den p) :
    Nat.Coprime (x * y).den p :=
  (hx.mul_left hy).coprime_dvd_left (Rat.mul_den_dvd x y)

private lemma pow_den_coprime {p : ℕ} {x : ℚ}
    (hx : Nat.Coprime x.den p) (m : ℕ) : Nat.Coprime (x ^ m).den p := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact mul_den_coprime ih hx

private lemma inv_den_coprime {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0)
    (hlt : x.num.natAbs < p) : Nat.Coprime (x⁻¹).den p := by
  rw [Rat.den_inv_of_ne_zero hx]
  exact (hp.coprime_iff_not_dvd.mpr fun hd =>
    (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (by simpa using Rat.num_ne_zero.mpr hx) hd)).symm

private lemma eventually_index_le {ω : Nat.Primes → ℤ} (hω : omegaSuperlinear ω) :
    ∃ B : ℕ, ∀ p : Nat.Primes, B ≤ (p : ℕ) → ((p : ℕ) : ℤ) ≤ ω p := by
  have h := Filter.tendsto_atTop.mp hω (1 : ℝ)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp h)
  refine ⟨B, fun p hp => ?_⟩
  have hr : 1 ≤ (ω p : ℝ) / (p : ℝ) := hB (p : ℕ) hp p rfl
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
  have hr' := (le_div_iff₀ hp_pos).mp hr
  rw [one_mul] at hr'
  exact_mod_cast hr'

/-- At a sufficiently large prime, the coefficient recurrence would make `1/p`
p-integral if both the initial value and the scalar were nonzero. -/
private lemma scalar_or_initial_zero {f : PowerSeries ℚ} {a : ℚ} {ω : Nat.Primes → ℤ}
    (h : derivative ℚ f = C a * f) (hω : omegaSuperlinear ω)
    (hint : omegaIntegral ω (PowerSeries.coeff · f)) : a = 0 ∨ coeff 0 f = 0 := by
  by_contra! hn
  obtain ⟨B, hB⟩ := eventually_index_le hω
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes
    (B + a.num.natAbs + (coeff 0 f).num.natAbs + 1)
  let p : Nat.Primes := ⟨q, hprime⟩
  have hcoeff : Nat.Coprime (coeff q f).den q := hint p q (hB p (by change B ≤ q; omega))
  have ha_inv := inv_den_coprime hprime hn.1 (by omega)
  have hc_inv := inv_den_coprime hprime hn.2 (by omega)
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hprime.pos (le_refl q)
  have hkcop : Nat.Coprime (k : ℚ).den q := by simp
  have hcop := mul_den_coprime (mul_den_coprime hkcop hcoeff)
    (mul_den_coprime hc_inv (pow_den_coprime ha_inv q))
  have heq : ((k : ℚ) * coeff q f) * ((coeff 0 f)⁻¹ * (a⁻¹) ^ q) = (q : ℚ)⁻¹ := by
    have hrec := factorial_mul_coeff h q
    rw [hk, Nat.cast_mul] at hrec
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
    rw [show (q : ℚ)⁻¹ = 1 / (q : ℚ) from (one_div _).symm, eq_div_iff hq0]
    calc
      _ = ((q : ℚ) * (k : ℚ) * coeff q f) * ((coeff 0 f)⁻¹ * (a⁻¹) ^ q) := by ring
      _ = 1 := by
        rw [hrec, inv_pow]
        calc
          _ = (coeff 0 f * (coeff 0 f)⁻¹) * (a ^ q * (a ^ q)⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hn.2, mul_inv_cancel₀ (pow_ne_zero q hn.1), one_mul]
  rw [heq, Rat.inv_natCast_den_of_pos hprime.pos] at hcop
  exact hprime.ne_one (by simpa using hcop)

private lemma rat_mem_adjoin_den (x : ℚ) : x ∈ ℤAdjoinInvNat x.den := by
  have hinv : (1 / (x.den : ℚ)) ∈ ℤAdjoinInvNat x.den :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hnum : (x.num : ℚ) ∈ ℤAdjoinInvNat x.den := by
    exact (ℤAdjoinInvNat x.den).algebraMap_mem x.num
  have h := (ℤAdjoinInvNat x.den).mul_mem hnum hinv
  rwa [← div_eq_mul_one_div, Rat.num_div_den] at h

/-- The closed part of the reduction: all positive-degree coefficients vanish. -/
theorem homogeneous_case : H1 := by
  intro f a ω h hω hint
  have hz := scalar_or_initial_zero h hω hint
  refine ⟨(coeff 0 f).den, ?_⟩
  intro j
  cases j with
  | zero => exact rat_mem_adjoin_den _
  | succ j =>
    have hrec := factorial_mul_coeff h (j + 1)
    have hprod : (Nat.factorial (j + 1) : ℚ) * coeff (j + 1) f = 0 := by
      rcases hz with ha | hf
      · simpa [ha] using hrec
      · simpa [hf] using hrec
    have hfac : (Nat.factorial (j + 1) : ℚ) ≠ 0 := by positivity
    rw [(mul_eq_zero.mp hprod).resolve_left hfac]
    exact (ℤAdjoinInvNat (coeff 0 f).den).zero_mem

end OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R3
