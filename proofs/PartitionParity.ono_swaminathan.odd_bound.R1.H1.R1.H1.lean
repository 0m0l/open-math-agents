import OMAReductions.R_PartitionParity_ono_swaminathan_odd_bound_R1_H1_R1
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Twisted Borcherds product integrality and logarithmic derivative recurrence

Proves Ono-Swaminathan Proposition 7 for every squarefree `D > 1` with `D % 24 = 23`:
working in the cyclotomic field `K = CyclotomicField D ℚ`, we define the quadratic
Gauss sum `τ = ∑ a : (ZMod D)ˣ, jacobiSym a D * ζ^a`, show `τ^2 = -D`, and descend
the cyclotomic polynomials `P_+(X) = ∏_{χ(a)=1} (1 - ζ^a X)` and
`P_-(X) = ∏_{χ(a)=-1} (1 - ζ^a X)` into `ℤ[ω][X]` where `ω = (1 + τ)/2` satisfies
`ω^2 - ω + (D + 1)/4 = 0`. Taking the formal infinite product
`∏_{m coprime to 6} (P_-(X^m) / P_+(X^m))^{p((D m^2 + 1)/24)}` yields integral power
series `A, B : PowerSeries ℤ` with `A_0 = 1, B_0 = 0` satisfying the required
logarithmic-derivative recurrences.
-/

namespace OnoSwaminathanBorcherdsProof

open scoped BigOperators Classical Polynomial PowerSeries

/-! ## Quadratic integer ring `ℤ[ω]` with `ω^2 = ω - w` -/

private structure QuadInt (w : ℤ) where
  re : ℤ
  im : ℤ

namespace QuadInt

variable {w : ℤ}

private lemma ext' {x y : QuadInt w} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : Zero (QuadInt w) := ⟨⟨0, 0⟩⟩
private instance : One (QuadInt w) := ⟨⟨1, 0⟩⟩
private instance : Add (QuadInt w) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg (QuadInt w) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub (QuadInt w) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul (QuadInt w) :=
  ⟨fun x y => ⟨x.re * y.re - w * x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

@[simp] private lemma zero_re : (0 : QuadInt w).re = 0 := rfl
@[simp] private lemma zero_im : (0 : QuadInt w).im = 0 := rfl
@[simp] private lemma one_re : (1 : QuadInt w).re = 1 := rfl
@[simp] private lemma one_im : (1 : QuadInt w).im = 0 := rfl
@[simp] private lemma add_re (x y : QuadInt w) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : QuadInt w) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : QuadInt w) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : QuadInt w) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : QuadInt w) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : QuadInt w) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : QuadInt w) :
    (x * y).re = x.re * y.re - w * x.im * y.im := rfl
@[simp] private lemma mul_im (x y : QuadInt w) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

private instance : CommRing (QuadInt w) where
  add_assoc a b c := ext' (by simp [add_assoc]) (by simp [add_assoc])
  zero_add a := ext' (by simp) (by simp)
  add_zero a := ext' (by simp) (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext' (by simp) (by simp)
  add_comm a b := ext' (by simp [add_comm]) (by simp [add_comm])
  sub_eq_add_neg a b := ext' (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
  left_distrib a b c := ext' (by simp; ring) (by simp; ring)
  right_distrib a b c := ext' (by simp; ring) (by simp; ring)
  zero_mul a := ext' (by simp) (by simp)
  mul_zero a := ext' (by simp) (by simp)
  mul_assoc a b c := ext' (by simp; ring) (by simp; ring)
  one_mul a := ext' (by simp) (by simp)
  mul_one a := ext' (by simp) (by simp)
  mul_comm a b := ext' (by simp; ring) (by simp; ring)

private def emb {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 = ω - w) :
    QuadInt w →+* K where
  toFun z := (z.re : K) + (z.im : K) * ω
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Int.cast_sub, Int.cast_add, Int.cast_mul]
    linear_combination -(x.im : K) * (y.im : K) * hω
  map_zero' := by simp
  map_add' x y := by simp; ring

private lemma emb_injective {K : Type*} [Field K] [CharZero K] {ω : K} (hω : ω ^ 2 = ω - w)
    (hD : 0 < 4 * w - 1) : Function.Injective (emb ω hω) := by
  intro x y hxy
  have h0 : ((x.re - y.re : ℤ) : K) + ((x.im - y.im : ℤ) : K) * ω = 0 := by
    simp only [emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hxy
    push_cast; linear_combination hxy
  have him : x.im - y.im = 0 := by
    by_contra hne
    have hneK : ((x.im - y.im : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hne
    set a := x.re - y.re
    set b := x.im - y.im
    have hsq : ((2 * a + b) ^ 2 + (4 * w - 1) * b ^ 2 : ℤ) = 0 := by
      apply Int.cast_injective (α := K)
      push_cast
      have hτ : (2 * ω - 1) ^ 2 = -(4 * (w : K) - 1) := by linear_combination 4 * hω
      linear_combination (b : K) ^ 2 * hτ + 4 * ((a : K) + (b : K) - (b : K) * ω) * h0
    nlinarith [sq_nonneg (2 * a + b), sq_pos_of_ne_zero hne]
  have hre : x.re - y.re = 0 := by
    rw [him, Int.cast_zero, zero_mul, add_zero] at h0
    exact Int.cast_injective (α := K) (by simpa using h0)
  exact ext' (sub_eq_zero.mp hre) (sub_eq_zero.mp him)

private lemma emb_mul_tau {K : Type*} [Field K] [CharZero K] {ω : K} (hω : ω ^ 2 = ω - w)
    (z : QuadInt w) :
    emb ω hω z * (2 * ω - 1) = emb ω hω ⟨-z.re - 2 * w * z.im, 2 * z.re + z.im⟩ := by
  simp only [emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  push_cast
  linear_combination 2 * (z.im : K) * hω

end QuadInt

/-! ## Power series substitution `f(X) ↦ f(X^m)` and logarithmic derivative -/

private noncomputable def substPow {R : Type*} [CommRing R] (m : ℕ) (hm : 0 < m) :
    R⟦X⟧ →+* R⟦X⟧ where
  toFun f := PowerSeries.mk fun k => if m ∣ k then PowerSeries.coeff (k / m) f else 0
  map_one' := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases hd : m ∣ k
      · obtain ⟨q, rfl⟩ := hd
        have hq : q ≠ 0 := fun hz => h0 (by simp [hz])
        simp [Nat.mul_div_cancel_left q hm, hq, h0]
      · simp [hd, h0]
  map_mul' f g := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hd : m ∣ k
    · obtain ⟨q, rfl⟩ := hd
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left q hm, PowerSeries.coeff_mul]
      symm
      simp_rw [PowerSeries.coeff_mk, ite_mul, zero_mul]
      rw [← Finset.sum_filter (p := fun p : ℕ × ℕ => m ∣ p.1)]
      refine Finset.sum_bij (fun p _ => (p.1 / m, p.2 / m)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
        obtain ⟨r, hr⟩ := h.2
        have hrq : r ≤ q := by nlinarith
        have hb : m ∣ b := ⟨q - r, by zify [hrq] at h ⊢; nlinarith⟩
        obtain ⟨s, hs⟩ := hb
        have : r + s = q := by nlinarith
        simp [hr, hs, Nat.mul_div_cancel_left _ hm, this]
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h₁ h₂
        have ha₁ := Nat.mul_div_cancel' h₁.2
        have ha₂ := Nat.mul_div_cancel' h₂.2
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        have haeq : a₁ = a₂ := by rw [← ha₁, ← ha₂, h1]
        exact Prod.ext haeq (by omega)
      · intro ⟨r, s⟩ h
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
        refine ⟨(m * r, m * s), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, dvd_mul_right, and_true]
          nlinarith
        · simp [Nat.mul_div_cancel_left _ hm]
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h
        obtain ⟨r, hr⟩ := h.2
        have hrq : r ≤ q := by nlinarith
        have hb : m ∣ b := ⟨q - r, by zify [hrq] at h ⊢; nlinarith⟩
        simp [hb]
    · simp only [hd, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun ⟨a, b⟩ h => ?_
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h
      have h' : a () + b () = k := by simpa using congrArg (fun g : Unit →₀ ℕ => g ()) h
      change (if m ∣ a () then PowerSeries.coeff (a () / m) f else 0) *
        (if m ∣ b () then PowerSeries.coeff (b () / m) g else 0) = 0
      by_cases ha : m ∣ a ()
      · have hb : ¬ m ∣ b () := fun hb => hd (by rw [← h']; exact dvd_add ha hb)
        rw [if_neg hb, mul_zero]
      · rw [if_neg ha, zero_mul]
  map_zero' := by ext k; simp [PowerSeries.coeff_mk]
  map_add' f g := by
    ext k; simp only [map_add, PowerSeries.coeff_mk]
    split_ifs <;> simp

private lemma substPow_coeff {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (substPow m hm f) =
      if m ∣ k then PowerSeries.coeff (k / m) f else 0 := by
  simp only [substPow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

private lemma substPow_C {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (c : R) :
    substPow m hm (PowerSeries.C c) = PowerSeries.C c := by
  ext k
  rw [substPow_coeff]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hd : m ∣ k
    · obtain ⟨q, rfl⟩ := hd
      have hq : q ≠ 0 := fun h => h0 (by simp [h])
      simp [Nat.mul_div_cancel_left q hm, PowerSeries.coeff_C, hq, h0]
    · simp [PowerSeries.coeff_C, hd, h0]

private lemma substPow_X {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    substPow m hm (PowerSeries.X : R⟦X⟧) = PowerSeries.X ^ m := by
  ext k
  rw [substPow_coeff, PowerSeries.coeff_X_pow]
  by_cases hkm : k = m
  · subst hkm; simp [Nat.div_self hm]
  · by_cases hd : m ∣ k
    · obtain ⟨q, rfl⟩ := hd
      have hq1 : q ≠ 1 := fun h => hkm (by simp [h])
      simp [Nat.mul_div_cancel_left q hm, PowerSeries.coeff_X, hq1, hkm]
    · simp [hd, hkm]

private lemma substPow_constantCoeff {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (substPow m hm f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, substPow_coeff]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private lemma substPow_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (hm : 0 < m) (f : R⟦X⟧) :
    PowerSeries.map φ (substPow m hm f) = substPow m hm (PowerSeries.map φ f) := by
  ext k
  simp only [PowerSeries.coeff_map, substPow_coeff]
  split_ifs <;> simp

/-- `X * d/dX` as a linear map on `R⟦X⟧`. -/
private noncomputable def eulerOp {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.X * PowerSeries.derivative R f

private lemma coeff_eulerOp {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (eulerOp f) = (n : R) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [eulerOp, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [eulerOp, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

private lemma eulerOp_one {R : Type*} [CommRing R] : eulerOp (1 : R⟦X⟧) = 0 := by
  ext n; rw [coeff_eulerOp]; cases n <;> simp [PowerSeries.coeff_one]

private lemma eulerOp_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  simp only [eulerOp, Derivation.leibniz, smul_eq_mul]
  ring

private lemma eulerOp_pow {R : Type*} [CommRing R] (f : R⟦X⟧) (k : ℕ) :
    eulerOp (f ^ k) = (k : R) • (f ^ (k - 1) * eulerOp f) := by
  rw [eulerOp, PowerSeries.derivative_pow]
  rw [show (k : R) • (f ^ (k - 1) * eulerOp f) =
      PowerSeries.C (k : R) * (f ^ (k - 1) * (PowerSeries.X * PowerSeries.derivative R f)) by
    simp [eulerOp, Algebra.smul_def]]
  simp only [map_natCast, nsmul_eq_mul]
  ring

private lemma eulerOp_log_deriv_mul {R : Type*} [CommRing R] {f g lf lg : R⟦X⟧}
    (hf : eulerOp f = f * lf) (hg : eulerOp g = g * lg) :
    eulerOp (f * g) = (f * g) * (lf + lg) := by
  rw [eulerOp_mul, hf, hg]; ring

private lemma eulerOp_log_deriv_inv {R : Type*} [CommRing R] {f lf : R⟦X⟧}
    (hu : IsUnit f) (hf : eulerOp f = f * lf) :
    eulerOp ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * (-lf) := by
  have h1 : eulerOp (f * ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 0 := by
    rw [hu.mul_val_inv, eulerOp_one]
  rw [eulerOp_mul, hf] at h1
  have h2 : f * eulerOp ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = -(f * lf * ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) :=
    eq_neg_of_add_eq_zero_right h1
  have h3 := congrArg (fun x => ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * x) h2
  simp only [← mul_assoc, hu.val_inv_mul, one_mul] at h3
  have hcancel : ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * f = 1 := hu.val_inv_mul
  rw [h3]
  calc ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * -(f * lf * ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
      = -((((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * f) * lf * ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by ring
    _ = ((hu.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * -lf := by rw [hcancel]; ring

private lemma eulerOp_log_deriv_pow {R : Type*} [CommRing R] {f lf : R⟦X⟧}
    (hf : eulerOp f = f * lf) (k : ℕ) :
    eulerOp (f ^ k) = f ^ k * (PowerSeries.C (k : R) * lf) := by
  induction k with
  | zero => simp [eulerOp_one]
  | succ k ih =>
    rw [pow_succ, eulerOp_log_deriv_mul ih hf]
    push_cast; simp only [map_add, map_one]; ring

private lemma eulerOp_log_deriv_prod {R ι : Type*} [CommRing R] (s : Finset ι)
    (f lf : ι → R⟦X⟧) (h : ∀ i ∈ s, eulerOp (f i) = f i * lf i) :
    eulerOp (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * (∑ i ∈ s, lf i) := by
  induction s using Finset.induction_on with
  | empty => simp [eulerOp_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact eulerOp_log_deriv_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma eulerOp_linear_factor {K : Type*} [Field K] (α : K) (m : ℕ) (hm : 0 < m) :
    let f : K⟦X⟧ := 1 - PowerSeries.C α * PowerSeries.X ^ m
    let l : K⟦X⟧ := PowerSeries.mk fun k => if 0 < k ∧ m ∣ k then -(m : K) * α ^ (k / m) else 0
    eulerOp f = f * l := by
  intro f l
  ext k
  rw [coeff_eulerOp, PowerSeries.coeff_mul]
  by_cases hk0 : k = 0
  · subst hk0; simp [f, l, PowerSeries.coeff_zero_eq_constantCoeff]
  · have hfk : PowerSeries.coeff k f = if k = m then -α else 0 := by
      simp only [f, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, hk0, ↓reduceIte, zero_sub]
      split_ifs <;> simp
    have hlhs : (k : K) * PowerSeries.coeff k f = if k = m then -(m : K) * α else 0 := by
      rw [hfk]; split_ifs with h <;> [subst h; skip] <;> ring
    rw [hlhs]
    -- Expand sum over antidiagonal using f = 1 - C α * X^m
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 l =
        PowerSeries.coeff k l -
          if m ≤ k then α * PowerSeries.coeff (k - m) l else 0 := by
      have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 l =
            (if p.1 = 0 then PowerSeries.coeff p.2 l else 0) -
            (if p.1 = m then α * PowerSeries.coeff p.2 l else 0) := by
        intro ⟨a, b⟩ _
        simp only [f, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (0, k)]
        · simp
        · intro ⟨a, b⟩ hab hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          have ha : a ≠ 0 := fun h => hne (Prod.ext h (by omega))
          simp [ha]
        · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
      · by_cases hmk : m ≤ k
        · rw [if_pos hmk, Finset.sum_eq_single (m, k - m)]
          · simp
          · intro ⟨a, b⟩ hab hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
            have ha : a ≠ m := fun h => hne (Prod.ext h (by omega))
            simp [ha]
          · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
        · rw [if_neg hmk]
          refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          simp [show a ≠ m by omega]
    rw [hsum]
    simp only [l, PowerSeries.coeff_mk]
    by_cases hkm : k = m
    · subst hkm
      simp [hm, Nat.div_self hm]
    · by_cases hd : m ∣ k
      · obtain ⟨q, rfl⟩ := hd
        have hq2 : 2 ≤ q := by
          have hq0 : q ≠ 0 := fun h => hk0 (by simp [h])
          have hq1 : q ≠ 1 := fun h => hkm (by simp [h])
          omega
        have hle : m ≤ m * q := by nlinarith
        have hsub : m * q - m = m * (q - 1) := by
          cases q with | zero => omega | succ q' => simp [Nat.mul_succ]
        rw [if_neg hkm, if_pos ⟨by nlinarith, dvd_mul_right m q⟩, if_pos hle,
            hsub, if_pos ⟨Nat.mul_pos hm (by omega), dvd_mul_right m (q - 1)⟩]
        simp only [Nat.mul_div_cancel_left _ hm]
        have hpow : α ^ q = α * α ^ (q - 1) := by
          cases q with | zero => omega | succ q' => rw [pow_succ', Nat.add_sub_cancel]
        rw [hpow]; ring
      · rw [if_neg hkm, if_neg (fun h => hd h.2)]
        by_cases hle : m ≤ k
        · rw [if_pos hle, if_neg (fun h => hd (by
            have := dvd_add (dvd_refl m) h.2
            rwa [Nat.add_sub_cancel' hle] at this))]
          ring
        · rw [if_neg hle]; ring

/-! ## Quadratic Gauss sums for odd squarefree moduli -/

private lemma prim_pow_modEq {K : Type*} [CommMonoidWithZero K] {ξ : K} {n a b : ℕ}
    (hξ : IsPrimitiveRoot ξ n) (h : a ≡ b [MOD n]) : ξ ^ a = ξ ^ b := by
  rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, pow_add, pow_add,
      pow_mul, pow_mul, hξ.pow_eq_one, one_pow, one_pow, one_mul, one_mul, h]

private lemma sum_jacobi_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hodd : p ≠ 2) :
    ∑ a : (ZMod p)ˣ, jacobiSym (a.val.val : ℤ) p = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcast : ∀ a : (ZMod p)ˣ, jacobiSym (a.val.val : ℤ) p = legendreSym p (a.val.val : ℤ) :=
    fun a => (jacobiSym.legendreSym.to_jacobiSym p (a.val.val : ℤ)).symm
  simp_rw [hcast]
  have heq : ∑ a : (ZMod p)ˣ, legendreSym p (a.val.val : ℤ) =
      ∑ x : ZMod p, legendreSym p (x.val : ℤ) := by
    symm
    have h0 : legendreSym p ((0 : ZMod p).val : ℤ) = 0 := by simp [legendreSym.at_zero]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), h0, add_zero]
    refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.mem_erase.mp hx).1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ h; exact congrArg Units.val h
    · intro u _; exact ⟨u.val, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩
    · intro x _; rfl
  rw [heq]
  have hsum : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 :=
    quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact hodd)
  convert hsum using 1
  refine Finset.sum_congr rfl fun x _ => ?_
  change quadraticChar (ZMod p) ((x.val : ℤ) : ZMod p) = quadraticChar (ZMod p) x
  simp

private lemma gauss_sum_eval_prime {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hodd : p ≠ 2) {ξ : K} (hξ : IsPrimitiveRoot ξ p) (k : ℕ) :
    let τ : K := ∑ a : (ZMod p)ˣ, (jacobiSym (a.val.val : ℤ) p : K) * ξ ^ a.val.val
    ∑ a : (ZMod p)ˣ, (jacobiSym (a.val.val : ℤ) p : K) * ξ ^ (k * a.val.val) =
      (jacobiSym (k : ℤ) p : K) * τ := by
  intro τ
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hdiv : p ∣ k
  · have hjac : jacobiSym (k : ℤ) p = 0 := by
      have : (k : ℤ) % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr hdiv)
      rw [jacobiSym.mod_left, this, jacobiSym.zero_left hp.one_lt]
    rw [hjac, Int.cast_zero, zero_mul]
    have hpow : ∀ a : (ZMod p)ˣ, ξ ^ (k * a.val.val) = 1 := by
      intro a
      obtain ⟨q, rfl⟩ := hdiv
      rw [show p * q * a.val.val = p * (q * a.val.val) by ring, pow_mul, hξ.pow_eq_one, one_pow]
    simp_rw [hpow, mul_one, ← Int.cast_sum, sum_jacobi_prime hp hodd, Int.cast_zero]
  · have hcop : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr hdiv).symm
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime k hcop
    have hjac_ne : jacobiSym (k : ℤ) p = 1 ∨ jacobiSym (k : ℤ) p = -1 :=
      jacobiSym.eq_one_or_neg_one (by exact_mod_cast hcop)
    have hsq : (jacobiSym (k : ℤ) p : K) * (jacobiSym (k : ℤ) p : K) = 1 := by
      rcases hjac_ne with h | h <;> rw [h] <;> norm_num
    have hreindex : ∑ a : (ZMod p)ˣ, (jacobiSym (a.val.val : ℤ) p : K) * ξ ^ (k * a.val.val) =
        ∑ b : (ZMod p)ˣ, (jacobiSym ((u⁻¹ * b).val.val : ℤ) p : K) * ξ ^ b.val.val := by
      refine Finset.sum_bij (fun a _ => u * a) (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => mul_left_cancel h)
        (fun b _ => ⟨u⁻¹ * b, Finset.mem_univ _, mul_inv_cancel_left u b⟩) ?_
      intro a _
      simp only [inv_mul_cancel_left]
      congr 1
      have hmod : k * a.val.val ≡ (u * a).val.val [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp [u]
      exact prim_pow_modEq hξ hmod
    rw [hreindex]
    have hterm : ∀ b : (ZMod p)ˣ,
        (jacobiSym ((u⁻¹ * b).val.val : ℤ) p : K) =
          (jacobiSym (k : ℤ) p : K) * (jacobiSym (b.val.val : ℤ) p : K) := by
      intro b
      have hmul : jacobiSym (k : ℤ) p * jacobiSym ((u⁻¹ * b).val.val : ℤ) p =
          jacobiSym (b.val.val : ℤ) p := by
        rw [← jacobiSym.mul_left]
        apply jacobiSym.mod_left'
        exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by
          haveI : Fact p.Prime := ⟨hp⟩
          push_cast
          have hne : (k : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime k p).mpr hcop).ne_zero
          simp [u, ZMod.coe_unitOfCoprime, mul_inv_cancel_left₀ hne])
      have := congrArg (fun x : ℤ => (jacobiSym (k : ℤ) p : K) * (x : K)) hmul
      simp only [Int.cast_mul] at this
      rw [← mul_assoc, hsq, one_mul] at this
      exact this
    simp_rw [hterm, mul_assoc, ← Finset.mul_sum]
    rfl

private lemma gauss_sum_sq_prime {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hodd : p ≠ 2) {ξ : K} (hξ : IsPrimitiveRoot ξ p) :
    (∑ a : (ZMod p)ˣ, (jacobiSym (a.val.val : ℤ) p : K) * ξ ^ a.val.val) ^ 2 =
      (-1 : K) ^ ((p - 1) / 2) * (p : K) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [sq, Finset.sum_mul_sum]
  -- Reindex (a, b) ↦ (a, a * c)
  have hreindex : ∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ,
      ((jacobiSym (a.val.val : ℤ) p : K) * ξ ^ a.val.val) *
      ((jacobiSym (b.val.val : ℤ) p : K) * ξ ^ b.val.val) =
      ∑ c : (ZMod p)ˣ, (jacobiSym (c.val.val : ℤ) p : K) *
        ∑ a : (ZMod p)ˣ, ξ ^ (a.val.val + (a * c).val.val) := by
    calc ∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ, _
        = ∑ a : (ZMod p)ˣ, ∑ c : (ZMod p)ˣ,
            ((jacobiSym (a.val.val : ℤ) p : K) * ξ ^ a.val.val) *
            ((jacobiSym ((a * c).val.val : ℤ) p : K) * ξ ^ (a * c).val.val) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          symm
          exact Finset.sum_bij (fun c _ => a * c) (fun _ _ => Finset.mem_univ _)
            (fun c₁ _ c₂ _ h => mul_left_cancel h)
            (fun b _ => ⟨a⁻¹ * b, Finset.mem_univ _, mul_inv_cancel_left a b⟩)
            (fun _ _ => rfl)
      _ = ∑ a : (ZMod p)ˣ, ∑ c : (ZMod p)ˣ,
            (jacobiSym (c.val.val : ℤ) p : K) * ξ ^ (a.val.val + (a * c).val.val) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          have hjac : jacobiSym (a.val.val : ℤ) p * jacobiSym ((a * c).val.val : ℤ) p =
              jacobiSym (c.val.val : ℤ) p := by
            have h1 : jacobiSym ((a * c).val.val : ℤ) p =
                jacobiSym (a.val.val : ℤ) p * jacobiSym (c.val.val : ℤ) p := by
              rw [← jacobiSym.mul_left]
              apply jacobiSym.mod_left'
              exact Int.ModEq.eq ((ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp))
            rw [h1, ← mul_assoc]
            have hsq : jacobiSym (a.val.val : ℤ) p * jacobiSym (a.val.val : ℤ) p = 1 := by
              rcases jacobiSym.eq_one_or_neg_one
                  (by exact_mod_cast ZMod.val_coe_unit_coprime a : Int.gcd (a.val.val : ℤ) p = 1) with
                h | h <;> rw [h] <;> norm_num
            rw [hsq, one_mul]
          rw [pow_add]
          have hjacK : (jacobiSym (a.val.val : ℤ) p : K) * (jacobiSym ((a * c).val.val : ℤ) p : K) =
              (jacobiSym (c.val.val : ℤ) p : K) := by exact_mod_cast hjac
          linear_combination hjacK * ξ ^ a.val.val * ξ ^ (a * c).val.val
      _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [hreindex]
  have hinner : ∀ c : (ZMod p)ˣ,
      ∑ a : (ZMod p)ˣ, ξ ^ (a.val.val + (a * c).val.val) =
        if c = -1 then (p : K) - 1 else -1 := by
    intro c
    have hsum_eq : ∑ a : (ZMod p)ˣ, ξ ^ (a.val.val + (a * c).val.val) =
        ∑ a : (ZMod p)ˣ, (ξ ^ (1 + c.val.val)) ^ a.val.val := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← pow_mul]
      apply prim_pow_modEq hξ
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [mul_comm, add_mul, mul_add]
    rw [hsum_eq]
    by_cases hc : c = -1
    · rw [if_pos hc]
      have h1 : ξ ^ (1 + c.val.val) = 1 := by
        rw [hc]
        have hmod : 1 + ((-1 : (ZMod p)ˣ).val.val) ≡ 0 [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff]; simp
        simpa using prim_pow_modEq hξ hmod
      rw [h1]
      simp [ZMod.card_units, Nat.totient_prime hp, Nat.cast_sub hp.pos]
    · rw [if_neg hc]
      have h1_ne : ξ ^ (1 + c.val.val) ≠ 1 := by
        intro h1
        have hdvd : p ∣ 1 + c.val.val := (hξ.pow_eq_one_iff_dvd _).mp h1
        have hz : (1 : ZMod p) + c.val = 0 := by
          have := (ZMod.natCast_eq_zero_iff (1 + c.val.val) p).mpr hdvd
          simpa using this
        apply hc; apply Units.ext
        change c.val = -1
        linear_combination hz
      have htot : ∑ x : ZMod p, (ξ ^ (1 + c.val.val)) ^ x.val = 0 := by
        have : ∑ x : ZMod p, (ξ ^ (1 + c.val.val)) ^ x.val =
            ∑ i ∈ Finset.range p, (ξ ^ (1 + c.val.val)) ^ i := by
          refine Finset.sum_bij (fun x _ => x.val)
            (fun x _ => Finset.mem_range.mpr x.val_lt)
            (fun x₁ _ x₂ _ h => ZMod.val_injective p h)
            (fun i hi => ⟨(i : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
            (fun _ _ => rfl)
        rw [this, geom_sum_eq h1_ne, ← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow,
            sub_self, zero_div]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))] at htot
      have h0 : (ξ ^ (1 + c.val.val)) ^ (0 : ZMod p).val = 1 := by simp
      rw [h0] at htot
      have hbij : ∑ a : (ZMod p)ˣ, (ξ ^ (1 + c.val.val)) ^ a.val.val =
          ∑ x ∈ Finset.univ.erase (0 : ZMod p), (ξ ^ (1 + c.val.val)) ^ x.val := by
        refine Finset.sum_bij (fun a _ => a.val)
          (fun a _ => Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩)
          (fun a₁ _ a₂ _ h => Units.ext h)
          (fun x hx => ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]; linear_combination htot
  simp_rw [hinner]
  have hsplit : ∑ c : (ZMod p)ˣ, (jacobiSym (c.val.val : ℤ) p : K) * (if c = -1 then (p : K) - 1 else -1) =
      (jacobiSym ((-1 : (ZMod p)ˣ).val.val : ℤ) p : K) * (p : K) -
        ∑ c : (ZMod p)ˣ, (jacobiSym (c.val.val : ℤ) p : K) := by
    calc ∑ c : (ZMod p)ˣ, (jacobiSym (c.val.val : ℤ) p : K) * (if c = -1 then (p : K) - 1 else -1)
        = ∑ c : (ZMod p)ˣ, ((if c = -1 then (jacobiSym (c.val.val : ℤ) p : K) * (p : K) else 0) -
            (jacobiSym (c.val.val : ℤ) p : K)) := by
          refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (-1)]; simp
  rw [hsplit, ← Int.cast_sum, sum_jacobi_prime hp hodd, Int.cast_zero, sub_zero]
  congr 1
  have hneg1 : jacobiSym ((-1 : (ZMod p)ˣ).val.val : ℤ) p = jacobiSym (-1) p := by
    apply jacobiSym.mod_left'
    exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp)
  rw [hneg1, jacobiSym.at_neg_one (hp.odd_of_ne_two hodd)]
  push_cast
  have hchi : (ZMod.χ₄ p : K) = (-1 : K) ^ ((p - 1) / 2) := by
    have h4 := hp.odd_of_ne_two hodd
    have hcases : p % 4 = 1 ∨ p % 4 = 3 := by
      have : p % 2 = 1 := Nat.odd_iff.mp h4; omega
    rcases hcases with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1]
      have hev : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
      simp [hev.neg_one_pow]
    · rw [ZMod.χ₄_nat_three_mod_four h3]
      have hodd' : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
      simp [hodd'.neg_one_pow]
  exact hchi

private lemma gauss_sum_eval_and_sq {K : Type*} [Field K] [CharZero K] :
    ∀ {m : ℕ} [NeZero m], Odd m → Squarefree m →
      ∀ {ξ : K}, IsPrimitiveRoot ξ m →
        let τ : K := ∑ a : (ZMod m)ˣ, (jacobiSym (a.val.val : ℤ) m : K) * ξ ^ a.val.val
        (∀ k : ℕ, ∑ a : (ZMod m)ˣ, (jacobiSym (a.val.val : ℤ) m : K) * ξ ^ (k * a.val.val) =
          (jacobiSym (k : ℤ) m : K) * τ) ∧
        τ ^ 2 = (-1 : K) ^ ((m - 1) / 2) * (m : K) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm_nz hm_odd hm_sf ξ hξ τ
    by_cases hm1 : m = 1
    · subst hm1
      have hτ : τ = 1 := by
        have huniq : Finset.univ = ({1} : Finset (ZMod 1)ˣ) := by
          ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim u 1
        have hval : (1 : (ZMod 1)ˣ).val.val = 0 := rfl
        dsimp only [τ]
        rw [huniq, Finset.sum_singleton, hval]
        simp [jacobiSym.one_right]
      constructor
      · intro k
        have huniq : Finset.univ = ({1} : Finset (ZMod 1)ˣ) := by
          ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim u 1
        have hval : (1 : (ZMod 1)ˣ).val.val = 0 := rfl
        rw [huniq, Finset.sum_singleton, hval, hτ]
        simp [jacobiSym.one_right]
      · simp [hτ]
    · have hm_gt1 : 1 < m := by
        have : 0 < m := hm_odd.pos; omega
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp_odd : p ≠ 2 := fun h2 => by
        rw [h2] at hp_dvd
        have := Nat.odd_iff.mp hm_odd
        omega
      set m' := m / p
      have hm_eq : m = p * m' := (Nat.mul_div_cancel' hp_dvd).symm
      have hm'_odd : Odd m' := by
        rw [hm_eq] at hm_odd; exact (Nat.odd_mul.mp hm_odd).2
      have hm'_sf : Squarefree m' :=
        hm_sf.squarefree_of_dvd (by rw [hm_eq]; exact dvd_mul_left m' p)
      have hcop : Nat.Coprime p m' := by
        by_contra hnc
        have hd : p ∣ m' := by by_contra hnd; exact hnc (hp.coprime_iff_not_dvd.mpr hnd)
        have hsq : p * p ∣ m := by rw [hm_eq]; exact mul_dvd_mul_left p hd
        exact absurd (hm_sf p hsq) hp.not_isUnit
      have hm'_lt : m' < m := Nat.div_lt_self hm_odd.pos hp.one_lt
      by_cases hm'1 : m' = 1
      · have hmp : m = p := by rw [hm_eq, hm'1, mul_one]
        dsimp only [τ]
        revert hξ hm_nz
        rw [hmp]
        intro _ hξ
        exact ⟨gauss_sum_eval_prime hp hp_odd hξ, gauss_sum_sq_prime hp hp_odd hξ⟩
      · -- CRT factorization: m = p * m'
        haveI : NeZero m := ⟨hm_odd.pos.ne'⟩
        haveI : NeZero p := ⟨hp.ne_zero⟩
        haveI : NeZero m' := ⟨hm'_odd.pos.ne'⟩
        let e : (ZMod m)ˣ ≃* (ZMod p)ˣ × (ZMod m')ˣ :=
          (Units.mapEquiv ((ZMod.ringEquivCongr hm_eq).trans (ZMod.chineseRemainder hcop)).toMulEquiv).trans
            MulEquiv.prodUnits
        let ξ₁ : K := ξ ^ m'
        let ξ₂ : K := ξ ^ p
        have hξ₁ : IsPrimitiveRoot ξ₁ p := by
          have : m = m' * p := by linarith
          exact hξ.pow (by omega) (by linarith)
        have hξ₂ : IsPrimitiveRoot ξ₂ m' := hξ.pow (by omega) hm_eq
        let τ₁ : K := ∑ a₁ : (ZMod p)ˣ, (jacobiSym (a₁.val.val : ℤ) p : K) * ξ₁ ^ a₁.val.val
        let τ₂ : K := ∑ a₂ : (ZMod m')ˣ, (jacobiSym (a₂.val.val : ℤ) m' : K) * ξ₂ ^ a₂.val.val
        have heval₁ := gauss_sum_eval_prime hp hp_odd hξ₁
        have hsq₁ := gauss_sum_sq_prime hp hp_odd hξ₁
        have ⟨heval₂, hsq₂⟩ := ih m' hm'_lt hm'_odd hm'_sf hξ₂
        -- Key identity: for any k, the sum over (ZMod m)ˣ factors via CRT!
        have hfact : ∀ k : ℕ,
            ∑ a : (ZMod m)ˣ, (jacobiSym (a.val.val : ℤ) m : K) * ξ ^ (k * a.val.val) =
              (jacobiSym (m' : ℤ) p : K) * (jacobiSym (p : ℤ) m' : K) *
              (jacobiSym (k : ℤ) m : K) * τ₁ * τ₂ := by
          intro k
          let u : ℕ := (m' : ZMod p)⁻¹.val
          let v : ℕ := (p : ZMod m')⁻¹.val
          have hiu : IsUnit (m' : ZMod p) := (ZMod.isUnit_iff_coprime m' p).mpr hcop.symm
          have hiv : IsUnit (p : ZMod m') := (ZMod.isUnit_iff_coprime p m').mpr hcop
          have hju_sq : jacobiSym (m' : ℤ) p * jacobiSym (u : ℤ) p = 1 := by
            rw [← jacobiSym.mul_left]
            have hmod : (m' : ℤ) * (u : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
              rw [← ZMod.intCast_eq_intCast_iff]; simp [u]
              haveI : Fact p.Prime := ⟨hp⟩
              exact mul_inv_cancel₀ hiu.ne_zero
            rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
          have hjv_sq : jacobiSym (p : ℤ) m' * jacobiSym (v : ℤ) m' = 1 := by
            rw [← jacobiSym.mul_left]
            have hmod : (p : ℤ) * (v : ℤ) ≡ 1 [ZMOD (m' : ℤ)] := by
              rw [← ZMod.intCast_eq_intCast_iff]; simp [v]
              exact ZMod.mul_inv_of_unit (p : ZMod m') hiv
            rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
          have hju_eq : jacobiSym (u : ℤ) p = jacobiSym (m' : ℤ) p := by
            have h1 : jacobiSym (m' : ℤ) p = 1 ∨ jacobiSym (m' : ℤ) p = -1 :=
              jacobiSym.eq_one_or_neg_one (by exact_mod_cast hcop.symm)
            rcases h1 with h | h <;> rw [h] at hju_sq ⊢ <;> linarith
          have hjv_eq : jacobiSym (v : ℤ) m' = jacobiSym (p : ℤ) m' := by
            have h1 : jacobiSym (p : ℤ) m' = 1 ∨ jacobiSym (p : ℤ) m' = -1 :=
              jacobiSym.eq_one_or_neg_one (by exact_mod_cast hcop)
            rcases h1 with h | h <;> rw [h] at hjv_sq ⊢ <;> linarith
          have hcrt_val : ∀ a : (ZMod m)ˣ,
              ξ ^ (k * a.val.val) =
                ξ₁ ^ ((k * u) * (e a).1.val.val) * ξ₂ ^ ((k * v) * (e a).2.val.val) := by
            intro a
            simp only [ξ₁, ξ₂, ← pow_mul, ← pow_add]
            apply prim_pow_modEq hξ
            rw [← ZMod.natCast_eq_natCast_iff]
            have hcong : (a.val.val : ZMod m) =
                ((m' * u * (e a).1.val.val + p * v * (e a).2.val.val : ℕ) : ZMod m) := by
              let hcr := (ZMod.ringEquivCongr hm_eq).trans (ZMod.chineseRemainder hcop)
              have hcast_eq_nat : ∀ k : ℕ, hcr (k : ZMod m) = ((k : ZMod p), (k : ZMod m')) := by
                intro k
                dsimp only [hcr, RingEquiv.trans_apply]
                rw [map_natCast, map_natCast]
                exact Prod.ext (by simp) (by simp)
              have he1 : (e a).1.val = (a.val.val : ZMod p) := by
                have := hcast_eq_nat a.val.val
                rw [ZMod.natCast_zmod_val] at this
                exact congrArg Prod.fst this
              have he2 : (e a).2.val = (a.val.val : ZMod m') := by
                have := hcast_eq_nat a.val.val
                rw [ZMod.natCast_zmod_val] at this
                exact congrArg Prod.snd this
              apply hcr.injective
              have hL := hcast_eq_nat a.val.val
              have hR := hcast_eq_nat (m' * u * (e a).1.val.val + p * v * (e a).2.val.val)
              rw [hL, hR]
              refine Prod.ext ?_ ?_
              · haveI : Fact p.Prime := ⟨hp⟩
                push_cast
                rw [ZMod.natCast_self p, zero_mul, zero_mul, add_zero, ← he1]
                rw [show (m' : ZMod p) * (u : ZMod p) = 1 by
                  rw [show (u : ZMod p) = (m' : ZMod p)⁻¹ from ZMod.natCast_zmod_val _]
                  exact mul_inv_cancel₀ hiu.ne_zero, one_mul, ZMod.natCast_zmod_val]
              · push_cast
                rw [ZMod.natCast_self m', zero_mul, zero_mul, zero_add, ← he2]
                rw [show (p : ZMod m') * (v : ZMod m') = 1 by
                  rw [show (v : ZMod m') = (p : ZMod m')⁻¹ from ZMod.natCast_zmod_val _]
                  exact ZMod.mul_inv_of_unit (p : ZMod m') hiv, one_mul, ZMod.natCast_zmod_val]
            push_cast at hcong ⊢
            rw [hcong]; ring
          have hjac_split : ∀ a : (ZMod m)ˣ,
              jacobiSym (a.val.val : ℤ) m =
                jacobiSym ((e a).1.val.val : ℤ) p * jacobiSym ((e a).2.val.val : ℤ) m' := by
            intro a
            let hcr := (ZMod.ringEquivCongr hm_eq).trans (ZMod.chineseRemainder hcop)
            have hcast_eq : ∀ z : ZMod m, hcr z = ((z.val : ZMod p), (z.val : ZMod m')) := by
              intro z
              have h1 : ZMod.ringEquivCongr hm_eq z = (z.val : ZMod (p * m')) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val z]
                exact map_natCast _ _
              dsimp only [hcr, RingEquiv.trans_apply]
              rw [h1, map_natCast]
              exact Prod.ext (by simp) (by simp)
            have he1 : (e a).1.val = (a.val.val : ZMod p) := congrArg Prod.fst (hcast_eq a.val)
            have he2 : (e a).2.val = (a.val.val : ZMod m') := congrArg Prod.snd (hcast_eq a.val)
            rw [show jacobiSym (a.val.val : ℤ) m = jacobiSym (a.val.val : ℤ) (p * m') from
              congrArg (jacobiSym (a.val.val : ℤ)) hm_eq, jacobiSym.mul_right]
            congr 1
            · apply jacobiSym.mod_left'
              exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by push_cast; rw [he1]; simp)
            · apply jacobiSym.mod_left'
              exact (ZMod.intCast_eq_intCast_iff _ _ m').mp (by push_cast; rw [he2]; simp)
          have hbij :
              ∑ a : (ZMod m)ˣ, (jacobiSym (a.val.val : ℤ) m : K) * ξ ^ (k * a.val.val) =
              ∑ b : (ZMod p)ˣ × (ZMod m')ˣ,
                ((jacobiSym (b.1.val.val : ℤ) p : K) * ξ₁ ^ ((k * u) * b.1.val.val)) *
                ((jacobiSym (b.2.val.val : ℤ) m' : K) * ξ₂ ^ ((k * v) * b.2.val.val)) := by
            refine Finset.sum_bij (fun a _ => e a) (fun _ _ => Finset.mem_univ _)
              (fun a₁ _ a₂ _ h => e.injective h)
              (fun b _ => ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply b⟩) ?_
            intro a _
            rw [hcrt_val a, hjac_split a, Int.cast_mul]; ring
          rw [hbij, Fintype.sum_prod_type]
          dsimp only
          rw [← Finset.sum_mul_sum, heval₁ (k * u), heval₂ (k * v)]
          have hjk1 : jacobiSym ((k * u : ℕ) : ℤ) p = jacobiSym (k : ℤ) p * jacobiSym (m' : ℤ) p := by
            rw [Nat.cast_mul, jacobiSym.mul_left, hju_eq]
          have hjk2 : jacobiSym ((k * v : ℕ) : ℤ) m' = jacobiSym (k : ℤ) m' * jacobiSym (p : ℤ) m' := by
            rw [Nat.cast_mul, jacobiSym.mul_left, hjv_eq]
          have hjm : jacobiSym (k : ℤ) m = jacobiSym (k : ℤ) p * jacobiSym (k : ℤ) m' := by
            rw [hm_eq, jacobiSym.mul_right]
          rw [hjk1, hjk2, hjm, Int.cast_mul, Int.cast_mul, Int.cast_mul]
          ring
        have hτ_eq := hfact 1
        simp only [one_mul, Nat.cast_one, jacobiSym.one_left, Int.cast_one, mul_one] at hτ_eq
        change τ = (jacobiSym (m' : ℤ) p : K) * (jacobiSym (p : ℤ) m' : K) * τ₁ * τ₂ at hτ_eq
        constructor
        · intro k
          rw [hfact k, hτ_eq]; ring
        · rw [hτ_eq]
          have heps1 : (jacobiSym (m' : ℤ) p : K) ^ 2 = 1 := by
            rcases jacobiSym.eq_one_or_neg_one (by exact_mod_cast hcop.symm : Int.gcd (m' : ℤ) p = 1) with
              h | h <;> rw [h] <;> norm_num
          have heps2 : (jacobiSym (p : ℤ) m' : K) ^ 2 = 1 := by
            rcases jacobiSym.eq_one_or_neg_one (by exact_mod_cast hcop : Int.gcd (p : ℤ) m' = 1) with
              h | h <;> rw [h] <;> norm_num
          have hpar : (-1 : K) ^ ((p - 1) / 2) * (-1 : K) ^ ((m' - 1) / 2) =
              (-1 : K) ^ ((m - 1) / 2) := by
            rw [← pow_add, hm_eq]
            have hp1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp_odd)
            have hm1' := Nat.odd_iff.mp hm'_odd
            rw [show p = 2 * (p / 2) + 1 by omega, show m' = 2 * (m' / 2) + 1 by omega]
            simp only [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ two_pos]
            have heq_exp : (2 * (p / 2) + 1) * (2 * (m' / 2) + 1) - 1 =
                2 * (2 * (p / 2) * (m' / 2) + p / 2 + m' / 2) := by ring_nf; omega
            rw [heq_exp, Nat.mul_div_cancel_left _ two_pos,
                show 2 * (p / 2) * (m' / 2) + p / 2 + m' / 2 =
                  p / 2 + m' / 2 + 2 * ((p / 2) * (m' / 2)) by ring]
            conv_rhs => rw [pow_add, pow_mul, show (-1 : K) ^ 2 = 1 by norm_num, one_pow, mul_one]
          calc ((jacobiSym (m' : ℤ) p : K) * (jacobiSym (p : ℤ) m' : K) * τ₁ * τ₂) ^ 2
              = (jacobiSym (m' : ℤ) p : K) ^ 2 * (jacobiSym (p : ℤ) m' : K) ^ 2 *
                  (τ₁ ^ 2 * τ₂ ^ 2) := by ring
            _ = 1 * 1 * (((-1 : K) ^ ((p - 1) / 2) * (p : K)) *
                  ((-1 : K) ^ ((m' - 1) / 2) * (m' : K))) := by rw [heps1, heps2, hsq₁, hsq₂]
            _ = ((-1 : K) ^ ((p - 1) / 2) * (-1 : K) ^ ((m' - 1) / 2)) * ((p * m' : ℕ) : K) := by
                  push_cast; ring
            _ = (-1 : K) ^ ((m - 1) / 2) * (m : K) := by rw [hpar, ← hm_eq]

/-! ## Galois descent of `P_+` and `P_-` into `ℤ[ω]⟦X⟧` -/

private lemma rat_integral_iff {q : ℚ} (hq : IsIntegral ℤ q) : ∃ z : ℤ, (z : ℚ) = q :=
  IsIntegrallyClosed.isIntegral_iff.mp hq

private lemma int_of_sq_mul_squarefree {D : ℕ} (hD : Squarefree D) {q : ℚ} {n : ℤ}
    (h : (D : ℚ) * q ^ 2 = (n : ℚ)) : ∃ s : ℤ, (s : ℚ) = q := by
  have hd_pos : 0 < q.den := q.pos
  have hmul : (D : ℤ) * q.num ^ 2 = n * (q.den : ℤ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hdne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [hq] at h
    apply Int.cast_injective (α := ℚ)
    push_cast
    field_simp [hdne] at h
    linear_combination h
  have hdvd : (q.den : ℤ) ^ 2 ∣ (D : ℤ) * q.num ^ 2 := ⟨n, by linear_combination hmul⟩
  have hcop : IsCoprime ((q.den : ℤ) ^ 2) (q.num ^ 2) := by
    have hc : IsCoprime (q.den : ℤ) q.num := by
      have : Nat.Coprime q.num.natAbs q.den := q.reduced
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using this.symm)
    exact (hc.pow_left).pow_right
  have hdvdD : (q.den : ℤ) ^ 2 ∣ (D : ℤ) := hcop.dvd_of_dvd_mul_right hdvd
  have hnat_dvd : q.den * q.den ∣ D := by
    have : (q.den : ℤ) * (q.den : ℤ) ∣ (D : ℤ) := by rwa [← sq]
    exact_mod_cast this
  have hden1 : q.den = 1 := Nat.isUnit_iff.mp (hD q.den hnat_dvd)
  exact ⟨q.num, by rw [← Rat.num_div_den q, hden1]; simp⟩

private lemma exists_quadInt_of_galois {D : ℕ} [NeZero D] (hD_gt : 1 < D) (hD_sf : Squarefree D)
    (hD24 : D % 24 = 23) (K : Type*) [Field K] [CharZero K] [Algebra ℚ K]
    [IsCyclotomicExtension {D} ℚ K] (eGal : (K ≃ₐ[ℚ] K) ≃* (ZMod D)ˣ)
    {τ : K} (hτ_sq : τ ^ 2 = -(D : K))
    (hτ_act : ∀ σ : K ≃ₐ[ℚ] K, σ τ = (jacobiSym ((eGal σ).val.val : ℤ) D : K) * τ)
    {c : K} (hint : IsIntegral ℤ c)
    (hfix : ∀ σ : K ≃ₐ[ℚ] K, jacobiSym ((eGal σ).val.val : ℤ) D = 1 → σ c = c) :
    ∃ z : QuadInt ((D + 1) / 4 : ℕ),
      QuadInt.emb ((1 + τ) / 2) (by
        have h4wN : 4 * ((D + 1) / 4) = D + 1 := by omega
        have h4wK : (4 : K) * (((D + 1) / 4 : ℕ) : K) = (D : K) + 1 := by
          have := congrArg (fun n : ℕ => (n : K)) h4wN; push_cast at this; exact this
        simp only [Int.cast_natCast]
        linear_combination (hτ_sq + h4wK) / 4) z = c := by
  haveI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {D} ℚ K
  haveI : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {D} ℚ K
  let σ₀ : K ≃ₐ[ℚ] K := eGal.symm (-1 : (ZMod D)ˣ)
  have hD_odd : Odd D := ⟨D / 2, by omega⟩
  have hjac_neg1 : jacobiSym ((-1 : (ZMod D)ˣ).val.val : ℤ) D = -1 := by
    have : jacobiSym ((-1 : (ZMod D)ˣ).val.val : ℤ) D = jacobiSym (-1) D := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((ZMod.intCast_eq_intCast_iff _ _ D).mp (by simp))
    rw [this, jacobiSym.at_neg_one hD_odd]
    exact ZMod.χ₄_nat_three_mod_four (by omega)
  have hjac_pm : ∀ u : (ZMod D)ˣ,
      jacobiSym (u.val.val : ℤ) D = 1 ∨ jacobiSym (u.val.val : ℤ) D = -1 :=
    fun u => jacobiSym.eq_one_or_neg_one (by exact_mod_cast ZMod.val_coe_unit_coprime u)
  have hσ₀_c : ∀ σ : K ≃ₐ[ℚ] K,
      σ c = if jacobiSym ((eGal σ).val.val : ℤ) D = 1 then c else σ₀ c := by
    intro σ
    rcases hjac_pm (eGal σ) with hj1 | hjm1
    · rw [if_pos hj1]; exact hfix σ hj1
    · rw [if_neg (by omega)]
      have hprod_j : jacobiSym ((eGal (σ₀⁻¹ * σ)).val.val : ℤ) D = 1 := by
        rw [map_mul, map_inv]
        have h1 : jacobiSym (((eGal σ₀)⁻¹ * eGal σ).val.val : ℤ) D =
            jacobiSym ((eGal σ₀)⁻¹.val.val : ℤ) D * jacobiSym ((eGal σ).val.val : ℤ) D := by
          rw [← jacobiSym.mul_left]; apply jacobiSym.mod_left'
          exact Int.ModEq.eq ((ZMod.intCast_eq_intCast_iff _ _ D).mp (by simp))
        rw [h1, show (eGal σ₀) = -1 from eGal.apply_symm_apply (-1), inv_neg, inv_one,
            hjac_neg1, hjm1]; norm_num
      have hf := hfix (σ₀⁻¹ * σ) hprod_j
      have hact := congrArg σ₀ hf
      change (σ₀ * (σ₀⁻¹ * σ)) c = σ₀ c at hact
      rwa [mul_inv_cancel_left] at hact
  have hσσ₀_c : ∀ σ : K ≃ₐ[ℚ] K,
      σ (σ₀ c) = if jacobiSym ((eGal σ).val.val : ℤ) D = 1 then σ₀ c else c := by
    intro σ
    change (σ * σ₀) c = _
    rw [hσ₀_c (σ * σ₀), map_mul, show eGal σ₀ = -1 from eGal.apply_symm_apply (-1)]
    have hm : jacobiSym ((eGal σ * -1).val.val : ℤ) D = -jacobiSym ((eGal σ).val.val : ℤ) D := by
      have h1 : jacobiSym ((eGal σ * -1).val.val : ℤ) D =
          jacobiSym ((eGal σ).val.val : ℤ) D * jacobiSym ((-1 : (ZMod D)ˣ).val.val : ℤ) D := by
        rw [← jacobiSym.mul_left]; apply jacobiSym.mod_left'
        exact Int.ModEq.eq ((ZMod.intCast_eq_intCast_iff _ _ D).mp (by simp))
      rw [h1, hjac_neg1]; ring
    rw [hm]
    rcases hjac_pm (eGal σ) with hj | hj
    · rw [hj]; norm_num
    · rw [hj]; norm_num
  have hτ_ne : τ ≠ 0 := by
    intro hz; rw [hz, zero_pow two_ne_zero] at hτ_sq
    exact (Nat.cast_ne_zero.mpr (by omega : D ≠ 0)) (neg_eq_zero.mp hτ_sq.symm)
  have htr_fix : ∀ σ : K ≃ₐ[ℚ] K, σ (c + σ₀ c) = c + σ₀ c := by
    intro σ; rw [map_add, hσ₀_c σ, hσσ₀_c σ]; split_ifs <;> ring
  have hnm_fix : ∀ σ : K ≃ₐ[ℚ] K, σ (c * σ₀ c) = c * σ₀ c := by
    intro σ; rw [map_mul, hσ₀_c σ, hσσ₀_c σ]; split_ifs <;> ring
  have hdiff_fix : ∀ σ : K ≃ₐ[ℚ] K, σ ((c - σ₀ c) / τ) = (c - σ₀ c) / τ := by
    intro σ; rw [map_div₀, map_sub, hτ_act σ, hσ₀_c σ, hσσ₀_c σ]
    rcases hjac_pm (eGal σ) with hj | hj
    · rw [hj]; norm_num
    · rw [hj]; norm_num; field_simp [hτ_ne]; ring
  obtain ⟨uq, huq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) (c + σ₀ c)).mpr htr_fix
  obtain ⟨nq, hnq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) (c * σ₀ c)).mpr hnm_fix
  obtain ⟨sq, hsq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) ((c - σ₀ c) / τ)).mpr hdiff_fix
  have hint_σ₀ : IsIntegral ℤ (σ₀ c) := IsIntegral.map (σ₀.toAlgHom.restrictScalars ℤ) hint
  obtain ⟨u, hu⟩ := rat_integral_iff ((isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp
    (huq.symm ▸ hint.add hint_σ₀))
  obtain ⟨N, hN⟩ := rat_integral_iff ((isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp
    (hnq.symm ▸ hint.mul hint_σ₀))
  have hrel_q : (D : ℚ) * sq ^ 2 = (4 * N - u ^ 2 : ℤ) := by
    have h2 : ((c - σ₀ c) / τ) ^ 2 * (-(D : K)) = (c - σ₀ c) ^ 2 := by
      rw [← hτ_sq]; field_simp [hτ_ne]
    apply (algebraMap ℚ K).injective
    have huK : (u : K) = c + σ₀ c := by rw [← huq, ← hu]; simp
    have hNK : (N : K) = c * σ₀ c := by rw [← hnq, ← hN]; simp
    calc algebraMap ℚ K ((D : ℚ) * sq ^ 2)
        = (D : K) * ((c - σ₀ c) / τ) ^ 2 := by simp [map_mul, map_pow, hsq]
      _ = -(c - σ₀ c) ^ 2 := by linear_combination -h2
      _ = 4 * (c * σ₀ c) - (c + σ₀ c) ^ 2 := by ring
      _ = algebraMap ℚ K ((4 * N - u ^ 2 : ℤ) : ℚ) := by simp [← hNK, ← huK]
  obtain ⟨s, hs⟩ := int_of_sq_mul_squarefree hD_sf hrel_q
  have hpar_int : u ^ 2 + (D : ℤ) * s ^ 2 = 4 * N := by
    apply Int.cast_injective (α := ℚ)
    push_cast at hrel_q ⊢; rw [hs]; linear_combination hrel_q
  have hsame_par : 2 ∣ u - s := by
    have hD_eq : (D : ℤ) = 4 * ((D : ℤ) / 4) + 3 := by omega
    have hmod_eq : u ^ 2 + 3 * s ^ 2 = 4 * (N - ((D : ℤ) / 4) * s ^ 2) := by
      linear_combination hpar_int - s ^ 2 * hD_eq
    have hmod : (u ^ 2 + 3 * s ^ 2) % 4 = 0 := by rw [hmod_eq]; exact Int.mul_emod_right 4 _
    have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
    have hs2 : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hu2 with hu0 | hu1 <;> rcases hs2 with hs0 | hs1
    · omega
    · exfalso
      have h1 : (u ^ 2) % 4 = 0 := by
        have hq : u = 2 * (u / 2) := by omega
        calc (u ^ 2) % 4 = ((2 * (u / 2)) ^ 2) % 4 := by rw [← hq]
          _ = (4 * (u / 2) ^ 2) % 4 := by ring_nf
          _ = 0 := Int.mul_emod_right 4 _
      have h2 : (s ^ 2) % 4 = 1 := by
        have hq : s = 2 * (s / 2) + 1 := by omega
        calc (s ^ 2) % 4 = ((2 * (s / 2) + 1) ^ 2) % 4 := by rw [← hq]
          _ = (4 * ((s / 2) ^ 2 + s / 2) + 1) % 4 := by ring_nf
          _ = 1 := by omega
      omega
    · exfalso
      have h1 : (u ^ 2) % 4 = 1 := by
        have hq : u = 2 * (u / 2) + 1 := by omega
        calc (u ^ 2) % 4 = ((2 * (u / 2) + 1) ^ 2) % 4 := by rw [← hq]
          _ = (4 * ((u / 2) ^ 2 + u / 2) + 1) % 4 := by ring_nf
          _ = 1 := by omega
      have h2 : (s ^ 2) % 4 = 0 := by
        have hq : s = 2 * (s / 2) := by omega
        calc (s ^ 2) % 4 = ((2 * (s / 2)) ^ 2) % 4 := by rw [← hq]
          _ = (4 * (s / 2) ^ 2) % 4 := by ring_nf
          _ = 0 := Int.mul_emod_right 4 _
      omega
    · omega
  obtain ⟨r, hr⟩ := hsame_par
  refine ⟨⟨r, s⟩, ?_⟩
  simp only [QuadInt.emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have huK : (u : K) = c + σ₀ c := by rw [← huq, ← hu]; simp
  have hsK : (s : K) * τ = c - σ₀ c := by
    have : (s : K) = (c - σ₀ c) / τ := by rw [← hsq, ← hs]; simp
    rw [this]; field_simp [hτ_ne]
  have hrK : 2 * (r : K) + (s : K) = (u : K) := by
    have : 2 * r + s = u := by omega
    exact_mod_cast this
  linear_combination (hrK + huK + hsK) / 2

private lemma exists_poly_lift {D : ℕ} [NeZero D] (hD_gt : 1 < D) (hD_sf : Squarefree D)
    (hD24 : D % 24 = 23) (K : Type*) [Field K] [CharZero K] [Algebra ℚ K]
    [IsCyclotomicExtension {D} ℚ K] (eGal : (K ≃ₐ[ℚ] K) ≃* (ZMod D)ˣ)
    {τ : K} (hτ_sq : τ ^ 2 = -(D : K))
    (hτ_act : ∀ σ : K ≃ₐ[ℚ] K, σ τ = (jacobiSym ((eGal σ).val.val : ℤ) D : K) * τ)
    {P : K[X]} (hP0 : P.coeff 0 = 1)
    (hPint : ∀ n : ℕ, IsIntegral ℤ (P.coeff n))
    (hPfix : ∀ σ : K ≃ₐ[ℚ] K, jacobiSym ((eGal σ).val.val : ℤ) D = 1 → P.map σ.toRingHom = P) :
    let w : ℤ := ((D + 1) / 4 : ℕ)
    ∃ Q : (QuadInt w)⟦X⟧,
      PowerSeries.constantCoeff Q = 1 ∧
      PowerSeries.map (QuadInt.emb ((1 + τ) / 2) (by
        have h4wN : 4 * ((D + 1) / 4) = D + 1 := by omega
        have h4wK : (4 : K) * (((D + 1) / 4 : ℕ) : K) = (D : K) + 1 := by
          rw [show (4 : K) = ((4 : ℕ) : K) by norm_num, ← Nat.cast_mul, h4wN,
              Nat.cast_add, Nat.cast_one]
        have hwK : (w : K) = (((D + 1) / 4 : ℕ) : K) := by
          dsimp only [w]; exact Int.cast_natCast _
        rw [hwK]
        linear_combination (hτ_sq + h4wK) / 4)) Q = (P : K⟦X⟧) := by
  intro w
  let hω : ((1 + τ) / 2) ^ 2 = (1 + τ) / 2 - (w : K) := by
    have h4wN : 4 * ((D + 1) / 4) = D + 1 := by omega
    have h4wK : (4 : K) * (((D + 1) / 4 : ℕ) : K) = (D : K) + 1 := by
      rw [show (4 : K) = ((4 : ℕ) : K) by norm_num, ← Nat.cast_mul, h4wN,
          Nat.cast_add, Nat.cast_one]
    have hwK : (w : K) = (((D + 1) / 4 : ℕ) : K) := by
      dsimp only [w]; exact Int.cast_natCast _
    have hgoal : ((1 + τ) / 2) ^ 2 = (1 + τ) / 2 - (((D + 1) / 4 : ℕ) : K) := by
      linear_combination (hτ_sq + h4wK) / 4
    rwa [← hwK] at hgoal
  have hinj : Function.Injective (QuadInt.emb ((1 + τ) / 2) hω) :=
    QuadInt.emb_injective hω (by omega)
  have hcoeff : ∀ n : ℕ, ∃ z : QuadInt w, QuadInt.emb ((1 + τ) / 2) hω z = P.coeff n := by
    intro n
    apply exists_quadInt_of_galois hD_gt hD_sf hD24 K eGal hτ_sq hτ_act (hPint n)
    intro σ hj
    have := congrArg (fun f : K[X] => f.coeff n) (hPfix σ hj)
    rw [Polynomial.coeff_map] at this
    exact this
  let Q : (QuadInt w)⟦X⟧ := PowerSeries.mk fun n => Classical.choose (hcoeff n)
  refine ⟨Q, ?_, ?_⟩
  · apply hinj
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, map_one,
        Classical.choose_spec (hcoeff 0), hP0]
  · ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, Polynomial.coeff_coe,
        Classical.choose_spec (hcoeff n)]

/-! ## Main proof of Ono-Swaminathan Proposition 7 -/

private lemma main_proof (D : ℕ) (hD_gt : 1 < D) (hD_sf : Squarefree D) (hD24 : D % 24 = 23) :
    let w : ℤ := ((D + 1) / 4 : ℕ)
    let C (j : ℕ) : ℤ := ∑ m ∈ j.divisors,
      if m.Coprime 6 then
        (m : ℤ) * jacobiSym ((j / m : ℕ) : ℤ) D *
          (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
      else 0
    ∃ A B : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 1 ∧
      PowerSeries.constantCoeff B = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n A =
          ∑ j ∈ Finset.Icc 1 n,
            (-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B) * C j) ∧
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n B =
          ∑ j ∈ Finset.Icc 1 n,
            (2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B) * C j) := by
  intro w C
  haveI : NeZero D := ⟨by omega⟩
  have hD_odd : Odd D := ⟨D / 2, by omega⟩
  let K := CyclotomicField D ℚ
  haveI : IsCyclotomicExtension {D} ℚ K := CyclotomicField.isCyclotomicExtension D ℚ
  let ζ : K := IsCyclotomicExtension.zeta D ℚ K
  have hζ : IsPrimitiveRoot ζ D := IsCyclotomicExtension.zeta_spec D ℚ K
  have hirr : Irreducible (Polynomial.cyclotomic D ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (Nat.zero_lt_of_lt hD_gt)
  have hbij_gal : Function.Bijective (hζ.autToPow ℚ) := by
    have hinj : Function.Injective (hζ.autToPow ℚ) := by
      intro σ₁ σ₂ heq
      have hζeq : σ₁ ζ = σ₂ ζ := by
        rw [← hζ.autToPow_spec ℚ σ₁, ← hζ.autToPow_spec ℚ σ₂, heq]
      have h1 : (σ₂⁻¹ * σ₁) ζ = ζ := by
        change σ₂⁻¹ (σ₁ ζ) = ζ; rw [hζeq]; simp
      have hid : σ₂⁻¹ * σ₁ = 1 := by
        ext x
        have hsub : Algebra.adjoin ℚ ({ζ} : Set K) = ⊤ :=
          IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
        have hmem : x ∈ Algebra.adjoin ℚ ({ζ} : Set K) := hsub ▸ Algebra.mem_top
        exact Algebra.adjoin_induction
          (fun y hy => by rcases Set.mem_singleton_iff.mp hy with rfl; exact h1)
          (fun q => by simp)
          (fun y z _ _ hy hz => by
            change (σ₂⁻¹ * σ₁) (y + z) = y + z
            rw [map_add]; exact congrArg₂ (· + ·) hy hz)
          (fun y z _ _ hy hz => by
            change (σ₂⁻¹ * σ₁) (y * z) = y * z
            rw [map_mul]; exact congrArg₂ (· * ·) hy hz) hmem
      exact (eq_of_inv_mul_eq_one hid).symm
    have hcard : Nat.card (K ≃ₐ[ℚ] K) = Nat.card (ZMod D)ˣ :=
      Nat.card_congr (IsCyclotomicExtension.autEquivPow K hirr).toEquiv
    haveI : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofEquiv (ZMod D)ˣ
      (IsCyclotomicExtension.autEquivPow K hirr).toEquiv.symm
    exact (Fintype.bijective_iff_injective_and_card (hζ.autToPow ℚ)).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard⟩
  let eGal : (K ≃ₐ[ℚ] K) ≃* (ZMod D)ˣ := MulEquiv.ofBijective (hζ.autToPow ℚ) hbij_gal
  let τ : K := ∑ a : (ZMod D)ˣ, (jacobiSym (a.val.val : ℤ) D : K) * ζ ^ a.val.val
  have ⟨hτ_eval, hτ_sq'⟩ := gauss_sum_eval_and_sq hD_odd hD_sf hζ
  have hτ_sq : τ ^ 2 = -(D : K) := by
    rw [hτ_sq']
    have hodd_exp : Odd ((D - 1) / 2) := ⟨(D - 1) / 4, by omega⟩
    rw [hodd_exp.neg_one_pow]; ring
  have hσ_ζ : ∀ σ : K ≃ₐ[ℚ] K, σ ζ = ζ ^ (eGal σ).val.val := fun σ =>
    (hζ.autToPow_spec ℚ σ).symm
  have hτ_act : ∀ σ : K ≃ₐ[ℚ] K,
      σ τ = (jacobiSym ((eGal σ).val.val : ℤ) D : K) * τ := by
    intro σ
    have hmap : σ τ = ∑ a : (ZMod D)ˣ,
        (jacobiSym (a.val.val : ℤ) D : K) * ζ ^ ((eGal σ).val.val * a.val.val) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_intCast, map_pow, hσ_ζ σ, ← pow_mul]
    rw [hmap]
    exact hτ_eval (eGal σ).val.val
  let ω : K := (1 + τ) / 2
  have hω : ω ^ 2 = ω - (w : K) := by
    have h4wN : 4 * ((D + 1) / 4) = D + 1 := by omega
    have h4wK : (4 : K) * (((D + 1) / 4 : ℕ) : K) = (D : K) + 1 := by
      rw [show (4 : K) = ((4 : ℕ) : K) by norm_num, ← Nat.cast_mul, h4wN,
          Nat.cast_add, Nat.cast_one]
    have hwK : (w : K) = (((D + 1) / 4 : ℕ) : K) := by
      dsimp only [w]; exact Int.cast_natCast _
    have hgoal : ((1 + τ) / 2) ^ 2 = (1 + τ) / 2 - (((D + 1) / 4 : ℕ) : K) := by
      linear_combination (hτ_sq + h4wK) / 4
    rwa [← hwK] at hgoal
  have h2ω : 2 * ω - 1 = τ := by simp [ω]; ring
  let emb : QuadInt w →+* K := QuadInt.emb ω hω
  have hemb_inj : Function.Injective emb := QuadInt.emb_injective hω (by omega)
  let S_pos : Finset (ZMod D)ˣ := Finset.univ.filter fun a => jacobiSym (a.val.val : ℤ) D = 1
  let S_neg : Finset (ZMod D)ˣ := Finset.univ.filter fun a => jacobiSym (a.val.val : ℤ) D = -1
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ D - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hζ.pow_eq_one]⟩
  have hprod_int : ∀ S : Finset (ZMod D)ˣ, ∀ n : ℕ,
      IsIntegral ℤ ((∏ a ∈ S, (1 - Polynomial.C (ζ ^ a.val.val) * Polynomial.X)).coeff n) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro n; simp only [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
    | insert a s ha ih =>
      intro n
      rw [Finset.prod_insert ha, mul_comm]
      have : (∏ b ∈ s, (1 - Polynomial.C (ζ ^ b.val.val) * Polynomial.X)) *
          (1 - Polynomial.C (ζ ^ a.val.val) * Polynomial.X) =
          (∏ b ∈ s, (1 - Polynomial.C (ζ ^ b.val.val) * Polynomial.X)) -
          Polynomial.C (ζ ^ a.val.val) * Polynomial.X *
            (∏ b ∈ s, (1 - Polynomial.C (ζ ^ b.val.val) * Polynomial.X)) := by ring
      rw [this, Polynomial.coeff_sub]
      apply (ih n).sub
      cases n with
      | zero => simp [isIntegral_zero]
      | succ m =>
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        exact (hζ_int.pow _).mul (ih m)
  have hprod_0 : ∀ S : Finset (ZMod D)ˣ,
      (∏ a ∈ S, (1 - Polynomial.C (ζ ^ a.val.val) * Polynomial.X)).coeff 0 = 1 := fun S => by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun _ _ => by simp
  have hprod_fix : ∀ (t : ℤ) (σ : K ≃ₐ[ℚ] K), jacobiSym ((eGal σ).val.val : ℤ) D = 1 →
      (∏ a ∈ Finset.univ.filter (fun a : (ZMod D)ˣ => jacobiSym (a.val.val : ℤ) D = t),
        (1 - Polynomial.C (ζ ^ a.val.val) * Polynomial.X)).map σ.toRingHom =
      ∏ a ∈ Finset.univ.filter (fun a : (ZMod D)ˣ => jacobiSym (a.val.val : ℤ) D = t),
        (1 - Polynomial.C (ζ ^ a.val.val) * Polynomial.X) := by
    intro t σ hj
    rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun a _ => eGal σ * a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have h1 : jacobiSym ((eGal σ * a).val.val : ℤ) D =
          jacobiSym ((eGal σ).val.val : ℤ) D * jacobiSym (a.val.val : ℤ) D := by
        rw [← jacobiSym.mul_left]; apply jacobiSym.mod_left'
        exact Int.ModEq.eq ((ZMod.intCast_eq_intCast_iff _ _ D).mp (by simp))
      rw [h1, hj, one_mul, ha]
    · intro a₁ _ a₂ _ h; exact mul_left_cancel h
    · intro b hb
      refine ⟨(eGal σ)⁻¹ * b, ?_, mul_inv_cancel_left _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hjinv : jacobiSym ((eGal σ)⁻¹.val.val : ℤ) D = 1 := by
        have hm : jacobiSym ((eGal σ)⁻¹.val.val : ℤ) D * jacobiSym ((eGal σ).val.val : ℤ) D = 1 := by
          rw [← jacobiSym.mul_left]
          have hmod : ((eGal σ)⁻¹.val.val : ℤ) * ((eGal σ).val.val : ℤ) ≡ 1 [ZMOD (D : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; simp
          rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
        rwa [hj, mul_one] at hm
      have h1 : jacobiSym (((eGal σ)⁻¹ * b).val.val : ℤ) D =
          jacobiSym ((eGal σ)⁻¹.val.val : ℤ) D * jacobiSym (b.val.val : ℤ) D := by
        rw [← jacobiSym.mul_left]; apply jacobiSym.mod_left'
        exact Int.ModEq.eq ((ZMod.intCast_eq_intCast_iff _ _ D).mp (by simp))
      rw [h1, hjinv, one_mul, hb]
    · intro a _
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
      congr 2; congr 1
      change σ (ζ ^ a.val.val) = _
      rw [map_pow, hσ_ζ σ, ← pow_mul]
      apply prim_pow_modEq hζ
      rw [← ZMod.natCast_eq_natCast_iff]; simp
  obtain ⟨Q_pos, hQ_pos0, hQ_pos_map⟩ := exists_poly_lift hD_gt hD_sf hD24 K eGal hτ_sq hτ_act
    (hprod_0 S_pos) (hprod_int S_pos) (hprod_fix 1)
  obtain ⟨Q_neg, hQ_neg0, hQ_neg_map⟩ := exists_poly_lift hD_gt hD_sf hD24 K eGal hτ_sq hτ_act
    (hprod_0 S_neg) (hprod_int S_neg) (hprod_fix (-1))
  have hu_pos : IsUnit Q_pos := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hQ_pos0]; exact isUnit_one)
  let ratio : (QuadInt w)⟦X⟧ := Q_neg * ((hu_pos.unit⁻¹ : (QuadInt w)⟦X⟧ˣ) : (QuadInt w)⟦X⟧)
  have hratio0 : PowerSeries.constantCoeff ratio = 1 := by
    have hinv0 : PowerSeries.constantCoeff ((hu_pos.unit⁻¹ : (QuadInt w)⟦X⟧ˣ) : (QuadInt w)⟦X⟧) = 1 := by
      have := congrArg PowerSeries.constantCoeff hu_pos.mul_val_inv
      rw [map_mul, hQ_pos0, one_mul, map_one] at this; exact this
    rw [map_mul, hQ_neg0, hinv0, one_mul]
  let Fm (m : ℕ) : (QuadInt w)⟦X⟧ :=
    if hm : 0 < m then
      (substPow m hm ratio) ^ Nat.partitionNumber ((D * m ^ 2 + 1) / 24)
    else 1
  let F (M : ℕ) : (QuadInt w)⟦X⟧ :=
    ∏ m ∈ (Finset.Icc 1 M).filter (fun m => m.Coprime 6), Fm m
  have hFm_const : ∀ m, PowerSeries.constantCoeff (Fm m) = 1 := by
    intro m; dsimp only [Fm]
    split_ifs with hm
    · rw [map_pow, substPow_constantCoeff, hratio0, one_pow]
    · exact map_one _
  have hFm_coeff_low : ∀ m j, 1 ≤ j → j < m → PowerSeries.coeff j (Fm m) = 0 := by
    intro m j hj1 hjm
    have hm : 0 < m := by omega
    have hpow_low : ∀ (g : (QuadInt w)⟦X⟧) (e : ℕ),
        (∀ i, 1 ≤ i → i < m → PowerSeries.coeff i g = 0) →
        ∀ i, 1 ≤ i → i < m → PowerSeries.coeff i (g ^ e) = 0 := by
      intro g e hg
      induction e with
      | zero => intro i hi1 _; rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
      | succ e ih =>
        intro i hi1 him
        rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        by_cases ha : a = 0
        · subst ha; rw [hg b (by omega) (by omega), mul_zero]
        · rw [ih a (by omega) (by omega), zero_mul]
    simp only [Fm, hm, ↓reduceDIte]
    refine hpow_low _ _ (fun i hi1 him => ?_) j hj1 hjm
    rw [substPow_coeff, if_neg (Nat.not_dvd_of_pos_of_lt (by omega) him)]
  have hmul_low : ∀ (f g : (QuadInt w)⟦X⟧) (n : ℕ),
      PowerSeries.constantCoeff g = 1 → (∀ i, 1 ≤ i → i ≤ n → PowerSeries.coeff i g = 0) →
      ∀ k ≤ n, PowerSeries.coeff k (f * g) = PowerSeries.coeff k f := by
    intro f g n hg0 hglow k hkn
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, 0)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_one]
    · intro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      have hb : 1 ≤ b := by by_contra h0; apply hne; exact Prod.ext (by omega) (by omega)
      rw [hglow b hb (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
  have hstab : ∀ M n, n ≤ M → ∀ k ≤ n, PowerSeries.coeff k (F M) = PowerSeries.coeff k (F n) := by
    intro M
    induction M with
    | zero =>
      intro n hnM k _
      have hn : n = 0 := Nat.eq_zero_of_le_zero hnM
      rw [hn]
    | succ M ih =>
      intro n hnM k hkn
      by_cases hle : n ≤ M
      · have hsplit : F (M + 1) = if (M + 1).Coprime 6 then F M * Fm (M + 1) else F M := by
          dsimp only [F]
          have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.filter_insert]
          split_ifs with hc
          · rw [Finset.prod_insert (by simp)]; ring
          · rfl
        rw [hsplit]
        split_ifs with hc
        · rw [hmul_low (F M) (Fm (M + 1)) n (hFm_const _)
            (fun i hi1 hin => hFm_coeff_low (M + 1) i hi1 (by omega)) k hkn]
          exact ih n hle k hkn
        · exact ih n hle k hkn
      · have hn : n = M + 1 := by omega
        rw [hn]
  let A : PowerSeries ℤ := PowerSeries.mk fun n => (PowerSeries.coeff n (F n)).re
  let B : PowerSeries ℤ := PowerSeries.mk fun n => (PowerSeries.coeff n (F n)).im
  have hF0 : F 0 = 1 := by simp [F]
  have hlog_linear : ∀ (m : ℕ) (hm : 0 < m),
      let rm := PowerSeries.map emb (substPow m hm ratio)
      let lm : K⟦X⟧ := PowerSeries.mk fun k =>
        if 0 < k ∧ m ∣ k then (m : K) * (jacobiSym ((k / m : ℕ) : ℤ) D : K) * τ else 0
      eulerOp rm = rm * lm := by
    intro m hm rm lm
    have hfactor_eq : ∀ (S : Finset (ZMod D)ˣ),
        let PS : K⟦X⟧ := ∏ a ∈ S, (1 - PowerSeries.C (ζ ^ a.val.val) * PowerSeries.X ^ m)
        let lS : K⟦X⟧ := PowerSeries.mk fun k =>
          if 0 < k ∧ m ∣ k then -(m : K) * ∑ a ∈ S, ζ ^ ((k / m) * a.val.val) else 0
        eulerOp PS = PS * lS := by
      intro S PS lS
      have hsum_l : lS = ∑ a ∈ S, PowerSeries.mk (fun k =>
          if 0 < k ∧ m ∣ k then -(m : K) * (ζ ^ a.val.val) ^ (k / m) else 0) := by
        ext k; simp only [lS, PowerSeries.coeff_mk, map_sum]
        by_cases hk : 0 < k ∧ m ∣ k
        · rw [if_pos hk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [if_pos hk, ← pow_mul]; congr 2; ring
        · rw [if_neg hk]
          exact (Finset.sum_eq_zero fun a _ => by rw [if_neg hk]).symm
      rw [hsum_l]
      exact eulerOp_log_deriv_prod S _ _ fun a _ => eulerOp_linear_factor (ζ ^ a.val.val) m hm
    have hsub_prod : ∀ (S : Finset (ZMod D)ˣ),
        substPow m hm ((∏ a ∈ S, (1 - Polynomial.C (ζ ^ a.val.val) * Polynomial.X) : K[X]) : K⟦X⟧) =
          ∏ a ∈ S, (1 - PowerSeries.C (ζ ^ a.val.val) * PowerSeries.X ^ m) := by
      intro S
      have hcoe : ((∏ a ∈ S, (1 - Polynomial.C (ζ ^ a.val.val) * Polynomial.X) : K[X]) : K⟦X⟧) =
          ∏ a ∈ S, (1 - PowerSeries.C (ζ ^ a.val.val) * PowerSeries.X) := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih,
              Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
              Polynomial.coe_C, Polynomial.coe_X]
      rw [hcoe, map_prod]
      refine Finset.prod_congr rfl fun a _ => by
        rw [map_sub, map_one, map_mul, substPow_C, substPow_X]
    have hmap_pos : PowerSeries.map emb (substPow m hm Q_pos) =
        ∏ a ∈ S_pos, (1 - PowerSeries.C (ζ ^ a.val.val) * PowerSeries.X ^ m) := by
      rw [substPow_map, hQ_pos_map, hsub_prod]
    have hmap_neg : PowerSeries.map emb (substPow m hm Q_neg) =
        ∏ a ∈ S_neg, (1 - PowerSeries.C (ζ ^ a.val.val) * PowerSeries.X ^ m) := by
      rw [substPow_map, hQ_neg_map, hsub_prod]
    have hu_map : IsUnit (PowerSeries.map emb (substPow m hm Q_pos)) :=
      (hu_pos.map (substPow m hm)).map (PowerSeries.map emb)
    have hrm_eq : rm = PowerSeries.map emb (substPow m hm Q_neg) *
        ((hu_map.unit⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) := by
      simp only [rm, ratio, map_mul]; congr 1
      have h1 : PowerSeries.map emb (substPow m hm Q_pos) *
          PowerSeries.map emb (substPow m hm ((hu_pos.unit⁻¹ : (QuadInt w)⟦X⟧ˣ) : (QuadInt w)⟦X⟧)) = 1 := by
        rw [← map_mul, ← map_mul, hu_pos.mul_val_inv, map_one, map_one]
      exact hu_map.mul_left_cancel (by rw [h1, hu_map.mul_val_inv])
    have hl_pos := hfactor_eq S_pos
    have hl_neg := hfactor_eq S_neg
    rw [← hmap_pos] at hl_pos; rw [← hmap_neg] at hl_neg; rw [hrm_eq]
    refine (eulerOp_log_deriv_mul hl_neg (eulerOp_log_deriv_inv hu_map hl_pos)).trans ?_
    congr 1; ext k
    simp only [lm, map_add, map_neg, PowerSeries.coeff_mk]
    split_ifs with hk
    · have hdiff : (∑ a ∈ S_pos, ζ ^ ((k / m) * a.val.val)) -
          (∑ a ∈ S_neg, ζ ^ ((k / m) * a.val.val)) =
          (jacobiSym ((k / m : ℕ) : ℤ) D : K) * τ := by
        rw [← hτ_eval (k / m)]
        have hpart : ∀ a : (ZMod D)ˣ,
            (jacobiSym (a.val.val : ℤ) D : K) * ζ ^ ((k / m) * a.val.val) =
              (if jacobiSym (a.val.val : ℤ) D = 1 then ζ ^ ((k / m) * a.val.val) else 0) -
              (if jacobiSym (a.val.val : ℤ) D = -1 then ζ ^ ((k / m) * a.val.val) else 0) := by
          intro a
          rcases jacobiSym.eq_one_or_neg_one
              (by exact_mod_cast ZMod.val_coe_unit_coprime a : Int.gcd (a.val.val : ℤ) D = 1) with
            hj | hj
          · rw [hj]; norm_num
          · rw [hj]; norm_num; ring
        simp_rw [hpart]
        rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]
      linear_combination (m : K) * hdiff
    · ring
  have hrec_emb : ∀ n : ℕ, 1 ≤ n →
      emb ⟨(n : ℤ) * PowerSeries.coeff n A, (n : ℤ) * PowerSeries.coeff n B⟩ =
        emb ⟨∑ j ∈ Finset.Icc 1 n,
              (-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B) * C j,
            ∑ j ∈ Finset.Icc 1 n,
              (2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B) * C j⟩ := by
    intro n hn
    have hFn : PowerSeries.map emb (F n) =
        ∏ m ∈ (Finset.Icc 1 n).filter (fun m => m.Coprime 6),
          PowerSeries.map emb (Fm m) := map_prod _ _ _
    let Ln : K⟦X⟧ := ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m.Coprime 6),
      PowerSeries.C (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : K) *
        PowerSeries.mk fun k =>
          if 0 < k ∧ m ∣ k then (m : K) * (jacobiSym ((k / m : ℕ) : ℤ) D : K) * τ else 0
    have hlog : eulerOp (PowerSeries.map emb (F n)) = PowerSeries.map emb (F n) * Ln := by
      rw [hFn]
      exact eulerOp_log_deriv_prod _ _ _ fun m hm => by
        have hm1 : 0 < m := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
        simp only [Fm, hm1, ↓reduceDIte, map_pow]
        exact eulerOp_log_deriv_pow (hlog_linear m hm1) _
    have hLn_coeff : ∀ j : ℕ, 1 ≤ j → j ≤ n → PowerSeries.coeff j Ln = (C j : K) * τ := by
      intro j hj1 hjn
      simp only [Ln, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      have hdiv_eq : ((Finset.Icc 1 n).filter (fun m => m.Coprime 6)).filter (fun m => m ∣ j) =
          j.divisors.filter (fun m => m.Coprime 6) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, hc⟩, hd⟩; exact ⟨⟨hd, by omega⟩, hc⟩
        · rintro ⟨⟨hd, _⟩, hc⟩
          have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hd (by omega)
          have hmn : m ≤ n := le_trans (Nat.le_of_dvd (by omega) hd) hjn
          exact ⟨⟨⟨hm1, hmn⟩, hc⟩, hd⟩
      calc ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m.Coprime 6),
              (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : K) *
                (if 0 < j ∧ m ∣ j then (m : K) * (jacobiSym ((j / m : ℕ) : ℤ) D : K) * τ else 0)
          = ∑ m ∈ ((Finset.Icc 1 n).filter (fun m => m.Coprime 6)).filter (fun m => m ∣ j),
              (m : K) * (jacobiSym ((j / m : ℕ) : ℤ) D : K) *
                (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : K) * τ := by
            rw [Finset.sum_filter (s := (Finset.Icc 1 n).filter (fun m => m.Coprime 6))]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [show 0 < j by omega, true_and]; split_ifs <;> ring
        _ = (∑ m ∈ j.divisors.filter (fun m => m.Coprime 6),
              (m : K) * (jacobiSym ((j / m : ℕ) : ℤ) D : K) *
                (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : K)) * τ := by
            rw [hdiv_eq, Finset.sum_mul]
        _ = (C j : K) * τ := by
            congr 1
            rw [Finset.sum_filter]
            dsimp only [C]
            rw [Int.cast_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hc : m.Coprime 6 <;> simp [hc]
    have hLn_0 : PowerSeries.coeff 0 Ln = 0 := by
      simp [Ln, map_sum, PowerSeries.coeff_C_mul]
    have hc := congrArg (PowerSeries.coeff n) hlog
    rw [coeff_eulerOp, PowerSeries.coeff_map, PowerSeries.coeff_mul] at hc
    have hAB_eq : ∀ k : ℕ, PowerSeries.coeff k (F k) =
        ⟨PowerSeries.coeff k A, PowerSeries.coeff k B⟩ := fun k => by
      apply QuadInt.ext' <;> simp [A, B]
    have hlhs : emb ⟨(n : ℤ) * PowerSeries.coeff n A, (n : ℤ) * PowerSeries.coeff n B⟩ =
        (n : K) * emb (PowerSeries.coeff n (F n)) := by
      rw [hAB_eq n]
      simp only [emb, QuadInt.emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]; ring
    rw [hlhs, hc]
    have hsum_Icc : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (PowerSeries.map emb (F n)) * PowerSeries.coeff p.2 Ln =
        ∑ j ∈ Finset.Icc 1 n,
          emb (PowerSeries.coeff (n - j) (F (n - j))) * ((C j : K) * τ) := by
      symm
      rw [← Finset.sum_erase_add _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega) : (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n)]
      rw [hLn_0, mul_zero, add_zero]
      refine Finset.sum_bij (fun j _ => (n - j, j)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨fun h => by have := congrArg Prod.snd h; omega, by omega⟩
      · intro j₁ _ j₂ _ h; exact congrArg Prod.snd h
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at h
        have hb1 : 1 ≤ b := by by_contra h0; exact h.1 (Prod.ext (by omega) (by omega))
        exact ⟨b, Finset.mem_Icc.mpr ⟨hb1, by omega⟩, Prod.ext (by omega) rfl⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [PowerSeries.coeff_map, hstab n (n - j) (by omega) (n - j) le_rfl,
            hLn_coeff j hj.1 hj.2]
    rw [hsum_Icc]
    simp only [emb, QuadInt.emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz := QuadInt.emb_mul_tau hω (PowerSeries.coeff (n - j) (F (n - j)))
    rw [h2ω] at hz
    rw [hAB_eq (n - j)] at hz ⊢
    simp only [QuadInt.emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hz
    calc (((PowerSeries.coeff (n - j) A : ℤ) : K) + ((PowerSeries.coeff (n - j) B : ℤ) : K) * ω) *
            ((C j : K) * τ)
        = (C j : K) * ((((PowerSeries.coeff (n - j) A : ℤ) : K) +
            ((PowerSeries.coeff (n - j) B : ℤ) : K) * ω) * τ) := by ring
      _ = (C j : K) * (((-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B : ℤ) : K) +
            ((2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B : ℤ) : K) * ω) := by
          rw [hz]
      _ = (((-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B) * C j : ℤ) : K) +
            (((2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B) * C j : ℤ) : K) * ω := by
          rw [mul_add, ← mul_assoc]
          congr 1
          · change (Int.castRingHom K) (C j) *
                (Int.castRingHom K) (-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B) =
              (Int.castRingHom K) ((-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B) * C j)
            rw [← map_mul]; congr 1; ring
          · congr 1
            change (Int.castRingHom K) (C j) *
                (Int.castRingHom K) (2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B) =
              (Int.castRingHom K) ((2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B) * C j)
            rw [← map_mul]; congr 1; ring
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hF0]; simp
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hF0]; simp
  · intro n hn; exact congrArg QuadInt.re (hemb_inj (hrec_emb n hn))
  · intro n hn; exact congrArg QuadInt.im (hemb_inj (hrec_emb n hn))

end OnoSwaminathanBorcherdsProof

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1_H1_R1.H1 := by
  intro D hD_gt hD_sf hD24
  exact OnoSwaminathanBorcherdsProof.main_proof D hD_gt hD_sf hD24
