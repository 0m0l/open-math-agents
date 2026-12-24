import OMAStatements.S_mo_236276
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic

open OMA.S_mo_236276

namespace OMA.P_mo_236276

noncomputable section

open Finset MvPowerSeries

section Bridge

def commRingOfS (R : CommRingS) : CommRing R.E :=
  letI : Add R.E := ⟨R.add⟩
  letI : Mul R.E := ⟨R.mul⟩
  letI : Neg R.E := ⟨R.neg⟩
  letI : Zero R.E := ⟨R.zero⟩
  letI : One R.E := ⟨R.one⟩
  CommRing.ofMinimalAxioms
    R.add_assoc
    R.zero_add
    (fun a => by
      change R.add (R.neg a) a = R.zero
      rw [R.add_comm, R.add_neg])
    R.mul_assoc
    R.mul_comm
    R.one_mul
    R.left_distrib

abbrev commRingSOf (A : Type) [CommRing A] : CommRingS where
  E := A
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := left_distrib
  right_distrib := right_distrib

lemma natPrime_to_nat_prime {p : ℕ} (hp : NatPrime p) : Nat.Prime p := by
  rw [Nat.prime_def]
  refine ⟨by have := hp.1; omega, fun m hm => ?_⟩
  exact hp.2 m hm

lemma natCastR_eq (R : CommRingS) (n : ℕ) :
    letI := commRingOfS R
    natCastR R n = (n : R.E) := by
  letI := commRingOfS R
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (natCastR R n) R.one = ((n + 1 : ℕ) : R.E)
    rw [ih, Nat.cast_add, Nat.cast_one]
    rfl

lemma powR_eq (R : CommRingS) (x : R.E) (n : ℕ) :
    letI := commRingOfS R
    powR R x n = x ^ n := by
  letI := commRingOfS R
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.mul (powR R x n) x = x ^ (n + 1)
    rw [ih, pow_succ]
    rfl

lemma sumNat_eq (R : CommRingS) (n : ℕ) (f : ℕ → R.E) :
    letI := commRingOfS R
    sumNat R n f = ∑ i ∈ Finset.range n, f i := by
  letI := commRingOfS R
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (sumNat R n f) (f n) = ∑ i ∈ Finset.range (n + 1), f i
    rw [ih, Finset.sum_range_succ]
    rfl

end Bridge

section CharPHelpers

lemma mul_invMod_eq_one {A : Type} [CommRing A] {p : ℕ} (hp : Nat.Prime p)
    (hpA : (p : A) = 0) {k : ℕ} (hk : ¬ p ∣ k) :
    (k : A) * (((k : ZMod p)⁻¹).val : A) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hkz : (k : ZMod p) ≠ 0 := by
    intro h
    exact hk ((ZMod.natCast_eq_zero_iff k p).mp h)
  let m : ℕ := ((k : ZMod p)⁻¹).val
  have hm_z : ((k * m : ℕ) : ZMod p) = (1 : ZMod p) := by
    push_cast [m]
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hkz]
  have hm_val : (k * m) % p = 1 := by
    have h1 := congr_arg ZMod.val hm_z
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hm_nat : p * ((k * m) / p) + 1 = k * m := by
    rw [← hm_val]
    exact Nat.div_add_mod (k * m) p
  have hm_A := congr_arg (Nat.cast : ℕ → A) hm_nat
  push_cast at hm_A
  rw [hpA, zero_mul, zero_add] at hm_A
  exact hm_A.symm

lemma cancel_nat_of_not_dvd {A : Type} [CommRing A] {p : ℕ} (hp : Nat.Prime p)
    (hpA : (p : A) = 0) {k : ℕ} (hk : ¬ p ∣ k) {x : A} (hx : (k : A) * x = 0) :
    x = 0 := by
  have h1 := mul_invMod_eq_one hp hpA hk
  calc
    x = 1 * x := (one_mul x).symm
    _ = ((k : A) * (((k : ZMod p)⁻¹).val : A)) * x := by rw [h1]
    _ = (((k : ZMod p)⁻¹).val : A) * ((k : A) * x) := by ring
    _ = 0 := by rw [hx, mul_zero]

lemma factorial_pred_eq_neg_one {A : Type} [CommRing A] {p : ℕ} (hp : Nat.Prime p)
    (hpA : (p : A) = 0) :
    (((p - 1).factorial : ℕ) : A) = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hw : (((p - 1).factorial + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.wilsons_lemma p]
    ring
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff ((p - 1).factorial + 1) p).mp hw
  have hqA := congr_arg (Nat.cast : ℕ → A) hq
  push_cast at hqA
  rw [hpA, zero_mul] at hqA
  exact eq_neg_of_add_eq_zero_left hqA

lemma choose_div_mul {p k : ℕ} (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) :
    (p - k) * (Nat.choose p k / p) = Nat.choose (p - 1) k := by
  have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self hk0.ne' hkp
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  calc
    p * ((p - k) * (Nat.choose p k / p)) = (p - k) * (p * (Nat.choose p k / p)) := by ring
    _ = (p - k) * Nat.choose p k := by rw [Nat.mul_div_cancel' hdvd]
    _ = Nat.choose p k * (p - k) := Nat.mul_comm _ _
    _ = Nat.choose (p - 1) k * p := by
      have h := Nat.choose_mul_succ_eq (p - 1) k
      rw [hp1] at h
      exact h.symm
    _ = p * Nat.choose (p - 1) k := Nat.mul_comm _ _

lemma sum_choose_div_sum_pow {A : Type} [CommRing A] {p : ℕ} (hp : Nat.Prime p)
    (hpA : (p : A) = 0) :
    (∑ m ∈ Finset.range p, ∑ k ∈ Finset.Ioo 0 p,
      ((Nat.choose p k / p : ℕ) : A) * (m : A) ^ k) = -1 := by
  have hZ : (p : ℤ) * (∑ m ∈ Finset.range p, ∑ k ∈ Finset.Ioo 0 p,
      ((Nat.choose p k / p : ℕ) : ℤ) * (m : ℤ) ^ k) =
      (p : ℤ) * ((p : ℤ) ^ (p - 1) - 1) := by
    rw [Finset.mul_sum]
    have hinner : ∀ m : ℕ, (p : ℤ) * ∑ k ∈ Finset.Ioo 0 p,
        ((Nat.choose p k / p : ℕ) : ℤ) * (m : ℤ) ^ k =
        (((m + 1 : ℕ) : ℤ) ^ p - (m : ℤ) ^ p - 1) := by
      intro m
      rw [Finset.mul_sum]
      have h1 : ∀ k ∈ Finset.Ioo 0 p,
          (p : ℤ) * (((Nat.choose p k / p : ℕ) : ℤ) * (m : ℤ) ^ k) =
          (Nat.choose p k : ℤ) * (m : ℤ) ^ k := by
        intro k hk
        rw [Finset.mem_Ioo] at hk
        have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self hk.1.ne' hk.2
        rw [← mul_assoc]
        congr 1
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [Finset.sum_congr rfl h1]
      have hbin : ((m : ℤ) + 1) ^ p = ∑ k ∈ Finset.range (p + 1),
          (Nat.choose p k : ℤ) * (m : ℤ) ^ k := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro k _
        rw [one_pow, mul_one, mul_comm]
      have hsplit : ∑ k ∈ Finset.range (p + 1), (Nat.choose p k : ℤ) * (m : ℤ) ^ k =
          1 + (∑ k ∈ Finset.Ioo 0 p, (Nat.choose p k : ℤ) * (m : ℤ) ^ k) + (m : ℤ) ^ p := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
        have hpos : 0 < p := hp.pos
        have hIco : Finset.Ico 1 p = Finset.Ioo 0 p := by ext x; simp [Nat.succ_le_iff]
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hpos, hIco]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_assoc]
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
      rw [hcast, hbin, hsplit]
      ring
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun m : ℕ => (m : ℤ) ^ p) p]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hp0 : ((0 : ℕ) : ℤ) ^ p = 0 := by simp [hp.ne_zero]
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    have hpp : (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) := by
      rw [congrArg ((p : ℤ) ^ ·) hp1.symm, pow_succ']
    rw [hp0, sub_zero, hpp]
    ring
  have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hZ2 := mul_left_cancel₀ hpZ hZ
  have hA := congr_arg (Int.cast : ℤ → A) hZ2
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_sub, Int.cast_one, Int.cast_neg] at hA
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  rw [hpA, zero_pow hp1, zero_sub] at hA
  exact hA

end CharPHelpers

section PowerSeriesHelpers

lemma coeff_mul_range {A : Type} [CommRing A] (n : ℕ) (f g : PowerSeries A) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma coeff_pow_lt_eq_zero {A : Type} [CommRing A] {u : PowerSeries A}
    (hu : PowerSeries.constantCoeff u = 0) :
    ∀ (i k : ℕ), k < i → PowerSeries.coeff k (u ^ i) = 0 := by
  intro i
  induction i with
  | zero => intro k hk; omega
  | succ i ih =>
    intro k hk
    rw [pow_succ, coeff_mul_range]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hji : j < i
    · rw [ih j hji, zero_mul]
    · have hj_eq : j = i := by omega
      have hkj : k - j = 0 := by omega
      rw [hkj, PowerSeries.coeff_zero_eq_constantCoeff, hu, mul_zero]

lemma coeff_mul_lt_eq_zero {A : Type} [CommRing A] {u v : PowerSeries A} {i j : ℕ}
    (hu : ∀ k < i, PowerSeries.coeff k u = 0)
    (hv : ∀ k < j, PowerSeries.coeff k v = 0)
    {k : ℕ} (hk : k < i + j) :
    PowerSeries.coeff k (u * v) = 0 := by
  rw [coeff_mul_range]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  by_cases hri : r < i
  · rw [hu r hri, zero_mul]
  · have hkr : k - r < j := by omega
    rw [hv (k - r) hkr, mul_zero]

lemma mv_coeff_pow_lt_eq_zero {σ A : Type} [DecidableEq σ] [CommRing A] {u : MvPowerSeries σ A}
    (hu : MvPowerSeries.constantCoeff u = 0) :
    ∀ (i : ℕ) (d : σ →₀ ℕ), d.degree < i → MvPowerSeries.coeff d (u ^ i) = 0 := by
  intro i
  induction i with
  | zero => intro d hd; omega
  | succ i ih =>
    intro d hd
    rw [pow_succ, MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨d₁, d₂⟩ hd12
    rw [Finset.mem_antidiagonal] at hd12
    have hdeg : d₁.degree + d₂.degree = d.degree := by
      rw [← hd12, map_add]
    by_cases h1 : d₁.degree < i
    · rw [ih d₁ h1, zero_mul]
    · have h2 : d₂ = 0 := by
        have h2d : d₂.degree = 0 := by omega
        exact (Finsupp.degree_eq_zero_iff d₂).mp h2d
      rw [h2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu, mul_zero]

lemma fin2_eq_add (d : Fin 2 →₀ ℕ) :
    d = d 0 • Finsupp.single 0 1 + d 1 • Finsupp.single 1 1 := by
  ext i
  fin_cases i <;> simp

lemma fin2_degree (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  calc
    d.degree = (d 0 • Finsupp.single (0 : Fin 2) 1 + d 1 • Finsupp.single (1 : Fin 2) 1).degree := by
      rw [← fin2_eq_add d]
    _ = d 0 + d 1 := by simp

lemma fin2_antidiagonal {A : Type} [AddCommMonoid A] (a b : ℕ)
    (f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → A) :
    (∑ p ∈ Finset.antidiagonal (a • Finsupp.single 0 1 + b • Finsupp.single 1 1), f p) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        f (i • Finsupp.single 0 1 + j • Finsupp.single 1 1,
          (a - i) • Finsupp.single 0 1 + (b - j) • Finsupp.single 1 1) := by
  let d : Fin 2 →₀ ℕ := a • Finsupp.single 0 1 + b • Finsupp.single 1 1
  have hd0 : d 0 = a := by simp [d]
  have hd1 : d 1 = b := by simp [d]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => (p.1 0, p.1 1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = a := by simpa [hd0] using congr_fun (congr_arg DFunLike.coe hp) 0
    have h1 : p.1 1 + p.2 1 = b := by simpa [hd1] using congr_fun (congr_arg DFunLike.coe hp) 1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_antidiagonal] at hp₁ hp₂
    have h0 : p₁.1 0 = p₂.1 0 := congr_arg Prod.fst h
    have h1 : p₁.1 1 = p₂.1 1 := congr_arg Prod.snd h
    have hp1_eq : p₁.1 = p₂.1 := by
      ext i
      fin_cases i <;> simp [h0, h1]
    apply Prod.ext
    · exact hp1_eq
    · have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := hp₁.trans hp₂.symm
      rw [hp1_eq] at h2
      exact add_left_cancel h2
  · intro ⟨i, j⟩ hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    refine ⟨(i • Finsupp.single 0 1 + j • Finsupp.single 1 1,
        (a - i) • Finsupp.single 0 1 + (b - j) • Finsupp.single 1 1), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal]
      ext k
      fin_cases k <;> simp [d] <;> omega
    · simp
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = a := by simpa [hd0] using congr_fun (congr_arg DFunLike.coe hp) 0
    have h1 : p.1 1 + p.2 1 = b := by simpa [hd1] using congr_fun (congr_arg DFunLike.coe hp) 1
    have hp1 : p.1 = p.1 0 • Finsupp.single 0 1 + p.1 1 • Finsupp.single 1 1 := fin2_eq_add p.1
    have hp2 : p.2 = (a - p.1 0) • Finsupp.single 0 1 + (b - p.1 1) • Finsupp.single 1 1 := by
      ext k
      fin_cases k <;> simp <;> omega
    conv_lhs => rw [← Prod.eta p, hp1, hp2]

lemma unit_degree_eq (n : ℕ) : (Finsupp.single () n).degree = n := by
  simp

end PowerSeriesHelpers

section RingFPS

def F2 {A : Type} (F : ℕ → ℕ → A) : MvPowerSeries (Fin 2) A :=
  fun d => F (d 0) (d 1)

def toPS (R : CommRingS) (f : FPS R) : PowerSeries R.E :=
  letI := commRingOfS R
  PowerSeries.mk f

lemma toPS_zero (R : CommRingS) :
    letI := commRingOfS R
    toPS R (zeroFPS R) = 0 := by
  letI := commRingOfS R
  ext n
  simp [toPS, zeroFPS]
  rfl

lemma toPS_one (R : CommRingS) :
    letI := commRingOfS R
    toPS R (oneFPS R) = 1 := by
  let _ := commRingOfS R
  ext n
  simp [toPS, oneFPS, PowerSeries.coeff_one]
  split_ifs <;> rfl

lemma toPS_varT (R : CommRingS) :
    letI := commRingOfS R
    toPS R (varT R) = PowerSeries.X := by
  let _ := commRingOfS R
  ext n
  simp [toPS, varT, PowerSeries.coeff_X]
  split_ifs <;> rfl

lemma toPS_smulFPS (R : CommRingS) (c : R.E) (f : FPS R) :
    letI := commRingOfS R
    toPS R (smulFPS R c f) = PowerSeries.C c * toPS R f := by
  letI := commRingOfS R
  ext n
  simp [toPS, smulFPS, PowerSeries.coeff_C_mul]
  rfl

lemma toPS_mulFPS (R : CommRingS) (f g : FPS R) :
    letI := commRingOfS R
    toPS R (mulFPS R f g) = toPS R f * toPS R g := by
  letI := commRingOfS R
  ext n
  simp only [toPS, PowerSeries.coeff_mk, mulFPS, sumNat_eq, coeff_mul_range]
  rfl

lemma toPS_powFPS (R : CommRingS) (f : FPS R) (k : ℕ) :
    letI := commRingOfS R
    toPS R (powFPS R f k) = (toPS R f) ^ k := by
  letI := commRingOfS R
  induction k with
  | zero => exact toPS_one R
  | succ k ih =>
    change toPS R (mulFPS R (powFPS R f k) f) = (toPS R f) ^ (k + 1)
    rw [toPS_mulFPS, ih, pow_succ]

lemma toPS_derivFPS (R : CommRingS) (f : FPS R) :
    letI := commRingOfS R
    toPS R (derivFPS R f) = PowerSeries.derivative R.E (toPS R f) := by
  letI := commRingOfS R
  ext n
  simp only [toPS, PowerSeries.coeff_mk, derivFPS, PowerSeries.coeff_derivative, natCastR_eq]
  change (n + 1 : R.E) * f (n + 1) = f (n + 1) * (n + 1 : R.E)
  rw [mul_comm]

lemma toPS_eval2 {R : CommRingS} (G : FormalGroupLaw R) (g h : FPS R)
    (hg0 : g 0 = R.zero) (hh0 : h 0 = R.zero) :
    letI := commRingOfS R
    toPS R (eval2 R G.F g h) =
      MvPowerSeries.subst ![toPS R g, toPS R h] (F2 G.F) := by
  letI := commRingOfS R
  ext n
  have ha : MvPowerSeries.HasSubst ![toPS R g, toPS R h] := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro s
    fin_cases s
    · dsimp
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero (), toPS]
      change PowerSeries.coeff 0 (PowerSeries.mk g) = R.zero
      rw [PowerSeries.coeff_mk]; exact hg0
    · dsimp
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero (), toPS]
      change PowerSeries.coeff 0 (PowerSeries.mk h) = R.zero
      rw [PowerSeries.coeff_mk]; exact hh0
  rw [toPS, PowerSeries.coeff_mk]
  have hlhs : eval2 R G.F g h n =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        G.F i j * PowerSeries.coeff n (toPS R g ^ i * toPS R h ^ j) := by
    simp only [eval2, sumNat_eq]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    change R.mul (G.F i j) (mulFPS R (powFPS R g i) (powFPS R h j) n) = _
    rw [← PowerSeries.coeff_mk n (mulFPS R (powFPS R g i) (powFPS R h j))]
    change G.F i j * PowerSeries.coeff n (toPS R (mulFPS R (powFPS R g i) (powFPS R h j))) = _
    rw [toPS_mulFPS, toPS_powFPS, toPS_powFPS]
  rw [hlhs]
  change _ =
      PowerSeries.coeff n (MvPowerSeries.subst ![toPS R g, toPS R h] (F2 G.F))
  change _ =
      MvPowerSeries.coeff (Finsupp.single () n) (MvPowerSeries.subst ![toPS R g, toPS R h] (F2 G.F))
  rw [MvPowerSeries.coeff_subst ha]
  have hprod : ∀ (e : Fin 2 →₀ ℕ),
      (e.prod fun s k => ![toPS R g, toPS R h] s ^ k) =
        toPS R g ^ (e 0) * toPS R h ^ (e 1) := by
    intro e
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp [Fin.prod_univ_two]
  have hvanish : ∀ (e : Fin 2 →₀ ℕ), n < e 0 + e 1 →
      F2 G.F e • MvPowerSeries.coeff (Finsupp.single () n)
        (e.prod fun s k => ![toPS R g, toPS R h] s ^ k) = 0 := by
    intro e he
    rw [hprod e, smul_eq_mul]
    have hcoeff0 : PowerSeries.coeff n (toPS R g ^ (e 0) * toPS R h ^ (e 1)) = 0 := by
      apply coeff_mul_lt_eq_zero (i := e 0) (j := e 1) _ _ he
      · exact coeff_pow_lt_eq_zero
          (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, toPS, PowerSeries.coeff_mk]; exact hg0) (e 0)
      · exact coeff_pow_lt_eq_zero
          (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, toPS, PowerSeries.coeff_mk]; exact hh0) (e 1)
    change F2 G.F e * PowerSeries.coeff n (toPS R g ^ (e 0) * toPS R h ^ (e 1)) = 0
    rw [hcoeff0, mul_zero]
  let S : Finset (Fin 2 →₀ ℕ) :=
    (Finset.sigma (Finset.range (n + 1)) (fun i => Finset.range (n + 1 - i))).image
      (fun ⟨i, j⟩ => i • Finsupp.single 0 1 + j • Finsupp.single 1 1)
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · rw [Finset.sum_image]
    · rw [Finset.sum_sigma']
      apply Finset.sum_congr rfl
      rintro ⟨i, j⟩ _
      dsimp only
      have he0 : (i • Finsupp.single (0 : Fin 2) (1 : ℕ) + j • Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = i := by simp
      have he1 : (i • Finsupp.single (0 : Fin 2) (1 : ℕ) + j • Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = j := by simp
      rw [hprod, smul_eq_mul, MvPowerSeries.coeff_apply]
      change G.F i j * PowerSeries.coeff n (toPS R g ^ i * toPS R h ^ j) =
        F2 G.F (i • Finsupp.single (0 : Fin 2) (1 : ℕ) + j • Finsupp.single (1 : Fin 2) (1 : ℕ)) *
          PowerSeries.coeff n (toPS R g ^ ((i • Finsupp.single (0 : Fin 2) (1 : ℕ) + j • Finsupp.single (1 : Fin 2) (1 : ℕ)) 0) *
            toPS R h ^ ((i • Finsupp.single (0 : Fin 2) (1 : ℕ) + j • Finsupp.single (1 : Fin 2) (1 : ℕ)) 1))
      simp only [F2, he0, he1]
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      dsimp only at h
      have h0 := congr_fun (congr_arg DFunLike.coe h) 0
      have h1 := congr_fun (congr_arg DFunLike.coe h) 1
      simp at h0 h1
      ext <;> simp [h0, h1]
  · intro e he
    rw [Function.mem_support] at he
    have hle : e 0 + e 1 ≤ n := by
      by_contra hlt
      exact he (by simpa only [MvPowerSeries.coeff_apply] using hvanish e (by omega))
    rw [Finset.mem_coe]
    dsimp only [S]
    rw [Finset.mem_image]
    refine ⟨⟨e 0, e 1⟩, ?_, (fin2_eq_add e).symm⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    dsimp only
    exact ⟨by omega, by omega⟩

lemma mulBy_zero_coeff {R : CommRingS} (G : FormalGroupLaw R) (m : ℕ) :
    mulBy G m 0 = R.zero := by
  let _ := commRingOfS R
  induction m with
  | zero => rfl
  | succ m ih =>
    change eval2 R G.F (mulBy G m) (varT R) 0 = R.zero
    simp only [eval2, sumNat_eq]
    rw [Finset.sum_range_one, Finset.sum_range_one]
    have h0 : G.F 0 0 = R.zero := by simpa using G.unit_right 0
    have hz : R.zero = 0 := rfl
    change G.F 0 0 * _ = 0
    rw [h0, hz, zero_mul]

def etaPS (R : CommRingS) (G : FormalGroupLaw R) : PowerSeries R.E :=
  toPS R (invDiffUnit G)

lemma etaPS_constantCoeff {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    PowerSeries.constantCoeff (etaPS R G) = 1 := by
  let _ := commRingOfS R
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, etaPS, toPS, PowerSeries.coeff_mk]
  change G.F 0 1 = R.one
  simpa using G.unit_left 1

lemma etaPS_isUnit {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    IsUnit (etaPS R G) := by
  let _ := commRingOfS R
  exact PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [etaPS_constantCoeff G]; exact isUnit_one)

def omegaPS (R : CommRingS) (G : FormalGroupLaw R) : PowerSeries R.E :=
  letI := commRingOfS R
  ↑((etaPS_isUnit G).unit⁻¹)

lemma omega_mul_eta {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    omegaPS R G * etaPS R G = 1 := by
  let _ := commRingOfS R
  exact (etaPS_isUnit G).unit.inv_mul

lemma eta_mul_omega {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    etaPS R G * omegaPS R G = 1 := by
  let _ := commRingOfS R
  exact (etaPS_isUnit G).unit.mul_inv

lemma omegaPS_constantCoeff {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    PowerSeries.constantCoeff (omegaPS R G) = 1 := by
  let _ := commRingOfS R
  have h := congr_arg PowerSeries.constantCoeff (omega_mul_eta G)
  rw [map_mul, map_one, etaPS_constantCoeff G, mul_one] at h
  exact h

end RingFPS

section InvarianceFromAssoc

lemma powFPS3_varX3 (R : CommRingS) (i x y z : ℕ) :
    powFPS3 R (varX3 R) i x y z = if x = i ∧ y = 0 ∧ z = 0 then R.one else R.zero := by
  let _ := commRingOfS R
  induction i generalizing x y z with
  | zero => simp [powFPS3, oneFPS3]
  | succ i ih =>
    change mulFPS3 R (powFPS3 R (varX3 R) i) (varX3 R) x y z = _
    simp only [mulFPS3, sumNat_eq, ih, varX3]
    change (∑ a ∈ Finset.range (x + 1), ∑ b ∈ Finset.range (y + 1), ∑ c ∈ Finset.range (z + 1),
        (if a = i ∧ b = 0 ∧ c = 0 then (1 : R.E) else 0) *
          (if x - a = 1 ∧ y - b = 0 ∧ z - c = 0 then 1 else 0)) =
        if x = i + 1 ∧ y = 0 ∧ z = 0 then 1 else 0
    by_cases hx : x = i + 1 ∧ y = 0 ∧ z = 0
    · rcases hx with ⟨rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single i]
      · rw [Finset.sum_range_one, Finset.sum_range_one]
        simp
      · intro a _ hne
        rw [Finset.sum_eq_zero]; intro b _
        rw [Finset.sum_eq_zero]; intro c _
        simp [hne]
      · intro hi; exfalso; exact hi (Finset.mem_range.mpr (by omega))
    · rw [if_neg hx]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      split_ifs with h1 h2
      · exfalso; rcases h1 with ⟨rfl, rfl, rfl⟩; exact hx ⟨by omega, by omega, by omega⟩
      · simp
      · simp
      · simp

lemma powFPS3_varY3 (R : CommRingS) (j x y z : ℕ) :
    powFPS3 R (varY3 R) j x y z = if x = 0 ∧ y = j ∧ z = 0 then R.one else R.zero := by
  let _ := commRingOfS R
  induction j generalizing x y z with
  | zero => simp [powFPS3, oneFPS3]
  | succ j ih =>
    change mulFPS3 R (powFPS3 R (varY3 R) j) (varY3 R) x y z = _
    simp only [mulFPS3, sumNat_eq, ih, varY3]
    change (∑ a ∈ Finset.range (x + 1), ∑ b ∈ Finset.range (y + 1), ∑ c ∈ Finset.range (z + 1),
        (if a = 0 ∧ b = j ∧ c = 0 then (1 : R.E) else 0) *
          (if x - a = 0 ∧ y - b = 1 ∧ z - c = 0 then 1 else 0)) =
        if x = 0 ∧ y = j + 1 ∧ z = 0 then 1 else 0
    by_cases hy : x = 0 ∧ y = j + 1 ∧ z = 0
    · rcases hy with ⟨rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩, Finset.sum_range_one, Finset.sum_eq_single j]
      · simp
      · intro b _ hne
        rw [Finset.sum_eq_zero]; intro c _
        simp [hne]
      · intro hj; exfalso; exact hj (Finset.mem_range.mpr (by omega))
    · rw [if_neg hy]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      split_ifs with h1 h2
      · exfalso; rcases h1 with ⟨rfl, rfl, rfl⟩; exact hy ⟨by omega, by omega, by omega⟩
      · simp
      · simp
      · simp

lemma powFPS3_varZ3 (R : CommRingS) (k x y z : ℕ) :
    powFPS3 R (varZ3 R) k x y z = if x = 0 ∧ y = 0 ∧ z = k then R.one else R.zero := by
  let _ := commRingOfS R
  induction k generalizing x y z with
  | zero => simp [powFPS3, oneFPS3]
  | succ k ih =>
    change mulFPS3 R (powFPS3 R (varZ3 R) k) (varZ3 R) x y z = _
    simp only [mulFPS3, sumNat_eq, ih, varZ3]
    change (∑ a ∈ Finset.range (x + 1), ∑ b ∈ Finset.range (y + 1), ∑ c ∈ Finset.range (z + 1),
        (if a = 0 ∧ b = 0 ∧ c = k then (1 : R.E) else 0) *
          (if x - a = 0 ∧ y - b = 0 ∧ z - c = 1 then 1 else 0)) =
        if x = 0 ∧ y = 0 ∧ z = k + 1 then 1 else 0
    by_cases hz : x = 0 ∧ y = 0 ∧ z = k + 1
    · rcases hz with ⟨rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩, Finset.sum_range_one, Finset.sum_range_one,
        Finset.sum_eq_single k]
      · simp
      · intro c _ hne; simp [hne]
      · intro hk; exfalso; exact hk (Finset.mem_range.mpr (by omega))
    · rw [if_neg hz]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      split_ifs with h1 h2
      · exfalso; rcases h1 with ⟨rfl, rfl, rfl⟩; exact hz ⟨by omega, by omega, by omega⟩
      · simp
      · simp
      · simp

lemma eval2In3_varX3_varY3 (R : CommRingS) (F : FPS2 R) (x y z : ℕ) :
    eval2In3 R F (varX3 R) (varY3 R) x y z = if z = 0 then F x y else R.zero := by
  let _ := commRingOfS R
  simp only [eval2In3, sumNat_eq, mulFPS3, powFPS3_varX3, powFPS3_varY3]
  change (∑ i ∈ Finset.range (x + y + z + 1), ∑ j ∈ Finset.range (x + y + z + 1 - i),
      F i j * (∑ a ∈ Finset.range (x + 1), ∑ b ∈ Finset.range (y + 1), ∑ c ∈ Finset.range (z + 1),
        (if a = i ∧ b = 0 ∧ c = 0 then (1 : R.E) else 0) *
          (if x - a = 0 ∧ y - b = j ∧ z - c = 0 then 1 else 0))) =
      if z = 0 then F x y else 0
  by_cases hz : z = 0
  · subst hz
    rw [if_pos rfl, Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hne
            rw [Finset.sum_range_one]; simp [hne]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos y))
        · intro a _ hne
          rw [Finset.sum_eq_zero]; intro b _
          rw [Finset.sum_range_one]; simp [hne]
        · intro hx; exfalso; exact hx (Finset.mem_range.mpr (by omega))
      · intro j _ hne
        have hzero : (∑ a ∈ Finset.range (x + 1), ∑ b ∈ Finset.range (y + 1),
            ∑ c ∈ Finset.range 1,
              (if a = x ∧ b = 0 ∧ c = 0 then (1 : R.E) else 0) *
                (if x - a = 0 ∧ y - b = j ∧ 0 - c = 0 then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro a _
          apply Finset.sum_eq_zero; intro b _
          rw [Finset.sum_range_one]
          split_ifs with h1 h2
          · exfalso; rcases h1 with ⟨rfl, rfl, _⟩; exact hne h2.2.1.symm
          · simp
          · simp
          · simp
        rw [hzero, mul_zero]
      · intro hy; exfalso; exact hy (Finset.mem_range.mpr (by omega))
    · intro i _ hne
      apply Finset.sum_eq_zero; intro j _
      have hzero : (∑ a ∈ Finset.range (x + 1), ∑ b ∈ Finset.range (y + 1),
          ∑ c ∈ Finset.range 1,
            (if a = i ∧ b = 0 ∧ c = 0 then (1 : R.E) else 0) *
              (if x - a = 0 ∧ y - b = j ∧ 0 - c = 0 then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro b _
        rw [Finset.mem_range] at ha
        rw [Finset.sum_range_one]
        split_ifs with h1 h2
        · exfalso; rcases h1 with ⟨rfl, _, _⟩; exact hne (by have := h2.1; omega)
        · simp
        · simp
        · simp
      rw [hzero, mul_zero]
    · intro hx; exfalso; exact hx (Finset.mem_range.mpr (by omega))
  · rw [if_neg hz]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    have hzero : (∑ a ∈ Finset.range (x + 1), ∑ b ∈ Finset.range (y + 1),
        ∑ c ∈ Finset.range (z + 1),
          (if a = i ∧ b = 0 ∧ c = 0 then (1 : R.E) else 0) *
            (if x - a = 0 ∧ y - b = j ∧ z - c = 0 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      split_ifs with h1 h2
      · exfalso; exact hz (by omega)
      · simp
      · simp
      · simp
    rw [hzero, mul_zero]

lemma eval2In3_varY3_varZ3 (R : CommRingS) (F : FPS2 R) (x y z : ℕ) :
    eval2In3 R F (varY3 R) (varZ3 R) x y z = if x = 0 then F y z else R.zero := by
  let _ := commRingOfS R
  simp only [eval2In3, sumNat_eq, mulFPS3, powFPS3_varY3, powFPS3_varZ3]
  change (∑ i ∈ Finset.range (x + y + z + 1), ∑ j ∈ Finset.range (x + y + z + 1 - i),
      F i j * (∑ a ∈ Finset.range (x + 1), ∑ b ∈ Finset.range (y + 1), ∑ c ∈ Finset.range (z + 1),
        (if a = 0 ∧ b = i ∧ c = 0 then (1 : R.E) else 0) *
          (if x - a = 0 ∧ y - b = 0 ∧ z - c = j then 1 else 0))) =
      if x = 0 then F y z else 0
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl, Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_range_one, Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro c _ hne; simp [hne]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos z))
        · intro b _ hne
          rw [Finset.sum_eq_zero]; intro c _; simp [hne]
        · intro hy; exfalso; exact hy (Finset.mem_range.mpr (by omega))
      · intro j _ hne
        have hzero : (∑ a ∈ Finset.range 1, ∑ b ∈ Finset.range (y + 1),
            ∑ c ∈ Finset.range (z + 1),
              (if a = 0 ∧ b = y ∧ c = 0 then (1 : R.E) else 0) *
                (if 0 - a = 0 ∧ y - b = 0 ∧ z - c = j then 1 else 0)) = 0 := by
          rw [Finset.sum_range_one]
          apply Finset.sum_eq_zero; intro b _
          apply Finset.sum_eq_zero; intro c _
          split_ifs with h1 h2
          · exfalso; rcases h1 with ⟨_, rfl, rfl⟩; exact hne h2.2.2.symm
          · simp
          · simp
          · simp
        rw [hzero, mul_zero]
      · intro hz; exfalso; exact hz (Finset.mem_range.mpr (by omega))
    · intro i _ hne
      apply Finset.sum_eq_zero; intro j _
      have hzero : (∑ a ∈ Finset.range 1, ∑ b ∈ Finset.range (y + 1),
          ∑ c ∈ Finset.range (z + 1),
            (if a = 0 ∧ b = i ∧ c = 0 then (1 : R.E) else 0) *
              (if 0 - a = 0 ∧ y - b = 0 ∧ z - c = j then 1 else 0)) = 0 := by
        rw [Finset.sum_range_one]
        apply Finset.sum_eq_zero; intro b hb
        rw [Finset.mem_range] at hb
        apply Finset.sum_eq_zero; intro c _
        split_ifs with h1 h2
        · exfalso; rcases h1 with ⟨_, rfl, _⟩; exact hne (by have := h2.2.1; omega)
        · simp
        · simp
        · simp
      rw [hzero, mul_zero]
    · intro hy; exfalso; exact hy (Finset.mem_range.mpr (by omega))
  · rw [if_neg hx]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    have hzero : (∑ a ∈ Finset.range (x + 1), ∑ b ∈ Finset.range (y + 1),
        ∑ c ∈ Finset.range (z + 1),
          (if a = 0 ∧ b = i ∧ c = 0 then (1 : R.E) else 0) *
            (if x - a = 0 ∧ y - b = 0 ∧ z - c = j then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      split_ifs with h1 h2
      · exfalso; exact hx (by omega)
      · simp
      · simp
      · simp
    rw [hzero, mul_zero]

lemma powFPS3_Fxy (R : CommRingS) (G : FormalGroupLaw R) (i x y z : ℕ) :
    letI := commRingOfS R
    powFPS3 R (eval2In3 R G.F (varX3 R) (varY3 R)) i x y z =
      if z = 0 then MvPowerSeries.coeff (x • Finsupp.single 0 1 + y • Finsupp.single 1 1)
        (F2 G.F ^ i) else 0 := by
  let _ := commRingOfS R
  induction i generalizing x y z with
  | zero =>
    simp only [powFPS3, oneFPS3, pow_zero]
    by_cases hz : z = 0
    · subst hz
      rw [if_pos rfl]
      by_cases hxy : x = 0 ∧ y = 0
      · rcases hxy with ⟨rfl, rfl⟩
        simp [MvPowerSeries.coeff_one]
        rfl
      · rw [if_neg (by tauto)]
        have hne : x • Finsupp.single (0 : Fin 2) (1 : ℕ) + y • Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ 0 := by
          intro h
          have h0 := congr_fun (congr_arg DFunLike.coe h) 0
          have h1 := congr_fun (congr_arg DFunLike.coe h) 1
          simp at h0 h1
          exact hxy ⟨h0, h1⟩
        change R.zero = MvPowerSeries.coeff _ (1 : MvPowerSeries (Fin 2) R.E)
        rw [MvPowerSeries.coeff_one, if_neg hne]
        rfl
    · rw [if_neg hz, if_neg (by tauto)]
      rfl
  | succ i ih =>
    change mulFPS3 R (powFPS3 R (eval2In3 R G.F (varX3 R) (varY3 R)) i)
        (eval2In3 R G.F (varX3 R) (varY3 R)) x y z = _
    have hmul : ∀ u v : R.E, R.mul u v = u * v := fun _ _ => rfl
    have h0 : R.zero = 0 := rfl
    simp only [mulFPS3, sumNat_eq, eval2In3_varX3_varY3, ih, hmul, h0]
    by_cases hz : z = 0
    · subst hz
      rw [if_pos rfl, pow_succ, MvPowerSeries.coeff_mul, fin2_antidiagonal]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_range_one]
      have hx' : ((x - a) • Finsupp.single (0 : Fin 2) (1 : ℕ) + (y - b) • Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = x - a := by simp
      have hy' : ((x - a) • Finsupp.single (0 : Fin 2) (1 : ℕ) + (y - b) • Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = y - b := by simp
      simp only [if_true, tsub_zero, MvPowerSeries.coeff_apply, F2, hx', hy']
    · rw [if_neg hz]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c hc
      rw [Finset.mem_range] at hc
      split_ifs with h1 h2
      · exfalso; omega
      · simp
      · simp
      · simp

lemma powFPS3_Fyz (R : CommRingS) (G : FormalGroupLaw R) (j : ℕ) :
    letI := commRingOfS R
    (∀ x y z, x ≠ 0 → powFPS3 R (eval2In3 R G.F (varY3 R) (varZ3 R)) j x y z = 0) ∧
    (∀ y, powFPS3 R (eval2In3 R G.F (varY3 R) (varZ3 R)) j 0 y 0 =
      if y = j then 1 else 0) ∧
    (∀ y, powFPS3 R (eval2In3 R G.F (varY3 R) (varZ3 R)) j 0 y 1 =
      if j ≤ y + 1 then (j : R.E) * G.F (y + 1 - j) 1 else 0) := by
  let _ := commRingOfS R
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x y z hx
      simp [powFPS3, oneFPS3, hx]
      rfl
    · intro y
      simp [powFPS3, oneFPS3]
      rfl
    · intro y
      simp [powFPS3, oneFPS3]
      rfl
  | succ j ih =>
    rcases ih with ⟨ihx, ih0, ih1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y z hx
      change mulFPS3 R (powFPS3 R _ j) (eval2In3 R G.F (varY3 R) (varZ3 R)) x y z = 0
      have hmul : ∀ u v : R.E, R.mul u v = u * v := fun _ _ => rfl
      have h0 : R.zero = 0 := rfl
      simp only [mulFPS3, sumNat_eq, eval2In3_varY3_varZ3, hmul, h0]
      apply Finset.sum_eq_zero; intro a ha
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      rw [Finset.mem_range] at ha
      by_cases ha0 : a = 0
      · subst ha0
        rw [if_neg (by omega), mul_zero]
      · rw [ihx a b c ha0, zero_mul]
    · intro y
      change mulFPS3 R (powFPS3 R _ j) (eval2In3 R G.F (varY3 R) (varZ3 R)) 0 y 0 = _
      have hmul : ∀ u v : R.E, R.mul u v = u * v := fun _ _ => rfl
      have h1 : R.one = 1 := rfl
      have h0 : R.zero = 0 := rfl
      simp only [mulFPS3, sumNat_eq, Nat.zero_add, Finset.sum_range_one, tsub_zero,
        eval2In3_varY3_varZ3, if_true, ih0, hmul, h0]
      have hur : ∀ m, G.F m 0 = if m = 1 then (1 : R.E) else 0 := G.unit_right
      simp_rw [hur]
      by_cases hy : y = j + 1
      · subst hy
        rw [if_pos rfl, Finset.sum_eq_single j]
        · simp
        · intro b _ hne; simp [hne]
        · intro hj; exfalso; exact hj (Finset.mem_range.mpr (by omega))
      · rw [if_neg hy]
        apply Finset.sum_eq_zero; intro b hb
        rw [Finset.mem_range] at hb
        split_ifs with h1 h2
        · exfalso; omega
        · simp
        · simp
        · simp
    · intro y
      change mulFPS3 R (powFPS3 R _ j) (eval2In3 R G.F (varY3 R) (varZ3 R)) 0 y 1 = _
      have hmul : ∀ u v : R.E, R.mul u v = u * v := fun _ _ => rfl
      have h1 : R.one = 1 := rfl
      have h0 : R.zero = 0 := rfl
      simp only [mulFPS3, sumNat_eq, Nat.zero_add, Finset.sum_range_one, tsub_zero,
        eval2In3_varY3_varZ3, if_true, hmul, h0]
      have hsplit : ∀ b, (∑ c ∈ Finset.range (1 + 1),
          powFPS3 R (eval2In3 R G.F (varY3 R) (varZ3 R)) j 0 b c * G.F (y - b) (1 - c)) =
          powFPS3 R (eval2In3 R G.F (varY3 R) (varZ3 R)) j 0 b 0 * G.F (y - b) 1 +
          powFPS3 R (eval2In3 R G.F (varY3 R) (varZ3 R)) j 0 b 1 * G.F (y - b) 0 := by
        intro b
        rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp_rw [hsplit, Finset.sum_add_distrib, ih0, ih1]
      have h1 : (∑ b ∈ Finset.range (y + 1),
          (if b = j then (1 : R.E) else 0) * G.F (y - b) 1) =
          if j ≤ y then G.F (y - j) 1 else 0 := by
        by_cases hj : j ≤ y
        · rw [if_pos hj, Finset.sum_eq_single j]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
        · rw [if_neg hj]
          apply Finset.sum_eq_zero; intro b hb
          rw [Finset.mem_range] at hb
          simp [show b ≠ j by omega]
      have h2 : (∑ b ∈ Finset.range (y + 1),
          (if j ≤ b + 1 then (j : R.E) * G.F (b + 1 - j) 1 else 0) * G.F (y - b) 0) =
          if 1 ≤ y ∧ j ≤ y then (j : R.E) * G.F (y - j) 1 else 0 := by
        have hur : ∀ m, G.F m 0 = if m = 1 then (1 : R.E) else 0 := G.unit_right
        simp_rw [hur]
        by_cases hy : 1 ≤ y
        · rw [Finset.sum_eq_single (y - 1)]
          · rw [if_pos (by omega : y - (y - 1) = 1), mul_one]
            by_cases hj : j ≤ y
            · rw [if_pos (by omega : j ≤ y - 1 + 1), if_pos ⟨hy, hj⟩]
              congr 2; omega
            · rw [if_neg (by omega), if_neg (by omega)]
          · intro b hb hne
            rw [Finset.mem_range] at hb
            rw [if_neg (by omega : ¬ y - b = 1), mul_zero]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
        · rw [if_neg (by omega)]
          apply Finset.sum_eq_zero; intro b hb
          rw [Finset.mem_range] at hb
          rw [if_neg (by omega : ¬ y - b = 1), mul_zero]
      rw [h1, h2]
      by_cases hjy : j ≤ y
      · have hy1 : 1 ≤ y ∨ j = 0 := by omega
        rcases hy1 with hy1 | rfl
        · rw [if_pos hjy, if_pos ⟨hy1, hjy⟩, if_pos (by omega : j + 1 ≤ y + 1)]
          have : y + 1 - (j + 1) = y - j := by omega
          rw [this]
          push_cast; ring
        · rw [if_pos (by omega : 0 ≤ y), if_pos (by omega : 0 + 1 ≤ y + 1)]
          simp
      · rw [if_neg hjy, if_neg (by omega : ¬ (1 ≤ y ∧ j ≤ y)), if_neg (by omega : ¬ j + 1 ≤ y + 1)]
        simp

lemma invariance_eq {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    PowerSeries.subst (F2 G.F) (etaPS R G) =
      MvPowerSeries.pderiv R.E 1 (F2 G.F) * PowerSeries.subst (MvPowerSeries.X 1) (etaPS R G) := by
  let _ := commRingOfS R
  ext d
  let a := d 0
  let b := d 1
  have hd_eq : d = a • Finsupp.single 0 1 + b • Finsupp.single 1 1 := fin2_eq_add d
  have hd_deg : d.degree = a + b := fin2_degree d
  have hF0 : MvPowerSeries.constantCoeff (F2 G.F) = 0 := by
    change G.F 0 0 = R.zero
    simpa using G.unit_right 0
  have ha_subst : MvPowerSeries.HasSubst (fun _ : Unit => F2 G.F) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hF0)
  have hX1_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
  have hlhs_ps : MvPowerSeries.coeff d (PowerSeries.subst (F2 G.F) (etaPS R G)) =
      ∑ i ∈ Finset.range (a + b + 1),
        G.F i 1 * MvPowerSeries.coeff d (F2 G.F ^ i) := by
    rw [PowerSeries.subst_def, MvPowerSeries.coeff_subst ha_subst]
    have hsub : Function.support (fun i : ℕ => PowerSeries.coeff i (etaPS R G) •
        MvPowerSeries.coeff d (F2 G.F ^ i)) ⊆ ↑(Finset.range (a + b + 1)) := by
      intro i hi
      rw [Function.mem_support, smul_eq_mul] at hi
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have h0 : MvPowerSeries.coeff d (F2 G.F ^ i) = 0 :=
        mv_coeff_pow_lt_eq_zero hF0 i d (by omega)
      exact hi (by rw [h0, mul_zero])
    rw [← finsum_comp_equiv (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm]
    have heq : ∀ i : ℕ, MvPowerSeries.coeff ((Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i) (etaPS R G) •
        MvPowerSeries.coeff d (((Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i).prod
          fun _ k => F2 G.F ^ k) =
        PowerSeries.coeff i (etaPS R G) • MvPowerSeries.coeff d (F2 G.F ^ i) := by
      intro i
      simp [PowerSeries.coeff]
    simp_rw [heq]
    rw [finsum_eq_sum_of_support_subset _ hsub]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul, etaPS, toPS, PowerSeries.coeff_mk]
    rfl
  have hrhs_ps : MvPowerSeries.coeff d (MvPowerSeries.pderiv R.E 1 (F2 G.F) *
      PowerSeries.subst (MvPowerSeries.X 1) (etaPS R G)) =
      ∑ k ∈ Finset.range (b + 1), ((k + 1 : R.E) * G.F a (k + 1)) * G.F (b - k) 1 := by
    have hX1_coeff : ∀ e : Fin 2 →₀ ℕ,
        MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.X 1) (etaPS R G)) =
          if e 0 = 0 then G.F (e 1) 1 else 0 := by
      intro e
      rw [PowerSeries.subst_def, MvPowerSeries.coeff_subst hX1_subst,
        ← finsum_comp_equiv (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm]
      have hstep : ∀ i : ℕ,
          MvPowerSeries.coeff ((Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i) (etaPS R G) •
          MvPowerSeries.coeff e (((Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i).prod
            fun _ k => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ k) =
          if e = Finsupp.single 1 i then G.F i 1 else 0 := by
        intro i
        have hidx : (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i = Finsupp.single () i := by
          ext; simp
        rw [hidx, Finsupp.prod_fintype _ _ (fun _ => by simp)]
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
          Finsupp.single_eq_same, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, smul_eq_mul]
        split_ifs with h
        · subst h
          change PowerSeries.coeff i (PowerSeries.mk (invDiffUnit G)) * 1 = G.F i 1
          rw [PowerSeries.coeff_mk, mul_one]
          rfl
        · rw [mul_zero]
      simp_rw [hstep]
      by_cases he0 : e 0 = 0
      · rw [if_pos he0, finsum_eq_single _ (e 1)]
        · rw [if_pos]
          ext s; fin_cases s <;> simp [he0]
        · intro i hi
          rw [if_neg]
          intro he
          exact hi (by simpa using (congr_fun (congr_arg DFunLike.coe he) 1).symm)
      · rw [if_neg he0, finsum_eq_zero_of_forall_eq_zero]
        intro i
        rw [if_neg]
        intro he
        exact he0 (by simpa using congr_fun (congr_arg DFunLike.coe he) 0)
    rw [hd_eq, MvPowerSeries.coeff_mul, fin2_antidiagonal, Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [MvPowerSeries.coeff_pderiv, hX1_coeff, if_pos (by simp)]
      have hadd : (a • Finsupp.single (0 : Fin 2) (1 : ℕ) + k • Finsupp.single (1 : Fin 2) (1 : ℕ) +
            Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = a ∧
          (a • Finsupp.single (0 : Fin 2) (1 : ℕ) + k • Finsupp.single (1 : Fin 2) (1 : ℕ) +
            Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = k + 1 := by
        simp
      have hsub : ((a - a) • Finsupp.single (0 : Fin 2) (1 : ℕ) + (b - k) • Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = b - k := by
        simp
      rw [hsub]
      have hF2 : MvPowerSeries.coeff (a • Finsupp.single (0 : Fin 2) (1 : ℕ) +
            k • Finsupp.single (1 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ)) (F2 G.F) =
          G.F a (k + 1) := by
        simp [MvPowerSeries.coeff_apply, F2]
      have h1k : (a • Finsupp.single (0 : Fin 2) (1 : ℕ) + k • Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = k := by simp
      rw [hF2, h1k]
      ring
    · intro i hi hne
      rw [Finset.mem_range] at hi
      apply Finset.sum_eq_zero; intro k _
      rw [hX1_coeff, if_neg (by simp; omega), mul_zero]
    · intro ha; exfalso; exact ha (Finset.mem_range.mpr (by omega))
  have hassoc := congr_fun (congr_fun (congr_fun G.assoc a) b) 1
  have hassoc_lhs : eval2In3 R G.F (eval2In3 R G.F (varX3 R) (varY3 R)) (varZ3 R) a b 1 =
      ∑ i ∈ Finset.range (a + b + 1), G.F i 1 * MvPowerSeries.coeff d (F2 G.F ^ i) := by
    have h1 : R.one = 1 := rfl
    have h0 : R.zero = 0 := rfl
    have hmul : ∀ u v : R.E, R.mul u v = u * v := fun _ _ => rfl
    rw [eval2In3]
    simp only [sumNat_eq, mulFPS3, powFPS3_Fxy, powFPS3_varZ3, h1, h0, hmul]
    have hinner : ∀ i j,
        (∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1), ∑ z ∈ Finset.range (1 + 1),
          (if z = 0 then MvPowerSeries.coeff (x • Finsupp.single 0 1 + y • Finsupp.single 1 1)
            (F2 G.F ^ i) else 0) *
            (if a - x = 0 ∧ b - y = 0 ∧ 1 - z = j then 1 else 0)) =
        if j = 1 then MvPowerSeries.coeff d (F2 G.F ^ i) else 0 := by
      intro i j
      by_cases hj : j = 1
      · subst hj
        rw [if_pos rfl, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp [hd_eq]
          · intro y hy hne
            rw [Finset.mem_range] at hy
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp [show b - y ≠ 0 by omega]
          · intro hb; exfalso; exact hb (Finset.mem_range.mpr (by omega))
        · intro x hx hne
          rw [Finset.mem_range] at hx
          apply Finset.sum_eq_zero; intro y _
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp [show a - x ≠ 0 by omega]
        · intro ha; exfalso; exact ha (Finset.mem_range.mpr (by omega))
      · rw [if_neg hj]
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [Ne.symm hj]
    change (∑ i ∈ Finset.range (a + b + 1 + 1), ∑ j ∈ Finset.range (a + b + 1 + 1 - i),
        G.F i j * _) = _
    simp_rw [hinner]
    rw [Finset.sum_range_succ]
    have hlast : (∑ j ∈ Finset.range (a + b + 1 + 1 - (a + b + 1)),
        G.F (a + b + 1) j * (if j = 1 then MvPowerSeries.coeff d (F2 G.F ^ (a + b + 1)) else 0)) =
        0 := by
      have h0 : MvPowerSeries.coeff d (F2 G.F ^ (a + b + 1)) = 0 :=
        mv_coeff_pow_lt_eq_zero hF0 (a + b + 1) d (by omega)
      simp [h0]
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hne; simp [hne]
    · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
  have hassoc_rhs : eval2In3 R G.F (varX3 R) (eval2In3 R G.F (varY3 R) (varZ3 R)) a b 1 =
      ∑ k ∈ Finset.range (b + 1), ((k + 1 : R.E) * G.F a (k + 1)) * G.F (b - k) 1 := by
    have h1 : R.one = 1 := rfl
    have h0 : R.zero = 0 := rfl
    have hmul : ∀ u v : R.E, R.mul u v = u * v := fun _ _ => rfl
    rw [eval2In3]
    simp only [sumNat_eq, mulFPS3, powFPS3_varX3, h1, h0, hmul]
    have hinner : ∀ i j,
        (∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1), ∑ z ∈ Finset.range (1 + 1),
          (if x = i ∧ y = 0 ∧ z = 0 then (1 : R.E) else 0) *
            powFPS3 R (eval2In3 R G.F (varY3 R) (varZ3 R)) j (a - x) (b - y) (1 - z)) =
        if i = a then powFPS3 R (eval2In3 R G.F (varY3 R) (varZ3 R)) j 0 b 1 else 0 := by
      intro i j
      by_cases hi : i = a
      · subst hi
        rw [if_pos rfl, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro z _ hzn; simp [hzn]
            · intro hz0; exfalso; exact hz0 (Finset.mem_range.mpr (by omega))
          · intro y _ hyn
            apply Finset.sum_eq_zero; intro z _
            simp [hyn]
          · intro hy0; exfalso; exact hy0 (Finset.mem_range.mpr (Nat.succ_pos b))
        · intro x _ hne
          apply Finset.sum_eq_zero; intro y _
          apply Finset.sum_eq_zero; intro z _
          simp [hne]
        · intro ha; exfalso; exact ha (Finset.mem_range.mpr (by omega))
      · rw [if_neg hi]
        apply Finset.sum_eq_zero; intro x hx
        apply Finset.sum_eq_zero; intro y _
        apply Finset.sum_eq_zero; intro z _
        rw [Finset.mem_range] at hx
        by_cases hxa : x = i ∧ y = 0 ∧ z = 0
        · rcases hxa with ⟨rfl, rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl, rfl⟩, one_mul]
          exact (powFPS3_Fyz R G j).1 (a - x) b 1 (by omega)
        · rw [if_neg hxa, zero_mul]
    change (∑ i ∈ Finset.range (a + b + 1 + 1), ∑ j ∈ Finset.range (a + b + 1 + 1 - i),
        G.F i j * _) = _
    simp_rw [hinner]
    rw [Finset.sum_eq_single a]
    · simp only [(powFPS3_Fyz R G _).2.2]
      have hlen : a + b + 1 + 1 - a = (b + 1) + 1 := by omega
      rw [hlen, Finset.sum_range_succ']
      simp only [if_true, Nat.cast_zero, zero_mul, ite_self, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [if_pos (by omega)]
      have hsub : b + 1 - (k + 1) = b - k := by omega
      rw [hsub]
      push_cast
      ring
    · intro i _ hne
      apply Finset.sum_eq_zero; intro j _
      rw [if_neg hne, mul_zero]
    · intro ha; exfalso; exact ha (Finset.mem_range.mpr (by omega))
  rw [hlhs_ps, hrhs_ps, ← hassoc_lhs, ← hassoc_rhs]
  exact hassoc

lemma F2_pow_comm {R : CommRingS} (G : FormalGroupLaw R) (i a b : ℕ) :
    letI := commRingOfS R
    MvPowerSeries.coeff (a • Finsupp.single 0 1 + b • Finsupp.single 1 1) (F2 G.F ^ i) =
      MvPowerSeries.coeff (b • Finsupp.single 0 1 + a • Finsupp.single 1 1) (F2 G.F ^ i) := by
  let _ := commRingOfS R
  induction i generalizing a b with
  | zero =>
    simp only [pow_zero, MvPowerSeries.coeff_one]
    have h1 : a • Finsupp.single (0 : Fin 2) (1 : ℕ) + b • Finsupp.single (1 : Fin 2) (1 : ℕ) = 0 ↔ a = 0 ∧ b = 0 := by
      constructor
      · intro h
        have h0 := congr_fun (congr_arg DFunLike.coe h) 0
        have h1 := congr_fun (congr_arg DFunLike.coe h) 1
        simp at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨rfl, rfl⟩; simp
    have h2 : b • Finsupp.single (0 : Fin 2) (1 : ℕ) + a • Finsupp.single (1 : Fin 2) (1 : ℕ) = 0 ↔ b = 0 ∧ a = 0 := by
      constructor
      · intro h
        have h0 := congr_fun (congr_arg DFunLike.coe h) 0
        have h1 := congr_fun (congr_arg DFunLike.coe h) 1
        simp at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨rfl, rfl⟩; simp
    split_ifs with h1' h2' h2'
    · rfl
    · exfalso; exact h2' (h2.mpr (And.symm (h1.mp h1')))
    · exfalso; exact h1' (h1.mpr (And.symm (h2.mp h2')))
    · rfl
  | succ i ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul, fin2_antidiagonal, MvPowerSeries.coeff_mul,
      fin2_antidiagonal, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have hF : MvPowerSeries.coeff ((a - y) • Finsupp.single 0 1 + (b - x) • Finsupp.single 1 1)
        (F2 G.F) =
        MvPowerSeries.coeff ((b - x) • Finsupp.single 0 1 + (a - y) • Finsupp.single 1 1)
          (F2 G.F) := by
      have ha' : ((a - y) • Finsupp.single (0 : Fin 2) (1 : ℕ) + (b - x) • Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = a - y := by simp
      have hb' : ((a - y) • Finsupp.single (0 : Fin 2) (1 : ℕ) + (b - x) • Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = b - x := by simp
      have hc' : ((b - x) • Finsupp.single (0 : Fin 2) (1 : ℕ) + (a - y) • Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = b - x := by simp
      have hd' : ((b - x) • Finsupp.single (0 : Fin 2) (1 : ℕ) + (a - y) • Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = a - y := by simp
      simp only [MvPowerSeries.coeff_apply, F2, ha', hb', hc', hd']
      exact G.comm (a - y) (b - x)
    rw [ih y x, hF]

lemma invariance_eq_zero {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    PowerSeries.subst (F2 G.F) (etaPS R G) =
      MvPowerSeries.pderiv R.E 0 (F2 G.F) * PowerSeries.subst (MvPowerSeries.X 0) (etaPS R G) := by
  let _ := commRingOfS R
  ext d
  let a := d 0
  let b := d 1
  have hd_eq : d = a • Finsupp.single 0 1 + b • Finsupp.single 1 1 := fin2_eq_add d
  let d' : Fin 2 →₀ ℕ := b • Finsupp.single 0 1 + a • Finsupp.single 1 1
  have hF0 : MvPowerSeries.constantCoeff (F2 G.F) = 0 := by
    change G.F 0 0 = R.zero
    simpa using G.unit_right 0
  have ha_subst : MvPowerSeries.HasSubst (fun _ : Unit => F2 G.F) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hF0)
  have hX0_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
  have hX1_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
  have hsymm_lhs : MvPowerSeries.coeff d (PowerSeries.subst (F2 G.F) (etaPS R G)) =
      MvPowerSeries.coeff d' (PowerSeries.subst (F2 G.F) (etaPS R G)) := by
    rw [PowerSeries.subst_def, MvPowerSeries.coeff_subst ha_subst,
      MvPowerSeries.coeff_subst ha_subst,
      ← finsum_comp_equiv (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm,
      ← finsum_comp_equiv (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm]
    apply finsum_congr
    intro i
    have hidx : (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i = Finsupp.single () i := by
      ext; simp
    rw [hidx, Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
      Finsupp.single_eq_same, smul_eq_mul]
    rw [hd_eq, F2_pow_comm G i a b]
  have hinv := congr_arg (MvPowerSeries.coeff d') (invariance_eq G)
  rw [hsymm_lhs, hinv]
  have hX0_coeff : ∀ e : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.X 0) (etaPS R G)) =
        if e 1 = 0 then G.F (e 0) 1 else 0 := by
    intro e
    rw [PowerSeries.subst_def, MvPowerSeries.coeff_subst hX0_subst,
      ← finsum_comp_equiv (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm]
    have hstep : ∀ i : ℕ,
        MvPowerSeries.coeff ((Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i) (etaPS R G) •
        MvPowerSeries.coeff e (((Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i).prod
          fun _ k => (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ k) =
        if e = Finsupp.single 0 i then G.F i 1 else 0 := by
      intro i
      have hidx : (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i = Finsupp.single () i := by
        ext; simp
      rw [hidx, Finsupp.prod_fintype _ _ (fun _ => by simp)]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
        Finsupp.single_eq_same, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, smul_eq_mul]
      split_ifs with h
      · subst h
        change PowerSeries.coeff i (PowerSeries.mk (invDiffUnit G)) * 1 = G.F i 1
        rw [PowerSeries.coeff_mk, mul_one]
        rfl
      · rw [mul_zero]
    simp_rw [hstep]
    by_cases he1 : e 1 = 0
    · rw [if_pos he1, finsum_eq_single _ (e 0)]
      · rw [if_pos]
        ext s; fin_cases s <;> simp [he1]
      · intro i hi
        rw [if_neg]
        intro he
        exact hi (by simpa using (congr_fun (congr_arg DFunLike.coe he) 0).symm)
    · rw [if_neg he1, finsum_eq_zero_of_forall_eq_zero]
      intro i
      rw [if_neg]
      intro he
      exact he1 (by simpa using congr_fun (congr_arg DFunLike.coe he) 1)
  have hX1_coeff : ∀ e : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.X 1) (etaPS R G)) =
        if e 0 = 0 then G.F (e 1) 1 else 0 := by
    intro e
    rw [PowerSeries.subst_def, MvPowerSeries.coeff_subst hX1_subst,
      ← finsum_comp_equiv (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm]
    have hstep : ∀ i : ℕ,
        MvPowerSeries.coeff ((Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i) (etaPS R G) •
        MvPowerSeries.coeff e (((Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i).prod
          fun _ k => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ k) =
        if e = Finsupp.single 1 i then G.F i 1 else 0 := by
      intro i
      have hidx : (Finsupp.uniqueLinearEquiv ℕ ℕ ()).toEquiv.symm i = Finsupp.single () i := by
        ext; simp
      rw [hidx, Finsupp.prod_fintype _ _ (fun _ => by simp)]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
        Finsupp.single_eq_same, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, smul_eq_mul]
      split_ifs with h
      · subst h
        change PowerSeries.coeff i (PowerSeries.mk (invDiffUnit G)) * 1 = G.F i 1
        rw [PowerSeries.coeff_mk, mul_one]
        rfl
      · rw [mul_zero]
    simp_rw [hstep]
    by_cases he0 : e 0 = 0
    · rw [if_pos he0, finsum_eq_single _ (e 1)]
      · rw [if_pos]
        ext s; fin_cases s <;> simp [he0]
      · intro i hi
        rw [if_neg]
        intro he
        exact hi (by simpa using (congr_fun (congr_arg DFunLike.coe he) 1).symm)
    · rw [if_neg he0, finsum_eq_zero_of_forall_eq_zero]
      intro i
      rw [if_neg]
      intro he
      exact he0 (by simpa using congr_fun (congr_arg DFunLike.coe he) 0)
  rw [MvPowerSeries.coeff_mul, fin2_antidiagonal, hd_eq, MvPowerSeries.coeff_mul,
    fin2_antidiagonal]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_eq_single b]
  · symm
    rw [Finset.sum_eq_single b]
    · symm
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, hX1_coeff, hX0_coeff,
        if_pos (by simp), if_pos (by simp)]
      have hsub1 : ((b - b) • Finsupp.single (0 : Fin 2) (1 : ℕ) + (a - k) • Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = a - k := by simp
      have hsub0 : ((a - k) • Finsupp.single (0 : Fin 2) (1 : ℕ) + (b - b) • Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = a - k := by simp
      rw [hsub1, hsub0]
      have hp1 : MvPowerSeries.coeff (b • Finsupp.single 0 1 + k • Finsupp.single 1 1 + Finsupp.single 1 1)
          (F2 G.F) = G.F b (k + 1) := by
        simp [MvPowerSeries.coeff_apply, F2]
      have hp0 : MvPowerSeries.coeff (k • Finsupp.single 0 1 + b • Finsupp.single 1 1 + Finsupp.single 0 1)
          (F2 G.F) = G.F (k + 1) b := by
        simp [MvPowerSeries.coeff_apply, F2]
      have hk1 : (b • Finsupp.single (0 : Fin 2) (1 : ℕ) + k • Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = k := by simp
      have hk0 : (k • Finsupp.single (0 : Fin 2) (1 : ℕ) + b • Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = k := by simp
      rw [hp1, hp0, hk1, hk0, G.comm b (k + 1)]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      apply Finset.sum_eq_zero; intro k _
      rw [hX0_coeff, if_neg (by simp; omega), mul_zero]
    · intro hb; exfalso; exact hb (Finset.mem_range.mpr (Nat.lt_succ_self b))
  · intro i hi hne
    rw [Finset.mem_range] at hi
    apply Finset.sum_eq_zero; intro k _
    rw [hX1_coeff, if_neg (by simp; omega), mul_zero]
  · intro hb; exfalso; exact hb (Finset.mem_range.mpr (Nat.lt_succ_self b))

end InvarianceFromAssoc

section ChainRuleAndPartA

lemma mv_pderiv_aeval_fin2 {A : Type} [CommRing A] (Q : MvPolynomial (Fin 2) A)
    (a : Fin 2 → PowerSeries A) :
    PowerSeries.derivative A (MvPolynomial.aeval a Q) =
      MvPolynomial.aeval a (MvPolynomial.pderiv 0 Q) * PowerSeries.derivative A (a 0) +
      MvPolynomial.aeval a (MvPolynomial.pderiv 1 Q) * PowerSeries.derivative A (a 1) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul,
      MvPolynomial.pderiv_X, hp]
    fin_cases i
    · simp; ring
    · simp; ring

lemma mv_truncTotal_pderiv_fin2 {A : Type} [CommRing A] (f : MvPowerSeries (Fin 2) A)
    (i : Fin 2) (n : ℕ) :
    MvPolynomial.pderiv i (f.truncTotal (n + 1)) =
      (MvPowerSeries.pderiv A i f).truncTotal n := by
  ext d
  rw [MvPolynomial.coeff_pderiv, MvPowerSeries.coeff_truncTotal_eq_ite]
  by_cases hd : d.degree < n
  · have hd1 : (d + Finsupp.single i 1).degree < n + 1 := by
      rw [map_add, Finsupp.degree_single]
      omega
    rw [if_pos hd1, MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_pderiv]
  · have hd1 : n + 1 ≤ (d + Finsupp.single i 1).degree := by
      rw [map_add, Finsupp.degree_single]
      omega
    rw [if_neg (not_lt.mpr hd1), zero_mul,
      MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd)]

lemma derivative_mv_subst_fin2 {A : Type} [CommRing A] (f : MvPowerSeries (Fin 2) A)
    (a : Fin 2 → PowerSeries A) (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0) :
    PowerSeries.derivative A (MvPowerSeries.subst a f) =
      MvPowerSeries.subst a (MvPowerSeries.pderiv A 0 f) * PowerSeries.derivative A (a 0) +
      MvPowerSeries.subst a (MvPowerSeries.pderiv A 1 f) * PowerSeries.derivative A (a 1) := by
  have ha : MvPowerSeries.HasSubst a :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  ext n
  have hdeg : ∀ m : ℕ, (Finsupp.single () m).degree = m := fun m => by simp
  have htr : ∀ (g : MvPowerSeries (Fin 2) A) (m k : ℕ), m < k →
      PowerSeries.coeff m (MvPowerSeries.subst a g) =
        PowerSeries.coeff m (MvPolynomial.aeval a (g.truncTotal k)) := by
    intro g m k hmk
    have h := MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst
      (f := g) (a := a) (k := k) ha0
    have h1 := congr_arg (MvPolynomial.coeff (Finsupp.single () m)) h
    rw [MvPowerSeries.coeff_truncTotal _ (by simpa using hmk),
      MvPowerSeries.coeff_truncTotal _ (by simpa using hmk),
      MvPowerSeries.subst_coe] at h1
    exact h1
  have hmul : ∀ (g : MvPowerSeries (Fin 2) A) (v : PowerSeries A),
      PowerSeries.coeff n (MvPolynomial.aeval a (g.truncTotal (n + 1)) * v) =
        PowerSeries.coeff n (MvPowerSeries.subst a g * v) := by
    intro g v
    rw [coeff_mul_range, coeff_mul_range]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    rw [htr g m (n + 1) hm]
  rw [PowerSeries.coeff_derivative, htr f (n + 1) (n + 2) (by omega),
    ← PowerSeries.coeff_derivative, mv_pderiv_aeval_fin2,
    mv_truncTotal_pderiv_fin2, mv_truncTotal_pderiv_fin2, map_add, hmul, hmul]
  rfl

lemma pderiv_powerSeries_subst {A : Type} [CommRing A] (f : PowerSeries A)
    (g : MvPowerSeries (Fin 2) A) (hg0 : MvPowerSeries.constantCoeff g = 0) (i : Fin 2) :
    MvPowerSeries.pderiv A i (f.subst g) =
      (PowerSeries.derivative A f).subst g * MvPowerSeries.pderiv A i g := by
  have hg : MvPowerSeries.HasSubst (fun _ : Unit => g) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hg0)
  ext d
  let k := d.degree + 2
  have htr : ∀ (u : PowerSeries A) (e : Fin 2 →₀ ℕ) (m : ℕ), e.degree < m →
      MvPowerSeries.coeff e (u.subst g) =
        MvPowerSeries.coeff e (MvPolynomial.aeval (fun _ : Unit => g) (u.truncTotal m)) := by
    intro u e m hem
    have h := MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst
      (f := u) (a := fun _ : Unit => g) (k := m) (fun _ => hg0)
    have h1 := congr_arg (MvPolynomial.coeff e) h
    rw [MvPowerSeries.coeff_truncTotal _ hem, MvPowerSeries.coeff_truncTotal _ hem,
      MvPowerSeries.subst_coe] at h1
    exact h1
  have hp_aeval : ∀ Q : MvPolynomial Unit A,
      MvPowerSeries.pderiv A i (MvPolynomial.aeval (fun _ : Unit => g) Q) =
        MvPolynomial.aeval (fun _ : Unit => g) (MvPolynomial.pderiv () Q) *
          MvPowerSeries.pderiv A i g := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq]; ring
    | mul_X p j hp =>
      cases j
      simp only [map_add, map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul,
        MvPolynomial.pderiv_X_self, mul_one, hp]
      ring
  have htrunc_p : MvPolynomial.pderiv () (f.truncTotal k) =
      (PowerSeries.derivative A f).truncTotal (d.degree + 1) := by
    ext e
    rw [MvPolynomial.coeff_pderiv, MvPowerSeries.coeff_truncTotal_eq_ite]
    by_cases he : e.degree < d.degree + 1
    · have he1 : (e + Finsupp.single () 1).degree < k := by
        rw [map_add, Finsupp.degree_single]
        omega
      rw [if_pos he1, MvPowerSeries.coeff_truncTotal _ he]
      change MvPowerSeries.coeff (e + Finsupp.single () 1) f * ((e () : A) + 1) =
        MvPowerSeries.coeff e (MvPowerSeries.pderiv A () f)
      rw [MvPowerSeries.coeff_pderiv]
    · have he1 : k ≤ (e + Finsupp.single () 1).degree := by
        rw [map_add, Finsupp.degree_single]
        omega
      rw [if_neg (not_lt.mpr he1), zero_mul,
        MvPowerSeries.coeff_truncTotal_eq_zero _ (by omega : d.degree + 1 ≤ e.degree)]
  rw [MvPowerSeries.coeff_pderiv]
  have hd1 : (d + Finsupp.single i 1).degree < k := by
    rw [map_add, Finsupp.degree_single]
    omega
  rw [htr f (d + Finsupp.single i 1) k hd1, ← MvPowerSeries.coeff_pderiv, hp_aeval, htrunc_p,
    MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨e₁, e₂⟩ he12
  rw [Finset.mem_antidiagonal] at he12
  have he1_deg : e₁.degree < d.degree + 1 := by
    have : e₁.degree + e₂.degree = d.degree := by rw [← he12, map_add]
    omega
  rw [← htr (PowerSeries.derivative A f) e₁ (d.degree + 1) he1_deg]

lemma omega_diff_eval2 {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    ∀ (g h : PowerSeries R.E),
      PowerSeries.constantCoeff g = 0 → PowerSeries.constantCoeff h = 0 →
      (omegaPS R G).subst (MvPowerSeries.subst ![g, h] (F2 G.F)) *
          PowerSeries.derivative R.E (MvPowerSeries.subst ![g, h] (F2 G.F)) =
        (omegaPS R G).subst g * PowerSeries.derivative R.E g +
          (omegaPS R G).subst h * PowerSeries.derivative R.E h := by
  intro g h hg0 hh0
  let _ := commRingOfS R
  have ha0 : ∀ s : Fin 2, PowerSeries.constantCoeff (![g, h] s) = 0 := by
    intro s; fin_cases s <;> simp [hg0, hh0]
  have ha : MvPowerSeries.HasSubst ![g, h] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  have hF0 : MvPowerSeries.constantCoeff (F2 G.F) = 0 := by
    change G.F 0 0 = R.zero
    simpa using G.unit_right 0
  have hgh0 : PowerSeries.constantCoeff (MvPowerSeries.subst ![g, h] (F2 G.F)) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero ha ha0 hF0
  have hF2_subst : MvPowerSeries.HasSubst (fun _ : Unit => F2 G.F) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hF0)
  have hX0_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
  have hX1_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
  have hgh_subst : MvPowerSeries.HasSubst (fun _ : Unit => MvPowerSeries.subst ![g, h] (F2 G.F)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hgh0)
  have hg_subst : MvPowerSeries.HasSubst (fun _ : Unit => g) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hg0)
  have hh_subst : MvPowerSeries.HasSubst (fun _ : Unit => h) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hh0)
  let u := (omegaPS R G).subst (MvPowerSeries.subst ![g, h] (F2 G.F))
  let ug := (omegaPS R G).subst g
  let uh := (omegaPS R G).subst h
  let v := (etaPS R G).subst (MvPowerSeries.subst ![g, h] (F2 G.F))
  let vg := (etaPS R G).subst g
  let vh := (etaPS R G).subst h
  have huv : u * v = 1 := by
    dsimp only [u, v]
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      ← MvPowerSeries.subst_mul hgh_subst (omegaPS R G) (etaPS R G),
      omega_mul_eta G, ← MvPowerSeries.coe_substAlgHom hgh_subst, map_one]
  have hug : ug * vg = 1 := by
    dsimp only [ug, vg]
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      ← MvPowerSeries.subst_mul hg_subst (omegaPS R G) (etaPS R G),
      omega_mul_eta G, ← MvPowerSeries.coe_substAlgHom hg_subst, map_one]
  have huh : uh * vh = 1 := by
    dsimp only [uh, vh]
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      ← MvPowerSeries.subst_mul hh_subst (omegaPS R G) (etaPS R G),
      omega_mul_eta G, ← MvPowerSeries.coe_substAlgHom hh_subst, map_one]
  have h0_invar := congr_arg (MvPowerSeries.subst ![g, h]) (invariance_eq_zero G)
  have h1_invar := congr_arg (MvPowerSeries.subst ![g, h]) (invariance_eq G)
  rw [MvPowerSeries.subst_mul ha] at h0_invar h1_invar
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hF2_subst ha] at h0_invar h1_invar
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hX0_subst ha] at h0_invar
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hX1_subst ha] at h1_invar
  have hX0g : (fun _ : Unit => MvPowerSeries.subst ![g, h] (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) =
      fun _ => g := by
    funext _; simp [MvPowerSeries.subst_X ha]
  have hX1h : (fun _ : Unit => MvPowerSeries.subst ![g, h] (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) =
      fun _ => h := by
    funext _; simp [MvPowerSeries.subst_X ha]
  rw [hX0g] at h0_invar
  rw [hX1h] at h1_invar
  have hv_eq0 : v = MvPowerSeries.subst ![g, h] (MvPowerSeries.pderiv R.E 0 (F2 G.F)) * vg := by
    simpa only [v, vg, PowerSeries.subst_def] using h0_invar
  have hv_eq1 : v = MvPowerSeries.subst ![g, h] (MvPowerSeries.pderiv R.E 1 (F2 G.F)) * vh := by
    simpa only [v, vh, PowerSeries.subst_def] using h1_invar
  have hu0 : ug = u * MvPowerSeries.subst ![g, h] (MvPowerSeries.pderiv R.E 0 (F2 G.F)) := by
    calc
      ug = (u * v) * ug := by rw [huv, one_mul]
      _ = u * (MvPowerSeries.subst ![g, h] (MvPowerSeries.pderiv R.E 0 (F2 G.F)) * (vg * ug)) := by
        rw [hv_eq0]; ring
      _ = u * MvPowerSeries.subst ![g, h] (MvPowerSeries.pderiv R.E 0 (F2 G.F)) := by
        rw [mul_comm vg ug, hug, mul_one]
  have hu1 : uh = u * MvPowerSeries.subst ![g, h] (MvPowerSeries.pderiv R.E 1 (F2 G.F)) := by
    calc
      uh = (u * v) * uh := by rw [huv, one_mul]
      _ = u * (MvPowerSeries.subst ![g, h] (MvPowerSeries.pderiv R.E 1 (F2 G.F)) * (vh * uh)) := by
        rw [hv_eq1]; ring
      _ = u * MvPowerSeries.subst ![g, h] (MvPowerSeries.pderiv R.E 1 (F2 G.F)) := by
        rw [mul_comm vh uh, huh, mul_one]
  change u * PowerSeries.derivative R.E (MvPowerSeries.subst ![g, h] (F2 G.F)) =
    ug * PowerSeries.derivative R.E g + uh * PowerSeries.derivative R.E h
  rw [derivative_mv_subst_fin2 (F2 G.F) ![g, h] ha0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← hu0, ← hu1]

lemma mulBy_omega_deriv {R : CommRingS} (G : FormalGroupLaw R) (m : ℕ) :
    letI := commRingOfS R
    (omegaPS R G).subst (toPS R (mulBy G m)) *
        PowerSeries.derivative R.E (toPS R (mulBy G m)) =
      (m : R.E) • omegaPS R G := by
  let _ := commRingOfS R
  induction m with
  | zero =>
    have h0 : toPS R (mulBy G 0) = 0 := toPS_zero R
    rw [h0, map_zero, mul_zero, Nat.cast_zero, zero_smul]
  | succ m ih =>
    have hstep : toPS R (mulBy G (m + 1)) =
        MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X] (F2 G.F) := by
      change toPS R (eval2 R G.F (mulBy G m) (varT R)) = _
      rw [toPS_eval2 G (mulBy G m) (varT R) (mulBy_zero_coeff G m) rfl, toPS_varT R]
    rw [hstep, omega_diff_eval2 G (toPS R (mulBy G m)) PowerSeries.X
      (mulBy_zero_coeff G m) (by simp), ih]
    have hX : (omegaPS R G).subst (PowerSeries.X : PowerSeries R.E) = omegaPS R G := by
      rw [PowerSeries.subst_def]
      exact congr_fun MvPowerSeries.subst_self (omegaPS R G)
    rw [hX, PowerSeries.derivative_X, mul_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

lemma part_a {R : CommRingS} (G : FormalGroupLaw R) {p : ℕ} (hp : Nat.Prime p)
    (hpR : natCastR R p = R.zero) :
    ∃ V : FPS R,
      V 0 = R.zero ∧
      (∀ n, mulBy G p n = if p ∣ n then V (n / p) else R.zero) ∧
      V 1 = hasseVerschiebung G p := by
  let _ := commRingOfS R
  have hpR' : (p : R.E) = 0 := by rw [← natCastR_eq R p]; exact hpR
  have hmul : (omegaPS R G).subst (toPS R (mulBy G p)) *
      PowerSeries.derivative R.E (toPS R (mulBy G p)) = 0 := by
    rw [mulBy_omega_deriv G p, hpR', zero_smul]
  have hp0 : PowerSeries.constantCoeff (toPS R (mulBy G p)) = 0 :=
    mulBy_zero_coeff G p
  have hp_subst : MvPowerSeries.HasSubst (fun _ : Unit => toPS R (mulBy G p)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hp0)
  have hinv : (etaPS R G).subst (toPS R (mulBy G p)) *
      (omegaPS R G).subst (toPS R (mulBy G p)) = 1 := by
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      ← MvPowerSeries.subst_mul hp_subst (etaPS R G) (omegaPS R G),
      eta_mul_omega G, ← MvPowerSeries.coe_substAlgHom hp_subst, map_one]
  have hderiv0 : PowerSeries.derivative R.E (toPS R (mulBy G p)) = 0 := by
    calc
      PowerSeries.derivative R.E (toPS R (mulBy G p))
          = ((etaPS R G).subst (toPS R (mulBy G p)) *
              (omegaPS R G).subst (toPS R (mulBy G p))) *
            PowerSeries.derivative R.E (toPS R (mulBy G p)) := by rw [hinv, one_mul]
      _ = (etaPS R G).subst (toPS R (mulBy G p)) *
            ((omegaPS R G).subst (toPS R (mulBy G p)) *
              PowerSeries.derivative R.E (toPS R (mulBy G p))) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  have hcoeff_zero : ∀ n, ¬ p ∣ n → mulBy G p n = R.zero := by
    intro n hn
    cases n with
    | zero => exfalso; exact hn (dvd_zero p)
    | succ n =>
      have hc := congr_arg (PowerSeries.coeff n) hderiv0
      rw [PowerSeries.coeff_derivative, map_zero] at hc
      change (toPS R (mulBy G p)).coeff (n + 1) * (n + 1 : R.E) = 0 at hc
      rw [mul_comm] at hc
      have h0 : PowerSeries.coeff (n + 1) (toPS R (mulBy G p)) = 0 :=
        cancel_nat_of_not_dvd hp hpR' hn hc
      rw [toPS, PowerSeries.coeff_mk] at h0
      exact h0
  refine ⟨fun k => mulBy G p (p * k), ?_, ?_, ?_⟩
  · simpa using mulBy_zero_coeff G p
  · intro n
    split_ifs with hpn
    · rcases hpn with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k hp.pos]
    · exact hcoeff_zero n hpn
  · simp [hasseVerschiebung]

end ChainRuleAndPartA

section DerivPowPAndPartB

lemma iterate_leibniz {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) (n : ℕ) (f g : B) :
    D^[n] (f * g) = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : B) * (D^[k] f * D^[n - k] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        D ((Nat.choose n k : B) * (D^[k] f * D^[n - k] g)) =
          (Nat.choose n k : B) * (D^[k + 1] f * D^[n - k] g) +
          (Nat.choose n k : B) * (D^[k] f * D^[n + 1 - k] g) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← nsmul_eq_mul, map_nsmul, Derivation.leibniz, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← Function.iterate_succ_apply' D k f,
        ← Function.iterate_succ_apply' D (n - k) g]
      have hsub : n - k + 1 = n + 1 - k := by omega
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, hsub]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k => (Nat.choose n k : B) * (D^[k + 1] f * D^[n - k] g)) n]
    have hsplit2 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : B) * (D^[k] f * D^[n + 1 - k] g) =
        (Nat.choose n 0 : B) * (D^[0] f * D^[n + 1 - 0] g) +
        ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : B) * (D^[k + 1] f * D^[n + 1 - (k + 1)] g) := by
      rw [Finset.sum_range_succ', add_comm]
    rw [hsplit2]
    have hadd_mid : (∑ k ∈ Finset.range n, (Nat.choose n k : B) * (D^[k + 1] f * D^[n - k] g)) +
        ((Nat.choose n 0 : B) * (D^[0] f * D^[n + 1 - 0] g) +
        ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : B) * (D^[k + 1] f * D^[n + 1 - (k + 1)] g)) =
        (Nat.choose (n + 1) 0 : B) * (D^[0] f * D^[n + 1 - 0] g) +
        (∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : B) * (D^[k + 1] f * D^[n - k] g)) := by
      have h0 : (Nat.choose (n + 1) 0 : B) = (Nat.choose n 0 : B) := by simp
      rw [h0]
      have hmid : (∑ k ∈ Finset.range n, (Nat.choose n k : B) * (D^[k + 1] f * D^[n - k] g)) +
          ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : B) * (D^[k + 1] f * D^[n + 1 - (k + 1)] g) =
          ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : B) * (D^[k + 1] f * D^[n - k] g) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [← hmid]
      ring
    have hlast : (Nat.choose n n : B) * (D^[n + 1] f * D^[n - n] g) =
        (Nat.choose (n + 1) (n + 1) : B) * (D^[n + 1] f * D^[n + 1 - (n + 1)] g) := by
      simp
    rw [Finset.sum_range_succ (fun k => (Nat.choose (n + 1) k : B) * (D^[k] f * D^[n + 1 - k] g)) (n + 1)]
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (n + 1) k : B) * (D^[k] f * D^[n + 1 - k] g)) n]
    have heq1 : (∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : B) * (D^[k + 1] f * D^[n - k] g)) =
        ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : B) * (D^[k + 1] f * D^[n + 1 - (k + 1)] g) := by
      apply Finset.sum_congr rfl
      intro k _
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]
    rw [← hlast, ← heq1,
      add_right_comm _ ((Nat.choose n n : B) * (D^[n + 1] f * D^[n - n] g)), hadd_mid]
    ac_rfl

lemma iterate_leibniz_prime {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) {p : ℕ} (hp : Nat.Prime p) (hpB : (p : B) = 0) (f g : B) :
    D^[p] (f * g) = f * D^[p] g + g * D^[p] f := by
  rw [iterate_leibniz]
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    Function.iterate_zero_apply]
  have hpos : 0 < p := hp.pos
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [← hp1, Finset.sum_range_succ' _ (p - 1), hp1]
  have hmid : ∑ k ∈ Finset.range (p - 1),
      (Nat.choose p (k + 1) : B) * (D^[k + 1] f * D^[p - (k + 1)] g) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hdvd : p ∣ Nat.choose p (k + 1) := Nat.Prime.dvd_choose_self hp (by omega) (by omega)
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.cast_mul, hpB, zero_mul, zero_mul]
  rw [hmid, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero_apply,
    Nat.sub_zero, mul_comm (D^[p] f) g]

def invDerivPS (R : CommRingS) (G : FormalGroupLaw R) :
    letI := commRingOfS R
    Derivation R.E (PowerSeries R.E) (PowerSeries R.E) :=
  letI := commRingOfS R
  { toFun := fun f => etaPS R G * PowerSeries.derivative R.E f
    map_add' := fun f g => by simp [map_add, mul_add]
    map_smul' := fun c f => by simp
    map_one_eq_zero' := by simp
    leibniz' := fun f g => by
      change etaPS R G * PowerSeries.derivative R.E (f * g) =
        f • (etaPS R G * PowerSeries.derivative R.E g) + g • (etaPS R G * PowerSeries.derivative R.E f)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring }

lemma deriv_iterate_add {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) (k : ℕ) (u v : B) :
    D^[k] (u + v) = D^[k] u + D^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add]
    simp only [← Function.iterate_succ_apply']

lemma deriv_iterate_sub {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) (k : ℕ) (u v : B) :
    D^[k] (u - v) = D^[k] u - D^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sub]
    simp only [← Function.iterate_succ_apply']

lemma deriv_iterate_zero {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) (k : ℕ) :
    D^[k] (0 : B) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma deriv_iterate_smul {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (D : Derivation A B B) (k : ℕ) (c : A) (u : B) :
    D^[k] (c • u) = c • D^[k] u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul]
    simp only [← Function.iterate_succ_apply']

lemma invDerivPS_apply (R : CommRingS) (G : FormalGroupLaw R) (f : PowerSeries R.E) :
    letI := commRingOfS R
    invDerivPS R G f = etaPS R G * PowerSeries.derivative R.E f := rfl

lemma toPS_invDeriv {R : CommRingS} (G : FormalGroupLaw R) (f : FPS R) :
    letI := commRingOfS R
    toPS R (invDeriv G f) = invDerivPS R G (toPS R f) := by
  let _ := commRingOfS R
  rw [invDerivPS_apply]
  change toPS R (mulFPS R (invDiffUnit G) (derivFPS R f)) = etaPS R G * PowerSeries.derivative R.E (toPS R f)
  rw [toPS_mulFPS, toPS_derivFPS]
  rfl

lemma toPS_iterDeriv {R : CommRingS} (G : FormalGroupLaw R) (k : ℕ) (f : FPS R) :
    letI := commRingOfS R
    toPS R (iterDeriv G k f) = (invDerivPS R G)^[k] (toPS R f) := by
  let _ := commRingOfS R
  induction k with
  | zero => rfl
  | succ k ih =>
    change toPS R (invDeriv G (iterDeriv G k f)) = (invDerivPS R G)^[k + 1] (toPS R f)
    rw [toPS_invDeriv, ih, Function.iterate_succ_apply']

lemma invDerivPS_coeff_zero_of_lt {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    ∀ (k n : ℕ) (f : PowerSeries R.E),
      (∀ m ≤ n + k, PowerSeries.coeff m f = 0) →
      PowerSeries.coeff n ((invDerivPS R G)^[k] f) = 0 := by
  let _ := commRingOfS R
  intro k
  induction k with
  | zero =>
    intro n f hf
    exact hf n (by omega)
  | succ k ih =>
    intro n f hf
    rw [Function.iterate_succ_apply]
    apply ih n
    intro m hm
    change PowerSeries.coeff m (etaPS R G * PowerSeries.derivative R.E f) = 0
    rw [coeff_mul_range]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [PowerSeries.coeff_derivative, hf (m - j + 1) (by omega), zero_mul, mul_zero]

lemma invDerivPS_pow_p {R : CommRingS} (G : FormalGroupLaw R) {p : ℕ} (hp : Nat.Prime p)
    (hpR : natCastR R p = R.zero) (f : PowerSeries R.E) :
    letI := commRingOfS R
    (invDerivPS R G)^[p] f =
      (invDerivPS R G)^[p] PowerSeries.X * PowerSeries.derivative R.E f := by
  let _ := commRingOfS R
  have hpR' : (p : R.E) = 0 := by rw [← natCastR_eq R p]; exact hpR
  have hpPS : (p : PowerSeries R.E) = 0 := by
    rw [← map_natCast PowerSeries.C, hpR', map_zero]
  have hleib : ∀ u v : PowerSeries R.E,
      (invDerivPS R G)^[p] (u * v) =
        u * (invDerivPS R G)^[p] v + v * (invDerivPS R G)^[p] u :=
    iterate_leibniz_prime (invDerivPS R G) hp hpPS
  have hpoly : ∀ Q : Polynomial R.E,
      (invDerivPS R G)^[p] (Q : PowerSeries R.E) =
        (invDerivPS R G)^[p] PowerSeries.X * PowerSeries.derivative R.E (Q : PowerSeries R.E) := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C r =>
      have h1 : ((Polynomial.C r : Polynomial R.E) : PowerSeries R.E) = PowerSeries.C r := by
        simp
      rw [h1]
      have hD : invDerivPS R G (PowerSeries.C r) = 0 := by
        change etaPS R G * PowerSeries.derivative R.E (PowerSeries.C r) = 0
        simp
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
      rw [← hp1, Function.iterate_succ_apply, hD, deriv_iterate_zero, PowerSeries.derivative_C, mul_zero]
    | add q₁ q₂ h1 h2 =>
      have hadd : ((q₁ + q₂ : Polynomial R.E) : PowerSeries R.E) =
          (q₁ : PowerSeries R.E) + (q₂ : PowerSeries R.E) := by simp
      rw [hadd, deriv_iterate_add, map_add, mul_add, h1, h2]
    | monomial n r h =>
      have hmon : ((Polynomial.C r * Polynomial.X ^ (n + 1) : Polynomial R.E) : PowerSeries R.E) =
          ((Polynomial.C r * Polynomial.X ^ n : Polynomial R.E) : PowerSeries R.E) * PowerSeries.X := by
        simp [pow_succ, mul_assoc]
      rw [hmon, hleib, h, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, mul_one]
      ring
  ext n
  let Q := PowerSeries.trunc (n + p + 1) f
  have hrem : ∀ m ≤ n + p, PowerSeries.coeff m (f - (Q : PowerSeries R.E)) = 0 := by
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (by omega), sub_self]
  have hf_eq : f = (Q : PowerSeries R.E) + (f - (Q : PowerSeries R.E)) := by ring
  have hlhs : PowerSeries.coeff n ((invDerivPS R G)^[p] f) =
      PowerSeries.coeff n ((invDerivPS R G)^[p] (Q : PowerSeries R.E)) := by
    conv_lhs => rw [hf_eq, deriv_iterate_add]
    rw [map_add, invDerivPS_coeff_zero_of_lt G p n (f - Q) hrem, add_zero]
  have hrhs : PowerSeries.coeff n ((invDerivPS R G)^[p] PowerSeries.X * PowerSeries.derivative R.E f) =
      PowerSeries.coeff n ((invDerivPS R G)^[p] PowerSeries.X * PowerSeries.derivative R.E (Q : PowerSeries R.E)) := by
    rw [coeff_mul_range, coeff_mul_range]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have := hp.pos
    congr 1
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, if_pos (by omega)]
  rw [hlhs, hpoly Q, hrhs]

def D_Y (R : CommRingS) (G : FormalGroupLaw R) :
    letI := commRingOfS R
    Derivation R.E (MvPowerSeries (Fin 2) R.E) (MvPowerSeries (Fin 2) R.E) :=
  letI := commRingOfS R
  let etaY := PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) (etaPS R G)
  { toFun := fun g => etaY * MvPowerSeries.pderiv R.E 1 g
    map_add' := fun f g => by simp [map_add, mul_add]
    map_smul' := fun c f => by simp
    map_one_eq_zero' := by simp
    leibniz' := fun f g => by
      change etaY * MvPowerSeries.pderiv R.E 1 (f * g) =
        f • (etaY * MvPowerSeries.pderiv R.E 1 g) + g • (etaY * MvPowerSeries.pderiv R.E 1 f)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring }

lemma D_Y_apply (R : CommRingS) (G : FormalGroupLaw R) (g : MvPowerSeries (Fin 2) R.E) :
    letI := commRingOfS R
    D_Y R G g = PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) (etaPS R G) *
      MvPowerSeries.pderiv R.E 1 g := rfl

lemma D_Y_coeff_zero_of_lt {R : CommRingS} (G : FormalGroupLaw R) :
    letI := commRingOfS R
    ∀ (k a b : ℕ) (g : MvPowerSeries (Fin 2) R.E),
      (∀ e : Fin 2 →₀ ℕ, e 0 ≤ a → e 1 ≤ b + k → MvPowerSeries.coeff e g = 0) →
      MvPowerSeries.coeff (a • Finsupp.single 0 1 + b • Finsupp.single 1 1) ((D_Y R G)^[k] g) = 0 := by
  let _ := commRingOfS R
  intro k
  induction k with
  | zero =>
    intro a b g hg
    apply hg
    · simp
    · simp
  | succ k ih =>
    intro a b g hg
    rw [Function.iterate_succ_apply]
    apply ih a b
    intro e he0 he1
    rw [D_Y_apply]
    rw [fin2_eq_add e, MvPowerSeries.coeff_mul, fin2_antidiagonal]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hi hj
    have hX1_subst : MvPowerSeries.HasSubst
        (fun _ : Unit => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
    have hX1_0 : ∀ i' : ℕ, i' ≠ 0 →
        MvPowerSeries.coeff (i' • Finsupp.single (0 : Fin 2) 1 + j • Finsupp.single (1 : Fin 2) 1)
          (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) (etaPS R G)) = 0 := by
      intro i' hi'
      rw [PowerSeries.subst_def, MvPowerSeries.coeff_subst hX1_subst,
        finsum_eq_zero_of_forall_eq_zero]
      intro d
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
        MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, smul_eq_mul]
      split_ifs with heq
      · exfalso
        have := congr_fun (congr_arg DFunLike.coe heq) 0
        simp at this
        exact hi' this
      · simp
    by_cases hi0 : i = 0
    · subst hi0
      rw [MvPowerSeries.coeff_pderiv]
      have hg0 : MvPowerSeries.coeff
          ((e 0 - 0) • Finsupp.single 0 1 + (e 1 - j) • Finsupp.single 1 1 + Finsupp.single 1 1) g = 0 := by
        apply hg
        · simp; omega
        · simp; omega
      rw [hg0, zero_mul, mul_zero]
    · rw [hX1_0 i hi0, zero_mul]

lemma D_Y_pow_p {R : CommRingS} (G : FormalGroupLaw R) {p : ℕ} (hp : Nat.Prime p)
    (hpR : natCastR R p = R.zero) (g : MvPowerSeries (Fin 2) R.E) :
    letI := commRingOfS R
    (D_Y R G)^[p] g = (D_Y R G)^[p] (MvPowerSeries.X 1) * MvPowerSeries.pderiv R.E 1 g := by
  let _ := commRingOfS R
  have hpR' : (p : R.E) = 0 := by rw [← natCastR_eq R p]; exact hpR
  have hpPS : (p : MvPowerSeries (Fin 2) R.E) = 0 := by
    rw [← map_natCast MvPowerSeries.C, hpR', map_zero]
  have hleib : ∀ u v : MvPowerSeries (Fin 2) R.E,
      (D_Y R G)^[p] (u * v) = u * (D_Y R G)^[p] v + v * (D_Y R G)^[p] u :=
    iterate_leibniz_prime (D_Y R G) hp hpPS
  have hkill_0 : (D_Y R G)^[p] (MvPowerSeries.X 0) = 0 := by
    have hD : D_Y R G (MvPowerSeries.X 0) = 0 := by
      rw [D_Y_apply, MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    rw [← hp1, Function.iterate_succ_apply, hD, deriv_iterate_zero]
  have hpoly : ∀ Q : MvPolynomial (Fin 2) R.E,
      (D_Y R G)^[p] (Q : MvPowerSeries (Fin 2) R.E) =
        (D_Y R G)^[p] (MvPowerSeries.X 1) * MvPowerSeries.pderiv R.E 1 (Q : MvPowerSeries (Fin 2) R.E) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r =>
      have h1 : ((MvPolynomial.C r : MvPolynomial (Fin 2) R.E) : MvPowerSeries (Fin 2) R.E) =
          MvPowerSeries.C r := by simp
      rw [h1]
      have hD : D_Y R G (MvPowerSeries.C r) = 0 := by
        rw [D_Y_apply, MvPowerSeries.pderiv_C, mul_zero]
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
      rw [← hp1, Function.iterate_succ_apply, hD, deriv_iterate_zero, MvPowerSeries.pderiv_C, mul_zero]
    | add p₁ p₂ h1 h2 =>
      have hadd : ((p₁ + p₂ : MvPolynomial (Fin 2) R.E) : MvPowerSeries (Fin 2) R.E) =
          (p₁ : MvPowerSeries (Fin 2) R.E) + (p₂ : MvPowerSeries (Fin 2) R.E) := by simp
      rw [hadd, deriv_iterate_add, map_add, mul_add, h1, h2]
    | mul_X q i hq =>
      have hmul : ((q * MvPolynomial.X i : MvPolynomial (Fin 2) R.E) : MvPowerSeries (Fin 2) R.E) =
          (q : MvPowerSeries (Fin 2) R.E) * MvPowerSeries.X i := by simp
      rw [hmul, hleib, hq, Derivation.leibniz, smul_eq_mul]
      fin_cases i <;> dsimp
      · rw [hkill_0, MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]
        ring
      · rw [MvPowerSeries.pderiv_X_self, mul_one]
        ring
  ext d
  let a := d 0
  let b := d 1
  let bound : Fin 2 →₀ ℕ := (a + 1) • Finsupp.single 0 1 + (b + p + 1) • Finsupp.single 1 1
  let Q := MvPowerSeries.trunc R.E bound g
  have hg_eq : g = (Q : MvPowerSeries (Fin 2) R.E) + (g - (Q : MvPowerSeries (Fin 2) R.E)) := by ring
  have hrem : ∀ e : Fin 2 →₀ ℕ, e 0 ≤ a → e 1 ≤ b + p →
      MvPowerSeries.coeff e (g - (Q : MvPowerSeries (Fin 2) R.E)) = 0 := by
    intro e he0 he1
    have hlt : e < bound := by
      rw [Finsupp.lt_def]
      refine ⟨fun s => ?_, 0, ?_⟩
      · fin_cases s <;> simp [bound] <;> omega
      · simp [bound]; omega
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc, if_pos hlt, sub_self]
  have hlhs : MvPowerSeries.coeff d ((D_Y R G)^[p] g) =
      MvPowerSeries.coeff d ((D_Y R G)^[p] (Q : MvPowerSeries (Fin 2) R.E)) := by
    conv_lhs => rw [hg_eq, deriv_iterate_add, map_add, fin2_eq_add d]
    rw [D_Y_coeff_zero_of_lt G p a b (g - Q) hrem, add_zero, ← fin2_eq_add d]
  have hrhs : MvPowerSeries.coeff d ((D_Y R G)^[p] (MvPowerSeries.X 1) * MvPowerSeries.pderiv R.E 1 g) =
      MvPowerSeries.coeff d ((D_Y R G)^[p] (MvPowerSeries.X 1) *
        MvPowerSeries.pderiv R.E 1 (Q : MvPowerSeries (Fin 2) R.E)) := by
    rw [fin2_eq_add d, MvPowerSeries.coeff_mul, fin2_antidiagonal, MvPowerSeries.coeff_mul,
      fin2_antidiagonal]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hi hj
    congr 1
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, MvPolynomial.coeff_coe,
      MvPowerSeries.coeff_trunc]
    have hlt : (a - i) • Finsupp.single 0 1 + (b - j) • Finsupp.single 1 1 + Finsupp.single 1 1 < bound := by
      rw [Finsupp.lt_def]
      refine ⟨fun s => ?_, 0, ?_⟩
      · fin_cases s <;> simp [bound] <;> omega
      · simp [bound]
    rw [if_pos hlt]
  rw [hlhs, hpoly Q, hrhs]

lemma D_Y_subst_F2_one {R : CommRingS} (G : FormalGroupLaw R) (g : PowerSeries R.E) :
    letI := commRingOfS R
    D_Y R G (g.subst (F2 G.F)) = (invDerivPS R G g).subst (F2 G.F) := by
  let _ := commRingOfS R
  have hF0 : MvPowerSeries.constantCoeff (F2 G.F) = 0 := by
    change G.F 0 0 = R.zero
    simpa using G.unit_right 0
  have hF2_subst : MvPowerSeries.HasSubst (fun _ : Unit => F2 G.F) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hF0)
  rw [D_Y_apply, invDerivPS_apply, pderiv_powerSeries_subst g (F2 G.F) hF0 1]
  conv_rhs => rw [PowerSeries.subst_def, MvPowerSeries.subst_mul hF2_subst]
  rw [PowerSeries.subst_def]
  have hinvar := invariance_eq G
  rw [PowerSeries.subst_def, PowerSeries.subst_def] at hinvar
  calc
    PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) (etaPS R G) *
        (MvPowerSeries.subst (fun _ => F2 G.F) (PowerSeries.derivative R.E g) *
          MvPowerSeries.pderiv R.E 1 (F2 G.F))
        = MvPowerSeries.subst (fun _ => F2 G.F) (PowerSeries.derivative R.E g) *
          (MvPowerSeries.pderiv R.E 1 (F2 G.F) *
            MvPowerSeries.subst (fun _ => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) (etaPS R G)) := by
          rw [PowerSeries.subst_def]; ring
    _ = MvPowerSeries.subst (fun _ => F2 G.F) (PowerSeries.derivative R.E g) *
          MvPowerSeries.subst (fun _ => F2 G.F) (etaPS R G) := by rw [← hinvar]
    _ = MvPowerSeries.subst (fun _ => F2 G.F) (etaPS R G) *
          MvPowerSeries.subst (fun _ => F2 G.F) (PowerSeries.derivative R.E g) := mul_comm _ _

lemma D_Y_subst_F2 {R : CommRingS} (G : FormalGroupLaw R) (k : ℕ) (f : PowerSeries R.E) :
    letI := commRingOfS R
    (D_Y R G)^[k] (f.subst (F2 G.F)) = ((invDerivPS R G)^[k] f).subst (F2 G.F) := by
  let _ := commRingOfS R
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, D_Y_subst_F2_one]

lemma D_Y_subst_X1_one {R : CommRingS} (G : FormalGroupLaw R) (g : PowerSeries R.E) :
    letI := commRingOfS R
    D_Y R G (g.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) =
      (invDerivPS R G g).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) := by
  let _ := commRingOfS R
  have hX1_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
  rw [D_Y_apply, invDerivPS_apply, pderiv_powerSeries_subst g (MvPowerSeries.X 1) (by simp) 1,
    MvPowerSeries.pderiv_X_self, mul_one]
  conv_rhs => rw [PowerSeries.subst_def, MvPowerSeries.subst_mul hX1_subst]
  rw [PowerSeries.subst_def, PowerSeries.subst_def]

lemma D_Y_subst_X1 {R : CommRingS} (G : FormalGroupLaw R) (k : ℕ) (f : PowerSeries R.E) :
    letI := commRingOfS R
    (D_Y R G)^[k] (f.subst (MvPowerSeries.X 1)) =
      ((invDerivPS R G)^[k] f).subst (MvPowerSeries.X 1) := by
  let _ := commRingOfS R
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, D_Y_subst_X1_one]

lemma part_b {R : CommRingS} (G : FormalGroupLaw R) {p : ℕ} (hp : Nat.Prime p)
    (hpR : natCastR R p = R.zero) :
    (∀ f : FPS R, iterDeriv G p f = smulFPS R (hasseKM G p) (invDeriv G f)) ∧
    letI := commRingOfS R
    (invDerivPS R G)^[p] PowerSeries.X = PowerSeries.C (hasseKM G p) * etaPS R G := by
  let _ := commRingOfS R
  have hF0 : MvPowerSeries.constantCoeff (F2 G.F) = 0 := by
    change G.F 0 0 = R.zero
    simpa using G.unit_right 0
  have hF2_subst : MvPowerSeries.HasSubst (fun _ : Unit => F2 G.F) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hF0)
  have hX1_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
  have hX_eval : (PowerSeries.X : PowerSeries R.E).subst (F2 G.F) = F2 G.F := by
    rw [PowerSeries.subst_def]
    exact MvPowerSeries.subst_X hF2_subst ()
  have hX1_eval : (PowerSeries.X : PowerSeries R.E).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) =
      MvPowerSeries.X 1 := by
    rw [PowerSeries.subst_def]
    exact MvPowerSeries.subst_X hX1_subst ()
  have heq_mv : ((invDerivPS R G)^[p] PowerSeries.X).subst (F2 G.F) =
      ((invDerivPS R G)^[p] PowerSeries.X).subst (MvPowerSeries.X 1) *
        MvPowerSeries.pderiv R.E 1 (F2 G.F) := by
    conv_lhs =>
      rw [← D_Y_subst_F2 G p PowerSeries.X, hX_eval, D_Y_pow_p G hp hpR (F2 G.F)]
      arg 1
      rw [← hX1_eval, D_Y_subst_X1 G p PowerSeries.X]
  let a0 : Fin 2 → PowerSeries R.E := ![PowerSeries.X, 0]
  have ha0 : MvPowerSeries.HasSubst a0 :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero
      (fun s => by fin_cases s <;> [exact PowerSeries.constantCoeff_X; simp [a0]])
  have hsubst_F2 : MvPowerSeries.subst a0 (F2 G.F) = PowerSeries.X := by
    ext n
    change MvPowerSeries.coeff (Finsupp.single () n) (MvPowerSeries.subst a0 (F2 G.F)) = _
    rw [MvPowerSeries.coeff_subst ha0]
    have hprod : ∀ (e : Fin 2 →₀ ℕ),
        (e.prod fun s k => a0 s ^ k) =
          (PowerSeries.X : PowerSeries R.E) ^ (e 0) * (0 : PowerSeries R.E) ^ (e 1) := by
      intro e
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
      simp [Fin.prod_univ_two, a0]
    rw [finsum_eq_single _ (Finsupp.single 0 n)]
    · rw [hprod, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pow_zero, mul_one, smul_eq_mul,
        show MvPowerSeries.coeff (Finsupp.single () n) ((PowerSeries.X : PowerSeries R.E) ^ n) =
          PowerSeries.coeff n (PowerSeries.X ^ n) from rfl,
        PowerSeries.coeff_X_pow_self, mul_one, PowerSeries.coeff_X, MvPowerSeries.coeff_apply]
      simp only [F2, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact G.unit_right n
    · intro e he
      rw [hprod, smul_eq_mul]
      by_cases he1 : e 1 = 0
      · rw [he1, pow_zero, mul_one,
          show MvPowerSeries.coeff (Finsupp.single () n) ((PowerSeries.X : PowerSeries R.E) ^ e 0) =
            PowerSeries.coeff n (PowerSeries.X ^ e 0) from rfl,
          PowerSeries.coeff_X_pow]
        split_ifs with hne
        · exfalso; apply he
          ext s; fin_cases s <;> simp [hne, he1]
        · simp
      · rw [zero_pow he1, mul_zero, map_zero, mul_zero]
  have hsubst_pderiv1 : MvPowerSeries.subst a0 (MvPowerSeries.pderiv R.E 1 (F2 G.F)) = etaPS R G := by
    ext n
    change MvPowerSeries.coeff (Finsupp.single () n)
      (MvPowerSeries.subst a0 (MvPowerSeries.pderiv R.E 1 (F2 G.F))) = _
    rw [MvPowerSeries.coeff_subst ha0]
    have hprod : ∀ (e : Fin 2 →₀ ℕ),
        (e.prod fun s k => a0 s ^ k) = (PowerSeries.X : PowerSeries R.E) ^ (e 0) * (0 : PowerSeries R.E) ^ (e 1) := by
      intro e
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
      simp [Fin.prod_univ_two, a0]
    rw [finsum_eq_single _ (Finsupp.single 0 n)]
    · rw [hprod, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pow_zero, mul_one,
        show MvPowerSeries.coeff (Finsupp.single () n) ((PowerSeries.X : PowerSeries R.E) ^ n) =
          PowerSeries.coeff n (PowerSeries.X ^ n) from rfl,
        PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one, MvPowerSeries.coeff_pderiv,
        MvPowerSeries.coeff_apply]
      simp only [F2, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
      change G.F n 1 * (0 + 1 : R.E) = PowerSeries.coeff n (etaPS R G)
      rw [zero_add, mul_one, etaPS, toPS, PowerSeries.coeff_mk]
      rfl
    · intro e he
      rw [hprod, smul_eq_mul]
      by_cases he1 : e 1 = 0
      · rw [he1, pow_zero, mul_one,
          show MvPowerSeries.coeff (Finsupp.single () n) ((PowerSeries.X : PowerSeries R.E) ^ e 0) =
            PowerSeries.coeff n (PowerSeries.X ^ e 0) from rfl,
          PowerSeries.coeff_X_pow]
        split_ifs with hne
        · exfalso; apply he
          ext s; fin_cases s <;> simp [hne, he1]
        · simp
      · rw [zero_pow he1, mul_zero, map_zero, mul_zero]
  have hmain_X : (invDerivPS R G)^[p] PowerSeries.X = PowerSeries.C (hasseKM G p) * etaPS R G := by
    have heval := congr_arg (MvPowerSeries.subst a0) heq_mv
    rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hF2_subst ha0,
      MvPowerSeries.subst_mul ha0, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply hX1_subst ha0] at heval
    have ha_F2 : (fun _ : Unit => MvPowerSeries.subst a0 (F2 G.F)) = fun _ => PowerSeries.X := by
      funext _; exact hsubst_F2
    have ha_X1 : (fun _ : Unit => MvPowerSeries.subst a0 (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) =
        fun _ => (0 : PowerSeries R.E) := by
      funext _; simp [a0, MvPowerSeries.subst_X ha0]
    rw [ha_F2, ha_X1] at heval
    have hself : MvPowerSeries.subst (fun _ : Unit => (PowerSeries.X : PowerSeries R.E))
        ((invDerivPS R G)^[p] PowerSeries.X) = (invDerivPS R G)^[p] PowerSeries.X :=
      congr_fun MvPowerSeries.subst_self _
    have hzero : MvPowerSeries.subst (fun _ : Unit => (0 : PowerSeries R.E))
        ((invDerivPS R G)^[p] PowerSeries.X) =
        PowerSeries.C (PowerSeries.constantCoeff ((invDerivPS R G)^[p] PowerSeries.X)) := by
      rw [← PowerSeries.subst_def, PowerSeries.subst_zero_eq_C_constantCoeff]
      rfl
    have hkm : PowerSeries.constantCoeff ((invDerivPS R G)^[p] PowerSeries.X) = hasseKM G p := by
      rw [← toPS_varT R, ← toPS_iterDeriv G p (varT R)]
      rfl
    rw [hself, hzero, hkm, hsubst_pderiv1] at heval
    exact heval
  refine ⟨?_, hmain_X⟩
  intro f
  ext n
  have hps : (invDerivPS R G)^[p] (toPS R f) =
      PowerSeries.C (hasseKM G p) * invDerivPS R G (toPS R f) := by
    rw [invDerivPS_pow_p G hp hpR (toPS R f), hmain_X]
    change (PowerSeries.C (hasseKM G p) * etaPS R G) * PowerSeries.derivative R.E (toPS R f) =
      PowerSeries.C (hasseKM G p) * (etaPS R G * PowerSeries.derivative R.E (toPS R f))
    ring
  have hc := congr_arg (PowerSeries.coeff n) hps
  rw [← toPS_iterDeriv, ← toPS_invDeriv, ← toPS_smulFPS] at hc
  simpa [toPS] using hc

end DerivPowPAndPartB

section HasseEqualityAndPartCD

def omegaCoeff (R : CommRingS) (G : FormalGroupLaw R) (j : ℕ) : R.E :=
  letI := commRingOfS R
  PowerSeries.coeff j (omegaPS R G)

lemma hasseKM_eq_coeff_omega {R : CommRingS} (G : FormalGroupLaw R) {p : ℕ} (hp : Nat.Prime p)
    (hpR : natCastR R p = R.zero) :
    hasseKM G p = omegaCoeff R G (p - 1) := by
  let _ := commRingOfS R
  have hpR' : (p : R.E) = 0 := by rw [← natCastR_eq R p]; exact hpR
  let b : ℕ → R.E := fun j => omegaCoeff R G j
  let invMod : ℕ → R.E := fun k => (((k : ZMod p)⁻¹).val : R.E)
  let w : PowerSeries R.E :=
    ∑ k ∈ Finset.Icc 1 (p - 1), PowerSeries.C (invMod k * b (k - 1)) * PowerSeries.X ^ k
  have hderiv_w : PowerSeries.derivative R.E w =
      ∑ j ∈ Finset.range (p - 1), PowerSeries.C (b j) * PowerSeries.X ^ j := by
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
        PowerSeries.derivative R.E (PowerSeries.C (invMod k * b (k - 1)) * PowerSeries.X ^ k) =
          PowerSeries.C (b (k - 1)) * PowerSeries.X ^ (k - 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_ndvd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk.1 (by omega)
      have hmul : (k : R.E) * invMod k = 1 := mul_invMod_eq_one hp hpR' hk_ndvd
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
        PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
      have hC : (k : PowerSeries R.E) = PowerSeries.C (k : R.E) := by simp
      rw [hC, ← mul_assoc, mul_comm (PowerSeries.C (invMod k * b (k - 1))) (PowerSeries.C (k : R.E)),
        ← map_mul, ← mul_assoc, hmul, one_mul]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj; refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rfl
  have hDw_trunc : ∀ m < p,
      PowerSeries.coeff m (invDerivPS R G w - (1 - PowerSeries.C (b (p - 1)) * PowerSeries.X ^ (p - 1))) = 0 := by
    intro m hm
    rw [map_sub, map_sub, invDerivPS_apply]
    have h1 : PowerSeries.coeff m (etaPS R G * PowerSeries.derivative R.E w) =
        ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i (etaPS R G) *
          (if m - i < p - 1 then b (m - i) else 0) := by
      rw [coeff_mul_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      congr 1
      rw [hderiv_w, map_sum]
      simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases hmi : m - i < p - 1
      · rw [if_pos hmi, Finset.sum_eq_single (m - i)]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exfalso; exact h (Finset.mem_range.mpr hmi)
      · rw [if_neg hmi]
        apply Finset.sum_eq_zero; intro j hj
        rw [Finset.mem_range] at hj
        simp [show m - i ≠ j by omega]
    have h2 : PowerSeries.coeff m (etaPS R G * omegaPS R G) = PowerSeries.coeff m (1 : PowerSeries R.E) := by
      rw [eta_mul_omega G]
    rw [coeff_mul_range] at h2
    by_cases hmp : m < p - 1
    · have h3 : PowerSeries.coeff m (etaPS R G * PowerSeries.derivative R.E w) =
          PowerSeries.coeff m 1 := by
        rw [h1, ← h2]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [if_pos (by omega)]
        rfl
      rw [h3, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero,
        sub_zero, sub_self]
    · have hm_eq : m = p - 1 := by omega
      subst hm_eq
      have h3 : PowerSeries.coeff (p - 1) (etaPS R G * PowerSeries.derivative R.E w) =
          PowerSeries.coeff (p - 1) 1 - b (p - 1) := by
        rw [h1]
        have hdiff : (∑ i ∈ Finset.range (p - 1 + 1), PowerSeries.coeff i (etaPS R G) *
              (if p - 1 - i < p - 1 then b (p - 1 - i) else 0)) +
            PowerSeries.coeff 0 (etaPS R G) * b (p - 1) =
            ∑ i ∈ Finset.range (p - 1 + 1), PowerSeries.coeff i (etaPS R G) * b (p - 1 - i) := by
          rw [Finset.sum_range_succ' _ (p - 1), Finset.sum_range_succ' _ (p - 1)]
          simp only [Nat.sub_zero, lt_self_iff_false, ↓reduceIte, mul_zero]
          have := hp.two_le
          have hrest2 : ∀ i ∈ Finset.range (p - 1),
              PowerSeries.coeff (i + 1) (etaPS R G) * (if p - 1 - (i + 1) < p - 1 then b (p - 1 - (i + 1)) else 0) =
                PowerSeries.coeff (i + 1) (etaPS R G) * b (p - 1 - (i + 1)) := by
            intro i _; rw [if_pos (by omega)]
          rw [Finset.sum_congr rfl hrest2]
          ring
        have heta0 : PowerSeries.coeff 0 (etaPS R G) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]
          exact etaPS_constantCoeff G
        rw [heta0, one_mul] at hdiff
        have h2' : ∑ i ∈ Finset.range (p - 1 + 1), PowerSeries.coeff i (etaPS R G) * b (p - 1 - i) =
            PowerSeries.coeff (p - 1) 1 := h2
        rw [h2'] at hdiff
        exact eq_sub_of_add_eq hdiff
      rw [h3, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
      ring
  have hDp_w_const : PowerSeries.constantCoeff ((invDerivPS R G)^[p] w) = hasseKM G p := by
    have hpb := (part_b G hp hpR).1
    have hDw_const : PowerSeries.constantCoeff (invDerivPS R G w) = 1 := by
      have hc0 := hDw_trunc 0 hp.pos
      simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff] at hc0
      have hc1 : PowerSeries.constantCoeff (1 : PowerSeries R.E) = 1 := map_one _
      have hc2 : PowerSeries.constantCoeff (PowerSeries.C (b (p - 1)) * PowerSeries.X ^ (p - 1)) = 0 := by
        have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
        simp [PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hp1]
      rw [hc1, hc2, sub_zero] at hc0
      exact sub_eq_zero.mp hc0
    have hDp_w : (invDerivPS R G)^[p] w = PowerSeries.C (hasseKM G p) * invDerivPS R G w := by
      rw [invDerivPS_pow_p G hp hpR w, (part_b G hp hpR).2, invDerivPS_apply]
      ring
    rw [hDp_w, map_mul, PowerSeries.constantCoeff_C, hDw_const, mul_one]
  have hDk_X : ∀ k : ℕ,
      PowerSeries.constantCoeff ((invDerivPS R G)^[k] (PowerSeries.X ^ k)) = (k.factorial : R.E) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hD_Xk : invDerivPS R G (PowerSeries.X ^ (k + 1)) =
          PowerSeries.C (k + 1 : R.E) * PowerSeries.X ^ k +
            (etaPS R G - 1) * (PowerSeries.C (k + 1 : R.E) * PowerSeries.X ^ k) := by
        rw [invDerivPS_apply, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have hC : (k : PowerSeries R.E) + 1 = PowerSeries.C ((k : R.E) + 1) := by simp
        rw [hC]
        ring
      have hC_mul : ∀ m (c : R.E) u, (invDerivPS R G)^[m] (PowerSeries.C c * u) =
          PowerSeries.C c * (invDerivPS R G)^[m] u := by
        intro m c u
        rw [← PowerSeries.smul_eq_C_mul, deriv_iterate_smul, PowerSeries.smul_eq_C_mul]
      have hrem_Xk : ∀ m ≤ 0 + k, PowerSeries.coeff m ((etaPS R G - 1) * (PowerSeries.C (k + 1 : R.E) * PowerSeries.X ^ k)) = 0 := by
        intro m hm
        apply coeff_mul_lt_eq_zero (i := 1) (j := k)
        · intro r hr
          have hr0 : r = 0 := by omega
          subst hr0
          rw [map_sub, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff]
          exact sub_eq_zero.mpr (etaPS_constantCoeff G)
        · intro r hr
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
        · omega
      rw [hD_Xk, deriv_iterate_add, hC_mul, map_add, ← PowerSeries.coeff_zero_eq_constantCoeff,
        invDerivPS_coeff_zero_of_lt G k 0 _ hrem_Xk, add_zero, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, PowerSeries.constantCoeff_C, ih, Nat.factorial_succ]
      push_cast; ring
  have hzero_rem : PowerSeries.constantCoeff ((invDerivPS R G)^[p - 1]
      (invDerivPS R G w - (1 - PowerSeries.C (b (p - 1)) * PowerSeries.X ^ (p - 1)))) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    apply invDerivPS_coeff_zero_of_lt G (p - 1) 0
    intro m hm
    apply hDw_trunc m
    have := hp.pos
    omega
  have hC_mul : ∀ k (c : R.E) u, (invDerivPS R G)^[k] (PowerSeries.C c * u) =
      PowerSeries.C c * (invDerivPS R G)^[k] u := by
    intro k c u
    rw [← PowerSeries.smul_eq_C_mul, deriv_iterate_smul, PowerSeries.smul_eq_C_mul]
  have hD_one : (invDerivPS R G)^[p - 1] (1 : PowerSeries R.E) = 0 := by
    have := hp.two_le
    have hp2 : p - 2 + 1 = p - 1 := Nat.sub_add_cancel (by omega : 1 ≤ p - 1)
    rw [← hp2, Function.iterate_succ_apply]
    have h1 : invDerivPS R G (1 : PowerSeries R.E) = 0 := by
      rw [invDerivPS_apply, PowerSeries.derivative_one, mul_zero]
    rw [h1, deriv_iterate_zero]
  rw [deriv_iterate_sub, deriv_iterate_sub, hD_one, zero_sub, sub_neg_eq_add, hC_mul] at hzero_rem
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [← Function.iterate_succ_apply (invDerivPS R G) (p - 1) w, Nat.succ_eq_add_one, hp1] at hzero_rem
  rw [map_add, hDp_w_const, map_mul, PowerSeries.constantCoeff_C, hDk_X (p - 1),
    factorial_pred_eq_neg_one hp hpR', mul_neg_one, ← sub_eq_add_neg] at hzero_rem
  exact sub_eq_zero.mp hzero_rem

lemma hasseVerschiebung_eq_coeff_omega {R : CommRingS} (G : FormalGroupLaw R) {p : ℕ}
    (hp : Nat.Prime p) (hpR : natCastR R p = R.zero) :
    hasseVerschiebung G p = omegaCoeff R G (p - 1) := by
  let _ := commRingOfS R
  have hpR' : (p : R.E) = 0 := by rw [← natCastR_eq R p]; exact hpR
  let b : ℕ → R.E := fun j => omegaCoeff R G j
  let invMod : ℕ → R.E := fun k => (((k : ZMod p)⁻¹).val : R.E)
  let w : PowerSeries R.E :=
    ∑ k ∈ Finset.Icc 1 (p - 1), PowerSeries.C (invMod k * b (k - 1)) * PowerSeries.X ^ k
  have hw0 : PowerSeries.constantCoeff w = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  have hw1 : PowerSeries.coeff 1 w = 1 := by
    rw [map_sum]
    by_cases hp2 : 2 ≤ p
    · rw [Finset.sum_eq_single 1]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
        have h1_mul := mul_invMod_eq_one hp hpR' (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp.one_lt)
        rw [Nat.cast_one, one_mul] at h1_mul
        have hb0 : b 0 = 1 := by
          change PowerSeries.coeff 0 (omegaPS R G) = 1
          rw [PowerSeries.coeff_zero_eq_constantCoeff, omegaPS_constantCoeff G]
        rw [Nat.sub_self, hb0, mul_one]
        exact h1_mul
      · intro k hk hne
        rw [Finset.mem_Icc] at hk
        simp [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, show 1 ≠ k by omega]
      · intro h1; exfalso; exact h1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    · exfalso; exact hp2 hp.two_le
  have hderiv_w : PowerSeries.derivative R.E w =
      ∑ j ∈ Finset.range (p - 1), PowerSeries.C (b j) * PowerSeries.X ^ j := by
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
        PowerSeries.derivative R.E (PowerSeries.C (invMod k * b (k - 1)) * PowerSeries.X ^ k) =
          PowerSeries.C (b (k - 1)) * PowerSeries.X ^ (k - 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_ndvd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk.1 (by omega)
      have hmul : (k : R.E) * invMod k = 1 := mul_invMod_eq_one hp hpR' hk_ndvd
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
        PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
      have hC : (k : PowerSeries R.E) = PowerSeries.C (k : R.E) := by simp
      rw [hC, ← mul_assoc, mul_comm (PowerSeries.C (invMod k * b (k - 1))) (PowerSeries.C (k : R.E)),
        ← map_mul, ← mul_assoc, hmul, one_mul]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj; refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rfl
  have hdw_eq : ∀ m < p,
      PowerSeries.coeff m (PowerSeries.derivative R.E w) =
        PowerSeries.coeff m (omegaPS R G - PowerSeries.C (b (p - 1)) * PowerSeries.X ^ (p - 1)) := by
    intro m hm
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hderiv_w, map_sum]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hmp : m < p - 1
    · rw [if_neg (by omega), mul_zero, sub_zero, Finset.sum_eq_single m]
      · simp only [↓reduceIte, mul_one]; rfl
      · intro j _ hne; simp [hne.symm]
      · intro h; exfalso; exact h (Finset.mem_range.mpr hmp)
    · have hm_eq : m = p - 1 := by omega
      subst hm_eq
      have hb_eq : b (p - 1) = PowerSeries.coeff (p - 1) (omegaPS R G) := rfl
      rw [if_pos rfl, mul_one, ← hb_eq, sub_self, Finset.sum_eq_zero]
      intro j hj
      rw [Finset.mem_range] at hj
      simp [show p - 1 ≠ j by omega]
  let C_p : MvPowerSeries (Fin 2) R.E :=
    ∑ k ∈ Finset.Ioo 0 p, MvPowerSeries.C ((Nat.choose p k / p : ℕ) : R.E) *
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ k *
      (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ (p - k)
  have hpderiv_Cp : MvPowerSeries.pderiv R.E 1 C_p =
      (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 1) - (MvPowerSeries.X 1) ^ (p - 1) := by
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.Ioo 0 p,
        MvPowerSeries.pderiv R.E 1 (MvPowerSeries.C ((Nat.choose p k / p : ℕ) : R.E) *
          (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ k *
          (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ (p - k)) =
          MvPowerSeries.C (Nat.choose (p - 1) k : R.E) *
            (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ k *
            (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ (p - 1 - k) := by
      intro k hk
      rw [Finset.mem_Ioo] at hk
      simp only [Derivation.leibniz, MvPowerSeries.pderiv_C, MvPowerSeries.pderiv_pow,
        MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_eq_mul, mul_zero, add_zero, mul_one]
      have hsub : p - k - 1 = p - 1 - k := by omega
      rw [hsub]
      have hC1 : ((p - k : ℕ) : MvPowerSeries (Fin 2) R.E) = MvPowerSeries.C ((p - k : ℕ) : R.E) := by
        simp
      rw [hC1]
      have hchoose := congr_arg (Nat.cast : ℕ → R.E) (choose_div_mul hp hk.1 hk.2)
      push_cast at hchoose
      calc
        MvPowerSeries.C ((Nat.choose p k / p : ℕ) : R.E) *
            (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ k *
            (MvPowerSeries.C ((p - k : ℕ) : R.E) *
              (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ (p - 1 - k))
            = MvPowerSeries.C (((p - k : ℕ) : R.E) * ((Nat.choose p k / p : ℕ) : R.E)) *
                (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ k *
                (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ (p - 1 - k) := by
              rw [map_mul]; ring
        _ = MvPowerSeries.C (Nat.choose (p - 1) k : R.E) *
              (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ k *
              (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ (p - 1 - k) := by rw [hchoose]
    rw [Finset.sum_congr rfl hterm, add_pow]
    have hsplit : ∑ k ∈ Finset.range (p - 1 + 1),
        (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ k *
          (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ (p - 1 - k) * ↑(Nat.choose (p - 1) k) =
        (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ (p - 1) +
        ∑ k ∈ Finset.Ioo 0 p, MvPowerSeries.C (Nat.choose (p - 1) k : R.E) *
          (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ k *
          (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) ^ (p - 1 - k) := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
      have hIco : Finset.Ico 1 p = Finset.Ioo 0 p := by ext x; simp; omega
      rw [hp1, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos, hIco]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have hC : ((Nat.choose (p - 1) k : ℕ) : MvPowerSeries (Fin 2) R.E) =
          MvPowerSeries.C (Nat.choose (p - 1) k : R.E) := by simp
      rw [hC]; ring
    rw [hsplit]
    ring
  let H : MvPowerSeries (Fin 2) R.E :=
    w.subst (F2 G.F) - w.subst (MvPowerSeries.X 0) - w.subst (MvPowerSeries.X 1) +
      MvPowerSeries.C (b (p - 1)) * C_p
  have hF0 : MvPowerSeries.constantCoeff (F2 G.F) = 0 := by
    change G.F 0 0 = R.zero
    simpa using G.unit_right 0
  have hF2_subst : MvPowerSeries.HasSubst (fun _ : Unit => F2 G.F) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hF0)
  have hX1_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
  have hpderiv_H : ∀ d : Fin 2 →₀ ℕ, d.degree < p →
      MvPowerSeries.coeff d (MvPowerSeries.pderiv R.E 1 H) = 0 := by
    intro d hd
    have htr_subst : ∀ (u v : PowerSeries R.E) (g : MvPowerSeries (Fin 2) R.E),
        MvPowerSeries.constantCoeff g = 0 →
        (∀ m < p, PowerSeries.coeff m u = PowerSeries.coeff m v) →
        ∀ e : Fin 2 →₀ ℕ, e.degree < p →
          MvPowerSeries.coeff e (u.subst g) = MvPowerSeries.coeff e (v.subst g) := by
      intro u v g hg0 huv e hep
      have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0
      rw [PowerSeries.coeff_subst hg, PowerSeries.coeff_subst hg]
      apply finsum_congr
      intro m
      rw [smul_eq_mul, smul_eq_mul]
      by_cases hm : m < p
      · rw [huv m hm]
      · have h0 : MvPowerSeries.coeff e (g ^ m) = 0 := mv_coeff_pow_lt_eq_zero hg0 m e (by omega)
        rw [h0, mul_zero, mul_zero]
    have hdw_F2 : MvPowerSeries.coeff d
        ((PowerSeries.derivative R.E w).subst (F2 G.F) * MvPowerSeries.pderiv R.E 1 (F2 G.F)) =
        MvPowerSeries.coeff d ((omegaPS R G).subst (MvPowerSeries.X 1) -
          MvPowerSeries.C (b (p - 1)) * (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 1)) := by
      have h1 : ∀ e : Fin 2 →₀ ℕ, e.degree < p →
          MvPowerSeries.coeff e ((PowerSeries.derivative R.E w).subst (F2 G.F)) =
            MvPowerSeries.coeff e ((omegaPS R G).subst (F2 G.F) -
              MvPowerSeries.C (b (p - 1)) * (F2 G.F) ^ (p - 1)) := by
        intro e he
        rw [htr_subst _ (omegaPS R G - PowerSeries.C (b (p - 1)) * PowerSeries.X ^ (p - 1)) (F2 G.F) hF0 hdw_eq e he,
          PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero hF0),
          PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero hF0),
          PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero hF0)]
        have hC : (PowerSeries.C (b (p - 1))).subst (F2 G.F) = MvPowerSeries.C (b (p - 1)) := by
          rw [PowerSeries.subst_def, ← MvPowerSeries.coe_substAlgHom hF2_subst, PowerSeries.C_eq_algebraMap,
            MvPowerSeries.c_eq_algebraMap]
          exact AlgHom.commutes _ _
        have hX : (PowerSeries.X : PowerSeries R.E).subst (F2 G.F) = F2 G.F := by
          rw [PowerSeries.subst_def]; exact MvPowerSeries.subst_X hF2_subst ()
        rw [hC, hX]
      have hprod1 : MvPowerSeries.coeff d
          ((PowerSeries.derivative R.E w).subst (F2 G.F) * MvPowerSeries.pderiv R.E 1 (F2 G.F)) =
          MvPowerSeries.coeff d (((omegaPS R G).subst (F2 G.F) -
            MvPowerSeries.C (b (p - 1)) * (F2 G.F) ^ (p - 1)) * MvPowerSeries.pderiv R.E 1 (F2 G.F)) := by
        rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        rintro ⟨e₁, e₂⟩ he12
        rw [Finset.mem_antidiagonal] at he12
        have he1_deg : e₁.degree < p := by
          have : e₁.degree + e₂.degree = d.degree := by rw [← he12, map_add]
          omega
        rw [h1 e₁ he1_deg]
      rw [hprod1, sub_mul, map_sub]
      have hom_eq : (omegaPS R G).subst (F2 G.F) * MvPowerSeries.pderiv R.E 1 (F2 G.F) =
          (omegaPS R G).subst (MvPowerSeries.X 1) := by
        have hinvar := invariance_eq G
        have h1 : (omegaPS R G).subst (F2 G.F) * (etaPS R G).subst (F2 G.F) = 1 := by
          rw [PowerSeries.subst_def, PowerSeries.subst_def,
            ← MvPowerSeries.subst_mul hF2_subst (omegaPS R G) (etaPS R G), omega_mul_eta G,
            ← MvPowerSeries.coe_substAlgHom hF2_subst, map_one]
        have h2 : (omegaPS R G).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) *
            (etaPS R G).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) = 1 := by
          rw [PowerSeries.subst_def, PowerSeries.subst_def,
            ← MvPowerSeries.subst_mul hX1_subst (omegaPS R G) (etaPS R G), omega_mul_eta G,
            ← MvPowerSeries.coe_substAlgHom hX1_subst, map_one]
        calc
          (omegaPS R G).subst (F2 G.F) * MvPowerSeries.pderiv R.E 1 (F2 G.F)
              = (omegaPS R G).subst (F2 G.F) * MvPowerSeries.pderiv R.E 1 (F2 G.F) *
                  ((etaPS R G).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) *
                    (omegaPS R G).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) := by
                rw [mul_comm ((etaPS R G).subst _), h2, mul_one]
          _ = (omegaPS R G).subst (F2 G.F) * (MvPowerSeries.pderiv R.E 1 (F2 G.F) *
                  (etaPS R G).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) *
                  (omegaPS R G).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) := by ring
          _ = ((omegaPS R G).subst (F2 G.F) * (etaPS R G).subst (F2 G.F)) *
                  (omegaPS R G).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) := by rw [← hinvar]
          _ = (omegaPS R G).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) := by rw [h1, one_mul]
      have hF2_lin : ∀ e : Fin 2 →₀ ℕ, e.degree < 2 →
          MvPowerSeries.coeff e (F2 G.F) = MvPowerSeries.coeff e (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by
        intro e he
        have hed : e 0 + e 1 < 2 := by rw [← fin2_degree e]; exact he
        rw [map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
        have h00 : e = 0 ↔ e 0 = 0 ∧ e 1 = 0 := by
          constructor
          · intro h; subst h; simp
          · rintro ⟨h0, h1⟩; ext s; fin_cases s <;> simp [h0, h1]
        have hs0 : e = Finsupp.single 0 1 ↔ e 0 = 1 ∧ e 1 = 0 := by
          constructor
          · intro h; subst h; simp
          · rintro ⟨h0, h1⟩; ext s; fin_cases s <;> simp [h0, h1]
        have hs1 : e = Finsupp.single 1 1 ↔ e 0 = 0 ∧ e 1 = 1 := by
          constructor
          · intro h; subst h; simp
          · rintro ⟨h0, h1⟩; ext s; fin_cases s <;> simp [h0, h1]
        by_cases h0 : e 0 = 0 ∧ e 1 = 0
        · rw [if_neg (by rw [hs0]; omega), if_neg (by rw [hs1]; omega), add_zero]
          change G.F (e 0) (e 1) = R.zero; rw [h0.1, h0.2]; exact G.unit_right 0
        · by_cases h10 : e 0 = 1 ∧ e 1 = 0
          · rw [if_pos (hs0.mpr h10), if_neg (by rw [hs1]; omega), add_zero]
            change G.F (e 0) (e 1) = R.one; rw [h10.1, h10.2]; exact G.unit_right 1
          · have h01 : e 0 = 0 ∧ e 1 = 1 := by omega
            rw [if_neg (by rw [hs0]; omega), if_pos (hs1.mpr h01), zero_add]
            change G.F (e 0) (e 1) = R.one; rw [h01.1, h01.2]; exact G.unit_left 1
      have hp1_lin : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv R.E 1 (F2 G.F)) = 1 := by
        change MvPowerSeries.coeff 0 (MvPowerSeries.pderiv R.E 1 (F2 G.F)) = 1
        rw [MvPowerSeries.coeff_pderiv]
        have : G.F 0 1 = R.one := by rw [G.comm]; exact G.unit_right 1
        change F2 G.F (0 + Finsupp.single 1 1) * (0 + 1 : R.E) = 1
        simp only [F2, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_same, zero_add]
        rw [this, mul_one]; rfl
      have hdeg_pow : ∀ e : Fin 2 →₀ ℕ, e.degree < p →
          MvPowerSeries.coeff e (F2 G.F ^ (p - 1)) =
            MvPowerSeries.coeff e ((MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 1)) := by
        intro e he
        have hdiff : F2 G.F ^ (p - 1) - (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 1) =
            (F2 G.F - (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
              ∑ j ∈ Finset.range (p - 1), F2 G.F ^ j * (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 2 - j) := by
          have hgs := (Commute.all (F2 G.F) (MvPowerSeries.X 0 + MvPowerSeries.X 1)).mul_geom_sum₂ (p - 1)
          have hsub : ∀ j ∈ Finset.range (p - 1),
              F2 G.F ^ j * (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 1 - 1 - j) =
                F2 G.F ^ j * (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 2 - j) := by
            intro j _; rfl
          rw [← hgs, Finset.sum_congr rfl hsub]
        apply sub_eq_zero.mp
        rw [← map_sub, hdiff, MvPowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨e₁, e₂⟩ he12
        rw [Finset.mem_antidiagonal] at he12
        have hdeg12 : e₁.degree + e₂.degree = e.degree := by rw [← he12, map_add]
        by_cases he1 : e₁.degree < 2
        · rw [map_sub, hF2_lin e₁ he1, sub_self, zero_mul]
        · have he2_deg : e₂.degree < p - 2 := by omega
          have hsum0 : MvPowerSeries.coeff e₂ (∑ j ∈ Finset.range (p - 1),
              F2 G.F ^ j * (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 2 - j)) = 0 := by
            rw [map_sum]
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_range] at hj
            rw [MvPowerSeries.coeff_mul]
            apply Finset.sum_eq_zero
            rintro ⟨a₁, a₂⟩ ha12
            rw [Finset.mem_antidiagonal] at ha12
            have hadeg : a₁.degree + a₂.degree = e₂.degree := by rw [← ha12, map_add]
            by_cases ha1 : a₁.degree < j
            · rw [mv_coeff_pow_lt_eq_zero hF0 j a₁ ha1, zero_mul]
            · have ha2 : a₂.degree < p - 2 - j := by omega
              have hXY0 : MvPowerSeries.constantCoeff (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) = 0 := by
                simp
              rw [mv_coeff_pow_lt_eq_zero hXY0 (p - 2 - j) a₂ ha2, mul_zero]
          rw [hsum0, mul_zero]
      have hF2_prod : MvPowerSeries.coeff d
          (MvPowerSeries.C (b (p - 1)) * F2 G.F ^ (p - 1) * MvPowerSeries.pderiv R.E 1 (F2 G.F)) =
          MvPowerSeries.coeff d (MvPowerSeries.C (b (p - 1)) * (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 1)) := by
        rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul]
        congr 1
        rw [MvPowerSeries.coeff_mul]
        have hzero_other : ∀ x ∈ Finset.antidiagonal d, x ≠ (d, 0) →
            MvPowerSeries.coeff x.1 (F2 G.F ^ (p - 1)) *
              MvPowerSeries.coeff x.2 (MvPowerSeries.pderiv R.E 1 (F2 G.F)) = 0 := by
          rintro ⟨e₁, e₂⟩ he12 hne
          rw [Finset.mem_antidiagonal] at he12
          have he2_nz : e₂ ≠ 0 := by
            intro he20
            apply hne
            ext <;> simp [← he12, he20]
          have he2_pos : 0 < e₂.degree :=
            Nat.pos_of_ne_zero fun h0 => he2_nz ((Finsupp.degree_eq_zero_iff e₂).mp h0)
          have he1_lt : e₁.degree < p - 1 := by
            have : e₁.degree + e₂.degree = d.degree := by rw [← he12, map_add]
            omega
          rw [mv_coeff_pow_lt_eq_zero hF0 (p - 1) e₁ he1_lt, zero_mul]
        rw [Finset.sum_eq_single (d, 0) hzero_other (fun h => by exfalso; exact h (Finset.mem_antidiagonal.mpr (add_zero d)))]
        change MvPowerSeries.coeff d (F2 G.F ^ (p - 1)) *
            MvPowerSeries.constantCoeff (MvPowerSeries.pderiv R.E 1 (F2 G.F)) = _
        rw [hp1_lin, mul_one, hdeg_pow d hd]
      rw [hom_eq, map_sub, hF2_prod]
    have hdw_X1 : MvPowerSeries.coeff d ((PowerSeries.derivative R.E w).subst (MvPowerSeries.X 1)) =
        MvPowerSeries.coeff d ((omegaPS R G).subst (MvPowerSeries.X 1) -
          MvPowerSeries.C (b (p - 1)) * (MvPowerSeries.X 1) ^ (p - 1)) := by
      rw [htr_subst _ (omegaPS R G - PowerSeries.C (b (p - 1)) * PowerSeries.X ^ (p - 1))
          (MvPowerSeries.X 1) (by simp) hdw_eq d hd,
        PowerSeries.subst_sub (PowerSeries.HasSubst.X 1),
        PowerSeries.subst_mul (PowerSeries.HasSubst.X 1),
        PowerSeries.subst_pow (PowerSeries.HasSubst.X 1)]
      have hC : (PowerSeries.C (b (p - 1))).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) =
          MvPowerSeries.C (b (p - 1)) := by
        rw [PowerSeries.subst_def, ← MvPowerSeries.coe_substAlgHom hX1_subst, PowerSeries.C_eq_algebraMap,
          MvPowerSeries.c_eq_algebraMap]
        exact AlgHom.commutes _ _
      have hX : (PowerSeries.X : PowerSeries R.E).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) =
          MvPowerSeries.X 1 := by
        rw [PowerSeries.subst_def]; exact MvPowerSeries.subst_X hX1_subst ()
      rw [hC, hX]
    have hX0_zero : MvPowerSeries.pderiv R.E 1 (w.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) = 0 := by
      rw [pderiv_powerSeries_subst w (MvPowerSeries.X 0) (by simp) 1,
        MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]
    have hpd_H : MvPowerSeries.pderiv R.E 1 H =
        (PowerSeries.derivative R.E w).subst (F2 G.F) * MvPowerSeries.pderiv R.E 1 (F2 G.F) -
        (PowerSeries.derivative R.E w).subst (MvPowerSeries.X 1) +
        MvPowerSeries.C (b (p - 1)) *
          ((MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (p - 1) - (MvPowerSeries.X 1) ^ (p - 1)) := by
      simp only [H, map_add, map_sub, hX0_zero, sub_zero,
        pderiv_powerSeries_subst w (F2 G.F) hF0 1,
        pderiv_powerSeries_subst w (MvPowerSeries.X 1) (by simp) 1,
        MvPowerSeries.pderiv_X_self, mul_one,
        Derivation.leibniz, MvPowerSeries.pderiv_C, smul_eq_mul, mul_zero, add_zero,
        hpderiv_Cp]
    rw [hpd_H, map_add, map_sub, hdw_F2, hdw_X1, mul_sub, map_sub, map_sub, map_sub]
    ring
  have hH_trunc : ∀ d : Fin 2 →₀ ℕ, d.degree ≤ p → MvPowerSeries.coeff d H = 0 := by
    intro d hd
    by_cases hd0 : d 0 = 0
    · let a0 : Fin 2 → MvPowerSeries (Fin 2) R.E := ![0, MvPowerSeries.X 1]
      have ha0 : MvPowerSeries.HasSubst a0 :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero (fun s => by fin_cases s <;> simp [a0])
      have hF2_a0 : MvPowerSeries.subst a0 (F2 G.F) = MvPowerSeries.X 1 := by
        ext e
        rw [MvPowerSeries.coeff_subst ha0]
        have hprod : ∀ (u : Fin 2 →₀ ℕ),
            (u.prod fun s k => a0 s ^ k) = (0 : MvPowerSeries (Fin 2) R.E) ^ (u 0) * (MvPowerSeries.X 1) ^ (u 1) := by
          intro u; rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]; simp [Fin.prod_univ_two, a0]
        rw [finsum_eq_single _ (Finsupp.single 1 (e 1))]
        · rw [hprod, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Finsupp.single_eq_same,
            pow_zero, one_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, smul_eq_mul]
          split_ifs with he
          · have he0 : e 0 = 0 := by simpa using congr_fun (congr_arg DFunLike.coe he) 0
            rw [mul_one, MvPowerSeries.coeff_X]
            have hiff : e = Finsupp.single 1 1 ↔ e 1 = 1 := by
              constructor
              · intro h'; subst h'; simp
              · intro h1; ext s; fin_cases s <;> simp [he0, h1]
            simp only [hiff, MvPowerSeries.coeff_apply, F2,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Finsupp.single_eq_same]
            change G.F 0 (e 1) = if e 1 = 1 then R.one else R.zero
            exact G.unit_left (e 1)
          · rw [mul_zero, MvPowerSeries.coeff_X, if_neg (fun h => he (by subst h; simp))]
        · intro u hu
          rw [hprod, smul_eq_mul]
          by_cases hu0 : u 0 = 0
          · rw [hu0, pow_zero, one_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
            split_ifs with he
            · exfalso; apply hu; ext s; fin_cases s
              · simp [hu0]
              · have := congr_fun (congr_arg DFunLike.coe he) 1; simp at this; simp [this]
            · simp
          · rw [zero_pow hu0, zero_mul, map_zero, mul_zero]
      have hCp_a0 : MvPowerSeries.subst a0 C_p = 0 := by
        rw [← MvPowerSeries.coe_substAlgHom ha0, map_sum]
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_Ioo] at hk
        simp [map_mul, map_pow, a0, MvPowerSeries.subst_X ha0, zero_pow hk.1.ne']
      have hH_a0 : MvPowerSeries.subst a0 H = 0 := by
        rw [← MvPowerSeries.coe_substAlgHom ha0]
        simp only [H, map_add, map_sub, map_mul]
        rw [MvPowerSeries.coe_substAlgHom ha0]
        have h1 : MvPowerSeries.subst a0 (w.subst (F2 G.F)) = w.subst (MvPowerSeries.X 1) := by
          rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hF2_subst ha0]
          congr 1; funext _; exact hF2_a0
        have h2 : MvPowerSeries.subst a0 (w.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) = 0 := by
          have hX0_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) :=
            MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
          rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hX0_subst ha0]
          have h0 : (fun _ : Unit => MvPowerSeries.subst a0 (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) =
              fun _ => (0 : MvPowerSeries (Fin 2) R.E) := by
            funext _; simp [a0, MvPowerSeries.subst_X ha0]
          rw [h0, ← PowerSeries.subst_def, PowerSeries.subst_zero_of_constantCoeff_zero hw0]
        have h3 : MvPowerSeries.subst a0 (w.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) =
            w.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E) := by
          rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hX1_subst ha0]
          congr 1; funext _; simp [a0, MvPowerSeries.subst_X ha0]
        rw [h1, h2, h3, hCp_a0, mul_zero, sub_zero, sub_self, add_zero]
      have hcoeff_a0 : MvPowerSeries.coeff d (MvPowerSeries.subst a0 H) = MvPowerSeries.coeff d H := by
        rw [MvPowerSeries.coeff_subst ha0]
        have hprod : ∀ (u : Fin 2 →₀ ℕ),
            (u.prod fun s k => a0 s ^ k) = (0 : MvPowerSeries (Fin 2) R.E) ^ (u 0) * (MvPowerSeries.X 1) ^ (u 1) := by
          intro u; rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]; simp [Fin.prod_univ_two, a0]
        rw [finsum_eq_single _ d]
        · rw [hprod, hd0, pow_zero, one_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
            if_pos (by ext s; fin_cases s <;> simp [hd0]), smul_eq_mul, mul_one]
        · intro u hu
          rw [hprod, smul_eq_mul]
          by_cases hu0 : u 0 = 0
          · rw [hu0, pow_zero, one_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
            split_ifs with he
            · exfalso; apply hu; ext s; fin_cases s
              · simp [hd0, hu0]
              · have := congr_fun (congr_arg DFunLike.coe he) 1; simp at this; exact this.symm
            · simp
          · rw [zero_pow hu0, zero_mul, map_zero, mul_zero]
      rw [← hcoeff_a0, hH_a0, map_zero]
    · by_cases hd1 : d 1 = 0
      · let a1 : Fin 2 → MvPowerSeries (Fin 2) R.E := ![MvPowerSeries.X 0, 0]
        have ha1 : MvPowerSeries.HasSubst a1 :=
          MvPowerSeries.hasSubst_of_constantCoeff_zero (fun s => by fin_cases s <;> simp [a1])
        have hF2_a1 : MvPowerSeries.subst a1 (F2 G.F) = MvPowerSeries.X 0 := by
          ext e
          rw [MvPowerSeries.coeff_subst ha1]
          have hprod : ∀ (u : Fin 2 →₀ ℕ),
              (u.prod fun s k => a1 s ^ k) = (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ (u 0) * (0 : MvPowerSeries (Fin 2) R.E) ^ (u 1) := by
            intro u; rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]; simp [Fin.prod_univ_two, a1]
          rw [finsum_eq_single _ (Finsupp.single 0 (e 0))]
          · rw [hprod, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
              pow_zero, mul_one, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, smul_eq_mul]
            split_ifs with he
            · have he1 : e 1 = 0 := by simpa using congr_fun (congr_arg DFunLike.coe he) 1
              rw [mul_one, MvPowerSeries.coeff_X]
              have hiff : e = Finsupp.single 0 1 ↔ e 0 = 1 := by
                constructor
                · intro h'; subst h'; simp
                · intro h0; ext s; fin_cases s <;> simp [he1, h0]
              simp only [hiff, MvPowerSeries.coeff_apply, F2,
                Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
              change G.F (e 0) 0 = if e 0 = 1 then R.one else R.zero
              exact G.unit_right (e 0)
            · rw [mul_zero, MvPowerSeries.coeff_X, if_neg (fun h => he (by subst h; simp))]
          · intro u hu
            rw [hprod, smul_eq_mul]
            by_cases hu1 : u 1 = 0
            · rw [hu1, pow_zero, mul_one, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
              split_ifs with he
              · exfalso; apply hu; ext s; fin_cases s
                · have := congr_fun (congr_arg DFunLike.coe he) 0; simp at this; simp [this]
                · simp [hu1]
              · simp
            · rw [zero_pow hu1, mul_zero, map_zero, mul_zero]
        have hCp_a1 : MvPowerSeries.subst a1 C_p = 0 := by
          rw [← MvPowerSeries.coe_substAlgHom ha1, map_sum]
          apply Finset.sum_eq_zero; intro k hk
          rw [Finset.mem_Ioo] at hk
          simp [map_mul, map_pow, a1, MvPowerSeries.subst_X ha1, zero_pow (by omega : p - k ≠ 0)]
        have hH_a1 : MvPowerSeries.subst a1 H = 0 := by
          rw [← MvPowerSeries.coe_substAlgHom ha1]
          simp only [H, map_add, map_sub, map_mul]
          rw [MvPowerSeries.coe_substAlgHom ha1]
          have h1 : MvPowerSeries.subst a1 (w.subst (F2 G.F)) = w.subst (MvPowerSeries.X 0) := by
            rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hF2_subst ha1]
            congr 1; funext _; exact hF2_a1
          have h2 : MvPowerSeries.subst a1 (w.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) =
              w.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) := by
            have hX0_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) :=
              MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
            rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hX0_subst ha1]
            congr 1; funext _; simp [a1, MvPowerSeries.subst_X ha1]
          have h3 : MvPowerSeries.subst a1 (w.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) = 0 := by
            rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hX1_subst ha1]
            have h0 : (fun _ : Unit => MvPowerSeries.subst a1 (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) =
                fun _ => (0 : MvPowerSeries (Fin 2) R.E) := by
              funext _; simp [a1, MvPowerSeries.subst_X ha1]
            rw [h0, ← PowerSeries.subst_def, PowerSeries.subst_zero_of_constantCoeff_zero hw0]
          rw [h1, h2, h3, hCp_a1, mul_zero, sub_self, sub_zero, add_zero]
        have hcoeff_a1 : MvPowerSeries.coeff d (MvPowerSeries.subst a1 H) = MvPowerSeries.coeff d H := by
          rw [MvPowerSeries.coeff_subst ha1]
          have hprod : ∀ (u : Fin 2 →₀ ℕ),
              (u.prod fun s k => a1 s ^ k) = (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E) ^ (u 0) * (0 : MvPowerSeries (Fin 2) R.E) ^ (u 1) := by
            intro u; rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]; simp [Fin.prod_univ_two, a1]
          rw [finsum_eq_single _ d]
          · rw [hprod, hd1, pow_zero, mul_one, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
              if_pos (by ext s; fin_cases s <;> simp [hd1]), smul_eq_mul, mul_one]
          · intro u hu
            rw [hprod, smul_eq_mul]
            by_cases hu1 : u 1 = 0
            · rw [hu1, pow_zero, mul_one, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
              split_ifs with he
              · exfalso; apply hu; ext s; fin_cases s
                · have := congr_fun (congr_arg DFunLike.coe he) 0; simp at this; exact this.symm
                · simp [hd1, hu1]
              · simp
            · rw [zero_pow hu1, mul_zero, map_zero, mul_zero]
        rw [← hcoeff_a1, hH_a1, map_zero]
      · have hd1_pos : 1 ≤ d 1 := Nat.one_le_iff_ne_zero.mpr hd1
        have hd1_lt : d 1 < p := by
          have := fin2_degree d
          omega
        have hd1_ndvd : ¬ p ∣ d 1 := Nat.not_dvd_of_pos_of_lt hd1_pos hd1_lt
        let d' := d - Finsupp.single 1 1
        have hd'_add : d' + Finsupp.single 1 1 = d := by
          ext s; fin_cases s
          · simp [d']
          · simp [d']; omega
        have hd'_deg : d'.degree < p := by
          rw [fin2_degree d', fin2_degree d] at *
          simp [d']; omega
        have hpd := hpderiv_H d' hd'_deg
        rw [MvPowerSeries.coeff_pderiv, hd'_add] at hpd
        have hd'1 : (d' 1 : R.E) + 1 = (d 1 : R.E) := by
          have hn : d' 1 + 1 = d 1 := by simp [d']; omega
          rw [← hn]; push_cast; rfl
        rw [hd'1, mul_comm] at hpd
        exact cancel_nat_of_not_dvd hp hpR' hd1_ndvd hpd
  have hmulBy_coeff1 : ∀ m, PowerSeries.coeff 1 (toPS R (mulBy G m)) = (m : R.E) := by
    intro m
    have hc := congr_arg PowerSeries.constantCoeff (mulBy_omega_deriv G m)
    rw [map_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C,
      omegaPS_constantCoeff G, mul_one] at hc
    have h0 : PowerSeries.constantCoeff (toPS R (mulBy G m)) = 0 := by
      change mulBy G m 0 = R.zero
      exact mulBy_zero_coeff G m
    have hsubst_const : PowerSeries.constantCoeff ((omegaPS R G).subst (toPS R (mulBy G m))) = 1 := by
      have hs : PowerSeries.HasSubst (toPS R (mulBy G m)) :=
        PowerSeries.HasSubst.of_constantCoeff_zero h0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hs, finsum_eq_single _ 0]
      · simp [omegaPS_constantCoeff G]
      · intro i hi
        rw [smul_eq_mul, coeff_pow_lt_eq_zero h0 i 0 (Nat.pos_of_ne_zero hi), mul_zero]
    rw [hsubst_const, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative,
      zero_add, Nat.cast_zero, zero_add, mul_one] at hc
    exact hc
  have hsubst_H_zero : ∀ m : ℕ,
      PowerSeries.coeff p (MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X] H) = 0 := by
    intro m
    have h0 : PowerSeries.constantCoeff (toPS R (mulBy G m)) = 0 := by
      change mulBy G m 0 = R.zero
      exact mulBy_zero_coeff G m
    have ha0 : ∀ s : Fin 2, PowerSeries.constantCoeff (![toPS R (mulBy G m), PowerSeries.X] s) = 0 := by
      intro s; fin_cases s <;> simp [h0]
    have ha : MvPowerSeries.HasSubst ![toPS R (mulBy G m), PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
    change MvPowerSeries.coeff (Finsupp.single () p)
      (MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X] H) = 0
    rw [MvPowerSeries.coeff_subst ha, finsum_eq_zero_of_forall_eq_zero]
    intro e
    have hprod : (e.prod fun s k => ![toPS R (mulBy G m), PowerSeries.X] s ^ k) =
        toPS R (mulBy G m) ^ (e 0) * PowerSeries.X ^ (e 1) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]; simp [Fin.prod_univ_two]
    rw [hprod, smul_eq_mul]
    by_cases hed : e.degree ≤ p
    · rw [hH_trunc e hed, zero_mul]
    · have hcoeff0 : PowerSeries.coeff p (toPS R (mulBy G m) ^ (e 0) * PowerSeries.X ^ (e 1)) = 0 := by
        apply coeff_mul_lt_eq_zero (i := e 0) (j := e 1) _ _ (by rw [fin2_degree e] at hed; omega)
        · exact coeff_pow_lt_eq_zero h0 (e 0)
        · intro k hk; rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
      change MvPowerSeries.coeff e H *
        PowerSeries.coeff p (toPS R (mulBy G m) ^ (e 0) * PowerSeries.X ^ (e 1)) = 0
      rw [hcoeff0, mul_zero]
  have hterm_m : ∀ m : ℕ,
      PowerSeries.coeff p (w.subst (toPS R (mulBy G (m + 1)))) -
        PowerSeries.coeff p (w.subst (toPS R (mulBy G m))) - PowerSeries.coeff p w +
        b (p - 1) * ∑ k ∈ Finset.Ioo 0 p, ((Nat.choose p k / p : ℕ) : R.E) * (m : R.E) ^ k = 0 := by
    intro m
    have h0 : PowerSeries.constantCoeff (toPS R (mulBy G m)) = 0 := by
      change mulBy G m 0 = R.zero
      exact mulBy_zero_coeff G m
    have ha0 : ∀ s : Fin 2, PowerSeries.constantCoeff (![toPS R (mulBy G m), PowerSeries.X] s) = 0 := by
      intro s; fin_cases s <;> simp [h0]
    have ha : MvPowerSeries.HasSubst ![toPS R (mulBy G m), PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
    have hX0_subst : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => by simp)
    have hstep : toPS R (mulBy G (m + 1)) =
        MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X] (F2 G.F) := by
      change toPS R (eval2 R G.F (mulBy G m) (varT R)) = _
      rw [toPS_eval2 G (mulBy G m) (varT R) (mulBy_zero_coeff G m) rfl, toPS_varT R]
    have hCp_m : PowerSeries.coeff p (MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X] C_p) =
        ∑ k ∈ Finset.Ioo 0 p, ((Nat.choose p k / p : ℕ) : R.E) * (m : R.E) ^ k := by
      rw [← MvPowerSeries.coe_substAlgHom ha, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Ioo] at hk
      simp only [map_mul, map_pow, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X ha,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hC : MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X]
          (MvPowerSeries.C ((Nat.choose p k / p : ℕ) : R.E)) =
          PowerSeries.C ((Nat.choose p k / p : ℕ) : R.E) := by
        rw [← MvPowerSeries.coe_substAlgHom ha, MvPowerSeries.c_eq_algebraMap, PowerSeries.C_eq_algebraMap]
        exact AlgHom.commutes _ _
      rw [hC, mul_assoc, PowerSeries.coeff_C_mul]
      congr 1
      have hsub_u : toPS R (mulBy G m) = PowerSeries.C (m : R.E) * PowerSeries.X +
          (toPS R (mulBy G m) - PowerSeries.C (m : R.E) * PowerSeries.X) := by ring
      have hrem2 : ∀ r < 2, PowerSeries.coeff r (toPS R (mulBy G m) - PowerSeries.C (m : R.E) * PowerSeries.X) = 0 := by
        intro r hr
        rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        interval_cases r
        · simp [h0, PowerSeries.coeff_zero_eq_constantCoeff]
        · simp [hmulBy_coeff1 m]
      have hpow_u : ∀ r ≤ k, PowerSeries.coeff r (toPS R (mulBy G m) ^ k) =
          if r = k then (m : R.E) ^ k else 0 := by
        have hdiff : toPS R (mulBy G m) ^ k - (PowerSeries.C (m : R.E) * PowerSeries.X) ^ k =
            (toPS R (mulBy G m) - PowerSeries.C (m : R.E) * PowerSeries.X) *
              ∑ j ∈ Finset.range k, toPS R (mulBy G m) ^ j * (PowerSeries.C (m : R.E) * PowerSeries.X) ^ (k - 1 - j) := by
          have := (Commute.all (toPS R (mulBy G m)) (PowerSeries.C (m : R.E) * PowerSeries.X)).mul_geom_sum₂ k
          exact this.symm
        intro r hr
        have hc_diff : PowerSeries.coeff r (toPS R (mulBy G m) ^ k - (PowerSeries.C (m : R.E) * PowerSeries.X) ^ k) = 0 := by
          rw [hdiff, coeff_mul_range]
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hi2 : i < 2
          · rw [hrem2 i hi2, zero_mul]
          · have hri : r - i < k - 1 := by omega
            have hsum0 : PowerSeries.coeff (r - i) (∑ j ∈ Finset.range k,
                toPS R (mulBy G m) ^ j * (PowerSeries.C (m : R.E) * PowerSeries.X) ^ (k - 1 - j)) = 0 := by
              rw [map_sum]
              apply Finset.sum_eq_zero; intro j hj
              rw [Finset.mem_range] at hj
              apply coeff_mul_lt_eq_zero (i := j) (j := k - 1 - j) _ _ (by omega)
              · exact coeff_pow_lt_eq_zero h0 j
              · intro s hs
                rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
                  if_neg (by omega), mul_zero]
            rw [hsum0, mul_zero]
        rw [map_sub, sub_eq_zero] at hc_diff
        rw [hc_diff, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        split_ifs with hrk
        · simp
        · simp
      rw [coeff_mul_range, Finset.sum_eq_single k]
      · rw [hpow_u k le_rfl, if_pos rfl, PowerSeries.coeff_X_pow_self, mul_one]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        by_cases hik : i ≤ k
        · rw [hpow_u i hik, if_neg hne, zero_mul]
        · rw [PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
      · intro hk'; exfalso; exact hk' (Finset.mem_range.mpr (by omega))
    have hH_exp : MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X] H =
        w.subst (toPS R (mulBy G (m + 1))) - w.subst (toPS R (mulBy G m)) - w +
          PowerSeries.C (b (p - 1)) * MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X] C_p := by
      rw [← MvPowerSeries.coe_substAlgHom ha]
      simp only [H, map_add, map_sub, map_mul]
      rw [MvPowerSeries.coe_substAlgHom ha]
      have h1 : MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X] (w.subst (F2 G.F)) =
          w.subst (toPS R (mulBy G (m + 1))) := by
        rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hF2_subst ha, ← hstep]
        rfl
      have h2 : MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X]
          (w.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R.E)) =
          w.subst (toPS R (mulBy G m)) := by
        rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hX0_subst ha]
        congr 1; funext _; simp [MvPowerSeries.subst_X ha]
      have h3 : MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X]
          (w.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) = w := by
        rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hX1_subst ha]
        have hX : (fun _ : Unit => MvPowerSeries.subst ![toPS R (mulBy G m), PowerSeries.X]
            (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R.E)) = fun _ => PowerSeries.X := by
          funext _; simp [MvPowerSeries.subst_X ha]
        rw [hX]
        exact congr_fun MvPowerSeries.subst_self w
      have hC : (MvPowerSeries.C (b (p - 1))).subst ![toPS R (mulBy G m), PowerSeries.X] =
          PowerSeries.C (b (p - 1)) := by
        rw [← MvPowerSeries.coe_substAlgHom ha, MvPowerSeries.c_eq_algebraMap, PowerSeries.C_eq_algebraMap]
        exact AlgHom.commutes _ _
      rw [h1, h2, h3, hC]
    have hcoeff := hsubst_H_zero m
    rw [hH_exp, map_add, map_sub, map_sub, PowerSeries.coeff_C_mul, hCp_m] at hcoeff
    exact hcoeff
  have hsum := Finset.sum_eq_zero (fun m (_ : m ∈ Finset.range p) => hterm_m m)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun m => PowerSeries.coeff p (w.subst (toPS R (mulBy G m)))) p] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hw_zero : PowerSeries.coeff p (w.subst (toPS R (mulBy G 0))) = 0 := by
    have hm0 : mulBy G 0 = zeroFPS R := rfl
    rw [hm0, toPS_zero R, PowerSeries.subst_zero_of_constantCoeff_zero hw0, map_zero]
  rw [hw_zero, sub_zero, hpR', zero_mul, sub_zero, sum_choose_div_sum_pow hp hpR', mul_neg_one] at hsum
  have hw_p_eq : PowerSeries.coeff p (w.subst (toPS R (mulBy G p))) = b (p - 1) :=
    add_neg_eq_zero.mp hsum
  obtain ⟨V, hV0, hV_mulBy, hV_1⟩ := part_a G hp hpR
  have hmulBy_lt : ∀ r < p, PowerSeries.coeff r (toPS R (mulBy G p)) = 0 := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; rw [toPS, PowerSeries.coeff_mk, mulBy_zero_coeff]; rfl
    · rw [toPS, PowerSeries.coeff_mk, hV_mulBy r,
        if_neg (fun hd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hd; omega)]
      rfl
  have hpow_ge2 : ∀ k ≥ 2, PowerSeries.coeff p (toPS R (mulBy G p) ^ k) = 0 := by
    intro k hk
    have h2 : k = 2 + (k - 2) := by omega
    rw [h2, pow_add, pow_two, mul_assoc]
    apply coeff_mul_lt_eq_zero (i := p) (j := p) hmulBy_lt
    · intro r hr
      rw [coeff_mul_range]
      apply Finset.sum_eq_zero; intro i hi
      rw [Finset.mem_range] at hi
      rw [hmulBy_lt i (by omega), zero_mul]
    · have := hp.pos; omega
  have hw_p_subst : PowerSeries.coeff p (w.subst (toPS R (mulBy G p))) =
      PowerSeries.coeff p (toPS R (mulBy G p)) := by
    have hp0 : PowerSeries.constantCoeff (toPS R (mulBy G p)) = 0 := by
      change mulBy G p 0 = R.zero
      exact mulBy_zero_coeff G p
    have hp_subst : PowerSeries.HasSubst (toPS R (mulBy G p)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero hp0
    rw [PowerSeries.coeff_subst' hp_subst]
    have hsub : Function.support (fun k : ℕ => PowerSeries.coeff k w •
        PowerSeries.coeff p (toPS R (mulBy G p) ^ k)) ⊆ ↑(Finset.range (p + 1)) := by
      intro k hk
      rw [Function.mem_support, smul_eq_mul] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hk (by rw [hpow_ge2 k (by have := hp.two_le; omega), mul_zero])
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_eq_single 1]
    · simp [hw1]
    · intro k _ hne
      rw [smul_eq_mul]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, hw0, zero_mul]
      · rw [hpow_ge2 k (by omega), mul_zero]
    · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by have := hp.pos; omega))
  rw [hw_p_subst, toPS, PowerSeries.coeff_mk] at hw_p_eq
  change hasseVerschiebung G p = omegaCoeff R G (p - 1) at hw_p_eq
  exact hw_p_eq

lemma iterScaledDeriv_eq {R : CommRingS} (G : FormalGroupLaw R) (lam : R.E) (k : ℕ) (f : FPS R) :
    iterScaledDeriv G lam k f = smulFPS R (powR R lam k) (iterDeriv G k f) := by
  let _ := commRingOfS R
  induction k with
  | zero =>
    ext n
    change f n = R.mul R.one (f n)
    rw [R.one_mul]
  | succ k ih =>
    change smulFPS R lam (invDeriv G (iterScaledDeriv G lam k f)) =
      smulFPS R (R.mul (powR R lam k) lam) (invDeriv G (iterDeriv G k f))
    rw [ih]
    ext n
    have hps : toPS R (smulFPS R lam (invDeriv G (smulFPS R (powR R lam k) (iterDeriv G k f)))) =
        toPS R (smulFPS R (R.mul (powR R lam k) lam) (invDeriv G (iterDeriv G k f))) := by
      rw [toPS_smulFPS, toPS_invDeriv, toPS_smulFPS, toPS_smulFPS, toPS_invDeriv]
      rw [← PowerSeries.smul_eq_C_mul (toPS R (iterDeriv G k f)) (powR R lam k), Derivation.map_smul,
        PowerSeries.smul_eq_C_mul]
      have hmul : PowerSeries.C (R.mul (powR R lam k) lam) =
          PowerSeries.C (powR R lam k) * PowerSeries.C lam := by
        change PowerSeries.C (powR R lam k * lam) = _
        exact map_mul _ _ _
      rw [hmul]
      ring
    simpa [toPS] using congr_arg (PowerSeries.coeff n) hps

lemma part_c {R : CommRingS} (G : FormalGroupLaw R) {p : ℕ} (hp : Nat.Prime p)
    (hpR : natCastR R p = R.zero) :
    hasseVerschiebung G p = hasseKM G p := by
  rw [hasseVerschiebung_eq_coeff_omega G hp hpR, hasseKM_eq_coeff_omega G hp hpR]

lemma part_d {R : CommRingS} (G : FormalGroupLaw R) {p : ℕ} (hp : Nat.Prime p)
    (hpR : natCastR R p = R.zero) (lam : R.E) (f : FPS R) :
    iterScaledDeriv G lam p f =
      smulFPS R (R.mul (powR R lam (p - 1)) (hasseVerschiebung G p))
        (smulFPS R lam (invDeriv G f)) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hpow : powR R lam p = R.mul (powR R lam (p - 1)) lam := by
    rw [← hp1]; rfl
  rw [iterScaledDeriv_eq G lam p f, (part_b G hp hpR).1 f, part_c G hp hpR, hpow]
  ext n
  change R.mul (R.mul (powR R lam (p - 1)) lam) (R.mul (hasseKM G p) (invDeriv G f n)) =
    R.mul (R.mul (powR R lam (p - 1)) (hasseKM G p)) (R.mul lam (invDeriv G f n))
  rw [R.mul_assoc, R.mul_assoc]
  congr 1
  rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm lam (hasseKM G p)]

end HasseEqualityAndPartCD

section Examples

def toPS3 {A : Type} [CommRing A] (f : ℕ → ℕ → ℕ → A) : MvPowerSeries (Fin 3) A :=
  fun d => f (d 0) (d 1) (d 2)

lemma toPS3_inj {A : Type} [CommRing A] {f g : ℕ → ℕ → ℕ → A}
    (h : toPS3 f = toPS3 g) : f = g := by
  funext a b c
  have hc := congr_arg (MvPowerSeries.coeff (a • Finsupp.single 0 1 + b • Finsupp.single 1 1 + c • Finsupp.single 2 1)) h
  simpa [MvPowerSeries.coeff_apply, toPS3] using hc

lemma fin3_antidiagonal {A : Type} [AddCommMonoid A] (a b c : ℕ)
    (f : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) → A) :
    (∑ p ∈ Finset.antidiagonal (a • Finsupp.single 0 1 + b • Finsupp.single 1 1 + c • Finsupp.single 2 1), f p) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), ∑ k ∈ Finset.range (c + 1),
        f (i • Finsupp.single 0 1 + j • Finsupp.single 1 1 + k • Finsupp.single 2 1,
          (a - i) • Finsupp.single 0 1 + (b - j) • Finsupp.single 1 1 + (c - k) • Finsupp.single 2 1) := by
  let d : Fin 3 →₀ ℕ := a • Finsupp.single 0 1 + b • Finsupp.single 1 1 + c • Finsupp.single 2 1
  have hd0 : d 0 = a := by simp [d]
  have hd1 : d 1 = b := by simp [d]
  have hd2 : d 2 = c := by simp [d]
  have hprod_sum : (∑ x ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)) ×ˢ Finset.range (c + 1),
      f (x.1.1 • Finsupp.single 0 1 + x.1.2 • Finsupp.single 1 1 + x.2 • Finsupp.single 2 1,
        (a - x.1.1) • Finsupp.single 0 1 + (b - x.1.2) • Finsupp.single 1 1 + (c - x.2) • Finsupp.single 2 1)) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), ∑ k ∈ Finset.range (c + 1),
        f (i • Finsupp.single 0 1 + j • Finsupp.single 1 1 + k • Finsupp.single 2 1,
          (a - i) • Finsupp.single 0 1 + (b - j) • Finsupp.single 1 1 + (c - k) • Finsupp.single 2 1) := by
    rw [Finset.sum_product, Finset.sum_product]
  rw [← hprod_sum]
  refine Finset.sum_bij (fun p _ => ((p.1 0, p.1 1), p.1 2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = a := by simpa [hd0] using congr_fun (congr_arg DFunLike.coe hp) 0
    have h1 : p.1 1 + p.2 1 = b := by simpa [hd1] using congr_fun (congr_arg DFunLike.coe hp) 1
    have h2 : p.1 2 + p.2 2 = c := by simpa [hd2] using congr_fun (congr_arg DFunLike.coe hp) 2
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_antidiagonal] at hp₁ hp₂
    have h0 : p₁.1 0 = p₂.1 0 := congr_arg (fun x => x.1.1) h
    have h1 : p₁.1 1 = p₂.1 1 := congr_arg (fun x => x.1.2) h
    have h2 : p₁.1 2 = p₂.1 2 := congr_arg Prod.snd h
    have hp1_eq : p₁.1 = p₂.1 := by
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    apply Prod.ext
    · exact hp1_eq
    · have h3 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := hp₁.trans hp₂.symm
      rw [hp1_eq] at h3
      exact add_left_cancel h3
  · intro ⟨⟨i, j⟩, k⟩ hijk
    simp only [Finset.mem_product, Finset.mem_range] at hijk
    refine ⟨(i • Finsupp.single 0 1 + j • Finsupp.single 1 1 + k • Finsupp.single 2 1,
        (a - i) • Finsupp.single 0 1 + (b - j) • Finsupp.single 1 1 + (c - k) • Finsupp.single 2 1), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal]
      ext s
      fin_cases s <;> simp <;> omega
    · simp
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = a := by simpa [hd0] using congr_fun (congr_arg DFunLike.coe hp) 0
    have h1 : p.1 1 + p.2 1 = b := by simpa [hd1] using congr_fun (congr_arg DFunLike.coe hp) 1
    have h2 : p.1 2 + p.2 2 = c := by simpa [hd2] using congr_fun (congr_arg DFunLike.coe hp) 2
    have hp1 : p.1 = p.1 0 • Finsupp.single 0 1 + p.1 1 • Finsupp.single 1 1 + p.1 2 • Finsupp.single 2 1 := by
      ext s; fin_cases s <;> simp
    have hp2 : p.2 = (a - p.1 0) • Finsupp.single 0 1 + (b - p.1 1) • Finsupp.single 1 1 +
        (c - p.1 2) • Finsupp.single 2 1 := by
      ext s; fin_cases s <;> simp <;> omega
    conv_lhs => rw [← Prod.eta p, hp1, hp2]

lemma sumNat_commRingSOf {A : Type} [CommRing A] (n : ℕ) (f : ℕ → A) :
    sumNat (commRingSOf A) n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : sumNat (commRingSOf A) (n + 1) f = sumNat (commRingSOf A) n f + f n := rfl
    rw [h1, ih, Finset.sum_range_succ]

lemma toPS3_mulFPS3 {A : Type} [CommRing A] (f g : FPS3 (commRingSOf A)) :
    toPS3 (mulFPS3 (commRingSOf A) f g) = toPS3 f * toPS3 g := by
  ext d
  have hd : d = d 0 • Finsupp.single 0 1 + d 1 • Finsupp.single 1 1 + d 2 • Finsupp.single 2 1 := by
    ext s; fin_cases s <;> simp
  conv_rhs => rw [hd, MvPowerSeries.coeff_mul, fin3_antidiagonal]
  simp only [MvPowerSeries.coeff_apply, toPS3, mulFPS3, sumNat_commRingSOf]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  simp

lemma toPS3_oneFPS3 {A : Type} [CommRing A] :
    toPS3 (oneFPS3 (commRingSOf A)) = (1 : MvPowerSeries (Fin 3) A) := by
  ext d
  rw [MvPowerSeries.coeff_one]
  by_cases h : d = 0
  · subst h; simp [MvPowerSeries.coeff_apply, toPS3, oneFPS3, commRingSOf]
  · have hne : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
      by_contra h'
      push Not at h'
      apply h
      ext s
      fin_cases s <;> simp [h'.1, h'.2.1, h'.2.2]
    rcases hne with h0 | h0 | h0 <;> simp [MvPowerSeries.coeff_apply, toPS3, oneFPS3, commRingSOf, h, h0]

lemma toPS3_powFPS3_one {A : Type} [CommRing A] (f : FPS3 (commRingSOf A)) :
    powFPS3 (commRingSOf A) f 1 = f := by
  apply toPS3_inj
  change toPS3 (mulFPS3 (commRingSOf A) (oneFPS3 (commRingSOf A)) f) = toPS3 f
  rw [toPS3_mulFPS3, toPS3_oneFPS3, one_mul]

lemma mulFPS3_one_left {A : Type} [CommRing A] (f : FPS3 (commRingSOf A)) :
    mulFPS3 (commRingSOf A) (oneFPS3 (commRingSOf A)) f = f := by
  apply toPS3_inj
  rw [toPS3_mulFPS3, toPS3_oneFPS3, one_mul]

lemma mulFPS3_one_right {A : Type} [CommRing A] (f : FPS3 (commRingSOf A)) :
    mulFPS3 (commRingSOf A) f (oneFPS3 (commRingSOf A)) = f := by
  apply toPS3_inj
  rw [toPS3_mulFPS3, toPS3_oneFPS3, mul_one]

lemma toPS3_powFPS3_two {A : Type} [CommRing A] (f : FPS3 (commRingSOf A)) :
    toPS3 (powFPS3 (commRingSOf A) f 2) = toPS3 f * toPS3 f := by
  change toPS3 (mulFPS3 (commRingSOf A) (powFPS3 (commRingSOf A) f 1) f) = _
  rw [toPS3_mulFPS3, toPS3_powFPS3_one]

lemma powFPS3_ge_zero_of_const_zero {A : Type} [CommRing A] (f : FPS3 (commRingSOf A))
    (hf0 : f 0 0 0 = 0) :
    ∀ k a b c, a + b + c < k → powFPS3 (commRingSOf A) f k a b c = 0 := by
  intro k
  induction k with
  | zero => intro a b c h; omega
  | succ k ih =>
    intro a b c h
    change mulFPS3 (commRingSOf A) (powFPS3 (commRingSOf A) f k) f a b c = 0
    simp only [mulFPS3, sumNat_commRingSOf]
    change ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), ∑ l ∈ Finset.range (c + 1),
      powFPS3 (commRingSOf A) f k i j l * f (a - i) (b - j) (c - l) = 0
    apply Finset.sum_eq_zero; intro i hi
    apply Finset.sum_eq_zero; intro j hj
    apply Finset.sum_eq_zero; intro l hl
    rw [Finset.mem_range] at hi hj hl
    by_cases h1 : i + j + l < k
    · rw [ih i j l h1, zero_mul]
    · have h2 : a - i = 0 ∧ b - j = 0 ∧ c - l = 0 := by omega
      rw [h2.1, h2.2.1, h2.2.2, hf0, mul_zero]

lemma mulFPS3_pow_lt_zero {A : Type} [CommRing A] (g h : FPS3 (commRingSOf A))
    (hg0 : g 0 0 0 = 0) (hh0 : h 0 0 0 = 0) (i j a b c : ℕ) (hlt : a + b + c < i + j) :
    mulFPS3 (commRingSOf A) (powFPS3 (commRingSOf A) g i) (powFPS3 (commRingSOf A) h j) a b c = 0 := by
  simp only [mulFPS3, sumNat_commRingSOf]
  change ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1), ∑ z ∈ Finset.range (c + 1),
    powFPS3 (commRingSOf A) g i x y z * powFPS3 (commRingSOf A) h j (a - x) (b - y) (c - z) = 0
  apply Finset.sum_eq_zero; intro x hx
  apply Finset.sum_eq_zero; intro y hy
  apply Finset.sum_eq_zero; intro z hz
  rw [Finset.mem_range] at hx hy hz
  by_cases hx_lt : x + y + z < i
  · rw [powFPS3_ge_zero_of_const_zero g hg0 i x y z hx_lt, zero_mul]
  · have hy_lt : (a - x) + (b - y) + (c - z) < j := by omega
    rw [powFPS3_ge_zero_of_const_zero h hh0 j (a - x) (b - y) (c - z) hy_lt, mul_zero]

def addFGL (A : Type) [CommRing A] : FormalGroupLaw (commRingSOf A) where
  F := fun i j => if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then 1 else 0
  unit_right := fun i => by
    by_cases hi : i = 1 <;> simp [hi, commRingSOf]
  unit_left := fun j => by
    by_cases hj : j = 1 <;> simp [hj, commRingSOf]
  comm := fun i j => by
    by_cases h : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)
    · rw [if_pos h, if_pos (by tauto)]
    · rw [if_neg h, if_neg (by tauto)]
  assoc := by
    let R := commRingSOf A
    have heval : ∀ g h : FPS3 R, g 0 0 0 = 0 → h 0 0 0 = 0 →
        eval2In3 R (fun i j => if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then (1 : A) else 0) g h =
          fun a b c => g a b c + h a b c := by
      intro g h hg0 hh0
      funext a b c
      simp only [eval2In3, R, sumNat_commRingSOf]
      change (∑ i ∈ Finset.range (a + b + c + 1), ∑ j ∈ Finset.range (a + b + c + 1 - i),
          (if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then (1 : A) else 0) *
            mulFPS3 R (powFPS3 R g i) (powFPS3 R h j) a b c) = g a b c + h a b c
      by_cases habc : a + b + c = 0
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        have hc : c = 0 := by omega
        subst ha hb hc
        simp [hg0, hh0]
      · have hpos : 1 ≤ a + b + c := Nat.one_le_iff_ne_zero.mpr habc
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < a + b + c + 1)]
        have hi0 : (∑ j ∈ Finset.range (a + b + c + 1 - 0),
            (if (0 = 1 ∧ j = 0) ∨ (0 = 0 ∧ j = 1) then (1 : A) else 0) *
              mulFPS3 R (powFPS3 R g 0) (powFPS3 R h j) a b c) = h a b c := by
          rw [Finset.sum_eq_single 1]
          · rw [if_pos (by decide), one_mul]
            change mulFPS3 R (oneFPS3 R) (powFPS3 R h 1) a b c = h a b c
            rw [toPS3_powFPS3_one, mulFPS3_one_left]
          · intro j _ hne; simp [hne]
          · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
        have hi1 : (∑ i ∈ Finset.Ico 1 (a + b + c + 1), ∑ j ∈ Finset.range (a + b + c + 1 - i),
            (if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then (1 : A) else 0) *
              mulFPS3 R (powFPS3 R g i) (powFPS3 R h j) a b c) = g a b c := by
          rw [Finset.sum_eq_single 1]
          · rw [Finset.sum_eq_single 0]
            · rw [if_pos (by decide), one_mul]
              change mulFPS3 R (powFPS3 R g 1) (oneFPS3 R) a b c = g a b c
              rw [toPS3_powFPS3_one, mulFPS3_one_right]
            · intro j _ hne; simp [hne]
            · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
          · intro i hi hne
            apply Finset.sum_eq_zero; intro j _
            rw [Finset.mem_Ico] at hi
            simp [show i ≠ 1 by omega, show i ≠ 0 by omega]
          · intro h1; exfalso; exact h1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
        rw [hi0, hi1, add_comm]
    have hx0 : varX3 R 0 0 0 = 0 := by simp [varX3, R, commRingSOf]
    have hy0 : varY3 R 0 0 0 = 0 := by simp [varY3, R, commRingSOf]
    have hz0 : varZ3 R 0 0 0 = 0 := by simp [varZ3, R, commRingSOf]
    have hxy0 : eval2In3 R (fun i j => if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then (1 : A) else 0) (varX3 R) (varY3 R) 0 0 0 = 0 := by
      rw [heval _ _ hx0 hy0]; dsimp only; rw [hx0, hy0, add_zero]
    have hyz0 : eval2In3 R (fun i j => if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then (1 : A) else 0) (varY3 R) (varZ3 R) 0 0 0 = 0 := by
      rw [heval _ _ hy0 hz0]; dsimp only; rw [hy0, hz0, add_zero]
    rw [heval _ _ hxy0 hz0, heval _ _ hx0 hyz0, heval _ _ hx0 hy0, heval _ _ hy0 hz0]
    funext a b c
    exact add_assoc _ _ _

def mulFGL (A : Type) [CommRing A] : FormalGroupLaw (commRingSOf A) where
  F := fun i j => if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) then 1 else 0
  unit_right := fun i => by
    by_cases hi : i = 1 <;> simp [hi, commRingSOf]
  unit_left := fun j => by
    by_cases hj : j = 1 <;> simp [hj, commRingSOf]
  comm := fun i j => by
    by_cases h : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1)
    · rw [if_pos h, if_pos (by tauto)]
    · rw [if_neg h, if_neg (by tauto)]
  assoc := by
    let R := commRingSOf A
    let Fmul : FPS2 R := fun i j => if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) then 1 else 0
    have heval : ∀ g h : FPS3 R, g 0 0 0 = 0 → h 0 0 0 = 0 →
        eval2In3 R Fmul g h = fun a b c => g a b c + h a b c + mulFPS3 R g h a b c := by
      intro g h hg0 hh0
      funext a b c
      simp only [eval2In3, R, sumNat_commRingSOf, Fmul]
      change (∑ i ∈ Finset.range (a + b + c + 1), ∑ j ∈ Finset.range (a + b + c + 1 - i),
          (if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) then (1 : A) else 0) *
            mulFPS3 R (powFPS3 R g i) (powFPS3 R h j) a b c) =
          g a b c + h a b c + mulFPS3 R g h a b c
      by_cases habc0 : a + b + c = 0
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        have hc : c = 0 := by omega
        subst ha hb hc
        have hm0 : mulFPS3 R g h 0 0 0 = 0 := by simp [mulFPS3, R, sumNat_commRingSOf, hh0, commRingSOf]
        simp [hg0, hh0, hm0]
      · by_cases habc1 : a + b + c = 1
        · have hm0 : mulFPS3 R g h a b c = 0 := by
            have := mulFPS3_pow_lt_zero g h hg0 hh0 1 1 a b c (by omega)
            simpa [toPS3_powFPS3_one] using this
          rw [hm0, add_zero, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < a + b + c + 1)]
          have hi0 : (∑ j ∈ Finset.range (a + b + c + 1 - 0),
              (if (0 = 1 ∧ j = 0) ∨ (0 = 0 ∧ j = 1) ∨ (0 = 1 ∧ j = 1) then (1 : A) else 0) *
                mulFPS3 R (powFPS3 R g 0) (powFPS3 R h j) a b c) = h a b c := by
            rw [Finset.sum_eq_single 1]
            · rw [if_pos (by decide), one_mul]
              change mulFPS3 R (oneFPS3 R) (powFPS3 R h 1) a b c = h a b c
              rw [toPS3_powFPS3_one, mulFPS3_one_left]
            · intro j _ hne; simp [hne]
            · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
          have hi1 : (∑ i ∈ Finset.Ico 1 (a + b + c + 1), ∑ j ∈ Finset.range (a + b + c + 1 - i),
              (if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) then (1 : A) else 0) *
                mulFPS3 R (powFPS3 R g i) (powFPS3 R h j) a b c) = g a b c := by
            rw [Finset.sum_eq_single 1]
            · rw [Finset.sum_eq_single 0]
              · rw [if_pos (by decide), one_mul]
                change mulFPS3 R (powFPS3 R g 1) (oneFPS3 R) a b c = g a b c
                rw [toPS3_powFPS3_one, mulFPS3_one_right]
              · intro j hj hne
                rw [Finset.mem_range] at hj
                exfalso; omega
              · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
            · intro i hi hne
              rw [Finset.mem_Ico] at hi
              exfalso; omega
            · intro h1; exfalso; exact h1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
          rw [hi0, hi1, add_comm]
        · have hge2 : 2 ≤ a + b + c := by omega
          rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < a + b + c + 1)]
          have hi0 : (∑ j ∈ Finset.range (a + b + c + 1 - 0),
              (if (0 = 1 ∧ j = 0) ∨ (0 = 0 ∧ j = 1) ∨ (0 = 1 ∧ j = 1) then (1 : A) else 0) *
                mulFPS3 R (powFPS3 R g 0) (powFPS3 R h j) a b c) = h a b c := by
            rw [Finset.sum_eq_single 1]
            · rw [if_pos (by decide), one_mul]
              change mulFPS3 R (oneFPS3 R) (powFPS3 R h 1) a b c = h a b c
              rw [toPS3_powFPS3_one, mulFPS3_one_left]
            · intro j _ hne; simp [hne]
            · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))
          have hi1 : (∑ i ∈ Finset.Ico 1 (a + b + c + 1), ∑ j ∈ Finset.range (a + b + c + 1 - i),
              (if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) then (1 : A) else 0) *
                mulFPS3 R (powFPS3 R g i) (powFPS3 R h j) a b c) = g a b c + mulFPS3 R g h a b c := by
            rw [Finset.sum_eq_single 1]
            · rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < a + b + c + 1 - 1)]
              have hj0 : (if (1 = 1 ∧ 0 = 0) ∨ (1 = 0 ∧ 0 = 1) ∨ (1 = 1 ∧ 0 = 1) then (1 : A) else 0) *
                  mulFPS3 R (powFPS3 R g 1) (powFPS3 R h 0) a b c = g a b c := by
                rw [if_pos (by decide), one_mul]
                change mulFPS3 R (powFPS3 R g 1) (oneFPS3 R) a b c = g a b c
                rw [toPS3_powFPS3_one, mulFPS3_one_right]
              have hj1 : (∑ j ∈ Finset.Ico 1 (a + b + c + 1 - 1),
                  (if (1 = 1 ∧ j = 0) ∨ (1 = 0 ∧ j = 1) ∨ (1 = 1 ∧ j = 1) then (1 : A) else 0) *
                    mulFPS3 R (powFPS3 R g 1) (powFPS3 R h j) a b c) = mulFPS3 R g h a b c := by
                rw [Finset.sum_eq_single 1]
                · rw [if_pos (by decide), one_mul, toPS3_powFPS3_one, toPS3_powFPS3_one]
                · intro j hj hne
                  rw [Finset.mem_Ico] at hj
                  simp [show j ≠ 0 by omega, hne]
                · intro h1; exfalso; exact h1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
              rw [hj0, hj1]
            · intro i hi hne
              apply Finset.sum_eq_zero; intro j _
              rw [Finset.mem_Ico] at hi
              simp [show i ≠ 1 by omega, show i ≠ 0 by omega]
            · intro h1; exfalso; exact h1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
          rw [hi0, hi1]
          ring
    have hx0 : varX3 R 0 0 0 = 0 := by simp [varX3, R, commRingSOf]
    have hy0 : varY3 R 0 0 0 = 0 := by simp [varY3, R, commRingSOf]
    have hz0 : varZ3 R 0 0 0 = 0 := by simp [varZ3, R, commRingSOf]
    have hm_xy0 : mulFPS3 R (varX3 R) (varY3 R) 0 0 0 = 0 := by
      simp [mulFPS3, R, sumNat_commRingSOf, hy0, commRingSOf]
    have hm_yz0 : mulFPS3 R (varY3 R) (varZ3 R) 0 0 0 = 0 := by
      simp [mulFPS3, R, sumNat_commRingSOf, hz0, commRingSOf]
    have hxy0 : eval2In3 R Fmul (varX3 R) (varY3 R) 0 0 0 = 0 := by
      rw [heval _ _ hx0 hy0]; dsimp only; rw [hx0, hy0, hm_xy0, add_zero, add_zero]
    have hyz0 : eval2In3 R Fmul (varY3 R) (varZ3 R) 0 0 0 = 0 := by
      rw [heval _ _ hy0 hz0]; dsimp only; rw [hy0, hz0, hm_yz0, add_zero, add_zero]
    rw [heval _ _ hxy0 hz0, heval _ _ hx0 hyz0, heval _ _ hx0 hy0, heval _ _ hy0 hz0]
    let xy : FPS3 R := fun a b c => varX3 R a b c + varY3 R a b c + mulFPS3 R (varX3 R) (varY3 R) a b c
    let yz : FPS3 R := fun a b c => varY3 R a b c + varZ3 R a b c + mulFPS3 R (varY3 R) (varZ3 R) a b c
    have hxy_ps : toPS3 xy = toPS3 (varX3 R) + toPS3 (varY3 R) + toPS3 (varX3 R) * toPS3 (varY3 R) := by
      rw [← toPS3_mulFPS3]; ext d; rfl
    have hyz_ps : toPS3 yz = toPS3 (varY3 R) + toPS3 (varZ3 R) + toPS3 (varY3 R) * toPS3 (varZ3 R) := by
      rw [← toPS3_mulFPS3]; ext d; rfl
    have h1_ps : toPS3 (fun a b c => xy a b c + varZ3 R a b c + mulFPS3 R xy (varZ3 R) a b c) =
        toPS3 xy + toPS3 (varZ3 R) + toPS3 xy * toPS3 (varZ3 R) := by
      rw [← toPS3_mulFPS3]; ext d; rfl
    have h2_ps : toPS3 (fun a b c => varX3 R a b c + yz a b c + mulFPS3 R (varX3 R) yz a b c) =
        toPS3 (varX3 R) + toPS3 yz + toPS3 (varX3 R) * toPS3 yz := by
      rw [← toPS3_mulFPS3]; ext d; rfl
    apply toPS3_inj
    change toPS3 (fun a b c => xy a b c + varZ3 R a b c + mulFPS3 R xy (varZ3 R) a b c) =
      toPS3 (fun a b c => varX3 R a b c + yz a b c + mulFPS3 R (varX3 R) yz a b c)
    rw [h1_ps, h2_ps, hxy_ps, hyz_ps]
    ring

lemma hasseKM_eq_zero_of_invDiffUnit_one {R : CommRingS} (G : FormalGroupLaw R)
    (hG : invDiffUnit G = oneFPS R) (k : ℕ) (hk : 2 ≤ k) :
    iterDeriv G k (varT R) = zeroFPS R := by
  let _ := commRingOfS R
  have heta : toPS R (invDiffUnit G) = 1 := by
    rw [hG, toPS_one]
  have h1 : iterDeriv G 1 (varT R) = oneFPS R := by
    ext n
    have h := congr_arg (PowerSeries.coeff n) (show toPS R (iterDeriv G 1 (varT R)) = toPS R (oneFPS R) by
      change toPS R (mulFPS R (invDiffUnit G) (derivFPS R (varT R))) = toPS R (oneFPS R)
      rw [toPS_mulFPS, toPS_derivFPS, toPS_varT, PowerSeries.derivative_X, mul_one, heta, toPS_one])
    simpa only [toPS, PowerSeries.coeff_mk] using h
  have h2 : iterDeriv G 2 (varT R) = zeroFPS R := by
    change invDeriv G (iterDeriv G 1 (varT R)) = zeroFPS R
    rw [h1]
    ext n
    have h := congr_arg (PowerSeries.coeff n) (show toPS R (invDeriv G (oneFPS R)) = toPS R (zeroFPS R) by
      change toPS R (mulFPS R (invDiffUnit G) (derivFPS R (oneFPS R))) = toPS R (zeroFPS R)
      rw [toPS_mulFPS, toPS_derivFPS, toPS_one, PowerSeries.derivative_one, mul_zero, toPS_zero])
    simpa only [toPS, PowerSeries.coeff_mk] using h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => exact h2
  | succ m ih =>
    change invDeriv G (iterDeriv G (m + 2) (varT R)) = zeroFPS R
    rw [ih (by omega)]
    ext n
    have h := congr_arg (PowerSeries.coeff n) (show toPS R (invDeriv G (zeroFPS R)) = toPS R (zeroFPS R) by
      change toPS R (mulFPS R (invDiffUnit G) (derivFPS R (zeroFPS R))) = toPS R (zeroFPS R)
      rw [toPS_mulFPS, toPS_derivFPS, toPS_zero, map_zero, mul_zero])
    simpa only [toPS, PowerSeries.coeff_mk] using h

lemma hasseKM_eq_one_of_invDiffUnit_one_add_X {R : CommRingS} (G : FormalGroupLaw R)
    (hG : invDiffUnit G = fun n => if n = 0 ∨ n = 1 then R.one else R.zero)
    (k : ℕ) (hk : 1 ≤ k) :
    iterDeriv G k (varT R) 0 = R.one := by
  let _ := commRingOfS R
  have heta : toPS R (invDiffUnit G) = 1 + PowerSeries.X := by
    rw [hG]
    ext m
    rw [toPS, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    have h1 : R.one = (1 : R.E) := rfl
    have h0 : R.zero = (0 : R.E) := rfl
    by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1
    · omega
    · subst hm0; simp [h1]
    · subst hm1; simp [h1]
    · simp [hm0, hm1, h0]
  have hpow : ∀ j ≥ 1, toPS R (iterDeriv G j (varT R)) = 1 + PowerSeries.X := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    induction m with
    | zero =>
      change toPS R (invDeriv G (varT R)) = 1 + PowerSeries.X
      change toPS R (mulFPS R (invDiffUnit G) (derivFPS R (varT R))) = _
      rw [toPS_mulFPS, toPS_derivFPS, toPS_varT, PowerSeries.derivative_X, mul_one, heta]
    | succ m ih =>
      change toPS R (invDeriv G (iterDeriv G (m + 1) (varT R))) = 1 + PowerSeries.X
      change toPS R (mulFPS R (invDiffUnit G) (derivFPS R _)) = _
      rw [toPS_mulFPS, toPS_derivFPS, ih (by omega), heta, map_add, PowerSeries.derivative_one,
        PowerSeries.derivative_X, zero_add, mul_one]
  have hc := congr_arg (PowerSeries.coeff 0) (hpow k hk)
  rw [toPS, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
    if_pos rfl, if_neg (by decide), add_zero] at hc
  exact hc

lemma examples_conj (p : ℕ) (hp : NatPrime p) :
    ∃ (R : CommRingS) (Gord Gss : FormalGroupLaw R),
      natCastR R p = R.zero ∧
      R.one ≠ R.zero ∧
      hasseVerschiebung Gord p = R.one ∧
      hasseKM Gord p = R.one ∧
      hasseVerschiebung Gss p = R.zero ∧
      hasseKM Gss p = R.zero := by
  have hp' := natPrime_to_nat_prime hp
  have : Fact p.Prime := ⟨hp'⟩
  let R := commRingSOf (ZMod p)
  let Gord := mulFGL (ZMod p)
  let Gss := addFGL (ZMod p)
  have hpR : natCastR R p = R.zero := by
    have hnat : ∀ n : ℕ, natCastR R n = (n : ZMod p) := by
      intro n
      induction n with
      | zero =>
        change (0 : ZMod p) = ((0 : ℕ) : ZMod p)
        exact (Nat.cast_zero).symm
      | succ n ih =>
        change natCastR R n + (1 : ZMod p) = ((n + 1 : ℕ) : ZMod p)
        rw [ih, Nat.cast_add, Nat.cast_one]
    change natCastR R p = (0 : ZMod p)
    rw [hnat]
    exact ZMod.natCast_self p
  have h10 : R.one ≠ R.zero := one_ne_zero
  have hkm_ss : hasseKM Gss p = R.zero := by
    have hGss : invDiffUnit Gss = oneFPS R := by
      funext m
      change (if (m = 1 ∧ 1 = 0) ∨ (m = 0 ∧ 1 = 1) then R.one else R.zero) =
        if m = 0 then R.one else R.zero
      by_cases hm : m = 0 <;> simp [hm]
    change iterDeriv Gss p (varT R) 0 = R.zero
    rw [hasseKM_eq_zero_of_invDiffUnit_one Gss hGss p hp'.two_le]
    rfl
  have hkm_ord : hasseKM Gord p = R.one := by
    have hGord : invDiffUnit Gord = fun n => if n = 0 ∨ n = 1 then R.one else R.zero := by
      funext m
      change (if (m = 1 ∧ 1 = 0) ∨ (m = 0 ∧ 1 = 1) ∨ (m = 1 ∧ 1 = 1) then R.one else R.zero) =
        if m = 0 ∨ m = 1 then R.one else R.zero
      by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;> simp [hm0, hm1]
    exact hasseKM_eq_one_of_invDiffUnit_one_add_X Gord hGord p hp'.one_lt.le
  refine ⟨R, Gord, Gss, hpR, h10, ?_, hkm_ord, ?_, hkm_ss⟩
  · rw [part_c Gord hp' hpR, hkm_ord]
  · rw [part_c Gss hp' hpR, hkm_ss]

end Examples

end

end OMA.P_mo_236276

theorem OMA.solution : type_of% @OMA.S_mo_236276.main := by
  refine ⟨?_, OMA.P_mo_236276.examples_conj⟩
  intro p hp R hpR G
  have hp' := OMA.P_mo_236276.natPrime_to_nat_prime hp
  refine ⟨OMA.P_mo_236276.part_a G hp' hpR,
    (OMA.P_mo_236276.part_b G hp' hpR).1,
    OMA.P_mo_236276.part_c G hp' hpR,
    OMA.P_mo_236276.part_d G hp' hpR⟩

