import OMAStatements.S_mo_277662
import Mathlib

lemma OMA.S277662_prod {f g : ℕ → ℝ} {s t : ℝ} (hf : HasSum f s) (hg : HasSum g t)
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) :
    HasSum (fun x : ℕ × ℕ => f x.1 * g x.2) (s * t) :=
  hf.mul hg (summable_mul_of_summable_norm
    (hf.summable.congr fun n => (Real.norm_of_nonneg (hf0 n)).symm)
    (hg.summable.congr fun n => (Real.norm_of_nonneg (hg0 n)).symm))

lemma OMA.S277662_diag (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (i : ℕ) :
    ((q ^ i * p) ^ 2) * Real.log ((q ^ i * p) ^ 2) =
      p ^ 2 * (2 * Real.log p) * (q ^ 2) ^ i + p ^ 2 * (2 * Real.log q) * ((i : ℝ) * (q ^ 2) ^ i) := by
  have h1 : Real.log ((q ^ i * p) ^ 2) = 2 * Real.log p + 2 * i * Real.log q := by
    rw [Real.log_pow, Real.log_mul (pow_ne_zero _ hq.ne') hp.ne', Real.log_pow]
    push_cast
    ring
  rw [h1]
  ring

lemma OMA.S277662_off (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (x : ℕ × ℕ) :
    2 * (q ^ x.1 * p) * (q ^ (x.1 + x.2 + 1) * p) *
        Real.log (2 * (q ^ x.1 * p) * (q ^ (x.1 + x.2 + 1) * p)) =
      2 * p ^ 2 * q * (Real.log 2 + 2 * Real.log p + Real.log q) * ((q ^ 2) ^ x.1 * q ^ x.2)
      + 2 * p ^ 2 * q * (2 * Real.log q) * (((x.1 : ℝ) * (q ^ 2) ^ x.1) * q ^ x.2)
      + 2 * p ^ 2 * q * Real.log q * ((q ^ 2) ^ x.1 * ((x.2 : ℝ) * q ^ x.2)) := by
  have ha : q ^ x.1 * p ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne') hp.ne'
  have hb : q ^ (x.1 + x.2 + 1) * p ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne') hp.ne'
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have h1 : Real.log (2 * (q ^ x.1 * p) * (q ^ (x.1 + x.2 + 1) * p)) =
      Real.log 2 + 2 * Real.log p + (2 * x.1 + x.2 + 1) * Real.log q := by
    rw [Real.log_mul (mul_ne_zero h2 ha) hb, Real.log_mul h2 ha,
      Real.log_mul (pow_ne_zero _ hq.ne') hp.ne', Real.log_mul (pow_ne_zero _ hq.ne') hp.ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [h1]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
  intro p hp hp1
  have hq : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hr0 : 0 ≤ (1 - p) ^ 2 := by positivity
  have hr1 : (1 - p) ^ 2 < 1 := by nlinarith
  have hrn : ‖(1 - p) ^ 2‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hqn : ‖1 - p‖ < 1 := by rw [Real.norm_of_nonneg hq.le]; exact hq1
  have G1 := hasSum_geometric_of_lt_one hr0 hr1
  have G2 := hasSum_geometric_of_lt_one hq.le hq1
  have H1 := hasSum_coe_mul_geometric_of_norm_lt_one hrn
  have H2 := hasSum_coe_mul_geometric_of_norm_lt_one hqn
  have p0 : ∀ n : ℕ, 0 ≤ ((1 - p) ^ 2) ^ n := fun n => by positivity
  have q0 : ∀ n : ℕ, 0 ≤ (1 - p) ^ n := fun n => pow_nonneg hq.le n
  have p1 : ∀ n : ℕ, 0 ≤ (n : ℝ) * ((1 - p) ^ 2) ^ n := fun n => by positivity
  have q1 : ∀ n : ℕ, 0 ≤ (n : ℝ) * (1 - p) ^ n := fun n => mul_nonneg (Nat.cast_nonneg n) (q0 n)
  have HD : HasSum (fun i => OMA.S_mo_277662.Pdiag p i * Real.log (OMA.S_mo_277662.Pdiag p i))
      (p ^ 2 * (2 * Real.log p) * (1 - (1 - p) ^ 2)⁻¹ +
        p ^ 2 * (2 * Real.log (1 - p)) * ((1 - p) ^ 2 / (1 - (1 - p) ^ 2) ^ 2)) := by
    have := (G1.mul_left (p ^ 2 * (2 * Real.log p))).add (H1.mul_left (p ^ 2 * (2 * Real.log (1 - p))))
    have e := funext fun i => OMA.S277662_diag p (1 - p) hp hq i
    unfold OMA.S_mo_277662.Pdiag
    rw [e]
    exact this
  have K1 := OMA.S277662_prod G1 G2 p0 q0
  have K2 := OMA.S277662_prod H1 G2 p1 q0
  have K3 := OMA.S277662_prod G1 H2 p0 q1
  have HO : HasSum (fun x => OMA.S_mo_277662.Poff p x * Real.log (OMA.S_mo_277662.Poff p x))
      (2 * p ^ 2 * (1 - p) * (Real.log 2 + 2 * Real.log p + Real.log (1 - p)) *
          ((1 - (1 - p) ^ 2)⁻¹ * (1 - (1 - p))⁻¹)
        + 2 * p ^ 2 * (1 - p) * (2 * Real.log (1 - p)) *
          ((1 - p) ^ 2 / (1 - (1 - p) ^ 2) ^ 2 * (1 - (1 - p))⁻¹)
        + 2 * p ^ 2 * (1 - p) * Real.log (1 - p) *
          ((1 - (1 - p) ^ 2)⁻¹ * ((1 - p) / (1 - (1 - p)) ^ 2))) := by
    have := ((K1.mul_left (2 * p ^ 2 * (1 - p) * (Real.log 2 + 2 * Real.log p + Real.log (1 - p)))).add
      (K2.mul_left (2 * p ^ 2 * (1 - p) * (2 * Real.log (1 - p))))).add
      (K3.mul_left (2 * p ^ 2 * (1 - p) * Real.log (1 - p)))
    have e := funext fun x => OMA.S277662_off p (1 - p) hp hq x
    unfold OMA.S_mo_277662.Poff
    rw [e]
    exact this
  unfold OMA.S_mo_277662.entropy2
  rw [HD.tsum_eq, HO.tsum_eq]
  have e1 : 1 - (1 - p) = p := by ring
  have e2 : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  have h2p : 2 - p ≠ 0 := by intro h; linarith
  rw [e1, e2]
  field_simp
  ring
