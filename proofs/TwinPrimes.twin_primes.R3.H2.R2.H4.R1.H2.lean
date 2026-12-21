import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R2_H4_R1

/-
Proof of the marking step proposed by @mattdax in the parent reduction.
Every mark t on p has a unique row m = (p+2)/t. The pair (m,t) recovers
p even if several different shifts contribute to the same row.
-/

open Finset Filter ArithmeticFunction
open scoped Classical

namespace OMA.P_TwinPrimes_twin_primes_R3_H2_R2_H4_R1_H2

/-- The logarithmic weights recover the entire squarefree shift. -/
theorem log_factor_sum {n : ℕ} (hs : Squarefree n) :
    ∑ t ∈ n.primeFactors, Real.log t = Real.log n := by
  have h : ∀ t ∈ n.primeFactors, (t : ℝ) ≠ 0 := fun t ht =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors ht).ne_zero
  rw [← Real.log_prod h, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]

/-- Transfer the marks to any collection of rows covering the image. -/
theorem mark_sum {E M : Finset ℕ} {T : ℕ → Finset ℕ}
    (sf : ∀ p ∈ E, Squarefree (p+2))
    (cover : ∀ p ∈ E, ∀ t ∈ (p+2).primeFactors,
      (p+2)/t ∈ M ∧ t ∈ T ((p+2)/t))
    (pos : ∀ m ∈ M, ∀ t ∈ T m, 1 ≤ t) :
    (∑ p ∈ E, Real.log (↑(p+2 : ℕ) : ℝ)) ≤ ∑ m ∈ M, ∑ t ∈ T m, Real.log t := by
  let A := E.sigma (fun p => (p+2).primeFactors)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun a => ⟨(a.1+2)/a.2, a.2⟩
  let g : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun b => ⟨b.1*b.2-2, b.2⟩
  let w : (Σ _ : ℕ, ℕ) → ℝ := fun b => Real.log b.2
  have inv : ∀ a ∈ A, g (f a) = a := by
    rintro ⟨p,t⟩ ha
    have ht : t ∈ (p+2).primeFactors := (mem_sigma.mp ha).2
    dsimp only [g,f]
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors ht), Nat.add_sub_cancel]
  have inj : Set.InjOn f ↑A := by
    intro a ha b hb he
    exact (inv a ha).symm.trans ((congrArg g he).trans (inv b hb))
  have sub : A.image f ⊆ M.sigma T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact mem_sigma.mpr (cover a.1 (mem_sigma.mp ha).1 a.2 (mem_sigma.mp ha).2)
  calc
    _ = ∑ a ∈ A, w a := by
      rw [sum_sigma]
      exact sum_congr rfl fun p hp => (log_factor_sum (sf p hp)).symm
    _ = ∑ b ∈ A.image f, w b := by rw [sum_image inj]
    _ ≤ ∑ b ∈ M.sigma T, w b := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro b hb _
      apply Real.log_nonneg
      exact_mod_cast pos b.1 (mem_sigma.mp hb).1 b.2 (mem_sigma.mp hb).2
    _ = _ := sum_sigma M T w

/-- Convert the strict seventh-power condition to the floor used by the rows. -/
theorem floor_lt_factor {x q : ℕ} (hx : 1 ≤ x) (hq : 0 < q) (h : x < q^7) :
    ⌊Real.exp ((1/7:ℝ)*Real.log x)⌋₊ < q := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hl := Real.log_lt_log hx' (show (x:ℝ) < (q:ℝ)^7 by exact_mod_cast h)
  rw [Real.log_pow] at hl
  norm_num at hl
  apply (Nat.floor_lt (Real.exp_pos _).le).mpr
  calc
    _ < Real.exp (Real.log q) := Real.exp_lt_exp.mpr (by linarith)
    _ = _ := Real.exp_log hq'

/-- Removing a prime leaves a nontrivial multiplier with at most two factors.
Both the marked prime and the least factor of the multiplier exceed z. -/
theorem row_mem {x p t z : ℕ} (lower : x < p) (upper : p+2 ≤ 2*x) (hp : p.Prime)
    (rough : z < (p+2).minFac)
    (hc : 2 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ 3)
    (ht : t ∈ (p+2).primeFactors) :
    let m := (p+2)/t
    m ∈ (Ioc 1 (2*x)).filter (fun m =>
      z < m.minFac ∧ m*z ≤ 2*x ∧ cardFactors m ≤ 2) ∧
    t ∈ ((Ioc (x/m) (2*x/m)).filter Nat.Prime).filter (fun t => (m*t-2).Prime) := by
  let m := (p+2)/t
  have pt := Nat.prime_of_mem_primeFactors ht
  have dt := Nat.dvd_of_mem_primeFactors ht
  have mul : m*t = p+2 := Nat.div_mul_cancel dt
  have dm : m ∣ p+2 := ⟨t, mul.symm⟩
  have mp : 0 < m := Nat.pos_of_dvd_of_pos dm (by omega)
  have cc : cardFactors (p+2) = cardFactors m + 1 := by
    rw [← mul, cardFactors_mul mp.ne' pt.ne_zero, cardFactors_apply_prime pt]
  have m1 : 1 < m := cardFactors_pos_iff_one_lt.mp (by omega)
  have roughm := rough.trans_le (Nat.minFac_le_of_dvd
    (Nat.minFac_prime (ne_of_gt m1)).two_le ((Nat.minFac_dvd m).trans dm))
  have rought := rough.trans_le (Nat.minFac_le_of_dvd pt.two_le dt)
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨m1, (Nat.le_of_dvd (by omega) dm).trans upper⟩,
    roughm, (Nat.mul_le_mul_left m rought.le).trans (mul.le.trans upper), show cardFactors m ≤ 2 by omega⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, pt⟩, ?_⟩⟩
  · apply (Nat.div_lt_iff_lt_mul mp).mpr
    rw [mul_comm, mul]
    omega
  · apply (Nat.le_div_iff_mul_le mp).mpr
    rw [mul_comm, mul]
    exact upper
  · change (m*t-2).Prime
    rwa [mul, Nat.add_sub_cancel]

end OMA.P_TwinPrimes_twin_primes_R3_H2_R2_H4_R1_H2

open OMA.P_TwinPrimes_twin_primes_R3_H2_R2_H4_R1_H2

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R2_H4_R1.H2 := by
  filter_upwards [eventually_ge_atTop 1] with x hx
  intro P E z M B
  let T (m : ℕ) := ((Ioc (x/m) (2*x/m)).filter Nat.Prime).filter (fun t => (m*t-2).Prime)
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have cover : ∀ p ∈ E, ∀ t ∈ (p+2).primeFactors, (p+2)/t ∈ M ∧ t ∈ T ((p+2)/t) := by
    intro p h t ht
    obtain ⟨hP, hc⟩ := mem_filter.mp h
    obtain ⟨hI, upper, hp, _, power⟩ := mem_filter.mp hP
    have hq := Nat.minFac_prime (show p+2 ≠ 1 by omega)
    exact row_mem (mem_Ioc.mp hI).1 upper hp (floor_lt_factor hx hq.pos power) hc ht
  have sf : ∀ p ∈ E, Squarefree (p+2) := fun _ h =>
    (mem_filter.mp (mem_filter.mp h).1).2.2.2.1
  have pos : ∀ m ∈ M, ∀ t ∈ T m, 1 ≤ t := fun _ _ _ ht =>
    (mem_filter.mp (mem_filter.mp ht).1).2.pos
  have count : E.card * Real.log x ≤ ∑ p ∈ E, Real.log (↑(p+2 : ℕ) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p h => Real.log_le_log (by linarith) ?_
    have lt := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    exact_mod_cast (by omega : x ≤ p + 2)
  change E.card * Real.log x ^ 2 ≤ ∑ m ∈ M, (∑ t ∈ T m, Real.log t) * Real.log x
  rw [sq, ← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (count.trans (mark_sum sf cover pos)) (Real.log_nonneg hx')

