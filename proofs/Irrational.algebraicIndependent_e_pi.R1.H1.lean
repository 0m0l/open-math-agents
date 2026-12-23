import OMAReductions.R_Irrational_algebraicIndependent_e_pi_R1
import Mathlib

/-! Suppose a nonzero `p ∈ ℚ[X₀, X₁]` vanishes at `(e, π)`. Multiply by the product `N` of the
denominators of its coefficients and divide by `X₀^a X₁^b`, where `a`, `b` are the least exponents
of `X₀`, `X₁` in the support: the integer coefficients `c i j = N * coeff (i + a, j + b)` (`i, j ≤ D`,
`D` the total degree) give `∑ c i j e^i π^j = N * p(e, π) / (e^a π^b) = 0`. A monomial attaining
`a` gives `c 0 j ≠ 0`, one attaining `b` gives `c i 0 ≠ 0`, and if `c i j = 0` whenever `i + j > 0`
the sum would equal `c 0 0 ≠ 0`. This contradicts the hypothesis. -/

namespace EPiR1H1

open MvPolynomial Finset

noncomputable def mono (u v : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 u + Finsupp.single 1 v

theorem mono0 (u v : ℕ) : mono u v 0 = u := by simp [mono]

theorem mono1 (u v : ℕ) : mono u v 1 = v := by simp [mono]

theorem mono_eta (s : Fin 2 →₀ ℕ) : mono (s 0) (s 1) = s := by
  ext i
  fin_cases i <;> simp [mono]

theorem scale (N : ℕ) (q : ℚ) (hq : q.den ∣ N) :
    (((q.num * ((N / q.den : ℕ) : ℤ)) : ℤ) : ℝ) = (N : ℝ) * (q : ℝ) := by
  obtain ⟨t, ht⟩ := hq
  have hd0 : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  rw [ht, Nat.mul_div_cancel_left t hd0]
  have hd : (q.den : ℝ) ≠ 0 := by positivity
  rw [Rat.cast_def]
  push_cast
  field_simp

end EPiR1H1

open EPiR1H1 MvPolynomial Finset in
theorem OMA.solution : OMA.R_Irrational_algebraicIndependent_e_pi_R1.H1 := by
  intro h
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  obtain ⟨d0, hd0⟩ := MvPolynomial.ne_zero_iff.mp hne
  have hS : p.support.Nonempty := ⟨d0, mem_support_iff.mpr hd0⟩
  obtain ⟨a, ha⟩ : ∃ a, a = p.support.inf' hS (fun s => s 0) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = p.support.inf' hS (fun s => s 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = p.support.sup (fun s => s 0 + s 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ s ∈ p.support, (p.coeff s).den := ⟨_, rfl⟩
  have hN0 : (N : ℝ) ≠ 0 := by
    rw [hN, Nat.cast_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun s _ => (p.coeff s).den_nz)
  have hdvd : ∀ s, (p.coeff s).den ∣ N := by
    intro s
    by_cases hs : s ∈ p.support
    · rw [hN]; exact Finset.dvd_prod_of_mem _ hs
    · have h0 : p.coeff s = 0 := not_not.mp ((mem_support_iff).not.mp hs)
      rw [h0]; simp
  have hcq : ∀ s, (((p.coeff s).num * ((N / (p.coeff s).den : ℕ) : ℤ) : ℤ) : ℝ) =
      (N : ℝ) * ((p.coeff s : ℚ) : ℝ) := fun s => scale N _ (hdvd s)
  have hle_a : ∀ s ∈ p.support, a ≤ s 0 := fun s hs => ha ▸ Finset.inf'_le _ hs
  have hle_b : ∀ s ∈ p.support, b ≤ s 1 := fun s hs => hb ▸ Finset.inf'_le _ hs
  have hle_D : ∀ s ∈ p.support, s 0 + s 1 ≤ D :=
    fun s hs => hD ▸ Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0 + s 1) hs
  let c : Fin (D + 1) → Fin (D + 1) → ℤ := fun i j =>
    (p.coeff (mono (i + a) (j + b))).num *
      ((N / (p.coeff (mono (i + a) (j + b))).den : ℕ) : ℤ)
  have hc : ∀ i j, (c i j : ℝ) = (N : ℝ) * ((p.coeff (mono (i + a) (j + b)) : ℚ) : ℝ) :=
    fun i j => hcq _
  -- the value of `p` at `(e, π)`
  have hev : (aeval ![Real.exp 1, Real.pi]) p =
      ∑ s ∈ p.support, ((p.coeff s : ℚ) : ℝ) * (Real.exp 1 ^ s 0 * Real.pi ^ s 1) := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [Fin.prod_univ_two, eq_ratCast]
  have hexp : ∀ n : ℕ, Real.exp (n : ℝ) = Real.exp 1 ^ n := fun n => by
    rw [← Real.exp_nat_mul, mul_one]
  set T := ∑ i : Fin (D + 1), ∑ j : Fin (D + 1),
    (c i j : ℝ) * Real.exp (i : ℝ) * Real.pi ^ (j : ℕ) with hT
  let F : (Fin 2 →₀ ℕ) → ℝ := fun s =>
    (N : ℝ) * ((p.coeff s : ℚ) : ℝ) * (Real.exp 1 ^ s 0 * Real.pi ^ s 1)
  have hprod : T * (Real.exp 1 ^ a * Real.pi ^ b) = (N : ℝ) * (aeval ![Real.exp 1, Real.pi]) p := by
    have e1 : T * (Real.exp 1 ^ a * Real.pi ^ b) =
        ∑ x : Fin (D + 1) × Fin (D + 1), F (mono (x.1 + a) (x.2 + b)) := by
      rw [hT, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [F, hc, hexp, mono0, mono1, pow_add]
      ring
    have hinj : ∀ x ∈ (Finset.univ : Finset (Fin (D + 1) × Fin (D + 1))),
        ∀ y ∈ (Finset.univ : Finset (Fin (D + 1) × Fin (D + 1))),
        mono (x.1 + a) (x.2 + b) = mono (y.1 + a) (y.2 + b) → x = y := by
      intro x _ y _ hxy
      have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) hxy
      have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) hxy
      simp only [mono0, mono1] at h0 h1
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [e1, ← Finset.sum_image (f := F) hinj, hev, Finset.mul_sum]
    symm
    calc ∑ s ∈ p.support, (N : ℝ) * (((p.coeff s : ℚ) : ℝ) * (Real.exp 1 ^ s 0 * Real.pi ^ s 1))
        = ∑ s ∈ p.support, F s := Finset.sum_congr rfl (fun s _ => by simp only [F]; ring)
      _ = _ := Finset.sum_subset ?_ ?_
    · intro s hs
      rw [Finset.mem_image]
      have h0 := hle_a s hs
      have h1 := hle_b s hs
      have h2 := hle_D s hs
      refine ⟨(⟨s 0 - a, by omega⟩, ⟨s 1 - b, by omega⟩), Finset.mem_univ _, ?_⟩
      simp only
      rw [Nat.sub_add_cancel h0, Nat.sub_add_cancel h1, mono_eta]
    · intro s _ hs
      have h0 : p.coeff s = 0 := not_not.mp ((mem_support_iff).not.mp hs)
      simp only [F, h0, Rat.cast_zero, mul_zero, zero_mul]
  have hT0 : T = 0 := by
    rw [hp, mul_zero] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right (by positivity)
  -- a monomial attaining `a`, and one attaining `b`
  have hcne : ∀ i j : Fin (D + 1), mono (i + a) (j + b) ∈ p.support → c i j ≠ 0 := by
    intro i j hm hz
    have := hc i j
    rw [hz, Int.cast_zero] at this
    have h0 := (mem_support_iff).mp hm
    have : ((p.coeff (mono (i + a) (j + b)) : ℚ) : ℝ) = 0 :=
      (mul_eq_zero.mp this.symm).resolve_left hN0
    exact h0 (by exact_mod_cast this)
  obtain ⟨sa, hsa, hsa'⟩ := Finset.exists_mem_eq_inf' hS (fun s => s 0)
  obtain ⟨sb, hsb, hsb'⟩ := Finset.exists_mem_eq_inf' hS (fun s => s 1)
  have hA : ∃ j : Fin (D + 1), c 0 j ≠ 0 := by
    have h1 := hle_b sa hsa
    have h2 := hle_D sa hsa
    refine ⟨⟨sa 1 - b, by omega⟩, hcne _ _ ?_⟩
    simp only [Fin.val_zero, zero_add]
    rw [Nat.sub_add_cancel h1, ha, hsa', mono_eta]
    exact hsa
  have hB : ∃ i : Fin (D + 1), c i 0 ≠ 0 := by
    have h1 := hle_a sb hsb
    have h2 := hle_D sb hsb
    refine ⟨⟨sb 0 - a, by omega⟩, hcne _ _ ?_⟩
    simp only [Fin.val_zero, zero_add]
    rw [Nat.sub_add_cancel h1, hb, hsb', mono_eta]
    exact hsb
  have hC : ∃ i j : Fin (D + 1), 0 < (i : ℕ) + (j : ℕ) ∧ c i j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨j0, hj0⟩ := hA
    have hj : j0 = 0 := by
      by_contra hj
      exact hj0 (hcon 0 j0 (by
        have : (j0 : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
        simp only [Fin.val_zero]; omega))
    rw [hj] at hj0
    have hT00 : T = (c 0 0 : ℝ) := by
      rw [hT, Fintype.sum_eq_single 0, Fintype.sum_eq_single 0]
      · simp
      · intro j hj
        have : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
        rw [hcon 0 j (by simp only [Fin.val_zero]; omega)]
        simp
      · intro i hi
        have : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [hcon i j (by omega)]
        simp
    rw [hT0] at hT00
    exact hj0 (by exact_mod_cast hT00.symm)
  exact h D c hA hB hC hT0
