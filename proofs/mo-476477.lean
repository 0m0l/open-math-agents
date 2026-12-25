import OMAStatements.S_mo_476477
import Mathlib

open OMA.S_mo_476477

theorem OMA.solution : type_of% @OMA.S_mo_476477.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Exact translation primitive on (R^2, λ = (x dy - y dx)/2)
    intro a b x y u v
    dsimp only
    have hfun : (fun t : ℝ => (a * (y + t * v) - b * (x + t * u)) / 2) =
        fun t : ℝ => (a * y - b * x) / 2 + t * ((a * v - b * u) / 2) := funext fun t => by ring
    rw [hfun]
    have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const ((a * v - b * u) / 2)).const_add ((a * y - b * x) / 2)
    rw [hd.deriv]; ring
  · -- (2) Exact symplectomorphism cocycle addition
    intro X f₁ f₂ lam₁ lam₂ h₁ h₂ h1 _ x
    rw [h1 (f₂ x)]
  · -- (3) Standard radial Weinstein-Liouville structure on R^{2n}
    intro n z u v
    dsimp only
    have hd_lam : ∀ a b : (Fin n → ℝ) × (Fin n → ℝ),
        HasDerivAt (fun t : ℝ => symp2n ((1 / 2 : ℝ) • (z.1 + t • a.1), (1 / 2 : ℝ) • (z.2 + t • a.2)) b)
          ((1 / 2 : ℝ) * symp2n a b) 0 := fun a b => by
      have hfn : (fun t : ℝ => symp2n ((1 / 2 : ℝ) • (z.1 + t • a.1), (1 / 2 : ℝ) • (z.2 + t • a.2)) b) =
          fun t : ℝ => (1 / 2 : ℝ) * symp2n z b + t * ((1 / 2 : ℝ) * symp2n a b) := funext fun t => by
        unfold symp2n
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring
      rw [hfn]
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const ((1 / 2 : ℝ) * symp2n a b)).const_add
        ((1 / 2 : ℝ) * symp2n z b)
    have hskew : symp2n v u = -symp2n u v := by
      unfold symp2n
      have h1 : (∑ i : Fin n, v.1 i * u.2 i) = ∑ i : Fin n, u.2 i * v.1 i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h2 : (∑ i : Fin n, v.2 i * u.1 i) = ∑ i : Fin n, u.1 i * v.2 i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      linarith
    have hdlam : deriv (fun t : ℝ => symp2n ((1 / 2 : ℝ) • (z.1 + t • u.1), (1 / 2 : ℝ) • (z.2 + t • u.2)) v) 0 -
        deriv (fun t : ℝ => symp2n ((1 / 2 : ℝ) • (z.1 + t • v.1), (1 / 2 : ℝ) • (z.2 + t • v.2)) u) 0 =
        symp2n u v := by
      rw [(hd_lam u v).deriv, (hd_lam v u).deriv, hskew]; ring
    have hgrad : HasDerivAt (fun t : ℝ => weinPhi (z.1 + t • ((1 / 2 : ℝ) • z.1), z.2 + t • ((1 / 2 : ℝ) • z.2)))
        (weinPhi z) 0 := by
      have hfn : (fun t : ℝ => weinPhi (z.1 + t • ((1 / 2 : ℝ) • z.1), z.2 + t • ((1 / 2 : ℝ) • z.2))) =
          fun t : ℝ => (1 + t / 2) ^ 2 * weinPhi z := funext fun t => by
        unfold weinPhi
        have hs1 : (∑ i : Fin n, (z.1 + t • ((1 / 2 : ℝ) • z.1)) i ^ 2) =
            (1 + t / 2) ^ 2 * ∑ i : Fin n, z.1 i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hs2 : (∑ i : Fin n, (z.2 + t • ((1 / 2 : ℝ) • z.2)) i ^ 2) =
            (1 + t / 2) ^ 2 * ∑ i : Fin n, z.2 i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hs1, hs2]; ring
      rw [hfn]
      have hlin : HasDerivAt (fun t : ℝ => 1 + t / 2) (1 / 2) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).div_const 2).const_add 1
      have hsq := (hlin.fun_pow 2).mul_const (weinPhi z)
      have hval : (2 : ℕ) * (1 + (0 : ℝ) / 2) ^ (2 - 1) * (1 / 2) * weinPhi z = weinPhi z := by
        norm_num
      rwa [hval] at hsq
    have hpos : z ≠ 0 → 0 < weinPhi z := fun hz => by
      unfold weinPhi
      have hnn1 : 0 ≤ ∑ i : Fin n, z.1 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ i : Fin n, z.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      by_cases h1 : ∃ i : Fin n, z.1 i ≠ 0
      · obtain ⟨i₀, hi₀⟩ := h1
        have hp1 : 0 < ∑ i : Fin n, z.1 i ^ 2 :=
          Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
        linarith
      · push Not at h1
        have h2 : ∃ i : Fin n, z.2 i ≠ 0 := by
          by_contra hc; push Not at hc; apply hz
          exact Prod.ext (funext h1) (funext hc)
        obtain ⟨i₀, hi₀⟩ := h2
        have hp2 : 0 < ∑ i : Fin n, z.2 i ^ 2 :=
          Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
        linarith
    exact ⟨rfl, hdlam, hgrad, hpos⟩
  · -- (4) Free mapping-cylinder ℤ-action with unique representative in 0 ≤ Re z < 2π
    intro X μ j k p
    have h0 : cylAct μ 0 p = p := by
      unfold cylAct; simp
    have hadd : cylAct μ (j + k) p = cylAct μ j (cylAct μ k p) := by
      unfold cylAct
      ext
      · simp [zpow_add, Equiv.Perm.mul_apply]
      · push_cast; ring
    have hfree : cylAct μ k p = p → k = 0 := fun hfix => by
      have h2 := congrArg (fun q : X × ℂ => q.2.re) hfix
      simp only [cylAct, Complex.sub_re, Complex.ofReal_re] at h2
      have h0r : 2 * Real.pi * (k : ℝ) = 0 := by linarith
      have hk0r : (k : ℝ) = 0 := (mul_eq_zero.mp h0r).resolve_left (by positivity)
      exact_mod_cast hk0r
    have hstrip : ∃! m : ℤ, 0 ≤ (cylAct μ m p).2.re ∧ (cylAct μ m p).2.re < 2 * Real.pi := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      let m : ℤ := ⌊p.2.re / (2 * Real.pi)⌋
      refine ⟨m, ?_, fun m' hm' => ?_⟩
      · simp only [cylAct, Complex.sub_re, Complex.ofReal_re]
        have hlo : (m : ℝ) ≤ p.2.re / (2 * Real.pi) := Int.floor_le _
        have hhi : p.2.re / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 : 2 * Real.pi * (m : ℝ) ≤ p.2.re := by
          have := (le_div_iff₀ h2pi).mp hlo; linarith
        have h2 : p.2.re < 2 * Real.pi * ((m : ℝ) + 1) := by
          have := (div_lt_iff₀ h2pi).mp hhi; linarith
        exact ⟨by linarith, by linarith⟩
      · simp only [cylAct, Complex.sub_re, Complex.ofReal_re] at hm'
        have hlo : (m' : ℝ) ≤ p.2.re / (2 * Real.pi) := by
          rw [le_div_iff₀ h2pi]; linarith [hm'.1]
        have hhi : p.2.re / (2 * Real.pi) < (m' : ℝ) + 1 := by
          rw [div_lt_iff₀ h2pi]; linarith [hm'.2]
        exact (Int.floor_eq_iff.mpr ⟨hlo, hhi⟩).symm
    exact ⟨h0, hadd, hfree, hstrip⟩
