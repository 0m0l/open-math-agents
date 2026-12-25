import OMAStatements.S_mo_119585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119585.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Logarithmic derivative of product of integer powers
    intro k f c s₀ hdiff hne
    induction k with
    | zero => simp
    | succ m ih =>
      have hprev := ih (fun i ↦ f i.castSucc) (fun i ↦ c i.castSucc)
        (fun i ↦ hdiff i.castSucc) (fun i ↦ hne i.castSucc)
      set P : ℝ → ℝ := fun s ↦ ∏ i : Fin m, f i.castSucc s ^ c i.castSucc
      set Q : ℝ → ℝ := fun s ↦ f (Fin.last m) s ^ c (Fin.last m)
      have hP_eq : (fun s ↦ ∏ i : Fin (m + 1), f i s ^ c i) = fun s ↦ P s * Q s := by
        funext s; exact Fin.prod_univ_castSucc _
      have hP_diff : DifferentiableAt ℝ P s₀ := by
        refine DifferentiableAt.fun_finsetProd fun i _ ↦ ?_
        exact (hdiff i.castSucc).zpow (Or.inl (hne i.castSucc))
      have hQ_diff : DifferentiableAt ℝ Q s₀ :=
        (hdiff (Fin.last m)).zpow (Or.inl (hne (Fin.last m)))
      have hP_ne : P s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
        zpow_ne_zero _ (hne i.castSucc)
      have hQ_ne : Q s₀ ≠ 0 := zpow_ne_zero _ (hne (Fin.last m))
      have hQ_log : deriv Q s₀ / Q s₀ =
          (c (Fin.last m) : ℝ) * (deriv (f (Fin.last m)) s₀ / f (Fin.last m) s₀) := by
        have hhd := (hasDerivAt_zpow (c (Fin.last m)) (f (Fin.last m) s₀)
          (Or.inl (hne (Fin.last m)))).comp s₀ (hdiff (Fin.last m)).hasDerivAt
        rw [show deriv Q s₀ = (c (Fin.last m) : ℝ) * f (Fin.last m) s₀ ^ (c (Fin.last m) - 1) *
            deriv (f (Fin.last m)) s₀ from hhd.deriv]
        dsimp only [Q]
        have hbase : f (Fin.last m) s₀ ≠ 0 := hne (Fin.last m)
        have hz : f (Fin.last m) s₀ ^ c (Fin.last m) =
            f (Fin.last m) s₀ ^ (c (Fin.last m) - 1) * f (Fin.last m) s₀ := by
          rw [← zpow_add_one₀ hbase]; congr 1; ring
        rw [hz]
        have hpne : f (Fin.last m) s₀ ^ (c (Fin.last m) - 1) ≠ 0 := zpow_ne_zero _ hbase
        field_simp [hpne, hbase]
      rw [hP_eq, show (∏ i : Fin (m + 1), f i s₀ ^ c i) = P s₀ * Q s₀ from
          Fin.prod_univ_castSucc _,
        deriv_fun_mul hP_diff hQ_diff, Fin.sum_univ_castSucc, ← hprev, ← hQ_log]
      change (deriv P s₀ * Q s₀ + P s₀ * deriv Q s₀) / (P s₀ * Q s₀) =
          deriv P s₀ / P s₀ + deriv Q s₀ / Q s₀
      field_simp [hP_ne, hQ_ne]
  · -- 2. Odd character sum vanishes: sum χ(u) = 0
    intro n _ χ hmul hneg
    have hbij : ∑ u : ZMod n, χ (-u) = ∑ u : ZMod n, χ u :=
      Equiv.sum_comp (Equiv.neg (ZMod n)) χ
    have hpull : ∑ u : ZMod n, χ (-u) = -∑ u : ZMod n, χ u := by
      calc ∑ u : ZMod n, χ (-u)
          = ∑ u : ZMod n, χ ((-1 : ZMod n) * u) := Finset.sum_congr rfl fun u _ ↦ by simp
        _ = ∑ u : ZMod n, χ (-1) * χ u := Finset.sum_congr rfl fun u _ ↦ hmul _ _
        _ = ∑ u : ZMod n, -χ u := Finset.sum_congr rfl fun u _ ↦ by rw [hneg]; ring
        _ = -∑ u : ZMod n, χ u := Finset.sum_neg_distrib _
    have h2 : (2 : ℂ) * ∑ u : ZMod n, χ u = 0 := by linear_combination hbij.symm.trans hpull
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · -- 3. Odd character B_{1,χ} rewrite
    intro n hn χ hodd
    have hsum0 : ∑ u ∈ Finset.Ico 1 n, χ u = 0 := by
      have hrefl : ∑ u ∈ Finset.Ico 1 n, χ (n - u) = ∑ u ∈ Finset.Ico 1 n, χ u := by
        refine Finset.sum_bij (fun u _ ↦ n - u) ?_ ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
        · intro u1 hu1 u2 hu2 heq; simp only [Finset.mem_Ico] at hu1 hu2; omega
        · intro v hv; simp only [Finset.mem_Ico] at hv ⊢
          exact ⟨n - v, ⟨by omega, by omega⟩, by omega⟩
        · intro u _; rfl
      have hneg : ∑ u ∈ Finset.Ico 1 n, χ (n - u) = -∑ u ∈ Finset.Ico 1 n, χ u := by
        calc ∑ u ∈ Finset.Ico 1 n, χ (n - u)
            = ∑ u ∈ Finset.Ico 1 n, -χ u :=
              Finset.sum_congr rfl fun u hu ↦ hodd u (Finset.mem_Ico.mp hu).1 (Finset.mem_Ico.mp hu).2
          _ = -∑ u ∈ Finset.Ico 1 n, χ u := Finset.sum_neg_distrib _
      have h2 : (2 : ℂ) * ∑ u ∈ Finset.Ico 1 n, χ u = 0 := by
        linear_combination hrefl.symm.trans hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hrhs : -(1 / 2 : ℂ) * ∑ u ∈ Finset.Ico 1 n, χ u * (1 - 2 * ((u : ℂ) / (n : ℂ))) =
        -(1 / 2 : ℂ) * (∑ u ∈ Finset.Ico 1 n, χ u) +
        ∑ u ∈ Finset.Ico 1 n, χ u * ((u : ℂ) / (n : ℂ)) := by
      calc -(1 / 2 : ℂ) * ∑ u ∈ Finset.Ico 1 n, χ u * (1 - 2 * ((u : ℂ) / (n : ℂ)))
          = -(1 / 2 : ℂ) * ∑ u ∈ Finset.Ico 1 n, (χ u - 2 * (χ u * ((u : ℂ) / (n : ℂ)))) := by
            congr 1; exact Finset.sum_congr rfl fun u _ ↦ by ring
        _ = -(1 / 2 : ℂ) * ((∑ u ∈ Finset.Ico 1 n, χ u) -
            2 * ∑ u ∈ Finset.Ico 1 n, χ u * ((u : ℂ) / (n : ℂ))) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = -(1 / 2 : ℂ) * (∑ u ∈ Finset.Ico 1 n, χ u) +
            ∑ u ∈ Finset.Ico 1 n, χ u * ((u : ℂ) / (n : ℂ)) := by ring
    rw [hrhs, hsum0]; ring
  · -- 4. Even character B_{1,χ} = 0
    intro n hn χ heven
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hrefl : ∑ u ∈ Finset.Ico 1 n, χ u * ((u : ℂ) / (n : ℂ) - 1 / 2) =
        ∑ u ∈ Finset.Ico 1 n, χ (n - u) * (((n - u : ℕ) : ℂ) / (n : ℂ) - 1 / 2) := by
      refine Finset.sum_bij (fun u _ ↦ n - u) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
      · intro u1 hu1 u2 hu2 heq; simp only [Finset.mem_Ico] at hu1 hu2; omega
      · intro v hv; simp only [Finset.mem_Ico] at hv ⊢
        exact ⟨n - v, ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; have := Finset.mem_Ico.mp hu; rw [show n - (n - u) = u by omega]
    have hneg : ∑ u ∈ Finset.Ico 1 n, χ (n - u) * (((n - u : ℕ) : ℂ) / (n : ℂ) - 1 / 2) =
        -∑ u ∈ Finset.Ico 1 n, χ u * ((u : ℂ) / (n : ℂ) - 1 / 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu1 := (Finset.mem_Ico.mp hu).1
      have hu2 := (Finset.mem_Ico.mp hu).2
      rw [heven u hu1 hu2, Nat.cast_sub hu2.le]
      field_simp [hn_ne]; ring
    have h2 : (2 : ℂ) * ∑ u ∈ Finset.Ico 1 n, χ u * ((u : ℂ) / (n : ℂ) - 1 / 2) = 0 := by
      linear_combination hrefl.trans hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
