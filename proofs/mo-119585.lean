import OMAStatements.S_mo_119585

open OMA.S_mo_119585
open Finset

private theorem reflect_sum (n : ℕ) (g : ℕ → ℂ) :
    ∑ u ∈ Ico 1 n, g (n - u) = ∑ u ∈ Ico 1 n, g u := by
  refine sum_bij (fun u _ => n - u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_Ico] at hu ⊢
    omega
  · intro a ha b hb hab
    simp only [mem_Ico] at ha hb
    omega
  · intro b hb
    simp only [mem_Ico] at hb
    refine ⟨n - b, ?_, ?_⟩
    · simp only [mem_Ico]
      omega
    · omega
  · intros
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_119585.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k f c s₀ hd hn
    let g (i : Fin k) (s : ℝ) := f i s ^ c i
    have hp := logDeriv_prod (s := (univ : Finset (Fin k))) (f := g) (x := s₀)
      (fun i _ => zpow_ne_zero _ (hn i))
      (fun i _ => (hd i).zpow (Or.inl (hn i)))
    calc
      _ = ∑ i : Fin k, logDeriv (g i) s₀ := by
        simpa only [logDeriv_apply, Finset.prod_apply, g] using hp
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        simpa only [logDeriv_apply, g] using logDeriv_fun_zpow (hd i) (c i)
  · intro n _ χ hm ho
    have h (u : ZMod n) : χ (-u) = -χ u := by
      rw [← neg_one_mul, hm, ho, neg_one_mul]
    have hs : ∑ u : ZMod n, χ (-u) = ∑ u : ZMod n, χ u := by
      exact Equiv.sum_comp (Equiv.neg (ZMod n)) χ
    simp only [h, sum_neg_distrib] at hs
    linear_combination -hs / 2
  · intro n hn χ hχ
    have hs := reflect_sum n χ
    have he : ∑ u ∈ Ico 1 n, χ (n - u) = ∑ u ∈ Ico 1 n, -χ u := by
      apply sum_congr rfl
      intro u hu
      exact hχ u (mem_Ico.mp hu).1 (mem_Ico.mp hu).2
    rw [he, sum_neg_distrib] at hs
    have hz : ∑ u ∈ Ico 1 n, χ u = 0 := by
      linear_combination -hs / 2
    rw [mul_sum]
    symm
    calc
      _ = ∑ u ∈ Ico 1 n,
          (χ u * ((u : ℂ) / (n : ℂ)) - (1 / 2 : ℂ) * χ u) := by
        apply sum_congr rfl
        intros
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
  · intro n hn χ hχ
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    let g (u : ℕ) := χ u * ((u : ℂ) / (n : ℂ) - 1 / 2)
    have hs := reflect_sum n g
    have he : ∑ u ∈ Ico 1 n, g (n - u) = ∑ u ∈ Ico 1 n, -g u := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨hu₁, hu₂⟩ := mem_Ico.mp hu
      dsimp [g]
      rw [hχ u hu₁ hu₂, Nat.cast_sub (Nat.le_of_lt hu₂)]
      field_simp
      <;> ring
    rw [he, sum_neg_distrib] at hs
    change ∑ u ∈ Ico 1 n, g u = 0
    linear_combination -hs / 2
