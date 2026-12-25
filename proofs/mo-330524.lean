import OMAStatements.S_mo_330524
import Mathlib

open OMA.S_mo_330524

theorem OMA.solution : type_of% @OMA.S_mo_330524.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Legendre transform from type-1 S(q₀, q₁) to type-2 V(q₀, p₁)
    intro S q₀ q₁ p₁ s1 s2 h1 _ hp1
    refine ⟨?_, ?_⟩
    · have h := h1.fun_neg.const_add (q₁ * p₁)
      simpa [sub_eq_add_neg] using h
    · have h := ((hasDerivAt_id' p₁).const_mul q₁).sub_const (S q₀ q₁)
      simpa using h
  · -- (2) Discrete action stationarity at interior vertex q_{j+1}
    intro S N q j d1 d2 hd2 hd1
    have hidx_ne : j.castSucc.castSucc ≠ j.succ.castSucc := by
      intro h; have := congr_arg Fin.val h; simp at this
    have hidx_ne2 : j.succ.succ ≠ j.succ.castSucc := by
      intro h; have := congr_arg Fin.val h; simp at this
    have hterm : ∀ k : Fin (N + 1),
        HasDerivAt (fun t : ℝ => S (Function.update q j.succ.castSucc t k.castSucc)
            (Function.update q j.succ.castSucc t k.succ))
          (if k = j.castSucc then d2 else if k = j.succ then d1 else 0)
          (q j.succ.castSucc) := fun k => by
      by_cases hk1 : k = j.castSucc
      · subst hk1
        rw [if_pos rfl]
        have hfn : (fun t : ℝ => S (Function.update q j.succ.castSucc t j.castSucc.castSucc)
            (Function.update q j.succ.castSucc t j.castSucc.succ)) =
            fun t : ℝ => S (q j.castSucc.castSucc) t := funext fun t => by
          rw [Function.update_of_ne hidx_ne, show j.castSucc.succ = j.succ.castSucc by ext; simp,
            Function.update_self]
        rw [hfn]; exact hd2
      · by_cases hk2 : k = j.succ
        · subst hk2
          rw [if_neg hk1, if_pos rfl]
          have hfn : (fun t : ℝ => S (Function.update q j.succ.castSucc t j.succ.castSucc)
              (Function.update q j.succ.castSucc t j.succ.succ)) =
              fun t : ℝ => S t (q j.succ.succ) := funext fun t => by
            rw [Function.update_self, Function.update_of_ne hidx_ne2]
          rw [hfn]; exact hd1
        · rw [if_neg hk1, if_neg hk2]
          have hne1 : k.castSucc ≠ j.succ.castSucc := fun h => hk2 (by ext; have := congr_arg Fin.val h; simp [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega)
          have hne2 : k.succ ≠ j.succ.castSucc := fun h => hk1 (by ext; have := congr_arg Fin.val h; simp [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega)
          have hfn : (fun t : ℝ => S (Function.update q j.succ.castSucc t k.castSucc)
              (Function.update q j.succ.castSucc t k.succ)) =
              fun _ : ℝ => S (q k.castSucc) (q k.succ) := funext fun t => by
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          rw [hfn]; exact hasDerivAt_const _ _
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k
    have hne_j : j.castSucc ≠ j.succ := by intro h; have := congr_arg Fin.val h; simp at this
    have hsum_val : (∑ k : Fin (N + 1), if k = j.castSucc then d2 else if k = j.succ then d1 else 0) =
        d2 + d1 := by
      rw [show (∑ k : Fin (N + 1), if k = j.castSucc then d2 else if k = j.succ then d1 else 0) =
          (∑ k : Fin (N + 1), if k = j.castSucc then d2 else 0) +
          (∑ k : Fin (N + 1), if k = j.succ then d1 else 0) by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : k = j.castSucc
        · subst h1; simp [hne_j]
        · by_cases h2 : k = j.succ
          · subst h2; simp [hne_j.symm]
          · simp [h1, h2]]
      simp
    unfold discAction
    exact ⟨hsum_val ▸ hsum, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · -- (3) Exact symplecticity det J = 1
    intro s11 s12 s22 hs12
    unfold genJac
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hs12]
    ring
  · -- (4) Concrete free-particle generating function S(q₀, q₁) = (q₁ - q₀)² / (2 h)
    intro h q₀ p₀ hh
    dsimp only
    have h2h : 2 * h ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold freeGen
      have hin : HasDerivAt (fun x : ℝ => q₀ + h * p₀ - x) (-1) q₀ := by
        simpa using (hasDerivAt_id' q₀).const_sub (q₀ + h * p₀)
      have hd := (hin.fun_pow 2).div_const (2 * h)
      have hv : (2 : ℕ) * (q₀ + h * p₀ - q₀) ^ (2 - 1) * (-1) / (2 * h) = -p₀ := by
        norm_num; field_simp [hh.ne']
      rwa [hv] at hd
    · unfold freeGen
      have hin : HasDerivAt (fun y : ℝ => y - q₀) 1 (q₀ + h * p₀) := by
        simpa using (hasDerivAt_id' (q₀ + h * p₀)).sub_const q₀
      have hd := (hin.fun_pow 2).div_const (2 * h)
      have hv : (2 : ℕ) * (q₀ + h * p₀ - q₀) ^ (2 - 1) * 1 / (2 * h) = p₀ := by
        norm_num; field_simp [hh.ne']
      rwa [hv] at hd
    · unfold freeGen; field_simp [hh.ne']; ring
    · unfold genJac; rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hh.ne']; ring
