import OMAStatements.S_mo_467738
import Mathlib

theorem M467738 (h h' : ℝ → ℝ) (a b m : ℝ) (hab : a < b) (hd : ∀ z, HasDerivAt h (h' z) z)
    (hm : ∀ z ∈ Set.Icc a b, m ≤ |h' z|) : m * (b - a) ≤ |h b - h a| := by
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope h h' hab
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have := hm c (Set.Ioo_subset_Icc_self hc)
  rw [hc', abs_div, abs_of_pos (sub_pos.2 hab), le_div_iff₀ (sub_pos.2 hab)] at this
  exact this

theorem V467738 (F : ℝ × ℝ → ℝ) (D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (hF : ∀ p, HasFDerivAt F (D p) p)
    (x v : ℝ → ℝ) (T ε : ℝ) (hT : 0 ≤ T) (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (v t) t)
    (hε : ∀ t ∈ Set.Icc 0 T, |D (x t, t) (v t, 1)| ≤ ε) :
    |F (x T, T) - F (x 0, 0)| ≤ ε * T := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => F (x t, t)) (C := ε)
    (f' := fun t => D (x t, t) (v t, 1))
    (fun t ht => (((hF (x t, t)).comp_hasDerivAt (f := fun s => (x s, s)) t ((hx t ht).prodMk (hasDerivAt_id' t)))).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hε t (Set.Ico_subset_Icc_self ht)) T ⟨hT, le_rfl⟩
  simpa [Real.norm_eq_abs] using this

theorem OMA.solution : type_of% @OMA.S_mo_467738.main := by
  intro F D hF x v y w T ε m hT hε hm hx hy hrx hry hslope
  have h1 := V467738 F D hF x v T 0 hT hx (fun t ht => by
    have := hrx t ht; simp only [OMA.S_mo_467738.residualDefect] at this; rw [this]; simp)
  have h2 := V467738 F D hF y w T ε hT hy (fun t ht => hry t ht)
  have hd : ∀ z, HasDerivAt (fun z => F (z, T)) (D (z, T) (1, 0)) z := fun z =>
    (hF (z, T)).comp_hasDerivAt (f := fun s => (s, T)) z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z T))
  have h3 : m * |y T - x T| ≤ |F (y T, T) - F (x T, T)| := by
    rcases lt_trichotomy (x T) (y T) with h | h | h
    · rw [abs_of_pos (sub_pos.2 h)]
      exact M467738 _ _ _ _ m h hd fun z hz => hslope z (by rw [Set.uIcc_of_le h.le]; exact hz)
    · rw [h]; simp
    · rw [abs_sub_comm (y T), abs_sub_comm (F (y T, T)), abs_of_pos (sub_pos.2 h)]
      exact M467738 _ _ _ _ m h hd fun z hz => hslope z (by rw [Set.uIcc_of_ge h.le]; exact hz)
  have h4 : |F (y T, T) - F (x T, T)| ≤ |F (y T, T) - F (y 0, 0)| + |F (y 0, 0) - F (x 0, 0)| + |F (x T, T) - F (x 0, 0)| := by
    have := abs_sub_le (F (y T, T)) (F (y 0, 0)) (F (x T, T))
    have := abs_sub_le (F (y 0, 0)) (F (x 0, 0)) (F (x T, T))
    rw [abs_sub_comm (F (x 0, 0)) (F (x T, T))] at this
    linarith
  linarith
