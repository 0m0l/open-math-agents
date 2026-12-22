import OMAStatements.S_mo_138866

/-! Proof idea (degeneracy of the minimum distance graph) from Jan Kyncl,
https://mathoverflow.net/a/138964 -/

namespace OMA.Aux

open Complex

lemma near (w w' : ℂ) (d : ℝ) (hd : 0 < d) (hw : ‖w‖ = d) (hw' : ‖w'‖ = d)
    (h : |arg w - arg w'| < Real.pi / 3) : ‖w - w'‖ < d := by
  have h1 := norm_mul_cos_arg w
  have h2 := norm_mul_sin_arg w
  have h3 := norm_mul_cos_arg w'
  have h4 := norm_mul_sin_arg w'
  rw [hw] at h1 h2
  rw [hw'] at h3 h4
  have hc : Real.cos (arg w - arg w') > 1 / 2 := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h
  rw [Real.cos_sub] at hc
  have hsq : ‖w - w'‖ ^ 2 < d ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    rw [← h1, ← h2, ← h3, ← h4]
    have := Real.sin_sq_add_cos_sq (arg w)
    have := Real.sin_sq_add_cos_sq (arg w')
    nlinarith [mul_pos hd hd]
  by_contra hh
  push Not at hh
  nlinarith [norm_nonneg (w - w')]

lemma key (S : Finset ℂ) (d : ℝ) (hd : 0 < d)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) (hne : S.Nonempty) :
    ∃ x ∈ S, (S.filter (fun y => dist x y = d)).card ≤ 3 := by
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun z => toLex (z.re, z.im)) hne
  refine ⟨x, hx, ?_⟩
  set N := S.filter (fun y => dist x y = d)
  let k : ℂ → ℤ := fun y => ⌈(arg (x - y) + Real.pi / 2) / (Real.pi / 3)⌉
  have hpi := Real.pi_pos
  have hmem : ∀ y ∈ N, k y ∈ Finset.Icc (1 : ℤ) 3 := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have hyx : y ≠ x := by
      rintro rfl; simp at hy; linarith [hy.2]
    have hle := hmax y hy.1
    rw [Prod.Lex.le_iff] at hle
    simp only [ofLex_toLex] at hle
    have hre0 : y.re ≤ x.re := by
      rcases hle with h | h
      · exact h.le
      · exact h.1.le
    have hre : 0 ≤ (x - y).re := by
      simp only [Complex.sub_re]; linarith
    have hlo : -(Real.pi / 2) < arg (x - y) := by
      rw [neg_pi_div_two_lt_arg_iff]
      rcases hle with h | ⟨h1, h2⟩
      · left; simp; linarith
      · right; simp; linarith
    have hhi : arg (x - y) ≤ Real.pi / 2 := by
      rw [arg_le_pi_div_two_iff]; left; exact hre
    rw [Finset.mem_Icc]
    constructor
    · have : (0 : ℤ) < k y := by
        simp only [k]
        rw [Int.lt_ceil]; push_cast
        apply div_pos <;> linarith
      omega
    · simp only [k]
      rw [Int.ceil_le]; push_cast
      rw [div_le_iff₀ (by linarith)]; linarith
  have hinj : Set.InjOn k N := by
    intro y hy y' hy' hk
    by_contra hne'
    simp only [N, Finset.coe_filter, Set.mem_ofPred_eq] at hy hy'
    have hdist := hS y hy.1 y' hy'.1 hne'
    have hw : ‖x - y‖ = d := by rw [← dist_eq_norm]; exact hy.2
    have hw' : ‖x - y'‖ = d := by rw [← dist_eq_norm]; exact hy'.2
    set a := (arg (x - y) + Real.pi / 2) / (Real.pi / 3)
    set a' := (arg (x - y') + Real.pi / 2) / (Real.pi / 3)
    have e1 := Int.le_ceil a
    have e2 := Int.ceil_lt_add_one a
    have e3 := Int.le_ceil a'
    have e4 := Int.ceil_lt_add_one a'
    have hk' : (⌈a⌉ : ℝ) = ⌈a'⌉ := by exact_mod_cast hk
    have hab : |a - a'| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hang : |arg (x - y) - arg (x - y')| < Real.pi / 3 := by
      have : arg (x - y) - arg (x - y') = (a - a') * (Real.pi / 3) := by
        simp only [a, a']; field_simp; ring
      rw [this, abs_mul, abs_of_pos (by linarith : (0:ℝ) < Real.pi / 3)]
      nlinarith
    have := near _ _ d hd hw hw' hang
    rw [show x - y - (x - y') = y' - y by ring, ← dist_eq_norm, dist_comm] at this
    linarith
  calc N.card ≤ (Finset.Icc (1 : ℤ) 3).card := Finset.card_le_card_of_injOn k hmem hinj
    _ = 3 := by simp

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_138866.main := by
  intro S d hd
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hS
  rcases S.eq_empty_or_nonempty with h | hne
  · exact ⟨fun _ => 0, by simp [h]⟩
  obtain ⟨x, hx, hcard⟩ := key S d hd hS hne
  obtain ⟨c, hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
    (fun a ha b hb hab => hS a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
  set U := (S.filter (fun y => dist x y = d)).image c
  have hU : U.card < 4 := lt_of_le_of_lt (Finset.card_image_le.trans hcard) (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ∉ U := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (Fin 4)) ⊆ U := fun k _ => h k
    have := Finset.card_le_card this
    simp at this; omega
  refine ⟨Function.update c x k, ?_⟩
  have side : ∀ y ∈ S, y ≠ x → k = c y → d < dist x y := by
    intro y hy hyx hkc
    have h1 := hS x hx y hy (Ne.symm hyx)
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; apply hk
      rw [hkc]
      exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hy, h1.symm⟩)
  intro a ha b hb hab hcab
  by_cases hax : a = x
  · subst hax
    simp [Function.update_of_ne (Ne.symm hab)] at hcab
    exact side b hb (Ne.symm hab) hcab
  by_cases hbx : b = x
  · subst hbx
    simp [Function.update_of_ne hab] at hcab
    rw [dist_comm]; exact side a ha hab hcab.symm
  simp [Function.update_of_ne hax, Function.update_of_ne hbx] at hcab
  exact hc a (Finset.mem_erase.mpr ⟨hax, ha⟩) b (Finset.mem_erase.mpr ⟨hbx, hb⟩) hab hcab
