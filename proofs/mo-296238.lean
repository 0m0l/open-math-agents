import OMAStatements.S_mo_296238
import Mathlib

namespace Orbifold

private lemma deficit (L : List ℕ) (h : ∀ n ∈ L, 2 ≤ n) :
    (L.length : ℚ) / 2 ≤ (L.map fun n : ℕ => (1 : ℚ) - (n : ℚ)⁻¹).sum := by
  induction L with
  | nil => simp
  | cons n L ih =>
    have hn : (2 : ℚ) ≤ n := by exact_mod_cast h n (by simp)
    have hi := ih fun m hm => h m (by simp [hm])
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 2) hn]

private lemma increment {L : ℝ} (hL : 0 < L) (u v : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc 0 L, HasDerivAt u (v x) x) :
    ∃ c ∈ Set.Ioo 0 L, v c * L = u L - u 0 := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope u v hL
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Set.Ioo_subset_Icc_self hx))
  rw [sub_zero] at he
  exact ⟨c, hc, (eq_div_iff hL.ne').mp he⟩

end Orbifold

open Orbifold

theorem OMA.solution : type_of% @OMA.S_mo_296238.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    dsimp
    have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have hi : 0 < (n : ℚ)⁻¹ := by positivity
    refine ⟨by linarith, ?_⟩
    rintro ⟨N, hN, he⟩
    rcases hN.eq_or_lt with rfl | h
    · norm_num at he
      linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 2) hn']
    · have hN' : (2 : ℚ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt h
      rw [div_eq_mul_inv] at he
      linarith [inv_anti₀ (by norm_num : (0 : ℚ) < 2) hN']
  · intro p q hp hq
    dsimp
    have hp' : (0 : ℚ) < p := by positivity
    have hq' : (0 : ℚ) < q := by positivity
    refine ⟨by linarith [inv_pos.mpr hp', inv_pos.mpr hq'], ?_, ?_⟩
    · rintro ⟨N, hN, dp, dq, he⟩
      have ap : (p : ℚ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN dp
      have aq : (q : ℚ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN dq
      rw [div_eq_mul_inv] at he
      have heq : (p : ℚ)⁻¹ = (q : ℚ)⁻¹ := by
        linarith [inv_anti₀ hp' ap, inv_anti₀ hq' aq]
      exact_mod_cast inv_injective heq
    · rintro rfl
      exact ⟨p, by omega, dvd_refl _, dvd_refl _, by ring⟩
  · intro g L hL h
    have hd := deficit L hL
    constructor
    · by_contra hg
      have hg' : (1 : ℚ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
      linarith [show (0 : ℚ) ≤ L.length by positivity]
    · have hl : (L.length : ℚ) < 4 := by linarith [show (0 : ℚ) ≤ g by positivity]
      have : L.length < 4 := by exact_mod_cast hl
      omega
  · intro L K p q f v a hL hp hq h f0 fL pos v0 vL
    have ip : 0 < (p : ℝ)⁻¹ := by positivity
    have iq : 0 < (q : ℝ)⁻¹ := by positivity
    constructor
    · obtain ⟨c, hc, he⟩ := increment hL v a (fun x hx => (h x hx).2.1)
      rw [v0, vL] at he
      have ha : a c < 0 := by
        by_contra! hn
        linarith [mul_nonneg hn hL.le]
      exact pos_of_mul_pos_left
        (show 0 < K * f c by linarith [(h c (Set.Ioo_subset_Icc_self hc)).2.2])
        (pos c hc).le
    · let E := fun x => v x ^ 2 + K * f x ^ 2
      have dE : ∀ x ∈ Set.Icc 0 L, HasDerivAt E 0 x := by
        intro x hx
        obtain ⟨hf, hv, ha⟩ := h x hx
        unfold E
        apply ((hv.pow 2).add ((hf.pow 2).const_mul K)).congr_deriv
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        linear_combination 2 * v x * ha
      obtain ⟨c, _, he⟩ := increment hL E (fun _ => 0) dE
      simp only [E, v0, vL, f0, fL, neg_sq, zero_mul] at he
      have heq : (p : ℝ)⁻¹ = (q : ℝ)⁻¹ := by
        nlinarith [sq_nonneg ((p : ℝ)⁻¹ - (q : ℝ)⁻¹)]
      exact_mod_cast inv_injective heq
  · intro K p hK hp
    let s := Real.sqrt K
    have hs : 0 < s := Real.sqrt_pos.2 hK
    have hs2 : s ^ 2 = K := Real.sq_sqrt hK.le
    have hend : s * (Real.pi / s) = Real.pi := by field_simp
    refine ⟨Real.pi / s, fun x => Real.sin (s * x) / s * (p : ℝ)⁻¹,
      fun x => Real.cos (s * x) * (p : ℝ)⁻¹,
      fun x => -Real.sin (s * x) * s * (p : ℝ)⁻¹,
      by positivity, ?_, by simp, by simp [hend], ?_, by simp, by simp [hend]⟩
    · intro x _
      have d : HasDerivAt (fun y => s * y) s x := by
        simpa using (hasDerivAt_id' x).const_mul s
      refine ⟨?_, ?_, ?_⟩
      · apply ((d.sin.div_const s).mul_const (p : ℝ)⁻¹).congr_deriv
        field_simp
      · exact d.cos.mul_const _
      · rw [← hs2]
        field_simp
        <;> ring
    · intro x hx
      have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hx.1)
        ((mul_lt_mul_of_pos_left hx.2 hs).trans_eq hend)
      exact mul_pos (div_pos hsin hs) (by positivity)
