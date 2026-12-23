import OMAStatements.S_mo_386491
import Mathlib

open OMA.S_mo_386491

namespace OMA.P_mo_386491

lemma term_zero (K : ℂ → ℂ) (a u : ℂ) : term K a u 0 = 1 / u := by
  simp [term]

lemma term_succ (K : ℂ → ℂ) (a u : ℂ) (n : ℕ) :
    term K a u (n + 1) =
      term K a u n * (K (u + (n : ℂ) * a) / (u + ((n + 1 : ℕ) : ℂ) * a)) := by
  unfold term
  rw [Finset.prod_range_succ (fun j => K (u + (j : ℂ) * a)) n,
    Finset.prod_range_succ (fun j => u + (j : ℂ) * a) (n + 1)]
  exact mul_div_mul_comm _ _ _ _

lemma term_shift (K : ℂ → ℂ) (a u : ℂ) (n : ℕ) :
    term K a u (n + 1) = K u / u * term K a (u + a) n := by
  have h : ∀ k : ℕ, u + ((k + 1 : ℕ) : ℂ) * a = u + a + (k : ℂ) * a := by
    intro k; push_cast; ring
  unfold term
  rw [Finset.prod_range_succ' (fun j => K (u + (j : ℂ) * a)) n,
    Finset.prod_range_succ' (fun j => u + (j : ℂ) * a) (n + 1)]
  simp only [h, Nat.cast_zero, zero_mul, add_zero]
  ring

lemma cancel_aux (T k w d : ℂ) (hw : w ≠ 0) : T * (k * d) = T * (k / w) * (w * d) := by
  first
    | (field_simp; ring1)
    | field_simp

lemma feq_aux (u k S : ℂ) (hu : u ≠ 0) : u * (1 / u + k / u * S) - 1 = k * S := by
  first
    | (field_simp; ring1)
    | field_simp

lemma re_shift (a : ℝ) (u : ℂ) (n : ℕ) :
    (u + (n : ℂ) * (a : ℂ)).re = u.re + n * a := by
  simp

lemma term_bound (a : ℝ) (ha : 0 < a) (K : ℂ → ℂ) (M U : ℝ) (hM : 0 ≤ M) (hU : 0 < U)
    (hK : ∀ v : ℂ, U ≤ v.re → ‖K v‖ ≤ M) (u : ℂ) (hu : U ≤ u.re) (n : ℕ) :
    ‖term K (a : ℂ) u n‖ ≤ 1 / U * ((M / a) ^ n / (n.factorial : ℝ)) := by
  induction n with
  | zero =>
    rw [term_zero, norm_div, norm_one]
    have h1 : U ≤ ‖u‖ := le_trans hu (Complex.re_le_norm u)
    have h2 : (1 : ℝ) / ‖u‖ ≤ 1 / U := one_div_le_one_div_of_le hU h1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact h2
  | succ n ih =>
    rw [term_succ, norm_mul, norm_div]
    have hre1 : U ≤ (u + (n : ℂ) * (a : ℂ)).re := by
      rw [re_shift]
      have : 0 ≤ (n : ℝ) * a := by positivity
      linarith
    have hpos : 0 < ((n : ℝ) + 1) * a := by positivity
    have hre2 : ((n : ℝ) + 1) * a ≤ ‖u + ((n + 1 : ℕ) : ℂ) * (a : ℂ)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [re_shift]
      push_cast
      linarith
    have hK1 := hK _ hre1
    have step : ‖K (u + (n : ℂ) * (a : ℂ))‖ / ‖u + ((n + 1 : ℕ) : ℂ) * (a : ℂ)‖
        ≤ M / (((n : ℝ) + 1) * a) := by
      calc ‖K (u + (n : ℂ) * (a : ℂ))‖ / ‖u + ((n + 1 : ℕ) : ℂ) * (a : ℂ)‖
          ≤ M / ‖u + ((n + 1 : ℕ) : ℂ) * (a : ℂ)‖ := by gcongr
        _ ≤ M / (((n : ℝ) + 1) * a) := by gcongr
    calc ‖term K (a : ℂ) u n‖ *
          (‖K (u + (n : ℂ) * (a : ℂ))‖ / ‖u + ((n + 1 : ℕ) : ℂ) * (a : ℂ)‖)
        ≤ (1 / U * ((M / a) ^ n / (n.factorial : ℝ))) * (M / (((n : ℝ) + 1) * a)) :=
          mul_le_mul ih step (by positivity) (by positivity)
      _ = 1 / U * ((M / a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hf : (n.factorial : ℝ) ≠ 0 := by positivity
          have ha' : a ≠ 0 := ha.ne'
          have hU' : U ≠ 0 := hU.ne'
          rw [pow_succ, Nat.factorial_succ]
          push_cast
          first
            | (field_simp; ring1)
            | field_simp

end OMA.P_mo_386491

theorem OMA.solution : type_of% @OMA.S_mo_386491.main := by
  intro a ha K M U hM hU hK
  have hsumB : Summable (fun n : ℕ => 1 / U * ((M / a) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (M / a)).mul_left _
  have hsum : ∀ u : ℂ, U ≤ u.re → Summable (fun n => term K (a : ℂ) u n) := by
    intro u hu
    exact Summable.of_norm_bounded hsumB
      (fun n => OMA.P_mo_386491.term_bound a ha K M U hM hU hK u hu n)
  have hne : ∀ v : ℂ, U ≤ v.re → v ≠ 0 := by
    intro v hv h
    rw [h] at hv
    simp at hv
    linarith
  have hre : ∀ (v : ℂ) (n : ℕ), U ≤ v.re → U ≤ (v + (n : ℂ) * (a : ℂ)).re := by
    intro v n hv
    rw [OMA.P_mo_386491.re_shift]
    have : 0 ≤ (n : ℝ) * a := by positivity
    linarith
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, ∀ u, F u = ∑' n, term K (a : ℂ) u n := ⟨_, fun _ => rfl⟩
  obtain ⟨CF, hCF⟩ : ∃ CF : ℝ, CF = ∑' n : ℕ, 1 / U * ((M / a) ^ n / (n.factorial : ℝ)) :=
    ⟨_, rfl⟩
  have hFeq : ∀ u : ℂ, U ≤ u.re → u * F u - 1 = K u * F (u + (a : ℂ)) := by
    intro u hu
    have hu0 := hne u hu
    rw [hF u, hF (u + (a : ℂ)), (hsum u hu).tsum_eq_zero_add]
    simp only [OMA.P_mo_386491.term_zero, OMA.P_mo_386491.term_shift]
    rw [tsum_mul_left]
    exact OMA.P_mo_386491.feq_aux u _ _ hu0
  have hFb : ∀ u : ℂ, U ≤ u.re → ‖F u‖ ≤ CF := by
    intro u hu
    rw [hF u, hCF]
    exact tsum_of_norm_bounded hsumB.hasSum
      (fun n => OMA.P_mo_386491.term_bound a ha K M U hM hU hK u hu n)
  refine ⟨F, ?_, hFeq, ⟨CF, hFb⟩, ?_⟩
  · intro u hu
    rw [hF u]
    exact (hsum u hu).hasSum
  · intro G hG hGb u hu
    obtain ⟨CG, hCG⟩ := hGb
    have hD : ∀ v : ℂ, U ≤ v.re →
        v * (G v - F v) = K v * (G (v + (a : ℂ)) - F (v + (a : ℂ))) := by
      intro v hv
      have h1 := hG v hv
      have h2 := hFeq v hv
      linear_combination h1 - h2
    have hDb : ∀ v : ℂ, U ≤ v.re → ‖G v - F v‖ ≤ CG + CF := by
      intro v hv
      exact le_trans (norm_sub_le _ _) (add_le_add (hCG v hv) (hFb v hv))
    have hshift : ∀ n : ℕ,
        u + (n : ℂ) * (a : ℂ) + (a : ℂ) = u + ((n + 1 : ℕ) : ℂ) * (a : ℂ) := by
      intro n; push_cast; ring
    have key : ∀ n : ℕ, G u - F u = term K (a : ℂ) u n *
        ((u + (n : ℂ) * (a : ℂ)) *
          (G (u + (n : ℂ) * (a : ℂ)) - F (u + (n : ℂ) * (a : ℂ)))) := by
      intro n
      induction n with
      | zero =>
        have h0 := hne u hu
        rw [OMA.P_mo_386491.term_zero]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [one_div, inv_mul_cancel_left₀ h0]
      | succ n ih =>
        have h3 := hne _ (hre u (n + 1) hu)
        rw [ih, OMA.P_mo_386491.term_succ, hD _ (hre u n hu), hshift n]
        exact OMA.P_mo_386491.cancel_aux _ _ _ _ h3
    have hC : 0 ≤ CG + CF := le_trans (norm_nonneg _) (hDb u hu)
    have hbound : ∀ n : ℕ, ‖G u - F u‖ ≤
        (1 / U * ((M / a) ^ n / (n.factorial : ℝ))) * (M * (CG + CF)) := by
      intro n
      rw [key n, hD _ (hre u n hu), norm_mul, norm_mul]
      refine mul_le_mul (OMA.P_mo_386491.term_bound a ha K M U hM hU hK u hu n) ?_
        (by positivity) (by positivity)
      refine mul_le_mul (hK _ (hre u n hu)) ?_ (norm_nonneg _) hM
      apply hDb
      rw [hshift n]
      exact hre u (n + 1) hu
    have hlim : Filter.Tendsto
        (fun n : ℕ => (1 / U * ((M / a) ^ n / (n.factorial : ℝ))) * (M * (CG + CF)))
        Filter.atTop (nhds 0) := by
      have h := (hsumB.tendsto_atTop_zero).mul_const (M * (CG + CF))
      rw [zero_mul] at h
      exact h
    have h0 : ‖G u - F u‖ ≤ 0 := ge_of_tendsto' hlim hbound
    have h1 : G u - F u = 0 := norm_le_zero_iff.mp h0
    exact sub_eq_zero.mp h1
