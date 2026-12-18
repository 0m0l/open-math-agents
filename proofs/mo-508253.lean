import OMAStatements.S_mo_508253
import Mathlib


namespace H508

noncomputable def g (p q : ℝ) (y : ℝ) : ℝ := Real.exp (Real.log (1+y) * p + Real.log (1-y) * q)
noncomputable def uu (p q : ℝ) (y : ℝ) : ℝ := (1+y) ^ p * (1-y) ^ q

lemma uu_eq (p q y : ℝ) (hy : y ∈ Set.Ioo (-1:ℝ) 1) : uu p q y = g p q y := by
  obtain ⟨h1, h2⟩ := hy
  unfold uu g
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith), ← Real.exp_add]

lemma hasDerivAt_g (p q y : ℝ) (hy : y ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt (g p q) (g p q y * (p / (1+y) - q / (1-y))) y := by
  obtain ⟨h1, h2⟩ := hy
  have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 y := by simpa using (hasDerivAt_id y).const_add 1
  have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by simpa using (hasDerivAt_id y).const_sub 1
  have := (((ha.log (by linarith)).mul_const p).add ((hb.log (by linarith)).mul_const q)).exp
  convert this using 1
  · funext z; unfold g; simp only [Pi.add_apply]
  · unfold g; simp only [Pi.add_apply]; ring

lemma deriv_uu_eventually (p q x : ℝ) (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    deriv (uu p q) =ᶠ[nhds x] fun y => g p q y * (p / (1+y) - q / (1-y)) := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have heq : uu p q =ᶠ[nhds y] g p q := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact uu_eq p q z hz
  rw [heq.deriv_eq]
  exact (hasDerivAt_g p q y hy).deriv

lemma key (p q x : ℝ) (hpq : p + q = 1) (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    -((1 - x^2)^2 * deriv (deriv (uu p q)) x) = 4 * p * q * uu p q x := by
  rw [(deriv_uu_eventually p q x hx).deriv_eq, uu_eq p q x hx]
  obtain ⟨h1, h2⟩ := hx
  have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have h1' : (1 + x) ≠ 0 := by linarith
  have h2' : (1 - x) ≠ 0 := by linarith
  have hd := (hasDerivAt_g p q x ⟨h1, h2⟩).mul (((ha.inv h1').const_mul p).sub ((hb.inv h2').const_mul q))
  have hf : (fun y => g p q y * (p / (1+y) - q / (1-y))) =
      (g p q * ((fun y => p * (fun y => 1 + y)⁻¹ y) - fun y => q * (fun y => 1 - y)⁻¹ y)) := by
    funext y; simp [div_eq_mul_inv]
  rw [hf, hd.deriv]
  simp only [Pi.sub_apply, Pi.inv_apply]
  have hq : q = 1 - p := by linarith
  subst hq
  field_simp
  ring

open OMA.S_mo_508253

lemma hU : {x : ℝ | x ^ 2 - 1 < 0} = Set.Ioo (-1) 1 := by
  ext x; simp only [Set.mem_setOf_eq, Set.mem_Ioo]
  constructor
  · intro h; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; nlinarith

lemma pair (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    PositivePair {x : ℝ | x ^ 2 - 1 < 0}
      (op (Module.Basis.singleton Unit ℝ) (fun _ _ x => (1 - x ^ 2) ^ 2) (fun _ _ => 0))
      (4 * p * (1 - p)) (uu p (1 - p)) := by
  have hq0 : 0 < 1 - p := by linarith
  rw [hU]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    apply ContDiffAt.contDiffWithinAt
    unfold uu
    apply ContDiffAt.mul
    · exact (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by simp; linarith)
    · exact (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by simp; linarith)
  · apply Continuous.continuousOn
    unfold uu
    exact ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hp0.le)).mul
      ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hq0.le))
  · rw [frontier_Ioo (by norm_num)]
    intro x hx
    rcases hx with rfl | rfl
    · simp [uu, Real.zero_rpow hp0.ne']
    · simp [uu, Real.zero_rpow hq0.ne']
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _), ?_⟩
    have := key p (1 - p) x (by ring) ⟨h1, h2⟩
    simp only [op, pd, Finset.univ_unique, Finset.sum_singleton, Module.Basis.singleton_apply,
      fderiv_apply_one_eq_deriv, zero_mul, add_zero]
    have e : pd (Module.Basis.singleton Unit ℝ) (uu p (1 - p)) default = deriv (uu p (1 - p)) := by
      funext y; simp only [pd, Module.Basis.singleton_apply]; rfl
    rw [e]; exact this

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_508253.main) := by
  intro h
  have hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => x ^ 2 - 1) := by fun_prop
  have hreg : ∀ x : ℝ, (fun x : ℝ => x ^ 2 - 1) x = 0 → fderiv ℝ (fun x : ℝ => x ^ 2 - 1) x ≠ 0 := by
    intro x hx hf
    have h1 := congrArg (fun L => L 1) hf
    simp only [fderiv_apply_one_eq_deriv, ContinuousLinearMap.zero_apply] at h1
    simp at h1
    simp at hx
    rw [h1] at hx; norm_num at hx
  have hconn : IsConnected {x : ℝ | x ^ 2 - 1 < 0} := by rw [hU]; exact isConnected_Ioo (by norm_num)
  have hbdd : Bornology.IsBounded {x : ℝ | x ^ 2 - 1 < 0} := by rw [hU]; exact Metric.isBounded_Ioo _ _
  have hhol : ∀ i j : Unit, Holder 1 (closure {x : ℝ | x ^ 2 - 1 < 0})
      ((fun _ _ x => (1 - x ^ 2) ^ 2 : Unit → Unit → ℝ → ℝ) i j) := by
    intro i j
    rw [hU, closure_Ioo (by norm_num)]
    refine ⟨4, by norm_num, ?_⟩
    intro x hx y hy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    rw [Real.rpow_one, Real.dist_eq]
    have e : (1 - x ^ 2) ^ 2 - (1 - y ^ 2) ^ 2 = (x - y) * ((x + y) * (x ^ 2 + y ^ 2 - 2)) := by ring
    rw [e, abs_mul, abs_mul, mul_comm 4]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have : |x + y| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have : |x ^ 2 + y ^ 2 - 2| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    calc |x + y| * |x ^ 2 + y ^ 2 - 2| ≤ 2 * 2 := mul_le_mul (by assumption) (by assumption) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hholb : ∀ i : Unit, Holder 1 (closure {x : ℝ | x ^ 2 - 1 < 0}) ((fun _ _ => 0 : Unit → ℝ → ℝ) i) := by
    intro i; exact ⟨0, le_rfl, fun x _ y _ => by simp⟩
  have hell : ∀ x ∈ {x : ℝ | x ^ 2 - 1 < 0}, ∀ ξ : Unit → ℝ, ξ ≠ 0 →
      0 < ∑ i, ∑ j, (fun _ _ x => (1 - x ^ 2) ^ 2 : Unit → Unit → ℝ → ℝ) i j x * ξ i * ξ j := by
    intro x hx ξ hξ
    have h0 : ξ () ≠ 0 := by
      intro h0; apply hξ; funext z; cases z; exact h0
    simp only [Set.mem_setOf_eq] at hx
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have : (0:ℝ) < 1 - x ^ 2 := by linarith
    have : (0:ℝ) < (1 - x ^ 2) ^ 2 := by positivity
    have : (0:ℝ) < ξ () * ξ () := mul_self_pos.mpr h0
    have hd : (default : Unit) = () := rfl
    rw [hd]; nlinarith
  obtain ⟨eig, u, _, huniq⟩ := h ℝ Unit (Module.Basis.singleton Unit ℝ) (fun x : ℝ => x ^ 2 - 1) hρ hreg
    hconn hbdd 1 (fun _ _ x => (1 - x ^ 2) ^ 2) (fun _ _ => 0) one_pos le_rfl hhol hholb
    (fun _ _ _ _ => rfl) hell
  have e1 := (huniq _ _ (pair (1/2) (by norm_num) (by norm_num))).1
  have e2 := (huniq _ _ (pair (1/4) (by norm_num) (by norm_num))).1
  norm_num at e1 e2
  linarith

end H508

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508253.main) := H508.disproof_aux
