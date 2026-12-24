import OMAStatements.S_mo_416865
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

open Filter Metric Set OMA.S_mo_416865
open scoped Topology NNReal

private lemma twice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_416865.main := by
  intro X E W _ _ _ _ _ _ a F P A D G B Q C M L R ε hC hM hL hR he radius short
    mul dot data lap bounds low est solve
  have inv : MapsTo F (closedBall a R) (closedBall a R) := by
    intro u hu
    obtain ⟨hp, hg, _⟩ := bounds u hu
    rw [mem_closedBall]
    apply (est u hu _ _).trans
    apply le_trans _ radius
    apply mul_le_mul_of_nonneg_left _ hC
    rw [solve u hu]
    apply (norm_sub_le _ _).trans
    unfold frozen
    apply (add_le_add le_rfl (norm_sub_le _ _)).trans
    rw [twice, twice]
    have hq := (dot (G u) (G u)).trans (mul_le_mul hg hg (norm_nonneg _) hM)
    have hb := (mul (P u) (A a)).trans (mul_le_mul hp lap (norm_nonneg _) hM)
    linarith
  have half (u : X) (hu : u ∈ closedBall a R) (v : X) (hv : v ∈ closedBall a R) :
      dist (F u) (F v) ≤ dist u v / 2 := by
    obtain ⟨hp, hg⟩ := low u hu v hv
    have hu' := (bounds u hu).2.1
    have hv' := (bounds v hv).2.1
    have ha := (bounds (F v) (inv hv)).2.2
    have hq : ‖Q (G u) (G u) - Q (G v) (G v)‖ ≤ 2*M*(ε * dist u v) := by
      rw [show Q (G u) (G u) - Q (G v) (G v) =
          Q (G u) (G u - G v) + Q (G u - G v) (G v) by
        rw [map_sub, map_sub, LinearMap.sub_apply]; abel]
      apply (norm_add_le _ _).trans
      have h₁ := (dot _ _).trans (mul_le_mul hu' hg (norm_nonneg _) hM)
      have h₂ := (dot _ _).trans (mul_le_mul hg hv' (norm_nonneg _) (by positivity))
      linarith
    have hb := (mul _ _).trans (mul_le_mul hp ha (norm_nonneg _) (by positivity))
    have diff : frozen P A D B u (F u) - frozen P A D B u (F v) =
        (2 : ℝ) • (Q (G u) (G u) - Q (G v) (G v)) +
        (2 : ℝ) • B (P u - P v) (A (F v)) := by
      rw [solve u hu, smul_sub, ← solve v hv]
      unfold frozen
      rw [map_sub, LinearMap.sub_apply, smul_sub]
      abel
    apply (est u hu _ _).trans
    rw [diff]
    calc
      _ ≤ C * ((4*M + 2*L) * ε * dist u v) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply (norm_add_le _ _).trans
        rw [twice, twice]
        linarith
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right short (dist_nonneg (x := u) (y := v))]
  have hf : ContractingWith (1/2 : ℝ≥0) (inv.restrict F _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (F u.val) (F v.val) ≤ ((↑(1/2 : ℝ≥0)) : ℝ) * dist u.val v.val
    push_cast
    linarith [half _ u.property _ v.property]
  have ha := mem_closedBall_self (x := a) hR
  obtain ⟨z, hz, fix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete inv hf ha (edist_ne_top _ _)
  have fz : F z = z := fix
  refine ⟨inv, half, z, hz, fz, ?_, ?_⟩
  · simpa only [fz] using solve z hz
  · intro u hu
    obtain ⟨w, hw, fw, lim, _⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete inv hf hu (edist_ne_top _ _)
    have ww : F w = w := fw
    have h := half w hw z hz
    rw [ww, fz] at h
    have eq : w = z := dist_eq_zero.mp (by linarith [dist_nonneg (x := w) (y := z)])
    rwa [eq] at lim
