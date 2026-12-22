import OMAStatements.S_mo_249702
import Mathlib

open Set

private lemma halves (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (he : f 0 = f 1) (n : ℕ) :
    ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1, b - a = (1/2:ℝ)^n ∧ f a = f b := by
  induction n with
  | zero => exact ⟨0, by constructor <;> norm_num, 1, by constructor <;> norm_num, by norm_num, he⟩
  | succ n ih =>
    obtain ⟨a, ha, b, hb, hab, heq⟩ := ih
    let d := (b-a)/2
    have hp : 0 < (1/2:ℝ)^n := by positivity
    have hd : 0 < d := by dsimp [d]; linarith
    have hd' : a+d+d=b := by dsimp [d]; ring
    have hm : Icc a (a+d) ⊆ Icc (0:ℝ) 1 := by
      intro x hx
      exact ⟨ha.1.trans hx.1, by linarith [hx.2, hb.2]⟩
    have hs : MapsTo (fun x => x+d) (Icc a (a+d)) (Icc (0:ℝ) 1) := by
      intro x hx
      exact ⟨by linarith [hx.1, ha.1], by linarith [hx.2, hb.2]⟩
    let g := fun x => f (x+d) - f x
    have hg : ContinuousOn g (Icc a (a+d)) :=
      (hf.comp (continuous_id.add continuous_const).continuousOn hs).sub (hf.mono hm)
    have hg' : g (a+d) = -g a := by dsimp [g]; rw [hd', ← heq]; ring
    have hz : (0:ℝ) ∈ g '' Icc a (a+d) := by
      by_cases h : g a ≤ 0
      · exact intermediate_value_Icc (by linarith) hg ⟨h, by linarith⟩
      · exact intermediate_value_Icc' (by linarith) hg ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, hxe⟩ := hz
    refine ⟨x, hm hx, x+d, hs hx, ?_, ?_⟩
    · rw [pow_succ]; dsimp [d]; linarith
    · dsimp [g] at hxe; linarith

private lemma compactChords (γ : ℝ → ℝ × ℝ) (hc : ContinuousOn γ (Icc 0 1)) :
    IsCompact {d : ℝ | 0 ≤ d ∧ ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, γ t - γ s = (d,0)} := by
  let I := Icc (0:ℝ) 1
  let F := fun p : ℝ × ℝ => γ p.2 - γ p.1
  have hF : ContinuousOn F (I ×ˢ I) :=
    (hc.comp continuous_snd.continuousOn (fun _ h => h.2)).sub
      (hc.comp continuous_fst.continuousOn (fun _ h => h.1))
  have hK := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hF
  let C := {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.2 = 0}
  have hC : IsClosed C := (isClosed_le continuous_const continuous_fst).inter (isClosed_eq continuous_snd continuous_const)
  have h := (hK.inter_right hC).image continuous_fst
  convert h using 1
  ext d
  constructor
  · rintro ⟨hd,s,hs,t,ht,he⟩
    exact ⟨(d,0), ⟨⟨(s,t), ⟨hs,ht⟩,he⟩, hd,rfl⟩,rfl⟩
  · rintro ⟨⟨u,v⟩, ⟨⟨⟨s,t⟩, ⟨hs,ht⟩, he⟩, hu,hv⟩,rfl⟩
    change v = 0 at hv
    subst v
    exact ⟨hu,s,hs,t,ht,he⟩

theorem OMA.solution : type_of% @OMA.S_mo_249702.main := by
  intro γ hc hi h0 h1
  refine ⟨compactChords γ hc, ?_, ?_⟩
  · refine ⟨by norm_num, 0, by constructor <;> norm_num, 1, by constructor <;> norm_num, ?_⟩
    simp_all
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hc.fst) ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2:ℝ)<1)
    obtain ⟨a, ha, b, hb, hab, he⟩ := halves (fun x => (γ x).2) hc.snd (by simp [h0,h1]) n
    have hp : 0 < (1/2:ℝ)^n := by positivity
    have hne : (γ b).1 ≠ (γ a).1 := by
      intro h
      have hba := hi hb ha (Prod.ext h he.symm)
      linarith
    have hh := hdist b hb a ha (by rw [Real.dist_eq, hab, abs_of_pos hp]; exact hn)
    change dist (γ b).1 (γ a).1 < ε at hh
    rw [Real.dist_eq] at hh
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(γ a).1 - (γ b).1, ⟨⟨by linarith, b, hb, a, ha, Prod.ext rfl (sub_eq_zero.mpr he)⟩, ?_⟩, ?_⟩
      · change ¬ (γ a).1 - (γ b).1 = 0; linarith
      · rw [Real.dist_eq, zero_sub, abs_neg, abs_sub_comm]; exact hh
    · refine ⟨(γ b).1 - (γ a).1, ⟨⟨by linarith, a, ha, b, hb, Prod.ext rfl (sub_eq_zero.mpr he.symm)⟩, ?_⟩, ?_⟩
      · change ¬ (γ b).1 - (γ a).1 = 0; linarith
      · rw [Real.dist_eq, zero_sub, abs_neg]; exact hh
