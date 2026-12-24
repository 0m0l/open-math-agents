import OMAStatements.S_mo_364508
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_364508 Set
open scoped ENNReal ContDiff RealInnerProductSpace

private theorem intrinsic_le {H : Type} [MetricSpace H] {S : (ℝ → H) → Prop}
    {M : Set H} {p q : H} {c : ℝ → H} (hc : InPath S M p q c) :
    intrinsic S M p q ≤ len c :=
  iInf_le_of_le c (iInf_le_of_le hc le_rfl)

private theorem comparisonProof : Comparison := by
  intro X _ S M ε
  have approx {p q : X} {r : ℝ≥0∞} (h : intrinsic S M p q < r) :
      ∃ c, InPath S M p q c ∧ len c < r := by
    obtain ⟨c, hc⟩ := iInf_lt_iff.mp h
    obtain ⟨hadm, hl⟩ := iInf_lt_iff.mp hc
    exact ⟨c, hadm, hl⟩
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro p q c _ h
    have hle : edist p q ≤ intrinsic S M p q := by
      apply le_iInf
      intro a
      apply le_iInf
      intro ha
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      simpa only [ha.2.1, ha.2.2.1, len] using eVariationOn.edist_le a h0 h1
    exact h.trans (add_le_add_left hle _)
  · intro h p hp q hq
    obtain ⟨c, hc, hl⟩ := h p hp q hq
    rcases lt_or_eq_of_le ((intrinsic_le hc).trans hl) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, c, hc, (hl.trans heq.ge).antisymm (intrinsic_le hc)⟩
  · intro h p hp q hq
    rcases h p hp q hq with hlt | ⟨heq, c, hc, hl⟩
    · obtain ⟨c, hc, hl⟩ := approx hlt
      exact ⟨c, hc, hl.le⟩
    · exact ⟨c, hc, (hl.trans heq).le⟩
  · rintro h p hp q hq ⟨c, hc⟩
    by_cases ht : intrinsic S M p q = ⊤
    · simpa using (intrinsic_le hc).trans (h p hp q hq c hc 0 (by simp [ht]))
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ _
    have hlt : intrinsic S M p q < intrinsic S M p q + δ :=
      ENNReal.lt_add_right ht (by exact_mod_cast hδ.ne')
    obtain ⟨a, ha, hl⟩ := approx hlt
    exact (intrinsic_le ha).trans (h p hp q hq a ha δ hl.le)
  · intro h p hp q hq c hc δ hl
    exact hl.trans (add_le_add_left (h p hp q hq ⟨c, hc⟩) _)

/-- Compare every partition sum with increments of the same real function. -/
private theorem lengthByIncrements {X : Type} [MetricSpace X]
    (c : ℝ → X) (A : ℝ → ℝ) (C : ℝ)
    (inc : ∀ s t, s ≤ t → dist (c t) (c s) ≤ A t - A s)
    (cap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, A t - A s ≤ C) :
    len c ≤ ENNReal.ofReal C := by
  apply iSup_le
  rintro ⟨n, u, hu, hr⟩
  simp only [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, (A (u (i+1)) - A (u i)) :=
      Finset.sum_le_sum fun i _ => inc _ _ (hu (Nat.le_succ i))
    _ = A (u n) - A (u 0) := Finset.sum_range_sub (fun i => A (u i)) n
    _ ≤ C := cap _ (hr 0) _ (hr n)

private theorem heightIncrements (h : ℝ → ℝ) (ε : ℝ)
    (osc : ∀ s t, |h s - h t| ≤ ε) (mono : Monotone h ∨ Antitone h) :
    ∃ A : ℝ → ℝ, (∀ s t, s ≤ t → |h t - h s| = A t - A s) ∧
      (∀ s t, A t - A s ≤ ε) := by
  rcases mono with hm | hm
  · exact ⟨h, fun _ _ hst => abs_of_nonneg (sub_nonneg.mpr (hm hst)),
      fun s t => (le_abs_self _).trans (osc t s)⟩
  · refine ⟨fun t => -h t, ?_, ?_⟩
    · intro s t hst
      rw [abs_of_nonpos (sub_nonpos.mpr (hm hst))]
      ring
    · intro s t
      linarith [(le_abs_self _).trans (osc s t)]

private theorem graphProof : GraphBound := by
  intro E X _ _ _ _ I v L f ε hv horth hf hmono hosc
  let F := fun x => I x + f (L x) • v
  let M := range F
  let S := fun c : ℝ → X => ContDiffOn ℝ ∞ c (Icc 0 1)
  have smoothF : ContDiff ℝ ∞ F :=
    I.contDiff.add ((hf.comp L.contDiff).smul contDiff_const)
  have lower (x y : E) : ‖y - x‖ ≤ dist (F x) (F y) := by
    have ortho : ⟪I (y-x), (f (L y) - f (L x)) • v⟫ = 0 := by
      rw [real_inner_smul_right, horth, mul_zero]
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ortho
    rw [dist_comm, dist_eq_norm]
    change ‖y-x‖ ≤ ‖(I y + f (L y) • v) - (I x + f (L x) • v)‖
    rw [add_sub_add_comm, ← map_sub, ← sub_smul]
    rw [I.norm_map] at hp
    nlinarith [norm_nonneg (I (y-x) + (f (L y) - f (L x)) • v),
      sq_nonneg ‖(f (L y) - f (L x)) • v‖]
  have upper (x y : E) : dist (F x) (F y) ≤ ‖x-y‖ + |f (L x) - f (L y)| := by
    rw [dist_eq_norm]
    unfold F
    rw [add_sub_add_comm, ← map_sub, ← sub_smul]
    refine (norm_add_le _ _).trans ?_
    rw [I.norm_map, norm_smul, hv, mul_one, Real.norm_eq_abs]
  have paths : Connect S M (.ofReal ε) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    let a := fun t : ℝ => x + t • (y - x)
    let h := fun t => f (L (a t))
    have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hline : Monotone h ∨ Antitone h := by
      rcases le_total 0 (L (y-x)) with hl | hl
      · left
        intro s t hst
        apply hmono
        simp only [a, map_add, map_smul, smul_eq_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hst hl) _
      · right
        intro s t hst
        apply hmono
        simp only [a, map_add, map_smul, smul_eq_mul]
        exact add_le_add_right (mul_le_mul_of_nonpos_right hst hl) _
    obtain ⟨A, hA, hcap⟩ := heightIncrements h ε (fun s t => hosc _ _) hline
    refine ⟨F ∘ a, ⟨(smoothF.comp ha).contDiffOn, by simp [a],
      by simp [a], fun t _ => ⟨a t, rfl⟩⟩, ?_⟩
    rw [edist_dist]
    refine le_trans ?_ ENNReal.ofReal_add_le
    refine lengthByIncrements _ (fun t => t * ‖y-x‖ + A t) _ ?_ ?_
    · intro s t hst
      refine (upper (a t) (a s)).trans ?_
      have hd : ‖a t - a s‖ = (t-s) * ‖y-x‖ := by
        unfold a
        rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hst)]
      rw [hd]
      change (t-s) * ‖y-x‖ + |h t - h s| ≤ _
      rw [hA s t hst]
      exact le_of_eq (by ring)
    · intro s hs t ht
      nlinarith [hcap s t, lower x y, hs.1, ht.2, norm_nonneg (y-x)]
  refine ⟨paths, (comparisonProof X S M (.ofReal ε)).2.2.mpr ?_⟩
  intro p hp q hq _
  obtain ⟨c, hc, hl⟩ := paths p hp q hq
  exact (intrinsic_le hc).trans hl

theorem OMA.solution : type_of% @OMA.S_mo_364508.main := by
  exact ⟨comparisonProof, graphProof⟩
