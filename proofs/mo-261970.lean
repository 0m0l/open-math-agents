import OMAStatements.S_mo_261970

namespace OMA.S_mo_261970

open Set Metric InnerProductSpace

variable {n : ℕ} {D : Set (Space n)} {u : Space n → EReal}

private theorem IsPSH.local_bound (hu : IsPSH D u) {p : Space n} (hp : p ∈ D) :
    ∃ r > 0, ∃ M : ℝ, ball p (5 * r) ⊆ D ∩ {y | u y < (M : EReal)} := by
  obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (hu.ne_top p hp))
  obtain ⟨δ, hδ, hsub⟩ := hu.upper p hp M hM
  refine ⟨δ / 5, by positivity, M, ?_⟩
  simpa only [show 5 * (δ / 5) = δ by ring] using hsub

private theorem near_line {p a b : Space n} {r : ℝ}
    (ha : a ∈ ball p r) (hb : b ∈ ball p r) {z : ℂ}
    (hz : z ∈ closedBall 0 2) :
    a + z • (b - a) ∈ ball p (5 * r) := by
  rw [mem_ball, dist_eq_norm] at ha hb ⊢
  rw [mem_closedBall, dist_zero_right] at hz
  have hba : ‖b - a‖ ≤ ‖b - p‖ + ‖a - p‖ := by
    calc
      ‖b - a‖ = ‖(b - p) + (p - a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖b - p‖ + ‖p - a‖ := norm_add_le _ _
      _ = ‖b - p‖ + ‖a - p‖ := by rw [norm_sub_rev p a]
  calc
    ‖a + z • (b - a) - p‖ = ‖a - p + z • (b - a)‖ := by rw [sub_add_eq_add_sub]
    _ ≤ ‖a - p‖ + ‖z • (b - a)‖ := norm_add_le _ _
    _ = ‖a - p‖ + ‖z‖ * ‖b - a‖ := by rw [norm_smul]
    _ ≤ ‖a - p‖ + 2 * (‖b - p‖ + ‖a - p‖) := by gcongr
    _ < 5 * r := by linarith

/-- A logarithmic barrier forces poles on the interior side of a pole boundary. -/
private theorem IsPSH.side_pole (hu : IsPSH D u)
    {G : Set (Space n)} (hG : IsOpen G)
    {p a b : Space n} {r M : ℝ}
    (hbound : ball p (5 * r) ⊆ D ∩ {y | u y < (M : EReal)})
    (ha : a ∈ ball p r) (hb : b ∈ ball p r)
    (haG : a ∉ closure G) (hbG : b ∈ G)
    (hpole : ∀ y ∈ frontier G ∩ ball p (5 * r), u y = ⊥) :
    u b = ⊥ := by
  let L : ℂ → Space n := fun z => a + z • (b - a)
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hL0 : L 0 = a := by simp [L]
  have hL1 : L 1 = b := by simp [L]
  let W : Set ℂ := ball 0 2 ∩ L ⁻¹' G
  have hW : IsOpen W := isOpen_ball.inter (hG.preimage hL)
  have hWD : closure W ⊆ closedBall 0 2 :=
    closure_minimal (fun _ hz => ball_subset_closedBall hz.1) isClosed_closedBall
  have hWG : closure W ⊆ L ⁻¹' closure G :=
    closure_minimal (fun _ hz => subset_closure hz.2) (isClosed_closure.preimage hL)
  have h0 : ∀ z ∈ closure W, z ≠ 0 := by
    rintro z hz rfl
    exact haG (by simpa only [mem_preimage, hL0] using hWG hz)
  have hD : ∀ z ∈ closure W, L z ∈ D :=
    fun _ hz => (hbound (near_line ha hb (hWD hz))).1
  have h1 : (1 : ℂ) ∈ W := ⟨by norm_num [mem_ball, dist_zero_right], by simp [hL1, hbG]⟩
  by_contra hbot
  let t := (M - (u b).toReal + 1) / Real.log 2
  let h : ℂ → ℝ := fun z => M + t * (Real.log ‖z‖ - Real.log 2)
  have hH : HarmonicOnNhd h (closure W) := by
    intro z hz
    have hl : HarmonicAt (fun z : ℂ => Real.log ‖z‖) z :=
      (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm (h0 z hz)
    exact (harmonicAt_const M).add ((hl.sub (harmonicAt_const (Real.log 2))).const_smul (c := t))
  have hcont : ContinuousOn h (closure W) :=
    fun z hz => (hH z hz).1.continuousAt.continuousWithinAt
  have hf : ∀ z ∈ frontier W, u (L z) ≤ (h z : EReal) := by
    intro z hz
    have hzc := frontier_subset_closure hz
    rcases frontier_inter_subset (ball (0 : ℂ) 2) (L ⁻¹' G) hz with hs | hs
    · have hn : ‖z‖ = 2 := by
        simpa [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hs.1
      simpa [h, hn] using (hbound (near_line ha hb (hWD hzc))).2.le
    · have hnot : L z ∉ G := by
        have hz' : z ∈ closure (L ⁻¹' G) \ L ⁻¹' G := by
          simpa only [frontier, (hG.preimage hL).interior_eq] using hs.2
        exact hz'.2
      have hzG : L z ∈ frontier G := by
        rw [frontier, hG.interior_eq]
        exact ⟨hWG hzc, hnot⟩
      rw [hpole _ ⟨hzG, near_line ha hb (hWD hzc)⟩]
      exact bot_le
  have hc := hu.comparison a (b - a) W h hW ((isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hWD) hD hcont (fun z hz => hH z (subset_closure hz)) hf 1 h1
  change u (L 1) ≤ (h 1 : EReal) at hc
  have hbD : b ∈ D := by simpa only [hL1] using hD 1 (subset_closure h1)
  rw [hL1, ← EReal.coe_toReal (hu.ne_top b hbD) hbot,
    EReal.coe_le_coe_iff] at hc
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hvalue : h 1 = (u b).toReal - 1 := by
    simp only [h, t, norm_one, Real.log_one, zero_sub]
    rw [mul_neg, div_mul_cancel₀ _ hl2]
    ring
  linarith [hc, hvalue]

private theorem IsPSH.finite_near (hu : IsPSH D u)
    (hD : IsPreconnected D) (hn : ∃ y ∈ D, u y ≠ ⊥)
    {V : Set (Space n)} (hV : IsOpen V) (hne : (V ∩ D).Nonempty) :
    ∃ y ∈ V ∩ D, u y ≠ ⊥ := by
  classical
  let P := interior {y | u y = ⊥}
  have hP : IsOpen P := isOpen_interior
  have hpole : ∀ y ∈ P, u y = ⊥ := fun y hy =>
    (interior_subset : P ⊆ {x | u x = ⊥}) hy
  have hclosed : ∀ p ∈ D, p ∈ closure P → p ∈ P := by
    intro p hp hpc
    obtain ⟨r, hr, M, hbound⟩ := hu.local_bound hp
    obtain ⟨a, ha, haP⟩ := mem_closure_iff.mp hpc _ isOpen_ball (mem_ball_self hr)
    obtain ⟨s, hs, hsP⟩ := isOpen_iff.mp hP a haP
    let B := closedBall a (s / 2)
    have hs' : 0 < s / 2 := by positivity
    have hBP : B ⊆ P := by
      intro y hy
      apply hsP
      exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith))
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (ball_mem_nhds p hr)
    intro b hb
    by_cases hbB : b ∈ B
    · exact hpole b (hBP hbB)
    · apply hu.side_pole (G := Bᶜ) isClosed_closedBall.isOpen_compl hbound ha hb
      · intro hac
        obtain ⟨y, hy, hnB⟩ := mem_closure_iff.mp hac _ isOpen_ball (mem_ball_self hs')
        exact hnB (ball_subset_closedBall hy)
      · exact hbB
      · intro y hy
        apply hpole y (hBP ?_)
        rw [frontier_compl] at hy
        exact isClosed_closedBall.frontier_subset hy.1
  by_contra h
  push Not at h
  have hVD : V ∩ D ⊆ P := fun y hy =>
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((hV.inter (by
        apply isOpen_iff.mpr
        intro x hx
        obtain ⟨r, hr, _, hsub⟩ := hu.local_bound hx
        exact ⟨5 * r, by positivity, fun y hy => (hsub hy).1⟩)).mem_nhds hy)
      (fun z hz => h z hz))
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hzD, hzf⟩ := hn
  have hex := hD P (closure P)ᶜ hP isClosed_closure.isOpen_compl
    (fun x hx => by
      by_cases hc : x ∈ closure P
      · exact Or.inl (hclosed x hx hc)
      · exact Or.inr hc)
    ⟨y, hy.2, hVD hy⟩ ⟨z, hzD, fun hc => hzf (hpole z (hclosed z hzD hc))⟩
  obtain ⟨x, _, hxP, hxc⟩ := hex
  exact hxc (subset_closure hxP)

private theorem IsPluripolar.meets_compl {F V : Set (Space n)} (hF : IsPluripolar F)
    (hV : IsOpen V) (hne : V.Nonempty) : (V \ F).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  by_cases hpF : p ∈ F
  · obtain ⟨r, hr, u, hu, hn, hpoles⟩ := hF p hpF
    obtain ⟨y, hy, hyf⟩ := hu.finite_near (convex_ball p r).isPreconnected hn hV
      ⟨p, hp, mem_ball_self hr⟩
    exact ⟨y, hy.1, fun hyF => hyf (hpoles y ⟨hyF, hy.2⟩)⟩
  · exact ⟨p, hp, hpF⟩

/-- The complement of any pluripolar set in a connected open domain is connected. -/
theorem connected_compl {n : ℕ} {Ω F : Set (Space n)}
    (hΩ : IsOpen Ω) (hc : IsConnected Ω) (hF : IsPluripolar F) :
    IsConnected (Ω \ F) := by
  classical
  refine ⟨hF.meets_compl hΩ hc.nonempty, ?_⟩
  intro U V hU hV hcover hneU hneV
  by_contra hsep
  let A := Ω ∩ U
  let B := Ω ∩ V
  have hA : IsOpen A := hΩ.inter hU
  have hB : IsOpen B := hΩ.inter hV
  have hab : ∀ x ∈ B, x ∉ closure A := by
    intro x hx hxa
    obtain ⟨y, hyB, hyA⟩ := mem_closure_iff.mp hxa B hB hx
    obtain ⟨z, hz, hzF⟩ := hF.meets_compl (hA.inter hB) ⟨y, hyA, hyB⟩
    exact hsep ⟨z, ⟨hz.1.1, hzF⟩, hz.1.2, hz.2.2⟩
  have hsub : Ω ⊆ closure A ∪ closure B := by
    intro x hx
    rw [← closure_union, _root_.mem_closure_iff]
    intro W hW hxW
    obtain ⟨y, hy, hyF⟩ := hF.meets_compl (hW.inter hΩ) ⟨x, hxW, hx⟩
    exact ⟨y, hy.1, (hcover ⟨hy.2, hyF⟩).elim
      (fun h => Or.inl ⟨hy.2, h⟩) (fun h => Or.inr ⟨hy.2, h⟩)⟩
  obtain ⟨a, ha, haU⟩ := hneU
  obtain ⟨b, hb, hbV⟩ := hneV
  obtain ⟨p, hp, hpA, hpB⟩ := isPreconnected_closed_iff.mp hc.isPreconnected
    (closure A) (closure B) isClosed_closure isClosed_closure hsub
    ⟨a, ha.1, subset_closure ⟨ha.1, haU⟩⟩ ⟨b, hb.1, subset_closure ⟨hb.1, hbV⟩⟩
  have hba : ∀ x ∈ A, x ∉ closure B := by
    intro x hx hxb
    obtain ⟨y, hyA, hyB⟩ := mem_closure_iff.mp hxb A hA hx
    exact hab y hyB (subset_closure hyA)
  have hpF : p ∈ F := by
    by_contra h
    exact (hcover ⟨hp, h⟩).elim (fun h => hba p ⟨hp, h⟩ hpB)
      (fun h => hab p ⟨hp, h⟩ hpA)
  obtain ⟨R, hR, u, hu, hn, hpoles⟩ := hF p hpF
  obtain ⟨r₀, hr₀, M, hbound₀⟩ := hu.local_bound (mem_ball_self hR)
  obtain ⟨δ, hδ, hδsub⟩ := isOpen_iff.mp hΩ p hp
  let r := min r₀ (δ / 5)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hbound : ball p (5 * r) ⊆ ball p R ∩ {y | u y < (M : EReal)} :=
    (ball_subset_ball (by nlinarith [min_le_left r₀ (δ / 5)] : 5 * r ≤ 5 * r₀)).trans hbound₀
  have hΩbound : ball p (5 * r) ⊆ Ω :=
    (ball_subset_ball (by nlinarith [min_le_right r₀ (δ / 5)] : 5 * r ≤ δ)).trans hδsub
  obtain ⟨q, hqr, hqB⟩ := mem_closure_iff.mp hpB _ isOpen_ball (mem_ball_self hr)
  obtain ⟨w, hwr, hwA⟩ := mem_closure_iff.mp hpA _ isOpen_ball (mem_ball_self hr)
  have hin : ball p r ⊆ ball p R := fun _ hx =>
    (hbound (ball_subset_ball (by linarith) hx)).1
  obtain ⟨y, hy, hyf⟩ := hu.finite_near (convex_ball p R).isPreconnected hn
    (isOpen_ball.inter hA) ⟨w, ⟨hwr, hwA⟩, hin hwr⟩
  apply hyf (hu.side_pole hA hbound hqr hy.1.1 (hab q hqB) hy.1.2 ?_)
  intro z hz
  have hzΩ : z ∈ Ω := hΩbound hz.2
  apply hpoles z ⟨?_, (hbound hz.2).1⟩
  by_contra hzF
  rcases hcover ⟨hzΩ, hzF⟩ with hzU | hzV
  · have hzA : z ∈ A := ⟨hzΩ, hzU⟩
    exact hz.1.2 (by simpa only [hA.interior_eq] using hzA)
  · exact hab z ⟨hzΩ, hzV⟩ (frontier_subset_closure hz.1)

end OMA.S_mo_261970

theorem OMA.solution : type_of% @OMA.S_mo_261970.main :=
  @OMA.S_mo_261970.connected_compl
