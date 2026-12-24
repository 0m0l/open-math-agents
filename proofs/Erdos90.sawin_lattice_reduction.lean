import FormalConjectures.ErdosProblems.«90»
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open MeasureTheory
open scoped EuclideanGeometry

section OMASawin

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (2 * d))

private lemma vol_ball {d : ℕ} (hd : 1 ≤ d) (x : E d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = r ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1) := by
  have : Nontrivial (E d) := ⟨⟨0, WithLp.toLp 2 fun _ => 1, fun h => by
    have : (0 : ℝ) = 1 := congr_fun (congrArg WithLp.ofLp h) ⟨0, by omega⟩; norm_num at this⟩⟩
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x r,
    Measure.addHaar_real_closedBall volume x hr, finrank_euclideanSpace_fin]

private lemma vol_unit_pos (d : ℕ) : 0 < volume.real (Metric.ball (0 : E d) 1) :=
  measureReal_def .. ▸ ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

private lemma lat_card {d : ℕ} (hd : 1 ≤ d) {Λ : Submodule ℤ (E d)} {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : E d)‖) (w : E d) {r : ℝ} (hr : 0 < r) (T : Finset Λ)
    (hT : ∀ v ∈ T, (v : E d) ∈ Metric.ball w r) : (T.card : ℝ) ≤ (2 * r / ρ + 1) ^ (2 * d) := by
  have hV1 := vol_unit_pos d
  have hdisj : (T : Set Λ).PairwiseDisjoint fun v : Λ => Metric.ball (v : E d) (ρ / 2) := fun v₁ _ v₂ _ hne =>
    Metric.ball_disjoint_ball (by
      have hcoe : ((v₁ - v₂ : Λ) : E d) = (v₁ : E d) - (v₂ : E d) := rfl
      rw [dist_eq_norm, ← hcoe]; linarith [hΛ (v₁ - v₂) (sub_ne_zero.2 hne)])
  have hsub : (⋃ v ∈ T, Metric.ball (v : E d) (ρ / 2)) ⊆ Metric.ball w (r + ρ / 2) := fun z hz => by
    simp only [Set.mem_iUnion] at hz; rcases hz with ⟨v, hvT, hzv⟩
    rw [Metric.mem_ball]; linarith [Metric.mem_ball.1 (hT v hvT), Metric.mem_ball.1 hzv, dist_triangle z (v : E d) w]
  have hmono : ∑ v ∈ T, volume.real (Metric.ball (v : E d) (ρ / 2)) ≤ volume.real (Metric.ball w (r + ρ / 2)) := by
    rw [← measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball) fun _ _ => measure_ball_lt_top.ne]
    exact measureReal_mono hsub measure_ball_lt_top.ne
  have hsum : ∑ v ∈ T, volume.real (Metric.ball (v : E d) (ρ / 2)) = (T.card : ℝ) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1)) := by
    have hconst : ∀ v ∈ T, volume.real (Metric.ball (v : E d) (ρ / 2)) = (ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1) :=
      fun v _ => vol_ball hd (v : E d) (by positivity)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, vol_ball hd w (by positivity), show r + ρ / 2 = (2 * r / ρ + 1) * (ρ / 2) by field_simp, mul_pow, mul_assoc] at hmono
  exact le_of_mul_le_mul_right hmono (by positivity)

private lemma lat_fin {d : ℕ} (hd : 1 ≤ d) {Λ : Submodule ℤ (E d)} {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : E d)‖) (w : E d) {r : ℝ} (hr : 0 < r) :
    {v : Λ | (v : E d) ∈ Metric.ball w r}.Finite := by
  by_contra hinf
  set B := (2 * r / ρ + 1) ^ (2 * d)
  obtain ⟨T, hTsub, hTcard⟩ := (Set.Infinite.exists_subset_card_eq hinf (Nat.floor B + 1))
  have hle := lat_card hd hρ hΛ w hr T fun v hv => hTsub hv
  have hgt : B < (T.card : ℝ) := by rw [hTcard]; push_cast; exact Nat.lt_floor_add_one B
  linarith

private noncomputable def latBall {d : ℕ} (hd : 1 ≤ d) (Λ : Submodule ℤ (E d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : E d)‖) (w : E d) {r : ℝ} (hr : 0 < r) : Finset Λ :=
  (lat_fin hd hρ hΛ w hr).toFinset

private lemma mem_latBall {d : ℕ} (hd : 1 ≤ d) {Λ : Submodule ℤ (E d)} {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : E d)‖) {w : E d} {r : ℝ} (hr : 0 < r) {v : Λ} :
    v ∈ latBall hd Λ hρ hΛ w hr ↔ (v : E d) ∈ Metric.ball w r := by simp [latBall]

private lemma ord_le_two (U : Finset ℝ²) :
    (U.offDiag.filter fun p : ℝ² × ℝ² => dist p.1 p.2 = 1).card ≤ 2 * unitDistNum U := by
  classical
  let F_sym := U.sym2.filter fun q : Sym2 ℝ² => dist q.out.1 q.out.2 = 1
  have hsub : U.offDiag.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1) ⊆ F_sym.biUnion fun q => ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)) := fun p hp => by
    rcases Finset.mem_filter.1 hp with ⟨hp_off, hp_dist⟩; rcases Finset.mem_offDiag.1 hp_off with ⟨hp1, hp2, _⟩
    let q : Sym2 ℝ² := s(p.1, p.2)
    have hcases : (q.out.1 = p.1 ∧ q.out.2 = p.2) ∨ (q.out.1 = p.2 ∧ q.out.2 = p.1) := Sym2.eq_iff.1 (Quot.out_eq q)
    refine Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_sym2_iff.2 fun a ha => (Sym2.mem_iff.1 ha).elim (· ▸ hp1) (· ▸ hp2),
      hcases.elim (fun ⟨h1, h2⟩ => by rw [h1, h2]; exact hp_dist) (fun ⟨h1, h2⟩ => by rw [h1, h2, dist_comm]; exact hp_dist)⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hcases.elim (fun ⟨h1, h2⟩ => Or.inl (Prod.ext h1.symm h2.symm)) fun ⟨h1, h2⟩ => Or.inr (Prod.ext h2.symm h1.symm)
  calc _ ≤ (F_sym.biUnion fun q => ({q.out, q.out.swap} : Finset (ℝ² × ℝ²))).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ F_sym, ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ F_sym, 2 := Finset.sum_le_sum fun _ _ => (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * unitDistNum U := by simp [F_sym, unitDistNum, mul_comm]

private lemma exp_beats_poly {α A B : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (D : ℕ)
    (hle : ∀ k : ℕ, (1 + α) ^ k ≤ (A * (k : ℝ) + B) ^ D) : False := by
  set C := A * ((D + 1 : ℕ) : ℝ) + B + 1
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((C / α) ^ D / α))
  have hm1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm_th : (C / α) ^ D / α < m := (le_max_right _ _).trans_lt hm
  have hbern : ((m : ℝ) * α) ^ (D + 1) ≤ (1 + α) ^ ((D + 1) * m) := by
    have hb0 : 1 + (m : ℝ) * α ≤ (1 + α) ^ m := one_add_mul_le_pow (by linarith) m
    have hpow := pow_le_pow_left₀ (by positivity) (by linarith : (m : ℝ) * α ≤ (1 + α) ^ m) (D + 1)
    rwa [← pow_mul, mul_comm m (D + 1)] at hpow
  have hupper : (A * (((D + 1) * m : ℕ) : ℝ) + B) ^ D ≤ (C * m) ^ D :=
    pow_le_pow_left₀ (by positivity) (by dsimp [C]; push_cast; nlinarith) D
  have hcomb := hbern.trans ((hle ((D + 1) * m)).trans hupper)
  have hpos_αD : 0 < α ^ D := by positivity
  rw [show ((m : ℝ) * α) ^ (D + 1) = (m * α) * (α ^ D * (m : ℝ) ^ D) by rw [pow_succ]; ring, mul_pow, mul_comm (C ^ D)] at hcomb
  have hcancel : (m : ℝ) * α * α ^ D ≤ C ^ D := le_of_mul_le_mul_right (a := (m : ℝ) ^ D) (by linarith) (by positivity)
  have hmul2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hα).1 hm_th) hpos_αD
  rw [div_pow, div_mul_cancel₀ _ hpos_αD.ne'] at hmul2; linarith

end OMASawin

theorem OMA.solution : type_of% @Erdos90.sawin_lattice_reduction := by
  intro d hd R hR Λ ρ hρ hΛ π hπ S hS_norm hS_proj
  classical
  have hRm1 : 0 < R - 1 := by linarith
  have hR_pos : 0 < R := by linarith
  set c := ((1 : ℝ) - 1 / R) ^ (2 * d)
  have hc_eq : c = ((R - 1) / R) ^ (2 * d) := by dsimp [c]; congr 1; field_simp
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  let LB (w : E d) {r : ℝ} (hr : 0 < r) := latBall hd Λ hρ hΛ w hr
  have hLB : ∀ {w r} (hr : 0 < r) {v}, v ∈ LB w hr ↔ (v : E d) ∈ Metric.ball w r := fun hr => mem_latBall hd hρ hΛ hr
  have hexists_w : ∃ w : E d, 1 ≤ (LB w hR_pos).card ∧ c * ((LB w hR_pos).card : ℝ) ≤ ((LB w hRm1).card : ℝ) := by
    by_contra hno; push Not at hno
    set K := Nat.floor ((2 * R / ρ + 1) ^ (2 * d))
    have hcard_K (w : E d) : (LB w hR_pos).card ≤ K := Nat.le_floor (lat_card hd hρ hΛ w hR_pos _ fun v hv => (hLB hR_pos).1 hv)
    have hsub_in (w : E d) : LB w hRm1 ⊆ LB w hR_pos := fun v hv => (hLB hR_pos).2 (Metric.ball_subset_ball (by linarith) ((hLB hRm1).1 hv))
    let P : Finset (ℕ × ℕ) := (Finset.range (K + 1) ×ˢ Finset.Icc 1 K).filter fun ab => (ab.1 : ℝ) < c * ab.2
    have h0_ge1 : 1 ≤ (LB 0 hR_pos).card := Finset.card_pos.2 ⟨0, (hLB hR_pos).2 (by simp [hR_pos])⟩
    have hmemP (w : E d) (h1 : 1 ≤ (LB w hR_pos).card) : ((LB w hRm1).card, (LB w hR_pos).card) ∈ P :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by have := (Finset.card_le_card (hsub_in w)).trans (hcard_K w); omega),
        Finset.mem_Icc.2 ⟨h1, hcard_K w⟩⟩, hno w h1⟩
    let gaps : Finset ℝ := P.image fun ab => c * ab.2 - ab.1
    have hgaps_ne : gaps.Nonempty := Finset.Nonempty.image ⟨_, hmemP 0 h0_ge1⟩ _
    set ε := gaps.min' hgaps_ne
    have hε_pos : 0 < ε := by
      obtain ⟨ab, habP, heq⟩ := Finset.mem_image.1 (Finset.min'_mem gaps hgaps_ne); linarith [(Finset.mem_filter.1 habP).2]
    have hgap_all (w : E d) : ((LB w hRm1).card : ℝ) - c * (LB w hR_pos).card ≤ 0 := by
      by_cases h1 : 1 ≤ (LB w hR_pos).card
      · linarith [hno w h1]
      · have h0b : (LB w hR_pos).card = 0 := by omega
        have h0a : (LB w hRm1).card = 0 := by have := Finset.card_le_card (hsub_in w); omega
        simp [h0a, h0b]
    have hgap_neg (w : E d) (h1 : 1 ≤ (LB w hR_pos).card) : ((LB w hRm1).card : ℝ) - c * (LB w hR_pos).card ≤ -ε := by
      linarith [Finset.min'_le gaps _ (Finset.mem_image.2 ⟨_, hmemP w h1, rfl⟩)]
    set δ := min (R / 2) (ρ / 2); have hδ_pos : 0 < δ := by positivity
    have hV1 := vol_unit_pos d
    set α := ε * δ ^ (2 * d) / (R - 1) ^ (2 * d); have hα_pos : 0 < α := by positivity
    have hstep : ∀ {r_in : ℝ} (hr_in : 0 < r_in), (1 + α) * ((LB 0 hr_in).card : ℝ) ≤ ((LB 0 (by linarith : 0 < r_in + 2 * R)).card : ℝ) := fun {r_in} hr_in => by
      set M := r_in + R; have hr_out : 0 < r_in + 2 * R := by linarith
      let G_in := LB 0 hr_in; let G_out := LB 0 hr_out; let BM : Set (E d) := Metric.ball 0 M
      have hGin_sub : G_in ⊆ G_out := fun v hv => (hLB hr_out).2 (Metric.ball_subset_ball (by linarith) ((hLB hr_in).1 hv))
      have hBM_fin : volume BM ≠ ⊤ := measure_ball_lt_top.ne
      have hind (t : Set (E d)) (ht : MeasurableSet t) : IntegrableOn (t.indicator fun _ => (1 : ℝ)) BM volume :=
        (integrableOn_const (C := (1 : ℝ)) hBM_fin (by simp)).indicator ht
      have hsind (t : Set (E d)) (ht : MeasurableSet t) : ∫ x in BM, t.indicator (fun _ => (1 : ℝ)) x = volume.real (BM ∩ t) := by
        rw [setIntegral_indicator ht, setIntegral_const, smul_eq_mul, mul_one]
      let term (v : Λ) (w : E d) : ℝ := (Metric.ball (v : E d) (R - 1)).indicator (fun _ => 1) w - c * (Metric.ball (v : E d) R).indicator (fun _ => 1) w
      have hterm_int : ∀ v ∈ G_out, IntegrableOn (term v) BM volume := fun _ _ =>
        (hind _ measurableSet_ball).sub ((hind _ measurableSet_ball).const_mul c)
      let Uδ : Set (E d) := ⋃ v ∈ G_in, Metric.ball (v : E d) δ
      have hUδ_meas : MeasurableSet Uδ := Finset.measurableSet_biUnion G_in fun _ _ => measurableSet_ball
      have hUδ_sub : Uδ ⊆ BM := fun w hw => by
        simp only [Uδ, Set.mem_iUnion] at hw; rcases hw with ⟨v, hv_in, hw_v⟩
        rw [Metric.mem_ball]; linarith [Metric.mem_ball.1 ((hLB hr_in).1 hv_in), Metric.mem_ball.1 hw_v, min_le_left (R / 2) (ρ / 2), dist_triangle w (v : E d) 0]
      have hpw_upper : ∀ w ∈ BM, (∑ v ∈ G_out, term v w) ≤ -ε * Uδ.indicator (fun _ => (1 : ℝ)) w := fun w hw => by
        have hcount (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) : (∑ v ∈ G_out, (Metric.ball (v : E d) r).indicator (fun _ => (1 : ℝ)) w) = ((LB w hr).card : ℝ) := by
          have hsub_w : LB w hr ⊆ G_out := fun v hv => (hLB hr_out).2 (by
            rw [Metric.mem_ball]; linarith [Metric.mem_ball.1 ((hLB hr).1 hv), Metric.mem_ball.1 hw, dist_triangle (v : E d) w 0])
          rw [← Finset.sum_subset hsub_w]
          · rw [Finset.sum_congr rfl fun v hv => Set.indicator_of_mem (by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.1 ((hLB hr).1 hv)) _,
              Finset.sum_const, nsmul_eq_mul, mul_one]
          · exact fun v _ hv_not => Set.indicator_of_notMem (fun hw_in => hv_not ((hLB hr).2 (by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.1 hw_in))) _
        rw [show (∑ v ∈ G_out, term v w) = ((LB w hRm1).card : ℝ) - c * (LB w hR_pos).card by
          dsimp [term]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcount (R - 1) hRm1 (by linarith), hcount R hR_pos le_rfl]]
        by_cases hwU : w ∈ Uδ
        · rw [Set.indicator_of_mem hwU, mul_one]; simp only [Uδ, Set.mem_iUnion] at hwU; rcases hwU with ⟨v, _, hw_v⟩
          exact hgap_neg w (Finset.card_pos.2 ⟨v, (hLB hR_pos).2 (by rw [Metric.mem_ball, dist_comm]; linarith [Metric.mem_ball.1 hw_v, min_le_left (R / 2) (ρ / 2)])⟩)
        · rw [Set.indicator_of_notMem hwU, mul_zero]; exact hgap_all w
      have hint_le := setIntegral_mono_on (integrable_finsetSum G_out hterm_int) ((hind Uδ hUδ_meas).const_mul (-ε)) measurableSet_ball hpw_upper
      have hint_rhs : (∫ w in BM, -ε * Uδ.indicator (fun _ => (1 : ℝ)) w) = -(ε * δ ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1)) * G_in.card := by
        rw [integral_const_mul, hsind Uδ hUδ_meas, Set.inter_eq_right.2 hUδ_sub]
        have hdisj : (G_in : Set Λ).PairwiseDisjoint fun v : Λ => Metric.ball (v : E d) δ := fun v₁ _ v₂ _ hne =>
          Metric.ball_disjoint_ball (by
            have hcoe : ((v₁ - v₂ : Λ) : E d) = (v₁ : E d) - (v₂ : E d) := rfl
            rw [dist_eq_norm]; linarith [hcoe ▸ hΛ (v₁ - v₂) (sub_ne_zero.2 hne), min_le_right (R / 2) (ρ / 2)])
        have hc_vol : ∀ v ∈ G_in, volume.real (Metric.ball (v : E d) δ) = δ ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1) :=
          fun v _ => vol_ball hd (v : E d) hδ_pos.le
        rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball) fun _ _ => measure_ball_lt_top.ne,
          Finset.sum_congr rfl hc_vol, Finset.sum_const, nsmul_eq_mul]; ring
      have hint_lhs : -((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1)) * ((G_out.card : ℝ) - G_in.card) ≤ ∫ w in BM, ∑ v ∈ G_out, term v w := by
        rw [integral_finsetSum G_out hterm_int]
        have htv : ∀ v ∈ G_out, (∫ w in BM, term v w) = volume.real (BM ∩ Metric.ball (v : E d) (R - 1)) - c * volume.real (BM ∩ Metric.ball (v : E d) R) := fun v _ => by
          dsimp [term]; rw [integral_sub (hind _ measurableSet_ball) ((hind _ measurableSet_ball).const_mul c), integral_const_mul, hsind _ measurableSet_ball, hsind _ measurableSet_ball]
        rw [Finset.sum_congr rfl htv, ← Finset.sum_sdiff hGin_sub]
        have h_in_zero : ∀ v ∈ G_in, volume.real (BM ∩ Metric.ball (v : E d) (R - 1)) - c * volume.real (BM ∩ Metric.ball (v : E d) R) = 0 := fun v hv => by
          have hsubR : Metric.ball (v : E d) R ⊆ BM := fun z hz => by
            rw [Metric.mem_ball]; linarith [Metric.mem_ball.1 ((hLB hr_in).1 hv), Metric.mem_ball.1 hz, dist_triangle z (v : E d) 0]
          rw [Set.inter_eq_right.2 ((Metric.ball_subset_ball (by linarith)).trans hsubR), Set.inter_eq_right.2 hsubR,
            vol_ball hd (v : E d) hRm1.le, vol_ball hd (v : E d) hR_pos.le, hc_eq, div_pow]
          field_simp [(pow_pos hR_pos (2 * d)).ne']; ring
        rw [Finset.sum_congr rfl h_in_zero, Finset.sum_const_zero, add_zero]
        have h_bd_low : ∀ v ∈ G_out \ G_in, -((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1)) ≤
            volume.real (BM ∩ Metric.ball (v : E d) (R - 1)) - c * volume.real (BM ∩ Metric.ball (v : E d) R) := fun v _ => by
          have hle_R : volume.real (BM ∩ Metric.ball (v : E d) R) ≤ R ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1) := by
            rw [← vol_ball hd (v : E d) hR_pos.le]; exact measureReal_mono Set.inter_subset_right measure_ball_lt_top.ne
          have hcR : c * (R ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1)) = (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E d) 1) := by
            rw [hc_eq, div_pow]; field_simp [(pow_pos hR_pos (2 * d)).ne']
          nlinarith [mul_le_mul_of_nonneg_left hle_R hc_pos.le, measureReal_nonneg (μ := volume) (s := BM ∩ Metric.ball (v : E d) (R - 1))]
        have hsum_low := Finset.sum_le_sum h_bd_low
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum_low
        rw [Finset.card_sdiff_of_subset hGin_sub, Nat.cast_sub (Finset.card_le_card hGin_sub), mul_comm] at hsum_low
        exact hsum_low
      rw [hint_rhs] at hint_le
      have hdiv : ε * δ ^ (2 * d) * G_in.card ≤ (R - 1) ^ (2 * d) * ((G_out.card : ℝ) - G_in.card) := by nlinarith [hint_lhs.trans hint_le]
      have hα_mul : α * G_in.card ≤ (G_out.card : ℝ) - G_in.card := by dsimp [α]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have hrk_pos (k : ℕ) : 0 < ((2 * k + 1 : ℕ) : ℝ) * R := by positivity
    have hpow : ∀ k : ℕ, (1 + α) ^ k ≤ ((LB 0 (hrk_pos k)).card : ℝ) := fun k => by
      induction k with
      | zero => simp only [pow_zero, Nat.mul_zero, zero_add, Nat.cast_one, one_mul]; exact_mod_cast h0_ge1
      | succ k ih =>
        have hst := hstep (hrk_pos k)
        have hrad : ((2 * k + 1 : ℕ) : ℝ) * R + 2 * R = ((2 * (k + 1) + 1 : ℕ) : ℝ) * R := by push_cast; ring
        rw [show (LB 0 (by linarith [hrk_pos k] : 0 < ((2 * k + 1 : ℕ) : ℝ) * R + 2 * R)).card = (LB 0 (hrk_pos (k + 1))).card by
          congr 1; ext v; rw [hLB, hLB, hrad]] at hst
        rw [pow_succ, mul_comm ((1 + α) ^ k)]; exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hst
    refine exp_beats_poly hα_pos (A := 4 * R / ρ) (B := 2 * R / ρ + 1) (by positivity) (by positivity) (2 * d) fun k => ?_
    have h2 := lat_card hd hρ hΛ 0 (hrk_pos k) _ fun v hv => (hLB (hrk_pos k)).1 hv
    have h3 : (2 * (((2 * k + 1 : ℕ) : ℝ) * R) / ρ + 1) ^ (2 * d) = (4 * R / ρ * k + (2 * R / ρ + 1)) ^ (2 * d) := by
      congr 1; push_cast; field_simp; ring
    linarith [hpow k]
  obtain ⟨w, hw_pos, hw_ratio⟩ := hexists_w
  let A := LB w hR_pos; let A_in := LB w hRm1; let U : Finset ℝ² := A.image fun v : Λ => π v
  have hU_card : U.card = A.card := Finset.card_image_of_injective A hπ
  refine ⟨U, hU_card ▸ hw_pos, hU_card ▸ lat_card hd hρ hΛ w hR_pos A fun v hv => (hLB hR_pos).1 hv, ?_⟩
  have hpairs : A_in.card * S.card ≤ (U.offDiag.filter fun p : ℝ² × ℝ² => dist p.1 p.2 = 1).card := by
    let pairMap : Λ × Λ → ℝ² × ℝ² := fun vs => (π (vs.1 + vs.2), π vs.1)
    have hinj : Set.InjOn pairMap ((A_in ×ˢ S : Finset (Λ × Λ)) : Set (Λ × Λ)) := fun vs1 _ vs2 _ heq => by
      have hv1 : vs1.1 = vs2.1 := hπ (congrArg Prod.snd heq)
      exact Prod.ext hv1 (add_left_cancel (hv1 ▸ hπ (congrArg Prod.fst heq)))
    rw [← Finset.card_product, ← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨vs, hvs, rfl⟩ := Finset.mem_image.1 hp; rcases Finset.mem_product.1 hvs with ⟨hv1_in, hsS⟩
    have hv1_ball := Metric.mem_ball.1 ((hLB hRm1).1 hv1_in)
    have hv1_A : vs.1 ∈ A := (hLB hR_pos).2 (by rw [Metric.mem_ball]; linarith)
    have hv2_A : vs.1 + vs.2 ∈ A := (hLB hR_pos).2 (by
      rw [Metric.mem_ball, dist_eq_norm, show (((vs.1 + vs.2 : Λ) : E d) - w) = ((vs.1 : E d) - w) + (vs.2 : E d) by push_cast; abel]
      rw [dist_eq_norm] at hv1_ball; linarith [norm_add_le ((vs.1 : E d) - w) (vs.2 : E d), hS_norm vs.2 hsS])
    have hdist1 : dist (π (vs.1 + vs.2)) (π vs.1) = 1 := by rw [dist_eq_norm, map_add, add_sub_cancel_left]; exact hS_proj vs.2 hsS
    refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨Finset.mem_image.2 ⟨vs.1 + vs.2, hv2_A, rfl⟩,
      Finset.mem_image.2 ⟨vs.1, hv1_A, rfl⟩, fun heq => by dsimp [pairMap] at heq; rw [heq, dist_self] at hdist1; norm_num at hdist1⟩, hdist1⟩
  have hreal_le : (A_in.card : ℝ) * S.card ≤ 2 * unitDistNum U := by exact_mod_cast hpairs.trans (ord_le_two U)
  rw [hU_card]
  calc c * (S.card : ℝ) * A.card = c * (A.card : ℝ) * S.card := by ring
    _ ≤ (A_in.card : ℝ) * S.card := mul_le_mul_of_nonneg_right hw_ratio (Nat.cast_nonneg _)
    _ ≤ 2 * unitDistNum U := hreal_le
