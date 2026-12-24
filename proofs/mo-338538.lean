import OMAStatements.S_mo_338538

open OMA.S_mo_338538
open Set Metric AddCircle

namespace OMA.P_mo_338538

universe u v

lemma upper (P a b : ℝ) : dist (a : AddCircle P) b ≤ |a-b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma exactDist {P a b : ℝ} (hP : 0 < P) (h : |a-b| ≤ P/2) :
    dist (a : AddCircle P) b = |a-b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff P hP.ne').2 (by simpa [abs_of_pos hP] using h)

lemma liftNear (P : ℝ) [Fact (0 < P)] (x : AddCircle P) :
    ∃ a : ℝ, (a : AddCircle P) = x ∧ |a| = ‖x‖ ∧ |a| ≤ P/2 := by
  let a := AddCircle.equivIco P (-P/2) x
  have hP : 0 < P := Fact.out
  have ha : |(a : ℝ)| ≤ P/2 := abs_le.mpr ⟨by linarith [a.2.1], by linarith [a.2.2]⟩
  have hx : ((a : ℝ) : AddCircle P) = x := AddCircle.coe_equivIco
  exact ⟨a, hx, by rw [← hx]; exact ((AddCircle.norm_coe_eq_abs_iff P hP.ne').2
    (by simpa [abs_of_pos hP] using ha)).symm, ha⟩

lemma alex (P : ℝ) [Fact (0 < P)] : IsAlexandrov (AddCircle P) 1 := by
  have hp : 0 < P := Fact.out
  refine ⟨inferInstance, inferInstance, ?_, ⟨0, le_rfl, ?_⟩, ?_⟩
  · intro x y
    obtain ⟨a, ha, hn, hb⟩ := liftNear P (y-x)
    refine ⟨fun t => x + ((t*a : ℝ) : AddCircle P), by simp [AddCircle.coe_zero],
      by simp [ha], ?_⟩
    intro s hs t ht
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
    have hst : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have H : |s*a-t*a| ≤ |P|/2 := by
      rw [← sub_mul, abs_mul, abs_of_pos hp]
      nlinarith [abs_nonneg (s-t), abs_nonneg a]
    rw [(AddCircle.norm_coe_eq_abs_iff P hp.ne').2 H, ← sub_mul, abs_mul, hn, ← dist_eq_norm, dist_comm]
  · intro p x y z t ht ht' hx hy
    simp only [if_pos rfl, if_true]
    obtain ⟨a, ha, han, _⟩ := liftNear P (x-z)
    obtain ⟨b, hb, hbn, _⟩ := liftNear P (y-z)
    obtain ⟨c, hc, hcn, _⟩ := liftNear P (p-z)
    have H (v w : AddCircle P) (r s : ℝ) (hr : (r : AddCircle P) = v-z)
        (hs : (s : AddCircle P) = w-z) : dist v w ≤ |r-s| := by
      have h := upper P r s
      rw [hr, hs, dist_eq_norm] at h
      rw [dist_eq_norm]
      convert h using 2 <;> abel
    have eax : |a| = t * dist x y := by rw [han, ← dist_eq_norm, hx]
    have eby : |b| = (1-t) * dist x y := by rw [hbn, ← dist_eq_norm, dist_comm y z, hy]
    have ecz : |c| = dist p z := by rw [hcn, ← dist_eq_norm]
    have hab := H x y a b ha hb
    have hpa := H p x c a hc ha
    have hpb := H p y c b hc hb
    have ha2 : dist p x ^ 2 ≤ (c-a)^2 := by nlinarith [sq_abs (c-a), dist_nonneg (x := p) (y := x), abs_nonneg (c-a)]
    have hb2 : dist p y ^ 2 ≤ (c-b)^2 := by nlinarith [sq_abs (c-b), dist_nonneg (x := p) (y := y), abs_nonneg (c-b)]
    have hc2 : dist p z ^ 2 = c^2 := by rw [← ecz, sq_abs]
    have hcases : (a = t * dist x y ∧ b = -(1-t)*dist x y) ∨
        (a = -t * dist x y ∧ b = (1-t)*dist x y) := by
      rcases le_total 0 (a-b) with h|h
      · rw [abs_of_nonneg h] at hab
        left
        constructor <;> linarith [le_abs_self a, neg_le_abs b]
      · rw [abs_of_nonpos h] at hab
        right
        constructor <;> linarith [neg_le_abs a, le_abs_self b]
    have h1 := mul_le_mul_of_nonneg_left ha2 (sub_nonneg.mpr ht')
    have h2 := mul_le_mul_of_nonneg_left hb2 ht
    rcases hcases with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
      rw [ha'] at h1 <;> rw [hb'] at h2 <;> nlinarith [h1, h2]
  · have hl : LipschitzWith 1 (fun a : ℝ => (a : AddCircle P)) :=
      LipschitzWith.of_dist_le_mul (by intro a b; simpa [Real.dist_eq] using upper P a b)
    have hu := hl.dimH_range_le
    rw [show range (fun a : ℝ => (a : AddCircle P)) = univ from
      range_eq_univ.mpr QuotientAddGroup.mk_surjective, Real.dimH_univ] at hu
    let I := Icc (0 : ℝ) (P/2)
    have hIs : Isometry (fun a : I => ((a : ℝ) : AddCircle P)) :=
      Isometry.of_dist_eq (by intro a b; exact exactDist hp (abs_le.mpr ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩))
    have hd := hIs.dimH_image (univ : Set I)
    have hd' := (isometry_subtype_coe : Isometry (Subtype.val : I → ℝ)).dimH_image (univ : Set I)
    rw [image_univ, Subtype.range_coe] at hd'
    have hI : dimH I = 1 := by
      dsimp [I]
      rw [← segment_eq_Icc (by linarith : (0:ℝ) ≤ P/2)]
      exact Real.dimH_segment (by linarith)
    have H := dimH_mono (subset_univ ((fun a : I => ((a : ℝ) : AddCircle P)) '' univ))
    rw [hd, ← hd', hI] at H
    simpa only [Nat.cast_one] using le_antisymm hu H

lemma noInj (f : AddCircle (2:ℝ) → ℝ) (hf : Continuous f) (hi : Function.Injective f) : False := by
  letI : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩
  let g := fun a : ℝ => f (a : AddCircle (2:ℝ))
  have hg : Continuous g := hf.comp (AddCircle.continuous_mk' 2)
  have h02 : g 0 = g 2 := by simp [g, AddCircle.coe_zero, AddCircle.coe_period]
  have h01 : g 0 ≠ g 1 := by
    intro h
    have h' := hi h
    have h'' := exactDist (P := 2) (a := 0) (b := 1) (by norm_num) (by norm_num)
    rw [h', dist_self] at h''
    norm_num at h''
  let m := (g 0 + g 1)/2
  have hm : m ∈ uIcc (g 0) (g 1) := by
    rw [mem_uIcc]
    rcases le_total (g 0) (g 1) with h|h
    · left; dsimp [m]; constructor <;> linarith
    · right; dsimp [m]; constructor <;> linarith
  obtain ⟨a, ha, hga⟩ := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) hg.continuousOn hm
  obtain ⟨b, hb, hgb⟩ := intermediate_value_uIcc (a := (1:ℝ)) (b := 2) hg.continuousOn (by rw [← h02, uIcc_comm]; exact hm)
  rw [uIcc_of_le (by norm_num)] at ha hb
  have ha' : a ≠ 1 := by intro h; rw [h] at hga; apply h01; dsimp [m] at hga; linarith
  have hb' : b ≠ 2 := by intro h; rw [h, ← h02] at hgb; apply h01; dsimp [m] at hgb; linarith
  have he := hi (hga.trans hgb.symm)
  have he' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (2:ℝ)) (a := 0)
    (x := a) (y := b) ⟨ha.1, by linarith [ha.2]⟩ ⟨by linarith [hb.1], by simpa using lt_of_le_of_ne hb.2 hb'⟩).mp he
  linarith [lt_of_le_of_ne ha.2 ha', hb.1]

lemma ballNo (P : ℝ) (hp : 2 < P) :
    ¬ Nonempty (closedBall (0 : AddCircle P) 1 ≃ₜ closedBall (0 : AddCircle (2:ℝ)) 1) := by
  letI : Fact (0 < P) := ⟨by linarith⟩
  rintro ⟨e⟩
  let j : AddCircle (2:ℝ) → closedBall (0 : AddCircle (2:ℝ)) 1 :=
    fun x => ⟨x, by rw [AddCircle.closedBall_eq_univ_of_half_period_le 2 (by norm_num) _ (by norm_num)]; trivial⟩
  let f := fun x : AddCircle (2:ℝ) => ((AddCircle.equivIco P (-P/2) (e.symm (j x)).val) : ℝ)
  apply noInj f
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply continuousAt_subtype_val.comp
    apply ContinuousAt.comp (AddCircle.continuousAt_equivIco P (-P/2) ?_)
    · exact (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.subtype_mk _))).continuousAt
    · intro H
      have hh := (e.symm (j x)).property
      rw [Metric.mem_closedBall, H, dist_eq_norm, sub_zero, show -P/2 = -(P/2) by ring, AddCircle.coe_neg, norm_neg,
        AddCircle.norm_half_period_eq, abs_of_pos (by linarith : 0 < P)] at hh
      linarith
  · intro x y h
    have H := (AddCircle.equivIco P (-P/2)).injective (Subtype.ext h)
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext H))

lemma alexLift (P : ℝ) [Fact (0 < P)] : IsAlexandrov (ULift.{u} (AddCircle P)) 1 := by
  obtain ⟨_, _, hg, ⟨k, hk, hc⟩, hd⟩ := alex P
  refine ⟨inferInstance, inferInstance, ?_, ⟨k, hk, ?_⟩, ?_⟩
  · intro x y
    obtain ⟨g, h0, h1, hg'⟩ := hg x.down y.down
    exact ⟨fun t => ULift.up (g t), by simpa [h0], by simpa [h1], hg'⟩
  · intro p x y z t ht ht' hx hy
    exact hc p.down x.down y.down z.down t ht ht' hx hy
  · have hI : Isometry (ULift.down : ULift.{u} (AddCircle P) → AddCircle P) :=
      Isometry.of_dist_eq fun _ _ => rfl
    have H := hI.dimH_image univ
    rw [image_univ, range_eq_univ.mpr ULift.down_surjective, hd] at H
    exact H.symm

lemma ballLift (P : ℝ) :
    Nonempty (closedBall (ULift.up (0 : AddCircle P) : ULift.{u} (AddCircle P)) 1 ≃ₜ
      closedBall (0 : AddCircle P) 1) :=
  ⟨Homeomorph.ulift.subtype (fun _ => Iff.rfl)⟩

lemma finalCounter : ¬ (type_of% @OMA.S_mo_338538.main.{u,v}) := by
  intro h
  let c (i : ℕ) : ℝ := 1 + 1 / ((i:ℝ)+1)
  have hc (i : ℕ) : 1 < c i := by
    have : 0 < 1 / ((i:ℝ)+1) := by positivity
    dsimp [c]; linarith
  let P (i : ℕ) := c i * 2
  have hp (i : ℕ) : 2 < P i := by dsimp [P]; linarith [hc i]
  have HA (i : ℕ) : IsAlexandrov (ULift.{u} (AddCircle (P i))) 1 := by
    letI : Fact (0 < P i) := ⟨by linarith [hp i]⟩
    exact alexLift _
  letI : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩
  have HG : PointedGHConverges (fun i => ULift.{u} (AddCircle (P i))) (fun _ => ULift.up 0)
      (ULift.{v} (AddCircle (2:ℝ))) (ULift.up 0) := by
    intro r ε hr he
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt he
    refine ⟨N, fun i hi => ?_⟩
    refine ⟨fun x y => ∃ a : ℝ, (↑(c i*a) : AddCircle (P i)) = x.down ∧ (a : AddCircle (2:ℝ)) = y.down,
      ⟨0, by simp [AddCircle.coe_zero]⟩, ?_, ?_, ?_⟩
    · intro x _
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x.down
      exact ⟨ULift.up (↑(a / c i) : AddCircle (2:ℝ)), a / c i,
        by rw [mul_div_cancel₀ _ (by linarith [hc i])]; exact ha, rfl⟩
    · intro y _
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective y.down
      exact ⟨ULift.up (↑(c i * a) : AddCircle (P i)), a, rfl, ha⟩
    · rintro x x' y y' ⟨a, ha, hb⟩ ⟨b, hc', hd⟩
      change |dist x.down x'.down - dist y.down y'.down| < ε
      rw [← ha, ← hb, ← hc', ← hd, dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub,
        ← AddCircle.coe_sub, ← mul_sub]
      change |‖(↑(c i*(a-b)) : AddCircle (c i*2))‖ - ‖(↑(a-b) : AddCircle (2:ℝ))‖| < ε
      rw [AddCircle.norm_coe_mul, abs_of_pos (by linarith [hc i] : 0 < c i), ← sub_one_mul,
        abs_mul, abs_of_nonneg (by linarith [hc i] : 0 ≤ c i - 1), abs_norm]
      have hb : ‖(↑(a-b) : AddCircle (2:ℝ))‖ ≤ 1 := by
        simpa using AddCircle.norm_le_half_period 2 (by norm_num) (x := (↑(a-b) : AddCircle (2:ℝ)))
      have hn : (c i - 1) < ε := by
        dsimp [c]
        have hle : 1 / ((i:ℝ)+1) ≤ 1 / ((N:ℝ)+1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hi.le 1)
        linarith
      nlinarith [mul_nonneg (by linarith [hc i] : 0 ≤ c i - 1) (sub_nonneg.mpr hb)]
  obtain ⟨N, hN⟩ := h 1 (fun i => ULift.{u} (AddCircle (P i))) (fun _ => ULift.up 0)
    (ULift.{v} (AddCircle (2:ℝ))) (ULift.up 0) HA (alexLift 2) HG 1 (by norm_num)
  obtain ⟨e⟩ := hN (N+1) (by omega)
  obtain ⟨e₁⟩ := ballLift.{u} (P (N+1))
  obtain ⟨e₂⟩ := ballLift.{v} 2
  exact ballNo (P (N+1)) (hp _) ⟨e₁.symm.trans (e.trans e₂)⟩

end OMA.P_mo_338538

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338538.main) :=
  OMA.P_mo_338538.finalCounter
