import OMAStatements.S_mo_370111

open Set
open scoped BigOperators

namespace OMA.PerimeterProof

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def mix (U V : Plane) (t : ℝ) : Plane := (1-t) • U + t • V
noncomputable def score (U V R S : Plane) : ℝ := dist U R + dist V R + 2 * dist R S
noncomputable def bound (U V W : Plane) : ℝ := dist U W + dist V W

def Low (U V W R : Plane) : Prop := ∃ S ∈ segment ℝ U V, score U V R S < bound U V W
def High (U V W R : Plane) : Prop := bound U V W < score U V R U ∨ bound U V W < score U V R V
def Good (U V W R : Plane) : Prop := Low U V W R ∧ High U V W R

def Inside (U V W R : Plane) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=1 ∧ R = a • U + b • V + c • W

def Works (U V W : Plane) : Prop :=
  ∃ R, Inside U V W R ∧ Good U V W R ∧ Good V W U R ∧ Good W U V R

def Off (U V W : Plane) : Prop := W ∉ affineSpan ℝ ({U,V} : Set Plane)
def FlatFree (U V W : Plane) : Prop := Off V W U ∧ Off W U V ∧ Off U V W

lemma off_symm {U V W : Plane} (h : Off U V W) : Off V U W := by
  simpa only [Off, Set.pair_comm] using h

lemma flat_rot {U V W : Plane} (h : FlatFree U V W) : FlatFree V W U := ⟨h.2.1,h.2.2,h.1⟩
lemma flat_swap {U V W : Plane} (h : FlatFree U V W) : FlatFree V U W :=
  ⟨off_symm h.2.1,off_symm h.1,off_symm h.2.2⟩

lemma off_ne {U V W : Plane} (h : Off U V W) : W ≠ U := by
  intro he
  subst W
  exact h (left_mem_affineSpan_pair ℝ U V)

lemma tri_lt {U V R : Plane} (h : Off U V R) : dist U V < dist U R + dist R V := by
  refine lt_of_le_of_ne (dist_triangle _ _ _) ?_
  intro he
  exact h (dist_add_dist_eq_iff.mp he.symm).mem_affineSpan

lemma inside_off {U V W R : Plane} (h : Off U V W) (hi : Inside U V W R) : Off U V R := by
  obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := hi
  intro hR
  let L := affineSpan ℝ ({U,V} : Set Plane)
  have hU : U ∈ L := left_mem_affineSpan_pair ℝ U V
  have hV : V ∈ L := right_mem_affineSpan_pair ℝ U V
  have hm := L.smul_vsub_vadd_mem (-b) hV hU hR
  have he : (-b) • (V-U) + (a • U + b • V + c • W) - U = c • (W-U) := by
    rw [show a = 1-b-c by linarith]
    module
  have hn := L.smul_vsub_vadd_mem c⁻¹ hm hU hU
  change c⁻¹ • ((-b) • (V-U) + (a • U + b • V + c • W) - U) + U ∈ L at hn
  rw [he, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, sub_add_cancel] at hn
  exact h hn

lemma low_symm (U V W R : Plane) : Low U V W R ↔ Low V U W R := by
  simp only [Low, score, bound, segment_symm ℝ V U, add_comm (dist V R), add_comm (dist V W)]

lemma good_symm (U V W R : Plane) : Good U V W R ↔ Good V U W R := by
  simp only [Good, High, low_symm V U W R, score, bound, add_comm (dist V R), add_comm (dist V W)]
  tauto

lemma inside_rot {U V W R : Plane} (h : Inside U V W R) : Inside V W U R := by
  obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := h
  exact ⟨b,c,a,hb,hc,ha,by linarith,by abel⟩

lemma inside_swap {U V W R : Plane} (h : Inside U V W R) : Inside V U W R := by
  obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := h
  exact ⟨b,a,c,hb,ha,hc,by linarith,by abel⟩

lemma works_rot {U V W : Plane} (h : Works U V W) : Works V W U := by
  obtain ⟨R,hR,h1,h2,h3⟩ := h
  exact ⟨R,inside_rot hR,h2,h3,h1⟩

lemma works_swap {U V W : Plane} (h : Works U V W) : Works V U W := by
  obtain ⟨R,hR,h1,h2,h3⟩ := h
  exact ⟨R,inside_swap hR,(good_symm ..).mp h1,(good_symm ..).mp h3,(good_symm ..).mp h2⟩

lemma inside_move {U V W R : Plane} (h : Inside U V W R)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : Inside U V W (mix R W t) := by
  obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := h
  have hp : 0 < 1-t := sub_pos.mpr ht'
  refine ⟨(1-t)*a,(1-t)*b,(1-t)*c+t,mul_pos hp ha,mul_pos hp hb,
    add_pos_of_pos_of_nonneg (mul_pos hp hc) ht, ?_, ?_⟩
  · linear_combination (1-t)*hs
  · unfold mix
    module

lemma mixed_dist (U V W Z : Plane) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (mix U V t) (mix W Z t) ≤ (1-t) * dist U W + t * dist V Z := by
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h : mix U V t - mix W Z t = (1-t) • (U-W) + t • (V-Z) := by
    unfold mix
    module
  rw [dist_eq_norm, h, dist_eq_norm U W, dist_eq_norm V Z]
  exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg h₀,
    Real.norm_of_nonneg ht.1])

lemma mix_self (U : Plane) (t : ℝ) : mix U U t = U := by unfold mix; module

lemma low_move {U V W R X : Plane} (h : Low U V W R) (hx : X ∈ segment ℝ U V)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : Low U V W (mix R X t) := by
  obtain ⟨S, hS, hle⟩ := h
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
  refine ⟨mix S X t, (convex_segment (𝕜 := ℝ) U V) hS hx (sub_nonneg.mpr ht.2.le) ht.1
    (by ring), ?_⟩
  have hU := mixed_dist U U R X t ht'
  have hV := mixed_dist V V R X t ht'
  rw [mix_self] at hU hV
  have hD := mixed_dist R X S X t ht'
  have hX := (mem_segment_iff_wbtw.mp hx).dist_add_dist
  have hB : dist U V ≤ bound U V W := by
    unfold bound
    rw [dist_comm V W]
    exact dist_triangle U W V
  have hh := mul_lt_mul_of_pos_left hle (sub_pos.mpr ht.2)
  have hbb := mul_le_mul_of_nonneg_left hB ht.1
  rw [dist_comm V X] at hV
  simp only [dist_self, mul_zero, add_zero] at hD
  unfold score at hh ⊢
  linarith only [hU, hV, hD, congrArg (fun v : ℝ => t*v) hX, hh, hbb]

lemma norm_combo_strict {U V W : Plane} {b c : ℝ} (hne : U ≠ V) (hoff : Off U V W)
    (hb : 0 < b) (hc : 0 < c) : ‖b • (U-V) + c • (U-W)‖ < b*dist U V+c*dist U W := by
  have hn : ¬ SameRay ℝ (b • (U-V)) (c • (U-W)) := by
    intro hr
    have h1 : b • (U-V) ≠ 0 := smul_ne_zero hb.ne' (sub_ne_zero.mpr hne)
    have h2 : c • (U-W) ≠ 0 := smul_ne_zero hc.ne' (sub_ne_zero.mpr (off_ne hoff).symm)
    obtain ⟨r,s,hr,hs,he⟩ := hr.exists_pos h1 h2
    have hsc : s*c ≠ 0 := (mul_pos hs hc).ne'
    rw [smul_smul, smul_smul] at he
    have hv1 : (s*c) • (W-U) = (r*b) • (V-U) := by
      rw [← neg_sub U W, ← neg_sub U V, smul_neg, smul_neg, he]
    have hv : W = ((r*b)/(s*c)) • (V-U) + U := by
      calc
        W = (s*c)⁻¹ • ((s*c) • (W-U)) + U := by
          rw [smul_smul, inv_mul_cancel₀ hsc, one_smul, sub_add_cancel]
        _ = (s*c)⁻¹ • ((r*b) • (V-U)) + U := by rw [hv1]
        _ = _ := by rw [smul_smul, div_eq_mul_inv, mul_comm ((s*c)⁻¹)]
    apply hoff
    rw [hv]
    exact smul_vsub_vadd_mem_affineSpan_pair _ _ _
  simpa only [norm_smul, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
    using norm_add_lt_of_not_sameRay hn

lemma combo_sub (U V W : Plane) (a b c : ℝ) (hs : a+b+c=1) :
    U - (a • U + b • V + c • W) = b • (U-V) + c • (U-W) := by
  conv_lhs => congr; · rw [← one_smul ℝ U, ← hs]
  module

lemma dist_combo (U V W : Plane) (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c=1) : dist U (a • U + b • V + c • W) ≤ b*dist U V+c*dist U W := by
  rw [dist_eq_norm, combo_sub U V W a b c hs, dist_eq_norm U V, dist_eq_norm U W]
  exact (norm_add_le _ _).trans (by rw [norm_smul,norm_smul,Real.norm_of_nonneg hb,
    Real.norm_of_nonneg hc])

lemma low_cap {U V W : Plane} {x y z a b c : ℝ}
    (hUV : dist U V = x+y) (hUW : dist U W = x+z) (hVW : dist V W = y+z)
    (hne : U ≠ V) (hoff : Off U V W)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hs : a+b+c=1)
    (hcap : c*(2*z+x) ≤ z) : Low U V W (a • U + b • V + c • W) := by
  let R := a • U + b • V + c • W
  let X := (a+c) • U + b • V
  have hX : X ∈ segment ℝ U V := ⟨a+c,b,by positivity,hb.le,by linarith,rfl⟩
  have hU : dist U R < b*dist U V+c*dist U W := by
    change dist U (a • U + b • V + c • W) < _
    rw [dist_eq_norm, combo_sub U V W a b c hs]
    exact norm_combo_strict hne hoff hb hc
  have hV : dist V R ≤ a*dist V U+c*dist V W := by
    simpa only [R, add_comm (b • V) (a • U)] using dist_combo V U W b a c ha hc.le (by linarith)
  have he : R-X = c • (W-U) := by dsimp [R,X]; module
  have hd : dist R X = c * dist U W := by
    rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hc.le, ← dist_eq_norm, dist_comm W U]
  rw [hUV,hUW] at hU
  rw [dist_comm V U,hUV,hVW] at hV
  rw [hUW] at hd
  refine ⟨X,hX,?_⟩
  change score U V R X < bound U V W
  unfold score bound
  rw [hUW,hVW]
  nlinarith only [hU,hV,hd,hcap, congrArg (fun v : ℝ => v*(x+y)) hs]

lemma not_high_low {U V W R : Plane} (hne : U ≠ V) (h : ¬ High U V W R) : Low U V W R := by
  by_cases hU : score U V R U < bound U V W
  · exact ⟨U,left_mem_segment ℝ U V,hU⟩
  by_cases hV : score U V R V < bound U V W
  · exact ⟨V,right_mem_segment ℝ U V,hV⟩
  have eu := le_antisymm (le_of_not_gt fun k => h (Or.inl k)) (le_of_not_gt hU)
  have ev := le_antisymm (le_of_not_gt fun k => h (Or.inr k)) (le_of_not_gt hV)
  have eqd : dist U R = dist V R := by
    unfold score at eu ev
    rw [dist_comm R U] at eu
    rw [dist_comm R V] at ev
    linarith
  refine ⟨mix U V (1/2), ⟨1-1/2,1/2,by norm_num,by norm_num,by ring,rfl⟩, ?_⟩
  have hh : dist (mix U V (1/2)) R < dist U R := by
    have he : mix U V (1/2) - R = (1-1/2 : ℝ) • (U-R) + (1/2 : ℝ) • (V-R) := by
      unfold mix
      module
    rw [dist_eq_norm, he]
    apply norm_combo_lt_of_ne
    · rw [← dist_eq_norm]
    · rw [← dist_eq_norm, eqd]
    · exact fun k => hne (sub_left_inj.mp k)
    · norm_num
    · norm_num
    · ring
  unfold score at eu ⊢
  rw [dist_comm R (mix U V (1/2)), dist_comm R U] at *
  linarith

lemma largest_high {A B C R : Plane} {x y z : ℝ} (hAB : dist A B = x+y)
    (hAC : dist A C = x+z) (hBC : dist B C = y+z) (hxy : x ≤ y) (hyz : y ≤ z)
    (hR : Off B C R) : High B C A R := by
  have h := tri_lt hR
  rw [dist_comm R C,hBC] at h
  have hB : dist B A = x+y := (dist_comm B A).trans hAB
  have hC : dist C A = x+z := (dist_comm C A).trans hAC
  rcases le_total (dist B R) (dist C R) with hle | hle
  · apply Or.inr
    unfold bound score
    rw [hB,hC,dist_comm R C]
    linarith
  · apply Or.inl
    unfold bound score
    rw [hB,hC,dist_comm R B]
    linarith

lemma endpoint_sum {U V W R : Plane} (h : Off U W R) :
    bound U V W + bound W V U < score U V R U + score W V R W := by
  have h₁ := tri_lt h
  have h₂ := dist_triangle U R V
  have h₃ := dist_triangle W R V
  rw [dist_comm R V] at h₂ h₃
  rw [dist_comm R W] at h₁
  unfold score bound
  rw [dist_comm W U,dist_comm R U,dist_comm R W,dist_comm V W,dist_comm V U]
  linarith

lemma open_low (U V W : Plane) : IsOpen {R | Low U V W R} := by
  apply isOpen_iff_eventually.mpr
  intro R h
  obtain ⟨S,hS,hs⟩ := h
  have hc : Continuous (fun P => score U V P S) := by unfold score; fun_prop
  have hh := (isOpen_lt hc (continuous_const (y := bound U V W))).mem_nhds hs
  filter_upwards [hh] with P hP
  exact ⟨S,hS,hP⟩

lemma path_step {U V W R : Plane} (hUV : U ≠ V) (hUW : U ≠ W)
    (hoff : Off U W V) (hi : Inside U V W R) (hn : ¬ High U V W R) :
    ∃ t ∈ Ico (0 : ℝ) 1, Good U V W (mix R W t) ∧ High W V U (mix R W t) := by
  let P := {t : ℝ | High U V W (mix R W t)}
  let Q := {t : ℝ | Low U V W (mix R W t) ∧ bound W V U < score W V (mix R W t) W}
  have hc (A B X : Plane) : Continuous (fun t => score A B (mix R W t) X) := by
    unfold score mix
    fun_prop
  have hp : IsOpen P := (isOpen_lt continuous_const (hc U V U)).union (isOpen_lt continuous_const (hc U V V))
  have hq : IsOpen Q := ((open_low U V W).preimage (show Continuous (mix R W) by unfold mix; fun_prop)).inter
    (isOpen_lt continuous_const (hc W V W))
  have h1 : (1 : ℝ) ∈ P := by
    apply Or.inl
    have hd := dist_pos.mpr hUW
    simp only [mix, sub_self, zero_smul, one_smul, zero_add, score, bound, dist_comm W U]
    linarith
  have hcover {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htp : t ∉ P) : t ∈ Q := by
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun e => htp (e ▸ h1))
    have hI : Inside U W V (mix R W t) := inside_rot (inside_swap (inside_move hi ht.1 ht1))
    have hs := endpoint_sum (V := V) (inside_off hoff hI)
    have hle : score U V (mix R W t) U ≤ bound U V W := le_of_not_gt (fun h => htp (Or.inl h))
    exact ⟨not_high_low hUV htp, by linarith⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0p : (0 : ℝ) ∉ P := by simpa [P,mix] using hn
  have hs : IsPreconnected (Icc (0 : ℝ) 1) := (convex_Icc _ _).isPreconnected
  obtain ⟨t,ht,htp,htq⟩ := hs P Q hp hq (fun t ht => or_iff_not_imp_left.mpr (hcover ht))
    ⟨1,⟨zero_le_one,le_rfl⟩,h1⟩ ⟨0,h0,hcover h0 h0p⟩
  have htq' : Low U V W (mix R W t) ∧ bound W V U < score W V (mix R W t) W := htq
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    obtain ⟨S,_,hS⟩ := htq'.1
    have hd : 0 ≤ dist W S := dist_nonneg
    simp only [mix, sub_self, zero_smul, one_smul, zero_add, score, bound] at hS
    linarith
  exact ⟨t,⟨ht.1,ht1⟩,⟨htq'.1,htp⟩,Or.inl htq'.2⟩

lemma ordered_works {A B C : Plane} {x y z : ℝ} (hAB : dist A B = x+y)
    (hAC : dist A C = x+z) (hBC : dist B C = y+z)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hf : FlatFree A B C) : Works A B C := by
  have hy : 0 < y := hx.trans_le hxy
  have hBA : dist B A = y+x := by rw [dist_comm B A,hAB,add_comm]
  have hCA : dist C A = z+x := by rw [dist_comm C A,hAC,add_comm]
  have hCB : dist C B = z+y := by rw [dist_comm C B,hBC,add_comm]
  have hd : 0 < 2*y+x := by positivity
  let a := x/(2*y+x)
  let b := y/(2*y+x)
  have ha : 0 < a := div_pos hx hd
  have hb : 0 < b := div_pos hy hd
  have hs : a+b+b=1 := by dsimp [a,b]; field_simp; ring
  let R := a • A + b • B + b • C
  have hi : Inside A B C R := ⟨a,b,b,ha,hb,hb,hs,rfl⟩
  have hcapA : a*(2*x+y) ≤ x := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hxy)]
  have hcapB : b*(2*y+x) ≤ y := by dsimp [b]; rw [div_mul_cancel₀ _ hd.ne']
  have hcapC : b*(2*z+x) ≤ z := by
    dsimp [b]
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hyz)]
  have neAB : A ≠ B := off_ne hf.1
  have neBC : B ≠ C := off_ne hf.2.1
  have neCA : C ≠ A := off_ne hf.2.2
  have hab : Low B A C R := (low_symm A B C R).mp
    (low_cap hAB hAC hBC neAB hf.2.2 ha.le hb hb hs hcapC)
  have hbc : Low B C A R := by
    have h := low_cap (a := b) (b := b) (c := a) hBC hBA hCA neBC hf.1 hb.le hb ha
      (by linarith only [hs]) hcapA
    convert h using 1
    dsimp [R]
    abel
  have hca : Low C A B R := (low_symm A C B R).mp (by
    have h := low_cap hAC hAB hCB neCA.symm (off_symm hf.2.1) ha.le hb hb hs hcapB
    convert h using 1
    dsimp [R]
    abel)
  have finish (P : Plane) (hP : Inside A B C P)
      (l₂ : Low B C A P) (g₁ : Good B A C P) (g₃ : Good C A B P) : Works A B C :=
    ⟨P,hP,(good_symm B A C P).mp g₁,⟨l₂,largest_high hAB hAC hBC hxy hyz
      (inside_off hf.1 (inside_rot hP))⟩,g₃⟩
  by_cases e₁ : High B A C R
  · by_cases e₃ : High C A B R
    · exact finish R hi hbc ⟨hab,e₁⟩ ⟨hca,e₃⟩
    · obtain ⟨t,ht,g₃,e₁'⟩ := path_step neCA neBC.symm (off_symm hf.1)
        (inside_rot (inside_rot hi)) e₃
      exact finish (mix R B t) (inside_rot (inside_move (inside_rot (inside_rot hi)) ht.1 ht.2))
        (low_move hbc (left_mem_segment ℝ B C) ht) ⟨low_move hab (left_mem_segment ℝ B A) ht,e₁'⟩ g₃
  · obtain ⟨t,ht,g₁,e₃⟩ := path_step neAB.symm neBC hf.1 (inside_swap hi) e₁
    exact finish (mix R C t) (inside_move hi ht.1 ht.2)
      (low_move hbc (right_mem_segment ℝ B C) ht) g₁ ⟨low_move hca (left_mem_segment ℝ C A) ht,e₃⟩

lemma all_works {A B C : Plane} {x y z : ℝ} (hAB : dist A B = x+y)
    (hAC : dist A C = x+z) (hBC : dist B C = y+z)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hf : FlatFree A B C) : Works A B C := by
  have hBA : dist B A = y+x := by rw [dist_comm B A,hAB,add_comm]
  have hCA : dist C A = z+x := by rw [dist_comm C A,hAC,add_comm]
  have hCB : dist C B = z+y := by rw [dist_comm C B,hBC,add_comm]
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · exact ordered_works hAB hAC hBC hx hxy hyz hf
    · by_cases hxz : x ≤ z
      · exact works_rot (works_swap (ordered_works hAC hAB hCB hx hxz (le_of_not_ge hyz)
          (flat_swap (flat_rot (flat_rot hf)))))
      · exact works_rot (ordered_works hCA hCB hAB hz (le_of_not_ge hxz) hxy (flat_rot (flat_rot hf)))
  · by_cases hxz : x ≤ z
    · exact works_swap (ordered_works hBA hBC hAC hy (le_of_not_ge hxy) hxz (flat_swap hf))
    · by_cases hyz : y ≤ z
      · exact works_rot (works_rot (ordered_works hBC hBA hCA hy hyz (le_of_not_ge hxz) (flat_rot hf)))
      · exact works_swap (works_rot (ordered_works hCB hCA hBA hz (le_of_not_ge hyz) (le_of_not_ge hxy)
          (flat_rot (flat_rot (flat_swap hf)))))

lemma fin_points_off (T : Affine.Triangle ℝ Plane) {i j k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) :
    Off (T.points i) (T.points k) (T.points j) := by
  intro hw
  have hset : ({T.points i,T.points k} : Set Plane) ⊆ T.points '' ({i,k} : Set (Fin 3)) := by
    refine Set.insert_subset_iff.mpr ⟨mem_image_of_mem _ (by simp), ?_⟩
    exact Set.singleton_subset_iff.mpr (mem_image_of_mem _ (by simp))
  have hm := (T.independent.mem_affineSpan_iff j ({i,k} : Set (Fin 3))).mp
    (affineSpan_mono ℝ hset hw)
  simp [hij.symm,hkj.symm] at hm

lemma inside_interior (T : Affine.Triangle ℝ Plane) {R : Plane}
    (h : Inside (T.points 0) (T.points 1) (T.points 2) R) :
    R ∈ interior (convexHull ℝ (range T.points)) := by
  obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := h
  let v : AffineBasis (Fin 3) ℝ Plane := ⟨T.points, T.independent,
    T.span_eq_top finrank_euclideanSpace_fin⟩
  change _ ∈ interior (convexHull ℝ (range v))
  rw [v.interior_convexHull]
  let w : Fin 3 → ℝ := ![a,b,c]
  have hw : ∑ i, w i = 1 := by simpa [Fin.sum_univ_three,w] using hs
  have hex : Finset.univ.affineCombination ℝ v w = a • T.points 0 + b • T.points 1 + c • T.points 2 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
    rfl
  rw [← hex]
  intro i
  rw [v.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
  fin_cases i
  · simpa [w] using ha
  · simpa [w] using hb
  · simpa [w] using hc

open OMA.S_mo_370111

def Bracket (U V W R P : Plane) : Prop :=
  ∃ S ∈ segment ℝ U V, ∃ X ∈ segment ℝ U V,
    perim U R S + perim S P V < perim U V W ∧ perim U V W < perim U R X + perim X P V

lemma bracket_self {U V W R : Plane} (h : Good U V W R) : Bracket U V W R R := by
  obtain ⟨⟨S, hS, hs⟩, hh⟩ := h
  obtain ⟨X,hX,hx⟩ : ∃ X ∈ segment ℝ U V, bound U V W < score U V R X := by
    rcases hh with hu | hv
    · exact ⟨U,left_mem_segment ℝ U V,hu⟩
    · exact ⟨V,right_mem_segment ℝ U V,hv⟩
  have he (Y : Plane) (hY : Y ∈ segment ℝ U V) :
      perim U R Y + perim Y R V - perim U V W = score U V R Y - bound U V W := by
    have hd := (mem_segment_iff_wbtw.mp hY).dist_add_dist
    unfold perim score bound
    rw [dist_comm Y R, dist_comm R V, dist_comm Y U, dist_comm V Y, dist_comm W U]
    linarith only [hd]
  refine ⟨S,hS,X,hX,?_,?_⟩
  · linarith only [he S hS,hs]
  · linarith only [he X hX,hx]

lemma bracket_open (U V W R : Plane) : IsOpen { P | Bracket U V W R P } := by
  apply isOpen_iff_eventually.mpr
  intro P h
  obtain ⟨S,hS,X,hX,hlo,hhi⟩ := h
  have hc (Y : Plane) : Continuous (fun P => perim U R Y + perim Y P V) := by unfold perim; fun_prop
  have hl := (isOpen_lt (hc S) (continuous_const (y := perim U V W))).mem_nhds hlo
  have hh := (isOpen_lt (continuous_const (y := perim U V W)) (hc X)).mem_nhds hhi
  filter_upwards [hl,hh] with Q hQ hQ'
  exact ⟨S,hS,X,hX,hQ,hQ'⟩

lemma bracket_eq {U V W R P : Plane} (h : Bracket U V W R P) :
    ∃ S ∈ segment ℝ U V, perim U R S + perim S P V = perim U V W := by
  obtain ⟨S,hS,X,hX,hlo,hhi⟩ := h
  have hc : Continuous (fun S => perim U R S + perim S P V) := by unfold perim; fun_prop
  exact (convex_segment (𝕜 := ℝ) U V).isPreconnected.intermediate_value hS hX hc.continuousOn
    (show perim U V W ∈ Icc (perim U R S + perim S P V) (perim U R X + perim X P V) from ⟨hlo.le,hhi.le⟩)

lemma output (A B C R : Plane) (hR : R ∈ interior (convexHull ℝ {A,B,C}))
    (g₁ : Good A B C R) (g₂ : Good B C A R) (g₃ : Good C A B R) :
    ∃ O₁ O₂ : Plane,
      O₁ ∈ interior (convexHull ℝ {A, B, C}) ∧ O₂ ∈ interior (convexHull ℝ {A, B, C}) ∧
      O₁ ≠ O₂ ∧
      ∃ a ∈ segment ℝ B C, ∃ b ∈ segment ℝ A C, ∃ c ∈ segment ℝ A B,
        perim B O₁ a + perim a O₂ C = perim A B C ∧
        perim C O₁ b + perim b O₂ A = perim A B C ∧
        perim A O₁ c + perim c O₂ B = perim A B C := by
  let F := interior (convexHull ℝ {A,B,C}) ∩
    ({P | Bracket A B C R P} ∩ ({P | Bracket B C A R P} ∩ {P | Bracket C A B R P}))
  have ho : IsOpen F := isOpen_interior.inter ((bracket_open ..).inter ((bracket_open ..).inter (bracket_open ..)))
  have hm : R ∈ F := ⟨hR,bracket_self g₁,bracket_self g₂,bracket_self g₃⟩
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho R hm
  obtain ⟨P,hP⟩ := (NormedSpace.sphere_nonempty (x := R) (r := ε/2)).2 (by positivity)
  have hd : dist P R = ε/2 := hP
  have hPR : R ≠ P := by
    rintro rfl
    simp only [dist_self] at hd
    linarith
  have hPF : P ∈ F := he (show dist P R < ε by linarith)
  obtain ⟨hPi,h₁,h₂,h₃⟩ := hPF
  obtain ⟨a,ha,hea⟩ := bracket_eq h₂
  obtain ⟨b,hb,heb⟩ := bracket_eq h₃
  obtain ⟨c,hc,hec⟩ := bracket_eq h₁
  refine ⟨R,P,hR,hPi,hPR,a,ha,b,by simpa only [segment_symm ℝ] using hb,c,hc,?_,?_,hec⟩
  · unfold perim at hea ⊢
    linarith only [hea]
  · unfold perim at heb ⊢
    linarith only [heb]

end OMA.PerimeterProof

open OMA.PerimeterProof

theorem OMA.solution : type_of% @OMA.S_mo_370111.main := by
  intro A B C h
  let T : Affine.Triangle ℝ Plane := ⟨![A,B,C],h⟩
  have hf : FlatFree A B C := ⟨fin_points_off T (i := 1) (j := 0) (k := 2) (by decide) (by decide),
    fin_points_off T (i := 2) (j := 1) (k := 0) (by decide) (by decide),
    fin_points_off T (i := 0) (j := 2) (k := 1) (by decide) (by decide)⟩
  let x := (dist A B + dist A C - dist B C)/2
  let y := (dist A B + dist B C - dist A C)/2
  let z := (dist A C + dist B C - dist A B)/2
  have hx := tri_lt hf.1
  have hy := tri_lt (off_symm hf.2.1)
  have hz := tri_lt hf.2.2
  rw [dist_comm B A] at hx
  rw [dist_comm C B] at hz
  have hw : Works A B C := all_works (x := x) (y := y) (z := z) (by dsimp [x,y]; ring)
    (by dsimp [x,z]; ring) (by dsimp [y,z]; ring)
    (by dsimp [x]; linarith) (by dsimp [y]; linarith) (by dsimp [z]; linarith) hf
  obtain ⟨R,hi,g₁,g₂,g₃⟩ := hw
  have hR := inside_interior T hi
  have he : range T.points = ({A,B,C} : Set Plane) := by
    change range (![A,B,C] : Fin 3 → Plane) = _
    ext q
    simp [Matrix.range_cons, or_comm, or_left_comm, or_assoc]
  rw [he] at hR
  exact output A B C R hR g₁ g₂ g₃