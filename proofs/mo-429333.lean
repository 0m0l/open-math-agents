import OMAStatements.S_mo_429333

namespace OMA.SlitBarrier
open OMA.S_mo_429333 Set MeasureTheory Filter Bornology
open scoped Topology ENNReal BigOperators

private abbrev V := Vec 2
private def rect (a b c d : ℝ) : Set V := {z | z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo c d}
private def top : Set V := rect (-1) 2 0 (1/4)
private def bottom : Set V := rect (-1) 2 (-1/4) 0
private def bridge : Set V := rect 1 2 (-1/4) (1/4)
private def Ω := (top ∪ bridge) ∪ bottom
private def box : Set V := Icc ![-1,-1/4] ![2,1/4]
private def g (z : V) := |z 1| + (z 0)^2 - (z 1)^2
private noncomputable def w (z : V) := min (1/4) (g z)
private def H (s : ℝ) (z : V) := s*z 1 + (z 0)^2 - (z 1)^2

private theorem rect_open (a b c d : ℝ) : IsOpen (rect a b c d) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

private theorem rect_pre (a b c d : ℝ) : IsPreconnected (rect a b c d) := by
  apply Convex.isPreconnected
  intro x hx y hy t s ht hs hsum
  have one (i : Fin 2) (l u : ℝ) (xmem : x i ∈ Ioo l u) (ymem : y i ∈ Ioo l u) :
      (t • x + s • y) i ∈ Ioo l u := by
    exact convex_Ioo l u xmem ymem ht hs hsum
  exact ⟨one 0 a b hx.1 hy.1,one 1 c d hx.2 hy.2⟩

private theorem openΩ : IsOpen Ω :=
  ((rect_open ..).union (rect_open ..)).union (rect_open ..)

private theorem connectedΩ : IsConnected Ω := by
  have hi : (top ∩ bridge).Nonempty := ⟨![3/2,1/8],by norm_num [top,bridge,rect]⟩
  have lo : ((top ∪ bridge) ∩ bottom).Nonempty := by
    refine ⟨![3/2,-1/8],Or.inr ?_,?_⟩ <;> norm_num [bridge,bottom,rect]
  have hT : IsPreconnected top := rect_pre _ _ _ _
  have hC : IsPreconnected bridge := rect_pre _ _ _ _
  have hB : IsPreconnected bottom := rect_pre _ _ _ _
  exact ⟨lo.mono (fun _ h => Or.inr h.2),IsPreconnected.union' lo (IsPreconnected.union' hi hT hC) hB⟩

private theorem in_box : closure Ω ⊆ box := by
  apply closure_minimal _ isClosed_Icc
  intro z hz
  rcases hz with (h|h)|h <;>
    obtain ⟨⟨a,b⟩,c,d⟩ := h <;>
    constructor <;> intro i <;> fin_cases i <;> simp_all [Matrix.cons_val_zero,Matrix.cons_val_one] <;> linarith

private theorem zero_front : (0:V) ∈ frontier Ω := by
  rw [frontier,openΩ.interior_eq]
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε epos
    let t := min (ε/2) (1/8)
    have tp : 0 < t := lt_min (by linarith) (by norm_num)
    have te : t < ε := (min_le_left _ _).trans_lt (by linarith)
    have tq : t < 1/4 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨![0,t],Or.inl (Or.inl ?_),?_⟩
    · exact ⟨⟨by norm_num,by norm_num⟩,tp,tq⟩
    · apply (dist_pi_lt_iff epos).mpr
      intro i
      fin_cases i <;> simp [Real.dist_eq,abs_of_neg (neg_lt_zero.mpr tp),te,epos]
  · norm_num [Ω,top,bottom,bridge,rect]

private theorem quadratic_trace (z : V) (s k : ℝ) (p : V) (Q : Fin 2 → Fin 2 → ℝ)
    (h : ∀ᶠ v in 𝓝 (0 : V), poly p Q v ≤
      s*v 1 + k*(2*z 0*v 0 + (v 0)^2 - 2*z 1*v 1 - (v 1)^2)) : ∑ i, Q i i ≤ 0 := by
  have test (f : ℝ → V) (ch : Continuous f) (fz : f 0 = 0) :
      ∀ᶠ t in 𝓝 (0:ℝ), poly p Q (f t) ≤
      s*f t 1 + k*(2*z 0*f t 0 + (f t 0)^2 - 2*z 1*f t 1 - (f t 1)^2) :=
    (fz ▸ ch.continuousAt : Tendsto f (𝓝 0) (𝓝 0)).eventually h
  have posTest : ∀ᶠ t in 𝓝[>] (0:ℝ), t > 0 := self_mem_nhdsWithin
  have all := (((test (fun t => ![t,0]) (by fun_prop) (by ext i; fin_cases i <;> rfl)).and
    (test (fun t => ![-t,0]) (by fun_prop) (by ext i; fin_cases i <;> simp))).and
    ((test (fun t => ![0,t]) (by fun_prop) (by ext i; fin_cases i <;> rfl)).and
    (test (fun t => ![0,-t]) (by fun_prop) (by ext i; fin_cases i <;> simp))))
  obtain ⟨t,⟨⟨h1,h2⟩,h3,h4⟩,tp⟩ := ((all.filter_mono nhdsWithin_le_nhds).and posTest).exists
  simp [poly,Fin.sum_univ_two] at h1 h2 h3 h4 ⊢
  by_contra! hp
  nlinarith [mul_pos hp (sq_pos_of_pos tp)]

private theorem cont_g : Continuous g := by unfold g; fun_prop
private theorem cont_w : Continuous w := continuous_const.min cont_g

private theorem super_w : Superharmonic Ω w := by
  intro z hz p Q ht
  by_cases hcap : 1/4 ≤ g z
  · apply quadratic_trace z 0 0 p Q
    filter_upwards [ht] with v hv
    have lim := min_le_left (1/4:ℝ) (g (z+v))
    change min (1/4) (g z) + _ ≤ min (1/4) (g (z+v)) at hv
    rw [min_eq_left hcap] at hv
    linarith
  · have gy : z 1 ≠ 0 := by
      intro eq
      rcases hz with (t|b)|t
      · exact (ne_of_gt t.2.1) eq
      · have xb := b.1.1
        change (1:ℝ) < z 0 at xb
        simp only [g,eq,abs_zero,zero_add,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero] at hcap
        nlinarith [sq_nonneg (z 0-1)]
      · exact (ne_of_lt t.2.2) eq
    have local_support (a : ℝ) (eg : g z = H a z)
        (near : ∀ᶠ v in 𝓝 (0:V), g (z+v) = H a (z+v)) : ∑ i, Q i i ≤ 0 := by
      apply quadratic_trace z a 1 p Q
      filter_upwards [near,ht] with v ev hv
      have hw : w z = H a z := (min_eq_right (le_of_not_ge hcap)).trans eg
      have ub : w (z+v) ≤ H a (z+v) := (min_le_right _ _).trans_eq ev
      rw [hw] at hv
      simp only [H,Pi.add_apply] at hv ub
      nlinarith
    rcases lt_or_gt_of_ne gy with neg|pos
    · refine local_support (-1) ?_ ?_
      · simp [g,H,abs_of_neg neg]
      have near : ∀ᶠ v : V in 𝓝 0, (z+v) 1 < 0 :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using neg)
      filter_upwards [near] with v hv
      simp only [g,H,abs_of_neg hv,neg_one_mul]
    · refine local_support 1 ?_ ?_
      · simp [g,H,abs_of_pos pos]
      have near : ∀ᶠ v : V in 𝓝 0, 0 < (z+v) 1 :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa using pos)
      filter_upwards [near] with v hv
      simp only [g,H,abs_of_pos hv,one_mul]

private theorem bounds {x : V} (hx : x ∈ closure Ω) : |x 0| ≤ 2 ∧ |x 1| ≤ 1/4 := by
  have bx := in_box hx
  obtain ⟨ha,hb⟩ := bx
  have h0 := ha 0
  have h1 := ha 1
  have h2 := hb 0
  have h3 := hb 1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h0 h1 h2 h3
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private theorem boundary_pos (x : V) (hx : x ∈ frontier Ω) (hn : x ≠ 0) : 0 < w x := by
  have h1 := (bounds (frontier_subset_closure hx)).2
  apply lt_min (by norm_num)
  unfold g
  by_cases eq : x 1 = 0
  · have ne : x 0 ≠ 0 := by
      intro e
      apply hn; ext i; fin_cases i <;> assumption
    simpa [eq] using sq_pos_of_ne_zero ne
  · have ab := abs_pos.mpr eq
    nlinarith [sq_abs (x 1),sq_nonneg (x 0),mul_nonneg ab.le (sub_nonneg.mpr h1)]

private theorem lip_w : LipschitzOnWith 6 w (closure Ω) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have dx (i : Fin 2) : |x i - y i| ≤ dist x y := by
    simpa only [Real.dist_eq] using dist_le_pi_dist x y i
  have bound_sq (u v : ℝ) (hu : |u| ≤ 2) (hv : |v| ≤ 2) (hd : |u-v| ≤ dist x y) :
      |u^2-v^2| ≤ 4*dist x y := by
    rw [show u^2-v^2 = (u+v)*(u-v) by ring,abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd (abs_nonneg _) (by norm_num)
  obtain ⟨x0,x1⟩ := bounds hx
  obtain ⟨y0,y1⟩ := bounds hy
  have a := bound_sq _ _ x0 y0 (dx 0)
  have b : |(x 1)^2-(y 1)^2| ≤ dist x y := by
    rw [show (x 1)^2-(y 1)^2 = (x 1 + y 1)*(x 1 - y 1) by ring,abs_mul]
    exact (mul_le_mul ((abs_add_le _ _).trans (by linarith : |x 1|+|y 1|≤1))
      (dx 1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have absdiff := (abs_abs_sub_abs_le (x 1) (y 1)).trans (dx 1)
  have gg : |g x-g y| ≤ 6*dist x y := by
    have u := abs_le.mp absdiff
    have v := abs_le.mp a
    have d := abs_le.mp b
    apply abs_le.mpr
    unfold g
    constructor <;> linarith [u.1,u.2,v.1,v.2,d.1,d.2]
  have cap := abs_min_sub_min_le_max (1/4:ℝ) (g x) (1/4:ℝ) (g y)
  simpa [w,Real.dist_eq] using (by simpa [w] using cap : |w x-w y| ≤ |g x-g y|).trans gg

private theorem null_exterior {r : ℝ} (hr : 0 < r) (small : r < 1/4) :
    volume (Metric.ball (0:V) r \ Ω) = 0 := by
  apply measure_mono_null _ (Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 1 0)
  intro z hz
  obtain ⟨inside,out⟩ := hz
  have bd (i : Fin 2) : |z i| < r := by
    simpa only [Pi.zero_apply,Real.dist_eq,sub_zero] using (dist_pi_lt_iff hr).mp inside i
  have x := abs_lt.mp (bd 0)
  have y := abs_lt.mp (bd 1)
  by_contra neq
  rcases lt_or_gt_of_ne (show z 1 ≠ 0 from neq) with h|h
  · exact out (Or.inr ⟨⟨by linarith [x.1],by linarith [x.2]⟩,by linarith [y.1],h⟩)
  · exact out (Or.inl (Or.inl ⟨⟨by linarith [x.1],by linarith [x.2]⟩,h,by linarith [y.2]⟩))

/-- A Lipschitz barrier gives a quantitative comparison function for a compact
part of the boundary away from y. In the Perron construction this also bounds
the influence of boundary data supported on that compact part. -/
theorem boundaryMajorant {n : ℕ} {Ω : Set (Vec n)} {y : Vec n} {w : Vec n → ℝ}
    (hy : y ∈ frontier Ω) (zero : w y = 0)
    (positive : ∀ z ∈ frontier Ω, z ≠ y → 0 < w z)
    (cont : ContinuousOn w (closure Ω)) {L : NNReal} (lip : LipschitzOnWith L w (closure Ω))
    (super : Superharmonic Ω w) {K : Set (Vec n)}
    (compact : IsCompact K) (nonempty : K.Nonempty) (sub : K ⊆ frontier Ω) (away : y ∉ K) :
    ∃ v : Vec n → ℝ, Superharmonic Ω v ∧ ContinuousOn v (closure Ω) ∧
      (∀ z ∈ frontier Ω, 0 ≤ v z) ∧ (∀ z ∈ K, 1 ≤ v z) ∧
      ∃ C : ℝ, ∀ x ∈ closure Ω, |v x| ≤ C * dist x y := by
  obtain ⟨a,ha,hmin⟩ := compact.exists_isMinOn nonempty (cont.mono (sub.trans frontier_subset_closure))
  have pa := positive a (sub ha) (fun e => away (e ▸ ha))
  let c := (w a)⁻¹
  have cp : 0 < c := inv_pos.mpr pa
  refine ⟨fun z => c*w z,?_,continuousOn_const.mul cont,?_,?_,?_⟩
  · intro z hz p Q h
    have factor (v : Vec n) : poly (fun i => c⁻¹*p i) (fun i j => c⁻¹*Q i j) v =
        c⁻¹ * poly p Q v := by
      simp only [poly,mul_add,Finset.mul_sum,mul_assoc]
    have bound := super z hz (fun i => c⁻¹*p i) (fun i j => c⁻¹*Q i j) (by
      filter_upwards [h] with v hv
      rw [factor]
      have m := mul_le_mul_of_nonneg_left hv (inv_pos.mpr cp).le
      simpa only [mul_add,← mul_assoc,inv_mul_cancel₀ cp.ne',one_mul] using m)
    rw [← Finset.mul_sum] at bound
    exact nonpos_of_mul_nonpos_right bound (inv_pos.mpr cp)
  · intro z hz
    by_cases e : z = y
    · simp [e,zero]
    · exact mul_nonneg cp.le (positive z hz e).le
  · intro z hz
    change 1 ≤ (w a)⁻¹*w z
    rw [← div_eq_inv_mul,le_div_iff₀ pa,one_mul]
    exact hmin hz
  · refine ⟨c*L,?_⟩
    intro x hx
    have est := lip.dist_le_mul x hx y (frontier_subset_closure hy)
    rw [Real.dist_eq,zero,sub_zero] at est
    rw [abs_mul,abs_of_pos cp,mul_assoc]
    exact mul_le_mul_of_nonneg_left est cp.le

end OMA.SlitBarrier

open OMA.S_mo_429333 OMA.SlitBarrier Set MeasureTheory Bornology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429333.main) := by
  intro est
  have bounded : IsBounded Ω := (isCompact_Icc (a := (![-1,-1/4]:V)) (b := ![2,1/4])).isBounded.subset
    (subset_closure.trans in_box)
  obtain ⟨c,hc,r,hr,claim⟩ := est 2 (by decide) Ω 0 w openΩ connectedΩ bounded zero_front
    cont_w.continuousOn ⟨6,lip_w⟩ super_w (by norm_num [w,g]) boundary_pos
  let t := min (r/2) (1/8)
  have tp : 0 < t := lt_min (by linarith) (by norm_num)
  have tr : t < r := (min_le_left _ _).trans_lt (by linarith)
  have bad := claim t tp tr
  rw [null_exterior tp ((min_le_right _ _).trans_lt (by norm_num))] at bad
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne'
    (Metric.isOpen_ball.measure_ne_zero volume ⟨0,Metric.mem_ball_self tp⟩)) (le_zero_iff.mp bad)
