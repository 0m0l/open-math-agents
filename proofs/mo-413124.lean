import OMAStatements.S_mo_413124
open MeasureTheory Set Complex Metric
open scoped ENNReal NNReal RealInnerProductSpace
namespace OMA_Helpers
noncomputable section
abbrev L : ℝ := 100000000000000
def X (z : ℂ) := L + z.re
def Y (z : ℂ) := L + z.im
def Z (x y : ℝ) : ℂ := ⟨x-L,y-L⟩
@[simp] lemma xz (x y) : X (Z x y) = x := by simp [X,Z]
@[simp] lemma yz (x y) : Y (Z x y) = y := by simp [Y,Z]
lemma xyext {z w} (h : X z = X w) (g : Y z = Y w) : z = w :=
  Complex.ext (add_left_cancel h) (add_left_cancel g)
@[simp] lemma xn (z) : X (-z) = 2*L-X z := by simp [X]; ring
@[simp] lemma yn (z) : Y (-z) = 2*L-Y z := by simp [Y]; ring
structure Cut where
  a : ℝ
  b : ℝ
  k : ℝ
  ha : 0 < a
  hb : 0 < b
  la : a < L
  lb : b < L
  hk : 0 < k
  eq : k*a = b
variable (p q : Cut)
def K (z) := 0 ≤ X z ∧ 0 ≤ Y z ∧ p.b ≤ p.k * X z + Y z
def S := {z | K p z ∧ K q (-z)}
def D (z) := 0 < X z ∧ 0 < Y z ∧ p.b < p.k * X z + Y z
lemma op : IsOpen {z | D p z} := by
  unfold D X Y
  simp only [setOf_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
lemma cl : IsClosed {z | K p z} := by
  unfold K X Y
  simp only [setOf_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop
lemma closedS : IsClosed (S p q) := (cl p).inter ((cl q).preimage continuous_neg)
lemma intK (z) : z ∈ interior {w | K p w} ↔ D p z := by
  constructor
  · intro h
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have h₁ : K p (z - (r/2 : ℝ)) := hs (by
      rw [mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < r/2)]
      linarith)
    have h₂ : K p (z - (r/2 : ℝ) * I) := hs (by
      rw [mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r/2)]
      linarith)
    simp [K,X,Y] at h₁ h₂
    unfold D X Y
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact fun h => interior_maximal (s := {w | K p w}) (t := {w | D p w}) (fun _ hw =>
      ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩) (op p) h
lemma intS (z) : z ∈ interior (S p q) ↔ D p z ∧ D q (-z) := by
  change z ∈ interior ({w | K p w} ∩ (Homeomorph.neg ℂ) ⁻¹' {w | K q w}) ↔ _
  rw [interior_inter, ← Homeomorph.preimage_interior, mem_inter_iff, mem_preimage, intK, intK]
  rfl
lemma inn : (interior (S p q)).Nonempty := by
  have H (c : Cut) : D c 0 := by
    simp [D,X,Y]
    have := c.hk
    have := c.lb
    norm_num [L] at *
    linarith
  exact ⟨0,(intS p q 0).2 ⟨H p,by simpa using H q⟩⟩
lemma cvK : Convex ℝ {w | K p w} := by
  intro x hx y hy a b ha hb he
  change K p x at hx
  change K p y at hy
  change K p _
  have hx' : X (a • x + b • y) = a*X x + b*X y := by
    simp [X]; nlinarith [congrArg (fun t => t*L) he]
  have hy' : Y (a • x + b • y) = a*Y x + b*Y y := by
    simp [Y]; nlinarith [congrArg (fun t => t*L) he]
  unfold K
  rw [hx',hy']
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),?_⟩
  linarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb,
    congrArg (fun t => t*p.b) he]
lemma cv : Convex ℝ (S p q) := by
  intro x hx y hy a b ha hb he
  exact ⟨cvK p hx.1 hy.1 ha hb he,by
    rw [neg_add,← smul_neg,← smul_neg]
    exact cvK q hx.2 hy.2 ha hb he⟩
def A := {z | X z = 0 ∧ p.b ≤ Y z ∧ Y z ≤ 2*L}
def B := {z | Y z = 0 ∧ p.a ≤ X z ∧ X z ≤ 2*L}
def C := {z | p.k*X z + Y z = p.b ∧ 0 ≤ X z ∧ X z ≤ p.a}
def F := A p ∪ B p ∪ C p
lemma high {z} (h : p.a ≤ X z) (g : 0 ≤ Y z) : K p z :=
  ⟨p.ha.le.trans h,g,by linarith [p.eq,mul_le_mul_of_nonneg_left h p.hk.le]⟩
lemma low {z} (h : 0 ≤ X z) (g : p.b ≤ Y z) : K p z :=
  ⟨h,p.hb.le.trans g,by linarith [mul_nonneg p.hk.le h]⟩
lemma face (z) : z ∈ F p ↔ K p z ∧ ¬D p z ∧ X z ≤ 2*L ∧ Y z ≤ 2*L := by
  have ha := p.ha
  have hb := p.hb
  have la := p.la
  have lb := p.lb
  have e := p.eq
  have H : p.k*p.a ≤ p.k*X z ↔ p.a ≤ X z := mul_le_mul_iff_right₀ p.hk
  have G : p.k*X z ≤ p.k*p.a ↔ X z ≤ p.a := mul_le_mul_iff_right₀ p.hk
  have J : 0 ≤ X z → 0 ≤ p.k*X z := mul_nonneg p.hk.le
  simp only [F,A,B,C,mem_union,mem_setOf_eq,K,D]
  grind
lemma other {z} (h : z ∈ F p) : K q (-z) := by
  have H := (face p z).mp h
  have t : X z < L ∨ Y z < L := by
    rcases h with (h|h)|h
    · exact .inl (by rw [h.1]; exact p.ha.trans p.la)
    · exact .inr (by rw [h.1]; exact p.ha.trans p.la)
    · exact .inl (h.2.2.trans_lt p.la)
  rcases t with h|h
  · exact high q (by rw [xn]; linarith [q.la]) (by rw [yn]; linarith [H.2.2.2])
  · exact low q (by rw [xn]; linarith [H.2.2.1]) (by rw [yn]; linarith [q.lb])
lemma front : frontier (S p q) = F p ∪ (fun z => -z) '' F q := by
  ext z
  rw [frontier,(closedS p q).closure_eq,mem_sdiff,intS,mem_union,
    show z ∈ (fun z => -z) '' F q ↔ -z ∈ F q by simp]
  have h := other p q (z := z)
  have g := other q p (z := -z)
  simp only [neg_neg] at g
  simp only [S,mem_setOf_eq,face,xn,yn,K] at *
  grind
lemma seg (x y u v : ℝ) (z : ℂ) : z ∈ segment ℝ (Z x y) (Z u v) ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X z = x+t*(u-x) ∧ Y z = y+t*(v-y) := by
  have H (t : ℝ) : X ((1-t) • Z x y + t • Z u v) = x+t*(u-x) ∧
      Y ((1-t) • Z x y + t • Z u v) = y+t*(v-y) := by simp [X,Y,Z]; constructor <;> ring
  constructor
  · rintro ⟨a,b,ha,hb,e,rfl⟩
    rw [show a = 1-b by linarith]
    exact ⟨b,hb,by linarith,H b⟩
  · rintro ⟨t,h,g,i,j⟩
    exact ⟨1-t,t,by linarith,h,by ring,xyext ((H t).1.trans i.symm) ((H t).2.trans j.symm)⟩
lemma sa : A p = segment ℝ (Z 0 p.b) (Z 0 (2*L)) := by
  ext z
  rw [seg]
  have h : 0 < 2*L-p.b := by linarith [p.hb,p.lb]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨_,div_nonneg (sub_nonneg.mpr b) h.le,(div_le_one h).mpr (by linarith),by simpa using a,?_⟩
    rw [div_mul_cancel₀ _ h.ne']; ring
  · rintro ⟨t,a,b,c,d⟩
    exact ⟨by simpa using c,by nlinarith,by nlinarith⟩
lemma sb : B p = segment ℝ (Z p.a 0) (Z (2*L) 0) := by
  ext z
  rw [seg]
  have h : 0 < 2*L-p.a := by linarith [p.ha,p.la]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨_,div_nonneg (sub_nonneg.mpr b) h.le,(div_le_one h).mpr (by linarith),?_,by simpa using a⟩
    rw [div_mul_cancel₀ _ h.ne']; ring
  · rintro ⟨t,a,b,c,d⟩
    exact ⟨by simpa using d,by nlinarith,by nlinarith⟩
lemma sc : C p = segment ℝ (Z 0 p.b) (Z p.a 0) := by
  ext z
  rw [seg]
  have h := p.ha
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨_,div_nonneg b h.le,(div_le_one h).mpr c,by simp [h.ne'],?_⟩
    rw [← p.eq] at a ⊢
    field_simp
    linarith [congrArg (fun t => t*p.a) a]
  · rintro ⟨t,a,b,c,d⟩
    simp only [sub_zero,zero_add] at c
    refine ⟨?_,by nlinarith,by nlinarith⟩
    rw [c,d,← p.eq]; ring
lemma null2 {s t : Set ℂ} {a b : ℂ} (h : ∀ z ∈ s, z ∈ t → z = a ∨ z = b) :
    AEDisjoint μH[1] s t := by
  apply measure_mono_null (t := ({a,b} : Set ℂ)) (fun z hz => h z hz.1 hz.2)
  letI := Measure.nullSingletonClass_hausdorff ℂ (show (0:ℝ) < 1 by norm_num)
  exact (finite_singleton b |>.insert a).measure_zero _
lemma isCompact_segment (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)
lemma cf : IsCompact (F p) := by
  rw [F,sa,sb,sc]
  exact ((isCompact_segment ..).union (isCompact_segment ..)).union (isCompact_segment ..)
lemma dz (x y u v : ℝ) : dist (Z x y) (Z u v) = Real.sqrt ((x-u)^2+(y-v)^2) := by
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm,normSq_apply]
  simp [Z]
  congr 1
  ring
def len := 2*L-p.b+(2*L-p.a)+Real.sqrt (p.a^2+p.b^2)
lemma mf : μH[1] (F p) = ENNReal.ofReal (len p) := by
  have ab : Disjoint (A p) (B p) := disjoint_left.mpr fun z h g => by
    linarith [h.1,g.2.1,p.ha]
  have ac : AEDisjoint μH[1] (A p ∪ B p) (C p) := by
    apply null2 (a := Z 0 p.b) (b := Z p.a 0)
    rintro z (h|h) ⟨e,_,_⟩
    · left
      rw [h.1] at e
      exact xyext (by simp [h.1]) (by rw [yz];linarith)
    · right
      exact xyext (by rw [xz];apply mul_left_cancel₀ p.hk.ne';linarith [p.eq,h.1]) (by simp [h.1])
  have mc : MeasurableSet (C p) := by rw [sc]; exact (isCompact_segment ..).measurableSet
  have mb : MeasurableSet (B p) := by rw [sb]; exact (isCompact_segment ..).measurableSet
  have i : 0 ≤ 2*L-p.a := by linarith [p.la,p.ha]
  have j : 0 ≤ 2*L-p.b := by linarith [p.lb,p.hb]
  rw [F,measure_union₀ mc.nullMeasurableSet ac,measure_union ab mb,sa,sb,sc]
  simp only [hausdorffMeasure_segment,edist_dist,dz,sub_self,zero_pow (by decide : 2 ≠ 0),
    zero_add,add_zero,zero_sub,neg_sq,sub_zero,Real.sqrt_sq_eq_abs,
    abs_sub_comm p.a,abs_sub_comm p.b,abs_of_nonneg i,abs_of_nonneg j]
  rw [len,ENNReal.ofReal_add (add_nonneg j i) (Real.sqrt_nonneg _),ENNReal.ofReal_add j i]
lemma per : μH[1] (frontier (S p q)) = ENNReal.ofReal (len p + len q) := by
  have h : AEDisjoint μH[1] (F p) ((fun z => -z) '' F q) := by
    apply null2 (a := Z 0 (2*L)) (b := Z (2*L) 0)
    rintro z hz ⟨w,hw,rfl⟩
    have H (c : Cut) (v) (hv : v ∈ F c) :
        X v = 0 ∨ Y v = 0 ∨ X v < L ∧ Y v < L := by
      rcases hv with (hv|hv)|hv
      · exact .inl hv.1
      · exact .inr (.inl hv.1)
      · exact .inr (.inr ⟨hv.2.2.trans_lt c.la,by
          linarith [hv.1,c.lb,mul_nonneg c.hk.le hv.2.1]⟩)
    have i := H p _ hz
    have j := H q _ hw
    rw [xn,yn] at i
    have := p.ha.trans p.la
    suffices X (-w) = 0 ∧ Y (-w) = 2*L ∨ X (-w) = 2*L ∧ Y (-w) = 0 by
      rcases this with h|h
      · exact .inl (xyext (by simp only [xz,h.1]) (by simp only [yz,h.2]))
      · exact .inr (xyext (by simp only [xz,h.1]) (by simp only [yz,h.2]))
    rw [xn,yn]
    grind
  have pos (c : Cut) : 0 ≤ len c := by
    unfold len
    linarith [c.ha,c.la,c.lb,Real.sqrt_nonneg (c.a^2+c.b^2)]
  rw [front,measure_union₀ ((cf q).image continuous_neg).measurableSet.nullMeasurableSet h,
    isometry_neg.hausdorffMeasure_image (.inl (by norm_num)),mf,mf,ENNReal.ofReal_add (pos p) (pos q)]
lemma bounds {z} (h : z ∈ S p q) : -L ≤ z.re ∧ z.re ≤ L ∧ -L ≤ z.im ∧ z.im ≤ L := by
  simp [S,K,X,Y] at h
  grind
lemma ds (z w : ℂ) : dist z w ^ 2 = (z.re-w.re)^2 + (z.im-w.im)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,normSq_apply]; simp;ring
lemma db {z w} (h : z ∈ S p q) (g : w ∈ S p q) : dist z w ≤ Real.sqrt ((2*L)^2+(2*L)^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [ds]
  have i := bounds p q h
  have j := bounds p q g
  apply add_le_add <;> apply sq_le_sq' <;> linarith
lemma cp : IsCompact (S p q) :=
  Metric.isCompact_of_isClosed_isBounded (closedS p q)
    (Metric.isBounded_iff.mpr ⟨_, fun _ h _ g => db p q h g⟩)
lemma diameter : diam (S p q) = Real.sqrt ((2*L)^2+(2*L)^2) := by
  refine le_antisymm (diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun _ h _ g => db p q h g) ?_
  have h (c d : Cut) : Z 0 (2*L) ∈ S c d := by
    refine ⟨low c (by simp) (by rw [yz];linarith [c.lb,c.hb]),
      high d (by rw [xn,xz];linarith [d.la,d.ha]) (by simp)⟩
  have j : Z (2*L) 0 ∈ S p q := by
    refine ⟨high p (by rw [xz];linarith [p.la,p.ha]) (by simp),
      low q (by simp) (by rw [yn,yz];linarith [q.lb,q.hb])⟩
  simpa only [dz,zero_sub,sub_zero,neg_sq] using
    dist_le_diam_of_mem (cp p q).isBounded (h p q) j
def sw : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := ⟨z.im,z.re⟩
  invFun z := ⟨z.im,z.re⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by apply Complex.ext <;> simp
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply,add_comm]
    rfl
def P : Cut := ⟨10000000+1/1000,10000000,10000000000/10000000001,by norm_num,by norm_num,
  by norm_num [L],by norm_num [L],by norm_num,by norm_num⟩
def Q : Cut := ⟨4,3,3/4,by norm_num,by norm_num,by norm_num [L],by norm_num [L],by norm_num,by norm_num⟩
def R : Cut := ⟨3,4,4/3,by norm_num,by norm_num,by norm_num [L],by norm_num [L],by norm_num,by norm_num⟩
abbrev U := S P Q
abbrev V := S P R
lemma vols : volume U = volume V := by
  let T := {z : ℂ | z.re + z.im ≤ 0}
  have m : MeasurableSet T := (isClosed_le (by fun_prop : Continuous (fun z : ℂ => z.re+z.im))
    continuous_const).measurableSet
  have e : U ∩ T = V ∩ T := by
    ext z
    simp only [U,V,S,K,P,Q,R,T,mem_inter_iff,mem_setOf_eq,xn,yn,X,Y,L,neg_re,neg_im]
    grind
  have f : U \ T = sw ⁻¹' (V \ T) := by
    ext z
    have i : X (sw z) = Y z := rfl
    have j : Y (sw z) = X z := rfl
    have a : (sw z).re = z.im := rfl
    have b : (sw z).im = z.re := rfl
    simp only [U,V,S,K,P,Q,R,T,mem_preimage,mem_sdiff,mem_setOf_eq,xn,yn,i,j,a,b,X,Y,L,neg_re,neg_im]
    grind
  rw [← measure_inter_add_sdiff U m,← measure_inter_add_sdiff V m,e,f,
    sw.measurePreserving.measure_preimage (((closedS P R).measurableSet.diff m).nullMeasurableSet)]
def box (a b c d : ℝ) := {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}
lemma vb (a b c d) : volume (box a b c d) = ENNReal.ofReal (b-a)*ENNReal.ofReal (d-c) := by
  have E : box a b c d = measurableEquivRealProd ⁻¹' (Icc a b ×ˢ Icc c d) := by
    ext z
    change _ ↔ (a ≤ z.re ∧ z.re ≤ b) ∧ c ≤ z.im ∧ z.im ≤ d
    simp [box,and_assoc]
  rw [E,volume_preserving_equiv_real_prod.measure_preimage_equiv,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
lemma miss (W : Set ℂ) (m : MeasurableSet W) (h : volume (U ∩ V) ≤ volume (W ∩ V)) :
    volume (V \ W) ≤ 16 := by
  have i : V \ U ⊆ box (L-4) L (L-4) L := by
    intro z hz
    simp [V,U,S,K,P,Q,R,X,Y,L,box] at *
    grind
  have j := measure_mono (μ := volume) i
  rw [vb] at j
  norm_num [L] at j
  rw [inter_comm U,inter_comm W] at h
  have e := measure_inter_add_sdiff V (μ := volume) (closedS P Q).measurableSet
  have f := measure_inter_add_sdiff V (μ := volume) m
  apply le_trans _ (show volume (V \ U) ≤ 16 from by simpa using j)
  apply (ENNReal.add_le_add_iff_left (measure_ne_top_of_subset (inter_subset_left (s := V) (t := W))
    ((cp P R).measure_lt_top (μ := volume)).ne)).mp
  rw [f,← e]
  exact add_le_add_left h _
def Hit (W : Set ℂ) := ∀ a b c d : ℝ, 0 < b-a → 0 < d-c → 16 < (b-a)*(d-c) →
    (∀ z ∈ box a b c d, z ∈ V) → ∃ z ∈ box a b c d, z ∈ W
lemma hit {W : Set ℂ} (h : volume (V \ W) ≤ 16) : Hit W := by
  intro a b c d i j k l
  by_contra! n
  have H := (measure_mono (μ := volume) (show box a b c d ⊆ V \ W from
    fun z hz => ⟨l z hz,n z hz⟩)).trans h
  rw [vb,← ENNReal.ofReal_mul i.le] at H
  exact k.not_ge (by simpa [ENNReal.toReal_ofReal (mul_pos i j).le] using ENNReal.toReal_mono (by norm_num) H)
def strip := {z : ℂ | -L+1000000 ≤ z.re ∧ z.re ≤ -L+2000000 ∧
  -2*L+10000000+3/10000 ≤ z.re+z.im ∧ z.re+z.im ≤ -2*L+10000000+4/10000}
lemma strip_hit {W : Set ℂ} (h : volume (V \ W) ≤ 16) : ∃ z ∈ strip, z ∈ W := by
  let T := Icc (-L+1000000) (-L+2000000) ×ˢ
    Icc (-2*L+10000000+3/10000) (-2*L+10000000+4/10000)
  have e : strip = (fun z : ℂ => (z.re,z.re+z.im)) ⁻¹' T := by
    ext; simp [T,strip,and_assoc]; tauto
  have mp : MeasurePreserving (fun z : ℂ => (z.re,z.re+z.im)) volume (volume.prod volume) :=
    (measurePreserving_prod_add volume volume).comp volume_preserving_equiv_real_prod
  by_contra! n
  have i : strip ⊆ V \ W := by
    intro z hz
    refine ⟨?_,n z hz⟩
    simp [strip,V,S,K,P,R,X,Y,L] at hz ⊢
    grind
  have g := (measure_mono (μ := volume) i).trans h
  rw [e,mp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod,Real.volume_Icc,Real.volume_Icc] at g
  norm_num [L] at g
  have H := ENNReal.toReal_mono (by norm_num) g
  norm_num at H
abbrev eps : ℝ := 1/10000000
lemma interval (a r w : ℝ) (hw : 0 < w) (h : r+w ≤ L) (hr : 0 ≤ r) :
    ∃ x : ℝ, -(r+w) ≤ x ∧ x+w ≤ r+w ∧ ∀ t, x ≤ t → t ≤ x+w → r*|a| ≤ a*t := by
  rcases le_total 0 a with i|i
  · refine ⟨r,by linarith [show 0 < L by norm_num [L]],by linarith,?_⟩
    rw [abs_of_nonneg i,mul_comm r]
    exact fun t j _ => mul_le_mul_of_nonneg_left (by linarith) i
  · refine ⟨-r-w,by linarith,by linarith [show 0 < L by norm_num [L]],?_⟩
    rw [abs_of_nonpos i]
    intro t _ j
    nlinarith [mul_le_mul_of_nonpos_left (show t ≤ -r by linarith) i]
lemma test {W} (h : Hit W) (a b t r s w v : ℝ)
    (hw : 0 < w) (hv : 0 < v) (hwv : 16 < w*v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (i : r+w ≤ L) (j : s+v ≤ L)
    (k : r+w ≤ L-20000000 ∨ s+v ≤ L-20000000)
    (g : ∀ z ∈ W, a*z.re + b*z.im + t ≤ L) :
    r*|a| + s*|b| + t ≤ L := by
  obtain ⟨x,hx,ix,fx⟩ := interval a r w hw i hr
  obtain ⟨y,hy,iy,fy⟩ := interval b s v hv j hs
  have H (z) (hz : z ∈ box x (x+w) y (y+v)) : z ∈ V := by
    simp only [box,mem_setOf_eq] at hz
    simp [V,S,K,P,R,X,Y,L]
    unfold L at *
    grind
  obtain ⟨z,hz,gz⟩ := h x (x+w) y (y+v) (by linarith) (by linarith)
    (by simpa using hwv) H
  exact le_trans (add_le_add_left (add_le_add (fx _ hz.1 hz.2.1) (fy _ hz.2.2.1 hz.2.2.2)) _) (g z gz)
lemma rowbd {W} (h : Hit W) (a b t : ℝ)
    (g : ∀ z ∈ W, a*z.re + b*z.im + t ≤ L) :
    (L-eps)*|a| + (L*9/10)*|b| + t ≤ L ∧ (L*9/10)*|a| + (L-eps)*|b| + t ≤ L := by
  constructor
  · apply test h a b t _ _ eps 1000000000 <;> first | exact g | norm_num [L,eps]
  · apply test h a b t _ _ 1000000000 eps <;> first | exact g | norm_num [L,eps]
lemma small (a b t : ℝ) (i : 0 ≤ b) (j : b ≤ a) (e : a^2+b^2=1)
    (g : (L-eps)*a + L*9/10*b + t ≤ L) (f : (L-eps)*a + L*9/10*b - t ≤ L) :
    L*(1-a) ≤ 10*eps ∧ L*b ≤ 10*eps ∧ |t| ≤ 10*eps := by
  have ha : a ≤ 1 := by nlinarith
  have la : 2/3 ≤ a := by nlinarith [sq_le_sq' (show -a ≤ b by linarith) j]
  have hb : b ≤ 1 := by linarith
  have H : 1-a ≤ 3/5*b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr la) (sub_nonneg.mpr ha)]
  unfold L eps at *
  rw [abs_le]
  constructor
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩
abbrev δ : ℝ := 1/100000
def Near (f g : ℂ → ℝ) := ∀ z ∈ V, |f z - g z| ≤ δ
lemma near (f g j : ℂ → ℝ) (a b t : ℝ)
    (e : ∀ z, f z = a*g z + b*j z + t)
    (hg : ∀ z ∈ V, |g z| ≤ L) (hj : ∀ z ∈ V, |j z| ≤ L)
    (ha : |a| ≤ 1) (i : L*(1-|a|) ≤ 10*eps) (k : L*|b| ≤ 10*eps) (l : |t| ≤ 10*eps) :
    Near f g ∨ Near f (-g) := by
  have H (s : ℝ) (h : |a-s| = 1-|a|) (z) (hz : z ∈ V) :
      |f z - s*g z| ≤ δ := by
    rw [e,show a*g z+b*j z+t-s*g z = (a-s)*g z+b*j z+t by ring]
    apply (abs_add_le ..).trans
    apply (add_le_add_left (abs_add_le ..) _).trans
    rw [abs_mul,abs_mul]
    have x := mul_le_mul_of_nonneg_left (hg z hz) (abs_nonneg (a-s))
    have y := mul_le_mul_of_nonneg_left (hj z hz) (abs_nonneg b)
    rw [h] at x ⊢
    unfold eps at *
    unfold δ
    linarith
  rcases le_total 0 a with u|u
  · left
    rw [abs_of_nonneg u] at ha
    simpa [Near] using H 1 (by rw [abs_of_nonpos (by linarith),abs_of_nonneg u];ring)
  · right
    rw [abs_of_nonpos u] at ha
    simpa [Near] using H (-1) (by rw [abs_of_nonneg (by linarith),abs_of_nonpos u];ring)
def Options (f : ℂ → ℝ) := (Near f re ∨ Near f (-re)) ∨ Near f im ∨ Near f (-im)
lemma row {W} (h : Hit W) (f : ℂ → ℝ) (a b t : ℝ)
    (e : ∀ z, f z = a*z.re + b*z.im + t) (u : a^2+b^2=1)
    (g : ∀ z ∈ W, -L ≤ f z ∧ f z ≤ L) : Options f := by
  have i := rowbd h a b t (fun z hz => by rw [← e]; exact (g z hz).2)
  have j := rowbd h (-a) (-b) (-t) (fun z hz => by linarith [(g z hz).1,e z])
  rw [abs_neg,abs_neg] at j
  have x : ∀ z ∈ V, |re z| ≤ L := fun z hz => abs_le.mpr ⟨(bounds P R hz).1,(bounds P R hz).2.1⟩
  have y : ∀ z ∈ V, |im z| ≤ L := fun z hz => abs_le.mpr (bounds P R hz).2.2
  rcases le_total |b| |a| with d|d
  · obtain ⟨m,n,l⟩ := small |a| |b| t (abs_nonneg _) d (by simpa) i.1 (by linarith)
    exact .inl (near f re im a b t e x y (by nlinarith [sq_abs a]) m n l)
  · obtain ⟨m,n,l⟩ := small |b| |a| t (abs_nonneg _) d (by simpa [add_comm]) (by linarith) (by linarith)
    exact .inr (near f im re b a t (fun z => by rw [e,add_comm (a*z.re)]) y x
      (by nlinarith [sq_abs b]) m n l)
lemma rows (g : ℂ ≃ᵢ ℂ) (h : Hit (g '' U)) :
    Options (re ∘ g.symm) ∧ Options (im ∘ g.symm) := by
  have H (z) (hz : z ∈ g '' U) := bounds P Q (show g.symm z ∈ U by obtain ⟨w,hw,rfl⟩ := hz;simpa)
  have E (w z : ℂ) : ((g w).re-(g 0).re)*z.re + ((g w).im-(g 0).im)*z.im +
      (g.symm 0).re*w.re + (g.symm 0).im*w.im =
      (g.symm z).re*w.re + (g.symm z).im*w.im := by
    have d (v y : ℂ) := congrArg (fun x : ℝ => x^2) (g.dist_eq v (g.symm y))
    have a := d w z
    have b := d 0 z
    have c := d w 0
    have i := d 0 0
    simp only [g.apply_symm_apply,ds,zero_re,zero_im] at *
    linarith
  have u (w : ℂ) := congrArg (fun x : ℝ => x^2) (g.dist_eq w 0)
  constructor
  · apply row h _ ((g 1).re-(g 0).re) ((g 1).im-(g 0).im) (g.symm 0).re
    · intro z; simpa using (E 1 z).symm
    · simpa only [ds,one_re,one_im,zero_re,zero_im,sub_zero,one_pow,zero_pow (by decide : 2 ≠ 0),add_zero] using u 1
    · exact fun z hz => ⟨(H z hz).1,(H z hz).2.1⟩
  · apply row h _ ((g I).re-(g 0).re) ((g I).im-(g 0).im) (g.symm 0).im
    · intro z; simpa using (E I z).symm
    · simpa only [ds,I_re,I_im,zero_re,zero_im,sub_zero,one_pow,zero_pow (by decide : 2 ≠ 0),zero_add] using u I
    · exact fun z hz => (H z hz).2.2
lemma inv (g : ℂ ≃ᵢ ℂ) {z} (h : z ∈ g '' U) : g.symm z ∈ U := by
  obtain ⟨w,hw,rfl⟩ := h
  simpa
lemma distinct (g : ℂ ≃ᵢ ℂ) (z : ℂ) (hz : z ∈ V) (hd : dist z 0 = 1)
    (a b : ℂ → ℝ) (i : a z = a 0) (j : b z = b 0)
    (x : Near (re ∘ g.symm) a) (y : Near (im ∘ g.symm) b) : False := by
  have H : (0 : ℂ) ∈ V := by norm_num [V,S,K,P,R,X,Y,L]
  have e := congrArg (fun t : ℝ => t^2) ((g.symm.dist_eq z 0).trans hd)
  rw [ds] at e
  have M (f c : ℂ → ℝ) (h : Near f c) (k : c z = c 0) : (f z - f 0)^2 ≤ (2*δ)^2 := by
    have u := abs_le.mp (h z hz)
    have v := abs_le.mp (h 0 H)
    rw [k] at u
    apply sq_le_sq' <;> linarith
  have m := M _ _ x i
  have n := M _ _ y j
  simp only [Function.comp_apply,δ] at m n
  linarith
lemma corner (g : ℂ ≃ᵢ ℂ) (h : Hit (g '' U)) (a b : ℂ → ℝ) (x y : ℝ)
    (k : ∀ z ∈ box x (x+5) y (y+5), z ∈ V ∧ a z ≤ -L+100 ∧ b z ≤ -L+100)
    (i : Near (re ∘ g.symm) a) (j : Near (im ∘ g.symm) b) : False := by
  obtain ⟨z,hz,gz⟩ := h x (x+5) y (y+5) (by linarith) (by linarith) (by norm_num)
    (fun z hz => (k z hz).1)
  obtain ⟨v,u,w⟩ := k z hz
  have c := (inv g gz).1.2.2
  have e := abs_le.mp (i z v)
  have f := abs_le.mp (j z v)
  simp only [P,X,Y,Function.comp_apply,δ] at c e f
  linarith
set_option maxHeartbeats 1600000 in
lemma rigid (g : ℂ ≃ᵢ ℂ) (h : volume (V \ g '' U) ≤ 16) :
    Near (re ∘ g.symm) re ∧ Near (im ∘ g.symm) im := by
  obtain ⟨a,b⟩ := rows g (hit h)
  have M : (1 : ℂ) ∈ V := by norm_num [V,S,K,P,R,X,Y,L]
  have N : I ∈ V := by norm_num [V,S,K,P,R,X,Y,L]
  rcases a with (a|a)|a|a <;> rcases b with (b|b)|b|b
  · exact (distinct g I N (by simp) (re) (re) (by simp) (by simp) a b).elim
  · exact (distinct g I N (by simp) (re) (-re) (by simp) (by simp) a b).elim
  · exact ⟨a,b⟩
  · exfalso
    refine corner g (hit h) (re) (-im) (-L+10) (L-20) ?_ a b
    intro z hz
    simp [V,S,K,P,R,X,Y,L,box] at hz ⊢
    grind
  · exact (distinct g I N (by simp) (-re) (re) (by simp) (by simp) a b).elim
  · exact (distinct g I N (by simp) (-re) (-re) (by simp) (by simp) a b).elim
  · exfalso
    refine corner g (hit h) (-re) (im) (L-20) (-L+10) ?_ a b
    intro z hz
    simp [V,S,K,P,R,X,Y,L,box] at hz ⊢
    grind
  · exfalso
    refine corner g (hit h) (-re) (-im) (L-20) (L-20) ?_ a b
    intro z hz
    simp [V,S,K,P,R,X,Y,L,box] at hz ⊢
    grind
  · obtain ⟨z,hz,gz⟩ := strip_hit h
    have v : z ∈ V := by
      simp [strip,V,S,K,P,R,X,Y,L] at hz ⊢
      grind
    have c := (inv g gz).1.2.2
    have e := abs_le.mp (a z v)
    have f := abs_le.mp (b z v)
    simp only [P,X,Y,Function.comp_apply,δ,strip,mem_setOf_eq,L] at c e f hz
    exfalso
    linarith
  · exfalso
    refine corner g (hit h) (im) (-re) (L-20) (-L+10) ?_ a b
    intro z hz
    simp [V,S,K,P,R,X,Y,L,box] at hz ⊢
    grind
  · exact (distinct g 1 M (by simp) (im) (im) (by simp) (by simp) a b).elim
  · exact (distinct g 1 M (by simp) (im) (-im) (by simp) (by simp) a b).elim
  · exfalso
    refine corner g (hit h) (-im) (re) (-L+10) (L-20) ?_ a b
    intro z hz
    simp [V,S,K,P,R,X,Y,L,box] at hz ⊢
    grind
  · exfalso
    refine corner g (hit h) (-im) (-re) (L-20) (L-20) ?_ a b
    intro z hz
    simp [V,S,K,P,R,X,Y,L,box] at hz ⊢
    grind
  · exact (distinct g 1 M (by simp) (-im) (im) (by simp) (by simp) a b).elim
  · exact (distinct g 1 M (by simp) (-im) (-im) (by simp) (by simp) a b).elim
lemma ray {T : Set ℂ} (hT : IsCompact T) {z v : ℂ} (hz : z ∈ T) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ z + t • v ∈ frontier T := by
  let r := (diam T + 1) / ‖v‖
  have hn := norm_pos_iff.mpr hv
  have hr : 0 < r := div_pos (by linarith [diam_nonneg (s := T)]) hn
  let f : ℝ → ℂ := fun t => z + t • v
  have hf : Continuous f := by unfold f; fun_prop
  have no : f r ∉ T := by
    intro h
    have H := dist_le_diam_of_mem hT.isBounded h hz
    unfold f at H
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at H
    unfold r at H
    rw [div_mul_cancel₀ _ hn.ne'] at H
    linarith
  let A := Icc 0 r ∩ f ⁻¹' T
  have hA : IsCompact A := isCompact_Icc.inter_right (hT.isClosed.preimage hf)
  have h0 : 0 ∈ A := ⟨⟨le_rfl,hr.le⟩,by simpa [f]⟩
  obtain ⟨t,ht,hm⟩ := hA.exists_isMaxOn ⟨0,h0⟩ continuous_id.continuousOn
  have lt : t < r := lt_of_le_of_ne ht.1.2 (fun h => no (h ▸ ht.2))
  have ft : f t ∈ T := ht.2
  refine ⟨t,ht.1.1,(mem_frontier_iff_notMem_interior ft).2 ?_⟩
  intro hi
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hf.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi))
  obtain ⟨s,u,w⟩ := exists_between (lt_min lt hab.2)
  have hsa : s ∈ A := ⟨⟨ht.1.1.trans u.le,(lt_min_iff.mp w).1.le⟩,
    (show f s ∈ T from interior_subset (show f s ∈ interior T from hs ⟨hab.1.trans u,(lt_min_iff.mp w).2⟩))⟩
  exact u.not_ge (isMaxOn_iff.mp hm s hsa)
lemma mono {K T : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K)
    (hT : IsCompact T) (hKT : K ⊆ T) :
    μH[1] (frontier K) ≤ μH[1] (frontier T) := by
  by_cases hn : K.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, frontier_empty, measure_empty]
    exact zero_le
  have E (x : ℂ) : ∃ y ∈ K, ∀ z ∈ K, ⟪x-y, z-y⟫ ≤ 0 := by
    obtain ⟨y, hy, hm⟩ := exists_norm_eq_iInf_of_complete_convex hn hK.isComplete hc x
    exact ⟨y, hy, (norm_eq_iInf_iff_real_inner_le_zero hc hy).1 hm⟩
  choose p hp hprop using E
  have hnrm (x y : ℂ) : ‖p x - p y‖ ≤ ‖x - y‖ := by
    have h₁ := hprop x (p y) (hp y)
    have h₂ := hprop y (p x) (hp x)
    have h₃ := real_inner_le_norm (x-y) (p x-p y)
    have h₄ : ⟪x - y, p x - p y⟫ =
        ‖p x - p y‖ ^ 2 - ⟪x - p x, p y - p x⟫ -
          ⟪y - p y, p x - p y⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [h₄] at h₃
    by_contra! h
    nlinarith [mul_pos ((norm_nonneg _).trans_lt h) (sub_pos.mpr h)]
  have hlip : LipschitzWith 1 p := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_norm] using hnrm x y
  have hfix (x : ℂ) (hx : x ∈ K) : p x = x := by
    have H := hprop x x hx
    rw [real_inner_self_eq_norm_sq] at H
    have : ‖x - p x‖ = 0 := by nlinarith [norm_nonneg (x - p x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
  have houter : Kᶜ ⊆ p ⁻¹' (p '' frontier T) := by
    intro x hx
    have hv : x - p x ≠ 0 := sub_ne_zero.mpr (fun h => hx (h ▸ hp x))
    obtain ⟨t, ht, hq⟩ := ray hT (hKT (hp x)) hv
    let q := p x + t • (x - p x)
    have hpq : p q = p x := by
      have h₁ := hprop q (p x) (hp x)
      have h₂ := hprop x (p q) (hp q)
      have he : q - p q = t • (x - p x) - (p q - p x) := by dsimp [q]; abel
      have hneg : p x - p q = -(p q - p x) := by abel
      rw [he, inner_sub_left, real_inner_smul_left, hneg, inner_neg_right, inner_neg_right,
        real_inner_self_eq_norm_sq] at h₁
      have H : ‖p q - p x‖ = 0 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ht h₂, norm_nonneg (p q-p x)]
      exact sub_eq_zero.mp (norm_eq_zero.mp H)
    exact ⟨q, hq, hpq⟩
  have hclose : IsClosed (p ⁻¹' (p '' frontier T)) :=
    ((hT.of_isClosed_subset isClosed_frontier (by
      rw [frontier, hT.isClosed.closure_eq]
      exact sdiff_subset)).image hlip.continuous).isClosed.preimage hlip.continuous
  have hsubset : frontier K ⊆ p '' frontier T := by
    intro x hx
    have hx' : x ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hx
    have hh := (closure_minimal houter hclose) (show x ∈ closure Kᶜ from by
      rw [closure_compl]
      exact hx.2)
    simpa only [mem_preimage, hfix x hx'] using hh
  exact (measure_mono hsubset).trans (by
    simpa using (hlip.hausdorffMeasure_image_le (d := 1) (by norm_num) (frontier T)))
def big : Cut := ⟨10000000+1/1000,10000000+1/1000,1,by norm_num,by norm_num,by norm_num [L],by norm_num [L],by norm_num,by norm_num⟩
def tiny : Cut := ⟨3428/1000,3428/1000,1,by norm_num,by norm_num,by norm_num [L],by norm_num [L],by norm_num,by norm_num⟩
lemma gap : len P + len tiny < len big + len R := by
  have H (x y : ℝ) (i : 0 ≤ y) (j : x ≤ y^2) := Real.sqrt_le_iff.mpr ⟨i,j⟩
  have J (x y : ℝ) (i : 0 ≤ x) (j : y^2 ≤ x) := Real.le_sqrt_of_sq_le j
  have a := H (P.a^2+P.b^2) (141421356245/10000) (by norm_num) (by norm_num [P])
  have b := H (tiny.a^2+tiny.b^2) (4848/1000) (by norm_num) (by norm_num [tiny])
  have c := J (big.a^2+big.b^2) (14142135625/1000) (by positivity) (by norm_num [big])
  have d := J (R.a^2+R.b^2) 5 (by positivity) (by norm_num [R])
  unfold len
  simp only [P,tiny,big,R] at *
  linarith
lemma cvg (g : ℂ ≃ᵢ ℂ) : Convex ℝ (g '' U ∩ V) := by
  apply Convex.inter _ (cv P R)
  exact (cv P Q).affine_image g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
lemma inside : S big R ⊆ sw '' U ∩ V := by
  intro z hz
  have i : X (sw z) = Y z := rfl
  have j : Y (sw z) = X z := rfl
  refine ⟨⟨sw z,?_,rfl⟩,?_⟩ <;>
    simp only [U,V,S,K,P,R,Q,big,mem_setOf_eq,xn,yn,i,j] at hz ⊢ <;> grind
lemma outside (g : ℂ ≃ᵢ ℂ) (h : volume (U ∩ V) ≤ volume (g '' U ∩ V)) :
    g '' U ∩ V ⊆ S P tiny := by
  obtain ⟨i,j⟩ := rigid g (miss _ ((cp P Q).image g.continuous).measurableSet h)
  intro z hz
  have a := abs_le.mp (i z hz.2)
  have b := abs_le.mp (j z hz.2)
  have c := (inv g hz.1).2.2.2
  have d := hz.2.2.2.2
  refine ⟨hz.2.1,hz.2.2.1,hz.2.2.2.1,?_⟩
  simp only [Q,R,tiny,X,Y,neg_re,neg_im,δ,Function.comp_apply] at a b c d ⊢
  linarith
lemma impossible (g : ℂ ≃ᵢ ℂ) (h : volume (U ∩ V) ≤ volume (g '' U ∩ V))
    (j : μH[1] (frontier (sw '' U ∩ V)) ≤ μH[1] (frontier (g '' U ∩ V))) : False := by
  have c (f : ℂ ≃ᵢ ℂ) : IsCompact (f '' U ∩ V) :=
    ((cp P Q).image f.continuous).inter_right (closedS P R)
  have H := (mono (cp big R) (cv big R) (c sw.toIsometryEquiv) inside).trans
    (j.trans (mono (c g) (cvg g) (cp P tiny) (outside g h)))
  rw [per,per] at H
  exact (ENNReal.ofReal_lt_ofReal_iff (by
    unfold len
    have := big.la
    have := big.lb
    have := R.la
    have := R.lb
    linarith [big.la,big.lb,R.la,R.lb,R.ha,Real.sqrt_nonneg (big.a^2+big.b^2),
      Real.sqrt_nonneg (R.a^2+R.b^2)]) |>.mpr gap).not_ge H
abbrev E2 := EuclideanSpace ℝ (Fin 2)
def e : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
lemma ev (W : Set ℂ) : volume (e '' W) = volume W := by
  have h : MeasurePreserving e.symm.toHomeomorph.toMeasurableEquiv := e.symm.measurePreserving
  have E : e '' W = e.symm.toHomeomorph.toMeasurableEquiv ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e.symm x, by simpa using hx, by simp⟩
  rw [E, h.measure_preimage_equiv]
lemma eh (W : Set ℂ) : μH[1] (frontier (e '' W)) = μH[1] (frontier W) := by
  have H := e.toHomeomorph.image_frontier W
  simp only [LinearIsometryEquiv.coe_toHomeomorph] at H
  rw [← H]
  exact e.isometry.hausdorffMeasure_image (.inl (by norm_num)) _
lemma key (h : E2 ≃ᵢ E2) (A B : Set ℂ) :
    h '' (e '' A) ∩ e '' B = e '' ((e.toIsometryEquiv.trans (h.trans e.symm.toIsometryEquiv)) '' A ∩ B) := by
  rw [Set.image_inter e.injective, Set.image_image, Set.image_image]
  congr 1
  ext x
  simp
lemma key2 (f : ℂ ≃ᵢ ℂ) (A B : Set ℂ) :
    (e.symm.toIsometryEquiv.trans (f.trans e.toIsometryEquiv)) '' (e '' A) ∩ e '' B = e '' (f '' A ∩ B) := by
  rw [Set.image_inter e.injective, Set.image_image, Set.image_image]
  congr 1
  ext x
  simp
lemma final : ¬ (type_of% @OMA.S_mo_413124.main) := by
  intro H
  have ci (W : Set ℂ) (hW : (interior W).Nonempty) : (interior (e '' W)).Nonempty := by
    have := e.toHomeomorph.image_interior W
    simp only [LinearIsometryEquiv.coe_toHomeomorph] at this
    rw [← this]
    exact hW.image _
  have lQR : len Q = len R := by
    simp only [len, Q, R]
    ring_nf
  obtain ⟨g, h1, h2⟩ := H (e '' U) (e '' V) ((cv P Q).linear_image e.toLinearMap)
    ((cp P Q).image e.continuous) (ci _ (inn P Q)) ((cv P R).linear_image e.toLinearMap)
    ((cp P R).image e.continuous) (ci _ (inn P R)) (by rw [ev, ev, vols])
    (by rw [eh, eh, per, per, lQR])
    (by rw [e.isometry.diam_image, e.isometry.diam_image, diameter, diameter])
  apply impossible (e.toIsometryEquiv.trans (g.trans e.symm.toIsometryEquiv))
  · have := h1 (e.symm.toIsometryEquiv.trans ((IsometryEquiv.refl ℂ).trans e.toIsometryEquiv))
    rw [key2, key, ev, ev] at this
    have hr : (IsometryEquiv.refl ℂ : ℂ → ℂ) '' U = U := Set.image_id U
    rw [hr] at this
    exact this
  · have := h2 (e.symm.toIsometryEquiv.trans (sw.toIsometryEquiv.trans e.toIsometryEquiv))
    rw [key2, key, eh, eh] at this
    exact this
end
end OMA_Helpers
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413124.main) := OMA_Helpers.final
