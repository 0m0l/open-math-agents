import OMAStatements.S_mo_264642

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter
open scoped ENNReal Topology
def gridConditions (k : ℕ) (P : Set Pt) : Prop :=
  (∀ a : Fin k × Fin k, center a ∈ P) ∧
    ∀ p ∈ P, p.1 ∈ Icc (halfCell k) (1-halfCell k) ∧ p.2 ∈ Icc (halfCell k) (1-halfCell k)

theorem pathConditions {k : ℕ} (hk : 0 < k) (e : Fin (k*k) ≃ Fin k × Fin k) :
    gridConditions k (gridPath e) := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have bound (i : Fin k) : ((i.val:ℝ)+1/2)/k ∈ Icc (halfCell k) (1-halfCell k) := by
    have H : (i.val:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
    unfold halfCell
    constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
  refine ⟨fun a => Or.inl ⟨e.symm a,by simp⟩,?_⟩
  rintro p (⟨i,rfl⟩|⟨i,j,_,t,ht,rfl⟩)
  · exact ⟨bound _,bound _⟩
  · have mix {a b : ℝ} (ha : a ∈ Icc (halfCell k) (1-halfCell k))
        (hb : b ∈ Icc (halfCell k) (1-halfCell k)) :
        (1-t)*a+t*b ∈ Icc (halfCell k) (1-halfCell k) := by
      exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1),
        mul_nonneg ht.1 (sub_nonneg.mpr hb.1)],
        by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hb.2)]⟩
    exact ⟨mix (bound _) (bound _),mix (bound _) (bound _)⟩

theorem nearest {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i : Fin k, |x-((i.val:ℝ)+1/2)/k| ≤ halfCell k := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  let i := min ⌊x*k⌋₊ (k-1)
  have ik : i < k := lt_of_le_of_lt (min_le_right _ _) (by omega)
  refine ⟨⟨i,ik⟩,?_⟩
  have li : (i:ℝ) ≤ x*k := (by exact_mod_cast min_le_left ⌊x*k⌋₊ (k-1) : (i:ℝ) ≤ ⌊x*k⌋₊).trans
    (Nat.floor_le (mul_nonneg hx.1 K.le))
  have hi : x*k ≤ i+1 := by
    dsimp [i]
    by_cases h : ⌊x*k⌋₊ ≤ k-1
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right (by omega)]
      rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) K.le]
  rw [abs_le]
  unfold halfCell
  constructor <;> field_simp <;> linarith

theorem corner {k : ℕ} (hk : 0 < k) {P : Set Pt} (h : gridConditions k P)
    {r : ℝ} (hr : 0 ≤ r) : sq ⊆ tube P r ↔ radius k ≤ r := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have H : 0 < halfCell k := by unfold halfCell; positivity
  have R : 0 < radius k := by unfold radius; positivity
  have rr : (radius k)^2 = 2*(halfCell k)^2 := by
    simp [radius,halfCell,div_pow,Real.sq_sqrt]
    ring
  constructor
  · intro fills
    obtain ⟨p,hp,d⟩ := (fills (show ((0,0):Pt) ∈ sq from ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩)).2
    have b := h.2 p hp
    simp [d2] at d
    nlinarith [sq_le_sq' (show -p.1 ≤ halfCell k by linarith [b.1.1]) b.1.1,
      sq_le_sq' (show -p.2 ≤ halfCell k by linarith [b.2.1]) b.2.1]
  · intro ge z hz
    obtain ⟨i,hi⟩ := nearest hk hz.1
    obtain ⟨j,hj⟩ := nearest hk hz.2
    refine ⟨hz,center (i,j),h.1 _,?_⟩
    change (z.1-_ )^2+(z.2-_)^2 ≤ r^2
    dsimp only [center,Prod.fst,Prod.snd]
    nlinarith [sq_le_sq.mpr (hi.trans_eq (abs_of_pos H).symm),sq_le_sq.mpr (hj.trans_eq (abs_of_pos H).symm),mul_self_le_mul_self R.le ge]

theorem squareVolume : volume sq = 1 := by
  rw [sq,show (volume : Measure Pt) = volume.prod volume by rfl,Measure.prod_prod]
  simp [Real.volume_Icc]
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter
open scoped ENNReal Topology

theorem areaThreshold {k : ℕ} (hk : 0 < k) {P : Set Pt} (h : gridConditions k P)
    {r : ℝ} (hr : 0 ≤ r) : volume (tube P r) = 1 ↔ radius k ≤ r := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  let R := Real.sqrt 2
  have R0 : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  have RR : R^2 = 2 := Real.sq_sqrt (by norm_num)
  let a := halfCell k
  have a0 : 0 < a := by dsimp [a,halfCell]; positivity
  have a1 : a ≤ 1 := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [a,halfCell]
    rw [div_le_one (by positivity)]
    linarith
  have ra : radius k = R*a := by dsimp [a,R,radius,halfCell]; ring
  constructor
  · intro eq
    by_contra small
    have lt : r < R*a := by simpa [ra] using lt_of_not_ge small
    let s := (a-r/R)/2
    have frac : r/R < a := (div_lt_iff₀ R0).mpr (by linarith)
    have s0 : 0 < s := by dsimp [s]; linarith
    have sa : s ≤ a := by dsimp [s]; linarith [div_nonneg hr R0.le]
    have rs : r < R*(a-s) := by
      have : s < a-r/R := by dsimp [s]; linarith
      have := (div_lt_iff₀ R0).mp (show r/R < a-s by linarith)
      linarith
    let Q : Set Pt := Ioo (0:ℝ) s ×ˢ Ioo (0:ℝ) s
    have hQ : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
    have dis : Disjoint (tube P r) Q := by
      apply disjoint_left.mpr
      rintro z ⟨_,p,hp,dist⟩ hz
      have b := h.2 p hp
      have δ : 0 ≤ a-s := sub_nonneg.mpr sa
      have hx : a-s ≤ p.1-z.1 := by linarith [b.1.1,hz.1.2]
      have hy : a-s ≤ p.2-z.2 := by linarith [b.2.1,hz.2.2]
      have strict := mul_self_lt_mul_self hr rs
      unfold d2 at dist
      nlinarith [sq_le_sq₀ δ (δ.trans hx) |>.mpr hx, sq_le_sq₀ δ (δ.trans hy) |>.mpr hy,
        congrArg (fun q : ℝ => q*(a-s)^2) RR]
    have sub : tube P r ∪ Q ⊆ sq := by
      rintro z (h|h)
      · exact h.1
      · exact ⟨⟨h.1.1.le,h.1.2.le.trans (sa.trans a1)⟩,⟨h.2.1.le,h.2.2.le.trans (sa.trans a1)⟩⟩
    have m := measure_mono sub (μ := (volume : Measure Pt))
    rw [measure_union dis hQ,eq,squareVolume] at m
    have q : volume Q = ENNReal.ofReal s * ENNReal.ofReal s := by
      rw [show (volume : Measure Pt) = volume.prod volume by rfl,Measure.prod_prod]
      simp [Real.volume_Ioo]
    have v : 0 < volume Q := by rw [q]; positivity
    exact ((ENNReal.lt_add_right (by norm_num : (1:ℝ≥0∞) ≠ ⊤) v.ne')).not_ge m
  · intro ge
    have eq : tube P r = sq := Subset.antisymm (fun _ hz => hz.1) ((corner hk h hr).mpr ge)
    rw [eq,squareVolume]

def boxDist (B : Box) (p : Pt) := (gap B.xlo B.xhi p.1)^2+(gap B.ylo B.yhi p.2)^2

theorem gapBest {a b : ℝ} (ab : a ≤ b) (x : ℝ) :
    ∃ c ∈ Icc a b, |x-c| = gap a b x ∧ ∀ u ∈ Icc a b, gap a b x ≤ |x-u| := by
  rcases le_total x a with h|h
  · refine ⟨a,⟨le_rfl,ab⟩,?_,?_⟩
    have eq : gap a b x = a-x := by unfold gap; rw [max_eq_left (show x-b ≤ a-x by linarith),max_eq_left (show 0 ≤ a-x by linarith)]
    · rw [eq,abs_of_nonpos (by linarith)]; ring
    · intro u hu
      unfold gap
      rw [max_eq_left (show x-b ≤ a-x by linarith),max_eq_left (show 0 ≤ a-x by linarith),abs_of_nonpos (by linarith [hu.1])]
      linarith [hu.1]
  · rcases le_total x b with h'|h'
    · have eq : gap a b x = 0 := max_eq_right (max_le (by linarith) (by linarith))
      exact ⟨x,⟨h,h'⟩,by simp [eq],fun u _ => eq ▸ abs_nonneg _⟩
    · have eq : gap a b x = x-b := by unfold gap; rw [max_eq_right (show a-x ≤ x-b by linarith),max_eq_left (show 0 ≤ x-b by linarith)]
      exact ⟨b,⟨ab,le_rfl⟩,by rw [eq,abs_of_nonneg (sub_nonneg.mpr h')],fun u hu => by
        rw [eq,abs_of_nonneg (by linarith [hu.2])]; linarith [hu.2]⟩

theorem boxTest (B : Box) (p : Pt) (r : ℝ) :
    (∃ q ∈ boxSet B, d2 p q ≤ r^2) ↔ boxDist B p ≤ r^2 := by
  obtain ⟨u,hu,eu,mu⟩ := gapBest B.hx p.1
  obtain ⟨v,hv,ev,mv⟩ := gapBest B.hy p.2
  constructor
  · rintro ⟨q,hq,d⟩
    unfold boxDist; rw [← eu,← ev,sq_abs,sq_abs]
    exact (add_le_add (sq_le_sq.mpr (eu.trans_le (mu q.1 hq.1))) (sq_le_sq.mpr (ev.trans_le (mv q.2 hq.2)))).trans d
  · intro d
    refine ⟨(u,v),⟨hu,hv⟩,?_⟩
    simpa [boxDist,← eu,← ev,d2] using d

def slice (B : Box) (r x : ℝ) : Set ℝ :=
  if (gap B.xlo B.xhi x)^2 ≤ r^2 then
    let s := Real.sqrt (r^2-(gap B.xlo B.xhi x)^2)
    Icc (B.ylo-s) (B.yhi+s)
  else ∅

theorem inSlice (B : Box) (r x y : ℝ) : y ∈ slice B r x ↔ boxDist B (x,y) ≤ r^2 := by
  unfold slice boxDist
  dsimp only
  split_ifs with h
  · have H := Real.sq_sqrt (sub_nonneg.mpr h)
    have N := Real.sqrt_nonneg (r^2-gap B.xlo B.xhi x^2)
    have G : 0 ≤ gap B.ylo B.yhi y := le_max_right _ _
    have iff : (gap B.ylo B.yhi y)^2 ≤ r^2-(gap B.xlo B.xhi x)^2 ↔
        gap B.ylo B.yhi y ≤ Real.sqrt (r^2-(gap B.xlo B.xhi x)^2) := by
      calc _ ↔ (gap B.ylo B.yhi y)^2 ≤ (Real.sqrt (r^2-gap B.xlo B.xhi x^2))^2 := by rw [H]
        _ ↔ _ := sq_le_sq₀ G N
    rw [← le_sub_iff_add_le',iff]
    simp only [gap,max_le_iff,mem_Icc]
    constructor <;> rintro h
    · exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,N⟩
    · exact ⟨by linarith [h.1.1],by linarith [h.1.2]⟩
  · simp only [mem_empty_iff_false,false_iff]
    nlinarith [sq_nonneg (gap B.ylo B.yhi y)]
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set Filter Metric
open scoped Topology
local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

theorem foldId {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : fold x = x := by
  rw [fold,(AddCircle.norm_coe_eq_abs_iff (2:ℝ) (by norm_num)).mpr,abs_of_nonneg hx.1]
  simpa [abs_of_nonneg hx.1] using hx.2

theorem modEq (x : ℝ) (k : ℤ) : ((x+2*(k:ℝ) : ℝ):Circle) = (x:Circle) := by
  rw [show 2*(k:ℝ) = k • (2:ℝ) by simp [zsmul_eq_mul,mul_comm],AddCircle.coe_add,AddCircle.coe_zsmul]
  rw [AddCircle.coe_period,smul_zero,add_zero]

theorem period (a b : ℝ) (m : ℤ) (q : ℕ) (hq : 0 < q) :
    Function.Periodic (flight a b ((m:ℝ)/q)) (2*q) := by
  have Q : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  intro t
  apply Prod.ext
  · change ‖((a+(t+2*q):ℝ):Circle)‖ = ‖((a+t:ℝ):Circle)‖
    rw [show a+(t+2*(q:ℝ)) = (a+t)+2*((q:ℤ):ℝ) by push_cast; ring,modEq]
  · change ‖((b+(m:ℝ)/q*(t+2*q):ℝ):Circle)‖ = ‖((b+(m:ℝ)/q*t:ℝ):Circle)‖
    rw [show b+(m:ℝ)/q*(t+2*q) = (b+(m:ℝ)/q*t)+2*(m:ℝ) by field_simp; ring,modEq]

theorem finiteOrbitNet (s ε : ℝ) (hs : Irrational s) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ z : Circle, ∃ n : ℤ, n.natAbs ≤ B ∧ dist z (n • ((2*s:ℝ):Circle)) < ε := by
  have hd : DenseRange (fun n : ℤ => n • ((2*s:ℝ):Circle)) := by
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa using hs
  obtain ⟨S,cover⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℤ => ball (n • ((2*s:ℝ):Circle)) ε) (fun _ => isOpen_ball)
    (fun z _ => by
      obtain ⟨n,hn⟩ := (Metric.denseRange_iff.mp hd) z ε hε
      exact mem_iUnion.mpr ⟨n,hn⟩)
  refine ⟨∑ n ∈ S, n.natAbs,?_⟩
  intro z
  obtain ⟨n,hn,hz⟩ := mem_iUnion₂.mp (cover (mem_univ z))
  exact ⟨n,Finset.single_le_sum (fun i _ => Nat.zero_le i.natAbs) hn,hz⟩

theorem irrFills (s ε : ℝ) (hs : Irrational s) (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ b : ℝ, sq ⊆ tube (trace a b s T) ε := by
  obtain ⟨B,hB⟩ := finiteOrbitNet s ε hs hε
  refine ⟨4*(B:ℝ)+4,by positivity,?_⟩
  intro a ha b z hz
  let j : ℤ := (B:ℤ)+1
  let z0 := b+s*(z.1-a)+2*s*(j:ℝ)
  obtain ⟨n,hn,near⟩ := hB ((z.2:Circle)-(z0:Circle))
  have nla : -((B:ℤ)) ≤ n := by omega
  have nqa : n ≤ (B:ℤ) := by omega
  have lo : -(B:ℝ) ≤ (n:ℝ) := by exact_mod_cast nla
  have hi : (n:ℝ) ≤ (B:ℝ) := by exact_mod_cast nqa
  let t : ℝ := z.1-a+2*((j:ℝ)+(n:ℝ))
  have ht : t ∈ Icc (0:ℝ) (4*(B:ℝ)+4) := by
    dsimp [t,j]; push_cast
    constructor <;> linarith [hz.1.1,hz.1.2,ha.1,ha.2]
  refine ⟨hz,flight a b s t,⟨t,ht,rfl⟩,?_⟩
  have xEq : fold (a+t) = z.1 := by
    unfold fold
    rw [show a+t = z.1+2*(((j+n:ℤ):ℝ)) by dsimp [t]; push_cast; ring,modEq]
    exact foldId hz.1
  have yEq : ((b+s*t:ℝ):Circle) = (z0:Circle)+n • ((2*s:ℝ):Circle) := by
    rw [← AddCircle.coe_zsmul,← AddCircle.coe_add]
    congr 1
    dsimp [t,z0]; simp [zsmul_eq_mul]; ring
  have dy : dist (z.2:Circle) ((b+s*t:ℝ):Circle) < ε := by
    rw [yEq,dist_eq_norm]
    rw [dist_eq_norm] at near
    convert near using 2 <;> abel
  have yy : |z.2-fold (b+s*t)| < ε := by
    have d := (abs_norm_sub_norm_le (z.2:Circle) ((b+s*t:ℝ):Circle)).trans_lt (by simpa [dist_eq_norm] using dy)
    change |fold z.2 - fold (b+s*t)| < ε at d
    rwa [foldId hz.2] at d
  change (z.1-fold (a+t))^2+(z.2-fold (b+s*t))^2 ≤ ε^2
  rw [xEq,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact sq_le_sq.mpr (yy.le.trans_eq (abs_of_pos hε).symm)

theorem horizontal (r T : ℝ) (hr : 0 ≤ r) (small : r < 1) : ¬ sq ⊆ tube (trace 0 0 0 T) r := by
  intro fills
  obtain ⟨_,⟨t,_,rfl⟩,d⟩ := (fills (show ((0,1):Pt) ∈ sq from ⟨⟨le_rfl,zero_le_one⟩,⟨zero_le_one,le_rfl⟩⟩)).2
  simp [d2,flight,fold] at d
  nlinarith [sq_nonneg (fold t),mul_self_lt_mul_self hr small]
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter
open scoped ENNReal Topology

def intervals : List Pt → Set ℝ
  | [] => ∅
  | p::l => Icc p.1 p.2 ∪ intervals l

theorem intervalLength (l : List Pt) (a b : ℝ) :
    volume.real (Icc a b ∩ intervals l) = lengthIn l a b := by
  induction l generalizing a b with
  | nil => simp [intervals,lengthIn]
  | cons p l ih =>
    let U := Icc (max a p.1) (min b p.2)
    let V := Icc a b ∩ intervals l
    have hu : Icc a b ∩ Icc p.1 p.2 = U := by
      ext z; simp [U,mem_Icc]; tauto
    have us : U ⊆ Icc a b := by rw [← hu]; exact inter_subset_left
    have eq : Icc a b ∩ intervals (p::l) = U ∪ V := by rw [intervals,inter_union_distrib_left,hu]
    have eq' : U ∩ V = U ∩ intervals l := by
      ext z; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,us h.1,h.2⟩⟩
    have h := measureReal_union_add_inter' (μ := (volume : Measure ℝ)) (s := U) (t := V)
      measurableSet_Icc (measure_Icc_lt_top.ne) (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)
    change volume.real (Icc a b ∩ intervals (p::l)) = max (_-_) 0 + lengthIn l a b - lengthIn l _ _
    rw [eq,← ih,← ih]
    rw [eq',show volume.real U = _ from Real.volume_real_Icc] at h
    linarith

theorem sliceEnds (B : Box) (r x : ℝ) :
    Icc (sectionEnds B r x).1 (sectionEnds B r x).2 = slice B r x := by
  unfold sectionEnds slice
  split_ifs <;> simp

theorem boxesMeas (l : List Box) (r : ℝ) : MeasurableSet (tube (pathBoxes l) r) := by
  induction l with
  | nil => simp [pathBoxes,tube]
  | cons B l ih =>
    have eq : tube (pathBoxes (B::l)) r =
        (sq ∩ {z | boxDist B z ≤ r^2}) ∪ tube (pathBoxes l) r := by
      ext z
      simp only [tube,pathBoxes,mem_setOf_eq,mem_inter_iff,mem_union]
      rw [← boxTest]
      constructor
      · rintro ⟨s,q,hm,hq⟩
        rcases hm with hm|hm
        exacts [Or.inl ⟨s,q,hm,hq⟩,Or.inr ⟨s,q,hm,hq⟩]
      · rintro (⟨s,q,hm,hq⟩|⟨s,q,hm,hq⟩)
        exacts [⟨s,q,Or.inl hm,hq⟩,⟨s,q,Or.inr hm,hq⟩]
    rw [eq]
    have hc : Continuous (boxDist B) := by unfold boxDist gap; fun_prop
    exact ((measurableSet_Icc.prod measurableSet_Icc).inter (isClosed_le hc continuous_const).measurableSet).union ih

theorem rayIntervals (l : List Box) (r x y : ℝ) :
    (∃ q ∈ pathBoxes l, d2 (x,y) q ≤ r^2) ↔ y ∈ intervals (l.map fun B => sectionEnds B r x) := by
  induction l with
  | nil => simp [pathBoxes,intervals]
  | cons B l ih =>
    simp only [List.map_cons,intervals,pathBoxes,mem_union,sliceEnds,inSlice,← boxTest,← ih]
    constructor
    · rintro ⟨q,h|h,d⟩
      exacts [Or.inl ⟨q,h,d⟩,Or.inr ⟨q,h,d⟩]
    · rintro (⟨q,h,d⟩|⟨q,h,d⟩)
      exacts [⟨q,Or.inl h,d⟩,⟨q,Or.inr h,d⟩]

theorem areaFormula (l : List Box) (r : ℝ) : volume (tube (pathBoxes l) r) =
    ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (lengthIn (l.map fun B => sectionEnds B r x) 0 1) := by
  rw [show (volume : Measure Pt) = volume.prod volume by rfl, Measure.prod_apply (boxesMeas l r),
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hx]
    have eq : Prod.mk x ⁻¹' tube (pathBoxes l) r =
        Icc (0:ℝ) 1 ∩ intervals (l.map fun B => sectionEnds B r x) := by
      ext y
      change ((x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1) ∧ _) ↔ _
      rw [rayIntervals]
      simp [hx]
    rw [eq,← intervalLength,measureReal_def,ENNReal.ofReal_toReal]
    exact measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne
  · rw [indicator_of_notMem hx]
    have eq : Prod.mk x ⁻¹' tube (pathBoxes l) r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun _ hy => hx hy.1.1
    rw [eq,measure_empty]
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
instance : Fintype Side := ⟨{.bottom,.top,.left,.right},by intro x; cases x <;> simp⟩

instance : MeasurableSingletonClass Side := ⟨fun _ => trivial⟩

def inner (h : ℝ) (q : Pt) : Prop := q.1 ∈ Icc h (1-h) ∧ q.2 ∈ Icc h (1-h)

def nearBox (r : ℝ) (q p : Pt) : Prop := |q.1-p.1| ≤ r ∧ |q.2-p.2| ≤ r

theorem insideFrame (s : Side) {q : Pt} {h : ℝ} (hq : inner h q) : inner h (unframe s q) := by
  rcases hq with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases s <;> simp only [inner,unframe,Prod.fst,Prod.snd,mem_Icc] <;> constructor <;> constructor <;> linarith

theorem transfer (s : Side) {q p : Pt} {h : ℝ} (hn : nearBox h (unframe s q) p) : nearBox h q (frame s p) := by
  cases s <;> simp only [nearBox,unframe,frame,Prod.fst,Prod.snd,abs_le] at hn ⊢ <;>
    rcases hn with ⟨⟨a,b⟩,⟨c,d⟩⟩ <;> constructor <;> constructor <;> linarith

theorem chanceBounds {k : ℕ} (hk : 0 < k) : 0 < chance k ∧ chance k < 1 := by
  have K : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold chance
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_left K Real.pi_pos.le])⟩

theorem markBounds {k : ℕ} (hk : 0 < k) (s : Side) (b : ℝ) (q : Pt) :
    0 ≤ startMark k s b q ∧ startMark k s b q + chance k ≤ 1 := by
  have cp := chanceBounds hk
  unfold startMark direction
  constructor
  · exact le_min (div_nonneg (arccos_nonneg _) pi_pos.le) (by linarith [cp.2])
  · linarith [min_le_right (arccos (((unframe s q).1-b) / sqrt (((unframe s q).1-b)^2+(unframe s q).2^2))/π) (1-chance k)]

theorem aimed {k : ℕ} (hk : 0 < k) (s : Side) (b : unitInterval) (q : Pt) (hq : inner (halfCell k) q)
    (u : unitInterval) (hu : (u:ℝ) ∈ Icc (startMark k s b q) (startMark k s b q + chance k)) :
    ∃ p ∈ chord s b u, nearBox (halfCell k) q p := by
  let c := unframe s q
  have hc : inner (halfCell k) c := insideFrame s hq
  let d := sqrt ((c.1-b)^2+c.2^2)
  let φ := direction b c
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have h0 : 0 < halfCell k := by unfold halfCell; positivity
  have cy : 0 < c.2 := h0.trans_le hc.2.1
  have dd : d^2 = (c.1-b)^2+c.2^2 := sq_sqrt (by positivity)
  have dp : 0 < d := sqrt_pos.mpr (by positivity)
  have dx1 : |c.1-b| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1.1,b.2.2],by linarith [hc.1.2,b.2.1]⟩
  have d2 : d ≤ 2 := by
    nlinarith [sq_le_sq.mpr (dx1.trans_eq (abs_of_pos zero_lt_one).symm),sq_le_sq' (show -(1:ℝ) ≤ c.2 by linarith) (show c.2 ≤ 1 by linarith [hc.2.2])]
  have hcos : d*cos φ = c.1-b := by
    have e : |c.1-b| ≤ d := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg c.2]) dp.le
    have lo := (le_div_iff₀ dp).mpr (show (-1:ℝ)*d ≤ c.1-b by linarith [(abs_le.mp e).1])
    have hi := (div_le_iff₀ dp).mpr (show c.1-b ≤ (1:ℝ)*d by linarith [(abs_le.mp e).2])
    rw [show φ = arccos ((c.1-b)/d) from rfl,cos_arccos lo hi]
    field_simp
  have sin0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have hsin : d*sin φ = c.2 := by
    have E := congrArg (fun x : ℝ => d^2*x) (sin_sq_add_cos_sq φ)
    have F := congrArg (fun x : ℝ => x^2) hcos
    nlinarith [mul_nonneg dp.le sin0]
  have angle0 : 0 ≤ φ/π := div_nonneg (arccos_nonneg _) pi_pos.le
  have angle1 : φ/π ≤ 1 := (div_le_one pi_pos).mpr (arccos_le_pi _)
  change min (φ/π) (1-chance k) ≤ (u:ℝ) ∧ (u:ℝ) ≤ min (φ/π) (1-chance k)+chance k at hu
  have delta : |(u:ℝ)-φ/π| ≤ chance k := by
    rw [abs_le]
    rcases le_total (φ/π) (1-chance k) with l|l
    · rw [min_eq_left l] at hu; constructor <;> linarith [(chanceBounds hk).1,hu.1,hu.2]
    · rw [min_eq_right l] at hu; constructor <;> linarith [hu.1,hu.2]
  have ang : |π*(u:ℝ)-φ| ≤ π*chance k := by
    rw [show π*(u:ℝ)-φ = π*((u:ℝ)-φ/π) by field_simp,abs_mul,abs_of_pos pi_pos]
    exact mul_le_mul_of_nonneg_left delta pi_pos.le
  have dist (f : ℝ → ℝ) (lip : |f (π*u)-f φ| ≤ |π*(u:ℝ)-φ|) :
      |d*(f (π*u)-f φ)| ≤ halfCell k := by
    rw [abs_mul,abs_of_pos dp]
    calc d*|f (π*u)-f φ| ≤ 2*(π*chance k) := mul_le_mul d2 (lip.trans ang) (abs_nonneg _) (by norm_num)
         _ ≤ halfCell k := by unfold halfCell chance; field_simp; linarith
  let p := localRay b (π*u) d
  have near : nearBox (halfCell k) c p := by
    constructor
    · have h := dist cos (abs_cos_sub_cos_le (π*u) φ)
      change |c.1-((b:ℝ)+d*cos (π*u))| ≤ _
      rw [show c.1-((b:ℝ)+d*cos (π*u)) = -(d*(cos (π*u)-cos φ)) by linarith,abs_neg]
      exact h
    · have h := dist sin (abs_sin_sub_sin_le (π*u) φ)
      change |c.2-d*sin (π*u)| ≤ _
      rw [show c.2-d*sin (π*u) = -(d*(sin (π*u)-sin φ)) by linarith,abs_neg]
      exact h
  have pIn : p ∈ sq := by
    rcases near with ⟨h1,h2⟩
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith [hc.1.1,h1.2],by linarith [hc.1.2,h1.1]⟩,⟨by linarith [hc.2.1,h2.2],by linarith [hc.2.2,h2.1]⟩⟩
  exact ⟨frame s p,⟨d,dp.le,pIn,rfl⟩,transfer s near⟩
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter
open scoped ENNReal Topology

instance (n : ℕ) : IsProbabilityMeasure (volume : Measure (Hist n)) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (volume : Measure unitInterval))
  | succ n ih => exact inferInstanceAs (IsProbabilityMeasure (volume : Measure (Hist n × unitInterval)))

theorem startMarkMeas {X : Type*} [MeasurableSpace X] {f : X → Side × unitInterval}
    (hf : Measurable f) (k : ℕ) (q : Pt) :
    Measurable (fun x => startMark k (f x).1 (f x).2 q) := by
  have m1 : Measurable (fun s : Side => (unframe s q).1) := measurable_of_countable _
  have m2 : Measurable (fun s : Side => (unframe s q).2) := measurable_of_countable _
  have mX := m1.comp hf.fst; have mY := m2.comp hf.fst
  unfold startMark direction
  apply Measurable.min _ measurable_const
  apply Measurable.div _ measurable_const
  apply Real.continuous_arccos.measurable.comp
  apply Measurable.div
  · exact mX.sub (measurable_subtype_coe.comp hf.snd)
  · exact Real.continuous_sqrt.measurable.comp (((mX.sub (measurable_subtype_coe.comp hf.snd)).pow_const 2).add (mY.pow_const 2))

theorem missMeas {k : ℕ} (S : Starts) (hS : ∀ n, Measurable (S n)) (q : Pt) (n : ℕ) :
    MeasurableSet (missed k S q n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    let f (h : Hist n × unitInterval) := startMark k (S n h.1).1 (S n h.1).2 q
    have m : Measurable f := (startMarkMeas (hS n) k q).comp measurable_fst
    have u : Measurable (fun h : Hist n × unitInterval => (h.2:ℝ)) := measurable_subtype_coe.comp measurable_snd
    exact (measurable_fst ih).inter ((measurableSet_le m u).inter (measurableSet_le u (m.add_const _))).compl

theorem missMass {k : ℕ} (hk : 0 < k) (S : Starts) (hS : ∀ n, Measurable (S n)) (q : Pt) (n : ℕ) :
    volume (missed k S q n) = (1-ENNReal.ofReal (chance k))^n := by
  induction n with
  | zero => simp [missed]
  | succ n ih =>
    let C : ℝ≥0∞ := 1-ENNReal.ofReal (chance k)
    let A : Set (Hist n × unitInterval) := missed k S q (n+1)
    have mA : MeasurableSet A := missMeas S hS q (n+1)
    change ((volume : Measure (Hist n)).prod (volume : Measure unitInterval)) A = _
    rw [Measure.prod_apply mA]
    have eq (h : Hist n) : volume (Prod.mk h ⁻¹' A) = (missed k S q n).indicator (fun _ => C) h := by
      by_cases good : h ∈ missed k S q n
      · let a := startMark k (S n h).1 (S n h).2 q
        have b := markBounds hk (S n h).1 (S n h).2 q
        have p := chanceBounds hk
        let lo : unitInterval := ⟨a,⟨b.1,by linarith [b.2,p.1]⟩⟩
        let hi : unitInterval := ⟨a+chance k,⟨by linarith [b.1,p.1],b.2⟩⟩
        have e : Prod.mk h ⁻¹' A = (Icc lo hi)ᶜ := by
          ext u; change (_ ∧ _) ↔ _; simp only [good,true_and]; rfl
        rw [e,measure_compl measurableSet_Icc (measure_ne_top _ _),measure_univ,
          unitInterval.volume_Icc,indicator_of_mem good]
        simp [lo,hi,C]
      · have e : Prod.mk h ⁻¹' A = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr; exact fun _ hh => good hh.1
        rw [e,measure_empty,indicator_of_notMem good]
    rw [lintegral_congr eq,lintegral_indicator (missMeas S hS q n),setLIntegral_const,ih,pow_succ]
    exact mul_comm _ _

theorem aimedEarlier {k : ℕ} (hk : 0 < k) (S : Starts) (q : Pt) (hq : inner (halfCell k) q)
    (n : ℕ) (h : Hist n) (good : h ∉ missed k S q n) : ∃ p ∈ draws S n h, nearBox (halfCell k) q p := by
  induction n with
  | zero => exact (good trivial).elim
  | succ n ih =>
    by_cases prev : h.1 ∈ missed k S q n
    · have hangle : (h.2:ℝ) ∈ Icc (startMark k (S n h.1).1 (S n h.1).2 q)
          (startMark k (S n h.1).1 (S n h.1).2 q+chance k) := by
        by_contra hn
        exact good ⟨prev,hn⟩
      obtain ⟨p,hp,near⟩ := aimed hk _ _ q hq h.2 hangle
      exact ⟨p,Or.inr hp,near⟩
    · obtain ⟨p,hp,near⟩ := ih h.1 prev
      exact ⟨p,Or.inl hp,near⟩

theorem randomFailSubset {k : ℕ} (hk : 0 < k) (S : Starts) (n : ℕ) :
    {h : Hist n | ¬ sq ⊆ tube (draws S n h) (2/(k:ℝ))} ⊆
      ⋃ i : Fin k × Fin k, missed k S (center i) n := by
  classical
  intro h bad
  by_contra outside
  apply bad
  intro z hz
  obtain ⟨i,hi⟩ := nearest hk hz.1
  obtain ⟨j,hj⟩ := nearest hk hz.2
  have K : (0:ℝ) < k := by exact_mod_cast hk
  let e := (finProdFinEquiv : Fin k × Fin k ≃ Fin (k*k)).symm
  have pc := pathConditions hk e
  have hc := pc.2 (center (i,j)) (pc.1 _)
  have miss : h ∉ missed k S (center (i,j)) n := fun hm => outside (mem_iUnion.mpr ⟨(i,j),hm⟩)
  obtain ⟨p,hp,H⟩ := aimedEarlier hk S _ hc n h miss
  refine ⟨hz,p,hp,?_⟩
  have step {a c b : ℝ} (h : |a-c| ≤ halfCell k) (h' : |c-b| ≤ halfCell k) : (a-b)^2 ≤ (2*halfCell k)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ 2*halfCell k by unfold halfCell; positivity)]
    calc |a-b| ≤ |a-c|+|c-b| := abs_sub_le _ _ _
         _ ≤ _ := by linarith
  have u := step (c := (center (i,j)).1) hi H.1
  have v := step (c := (center (i,j)).2) hj H.2
  change _ + _ ≤ _
  calc _ ≤ (2*halfCell k)^2+(2*halfCell k)^2 := add_le_add u v
       _ ≤ _ := by unfold halfCell; field_simp; norm_num

theorem tailBound {k : ℕ} (hk : 0 < k) (S : Starts) (hS : ∀ n, Measurable (S n)) (n : ℕ) :
    volume {h : Hist n | ¬ sq ⊆ tube (draws S n h) (2/(k:ℝ))} ≤
      (k:ℝ≥0∞)^2*(1-ENNReal.ofReal (chance k))^n := by
  calc _ ≤ _ := measure_mono (randomFailSubset hk S n)
       _ ≤ _ := measure_iUnion_fintype_le _ _
       _ = _ := by simp [missMass hk S hS,pow_two]
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter
open scoped ENNReal Topology

theorem tubeMono (P : Set Pt) {r s : ℝ} (hr : 0 ≤ r) (le : r ≤ s) : tube P r ⊆ tube P s := by
  rintro z ⟨hz,p,hp,h⟩
  exact ⟨hz,p,hp,h.trans ((sq_le_sq₀ hr (hr.trans le)).mpr le)⟩

theorem rateZero {k : ℕ} (hk : 0 < k) : Tendsto (fun n : ℕ => (k:ℝ≥0∞)^2*(1-ENNReal.ofReal (chance k))^n) atTop (𝓝 0) := by
  have p := chanceBounds hk
  have h : (1:ℝ≥0∞)-ENNReal.ofReal (chance k) < 1 := ENNReal.sub_lt_self (by norm_num) (by norm_num) (ENNReal.ofReal_pos.mpr p.1).ne'
  simpa using ENNReal.Tendsto.const_mul (a := (k:ℝ≥0∞)^2) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h) (Or.inr (by finiteness))

theorem eventualCover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Starts)
    (hS : ∀ n, Measurable (S n)) (obs : (n : ℕ) → Ω → Hist n)
    (law : ∀ n, MeasurePreserving (obs n) μ volume) :
    ∀ᵐ ω ∂μ, ∀ r : ℝ, 0 < r → ∃ n, sq ⊆ tube (draws S n (obs n ω)) r := by
  have each (k : ℕ) (hk : 0 < k) : ∀ᵐ ω ∂μ, ∃ n, sq ⊆ tube (draws S n (obs n ω)) (2/(k:ℝ)) := by
    rw [ae_iff]
    apply le_antisymm _ (bot_le)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (rateZero hk)
    intro n
    apply le_trans _ (tailBound hk S hS n)
    apply le_trans _ ((law n).measure_preimage_le _)
    exact measure_mono (fun ω hω h => hω ⟨n,h⟩)
  have every : ∀ᵐ ω ∂μ, ∀ k : ℕ, 0 < k → ∃ n, sq ⊆ tube (draws S n (obs n ω)) (2/(k:ℝ)) := by
    rw [ae_all_iff]
    intro k
    by_cases h : 0 < k
    · exact (each k h).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [every] with ω hω
  intro r hr
  obtain ⟨j,hj⟩ := exists_nat_gt (2/r)
  have hk : 0 < j := by
    have H : (0:ℝ) < j := (div_pos (by norm_num) hr).trans hj
    exact_mod_cast H
  have bound : 2/(j:ℝ) ≤ r := (div_le_iff₀ (by exact_mod_cast hk)).mpr (by linarith [(div_lt_iff₀ hr).mp hj])
  obtain ⟨n,hn⟩ := hω j hk
  exact ⟨n,hn.trans (tubeMono _ (by positivity) bound)⟩
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter Real
open scoped ENNReal Topology

theorem foldCell (i : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : fold ((i:ℝ)+orient i u) = u := by
  by_cases even : Even i
  · obtain ⟨j,h⟩ := even
    rw [orient,if_pos (show Even i from ⟨j,h⟩)]
    unfold fold
    rw [show (i:ℝ)+u = u+2*((j:ℤ):ℝ) by rw [h]; push_cast; ring,modEq]
    exact foldId hu
  · obtain ⟨j,h⟩ := Nat.not_even_iff_odd.mp even
    rw [orient,if_neg even]
    unfold fold
    rw [show (i:ℝ)+(1-u) = (-u)+2*(((j+1:ℕ):ℤ):ℝ) by rw [h]; push_cast; ring,modEq,AddCircle.coe_neg,norm_neg]
    exact foldId hu

theorem oriented {u : ℝ} (i : ℕ) (hu : u ∈ Icc (0:ℝ) 1) : orient i u ∈ Icc (0:ℝ) 1 := by
  unfold orient; split_ifs
  exacts [hu,⟨by linarith [hu.2],by linarith [hu.1]⟩]

theorem unorient (i : ℕ) (u : ℝ) : orient i (orient i u) = u := by
  unfold orient; split_ifs <;> ring

theorem cellIn {k : ℕ} (hk : 0 < k) (i : Fin k) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    cell k i u ∈ Icc (0:ℝ) 1 := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have I : (i:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
  have h := oriented i hu
  exact ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.val,h.1]) K.le,
    (div_le_one K).mpr (by linarith [h.2])⟩

theorem existsCell {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ (i : Fin k) (u : ℝ), u ∈ Icc (0:ℝ) 1 ∧ cell k i u = x := by
  obtain ⟨i,hi⟩ := nearest hk hx
  have K : (0:ℝ) < k := by exact_mod_cast hk
  rw [abs_le] at hi
  unfold halfCell at hi
  rcases hi with ⟨hl,hr⟩
  field_simp at hl hr
  let v := k*x-i.val
  have hv : v ∈ Icc (0:ℝ) 1 := ⟨by dsimp [v]; nlinarith,by dsimp [v]; nlinarith⟩
  refine ⟨i,orient i v,oriented i hv,?_⟩
  unfold cell; rw [unorient]
  dsimp [v]; field_simp; ring

theorem folded {k : ℕ} (hk : 0 < k) (i : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    fold (k*cell k i u) = u := by
  rw [cell,show (k:ℝ)*(((i:ℝ)+orient i u)/k) = i+orient i u by field_simp]
  exact foldCell i hu

theorem foldContract (a b : ℝ) : |fold a-fold b| ≤ |a-b| := by
  have e := abs_norm_sub_norm_le (a:Circle) (b:Circle)
  change |‖(a:Circle)‖-‖(b:Circle)‖| ≤ _
  apply e.trans
  rw [← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem diagCriterion {k : ℕ} (hk : 0 < k) {z : Pt} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ tube (diagPath k) r ↔ z ∈ sq ∧ |fold (k*z.1)-fold (k*z.2)| ≤ sqrt 2*k*r := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have W := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have W0 := Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)
  constructor
  · rintro ⟨hz,p,hp,d⟩
    refine ⟨hz,?_⟩
    have H := abs_sub_le (fold (k*z.1)) (fold (k*p.1)) (fold (k*z.2))
    have L := foldContract ((k:ℝ)*z.1) (k*p.1)
    have R := foldContract ((k:ℝ)*p.2) (k*z.2)
    rw [← mul_sub,abs_mul,abs_of_pos K] at L R
    rw [show fold (k*p.1) = fold (k*p.2) from hp.2] at H L
    rw [abs_sub_comm p.2 z.2] at R
    have bound : |z.1-p.1|+|z.2-p.2| ≤ sqrt 2*r := by
      apply le_of_sq_le_sq _ (mul_nonneg W0.le hr)
      unfold d2 at d
      nlinarith [sq_nonneg (|z.1-p.1|-|z.2-p.2|),sq_abs (z.1-p.1),sq_abs (z.2-p.2),congrArg (fun c : ℝ => c*r^2) W]
    nlinarith [mul_le_mul_of_nonneg_left bound K.le]
  · rintro ⟨hz,h⟩
    obtain ⟨i,u,hu,ex⟩ := existsCell hk hz.1
    obtain ⟨j,v,hv,ey⟩ := existsCell hk hz.2
    rw [← ex,← ey,folded hk _ hu,folded hk _ hv] at h
    let m := (u+v)/2
    have hm : m ∈ Icc (0:ℝ) 1 := ⟨by dsimp [m]; linarith [hu.1,hv.1],by dsimp [m]; linarith [hu.2,hv.2]⟩
    let p : Pt := (cell k i m,cell k j m)
    have hp : p ∈ diagPath k := ⟨⟨cellIn hk i hm,cellIn hk j hm⟩,(folded hk _ hm).trans (folded hk _ hm).symm⟩
    refine ⟨hz,p,hp,?_⟩
    have rel (i : ℕ) (u : ℝ) : (cell k i u-cell k i m)^2 = (u-m)^2/k^2 := by
      unfold cell orient; split_ifs <;> ring
    change (z.1-cell k i m)^2+(z.2-cell k j m)^2 ≤ r^2
    rw [← ex,← ey,rel,rel,← add_div,div_le_iff₀ (sq_pos_of_pos K)]
    have sq := sq_le_sq.mpr (h.trans_eq (abs_of_nonneg (by positivity : 0 ≤ sqrt 2*(k:ℝ)*r)).symm)
    dsimp [m]
    nlinarith [congrArg (fun c : ℝ => c*((k:ℝ)*r)^2) W]
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter Real
open scoped ENNReal Topology

def unitLaw : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsFiniteMeasure unitLaw := by unfold unitLaw; infer_instance

theorem foldContinuous : Continuous fold := by
  exact continuous_norm.comp (AddCircle.continuous_mk' (2:ℝ))

theorem foldRange (x : ℝ) : fold x ∈ Icc (0:ℝ) 1 := by
  exact ⟨norm_nonneg _,by simpa [fold] using AddCircle.norm_le_half_period (2:ℝ) (x := (x:Circle)) (by norm_num)⟩

theorem cellFrac {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : ℕ) :
    volume (Icc ((i:ℝ)/k) (((i:ℝ)+1)/k) ∩ {x : ℝ | fold (k*x) ≤ t}) = ENNReal.ofReal (t/k) := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  let band := {x : ℝ | fold (k*x) ≤ t}
  have localEq (x : ℝ) (hx : x ∈ Icc ((i:ℝ)/k) (((i:ℝ)+1)/k)) :
      fold (k*x) = orient i (k*x-i) := by
    let u := k*x-i
    have hu : u ∈ Icc (0:ℝ) 1 := ⟨by dsimp [u]; linarith [(div_le_iff₀ K).mp hx.1],by dsimp [u]; linarith [(le_div_iff₀ K).mp hx.2]⟩
    convert foldCell i (oriented i hu) using 2
    rw [unorient]; dsimp [u]; ring
  by_cases even : Even i
  · have eq : Icc ((i:ℝ)/k) (((i:ℝ)+1)/k) ∩ band = Icc ((i:ℝ)/k) (((i:ℝ)+t)/k) := by
      ext x
      constructor
      · rintro ⟨hx,hy⟩
        change fold (k*x) ≤ t at hy
        rw [localEq x hx,orient,if_pos even] at hy
        exact ⟨hx.1,(le_div_iff₀ K).mpr (by linarith)⟩
      · intro hx
        have h : x ∈ Icc ((i:ℝ)/k) (((i:ℝ)+1)/k) := ⟨hx.1,hx.2.trans ((div_le_div_iff_of_pos_right K).mpr (by linarith [ht.2]))⟩
        refine ⟨h,?_⟩
        change fold (k*x) ≤ t
        rw [localEq x h,orient,if_pos even]
        linarith [(le_div_iff₀ K).mp hx.2]
    rw [show {x : ℝ | fold (k*x) ≤ t} = band from rfl,eq,Real.volume_Icc]
    congr 1; ring
  · have eq : Icc ((i:ℝ)/k) (((i:ℝ)+1)/k) ∩ band = Icc (((i:ℝ)+1-t)/k) (((i:ℝ)+1)/k) := by
      ext x
      constructor
      · rintro ⟨hx,hy⟩
        change fold (k*x) ≤ t at hy
        rw [localEq x hx,orient,if_neg even] at hy
        exact ⟨(div_le_iff₀ K).mpr (by linarith),hx.2⟩
      · intro hx
        have h : x ∈ Icc ((i:ℝ)/k) (((i:ℝ)+1)/k) := ⟨((div_le_div_iff_of_pos_right K).mpr (by linarith [ht.2])).trans hx.1,hx.2⟩
        refine ⟨h,?_⟩
        change fold (k*x) ≤ t
        rw [localEq x h,orient,if_neg even]
        linarith [(div_le_iff₀ K).mp hx.1]
    rw [show {x : ℝ | fold (k*x) ≤ t} = band from rfl,eq,Real.volume_Icc]
    congr 1; ring

theorem foldedCDF {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : ℕ) :
    volume (Icc (0:ℝ) ((i:ℝ)/k) ∩ {x : ℝ | fold (k*x) ≤ t}) = ENNReal.ofReal (i*t/k) := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  let band := {x : ℝ | fold (k*x) ≤ t}
  have m : MeasurableSet band := (isClosed_le (foldContinuous.comp (continuous_const.mul continuous_id)) continuous_const).measurableSet
  induction i with
  | zero =>
    simp only [Nat.cast_zero,zero_div,zero_mul,ENNReal.ofReal_zero,Icc_self]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  | succ i ih =>
    let e := (i:ℝ)/k
    let b := ((i:ℝ)+1)/k
    have e0 : 0 ≤ e := by dsimp [e]; positivity
    have eb : e ≤ b := (div_le_div_iff_of_pos_right K).mpr (by linarith)
    let L := Icc (0:ℝ) e ∩ band
    let R := Icc e b ∩ band
    have cover : Icc (0:ℝ) b ∩ band = L ∪ R := by
      ext z
      change ((0 ≤ z ∧ z ≤ b) ∧ z ∈ band) ↔ ((0 ≤ z ∧ z ≤ e) ∧ z ∈ band) ∨ ((e ≤ z ∧ z ≤ b) ∧ z ∈ band)
      rcases le_total z e with he|he <;> grind
    have null : volume (L ∩ R) = 0 := by
      apply measure_mono_null _ (measure_singleton e)
      intro z hz
      exact mem_singleton_iff.mpr (le_antisymm hz.1.1.2 hz.2.1.1)
    have h := measure_union_add_inter (μ := (volume : Measure ℝ)) L (t := R) (measurableSet_Icc.inter m)
    rw [null,add_zero,show volume L = _ from ih,show volume R = _ from cellFrac hk ht i] at h
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (Nat.cast_nonneg i) ht.1) K.le) (div_nonneg ht.1 K.le)] at h
    rw [Nat.cast_succ]
    calc volume (Icc (0:ℝ) b ∩ band) = volume (L ∪ R) := congrArg _ cover
         _ = _ := h
         _ = _ := by congr 1; ring

theorem uniformFold {k : ℕ} (hk : 0 < k) :
    MeasurePreserving (fun x : ℝ => fold (k*x)) unitLaw unitLaw := by
  have mf : Measurable (fun x : ℝ => fold (k*x)) := (foldContinuous.comp (continuous_const.mul continuous_id)).measurable
  refine ⟨mf,Measure.ext_of_Iic _ _ (fun t => ?_)⟩
  rw [Measure.map_apply mf measurableSet_Iic,unitLaw,Measure.restrict_apply (mf measurableSet_Iic),Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with neg|pos
  · have a : (fun x : ℝ => fold (k*x)) ⁻¹' Iic t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; exact fun x hx => neg.not_ge ((foldRange _).1.trans hx)
    have b : Iic t ∩ Icc (0:ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; exact fun x hx => neg.not_ge (hx.2.1.trans hx.1)
    rw [a,b,empty_inter]
  by_cases small : t ≤ 1
  · have eq : Iic t ∩ Icc (0:ℝ) 1 = Icc (0:ℝ) t := by
      ext z; simp only [mem_inter_iff,mem_Iic,mem_Icc]; grind
    rw [eq,Real.volume_Icc,sub_zero,inter_comm]
    have h := foldedCDF hk ⟨pos,small⟩ k
    have nz : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [div_self nz,show (k:ℝ)*t/k = t by field_simp] at h
    exact h
  · have a : (fun x : ℝ => fold (k*x)) ⁻¹' Iic t = univ := eq_univ_of_forall (fun x => (foldRange _).2.trans (le_of_not_ge small))
    rw [a,univ_inter,inter_eq_right.mpr]
    exact fun x hx => hx.2.trans (le_of_not_ge small)
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter Real
open scoped ENNReal Topology

def triangle (w : ℝ) : Set Pt := {z ∈ sq | z.1+w < z.2}

def strip (w : ℝ) : Set Pt := {z | |z.1-z.2| ≤ w}

theorem triMeas (w : ℝ) : MeasurableSet (triangle w) :=
  (measurableSet_Icc.prod measurableSet_Icc).inter (measurableSet_lt (measurable_fst.add_const _) measurable_snd)

theorem stripMeas (w : ℝ) : MeasurableSet (strip w) :=
  (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet

theorem triArea {w : ℝ} (hw : 0 ≤ w) :
    volume (triangle w) = ENNReal.ofReal ((max (1-w) 0)^2/2) := by
  by_cases hw' : 1 ≤ w
  · have eq : triangle w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro z hz
      linarith [hz.1.1.1,hz.1.2.2,hz.2]
    simp [eq,max_eq_right (by linarith : 1-w ≤ 0)]
  have l : 0 ≤ 1-w := by linarith
  let L := 1-w
  have int : IntegrableOn (fun x : ℝ => L-x) (Icc 0 L) volume := (continuous_const.sub continuous_id).integrableOn_Icc
  have pos : 0 ≤ᵐ[volume.restrict (Icc 0 L)] (fun x : ℝ => L-x) :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx => sub_nonneg.mpr hx.2
  have val : (∫ x in Icc (0:ℝ) L, (L-x)) = L^2/2 := by
    have idInt : IntervalIntegrable (fun x : ℝ => x) volume 0 L := continuous_id.intervalIntegrable _ _
    have constInt : IntervalIntegrable (fun _ : ℝ => L) volume 0 L := intervalIntegrable_const
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (show (0:ℝ) ≤ L from l),
      intervalIntegral.integral_sub constInt idInt,
      intervalIntegral.integral_const,integral_id]
    simp; ring
  rw [max_eq_left l,← val,ofReal_integral_eq_lintegral_ofReal int pos,
    show (volume : Measure Pt) = volume.prod volume by rfl, Measure.prod_apply (triMeas w),
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc (0:ℝ) L
  · have eq : Prod.mk x ⁻¹' triangle w = Ioc (x+w) 1 := by
      ext y
      change ((x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1) ∧ x+w < y) ↔ _
      simp only [mem_Icc,mem_Ioc]
      have h := hx.2; dsimp [L] at h
      constructor
      · rintro ⟨⟨_,⟨_,hy⟩⟩,lt⟩; exact ⟨lt,hy⟩
      · rintro ⟨lt,hy⟩; exact ⟨⟨⟨hx.1,by linarith⟩,⟨by linarith [hx.1],hy⟩⟩,lt⟩
    rw [eq,Real.volume_Ioc,indicator_of_mem hx]
    congr 1; dsimp [L]; ring
  · have eq : Prod.mk x ⁻¹' triangle w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hx ⟨hy.1.1.1,by dsimp [L]; linarith [hy.2,hy.1.2.2]⟩
    rw [eq,measure_empty,indicator_of_notMem hx]

theorem bandArea {w : ℝ} (hw : 0 ≤ w) :
    volume.real (sq ∩ strip w) = 1-(max (1-w) 0)^2 := by
  let A := triangle w
  let B := Prod.swap ⁻¹' triangle w
  let C := sq ∩ strip w
  have sm : MeasurableSet sq := measurableSet_Icc.prod measurableSet_Icc
  have bm : MeasurableSet B := measurable_swap (triMeas w)
  have cm : MeasurableSet C := sm.inter (stripMeas w)
  have sb : volume B = volume A :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).measure_preimage (triMeas w).nullMeasurableSet
  have ab : Disjoint A B := disjoint_left.mpr (fun z ha hb => by
    have H : z.2+w < z.1 := hb.2
    linarith [ha.2])
  have ac : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    rintro z (h|h) hz
    · have a := (abs_le.mp (show |z.1-z.2| ≤ w from hz.2)).1
      linarith [h.2]
    · have b := (abs_le.mp (show |z.1-z.2| ≤ w from hz.2)).2
      have H : z.2+w < z.1 := h.2
      linarith
  have cov : (A ∪ B) ∪ C = sq := by
    ext z
    constructor
    · rintro ((a|b)|c)
      exacts [a.1,⟨b.1.2,b.1.1⟩,c.1]
    · intro hz
      by_cases ds : |z.1-z.2| ≤ w
      · exact Or.inr ⟨hz,ds⟩
      · rw [abs_le] at ds
        by_cases more : z.1+w < z.2
        · exact Or.inl (Or.inl ⟨hz,more⟩)
        · exact Or.inl (Or.inr ⟨⟨hz.2,hz.1⟩,by change z.2+w < z.1; by_contra H; exact ds ⟨by linarith,by linarith⟩⟩)
  have eq := squareVolume
  rw [← cov,measure_union ac cm,measure_union ab bm,sb] at eq
  have finite : volume C ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (squareVolume ▸ ENNReal.one_ne_top)
  have mass : volume A = _ := triArea hw
  rw [mass] at eq
  have H := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_add (by finiteness) finite,ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_one] at H
  change (volume C).toReal = _
  linarith

theorem peanoArea {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (tube (diagPath k) r) = 1-(max (1-sqrt 2*k*r) 0)^2 := by
  let w := sqrt 2*k*r
  let f (x : ℝ) := fold (k*x)
  have law : MeasurePreserving f unitLaw unitLaw := uniformFold hk
  let P := Prod.map f f
  have pp : MeasurePreserving P (unitLaw.prod unitLaw) (unitLaw.prod unitLaw) := ⟨law.measurable.prodMap law.measurable,by
    rw [← Measure.map_prod_map _ _ law.measurable law.measurable,law.map_eq]⟩
  have eq : tube (diagPath k) r = (P ⁻¹' strip w) ∩ sq := by
    ext z; exact (diagCriterion hk hr).trans and_comm
  have M : unitLaw.prod unitLaw = (volume : Measure Pt).restrict sq := Measure.prod_restrict _ _
  have E := pp.measure_preimage (stripMeas w).nullMeasurableSet
  rw [M,Measure.restrict_apply (pp.measurable (stripMeas w)),Measure.restrict_apply (stripMeas w),← eq,inter_comm] at E
  change (volume _).toReal = _
  rw [E]
  exact bandArea (show 0 ≤ w by dsimp [w]; positivity)
end OMA.S_mo_264642
end

noncomputable section
namespace OMA.S_mo_264642
open Set MeasureTheory Filter Real
open scoped ENNReal Topology

theorem stageTest {r : ℝ} (hr : 0 < r) (n : ℕ) : firstStage r ≤ n ↔ radius (3^n) ≤ r := by
  have lg : 0 < log 3 := log_pos (by norm_num)
  rw [firstStage,Nat.ceil_le,div_le_iff₀ lg,← log_pow,log_le_log_iff (by positivity) (by positivity),div_le_iff₀ (by positivity)]
  unfold radius
  push_cast
  rw [div_le_iff₀ (by positivity)]
  ring_nf

theorem diagFill {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    volume (tube (diagPath k) r) = 1 ↔ radius k ≤ r := by
  have K : (0:ℝ) < k := by exact_mod_cast hk
  let w := sqrt 2*k*r
  have root := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have root0 := sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)
  have ge : 1 ≤ w ↔ radius k ≤ r := by
    unfold radius w
    rw [div_le_iff₀ (by positivity)]
    constructor
    · intro h
      have hh := mul_le_mul_of_nonneg_left h root0.le
      nlinarith [congrArg (fun c : ℝ => c*(k:ℝ)*r) root]
    · intro h
      have hh := mul_le_mul_of_nonneg_left h root0.le
      nlinarith
  have finite : volume (tube (diagPath k) r) ≠ ⊤ := measure_ne_top_of_subset
    (show tube (diagPath k) r ⊆ sq from fun _ hz => hz.1) (squareVolume ▸ ENNReal.one_ne_top)
  have e := peanoArea hk hr
  rw [← ge]
  constructor
  · intro eq
    rw [measureReal_def,eq,ENNReal.toReal_one] at e
    by_contra fail
    have small : 0 < 1-w := by linarith
    change 1 = 1-(max (1-w) 0)^2 at e
    rw [max_eq_left small.le] at e
    nlinarith [sq_pos_of_pos small]
  · intro big
    change (volume _).toReal = 1-(max (1-w) 0)^2 at e
    rw [max_eq_right (by linarith : 1-w ≤ 0)] at e
    simpa [ENNReal.ofReal_toReal finite] using congrArg ENNReal.ofReal e

theorem diagSegments {k : ℕ} (hk : 0 < k) : diagPath k =
    {p | ∃ (i j : Fin k) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧ p=(cell k i t,cell k j t)} := by
  ext p
  constructor
  · rintro ⟨hp,hf⟩
    obtain ⟨i,u,hu,ex⟩ := existsCell hk hp.1
    obtain ⟨j,v,hv,ey⟩ := existsCell hk hp.2
    rw [← ex,← ey,folded hk _ hu,folded hk _ hv] at hf
    subst v
    exact ⟨i,j,u,hu,Prod.ext ex.symm ey.symm⟩
  · rintro ⟨i,j,t,ht,rfl⟩
    exact ⟨⟨cellIn hk i ht,cellIn hk j ht⟩,(folded hk _ ht).trans (folded hk _ ht).symm⟩

theorem areaOfRawExample :
    sq ⊆ tube ({((1/2,1/2) : Pt)} : Set Pt) 2 ∧
    4 ≤ volume {z : Pt | ∃ p ∈ ({((1/2,1/2):Pt)} : Set Pt), d2 z p ≤ 2^2} := by
  have bound (x : ℝ) (hx : x ∈ Icc (-(1/2):ℝ) (3/2)) : (x-1/2)^2 ≤ 1 := by
    have := sq_le_sq' (show -(1:ℝ) ≤ x-1/2 by linarith [hx.1]) (show x-1/2 ≤ 1 by linarith [hx.2])
    linarith
  constructor
  · intro z hz
    refine ⟨hz,_,mem_singleton _,?_⟩
    change (z.1-1/2)^2+(z.2-1/2)^2 ≤ 2^2
    linarith [bound z.1 ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,bound z.2 ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩]
  · let Q := Icc (-(1/2):ℝ) (3/2) ×ˢ Icc (-(1/2):ℝ) (3/2)
    have v : volume Q = 4 := by
      rw [show (volume : Measure Pt) = volume.prod volume by rfl,Measure.prod_prod]
      norm_num [Real.volume_Icc]
    rw [← v]
    apply measure_mono; intro z hz
    refine ⟨_,mem_singleton _,?_⟩
    change (z.1-1/2)^2+(z.2-1/2)^2 ≤ 2^2
    linarith [bound z.1 hz.1,bound z.2 hz.2]
end OMA.S_mo_264642
end
open OMA.S_mo_264642 in
theorem OMA.solution : type_of% @OMA.S_mo_264642.main := by
  refine ⟨fun n => diagSegments (by positivity),fun _ hk _ hr => peanoArea hk hr,?_,areaFormula,
    areaOfRawExample,period,irrFills,horizontal,fun _ hk S hS n => tailBound hk S hS n,?_⟩
  · intro n r hr
    have hk : 0 < (3:ℕ)^n := by positivity
    have test := (stageTest hr n).symm
    exact ⟨(diagFill hk hr.le).trans test,fun e =>
      ⟨(corner hk (pathConditions hk e) hr.le).trans test,
       (areaThreshold hk (pathConditions hk e) hr.le).trans test⟩⟩
  · intro Ω _ μ S hS obs law
    exact eventualCover μ S hS obs law
