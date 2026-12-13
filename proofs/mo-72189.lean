import OMAStatements.S_mo_72189

open OMA.S_mo_72189 Set
noncomputable section
namespace SplineCounterexample

private def pt (x y:ℝ) : P := WithLp.toLp 2 ![x,y]
private def vx : Fin 13 → ℤ := ![-660,-165,96,660,96,-165,44,0,-1320,-1320,0,1320,1320]
private def vy : Fin 13 → ℤ := ![0,220,112,0,-112,-220,0,880,880,-880,-880,-880,880]
private def vertex (i:Fin 13) : P := pt (vx i) (vy i)
private def ids : Fin 18 → Fin 3 → Fin 13 := ![![0,1,5],![1,2,6],![2,4,6],![2,3,4],![4,5,6],![5,1,6],![7,0,1],![7,1,2],![7,2,3],![10,3,4],![10,4,5],![10,5,0],![0,7,8],![0,8,9],![0,9,10],![3,10,11],![3,11,12],![3,12,7]]
private def t (i:Fin 18) (a:Fin 3) : P := vertex (ids i a)
private def cuts : Fin 18 → Fin 18 → ℤ × ℤ × ℤ := ![![(0,0,0),(-2,-1,-110),(-28,13,-264),(-2,0,-69),(-2,1,-110),(-1,0,-165),(4,-9,2640),(-1,-1,55),(-2,0,-165),(-2,0,-165),(-1,1,55),(4,9,2640),(1,-1,660),(1,0,660),(1,1,660),(-2,0,-165),(-2,0,495),(-2,0,-165)],![(2,1,110),(0,0,0),(-28,13,1232),(-3,1,176),(0,1,0),(20,19,-880),(28,-13,7480),(-108,-261,39600),(-20,-19,4048),(-28,13,2688),(0,1,56),(108,261,33264),(28,-13,9460),(28,-13,12980),(108,261,33264),(-28,13,6336),(-28,13,9856),(-108,-261,55440)],![(28,-13,264),(28,-13,-1232),(0,0,0),(-1,0,96),(28,13,-1232),(1,0,-44),(28,-13,3124),(0,-1,112),(-28,-13,4144),(-28,13,4144),(0,1,112),(28,13,3124),(28,-13,5104),(28,-13,8624),(28,13,5104),(-28,13,7792),(-28,13,11312),(-28,-13,7792)],![(2,0,69),(3,-1,-176),(1,0,-96),(0,0,0),(3,1,-176),(1,0,-70),(1,0,-48),(0,-1,112),(-28,-141,18480),(-28,141,18480),(0,1,112),(1,0,-48),(1,0,-48),(1,0,282),(1,0,-48),(-1,1,660),(-1,0,660),(-1,-1,660)],![(2,-1,110),(0,-1,0),(-28,-13,1232),(-3,-1,176),(0,0,0),(20,-19,-880),(108,-261,33264),(0,-1,56),(-28,-13,2688),(-20,19,4048),(-108,261,39600),(28,13,7480),(108,-261,33264),(28,13,12980),(28,13,9460),(-108,261,55440),(-28,-13,9856),(-28,-13,6336)],![(1,0,165),(-20,-19,880),(-1,0,44),(-1,0,70),(-20,19,880),(0,0,0),(20,-19,7480),(-1,-1,55),(-20,-19,2464),(-20,19,2464),(-1,1,55),(20,19,7480),(20,-19,10340),(2,0,825),(20,19,10340),(-20,19,7040),(-1,0,352),(-20,-19,7040)],![(-4,9,-2640),(-28,13,-7480),(-28,13,-3124),(-1,0,48),(-108,261,-33264),(-20,19,-7480),(0,0,0),(-12,3,-2640),(-1,0,0),(-2,2,-177),(0,1,56),(0,1,0),(4,-3,2640),(1,0,660),(0,1,0),(-2,2,275),(-1,0,330),(-1,0,0)],![(1,1,-55),(108,261,-39600),(0,1,-112),(0,1,-112),(0,1,-56),(1,1,-55),(12,-3,2640),(0,0,0),(-48,-6,5280),(0,1,-56),(0,1,0),(0,1,-56),(2,-1,880),(2,0,825),(0,1,-56),(0,1,-56),(-1,0,378),(-2,-1,880)],![(2,0,165),(20,19,-4048),(28,13,-4144),(28,141,-18480),(28,13,-2688),(20,19,-2464),(1,0,0),(48,6,-5280),(0,0,0),(0,1,0),(0,1,56),(2,2,177),(1,0,0),(1,0,330),(1,1,226),(0,1,0),(-1,0,660),(-4,-3,2640)],![(2,0,165),(28,-13,-2688),(28,-13,-4144),(28,-141,-18480),(20,-19,-4048),(20,-19,-2464),(2,-2,177),(0,-1,56),(0,-1,0),(0,0,0),(48,-6,-5280),(1,0,0),(1,-1,226),(1,0,330),(1,0,0),(-4,3,2640),(-1,0,660),(0,-1,0)],![(1,-1,-55),(0,-1,-56),(0,-1,-112),(0,-1,-112),(108,-261,-39600),(1,-1,-55),(0,-1,-56),(0,-1,0),(0,-1,-56),(-48,6,5280),(0,0,0),(12,3,2640),(0,-1,-56),(2,0,825),(2,1,880),(-2,1,880),(-1,0,378),(0,-1,-56)],![(-4,-9,-2640),(-108,-261,-33264),(-28,-13,-3124),(-1,0,48),(-28,-13,-7480),(-20,-19,-7480),(0,-1,0),(0,-1,56),(-2,-2,-177),(-1,0,0),(-12,-3,-2640),(0,0,0),(0,-1,0),(1,0,660),(4,3,2640),(-1,0,0),(-1,0,330),(-2,-2,275)],![(-1,1,-660),(-28,13,-9460),(-28,13,-5104),(-1,0,48),(-108,261,-33264),(-20,19,-10340),(-4,3,-2640),(-2,1,-880),(-1,0,0),(-1,1,-226),(0,1,56),(0,1,0),(0,0,0),(4,3,2640),(0,1,0),(-1,1,0),(-1,0,330),(-1,0,0)],![(-1,0,-660),(-28,13,-12980),(-28,13,-8624),(-1,0,-282),(-28,-13,-12980),(-2,0,-825),(-1,0,-660),(-2,0,-825),(-1,0,-330),(-1,0,-330),(-2,0,-825),(-1,0,-660),(-4,-3,-2640),(0,0,0),(-4,3,-2640),(-1,0,-330),(-1,0,0),(-1,0,-330)],![(-1,-1,-660),(-108,-261,-33264),(-28,-13,-5104),(-1,0,48),(-28,-13,-9460),(-20,-19,-10340),(0,-1,0),(0,-1,56),(-1,-1,-226),(-1,0,0),(-2,-1,-880),(-4,-3,-2640),(0,-1,0),(4,-3,2640),(0,0,0),(-1,0,0),(-1,0,330),(-1,-1,0)],![(2,0,165),(28,-13,-6336),(28,-13,-7792),(1,-1,-660),(108,-261,-55440),(20,-19,-7040),(2,-2,-275),(0,-1,56),(0,-1,0),(4,-3,-2640),(2,-1,-880),(1,0,0),(1,-1,0),(1,0,330),(1,0,0),(0,0,0),(-4,-3,2640),(0,-1,0)],![(2,0,-495),(28,-13,-9856),(28,-13,-11312),(1,0,-660),(28,13,-9856),(1,0,-352),(1,0,-330),(1,0,-378),(1,0,-660),(1,0,-660),(1,0,-378),(1,0,-330),(1,0,-330),(1,0,0),(1,0,-330),(4,3,-2640),(0,0,0),(4,-3,-2640)],![(2,0,165),(108,261,-55440),(28,13,-7792),(1,1,-660),(28,13,-6336),(20,19,-7040),(1,0,0),(2,1,-880),(4,3,-2640),(0,1,0),(0,1,56),(2,2,-275),(1,0,0),(1,0,330),(1,1,0),(0,1,0),(-4,3,2640),(0,0,0)]]
private def intEval (L:ℤ × ℤ × ℤ) (v:Fin 13) : ℤ :=
  L.1 * vx v + L.2.1 * vy v + L.2.2
private def af (L:ℤ × ℤ × ℤ) (x:P) : ℝ := L.1*x 0 + L.2.1*x 1 + L.2.2
private theorem af_v (L) (v:Fin 13) : af L (vertex v)=(intEval L v:ℤ) := by
  simp [intEval,af,vertex,pt]
private theorem af_mix (L) (a b:ℝ) (x y:P) (hab:a+b=1) :
    af L (a • x+b • y)=a*af L x+b*af L y := by
  simp [af]
  linear_combination -(L.2.2:ℝ)*hab
private theorem cut_cert : ∀ i j:Fin 18,i≠j → ∀ k:Fin 3,
    0 ≤ intEval (cuts i j) (ids i k) ∧ intEval (cuts i j) (ids j k) ≤ 0 ∧
    (intEval (cuts i j) (ids i k)=0 → ∃ l,ids i k=ids j l) := by decide +kernel

private theorem faceHull {u:Fin 3 → P} {S:Set P} (hS:Convex ℝ S) (L:ℤ × ℤ × ℤ)
    (hu:∀ k,0 ≤ af L (u k) ∧ (af L (u k)=0 → u k ∈ S)) :
    ∀ x∈tri u,0 ≤ af L x ∧ (af L x=0 → x∈S) := by
  apply convexHull_min (s:=Set.range u) (t:={x:P | 0≤af L x ∧ (af L x=0 → x∈S)})
  · rintro _ ⟨k,rfl⟩
    exact hu k
  · intro x hx y hy a b ha hb hsum
    change 0 ≤ af L (a • x+b • y) ∧ _
    rw [af_mix _ _ _ _ _ hsum]
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_⟩
    intro hz
    by_cases za:a=0
    · have zb:b=1 := by linarith
      simpa [za,zb] using hy.2 (by simpa [za,zb] using hz)
    by_cases zb:b=0
    · have za':a=1 := by linarith
      simpa [za',zb] using hx.2 (by simpa [za',zb] using hz)
    have zp := (add_eq_zero_iff_of_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)).mp hz
    exact hS (hx.2 ((mul_eq_zero.mp zp.1).resolve_left za))
      (hy.2 ((mul_eq_zero.mp zp.2).resolve_left zb)) ha hb hsum

private def shared (i j:Fin 18) : Set P := t i '' {k | ∃ l,ids i k=ids j l}
private theorem intersect (i j:Fin 18) (hne:i≠j) :
    tri (t i) ∩ tri (t j)=convexHull ℝ (shared i j) := by
  let L := cuts i j
  have hc := cut_cert i j hne
  apply Set.Subset.antisymm
  · intro x hx
    have H := faceHull (u:=t i) (convex_convexHull ℝ (shared i j)) L (fun k => by
      change 0 ≤ af L (vertex _) ∧ _
      rw [af_v]
      refine ⟨by exact_mod_cast (hc k).1,fun hz => subset_convexHull _ _ ⟨k,?_,rfl⟩⟩
      change af L (vertex (ids i k))=0 at hz
      rw [af_v] at hz
      exact (hc k).2.2 (by exact_mod_cast hz)) x hx.1
    apply H.2
    apply le_antisymm _ H.1
    apply (convexHull_min (t:={y:P | af L y ≤ 0}) ?_ ?_ hx.2)
    · rintro _ ⟨k,rfl⟩
      change af L (vertex _) ≤ _
      rw [af_v]
      exact_mod_cast (hc k).2.1
    · intro p hp q hq a b ha hb hab
      change af L _ ≤ 0
      rw [af_mix _ _ _ _ _ hab]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp) (mul_nonpos_of_nonneg_of_nonpos hb hq)
  · apply convexHull_min _ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    rintro _ ⟨k,⟨l,hl⟩,rfl⟩
    exact ⟨subset_convexHull _ _ ⟨k,rfl⟩,subset_convexHull _ _ ⟨l,congrArg vertex hl.symm⟩⟩
private theorem share_cases : ∀ i j:Fin 18,i≠j →
    (∀ a b,ids i a≠ids j b) ∨
    (∃ a b,ids i a=ids j b ∧ ∀ k l,ids i k=ids j l → k=a) ∨
    ∃ a a' b b',a≠a' ∧ ids i a=ids j b ∧ ids i a'=ids j b' ∧
      ∀ k l,ids i k=ids j l → k=a ∨ k=a' := by decide +kernel

private theorem meets (i j:Fin 18) (hne:i≠j) :
    tri (t i) ∩ tri (t j)=∅ ∨
    (∃ a b,t i a=t j b ∧ tri (t i) ∩ tri (t j)={t i a}) ∨
    (∃ a a' b b',a≠a' ∧ t i a=t j b ∧ t i a'=t j b' ∧
      tri (t i) ∩ tri (t j)=segment ℝ (t i a) (t i a')) := by
  rw [intersect _ _ hne]
  rcases share_cases i j hne with h | ⟨a,b,hab,h⟩ | ⟨a,a',b,b',haa,hab,hab',h⟩
  · left
    have H : shared i j=∅ := by ext x; constructor <;> rintro ⟨k,⟨l,hl⟩,rfl⟩; exact (h _ _ hl).elim
    simp [H]
  · right; left
    refine ⟨a,b,congrArg vertex hab,?_⟩
    have H : shared i j={t i a} := by
      ext x
      constructor
      · rintro ⟨k,⟨l,hl⟩,rfl⟩
        rw [h k l hl]; rfl
      · rintro rfl; exact ⟨a,⟨b,hab⟩,rfl⟩
    simp [H]
  · right; right
    refine ⟨a,a',b,b',haa,congrArg vertex hab,congrArg vertex hab',?_⟩
    have H : shared i j={t i a,t i a'} := by
      ext x
      constructor
      · rintro ⟨k,⟨l,hl⟩,rfl⟩
        rcases h k l hl with rfl | rfl <;> simp
      · rintro (rfl | hx)
        · exact ⟨a,⟨b,hab⟩,rfl⟩
        · rcases hx with rfl; exact ⟨a',⟨b',hab'⟩,rfl⟩
    simp [H,convexHull_pair]

private def det (i:Fin 18) : ℤ :=
  (vx (ids i 0)-vx (ids i 2))*(vy (ids i 1)-vy (ids i 2)) -
  (vy (ids i 0)-vy (ids i 2))*(vx (ids i 1)-vx (ids i 2))
private theorem det_nonzero : ∀ i,det i≠0 := by decide +kernel
private theorem aff_ind (i:Fin 18) : AffineIndependent ℝ (t i) := by
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq _ _).mpr
  intro w z hw hz h
  rw [affineCombination_eq_centerMass hw,affineCombination_eq_centerMass hz,
    Finset.centerMass_eq_of_sum_1 (t:=Finset.univ) (z:=t i) hw,Finset.centerMass_eq_of_sum_1 (t:=Finset.univ) (z:=t i) hz] at h
  let X := fun k:Fin 3 => (t i k) 0
  let Y := fun k:Fin 3 => (t i k) 1
  have D : (X 0-X 2)*(Y 1-Y 2)-(Y 0-Y 2)*(X 1-X 2)≠0 := by
    change ((vx (ids i 0):ℝ)-vx (ids i 2))*((vy (ids i 1):ℝ)-vy (ids i 2))-((vy (ids i 0):ℝ)-vy (ids i 2))*((vx (ids i 1):ℝ)-vx (ids i 2))≠0
    exact_mod_cast det_nonzero i
  have ex := congrArg (fun p:P => p 0) h
  have ey := congrArg (fun p:P => p 1) h
  simp only [Fin.sum_univ_succ,Fin.isValue,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hw hz ex ey
  change w 0*X 0+(w 1*X 1+w 2*X 2)=z 0*X 0+(z 1*X 1+z 2*X 2) at ex
  change w 0*Y 0+(w 1*Y 1+w 2*Y 2)=z 0*Y 0+(z 1*Y 1+z 2*Y 2) at ey
  have w0 : w 0=z 0 := by
    apply sub_eq_zero.mp
    have hprod : ((X 0-X 2)*(Y 1-Y 2)-(Y 0-Y 2)*(X 1-X 2))*(w 0-z 0)=0 := by
      linear_combination (Y 1-Y 2)*(ex-X 2*(hw-hz))-(X 1-X 2)*(ey-Y 2*(hw-hz))
    exact (mul_eq_zero.mp hprod).resolve_left D
  have w1 : w 1=z 1 := by
    apply sub_eq_zero.mp
    have hprod : ((X 0-X 2)*(Y 1-Y 2)-(Y 0-Y 2)*(X 1-X 2))*(w 1-z 1)=0 := by
      linear_combination (X 0-X 2)*(ey-Y 2*(hw-hz))-(Y 0-Y 2)*(ex-X 2*(hw-hz))
    exact (mul_eq_zero.mp hprod).resolve_left D
  funext k
  fin_cases k
  · exact w0
  · exact w1
  · change w 2=z 2
    linarith
private def he : P ≃ₜ ℝ × ℝ :=
  (PiLp.homeomorph 2 (fun _:Fin 2 => ℝ)).trans Homeomorph.finTwoArrow
private def rect : Set P := he ⁻¹' (Icc (-1320) 1320 ×ˢ Icc (-880) 880)
private theorem inRect (p:P) : p∈rect ↔
    (-1320≤p 0 ∧ p 0≤1320) ∧ -880≤p 1 ∧ p 1≤880 := Iff.rfl
private theorem inRectInt (p:P) : p∈interior rect ↔
    (-1320<p 0 ∧ p 0<1320) ∧ -880<p 1 ∧ p 1<880 := by
  rw [rect,← he.preimage_interior,interior_prod_eq,interior_Icc,interior_Icc]
  rfl
private theorem rectConv : Convex ℝ rect := by
  intro x hx y hy a b ha hb hab
  rw [inRect] at hx hy ⊢
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact ⟨convex_Icc (-1320:ℝ) 1320 hx.1 hy.1 ha hb hab,convex_Icc (-880:ℝ) 880 hx.2 hy.2 ha hb hab⟩
private theorem disk : Nonempty (rect ≃ₜ Metric.closedBall (0:P) 1) := by
  have hc : IsCompact rect := he.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have hn : (interior rect).Nonempty := ⟨0,(inRectInt _).mpr (by norm_num)⟩
  obtain ⟨h,_,hh,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall rectConv hn hc.isBounded
  rw [hc.isClosed.closure_eq] at hh
  exact ⟨(h.image rect).trans (Homeomorph.setCongr hh)⟩
private theorem vertex_in : ∀ i:Fin 13,
    (-1320≤vx i ∧ vx i≤1320) ∧ -880≤vy i ∧ vy i≤880 := by decide +kernel
private theorem domain_sub : dom t ⊆ rect := by
  intro p hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
  apply convexHull_min _ rectConv hi
  rintro _ ⟨k,rfl⟩
  rw [inRect]
  change ((-1320:ℝ)≤vx _ ∧ (vx _:ℝ)≤1320) ∧ (-880:ℝ)≤vy _ ∧ (vy _:ℝ)≤880
  exact_mod_cast vertex_in (ids i k)

private theorem interpolate {S:Set P} (hS:Convex ℝ S) (f:ℝ→P)
    (hf:∀ a b u v:ℝ,a+b=1 → f (a*u+b*v)=a • f u+b • f v)
    {l x r:ℝ} (hl:f l∈S) (hr:f r∈S) (hlx:l≤x) (hxr:x≤r) : f x∈S := by
  have hx : x∈segment ℝ l r := (segment_eq_Icc (hlx.trans hxr)).symm ▸ ⟨hlx,hxr⟩
  obtain ⟨a,b,ha,hb,hs,h⟩ := hx
  change a*l+b*r=x at h
  rw [← h,hf _ _ _ _ hs]
  exact hS hl hr ha hb hs

private theorem edgeGraph (i:Fin 18) (k l:Fin 3) (m b:ℝ)
    (hk:m*(vx (ids i k):ℝ)+b=vy (ids i k)) (hl:m*(vx (ids i l):ℝ)+b=vy (ids i l))
    (x:ℝ) (hx:(vx (ids i k):ℝ)≤x) (hy:x≤vx (ids i l)) :
    pt x (m*x+b) ∈ tri (t i) := by
  apply interpolate (convex_convexHull ℝ _) (fun z => pt z (m*z+b)) _ _ _ hx hy
  · intro a c u v h
    ext d
    fin_cases d <;> simp [pt] <;> linear_combination -b*h
  · rw [hk]; exact subset_convexHull _ _ ⟨k,rfl⟩
  · rw [hl]; exact subset_convexHull _ _ ⟨l,rfl⟩

private theorem vertical {i:Fin 18} (p:P) {v w:ℝ}
    (hv:pt (p 0) v∈tri (t i)) (hw:pt (p 0) w∈tri (t i)) (hy:v≤p 1) (hz:p 1≤w) :
    p∈dom t := by
  apply Set.mem_iUnion.mpr
  refine ⟨i,?_⟩
  have heq : p=pt (p 0) (p 1) := by ext k; fin_cases k <;> rfl
  have H := interpolate (convex_convexHull ℝ (range (t i))) (fun z => pt (p 0) z) (by
    intro a b u v h
    ext k
    fin_cases k <;> simp [pt] <;> linear_combination -(p 0)*h) hv hw hy hz
  exact heq.symm ▸ H

private theorem edge_14_9_10 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(0)) :
    pt x ((0)*x+(-880))∈tri (t 14) :=
  edgeGraph 14 1 2 _ _ (by change (0)*((-1320:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (0)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_14_9_0 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(-660)) :
    pt x ((4/3)*x+(880))∈tri (t 14) :=
  edgeGraph 14 1 0 _ _ (by change (4/3)*((-1320:ℤ):ℝ)+(880)=((-880:ℤ):ℝ); norm_num) (by change (4/3)*((-660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_13_9_0 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(-660)) :
    pt x ((4/3)*x+(880))∈tri (t 13) :=
  edgeGraph 13 2 0 _ _ (by change (4/3)*((-1320:ℤ):ℝ)+(880)=((-880:ℤ):ℝ); norm_num) (by change (4/3)*((-660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_13_8_0 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(-660)) :
    pt x ((-4/3)*x+(-880))∈tri (t 13) :=
  edgeGraph 13 1 0 _ _ (by change (-4/3)*((-1320:ℤ):ℝ)+(-880)=((880:ℤ):ℝ); norm_num) (by change (-4/3)*((-660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_12_8_0 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(-660)) :
    pt x ((-4/3)*x+(-880))∈tri (t 12) :=
  edgeGraph 12 2 0 _ _ (by change (-4/3)*((-1320:ℤ):ℝ)+(-880)=((880:ℤ):ℝ); norm_num) (by change (-4/3)*((-660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_12_8_7 (x:ℝ) (hl:(-1320)≤x) (hr:x≤(0)) :
    pt x ((0)*x+(880))∈tri (t 12) :=
  edgeGraph 12 2 1 _ _ (by change (0)*((-1320:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (0)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-1320:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_14_0_10 (x:ℝ) (hl:(-660)≤x) (hr:x≤(0)) :
    pt x ((-4/3)*x+(-880))∈tri (t 14) :=
  edgeGraph 14 0 2 _ _ (by change (-4/3)*((-660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) (by change (-4/3)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_11_0_10 (x:ℝ) (hl:(-660)≤x) (hr:x≤(0)) :
    pt x ((-4/3)*x+(-880))∈tri (t 11) :=
  edgeGraph 11 2 0 _ _ (by change (-4/3)*((-660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) (by change (-4/3)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_11_0_5 (x:ℝ) (hl:(-660)≤x) (hr:x≤(-165)) :
    pt x ((-4/9)*x+(-880/3))∈tri (t 11) :=
  edgeGraph 11 2 1 _ _ (by change (-4/9)*((-660:ℤ):ℝ)+(-880/3)=((0:ℤ):ℝ); norm_num) (by change (-4/9)*((-165:ℤ):ℝ)+(-880/3)=((-220:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-165:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_0_0_5 (x:ℝ) (hl:(-660)≤x) (hr:x≤(-165)) :
    pt x ((-4/9)*x+(-880/3))∈tri (t 0) :=
  edgeGraph 0 0 2 _ _ (by change (-4/9)*((-660:ℤ):ℝ)+(-880/3)=((0:ℤ):ℝ); norm_num) (by change (-4/9)*((-165:ℤ):ℝ)+(-880/3)=((-220:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-165:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_0_0_1 (x:ℝ) (hl:(-660)≤x) (hr:x≤(-165)) :
    pt x ((4/9)*x+(880/3))∈tri (t 0) :=
  edgeGraph 0 0 1 _ _ (by change (4/9)*((-660:ℤ):ℝ)+(880/3)=((0:ℤ):ℝ); norm_num) (by change (4/9)*((-165:ℤ):ℝ)+(880/3)=((220:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-165:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_6_0_1 (x:ℝ) (hl:(-660)≤x) (hr:x≤(-165)) :
    pt x ((4/9)*x+(880/3))∈tri (t 6) :=
  edgeGraph 6 1 2 _ _ (by change (4/9)*((-660:ℤ):ℝ)+(880/3)=((0:ℤ):ℝ); norm_num) (by change (4/9)*((-165:ℤ):ℝ)+(880/3)=((220:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((-165:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_6_0_7 (x:ℝ) (hl:(-660)≤x) (hr:x≤(0)) :
    pt x ((4/3)*x+(880))∈tri (t 6) :=
  edgeGraph 6 1 0 _ _ (by change (4/3)*((-660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) (by change (4/3)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_12_0_7 (x:ℝ) (hl:(-660)≤x) (hr:x≤(0)) :
    pt x ((4/3)*x+(880))∈tri (t 12) :=
  edgeGraph 12 0 1 _ _ (by change (4/3)*((-660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) (by change (4/3)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_11_5_10 (x:ℝ) (hl:(-165)≤x) (hr:x≤(0)) :
    pt x ((-4)*x+(-880))∈tri (t 11) :=
  edgeGraph 11 1 0 _ _ (by change (-4)*((-165:ℤ):ℝ)+(-880)=((-220:ℤ):ℝ); norm_num) (by change (-4)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_10_5_10 (x:ℝ) (hl:(-165)≤x) (hr:x≤(0)) :
    pt x ((-4)*x+(-880))∈tri (t 10) :=
  edgeGraph 10 2 0 _ _ (by change (-4)*((-165:ℤ):ℝ)+(-880)=((-220:ℤ):ℝ); norm_num) (by change (-4)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_10_5_4 (x:ℝ) (hl:(-165)≤x) (hr:x≤(96)) :
    pt x ((12/29)*x+(-4400/29))∈tri (t 10) :=
  edgeGraph 10 2 1 _ _ (by change (12/29)*((-165:ℤ):ℝ)+(-4400/29)=((-220:ℤ):ℝ); norm_num) (by change (12/29)*((96:ℤ):ℝ)+(-4400/29)=((-112:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_4_5_4 (x:ℝ) (hl:(-165)≤x) (hr:x≤(96)) :
    pt x ((12/29)*x+(-4400/29))∈tri (t 4) :=
  edgeGraph 4 1 0 _ _ (by change (12/29)*((-165:ℤ):ℝ)+(-4400/29)=((-220:ℤ):ℝ); norm_num) (by change (12/29)*((96:ℤ):ℝ)+(-4400/29)=((-112:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_4_5_6 (x:ℝ) (hl:(-165)≤x) (hr:x≤(44)) :
    pt x ((20/19)*x+(-880/19))∈tri (t 4) :=
  edgeGraph 4 1 2 _ _ (by change (20/19)*((-165:ℤ):ℝ)+(-880/19)=((-220:ℤ):ℝ); norm_num) (by change (20/19)*((44:ℤ):ℝ)+(-880/19)=((0:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((44:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_5_5_6 (x:ℝ) (hl:(-165)≤x) (hr:x≤(44)) :
    pt x ((20/19)*x+(-880/19))∈tri (t 5) :=
  edgeGraph 5 0 2 _ _ (by change (20/19)*((-165:ℤ):ℝ)+(-880/19)=((-220:ℤ):ℝ); norm_num) (by change (20/19)*((44:ℤ):ℝ)+(-880/19)=((0:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((44:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_5_1_6 (x:ℝ) (hl:(-165)≤x) (hr:x≤(44)) :
    pt x ((-20/19)*x+(880/19))∈tri (t 5) :=
  edgeGraph 5 1 2 _ _ (by change (-20/19)*((-165:ℤ):ℝ)+(880/19)=((220:ℤ):ℝ); norm_num) (by change (-20/19)*((44:ℤ):ℝ)+(880/19)=((0:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((44:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_1_1_6 (x:ℝ) (hl:(-165)≤x) (hr:x≤(44)) :
    pt x ((-20/19)*x+(880/19))∈tri (t 1) :=
  edgeGraph 1 0 2 _ _ (by change (-20/19)*((-165:ℤ):ℝ)+(880/19)=((220:ℤ):ℝ); norm_num) (by change (-20/19)*((44:ℤ):ℝ)+(880/19)=((0:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((44:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_1_1_2 (x:ℝ) (hl:(-165)≤x) (hr:x≤(96)) :
    pt x ((-12/29)*x+(4400/29))∈tri (t 1) :=
  edgeGraph 1 0 1 _ _ (by change (-12/29)*((-165:ℤ):ℝ)+(4400/29)=((220:ℤ):ℝ); norm_num) (by change (-12/29)*((96:ℤ):ℝ)+(4400/29)=((112:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_7_1_2 (x:ℝ) (hl:(-165)≤x) (hr:x≤(96)) :
    pt x ((-12/29)*x+(4400/29))∈tri (t 7) :=
  edgeGraph 7 1 2 _ _ (by change (-12/29)*((-165:ℤ):ℝ)+(4400/29)=((220:ℤ):ℝ); norm_num) (by change (-12/29)*((96:ℤ):ℝ)+(4400/29)=((112:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_7_1_7 (x:ℝ) (hl:(-165)≤x) (hr:x≤(0)) :
    pt x ((4)*x+(880))∈tri (t 7) :=
  edgeGraph 7 1 0 _ _ (by change (4)*((-165:ℤ):ℝ)+(880)=((220:ℤ):ℝ); norm_num) (by change (4)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_6_1_7 (x:ℝ) (hl:(-165)≤x) (hr:x≤(0)) :
    pt x ((4)*x+(880))∈tri (t 6) :=
  edgeGraph 6 2 0 _ _ (by change (4)*((-165:ℤ):ℝ)+(880)=((220:ℤ):ℝ); norm_num) (by change (4)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((-165:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((0:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_15_10_11 (x:ℝ) (hl:(0)≤x) (hr:x≤(1320)) :
    pt x ((0)*x+(-880))∈tri (t 15) :=
  edgeGraph 15 1 2 _ _ (by change (0)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (0)*((1320:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_15_10_3 (x:ℝ) (hl:(0)≤x) (hr:x≤(660)) :
    pt x ((4/3)*x+(-880))∈tri (t 15) :=
  edgeGraph 15 1 0 _ _ (by change (4/3)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (4/3)*((660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_9_10_3 (x:ℝ) (hl:(0)≤x) (hr:x≤(660)) :
    pt x ((4/3)*x+(-880))∈tri (t 9) :=
  edgeGraph 9 0 1 _ _ (by change (4/3)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (4/3)*((660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_9_10_4 (x:ℝ) (hl:(0)≤x) (hr:x≤(96)) :
    pt x ((8)*x+(-880))∈tri (t 9) :=
  edgeGraph 9 0 2 _ _ (by change (8)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (8)*((96:ℤ):ℝ)+(-880)=((-112:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_10_10_4 (x:ℝ) (hl:(0)≤x) (hr:x≤(96)) :
    pt x ((8)*x+(-880))∈tri (t 10) :=
  edgeGraph 10 0 1 _ _ (by change (8)*((0:ℤ):ℝ)+(-880)=((-880:ℤ):ℝ); norm_num) (by change (8)*((96:ℤ):ℝ)+(-880)=((-112:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_7_7_2 (x:ℝ) (hl:(0)≤x) (hr:x≤(96)) :
    pt x ((-8)*x+(880))∈tri (t 7) :=
  edgeGraph 7 0 2 _ _ (by change (-8)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (-8)*((96:ℤ):ℝ)+(880)=((112:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_8_7_2 (x:ℝ) (hl:(0)≤x) (hr:x≤(96)) :
    pt x ((-8)*x+(880))∈tri (t 8) :=
  edgeGraph 8 0 1 _ _ (by change (-8)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (-8)*((96:ℤ):ℝ)+(880)=((112:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_8_7_3 (x:ℝ) (hl:(0)≤x) (hr:x≤(660)) :
    pt x ((-4/3)*x+(880))∈tri (t 8) :=
  edgeGraph 8 0 2 _ _ (by change (-4/3)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (-4/3)*((660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_17_7_3 (x:ℝ) (hl:(0)≤x) (hr:x≤(660)) :
    pt x ((-4/3)*x+(880))∈tri (t 17) :=
  edgeGraph 17 2 0 _ _ (by change (-4/3)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (-4/3)*((660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_17_7_12 (x:ℝ) (hl:(0)≤x) (hr:x≤(1320)) :
    pt x ((0)*x+(880))∈tri (t 17) :=
  edgeGraph 17 2 1 _ _ (by change (0)*((0:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) (by change (0)*((1320:ℤ):ℝ)+(880)=((880:ℤ):ℝ); norm_num) x (by change ((0:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_4_6_4 (x:ℝ) (hl:(44)≤x) (hr:x≤(96)) :
    pt x ((-28/13)*x+(1232/13))∈tri (t 4) :=
  edgeGraph 4 2 0 _ _ (by change (-28/13)*((44:ℤ):ℝ)+(1232/13)=((0:ℤ):ℝ); norm_num) (by change (-28/13)*((96:ℤ):ℝ)+(1232/13)=((-112:ℤ):ℝ); norm_num) x (by change ((44:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_2_6_4 (x:ℝ) (hl:(44)≤x) (hr:x≤(96)) :
    pt x ((-28/13)*x+(1232/13))∈tri (t 2) :=
  edgeGraph 2 2 1 _ _ (by change (-28/13)*((44:ℤ):ℝ)+(1232/13)=((0:ℤ):ℝ); norm_num) (by change (-28/13)*((96:ℤ):ℝ)+(1232/13)=((-112:ℤ):ℝ); norm_num) x (by change ((44:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_2_6_2 (x:ℝ) (hl:(44)≤x) (hr:x≤(96)) :
    pt x ((28/13)*x+(-1232/13))∈tri (t 2) :=
  edgeGraph 2 2 0 _ _ (by change (28/13)*((44:ℤ):ℝ)+(-1232/13)=((0:ℤ):ℝ); norm_num) (by change (28/13)*((96:ℤ):ℝ)+(-1232/13)=((112:ℤ):ℝ); norm_num) x (by change ((44:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_1_6_2 (x:ℝ) (hl:(44)≤x) (hr:x≤(96)) :
    pt x ((28/13)*x+(-1232/13))∈tri (t 1) :=
  edgeGraph 1 2 1 _ _ (by change (28/13)*((44:ℤ):ℝ)+(-1232/13)=((0:ℤ):ℝ); norm_num) (by change (28/13)*((96:ℤ):ℝ)+(-1232/13)=((112:ℤ):ℝ); norm_num) x (by change ((44:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((96:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_9_4_3 (x:ℝ) (hl:(96)≤x) (hr:x≤(660)) :
    pt x ((28/141)*x+(-6160/47))∈tri (t 9) :=
  edgeGraph 9 2 1 _ _ (by change (28/141)*((96:ℤ):ℝ)+(-6160/47)=((-112:ℤ):ℝ); norm_num) (by change (28/141)*((660:ℤ):ℝ)+(-6160/47)=((0:ℤ):ℝ); norm_num) x (by change ((96:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_3_4_3 (x:ℝ) (hl:(96)≤x) (hr:x≤(660)) :
    pt x ((28/141)*x+(-6160/47))∈tri (t 3) :=
  edgeGraph 3 2 1 _ _ (by change (28/141)*((96:ℤ):ℝ)+(-6160/47)=((-112:ℤ):ℝ); norm_num) (by change (28/141)*((660:ℤ):ℝ)+(-6160/47)=((0:ℤ):ℝ); norm_num) x (by change ((96:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_3_2_3 (x:ℝ) (hl:(96)≤x) (hr:x≤(660)) :
    pt x ((-28/141)*x+(6160/47))∈tri (t 3) :=
  edgeGraph 3 0 1 _ _ (by change (-28/141)*((96:ℤ):ℝ)+(6160/47)=((112:ℤ):ℝ); norm_num) (by change (-28/141)*((660:ℤ):ℝ)+(6160/47)=((0:ℤ):ℝ); norm_num) x (by change ((96:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_8_2_3 (x:ℝ) (hl:(96)≤x) (hr:x≤(660)) :
    pt x ((-28/141)*x+(6160/47))∈tri (t 8) :=
  edgeGraph 8 1 2 _ _ (by change (-28/141)*((96:ℤ):ℝ)+(6160/47)=((112:ℤ):ℝ); norm_num) (by change (-28/141)*((660:ℤ):ℝ)+(6160/47)=((0:ℤ):ℝ); norm_num) x (by change ((96:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((660:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_15_3_11 (x:ℝ) (hl:(660)≤x) (hr:x≤(1320)) :
    pt x ((-4/3)*x+(880))∈tri (t 15) :=
  edgeGraph 15 0 2 _ _ (by change (-4/3)*((660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) (by change (-4/3)*((1320:ℤ):ℝ)+(880)=((-880:ℤ):ℝ); norm_num) x (by change ((660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_16_3_11 (x:ℝ) (hl:(660)≤x) (hr:x≤(1320)) :
    pt x ((-4/3)*x+(880))∈tri (t 16) :=
  edgeGraph 16 0 1 _ _ (by change (-4/3)*((660:ℤ):ℝ)+(880)=((0:ℤ):ℝ); norm_num) (by change (-4/3)*((1320:ℤ):ℝ)+(880)=((-880:ℤ):ℝ); norm_num) x (by change ((660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_16_3_12 (x:ℝ) (hl:(660)≤x) (hr:x≤(1320)) :
    pt x ((4/3)*x+(-880))∈tri (t 16) :=
  edgeGraph 16 0 2 _ _ (by change (4/3)*((660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) (by change (4/3)*((1320:ℤ):ℝ)+(-880)=((880:ℤ):ℝ); norm_num) x (by change ((660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem edge_17_3_12 (x:ℝ) (hl:(660)≤x) (hr:x≤(1320)) :
    pt x ((4/3)*x+(-880))∈tri (t 17) :=
  edgeGraph 17 0 1 _ _ (by change (4/3)*((660:ℤ):ℝ)+(-880)=((0:ℤ):ℝ); norm_num) (by change (4/3)*((1320:ℤ):ℝ)+(-880)=((880:ℤ):ℝ); norm_num) x (by change ((660:ℤ):ℝ)≤x; norm_num at *; assumption) (by change x≤((1320:ℤ):ℝ); norm_num at *; assumption)
private theorem strip_0 (p:P) (Xl:(-1320)≤p 0) (Xr:p 0≤(-660)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(4/3)*p 0+(880)
  · exact vertical p (edge_14_9_10 _ (by linarith) (by linarith)) (edge_14_9_0 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(-4/3)*p 0+(-880)
  · exact vertical p (edge_13_9_0 _ (by linarith) (by linarith)) (edge_13_8_0 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_12_8_0 _ (by linarith) (by linarith)) (edge_12_8_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_1 (p:P) (Xl:(-660)≤p 0) (Xr:p 0≤(-165)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(-4/3)*p 0+(-880)
  · exact vertical p (edge_14_9_10 _ (by linarith) (by linarith)) (edge_14_0_10 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(-4/9)*p 0+(-880/3)
  · exact vertical p (edge_11_0_10 _ (by linarith) (by linarith)) (edge_11_0_5 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(4/9)*p 0+(880/3)
  · exact vertical p (edge_0_0_5 _ (by linarith) (by linarith)) (edge_0_0_1 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(4/3)*p 0+(880)
  · exact vertical p (edge_6_0_1 _ (by linarith) (by linarith)) (edge_6_0_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_12_0_7 _ (by linarith) (by linarith)) (edge_12_8_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_2 (p:P) (Xl:(-165)≤p 0) (Xr:p 0≤(0)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(-4/3)*p 0+(-880)
  · exact vertical p (edge_14_9_10 _ (by linarith) (by linarith)) (edge_14_0_10 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(-4)*p 0+(-880)
  · exact vertical p (edge_11_0_10 _ (by linarith) (by linarith)) (edge_11_5_10 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(12/29)*p 0+(-4400/29)
  · exact vertical p (edge_10_5_10 _ (by linarith) (by linarith)) (edge_10_5_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(20/19)*p 0+(-880/19)
  · exact vertical p (edge_4_5_4 _ (by linarith) (by linarith)) (edge_4_5_6 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up4:p 1≤(-20/19)*p 0+(880/19)
  · exact vertical p (edge_5_5_6 _ (by linarith) (by linarith)) (edge_5_1_6 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up5:p 1≤(-12/29)*p 0+(4400/29)
  · exact vertical p (edge_1_1_6 _ (by linarith) (by linarith)) (edge_1_1_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up6:p 1≤(4)*p 0+(880)
  · exact vertical p (edge_7_1_2 _ (by linarith) (by linarith)) (edge_7_1_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up7:p 1≤(4/3)*p 0+(880)
  · exact vertical p (edge_6_1_7 _ (by linarith) (by linarith)) (edge_6_0_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_12_0_7 _ (by linarith) (by linarith)) (edge_12_8_7 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_3 (p:P) (Xl:(0)≤p 0) (Xr:p 0≤(44)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(4/3)*p 0+(-880)
  · exact vertical p (edge_15_10_11 _ (by linarith) (by linarith)) (edge_15_10_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(8)*p 0+(-880)
  · exact vertical p (edge_9_10_3 _ (by linarith) (by linarith)) (edge_9_10_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(12/29)*p 0+(-4400/29)
  · exact vertical p (edge_10_10_4 _ (by linarith) (by linarith)) (edge_10_5_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(20/19)*p 0+(-880/19)
  · exact vertical p (edge_4_5_4 _ (by linarith) (by linarith)) (edge_4_5_6 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up4:p 1≤(-20/19)*p 0+(880/19)
  · exact vertical p (edge_5_5_6 _ (by linarith) (by linarith)) (edge_5_1_6 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up5:p 1≤(-12/29)*p 0+(4400/29)
  · exact vertical p (edge_1_1_6 _ (by linarith) (by linarith)) (edge_1_1_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up6:p 1≤(-8)*p 0+(880)
  · exact vertical p (edge_7_1_2 _ (by linarith) (by linarith)) (edge_7_7_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up7:p 1≤(-4/3)*p 0+(880)
  · exact vertical p (edge_8_7_2 _ (by linarith) (by linarith)) (edge_8_7_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_17_7_3 _ (by linarith) (by linarith)) (edge_17_7_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_4 (p:P) (Xl:(44)≤p 0) (Xr:p 0≤(96)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(4/3)*p 0+(-880)
  · exact vertical p (edge_15_10_11 _ (by linarith) (by linarith)) (edge_15_10_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(8)*p 0+(-880)
  · exact vertical p (edge_9_10_3 _ (by linarith) (by linarith)) (edge_9_10_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(12/29)*p 0+(-4400/29)
  · exact vertical p (edge_10_10_4 _ (by linarith) (by linarith)) (edge_10_5_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(-28/13)*p 0+(1232/13)
  · exact vertical p (edge_4_5_4 _ (by linarith) (by linarith)) (edge_4_6_4 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up4:p 1≤(28/13)*p 0+(-1232/13)
  · exact vertical p (edge_2_6_4 _ (by linarith) (by linarith)) (edge_2_6_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up5:p 1≤(-12/29)*p 0+(4400/29)
  · exact vertical p (edge_1_6_2 _ (by linarith) (by linarith)) (edge_1_1_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up6:p 1≤(-8)*p 0+(880)
  · exact vertical p (edge_7_1_2 _ (by linarith) (by linarith)) (edge_7_7_2 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up7:p 1≤(-4/3)*p 0+(880)
  · exact vertical p (edge_8_7_2 _ (by linarith) (by linarith)) (edge_8_7_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_17_7_3 _ (by linarith) (by linarith)) (edge_17_7_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_5 (p:P) (Xl:(96)≤p 0) (Xr:p 0≤(660)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(4/3)*p 0+(-880)
  · exact vertical p (edge_15_10_11 _ (by linarith) (by linarith)) (edge_15_10_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(28/141)*p 0+(-6160/47)
  · exact vertical p (edge_9_10_3 _ (by linarith) (by linarith)) (edge_9_4_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up2:p 1≤(-28/141)*p 0+(6160/47)
  · exact vertical p (edge_3_4_3 _ (by linarith) (by linarith)) (edge_3_2_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up3:p 1≤(-4/3)*p 0+(880)
  · exact vertical p (edge_8_2_3 _ (by linarith) (by linarith)) (edge_8_7_3 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_17_7_3 _ (by linarith) (by linarith)) (edge_17_7_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem strip_6 (p:P) (Xl:(660)≤p 0) (Xr:p 0≤(1320)) (Yl:-880≤p 1) (Yr:p 1≤880) : p∈dom t := by
  by_cases up0:p 1≤(-4/3)*p 0+(880)
  · exact vertical p (edge_15_10_11 _ (by linarith) (by linarith)) (edge_15_3_11 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  by_cases up1:p 1≤(4/3)*p 0+(-880)
  · exact vertical p (edge_16_3_11 _ (by linarith) (by linarith)) (edge_16_3_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
  exact vertical p (edge_17_3_12 _ (by linarith) (by linarith)) (edge_17_7_12 _ (by linarith) (by linarith)) (by linarith) (by linarith)
private theorem domain_eq : dom t=rect := by
  apply Set.Subset.antisymm domain_sub
  intro p hp
  obtain ⟨⟨xl,xr⟩,yl,yr⟩ := (inRect _).mp hp
  by_cases hx0:p 0≤(-660)
  · exact strip_0 p (by linarith) (by linarith) yl yr
  by_cases hx1:p 0≤(-165)
  · exact strip_1 p (by linarith) (by linarith) yl yr
  by_cases hx2:p 0≤(0)
  · exact strip_2 p (by linarith) (by linarith) yl yr
  by_cases hx3:p 0≤(44)
  · exact strip_3 p (by linarith) (by linarith) yl yr
  by_cases hx4:p 0≤(96)
  · exact strip_4 p (by linarith) (by linarith) yl yr
  by_cases hx5:p 0≤(660)
  · exact strip_5 p (by linarith) (by linarith) yl yr
  exact strip_6 p (by linarith) xr yl yr
private theorem injVertex : Function.Injective vertex := by
  have H : ∀ i j:Fin 13,vx i=vx j → vy i=vy j → i=j := by decide +kernel
  intro i j h
  apply H
  · have hh := congrArg (fun p:P => p 0) h
    change (vx i:ℝ)=vx j at hh
    exact_mod_cast hh
  · have hh := congrArg (fun p:P => p 1) h
    change (vy i:ℝ)=vy j at hh
    exact_mod_cast hh

private theorem vertices_eq : verts t=range vertex := by
  have H : ∀ v:Fin 13,∃ i k,ids i k=v := by decide +kernel
  ext p
  constructor
  · intro hp
    obtain ⟨i,k,rfl⟩ := Set.mem_iUnion.mp hp
    exact ⟨ids i k,rfl⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨i,k,h⟩ := H v
    exact Set.mem_iUnion.mpr ⟨i,k,congrArg vertex h⟩
private theorem v_inside (v:Fin 13) : vertex v ∈ interior (dom t) ↔ v.val<7 := by
  have H : ∀ w:Fin 13,((-1320<vx w ∧ vx w<1320) ∧ -880<vy w ∧ vy w<880) ↔ w.val<7 := by decide +kernel
  rw [domain_eq,inRectInt]
  change ((-1320<(vx v:ℝ) ∧ (vx v:ℝ)<1320) ∧ -880<(vy v:ℝ) ∧ (vy v:ℝ)<880) ↔ _
  exact_mod_cast H v

private theorem cardI : (interiorVerts t).ncard=7 := by
  let f := Finset.univ.filter (fun v:Fin 13 => v.val<7)
  have he : interiorVerts t=vertex '' (f:Set (Fin 13)) := by
    ext x
    simp only [interiorVerts,vertices_eq,Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(v_inside v).mp h⟩,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact ⟨⟨v,rfl⟩,(v_inside v).mpr (Finset.mem_filter.mp h).2⟩
  rw [he,Set.ncard_image_of_injective _ injVertex,Set.ncard_coe_finset]
  decide +kernel

private theorem cardB : (boundaryVerts t).ncard=6 := by
  let f := Finset.univ.filter (fun v:Fin 13 => ¬v.val<7)
  have he : boundaryVerts t=vertex '' (f:Set (Fin 13)) := by
    ext x
    simp only [boundaryVerts,vertices_eq,Set.mem_diff]
    constructor
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hv => h ((v_inside _).mpr hv)⟩,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact ⟨⟨v,rfl⟩,fun hv => (Finset.mem_filter.mp h).2 ((v_inside _).mp hv)⟩
  rw [he,Set.ncard_image_of_injective _ injVertex,Set.ncard_coe_finset]
  decide +kernel

private def nbr (v w:Fin 13) : Prop := v≠w ∧ ∃ i a b,ids i a=v ∧ ids i b=w
private instance (v w:Fin 13) : Decidable (nbr v w) := inferInstanceAs (Decidable (_ ∧ ∃ i a b,ids i a=v ∧ ids i b=w))
private def cross (v w l:Fin 13) : ℤ :=
  (vx w-vx v)*(vy l-vy v) - (vy w-vy v)*(vx l-vx v)
private theorem nonflat : ∀ v:Fin 13,v.val<7 → ∃ w,nbr v w ∧
    ∀ l,nbr v l → l=w ∨ cross v w l≠0 := by decide +kernel
private theorem zeroCross {v w l:Fin 13} (h:vertex v∈openSegment ℝ (vertex w) (vertex l)) :
    cross v w l=0 := by
  obtain ⟨a,b,ha,hb,hs,h⟩ := h
  have ex := congrArg (fun p:P => p 0) h
  have ey := congrArg (fun p:P => p 1) h
  change a*(vx w:ℝ)+b*(vx l:ℝ)=vx v at ex
  change a*(vy w:ℝ)+b*(vy l:ℝ)=vy v at ey
  unfold cross
  apply Int.cast_injective (α:=ℝ)
  push_cast
  linear_combination ((vy l:ℝ)-vy w)*ex + ((vx w:ℝ)-vx l)*ey +
    ((vx l:ℝ)*(vy w:ℝ)-(vx w:ℝ)*(vy l:ℝ))*hs
private theorem noSing : singularVerts t=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨⟨hv,hi⟩,_,hop⟩ := hp
  rw [vertices_eq] at hv
  obtain ⟨v,rfl⟩ := hv
  obtain ⟨w,⟨hne,i,a,b,ha,hb⟩,hw⟩ := nonflat v ((v_inside v).mp hi)
  have edge : IsEdge t (vertex v) (vertex w) :=
    ⟨fun h => hne (injVertex h),i,a,b,congrArg vertex ha,congrArg vertex hb⟩
  obtain ⟨p,⟨hn,j,c,d,hc,hd⟩,hs⟩ := hop _ edge
  subst p
  have hnbr : nbr v (ids j d) :=
    ⟨fun h => hn (congrArg vertex h),j,c,d,injVertex hc,rfl⟩
  rcases hw _ hnbr with hh | hh
  · change vertex v∈openSegment ℝ (vertex w) (vertex (ids j d)) at hs
    rw [hh,openSegment_same,Set.mem_singleton_iff] at hs
    exact hne (injVertex hs)
  · exact hh (zeroCross hs)
private def row0 : Array (Array ℤ) := #[#[-128798208000,-585446400,-564537600,-887040,-1710720,641520,-448,-1296,972,3645],#[-538558735052800,8023673011200,-4468258417920,15431006976,69122410368,15194878512,-405366976,-208893264,-241430916,41075281],#[-3031547904,58254336,-31269888,-226800,651456,0,-532,-3393,0,0],#[0,0,0,0,0,0,0,0,0,0],#[-16052072960000,297341721600,-175101907200,-1263677184,3143369856,-216251376,1560384,-7270416,7801116,1585285],#[-889351626240000,13830000307200,-7430882976000,-3669684480,83054125440,21640679280,-320169920,382834800,32788908,122958405],#[-18399744000,-83635200,62726400,-126720,190080,-71280,-64,144,-108,27],#[-15673856000,232320000,53433600,-337920,-528000,-60720,-4352,384,300,23],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row1 : Array (Array ℤ) := #[#[-1402980480000,-6377184000,-6304003200,-9662400,-19103040,5934060,-4880,-14472,8991,37908],#[-32946435771392000,59040503808000,-267230775187200,398686717440,-1295219418240,-209510727360,-761852928,5913971856,11651678232,6940353341],#[-1128174307251425280,2131143741619200,-8275987019139840,9813251669760,-82576367153280,11417586420240,12868171456,623261581488,-17299373364,336013848963],#[-6311112192000,28686873600,-68643590400,-43464960,208010880,54719280,21952,-157584,-82908,1610361],#[-32934400294400000,58219903104000,-264659559648000,417336733440,-1340974124160,803325016560,-903140928,5625744336,-11367315948,7362039151],#[-24583589762688000,44097558278400,-207252510537600,309937066560,-578917627200,200176283340,-769216912,-289724616,303297399,1278767412],#[-340395264000,-1547251200,919987200,-2344320,2787840,-772200,-1184,2112,-1170,189],#[-129309312000,290400000,293884800,1277760,-538560,-166980,-2864,-72,237,0],#[-4599936000,20908800,10454400,-31680,-31680,-5940,16,24,9,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row2 : Array (Array ℤ) := #[#[211321059840000,960550272000,941084179200,1455379200,2851770240,-951374160,735040,2160432,-1441476,-5807943],#[38774885083506176000,-241184106455424000,316066552051641600,-636435281560320,-564014084599680,-166510768678320,9988164337344,-3526477488,-3319962545436,-6270515236193],#[173093056381482209280,-1428425057514470400,1456428872270211840,4097271446231040,-5120819769985920,-924824500039440,7714530753664,7563778421472,1401249242484,-32195104713603],#[29075293868544000,-132160426675200,319109708332800,200243070720,-966999116160,-208316298960,-101132864,732575088,315630756,-7251932727],#[9920129655180800000,-75732961907328000,90442172759136000,191730618097920,-421720795562880,-100601478919920,-160833449664,477437248368,510322698876,-1751641954387],#[115401367255021056000,-733286234512972800,975547158123859200,-837556815870720,-1739390609404800,-1508376986495280,16082498355904,-15546793246128,-2285419676508,-9208330358769],#[27286820352000,124031001600,-81481593600,187925760,-246913920,79477200,94912,-187056,120420,-25137],#[387927936000,-2497440000,-881654400,232320,5311680,500940,41632,-4404,-2811,0],#[36799488000,-167270400,-62726400,253440,190080,0,-128,-144,0,27],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row3 : Array (Array ℤ) := #[#[4710334464000,21410611200,21264249600,32440320,64437120,-19245600,16384,48816,-29160,-126117],#[2598482522391500800,-215543787148800,20813774574151680,-7571282353536,151712429577984,28254024464952,-90605220000,-654684379296,-1168992766890,-597336826951],#[13548866731808550912,5345309251408896,94604463141205248,-131800451118336,1427708575649664,-123485588514288,-199639400128,-10010705567184,-238199064012,-4504117263165],#[14440245436108800,-17758449730560,186335928979200,-45637242112,-564654330240,-120531982032,59687488,427768432,-232501668,-4396384935],#[5158273393349120000,2206979568921600,40254008542598400,-75098636143872,326819812226688,-141606445834128,273002222400,-1131598784112,2164616619948,-1205089293409],#[4077356553971712000,214525960704000,34436539871712000,-32522438615040,143184953957760,-27301425386400,75147776000,226145579760,-41365796040,-178907067873],#[183997440000,836352000,-466963200,1267200,-1415040,348480,640,-1072,528,-63],#[32327328000,-25168000,-73471200,-331760,26840,41745,128,32,2,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[-12266496000,253228800,-41817600,-682880,575520,-47520,496,-776,327,-18],#[0,774400,0,7040,1760,0,16,8,1,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row4 : Array (Array ℤ) := #[#[-4710334464000,-21410611200,-21264249600,-32440320,-64437120,19245600,-16384,-48816,29160,126117],#[-721592886099712000,532960781760000,-6351342595699200,-1286485284480,-54160080099840,-10843211442360,31872260256,220277173632,386292649626,190143302197],#[-49031319380078407680,17174363218467840,-374985803815983360,242139957776640,-6318961879950720,399615524708400,501553748416,43616688674832,1020663028476,18829220499297],#[-3797185835520000,3177868108800,-59597321414400,16521514240,180597943680,30004405200,-19120192,-136816624,76634628,1413757791],#[-129793108735488000,1065744768000,-1142233128748800,1944189392640,-9882903169920,3986927152560,-10705769408,34374085584,-65183612388,34864310139],#[-4287171189970944000,1713263392051200,-40703231778105600,30283448279040,-186882779318400,30513357784800,-132406571008,-334122265296,46232360280,199954958211],#[-183997440000,-836352000,466963200,-1267200,1415040,-348480,-640,1072,-528,63],#[-32327328000,25168000,73471200,331760,-26840,-41745,-128,-32,-2,0],#[-6969600,21120,15840,-16,-24,-9,0,0,0,0],#[6133248000,-74342400,20908800,183040,-168960,23760,-128,208,-96,9],#[681472000,0,2323200,-42240,0,2640,-128,-48,0,1],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row5 : Array (Array ℤ) := #[#[6969600,21120,0,16,0,-27,0,0,0,0],#[1097324800,302720,357280,-14704,-8120,-9599,0,0,0,0],#[319207680,316800,0,-6928,0,-3393,0,0,0,0],#[48787200,-147840,0,112,0,-423,0,0,0,0],#[1097324800,302720,-357280,-14704,8120,-9599,0,0,0,0],#[954835200,-63360,0,-9008,0,-4959,0,0,0,0],#[6969600,21120,-15840,16,-24,9,0,0,0,0],#[8518400,-7040,-19360,-80,8,11,0,0,0,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[6969600,-21120,15840,16,-24,9,0,0,0,0],#[8518400,-7040,19360,-80,-8,11,0,0,0,0],#[6969600,21120,15840,16,24,9,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row6 : Array (Array ℤ) := #[#[-25348713984000,-100260019200,-114587193600,-129240320,-347233920,102524400,-53824,-263056,97380,676917],#[-15442412707941683200,5701090015948800,-123328038531582720,14723004451584,-967065706523136,-184219836309168,606013796736,4074050606256,7202129843376,3619344647911],#[-65263274815120994304,-16443056563540992,-450234937495639296,695071644782592,-7374779230186368,579252217720176,44685105472,51103243158240,1182123846540,22230842180157],#[-47367421445836800,54770891535360,-635956227244800,160249512192,1927140082560,391428897552,-203780416,-1459954608,798818580,15022461339],#[-3825465802498560000,-970457574662400,-29643424903699200,58129161991296,-263682215849184,107781414477264,-260984512016,902660376984,-1695748756305,902822612235],#[-230135833047200256000,47578291516800000,-1944505104616800000,1575367620414720,-8705459130065280,1462945987126800,-5050470301120,-15119346065520,1389539272860,9659095871499],#[-26464965120000,-112814592000,65855750400,-159596800,182561280,-47147760,-74880,125424,-61776,7371],#[-818958976000,646624000,1861270400,8240320,-700480,-1057540,-2496,-624,-39,0],#[-6969600,21120,15840,-16,-24,-9,0,0,0,0],#[202397184000,-3568435200,689990400,9419520,-8110080,784080,-6784,10704,-4608,297],#[0,0,0,-2640,0,0,-8,-3,0,0],#[0,6969600,0,21120,15840,0,16,24,9,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row7 : Array (Array ℤ) := #[#[904513015296000,4111422796800,4758487430400,6229428480,14419658880,-3740061600,3146176,10923984,-5666760,-28108053],#[223468726225132748800,-145043492948428800,2247717111339828480,618167045827584,18602340512578944,3940344720741792,-11020392660096,-75870732615408,-133750100798976,-66657236575843],#[947771326650701177856,-175009393167662592,8314450532655531264,-5067396843905088,136415806700164992,-7876421992002564,-6983671515520,-945069846359184,-21849108558732,-410845377622797],#[218357855175398400,-114870847956480,3917580887404800,-1155748499136,-11871457234560,-1774160479476,1255325120,8993528208,-4921501788,-92542734873],#[220862583294048256000,32648070534604800,2220279599202297600,-3420277578786816,18802648895758464,-7436896604785824,19573884799104,-66250927203408,124823565690288,-66949296167849],#[829688753589290496000,-243312711041664000,8980011419604192000,-5485749303640320,40262731863108480,-5929762529512800,25707954134080,70049269733040,-8984488681080,-44564527882899],#[183997440000,836352000,-466963200,1267200,-1415040,348480,640,-1072,528,-63],#[32327328000,-25168000,-73471200,-331760,26840,41745,128,32,2,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[-1229332896000,12827548800,-3504837600,-30404880,27074520,-3203145,20896,-32976,14202,-918],#[-4216608000,3484800,-9583200,166320,3960,-5445,416,144,0,0],#[-36799488000,-167270400,-62726400,-253440,-190080,0,-128,-144,0,27],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row8 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[6969600,21120,-15840,16,-24,9,0,0,0,0],#[6969600,21120,-15840,16,-24,9,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row9 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,6969600,0,21120,-15840,0,16,-24,9,0],#[0,6969600,0,21120,-15840,0,16,-24,9,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row10 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[36799488000,167270400,-62726400,253440,-190080,0,128,-144,0,27],#[36799488000,167270400,-62726400,253440,-190080,0,128,-144,0,27],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row11 : Array (Array ℤ) := #[#[0,0,0,1,0,0,0,0,0,0],#[-47238400,-640640,-51040,3936,1160,551,0,0,0,0],#[-185391360,-3104640,0,21448,0,3393,0,0,0,0],#[-48787200,147840,0,-112,0,423,0,0,0,0],#[-47238400,-640640,51040,3936,-1160,551,0,0,0,0],#[-5227200,-63360,0,359,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0],#[-774400,-7040,1760,48,8,-1,0,0,0,0],#[-6969600,21120,15840,-16,-24,-9,0,0,0,0],#[-6969600,21120,-15840,-16,24,-9,0,0,0,0],#[-774400,-7040,-1760,48,-8,-1,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row12 : Array (Array ℤ) := #[#[-12125431296000,146863411200,-54383788800,-205920000,-164799360,51963120,-134912,-542160,-390744,328779],#[-7166354100224000,50525768268800,-14305378912000,-80380653056,271964639232,68614000928,-861725504,-885145424,-749872604,188014801],#[-14012528276736,89847964800,-27402845184,-4908768,570892608,88262109,-2262172,-2973399,0,0],#[-48787200,147840,0,-112,0,423,0,0,0,0],#[-7244985883238400,55887026201600,-9797545711360,-202227424256,143470173440,20557054144,61356096,-293242896,342330732,19340477],#[-54165331984896000,418925259878400,-76240475308800,-1405693597440,928956378240,194766113520,-1456213760,2654718000,-1464571224,1232316459],#[-165597696000,244710400,457670400,-1140480,253440,-398640,-576,-2384,-604,105],#[-63675040000,544016000,144716000,-1329680,-558360,-82225,-4352,-1088,-68,0],#[-6969600,21120,15840,-16,-24,-9,0,0,0,0],#[-6969600,21120,-15840,-16,24,-9,0,0,0,0],#[-5420800,35200,-12320,-112,40,-7,0,0,0,0],#[0,880,0,0,1,0,0,0,0,0],#[0,6969600,0,-21120,0,0,-16,-24,-9,0],#[0,880,0,0,1,0,0,0,0,0],#[0,880,0,0,1,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row13 : Array (Array ℤ) := #[#[12125431296000,-146863411200,54383788800,22302720,164799360,-51963120,134912,542160,390744,-328779],#[8020347279155200,-38944042593280,15228098814720,9224196608,-292935546112,-78575181696,861725504,885145424,749872604,-188014801],#[15620056759296,-62927631360,27402845184,-181066840,-570892608,-117682812,2262172,2973399,0,0],#[48787200,-147840,0,112,0,-423,0,0,0,0],#[8098979062169600,-44305300526080,8874825808640,131070967808,-122499266560,-30518234912,-61356096,293242896,-342330732,-19340477],#[60694370744832000,-339785396121600,76240475308800,957284331520,-928956378240,-194766113520,1456213760,-2654718000,1464571224,-1232316459],#[496793088000,-734131200,-1373011200,1154560,-760320,1195920,1728,7152,1812,-315],#[17633088000,-120419200,-40075200,226160,121880,22770,1088,272,17,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[6969600,-21120,15840,16,-24,9,0,0,0,0],#[774400,-3520,1760,8,-4,1,0,0,0,0],#[0,-2640,0,-2,-3,0,0,0,0,0],#[-4599936000,-20908800,10454400,0,15840,-5940,16,24,9,0],#[0,-2640,3960,-2,3,0,0,0,0,0],#[774400,0,1760,0,0,1,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row14 : Array (Array ℤ) := #[#[52016076288000,236436710400,235412179200,358237440,713370240,-208494000,2963008,540432,-315900,-1385829],#[3648482563527577600,-392843855078400,29067702714504960,-33518455356672,239592648628608,46661044743984,11006571456,-964209857040,-1758435600324,-868477046875],#[30777768768173543424,20200365459090432,210221657734023936,-685030926488832,3669780556810368,-267171522233616,2072183915536,-25211469510864,-570879321012,-10690218379971],#[7344872369049600,-8038061982720,101843523936000,-26226756864,-308616739200,-60180264144,32642624,233800560,-128590308,-2407966839],#[28205910777440000,17239492617600,217304759680800,-723421687824,2083991611416,-811329453561,3582646077,-7299929880,12986514273,-6711511354],#[54361200148535808000,3682495073664000,459476897657184000,-833800072469760,2176331555629440,-330561376002000,3578639596480,4024424876400,-500850569700,-2197192922307],#[664435200000,3020160000,-1623916800,4576000,-4920960,1116720,13760,-3728,1692,-147],#[129309312000,-73568000,-293884800,-1819840,45760,166980,2752,688,43,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[-18399744000,292723200,-62726400,-760320,665280,-71280,544,-864,378,-27],#[0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row15 : Array (Array ℤ) := #[#[597605285376000,2716387660800,2696043398400,4115738880,8169828480,-2453814000,2078656,10362384,-3717900,-16021233],#[3444789769595187200,-498659537587200,25365125200293120,-23187813606144,136999884210816,23502723964368,-15788699712,-645693800688,-1234687180812,-686714170913],#[161063792691341912064,19937401085048832,1055216826887198976,-1487061329668992,12181540538014848,-1471726889568936,-2214578090368,-89328269416932,-2404612897596,-45312089780529],#[13216100041267200,-19939289610240,144089726457600,-30597883008,-436635534720,-110501938008,46165056,330784496,-180545988,-3402175887],#[9447462282210304000,381612465484800,67533918749932800,-103605719095296,413591513769984,-220955304349824,258393436992,-1466187427872,3095241963036,-1916600955683],#[565983884409647616000,-87000751956096000,4318104933777888000,-4693430085822720,13481565687722880,-3890453117562000,11762708645440,18030881550960,-5894625935700,-25401214546839],#[7819891200000,35544960000,-20032953600,53856000,-60705920,15235440,27200,-28816,23084,-2919],#[633811552000,-768592000,-1440480800,-5881040,765160,818455,7872,1968,123,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[-4599936000,683020800,-59241600,-2038080,1684320,-116820,1536,-2416,1032,-63],#[42592000,387200,96800,880,440,55,0,4,0,0],#[0,0,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row16 : Array (Array ℤ) := #[#[-22015293696000,-184227436800,-99484070400,-253630080,-301466880,89278200,-153856,-228384,330885,588303],#[-22771939960221900800,-51993201512524800,-273925098330343680,157597675462656,-2410503523025664,-492445414963392,1985218566336,9938924236368,16925975146716,8024681622803],#[-27970263436479952896,-55493914826262528,-295820664538823424,44538643594368,-4748476244383872,267008413856184,3283958492080,32997864345264,768586445172,14473485420147],#[-7398336505190400,3151184762880,-138054554668800,41403686016,418347135360,60143524056,-44233280,-316929648,173123748,3260146023],#[-22464669418425344000,-72943465725926400,-281131980247852800,633740043949056,-2135849462064384,902057423291904,-1621920588864,7419349461168,-14767271177268,8484572167189],#[-2210460936532992000,-6705344375136000,-29309767242624000,50524813722240,-128864360021760,22349696272200,-60405026560,-218978707680,82832978835,147274400313],#[-1280315520000,-7689792000,3202531200,-11651200,11829840,-2318580,-6600,10572,-3513,378],#[-1009984096000,-485936000,2295418400,15979920,507320,-1304215,3264,816,51,0],#[-6969600,21120,15840,-16,-24,-9,0,0,0,0],#[159847776000,-1606492800,446925600,3767280,-3354120,396495,-2576,4056,-1737,108],#[894432000,-5808000,2032800,-2640,-6600,1155,-16,-24,0,0],#[0,-1742400,0,-2640,-1980,0,-2,-3,0,0],#[0,-1742400,0,-2640,1980,0,-2,3,0,0],#[0,-1742400,0,-2640,1980,0,-2,3,0,0],#[0,-774400,0,0,0,0,0,0,1,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row17 : Array (Array ℤ) := #[#[254670856704000,3581342899200,1153350316800,4691808000,3495000960,-1015526160,1998656,143856,-7172388,-6776055],#[15656612237635072000,329200661525683200,748366052943379200,-113351293059840,9462839661939840,2085760509468240,-11412297450432,-36397230281424,-57294302712852,-23749568002939],#[73406385323879731200,1085359642637276160,2836361816919671040,4210903400014080,59503598961206400,-924824500039440,-64391577978112,-399758873488884,-8355597334812,-157316706101529],#[29075293868544000,121316788454400,1500494585990400,-567869702400,-4546953290880,-208316298960,480770752,3444661584,-1882094508,-35435516661],#[7098877982501888000,214334067329817600,410377419004819200,-1186987841233920,3659248377312000,-1276590273720960,2856822446784,-12526532791632,24068087926644,-13095037314157],#[41853264118414848000,1273782267168998400,2571447825725011200,-6066147942455040,14545387233083520,-1610088179111280,2528795818688,27513417399696,-11371619550204,-10743244720065],#[3236310528000,26679628800,-7826860800,40423680,-37319040,5250960,20416,-48880,7956,-609],#[199841664000,767430400,-454185600,-5695360,-772640,258060,-7232,-1808,-113,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[-73598976000,501811200,-188179200,-1013760,950400,-142560,640,-1008,432,-27],#[-766656000,3484800,-1742400,0,3960,-990,8,9,0,0],#[0,10454400,0,15840,11880,0,8,9,0,0],#[-12266496000,-27878400,20908800,-84480,63360,0,-64,0,-36,-9],#[-4599936000,-10454400,0,-15840,11880,0,-8,9,0,0],#[-1362944000,0,-2323200,0,0,0,0,0,0,1],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row18 : Array (Array ℤ) := #[#[6969600,-105600,-47520,16,72,81,0,0,0,0],#[562988800,-3520000,-2705120,9904,7888,6235,0,0,0,0],#[450236160,-3076480,-1990560,11248,3016,5655,0,0,0,0],#[132422400,-401280,-744480,304,1128,2115,0,0,0,0],#[562988800,-3520000,-2347840,9904,-232,6235,0,0,0,0],#[643526400,-3836800,-2909280,8944,4408,4959,0,0,0,0],#[0,-880,0,0,1,0,0,0,0,0],#[5420800,-35200,-12320,112,40,7,0,0,0,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[6969600,-21120,-89760,16,136,9,0,0,0,0],#[5420800,-35200,-51040,112,56,7,0,0,0,0],#[0,-4,-3,0,0,0,0,0,0,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[0,-4,-3,0,0,0,0,0,0,0],#[0,-4,-3,0,0,0,0,0,0,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row19 : Array (Array ℤ) := #[#[-597605285376000,-494618572800,-2696043398400,-4727796480,-9546958080,2453814000,-2542336,-8275824,1370520,16021233],#[-12625634484641868800,21294951347788800,-71968071581028480,-5788533921984,-358537878789024,-44690230835052,31778214624,1729150958016,3374560876002,1945444265087],#[-77378560711550816256,75430399652036352,-383715209777163264,739039576802688,-4657310858202912,681526113048144,-1721304844112,32827946081112,1742911866423,16477123556556],#[-18219721908326400,36634137281280,-157188792499200,14467641216,425049418080,153513447696,-42647248,-283158456,392590107,3711464604],#[-50399699601861632000,78168100615756800,-261279765878841600,136202791025664,-2019946155380736,963590257667136,-1080136586304,6494312367504,-12464283337068,7438482642427],#[-757317720752626176000,1432606918963968000,-4318104933777888000,-1580579165594880,-15664965955879680,3890453117562000,-7272818904320,-14722699326480,2172920933160,25401214546839],#[-7819891200000,-25570688000,20032953600,-53856000,49371520,-15235440,-27200,28816,-23084,2919],#[-502543008000,1031888000,1142143200,2267760,-1100440,-648945,-5248,-1312,-82,0],#[-6969600,21120,15840,-16,-24,-9,0,0,0,0],#[-17633088000,-169593600,-23812800,635360,-935440,14190,-512,1472,-344,21],#[-2323200,7040,-5280,-48,-24,-3,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,20908800,0,-21120,-15840,0,-16,-24,-9,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,6969600,0,-21120,-15840,0,16,24,9,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row20 : Array (Array ℤ) := #[#[861733610496000,-9413643571200,-3822484089600,-1409886720,-3320507520,-333590400,215296,3744144,13578840,14050017],#[4176418910069964800,-19084674461107200,-16501650432241920,9402680922624,-144987860599296,-44376874801248,237372901056,577497548304,880742854308,358279307143],#[25793267177095520256,-109813003815094272,-95154124524915456,-51364189029888,-1329903597230208,-53773610776704,1604796889472,9435885168528,-28633445568,3514198479129],#[160235007645081600,-645384764344320,-1215332718969600,852164522496,3682826421120,-351261961344,-366905728,-2790020016,-187040448,22955576769],#[382113022652416000,-1901236970265600,-1634779351392000,4633574736384,-9584183152896,2625980101536,-7047808704,40300359984,-71301591588,36419687497],#[62772681923195904000,-312050807963136000,-276340838118048000,653087443345920,-998023143300480,-18237869020800,481299188480,-2269502848080,742374796680,768134723859],#[177182720000,-9168896000,-657465600,-6336000,9342080,807840,-3200,15664,1224,-329],#[194943584000,-1744336000,-443053600,5059120,1849320,251735,9664,2416,151,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[48299328000,-202118400,12196800,279840,2640,5610,-128,-32,14,-1],#[10067200,-35200,1760,16,8,1,0,0,0,0],#[220,-1,0,0,0,0,0,0,0,0],#[36799488000,-334540800,-62726400,253440,190080,0,256,432,216,27],#[220,-1,0,0,0,0,0,0,0,0],#[220,-1,0,0,0,0,0,0,0,0],#[36799488000,-167270400,-62726400,253440,190080,0,-128,-144,0,27],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row21 : Array (Array ℤ) := #[#[-6969600,105600,47520,-16,-72,-81,0,0,0,0],#[-562988800,3520000,2705120,-9904,-7888,-6235,0,0,0,0],#[-450236160,3076480,1990560,-11248,-3016,-5655,0,0,0,0],#[-132422400,401280,744480,-304,-1128,-2115,0,0,0,0],#[-562988800,3520000,2347840,-9904,232,-6235,0,0,0,0],#[-643526400,3836800,2909280,-8944,-4408,-4959,0,0,0,0],#[0,880,0,0,-1,0,0,0,0,0],#[-5420800,35200,12320,-112,-40,-7,0,0,0,0],#[-6969600,21120,15840,-16,-24,-9,0,0,0,0],#[-6969600,21120,89760,-16,-136,-9,0,0,0,0],#[-5420800,35200,51040,-112,-56,-7,0,0,0,0],#[0,4,3,0,0,0,0,0,0,0],#[-6969600,21120,15840,-16,-24,-9,0,0,0,0],#[0,4,3,0,0,0,0,0,0,0],#[0,4,3,0,0,0,0,0,0,0],#[0,0,660,0,-1,0,0,0,0,0],#[6969600,-21120,15840,16,-24,9,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row22 : Array (Array ℤ) := #[#[597605285376000,494618572800,2696043398400,4727796480,9546958080,-2453814000,2542336,8275824,-1370520,-16021233],#[12625634484641868800,-21294951347788800,71968071581028480,5788533921984,358537878789024,44690230835052,-31778214624,-1729150958016,-3374560876002,-1945444265087],#[77378560711550816256,-75430399652036352,383715209777163264,-739039576802688,4657310858202912,-681526113048144,1721304844112,-32827946081112,-1742911866423,-16477123556556],#[18219721908326400,-36634137281280,157188792499200,-14467641216,-425049418080,-153513447696,42647248,283158456,-392590107,-3711464604],#[50399699601861632000,-78168100615756800,261279765878841600,-136202791025664,2019946155380736,-963590257667136,1080136586304,-6494312367504,12464283337068,-7438482642427],#[757317720752626176000,-1432606918963968000,4318104933777888000,1580579165594880,15664965955879680,-3890453117562000,7272818904320,14722699326480,-2172920933160,-25401214546839],#[7819891200000,25570688000,-20032953600,53856000,-49371520,15235440,27200,-28816,23084,-2919],#[502543008000,-1031888000,-1142143200,-2267760,1100440,648945,5248,1312,82,0],#[6969600,-21120,-15840,16,24,9,0,0,0,0],#[17633088000,169593600,23812800,-635360,935440,-14190,512,-1472,344,-21],#[2323200,-7040,5280,48,24,3,0,0,0,0],#[0,-1,0,0,0,0,0,0,0,0],#[0,-20908800,0,21120,15840,0,16,24,9,0],#[0,-1,0,0,0,0,0,0,0,0],#[0,-1,0,0,0,0,0,0,0,0],#[0,0,0,0,660,0,0,-1,0,0],#[0,6969600,0,-21120,15840,0,16,-24,9,0],#[0,0,0,0,0,0,0,0,0,0]]
private def row23 : Array (Array ℤ) := #[#[-861733610496000,9413643571200,3822484089600,1409886720,3320507520,333590400,-215296,-3744144,-13578840,-14050017],#[-4176418910069964800,19084674461107200,16501650432241920,-9402680922624,144987860599296,44376874801248,-237372901056,-577497548304,-880742854308,-358279307143],#[-25793267177095520256,109813003815094272,95154124524915456,51364189029888,1329903597230208,53773610776704,-1604796889472,-9435885168528,28633445568,-3514198479129],#[-160235007645081600,645384764344320,1215332718969600,-852164522496,-3682826421120,351261961344,366905728,2790020016,187040448,-22955576769],#[-382113022652416000,1901236970265600,1634779351392000,-4633574736384,9584183152896,-2625980101536,7047808704,-40300359984,71301591588,-36419687497],#[-62772681923195904000,312050807963136000,276340838118048000,-653087443345920,998023143300480,18237869020800,-481299188480,2269502848080,-742374796680,-768134723859],#[-177182720000,9168896000,657465600,6336000,-9342080,-807840,3200,-15664,-1224,329],#[-194943584000,1744336000,443053600,-5059120,-1849320,-251735,-9664,-2416,-151,0],#[-6969600,21120,15840,-16,-24,-9,0,0,0,0],#[-48299328000,202118400,-12196800,-279840,-2640,-5610,128,32,-14,1],#[-10067200,35200,-1760,-16,-8,-1,0,0,0,0],#[-220,1,0,0,0,0,0,0,0,0],#[-36799488000,334540800,62726400,-253440,-190080,0,-256,-432,-216,-27],#[-220,1,0,0,0,0,0,0,0,0],#[-220,1,0,0,0,0,0,0,0,0],#[-287496000,1306800,0,-1980,0,0,1,0,0,0],#[-36799488000,167270400,-62726400,-253440,190080,0,128,-144,0,27],#[0,0,0,0,0,0,0,0,0,0]]
private def row24 : Array (Array ℤ) := #[#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,0,0,0]]
private def row25 : Array (Array ℤ) := #[#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0]]
private def row26 : Array (Array ℤ) := #[#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0]]
private def row27 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0],#[47238400,640640,51040,1168,-1160,-551,0,0,0,0],#[61797120,1034880,0,-112,0,-1131,0,0,0,0],#[48787200,-147840,0,2744,0,-423,0,0,0,0],#[47238400,640640,-51040,1168,1160,-551,0,0,0,0],#[27225,330,0,1,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[774400,7040,-1760,16,-8,1,0,0,0,0],#[2323200,-7040,-5280,112,8,3,0,0,0,0],#[2323200,-7040,5280,112,-8,3,0,0,0,0],#[774400,7040,1760,16,8,1,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0]]
private def row28 : Array (Array ℤ) := #[#[12125431296000,-146863411200,54383788800,205920000,440225280,-51963120,134912,542160,390744,-328779],#[7166354100224000,-50525768268800,14305378912000,80380653056,-133556653824,-68614000928,861725504,885145424,749872604,-188014801],#[14012528276736,-89847964800,27402845184,4908768,-296299380,-88262109,2262172,2973399,0,0],#[48787200,-147840,0,112,1316,-423,0,0,0,0],#[7244985883238400,-55887026201600,9797545711360,202227424256,-5062188032,-20557054144,-61356096,293242896,-342330732,-19340477],#[54165331984896000,-418925259878400,76240475308800,1405693597440,103384174080,-194766113520,1456213760,-2654718000,1464571224,-1232316459],#[165597696000,-244710400,-457670400,1140480,880000,398640,576,2384,604,-105],#[63675040000,-544016000,-144716000,1329680,1408440,82225,4352,1088,68,0],#[6969600,-21120,-15840,16,184,9,0,0,0,0],#[6969600,-21120,15840,16,136,9,0,0,0,0],#[5420800,-35200,12320,112,56,7,0,0,0,0],#[0,-1,0,0,0,0,0,0,0,0],#[0,-6969600,0,21120,15840,0,16,24,9,0],#[0,-1,0,0,0,0,0,0,0,0],#[0,-1,0,0,0,0,0,0,0,0],#[0,0,0,0,1,0,0,0,0,0],#[0,0,0,0,1,0,0,0,0,0],#[0,0,0,0,1,0,0,0,0,0]]
private def row29 : Array (Array ℤ) := #[#[-65447889408000,-14719795200,-54383788800,-144714240,-164799360,361817280,-134912,-542160,-390744,328779],#[-27858188829081600,33471359032320,-21687138133760,256600126464,439731894272,304012430656,-861725504,-885145424,-749872604,188014801],#[-108739907730432,48940024320,-54805690368,2044168944,1141785216,1265090229,-4524344,-5946798,0,0],#[-195148800,591360,0,-448,0,2021,0,0,0,0],#[-27936820612096000,38832616965120,-2415786489600,134753355264,-24297081600,255955483872,61356096,-293242896,342330732,19340477],#[-209774089096704000,349677879091200,-76240475308800,449146959360,928956378240,1356149234880,-1456213760,2654718000,-1464571224,1232316459],#[-494748672000,-752716800,1205740800,-1140480,1386880,-398640,-576,-2384,-604,105],#[-110696608000,303177600,251583200,256080,-314600,16445,-2176,-544,-34,0],#[-6969600,21120,15840,-16,-24,1,0,0,0,0],#[-6969600,21120,-15840,-16,24,1,0,0,0,0],#[-3872000,7040,-8800,16,8,1,0,0,0,0],#[-440,0,-1,0,0,0,0,0,0,0],#[0,6969600,0,-10560,0,5940,-16,-24,-9,0],#[-440,0,-1,0,0,0,0,0,0,0],#[-440,0,-1,0,0,0,0,0,0,0],#[-871200,2640,-1980,-2,3,0,0,0,0,0],#[-871200,2640,-1980,-2,3,0,0,0,0,0],#[0,0,0,0,0,1,0,0,0,0]]
private def row30 : Array (Array ℤ) := #[#[-52016076288000,-236436710400,-235412179200,-358237440,-713370240,208494000,-180928,-540432,315900,1385829],#[-3648482563527577600,392843855078400,-29067702714504960,33518455356672,-239592648628608,-46661044743984,284683215552,964209857040,1758435600324,868477046875],#[-30777768768173543424,-20200365459090432,-210221657734023936,685030926488832,-3669780556810368,267171522233616,457368900800,25211469510864,570879321012,10690218379971],#[-816096929894400,893117998080,-11315947104000,2914084096,34290748800,6686696016,59682000,-25977840,14287812,267551871],#[-28205910777440000,-17239492617600,-217304759680800,723421687824,-2083991611416,811329453561,-1272569616,7299929880,-12986514273,6711511354],#[-54361200148535808000,-3682495073664000,-459476897657184000,833800072469760,-2176331555629440,330561376002000,832270036160,-4024424876400,500850569700,2197192922307],#[-5979916800000,-27181440000,14615251200,-41184000,44288640,-10050480,-20800,33552,-15228,1323],#[-387927936000,220704000,881654400,5459520,-137280,-500940,4624,-2064,-129,0],#[-689990400,2090880,1568160,-1584,-2376,-891,20,0,0,0],#[681472000,-10841600,2323200,28160,-24640,2640,128,32,-14,1],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,1,0,0,0]]
private def row31 : Array (Array ℤ) := #[#[-597605285376000,-2716387660800,-2696043398400,-4115738880,-8169828480,2453814000,-2078656,-6189264,3717900,16021233],#[-3444789769595187200,498659537587200,-25365125200293120,23187813606144,-136999884210816,-23502723964368,15788699712,686015135280,1234687180812,686714170913],#[-161063792691341912064,-19937401085048832,-1055216826887198976,1487061329668992,-12181540538014848,1471726889568936,2214578090368,91225434029184,2404612897596,45312089780529],#[-4405366680422400,6646429870080,-48029908819200,10199294336,145545178240,36833979336,-15388352,-62779780,60181996,1134058629],#[-9447462282210304000,-381612465484800,-67533918749932800,103605719095296,-413591513769984,220955304349824,-258393436992,1577071098000,-3095241963036,1916600955683],#[-565983884409647616000,87000751956096000,-4318104933777888000,4693430085822720,-13481565687722880,3890453117562000,-11762708645440,-11414517102000,5894625935700,25401214546839],#[-23459673600000,-106634880000,60098860800,-161568000,182117760,-45706320,-81600,137968,-69252,8757],#[-633811552000,768592000,1440480800,5881040,-765160,-818455,-7872,1252,-123,0],#[-4369939200,13242240,9931680,-10032,-15048,-5643,0,20,0,0],#[1533312000,-227673600,19747200,679360,-561440,38940,-512,1472,-344,21],#[-774400,-7040,-1760,-16,-8,-1,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,1,0,0]]
private def row32 : Array (Array ℤ) := #[#[-212167448064000,-358460467200,-958396665600,-1461208320,-2904232320,862844400,-737984,-2200176,1307340,5673807],#[-40694675779207577600,-22192259487974400,-233501511143112960,-75568887111168,-1492890914304768,-239585244939744,1618416245568,7194913890768,13242472976220,6743569889663],#[-341145303580703913984,-540445879149023232,-1650301336303716096,4461908395900032,-25899772597066368,2944595537779896,-3190141187408,180562111395120,13791925414449,79933961181087],#[-78922351294617600,-78510235668480,-762694834809600,781452169344,2311196469120,663268808664,-729267392,-1750906416,3106624941,18005088483],#[-40463657205441536000,-37943525881113600,-207790143527788800,282414440005632,-2040774921005568,853895163715968,-1093578656832,6366158043408,-11609354493228,6310582899955],#[-304967667370950144000,-121013628417792000,-1768065412782240000,-356723123454720,-7617359806024320,1368015540685200,1272292502720,-12617956907280,2072750819220,8995661501481],#[-24747655680000,-90047232000,62245497600,-170438400,188622720,-45595440,-86080,142896,-69084,7749],#[-3694131936000,1841136000,8395754400,24269520,3921720,-4770315,13424,-12744,411,0],#[-24609657600,39726720,55931040,49104,-5544,-31779,-80,-120,0,0],#[-3449952000,-184694400,-871200,583440,-452760,11385,-448,688,-151,9],#[-5420800,-7040,-12320,-112,-56,-7,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0],#[0,-871200,0,2640,-1980,0,-2,3,0,0],#[0,-871200,0,2640,-1980,0,-2,3,0,0],#[0,0,0,0,0,0,0,0,1,0]]
private def row33 : Array (Array ℤ) := #[#[-275646564864000,-2599465651200,-2458812153600,-3530545920,-7450945920,1108760400,-1577024,-4253616,4809780,14392647],#[-1108750615153561600,-3482041850496000,-28653496110792960,4988964617472,-230699805164928,-57315231115824,209881837120,945431713392,1614123070380,805537738861],#[-19013656160651378688,-57996047778729984,-434259884639572992,80922843961344,-6521257482195456,215438044453632,3386152297472,45759078486576,279176094288,20118346428141],#[-500668103525990400,906987145236480,-17136870294297600,699681540096,51929909982720,4221876992256,-1400801024,-39340840896,5470933104,394253411103],#[-539577577944064000,-2749957036569600,-14534175964281600,25424848475136,-107629436918784,39835050154944,-68773976640,404393242896,-749589958284,420416420579],#[-16234149275232768000,-72180816149376000,-461338825460832000,520965293333760,-1925799979847040,181852597832400,-150425806400,-2830193544240,788872860180,2360600402607],#[-404702369280000,-2378166912000,906459206400,-3603283200,3358903680,-492330960,-1819840,3471984,-745956,69741],#[-10350622656000,-2904000000,19316246400,173389920,2410320,-3802590,90464,45156,1011,0],#[-41629420800,160997760,81544320,-201168,-182952,-24057,80,90,0,0],#[156397824000,-919987200,271814400,1710720,-1298880,11880,-1024,1344,-288,17],#[2323200,-7040,3520,-16,-8,-1,0,0,0,0],#[1760,0,3,0,0,0,0,0,0,0],#[0,-83635200,0,0,0,0,64,144,108,27],#[1760,0,3,0,0,0,0,0,0,0],#[1760,0,3,0,0,0,0,0,0,0],#[2299968000,-10454400,3920400,15840,-11880,0,-8,9,0,0],#[2299968000,-10454400,3920400,15840,-11880,0,-8,9,0,0],#[0,0,0,0,0,0,0,0,0,1]]
private def denTable : Array (Array ℤ) := #[#[6208336849,305045,60887819520,1,10981620,184041,167625094923,24833347396,1,1,1,1,1,1,1,1,1,1],#[285955995264940,6322667715,184770630,38553771832290,6322667715,8476928460,3860405936076690,3860405936076690,124305071141669418,1,1,1,1,1,1,1,1,1],#[157919198385063115,297165382605,69473756880,308430174658320,1188661530420,99603909405,4263818356396704105,68221093702347265680,549179804303895488724,1,1,1,1,1,1,1,1,1],#[54344663411863825,60154935750,11426604750,11706610880250,30077467875,38309195925,4401917736360969825,11738447296962586200,62366370488762220480600,3335100026137017138,138962501089042380750,1,1,1,1,1,1,1],#[1579191983850631150,5943307652100,86842196100,1156613154968700,32688192086550,996039094050,127914550691901123150,341105468511736328400,1812293354202855112789200,411884853227921616543,1144124592299782268175,1,1,1,1,1,1,1],#[74065420,348270,1178760,9455160,348270,403260,111098130,55549065,77768691,77768691,55549065,111098130,1,1,1,1,1,1],#[789595991925315575,825459396125,192982658000,285583495054000,3301837584500,55335505225,2368787975775946725,37900607612415147600,5101270182200629206369600,20339992751996129212,40679985503992258424000,2542499093999516151500,1,1,1,1,1,1],#[3158383967701262300,7429134565125,1736843922000,7710754366458000,7429134565125,1992078188100,53148495812484916668825,141729322166626444450200,753007888671286299363912600,1098359608607790977448,137294951075973872181000,17161868884496734022625,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[8295327040,1625260,392920,3151720,1625260,15055040,8295327040,129614485,25922897,25922897,129614485,8295327040,8295327040,8295327040,8295327040,1,1,1],#[583583663806,1161306315,585353355840,122138349164694720,1161306315,155698686,141810830304858,189081107073144,1004587921879614072,1004587921879614072,1674313203132690120,160734067500738251520,10147352746258728,160734067500738251520,160734067500738251520,1,1,1],#[583583663806,1161306315,585353355840,162851132219592960,1161306315,155698686,47270276768286,756324428292576,1339450562506152096,1339450562506152096,13394505625061520960,53578022500246083840,10147352746258728,53578022500246083840,60275275312776844320,1,1,1],#[789595991925315575,7429134565125,868421961000,3855377183229000,950929224336000,498019547025,191871826037851684725,511658202767604492600,10873760125217130676735200,549179804303895488724,2196719217215581954896000,2196719217215581954896000,2196719217215581954896000,2196719217215581954896000,2196719217215581954896000,1,1,1],#[789595991925315575,81720480216375,1736843922000,23132263099374000,29716538260500,498019547025,191871826037851684725,1023316405535208985200,103300721189562741428984400,1647539412911686466172,823769706455843233086000,3295078825823372932344000,3295078825823372932344000,3295078825823372932344000,3295078825823372932344000,1,1,1],#[47494495754906200,18619384875,15235473000,67638196197000,18619384875,189721732200,2564702770764934800,1282351385382467400,229375474654747326305400,2752780973954363352,344097621744295419000,2752780973954363352000,2752780973954363352000,2752780973954363352000,3096878595698658771000,1,1,1],#[157919198385063115,297165382605,69473756880,308430174658320,594330765210,99603909405,38374365207570336945,204663281107041797040,8699008100173704541388160,549179804303895488724,43934384344311639097920,43934384344311639097920,8237697064558432330860,43934384344311639097920,74139273581025890977740,1,1,1],#[37032710,696540,884070,2363790,696540,604890,5332710240,55549065,33329439,33329439,55549065,1173196252800,111098130,1173196252800,1173196252800,111098130,1,1],#[789595991925315575,29716538260500,4776320785500,21204574507759500,7429134565125,498019547025,191871826037851684725,1534974608302813477800,116892921346084154774903400,4942618238735059398516,67961000782607066729595000,1913781782038214999105395200000,68647475537986936090500,1913781782038214999105395200000,1913781782038214999105395200000,68647475537986936090500,1,1],#[27227447997424675,7429134565125,1194080196375,182798056101375,81720480216375,498019547025,39697619180245176150,105860317813987136400,1687307605637140967079600,1022610670083115737624,4686965571214280464110000,197977425728091206804006400000,591788582224025311125,197977425728091206804006400000,197977425728091206804006400000,591788582224025311125,1,1],#[37032710,696540,884070,2363790,696540,604890,5332710240,55549065,33329439,33329439,55549065,1173196252800,111098130,1173196252800,1173196252800,5332710240,111098130,1],#[789595991925315575,29716538260500,4776320785500,21204574507759500,7429134565125,498019547025,191871826037851684725,1534974608302813477800,116892921346084154774903400,4942618238735059398516,67961000782607066729595000,1913781782038214999105395200000,68647475537986936090500,1913781782038214999105395200000,1913781782038214999105395200000,3295078825823372932344000,68647475537986936090500,1],#[27227447997424675,7429134565125,1194080196375,182798056101375,81720480216375,498019547025,39697619180245176150,105860317813987136400,1687307605637140967079600,1022610670083115737624,4686965571214280464110000,197977425728091206804006400000,591788582224025311125,197977425728091206804006400000,197977425728091206804006400000,151497877049350479648000,591788582224025311125,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1625260,1178760,3151720,1625260,2890567680,1,129614485,77768691,77768691,129614485,1,1,1,1,8295327040,8295327040,8295327040],#[583583663806,1161306315,585353355840,122138349164694720,1161306315,155698686,141810830304858,189081107073144,1004587921879614072,1004587921879614072,1674313203132690120,141445979400649661337600,10147352746258728,141445979400649661337600,141445979400649661337600,160734067500738251520,160734067500738251520,160734067500738251520],#[583583663806,1161306315,292676677920,183207523747042080,1161306315,155698686,141810830304858,378162214146288,6027527531277684432,6027527531277684432,10045879218796140720,106084484550487246003200,10147352746258728,106084484550487246003200,106084484550487246003200,53578022500246083840,53578022500246083840,60275275312776844320],#[789595991925315575,7429134565125,868421961000,34698394649061000,950929224336000,498019547025,21319091781983520525,170552734255868164200,109835960860779097744800,14827854716205178195548,1,1,1,1,1,2196719217215581954896000,2196719217215581954896000,2196719217215581954896000],#[789595991925315575,81720480216375,1736843922000,69396789298122000,29716538260500,498019547025,63957275345950561575,1023316405535208985200,164753941291168646617200,4942618238735059398516,45307333855071377819730000,1,1,1,1,3295078825823372932344000,3295078825823372932344000,3295078825823372932344000],#[1579191983850631150,7429134565125,868421961000,3855377183229000,7429134565125,996039094050,42638183563967041050,170552734255868164200,27458990215194774436200,9885236477470118797032,22653666927535688909865000,956890891019107499552697600000,956890891019107499552697600000,956890891019107499552697600000,956890891019107499552697600000,1098359608607790977448000,1098359608607790977448000,1235654559683764849629000],#[27227447997424675,2476378188375,144736993500,7385780044500,4952756376750,166006515675,81682343992274025,1306917503876384400,420827436248195776800,56811703893506429868,3124643714142853642740000,5499372936891422411222400000,263017147655122360500,5499372936891422411222400000,5499372936891422411222400000,4208274362481957768000,4208274362481957768000,7101462986688303733500]]
private def denI (n:Fin 34) (i:Fin 18) : ℤ :=
  (denTable.getD n.val #[]).getD i.val 0
private def coeffTable : Array (Array (Array ℤ)) := #[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33]
private def coeffI (n:Fin 34) (i:Fin 18) (k:Fin 10) : ℤ :=
  ((coeffTable.getD n.val #[]).getD i.val #[]).getD k.val 0 * (denI n i)
private def pivotT : Fin 34 → Fin 18 := ![7,8,8,10,10,11,11,11,13,13,13,14,14,14,14,14,14,14,15,15,15,16,16,16,17,17,17,17,17,17,17,17,17,17]
private def pivotK : Fin 34 → Fin 10 := ![9,8,9,8,9,5,8,9,5,8,9,3,4,5,6,7,8,9,5,8,9,5,8,9,0,1,2,3,4,5,6,7,8,9]
private def owner : Fin 13 → Fin 13 → Fin 18 := ![![0,0,0,0,0,0,0,6,12,13,11,0,0],![0,0,1,0,0,0,1,6,0,0,0,0,0],![0,1,1,3,2,0,1,7,0,0,0,0,0],![0,0,3,3,3,0,0,8,0,0,9,15,16],![0,0,2,3,2,4,2,0,0,0,9,0,0],![0,0,0,0,4,0,4,0,0,0,10,0,0],![0,1,1,0,2,4,1,0,0,0,0,0,0],![6,6,7,8,0,0,0,6,12,0,0,0,17],![12,0,0,0,0,0,0,12,12,13,0,0,0],![13,0,0,0,0,0,0,0,13,13,14,0,0],![11,0,0,9,9,10,0,0,0,14,9,15,0],![0,0,0,15,0,0,0,0,0,0,15,15,16],![0,0,0,16,0,0,0,17,0,0,0,16,16]]
open MvPolynomial
private def powX : Fin 10 → ℕ := ![0,1,0,2,1,0,3,2,1,0]
private def powY : Fin 10 → ℕ := ![0,0,1,0,1,2,0,1,2,3]
private def expn (k:Fin 10) : Fin 2 →₀ ℕ := Finsupp.single 0 (powX k)+Finsupp.single 1 (powY k)
private def poly (c:Fin 10 → ℝ) : MvPolynomial (Fin 2) ℝ := ∑ k, monomial (expn k) (c k)
private def cubic (n:Fin 34) (i:Fin 18) := poly (fun k => (coeffI n i k:ℝ))
private theorem degreePoly (c:Fin 10→ℝ) : (poly c).totalDegree≤3 := by
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_monomial_le _ _).trans
  change Finsupp.degree (expn k) ≤ 3
  simp only [expn,map_add,Finsupp.degree_single]
  exact (by decide +kernel : ∀ i:Fin 10,powX i+powY i≤3) k
private theorem injExp : Function.Injective expn := by
  have H : ∀ i j:Fin 10,powX i=powX j → powY i=powY j → i=j := by decide +kernel
  intro i j h
  apply H
  · simpa [expn] using DFunLike.congr_fun h 0
  · simpa [expn] using DFunLike.congr_fun h 1
private theorem coeffPoly (c:Fin 10→ℝ) (k:Fin 10) : coeff (expn k) (poly c)=c k := by
  simp [poly,coeff_sum,coeff_monomial,injExp.eq_iff]

private def jet {R:Type*} [CommRing R] (d:Fin 3) (c:Fin 10→R) (x y:R) : R :=
  match d with
  | 0 => c 0+x*(c 1+x*(c 3+x*c 6+y*c 7)+y*(c 4+y*c 8))+y*(c 2+y*(c 5+y*c 9))
  | 1 => c 1+2*x*c 3+y*c 4+3*x^2*c 6+2*x*y*c 7+y^2*c 8
  | 2 => c 2+x*c 4+2*y*c 5+x^2*c 7+2*x*y*c 8+3*y^2*c 9
private def probe (d:Fin 3) (p:MvPolynomial (Fin 2) ℝ) :=
  match d with
  | 0 => p
  | 1 => pderiv 0 p
  | 2 => pderiv 1 p
private theorem evalJet (c:Fin 10→ℝ) (p:P) (d:Fin 3) :
    ev (probe d (poly c)) p=jet d c (p 0) (p 1) := by
  have M (k:Fin 10) : monomial (expn k) (c k)=C (c k)*X 0^powX k*X 1^powY k := by
    rw [expn,monomial_add_single,C_mul_X_pow_eq_monomial]
  fin_cases d <;>
    simp [ev,probe,poly,M,Fin.sum_univ_succ,powX,powY,jet,Derivation.leibniz,Derivation.leibniz_pow] <;> ring

private theorem castJet (d:Fin 3) (c:Fin 10→ℤ) (x y:ℤ) :
    ((jet d c x y:ℤ):ℝ)=jet d (fun k => (c k:ℝ)) (x:ℝ) (y:ℝ) := by
  fin_cases d <;> simp [jet]
private def shift {R:Type*} [CommRing R] (u v t:R) := u+t*(v-u)
private def along {R:Type*} [CommRing R] (d:Fin 3) (c:Fin 10→R) (x y X Y t:R) :=
  jet d c (shift x X t) (shift y Y t)
private theorem castAlong (d:Fin 3) (c:Fin 10→ℤ) (x y X Y t:ℤ) :
    ((along d c x y X Y t:ℤ):ℝ)=along d (fun k => (c k:ℝ)) (x:ℝ) (y:ℝ) (X:ℝ) (Y:ℝ) (t:ℝ) := by
  simp only [along,castJet,shift,Int.cast_add,Int.cast_mul,Int.cast_sub]

set_option maxHeartbeats 4000000 in
private theorem four_samples (d:Fin 3) (c:Fin 10→ℝ) (x y X Y t:ℝ) :
    let f := along d c x y X Y
    6*f t= -(t-1)*(t-2)*(t-3)*f 0+3*t*(t-2)*(t-3)*f 1-
      3*t*(t-1)*(t-3)*f 2+t*(t-1)*(t-2)*f 3 := by
  fin_cases d <;> simp [along,shift,jet] <;> ring
private def samples (n:Fin 34) (i:Fin 18) : Prop :=
  ∀ a b:Fin 3, let v := ids i a; let w := ids i b
    i ≠ owner v w → ∀ r:Fin 4,∀ d:Fin 3,
    along d (coeffI n i) (vx v) (vy v) (vx w) (vy w) (r.val:ℤ) =
    along d (coeffI n (owner v w)) (vx v) (vy v) (vx w) (vy w) (r.val:ℤ)
private instance (n:Fin 34) (i:Fin 18) : Decidable (samples n i) := by unfold samples; infer_instance

set_option maxHeartbeats 3000000 in
private theorem certified (n:Fin 34) (i:Fin 18) : samples n i := by
  fin_cases n
  · exact (by decide +kernel : ∀ j:Fin 18,samples 0 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 1 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 2 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 3 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 4 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 5 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 6 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 7 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 8 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 9 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 10 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 11 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 12 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 13 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 14 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 15 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 16 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 17 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 18 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 19 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 20 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 21 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 22 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 23 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 24 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 25 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 26 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 27 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 28 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 29 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 30 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 31 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 32 j) i
  · exact (by decide +kernel : ∀ j:Fin 18,samples 33 j) i

private theorem match_line (n:Fin 34) (i j:Fin 18) (a b a' b':Fin 3)
    (ha:t i a=t j a') (hb:t i b=t j b') (d:Fin 3) (z:ℝ) :
    let v := ids i a; let w := ids i b
    along d (fun k => (coeffI n i k:ℝ)) (vx v) (vy v) (vx w) (vy w) z =
    along d (fun k => (coeffI n j k:ℝ)) (vx v) (vy v) (vx w) (vy w) z := by
  dsimp only
  have coll (i:Fin 18) (a b:Fin 3) (r:Fin 4) :
      let v := ids i a; let w := ids i b
      along d (coeffI n i) (vx v) (vy v) (vx w) (vy w) (r.val:ℤ) =
      along d (coeffI n (owner v w)) (vx v) (vy v) (vx w) (vy w) (r.val:ℤ) := by
    dsimp only
    by_cases h:i=owner (ids i a) (ids i b)
    · rw [← h]
    · exact certified n i a b h r d
  let v := ids i a; let w := ids i b
  let f (i:Fin 18) := along d (fun k => (coeffI n i k:ℝ)) (vx v) (vy v) (vx w) (vy w)
  have he (r:Fin 4) : f i r.val=f j r.val := by
    have H := coll j a' b' r
    simp only [← injVertex ha,← injVertex hb] at H
    have Hr := congrArg (Int.cast (R:=ℝ)) ((coll i a b r).trans H.symm)
    simpa only [castAlong,Int.cast_natCast] using Hr
  have hi := four_samples d (fun k => (coeffI n i k:ℝ)) (vx v) (vy v) (vx w) (vy w) z
  have hj := four_samples d (fun k => (coeffI n j k:ℝ)) (vx v) (vy v) (vx w) (vy w) z
  change 6*f i z= -(z-1)*(z-2)*(z-3)*f i 0+3*z*(z-2)*(z-3)*f i 1-3*z*(z-1)*(z-3)*f i 2+z*(z-1)*(z-2)*f i 3 at hi
  change 6*f j z= -(z-1)*(z-2)*(z-3)*f j 0+3*z*(z-2)*(z-3)*f j 1-3*z*(z-1)*(z-3)*f j 2+z*(z-1)*(z-2)*f j 3 at hj
  have h0 : f i 0=f j 0 := by simpa using he 0
  have h1 : f i 1=f j 1 := by simpa using he 1
  have h2 : f i 2=f j 2 := he 2
  have h3 : f i 3=f j 3 := he 3
  rw [h0,h1,h2,h3] at hi
  change f i z=f j z
  linarith only [hi,hj]

private theorem match_segment (n:Fin 34) (i j:Fin 18) (a b a' b':Fin 3)
    (ha:t i a=t j a') (hb:t i b=t j b') {p:P} (hp:p∈segment ℝ (t i a) (t i b)) (d:Fin 3) :
    ev (probe d (cubic n i)) p=ev (probe d (cubic n j)) p := by
  obtain ⟨s,u,_,_,hs,hp⟩ := hp
  have ex := congrArg (fun q:P => q 0) hp
  have ey := congrArg (fun q:P => q 1) hp
  have X : p 0=shift (vx (ids i a):ℝ) (vx (ids i b):ℝ) u := by
    change s*(vx _:ℝ)+u*(vx _:ℝ)=p 0 at ex
    unfold shift
    linear_combination -ex+(vx (ids i a):ℝ)*hs
  have Y : p 1=shift (vy (ids i a):ℝ) (vy (ids i b):ℝ) u := by
    change s*(vy _:ℝ)+u*(vy _:ℝ)=p 1 at ey
    unfold shift
    linear_combination -ey+(vy (ids i a):ℝ)*hs
  simpa only [cubic,evalJet,X,Y,along] using (match_line n i j a b a' b' ha hb d u)

private theorem isSpline (n:Fin 34) : cubic n∈splineSet t := by
  refine ⟨fun i => degreePoly _,?_⟩
  intro i j p hp
  by_cases hij:i=j
  · subst j; exact ⟨rfl,fun _ => rfl⟩
  have match_all (d:Fin 3) : ev (probe d (cubic n i)) p=ev (probe d (cubic n j)) p := by
    rcases meets i j hij with h | ⟨a,b,he,h⟩ | ⟨a,b,a',b',_,ha,hb,h⟩
    · rw [h] at hp; exact hp.elim
    · rw [h,Set.mem_singleton_iff] at hp
      subst p
      exact match_segment n i j a a b b he he (left_mem_segment ..) d
    · exact match_segment n i j a b a' b' ha hb (h ▸ hp) d
  exact ⟨match_all 0,fun k => by fin_cases k; exact match_all 1; exact match_all 2⟩

private theorem pivots : ∀ n k:Fin 34,
    (n=k → coeffI n (pivotT k) (pivotK k)≠0) ∧ (n≠k → coeffI n (pivotT k) (pivotK k)=0) := by decide +kernel
private abbrev S := Submodule.span ℝ (splineSet t)
private def B (n:Fin 34) : S := ⟨cubic n,Submodule.subset_span (isSpline n)⟩
private theorem independentB : LinearIndependent ℝ B := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have E := congrArg (fun s:S => coeff (expn (pivotK k)) (s.val (pivotT k))) hc
  change coeff (expn (pivotK k)) (((∑ i,c i • B i):S).val (pivotT k))=coeff _ 0 at E
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,coeff_sum,coeff_smul,
    B,cubic,coeffPoly,coeff_zero,smul_eq_mul] at E
  have W (j:Fin 34) (h:j≠k) : c j*(coeffI j (pivotT k) (pivotK k):ℝ)=0 := by
    rw [(pivots j k).2 h]; simp
  rw [Finset.sum_eq_single k (fun j _ h => W j h) (by simp)] at E
  exact (mul_eq_zero.mp E).resolve_right (by exact_mod_cast (pivots k k).1 rfl)
end SplineCounterexample
open SplineCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72189.main) := by
  intro h
  have ht : IsTriangulation t := ⟨aff_ind,meets,by
    change Nonempty (dom t ≃ₜ Metric.closedBall (0:P) 1)
    rw [domain_eq]
    exact disk⟩
  have he := h 18 t ht
  rw [cardB,cardI,noSing,Set.ncard_empty] at he
  change Module.finrank ℝ S=33 at he
  letI : Module.Finite ℝ S := Module.finite_of_finrank_pos (by omega)
  have hl := independentB.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hl
  omega

end
