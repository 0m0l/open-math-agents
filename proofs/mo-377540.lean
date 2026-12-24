import OMAStatements.S_mo_377540

-- Problem: mo-377540
-- Credit: @apullin
open OMA.S_mo_377540 Topology Filter Real
open Set hiding prod
open scoped ContDiff
noncomputable section
namespace Annulus

lemma bounds {x : Pair} (ha : x.1 ∈ seg) (hb : x.2 ∈ seg) :
    0 ≤ prod x ∧ prod x ≤ x.1 ∧ prod x ≤ x.2 :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_of_le_one_right ha.1 hb.2,
   mul_le_of_le_one_left hb.1 ha.2⟩

lemma invLog {s : ℝ} (h : s ∈ Ico (0:ℝ) 1) :
    ContinuousAt (fun r => (log r)⁻¹) s := by
  rcases h.1.eq_or_lt with he|hp
  · subst s
    apply continuousWithinAt_compl_self.mp
    simp only [ContinuousWithinAt, log_zero, inv_zero]
    exact tendsto_inv_atBot_zero.comp tendsto_log_nhdsNE_zero
  exact (continuousAt_log hp.ne').inv₀ (log_neg hp h.2).ne

lemma cCore {s : ℝ} (h : s ∈ Ico (0:ℝ) 1) : ContinuousAt core s :=
  (continuousAt_const.mul (invLog h)).rexp

lemma coreIn {s : ℝ} (h : s ∈ inside) : core s ∈ inside :=
  ⟨exp_pos _, exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg (by positivity) (inv_lt_zero.mpr (log_neg h.1 h.2)))⟩

lemma invol {s : ℝ} (hp : 0 < s) : core (core s) = s := by
  unfold core
  rw [log_exp, mul_inv_rev, inv_inv]
  rw [show π ^ 2 * (log s * (π ^ 2)⁻¹) = log s by field_simp, exp_log hp]

lemma seamEq {s : ℝ} (h : s ∈ inside) : seam s = core s := by
  have ht := div_pos (neg_pos.mpr (log_neg h.1 h.2)) (sq_pos_of_pos pi_pos)
  unfold seam expNegInvGlue core
  rw [if_neg ht.not_ge, inv_div, div_neg, neg_neg, div_eq_mul_inv]

lemma coreRange {s : ℝ} (h : s ∈ Ico (0:ℝ) 1) :
    0 < core s ∧ core s ≤ 1 ∧ seam (core s) = s := by
  rcases h.1.eq_or_lt with he|hp
  · subst s
    simp [core, seam]
  have hu := coreIn ⟨hp, h.2⟩
  exact ⟨hu.1,hu.2.le, (seamEq hu).trans (invol hp)⟩

lemma seamRange {r : ℝ} (hp : 0 < r) (hl : r ≤ 1) :
    seam r ∈ Ico (0:ℝ) 1 ∧ core (seam r) = r := by
  rcases hl.eq_or_lt with he|ht
  · subst r
    simp [seam, core]
  rw [seamEq ⟨hp,ht⟩]
  have hu := coreIn ⟨hp,ht⟩
  exact ⟨⟨hu.1.le,hu.2⟩,invol hp⟩


lemma recZ (x : Pair) : (recordPt x).2 = prod x * (log x.1 / log (prod x)) := by
  simp only [recordPt, entropy, prod, div_eq_mul_inv]
  ring

lemma recFar : MapsTo recordPt far farPart := by
  intro x hx
  obtain ⟨ha,hb,hl⟩ := hx
  obtain ⟨hn,ha',_⟩ := bounds ha hb
  refine ⟨⟨ha,hb,?_,?_,?_⟩,hl⟩
  · rw [recZ, div_eq_mul_inv]
    exact mul_nonneg hn (mul_nonneg_of_nonpos_of_nonpos (log_nonpos ha.1 ha.2)
      (inv_nonpos.mpr (log_nonpos hn hl.le)))
  · change (recordPt x).2 ≤ prod x
    rw [recZ]
    rcases hn.eq_or_lt with he|hp
    · rw [← he, zero_mul]
    exact mul_le_of_le_one_right hn ((div_le_one_of_neg (log_neg hp hl)).mpr
      (log_le_log hp ha'))
  · change (recordPt x).2 * entropy (prod x) = prod x * (x.2 * entropy x.1)
    rcases hn.eq_or_lt with he|hp
    · simp [entropy, ← he]
    have ht := (log_neg hp hl).ne
    change x.2 * entropy x.1 * (log (prod x))⁻¹ * (prod x * log (prod x)) = _
    field_simp

lemma recRecover {p : Space} (h : p ∈ farPart) : recordPt p.1 = p := by
  obtain ⟨⟨ha,hb,hz,hu,he⟩,hl⟩ := h
  refine Prod.ext rfl ?_
  rcases (hz.trans hu).eq_or_lt with hq|hp
  · rw [recZ, ← hq, zero_mul]
    exact le_antisymm hz (hu.trans hq.ge)
  change p.1.2 * entropy p.1.1 * (log (prod p.1))⁻¹ = _
  apply (mul_inv_eq_iff_eq_mul₀ (log_neg hp hl).ne).mpr
  apply mul_left_cancel₀ hp.ne'
  rw [← he]
  unfold entropy
  ring


lemma thinProd (y : Pair) : prod (thinInv y).1 = core y.1 := by
  simp only [prod, thinInv, ← exp_add]
  rw [show y.2 * log (core y.1) + (1-y.2) * log (core y.1) = log (core y.1) by ring,
    exp_log (show 0 < core y.1 from exp_pos _)]

lemma thinNear : MapsTo thinInv near nearPart := by
  intro y hy
  obtain ⟨hp,hl,_⟩ := coreRange hy.1
  have ht := hy.2
  have hn := log_nonpos hp.le hl
  refine ⟨⟨⟨(exp_pos _).le, exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos ht.1 hn)⟩,
    ⟨(exp_pos _).le, exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hn)⟩,
    mul_nonneg hp.le ht.1, ?_, ?_⟩, (thinProd y).symm ▸ hp⟩
  · rw [thinProd]
    exact mul_le_of_le_one_right hp.le ht.2
  · rw [thinProd]
    have he : log (thinInv y).1.1 = y.2 * log (core y.1) := log_exp _
    have hq : (thinInv y).1.1 * (thinInv y).1.2 = core y.1 := thinProd y
    unfold entropy
    rw [he, ← mul_assoc (thinInv y).1.2, mul_comm (thinInv y).1.2, hq]
    change core y.1 * y.2 * _ = _
    ring

lemma thinMap : MapsTo thinChart nearPart near := by
  rintro p ⟨⟨ha,hb,hz,hu,_⟩,hp⟩
  exact ⟨(seamRange hp ((bounds ha hb).2.1.trans ha.2)).1,
    div_nonneg hz hp.le, (div_le_one hp).mpr hu⟩

lemma thinRecover {p : Space} (h : p ∈ nearPart) : thinInv (thinChart p) = p := by
  obtain ⟨⟨ha,hb,hz,hu,he⟩,hp⟩ := h
  obtain ⟨_,h1,h2⟩ := bounds ha hb
  have ha' := hp.trans_le h1
  have hb' := hp.trans_le h2
  have hc := (seamRange hp (h1.trans ha.2)).2
  have ht : p.2 / prod p.1 * log (prod p.1) = log p.1.1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
    apply mul_left_cancel₀ hp.ne'
    calc
      _ = p.2 * entropy (prod p.1) := by unfold entropy; ring
      _ = _ := he
      _ = _ := by unfold entropy prod; ring
  have hs : (1 - p.2 / prod p.1) * log (prod p.1) = log p.1.2 := by
    rw [sub_mul, one_mul, ht, prod, log_mul ha'.ne' hb'.ne']
    ring
  simp only [thinInv, thinChart, hc, ht, hs, exp_log ha', exp_log hb',
    mul_div_cancel₀ _ hp.ne']

lemma thinRight {y : Pair} (hy : y ∈ near) : thinChart (thinInv y) = y := by
  obtain ⟨hp,_,hs⟩ := coreRange hy.1
  unfold thinChart
  rw [thinProd, hs]
  exact Prod.ext rfl (mul_div_cancel_left₀ _ hp.ne')


lemma prodCont : Continuous prod := continuous_fst.mul continuous_snd

lemma farCoord : Coordinates farPart far Prod.fst recordPt := by
  refine ⟨continuous_fst.continuousOn, fun p h => ⟨h.1.1,h.1.2.1,h.2⟩,
    ?_,recFar, fun p h => recRecover h,fun _ _ => rfl⟩
  intro x hx
  have hc := invLog (s := prod x) ⟨(bounds hx.1 hx.2.1).1,hx.2.2⟩
  have ht : Continuous entropy := continuous_mul_log
  exact (continuousAt_id.prodMk ((continuous_snd.mul
    (ht.comp continuous_fst)).continuousAt.mul
      (hc.comp prodCont.continuousAt))).continuousWithinAt

lemma nearCoord : Coordinates nearPart near thinChart thinInv := by
  refine ⟨?_,thinMap,?_,thinNear, fun _ h => thinRecover h,fun _ h => thinRight h⟩
  · intro p hp
    have hq := (prodCont.comp (continuous_fst (Y := ℝ))).continuousAt (x := p)
    have hs := (expNegInvGlue.contDiff (n := 1)).continuous
    exact ((hs.continuousAt.comp (((hq.log hp.2.ne').neg).div_const (π^2))).prodMk
      (continuousAt_snd.div hq hp.2.ne')).continuousWithinAt
  · intro y hy
    have hc := (cCore hy.1).comp (continuousAt_fst (p := y))
    have hl := hc.log (coreRange hy.1).1.ne'
    exact (((continuousAt_snd.mul hl).rexp.prodMk
      ((continuousAt_const.sub continuousAt_snd).mul hl).rexp).prodMk
        (hc.mul continuousAt_snd)).continuousWithinAt


lemma changeF {x : Pair} (hx : x ∈ far) (hp : 0 < prod x) :
    thinChart (recordPt x) = forward x ∧ backward (forward x) = x ∧
      ContDiffAt ℝ ∞ forward x := by
  have hq : prod x ∈ inside := ⟨hp,hx.2.2⟩
  have ha := hp.trans_le (bounds hx.1 hx.2.1).2.1
  have hl := (log_neg hp hx.2.2).ne
  have ht : thinChart (recordPt x) = forward x := by
    change (seam (prod x), (recordPt x).2 / prod x) = _
    rw [recZ,seamEq hq,mul_div_cancel_left₀ _ hp.ne']
    rfl
  refine ⟨ht,?_,?_⟩
  · rw [← ht]
    exact congrArg Prod.fst (thinRecover (p := recordPt x) ⟨(recFar hx).1,hp⟩)
  · have hc : ContDiffAt ℝ ∞ prod x := contDiffAt_fst.mul contDiffAt_snd
    have hs := hc.log hp.ne'
    exact ((contDiffAt_const.mul (hs.inv hl)).exp).prodMk
      ((contDiffAt_fst.log ha.ne').div hs hl)

lemma changeB {y : Pair} (hy : y ∈ near) (hp : 0 < y.1) :
    (thinInv y).1 = backward y ∧ forward (backward y) = y ∧
      ContDiffAt ℝ ∞ backward y := by
  refine ⟨rfl,?_,?_⟩
  · have h := thinNear hy
    have hf : thinInv y ∈ farPart := ⟨h.1, by
      rw [thinProd]; exact (coreIn ⟨hp,hy.1.2⟩).2⟩
    change forward (thinInv y).1 = y
    rw [← (changeF (farCoord.2.1 hf) h.2).1,recRecover hf,thinRight hy]
  · have hc : ContDiffAt ℝ ∞ (fun z : Pair => core z.1) y :=
      (contDiffAt_const.mul ((contDiffAt_fst.log hp.ne').inv (log_neg hp hy.1.2).ne)).exp
    have hl := hc.log (coreRange hy.1).1.ne'
    exact (contDiffAt_snd.mul hl).exp.prodMk
      ((contDiffAt_const.sub contDiffAt_snd).mul hl).exp


lemma cover : K = farPart ∪ nearPart := by
  ext p
  exact ⟨fun h => (lt_or_ge (prod p.1) 1).elim (fun e => Or.inl ⟨h,e⟩)
    (fun e => Or.inr ⟨h,zero_lt_one.trans_le e⟩), fun h => h.elim And.left And.left⟩

lemma compactK : IsCompact K := by
  have hs : IsCompact seg := isCompact_Icc
  apply ((hs.prod hs).prod hs).of_isClosed_subset
  · have ha : Continuous (fun p : Space => p.1.1) := continuous_fst.fst
    have hb : Continuous (fun p : Space => p.1.2) := continuous_fst.snd
    have hq : Continuous (fun p : Space => prod p.1) := prodCont.comp continuous_fst
    have he : Continuous entropy := continuous_mul_log
    exact (isClosed_Icc.preimage ha).inter ((isClosed_Icc.preimage hb).inter
      ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd hq).inter (isClosed_eq
      (continuous_snd.mul (he.comp hq)) (hq.mul (hb.mul (he.comp ha)))))))
  · rintro p ⟨ha,hb,hz,hu,_⟩
    exact ⟨⟨ha,hb⟩,hz,hu.trans ((bounds ha hb).2.1.trans ha.2)⟩

lemma subFar : interiorSquare ⊆ far := by
  rintro x ⟨ha,hb⟩
  exact ⟨Ioo_subset_Icc_self ha,Ioo_subset_Icc_self hb,
    ((bounds (x := x) (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)).2.1.trans_lt ha.2)⟩

lemma subNear : interiorSquare ⊆ near := fun _ h =>
  ⟨⟨h.1.1.le,h.1.2⟩,Ioo_subset_Icc_self h.2⟩

lemma imageNear : thinInv '' interiorSquare ⊆ recordPt '' interiorSquare := by
  rintro _ ⟨y,hy,rfl⟩
  have hc := coreIn hy.1
  have hl := log_neg hc.1 hc.2
  have hi : (thinInv y).1 ∈ interiorSquare :=
    ⟨⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hy.2.1 hl)⟩,
      ⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hy.2.2) hl)⟩⟩
  exact ⟨_,hi,recRecover ⟨(thinNear (subNear hy)).1,(subFar hi).2.2⟩⟩

lemma graphClosure : closure (recordPt '' interiorSquare) = K := by
  have hd : closure interiorSquare = seg ×ˢ seg := by
    rw [interiorSquare,closure_prod_eq,inside,closure_Ioo zero_ne_one]
  apply Subset.antisymm
  · apply closure_minimal _ compactK.isClosed
    rintro _ ⟨x,hx,rfl⟩
    exact (recFar (subFar hx)).1
  · intro p hp
    rw [cover] at hp
    rcases hp with hf|hn
    · have h := farCoord.2.1 hf
      have hc := (farCoord.2.2.1 _ h).mono subFar
      exact recRecover hf ▸ hc.mem_closure_image (by rw [hd]; exact ⟨h.1,h.2.1⟩)
    · have h := thinMap hn
      have hc := (nearCoord.2.2.1 _ h).mono subNear
      apply closure_mono imageNear
      exact thinRecover hn ▸ hc.mem_closure_image (by rw [hd]; exact ⟨⟨h.1.1,h.1.2.le⟩,h.2⟩)


lemma outside {p : Space} (hp : p ∈ K) :
    p ∉ recordPt '' interiorSquare ↔ p.1 ∉ interiorSquare := by
  constructor
  · exact fun h hi => h ⟨_,hi,recRecover ⟨hp,(subFar hi).2.2⟩⟩
  · rintro h ⟨x,hx,rfl⟩
    exact h hx

lemma boundary : K \ (recordPt '' interiorSquare) = edges := by
  ext ⟨⟨a,b⟩,z⟩
  constructor
  · rintro ⟨hk,hout⟩
    have hn := (outside hk).mp hout
    obtain ⟨ha,hb,hz,hu,he⟩ := hk
    change a ∈ seg at ha
    change b ∈ seg at hb
    change z ≤ a*b at hu
    change 0 ≤ z at hz
    change z * entropy (a*b) = a*b * (b * entropy a) at he
    change ¬ (a ∈ inside ∧ b ∈ inside) at hn
    rcases ha.1.eq_or_lt with h|h
    · subst a
      simp at hu
      exact ⟨b,hb,Or.inl (by rw [le_antisymm hu hz])⟩
    rcases hb.1.eq_or_lt with k|k
    · subst b
      simp at hu
      exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (by rw [le_antisymm hu hz]))))⟩
    rcases ha.2.eq_or_lt with e|e
    · subst a
      simp at hu
      rcases hb.2.eq_or_lt with f|f
      · subst b
        exact ⟨z,⟨hz,hu⟩,by simp⟩
      · simp only [one_mul,entropy,log_one,mul_zero] at he
        have ez : z = 0 := (mul_eq_zero.mp he).resolve_right
          (mul_ne_zero k.ne' (log_neg k f).ne)
        exact ⟨b,hb,by simp [ez]⟩
    rcases hb.2.eq_or_lt with f|f
    · subst b
      simp only [mul_one,one_mul] at he
      have ez := mul_right_cancel₀ (show entropy a ≠ 0 from mul_ne_zero h.ne'
        (log_neg h e).ne) he
      exact ⟨a,ha,by simp [ez]⟩
    exact (hn ⟨⟨h,e⟩,k,f⟩).elim
  · rintro ⟨t,ht,h⟩
    have hm : ∀ p : Space, p ∈ K → p.1 ∉ interiorSquare →
        p ∈ K \ (recordPt '' interiorSquare) :=
      fun _ hk hn => ⟨hk,(outside hk).mpr hn⟩
    rcases h with h|h|h|h|h <;> rw [h] <;> apply hm <;>
      simp [K, prod, entropy, interiorSquare, inside, seg, ht.1,ht.2]

lemma neither : ¬InjOn Prod.fst K ∧ ¬InjOn thinChart K := by
  constructor
  · intro h
    have e := h (x₁ := ((1,1),0)) (by simp [K,seg,prod,entropy])
      (x₂ := ((1,1),1)) (by simp [K,seg,prod,entropy]) rfl
    simp at e
  · intro h
    have e := h (x₁ := ((0,0),0)) (by simp [K,seg,prod,entropy])
      (x₂ := ((0,1),0)) (by simp [K,seg,prod,entropy]) (by simp [thinChart,prod])
    simp at e


lemma params (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let x := (exp (-u),exp (-v))
    x ∈ interiorSquare ∧ recordPt x = (x,exp (-(u+v))*(u/(u+v))) ∧
      thinChart (recordPt x) = (exp (-π^2/(u+v)),u/(u+v)) := by
  let x := (exp (-u),exp (-v))
  have hi : x ∈ interiorSquare :=
    ⟨⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hu)⟩,
     ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hv)⟩⟩
  have hq : prod x = exp (-(u+v)) := by simp [x,prod,neg_add,exp_add,mul_comm]
  have ht : log x.1 / log (prod x) = u/(u+v) := by
    rw [hq,log_exp]
    simp only [x, log_exp,neg_div_neg_eq]
  refine ⟨hi,Prod.ext rfl ?_,?_⟩
  · change (recordPt x).2 = _
    rw [recZ,ht,hq]
  · rw [(changeF (subFar hi) (hq.symm ▸ exp_pos _)).1, forward,ht,hq,core,log_exp]
    simp only [div_eq_mul_inv,inv_neg,mul_neg,neg_mul]


lemma squareModel : ∃ m : ModelWithCorners ℝ Pair Box, ∀ x : Box, m x = x.val := by
  let c := projIcc (0:ℝ) 1 zero_le_one
  let g : Pair → Box := fun x => ⟨(c x.1,c x.2),(c x.1).property,(c x.2).property⟩
  have hg : ∀ x ∈ seg ×ˢ seg, (g x).val = x := by
    intro x hx
    simp only [g,c,projIcc_of_mem zero_le_one hx.1,projIcc_of_mem zero_le_one hx.2]
  let e : PartialEquiv Box Pair := {
    toFun := Subtype.val
    invFun := g
    source := univ
    target := seg ×ˢ seg
    map_source' := fun x _ => x.property
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun x _ => Subtype.ext (hg _ x.property)
    right_inv' := fun _ h => hg _ h }
  have hc : Continuous c := continuous_projIcc
  have hg' : Continuous g := by
    exact (((hc.comp continuous_fst).subtype_val).prodMk
      ((hc.comp continuous_snd).subtype_val)).subtype_mk _
  have hi : (interior (seg ×ˢ seg)).Nonempty := by
    rw [interior_prod_eq,seg,interior_Icc]
    exact (nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr zero_lt_one)
  exact ⟨ModelWithCorners.ofConvexRange e rfl ((convex_Icc _ _).prod (convex_Icc _ _))
    continuous_subtype_val hg' hi, fun _ => rfl⟩


lemma makePatch {D : Set Space} {U : Set Pair} {f : Space → Pair} {g : Pair → Space}
    (h : Coordinates D U f g) (hd : D ⊆ K) (hu : U ⊆ seg ×ˢ seg)
    (od : IsOpen ((Subtype.val : ↥K → Space) ⁻¹' D))
    (ou : IsOpen ((Subtype.val : Box → Pair) ⁻¹' U)) :
    ∃ e : Patch, expressed e D U f g := by
  classical
  obtain ⟨hf,mf,hg,mg,lf,lg⟩ := h
  let a : Box := ⟨(0,0),by simp [seg]⟩
  let b : ↥K := ⟨((0,0),0),by simp [K,seg,prod,entropy]⟩
  let F : ↥K → Box := fun z => if hz : z.val ∈ D then ⟨f z.val,hu (mf hz)⟩ else a
  let G : Box → ↥K := fun x => if hx : x.val ∈ U then ⟨g x.val,hd (mg hx)⟩ else b
  have ef (z : ↥K) (hz : z.val ∈ D) : (F z).val = f z.val := by simp [F,hz]
  have eg (x : Box) (hx : x.val ∈ U) : (G x).val = g x.val := by simp [G,hx]
  have fs (z : ↥K) (hz : z.val ∈ D) : (F z).val ∈ U := by rw [ef z hz]; exact mf hz
  have gs (x : Box) (hx : x.val ∈ U) : (G x).val ∈ D := by rw [eg x hx]; exact mg hx
  let e : PartialEquiv ↥K Box := {
    toFun := F
    invFun := G
    source := Subtype.val ⁻¹' D
    target := Subtype.val ⁻¹' U
    map_source' := fs
    map_target' := gs
    left_inv' := fun z hz => Subtype.ext (by
      change (G (F z)).val = _
      rw [eg _ (fs _ hz),ef _ hz,lf hz])
    right_inv' := fun x hx => Subtype.ext (by
      change (F (G x)).val = _
      rw [ef _ (gs _ hx),eg _ hx,lg hx]) }
  have cf : ContinuousOn F e.source := IsInducing.subtypeVal.continuousOn_iff.mpr
    ((hf.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).congr ef)
  have cg : ContinuousOn G e.target := IsInducing.subtypeVal.continuousOn_iff.mpr
    ((hg.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).congr eg)
  exact ⟨⟨⟨e,cf,cg⟩,od,ou⟩,rfl,rfl,ef,eg⟩


lemma farPatch : ∃ e : Patch, expressed e farPart far Prod.fst recordPt := by
  apply makePatch farCoord (fun _ h => h.1) (fun _ h => ⟨h.1,h.2.1⟩)
  · have he : (Subtype.val : ↥K → Space) ⁻¹' farPart =
        {z : ↥K | prod z.val.1 < 1} := by
      ext z
      exact ⟨fun h => h.2,fun h => ⟨z.property,h⟩⟩
    rw [he]
    exact isOpen_lt (prodCont.comp continuous_subtype_val.fst) continuous_const
  · have he : (Subtype.val : Box → Pair) ⁻¹' far =
        {x : Box | prod x.val < 1} := by
      ext x
      exact ⟨fun h => h.2.2,fun h => ⟨x.property.1,x.property.2,h⟩⟩
    rw [he]
    exact isOpen_lt (prodCont.comp continuous_subtype_val) continuous_const

lemma nearPatch : ∃ e : Patch, expressed e nearPart near thinChart thinInv := by
  apply makePatch nearCoord (fun _ h => h.1) (fun _ h => ⟨⟨h.1.1,h.1.2.le⟩,h.2⟩)
  · have he : (Subtype.val : ↥K → Space) ⁻¹' nearPart =
        {z : ↥K | 0 < prod z.val.1} := by
      ext z
      exact ⟨fun h => h.2,fun h => ⟨z.property,h⟩⟩
    rw [he]
    exact isOpen_lt continuous_const (prodCont.comp continuous_subtype_val.fst)
  · have he : (Subtype.val : Box → Pair) ⁻¹' near =
        {x : Box | x.val.1 < 1} := by
      ext x
      exact ⟨fun h => h.1.2,fun h => ⟨⟨x.property.1.1,h⟩,x.property.2⟩⟩
    rw [he]
    exact isOpen_lt continuous_subtype_val.fst continuous_const


def agrees (A B : Patch) : Prop :=
  ∃ F : Pair → Pair, ∀ x ∈ A.target, A.symm x ∈ B.source →
    (B (A.symm x)).val = F x.val ∧ ContDiffAt ℝ ∞ F x.val

lemma same (A : Patch) : agrees A A :=
  ⟨id,fun x hx _ => ⟨congrArg Subtype.val (A.right_inv hx),contDiffAt_id⟩⟩

lemma mixed {A B : Patch} (ha : expressed A farPart far Prod.fst recordPt)
    (hb : expressed B nearPart near thinChart thinInv) : agrees A B ∧ agrees B A := by
  constructor
  · refine ⟨forward,?_⟩
    intro x hx hy
    have he := ha.2.2.2 x hx
    have hf : x.val ∈ far := by rw [ha.2.1] at hx; exact hx
    have hn : (A.symm x).val ∈ nearPart := by rw [hb.1] at hy; exact hy
    rw [he] at hn
    have h := changeF hf hn.2
    rw [hb.2.2.1 _ hy, he]
    exact ⟨h.1,h.2.2⟩
  · refine ⟨backward,?_⟩
    intro y hy hx
    have he := hb.2.2.2 y hy
    have hn : y.val ∈ near := by rw [hb.2.1] at hy; exact hy
    have hf : (B.symm y).val ∈ farPart := by rw [ha.1] at hx; exact hx
    rw [he] at hf
    have hl := hf.2
    rw [thinProd] at hl
    have hp : 0 < y.val.1 := by
      rcases hn.1.1.eq_or_lt with e|e
      · simp [← e,core] at hl
      exact e
    rw [ha.2.2.1 _ hx,he]
    exact ⟨rfl,(changeB hn hp).2.2⟩

lemma buildSmooth (m : ModelWithCorners ℝ Pair Box) (hm : ∀ x : Box, m x = x.val)
    [ChartedSpace Box ↥K] (h : ∀ A B : Patch, A ∈ atlas Box ↥K →
      B ∈ atlas Box ↥K → agrees A B) : IsManifold m ∞ ↥K := by
  apply isManifold_of_contDiffOn
  intro A B ha hb
  obtain ⟨F,hF⟩ := h A B ha hb
  refine ContDiffOn.congr (f := F) ?_ ?_
  · rintro _ ⟨hx,x,rfl⟩
    change m.symm (m x) ∈ A.target ∩ A.symm ⁻¹' B.source at hx
    rw [m.left_inv] at hx
    rw [hm]
    exact (hF x hx.1 hx.2).2.contDiffWithinAt
  · rintro _ ⟨hx,x,rfl⟩
    change m.symm (m x) ∈ A.target ∩ A.symm ⁻¹' B.source at hx
    rw [m.left_inv] at hx
    change m (B (A.symm (m.symm (m x)))) = F (m x)
    rw [m.left_inv,hm,hm]
    exact (hF x hx.1 hx.2).1


lemma smooth : smoothPentagon := by
  classical
  obtain ⟨m,hm⟩ := squareModel
  obtain ⟨A,ha⟩ := farPatch
  obtain ⟨B,hb⟩ := nearPatch
  have hc (z : ↥K) : z ∈ A.source ∨ z ∈ B.source := by
    rw [ha.1,hb.1]
    exact (Set.ext_iff.mp cover z.val).mp z.property
  let c : ChartedSpace Box ↥K := {
    atlas := {A,B}
    chartAt := fun z => if z ∈ A.source then A else B
    mem_chart_source := fun z => by
      split
      · assumption
      · exact (hc z).resolve_left (by assumption)
    chart_mem_atlas := fun z => by split <;> simp }
  refine ⟨m,hm,c,?_,A,B,rfl,ha,hb⟩
  letI := c
  apply buildSmooth m hm
  intro e e' he he'
  change e ∈ ({A,B} : Set Patch) at he
  change e' ∈ ({A,B} : Set Patch) at he'
  simp only [mem_insert_iff,mem_singleton_iff] at he he'
  rcases he with rfl|rfl <;> rcases he' with rfl|rfl
  · exact same _
  · exact (mixed ha hb).1
  · exact (mixed ha hb).2
  · exact same _


end Annulus

open Annulus
theorem OMA.solution : type_of% @OMA.S_mo_377540.main := by
  exact ⟨params, graphClosure, compactK, boundary, neither.1, neither.2, cover,
    farCoord, nearCoord, fun _ => changeF, fun _ => changeB, smooth⟩

end
