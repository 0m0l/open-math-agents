import OMAStatements.S_mo_463360
import Mathlib

open Set Metric Function
open scoped Topology
open OMA.S_mo_463360

namespace OMA.Aux463360

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

abbrev Fac (A : Type*) := Finset (Finset A)
def shape (S : Fac A) : Set (A → ℝ) :=
  {x | x ∈ stdSimplex ℝ A ∧ ∃ F ∈ S, ∀ i, x i ≠ 0 → i ∈ F}
abbrev BallS := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
def valid (S : Fac A) : Prop := (∀ F ∈ S, F.card = 4) ∧
  (∀ i, ∃ F ∈ S, i ∈ F) ∧ Nonempty (shape S ≃ₜ BallS)

def old (F : Finset A) : Finset (Option A) := F.map Embedding.some
def cone (F : Finset A) : Finset (Option A) := insert none (old F)
def star (S : Fac A) (F : Finset A) : Fac (Option A) :=
  ((S.erase F).image old) ∪ (F.image (fun i => cone (F.erase i)))

@[simp] theorem inOld (a : A) (F : Finset A) : some a ∈ old F ↔ a ∈ F := by simp [old,Finset.mem_map]
@[simp] theorem noneOld (F : Finset A) : none ∉ old F := by simp [old,Finset.mem_map]
@[simp] theorem inCone (a : A) (F : Finset A) : some a ∈ cone F ↔ a ∈ F := by simp [cone]
@[simp] theorem noneCone (F : Finset A) : none ∈ cone F := by simp [cone]

theorem oldInj : Function.Injective (old (A := A)) := by
  intro u v h
  ext i
  simpa using Finset.ext_iff.mp h (some i)
theorem coneInj : Function.Injective (cone (A := A)) := by
  intro u v h
  ext i
  simpa using Finset.ext_iff.mp h (some i)

theorem old_ne_cone (F G : Finset A) : old F ≠ cone G := fun h => noneOld F (h ▸ noneCone G)
theorem starCases {S : Fac A} {F : Finset A} {G : Finset (Option A)} :
    G ∈ star S F ↔ (∃ H ∈ S, H ≠ F ∧ old H = G) ∨ (∃ i ∈ F, cone (F.erase i) = G) := by
  simp only [star,Finset.mem_union,Finset.mem_image,Finset.mem_erase]
  grind

theorem oldMem {S : Fac A} {F G : Finset A} : old G ∈ star S F ↔ G ∈ S ∧ G ≠ F := by
  rw [starCases]
  constructor
  · rintro (⟨H,hH,hN,he⟩ | ⟨i,hi,he⟩)
    · simpa [oldInj he] using And.intro hH hN
    · exact (old_ne_cone _ _ he.symm).elim
  · exact fun ⟨h,n⟩ => Or.inl ⟨G,h,n,rfl⟩

theorem recoverFace (S : Fac A) {F : Finset A} (hF : F.card = 4) (a : A) :
    (∃ G ∈ star S F, none ∈ G ∧ some a ∈ G) ↔ a ∈ F := by
  constructor
  · rintro ⟨G,h,h0,ha⟩
    rcases starCases.mp h with ⟨H,hH,hN,rfl⟩ | ⟨i,hi,rfl⟩
    · exact (noneOld H h0).elim
    · exact (Finset.mem_erase.mp ((inCone ..).mp ha)).2
  · intro ha
    have hpos : 0 < (F.erase a).card := by rw [Finset.card_erase_of_mem ha,hF]; decide
    obtain ⟨i,hi₀⟩ := Finset.card_pos.mp hpos
    have ⟨hne,hi⟩ := Finset.mem_erase.mp hi₀
    exact ⟨_,starCases.mpr (Or.inr ⟨i,hi,rfl⟩),noneCone _,(inCone ..).mpr (Finset.mem_erase.mpr ⟨hne.symm,ha⟩)⟩

theorem starRecovery {S T : Fac A} {F G : Finset A} (hf : F ∈ S) (hg : G ∈ T)
    (hn : F.card = 4) (hm : G.card = 4) (he : star S F = star T G) : S = T ∧ F = G := by
  have hFG : F = G := by
    ext i
    rw [← recoverFace S hn,he,recoverFace T hm]
  subst G
  refine ⟨?_,rfl⟩
  ext H
  by_cases h : H = F
  · simpa [h,hf,hg]
  · simpa [oldMem,h] using Finset.ext_iff.mp he (old H)

theorem starSize {S : Fac A} {F : Finset A} (hf : F ∈ S) (hn : F.card = 4) :
    (star S F).card = S.card + 3 := by
  classical
  have hd : Disjoint ((S.erase F).image old) (F.image (fun i => cone (F.erase i))) := by
    apply Finset.disjoint_left.mpr
    intro G h1 h2
    obtain ⟨H,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp h2
    exact old_ne_cone _ _ he.symm
  rw [star,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ oldInj,
    Finset.card_image_iff.mpr (fun i hi j hj he => F.erase_injOn hi hj (coneInj he)),
    Finset.card_erase_of_mem hf,hn]
  have := Finset.card_pos.mpr ⟨F,hf⟩
  omega

theorem starPure {S : Fac A} {F : Finset A} (hf : F ∈ S) (hS : ∀ G ∈ S, G.card = 4) :
    ∀ G ∈ star S F, G.card = 4 := by
  intro G hG
  rcases starCases.mp hG with ⟨H,hH,_,rfl⟩ | ⟨i,hi,rfl⟩
  · simp [old,hS H hH]
  · rw [cone,Finset.card_insert_of_notMem (noneOld _),old,Finset.card_map,Finset.card_erase_of_mem hi,hS F hf]

theorem starCovered {S : Fac A} {F : Finset A} (hf : F ∈ S) (hn : F.card = 4)
    (hS : ∀ i, ∃ G ∈ S, i ∈ G) : ∀ u, ∃ G ∈ star S F, u ∈ G := by
  intro u
  cases u with
  | none =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    exact ⟨_,starCases.mpr (Or.inr ⟨i,hi,rfl⟩),noneCone _⟩
  | some i =>
    obtain ⟨G,hG,hi⟩ := hS i
    by_cases h : G = F
    · obtain ⟨H,hh,_,hm⟩ := (recoverFace S hn i).mpr (h ▸ hi)
      exact ⟨H,hh,hm⟩
    · exact ⟨old G,oldMem.mpr ⟨hG,h⟩,(inOld ..).mpr hi⟩


theorem compactShape (S : Fac A) : IsCompact (shape S) := by
  have he : shape S = stdSimplex ℝ A ∩ ⋃ F ∈ S, ⋂ i ∉ F, {x : A → ℝ | x i = 0} := by
    ext x
    simp only [shape,mem_setOf_eq,mem_inter_iff,mem_iUnion,mem_iInter]
    grind
  rw [he]
  exact (isCompact_stdSimplex ℝ A).inter_right (isClosed_biUnion_finset fun F _ =>
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)

theorem missing {F H : Finset A} (hc : F.card = H.card) (hne : H ≠ F) : ∃ i ∈ F, i ∉ H := by
  by_contra! h
  exact hne (Finset.eq_of_subset_of_card_le h hc.ge).symm

noncomputable def joinPt (F : Finset A) (y : Option A → ℝ) (i : A) : ℝ :=
  y (some i) + if i ∈ F then y none / 4 else 0

theorem joinSum (F : Finset A) (h : F.card = 4) (y : Option A → ℝ) :
    ∑ i, joinPt F y i = ∑ i, y i := by
  simp [joinPt,Finset.sum_add_distrib,Finset.sum_ite_mem,Fintype.sum_option,h]
  ring

theorem joinMem {S : Fac A} {F : Finset A} (hf : F ∈ S) (h : F.card = 4) {y : Option A → ℝ}
    (hy : y ∈ shape (star S F)) : joinPt F y ∈ shape S := by
  obtain ⟨hs,G,hG,hv⟩ := hy
  refine ⟨⟨fun i => add_nonneg (hs.1 _) (by split <;> first | positivity | exact div_nonneg (hs.1 _) (by norm_num)),
    (joinSum F h y).trans hs.2⟩,?_⟩
  rcases starCases.mp hG with ⟨H,hH,_,rfl⟩ | ⟨j,hj,rfl⟩
  · have h0 : y none = 0 := by_contra fun hh => noneOld H (hv none hh)
    exact ⟨H,hH,fun i hi => (inOld ..).mp (hv (some i) (by simpa [joinPt,h0] using hi))⟩
  · refine ⟨F,hf,fun i hi => ?_⟩
    by_contra hh
    have h1 : y (some i) ≠ 0 := by simpa [joinPt,hh] using hi
    exact hh (Finset.mem_erase.mp ((inCone ..).mp (hv _ h1))).2

theorem vanish {S : Fac A} {F : Finset A} (hf : F ∈ S) (hS : ∀ G ∈ S, G.card = 4)
    {y : Option A → ℝ} (hy : y ∈ shape (star S F)) : ∃ i ∈ F, y (some i) = 0 := by
  obtain ⟨_,G,hG,hv⟩ := hy
  rcases starCases.mp hG with ⟨H,hH,hN,rfl⟩ | ⟨i,hi,rfl⟩
  · obtain ⟨i,hi,hn⟩ := missing ((hS _ hf).trans (hS _ hH).symm) hN
    exact ⟨i,hi,by_contra fun hh => hn ((inOld ..).mp (hv _ hh))⟩
  · exact ⟨i,hi,by_contra fun hh => Finset.notMem_erase i F ((inCone ..).mp (hv _ hh))⟩

def openPt (F : Finset A) (x : A → ℝ) (t : ℝ) : Option A → ℝ
  | none => 4*t
  | some i => x i - if i ∈ F then t else 0

theorem joinOpen (F : Finset A) (x : A → ℝ) (t : ℝ) : joinPt F (openPt F x t) = x := by
  ext i
  by_cases h : i ∈ F <;> simp [joinPt,openPt,h]

theorem openMem {S : Fac A} {F : Finset A} (hf : F ∈ S) (hS : ∀ G ∈ S, G.card = 4)
    {x : A → ℝ} (hx : x ∈ shape S) {i : A} (hi : i ∈ F) (hmin : ∀ j ∈ F, x i ≤ x j) :
    openPt F x (x i) ∈ shape (star S F) := by
  obtain ⟨hs,H,hH,hv⟩ := hx
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    cases j with
    | none => exact mul_nonneg (by norm_num) (hs.1 _)
    | some j =>
      by_cases hj : j ∈ F
      · simpa [openPt,hj] using sub_nonneg.mpr (hmin j hj)
      · simpa [openPt,hj] using hs.1 j
  · rw [← joinSum F (hS _ hf),joinOpen]
    exact hs.2
  · by_cases he : H = F
    · subst H
      refine ⟨_,starCases.mpr (Or.inr ⟨i,hi,rfl⟩),?_⟩
      rintro (_ | j) hn
      · exact noneCone _
      · apply (inCone ..).mpr
        refine Finset.mem_erase.mpr ⟨fun he => ?_,?_⟩
        · subst j; simp [openPt,hi] at hn
        · by_contra hh
          exact hh (hv _ (by simpa [openPt,hh] using hn))
    · obtain ⟨j,hj,hj'⟩ := missing ((hS _ hf).trans (hS _ hH).symm) he
      have hz : x j = 0 := by_contra fun hn => hj' (hv _ hn)
      have h0 : x i = 0 := le_antisymm ((hmin j hj).trans_eq hz) (hs.1 _)
      refine ⟨old H,oldMem.mpr ⟨hH,he⟩,?_⟩
      rintro (_ | l) hn
      · simp [openPt,h0] at hn
      · exact (inOld ..).mpr (hv _ (by simpa [openPt,h0] using hn))

theorem starHomeo {S : Fac A} {F : Finset A} (hf : F ∈ S) (hS : ∀ G ∈ S, G.card = 4) :
    Nonempty (shape (star S F) ≃ₜ shape S) := by
  let f : shape (star S F) → shape S := fun y => ⟨joinPt F y.val,joinMem hf (hS F hf) y.2⟩
  have hcont : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have ev (j : Option A) : Continuous (fun z : shape (star S F) => z.val j) := (continuous_apply j).comp continuous_subtype_val
    by_cases h : i ∈ F
    · simp only [joinPt,if_pos h]
      exact (ev (some i)).add ((ev none).div_const 4)
    · simp only [joinPt,if_neg h,add_zero]
      exact ev (some i)
  have bij : Bijective f := by
    constructor
    · intro u v hh
      have h (i : A) : joinPt F u.val i = joinPt F v.val i := congrFun (congrArg Subtype.val hh) i
      have le0 (u v : shape (star S F)) (h : ∀ i, joinPt F u.val i = joinPt F v.val i) : v.val none ≤ u.val none := by
        obtain ⟨i,hi,he⟩ := vanish hf hS u.2
        have hi' := h i
        simp [joinPt,hi,he] at hi'
        linarith [v.2.1.1 (some i)]
      have he := le_antisymm (le0 v u fun i => (h i).symm) (le0 u v h)
      apply Subtype.ext
      funext j
      cases j with
      | none => exact he
      | some i => simpa [joinPt,he] using h i
    · intro x
      have hn : F.Nonempty := Finset.card_pos.mp (by rw [hS F hf]; decide)
      obtain ⟨i,hi,hm⟩ := F.exists_min_image x.val hn
      exact ⟨⟨_,openMem hf hS x.2 hi hm⟩,Subtype.ext (joinOpen ..)⟩
  letI : CompactSpace (shape (star S F)) := isCompact_iff_compactSpace.mp (compactShape _)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) hcont⟩

theorem starValid {S : Fac A} {F : Finset A} (hv : valid S) (hf : F ∈ S) : valid (star S F) :=
  ⟨starPure hf hv.1,starCovered hf (hv.1 F hf) hv.2.1,
    ⟨(starHomeo hf hv.1).some.trans hv.2.2.some⟩⟩


abbrev Vtx := Fin 4 × Bool
abbrev V := EuclideanSpace ℝ (Fin 4)
def face (s : Fin 4 → Bool) : Finset Vtx := Finset.univ.image fun i => (i,s i)
def oct : Fac Vtx := Finset.univ.image face

theorem faceMem (i : Fin 4) (b : Bool) (s : Fin 4 → Bool) : (i,b) ∈ face s ↔ s i = b := by
  simp [face]
noncomputable def coord (x : Vtx → ℝ) : V := WithLp.toLp 2 (fun i => x (i,true)-x (i,false))
noncomputable def wt (v : V) (i : Vtx) : ℝ := if i.2 then max (v i.1) 0 else max (-(v i.1)) 0

theorem coordWt (v : V) : coord (wt v) = v := by
  ext i
  change max (v i) 0 - max (-(v i)) 0 = v i
  grind

theorem wtCoord {x : Vtx → ℝ} (hx : x ∈ shape oct) : wt (coord x) = x := by
  obtain ⟨hs,F,hF,hv⟩ := hx
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hF
  ext ⟨i,b⟩
  have hn (b) (hm : s i ≠ b) : x (i,b) = 0 := by_contra fun hh => hm ((faceMem i b s).mp (hv _ hh))
  have h1 := hs.1 (i,true)
  have h2 := hs.1 (i,false)
  cases h : s i <;> cases b <;> simp [wt,coord,hn,h,h1,h2,max_eq_left,max_eq_right] <;> grind

theorem wtScale {r : ℝ} (hr : 0 ≤ r) (v : V) : wt (r • v) = fun i => r*wt v i := by
  funext i
  change (if i.2 then max (r*v i.1) 0 else max (-(r*v i.1)) 0) = _
  cases h : i.2 <;> simp [wt,h,mul_max_of_nonneg _ _ hr]

theorem wtNonneg (v : V) (i : Vtx) : 0 ≤ wt v i := by unfold wt; split <;> exact le_max_right _ _
theorem wtSupport (v : V) : ∃ F ∈ oct, ∀ i, wt v i ≠ 0 → i ∈ F := by
  classical
  let s := fun i : Fin 4 => decide (0 ≤ v i)
  refine ⟨face s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,?_⟩
  rintro ⟨i,b⟩ h
  apply (faceMem ..).mpr
  cases b <;> simp [wt,s] at * <;> grind

noncomputable def mass (v : V) := ∑ i, wt v i
theorem massScale {r : ℝ} (hr : 0 ≤ r) (v : V) : mass (r • v) = r*mass v := by simp [mass,wtScale hr,Finset.mul_sum]
theorem massPos {v : V} (hv : v ≠ 0) : 0 < mass v := by
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => wtNonneg v i))
  intro h
  have hw (i : Vtx) : wt v i = 0 := le_antisymm
    ((Finset.single_le_sum (fun j _ => wtNonneg v j) (Finset.mem_univ i)).trans_eq h.symm) (wtNonneg v i)
  apply hv
  rw [← coordWt v]
  ext i
  change wt v (i,true)-wt v (i,false) = 0
  simp [hw]

theorem octHomeo : Nonempty (shape oct ≃ₜ BallS) := by
  have hm (x : shape oct) : mass (coord x.val) = 1 := by rw [mass,wtCoord x.2]; exact x.2.1.2
  have hn (x : shape oct) : coord x.val ≠ 0 := by
    intro h
    have he := hm x
    simp [h,mass,wt] at he
  let f : shape oct → BallS := fun x => ⟨NormedSpace.normalize (coord x.val),
    by simpa [Metric.mem_sphere,dist_zero_right] using NormedSpace.norm_normalize (hn x)⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    have ev (i : Vtx) := (continuous_apply i (A := fun _ : Vtx => ℝ)).comp
      (continuous_subtype_val (p := fun v => v ∈ shape oct))
    have hc : Continuous (fun x : shape oct => coord x.val) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => (ev (i,true)).sub (ev (i,false)))
    exact (hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hc
  have bij : Bijective f := by
    constructor
    · intro x y h
      have he : NormedSpace.normalize (coord x.val) = NormedSpace.normalize (coord y.val) := congrArg Subtype.val h
      have hnrm : ‖coord x.val‖⁻¹ = ‖coord y.val‖⁻¹ := by
        have hh := congrArg mass he
        simpa [NormedSpace.normalize,massScale (inv_nonneg.mpr (norm_nonneg _)),hm] using hh
      have hh : coord x.val = coord y.val := by
        rw [← NormedSpace.norm_smul_normalize (coord x.val),← NormedSpace.norm_smul_normalize (coord y.val),he,inv_inj.mp hnrm]
      exact Subtype.ext (by rw [← wtCoord x.2,hh,wtCoord y.2])
    · intro v
      have hn' : ‖v.val‖ = 1 := by simpa [Metric.mem_sphere] using v.2
      have hm' := massPos (v := v.val) (norm_ne_zero_iff.mp (hn' ▸ one_ne_zero))
      let u := (mass v.val)⁻¹ • v.val
      have hu : wt u ∈ shape oct := by
        refine ⟨⟨wtNonneg _,?_⟩,wtSupport _⟩
        change mass u = 1
        simp [u,massScale (inv_nonneg.mpr hm'.le),hm'.ne']
      refine ⟨⟨_,hu⟩,Subtype.ext ?_⟩
      change NormedSpace.normalize (coord (wt u)) = v.val
      rw [coordWt,NormedSpace.normalize_smul_of_pos (inv_pos.mpr hm') v.val,NormedSpace.normalize_eq_self_of_norm_eq_one hn']
  letI : CompactSpace (shape oct) := isCompact_iff_compactSpace.mp (compactShape _)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cf⟩

theorem octValid : valid oct := ⟨by decide +kernel,by decide +kernel,octHomeo⟩


theorem shapeMove (e : A ≃ B) (S : Fac A) (x : A → ℝ) (hx : x ∈ shape S) :
    x ∘ e.symm ∈ shape (e.finsetCongr.finsetCongr S) := by
  obtain ⟨hx,F,hF,hv⟩ := hx
  refine ⟨⟨fun j => hx.1 _,(e.symm.sum_comp x).trans hx.2⟩,e.finsetCongr F,?_,?_⟩
  · exact Finset.mem_map.mpr ⟨F,hF,rfl⟩
  · intro j hj
    exact Finset.mem_map.mpr ⟨_,hv _ hj,e.apply_symm_apply j⟩

theorem validMove (e : A ≃ B) (S : Fac A) (hS : valid S) : valid (e.finsetCongr.finsetCongr S) := by
  refine ⟨?_,?_,?_⟩
  · intro G hG
    obtain ⟨F,hF,rfl⟩ := Finset.mem_map.mp hG
    simpa using hS.1 F hF
  · intro j
    obtain ⟨F,hF,hj⟩ := hS.2.1 (e.symm j)
    exact ⟨_,Finset.mem_map.mpr ⟨F,hF,rfl⟩,Finset.mem_map.mpr ⟨_,hj,e.apply_symm_apply j⟩⟩
  · let f : shape S → shape (e.finsetCongr.finsetCongr S) := fun x => ⟨_,shapeMove e S x.val x.2⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (continuous_apply (e.symm i)).comp continuous_subtype_val
    have hb : Bijective f := by
      constructor
      · intro x y he
        exact Subtype.ext (funext fun i => by simpa [f] using congrFun (congrArg Subtype.val he) (e i))
      · intro y
        have hy := shapeMove e.symm _ y.val y.2
        change y.val ∘ e ∈ shape (e.finsetCongr.finsetCongr.symm (e.finsetCongr.finsetCongr S)) at hy
        rw [Equiv.symm_apply_apply] at hy
        exact ⟨⟨_,hy⟩,Subtype.ext (funext fun j => by simp [f])⟩
    letI : CompactSpace (shape S) := isCompact_iff_compactSpace.mp (compactShape _)
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf).symm.trans hS.2.2.some⟩

abbrev Cases (A : Type*) [Fintype A] [DecidableEq A] (N : ℕ) := {S : Fac A // valid S ∧ S.card = N}

theorem transfer (e : A ≃ B) (N : ℕ) : Nat.card (Cases A N) ≤ Nat.card (Cases B N) := by
  let f : Cases A N → Cases B N := fun S => ⟨_,validMove e S.val S.2.1,by simpa using S.2.2⟩
  exact Nat.card_le_card_of_injective f fun x y h => Subtype.ext (e.finsetCongr.finsetCongr.injective (congrArg Subtype.val h))

theorem growth (n N : ℕ) : s 3 n N * N ≤ s 3 (n+1) (N+3) := by
  classical
  let X := Cases (Fin n) N
  let f : (Σ S : X, S.val) → Cases (Option (Fin n)) (N+3) := fun ⟨S,F⟩ =>
    ⟨_,starValid S.2.1 F.2,(starSize F.2 (S.2.1.1 F.val F.2)).trans (by rw [S.2.2])⟩
  have inj : Injective f := by
    rintro ⟨⟨S,hs⟩,⟨F,hf⟩⟩ ⟨⟨T,ht⟩,⟨G,hg⟩⟩ h
    obtain ⟨rfl,rfl⟩ := starRecovery hf hg (hs.1.1 _ hf) (ht.1.1 _ hg) (congrArg Subtype.val h)
    rfl
  letI : Fintype X := Fintype.ofFinite _
  have e : Option (Fin n) ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by simp)
  have hh := (Nat.card_le_card_of_injective f inj).trans (transfer e (N+3))
  change Nat.card X * N ≤ Nat.card (Cases (Fin (n+1)) (N+3))
  apply le_trans _ hh
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp [show ∀ S : X, Fintype.card S.val = N from fun S => (Fintype.card_coe _).trans S.2.2]

theorem countBase : 1 ≤ s 3 8 16 := by
  let e : Vtx ≃ Fin 8 := Fintype.equivFinOfCardEq (by decide +kernel)
  have hv : Nonempty (Cases Vtx 16) := ⟨⟨oct,octValid,by decide +kernel⟩⟩
  exact Nat.succ_le_of_lt ((Nat.card_pos_iff.mpr ⟨hv,inferInstance⟩).trans_le (transfer e 16))

theorem many (m : ℕ) : 3^m * m.factorial ≤ s 3 (m+8) (3*m+16) := by
  induction m with
  | zero => simpa using countBase
  | succ m ih =>
    have h := growth (m+8) (3*m+16)
    rw [pow_succ,Nat.factorial_succ]
    calc
      _ = (3^m*m.factorial)*(3*(m+1)) := by ring
      _ ≤ _ := (Nat.mul_le_mul ih (show 3*(m+1) ≤ 3*m+16 by omega)).trans h
      _ = _ := by congr 1 <;> omega

end OMA.Aux463360

open OMA.Aux463360

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463360.main) := by
  intro H
  obtain ⟨c,hc⟩ := H 3 (by decide)
  let C := |c|+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcC : c ≤ C := by dsimp [C]; linarith [le_abs_self c]
  let r := Real.exp 1 / 3
  have hr : 0 < r := div_pos (Real.exp_pos _) (by norm_num)
  have hr' : r < 1 := (div_lt_one (by norm_num)).mpr Real.exp_one_lt_three
  have hw (m : ℕ) (hm : 1 ≤ m) : 1 ≤ (C*Real.exp 8*9^6)*((m:ℝ)^6*r^m) := by
    let x : ℝ := (m:ℝ)+8
    have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hb := hc (m+8) (3*m+16)
    have h1 : (3:ℝ)^m * (m.factorial:ℝ) ≤ C*(x^m*x^6) := by
      apply (show (3:ℝ)^m*(m.factorial:ℝ) ≤ s 3 (m+8) (3*m+16) by exact_mod_cast many m).trans
      apply hb.trans
      push_cast
      apply mul_le_mul hcC _ (Real.rpow_nonneg (by positivity) _) hC
      rw [← pow_add,← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      linarith
    have h2 := (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp (Real.pow_div_factorial_le_exp (x := x) (by linarith) m)
    have hex : Real.exp x = (Real.exp 1)^m*Real.exp 8 := by simp [x,Real.exp_add,Real.exp_nat_mul]
    rw [hex] at h2
    have h3 : x^6 ≤ ((m:ℝ)*9)^6 := by
      apply pow_le_pow_left₀ (by linarith)
      dsimp [x]; linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
    have h4 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity) (by positivity)) hC)
    have hfac : 0 < (m.factorial:ℝ) := by positivity
    apply (le_of_mul_le_mul_right (a := (3:ℝ)^m * (m.factorial:ℝ)) _ (by positivity))
    dsimp [r]
    rw [div_pow]
    field_simp
    apply le_of_mul_le_mul_right (a := (m.factorial:ℝ)) _ hfac
    convert h4 using 1 <;> ring
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 6 hr.le hr').const_mul (C*Real.exp 8*9^6)
  rw [mul_zero] at ht
  have hh : (1:ℝ) ≤ 0 := ge_of_tendsto ht ((Filter.eventually_ge_atTop 1).mono hw)
  norm_num at hh

