import OMAStatements.S_mo_282226

open OMA.S_mo_282226
open scoped Manifold ContDiff BigOperators
open Set TopologicalSpace

namespace OMA.P_mo_282226

universe u v

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def P (i : Fin 3) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

noncomputable def L (i : Fin 4) : E →L[ℝ] ℝ :=
  ![P 0, P 1, P 2, -(P 0 + P 1 + P 2)] i

lemma Lsum (x : E) : L 0 x + L 1 x + L 2 x + L 3 x = 0 := by
  change x.ofLp 0 + x.ofLp 1 + x.ofLp 2 + -(x.ofLp 0 + x.ofLp 1 + x.ofLp 2) = 0
  ring

noncomputable def base : Opens E where
  carrier := {x | ∃ i : Fin 4, 0 < L i x}
  is_open' := by
    rw [show {x | ∃ i : Fin 4, 0 < L i x} = (⋃ i : Fin 4, {x | 0 < L i x}) by ext; simp]
    exact isOpen_iUnion fun i => isOpen_lt continuous_const (L i).continuous

abbrev M := ULift.{u} ↥base

def val (x : M.{u}) : E := x.down.val

instance : Nonempty M.{u} := by
  refine ⟨⟨⟨WithLp.toLp 2 ![1,1,1], 0, ?_⟩⟩⟩
  norm_num [L, P]

lemma emb : Topology.IsOpenEmbedding (val : M.{u} → E) :=
  base.isOpen.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding

noncomputable instance : ChartedSpace E M.{u} := emb.singletonChartedSpace
instance : IsManifold (modelWithCornersSelf ℝ E) ∞ M.{u} := emb.isManifold_singleton
instance : SecondCountableTopology M.{u} := Homeomorph.ulift.secondCountableTopology

def U (i : Fin 4) : Set M := {x | 0 < L i (val x)}

def flat (s : Finset (Fin 4)) : Set E := {x | ∀ i ∈ s, 0 < L i x}

lemma conv (s : Finset (Fin 4)) : Convex ℝ (flat s) := by
  have hh : flat s = ⋂ i ∈ s, {x | 0 < L i x} := by ext; simp [flat]
  rw [hh]
  exact convex_iInter₂ fun i _ => convex_halfSpace_gt (L i).toLinearMap.isLinear 0

noncomputable def homeo (s : Finset (Fin 4)) (hs : s.Nonempty) :
    {x : M // ∀ i ∈ s, x ∈ U i} ≃ₜ flat s where
  toFun x := ⟨val x.val, x.property⟩
  invFun x := ⟨⟨⟨x.val, by
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, x.property i hi⟩⟩⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (emb.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

noncomputable def cover : GoodCover M (Fin 4) where
  U := U
  isOpen_U i := isOpen_lt continuous_const ((L i).continuous.comp emb.continuous)
  covers x := x.down.property
  contractible_intersection s hs h := by
    obtain ⟨x, hx⟩ := h
    letI := (conv s).contractibleSpace ⟨val x, hx⟩
    exact (homeo s hs).contractibleSpace

noncomputable def g (i : Fin 4) (x : E) : ℝ := expNegInvGlue (L i x)
noncomputable def den (x : E) : ℝ := ∑ i : Fin 4, g i x
noncomputable def w (i : Fin 4) (x : M) : ℝ := g i (val x) / den (val x)

lemma denpos (x : M) : 0 < den (val x) := by
  obtain ⟨i, hi⟩ := x.down.property
  exact lt_of_lt_of_le (expNegInvGlue.pos_of_pos hi)
    (Finset.single_le_sum (f := fun j => g j (val x))
      (fun j _ => expNegInvGlue.nonneg _) (Finset.mem_univ i))

lemma wsum (x : M) : ∑ i : Fin 4, w i x = 1 := by
  simp only [w, ← Finset.sum_div]
  exact div_self (denpos x).ne'

lemma wzero (x : M) (i : Fin 4) (h : L i (val x) ≤ 0) : w i x = 0 := by
  simp [w, g, expNegInvGlue.zero_of_nonpos h]

def c (i j k : Fin 4) : ℤ :=
  if (i,j,k) ∈ ([(0,1,2),(1,2,0),(2,0,1)] : List (Fin 4 × Fin 4 × Fin 4)) then 1
  else if (i,j,k) ∈ ([(0,2,1),(2,1,0),(1,0,2)] : List (Fin 4 × Fin 4 × Fin 4)) then -1
  else 0

lemma cid : ∀ l i j k : Fin 4,
    l = i ∨ l = j ∨ l = k ∨ i = j ∨ i = k ∨ j = k →
      c l j k - c l i k + c l i j = c i j k := by decide +kernel

lemma exhaust : ∀ l i j k : Fin 4,
    ¬ (l = i ∨ l = j ∨ l = k ∨ i = j ∨ i = k ∨ j = k) →
    ∀ t : Fin 4, t = l ∨ t = i ∨ t = j ∨ t = k := by decide +kernel

lemma product_id (x : M) (i j k l : Fin 4)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    w l x * ((c l j k : ℝ) - c l i k + c l i j) = w l x * c i j k := by
  by_cases h : l = i ∨ l = j ∨ l = k ∨ i = j ∨ i = k ∨ j = k
  · have hh := cid l i j k h
    exact congrArg (w l x * ·) (by exact_mod_cast hh)
  · have hl : L l (val x) ≤ 0 := by
      by_contra! hn
      have allpos (t : Fin 4) : 0 < L t (val x) := by
        rcases exhaust l i j k h t with rfl | rfl | rfl | rfl
        exacts [hn, hi, hj, hk]
      linarith [Lsum (val x), allpos 0, allpos 1, allpos 2, allpos 3]
    rw [wzero x l hl]
    simp

noncomputable def angle (i j : Fin 4) (x : M) : ℝ :=
  (2 * Real.pi) * ∑ l : Fin 4, w l x * (c l i j : ℝ)

lemma delta (x : M) (i j k : Fin 4)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    angle j k x - angle i k x + angle i j x = (2 * Real.pi) * c i j k := by
  simp only [angle, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← mul_sub, ← mul_add]
  congr 1
  rw [← mul_one (c i j k : ℝ), ← wsum x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [product_id x i j k l hi hj hk]
  ring

lemma smooth (i j : Fin 4) : ContMDiff (modelWithCornersSelf ℝ E)
    (modelWithCornersSelf ℝ ℝ) ∞ (angle i j) := by
  have hg (l : Fin 4) : ContMDiff (modelWithCornersSelf ℝ E)
      (modelWithCornersSelf ℝ ℝ) ∞ (fun x : M => g l (val x)) :=
    (expNegInvGlue.contDiff.comp (L l).contDiff).contMDiff.comp (contMDiff_isOpenEmbedding emb)
  have hd : ContMDiff (modelWithCornersSelf ℝ E)
      (modelWithCornersSelf ℝ ℝ) ∞ (fun x : M => den (val x)) := by
    simp only [den, Fin.sum_univ_four]
    exact (((hg 0).add (hg 1)).add (hg 2)).add (hg 3)
  have hw (l : Fin 4) : ContMDiff (modelWithCornersSelf ℝ E)
      (modelWithCornersSelf ℝ ℝ) ∞ (w l) :=
    (hg l).div₀ hd (fun x => (denpos x).ne')
  change ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞
    (fun x : M => (2 * Real.pi) * ∑ l : Fin 4, w l x * (c l i j : ℝ))
  simp only [Fin.sum_univ_four]
  have h (l : Fin 4) : ContMDiff (modelWithCornersSelf ℝ E)
      (modelWithCornersSelf ℝ ℝ) ∞ (fun x : M => w l x * (c l i j : ℝ)) :=
    (hw l).mul contMDiff_const
  exact contMDiff_const.mul ((((h 0).add (h 1)).add (h 2)).add (h 3))

lemma LC_eq (a : PairCochain U) (ha : ∀ i j, IsLocallyConstant (a i j))
    (i j : Fin 4) (x y : ↥(U i ∩ U j)) : a i j x = a i j y := by
  have hmem (z : ↥(U i ∩ U j)) : ∀ t ∈ ({i,j} : Finset (Fin 4)), z.val ∈ U t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [z.property.1, z.property.2]
  letI : ContractibleSpace {z : M // ∀ t ∈ ({i,j} : Finset (Fin 4)), z ∈ U t} :=
    cover.contractible_intersection {i,j} (by simp) ⟨x.val, hmem x⟩
  let e : ↥(U i ∩ U j) ≃ₜ {z : M // ∀ t ∈ ({i,j} : Finset (Fin 4)), z ∈ U t} :=
    { toFun := fun z => ⟨z.val, hmem z⟩
      invFun := fun z => ⟨z.val, z.property i (by simp), z.property j (by simp)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  letI := e.contractibleSpace
  exact (ha i j).apply_eq_of_preconnectedSpace x y

noncomputable def point (v : Fin 3 → ℝ) (h : ∃ i : Fin 4, 0 < L i (WithLp.toLp 2 v)) :
    M := ⟨⟨WithLp.toLp 2 v, h⟩⟩

noncomputable def coverL : GoodCover M.{u} (ULift.{v} (Fin 4)) where
  U i := U i.down
  isOpen_U i := cover.isOpen_U i.down
  covers x := by
    obtain ⟨i, hi⟩ := cover.covers x
    exact ⟨⟨i⟩, hi⟩
  contractible_intersection s hs h := by
    classical
    let t := s.image ULift.down
    have ht : t.Nonempty := hs.image _
    have iffmem (x : M.{u}) : (∀ i ∈ s, x ∈ U i.down) ↔ ∀ i ∈ t, x ∈ U i := by
      constructor
      · intro hx i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact hx j hj
      · intro hx i hi
        exact hx i.down (Finset.mem_image_of_mem _ hi)
    obtain ⟨x,hx⟩ := h
    letI : ContractibleSpace {x : M.{u} // ∀ i ∈ t, x ∈ U i} := cover.contractible_intersection t ht ⟨x, (iffmem x).mp hx⟩
    let e : {x : M.{u} // ∀ i ∈ s, x ∈ U i.down} ≃ₜ {x : M.{u} // ∀ i ∈ t, x ∈ U i} :=
      { toFun := fun x => ⟨x.val, (iffmem _).mp x.property⟩
        invFun := fun x => ⟨x.val, (iffmem _).mpr x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.contractibleSpace

end OMA.P_mo_282226

open OMA.P_mo_282226

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282226.main) := by
  intro H
  obtain ⟨a', ha', he'⟩ := H (n := 3) (M := M) (ι := ULift (Fin 4)) coverL
    (fun i j => angle i.down j.down)
    (fun i j => (smooth i.down j.down).contMDiffOn)
    (fun i j k x => ⟨c i.down j.down k.down,
      delta x.val i.down j.down k.down x.property.1.1 x.property.1.2 x.property.2⟩)
  let a : PairCochain U := fun i j => a' (ULift.up i) (ULift.up j)
  have ha : ∀ i j, IsLocallyConstant (a i j) := fun i j => ha' (ULift.up i) (ULift.up j)
  have he (i j k : Fin 4) (x : ↥((U i ∩ U j) ∩ U k)) :
      connectingCocycle (fun i j x => angle i j x) i j k x -
        bottTuEulerCocycle (fun i j x => angle i j x) i j k x = cechCoboundary a i j k x :=
    he' (ULift.up i) (ULift.up j) (ULift.up k) x
  have face (i j k : Fin 4) (x : ↥((U i ∩ U j) ∩ U k)) :
      (2 * Real.pi - 1) * (c i j k : ℝ) =
        a j k ⟨x.val, x.property.1.2, x.property.2⟩ -
        a i k ⟨x.val, x.property.1.1, x.property.2⟩ + a i j ⟨x.val, x.property.1⟩ := by
    have h := he i j k x
    simp only [connectingCocycle, bottTuEulerCocycle, cechCoboundary] at h
    rw [delta x.val i j k x.property.1.1 x.property.1.2 x.property.2] at h
    have hp : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hp] at h ⊢
    linarith
  let p : ↥((U 0 ∩ U 1) ∩ U 2) := by
    refine ⟨point ![1,1,1] ⟨0, by norm_num [L, P]⟩, ?_⟩
    change (0 < (1 : ℝ) ∧ 0 < (1 : ℝ)) ∧ 0 < (1 : ℝ)
    norm_num
  let q : ↥((U 0 ∩ U 1) ∩ U 3) := by
    refine ⟨point ![1,1,-3] ⟨0, by norm_num [L, P]⟩, ?_⟩
    change (0 < (1 : ℝ) ∧ 0 < (1 : ℝ)) ∧ 0 < -((1 : ℝ) + 1 + (-3))
    norm_num
  let r : ↥((U 0 ∩ U 2) ∩ U 3) := by
    refine ⟨point ![1,-3,1] ⟨0, by norm_num [L, P]⟩, ?_⟩
    change (0 < (1 : ℝ) ∧ 0 < (1 : ℝ)) ∧ 0 < -((1 : ℝ) + (-3) + 1)
    norm_num
  let s : ↥((U 1 ∩ U 2) ∩ U 3) := by
    refine ⟨point ![-3,1,1] ⟨1, by norm_num [L, P]⟩, ?_⟩
    change (0 < (1 : ℝ) ∧ 0 < (1 : ℝ)) ∧ 0 < -((-3 : ℝ) + 1 + 1)
    norm_num
  have hp := face 0 1 2 p
  have hq := face 0 1 3 q
  have hr := face 0 2 3 r
  have hs := face 1 2 3 s
  rw [show c 0 1 2 = 1 by decide] at hp
  rw [show c 0 1 3 = 0 by decide] at hq
  rw [show c 0 2 3 = 0 by decide] at hr
  rw [show c 1 2 3 = 0 by decide] at hs
  norm_num at hp hq hr hs
  rw [LC_eq a ha 0 1 ⟨q.val,q.property.1⟩ ⟨p.val,p.property.1⟩] at hq
  rw [LC_eq a ha 0 2 ⟨r.val,r.property.1⟩ ⟨p.val,p.property.1.1,p.property.2⟩] at hr
  rw [LC_eq a ha 1 2 ⟨s.val,s.property.1⟩ ⟨p.val,p.property.1.2,p.property.2⟩] at hs
  rw [LC_eq a ha 0 3 ⟨r.val,r.property.1.1,r.property.2⟩ ⟨q.val,q.property.1.1,q.property.2⟩] at hr
  rw [LC_eq a ha 1 3 ⟨s.val,s.property.1.1,s.property.2⟩ ⟨q.val,q.property.1.2,q.property.2⟩] at hs
  rw [LC_eq a ha 2 3 ⟨s.val,s.property.1.2,s.property.2⟩ ⟨r.val,r.property.1.2,r.property.2⟩] at hs
  linarith only [hp, hq, hr, hs, Real.pi_gt_three]
