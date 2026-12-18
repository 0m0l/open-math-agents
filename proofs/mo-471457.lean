import OMAStatements.S_mo_471457

open Set Filter Topology OMA.S_mo_471457

namespace OMA.P_mo_471457

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

lemma coords {a x y : ℝ} (hy : y ∈ Ioo a (a+1)) :
    (x, (y : OMA.S_mo_471457.Circle)) ∈ (cylinderChart a).source ∧
    cylinderChart a (x, (y : OMA.S_mo_471457.Circle)) = (x,y) := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  have hh : y ∈ e.source := hy
  exact ⟨⟨mem_univ _, e.map_source hh⟩, Prod.ext rfl (e.left_inv hh)⟩

lemma coord_bounds {a : ℝ} {p : Cylinder} (h : p ∈ (cylinderChart a).source) :
    (cylinderChart a p).2 ∈ Ioo a (a+1) ∧
    ((cylinderChart a p).2 : OMA.S_mo_471457.Circle) = p.2 := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  have hh : p.2 ∈ e.target := h.2
  exact ⟨e.map_target hh, e.right_inv hh⟩

lemma pos_pair {w : ℝ × ℝ} (h : futureVector w) : 0 < w.1 ∧ 0 < w.2 := by
  rcases h with ⟨h1,h2⟩
  simp [lorentz] at h1 h2
  have hp : 0 < w.1*w.2 := by nlinarith
  rcases (mul_pos_iff.mp hp) with h | h
  · exact h
  · exfalso; linarith [h.1,h.2]

lemma chrono_lt {a : ℝ} {p q : Cylinder} (h : chartChronology a p q) :
    p.1 < q.1 ∧ (cylinderChart a p).2 < (cylinderChart a q).2 := by
  rcases h with ⟨c,hc,h0,h1,_,hd⟩
  have hh : ∀ t ∈ interior (Icc (0 : ℝ) 1), ∃ w : ℝ × ℝ,
      HasDerivAt c w t ∧ 0 < w.1 ∧ 0 < w.2 := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨w,hw,hp⟩ := hd t ht
    exact ⟨w,hw.hasDerivAt (Ioo_mem_nhds ht.1 ht.2), pos_pair hp⟩
  have hfst := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hc.fst
    (fun t ht => by
      obtain ⟨w,hw,hp,_⟩ := hh t ht
      have he : HasDerivAt (fun s => (c s).1) w.1 t := by
        simpa using hw.hasFDerivAt.fst.hasDerivAt
      rwa [he.deriv])
  have hsnd := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hc.snd
    (fun t ht => by
      obtain ⟨w,hw,_,hp⟩ := hh t ht
      have he : HasDerivAt (fun s => (c s).2) w.2 t := by
        simpa using hw.hasFDerivAt.snd.hasDerivAt
      rwa [he.deriv])
  have hm0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hm1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hF := hfst hm0 hm1 (by norm_num : (0:ℝ)<1)
  have hS := hsnd hm0 hm1 (by norm_num : (0:ℝ)<1)
  dsimp only at hF hS
  rw [h0,h1] at hF hS
  exact ⟨hF,hS⟩

lemma chrono_affine {a x y X Y : ℝ} (hy : y ∈ Ioo a (a+1))
    (hY : Y ∈ Ioo a (a+1)) (hx : x < X) (hxy : y < Y) :
    chartChronology a (x,(y : OMA.S_mo_471457.Circle)) (X,(Y : OMA.S_mo_471457.Circle)) := by
  let c : ℝ → ℝ × ℝ := fun t => (x+t*(X-x), y+t*(Y-y))
  refine ⟨c, by fun_prop, ?_, ?_, ?_, ?_⟩
  · rw [(coords hy (x := x)).2]; simp [c]
  · rw [(coords hY (x := X)).2]; simp [c]
  · intro t ht
    change c t ∈ (univ : Set ℝ) ×ˢ Ioo a (a+1)
    exact ⟨mem_univ _, by
      change a < y+t*(Y-y) ∧ y+t*(Y-y) < a+1
      constructor <;> nlinarith [ht.1,ht.2,hy.1,hy.2,hY.1,hY.2]⟩
  · intro t ht
    refine ⟨(X-x,Y-y), ?_, ?_⟩
    · apply HasDerivAt.hasDerivWithinAt
      exact ((hasDerivAt_const t x).add ((hasDerivAt_id t).mul_const (X-x))).prodMk
        ((hasDerivAt_const t y).add ((hasDerivAt_id t).mul_const (Y-y))) |>.congr_deriv (by simp)
    · simp [futureVector,lorentz]
      constructor <;> nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hxy)]

lemma helix {I : Set ℝ} {x y A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    chartOriented true (fun t : I => (x+A*t.1, ((y+B*t.1 : ℝ) : OMA.S_mo_471457.Circle))) := by
  let f : I → ℝ := fun t => y+B*t.1
  have hf : Continuous f := by fun_prop
  refine ⟨by fun_prop, fun t => ?_⟩
  let a := f t - 1/2
  have ht : f t ∈ Ioo a (a+1) := by dsimp [a]; constructor <;> linarith
  refine ⟨a,(coords ht).1,?_⟩
  filter_upwards [hf.continuousAt (isOpen_Ioo.mem_nhds ht)] with u hu
  change f u ∈ Ioo a (a+1) at hu
  refine ⟨(coords hu).1, ?_, ?_⟩
  · intro h
    simp only [Bool.true_eq, if_true]
    change t.1 < u.1 at h
    exact chrono_affine ht hu (add_lt_add_right (mul_lt_mul_of_pos_left h hA) _) (add_lt_add_right (mul_lt_mul_of_pos_left h hB) _)
  · intro h
    simp only [Bool.true_eq, if_true]
    change u.1 < t.1 at h
    exact chrono_affine hu ht (add_lt_add_right (mul_lt_mul_of_pos_left h hA) _) (add_lt_add_right (mul_lt_mul_of_pos_left h hB) _)

lemma strict_time {I : Set ℝ} (hI : I.OrdConnected) {b : Bool} {γ : I → Cylinder}
    (hγ : chartOriented b γ) : StrictMono (fun t : I => if b then (γ t).1 else -(γ t).1) := by
  let f : I → ℝ := fun t => if b then (γ t).1 else -(γ t).1
  have hf : Continuous f := by
    cases b
    · exact (continuous_fst.comp hγ.1).neg
    · exact continuous_fst.comp hγ.1
  have hloc (t : I) : ∀ᶠ u in 𝓝 t, t < u → f t < f u := by
    obtain ⟨a,_,ha⟩ := hγ.2 t
    filter_upwards [ha] with u hu htu
    cases b
    · have h := (chrono_lt (hu.2.1 htu)).1
      exact neg_lt_neg h
    · exact (chrono_lt (hu.2.1 htu)).1
  intro s t hst
  change f s < f t
  by_contra! h
  let J := Icc s.1 t.1
  have hJ : J ⊆ I := hI.out s.2 t.2
  let g : J → I := fun z => ⟨z.1,hJ z.2⟩
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set J).Nonempty from ⟨⟨s.1, le_rfl,hst.le⟩,mem_univ _⟩) (hf.comp hg).continuousOn
  have hmax (v : J) : f (g v) ≤ f (g z) := hz (mem_univ v)
  obtain ⟨v,hvt,hv⟩ : ∃ v : J, g v < t ∧ ∀ w : J, f (g w) ≤ f (g v) := by
    by_cases he : g z < t
    · exact ⟨z,he,hmax⟩
    · have hzt : g z = t := Subtype.ext (le_antisymm z.2.2 (le_of_not_gt he))
      refine ⟨⟨s.1,le_rfl,hst.le⟩,hst,fun w => ?_⟩
      have hw := hmax w
      rw [hzt] at hw
      exact hw.trans h
  letI : I.OrdConnected := hI
  letI : (𝓝[>] g v).NeBot := nhdsGT_neBot_of_exists_gt ⟨t,hvt⟩
  have hh : ∀ᶠ u in 𝓝[>] g v, f (g v) < f u ∧ g v < u ∧ u < t := by
    filter_upwards [(hloc (g v)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (isOpen_Iio.mem_nhds hvt : Iio t ∈ 𝓝 (g v)) |> mem_nhdsWithin_of_mem_nhds] with u hu hv ht
    exact ⟨hu hv,hv,ht⟩
  obtain ⟨u,hu,hvu,hut⟩ := hh.exists
  exact (not_lt_of_ge (hv ⟨u.1,v.2.1.trans hvu.le,hut.le⟩)) hu

lemma chrono_iff (p q : Cylinder) : chartPathChronology p q ↔ p.1 < q.1 := by
  constructor
  · rintro ⟨γ,hγ,h0,h1⟩
    have h := strict_time (I := Icc (0:ℝ) 1) ordConnected_Icc hγ
    simpa [h0,h1] using h (show (0 : unitInterval) < 1 by norm_num)
  · intro h
    obtain ⟨x,hx,hpx⟩ := AddCircle.eq_coe_Ico p.2
    obtain ⟨y,hy,hqy⟩ := AddCircle.eq_coe_Ico q.2
    have hb : 0 < y+1-x := by linarith [hx.2,hy.1]
    refine ⟨fun t => (p.1+(q.1-p.1)*t.1, ((x+(y+1-x)*t.1 : ℝ) : OMA.S_mo_471457.Circle)), helix (sub_pos.mpr h) hb, ?_, ?_⟩
    · simp [hpx]
    · simp [AddCircle.coe_add_period, hqy]

lemma embedding_path {I : Set ℝ} (hI : I.OrdConnected) {b : Bool} {γ : I → Cylinder}
    (hγ : chartOriented b γ) : IsEmbedding γ := by
  letI : I.OrdConnected := hI
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI.isPreconnected
  let k : Cylinder → ℝ := fun p => if b then p.1 else -p.1
  have hk : Continuous k := by cases b <;> simp [k] <;> fun_prop
  exact IsEmbedding.of_comp hγ.1 hk ((strict_time hI hγ).isEmbedding_of_ordConnected
    (isPreconnected_range (hk.comp hγ.1)).ordConnected)

def U : Set Cylinder := {p | p.2 ≠ ((-p.1 : ℝ) : OMA.S_mo_471457.Circle) ∨ p.1 = 0}

lemma openU : chartPathOpen U := by
  intro I hI γ hγ
  obtain ⟨b,hb⟩ : ∃ b, chartOriented b γ := by
    rcases hγ with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  let e := (embedding_path hI hb).toHomeomorph
  apply e.isOpen_preimage.mp
  change IsOpen (γ ⁻¹' U)
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  rcases ht with ht | ht
  · apply mem_of_superset ((isOpen_ne_fun (continuous_snd.comp hb.1)
      ((AddCircle.continuous_mk' 1).comp (continuous_fst.comp hb.1).neg)).mem_nhds ht)
    intro u hu
    exact Or.inl hu
  · change (γ t).1 = 0 at ht
    obtain ⟨a,ha,he⟩ := hb.2 t
    let y := (cylinderChart a (γ t)).2
    have hy := coord_bounds ha
    by_cases hgraph : (γ t).2 = ((-(γ t).1 : ℝ) : OMA.S_mo_471457.Circle)
    · have hy0 : (y : OMA.S_mo_471457.Circle) = 0 := by rw [hy.2,hgraph,ht]; simp
      have hc : Continuous (fun u => y-(γ u).1) := continuous_const.sub (continuous_fst.comp hb.1)
      have hyt : y-(γ t).1 ∈ Ioo a (a+1) := by simpa [ht] using hy.1
      filter_upwards [he,hc.continuousAt (isOpen_Ioo.mem_nhds hyt)] with u hu hv
      change y-(γ u).1 ∈ Ioo a (a+1) at hv
      by_cases hh : (γ u).2 = ((-(γ u).1 : ℝ) : OMA.S_mo_471457.Circle)
      · right
        change (γ u).1 = 0
        have hyu : ((y-(γ u).1 : ℝ) : OMA.S_mo_471457.Circle) = (γ u).2 := by
          rw [sub_eq_add_neg,AddCircle.coe_add,hy0,zero_add,hh]
        have heq : (γ u).2 = ((y-(γ u).1 : ℝ) : OMA.S_mo_471457.Circle) := hyu.symm
        have hchart : (cylinderChart a (γ u)).2 = y-(γ u).1 := by
          have hpair : γ u = ((γ u).1, ((y-(γ u).1 : ℝ) : OMA.S_mo_471457.Circle)) := Prod.ext rfl heq
          exact (congrArg (fun p => (cylinderChart a p).2) hpair).trans (congrArg Prod.snd (coords hv).2)
        rcases lt_trichotomy t u with h | h | h
        · cases b <;> simp at hu
          · obtain ⟨h1,h2⟩ := chrono_lt (hu.2.1 h)
            change (cylinderChart a (γ u)).2 < y at h2
            rw [hchart] at h2
            linarith
          · obtain ⟨h1,h2⟩ := chrono_lt (hu.2.1 h)
            change y < (cylinderChart a (γ u)).2 at h2
            rw [hchart] at h2
            linarith
        · simpa [← h] using ht
        · cases b <;> simp at hu
          · obtain ⟨h1,h2⟩ := chrono_lt (hu.2.2 h)
            change y < (cylinderChart a (γ u)).2 at h2
            rw [hchart] at h2
            linarith
          · obtain ⟨h1,h2⟩ := chrono_lt (hu.2.2 h)
            change (cylinderChart a (γ u)).2 < y at h2
            rw [hchart] at h2
            linarith
      · exact Or.inl hh
    · exact mem_of_superset ((isOpen_ne_fun (continuous_snd.comp hb.1)
        ((AddCircle.continuous_mk' 1).comp (continuous_fst.comp hb.1).neg)).mem_nhds hgraph)
        (fun _ h => Or.inl h)

end OMA.P_mo_471457

open OMA.P_mo_471457

theorem OMA.solution : type_of% @OMA.S_mo_471457.main := by
  let φ : Cylinder ≃ₜ Cylinder := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg OMA.S_mo_471457.Circle)
  refine ⟨φ, fun p q => by rw [chrono_iff,chrono_iff]; rfl, ?_⟩
  intro hc
  have hU : chartPathOpen (φ ⁻¹' U) := by
    letI : TopologicalSpace Cylinder := chartPathTopology
    exact hc.isOpen_preimage _ openU
  let γ : ↑(univ : Set ℝ) → Cylinder := fun t => (t.1,(t.1 : OMA.S_mo_471457.Circle))
  have hγ : chartOriented true γ := by
    simpa [γ] using (helix (I := (univ : Set ℝ)) (x := 0) (y := 0) (A := 1) (B := 1) (by norm_num) (by norm_num))
  have hop := hU univ ordConnected_univ γ (Or.inl hγ)
  have hcont : Continuous (fun t : ℝ => (⟨γ ⟨t,mem_univ t⟩,mem_range_self _⟩ : range γ)) := by
    exact (hγ.1.comp (continuous_id.subtype_mk _)).subtype_mk _
  have hh := hop.preimage hcont
  apply not_isOpen_singleton (0 : ℝ)
  convert hh using 1
  ext t
  simp [γ,φ,U,AddCircle.coe_neg]
