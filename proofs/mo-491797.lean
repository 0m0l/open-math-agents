import OMAStatements.S_mo_491797
import Mathlib

namespace OMA.W3004.F491797

open OMA.S_mo_491797 Set Filter Topology
open scoped ContDiff

instance fact01 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

abbrev T1 := AddCircle (1 : ℝ)
abbrev Mf := T1 × T1

noncomputable def C (a : ℝ) : OpenPartialHomeomorph T1 ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

noncomputable def e1 : ℝ × ℝ ≃ₜ Coord 1 :=
  Homeomorph.prodCongr (Homeomorph.funUnique (Fin 1) ℝ).symm (Homeomorph.refl ℝ)

noncomputable def ch (i : ℝ × ℝ) : OpenPartialHomeomorph Mf (Coord 1) :=
  ((C i.1).prod (C i.2)).transHomeomorph e1

theorem ch_fst (i : ℝ × ℝ) (z : Mf) (k : Fin 1) :
    (ch i z).1 k = (AddCircle.equivIco 1 i.1 z.1 : ℝ) := rfl
theorem ch_snd (i : ℝ × ℝ) (z : Mf) :
    (ch i z).2 = (AddCircle.equivIco 1 i.2 z.2 : ℝ) := rfl
theorem ch_symm (i : ℝ × ℝ) (w : Coord 1) :
    (ch i).symm w = (((w.1 0 : ℝ) : T1), ((w.2 : ℝ) : T1)) := rfl
theorem ch_source (i : ℝ × ℝ) :
    (ch i).source = {z : Mf | z.1 ≠ ((i.1 : ℝ) : T1) ∧ z.2 ≠ ((i.2 : ℝ) : T1)} := by
  ext z
  simp [ch, C]
theorem ch_target (i : ℝ × ℝ) :
    (ch i).target = {v : Fin 1 → ℝ | v 0 ∈ Ioo i.1 (i.1 + 1)} ×ˢ Ioo i.2 (i.2 + 1) := by
  ext w
  simp [ch, C, e1]

theorem lift_coe (a : ℝ) (u : T1) : (((AddCircle.equivIco 1 a u : ℝ)) : T1) = u :=
  AddCircle.coe_equivIco

theorem lift_int (a s : ℝ) : ∃ n : ℤ, (AddCircle.equivIco 1 a (s : T1) : ℝ) - s = n := by
  have h : (((AddCircle.equivIco 1 a (s : T1) : ℝ)) : T1) = (s : T1) := lift_coe a _
  rw [QuotientAddGroup.eq] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  push_cast
  linarith

theorem pts_ne {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) (0 + 1)) (hb : b ∈ Ico (0 : ℝ) (0 + 1))
    (hab : a ≠ b) : ((a : ℝ) : T1) ≠ ((b : ℝ) : T1) := by
  intro h
  exact hab ((AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).mp h)

theorem three_pts (u v : T1) : ∃ a : ℝ, u ≠ ((a : ℝ) : T1) ∧ v ≠ ((a : ℝ) : T1) := by
  have h01 : ((0 : ℝ) : T1) ≠ ((1 / 3 : ℝ) : T1) :=
    pts_ne ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h02 : ((0 : ℝ) : T1) ≠ ((2 / 3 : ℝ) : T1) :=
    pts_ne ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h12 : ((1 / 3 : ℝ) : T1) ≠ ((2 / 3 : ℝ) : T1) :=
    pts_ne ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  by_contra hc
  push Not at hc
  by_cases hu0 : u = ((0 : ℝ) : T1)
  · have e1 := hc (1 / 3) (by rw [hu0]; exact h01)
    have e2 := hc (2 / 3) (by rw [hu0]; exact h02)
    exact h12 (e1.symm.trans e2)
  · have e0 := hc 0 hu0
    by_cases hu1 : u = ((1 / 3 : ℝ) : T1)
    · have e2 := hc (2 / 3) (by rw [hu1]; exact h12)
      exact h02 (e0.symm.trans e2)
    · have e1 := hc (1 / 3) hu1
      exact h01 (e0.symm.trans e1)

theorem covers (x : Mf) : ∃ i : ℝ × ℝ, x ∈ (ch i).source := by
  obtain ⟨a, ha, -⟩ := three_pts x.1 x.1
  obtain ⟨b, hb, -⟩ := three_pts x.2 x.2
  refine ⟨(a, b), ?_⟩
  rw [ch_source]
  exact ⟨ha, hb⟩

theorem box (i : ℝ × ℝ) : ∃ (A : Set (Fin 1 → ℝ)) (B : Set ℝ), Convex ℝ A ∧
    (ch i).target = A ×ˢ B := by
  refine ⟨{v : Fin 1 → ℝ | v 0 ∈ Ioo i.1 (i.1 + 1)}, Ioo i.2 (i.2 + 1), ?_, ch_target i⟩
  exact (convex_Ioo _ _).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)

theorem T_apply (i j : ℝ × ℝ) (w : Coord 1) :
    ((ch i).symm.trans (ch j)) w =
      ((fun _ => (AddCircle.equivIco 1 j.1 ((w.1 0 : ℝ) : T1) : ℝ)),
        (AddCircle.equivIco 1 j.2 ((w.2 : ℝ) : T1) : ℝ)) := rfl

theorem loc_const {X : Type} [TopologicalSpace X] {f : X → ℝ} {z : X}
    (hf : ContinuousAt f z) (hint : ∀ w, ∃ n : ℤ, f w = n) : ∀ᶠ w in 𝓝 z, f w = f z := by
  have h := hf.eventually (Metric.ball_mem_nhds (f z) (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [h] with w hw
  obtain ⟨n, hn⟩ := hint w
  obtain ⟨m, hm⟩ := hint z
  rw [Real.dist_eq, hn, hm] at hw
  rw [hn, hm]
  have h1 : ((n - m : ℤ) : ℝ) < 1 := by push_cast; linarith [(abs_lt.mp hw).2]
  have h2 : (-1 : ℝ) < ((n - m : ℤ) : ℝ) := by push_cast; linarith [(abs_lt.mp hw).1]
  have h1' : n - m < 1 := by exact_mod_cast h1
  have h2' : -1 < n - m := by exact_mod_cast h2
  have : n = m := by omega
  rw [this]

noncomputable def D1 (i j : ℝ × ℝ) (w : Coord 1) : ℝ :=
  (((ch i).symm.trans (ch j)) w).1 0 - w.1 0
noncomputable def D2 (i j : ℝ × ℝ) (w : Coord 1) : ℝ :=
  (((ch i).symm.trans (ch j)) w).2 - w.2

theorem T_local (i j : ℝ × ℝ) (z : Coord 1) (hz : z ∈ ((ch i).symm.trans (ch j)).source) :
    ∀ᶠ w in 𝓝 z, ((ch i).symm.trans (ch j)) w = w + ((fun _ => D1 i j z), D2 i j z) := by
  set T := (ch i).symm.trans (ch j) with hTdef
  have hT : ContinuousAt T z := T.continuousOn.continuousAt (T.open_source.mem_nhds hz)
  have hc1 : ContinuousAt (D1 i j) z := by
    unfold D1
    rw [← hTdef]
    exact ((continuous_apply 0).continuousAt.comp (continuous_fst.continuousAt.comp hT)).sub
      ((continuous_apply 0).comp continuous_fst).continuousAt
  have hc2 : ContinuousAt (D2 i j) z := by
    unfold D2
    rw [← hTdef]
    exact (continuous_snd.continuousAt.comp hT).sub continuous_snd.continuousAt
  have hi1 : ∀ w, ∃ n : ℤ, D1 i j w = n := fun w => lift_int j.1 (w.1 0)
  have hi2 : ∀ w, ∃ n : ℤ, D2 i j w = n := fun w => lift_int j.2 w.2
  filter_upwards [loc_const hc1 hi1, loc_const hc2 hi2] with w h1 h2
  unfold D1 at h1
  unfold D2 at h2
  ext k
  · have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    show (T w).1 0 = w.1 0 + D1 i j z
    unfold D1
    rw [← hTdef]
    linarith
  · show (T w).2 = w.2 + D2 i j z
    unfold D2
    rw [← hTdef]
    linarith

theorem smooth (i j : ℝ × ℝ) : ContDiffOn ℝ ∞ ((ch i).symm.trans (ch j))
    ((ch i).symm.trans (ch j)).source := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  obtain ⟨u, hu, huo, hzu⟩ := eventually_nhds_iff.mp (T_local i j z hz)
  refine ⟨u, huo, hzu, ?_⟩
  apply ContDiffOn.congr (contDiff_id.add contDiff_const).contDiffOn
  intro w hw
  exact hu w hw.2

theorem transverse (i j : ℝ × ℝ) (z : Coord 1) (hz : z ∈ ((ch i).symm.trans (ch j)).source) :
    ∃ (U : Set (Coord 1)) (g : ℝ → ℝ), U ∈ 𝓝 z ∧
      StrictMonoOn g (Prod.snd '' U) ∧
      ∀ w ∈ U, (ch j ((ch i).symm w)).2 = g w.2 := by
  obtain ⟨u, hu, huo, hzu⟩ := eventually_nhds_iff.mp (T_local i j z hz)
  refine ⟨u, fun s => s + D2 i j z, huo.mem_nhds hzu, ?_, ?_⟩
  · intro a _ b _ hab
    show a + D2 i j z < b + D2 i j z
    linarith
  · intro w hw
    have := congrArg Prod.snd (hu w hw)
    exact this

noncomputable def F : OrientedFoliation 1 Mf where
  Index := ℝ × ℝ
  chart := ch
  covers := covers
  box := box
  smooth := smooth
  transverse := transverse

theorem samePlaque_iff (x y : Mf) : F.SamePlaque x y ↔ x.2 = y.2 := by
  constructor
  · rintro ⟨i, -, -, h⟩
    have h' : (AddCircle.equivIco 1 i.2 x.2 : ℝ) = (AddCircle.equivIco 1 i.2 y.2 : ℝ) := h
    have := congrArg (fun r : ℝ => (r : T1)) h'
    simpa only [lift_coe] using this
  · intro h
    obtain ⟨a, ha1, ha2⟩ := three_pts x.1 y.1
    obtain ⟨b, hb1, -⟩ := three_pts x.2 x.2
    refine ⟨(a, b), ?_, ?_, ?_⟩
    · show x ∈ (ch (a, b)).source
      rw [ch_source]
      exact ⟨ha1, hb1⟩
    · show y ∈ (ch (a, b)).source
      rw [ch_source]
      exact ⟨ha2, h ▸ hb1⟩
    · show (ch (a, b) x).2 = (ch (a, b) y).2
      rw [ch_snd, ch_snd, h]

theorem leaf_eq (x : Mf) : F.leaf x = {y | y.2 = x.2} := by
  ext y
  constructor
  · intro hy
    change Relation.EqvGen F.SamePlaque x y at hy
    show y.2 = x.2
    induction hy with
    | rel a b hab => exact ((samePlaque_iff a b).mp hab).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih2.trans ih1
  · intro hy
    exact Relation.EqvGen.rel x y ((samePlaque_iff x y).mpr hy.symm)

theorem compact_leaf (x : Mf) : F.IsCompactLeaf x := by
  refine ⟨?_, ?_⟩
  · rw [leaf_eq]
    have : {y : Mf | y.2 = x.2} = univ ×ˢ {x.2} := by
      ext y
      simp
    rw [this]
    exact isCompact_univ.prod isCompact_singleton
  · intro y hy
    rw [leaf_eq] at hy
    have hy' : y.2 = x.2 := hy
    obtain ⟨i, hi⟩ := covers y
    refine ⟨i, (ch i).source, (ch i).open_source.mem_nhds hi, subset_rfl, ?_⟩
    intro z _
    rw [leaf_eq]
    show z.2 = x.2 ↔ (ch i z).2 = (ch i y).2
    rw [ch_snd, ch_snd]
    constructor
    · intro h
      rw [h, hy']
    · intro h
      have := congrArg (fun r : ℝ => (r : T1)) h
      simp only [lift_coe] at this
      rw [this, hy']

theorem not_finite_pi (x : Mf) :
    ¬ Finite (FundamentalGroup (F.leaf x) (⟨x, Relation.EqvGen.refl x⟩ : F.leaf x)) := by
  intro hfin
  have hmem : ∀ θ : T1, (θ, x.2) ∈ F.leaf x := fun θ => by
    rw [leaf_eq]
    rfl
  let h : T1 ≃ₜ F.leaf x :=
    { toFun := fun θ => ⟨(θ, x.2), hmem θ⟩
      invFun := fun y => y.1.1
      left_inv := fun θ => rfl
      right_inv := fun y => by
        obtain ⟨⟨a, b⟩, hy⟩ := y
        have hb : b = x.2 := by
          rw [leaf_eq] at hy
          exact hy
        subst hb
        rfl
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  have hp := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).homeomorph_comp h
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective x.1
  have hmemt : (t : ℝ) ∈ (h ∘ ((↑) : ℝ → T1)) ⁻¹' {(⟨x, Relation.EqvGen.refl x⟩ : F.leaf x)} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    apply Subtype.ext
    show ((t : T1), x.2) = x
    exact Prod.ext ht rfl
  let E := hp.fundamentalGroupEquiv ⟨t, hmemt⟩
  have h1 : Finite (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))ᵐᵒᵖ :=
    Finite.of_equiv _ E.toEquiv
  have h2 : Finite (AddSubgroup.zmultiples (1 : ℝ)) :=
    Finite.of_equiv _ (MulOpposite.opEquiv.symm.trans Multiplicative.toAdd)
  let f : ℤ → AddSubgroup.zmultiples (1 : ℝ) := fun n =>
    ⟨(n : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hv : ((a : ℤ) : ℝ) = ((b : ℤ) : ℝ) := congrArg Subtype.val hab
    exact_mod_cast hv
  have := Infinite.of_injective f hinj
  exact not_finite (AddSubgroup.zmultiples (1 : ℝ))

theorem result : ¬ (type_of% @OMA.S_mo_491797.main) := by
  intro hmain
  obtain ⟨x, _, hfin⟩ := hmain 1 Mf F compact_leaf
  exact not_finite_pi x hfin

end OMA.W3004.F491797

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491797.main) := OMA.W3004.F491797.result
