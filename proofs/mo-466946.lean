import OMAStatements.S_mo_466946
/- References:
András Juhász and Ian Zemke, Stabilization distance bounds from link Floer homology, Section 8.1 (2024), https://arxiv.org/abs/1810.09158
Allen Hatcher, Algebraic Topology, the square argument in the proof of Theorem 1.20 (2002), https://pi.math.cornell.edu/~hatcher/AT/AT.pdf
Judy_xyh and Hall, Is there a nontrivial ribbon knot concordance from a knot to itself, MathOverflow (2024), https://mathoverflow.net/questions/466946
-/
import Mathlib

open scoped unitInterval
open OMA.S_mo_466946

namespace OMA.MO466946

def trace (K : Set ThreeSphere) (F : Cylinder ≃ₜ Cylinder) : Set Cylinder :=
  F '' (K ×ˢ (Set.univ : Set I))

lemma in_trace_iff (K : Set ThreeSphere) (F : Cylinder ≃ₜ Cylinder) (q : Cylinder) :
    F q ∈ trace K F ↔ q.1 ∈ K := by
  constructor
  · rintro ⟨p, hp, hpq⟩
    exact (F.injective hpq ▸ hp).1
  · exact fun h => ⟨q, ⟨h, Set.mem_univ _⟩, rfl⟩

def endAction (K : Set ThreeSphere) (F : Cylinder ≃ₜ Cylinder) (t : I)
    (ht : ∀ x, (F (x, t)).1 ∈ K ↔ x ∈ K) : C(↑Kᶜ, ↑Kᶜ) where
  toFun x := ⟨(F (x.val, t)).1, fun h => x.property ((ht x.val).mp h)⟩
  continuous_toFun :=
    (F.continuous.comp (continuous_subtype_val.prodMk continuous_const)).fst.subtype_mk _

lemma trace_terminal_homotopic (K : Set ThreeSphere) (F : Cylinder ≃ₜ Cylinder)
    (hlevel : ∀ q : Cylinder, (F q).2 = q.2) (hzero : ∀ x, F (x, 0) = (x, 0))
    (hone : ∀ x, (F (x, 1)).1 ∈ K ↔ x ∈ K)
    (hiso : IsProductUpToIsotopy K (trace K F)) :
    (ContinuousMap.id ↑Kᶜ).Homotopic (endAction K F 1 hone) := by
  obtain ⟨H, htime, _, hboundary, himage⟩ := hiso
  let g : Cylinder → Cylinder := fun q => (H (1, q)).2
  have hg : Continuous g := (H.continuous.comp (continuous_const.prodMk continuous_id)).snd
  have hginj : Function.Injective g := by
    intro q r h
    have hp : H (1, q) = H (1, r) :=
      Prod.ext ((htime 1 q).trans (htime 1 r).symm) h
    exact congrArg Prod.snd (H.injective hp)
  have hgf (x : ↑Kᶜ) (t : I) : (g (F (x.val, t))).1 ∈ Kᶜ := by
    intro hm
    have hm' : g (F (x.val, t)) ∈ K ×ˢ (Set.univ : Set I) := ⟨hm, Set.mem_univ _⟩
    rw [← himage] at hm'
    obtain ⟨p, hp, hp'⟩ := hm'
    have hp'' : F (x.val, t) ∈ trace K F := hginj hp' ▸ hp
    exact x.property ((in_trace_iff K F _).mp hp'')
  let map : C(I × ↑Kᶜ, ↑Kᶜ) :=
    ⟨fun q => ⟨(g (F (q.2.val, q.1))).1, hgf q.2 q.1⟩,
      (hg.comp (F.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))).fst.subtype_mk _⟩
  refine ⟨⟨map, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    change (H (1, F (x.val, 0))).2.1 = x.val
    rw [hzero, hboundary 1 (x.val, 0) (Or.inl rfl)]
  · intro x
    apply Subtype.ext
    change (H (1, F (x.val, 1))).2.1 = (F (x.val, 1)).1
    exact congrArg (fun z : I × Cylinder => z.2.1)
      (hboundary 1 (F (x.val, 1)) (Or.inr (hlevel _)))

section Retraction

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma induced_injective (j : C(X,Y)) (r : C(Y,X)) (hr : Function.LeftInverse r j)
    (x : X) : Function.Injective (FundamentalGroup.map j x) := by
  intro p q hpq
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  rename_i p q
  change (Path.Homotopic.Quotient.mk p).map j = (Path.Homotopic.Quotient.mk q).map j at hpq
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map] at hpq
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp hpq
  apply Path.Homotopic.Quotient.eq.mpr
  exact ⟨{
    toHomotopy := {
      toContinuousMap := r.comp H.toHomotopy.toContinuousMap
      map_zero_left t := (congrArg r (H.toHomotopy.map_zero_left t)).trans (hr (p t))
      map_one_left t := (congrArg r (H.toHomotopy.map_one_left t)).trans (hr (q t)) }
    prop' s t ht := (congrArg r (H.prop' s t ht)).trans (hr (p t))
  }⟩

lemma induced_surjective (j : C(X,Y)) (r : C(Y,X)) (hr : Function.LeftInverse r j)
    (H : (j.comp r).Homotopy (ContinuousMap.id Y))
    (hf : ∀ s x, H (s, j x) = j x) (x : X) :
    Function.Surjective (FundamentalGroup.map j x) := by
  intro q
  induction q using Path.Homotopic.Quotient.ind with
  | mk q =>
    let p : Path x x :=
      ⟨r.comp q.toContinuousMap, (congrArg r q.source).trans (hr x),
        (congrArg r q.target).trans (hr x)⟩
    refine ⟨Path.Homotopic.Quotient.mk p, ?_⟩
    change (Path.Homotopic.Quotient.mk p).map j = Path.Homotopic.Quotient.mk q
    rw [← Path.Homotopic.Quotient.mk_map]
    apply Path.Homotopic.Quotient.eq.mpr
    exact ⟨{
      toHomotopy := {
        toContinuousMap := H.toContinuousMap.comp
          (ContinuousMap.fst.prodMk (q.toContinuousMap.comp ContinuousMap.snd))
        map_zero_left t := H.map_zero_left (q t)
        map_one_left t := H.map_one_left (q t) }
      prop' s t ht := by
        change H (s, q t) = j (r (q t))
        rcases (show t = 0 ∨ t = 1 by simpa using ht) with rfl | rfl
        · rw [q.source, hf, hr]
        · rw [q.target, hf, hr]
    }⟩

end Retraction

def interpolate (a b s : I) : I :=
  ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    have h₀ : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
    constructor
    · exact add_nonneg (mul_nonneg h₀ a.property.1) (mul_nonneg s.property.1 b.property.1)
    · calc
        _ ≤ (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left a.property.2 h₀)
            (mul_le_mul_of_nonneg_left b.property.2 s.property.1)
        _ = 1 := by ring⟩

lemma interpolate_zero (a b : I) : interpolate a b 0 = a := by
  apply Subtype.ext
  simp [interpolate]

lemma interpolate_one (a b : I) : interpolate a b 1 = b := by
  apply Subtype.ext
  simp [interpolate]

lemma interpolate_same (a s : I) : interpolate a a s = a := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (a : ℝ) = (a : ℝ)
  ring

lemma continuous_interpolate (a : I) :
    Continuous (fun q : I × I => interpolate a q.2 q.1) := by
  apply Continuous.subtype_mk
  fun_prop

lemma trace_end_inclusion_bijective (K : Set ThreeSphere) (F : Cylinder ≃ₜ Cylinder)
    (hlevel : ∀ q : Cylinder, (F q).2 = q.2) (t : I)
    (ht : ∀ x, (x, t) ∈ trace K F ↔ x ∈ K) (x : ↑Kᶜ) :
    Function.Bijective (FundamentalGroup.map (endInclusion t ht) x) := by
  let A := trace K F
  have hsymm (a : Cylinder) : (F.symm a).2 = a.2 := by
    simpa only [F.apply_symm_apply] using (hlevel (F.symm a)).symm
  have hpre (a : ↑Aᶜ) : (F.symm a.val).1 ∉ K := by
    intro h
    exact a.property (by simpa only [F.apply_symm_apply] using (in_trace_iff K F _).mpr h)
  let moved : C(I × ↑Aᶜ, Cylinder) :=
    ⟨fun q => F ((F.symm q.2.val).1, interpolate t (F.symm q.2.val).2 q.1), by
      have hc : Continuous (fun q : I × ↑Aᶜ => F.symm q.2.val) :=
        F.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)
      exact F.continuous.comp (hc.fst.prodMk
        ((continuous_interpolate t).comp (continuous_fst.prodMk hc.snd)))⟩
  have hmoved (s : I) (a : ↑Aᶜ) : moved (s, a) ∈ Aᶜ := by
    intro h
    exact hpre a ((in_trace_iff K F ((F.symm a.val).1, interpolate t (F.symm a.val).2 s)).mp h)
  have hmoved_zero (a : ↑Aᶜ) : (moved (0, a)).2 = t := by
    change (F ((F.symm a.val).1, interpolate t (F.symm a.val).2 0)).2 = t
    rw [hlevel, interpolate_zero]
  have hmoved_one (a : ↑Aᶜ) : moved (1, a) = a.val := by
    change F ((F.symm a.val).1, interpolate t (F.symm a.val).2 1) = a.val
    rw [interpolate_one, Prod.mk.eta, F.apply_symm_apply]
  have hmoved_fixed (s : I) (a : ↑Aᶜ) (ha : a.val.2 = t) : moved (s, a) = a.val := by
    have hi : interpolate t (F.symm a.val).2 s = (F.symm a.val).2 := by
      rw [hsymm _, ha, interpolate_same]
    change F ((F.symm a.val).1, interpolate t (F.symm a.val).2 s) = a.val
    rw [hi, Prod.mk.eta, F.apply_symm_apply]
  let r : C(↑Aᶜ, ↑Kᶜ) :=
    ⟨fun a => ⟨(moved (0, a)).1, fun h => hmoved 0 a (by
      have hh := (ht _).mpr h
      rwa [← hmoved_zero a, Prod.mk.eta] at hh)⟩,
      (moved.continuous.comp (continuous_const.prodMk continuous_id)).fst.subtype_mk _⟩
  let j := endInclusion t ht
  have hr : Function.LeftInverse r j := fun u => Subtype.ext
    (congrArg Prod.fst (hmoved_fixed 0 (j u) rfl))
  let H : (j.comp r).Homotopy (ContinuousMap.id ↑Aᶜ) :=
    ⟨⟨fun q => ⟨moved q, hmoved q.1 q.2⟩, moved.continuous.subtype_mk _⟩,
      fun a => Subtype.ext (Prod.ext rfl (hmoved_zero a)),
      fun a => Subtype.ext (hmoved_one a)⟩
  exact ⟨induced_injective j r hr x, induced_surjective j r hr H (fun s u =>
    Subtype.ext (hmoved_fixed s (j u) rfl)) x⟩

lemma trace_homotopy_ribbon (K : Set ThreeSphere) (F : Cylinder ≃ₜ Cylinder)
    (hlevel : ∀ q : Cylinder, (F q).2 = q.2)
    (hzero : ∀ x, F (x, 0) = (x, 0))
    (hone : ∀ x, (F (x, 1)).1 ∈ K ↔ x ∈ K)
    (x : ↑Kᶜ) : IsHomotopyRibbon K (trace K F) := by
  have h₀ (y : ThreeSphere) : (y, (0 : I)) ∈ trace K F ↔ y ∈ K := by
    rw [← hzero y]
    exact in_trace_iff K F (y, 0)
  have h₁ (y : ThreeSphere) : (y, (1 : I)) ∈ trace K F ↔ y ∈ K := by
    have h : (F.symm (y, 1)).2 = 1 := by
      simpa only [F.apply_symm_apply] using (hlevel (F.symm (y, 1))).symm
    let z := (F.symm (y, 1)).1
    have hz : F (z, 1) = (y, 1) := by
      change F ((F.symm (y, 1)).1, 1) = (y, 1)
      calc
        F ((F.symm (y, 1)).1, 1) = F (F.symm (y, 1)) :=
          congrArg F (Prod.ext rfl h.symm)
        _ = (y, 1) := F.apply_symm_apply (y, 1)
    calc
      (y, (1 : I)) ∈ trace K F ↔ (F (z, 1)) ∈ trace K F := by rw [hz]
      _ ↔ z ∈ K := in_trace_iff K F (z, 1)
      _ ↔ y ∈ K := by
        have he := hone z
        rw [hz] at he
        exact he.symm
  exact ⟨h₀, h₁, x, x, (trace_end_inclusion_bijective K F hlevel 0 h₀ x).1,
    (trace_end_inclusion_bijective K F hlevel 1 h₁ x).2⟩

def knotModel : Set (Fin 3 → ℝ) := {u | u 1 = 0 ∧ u 2 = 0}

section PairCharts

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

lemma chart_source_image {A : Set X} {B : Set Y} {x : X} {y : Y}
    (hx : HasPairChart A x B y) (e : X ≃ₜ Z) :
    HasPairChart (e '' A) (e x) B y := by
  obtain ⟨U, V, hx, hy, hU, hV, f, heq, hm⟩ := hx
  refine ⟨e '' U, V, ⟨x, hx, rfl⟩, hy, e.isOpenMap _ hU, hV,
    (e.image U).symm.trans f, ?_, ?_⟩
  · change f ((e.image U).symm ((e.image U) ⟨x, hx⟩)) = _
    rw [(e.image U).symm_apply_apply]
    exact heq
  · intro p
    let q := (e.image U).symm p
    have hq : e q.val = p.val := congrArg Subtype.val ((e.image U).apply_symm_apply p)
    change p.val ∈ e '' A ↔ (f q).val ∈ B
    rw [← hq, ← hm q]
    constructor
    · rintro ⟨z, hz, he⟩
      exact e.injective he ▸ hz
    · exact fun h => ⟨q.val, h, rfl⟩

lemma chart_target_image {A : Set X} {B : Set Y} {x : X} {y : Y}
    (hx : HasPairChart A x B y) (e : Y ≃ₜ Z) :
    HasPairChart A x (e '' B) (e y) := by
  obtain ⟨U, V, hx, hy, hU, hV, f, heq, hm⟩ := hx
  refine ⟨U, e '' V, hx, ⟨y, hy, rfl⟩, hU, e.isOpenMap _ hV,
    f.trans (e.image V), ?_, ?_⟩
  · exact congrArg (e.image V) heq
  · intro p
    change p.val ∈ A ↔ e (f p).val ∈ e '' B
    rw [hm p]
    constructor
    · exact fun h => ⟨(f p).val, h, rfl⟩
    · rintro ⟨z, hz, he⟩
      exact e.injective he ▸ hz

lemma chart_product {A : Set X} {B : Set Y} {x : X} {y : Y} {z : Z} {w : W}
    (hx : HasPairChart A x B y)
    (hz : HasPairChart (Set.univ : Set Z) z (Set.univ : Set W) w) :
    HasPairChart (A ×ˢ (Set.univ : Set Z)) (x, z) (B ×ˢ (Set.univ : Set W)) (y, w) := by
  obtain ⟨U, V, hx, hy, hU, hV, f, hf, hm⟩ := hx
  obtain ⟨S, T, hz, hw, hS, hT, g, hg, _⟩ := hz
  refine ⟨U ×ˢ S, V ×ˢ T, ⟨hx, hz⟩, ⟨hy, hw⟩, hU.prod hS, hV.prod hT,
    (Homeomorph.Set.prod U S).trans ((f.prodCongr g).trans (Homeomorph.Set.prod V T).symm),
      ?_, ?_⟩
  · change (Homeomorph.Set.prod V T).symm
      (f ⟨x, hx⟩, g ⟨z, hz⟩) = _
    rw [hf, hg]
    rfl
  · intro p
    change (p.val.1 ∈ A ∧ p.val.2 ∈ Set.univ) ↔
      ((f ⟨p.val.1, p.property.1⟩).val ∈ B ∧ _)
    simp only [Set.mem_univ, and_true]
    exact hm ⟨p.val.1, p.property.1⟩

end PairCharts

lemma interval_interior_chart (t : I) (ht : ¬IsEnd t) :
    HasPairChart (Set.univ : Set I) t (Set.univ : Set ℝ) 0 := by
  have ht₀ : (0 : ℝ) < t := lt_of_le_of_ne t.property.1
    (fun h => ht (Or.inl (Subtype.ext h.symm)))
  have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2
    (fun h => ht (Or.inr (Subtype.ext h)))
  let U : Set I := (↑) ⁻¹' Set.Ioo (0 : ℝ) 1
  let V : Set ℝ := Set.Ioo (-(t : ℝ)) (1 - t)
  have htU : t ∈ U := ⟨ht₀, ht₁⟩
  have h0V : 0 ∈ V := ⟨neg_lt_zero.mpr ht₀, sub_pos.mpr ht₁⟩
  refine ⟨U, V, htU, h0V, isOpen_Ioo.preimage continuous_subtype_val, isOpen_Ioo, ?_⟩
  let h : U ≃ₜ V := {
    toFun := fun u => ⟨(u.val : ℝ) - t,
      ⟨by have hu := u.property.1; linarith, by have hu := u.property.2; linarith⟩⟩
    invFun := fun v =>
      have h0 : 0 < (v : ℝ) + t := by have hv := v.property.1; linarith
      have h1 : (v : ℝ) + t < 1 := by have hv := v.property.2; linarith
      ⟨⟨(v : ℝ) + t, ⟨h0.le, h1.le⟩⟩, ⟨h0, h1⟩⟩
    left_inv := fun u => Subtype.ext (Subtype.ext (sub_add_cancel _ _))
    right_inv := fun v => Subtype.ext (add_sub_cancel_right _ _)
    continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).sub
      continuous_const).subtype_mk _
    continuous_invFun := (continuous_subtype_val.add continuous_const).subtype_mk _
      |>.subtype_mk _
  }
  exact ⟨h, Subtype.ext (sub_self _), fun _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _)⟩

abbrev NonnegReal := {u : ℝ // 0 ≤ u}

lemma interval_zero_chart :
    HasPairChart (Set.univ : Set I) 0 (Set.univ : Set NonnegReal) ⟨0, le_rfl⟩ := by
  let U : Set I := (↑) ⁻¹' Set.Iio (1 : ℝ)
  let V : Set NonnegReal := (↑) ⁻¹' Set.Iio (1 : ℝ)
  have hu : (0 : I) ∈ U := by
    change (0 : ℝ) < 1
    exact zero_lt_one
  have hv : (⟨0, le_rfl⟩ : NonnegReal) ∈ V := by
    change (0 : ℝ) < 1
    exact zero_lt_one
  refine ⟨U, V, hu, hv, isOpen_Iio.preimage continuous_subtype_val,
    isOpen_Iio.preimage continuous_subtype_val, ?_⟩
  let h : U ≃ₜ V := {
    toFun := fun u => ⟨⟨u.val.val, u.val.property.1⟩, u.property⟩
    invFun := fun v => ⟨⟨v.val.val, v.val.property, le_of_lt v.property⟩, v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  }
  exact ⟨h, rfl, fun _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _)⟩

lemma interval_end_chart (t : I) (ht : IsEnd t) :
    HasPairChart (Set.univ : Set I) t (Set.univ : Set NonnegReal) ⟨0, le_rfl⟩ := by
  rcases ht with rfl | rfl
  · exact interval_zero_chart
  · let e : I ≃ₜ I :=
      ⟨⟨unitInterval.symm, unitInterval.symm, unitInterval.symm_symm, unitInterval.symm_symm⟩,
        unitInterval.continuous_symm, unitInterval.continuous_symm⟩
    have he : e 0 = 1 := unitInterval.symm_zero
    simpa only [Set.image_univ, e.range_coe, he] using chart_source_image interval_zero_chart e

def finFour : ((Fin 3 → ℝ) × ℝ) ≃ₜ (Fin 4 → ℝ) where
  toFun u := Fin.snoc u.1 u.2
  invFun v := (Fin.init v, v (Fin.last 3))
  left_inv u := by
    let v : Fin 4 → ℝ := Fin.snoc u.1 u.2
    change (Fin.init v, v (Fin.last 3)) = u
    simp only [v, Fin.init_snoc, Fin.snoc_last]
  right_inv u := Fin.snoc_init_self u
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (continuous_snd : Continuous (Prod.snd :
        ((Fin 3 → ℝ) × ℝ) → ℝ))
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_fst
  continuous_invFun := by
    refine (continuous_pi (fun i => ?_)).prodMk (continuous_apply (Fin.last 3))
    exact continuous_apply i.castSucc

def finHalf : ((Fin 3 → ℝ) × NonnegReal) ≃ₜ HalfSpace where
  toFun u := ⟨finFour (u.1, u.2.val), by
    change 0 ≤ (@Fin.snoc 3 (fun _ => ℝ) u.1 u.2.val) (Fin.last 3)
    simpa only [Fin.snoc_last] using u.2.property⟩
  invFun v := ((finFour.symm v.val).1, ⟨(finFour.symm v.val).2, v.property⟩)
  left_inv u := by
    have he := finFour.symm_apply_apply (u.1, u.2.val)
    refine Prod.ext ?_ ?_
    · exact congrArg (fun p : (Fin 3 → ℝ) × ℝ => p.1) he
    · exact Subtype.ext (congrArg (fun p : (Fin 3 → ℝ) × ℝ => p.2) he)
  right_inv v := Subtype.ext (finFour.apply_symm_apply v.val)
  continuous_toFun := (finFour.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      (fun u => by
        change 0 ≤ (@Fin.snoc 3 (fun _ => ℝ) u.1 u.2.val) (Fin.last 3)
        simpa only [Fin.snoc_last] using u.2.property)
  continuous_invFun :=
    (finFour.symm.continuous.comp continuous_subtype_val).fst.prodMk
      ((finFour.symm.continuous.comp continuous_subtype_val).snd.subtype_mk _)

lemma finFour_axis (u : (Fin 3 → ℝ) × ℝ) :
    finFour u 1 = u.1 1 ∧ finFour u 2 = u.1 2 := by
  have ha (j : Fin 3) : finFour u j.castSucc = u.1 j := by
    change (@Fin.snoc 3 (fun _ => ℝ) u.1 u.2) j.castSucc = u.1 j
    simp only [Fin.snoc_castSucc]
  exact ⟨ha 1, ha 2⟩

lemma image_eq_of_mem_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (h : ∀ x, x ∈ A ↔ e x ∈ B) :
    e '' A = B := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (h x).mp hx
  · intro y hy
    exact ⟨e.symm y, (h (e.symm y)).mpr (by simpa only [e.apply_symm_apply] using hy),
      e.apply_symm_apply y⟩

lemma finFour_image :
    finFour '' (knotModel ×ˢ (Set.univ : Set ℝ)) =
      {u : Fin 4 → ℝ | u 1 = 0 ∧ u 2 = 0} := by
  apply image_eq_of_mem_iff
  intro u
  have h := finFour_axis u
  simp only [Set.mem_prod, Set.mem_univ, and_true, knotModel, Set.mem_ofPred_eq, h.1, h.2]

lemma finHalf_image :
    finHalf '' (knotModel ×ˢ (Set.univ : Set NonnegReal)) =
      {u : HalfSpace | u.val 1 = 0 ∧ u.val 2 = 0} := by
  apply image_eq_of_mem_iff
  intro u
  have h := finFour_axis (u.1, u.2.val)
  change ((u.1 1 = 0 ∧ u.1 2 = 0) ∧ True) ↔
    (finFour (u.1, u.2.val) 1 = 0 ∧ finFour (u.1, u.2.val) 2 = 0)
  simp only [and_true, h.1, h.2]

lemma finFour_zero : finFour (0, 0) = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (@Fin.snoc 3 (fun _ => ℝ) 0 0) (Fin.last 3) = 0
    simp only [Fin.snoc_last]
  · change (@Fin.snoc 3 (fun _ => ℝ) 0 0) j.castSucc = 0
    simp only [Fin.snoc_castSucc, Pi.zero_apply]

lemma product_knot_charts {k : S_mo_466946.Circle → ThreeSphere} (hk : IsKnot k)
    (q : Cylinder) (hq : q.1 ∈ Set.range k) :
    (IsEnd q.2 →
      HasPairChart (Set.range k ×ˢ (Set.univ : Set I)) q
        {u : HalfSpace | u.val 1 = 0 ∧ u.val 2 = 0} (⟨0, le_rfl⟩ : HalfSpace)) ∧
    (¬ IsEnd q.2 →
      HasPairChart (Set.range k ×ˢ (Set.univ : Set I)) q
        {u : Fin 4 → ℝ | u 1 = 0 ∧ u 2 = 0} (0 : Fin 4 → ℝ)) := by
  have h := hk.2 q.1 hq
  constructor
  · intro ht
    have hp := chart_product h (interval_end_chart q.2 ht)
    have htgt : finHalf (0, ⟨0, le_rfl⟩) = (⟨0, le_rfl⟩ : HalfSpace) :=
      Subtype.ext finFour_zero
    have hh := chart_target_image hp finHalf
    change HasPairChart _ q (finHalf '' (knotModel ×ˢ Set.univ))
      (finHalf (0, ⟨0, le_rfl⟩)) at hh
    rwa [finHalf_image, htgt] at hh
  · intro ht
    have hp := chart_product h (interval_interior_chart q.2 ht)
    have hh := chart_target_image hp finFour
    change HasPairChart _ q (finFour '' (knotModel ×ˢ Set.univ)) (finFour (0, 0)) at hh
    rwa [finFour_image, finFour_zero] at hh

section Obstruction

variable {X : Type} [TopologicalSpace X]

lemma homotopy_fixed_base_conjugates (f : C(X,X)) {x : X} (hx : f x = x)
    (h : (ContinuousMap.id X).Homotopic f) :
    ∃ g : FundamentalGroup X x, ∀ (p : Path x x),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((p.map f.continuous).cast hx.symm hx.symm)) * g =
      g * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
  obtain ⟨H⟩ := h
  let track : Path x x :=
    ⟨H.toContinuousMap.comp (ContinuousMap.id I |>.prodMk (ContinuousMap.const _ x)),
      H.map_zero_left x, (H.map_one_left x).trans hx⟩
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk track), ?_⟩
  intro p
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let S : C(I × I, X) := H.toContinuousMap.comp
    (ContinuousMap.fst.prodMk (p.toContinuousMap.comp ContinuousMap.snd))
  let bottom : Path ((0, 0) : I × I) (1, 0) := Path.id.prod (Path.refl 0)
  let right : Path ((1, 0) : I × I) (1, 1) := (Path.refl 1).prod Path.id
  let left : Path ((0, 0) : I × I) (0, 1) := (Path.refl 0).prod Path.id
  let top : Path ((0, 1) : I × I) (1, 1) := Path.id.prod (Path.refl 1)
  have h00 : x = S (0, 0) := by
    change x = H (0, p 0)
    exact ((H.map_zero_left (p 0)).trans p.source).symm
  have h01 : x = S (0, 1) := by
    change x = H (0, p 1)
    exact ((H.map_zero_left (p 1)).trans p.target).symm
  have h10 : x = S (1, 0) := by
    change x = H (1, p 0)
    exact ((H.map_one_left (p 0)).trans ((congrArg f p.source).trans hx)).symm
  have h11 : x = S (1, 1) := by
    change x = H (1, p 1)
    exact ((H.map_one_left (p 1)).trans ((congrArg f p.target).trans hx)).symm
  have hb : (bottom.map S.continuous).cast h00 h10 = track := by
    apply Path.ext
    funext t
    change H (t, p 0) = H (t, x)
    rw [p.source]
  have hr : (right.map S.continuous).cast h10 h11 =
      (p.map f.continuous).cast hx.symm hx.symm := by
    apply Path.ext
    funext t
    exact H.map_one_left (p t)
  have hl : (left.map S.continuous).cast h00 h01 = p := by
    apply Path.ext
    funext t
    exact H.map_zero_left (p t)
  have ht : (top.map S.continuous).cast h01 h11 = track := by
    apply Path.ext
    funext t
    change H (t, p 1) = H (t, x)
    rw [p.target]
  have hh := ((SimplyConnectedSpace.paths_homotopic (bottom.trans right) (left.trans top)).map
    S).pathCast h00 h11
  have he : (track.trans ((p.map f.continuous).cast hx.symm hx.symm)).Homotopic
      (p.trans track) := by
    rw [Path.map_trans, Path.map_trans, Path.cast_trans _ _ h00 h10 h11,
      Path.cast_trans _ _ h00 h01 h11, hb, hr, hl, ht] at hh
    exact hh
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr he)

lemma homotopy_preserves_representation_kernel (f : C(X,X)) {x : X} (hx : f x = x)
    (h : (ContinuousMap.id X).Homotopic f)
    {G : Type} [Group G] (ρ : FundamentalGroup X x →* G) (p : Path x x) :
    ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((p.map f.continuous).cast hx.symm hx.symm))) = 1 ↔
      ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by
  obtain ⟨g, hg⟩ := homotopy_fixed_base_conjugates f hx h
  have he := congrArg ρ (hg p)
  rw [map_mul, map_mul] at he
  constructor
  · intro h₀
    rw [h₀, one_mul] at he
    exact mul_left_cancel (he.symm.trans (mul_one (ρ g)).symm)
  · intro h₀
    rw [h₀, mul_one] at he
    exact mul_right_cancel (he.trans (one_mul (ρ g)).symm)

end Obstruction

lemma trace_is_locally_flat {k : S_mo_466946.Circle → ThreeSphere} (hk : IsKnot k)
    (F : Cylinder ≃ₜ Cylinder) (hF : ∀ q : Cylinder, (F q).2 = q.2)
    (D : (S_mo_466946.Circle × I) ≃ₜ (S_mo_466946.Circle × I)) (hD : ∀ q : S_mo_466946.Circle × I, (D q).2 = q.2)
    (hends : ∀ x t, IsEnd t → F (Prod.map k id (D (x,t))) = (k x,t)) :
    IsLocallyFlatAnnulus k (trace (Set.range k) F) := by
  let f := F ∘ Prod.map k id ∘ D
  have hrange : Set.range f = trace (Set.range k) F := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨Prod.map k id (D p), ⟨Set.mem_range_self _, Set.mem_univ _⟩, rfl⟩
    · rintro ⟨⟨a,t⟩, ⟨⟨x, rfl⟩, _⟩, rfl⟩
      exact ⟨D.symm (x,t), by simp [f]⟩
  refine ⟨⟨f, F.isEmbedding.comp ((hk.1.prodMap Topology.IsEmbedding.id).comp D.isEmbedding),
    hrange, hends, fun q => ?_⟩, ?_⟩
  · change IsEnd ((F (Prod.map k id (D q))).2) ↔ IsEnd q.2
    rw [hF]
    change IsEnd ((D q).2) ↔ IsEnd q.2
    rw [hD]
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨fun hb => ?_, fun hi => ?_⟩
    · rw [hF] at hb
      exact chart_source_image ((product_knot_charts hk q hq.1).1 hb) F
    · rw [hF] at hi
      exact chart_source_image ((product_knot_charts hk q hq.1).2 hi) F

theorem trace_certificate
    {k : S_mo_466946.Circle → ThreeSphere} (hk : IsKnot k)
    (F : Cylinder ≃ₜ Cylinder) (hF : ∀ q : Cylinder, (F q).2 = q.2)
    (hzero : ∀ x, F (x, 0) = (x, 0))
    (hone : ∀ x, (F (x, 1)).1 ∈ Set.range k ↔ x ∈ Set.range k)
    (D : (S_mo_466946.Circle × I) ≃ₜ (S_mo_466946.Circle × I)) (hD : ∀ q : S_mo_466946.Circle × I, (D q).2 = q.2)
    (hends : ∀ x t, IsEnd t → F (Prod.map k id (D (x,t))) = (k x,t))
    (x : ↑(Set.range k)ᶜ)
    (hobs : ¬ (ContinuousMap.id ↑(Set.range k)ᶜ).Homotopic
      (endAction (Set.range k) F 1 hone)) :
    ∃ (k : S_mo_466946.Circle → ThreeSphere) (A : Set Cylinder),
      IsKnot k ∧ IsLocallyFlatAnnulus k A ∧ IsHomotopyRibbon (Set.range k) A ∧
        ¬ IsProductUpToIsotopy (Set.range k) A := by
  exact ⟨k, trace (Set.range k) F, hk, trace_is_locally_flat hk F hF D hD hends,
    trace_homotopy_ribbon (Set.range k) F hF hzero hone x,
    fun hi => hobs (trace_terminal_homotopic (Set.range k) F hF hzero hone hi)⟩

abbrev SupSphere := Metric.sphere (0 : ℂ × ℂ) 1

noncomputable def trefoilRadius : ℝ := (1/4 : ℝ) ^ (1/3 : ℝ)

lemma trefoilRadius_pos : 0 < trefoilRadius := Real.rpow_pos_of_pos (by norm_num) _

lemma trefoilRadius_cube : trefoilRadius ^ 3 = 1/4 := by
  unfold trefoilRadius
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

lemma trefoilRadius_lt : trefoilRadius < 2/3 := by
  by_contra! h
  have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) h 3
  rw [trefoilRadius_cube] at h'
  norm_num at h'

lemma trefoilRadius_lt_one : trefoilRadius < 1 :=
  trefoilRadius_lt.trans (by norm_num)

noncomputable def torusTrefoil (t : _root_.Circle) : SupSphere :=
  ⟨((t.val)^3, (trefoilRadius : ℂ)*t.val^2), mem_sphere_zero_iff_norm.mpr (by
    have h := _root_.Circle.norm_coe t
    rw [Prod.norm_def, norm_pow, norm_mul, norm_pow, h, one_pow, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos trefoilRadius_pos,
      max_eq_left trefoilRadius_lt_one.le])⟩

lemma trefoil_recover (t : _root_.Circle) :
    (trefoilRadius : ℂ) * (torusTrefoil t).val.1 / (torusTrefoil t).val.2 = t.val := by
  change (trefoilRadius : ℂ) * t.val^3 / ((trefoilRadius : ℂ)*t.val^2) = t.val
  have hr : (trefoilRadius : ℂ) ≠ 0 := by exact_mod_cast trefoilRadius_pos.ne'
  have ht : t.val ≠ 0 := _root_.Circle.coe_ne_zero t
  field_simp [hr, ht]

lemma trefoil_embedding : Topology.IsEmbedding torusTrefoil := by
  have h : Continuous torusTrefoil :=
    ((continuous_subtype_val.pow 3).prodMk
      (continuous_const.mul (continuous_subtype_val.pow 2))).subtype_mk _
  have hi : Function.Injective torusTrefoil := by
    intro x y hxy
    apply Subtype.ext
    rw [← trefoil_recover x, hxy, trefoil_recover y]
  exact (h.isClosedEmbedding hi).isEmbedding

lemma supSphere_trefoil_coordinates (u : SupSphere) (hr : u.val.1 ^ 2 = 4 * u.val.2 ^ 3) :
    ‖u.val.1‖ = 1 ∧ ‖u.val.2‖ = trefoilRadius := by
  have hn := mem_sphere_zero_iff_norm.mp u.property
  rw [Prod.norm_def] at hn
  have h := congrArg norm hr
  rw [norm_pow, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num] at h
  have h₁ : ‖u.val.1‖ ≤ 1 := (le_max_left _ _).trans hn.le
  have h₂ : ‖u.val.2‖ ≤ 1 := (le_max_right _ _).trans hn.le
  have h₂' : ‖u.val.2‖ ≠ 1 := by
    intro he
    rw [he] at h
    have hb := pow_le_pow_left₀ (norm_nonneg u.val.1) h₁ 2
    rw [h] at hb
    norm_num at hb
  have h₁' : ‖u.val.1‖ = 1 := by
    rcases le_total ‖u.val.1‖ ‖u.val.2‖ with hle | hle
    · exact False.elim (h₂' ((max_eq_right hle).symm.trans hn))
    · exact (max_eq_left hle).symm.trans hn
  rw [h₁'] at h
  refine ⟨h₁', ?_⟩
  have he : ‖u.val.2‖^3 = trefoilRadius^3 := by rw [trefoilRadius_cube]; linarith
  exact (pow_left_inj₀ (norm_nonneg _) trefoilRadius_pos.le (by decide : (3:ℕ) ≠ 0)).mp he

lemma torusTrefoil_range (u : SupSphere) : u ∈ Set.range torusTrefoil ↔
    u.val.1^2 = 4*u.val.2^3 := by
  have hc : (trefoilRadius : ℂ)^3 = (1/4 : ℂ) := by
    rw [← Complex.ofReal_pow, trefoilRadius_cube]
    norm_num
  constructor
  · rintro ⟨t, rfl⟩
    change ((t.val)^3)^2 = 4 * ((trefoilRadius : ℂ)*t.val^2)^3
    rw [mul_pow, hc]
    ring
  · intro hu
    obtain ⟨h₁, h₂⟩ := supSphere_trefoil_coordinates u hu
    let r : ℂ := (trefoilRadius : ℂ) * u.val.1/u.val.2
    have hn : u.val.2 ≠ 0 := by
      intro he
      rw [he, norm_zero] at h₂
      exact trefoilRadius_pos.ne' h₂.symm
    have hr : (trefoilRadius : ℂ) ≠ 0 := by exact_mod_cast trefoilRadius_pos.ne'
    have hr1 : ‖r‖ = 1 := by
      dsimp [r]
      rw [norm_div, norm_mul, h₁, h₂, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos trefoilRadius_pos, mul_one, div_self trefoilRadius_pos.ne']
    let t : _root_.Circle := ⟨r, mem_sphere_zero_iff_norm.mpr hr1⟩
    have hpow : r^2 = u.val.2 / (trefoilRadius : ℂ) := by
      calc
        r^2 = ((trefoilRadius : ℂ)^2 * (4*u.val.2^3)) / u.val.2^2 := by
          dsimp [r]
          rw [div_pow, mul_pow, hu]
        _ = 4 * (trefoilRadius : ℂ)^2 * u.val.2 := by
          field_simp [hn]
        _ = u.val.2 / (trefoilRadius : ℂ) := by
          apply (eq_div_iff hr).mpr
          linear_combination (4*u.val.2) * hc
    have hpow3 : r^3 = u.val.1 := by
      rw [pow_succ, hpow]
      dsimp [r]
      field_simp [hn, hr]
    refine ⟨t, Subtype.ext (Prod.ext hpow3 ?_)⟩
    change (trefoilRadius : ℂ) * r^2 = u.val.2
    rw [hpow, mul_div_cancel₀ _ hr]

noncomputable def diskMobius (a w : ℂ) : ℂ := (w+a)/(1+star a*w)

lemma diskMobius_denom {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + star a*w ≠ 0 := by
  intro h
  have he : star a*w = -1 := by linear_combination h
  have hh := congrArg norm he
  rw [norm_mul, norm_star, norm_neg, norm_one] at hh
  have hle := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
  linarith

lemma diskMobius_boundary_identity (a w : ℂ) :
    Complex.normSq (1 + star a*w) - Complex.normSq (w+a) =
      (1-Complex.normSq a)*(1-Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

lemma diskMobius_norm_formula {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - ‖diskMobius a w‖^2 =
      (1-‖a‖^2)*(1-‖w‖^2)/‖1 + star a*w‖^2 := by
  have h := diskMobius_boundary_identity a w
  simp only [Complex.normSq_eq_norm_sq] at h
  have hn : ‖1 + star a*w‖ ≠ 0 := norm_ne_zero_iff.mpr (diskMobius_denom ha hw)
  unfold diskMobius
  rw [norm_div, div_pow, ← h]
  rw [sub_div, div_self (pow_ne_zero _ hn)]

lemma diskMobius_maps_disk {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖diskMobius a w‖ ≤ 1 := by
  have hh := diskMobius_norm_formula ha hw
  have h₁ : 0 ≤ 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]
  have h₂ : 0 ≤ 1 - ‖w‖^2 := by nlinarith [norm_nonneg w]
  have h := div_nonneg (mul_nonneg h₁ h₂) (sq_nonneg ‖1+star a*w‖)
  rw [← hh] at h
  nlinarith [norm_nonneg (diskMobius a w)]

lemma diskMobius_on_circle {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ = 1) :
    ‖diskMobius a w‖ = 1 := by
  have hh := diskMobius_norm_formula ha hw.le
  rw [hw] at hh
  norm_num at hh
  nlinarith [norm_nonneg (diskMobius a w)]

lemma diskMobius_neg_left_inv {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    diskMobius (-a) (diskMobius a w) = w := by
  have h₁ := diskMobius_denom ha hw
  have h₂ := diskMobius_denom (show ‖-a‖ < 1 by simpa using ha) (diskMobius_maps_disk ha hw)
  have hh : diskMobius a w + -a = w * (1 + star (-a)*diskMobius a w) := by
    simp only [diskMobius, star_neg]
    have hn' : 1 + w*star a ≠ 0 := by rwa [mul_comm w]
    field_simp [h₁, hn'] <;> ring
  exact (div_eq_iff h₂).mpr hh

lemma supSphere_coord_bounds (q : SupSphere) :
    ‖q.val.1‖ ≤ 1 ∧ ‖q.val.2‖ ≤ 1 := by
  have h := mem_sphere_zero_iff_norm.mp q.property
  rw [Prod.norm_def] at h
  exact max_le_iff.mp h.le

noncomputable def fiberMobius (a : ℂ → ℂ) (ha : ∀ z, ‖a z‖ < 1) (p : SupSphere) :
    SupSphere :=
  ⟨(p.val.1, diskMobius (a p.val.1) p.val.2),
    mem_sphere_zero_iff_norm.mpr (by
      have h := mem_sphere_zero_iff_norm.mp p.property
      rw [Prod.norm_def] at h ⊢
      rcases le_total ‖p.val.1‖ ‖p.val.2‖ with he | he
      · have hh : ‖p.val.2‖ = 1 := (max_eq_right he).symm.trans h
        rw [diskMobius_on_circle (ha _) hh, max_eq_right (supSphere_coord_bounds p).1]
      · have hh : ‖p.val.1‖ = 1 := (max_eq_left he).symm.trans h
        rw [hh, max_eq_left (diskMobius_maps_disk (ha _) (supSphere_coord_bounds p).2)])⟩

lemma continuous_fiberMobius (a : ℂ → ℂ) (ha : ∀ z, ‖a z‖ < 1) (hc : Continuous a) :
    Continuous (fiberMobius a ha) := by
  apply Continuous.subtype_mk
  have h₁ : Continuous (fun p : SupSphere => p.val.1) := continuous_subtype_val.fst
  have h₂ : Continuous (fun p : SupSphere => p.val.2) := continuous_subtype_val.snd
  have h₃ := hc.comp h₁
  have h₄ := continuous_star.comp h₃
  exact h₁.prodMk ((h₂.add h₃).div (continuous_const.add (h₄.mul h₂))
    (fun p => diskMobius_denom (ha _) (supSphere_coord_bounds p).2))

noncomputable def fiberMobiusHomeo (a : ℂ → ℂ) (ha : ∀ z, ‖a z‖ < 1) (hc : Continuous a) :
    SupSphere ≃ₜ SupSphere where
  toFun := fiberMobius a ha
  invFun := fiberMobius (fun z => -a z) (fun z => by simpa using ha z)
  left_inv p := Subtype.ext (Prod.ext rfl (diskMobius_neg_left_inv (ha _) (supSphere_coord_bounds p).2))
  right_inv p := Subtype.ext (Prod.ext rfl (by
    change diskMobius (a p.val.1) (diskMobius (-a p.val.1) p.val.2) = p.val.2
    simpa only [neg_neg] using diskMobius_neg_left_inv
      (show ‖-a p.val.1‖ < 1 by simpa using ha p.val.1) (supSphere_coord_bounds p).2))
  continuous_toFun := continuous_fiberMobius a ha hc
  continuous_invFun := continuous_fiberMobius _ _ hc.neg

def rightClip (e : ℝ) (z : ℂ) : ℂ := ⟨max e z.re, z.im⟩

lemma rightClip_eq {e : ℝ} {z : ℂ} (hz : e ≤ z.re) : rightClip e z = z := by
  apply Complex.ext
  · exact max_eq_right hz
  · rfl

lemma rightClip_re (e : ℝ) (z : ℂ) : e ≤ (rightClip e z).re := le_max_left _ _

lemma continuous_rightClip (e : ℝ) : Continuous (rightClip e) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.max Complex.continuous_re).prodMk Complex.continuous_im)

lemma continuous_arg_rightClip {e : ℝ} (he : 0 < e) :
    Continuous (Complex.arg ∘ rightClip e) :=
  Complex.continuousOn_arg.comp_continuous (continuous_rightClip e)
    (fun z => Or.inl (he.trans_le (rightClip_re e z)))

noncomputable def capRoot (z : ℂ) : _root_.Circle :=
  _root_.Circle.exp ((rightClip (1/2) z).arg / 3)

lemma continuous_capRoot : Continuous capRoot :=
  _root_.Circle.exp.continuous.comp ((continuous_arg_rightClip (by norm_num)).div_const 3)

lemma capRoot_cube (z : _root_.Circle) (hz : 1/2 ≤ (z.val : ℂ).re) :
    capRoot z.val ^ 3 = z := by
  unfold capRoot
  rw [rightClip_eq hz, ← _root_.Circle.exp_natCast_mul]
  norm_num
  simpa only [show (3 : ℝ) * (z.val.arg/3) = z.val.arg by ring] using _root_.Circle.exp_arg z

lemma capRoot_one : capRoot 1 = 1 := by
  have h : rightClip (1/2) (1 : ℂ) = 1 := rightClip_eq (by norm_num)
  rw [capRoot, h]
  simp

noncomputable def trefoilCenter (z : ℂ) : ℂ :=
  (trefoilRadius : ℂ) * (capRoot z).val^2

lemma trefoilCenter_norm (z : ℂ) : ‖trefoilCenter z‖ = trefoilRadius := by
  rw [trefoilCenter, norm_mul, norm_pow, _root_.Circle.norm_coe, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos trefoilRadius_pos]

lemma continuous_trefoilCenter : Continuous trefoilCenter :=
  continuous_const.mul ((continuous_subtype_val.comp continuous_capRoot).pow 2)

noncomputable def straightenCap : SupSphere ≃ₜ SupSphere :=
  fiberMobiusHomeo trefoilCenter (fun z => (trefoilCenter_norm z).trans_lt trefoilRadius_lt_one)
    continuous_trefoilCenter

def capModelNorth : SupSphere :=
  ⟨(1,0), mem_sphere_zero_iff_norm.mpr (by simp [Prod.norm_def])⟩

noncomputable def capFactor (p : SupSphere) : ℂ :=
  let a := trefoilCenter p.val.1
  let b := diskMobius a p.val.2
  (1 - star a * a) / (1 + star a * p.val.2) * (b^2 + b*a + a^2)

lemma continuous_capFactor : Continuous capFactor := by
  have h₁ : Continuous (fun p : SupSphere => p.val.1) := continuous_subtype_val.fst
  have h₂ : Continuous (fun p : SupSphere => p.val.2) := continuous_subtype_val.snd
  have ha := continuous_trefoilCenter.comp h₁
  have hs := continuous_star.comp ha
  have d := (continuous_const (y := (1 : ℂ))).add (hs.mul h₂)
  have hd (p : SupSphere) : 1 + star (trefoilCenter p.val.1) * p.val.2 ≠ 0 :=
    diskMobius_denom (by simp [trefoilCenter_norm, trefoilRadius_lt_one])
      (supSphere_coord_bounds p).2
  have hb := (h₂.add ha).div d hd
  exact ((continuous_const.sub (hs.mul ha)).div d hd).mul
    (((hb.pow 2).add (hb.mul ha)).add (ha.pow 2))

lemma capFactor_north_pos : 0 < (capFactor capModelNorth).re := by
  have h : 0 < 1 - trefoilRadius^2 := by nlinarith [trefoilRadius_pos, trefoilRadius_lt_one]
  change 0 < (((1 - star (trefoilCenter 1) * (trefoilCenter 1)) /
    (1 + star (trefoilCenter 1) * 0)) *
    ((diskMobius (trefoilCenter 1) 0)^2 +
      diskMobius (trefoilCenter 1) 0 * (trefoilCenter 1) + (trefoilCenter 1)^2)).re
  have hc : trefoilCenter 1 = (trefoilRadius : ℂ) := by
    simp [trefoilCenter, capRoot_one]
  rw [hc]
  simp only [diskMobius, zero_add, mul_zero, add_zero, div_one,
    Complex.star_def, Complex.conj_ofReal]
  have hrew : (1 - (trefoilRadius : ℂ) * (trefoilRadius : ℂ)) *
      ((trefoilRadius : ℂ)^2 + (trefoilRadius : ℂ)*trefoilRadius + (trefoilRadius : ℂ)^2) =
      ((3 * trefoilRadius^2 * (1-trefoilRadius^2) : ℝ) : ℂ) := by push_cast; ring
  rw [hrew, Complex.ofReal_re]
  exact mul_pos (mul_pos (by norm_num) (pow_pos trefoilRadius_pos _)) h

noncomputable def capHeight : ℝ := (capFactor capModelNorth).re / 2

lemma capHeight_pos : 0 < capHeight := half_pos capFactor_north_pos

def capNeighborhood : Set SupSphere :=
  {p | (1/2 : ℝ) < p.val.1.re ∧ ‖p.val.2‖ < 1/2 ∧ capHeight < (capFactor p).re}

lemma capNeighborhood_open : IsOpen capNeighborhood := by
  have h₁ : Continuous (fun p : SupSphere => p.val.1) := continuous_subtype_val.fst
  have h₂ : Continuous (fun p : SupSphere => p.val.2) := continuous_subtype_val.snd
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp h₁)).inter
    ((isOpen_lt h₂.norm continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_capFactor)))

lemma capNeighborhood_north : capModelNorth ∈ capNeighborhood := by
  exact ⟨by norm_num [capModelNorth], by norm_num [capModelNorth],
    half_lt_self capFactor_north_pos⟩

lemma capNeighborhood_unit (p : SupSphere) (hp : p ∈ capNeighborhood) :
    ‖p.val.1‖ = 1 := by
  have hm := mem_sphere_zero_iff_norm.mp p.property
  rw [Prod.norm_def] at hm
  rcases le_total ‖p.val.1‖ ‖p.val.2‖ with h | h
  · rw [max_eq_right h] at hm
    linarith [hp.2.1]
  · rwa [max_eq_left h] at hm

noncomputable def capDiscriminant (p : SupSphere) : ℂ :=
  (diskMobius (trefoilCenter p.val.1) p.val.2)^3 - p.val.1^2 / 4

lemma continuous_capDiscriminant : Continuous capDiscriminant := by
  have hm : Continuous (fun p : SupSphere => (straightenCap p).val.2) :=
    continuous_subtype_val.snd.comp straightenCap.continuous
  have h₁ : Continuous (fun p : SupSphere => p.val.1) := continuous_subtype_val.fst
  exact (hm.pow 3).sub ((h₁.pow 2).div_const 4)

lemma capDiscriminant_zero (p : SupSphere) :
    capDiscriminant p = 0 ↔ straightenCap p ∈ Set.range torusTrefoil := by
  rw [torusTrefoil_range, capDiscriminant, sub_eq_zero]
  change diskMobius (trefoilCenter p.val.1) p.val.2 ^ 3 = p.val.1^2 / 4 ↔
    p.val.1^2 = 4 * diskMobius (trefoilCenter p.val.1) p.val.2 ^ 3
  constructor
  · intro h
    linear_combination -4 * h
  · intro h
    linear_combination -h / 4

lemma center_cube_in_cap (p : SupSphere) (hp : p ∈ capNeighborhood) :
    trefoilCenter p.val.1 ^ 3 = p.val.1^2 / 4 := by
  let z : _root_.Circle := ⟨p.val.1, by
    change p.val.1 ∈ Metric.sphere (0 : ℂ) 1
    exact mem_sphere_zero_iff_norm.mpr (capNeighborhood_unit p hp)⟩
  have hz : (capRoot p.val.1).val ^ 3 = p.val.1 :=
    congrArg Subtype.val (capRoot_cube z (le_of_lt hp.1))
  have hc : (trefoilRadius : ℂ)^3 = (1/4 : ℂ) := by
    rw [← Complex.ofReal_pow, trefoilRadius_cube]
    norm_num
  unfold trefoilCenter
  rw [mul_pow, hc, ← pow_mul, show (2:ℕ) * 3 = 3*2 by decide, pow_mul, hz]
  ring

lemma capDiscriminant_factor (p : SupSphere) (hp : p ∈ capNeighborhood) :
    capDiscriminant p = p.val.2 * capFactor p := by
  let a := trefoilCenter p.val.1
  let b := diskMobius a p.val.2
  have hdenom : 1 + star a * p.val.2 ≠ 0 :=
    diskMobius_denom (by simp [a, trefoilCenter_norm, trefoilRadius_lt_one])
      (supSphere_coord_bounds p).2
  have he : b - a = p.val.2 * ((1 - star a * a) / (1 + star a * p.val.2)) := by
    unfold b diskMobius
    have hd : 1 + p.val.2 * star a ≠ 0 := by rwa [mul_comm p.val.2]
    field_simp [hdenom, hd] <;> ring
  change b^3 - p.val.1^2 / 4 =
    p.val.2 * (((1 - star a * a) / (1 + star a * p.val.2)) * (b^2+b*a+a^2))
  rw [← center_cube_in_cap p hp]
  change b^3 - a^3 = _
  linear_combination (b^2+b*a+a^2) * he

noncomputable def rawMeridian (p : SupSphere) : ℂ :=
  capDiscriminant p / rightClip capHeight (capFactor p)

lemma rawMeridian_denom (p : SupSphere) : rightClip capHeight (capFactor p) ≠ 0 := by
  intro hn
  have h := capHeight_pos.trans_le (rightClip_re capHeight (capFactor p))
  rw [hn, Complex.zero_re] at h
  exact lt_irrefl 0 h

lemma continuous_rawMeridian : Continuous rawMeridian :=
  continuous_capDiscriminant.div ((continuous_rightClip capHeight).comp continuous_capFactor)
    rawMeridian_denom

lemma rawMeridian_zero (p : SupSphere) :
    rawMeridian p = 0 ↔ straightenCap p ∈ Set.range torusTrefoil := by
  rw [rawMeridian, div_eq_zero_iff, or_iff_left (rawMeridian_denom p), capDiscriminant_zero]

lemma rawMeridian_in_cap (p : SupSphere) (hp : p ∈ capNeighborhood) :
    rawMeridian p = p.val.2 := by
  have h := rawMeridian_denom p
  rw [rightClip_eq hp.2.2.le] at h
  rw [rawMeridian, rightClip_eq hp.2.2.le, capDiscriminant_factor p hp, mul_div_cancel_right₀ _ h]

lemma cap_straight (p : SupSphere) (hp : p ∈ capNeighborhood) :
    straightenCap p ∈ Set.range torusTrefoil ↔ p.val.2 = 0 := by
  rw [← rawMeridian_zero, rawMeridian_in_cap p hp]

lemma cap_param (p : SupSphere) (hp : p ∈ capNeighborhood) (hw : p.val.2 = 0) :
    torusTrefoil (capRoot p.val.1) = straightenCap p := by
  apply Subtype.ext
  apply Prod.ext
  · let z : _root_.Circle := ⟨p.val.1, by
    change p.val.1 ∈ Metric.sphere (0 : ℂ) 1
    exact mem_sphere_zero_iff_norm.mpr (capNeighborhood_unit p hp)⟩
    exact congrArg Subtype.val (capRoot_cube z hp.1.le)
  · change trefoilCenter p.val.1 = diskMobius (trefoilCenter p.val.1) p.val.2
    simp [hw, diskMobius]

section Radial

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def normSphereMap (e : E ≃L[ℝ] F) (x : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : F) 1 :=
  have h : 0 < ‖e x.val‖ := norm_pos_iff.mpr
    (fun hx => by
      have hz : x.val = 0 := e.injective (hx.trans e.map_zero.symm)
      have hn := mem_sphere_zero_iff_norm.mp x.property
      simp [hz] at hn)
  ⟨‖e x.val‖⁻¹ • e x.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne'])⟩

lemma continuous_normSphereMap (e : E ≃L[ℝ] F) : Continuous (normSphereMap e) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun x : Metric.sphere (0 : E) 1 => e x.val) :=
    e.continuous.comp continuous_subtype_val
  refine ((h.norm.inv₀ ?_).smul h)
  intro x hx
  have hz : x.val = 0 := e.injective ((norm_eq_zero.mp hx).trans e.map_zero.symm)
  have hn := mem_sphere_zero_iff_norm.mp x.property
  simp [hz] at hn

lemma normSphereMap_symm (e : E ≃L[ℝ] F) (x : Metric.sphere (0 : E) 1) :
    normSphereMap e.symm (normSphereMap e x) = x := by
  have he : ‖e x.val‖ ≠ 0 := by
    intro h
    have hz : x.val = 0 := e.injective ((norm_eq_zero.mp h).trans e.map_zero.symm)
    have hn := mem_sphere_zero_iff_norm.mp x.property
    simp [hz] at hn
  apply Subtype.ext
  change ‖e.symm (‖e x.val‖⁻¹ • e x.val)‖⁻¹ • e.symm (‖e x.val‖⁻¹ • e x.val) = x.val
  rw [e.symm.map_smul, e.symm_apply_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mem_sphere_zero_iff_norm.mp x.property,
    mul_one, inv_inv, smul_smul, mul_inv_cancel₀ he, one_smul]

noncomputable def normSphereHomeo (e : E ≃L[ℝ] F) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1 :=
  ⟨⟨normSphereMap e, normSphereMap e.symm, normSphereMap_symm e,
    fun x => normSphereMap_symm e.symm x⟩, continuous_normSphereMap e,
    continuous_normSphereMap e.symm⟩

end Radial

def realCoordinates (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![p.1.re, p.1.im, p.2.re, p.2.im]

def complexCoordinates (p : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (⟨p 0,p 1⟩,⟨p 2,p 3⟩)

noncomputable def coordinates : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := realCoordinates
  invFun := complexCoordinates
  left_inv p := by
    apply Prod.ext <;> apply Complex.ext <;> rfl
  right_inv p := by
    ext i
    fin_cases i <;> rfl
  map_add' p q := by
    ext i
    fin_cases i <;> rfl
  map_smul' r p := by
    ext i
    fin_cases i <;> first
    | change (r • p.1).re = r * p.1.re; simp
    | change (r • p.1).im = r * p.1.im; simp
    | change (r • p.2).re = r * p.2.re; simp
    | change (r • p.2).im = r * p.2.im; simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi ?_)
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd
  continuous_invFun := by
    have h (i : Fin 4) : Continuous (fun p : EuclideanSpace ℝ (Fin 4) => p i) :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1))).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp ((h 2).prodMk (h 3)))

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma sphere_sq_sum (v : ThreeSphere) :
    v.val 0 ^ 2 + (v.val 1 ^ 2 + (v.val 2 ^ 2 + v.val 3 ^ 2)) = 1 := by
  have h := EuclideanSpace.norm_sq_eq v.val
  rw [mem_sphere_zero_iff_norm.mp v.property, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  linarith only [h]

lemma real_abs_le_one_of_sq {x : ℝ} (h : x^2 ≤ 1) : |x| ≤ 1 := by
  simpa only [sq_le_one_iff_abs_le_one] using h

lemma real_sq_le_one_of_abs {x : ℝ} (h : |x| ≤ 1) : x^2 ≤ 1 := by
  rwa [sq_le_one_iff_abs_le_one]

lemma sphere_zero_le (v : ThreeSphere) : |v.val 0| ≤ 1 := by
  have hsum := sphere_sq_sum v
  have h : v.val 0^2 ≤ 1 := by nlinarith [sq_nonneg (v.val 1), sq_nonneg (v.val 2), sq_nonneg (v.val 3)]
  simpa only [sq_le_one_iff_abs_le_one] using h

noncomputable def capWarpVec (a : ℝ) (v : ThreeSphere) : Vec 4 :=
  let d := 1 - a * v.val 0
  let c := Real.sqrt (1-a^2)
  WithLp.toLp 2 ![(v.val 0-a)/d, c * v.val 1 / d, c * v.val 2 / d, c * v.val 3 / d]

lemma capWarp_denom (a : ℝ) (ha : |a| < 1) (v : ThreeSphere) :
    0 < 1 - a*v.val 0 := by
  have h := sphere_zero_le v
  have he : a*v.val 0 ≤ |a| := calc
    _ ≤ |a*v.val 0| := le_abs_self _
    _ = |a| * |v.val 0| := abs_mul _ _
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    _ = |a| := mul_one _
  linarith

lemma capWarp_sqrt_pos {a : ℝ} (ha : |a| < 1) : 0 < Real.sqrt (1-a^2) := by
  have hp : a^2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg a]
  exact Real.sqrt_pos.mpr (sub_pos.mpr hp)

lemma capWarpVec_unit (a : ℝ) (ha : |a| < 1) (v : ThreeSphere) : ‖capWarpVec a v‖ = 1 := by
  have he : ‖capWarpVec a v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change ((v.val 0-a)/(1-a*v.val 0))^2 +
      (Real.sqrt (1-a^2) * v.val 1 / (1-a*v.val 0))^2 +
      (Real.sqrt (1-a^2) * v.val 2 / (1-a*v.val 0))^2 +
      (Real.sqrt (1-a^2) * v.val 3 / (1-a*v.val 0))^2 = 1
    simp only [div_pow, mul_pow, Real.sq_sqrt (by
      have h : a^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
      linarith : 0 ≤ 1 - a^2)]
    repeat rw [← add_div]
    apply (div_eq_iff (pow_ne_zero 2 (capWarp_denom a ha v).ne')).mpr
    linear_combination (1-a^2) * sphere_sq_sum v
  nlinarith [norm_nonneg (capWarpVec a v)]

noncomputable def capWarp (a : ℝ) (ha : |a| < 1) (q : ThreeSphere) : ThreeSphere :=
  ⟨capWarpVec a q, mem_sphere_zero_iff_norm.mpr (capWarpVec_unit a ha q)⟩

lemma capWarp_zero_coordinate (a : ℝ) (ha : |a| < 1) (q : ThreeSphere) :
    (capWarp a ha q).val 0 = (q.val 0-a)/(1-a*q.val 0) := rfl

lemma capWarp_one_coordinate (a : ℝ) (ha : |a| < 1) (q : ThreeSphere) :
    (capWarp a ha q).val 1 = Real.sqrt (1-a^2) * q.val 1/(1-a*q.val 0) := rfl

lemma capWarp_two_coordinate (a : ℝ) (ha : |a| < 1) (q : ThreeSphere) :
    (capWarp a ha q).val 2 = Real.sqrt (1-a^2) * q.val 2/(1-a*q.val 0) := rfl

lemma capWarp_three_coordinate (a : ℝ) (ha : |a| < 1) (q : ThreeSphere) :
    (capWarp a ha q).val 3 = Real.sqrt (1-a^2) * q.val 3/(1-a*q.val 0) := rfl

lemma capWarp_mul_denom (a : ℝ) (ha : |a| < 1) (q : ThreeSphere) :
    (1 - (-a) * (capWarp a ha q).val 0) * (1 - a * q.val 0) = 1-a^2 := by
  rw [capWarp_zero_coordinate]
  have h := (capWarp_denom a ha q).ne'
  field_simp [h] <;> ring

lemma capWarp_left_inv (a : ℝ) (ha : |a| < 1) (q : ThreeSphere) :
    capWarp (-a) (by simpa only [abs_neg] using ha) (capWarp a ha q) = q := by
  apply Subtype.ext
  ext i
  have hd₁ := (capWarp_denom a ha q).ne'
  have hd₂ := (capWarp_denom (-a) (by simpa only [abs_neg] using ha) (capWarp a ha q)).ne'
  have hd := capWarp_mul_denom a ha q
  have hs : Real.sqrt (1-a^2)^2 = 1-a^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg a]))
  fin_cases i
  · change (capWarp (-a) _ (capWarp a ha q)).val 0 = q.val 0
    rw [capWarp_zero_coordinate]
    have hz := capWarp_zero_coordinate a ha q
    apply (div_eq_iff hd₂).mpr
    rw [hz, neg_mul]
    have hc : 1 - q.val 0*a ≠ 0 := by rwa [mul_comm (q.val 0) a]
    field_simp [hd₁, hc] <;> ring
  · change (capWarp (-a) _ (capWarp a ha q)).val 1 = q.val 1
    rw [capWarp_one_coordinate, capWarp_one_coordinate, neg_sq, ← mul_div_assoc,
      ← mul_assoc, ← pow_two, div_div, mul_comm (1-a*q.val 0), hd, hs,
      mul_div_cancel_left₀]
    exact fun h => hd₁ ((mul_eq_zero.mp (hd.trans h)).resolve_left hd₂)
  · change (capWarp (-a) _ (capWarp a ha q)).val 2 = q.val 2
    rw [capWarp_two_coordinate, capWarp_two_coordinate, neg_sq, ← mul_div_assoc,
      ← mul_assoc, ← pow_two, div_div, mul_comm (1-a*q.val 0), hd, hs,
      mul_div_cancel_left₀]
    exact fun h => hd₁ ((mul_eq_zero.mp (hd.trans h)).resolve_left hd₂)
  · change (capWarp (-a) _ (capWarp a ha q)).val 3 = q.val 3
    rw [capWarp_three_coordinate, capWarp_three_coordinate, neg_sq, ← mul_div_assoc,
      ← mul_assoc, ← pow_two, div_div, mul_comm (1-a*q.val 0), hd, hs,
      mul_div_cancel_left₀]
    exact fun h => hd₁ ((mul_eq_zero.mp (hd.trans h)).resolve_left hd₂)

lemma continuous_capWarp (a : ℝ) (ha : |a| < 1) : Continuous (capWarp a ha) := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi ?_)
  intro i
  have h (i : Fin 4) : Continuous (fun p : ThreeSphere => p.val i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  have hd : Continuous (fun p : ThreeSphere => 1-a*p.val 0) :=
    continuous_const.sub (continuous_const.mul (h 0))
  have hn (p : ThreeSphere) : 1-a*p.val 0 ≠ 0 := (capWarp_denom a ha p).ne'
  fin_cases i
  · exact ((h 0).sub continuous_const).div hd hn
  · exact (continuous_const.mul (h 1)).div hd hn
  · exact (continuous_const.mul (h 2)).div hd hn
  · exact (continuous_const.mul (h 3)).div hd hn

lemma capWarp_right_inv (a : ℝ) (ha : |a| < 1) (q : ThreeSphere) :
    capWarp a ha (capWarp (-a) (by simpa only [abs_neg] using ha) q) = q := by
  have hn : |-a| < 1 := by simpa only [abs_neg] using ha
  simpa only [neg_neg] using capWarp_left_inv (-a) hn q

noncomputable def capWarpHomeo (a : ℝ) (ha : |a| < 1) : ThreeSphere ≃ₜ ThreeSphere where
  toFun := capWarp a ha
  invFun := capWarp (-a) (by simpa only [abs_neg] using ha)
  left_inv := capWarp_left_inv a ha
  right_inv := capWarp_right_inv a ha
  continuous_toFun := continuous_capWarp a ha
  continuous_invFun := continuous_capWarp _ _

noncomputable def sphereModel : SupSphere ≃ₜ ThreeSphere := normSphereHomeo coordinates

def axisPointModel (z : _root_.Circle) : SupSphere :=
  ⟨(z.val, 0), mem_sphere_zero_iff_norm.mpr (by simp [Prod.norm_def, _root_.Circle.norm_coe])⟩

noncomputable def axisPoint (z : _root_.Circle) : ThreeSphere := sphereModel (axisPointModel z)

def axis : Set ThreeSphere := {q | q.val 2 = 0 ∧ q.val 3 = 0}

def normalCoord (q : ThreeSphere) : ℂ := ⟨q.val 2, q.val 3⟩

lemma continuous_sphere_coord (i : Fin 4) : Continuous (fun p : ThreeSphere => p.val i) :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val

lemma continuous_normalCoord : Continuous normalCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_sphere_coord 2).prodMk (continuous_sphere_coord 3))

lemma normalCoord_zero (q : ThreeSphere) : normalCoord q = 0 ↔ q ∈ axis := by
  exact ⟨fun h => ⟨congrArg Complex.re h, congrArg Complex.im h⟩,
    fun h => Complex.ext h.1 h.2⟩

lemma axisPoint_val (z : _root_.Circle) :
    (axisPoint z).val = coordinates (z.val, 0) := by
  change ‖coordinates (z.val, 0)‖⁻¹ • coordinates (z.val, 0) = coordinates (z.val, 0)
  suffices h : ‖coordinates (z.val, 0)‖ = 1 by rw [h, inv_one, one_smul]
  have h : ‖coordinates (z.val, 0)‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change z.val.re^2 + z.val.im^2 + (0 : ℝ)^2 + 0^2 = 1
    have hh := Complex.normSq_eq_norm_sq z.val
    simp only [_root_.Circle.norm_coe, one_pow, Complex.normSq_apply] at hh
    nlinarith only [hh]
  nlinarith [norm_nonneg (coordinates (z.val, 0))]

lemma axisPoint_mem (z : _root_.Circle) : axisPoint z ∈ axis := by
  change (axisPoint z).val 2 = 0 ∧ (axisPoint z).val 3 = 0
  rw [axisPoint_val]
  exact ⟨rfl,rfl⟩

lemma axisPoint_exp_coord (t : ℝ) :
    (axisPoint (_root_.Circle.exp t)).val 0 = Real.cos t ∧
    (axisPoint (_root_.Circle.exp t)).val 1 = Real.sin t := by
  rw [axisPoint_val]
  change (Complex.exp ((t : ℂ) * Complex.I)).re = Real.cos t ∧
    (Complex.exp ((t : ℂ) * Complex.I)).im = Real.sin t
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add,and_self]

lemma axisPoint_arg_coord (z : _root_.Circle) :
    (axisPoint z).val 0 = Real.cos z.val.arg ∧ (axisPoint z).val 1 = Real.sin z.val.arg := by
  simpa only [_root_.Circle.exp_arg] using axisPoint_exp_coord z.val.arg

lemma axisPointModel_all (p : SupSphere) (h : p.val.2 = 0) :
    ∃ z : _root_.Circle, p = axisPointModel z := by
  have hp := mem_sphere_zero_iff_norm.mp p.property
  rw [Prod.norm_def, h, norm_zero, max_eq_left (norm_nonneg p.val.1)] at hp
  exact ⟨⟨p.val.1, by change p.val.1 ∈ Metric.sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hp⟩, Subtype.ext (Prod.ext rfl h)⟩

lemma sphereModel_normal (p : SupSphere) :
    normalCoord (sphereModel p) = (‖coordinates p.val‖⁻¹ : ℝ) • p.val.2 := by
  apply Complex.ext <;>
    change _ = _ <;> simp only [normalCoord, sphereModel, normSphereHomeo, normSphereMap,
      PiLp.smul_apply, Complex.smul_re, Complex.smul_im] <;> rfl

lemma sphereModel_scale_pos (p : SupSphere) : 0 < ‖coordinates p.val‖⁻¹ := by
  apply inv_pos.mpr
  apply norm_pos_iff.mpr
  intro h
  have hp : p.val = 0 := coordinates.injective (h.trans coordinates.map_zero.symm)
  have hn := mem_sphere_zero_iff_norm.mp p.property
  simp [hp] at hn

lemma capWarp_normal (a : ℝ) (ha : |a| < 1) (q : ThreeSphere) :
    normalCoord (capWarp a ha q) =
      (Real.sqrt (1-a^2)/(1-a*q.val 0) : ℝ) • normalCoord q := by
  apply Complex.ext
  · change (capWarp a ha q).val 2 =
      ((Real.sqrt (1-a^2)/(1-a*q.val 0) : ℝ) • normalCoord q).re
    rw [capWarp_two_coordinate, Complex.smul_re]
    change _ = _ * q.val 2
    rw [div_mul_eq_mul_div]
  · change (capWarp a ha q).val 3 =
      ((Real.sqrt (1-a^2)/(1-a*q.val 0) : ℝ) • normalCoord q).im
    rw [capWarp_three_coordinate, Complex.smul_im]
    change _ = _ * q.val 3
    rw [div_mul_eq_mul_div]

lemma exists_cap_threshold :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ q : ThreeSphere, c ≤ q.val 0 → sphereModel.symm q ∈ capNeighborhood := by
  let U := sphereModel.symm ⁻¹' capNeighborhood
  have hU : IsOpen U := capNeighborhood_open.preimage sphereModel.symm.continuous
  let N : ThreeSphere := axisPoint 1
  have hN : N ∈ U := by
    change sphereModel.symm (sphereModel (axisPointModel 1)) ∈ capNeighborhood
    rw [sphereModel.symm_apply_apply]
    exact capNeighborhood_north
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU N hN
  let c := max (1/2 : ℝ) (1 - ε^2/4)
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_left _ _)
  have hc₁ : c < 1 := max_lt_iff.mpr ⟨by norm_num, by nlinarith [sq_pos_of_pos hε]⟩
  refine ⟨c, hc₀, hc₁, ?_⟩
  intro q hq
  apply hball
  apply Metric.mem_ball.mpr
  have hdist : (dist q N)^2 = 2*(1-q.val 0) := by
    change (dist q.val N.val)^2 = _
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change (q.val 0 - N.val 0)^2 + (q.val 1 - N.val 1)^2 +
      (q.val 2 - N.val 2)^2 + (q.val 3 - N.val 3)^2 = _
    have hN₀ : N.val 0 = 1 := by
      change (axisPoint 1).val 0 = 1
      rw [axisPoint_val]
      rfl
    have hN₁ : N.val 1 = 0 := by
      change (axisPoint 1).val 1 = 0
      rw [axisPoint_val]
      rfl
    rw [hN₀, hN₁, (axisPoint_mem 1).1, (axisPoint_mem 1).2]
    linear_combination sphere_sq_sum q
  have hq' : 1-ε^2/4 ≤ q.val 0 := (le_max_right _ _).trans hq
  nlinarith [dist_nonneg (x := q) (y := N), sq_pos_of_pos hε]

lemma exists_cap_angle :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi/6 ∧
      ∀ q : ThreeSphere, Real.cos (3*α) ≤ q.val 0 → sphereModel.symm q ∈ capNeighborhood := by
  obtain ⟨c, c₀, c₁, hc⟩ := exists_cap_threshold
  let U : Set ℝ := {r | c < Real.cos (3*r)} ∩ Set.Iio (Real.pi/6)
  have ho : IsOpen U := (isOpen_lt continuous_const
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))).inter isOpen_Iio
  have h0 : (0 : ℝ) ∈ U := by
    refine ⟨?_, div_pos Real.pi_pos (by norm_num)⟩
    change c < Real.cos (3*0)
    simpa using c₁
  obtain ⟨ε, hε, hh⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hu : ε/2 ∈ U := hh (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith)
  exact ⟨ε/2, half_pos hε, hu.2, fun q hq => hc q (hu.1.le.trans hq)⟩

structure CapData where
  α : ℝ
  αpos : 0 < α
  αsmall : α < Real.pi/6
  region : ∀ q : ThreeSphere, Real.cos (3*α) ≤ q.val 0 → sphereModel.symm q ∈ capNeighborhood

lemma exists_cap_data : Nonempty CapData := by
  obtain ⟨α,hα,hsmall,h⟩ := exists_cap_angle
  exact ⟨⟨α,hα,hsmall,h⟩⟩

noncomputable def cutHeight (d : CapData) : ℝ := Real.cos (3*d.α)

lemma cutHeight_pos (d : CapData) : 0 < cutHeight d :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [d.αpos, Real.pi_pos], by linarith [d.αsmall]⟩

lemma cutHeight_lt (d : CapData) : |cutHeight d| < 1 := by
  rw [abs_of_pos (cutHeight_pos d)]
  simpa [cutHeight, Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (by linarith [d.αsmall,Real.pi_pos])
      (by linarith [d.αpos] : 0 < 3*d.α)

noncomputable def trefoilBeforeWarp (t : _root_.Circle) : ThreeSphere :=
  sphereModel (straightenCap.symm (torusTrefoil t))

noncomputable def warpedTrefoil (d : CapData) (t : _root_.Circle) : ThreeSphere :=
  capWarp (cutHeight d) (cutHeight_lt d) (trefoilBeforeWarp t)

noncomputable def trefoilAmbient (d : CapData) : SupSphere ≃ₜ ThreeSphere :=
  (straightenCap.symm.trans sphereModel).trans (capWarpHomeo (cutHeight d) (cutHeight_lt d))

lemma warpedTrefoil_embedding (d : CapData) : Topology.IsEmbedding (warpedTrefoil d) :=
  (trefoilAmbient d).isEmbedding.comp trefoil_embedding

lemma exp_small_beforeWarp (d : CapData) (t : ℝ) (ht : |t| ≤ d.α) :
    trefoilBeforeWarp (_root_.Circle.exp t) = axisPoint (_root_.Circle.exp (3*t)) := by
  let z := _root_.Circle.exp (3*t)
  let p := axisPointModel z
  have hz : cutHeight d ≤ (sphereModel p).val 0 := by
    change Real.cos (3*d.α) ≤ (axisPoint (_root_.Circle.exp (3*t))).val 0
    rw [(axisPoint_exp_coord (3*t)).1, ← Real.cos_abs (3*t), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [d.αsmall,Real.pi_pos]) (by linarith)
  have hp : p ∈ capNeighborhood := by
    have h := d.region (sphereModel p) hz
    simpa only [sphereModel.symm_apply_apply] using h
  have harg : z.val.arg = 3*t := _root_.Circle.arg_exp
    (by linarith [(abs_le.mp ht).1, d.αsmall, Real.pi_pos])
    (by linarith [(abs_le.mp ht).2, d.αsmall, Real.pi_pos])
  have hroot : capRoot p.val.1 = _root_.Circle.exp t := by
    change _root_.Circle.exp ((rightClip (1/2) z.val).arg/3) = _
    have hpz : (1/2 : ℝ) ≤ z.val.re := hp.1.le
    rw [rightClip_eq hpz, harg, mul_div_cancel_left₀ _ (by norm_num)]
  have hh := cap_param p hp rfl
  rw [hroot] at hh
  change sphereModel (straightenCap.symm (torusTrefoil (_root_.Circle.exp t))) = sphereModel p
  rw [hh, straightenCap.symm_apply_apply]

lemma beforeWarp_cap_arg (d : CapData) (t : _root_.Circle)
    (h : cutHeight d ≤ (trefoilBeforeWarp t).val 0) : |t.val.arg| ≤ d.α := by
  let p := straightenCap.symm (torusTrefoil t)
  have hp : p ∈ capNeighborhood := by
    have hh := d.region (trefoilBeforeWarp t) h
    change sphereModel.symm (sphereModel p) ∈ capNeighborhood at hh
    simpa only [sphereModel.symm_apply_apply] using hh
  have hw : p.val.2 = 0 := (cap_straight p hp).mp
    ⟨t, (straightenCap.apply_symm_apply (torusTrefoil t)).symm⟩
  obtain ⟨z,hz⟩ := axisPointModel_all p hw
  have hc : Real.cos (3*d.α) ≤ Real.cos z.val.arg := by
    change Real.cos (3*d.α) ≤ (sphereModel p).val 0 at h
    rw [hz] at h
    change Real.cos (3*d.α) ≤ (axisPoint z).val 0 at h
    rwa [(axisPoint_arg_coord z).1] at h
  have hsmall : |z.val.arg| ≤ 3*d.α := by
    by_contra! hh
    have harg := Complex.arg_mem_Ioc z.val
    have habs : |z.val.arg| ≤ Real.pi := abs_le.mpr ⟨harg.1.le,harg.2⟩
    have he := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [d.αpos] : 0 ≤ 3*d.α)
      habs hh
    rw [Real.cos_abs] at he
    exact (not_lt_of_ge hc) he
  have hroot : capRoot p.val.1 = _root_.Circle.exp (z.val.arg/3) := by
    change _root_.Circle.exp ((rightClip (1/2) p.val.1).arg/3) = _
    rw [rightClip_eq hp.1.le, hz]
    rfl
  have hrt : t = _root_.Circle.exp (z.val.arg/3) := trefoil_embedding.injective (by
    rw [← hroot, cap_param p hp hw, straightenCap.apply_symm_apply])
  rw [hrt, _root_.Circle.arg_exp]
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith
  · have h' := (abs_le.mp hsmall).1
    linarith [d.αsmall,Real.pi_pos]
  · have h' := (abs_le.mp hsmall).2
    linarith [d.αsmall,Real.pi_pos]

lemma beforeWarp_open_cap (d : CapData) (t : _root_.Circle) :
    cutHeight d < (trefoilBeforeWarp t).val 0 ↔ |t.val.arg| < d.α := by
  have hc (h : |t.val.arg| ≤ d.α) :
      (trefoilBeforeWarp t).val 0 = Real.cos (3*|t.val.arg|) := by
    have he := congrArg (fun q : ThreeSphere => q.val 0) (exp_small_beforeWarp d t.val.arg h)
    rw [_root_.Circle.exp_arg, (axisPoint_exp_coord _).1] at he
    rw [← Real.cos_abs (3*t.val.arg), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)] at he
    exact he
  constructor
  · intro h
    have he := beforeWarp_cap_arg d t h.le
    by_contra! hn
    rw [hc he, le_antisymm he hn] at h
    exact lt_irrefl _ h
  · intro h
    rw [hc h.le]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [d.αsmall,Real.pi_pos]) (by linarith)

lemma warpedTrefoil_lower_iff (d : CapData) (t : _root_.Circle) :
    (warpedTrefoil d t).val 0 ≤ 0 ↔ d.α ≤ |t.val.arg| := by
  change (capWarp (cutHeight d) (cutHeight_lt d) (trefoilBeforeWarp t)).val 0 ≤ 0 ↔ _
  rw [capWarp_zero_coordinate, div_le_iff₀ (capWarp_denom (cutHeight d) (cutHeight_lt d) _),
    zero_mul, sub_nonpos, ← not_lt, beforeWarp_open_cap, not_lt]

noncomputable def positiveAngle (θ : ℝ) : ℝ := if θ < 0 then θ+2*Real.pi else θ

lemma positiveAngle_mem (z : _root_.Circle) : positiveAngle z.val.arg ∈ Set.Ico 0 (2*Real.pi) := by
  have h := Complex.arg_mem_Ioc z.val
  unfold positiveAngle
  split_ifs with hh
  · exact ⟨by linarith [h.1, Real.pi_pos], by linarith⟩
  · exact ⟨le_of_not_gt hh, by linarith [h.2, Real.pi_pos]⟩

lemma exp_positiveAngle (z : _root_.Circle) : _root_.Circle.exp (positiveAngle z.val.arg) = z := by
  unfold positiveAngle
  split_ifs
  · rw [_root_.Circle.exp_add, _root_.Circle.exp_two_pi, mul_one, _root_.Circle.exp_arg]
  · exact _root_.Circle.exp_arg z

lemma positiveAngle_arc (d : CapData) (z : _root_.Circle) :
    positiveAngle z.val.arg ∈ Set.Icc d.α (2*Real.pi-d.α) ↔ d.α ≤ |z.val.arg| := by
  have h := Complex.arg_mem_Ioc z.val
  unfold positiveAngle
  split_ifs with hh
  · rw [abs_of_neg hh]
    constructor
    · intro he
      linarith [he.2]
    · intro he
      exact ⟨by linarith [h.1, d.αsmall, Real.pi_pos], by linarith⟩
  · rw [abs_of_nonneg (le_of_not_gt hh)]
    exact ⟨fun he => he.1, fun he => ⟨he, by linarith [h.2, d.αsmall,Real.pi_pos]⟩⟩

noncomputable def arcAngle (d : CapData) (s : I) : ℝ :=
    d.α+(2*Real.pi-2*d.α)*(s : ℝ)

lemma arcAngle_in (d : CapData) (s : I) : arcAngle d s ∈ Set.Icc d.α (2*Real.pi-d.α) := by
  have hcoef : 0 ≤ 2*Real.pi-2*d.α := by linarith [d.αsmall,Real.pi_pos]
  refine ⟨?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg hcoef s.property.1)
  · have h := mul_le_mul_of_nonneg_left s.property.2 hcoef
    change d.α+(2*Real.pi-2*d.α)*(s : ℝ) ≤ _
    linarith

lemma arcAngle_surj (d : CapData) {r : ℝ} (hr : r ∈ Set.Icc d.α (2*Real.pi-d.α)) :
    ∃ s : I, arcAngle d s = r := by
  have hpos : 0 < 2*Real.pi-2*d.α := by linarith [d.αsmall,Real.pi_pos]
  let s : I := ⟨(r-d.α)/(2*Real.pi-2*d.α),
    ⟨div_nonneg (sub_nonneg.mpr hr.1) hpos.le,
      (div_le_iff₀ hpos).mpr (by linarith [hr.2])⟩⟩
  refine ⟨s, ?_⟩
  change d.α+(2*Real.pi-2*d.α)*((r-d.α)/(2*Real.pi-2*d.α)) = r
  rw [mul_div_cancel₀ _ hpos.ne']
  ring

noncomputable def trefoilArc (d : CapData) (s : I) : ThreeSphere :=
  warpedTrefoil d (_root_.Circle.exp (arcAngle d s))

lemma trefoilArc_injective (d : CapData) : Function.Injective (trefoilArc d) := by
  intro s t h
  have he := (warpedTrefoil_embedding d).injective h
  have hinj := _root_.Circle.exp_injOn_Ico (a := 0) (b := 2*Real.pi) (by linarith)
  have hs (v : I) : arcAngle d v ∈ Set.Ico 0 (2*Real.pi) :=
    ⟨d.αpos.le.trans (arcAngle_in d v).1, by linarith [(arcAngle_in d v).2, d.αpos]⟩
  have hf := hinj (hs s) (hs t) he
  change d.α+(2*Real.pi-2*d.α)*(s : ℝ) = d.α+(2*Real.pi-2*d.α)*(t : ℝ) at hf
  have hcoef : 0 < 2*Real.pi-2*d.α := by linarith [d.αsmall,Real.pi_pos]
  exact Subtype.ext (mul_left_cancel₀ hcoef.ne' (add_left_cancel hf))

lemma continuous_trefoilArc (d : CapData) : Continuous (trefoilArc d) :=
  (warpedTrefoil_embedding d).continuous.comp (_root_.Circle.exp.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_subtype_val)))

lemma trefoilArc_range (d : CapData) :
    Set.range (trefoilArc d) = Set.range (warpedTrefoil d) ∩ {q | q.val 0 ≤ 0} := by
  have hinj := _root_.Circle.exp_injOn_Ico (a := 0) (b := 2*Real.pi) (by linarith)
  ext q
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨⟨_root_.Circle.exp (arcAngle d s),rfl⟩, ?_⟩
    change (warpedTrefoil d (_root_.Circle.exp (arcAngle d s))).val 0 ≤ 0
    rw [warpedTrefoil_lower_iff, ← positiveAngle_arc]
    let z := _root_.Circle.exp (arcAngle d s)
    have hs : arcAngle d s ∈ Set.Ico 0 (2*Real.pi) :=
      ⟨d.αpos.le.trans (arcAngle_in d s).1, by linarith [(arcAngle_in d s).2, d.αpos]⟩
    change positiveAngle z.val.arg ∈ _
    rw [hinj (positiveAngle_mem z) hs (exp_positiveAngle z)]
    exact arcAngle_in d s
  · rintro ⟨⟨z,rfl⟩,hz⟩
    have h : (warpedTrefoil d z).val 0 ≤ 0 := hz
    rw [warpedTrefoil_lower_iff, ← positiveAngle_arc] at h
    obtain ⟨s,hs⟩ := arcAngle_surj d h
    exact ⟨s, by unfold trefoilArc; rw [hs, exp_positiveAngle]⟩

abbrev PosHem := {q : ThreeSphere // 0 < q.val 0}

def attachOne (v : Vec 3) : Vec 4 := WithLp.toLp 2 (Fin.cons 1 v.ofLp)

lemma attachOne_ne_zero (v : Vec 3) : attachOne v ≠ 0 := by
  intro h
  have he := congrArg (fun w : Vec 4 => w 0) h
  change (1 : ℝ) = 0 at he
  exact one_ne_zero he

lemma attachOne_pos (v : Vec 3) : 0 < ‖attachOne v‖ := norm_pos_iff.mpr (attachOne_ne_zero v)

lemma continuous_attachOne : Continuous attachOne := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)

def tailVec (v : Vec 4) : Vec 3 := WithLp.toLp 2 (fun i => v i.succ)

lemma continuous_tailVec : Continuous tailVec := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  exact continuous_pi (fun i => (continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _))

noncomputable def posHemCoord (v : Vec 3) : PosHem :=
  ⟨⟨‖attachOne v‖⁻¹ • attachOne v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (attachOne_pos v)),
        inv_mul_cancel₀ (attachOne_pos v).ne'])⟩,
    by change 0 < ‖attachOne v‖⁻¹ * 1
       rw [mul_one]
       exact inv_pos.mpr (attachOne_pos v)⟩

lemma continuous_posHemCoord : Continuous posHemCoord := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  refine ((continuous_attachOne.norm.inv₀ ?_).smul continuous_attachOne)
  exact fun v => (attachOne_pos v).ne'

noncomputable def posHemBack (q : PosHem) : Vec 3 :=
  (q.val.val 0)⁻¹ • tailVec q.val.val

lemma continuous_posHemBack : Continuous posHemBack := by
  have hval : Continuous (fun q : PosHem => q.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hz : Continuous (fun q : PosHem => q.val.val 0) :=
    ((continuous_apply (0 : Fin 4)).comp (PiLp.continuous_ofLp 2 _)).comp hval
  exact (hz.inv₀ (fun q => q.property.ne')).smul (continuous_tailVec.comp hval)

lemma posHem_left (v : Vec 3) : posHemBack (posHemCoord v) = v := by
  ext i
  change (‖attachOne v‖⁻¹ * 1)⁻¹ * (‖attachOne v‖⁻¹ * v i) = v i
  simp only [mul_one, inv_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (attachOne_pos v).ne', one_mul]

lemma attachOne_posHemBack (q : PosHem) :
    attachOne (posHemBack q) = (q.val.val 0)⁻¹ • q.val.val := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 1 = (q.val.val 0)⁻¹ * q.val.val 0
    exact (inv_mul_cancel₀ q.property.ne').symm
  · rfl

lemma posHem_right (q : PosHem) : posHemCoord (posHemBack q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  change ‖attachOne (posHemBack q)‖⁻¹ • attachOne (posHemBack q) = q.val.val
  rw [attachOne_posHemBack, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr q.property),
    mem_sphere_zero_iff_norm.mp q.val.property, mul_one, inv_inv,
    smul_smul, mul_inv_cancel₀ q.property.ne', one_smul]

noncomputable def hemisphereChart : Vec 3 ≃ₜ PosHem :=
  ⟨⟨posHemCoord, posHemBack, posHem_left, posHem_right⟩,
    continuous_posHemCoord, continuous_posHemBack⟩

abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1

noncomputable def planeRotate {n : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons (Real.cos a * v 0 - Real.sin a * v 1)
    (Fin.cons (Real.sin a * v 0 + Real.cos a * v 1) (fun i => v i.succ.succ)))

lemma planeRotate_zero_coord {n : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin (n + 2))) :
    planeRotate a v 0 = Real.cos a * v 0 - Real.sin a * v 1 := rfl

lemma planeRotate_one_coord {n : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin (n + 2))) :
    planeRotate a v 1 = Real.sin a * v 0 + Real.cos a * v 1 := rfl

lemma planeRotate_succ_succ {n : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin (n + 2)))
    (i : Fin n) : planeRotate a v i.succ.succ = v i.succ.succ := rfl

lemma planeRotate_norm {n : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖planeRotate a v‖ = ‖v‖ := by
  have h : ‖planeRotate a v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ]
    change (planeRotate a v 0)^2 + ((planeRotate a v 1)^2 +
      ∑ i : Fin n, (planeRotate a v i.succ.succ)^2) =
      (v 0)^2 + ((v 1)^2 + ∑ i : Fin n, (v i.succ.succ)^2)
    simp only [planeRotate_zero_coord, planeRotate_one_coord, planeRotate_succ_succ]
    linear_combination ((v 0)^2 + (v 1)^2) * Real.sin_sq_add_cos_sq a
  nlinarith [norm_nonneg (planeRotate a v), norm_nonneg v]

lemma planeRotate_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2))) :
    planeRotate 0 v = v := by
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp [planeRotate_zero_coord]
  · change planeRotate 0 v 1 = v 1
    simp [planeRotate_one_coord]
  · exact planeRotate_succ_succ _ _ _

lemma planeRotate_neg_left_inv {n : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin (n + 2))) :
    planeRotate (-a) (planeRotate a v) = v := by
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp only [planeRotate_zero_coord, planeRotate_one_coord, Real.cos_neg, Real.sin_neg]
    linear_combination (v 0) * Real.sin_sq_add_cos_sq a
  · change planeRotate (-a) (planeRotate a v) 1 = v 1
    simp only [planeRotate_zero_coord, planeRotate_one_coord, Real.cos_neg, Real.sin_neg]
    linear_combination (v 1) * Real.sin_sq_add_cos_sq a
  · simp only [planeRotate_succ_succ]

lemma planeRotate_neg_right_inv {n : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin (n + 2))) :
    planeRotate a (planeRotate (-a) v) = v := by
  simpa only [neg_neg] using planeRotate_neg_left_inv (-a) v

lemma continuous_planeRotate (n : ℕ) : Continuous
    (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 2)) => planeRotate p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) => ℝ)).comp ?_
  apply continuous_pi
  intro i
  have hc (j : Fin (n + 2)) :
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 2)) => p.2 j) :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · change Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 2)) =>
      Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1)
    exact ((Real.continuous_cos.comp continuous_fst).mul (hc 0)).sub
      ((Real.continuous_sin.comp continuous_fst).mul (hc 1))
  · change Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 2)) =>
      Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1)
    exact ((Real.continuous_sin.comp continuous_fst).mul (hc 0)).add
      ((Real.continuous_cos.comp continuous_fst).mul (hc 1))
  · exact hc k.succ.succ

noncomputable def rotateSphere {n : ℕ} (a : ℝ) (v : Sphere n) : Sphere n :=
  ⟨planeRotate a v.val, mem_sphere_zero_iff_norm.mpr
    ((planeRotate_norm a v.val).trans (mem_sphere_zero_iff_norm.mp v.property))⟩

lemma rotateSphere_zero {n : ℕ} (v : Sphere n) : rotateSphere 0 v = v :=
  Subtype.ext (planeRotate_zero _)

lemma rotateSphere_neg_left_inv {n : ℕ} (a : ℝ) (v : Sphere n) :
    rotateSphere (-a) (rotateSphere a v) = v :=
  Subtype.ext (planeRotate_neg_left_inv _ _)

lemma rotateSphere_neg_right_inv {n : ℕ} (a : ℝ) (v : Sphere n) :
    rotateSphere a (rotateSphere (-a) v) = v :=
  Subtype.ext (planeRotate_neg_right_inv _ _)

lemma continuous_rotateSphere (n : ℕ) :
    Continuous (fun p : ℝ × Sphere n => rotateSphere p.1 p.2) :=
  ((continuous_planeRotate n).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

noncomputable def rotationTrace (n : ℕ) (a : ℝ) : (Sphere n × I) ≃ₜ (Sphere n × I) where
  toFun q := (rotateSphere (a * (q.2 : ℝ)) q.1, q.2)
  invFun q := (rotateSphere (-(a * (q.2 : ℝ))) q.1, q.2)
  left_inv q := Prod.ext (rotateSphere_neg_left_inv _ _) rfl
  right_inv q := Prod.ext (rotateSphere_neg_right_inv _ _) rfl
  continuous_toFun :=
    ((continuous_rotateSphere n).comp
       ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk
          continuous_fst)).prodMk continuous_snd
  continuous_invFun :=
    ((continuous_rotateSphere n).comp
       ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).neg.prodMk
          continuous_fst)).prodMk continuous_snd

lemma rotationTrace_zero (n : ℕ) (a : ℝ) (v : Sphere n) :
    rotationTrace n a (v, 0) = (v, 0) := by
  change (rotateSphere (a * 0) v, (0 : I)) = (v, 0)
  rw [mul_zero, rotateSphere_zero]

lemma rotationTrace_one (n : ℕ) (a : ℝ) (v : Sphere n) :
    rotationTrace n a (v, 1) = (rotateSphere a v, 1) := by
  change (rotateSphere (a * 1) v, (1 : I)) = (rotateSphere a v, 1)
  rw [mul_one]

lemma rotate_pi_involutive {n : ℕ} (v : Sphere n) :
    rotateSphere Real.pi (rotateSphere Real.pi v) = v := by
  apply Subtype.ext
  change planeRotate Real.pi (planeRotate Real.pi v.val) = v.val
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp [planeRotate_zero_coord, planeRotate_one_coord, Real.sin_pi, Real.cos_pi]
  · change planeRotate Real.pi (planeRotate Real.pi v.val) 1 = v.val 1
    simp [planeRotate_zero_coord, planeRotate_one_coord, Real.sin_pi, Real.cos_pi]
  · simp only [planeRotate_succ_succ]

section Restriction

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def nestedInter (S T : Set X) : (S ∩ T : Set X) ≃ₜ {x : S // x.val ∈ T} where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := by
    have h : Continuous (fun x : ↑(S ∩ T) => (⟨x.val,x.property.1⟩ : S)) :=
      continuous_subtype_val.subtype_mk _
    exact h.subtype_mk (fun x => x.property.2)
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun x => ⟨x.val.property,x.property⟩)

lemma nestedImage_mem {S : Set Y} (T : Set S) (y : ↑(Subtype.val '' T : Set Y)) :
    y.val ∈ S := by
  rcases y.property with ⟨x, _, hx⟩
  rw [← hx]
  exact x.property

lemma nestedImage_mem_inner {S : Set Y} (T : Set S) (y : ↑(Subtype.val '' T : Set Y)) :
    (⟨y.val,nestedImage_mem T y⟩ : S) ∈ T := by
  rcases y.property with ⟨x,hx,he⟩
  have h : x = ⟨y.val,nestedImage_mem T y⟩ := Subtype.ext he
  exact h ▸ hx

def nestedImage {S : Set Y} (T : Set S) :
    T ≃ₜ (Subtype.val '' T : Set Y) where
  toFun x := ⟨x.val.val, ⟨x.val,x.property,rfl⟩⟩
  invFun y := ⟨⟨y.val,nestedImage_mem T y⟩,nestedImage_mem_inner T y⟩
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk (nestedImage_mem T)).subtype_mk (nestedImage_mem_inner T)

lemma chart_agrees_on_open {A A' O : Set X} {B : Set Y} {x : X} {y : Y}
    (ch : HasPairChart A x B y) (hO : IsOpen O) (hxO : x ∈ O)
    (h : ∀ z ∈ O, z ∈ A ↔ z ∈ A') :
    HasPairChart A' x B y := by
  obtain ⟨U,V,hx,hy,hU,hV,e,he,hm⟩ := ch
  let W : Set V := {v | (e.symm v).val ∈ O}
  have hW : IsOpen W := hO.preimage (continuous_subtype_val.comp e.symm.continuous)
  have hw : ⟨y,hy⟩ ∈ W := by
    change (e.symm ⟨y,hy⟩).val ∈ O
    rw [← he, e.symm_apply_apply]
    exact hxO
  have he' (z : U) : z.val ∈ O ↔ (e z) ∈ W := by
    change z.val ∈ O ↔ (e.symm (e z)).val ∈ O
    rw [e.symm_apply_apply]
  let f := (nestedInter U O).trans ((e.subtype he').trans (nestedImage W))
  refine ⟨U ∩ O, Subtype.val '' W, ⟨hx,hxO⟩, ⟨⟨y,hy⟩,hw,rfl⟩, hU.inter hO,
    hV.isOpenMap_subtype_val W hW, f, ?_, ?_⟩
  · apply Subtype.ext
    change (e ⟨x,hx⟩).val = y
    exact congrArg (fun v : V => v.val) he
  · intro z
    have he' : (f z).val = (e ⟨z.val,z.property.1⟩).val := rfl
    rw [he', ← hm ⟨z.val,z.property.1⟩, h z.val z.property.2]

end Restriction

lemma continuous_fixed_rotation (n : ℕ) (a : ℝ) : Continuous (rotateSphere (n := n) a) := by
  have h : Continuous (fun q : Sphere n => (a,q)) := continuous_const.prodMk continuous_id
  change Continuous ((fun p : ℝ × Sphere n => rotateSphere (n := n) p.1 p.2) ∘
    (fun q : Sphere n => (a,q)))
  exact (continuous_rotateSphere n).comp h

noncomputable def sphereRotation (a : ℝ) : ThreeSphere ≃ₜ ThreeSphere where
  toFun := rotateSphere (n := 2) a
  invFun := rotateSphere (n := 2) (-a)
  left_inv := rotateSphere_neg_left_inv (n := 2) a
  right_inv := rotateSphere_neg_right_inv (n := 2) a
  continuous_toFun := continuous_fixed_rotation 2 a
  continuous_invFun := continuous_fixed_rotation 2 (-a)

lemma sphereRotation_axis (a : ℝ) (q : ThreeSphere) :
    sphereRotation a q ∈ axis ↔ q ∈ axis := Iff.rfl

lemma sphereRotation_axis_image (a : ℝ) : sphereRotation a '' axis = axis :=
  image_eq_of_mem_iff (sphereRotation a) (fun q => (sphereRotation_axis a q).symm)

lemma hemisphereChart_center (h : 0 < (axisPoint 1).val 0) :
    (hemisphereChart.symm ⟨axisPoint 1, h⟩) = 0 := by
  have hn : (axisPoint 1).val = WithLp.toLp 2 ![1, (0:ℝ), 0, 0] := by
    rw [axisPoint_val]
    rfl
  have htail (i : Fin 3) : (axisPoint 1).val i.succ = 0 := by
    rw [hn]
    fin_cases i <;> rfl
  ext i
  change ((axisPoint 1).val 0)⁻¹ * (axisPoint 1).val i.succ = 0
  rw [htail,mul_zero]

lemma axis_north_chart :
    HasPairChart axis (axisPoint 1) knotModel 0 := by
  let U : Set ThreeSphere := {q | 0 < q.val 0}
  have hx : axisPoint 1 ∈ U := by
    change 0 < (axisPoint 1).val 0
    rw [axisPoint_val]
    change (0:ℝ) < 1
    norm_num
  let h : U ≃ₜ (Set.univ : Set (Fin 3 → ℝ)) :=
    hemisphereChart.symm.trans ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.trans
      (Homeomorph.Set.univ _).symm)
  refine ⟨U, Set.univ, hx, Set.mem_univ _, isOpen_lt continuous_const (continuous_sphere_coord 0),
    isOpen_univ, h, ?_, ?_⟩
  · apply Subtype.ext
    change (EuclideanSpace.equiv (Fin 3) ℝ) (hemisphereChart.symm ⟨axisPoint 1,hx⟩) = _
    rw [hemisphereChart_center]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).map_zero
  · intro q
    change (q.val.val 2 = 0 ∧ q.val.val 3 = 0) ↔
      ((q.val.val 0)⁻¹ * q.val.val 2 = 0 ∧ (q.val.val 0)⁻¹ * q.val.val 3 = 0)
    have hn : q.val.val 0 ≠ 0 := ne_of_gt (show 0 < q.val.val 0 from q.property)
    simp only [mul_eq_zero, inv_eq_zero, or_iff_right hn]

lemma axis_rotation_point (a : ℝ) :
    sphereRotation a (axisPoint 1) = axisPoint (_root_.Circle.exp a) := by
  have h₀ : (axisPoint 1).val 0 = 1 := by rw [axisPoint_val]; rfl
  have h₁ : (axisPoint 1).val 1 = 0 := by rw [axisPoint_val]; rfl
  have ha := axisPoint_exp_coord a
  apply Subtype.ext
  ext i
  fin_cases i
  · change planeRotate a (axisPoint 1).val 0 = (axisPoint (_root_.Circle.exp a)).val 0
    rw [planeRotate_zero_coord, h₀,h₁,ha.1]
    ring
  · change planeRotate a (axisPoint 1).val 1 = (axisPoint (_root_.Circle.exp a)).val 1
    rw [planeRotate_one_coord, h₀,h₁,ha.2]
    ring
  · exact (axisPoint_mem 1).1.trans (axisPoint_mem (_root_.Circle.exp a)).1.symm
  · exact (axisPoint_mem 1).2.trans (axisPoint_mem (_root_.Circle.exp a)).2.symm

lemma axis_is_image {q : ThreeSphere} (hq : q ∈ axis) : ∃ z, q = axisPoint z := by
  let p := sphereModel.symm q
  have h : normalCoord (sphereModel p) = 0 := by
    rw [sphereModel.apply_symm_apply]
    exact (normalCoord_zero q).mpr hq
  rw [sphereModel_normal] at h
  have h' : p.val.2 = 0 := (smul_eq_zero.mp h).resolve_left (sphereModel_scale_pos p).ne'
  obtain ⟨z,hz⟩ := axisPointModel_all p h'
  exact ⟨z, (sphereModel.apply_symm_apply q).symm.trans (congrArg sphereModel hz)⟩

lemma axis_chart {q : ThreeSphere} (hq : q ∈ axis) :
    HasPairChart axis q knotModel 0 := by
  obtain ⟨z,rfl⟩ := axis_is_image hq
  have h := chart_source_image axis_north_chart (sphereRotation z.val.arg)
  rwa [sphereRotation_axis_image, axis_rotation_point, _root_.Circle.exp_arg] at h

lemma vec4_unit_of_sq_sum (v : Vec 4)
    (h : v 0 ^ 2 + (v 1 ^ 2 + (v 2 ^ 2 + v 3 ^ 2)) = 1) : ‖v‖ = 1 := by
  have e := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_four] at e
  simp only [Real.norm_eq_abs, sq_abs] at e
  nlinarith [norm_nonneg v]

lemma normalCoord_norm_sq (q : ThreeSphere) :
    ‖normalCoord q‖^2 = q.val 2^2 + q.val 3^2 := by
  rw [← Complex.normSq_eq_norm_sq, normalCoord, Complex.normSq_apply]
  ring

lemma sphere_coord_one_le (q : ThreeSphere) : |q.val 1| ≤ 1 := by
  have h : q.val 1^2 ≤ 1 := by
    nlinarith only [sphere_sq_sum q, sq_nonneg (q.val 0), sq_nonneg (q.val 2), sq_nonneg (q.val 3)]
  simpa only [sq_le_one_iff_abs_le_one] using h

lemma latitude_strict (q : ThreeSphere)
    (hne : q.val 0 = 0 → q ∉ axis) : |q.val 1| < 1 := by
  by_contra! hb
  have h : |q.val 1| = 1 := le_antisymm (sphere_coord_one_le q) hb
  have h₁ : q.val 1^2 = 1 := by rw [← sq_abs, h]; norm_num
  have hsum := sphere_sq_sum q
  have h₀ : q.val 0 = 0 := by nlinarith only [h₁, hsum, sq_nonneg (q.val 2), sq_nonneg (q.val 3)]
  have h₂ : q.val 2 = 0 := by nlinarith only [sq_nonneg (q.val 0), h₁, hsum, sq_nonneg (q.val 3)]
  have h₃ : q.val 3 = 0 := by nlinarith only [sq_nonneg (q.val 0), h₁, hsum, sq_nonneg (q.val 2)]
  exact hne h₀ ⟨h₂,h₃⟩

noncomputable def unitDirection (z : ℂ) (hz : z ≠ 0) : _root_.Circle :=
  ⟨‖z‖⁻¹ • z, by
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

lemma continuous_unitDirection {X : Type} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) : Continuous (fun x => unitDirection (f x) (hn x)) :=
  ((hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hf).subtype_mk _

lemma unitDirection_smul {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) (h : t • z ≠ 0) :
    unitDirection (t • z) h = unitDirection z hz := by
  apply Subtype.ext
  change ‖t • z‖⁻¹ • (t • z) = ‖z‖⁻¹ • z
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ ht.ne', mul_one]

lemma unitDirection_congr {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : z = w) :
    unitDirection z hz = unitDirection w hw := by subst w; rfl

abbrev Seam := {q : ThreeSphere // q.val 0 = 0 ∧ q ∉ axis}
abbrev Latitude := {v : ℝ // |v| < 1}

noncomputable def seamFillVec (t : ℝ) (u : _root_.Circle) : Vec 4 :=
  WithLp.toLp 2 ![0, t, Real.sqrt (1-t^2)*u.val.re, Real.sqrt (1-t^2)*u.val.im]

lemma latitude_sqrt_pos (t : Latitude) : 0 < Real.sqrt (1-t.val^2) :=
  capWarp_sqrt_pos t.property

noncomputable def seamFill (t : Latitude) (u : _root_.Circle) : Seam :=
  ⟨⟨seamFillVec t.val u, mem_sphere_zero_iff_norm.mpr (vec4_unit_of_sq_sum _ (by
      have he := Complex.normSq_eq_norm_sq u.val
      simp only [_root_.Circle.norm_coe, one_pow, Complex.normSq_apply] at he
      change (0:ℝ)^2 + (t.val^2 + ((Real.sqrt (1-t.val^2)*u.val.re)^2 +
        (Real.sqrt (1-t.val^2)*u.val.im)^2)) = 1
      simp only [mul_pow, Real.sq_sqrt (Real.sqrt_pos.mp (latitude_sqrt_pos t)).le]
      linear_combination (1-t.val^2)*he))⟩,
    ⟨rfl, by
      intro h
      have h₁ := (mul_eq_zero.mp h.1).resolve_left (latitude_sqrt_pos t).ne'
      have h₂ := (mul_eq_zero.mp h.2).resolve_left (latitude_sqrt_pos t).ne'
      exact _root_.Circle.coe_ne_zero u (Complex.ext h₁ h₂)⟩⟩

lemma seamFill_normal (t : Latitude) (u : _root_.Circle) :
    normalCoord (seamFill t u).val = (Real.sqrt (1-t.val^2) : ℝ) • u.val := by
  apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im] <;> rfl

lemma continuous_seamFill : Continuous (fun p : Latitude × _root_.Circle => seamFill p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi ?_)
  intro i
  have ht : Continuous (fun p : Latitude × _root_.Circle => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun p : Latitude × _root_.Circle => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hs := Real.continuous_sqrt.comp ((continuous_const (y := (1:ℝ))).sub (ht.pow 2))
  fin_cases i
  · exact continuous_const
  · exact ht
  · exact hs.mul (Complex.continuous_re.comp hu)
  · exact hs.mul (Complex.continuous_im.comp hu)

lemma seamFill_eq (q : Seam) :
    seamFill ⟨q.val.val 1, latitude_strict q.val (fun _ => q.property.2)⟩
      (unitDirection (normalCoord q.val) (fun h => q.property.2 ((normalCoord_zero _).mp h))) = q := by
  have hnorm : ‖normalCoord q.val‖ = Real.sqrt (1-q.val.val 1^2) := by
    have h := sphere_sq_sum q.val
    rw [q.property.1, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add,
      ← normalCoord_norm_sq] at h
    rw [← Real.sqrt_sq (norm_nonneg (normalCoord q.val))]
    congr 1
    linarith
  have hnn : ‖normalCoord q.val‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun h => q.property.2 ((normalCoord_zero _).mp h))
  have hnormal :
      normalCoord (seamFill ⟨q.val.val 1, latitude_strict q.val (fun _ => q.property.2)⟩
        (unitDirection (normalCoord q.val) (fun h => q.property.2 ((normalCoord_zero _).mp h)))).val =
      normalCoord q.val := by
    rw [seamFill_normal]
    change Real.sqrt (1-q.val.val 1^2) • (‖normalCoord q.val‖⁻¹ • normalCoord q.val) = _
    rw [← hnorm, smul_smul, mul_inv_cancel₀ hnn, one_smul]
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · exact q.property.1.symm
  · rfl
  · exact congrArg Complex.re hnormal
  · exact congrArg Complex.im hnormal

noncomputable def seamHomeo : (Latitude × _root_.Circle) ≃ₜ Seam where
  toFun p := seamFill p.1 p.2
  invFun q := (⟨q.val.val 1, latitude_strict q.val (fun _ => q.property.2)⟩,
    unitDirection (normalCoord q.val) (fun h => q.property.2 ((normalCoord_zero _).mp h)))
  left_inv p := by
    refine Prod.ext rfl ?_
    have ht := latitude_sqrt_pos p.1
    have h₀ : normalCoord (seamFill p.1 p.2).val ≠ 0 :=
      fun h => (seamFill p.1 p.2).property.2 ((normalCoord_zero _).mp h)
    change unitDirection (normalCoord (seamFill p.1 p.2).val) h₀ = p.2
    calc
      _ = unitDirection _ (smul_ne_zero ht.ne' p.2.coe_ne_zero) :=
        unitDirection_congr _ _ (seamFill_normal p.1 p.2)
      _ = unitDirection p.2.val p.2.coe_ne_zero :=
        unitDirection_smul p.2.coe_ne_zero ht _
      _ = _ := by
        apply Subtype.ext
        change ‖p.2.val‖⁻¹ • p.2.val = _
        rw [_root_.Circle.norm_coe, inv_one, one_smul]
  right_inv := seamFill_eq
  continuous_toFun := continuous_seamFill
  continuous_invFun :=
    ((continuous_sphere_coord 1).comp continuous_subtype_val).subtype_mk _ |>.prodMk
      (continuous_unitDirection (continuous_normalCoord.comp continuous_subtype_val) _)

def referenceK (d : CapData) : Set ThreeSphere := Set.range (warpedTrefoil d)

noncomputable def capModelAt (d : CapData) : ThreeSphere ≃ₜ SupSphere :=
  (capWarpHomeo (cutHeight d) (cutHeight_lt d)).symm.trans sphereModel.symm

lemma capModelAt_warp (d : CapData) (p : SupSphere) :
    capModelAt d (capWarp (cutHeight d) (cutHeight_lt d) (sphereModel p)) = p := by
  let e := capWarpHomeo (cutHeight d) (cutHeight_lt d)
  change sphereModel.symm (e.symm (e (sphereModel p))) = p
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

lemma warp_capModelAt (d : CapData) (q : ThreeSphere) :
    capWarp (cutHeight d) (cutHeight_lt d) (sphereModel (capModelAt d q)) = q := by
  exact (capModelAt d).symm_apply_apply q

lemma reference_mem_model (d : CapData) (q : ThreeSphere) :
    q ∈ referenceK d ↔ straightenCap (capModelAt d q) ∈ Set.range torusTrefoil := by
  have he (t : _root_.Circle) :
      straightenCap (capModelAt d (warpedTrefoil d t)) = torusTrefoil t := by
    change straightenCap (capModelAt d (capWarp (cutHeight d) (cutHeight_lt d)
      (sphereModel (straightenCap.symm (torusTrefoil t))))) = torusTrefoil t
    rw [capModelAt_warp, straightenCap.apply_symm_apply]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,(he t).symm⟩
  · rintro ⟨t,ht⟩
    exact ⟨t, (capModelAt d).injective (straightenCap.injective ((he t).trans ht))⟩

def capOpen (d : CapData) : Set ThreeSphere := capModelAt d ⁻¹' capNeighborhood

lemma capOpen_open (d : CapData) : IsOpen (capOpen d) :=
  capNeighborhood_open.preimage (capModelAt d).continuous

lemma capOpen_contains_upper (d : CapData) {q : ThreeSphere} (hq : 0 ≤ q.val 0) :
    q ∈ capOpen d := by
  let p := capModelAt d q
  have hw := warp_capModelAt d q
  rw [← hw, capWarp_zero_coordinate] at hq
  have h : cutHeight d ≤ (sphereModel p).val 0 := by
    rwa [le_div_iff₀ (capWarp_denom (cutHeight d) (cutHeight_lt d) _),
      zero_mul, sub_nonneg] at hq
  have hh := d.region (sphereModel p) h
  change p ∈ capNeighborhood
  simpa only [sphereModel.symm_apply_apply] using hh

lemma cap_normal_scale (d : CapData) (q : ThreeSphere) :
    ∃ c : ℝ, 0 < c ∧ normalCoord q = c • (capModelAt d q).val.2 := by
  let p := capModelAt d q
  let a := cutHeight d
  let u := sphereModel p
  let c := Real.sqrt (1-a^2)/(1-a*u.val 0)
  have hc : 0 < c := div_pos (capWarp_sqrt_pos (cutHeight_lt d))
    (capWarp_denom _ (cutHeight_lt d) _)
  refine ⟨c * ‖coordinates p.val‖⁻¹, mul_pos hc (sphereModel_scale_pos p), ?_⟩
  calc
    normalCoord q = normalCoord (capWarp a (cutHeight_lt d) u) :=
      congrArg normalCoord (warp_capModelAt d q).symm
    _ = c • normalCoord u := capWarp_normal a (cutHeight_lt d) u
    _ = _ := by rw [show u = sphereModel p from rfl, sphereModel_normal, smul_smul]

lemma cap_agrees_axis (d : CapData) (q : ThreeSphere) (hq : q ∈ capOpen d) :
    q ∈ referenceK d ↔ q ∈ axis := by
  obtain ⟨c,hc,he⟩ := cap_normal_scale d q
  rw [reference_mem_model, cap_straight _ hq, ← normalCoord_zero, he,
    smul_eq_zero, or_iff_right hc.ne']

noncomputable def capMeridian (d : CapData) : C(↑(referenceK d)ᶜ, _root_.Circle) where
  toFun q := unitDirection (rawMeridian (capModelAt d q.val))
    (fun h => q.property ((reference_mem_model d q.val).mpr ((rawMeridian_zero _).mp h)))
  continuous_toFun := continuous_unitDirection
    (continuous_rawMeridian.comp ((capModelAt d).continuous.comp continuous_subtype_val)) _

lemma capMeridian_in_cap (d : CapData) (q : ↑(referenceK d)ᶜ)
    (hq : q.val ∈ capOpen d) (hn : normalCoord q.val ≠ 0) :
    capMeridian d q = unitDirection (normalCoord q.val) hn := by
  obtain ⟨c,hc,he⟩ := cap_normal_scale d q.val
  have eM : rawMeridian (capModelAt d q.val) = (capModelAt d q.val).val.2 :=
    rawMeridian_in_cap _ hq
  have h₀ : rawMeridian (capModelAt d q.val) ≠ 0 := fun h =>
    q.property ((reference_mem_model d q.val).mpr ((rawMeridian_zero _).mp h))
  have h₁ : (capModelAt d q.val).val.2 ≠ 0 := eM ▸ h₀
  change unitDirection (rawMeridian (capModelAt d q.val)) h₀ = unitDirection (normalCoord q.val) hn
  calc
    _ = unitDirection _ h₁ := unitDirection_congr _ _ eM
    _ = unitDirection _ (smul_ne_zero hc.ne' h₁) := (unitDirection_smul h₁ hc _).symm
    _ = _ := unitDirection_congr _ _ he.symm

noncomputable def torusTranslateFun (s : _root_.Circle) (p : SupSphere) : SupSphere :=
  ⟨(s.val^3*p.val.1,s.val^2*p.val.2), by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖(s.val^3*p.val.1,s.val^2*p.val.2)‖ = 1
    rw [Prod.norm_def,norm_mul,norm_mul,norm_pow,norm_pow,_root_.Circle.norm_coe]
    simp only [one_pow,one_mul]
    exact mem_sphere_zero_iff_norm.mp p.property⟩

lemma torusTranslate_continuous (s : _root_.Circle) : Continuous (torusTranslateFun s) :=
  ((continuous_const.mul continuous_subtype_val.fst).prodMk
    (continuous_const.mul continuous_subtype_val.snd)).subtype_mk _

lemma torusTranslate_comp (s t : _root_.Circle) (p : SupSphere) :
    torusTranslateFun s (torusTranslateFun t p) = torusTranslateFun (s*t) p := by
  apply Subtype.ext
  change (s.val^3*(t.val^3*p.val.1),s.val^2*(t.val^2*p.val.2)) =
    ((s.val*t.val)^3*p.val.1,(s.val*t.val)^2*p.val.2)
  apply Prod.ext <;> dsimp <;> ring

lemma torusTranslate_one (p : SupSphere) : torusTranslateFun 1 p = p := by
  apply Subtype.ext
  change ((1:ℂ)^3*p.val.1,(1:ℂ)^2*p.val.2) = p.val
  simp

noncomputable def torusTranslate (s : _root_.Circle) : SupSphere ≃ₜ SupSphere where
  toFun := torusTranslateFun s
  invFun := torusTranslateFun s⁻¹
  left_inv p := by rw [torusTranslate_comp, inv_mul_cancel, torusTranslate_one]
  right_inv p := by rw [torusTranslate_comp, mul_inv_cancel, torusTranslate_one]
  continuous_toFun := torusTranslate_continuous s
  continuous_invFun := torusTranslate_continuous s⁻¹

lemma torusTranslate_onK (s t : _root_.Circle) :
    torusTranslate s (torusTrefoil t) = torusTrefoil (s*t) := by
  apply Subtype.ext
  change (s.val^3*t.val^3,s.val^2*((trefoilRadius : ℂ)*t.val^2)) =
    ((s.val*t.val)^3,(trefoilRadius : ℂ)*(s.val*t.val)^2)
  apply Prod.ext <;> dsimp <;> ring

lemma reference_charts (d : CapData) (q : ThreeSphere) (hq : q ∈ referenceK d) :
    HasPairChart (referenceK d) q knotModel 0 := by
  let q₀ := warpedTrefoil d 1
  have hq₀ : q₀ ∈ capOpen d := by
    apply capOpen_contains_upper
    change 0 ≤ (capWarp (cutHeight d) (cutHeight_lt d) (trefoilBeforeWarp 1)).val 0
    rw [capWarp_zero_coordinate]
    apply div_nonneg _ (capWarp_denom _ (cutHeight_lt d) _).le
    have h := exp_small_beforeWarp d 0 (by simp [d.αpos.le])
    simp only [_root_.Circle.exp_zero, mul_zero] at h
    rw [h, axisPoint_val]
    change 0 ≤ 1 - cutHeight d
    exact sub_nonneg.mpr (le_trans (le_abs_self _) (cutHeight_lt d).le)
  have haxis : q₀ ∈ axis := (cap_agrees_axis d q₀ hq₀).mp (Set.mem_range_self _)
  have hchart := chart_agrees_on_open (axis_chart haxis) (capOpen_open d) hq₀
    (fun x hx => (cap_agrees_axis d x hx).symm)
  obtain ⟨t,rfl⟩ := hq
  let e := ((trefoilAmbient d).symm.trans (torusTranslate t)).trans (trefoilAmbient d)
  have he₁ : e q₀ = warpedTrefoil d t := by
    change trefoilAmbient d (torusTranslate t ((trefoilAmbient d).symm
      (trefoilAmbient d (torusTrefoil 1)))) = trefoilAmbient d (torusTrefoil t)
    rw [Homeomorph.symm_apply_apply, torusTranslate_onK, mul_one]
  have e_apply (s : _root_.Circle) : e (warpedTrefoil d s) = warpedTrefoil d (t*s) := by
    change trefoilAmbient d (torusTranslate t ((trefoilAmbient d).symm
      (trefoilAmbient d (torusTrefoil s)))) = trefoilAmbient d (torusTrefoil (t*s))
    rw [Homeomorph.symm_apply_apply, torusTranslate_onK]
  have he₂ : e '' referenceK d = referenceK d := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨t*s,(e_apply s).symm⟩
    · rintro _ ⟨s,rfl⟩
      refine ⟨warpedTrefoil d (t⁻¹*s),Set.mem_range_self _,?_⟩
      rw [e_apply,← mul_assoc,mul_inv_cancel,one_mul]
  have hh := chart_source_image hchart e
  rwa [he₁,he₂] at hh

noncomputable def halfTurn : ThreeSphere ≃ₜ ThreeSphere := sphereRotation Real.pi

lemma halfTurn_zero (q : ThreeSphere) : (halfTurn q).val 0 = -q.val 0 := by
  change planeRotate Real.pi q.val 0 = _
  simp [planeRotate_zero_coord, Real.cos_pi, Real.sin_pi]

lemma halfTurn_one (q : ThreeSphere) : (halfTurn q).val 1 = -q.val 1 := by
  change planeRotate Real.pi q.val 1 = _
  simp [planeRotate_one_coord, Real.cos_pi, Real.sin_pi]

lemma halfTurn_normal (q : ThreeSphere) : normalCoord (halfTurn q) = normalCoord q := rfl

lemma halfTurn_inv (q : ThreeSphere) : halfTurn (halfTurn q) = q := rotate_pi_involutive q

noncomputable def endNorth : ThreeSphere := axisPoint (_root_.Circle.exp (Real.pi/2))
noncomputable def endSouth : ThreeSphere := axisPoint (_root_.Circle.exp (-(Real.pi/2)))

lemma endNorth_coord : endNorth.val 0 = 0 ∧ endNorth.val 1 = 1 := by
  simpa [endNorth,Real.cos_pi_div_two,Real.sin_pi_div_two] using axisPoint_exp_coord (Real.pi/2)

lemma endSouth_coord : endSouth.val 0 = 0 ∧ endSouth.val 1 = -1 := by
  simpa [endSouth,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two] using
    axisPoint_exp_coord (-(Real.pi/2))

lemma sphere_ext_normal {q r : ThreeSphere} (h₀ : q.val 0 = r.val 0)
    (h₁ : q.val 1 = r.val 1) (h₂ : normalCoord q = normalCoord r) : q = r := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact congrArg Complex.re h₂
  · exact congrArg Complex.im h₂

lemma halfTurn_endNorth : halfTurn endNorth = endSouth := by
  refine sphere_ext_normal ?_ ?_ ?_
  · rw [halfTurn_zero,endNorth_coord.1,endSouth_coord.1,neg_zero]
  · rw [halfTurn_one,endNorth_coord.2,endSouth_coord.2]
  · rw [halfTurn_normal]
    exact (((normalCoord_zero endNorth).mpr (axisPoint_mem _))).trans
      (((normalCoord_zero endSouth).mpr (axisPoint_mem _))).symm

lemma halfTurn_endSouth : halfTurn endSouth = endNorth := by
  rw [← halfTurn_endNorth, halfTurn_inv]

lemma seam_axis_endpoints (q : ThreeSphere) (h₀ : q.val 0 = 0) (hax : q ∈ axis) :
    q = endNorth ∨ q = endSouth := by
  have hs := sphere_sq_sum q
  rw [h₀,hax.1,hax.2] at hs
  have hsq : q.val 1^2 = 1 := by linarith only [hs]
  have hprod : (q.val 1 - 1)*(q.val 1 + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hprod with ha | hb
  · exact Or.inl (sphere_ext_normal (h₀.trans endNorth_coord.1.symm)
      ((sub_eq_zero.mp ha).trans endNorth_coord.2.symm)
      (((normalCoord_zero _).mpr hax).trans ((normalCoord_zero _).mpr (axisPoint_mem _)).symm))
  · exact Or.inr (sphere_ext_normal (h₀.trans endSouth_coord.1.symm)
      ((eq_neg_of_add_eq_zero_left hb).trans endSouth_coord.2.symm)
      (((normalCoord_zero _).mpr hax).trans ((normalCoord_zero _).mpr (axisPoint_mem _)).symm))

lemma arcEnd_formula (d : CapData) (s : ℝ) (hs : |s| = d.α) :
    let q := warpedTrefoil d (_root_.Circle.exp s)
    q.val 0 = 0 ∧ q ∈ axis ∧
      (0 < s → 0 < q.val 1) ∧ (s < 0 → q.val 1 < 0) := by
  let p := axisPoint (_root_.Circle.exp (3*s))
  have he : warpedTrefoil d (_root_.Circle.exp s) =
      capWarp (cutHeight d) (cutHeight_lt d) p := by
    unfold warpedTrefoil
    rw [exp_small_beforeWarp d s hs.le]
  change (warpedTrefoil d (_root_.Circle.exp s)).val 0 = 0 ∧
    warpedTrefoil d (_root_.Circle.exp s) ∈ axis ∧ _
  rw [he]
  have hp0 : p.val 0 = cutHeight d := by
    change (axisPoint (_root_.Circle.exp (3*s))).val 0 = _
    rw [(axisPoint_exp_coord _).1, ← Real.cos_abs (3*s), abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<3), hs]
    rfl
  have hp1 : p.val 1 = Real.sin (3*s) := (axisPoint_exp_coord _).2
  have hn : normalCoord p = 0 := (normalCoord_zero _).mpr (axisPoint_mem _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [capWarp_zero_coordinate,hp0,sub_self,zero_div]
  · rw [← normalCoord_zero, capWarp_normal, hn, smul_zero]
  · intro h
    rw [capWarp_one_coordinate,hp1]
    exact div_pos (mul_pos (capWarp_sqrt_pos (cutHeight_lt d))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [(abs_le.mp hs.le).2,d.αsmall,Real.pi_pos])))
        (capWarp_denom _ (cutHeight_lt d) _)
  · intro h
    rw [capWarp_one_coordinate,hp1]
    have hsin : Real.sin (3*s) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
      (by linarith [(abs_le.mp hs.le).1,d.αsmall,Real.pi_pos])
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (capWarp_sqrt_pos (cutHeight_lt d)) hsin)
      (capWarp_denom _ (cutHeight_lt d) _)

lemma trefoilArc_zero (d : CapData) : trefoilArc d 0 = endNorth := by
  have he : trefoilArc d 0 = warpedTrefoil d (_root_.Circle.exp d.α) := by
    change warpedTrefoil d (_root_.Circle.exp (d.α+(2*Real.pi-2*d.α)*0)) = _
    simp
  rw [he]
  have ha := arcEnd_formula d d.α (abs_of_pos d.αpos)
  rcases seam_axis_endpoints _ ha.1 ha.2.1 with h | h
  · exact h
  · have hh := ha.2.2.1 d.αpos
    rw [h,endSouth_coord.2] at hh
    norm_num at hh

lemma trefoilArc_one (d : CapData) : trefoilArc d 1 = endSouth := by
  have hAngle : d.α+(2*Real.pi-2*d.α)*1 = -d.α + 2*Real.pi := by ring
  have he : trefoilArc d 1 = warpedTrefoil d (_root_.Circle.exp (-d.α)) := by
    change warpedTrefoil d (_root_.Circle.exp (d.α+(2*Real.pi-2*d.α)*1)) = _
    rw [hAngle, _root_.Circle.exp_add, _root_.Circle.exp_two_pi, mul_one]
  rw [he]
  have ha := arcEnd_formula d (-d.α) (by simp [abs_of_pos d.αpos])
  rcases seam_axis_endpoints _ ha.1 ha.2.1 with h | h
  · have hh := ha.2.2.2 (neg_lt_zero.mpr d.αpos)
    rw [h,endNorth_coord.2] at hh
    norm_num at hh
  · exact h

lemma arc_lower (d : CapData) (t : I) : (trefoilArc d t).val 0 ≤ 0 :=
  ((trefoilArc_range d).le (Set.mem_range_self t)).2

lemma arc_seam (d : CapData) (t : I) (ht : (trefoilArc d t).val 0 = 0) :
    t = 0 ∨ t = 1 := by
  have hcap := capOpen_contains_upper d (show 0 ≤ (trefoilArc d t).val 0 by rw [ht])
  have haxis := (cap_agrees_axis _ _ hcap).mp
    (((trefoilArc_range d).le (Set.mem_range_self t)).1)
  rcases seam_axis_endpoints _ ht haxis with h | h
  · exact Or.inl ((trefoilArc_injective d) (h.trans (trefoilArc_zero d).symm))
  · exact Or.inr ((trefoilArc_injective d) (h.trans (trefoilArc_one d).symm))

lemma paramCircle_sq (p : S_mo_466946.Circle) : p.val 0^2 + p.val 1^2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq p.val
  rw [mem_sphere_zero_iff_norm.mp p.property, Fin.sum_univ_two] at h
  simp only [one_pow, Real.norm_eq_abs, sq_abs] at h
  exact h.symm

lemma param_halfTurn_zero (p : S_mo_466946.Circle) :
    (rotateSphere Real.pi p).val 0 = -p.val 0 := by
  change planeRotate Real.pi p.val 0 = _
  simp [planeRotate_zero_coord, Real.cos_pi, Real.sin_pi]

lemma param_halfTurn_one (p : S_mo_466946.Circle) :
    (rotateSphere Real.pi p).val 1 = -p.val 1 := by
  change planeRotate Real.pi p.val 1 = _
  simp [planeRotate_one_coord, Real.cos_pi, Real.sin_pi]

noncomputable def halfParam (p : S_mo_466946.Circle) : I :=
  ⟨(1-p.val 1)/2, by
    have h : p.val 1^2 ≤ 1 := by nlinarith only [paramCircle_sq p, sq_nonneg (p.val 0)]
    have hv := abs_le.mp (real_abs_le_one_of_sq h)
    constructor <;> linarith only [hv.1,hv.2]⟩

lemma continuous_halfParam : Continuous halfParam :=
  ((continuous_const.sub (((continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).comp
    continuous_subtype_val)).div_const 2).subtype_mk _

lemma halfParam_eq_of_coord {p q : S_mo_466946.Circle}
    (hp : 0 ≤ p.val 0) (hq : 0 ≤ q.val 0) (he : halfParam p = halfParam q) : p = q := by
  have hv : p.val 1 = q.val 1 := by
    have h := congrArg Subtype.val he
    change (1-p.val 1)/2 = (1-q.val 1)/2 at h
    linarith
  have hz : p.val 0 = q.val 0 := by
    have h := paramCircle_sq p
    rw [hv] at h
    nlinarith only [h,paramCircle_sq q,hp,hq]
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hz
  · exact hv

lemma halfParam_surj (t : I) :
    ∃ p : S_mo_466946.Circle, 0 ≤ p.val 0 ∧ halfParam p = t := by
  let y := 1 - 2*(t : ℝ)
  have hy : |y| ≤ 1 := abs_le.mpr
    ⟨by dsimp [y]; linarith [t.property.2], by dsimp [y]; linarith [t.property.1]⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (1-y^2),y]
  have hnorm : ‖v‖ = 1 := by
    have hs := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_two] at hs
    simp only [Real.norm_eq_abs,sq_abs] at hs
    change ‖v‖^2 = Real.sqrt (1-y^2)^2 + y^2 at hs
    rw [Real.sq_sqrt (sub_nonneg.mpr (real_sq_le_one_of_abs hy))] at hs
    nlinarith [norm_nonneg v]
  refine ⟨⟨v,mem_sphere_zero_iff_norm.mpr hnorm⟩,Real.sqrt_nonneg _, ?_⟩
  apply Subtype.ext
  change (1-y)/2 = (t : ℝ)
  dsimp [y]
  ring

lemma halfParam_flip (p : S_mo_466946.Circle) :
    halfParam (rotateSphere Real.pi p) = unitInterval.symm (halfParam p) := by
  apply Subtype.ext
  change (1-(rotateSphere Real.pi p).val 1)/2 = 1-(1-p.val 1)/2
  rw [param_halfTurn_one]
  ring

lemma halfParam_end_values (p : S_mo_466946.Circle) (hp : p.val 0 = 0) :
    halfParam p = 0 ∨ halfParam p = 1 := by
  have hs := paramCircle_sq p
  rw [hp,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hs
  have h : (p.val 1-1)*(p.val 1+1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · left
    apply Subtype.ext
    change (1-p.val 1)/2 = 0
    rw [sub_eq_zero.mp h]
    norm_num
  · right
    apply Subtype.ext
    change (1-p.val 1)/2 = 1
    rw [eq_neg_of_add_eq_zero_left h]
    norm_num

lemma double_seam_agreement (d : CapData) (p : S_mo_466946.Circle) (hp : p.val 0 = 0) :
    trefoilArc d (halfParam p) = halfTurn (trefoilArc d (halfParam (rotateSphere Real.pi p))) := by
  rcases halfParam_end_values p hp with h | h
  · rw [halfParam_flip,h,unitInterval.symm_zero,trefoilArc_zero,trefoilArc_one,halfTurn_endSouth]
  · rw [halfParam_flip,h,unitInterval.symm_one,trefoilArc_zero,trefoilArc_one,halfTurn_endNorth]

noncomputable def doubleKnot (d : CapData) (p : S_mo_466946.Circle) : ThreeSphere :=
  if 0 ≤ p.val 0 then trefoilArc d (halfParam p)
    else halfTurn (trefoilArc d (halfParam (rotateSphere Real.pi p)))

lemma continuous_doubleKnot (d : CapData) : Continuous (doubleKnot d) := by
  unfold doubleKnot
  refine continuous_if_le continuous_const ?_ (by exact
    ((continuous_trefoilArc d).comp continuous_halfParam).continuousOn) ?_ ?_
  · exact ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).comp
      continuous_subtype_val
  · exact (halfTurn.continuous.comp ((continuous_trefoilArc d).comp (continuous_halfParam.comp
      ((continuous_rotateSphere 0).comp (continuous_const.prodMk continuous_id))))).continuousOn
  · exact fun p h => double_seam_agreement d p h.symm

lemma doubleKnot_equivariant (d : CapData) (p : S_mo_466946.Circle) :
    doubleKnot d (rotateSphere Real.pi p) = halfTurn (doubleKnot d p) := by
  unfold doubleKnot
  rw [param_halfTurn_zero, rotate_pi_involutive]
  rcases lt_trichotomy 0 (p.val 0) with h | h | h
  · rw [if_neg (by linarith),if_pos h.le]
  · have hn := h.symm
    rw [if_pos (by rw [hn,neg_zero]), if_pos (by rw [hn])]
    have he := congrArg halfTurn (double_seam_agreement d p hn)
    rw [halfTurn_inv] at he
    exact he.symm
  · rw [if_pos (by linarith),if_neg (not_le_of_gt h),halfTurn_inv]

lemma doubleKnot_injective (d : CapData) : Function.Injective (doubleKnot d) := by
  intro p q he
  have pos_inj (p q : S_mo_466946.Circle) (hp : 0 ≤ p.val 0) (hq : 0 ≤ q.val 0)
      (he : doubleKnot d p = doubleKnot d q) : p = q := by
    exact halfParam_eq_of_coord hp hq ((trefoilArc_injective d) (by
        simpa only [doubleKnot, if_pos hp, if_pos hq] using he))
  have neg_conflict (p q : S_mo_466946.Circle) (hp : 0 ≤ p.val 0) (hq : q.val 0 < 0)
      (he : doubleKnot d p = doubleKnot d q) : False := by
    rw [doubleKnot, if_pos hp, doubleKnot, if_neg (not_le_of_gt hq)] at he
    have hr : (trefoilArc d (halfParam (rotateSphere Real.pi q))).val 0 = 0 := by
      have hh := congrArg (fun r : ThreeSphere => r.val 0) he
      rw [halfTurn_zero] at hh
      linarith [arc_lower d (halfParam p), arc_lower d (halfParam (rotateSphere Real.pi q))]
    have hlt : 0 < (rotateSphere Real.pi q).val 0 := by rw [param_halfTurn_zero]; linarith
    have hsq := paramCircle_sq (rotateSphere Real.pi q)
    have hs : (rotateSphere Real.pi q).val 1^2 = 1 := by
      rcases arc_seam d _ hr with h | h
      · have hh := congrArg Subtype.val h
        change (1-(rotateSphere Real.pi q).val 1)/2 = 0 at hh
        have hs : (rotateSphere Real.pi q).val 1 = 1 := by linarith
        rw [hs,one_pow]
      · have hh := congrArg Subtype.val h
        change (1-(rotateSphere Real.pi q).val 1)/2 = 1 at hh
        have hs : (rotateSphere Real.pi q).val 1 = -1 := by linarith
        rw [hs]
        norm_num
    nlinarith only [hsq,hs,sq_pos_of_pos hlt]
  by_cases hp : 0 ≤ p.val 0 <;> by_cases hq : 0 ≤ q.val 0
  · exact pos_inj p q hp hq he
  · exact (neg_conflict p q hp (lt_of_not_ge hq) he).elim
  · exact (neg_conflict q p hq (lt_of_not_ge hp) he.symm).elim
  · have h := pos_inj (rotateSphere Real.pi p) (rotateSphere Real.pi q)
      (by rw [param_halfTurn_zero]; linarith [lt_of_not_ge hp])
      (by rw [param_halfTurn_zero]; linarith [lt_of_not_ge hq])
      ((doubleKnot_equivariant d p).trans ((congrArg halfTurn he).trans (doubleKnot_equivariant d q).symm))
    simpa only [rotate_pi_involutive] using congrArg (rotateSphere Real.pi) h

def doubleSet (d : CapData) : Set ThreeSphere := Set.range (doubleKnot d)

lemma doubleSet_lower (d : CapData) (q : ThreeSphere) (hq : q.val 0 ≤ 0) :
    q ∈ doubleSet d ↔ q ∈ referenceK d := by
  constructor
  · rintro ⟨p,rfl⟩
    by_cases hp : 0 ≤ p.val 0
    · unfold doubleKnot
      rw [if_pos hp]
      exact ((trefoilArc_range d).le (Set.mem_range_self (halfParam p))).1
    · rw [doubleKnot,if_neg hp] at hq ⊢
      rw [halfTurn_zero] at hq
      let t := halfParam (rotateSphere Real.pi p)
      have hzero : (trefoilArc d t).val 0 = 0 := by
        linarith [arc_lower d t]
      change halfTurn (trefoilArc d t) ∈ referenceK d
      rcases arc_seam d t hzero with h | h
      · rw [h,trefoilArc_zero,halfTurn_endNorth,← trefoilArc_one d]
        exact ((trefoilArc_range d).le (Set.mem_range_self (1:I))).1
      · rw [h,trefoilArc_one,halfTurn_endSouth,← trefoilArc_zero d]
        exact ((trefoilArc_range d).le (Set.mem_range_self (0:I))).1
  · intro h
    obtain ⟨t,ht⟩ := ((trefoilArc_range d).ge ⟨h,hq⟩)
    obtain ⟨p,hp,hpt⟩ := halfParam_surj t
    exact ⟨p,by rw [doubleKnot,if_pos hp,hpt,ht]⟩

lemma doubleSet_symm (d : CapData) (q : ThreeSphere) :
    halfTurn q ∈ doubleSet d ↔ q ∈ doubleSet d := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨rotateSphere Real.pi p, ?_⟩
    rw [doubleKnot_equivariant,hp,halfTurn_inv]
  · rintro ⟨p,rfl⟩
    exact ⟨rotateSphere Real.pi p,doubleKnot_equivariant d p⟩

lemma doubleKnot_is_knot (d : CapData) : IsKnot (doubleKnot d) := by
  refine ⟨((continuous_doubleKnot d).isClosedEmbedding (doubleKnot_injective d)).isEmbedding, ?_⟩
  intro q hq
  have aux (q : ThreeSphere) (hq : q ∈ doubleSet d) (hn : q.val 0 < 0) :
      HasPairChart (doubleSet d) q knotModel 0 :=
    chart_agrees_on_open (reference_charts d q ((doubleSet_lower d q hn.le).mp hq))
      (isOpen_lt (continuous_sphere_coord 0) continuous_const) hn
      (fun y hy => (doubleSet_lower d y hy.le).symm)
  rcases lt_trichotomy (q.val 0) 0 with hn | hn | hn
  · exact aux q hq hn
  · let U := capOpen d ∩ halfTurn ⁻¹' capOpen d
    have hU : IsOpen U := (capOpen_open d).inter ((capOpen_open d).preimage halfTurn.continuous)
    have hu : q ∈ U := ⟨capOpen_contains_upper d (by rw [hn]),
      capOpen_contains_upper d (by rw [halfTurn_zero,hn,neg_zero])⟩
    have he (r : ThreeSphere) (hr : r ∈ U) : r ∈ doubleSet d ↔ r ∈ axis := by
      by_cases h : r.val 0 ≤ 0
      · exact (doubleSet_lower d r h).trans (cap_agrees_axis d r hr.1)
      · have hh : (halfTurn r).val 0 ≤ 0 := by rw [halfTurn_zero]; linarith [lt_of_not_ge h]
        rw [← doubleSet_symm d r, doubleSet_lower d _ hh, cap_agrees_axis d _ hr.2]
        exact sphereRotation_axis Real.pi r
    exact chart_agrees_on_open (axis_chart ((he q hu).mp hq)) hU hu (fun r hr => (he r hr).symm)
  · have hch := aux (halfTurn q) ((doubleSet_symm d q).mpr hq)
      (by rw [halfTurn_zero]; linarith)
    have hh := chart_source_image hch halfTurn
    rw [halfTurn_inv, image_eq_of_mem_iff halfTurn (fun q => (doubleSet_symm d q).symm)] at hh
    exact hh

section BasedMaps

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma map_based_comp (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) =
      (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) := by
  subst y
  subst z
  ext q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    simp only [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    rfl

lemma map_based_congr (f g : C(X,Y)) (h : f = g) {x : X} {y : Y}
    (hf : f x = y) (hg : g x = y) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by subst g; rfl

lemma homotopy_preserves_based_kernel (f : C(X,X)) {x : X} (hx : f x = x)
    (h : (ContinuousMap.id X).Homotopic f)
    {G : Type} [Group G] (ρ : FundamentalGroup X x →* G)
    (p : FundamentalGroup X x) :
    ρ (FundamentalGroup.mapOfEq f hx p) = 1 ↔ ρ p = 1 := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact homotopy_preserves_representation_kernel f hx h ρ p

lemma exists_dihedral_commutator {G : Type} [Group G]
    (ρ : G →* (DihedralGroup 3)ᵐᵒᵖ) (h : Function.Surjective ρ) :
    ∃ a b : G, ρ (a*b*a⁻¹*b⁻¹) ≠ 1 := by
  let u : (DihedralGroup 3)ᵐᵒᵖ := MulOpposite.op (DihedralGroup.r 1)
  let v : (DihedralGroup 3)ᵐᵒᵖ := MulOpposite.op (DihedralGroup.sr 0)
  obtain ⟨a, ha⟩ := h u
  obtain ⟨b, hb⟩ := h v
  refine ⟨a,b, ?_⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ha, hb]
  decide

lemma twisted_complement_obstruction {P A : Type} [TopologicalSpace P]
    [TopologicalSpace A] {p : P} {x : X} {y : Y}
    {a : A}
    (f : C(X,X)) (hf : f x = x)
    (r : C(X,Y)) (hr : r x = y)
    (i : C(P,X)) (hi : i p = x)
    (j : C(P,A)) (hj : j p = a)
    (s : C(A,Y)) (hs : s a = y)
    (hswap : r.comp (f.comp i) = s.comp j)
    (ρ : FundamentalGroup Y y →* (DihedralGroup 3)ᵐᵒᵖ)
    (hsurj : Function.Surjective
      (ρ.comp (FundamentalGroup.mapOfEq (r.comp i) ((congrArg r hi).trans hr))))
    (hab : ∀ u v : FundamentalGroup A a, u*v = v*u) :
    ¬ (ContinuousMap.id X).Homotopic f := by
  intro hh
  let R := ρ.comp (FundamentalGroup.mapOfEq r hr)
  let F := FundamentalGroup.mapOfEq f hf
  let J := FundamentalGroup.mapOfEq j hj
  let S := FundamentalGroup.mapOfEq s hs
  let I₀ := FundamentalGroup.mapOfEq i hi
  have hRI : ρ.comp (FundamentalGroup.mapOfEq (r.comp i) ((congrArg r hi).trans hr)) =
      R.comp I₀ := by rw [map_based_comp i r hi hr]; rfl
  rw [hRI] at hsurj
  obtain ⟨u,v,hn⟩ := exists_dihedral_commutator _ hsurj
  let c := u*v*u⁻¹*v⁻¹
  have hcomp : (R.comp (F.comp I₀)) = ρ.comp (S.comp J) := by
    have hp := (congrArg r ((congrArg f hi).trans hf)).trans hr
    have he : (r.comp (f.comp i)) p = y := hp
    have hq : (s.comp j) p = y := (congrArg s hj).trans hs
    have hmap := map_based_congr (r.comp (f.comp i)) (s.comp j) hswap he hq
    rw [map_based_comp (f.comp i) r ((congrArg f hi).trans hf) hr,
      map_based_comp i f hi hf, map_based_comp j s hj hs] at hmap
    exact (MonoidHom.comp_assoc _ _ _).symm.trans (congrArg (fun k => ρ.comp k) hmap)
  have hcJ : J c = 1 := by
    dsimp only [c]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      hab (J u) (J v), mul_inv_cancel_right, mul_inv_cancel]
  have hcF : R (F (I₀ c)) = 1 := by
    change (R.comp (F.comp I₀)) c = 1
    rw [hcomp]
    change ρ (S (J c)) = 1
    rw [hcJ, map_one, map_one]
  exact hn ((homotopy_preserves_based_kernel f hf hh R (I₀ c)).mp hcF)

end BasedMaps

lemma circle_group_comm (a : _root_.Circle) (u v : FundamentalGroup _root_.Circle a) :
    u*v = v*u := by
  let G := AddSubgroup.zmultiples (1 : ℝ)
  let p : ℝ → AddCircle (1:ℝ) := QuotientAddGroup.mk
  let e := AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 by norm_num)
  have h : IsAddQuotientCoveringMap p G := AddCircle.isAddQuotientCoveringMap_coe 1
  let hcover := (h.toMultiplicative p G).homeomorph_comp e
  obtain ⟨b,hb⟩ := hcover.toIsQuotientMap.surjective a
  let fiber : (e ∘ p) ⁻¹' {a} := ⟨b,hb⟩
  let fg := hcover.fundamentalGroupEquiv fiber
  apply fg.injective
  rw [map_mul,map_mul,mul_comm (fg u)]

noncomputable def latitudeInterp (a b : Latitude) (s : I) : Latitude :=
  ⟨(1-(s:ℝ))*a.val+(s:ℝ)*b.val, by
    have hs : 0 ≤ (s:ℝ) := s.property.1
    have ht : 0 ≤ 1-(s:ℝ) := sub_nonneg.mpr s.property.2
    have hsum : (1-(s:ℝ))*(1-|a.val|)+(s:ℝ)*(1-|b.val|) > 0 := by
      by_cases hz : (s:ℝ) = 0
      · rw [hz,sub_zero,one_mul,zero_mul,add_zero]
        exact sub_pos.mpr a.property
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ht (sub_nonneg.mpr a.property.le))
          (mul_pos (lt_of_le_of_ne hs (Ne.symm hz)) (sub_pos.mpr b.property))
    calc
      _ ≤ |(1-(s:ℝ))*a.val|+|(s:ℝ)*b.val| := abs_add_le _ _
      _ = (1-(s:ℝ))*|a.val|+(s:ℝ)*|b.val| := by
        rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg hs]
      _ < 1 := by nlinarith only [hsum]⟩

lemma continuous_latitudeInterp (a : Latitude) :
    Continuous (fun p : I × Latitude => latitudeInterp a p.2 p.1) := by
  apply Continuous.subtype_mk
  fun_prop

lemma seam_group_comm (a : Seam) (u v : FundamentalGroup Seam a) : u*v = v*u := by
  let b := seamHomeo.symm a
  let j : C(_root_.Circle,Seam) := ⟨seamFill b.1,
    continuous_seamFill.comp (continuous_const.prodMk continuous_id)⟩
  let r : C(Seam,_root_.Circle) := ⟨fun q => (seamHomeo.symm q).2,
    seamHomeo.symm.continuous.snd⟩
  have hleft (x : _root_.Circle) : r (j x) = x := by
    change (seamHomeo.symm (seamHomeo (b.1,x))).2 = x
    rw [seamHomeo.symm_apply_apply]
  have hbase : j b.2 = a := seamHomeo.apply_symm_apply a
  let H : (j.comp r).Homotopy (ContinuousMap.id Seam) :=
    ⟨⟨fun q => seamFill
      (latitudeInterp b.1 (seamHomeo.symm q.2).1 q.1) (seamHomeo.symm q.2).2,
      continuous_seamFill.comp (((continuous_latitudeInterp b.1).comp
        (continuous_fst.prodMk (seamHomeo.symm.continuous.fst.comp continuous_snd))).prodMk
        (seamHomeo.symm.continuous.snd.comp continuous_snd))⟩,
      ?_, ?_⟩
  · have hfixed (s : I) (x : _root_.Circle) : H (s,j x) = j x := by
      change seamFill (latitudeInterp b.1 (seamHomeo.symm (seamHomeo (b.1,x))).1 s)
        (seamHomeo.symm (seamHomeo (b.1,x))).2 = j x
      rw [seamHomeo.symm_apply_apply]
      congr 1
      apply Subtype.ext
      change (1-(s:ℝ))*b.1.val+(s:ℝ)*b.1.val = b.1.val
      ring
    have hc (u' v' : FundamentalGroup Seam (j b.2)) : u'*v' = v'*u' := by
      obtain ⟨u',rfl⟩ := induced_surjective j r hleft H hfixed b.2 u'
      obtain ⟨v',rfl⟩ := induced_surjective j r hleft H hfixed b.2 v'
      rw [← map_mul, ← map_mul, circle_group_comm b.2 u' v']
    rw [hbase] at hc
    exact hc u v
  · intro q
    change seamFill (latitudeInterp b.1 (seamHomeo.symm q).1 0) (seamHomeo.symm q).2 =
      seamFill b.1 (seamHomeo.symm q).2
    congr 1
    apply Subtype.ext
    change (1-0)*b.1.val+0*(seamHomeo.symm q).1.val = b.1.val
    ring
  · intro q
    change seamFill (latitudeInterp b.1 (seamHomeo.symm q).1 1) (seamHomeo.symm q).2 = q
    have he : latitudeInterp b.1 (seamHomeo.symm q).1 1 = (seamHomeo.symm q).1 := by
      apply Subtype.ext
      change (1-1)*b.1.val+1*(seamHomeo.symm q).1.val = (seamHomeo.symm q).1.val
      ring
    rw [he]
    exact seamHomeo.apply_symm_apply q

def cubicCoeff (p : ℂ × ℂ) : ℂ × ℂ := (p.1 ^ 3 + p.2 ^ 3, p.1 * p.2)

def cubicRegular : Set (ℂ × ℂ) := {u | u.1 ^ 2 ≠ 4 * u.2 ^ 3}

lemma cubic_regular_iff (p : ℂ × ℂ) : cubicCoeff p ∈ cubicRegular ↔ p.1 ^ 3 ≠ p.2 ^ 3 := by
  change (p.1 ^ 3 + p.2 ^ 3)^2 ≠ 4 * (p.1 * p.2)^3 ↔ p.1^3 ≠ p.2^3
  have h : (p.1 ^ 3 + p.2 ^ 3)^2 - 4 * (p.1 * p.2)^3 = (p.1^3 - p.2^3)^2 := by ring
  rw [← sub_ne_zero, h, pow_ne_zero_iff (by decide), sub_ne_zero]

lemma cubicCoeff_surjective : Function.Surjective cubicCoeff := by
  rintro ⟨u, v⟩
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (u^2 - 4*v^3) (n := 2) (by decide)
  let a := (u + d) / 2
  let b := (u - d) / 2
  have hab : a * b = v^3 := by
    dsimp [a, b]
    linear_combination -hd / 4
  have hsum : a + b = u := by dsimp [a, b]; ring
  have build (x y : ℂ) (hxy : x*y = v^3) (hxs : x+y = u) (hx : x ≠ 0) :
      ∃ p, cubicCoeff p = (u,v) := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 3) (by decide)
    have hnr : r ≠ 0 := fun hh => hx (by simpa [hh] using hr.symm)
    refine ⟨(r, v/r), Prod.ext ?_ ?_⟩
    · change r^3 + (v/r)^3 = u
      rw [div_pow, hr, ← hxy, mul_comm x y, mul_div_cancel_right₀ _ hx, hxs]
    · change r * (v / r) = v
      exact mul_div_cancel₀ _ hnr
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hu : u = 0 := by simpa [ha,hb] using hsum.symm
      have hv : v = 0 := by
        have : v^3 = 0 := by simpa [ha,hb] using hab.symm
        by_contra h
        exact pow_ne_zero 3 h this
      exact ⟨(0,0), by simp [cubicCoeff, hu, hv]⟩
    · exact build b a (by simpa [mul_comm] using hab) (by simpa [add_comm] using hsum) hb
  · exact build a b hab hsum ha

lemma continuous_cubicCoeff : Continuous cubicCoeff := by
  unfold cubicCoeff
  fun_prop

lemma cubicCoeff_norm_bound (p : ℂ × ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hp : ‖cubicCoeff p‖ ≤ r) : ‖p‖ ≤ 1 + r + r^3 := by
  have hN := hp
  rw [cubicCoeff, Prod.norm_def, max_le_iff] at hN
  have aux (x y : ℂ) (hx : ‖x^3+y^3‖ ≤ r) (hy : ‖x*y‖ ≤ r) :
      ‖x‖ ≤ 1 + r + r^3 := by
    by_cases hx1 : ‖x‖ ≤ 1
    · linarith [pow_nonneg hr 3]
    have hx1 : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx1)
    have hy1 : ‖y‖ ≤ r := by
      rw [norm_mul] at hy
      have hh := mul_le_mul_of_nonneg_right hx1 (norm_nonneg y)
      linarith
    have hsplit : x^3 = (x^3+y^3) - y^3 := by ring
    have htriangle := norm_sub_le (x^3+y^3) (y^3)
    rw [← hsplit, norm_pow, norm_pow] at htriangle
    have hpow := pow_le_pow_left₀ (norm_nonneg y) hy1 3
    have h₁ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_right hx1 (sq_nonneg ‖x‖)
    nlinarith [h₁, h₂]
  rw [Prod.norm_def, max_le_iff]
  exact ⟨aux p.1 p.2 hN.1 hN.2, aux p.2 p.1 (by simpa [add_comm] using hN.1)
    (by simpa [mul_comm] using hN.2)⟩

lemma cubicCoeff_proper : IsProperMap cubicCoeff := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_cubicCoeff, ?_⟩
  intro s hs
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℂ)).mp hs.isBounded
  have hs' : s ⊆ Metric.closedBall (0 : ℂ × ℂ) (max 0 r) :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  refine (isCompact_closedBall (0 : ℂ × ℂ) (1 + max 0 r + (max 0 r)^3)).of_isClosed_subset
    (hs.isClosed.preimage continuous_cubicCoeff) ?_
  intro x hx
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  exact cubicCoeff_norm_bound x _ (le_max_left _ _)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hs' hx)

noncomputable def omegaCube : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

lemma omegaCube_primitive : IsPrimitiveRoot omegaCube 3 := Complex.isPrimitiveRoot_exp 3 (by decide)

lemma omegaCube_ne_zero : omegaCube ≠ 0 := Complex.exp_ne_zero _

noncomputable def chi (i : ZMod 3) : ℂ := omegaCube ^ i.val

lemma chi_zero : chi 0 = 1 := by simp [chi]

lemma chi_nonzero (i : ZMod 3) : chi i ≠ 0 := pow_ne_zero _ omegaCube_ne_zero

lemma chi_cube (i : ZMod 3) : chi i ^ 3 = 1 := by
  unfold chi
  rw [← pow_mul, mul_comm, pow_mul, omegaCube_primitive.pow_eq_one, one_pow]

lemma chi_add (i j : ZMod 3) : chi (i+j) = chi i * chi j := by
  unfold chi
  rw [ZMod.val_add, ← pow_add]
  generalize i.val + j.val = n
  conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, omegaCube_primitive.pow_eq_one,
    one_pow, mul_one]

lemma chi_sub (i j : ZMod 3) : chi (i-j) = chi i * chi (-j) := by simpa only [sub_eq_add_neg] using chi_add i (-j)

lemma chi_negative_product (i : ZMod 3) : chi i * chi (-i) = 1 := by
  rw [← chi_add, add_neg_cancel, chi_zero]

lemma chi_surjective_roots {z : ℂ} (hz : z^3 = 1) : ∃ i : ZMod 3, chi i = z := by
  obtain ⟨j, hj, h⟩ := omegaCube_primitive.eq_pow_of_pow_eq_one hz
  exact ⟨j, by simpa [chi, ZMod.val_natCast, Nat.mod_eq_of_lt hj] using h⟩

lemma chi_injective_at_one {i : ZMod 3} (hi : chi i = 1) : i = 0 := by
  have h := omegaCube_primitive.dvd_of_pow_eq_one i.val hi
  have hlt := ZMod.val_lt i
  have hz : i.val = 0 := by omega
  exact (ZMod.val_eq_zero i).mp hz

abbrev CubicTotal := {p : ℂ × ℂ // p.1^3 ≠ p.2^3}

noncomputable def cubicMove (g : DihedralGroup 3) (p : ℂ × ℂ) : ℂ × ℂ :=
  match g with
  | .r i => (chi i * p.1, chi (-i) * p.2)
  | .sr i => (chi (-i) * p.2, chi i * p.1)

lemma cubicMove_comp (g h : DihedralGroup 3) (p : ℂ × ℂ) :
    cubicMove (g * h) p = cubicMove g (cubicMove h p) := by
  cases g <;> cases h <;>
    simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr, cubicMove, neg_add, neg_sub, chi_add, chi_sub] <;>
    apply Prod.ext <;> dsimp <;> ring

lemma cubicMove_one (p : ℂ × ℂ) : cubicMove 1 p = p := by
  rw [DihedralGroup.one_def]
  simp [cubicMove, chi_zero]

lemma cubicMove_coeff (g : DihedralGroup 3) (p : ℂ × ℂ) :
    cubicCoeff (cubicMove g p) = cubicCoeff p := by
  cases g with
  | r i =>
    apply Prod.ext
    · simp [cubicCoeff, cubicMove, mul_pow, chi_cube]
    · change (chi i * p.1)*(chi (-i)*p.2) = p.1 * p.2
      rw [mul_mul_mul_comm, chi_negative_product, one_mul]
  | sr i =>
    apply Prod.ext
    · simp [cubicCoeff, cubicMove, mul_pow, chi_cube, add_comm]
    · change (chi (-i)*p.2)*(chi i*p.1) = p.1 * p.2
      rw [mul_mul_mul_comm, mul_comm (chi (-i)), chi_negative_product, one_mul, mul_comm]

lemma cubicMove_continuous (g : DihedralGroup 3) : Continuous (cubicMove g) := by
  cases g with
  | r i => exact (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  | sr i => exact (continuous_const.mul continuous_snd).prodMk (continuous_const.mul continuous_fst)

noncomputable instance : MulAction (DihedralGroup 3) CubicTotal where
  smul g p := ⟨cubicMove g p.val, (cubic_regular_iff _).mp (by
    rw [cubicMove_coeff]
    exact (cubic_regular_iff _).mpr p.property)⟩
  one_smul p := Subtype.ext (cubicMove_one p.val)
  mul_smul g h p := Subtype.ext (cubicMove_comp g h p.val)

instance : ContinuousConstSMul (DihedralGroup 3) CubicTotal where
  continuous_const_smul g :=
    ((cubicMove_continuous g).comp continuous_subtype_val).subtype_mk _

lemma cubicMove_free (g : DihedralGroup 3) (p : CubicTotal) (h : g • p = p) : g = 1 := by
  have he : cubicMove g p.val = p.val := congrArg Subtype.val h
  cases g with
  | r i =>
    have either : chi i = 1 ∨ chi (-i) = 1 := by
      have hp : p.val.1 ≠ 0 ∨ p.val.2 ≠ 0 := by
        by_contra! hz
        exact p.property (by simp [hz.1, hz.2])
      rcases hp with h1 | h2
      · exact Or.inl (mul_right_cancel₀ h1 ((congrArg Prod.fst he).trans (one_mul _).symm))
      · exact Or.inr (mul_right_cancel₀ h2 ((congrArg Prod.snd he).trans (one_mul _).symm))
    rcases either with h1 | h2
    · rw [DihedralGroup.one_def, chi_injective_at_one h1]
    · have hi : i = 0 := neg_eq_zero.mp (chi_injective_at_one h2)
      rw [DihedralGroup.one_def, hi]
  | sr i =>
    exfalso
    have hh : chi (-i) * p.val.2 = p.val.1 := congrArg Prod.fst he
    apply p.property
    rw [← hh, mul_pow, chi_cube, one_mul]

lemma cubicMove_find_rotation (p q : CubicTotal) (h₁ : p.val.1^3 = q.val.1^3)
    (h₂ : p.val.2^3 = q.val.2^3) (hprod : p.val.1*p.val.2 = q.val.1*q.val.2) :
    ∃ i : ZMod 3, DihedralGroup.r i • q = p := by
  by_cases hq : q.val.1 = 0
  · have hp : p.val.1 = 0 := by
      by_contra h
      exact pow_ne_zero 3 h (by simpa [hq] using h₁)
    have hq₂ : q.val.2 ≠ 0 := by
      intro h
      exact q.property (by simp [hq, h])
    obtain ⟨i, hi⟩ := chi_surjective_roots
      (show (p.val.2/q.val.2)^3 = 1 by
        rw [div_pow, h₂, div_self (pow_ne_zero _ hq₂)])
    refine ⟨-i, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change chi (-i) * q.val.1 = p.val.1
      rw [hq, hp, mul_zero]
    · change chi (- -i) * q.val.2 = p.val.2
      rw [neg_neg, hi, div_mul_cancel₀ _ hq₂]
  · obtain ⟨i, hi⟩ := chi_surjective_roots
      (show (p.val.1/q.val.1)^3 = 1 by
        rw [div_pow, h₁, div_self (pow_ne_zero _ hq)])
    have h₃ : chi i * q.val.1 = p.val.1 := by rw [hi, div_mul_cancel₀ _ hq]
    refine ⟨i, Subtype.ext (Prod.ext h₃ ?_)⟩
    change chi (-i) * q.val.2 = p.val.2
    apply mul_left_cancel₀ (mul_ne_zero (chi_nonzero i) hq)
    calc
      (chi i * q.val.1) * (chi (-i) * q.val.2) = q.val.1 * q.val.2 := by
        rw [mul_mul_mul_comm, chi_negative_product, one_mul]
      _ = (chi i * q.val.1) * p.val.2 := by rw [h₃, hprod]

lemma cubicMove_find (p q : CubicTotal) (h : cubicCoeff p.val = cubicCoeff q.val) :
    ∃ g : DihedralGroup 3, g • q = p := by
  have hs : p.val.1^3 + p.val.2^3 = q.val.1^3 + q.val.2^3 := congrArg Prod.fst h
  have hm : p.val.1*p.val.2 = q.val.1*q.val.2 := congrArg Prod.snd h
  have hprod : p.val.1^3*p.val.2^3 = q.val.1^3*q.val.2^3 := by
    rw [← mul_pow, ← mul_pow, hm]
  have he : (p.val.1^3 - q.val.1^3) * (p.val.1^3 - q.val.2^3) = 0 := by
    linear_combination p.val.1^3 * hs - hprod
  rcases mul_eq_zero.mp he with h₁ | h₂
  · have h₁ := sub_eq_zero.mp h₁
    have h₂ : p.val.2^3 = q.val.2^3 := by rw [h₁] at hs; exact add_left_cancel hs
    obtain ⟨i, hi⟩ := cubicMove_find_rotation p q h₁ h₂ hm
    exact ⟨.r i, hi⟩
  · have h₂ := sub_eq_zero.mp h₂
    let q' : CubicTotal := DihedralGroup.sr (0 : ZMod 3) • q
    have hleft : q'.val.1 = q.val.2 := by change chi (-0) * q.val.2 = _; simp [chi_zero]
    have hright : q'.val.2 = q.val.1 := by change chi 0 * q.val.1 = _; simp [chi_zero]
    have h₁ : p.val.2^3 = q.val.1^3 := by
      rw [h₂, add_comm (q.val.1^3)] at hs
      exact add_left_cancel hs
    obtain ⟨i, hi⟩ := cubicMove_find_rotation p q' (by rw [hleft, h₂])
      (by rw [hright, h₁]) (by rw [hleft, hright, mul_comm q.val.2, hm])
    exact ⟨DihedralGroup.r i * DihedralGroup.sr 0, by simpa only [mul_smul] using hi⟩

def cubicCoverMap (p : CubicTotal) : cubicRegular :=
  ⟨cubicCoeff p.val, (cubic_regular_iff _).mpr p.property⟩

lemma cubicCoverMap_proper : IsProperMap cubicCoverMap := by
  let e : CubicTotal ≃ₜ {p : ℂ × ℂ // cubicCoeff p ∈ cubicRegular} :=
    (Homeomorph.refl _).subtype (fun p => (cubic_regular_iff p).symm)
  have h := (cubicCoeff_proper.restrictPreimage cubicRegular).comp e.isProperMap
  exact h

lemma cubicCoverMap_surj : Function.Surjective cubicCoverMap := by
  intro u
  obtain ⟨p, hp⟩ := cubicCoeff_surjective u.val
  exact ⟨⟨p, (cubic_regular_iff _).mp (hp ▸ u.property)⟩, Subtype.ext hp⟩

lemma cubicCover_disjoint (e : CubicTotal) :
    ∃ U ∈ nhds e, ∀ (g : DihedralGroup 3), ((fun x => g • x) '' U ∩ U).Nonempty → g = 1 := by
  let d := fun g : DihedralGroup 3 => dist (g • e) e / 2
  let U := {p : CubicTotal | ∀ g : DihedralGroup 3, g ≠ 1 →
    dist p e < d g ∧ dist (g • p) (g • e) < d g}
  have hU : U ∈ nhds e := by
    apply Filter.eventually_all.mpr
    intro g
    by_cases hg : g = 1
    · exact Filter.Eventually.of_forall (fun _ h => (h hg).elim)
    · have hd : 0 < d g := half_pos (dist_pos.mpr (fun h => hg (cubicMove_free g e h)))
      have ha : ∀ᶠ p in nhds e, dist p e < d g := Metric.ball_mem_nhds e hd
      have hb : ∀ᶠ p in nhds e, dist (g • p) (g • e) < d g :=
        (continuous_const_smul g).continuousAt.eventually
          (Metric.ball_mem_nhds (g • e) hd)
      exact (ha.and hb).mono (fun _ h _ => h)
  refine ⟨U, hU, ?_⟩
  intro g hg
  by_contra hne
  rcases hg with ⟨_, ⟨p, hp, rfl⟩, hgp⟩
  have h₁ := (hp g hne).2
  have h₂ := (hgp g hne).1
  have h₃ := dist_triangle (g • e) (g • p) e
  rw [dist_comm (g • e) (g • p)] at h₃
  dsimp [d] at h₁ h₂
  linarith

lemma cubicQuotientCover : IsQuotientCoveringMap cubicCoverMap (DihedralGroup 3) := by
  refine ⟨cubicCoverMap_proper.isClosedMap.isQuotientMap cubicCoverMap_proper.continuous
    cubicCoverMap_surj, inferInstance, ?_, cubicCover_disjoint⟩
  intro p q
  constructor
  · intro he
    exact cubicMove_find p q (congrArg Subtype.val he)
  · rintro ⟨g, rfl⟩
    exact Subtype.ext (cubicMove_coeff g q.val)

lemma joined_cubicTotal (p q : CubicTotal) : Joined p q := by
  let a := Polynomial.C p.val.1 + Polynomial.X * Polynomial.C (q.val.1 - p.val.1)
  let b := Polynomial.C p.val.2 + Polynomial.X * Polynomial.C (q.val.2 - p.val.2)
  let P : Polynomial ℂ := a^3 - b^3
  have he (z : ℂ) : P.eval z =
      (p.val.1 + z*(q.val.1-p.val.1))^3 - (p.val.2 + z*(q.val.2-p.val.2))^3 := by
    simp [P, a, b]
  have hP0 : P.eval 0 ≠ 0 := by simpa [he, sub_ne_zero] using p.property
  have hP1 : P.eval 1 ≠ 0 := by simpa [he, sub_ne_zero] using q.property
  have hne : P ≠ 0 := fun h => hP0 (by simp [h])
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  let B := {z | P.IsRoot z}ᶜ
  have hB : IsPathConnected B :=
    (Polynomial.finite_setOfPred_isRoot hne).countable.isPathConnected_compl_of_one_lt_rank hrank
  have b0 : (0 : ℂ) ∈ B := hP0
  have b1 : (1 : ℂ) ∈ B := hP1
  let f : B → CubicTotal :=
    fun z => ⟨(p.val.1 + z.val*(q.val.1-p.val.1), p.val.2 + z.val*(q.val.2-p.val.2)),
      fun hh => z.property ((he z.val).trans (sub_eq_zero.mpr hh))⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    fun_prop
  have hf0 : f ⟨0,b0⟩ = p := by
    apply Subtype.ext
    change (p.val.1 + 0 * (q.val.1 - p.val.1), p.val.2 + 0 * (q.val.2 - p.val.2)) = p.val
    simp
  have hf1 : f ⟨1,b1⟩ = q := by
    apply Subtype.ext
    change (p.val.1 + 1 * (q.val.1 - p.val.1), p.val.2 + 1 * (q.val.2 - p.val.2)) = q.val
    simp
  letI : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.mp hB
  obtain ⟨path⟩ := PathConnectedSpace.joined (⟨(0 : ℂ),b0⟩ : B) ⟨1,b1⟩
  exact ⟨(path.map hf).cast hf0.symm hf1.symm⟩

instance : PathConnectedSpace CubicTotal where
  nonempty := ⟨⟨(1, 0), by norm_num⟩⟩
  joined := joined_cubicTotal

theorem cubic_representation (x : cubicRegular) :
    ∃ ρ : FundamentalGroup cubicRegular x →* (DihedralGroup 3)ᵐᵒᵖ, Function.Surjective ρ := by
  obtain ⟨e, he⟩ := cubicCoverMap_surj x
  let ex : cubicCoverMap ⁻¹' {x} := ⟨e, he⟩
  exact ⟨cubicQuotientCover.fundamentalGroupToMulOpposite ex,
    cubicQuotientCover.fundamentalGroupToMulOpposite_surjective ex⟩

noncomputable def weightedRadius (u : ℂ × ℂ) : ℝ :=
  max (‖u.1‖ ^ (1/3 : ℝ)) (‖u.2‖ ^ (1/2 : ℝ))

def weightedScale (r : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  ((((r^3 : ℝ) : ℂ) * u.1), (((r^2 : ℝ) : ℂ) * u.2))

lemma continuous_weightedRadius : Continuous weightedRadius := by
  exact (continuous_fst.norm.rpow_const (fun _ => Or.inr (by norm_num))).max
    (continuous_snd.norm.rpow_const (fun _ => Or.inr (by norm_num)))

lemma continuous_weightedScale :
    Continuous (fun p : ℝ × (ℂ × ℂ) => weightedScale p.1 p.2) := by
  unfold weightedScale
  fun_prop

lemma weightedScale_one (u : ℂ × ℂ) : weightedScale 1 u = u := by simp [weightedScale]

lemma weightedScale_regular (u : cubicRegular) {r : ℝ} (hr : 0 < r) :
    weightedScale r u.val ∈ cubicRegular := by
  change ((((r^3 : ℝ) : ℂ) * u.val.1)^2) ≠ 4 * ((((r^2 : ℝ) : ℂ) * u.val.2)^3)
  push_cast
  intro h
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : (r : ℂ)^6 * (u.val.1^2 - 4*u.val.2^3) = 0 := by linear_combination h
  exact u.property (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)))

lemma weightedRadius_pos (u : cubicRegular) : 0 < weightedRadius u.val := by
  have hu : u.val.1 ≠ 0 ∨ u.val.2 ≠ 0 := by
    by_contra! h
    exact u.property (by simp [h.1, h.2])
  rcases hu with h | h
  · exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _).trans_le (le_max_left _ _)
  · exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _).trans_le (le_max_right _ _)

lemma weightedRadius_scale (u : ℂ × ℂ) {r : ℝ} (hr : 0 < r) :
    weightedRadius (weightedScale r u) = r * weightedRadius u := by
  simp only [weightedRadius, weightedScale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hr.le _)]
  rw [Real.mul_rpow (pow_nonneg hr.le _) (norm_nonneg _),
    Real.mul_rpow (pow_nonneg hr.le _) (norm_nonneg _),
    ← Real.rpow_natCast_mul hr.le 3, ← Real.rpow_natCast_mul hr.le 2]
  norm_num [mul_max_of_nonneg _ _ hr.le]

lemma weightedRadius_one_iff (u : ℂ × ℂ) : weightedRadius u = 1 ↔ ‖u‖ = 1 := by
  have eq_le (a : ℝ) (ha : 0 ≤ a) (p : ℝ) (hp : 0 < p) : a ^ p ≤ 1 ↔ a ≤ 1 := by
    nth_rw 1 [← Real.one_rpow p]
    constructor
    · exact fun h => le_of_not_gt fun hh => (not_lt_of_ge h) (Real.rpow_lt_rpow zero_le_one hh hp)
    · exact fun h => Real.rpow_le_rpow ha h hp.le
  have eq_lt (a : ℝ) (ha : 0 ≤ a) (p : ℝ) (hp : 0 < p) : a ^ p < 1 ↔ a < 1 := by
    nth_rw 1 [← Real.one_rpow p]
    constructor
    · exact fun h => lt_of_not_ge fun hh => (not_lt_of_ge
        (Real.rpow_le_rpow zero_le_one hh hp.le)) h
    · exact fun h => Real.rpow_lt_rpow ha h hp
  have hle : weightedRadius u ≤ 1 ↔ ‖u‖ ≤ 1 := by
    simp only [weightedRadius, Prod.norm_def, max_le_iff,
      eq_le _ (norm_nonneg _) _ (by norm_num : 0 < (1/3 : ℝ)),
      eq_le _ (norm_nonneg _) _ (by norm_num : 0 < (1/2 : ℝ))]
  have hlt : weightedRadius u < 1 ↔ ‖u‖ < 1 := by
    simp only [weightedRadius, Prod.norm_def, max_lt_iff,
      eq_lt _ (norm_nonneg _) _ (by norm_num : 0 < (1/3 : ℝ)),
      eq_lt _ (norm_nonneg _) _ (by norm_num : 0 < (1/2 : ℝ))]
  constructor
  · intro h
    exact le_antisymm (hle.mp h.le) (le_of_not_gt (fun hh => h.not_lt (hlt.mpr hh)))
  · intro h
    exact le_antisymm (hle.mpr h.le) (le_of_not_gt (fun hh => h.not_lt (hlt.mp hh)))

abbrev CubicSphere := {u : cubicRegular // ‖u.val‖ = 1}

def cubicSphereIncl : C(CubicSphere, cubicRegular) := ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def cubicNormalize : C(cubicRegular, CubicSphere) where
  toFun u :=
    let r := (weightedRadius u.val)⁻¹
    have hpos : 0 < r := inv_pos.mpr (weightedRadius_pos u)
    ⟨⟨weightedScale r u.val, weightedScale_regular u hpos⟩,
      (weightedRadius_one_iff _).mp (by
        rw [weightedRadius_scale _ hpos]
        exact inv_mul_cancel₀ (weightedRadius_pos u).ne')⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hc : Continuous (fun u : cubicRegular => weightedRadius u.val) :=
      continuous_weightedRadius.comp continuous_subtype_val
    exact continuous_weightedScale.comp
      ((hc.inv₀ (fun u => (weightedRadius_pos u).ne')).prodMk continuous_subtype_val)

lemma cubicLeftInverse : Function.LeftInverse cubicNormalize cubicSphereIncl := by
  intro u
  apply Subtype.ext
  apply Subtype.ext
  change weightedScale (weightedRadius u.val.val)⁻¹ u.val.val = u.val.val
  rw [(weightedRadius_one_iff _).mpr u.property, inv_one, weightedScale_one]

noncomputable def cubicRadialTime (p : I × cubicRegular) : ℝ :=
  (1 - (p.1 : ℝ)) * (weightedRadius p.2.val)⁻¹ + (p.1 : ℝ)

lemma cubicRadialTime_pos (p : I × cubicRegular) : 0 < cubicRadialTime p := by
  have hd := inv_pos.mpr (weightedRadius_pos p.2)
  have hs0 := p.1.property.1
  have hs1 := p.1.property.2
  unfold cubicRadialTime
  by_cases h : (p.1 : ℝ) = 1
  · simp [h]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hs1 h)) hd) hs0

lemma continuous_cubicRadialTime : Continuous cubicRadialTime := by
  unfold cubicRadialTime
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_weightedRadius.comp (continuous_subtype_val.comp continuous_snd)).inv₀
      (fun p => (weightedRadius_pos p.2).ne'))).add (continuous_subtype_val.comp continuous_fst)

noncomputable def cubicRadialHomotopy :
    (cubicSphereIncl.comp cubicNormalize).Homotopy (ContinuousMap.id cubicRegular) where
  toFun p := ⟨weightedScale (cubicRadialTime p) p.2.val,
    weightedScale_regular p.2 (cubicRadialTime_pos p)⟩
  continuous_toFun := (continuous_weightedScale.comp
    (continuous_cubicRadialTime.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left u := by
    apply Subtype.ext
    change weightedScale ((1 - 0) * (weightedRadius u.val)⁻¹ + 0) u.val =
      weightedScale (weightedRadius u.val)⁻¹ u.val
    simp
  map_one_left u := by
    apply Subtype.ext
    change weightedScale ((1 - 1) * (weightedRadius u.val)⁻¹ + 1) u.val = u.val
    simp [weightedScale_one]

lemma cubicRadial_fixed (s : I) (u : CubicSphere) :
    cubicRadialHomotopy (s, cubicSphereIncl u) = cubicSphereIncl u := by
  apply Subtype.ext
  change weightedScale ((1 - (s : ℝ)) * (weightedRadius u.val.val)⁻¹ + (s : ℝ)) u.val.val = _
  simp only [(weightedRadius_one_iff _).mpr u.property, inv_one, mul_one]
  rw [sub_add_cancel, weightedScale_one]
  rfl

abbrev RefComp (d : CapData) := ↑(referenceK d)ᶜ
abbrev LowerComp (d : CapData) := {q : RefComp d // q.val.val 0 ≤ 0}

def lowerToRef (d : CapData) : C(LowerComp d, RefComp d) :=
  ⟨Subtype.val,continuous_subtype_val⟩

lemma ref_upper_normal_ne (d : CapData) (q : RefComp d) (h : 0 ≤ q.val.val 0) :
    normalCoord q.val ≠ 0 := by
  intro hn
  exact q.property ((cap_agrees_axis d q.val (capOpen_contains_upper d h)).mpr
    ((normalCoord_zero q.val).mp hn))

def flattenCapVec (s : I) (q : ThreeSphere) : Vec 4 :=
  WithLp.toLp 2 ![(1-(s:ℝ))*q.val 0,q.val 1,q.val 2,q.val 3]

lemma continuous_flattenCapVec :
    Continuous (fun p : I × ThreeSphere => flattenCapVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi ?_)
  intro i
  have h (j : Fin 4) : Continuous (fun p : I × ThreeSphere => p.2.val j) :=
    (continuous_sphere_coord j).comp continuous_snd
  fin_cases i
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (h 0)
  · exact h 1
  · exact h 2
  · exact h 3

lemma flattenCapVec_ne (s : I) (q : ThreeSphere) (h : normalCoord q ≠ 0) :
    flattenCapVec s q ≠ 0 := by
  intro he
  apply h
  exact Complex.ext (congrArg (fun v : Vec 4 => v 2) he) (congrArg (fun v : Vec 4 => v 3) he)

lemma flattenCapVec_zero (q : ThreeSphere) : flattenCapVec 0 q = q.val := by
  ext i
  fin_cases i
  · change (1-0)*q.val 0 = q.val 0
    ring
  · rfl
  · rfl
  · rfl

lemma flattenCapVec_seam (s : I) (q : ThreeSphere) (h : q.val 0 = 0) :
    flattenCapVec s q = q.val := by
  ext i
  fin_cases i
  · change (1-(s:ℝ))*q.val 0 = q.val 0
    rw [h,mul_zero]
  · rfl
  · rfl
  · rfl

noncomputable def unitVec (v : Vec 4) : Vec 4 := ‖v‖⁻¹ • v

lemma unitVec_sphere {v : Vec 4} (h : v ≠ 0) : ‖unitVec v‖ = 1 := by
  rw [unitVec,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma unitVec_of_sphere (q : ThreeSphere) : unitVec q.val = q.val := by
  rw [unitVec,mem_sphere_zero_iff_norm.mp q.property,inv_one,one_smul]

lemma continuousOn_unitVec : ContinuousOn unitVec {v | v ≠ 0} :=
  (continuous_norm.continuousOn.inv₀ (fun _ h => norm_ne_zero_iff.mpr h)).smul
    continuous_id.continuousOn

noncomputable def moveRefVec (d : CapData) (p : I × RefComp d) : Vec 4 :=
  if p.2.val.val 0 ≤ 0 then p.2.val.val else unitVec (flattenCapVec p.1 p.2.val)

lemma continuous_moveRefVec (d : CapData) : Continuous (moveRefVec d) := by
  unfold moveRefVec
  refine continuous_if_le ((continuous_sphere_coord 0).comp
    (continuous_subtype_val.comp continuous_snd)) continuous_const ?_ ?_ ?_
  · exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
  · have h : Continuous (fun p : I × RefComp d => flattenCapVec p.1 p.2.val) :=
      continuous_flattenCapVec.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact continuousOn_unitVec.comp h.continuousOn (fun p hp =>
      flattenCapVec_ne _ _ (ref_upper_normal_ne d p.2 hp))
  · intro p hp
    rw [flattenCapVec_seam _ _ hp,unitVec_of_sphere]

lemma moveRefVec_unit (d : CapData) (p : I × RefComp d) : ‖moveRefVec d p‖ = 1 := by
  unfold moveRefVec
  split_ifs with h
  · exact mem_sphere_zero_iff_norm.mp p.2.val.property
  · exact unitVec_sphere (flattenCapVec_ne _ _ (ref_upper_normal_ne d p.2 (le_of_lt (lt_of_not_ge h))))

noncomputable def moveRefSphere (d : CapData) (p : I × RefComp d) : ThreeSphere :=
  ⟨moveRefVec d p,mem_sphere_zero_iff_norm.mpr (moveRefVec_unit d p)⟩

lemma moveRefSphere_avoids (d : CapData) (p : I × RefComp d) :
    moveRefSphere d p ∉ referenceK d := by
  by_cases h : p.2.val.val 0 ≤ 0
  · have he : moveRefSphere d p = p.2.val := Subtype.ext (if_pos h)
    rw [he]
    exact p.2.property
  · have hp := ref_upper_normal_ne d p.2 (le_of_lt (lt_of_not_ge h))
    let v := flattenCapVec p.1 p.2.val
    have hv : v ≠ 0 := flattenCapVec_ne _ _ hp
    have hn : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
    have hx : (moveRefSphere d p).val = ‖v‖⁻¹ • v := if_neg h
    have h0 : 0 ≤ (moveRefSphere d p).val 0 := by
      rw [hx]
      change 0 ≤ ‖v‖⁻¹ * ((1-(p.1:ℝ))*p.2.val.val 0)
      exact mul_nonneg hn.le (mul_nonneg (sub_nonneg.mpr p.1.property.2) (le_of_lt (lt_of_not_ge h)))
    have he : normalCoord (moveRefSphere d p) = ‖v‖⁻¹ • normalCoord p.2.val := by
      apply Complex.ext
      · change (moveRefSphere d p).val 2 = (‖v‖⁻¹ • normalCoord p.2.val).re
        rw [hx,Complex.smul_re]
        rfl
      · change (moveRefSphere d p).val 3 = (‖v‖⁻¹ • normalCoord p.2.val).im
        rw [hx,Complex.smul_im]
        rfl
    rw [cap_agrees_axis d _ (capOpen_contains_upper d h0),← normalCoord_zero,he]
    exact smul_ne_zero hn.ne' hp

noncomputable def moveRef (d : CapData) : C(I × RefComp d, RefComp d) :=
  ⟨fun p => ⟨moveRefSphere d p,moveRefSphere_avoids d p⟩,
    ((continuous_moveRefVec d).subtype_mk _).subtype_mk _⟩

lemma moveRef_zero (d : CapData) (q : RefComp d) : moveRef d (0,q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  change moveRefVec d (0,q) = q.val.val
  unfold moveRefVec
  split_ifs with h
  · rfl
  · rw [flattenCapVec_zero, unitVec_of_sphere]

lemma moveRef_fixed (d : CapData) (s : I) (q : LowerComp d) :
    moveRef d (s,q.val) = q.val := by
  apply Subtype.ext
  apply Subtype.ext
  exact if_pos q.property

lemma moveRef_one_lower (d : CapData) (q : RefComp d) : (moveRef d (1,q)).val.val 0 ≤ 0 := by
  change moveRefVec d (1,q) 0 ≤ 0
  unfold moveRefVec
  split_ifs with h
  · exact h
  · change ‖flattenCapVec 1 q.val‖⁻¹ * ((1-1)*q.val.val 0) ≤ 0
    simp

noncomputable def retractToLower (d : CapData) : C(RefComp d, LowerComp d) :=
  ⟨fun q => ⟨moveRef d (1,q),moveRef_one_lower d q⟩,
    ((moveRef d).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

lemma lower_pi_surjective (d : CapData) (x : LowerComp d) :
    Function.Surjective (FundamentalGroup.map (lowerToRef d) x) := by
  let g := lowerToRef d
  let r := retractToLower d
  have hr : Function.LeftInverse r g := fun q => Subtype.ext (moveRef_fixed d 1 q)
  let H : (ContinuousMap.id (RefComp d)).Homotopy (g.comp r) :=
    ⟨moveRef d,moveRef_zero d,fun _ => rfl⟩
  exact induced_surjective g r hr H.symm (fun s q => moveRef_fixed d (unitInterval.symm s) q) x

noncomputable def refCubicEquivalent (d : CapData) : RefComp d ≃ₜ CubicSphere where
  toFun q :=
    let v := (trefoilAmbient d).symm q.val
    ⟨⟨v.val, by
      intro h
      exact q.property ((reference_mem_model d _).mpr ((torusTrefoil_range _).mpr h))⟩,
      mem_sphere_zero_iff_norm.mp v.property⟩
  invFun p :=
    let u : SupSphere := ⟨p.val.val,mem_sphere_zero_iff_norm.mpr p.property⟩
    ⟨trefoilAmbient d u, by
      rintro ⟨z,hz⟩
      have he : torusTrefoil z = u := (trefoilAmbient d).injective hz
      exact p.val.property ((torusTrefoil_range u).mp ⟨z,he⟩)⟩
  left_inv q := Subtype.ext ((trefoilAmbient d).apply_symm_apply q.val)
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : SupSphere => u.val)
      ((trefoilAmbient d).symm_apply_apply ⟨p.val.val, mem_sphere_zero_iff_norm.mpr p.property⟩)
  continuous_toFun := (((continuous_subtype_val.comp ((trefoilAmbient d).symm.continuous.comp
    continuous_subtype_val)).subtype_mk _).subtype_mk _)
  continuous_invFun :=
    (((trefoilAmbient d).continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _)

lemma homeo_pi_surjective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    Function.Surjective (FundamentalGroup.map ⟨e,e.continuous⟩ x) := by
  let j : C(X,Y) := ⟨e,e.continuous⟩
  let r : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  let H : (j.comp r).Homotopy (ContinuousMap.id Y) :=
    ⟨ContinuousMap.snd, fun y => (e.apply_symm_apply y).symm, fun _ => rfl⟩
  exact induced_surjective j r e.symm_apply_apply H (fun _ _ => rfl) x

lemma reference_representation (d : CapData) (x : RefComp d) :
    ∃ ρ : FundamentalGroup (RefComp d) x →* (DihedralGroup 3)ᵐᵒᵖ, Function.Surjective ρ := by
  let e := refCubicEquivalent d
  have h₁ := homeo_pi_surjective e x
  have h₂ := induced_surjective cubicSphereIncl cubicNormalize cubicLeftInverse
    cubicRadialHomotopy cubicRadial_fixed (e x)
  obtain ⟨ρ,hρ⟩ := cubic_representation (cubicSphereIncl (e x))
  exact ⟨ρ.comp ((FundamentalGroup.map cubicSphereIncl (e x)).comp
    (FundamentalGroup.map ⟨e,e.continuous⟩ x)), hρ.comp (h₂.comp h₁)⟩

abbrev DoubleComp (d : CapData) := ↑(doubleSet d)ᶜ

def lowerToDouble (d : CapData) : C(LowerComp d, DoubleComp d) :=
  ⟨fun q => ⟨q.val.val,fun h => q.val.property ((doubleSet_lower d _ q.property).mp h)⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def seamToRef (d : CapData) : C(Seam,RefComp d) :=
  ⟨fun q => ⟨q.val,fun h => q.property.2 ((cap_agrees_axis d _
    (capOpen_contains_upper d (by rw [q.property.1]))).mp h)⟩,
    continuous_subtype_val.subtype_mk _⟩

lemma seamToRef_injective (d : CapData) : Function.Injective (seamToRef d) :=
  fun _ _ h => Subtype.ext (congrArg (fun q : RefComp d => q.val) h)

noncomputable def doubleAction (d : CapData) : C(DoubleComp d, DoubleComp d) :=
  ⟨fun q => ⟨halfTurn q.val,fun h => q.property ((doubleSet_symm d _).mp h)⟩,
    (halfTurn.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma double_latitude (d : CapData) (q : DoubleComp d) : |q.val.val 1| < 1 := by
  apply latitude_strict
  intro h₀ hax
  apply q.property
  exact (doubleSet_lower d _ h₀.le).mpr ((cap_agrees_axis d _
    (capOpen_contains_upper d h₀.ge)).mpr hax)

def lowerRefFromDouble (d : CapData) (q : DoubleComp d) (hq : q.val.val 0 ≤ 0) : RefComp d :=
  ⟨q.val,fun h => q.property ((doubleSet_lower d _ hq).mpr h)⟩

noncomputable def topToSeam (d : CapData) (q : DoubleComp d) (hq : 0 ≤ q.val.val 0) : Seam :=
  seamFill ⟨q.val.val 1,double_latitude d q⟩
    (capMeridian d (lowerRefFromDouble d (doubleAction d q) (by
      change (halfTurn q.val).val 0 ≤ 0
      rw [halfTurn_zero]
      exact neg_nonpos.mpr hq)))

lemma topToSeam_on_seam (d : CapData) (q : DoubleComp d) (h : q.val.val 0 = 0) :
    (topToSeam d q h.ge).val = q.val := by
  let L := lowerRefFromDouble d (doubleAction d q) (by
    change (halfTurn q.val).val 0 ≤ 0
    rw [halfTurn_zero,h,neg_zero])
  have hL : L.val ∈ capOpen d := by
    apply capOpen_contains_upper
    change 0 ≤ (halfTurn q.val).val 0
    rw [halfTurn_zero,h,neg_zero]
  have hn : normalCoord L.val ≠ 0 := by
    intro he
    exact L.property ((cap_agrees_axis d _ hL).mpr ((normalCoord_zero _).mp he))
  have he := capMeridian_in_cap d L hL hn
  have hnq : normalCoord q.val ≠ 0 := by
    intro hz
    apply hn
    change normalCoord (halfTurn q.val) = 0
    rwa [halfTurn_normal]
  let S : Seam := ⟨q.val, h, fun hz => hnq ((normalCoord_zero _).mpr hz)⟩
  have he' : capMeridian d L = unitDirection (normalCoord q.val) hnq := by
    rw [he]
    exact unitDirection_congr _ _ (halfTurn_normal q.val)
  change (seamFill ⟨q.val.val 1,double_latitude d q⟩ (capMeridian d L)).val = q.val
  rw [he']
  exact congrArg Subtype.val (seamFill_eq S)

noncomputable def pinchFun (d : CapData) (q : DoubleComp d) : RefComp d :=
  if h : q.val.val 0 ≤ 0 then lowerRefFromDouble d q h
  else seamToRef d (topToSeam d q (le_of_lt (lt_of_not_ge h)))

lemma pinch_lower (d : CapData) (q : DoubleComp d) (h : q.val.val 0 ≤ 0) :
    pinchFun d q = lowerRefFromDouble d q h := dif_pos h

lemma pinch_upper (d : CapData) (q : DoubleComp d) (h : 0 ≤ q.val.val 0) :
    pinchFun d q = seamToRef d (topToSeam d q h) := by
  by_cases hh : q.val.val 0 ≤ 0
  · rw [pinch_lower d q hh]
    apply Subtype.ext
    exact (topToSeam_on_seam d q (le_antisymm hh h)).symm
  · exact dif_neg hh

lemma continuous_pinchFun (d : CapData) : Continuous (pinchFun d) := by
  let low : Set (DoubleComp d) := {q | q.val.val 0 ≤ 0}
  let up : Set (DoubleComp d) := {q | 0 ≤ q.val.val 0}
  have hz : Continuous (fun q : DoubleComp d => q.val.val 0) :=
    (continuous_sphere_coord 0).comp continuous_subtype_val
  have hlow : IsClosed low := isClosed_le hz continuous_const
  have hup : IsClosed up := isClosed_le continuous_const hz
  have hcover : low ∪ up = Set.univ := by
    ext q
    exact iff_of_true (le_total (q.val.val 0) (0 : ℝ)) (Set.mem_univ q)
  have hl : ContinuousOn (pinchFun d) low := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hh : Continuous (fun q : low => lowerRefFromDouble d q.val q.property) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    change Continuous (fun q : low => pinchFun d q.val)
    convert hh using 1
    funext q
    exact pinch_lower d q.val q.property
  have hu : ContinuousOn (pinchFun d) up := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hc : Continuous (fun q : up => lowerRefFromDouble d (doubleAction d q.val) (by
      change (halfTurn q.val.val).val 0 ≤ 0
      rw [halfTurn_zero]
      exact neg_nonpos.mpr q.property)) :=
      ((continuous_subtype_val).comp ((doubleAction d).continuous.comp continuous_subtype_val)).subtype_mk _
    have hlat : Continuous (fun q : up => (⟨q.val.val.val 1,double_latitude d q.val⟩ : Latitude)) :=
      (((continuous_sphere_coord 1).comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
    have hh : Continuous (fun q : up => seamToRef d (topToSeam d q.val q.property)) :=
      (seamToRef d).continuous.comp
        (continuous_seamFill.comp (hlat.prodMk ((capMeridian d).continuous.comp hc)))
    change Continuous (fun q : up => pinchFun d q.val)
    convert hh using 1
    funext q
    exact pinch_upper d q.val q.property
  apply continuousOn_univ.mp
  rw [← hcover]
  exact hl.union_of_isClosed hu hlow hup

noncomputable def pinch (d : CapData) : C(DoubleComp d, RefComp d) :=
  ⟨pinchFun d,continuous_pinchFun d⟩

lemma pinch_comp_lower (d : CapData) :
    (pinch d).comp (lowerToDouble d) = lowerToRef d := by
  apply ContinuousMap.ext
  intro q
  change pinchFun d (lowerToDouble d q) = q.val
  rw [pinch_lower d _ q.property]
  rfl

noncomputable def otherSeam (d : CapData) : C(LowerComp d,Seam) :=
  ⟨fun q => seamFill ⟨(halfTurn q.val.val).val 1,
      double_latitude d (doubleAction d (lowerToDouble d q))⟩ (capMeridian d q.val),
    continuous_seamFill.comp
      ((((continuous_sphere_coord 1).comp (halfTurn.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).prodMk
        ((capMeridian d).continuous.comp continuous_subtype_val))⟩

lemma pinch_comp_swapped (d : CapData) :
    (pinch d).comp ((doubleAction d).comp (lowerToDouble d)) =
      (seamToRef d).comp (otherSeam d) := by
  apply ContinuousMap.ext
  intro q
  have hq : 0 ≤ (doubleAction d (lowerToDouble d q)).val.val 0 := by
    change 0 ≤ (halfTurn q.val.val).val 0
    rw [halfTurn_zero]
    exact neg_nonneg.mpr q.property
  change pinchFun d (doubleAction d (lowerToDouble d q)) = _
  rw [pinch_upper d _ hq]
  apply congrArg (seamToRef d)
  apply congrArg₂ seamFill
  · rfl
  · apply congrArg (capMeridian d)
    apply Subtype.ext
    change halfTurn (halfTurn q.val.val) = q.val.val
    exact halfTurn_inv q.val.val

noncomputable def seamBase : Seam :=
  seamFill ⟨0, by norm_num⟩ 1

lemma halfTurn_seamBase : halfTurn seamBase.val = seamBase.val := by
  apply sphere_ext_normal
  · rw [halfTurn_zero,seamBase.property.1,neg_zero]
  · change (halfTurn seamBase.val).val 1 = 0
    rw [halfTurn_one]
    change -(0:ℝ) = 0
    exact neg_zero
  · exact halfTurn_normal _

noncomputable def lowerBase (d : CapData) : LowerComp d :=
  ⟨seamToRef d seamBase,seamBase.property.1.le⟩

noncomputable def doubleBase (d : CapData) : DoubleComp d := lowerToDouble d (lowerBase d)

lemma doubleAction_fixed_base (d : CapData) : doubleAction d (doubleBase d) = doubleBase d :=
  Subtype.ext halfTurn_seamBase

lemma pinch_base (d : CapData) : pinch d (doubleBase d) = seamToRef d seamBase :=
  DFunLike.congr_fun (pinch_comp_lower d) (lowerBase d)

lemma otherSeam_base (d : CapData) : otherSeam d (lowerBase d) = seamBase := by
  apply seamToRef_injective d
  have h := DFunLike.congr_fun (pinch_comp_swapped d) (lowerBase d)
  change pinch d (doubleAction d (doubleBase d)) = seamToRef d (otherSeam d (lowerBase d)) at h
  rw [doubleAction_fixed_base, pinch_base] at h
  exact h.symm

lemma map_based_at {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    rfl

lemma doubleAction_obstruction (d : CapData) :
    ¬ (ContinuousMap.id (DoubleComp d)).Homotopic (doubleAction d) := by
  obtain ⟨ρ,hρ⟩ := reference_representation d (seamToRef d seamBase)
  have hi : lowerToDouble d (lowerBase d) = doubleBase d := rfl
  have hp : ((pinch d).comp (lowerToDouble d)) (lowerBase d) = seamToRef d seamBase :=
    (congrArg (pinch d) hi).trans (pinch_base d)
  have he : FundamentalGroup.mapOfEq ((pinch d).comp (lowerToDouble d)) hp =
      FundamentalGroup.map (lowerToRef d) (lowerBase d) :=
    (map_based_congr _ _ (pinch_comp_lower d) hp rfl).trans (map_based_at _ _)
  have hsurj : Function.Surjective (ρ.comp
      (FundamentalGroup.mapOfEq ((pinch d).comp (lowerToDouble d)) hp)) := by
    rw [he]
    exact hρ.comp (lower_pi_surjective d _)
  exact twisted_complement_obstruction (doubleAction d) (doubleAction_fixed_base d)
    (pinch d) (pinch_base d) (lowerToDouble d) hi (otherSeam d) (otherSeam_base d)
    (seamToRef d) rfl (pinch_comp_swapped d) ρ hsurj (seam_group_comm seamBase)

end OMA.MO466946
open OMA.MO466946

theorem OMA.solution : type_of% @OMA.S_mo_466946.main := by
  obtain ⟨d⟩ := exists_cap_data
  let k := doubleKnot d
  let F : Cylinder ≃ₜ Cylinder := rotationTrace 2 Real.pi
  let D : (S_mo_466946.Circle × I) ≃ₜ (S_mo_466946.Circle × I) := rotationTrace 0 Real.pi
  have hone (q : ThreeSphere) : (F (q,1)).1 ∈ Set.range k ↔ q ∈ Set.range k := by
    change (rotationTrace 2 Real.pi (q,1)).1 ∈ doubleSet d ↔ q ∈ doubleSet d
    rw [rotationTrace_one]
    exact doubleSet_symm d q
  have hends (s : S_mo_466946.Circle) (t : I) (h : IsEnd t) :
      F (Prod.map k id (D (s,t))) = (k s,t) := by
    rcases h with rfl | rfl
    · change rotationTrace 2 Real.pi (Prod.map k id (rotationTrace 0 Real.pi (s,0))) = _
      rw [rotationTrace_zero]
      exact rotationTrace_zero 2 Real.pi (k s)
    · change rotationTrace 2 Real.pi (Prod.map k id (rotationTrace 0 Real.pi (s,1))) = _
      rw [rotationTrace_one]
      change rotationTrace 2 Real.pi (k (rotateSphere Real.pi s),1) = (k s,1)
      rw [rotationTrace_one]
      change (halfTurn (doubleKnot d (rotateSphere Real.pi s)), (1 : I)) =
        (doubleKnot d s, 1)
      rw [doubleKnot_equivariant,halfTurn_inv]
  have he : endAction (Set.range k) F 1 hone = doubleAction d := by
    apply ContinuousMap.ext
    intro q
    apply Subtype.ext
    change (F (q.val,1)).1 = halfTurn q.val
    change (rotationTrace 2 Real.pi (q.val,1)).1 = _
    rw [rotationTrace_one]
    rfl
  exact trace_certificate (doubleKnot_is_knot d) F (fun _ => rfl)
    (rotationTrace_zero 2 Real.pi) hone D (fun _ => rfl) hends (doubleBase d)
    (by rw [he]; exact doubleAction_obstruction d)
