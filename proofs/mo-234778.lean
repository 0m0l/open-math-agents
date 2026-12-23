import OMAStatements.S_mo_234778
import Mathlib.Analysis.Analytic.Uniqueness

open Set
open scoped Manifold BigOperators

namespace OMA.Aux
open OMA.S_mo_234778

universe u v

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev W := ULift.{v} ℤ
abbrev MM := ULift.{u} E1

noncomputable instance instCS : ChartedSpace E1 MM :=
  (Homeomorph.ulift.{u} (X := E1)).toOpenPartialHomeomorph.singletonChartedSpace (by simp)

instance instMan : IsManifold 𝓘(ℝ, E1) ⊤ MM :=
  OpenPartialHomeomorph.isManifold_singleton _ (by simp)

example : T2Space MM := inferInstance
example : SecondCountableTopology MM := inferInstance

noncomputable def e : ℝ ≃L[ℝ] E1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

noncomputable def φh : ℝ ≃ₜ MM := e.toHomeomorph.trans Homeomorph.ulift.symm

lemma down_smooth : ContMDiff 𝓘(ℝ, E1) 𝓘(ℝ, E1) ⊤ (ULift.down : MM → E1) := by
  have := contMDiffOn_chart (I := 𝓘(ℝ, E1)) (n := ⊤) (x := (ULift.up 0 : MM))
  rw [← contMDiffOn_univ]
  exact this

lemma up_smooth : ContMDiff 𝓘(ℝ, E1) 𝓘(ℝ, E1) ⊤ (ULift.up : E1 → MM) := by
  have := contMDiffOn_chart_symm (I := 𝓘(ℝ, E1)) (n := ⊤) (x := (ULift.up 0 : MM))
  rw [← contMDiffOn_univ]
  exact this


noncomputable def ell (s : Finset W.{v}) : Coordinates W s →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ i : s, x i * ((i.val.down : ℤ) : ℝ)
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.mul_sum, mul_assoc] }

lemma ell_apply (s : Finset W.{v}) (x : Coordinates W s) :
    ell s x = ∑ i : s, x i * ((i.val.down : ℤ) : ℝ) := rfl

lemma sum_sub (s : Finset W.{v}) (g : s → ℝ) :
    ∑ i : s, g i = ∑ w ∈ s, (if h : w ∈ s then g ⟨w, h⟩ else 0) := by
  rw [← Finset.sum_coe_sort s]
  simp

lemma sum_single (k : ℤ) (g : ({ULift.up k} : Finset W.{v}) → ℝ) :
    ∑ i, g i = g ⟨ULift.up k, by simp⟩ := by
  rw [sum_sub]; simp

lemma sum_pair (k : ℤ) (g : ({ULift.up k, ULift.up (k+1)} : Finset W.{v}) → ℝ) :
    ∑ i, g i = g ⟨ULift.up k, by simp⟩ + g ⟨ULift.up (k+1), by simp⟩ := by
  rw [sum_sub, Finset.sum_pair (by simp)]; simp

lemma ell_faceMap (s t : Finset W.{v}) (hst : s ⊆ t) (x : Coordinates W s) :
    ell t (faceMap x) = ell s x := by
  rw [ell_apply, ell_apply, sum_sub, sum_sub]
  simp only [faceMap]
  rw [← Finset.sum_subset hst]
  · apply Finset.sum_congr rfl
    intro w hw
    simp [hw, hst hw]
  · intro w hwt hws
    simp [hws]


def J (s : Finset W.{v}) : Set ℝ := ell s '' simplex s

lemma J_empty : J (∅ : Finset W.{v}) = ∅ := by
  ext y
  simp only [J, simplex, mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx _
  have h := hx.2
  rw [sum_sub] at h
  simp at h

lemma J_single (k : ℤ) : J ({ULift.up k} : Finset W.{v}) = {(k : ℝ)} := by
  ext y
  simp only [J, simplex, mem_image, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩
    rw [sum_single] at hx
    rw [ell_apply, sum_single, hx]
    simp
  · rintro rfl
    refine ⟨(WithLp.equiv 2 _).symm (fun _ => 1), ⟨fun i => by simp, ?_⟩, ?_⟩
    · rw [sum_single]; simp
    · rw [ell_apply, sum_single]; simp

lemma J_pair (k : ℤ) :
    J ({ULift.up k, ULift.up (k+1)} : Finset W.{v}) = Icc (k : ℝ) (k + 1) := by
  ext y
  simp only [J, simplex, mem_image, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
    rw [sum_pair] at hx
    rw [ell_apply, sum_pair]
    have h1 := hx0 ⟨ULift.up k, by simp⟩
    have h2 := hx0 ⟨ULift.up (k+1), by simp⟩
    push_cast
    generalize x ⟨ULift.up k, _⟩ = a at *
    generalize x ⟨ULift.up (k+1), _⟩ = b at *
    have ha : a = 1 - b := by linarith
    subst ha
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨(WithLp.equiv 2 _).symm
      (fun i => if (i.val.down : ℤ) = k then 1 - (y - k) else y - k), ⟨fun i => ?_, ?_⟩, ?_⟩
    · simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply]
      split_ifs <;> linarith
    · rw [sum_pair]; simp
    · rw [ell_apply, sum_pair]; simp; ring


def faces : Set (Finset W.{v}) :=
  {s | s = ∅ ∨ (∃ k : ℤ, s = {ULift.up k}) ∨ ∃ k : ℤ, s = {ULift.up k, ULift.up (k+1)}}

lemma sub_pair (a b : W.{v}) (t : Finset W.{v}) (h : t ⊆ {a, b}) :
    t = ∅ ∨ t = {a} ∨ t = {b} ∨ t = {a, b} := by
  by_cases ha : a ∈ t <;> by_cases hb : b ∈ t
  · right; right; right
    apply Finset.Subset.antisymm h
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · right; left
    ext x; constructor
    · intro hx; have := h hx; simp at this; rcases this with rfl | rfl
      · simp
      · exact absurd hx hb
    · intro hx; simp at hx; subst hx; exact ha
  · right; right; left
    ext x; constructor
    · intro hx; have := h hx; simp at this; rcases this with rfl | rfl
      · exact absurd hx ha
      · simp
    · intro hx; simp at hx; subst hx; exact hb
  · left
    ext x; simp only [Finset.notMem_empty, iff_false]
    intro hx; have := h hx; simp at this; rcases this with rfl | rfl
    · exact ha hx
    · exact hb hx

lemma faces_sub (s : Finset W.{v}) (hs : s ∈ faces) (t : Finset W.{v}) (ht : t ⊆ s) :
    t ∈ faces := by
  rcases hs with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; exact Finset.subset_empty.mp ht
  · rcases Finset.subset_singleton_iff.mp ht with h | h
    · left; exact h
    · right; left; exact ⟨k, h⟩
  · rcases sub_pair _ _ t ht with h | h | h | h
    · left; exact h
    · right; left; exact ⟨k, h⟩
    · right; left; exact ⟨k+1, h⟩
    · right; right; exact ⟨k, h⟩

lemma charJ (s : Finset W.{v}) (hs : s ∈ faces) (y : ℝ) :
    y ∈ J s ↔ ULift.up ⌊y⌋ ∈ s ∧ ULift.up ⌈y⌉ ∈ s := by
  rcases hs with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [J_empty]
  · rw [J_single]
    simp only [mem_singleton_iff, Finset.mem_singleton, ULift.up.injEq]
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩
      have a1 := Int.floor_le y
      have a2 := Int.le_ceil y
      rw [h1] at a1; rw [h2] at a2
      linarith
  · rw [J_pair]
    simp only [mem_Icc, Finset.mem_insert, Finset.mem_singleton, ULift.up.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have a1 : k ≤ ⌊y⌋ := Int.le_floor.mpr h1
      have a2 : ⌈y⌉ ≤ k + 1 := Int.ceil_le.mpr (by exact_mod_cast h2)
      have a3 := Int.floor_le_ceil y
      omega
    · rintro ⟨h1, h2⟩
      have a1 := Int.floor_le y
      have a2 := Int.le_ceil y
      have b1 : (k : ℝ) ≤ ⌊y⌋ := by rcases h1 with h | h <;> simp [h]
      have b2 : (⌈y⌉ : ℝ) ≤ k + 1 := by rcases h2 with h | h <;> simp [h]
      constructor <;> linarith

lemma ker (s : Finset W.{v}) (hs : s ∈ faces) (x : Coordinates W s)
    (h1 : ∑ i, x i = 0) (h2 : ell s x = 0) : x = 0 := by
  rw [ell_apply] at h2
  rcases hs with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · ext i; exact absurd i.2 (Finset.notMem_empty _)
  · rw [sum_single] at h1
    ext ⟨i, hi⟩
    simp at hi; subst hi
    simpa using h1
  · rw [sum_pair] at h1 h2
    push_cast at h2
    have hb0 : x ⟨ULift.up (k+1), by simp⟩ = 0 := by
      have ha : x ⟨ULift.up k, by simp⟩ = - x ⟨ULift.up (k+1), by simp⟩ := by linarith
      rw [ha] at h2; nlinarith
    have ha0 : x ⟨ULift.up k, by simp⟩ = 0 := by linarith
    ext ⟨i, hi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ha0
    · exact hb0


noncomputable def F (s : Finset W.{v}) : Coordinates W s →L[ℝ] E1 :=
  (e : ℝ →L[ℝ] E1).comp (ell s)

noncomputable def fT (s : Finset W.{v}) (x : Coordinates W s) : MM.{u} := φh (ell s x)

lemma fT_eq (s : Finset W.{v}) : (fT.{u} s) = (ULift.up : E1 → MM.{u}) ∘ (F s) := rfl

lemma fT_smooth (s : Finset W.{v}) :
    ContMDiff 𝓘(ℝ, Coordinates W s) 𝓘(ℝ, E1) ⊤ (fT.{u} s) := by
  rw [fT_eq]
  exact up_smooth.comp (F s).contMDiff

lemma fT_image (s : Finset W.{v}) : fT.{u} s '' simplex s = φh '' J s := by
  rw [J, Set.image_image]; rfl

lemma fT_deriv (s : Finset W.{v}) (x : Coordinates W s) (w : Coordinates W s)
    (h : mfderiv 𝓘(ℝ, Coordinates W s) 𝓘(ℝ, E1) (fT.{u} s) x w = 0) : ell s w = 0 := by
  have hc : (ULift.down : MM.{u} → E1) ∘ fT.{u} s = F s := rfl
  have h1 := mfderiv_comp (I := 𝓘(ℝ, Coordinates W s)) (I' := 𝓘(ℝ, E1)) (I'' := 𝓘(ℝ, E1)) x
    ((down_smooth.{u}).mdifferentiable (by simp) (fT s x))
    ((fT_smooth s).mdifferentiable (by simp) x)
  rw [hc, ContinuousLinearMap.mfderiv_eq] at h1
  have h2 : (F s) w = 0 := by
    have h3 := DFunLike.congr_fun h1 w
    refine h3.trans ?_
    change (mfderiv 𝓘(ℝ, E1) 𝓘(ℝ, E1) (ULift.down : MM.{u} → E1) (fT s x))
      ((mfderiv 𝓘(ℝ, Coordinates W s) 𝓘(ℝ, E1) (fT.{u} s) x) w) = 0
    rw [h]
    exact map_zero _
  simpa [F] using h2

lemma faces_close (s : Finset W.{v}) (hs : s ∈ faces) (a b : W.{v}) (ha : a ∈ s) (hb : b ∈ s) :
    a.down ≤ b.down + 1 ∧ b.down ≤ a.down + 1 := by
  rcases hs with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact absurd ha (Finset.notMem_empty _)
  · simp at ha hb; subst ha hb; omega
  · simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp <;> omega

lemma J_lf : LocallyFinite (fun s : faces.{v} => J s.val) := by
  intro y
  refine ⟨Ioo (y-1) (y+1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  let A : Finset W.{v} := (Finset.Icc (⌊y⌋ - 3) (⌊y⌋ + 3)).map ⟨ULift.up, ULift.up_injective⟩
  apply ((A.powerset : Set (Finset W.{v})).toFinite.preimage Subtype.val_injective.injOn).subset
  rintro ⟨s, hs⟩ ⟨z, hz1, hz2⟩
  show s ∈ (A.powerset : Set (Finset W.{v}))
  rw [Finset.mem_coe, Finset.mem_powerset]
  rw [charJ s hs] at hz1
  have c1 := Int.floor_le z
  have c2 := Int.lt_floor_add_one z
  have c3 := Int.floor_le y
  have c4 := Int.lt_floor_add_one y
  have d1 : ⌊z⌋ < ⌊y⌋ + 2 := by
    have : (⌊z⌋ : ℝ) < ⌊y⌋ + 2 := by linarith [hz2.2]
    exact_mod_cast this
  have d2 : ⌊y⌋ - 2 < ⌊z⌋ := by
    have : (⌊y⌋ : ℝ) - 2 < ⌊z⌋ := by linarith [hz2.1]
    exact_mod_cast this
  intro w hw
  have := faces_close s hs w _ hw hz1.1
  rw [Finset.mem_map]
  exact ⟨w.down, Finset.mem_Icc.mpr (by simp at this; omega), rfl⟩


lemma φh_apply (y : ℝ) : φh.{u} y = ULift.up (e y) := rfl

lemma tri : IsSmoothTriangulation (n := 1) (faces.{v}) (fT.{u, v}) := by
  refine ⟨faces_sub, fun s hs => ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨univ, isOpen_univ, subset_univ _, (fT_smooth s).contMDiffOn, ?_, ?_⟩
    · intro x hx y hy hxy
      have h1 : ell s x = ell s y := φh.injective hxy
      have := ker s hs (x - y) (by
        have e1 := hx.2
        have e2 := hy.2
        simp only [WithLp.ofLp_sub, Pi.sub_apply, Finset.sum_sub_distrib]
        rw [e1, e2, sub_self])
        (by rw [map_sub, h1, sub_self])
      exact sub_eq_zero.mp this
    · intro x _ w hw hd
      exact ker s hs w hw (fT_deriv s x w hd)
  · intro s _ t _ hst x _
    simp only [fT, ell_faceMap s t hst]
  · intro s hs t ht
    rw [fT_image, fT_image, fT_image, ← Set.image_inter φh.injective]
    congr 1
    ext y
    simp only [mem_inter_iff, charJ s hs, charJ t ht,
      charJ _ (faces_sub s hs _ Finset.inter_subset_left), Finset.mem_inter]
    tauto
  · apply eq_univ_of_forall
    intro p
    have hs : ({ULift.up ⌊φh.symm p⌋, ULift.up (⌊φh.symm p⌋+1)} : Finset W.{v}) ∈ faces :=
      Or.inr (Or.inr ⟨_, rfl⟩)
    rw [mem_iUnion]
    refine ⟨⟨_, hs⟩, ?_⟩
    rw [fT_image]
    refine ⟨φh.symm p, (charJ _ hs _).mpr ⟨by simp, ?_⟩, φh.apply_symm_apply p⟩
    have := Int.floor_le_ceil (φh.symm p)
    have := Int.ceil_le_floor_add_one (φh.symm p)
    simp only [Finset.mem_insert, Finset.mem_singleton, ULift.up.injEq]
    omega
  · have : (fun s : faces.{v} => fT.{u} s.val '' simplex s.val) =
        fun s => φh.symm ⁻¹' J s.val := by
      funext s; rw [fT_image]; ext p; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hp; exact ⟨_, hp, φh.apply_symm_apply p⟩
    rw [this]
    exact J_lf.preimage_continuous φh.symm.continuous

end OMA.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234778.main) := by
  intro H
  obtain ⟨h, hsm, -, hmaps, hU⟩ := H 1 OMA.Aux.MM OMA.Aux.W OMA.Aux.faces OMA.Aux.fT OMA.Aux.tri
  have im : ∀ k : ℤ, OMA.Aux.fT {ULift.up k} '' OMA.S_mo_234778.simplex {ULift.up k} =
      {ULift.up (OMA.Aux.e k)} := by
    intro k; rw [OMA.Aux.fT_image, OMA.Aux.J_single, Set.image_singleton]; rfl
  obtain ⟨U, hUo, hsub, hmap⟩ := hU _ (Or.inr (Or.inl ⟨0, rfl⟩))
  rw [im] at hsub hmap
  simp only [Int.cast_zero] at hsub hmap
  have hfix := hmaps 1 ⟨zero_le_one, le_refl _⟩ _ (Or.inr (Or.inl ⟨1, rfl⟩))
  rw [im] at hfix
  simp only [Int.cast_one] at hfix
  have hfix' := hfix (Set.mem_singleton _)
  have hs1 : ContMDiff 𝓘(ℝ, OMA.Aux.E1) 𝓘(ℝ, OMA.Aux.E1) ⊤ (fun y : OMA.Aux.MM => h (1, y)) :=
    hsm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨zero_le_one, le_refl _⟩, trivial⟩)
  have hg : ContMDiff 𝓘(ℝ, OMA.Aux.E1) 𝓘(ℝ, OMA.Aux.E1) ⊤
      (fun y : OMA.Aux.E1 => (h (1, ULift.up y)).down) :=
    OMA.Aux.down_smooth.comp (hs1.comp OMA.Aux.up_smooth)
  have ha : AnalyticOnNhd ℝ (fun y : OMA.Aux.E1 => (h (1, ULift.up y)).down) Set.univ :=
    (contMDiff_iff_contDiff.mp hg).analyticOnNhd
  have hc : AnalyticOnNhd ℝ (fun _ : OMA.Aux.E1 => OMA.Aux.e 0) Set.univ := analyticOnNhd_const
  have hev : (fun y : OMA.Aux.E1 => (h (1, ULift.up y)).down) =ᶠ[nhds (OMA.Aux.e 0)]
      fun _ => OMA.Aux.e 0 := by
    have hn : (ULift.up : OMA.Aux.E1 → OMA.Aux.MM) ⁻¹' U ∈ nhds (OMA.Aux.e 0) :=
      (hUo.preimage continuous_uliftUp).mem_nhds (hsub (Set.mem_singleton _))
    filter_upwards [hn] with y hy
    have := hmap hy
    simp only [Set.mem_singleton_iff] at this
    simp [this]
  have heq := _root_.AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ha hc isPreconnected_univ
    (Set.mem_univ _) hev
  have h2 := heq (Set.mem_univ (OMA.Aux.e 1))
  simp only [Set.mem_singleton_iff] at hfix'
  simp only [hfix'] at h2
  have := OMA.Aux.e.injective h2
  norm_num at this
