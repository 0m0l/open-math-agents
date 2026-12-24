import OMAStatements.S_mo_25848
import Mathlib
-- Credit: @pankajarm

namespace OMA.MO25848Aux
open OMA.S_mo_25848

universe u

noncomputable def D (T : Finset Time) : Finset Time := insert start (insert finish T)

theorem general {X : Type u} [MetricSpace X] (K : Set X) (hK : IsCompact K)
    (S : ℕ → Set X) (hS : ∀ n, IsClosed (S n)) (hanti : Antitone S)
    (hSK : ∀ n, S n ⊆ K) (x y : X) (L : NNReal) :
    Fits (⋂ n, S n) x y L ↔ ∀ n T, Test (S n) x y L T := by
  constructor
  · rintro ⟨f, h0, h1, hm, hl⟩ n T
    refine ⟨fun t => f t.1, h0, h1, fun t => Set.mem_iInter.mp (hm t.1) n, fun s t => hl s t⟩
  · intro h
    obtain ⟨p0, hp0, -, hp0m, -⟩ := h 0 ∅
    have hxK : x ∈ K := hSK 0 (hp0 ▸ hp0m _)
    let k0 : K := ⟨x, hxK⟩
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let C : ℕ × Finset Time → Set (Time → K) := fun i =>
      {f | ((f start : K) : X) = x} ∩ {f | ((f finish : K) : X) = y} ∩
        (⋂ t ∈ D i.2, {f | ((f t : K) : X) ∈ S i.1}) ∩
        (⋂ s ∈ D i.2, ⋂ t ∈ D i.2, {f | dist ((f s : K) : X) (f t) ≤ (L : ℝ) * dist s t})
    have hcont : ∀ t : Time, Continuous fun f : Time → K => ((f t : K) : X) :=
      fun t => continuous_subtype_val.comp (continuous_apply t)
    have hcl : ∀ i, IsClosed (C i) := by
      intro i
      refine (((isClosed_eq (hcont _) continuous_const).inter
        (isClosed_eq (hcont _) continuous_const)).inter
        (isClosed_biInter fun t _ => (hS i.1).preimage (hcont t))).inter
        (isClosed_biInter fun s _ => isClosed_biInter fun t _ =>
          isClosed_le ((hcont s).dist (hcont t)) continuous_const)
    have hne : ∀ i, (C i).Nonempty := by
      intro i
      obtain ⟨p, hp0, hp1, hpm, hpl⟩ := h i.1 i.2
      classical
      let f : Time → K := fun t =>
        if ht : t ∈ D i.2 then ⟨p ⟨t, Finset.mem_coe.mpr ht⟩, hSK _ (hpm _)⟩ else k0
      have hf : ∀ t (ht : t ∈ D i.2), ((f t : K) : X) = p ⟨t, Finset.mem_coe.mpr ht⟩ := by
        intro t ht; simp only [f, dif_pos ht]
      have hs : start ∈ D i.2 := Finset.mem_insert_self _ _
      have hf' : finish ∈ D i.2 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      refine ⟨f, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · show ((f start : K) : X) = x
        rw [hf _ hs]; exact hp0
      · show ((f finish : K) : X) = y
        rw [hf _ hf']; exact hp1
      · refine Set.mem_iInter₂.mpr fun t ht => ?_
        show ((f t : K) : X) ∈ S i.1
        rw [hf _ ht]; exact hpm _
      · refine Set.mem_iInter₂.mpr fun s hs => Set.mem_iInter₂.mpr fun t ht => ?_
        show dist ((f s : K) : X) (f t) ≤ (L : ℝ) * dist s t
        rw [hf _ hs, hf _ ht]; exact hpl _ _
    have hdir : Directed (· ⊇ ·) C := by
      intro i j
      classical
      refine ⟨(max i.1 j.1, i.2 ∪ j.2), ?_, ?_⟩
      all_goals
        rintro f ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
        have hc' := Set.mem_iInter₂.mp hc
        have hd' := fun s hs => Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hd s hs)
        refine ⟨⟨⟨ha, hb⟩, Set.mem_iInter₂.mpr fun t ht => ?_⟩,
          Set.mem_iInter₂.mpr fun s hs => Set.mem_iInter₂.mpr fun t ht => ?_⟩
      · have ht' : t ∈ D (i.2 ∪ j.2) := by
          simp only [D, Finset.mem_insert, Finset.mem_union] at ht ⊢; tauto
        exact hanti (le_max_left _ _) (hc' t ht')
      · have hs' : s ∈ D (i.2 ∪ j.2) := by
          simp only [D, Finset.mem_insert, Finset.mem_union] at hs ⊢; tauto
        have ht' : t ∈ D (i.2 ∪ j.2) := by
          simp only [D, Finset.mem_insert, Finset.mem_union] at ht ⊢; tauto
        exact hd' s hs' t ht'
      · have ht' : t ∈ D (i.2 ∪ j.2) := by
          simp only [D, Finset.mem_insert, Finset.mem_union] at ht ⊢; tauto
        exact hanti (le_max_right _ _) (hc' t ht')
      · have hs' : s ∈ D (i.2 ∪ j.2) := by
          simp only [D, Finset.mem_insert, Finset.mem_union] at hs ⊢; tauto
        have ht' : t ∈ D (i.2 ∪ j.2) := by
          simp only [D, Finset.mem_insert, Finset.mem_union] at ht ⊢; tauto
        exact hd' s hs' t ht'
    obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
      (fun i => (hcl i).isCompact) hcl
    have hfi := Set.mem_iInter.mp hf
    classical
    refine ⟨fun t => (f t : X), ?_, ?_, ?_, ?_⟩
    · exact (hfi (0, ∅)).1.1.1
    · exact (hfi (0, ∅)).1.1.2
    · intro t
      refine Set.mem_iInter.mpr fun n => ?_
      have := Set.mem_iInter₂.mp (hfi (n, {t})).1.2 t (by simp [D])
      exact this
    · intro s t
      have := (hfi (0, {s, t})).2
      exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp this s (by simp [D])) t (by simp [D])

end OMA.MO25848Aux

namespace OMA.MO25848Aux
open OMA.S_mo_25848

lemma cont_coord (i : Fin 2) : Continuous fun p : Plane => p i := by fun_prop

lemma square_closed : IsClosed square := by
  have : square = ⋂ i, (fun p : Plane => p i) ⁻¹' Set.Icc 0 1 := by
    ext p; simp [square]
  rw [this]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (cont_coord i)

lemma square_compact : IsCompact square := by
  refine Metric.isCompact_of_isClosed_isBounded square_closed ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun p hp => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 := hp 0
  have h1 := hp 1
  simp only [Set.mem_Icc] at h0 h1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

lemma stage_closed (n : ℕ) : IsClosed (stage n) := by
  refine square_closed.sdiff (isOpen_iUnion fun k => isOpen_iUnion fun a => isOpen_iUnion fun b => ?_)
  exact (isOpen_Ioo.preimage (cont_coord 0)).inter (isOpen_Ioo.preimage (cont_coord 1))

lemma stage_anti : Antitone stage := by
  intro m n hmn
  refine Set.sdiff_subset_sdiff_right ?_
  intro p hp
  simp only [Set.mem_iUnion] at hp ⊢
  obtain ⟨k, a, b, h⟩ := hp
  exact ⟨Fin.castLE hmn k, a, b, h⟩

end OMA.MO25848Aux

open OMA.MO25848Aux in
theorem OMA.solution : type_of% @OMA.S_mo_25848.main := by
  refine ⟨fun K hK S hS hanti hSK x y L => general K hK S hS hanti hSK x y L, ?_⟩
  intro x y L
  exact general OMA.S_mo_25848.square square_compact OMA.S_mo_25848.stage stage_closed stage_anti
    (fun n => Set.sdiff_subset) x y L
