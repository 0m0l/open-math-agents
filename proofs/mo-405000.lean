import OMAStatements.S_mo_405000
import Mathlib

open Set
open OMA.S_mo_405000

theorem closedInf_of_wf {X : Type} [PartialOrder X] (hw : WellFounded ((· < ·) : X → X → Prop)) :
    ClosedInf X := by
  intro f hf
  obtain ⟨m, ⟨k, rfl⟩, hmin⟩ := hw.has_min (range f) ⟨f 0, 0, rfl⟩
  refine ⟨f k, IsLeast.isGLB ⟨⟨k, rfl⟩, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  rcases le_total n k with h | h
  · exact hf h
  · rcases (hf h).lt_or_eq with hlt | heq
    · exact absurd hlt (hmin _ ⟨n, rfl⟩)
    · rw [heq]

theorem atoms_wf {X : Type} (s : Set X) : WellFounded ((· < ·) : Atoms s → Atoms s → Prop) := by
  refine ⟨fun a => Acc.intro a (fun b hb => ?_)⟩
  exfalso
  obtain ⟨x, _, hx⟩ := a.2
  obtain ⟨y, _, hy⟩ := b.2
  have hle : b.1 ⊆ a.1 := hb.le
  rw [hx, hy, Set.singleton_subset_iff, Set.mem_singleton_iff] at hle
  have : b = a := Subtype.ext (by rw [hx, hy, hle])
  exact lt_irrefl _ (this ▸ hb)

theorem OMA.solution : type_of% @OMA.S_mo_405000.main := by
  refine ⟨closedInf_of_wf wellFounded_lt, closedInf_of_wf (atoms_wf _), ?_, ?_, ?_, ?_, ?_⟩
  · intro I p
    exact ⟨fun i => (p i).2.some, fun i => (p i).2.some_mem⟩
  · intro n
    have hs : Function.Surjective (pref n) := by
      intro a
      refine ⟨⟨fun k => if h : k < n then a ⟨k, h⟩ else false, n, fun m hm => ?_⟩, ?_⟩
      · simp [show ¬ m < n by omega]
      · funext i
        simp [pref, i.2]
    intro s t hst
    exact (Set.preimage_injective.2 hs) hst
  · intro m n h s
    ext x
    exact Iff.rfl
  · intro n a
    refine ⟨closedInf_of_wf (atoms_wf _), fun t ht hsub => ?_⟩
    obtain ⟨y, hy⟩ := ht
    exact ⟨⟨{y}, y, hsub hy, rfl⟩, Set.singleton_subset_iff.2 hy⟩
  · rintro ⟨F, hF, hcomp⟩
    let x : ℕ → Bool := fun _ => true
    have hx : ({x} : Set (ℕ → Bool)) =
        ⨅ n : ℕ, ((fun (y : ℕ → Bool) (i : Fin n) => y i) ⁻¹' {fun i : Fin n => x i}) := by
      ext y
      simp only [Set.mem_singleton_iff, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro rfl n; rfl
      · intro h
        funext k
        exact congrFun (h (k + 1)) ⟨k, Nat.lt_succ_self k⟩
    have h1 : F {x} = ⨅ n : ℕ, stage n {fun i : Fin n => x i} := by
      rw [hx, map_iInf]
      simp_rw [hcomp]
    have h2 : (⨅ n : ℕ, stage n {fun i : Fin n => x i}) = ∅ := by
      ext y
      simp only [Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨N, hN⟩ := y.2
      have := h (N + 1)
      rw [CompleteLatticeHom.setPreimage_apply, Set.mem_preimage, Set.mem_singleton_iff] at this
      have h3 := congrFun this ⟨N, Nat.lt_succ_self N⟩
      simp [pref, x] at h3
      rw [hN N le_rfl] at h3
      exact Bool.false_ne_true h3
    have h3 : F ∅ = ∅ := map_bot F
    have := hF (h1.trans (h2.trans h3.symm))
    exact Set.singleton_ne_empty x this
