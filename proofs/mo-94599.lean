import OMAStatements.S_mo_94599
import Mathlib

namespace OMA.W217

open Set Bornology in
theorem part1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (F G : ℝ → ℝ → ℝ) (hD : OMA.S_mo_94599.Domain Ω) (u v : E → ℝ)
    (hS : OMA.S_mo_94599.Solves Ω F G u v) (C : ℝ) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ OMA.S_mo_94599.Bound Ω u v ε C := by
  obtain ⟨hopen, -, hbdd⟩ := hD
  obtain ⟨-, -, hu, hv, hfr, hpos⟩ := hS
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hcc : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hKc : IsClosed (closure Ω ∩ v ⁻¹' Ici C) :=
    hv.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hK : IsCompact (closure Ω ∩ v ⁻¹' Ici C) := hcc.of_isClosed_subset hKc inter_subset_left
  have hsub : closure Ω ∩ v ⁻¹' Ici C ⊆ Ω := by
    rintro x ⟨hx1, hx2⟩
    by_contra hx
    have hxf : x ∈ frontier Ω := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hx1, hx⟩
    have := (hfr x hxf).2
    have h2 : C ≤ v x := hx2
    linarith
  rcases (closure Ω ∩ v ⁻¹' Ici C).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, ?_⟩
    intro x hx _
    by_contra hcon
    have hcon := not_le.1 hcon
    have : x ∈ closure Ω ∩ v ⁻¹' Ici C := ⟨subset_closure hx, hcon.le⟩
    rw [he] at this
    exact this
  · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (hu.mono inter_subset_left)
    refine ⟨u x0, (hpos x0 (hsub hx0)).1, ?_⟩
    intro x hx hlt
    by_contra hcon
    have hcon := not_le.1 hcon
    have hxK : x ∈ closure Ω ∩ v ⁻¹' Ici C := ⟨subset_closure hx, hcon.le⟩
    have : u x0 ≤ u x := hmin hxK
    linarith

end OMA.W217

open Set Bornology in
open scoped ContDiff Laplacian in
theorem OMA.solution : type_of% @OMA.S_mo_94599.main := by
  refine ⟨fun E _ _ _ Ω F G hD u v hS C hC => OMA.W217.part1 E Ω F G hD u v hS C hC, ?_⟩
  intro h
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun x y => by ext i; exact i.elim0⟩
  obtain ⟨C, ε, hC, hε, hb⟩ := h (EuclideanSpace ℝ (Fin 0)) Set.univ (fun _ _ => 0) (fun _ _ => 0)
    ⟨isOpen_univ, isConnected_univ, (Set.toFinite _).isBounded⟩
  have hs : OMA.S_mo_94599.Solves (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))
      (fun _ _ => 0) (fun _ _ => 0) (fun _ => ε / 2) (fun _ => C + 1) := by
    refine ⟨contDiffOn_const, contDiffOn_const, continuousOn_const, continuousOn_const, ?_, ?_⟩
    · intro x hx
      simp at hx
    · intro x _
      refine ⟨by positivity, by positivity, ?_, ?_⟩ <;> simp
  have := hb _ _ hs 0 (Set.mem_univ _) (by linarith)
  linarith
