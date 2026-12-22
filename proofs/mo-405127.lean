import OMAStatements.S_mo_405127
import Mathlib

namespace OMA.H405127
open OMA.S_mo_405127

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)

noncomputable def ψ (N : Submodule (MonoidAlgebra k G) ρ.asModule) : Submodule k V :=
  Submodule.orderIsoMapComap ρ.asModuleEquiv (N.restrictScalars k)

lemma ψ_le {N N' : Submodule (MonoidAlgebra k G) ρ.asModule} : ψ ρ N ≤ ψ ρ N' ↔ N ≤ N' := by
  rw [ψ, ψ, OrderIso.le_iff_le, Submodule.restrictScalars_le]

lemma ψ_inj : Function.Injective (ψ ρ) := fun _ _ h =>
  le_antisymm ((ψ_le ρ).1 h.le) ((ψ_le ρ).1 h.ge)

lemma ψ_iSup {ι : Sort*} (N : ι → Submodule (MonoidAlgebra k G) ρ.asModule) :
    ψ ρ (⨆ i, N i) = ⨆ i, ψ ρ (N i) := by
  simp only [ψ, Submodule.restrictScalars_iSup, OrderIso.map_iSup]

lemma ψ_inf (a b : Submodule (MonoidAlgebra k G) ρ.asModule) : ψ ρ (a ⊓ b) = ψ ρ a ⊓ ψ ρ b := by
  simp only [ψ, Submodule.restrictScalars_inf, OrderIso.map_inf]

lemma ψ_sup (a b : Submodule (MonoidAlgebra k G) ρ.asModule) : ψ ρ (a ⊔ b) = ψ ρ a ⊔ ψ ρ b := by
  simp only [ψ, Submodule.restrictScalars_sup, OrderIso.map_sup]

lemma ψ_bot : ψ ρ ⊥ = ⊥ := by
  simp only [ψ, Submodule.restrictScalars_bot, OrderIso.map_bot]

lemma ψ_top : ψ ρ ⊤ = ⊤ := by
  simp only [ψ, Submodule.restrictScalars_top, OrderIso.map_top]

lemma ψ_eq (N : Submodule (MonoidAlgebra k G) ρ.asModule) :
    ψ ρ N = ((ρ.mapSubmodule.symm N : ρ.invtSubmodule) : Submodule k V) := by
  ext x
  simp [ψ, Representation.mapSubmodule]

lemma ψ_subrep (N : Submodule (MonoidAlgebra k G) ρ.asModule) : IsSubrep ρ (ψ ρ N) := by
  rw [ψ_eq]
  intro g v hv
  have h := (ρ.mem_invtSubmodule.1 (ρ.mapSubmodule.symm N).2 g)
  rw [Module.End.mem_invtSubmodule] at h
  exact h hv

lemma ψ_surj (W : Submodule k V) (hW : IsSubrep ρ W) : ∃ N, ψ ρ N = W := by
  have hm : W ∈ ρ.invtSubmodule := by
    rw [Representation.mem_invtSubmodule]
    intro g
    rw [Module.End.mem_invtSubmodule]
    intro v hv
    exact hW g v hv
  refine ⟨ρ.mapSubmodule ⟨W, hm⟩, ?_⟩
  rw [ψ_eq, OrderIso.symm_apply_apply]

lemma ψ_isCompl {a b : Submodule (MonoidAlgebra k G) ρ.asModule} :
    IsCompl (ψ ρ a) (ψ ρ b) ↔ IsCompl a b := by
  constructor
  · intro h
    refine ⟨disjoint_iff.2 (ψ_inj ρ ?_), codisjoint_iff.2 (ψ_inj ρ ?_)⟩
    · rw [ψ_inf, ψ_bot, h.inf_eq_bot]
    · rw [ψ_sup, ψ_top, h.sup_eq_top]
  · intro h
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [← ψ_inf, h.inf_eq_bot, ψ_bot]
    · rw [← ψ_sup, h.sup_eq_top, ψ_top]

theorem X : type_of% @OMA.S_mo_405127.main := by
  intro k G V _ _ _ _ ρ
  constructor
  · rintro ⟨ι, W, hirr, hind, hsup⟩ W0 hW0
    choose N hN using fun i => ψ_surj ρ (W i) (hirr i).1
    have hat : ∀ i, IsAtom (N i) := by
      intro i
      refine ⟨fun h => (hirr i).2.1 (by rw [← hN i, h, ψ_bot]), fun b hb => ?_⟩
      rcases (hirr i).2.2 (ψ ρ b) (ψ_subrep ρ b) (by rw [← hN i]; exact (ψ_le ρ).2 hb.le) with h | h
      · exact ψ_inj ρ (by rw [h, ψ_bot])
      · exact absurd (ψ_inj ρ (h.trans (hN i).symm)) hb.ne
    have htop : sSup {a : Submodule (MonoidAlgebra k G) ρ.asModule | IsAtom a} = ⊤ := by
      apply eq_top_iff.2
      have h1 : (⨆ i, N i) = ⊤ := ψ_inj ρ (by rw [ψ_iSup, ψ_top]; simp only [hN]; exact hsup)
      rw [← h1]
      exact iSup_le fun i => le_sSup (hat i)
    have hc := complementedLattice_of_sSup_atoms_eq_top htop
    obtain ⟨N0, hN0⟩ := ψ_surj ρ W0 hW0
    obtain ⟨N', hN'⟩ := hc.exists_isCompl N0
    exact ⟨ψ ρ N', ψ_subrep ρ N', by rw [← hN0]; exact (ψ_isCompl ρ).2 hN'⟩
  · intro hcomp
    have hc : ComplementedLattice (Submodule (MonoidAlgebra k G) ρ.asModule) := by
      refine ⟨fun N => ?_⟩
      obtain ⟨W', hW', hcW⟩ := hcomp (ψ ρ N) (ψ_subrep ρ N)
      obtain ⟨N', hN'⟩ := ψ_surj ρ W' hW'
      exact ⟨N', (ψ_isCompl ρ).1 (by rw [hN']; exact hcW)⟩
    have hA := complementedLattice_iff_isAtomistic.1 hc
    obtain ⟨s, hs_ind, hs_sup, hs_at⟩ := exists_sSupIndep_of_sSup_atoms_eq_top (sSup_atoms_eq_top (α := Submodule (MonoidAlgebra k G) ρ.asModule))
    refine ⟨s, fun i => ψ ρ i, fun i => ⟨ψ_subrep ρ i, ?_, ?_⟩, ?_, ?_⟩
    · intro h; exact (hs_at i.2).1 (ψ_inj ρ (by rw [ψ_bot]; exact h))
    · intro U hU hUle
      obtain ⟨NU, rfl⟩ := ψ_surj ρ U hU
      rcases (hs_at i.2).le_iff.1 ((ψ_le ρ).1 hUle) with h | h
      · left; rw [h, ψ_bot]
      · right; rw [h]
    · have hi := (sSupIndep_iff s).1 hs_ind
      rw [iSupIndep_def] at hi ⊢
      intro i
      have := hi i
      rw [disjoint_iff] at this ⊢
      have e : (⨆ (j) (_ : j ≠ i), ψ ρ (j : Submodule (MonoidAlgebra k G) ρ.asModule))
          = ψ ρ (⨆ (j) (_ : j ≠ i), (j : Submodule (MonoidAlgebra k G) ρ.asModule)) := by
        rw [ψ_iSup]; congr 1; funext j; rw [ψ_iSup]
      rw [e, ← ψ_inf, this, ψ_bot]
    · rw [← ψ_iSup, ← sSup_eq_iSup', hs_sup, ψ_top]
end OMA.H405127

theorem OMA.solution : type_of% @OMA.S_mo_405127.main := OMA.H405127.X
