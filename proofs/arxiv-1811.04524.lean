import OMAStatements.S_arxiv_1811_04524
import Mathlib

open OMA.S_arxiv_1811_04524 in
lemma OMA.avg_aux {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] (φ : Module.Dual ℂ V)
    (hφ : ∀ (g : H) (v : V), φ (ρ g.1 v) = φ v) (v : V) :
    φ (average ρ H v) = φ v := by
  unfold average
  simp [map_sum, hφ, Finset.card_univ]

open OMA.S_arxiv_1811_04524 in
lemma OMA.davg_aux {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] (φ : Module.Dual ℂ V)
    (v : V) (hv : ∀ g : H, ρ g.1 v = v) : dualAverage ρ H φ v = φ v := by
  unfold dualAverage
  have : ∀ g : H, ρ (g.1⁻¹) v = v := fun g => by simpa using hv g⁻¹
  simp [this, Finset.card_univ]

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524.main := by
  intro d V _ _ ρ H Hup Hdown _ _ _ da db φ hφ
  have h1 : ((da:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero da
  have h2 : ((db:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero db
  refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
  · rw [OMA.davg_aux ρ Hup φ v hv, map_smul, OMA.avg_aux ρ H φ hφ, smul_eq_mul]
    field_simp
  · rw [OMA.davg_aux ρ Hdown φ v hv, map_smul, OMA.avg_aux ρ H φ hφ, smul_eq_mul]
    field_simp
