import OMAStatements.S_mo_269607

open OMA.S_mo_269607
open scoped Manifold ContDiff

namespace OMA.P_mo_269607

private lemma zeroDimSubsingleton : Subsingleton (E 0) := by
  constructor
  intro x y
  ext i
  exact Fin.elim0 i

end OMA.P_mo_269607

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269607.main) := by
  intro h
  have hsub := OMA.P_mo_269607.zeroDimSubsingleton
  let f : E 0 × E 1 → ℝ := fun _ => 0
  have hs : ContMDiffOn ((𝓘(ℝ, E 0)).prod 𝓘(ℝ, E 1)) 𝓘(ℝ, ℝ) ∞ f
      (Set.univ ×ˢ Disk 1) := contMDiff_const.contMDiffOn
  have hm : ∀ b : Disk 1, HasNondegenerateCriticalPoints 0 (fun x => f (x, b.val)) := by
    intro b x e g hcrit
    exact fun u v _ => @Subsingleton.elim (E 0) hsub u v
  obtain ⟨L, _, hL⟩ := h 0 1 (E 0) f hs hm
  let b : Disk 1 := ⟨0, by simp [Disk]⟩
  obtain ⟨v, hv⟩ := hL 0 b (1 : ℝ)
  have hv0 : v = 0 := @Subsingleton.elim (E 0) hsub v 0
  rw [hv0, map_zero] at hv
  exact zero_ne_one hv
