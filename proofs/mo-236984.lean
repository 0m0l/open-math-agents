import OMAStatements.S_mo_236984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236984.main := by
  intro V W _ _ _ _ E C H d P L L₂ closed pe pc ph comm cartan ψ h s _hψ hh hs
  have hkerH : ∀ x ∈ H, d x = 0 := fun x hx => by
    have : x ∈ LinearMap.ker d := by rw [closed]; exact Submodule.mem_sup_right hx
    exact this
  have hkerE : ∀ x ∈ E, d x = 0 := fun x hx => by
    have : x ∈ LinearMap.ker d := by rw [closed]; exact Submodule.mem_sup_left hx
    exact this
  have part1 : ∀ k ∈ H, d (s + k + L (ψ + h)) = d s + L₂ (d ψ) := by
    intro k hk
    rw [map_add, map_add, comm, map_add, map_add, hkerH k hk, hkerH h hh]; simp
  have hP : ∀ k ∈ H, P (s + k + L (ψ + h)) = k + P (L ψ) := by
    intro k hk
    rw [map_add, map_add, map_add, map_add, pc s hs, ph k hk, pe _ (cartan h hh)]; simp
  refine ⟨part1, fun k hk => ⟨fun hE => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rw [← part1 k hk]; exact hkerE _ hE
  · have := hP k hk
    rw [pe _ hE] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  · have hmem : s + k + L (ψ + h) ∈ LinearMap.ker d := by
      show d _ = 0
      rw [part1 k hk, h1]
    rw [closed, Submodule.mem_sup] at hmem
    obtain ⟨y, hy, z, hz, hyz⟩ := hmem
    have hPx := hP k hk
    rw [← hyz, map_add, pe y hy, ph z hz, zero_add, h2, neg_add_cancel] at hPx
    rw [← hyz, hPx, add_zero]
    exact hy
