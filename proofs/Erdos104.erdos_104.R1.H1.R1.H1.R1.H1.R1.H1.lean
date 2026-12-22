import OMAReductions.R_Erdos104_erdos_104_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos104.erdos_104.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos104.erdos_104.R1.H1.R1.H1.R1.H1.R1
-- Credit: @survexman

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨1, fun Q hQ _ T hT hall => ?_⟩
  obtain ⟨p, hp⟩ : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg := hall p hp
  set S := T.filter (fun s => p ∈ s) with hS
  -- each circle through p meets Q \ {p} in two points
  have hm : ∀ s ∈ S, 2 ≤ ((Q.erase p).bipartiteAbove (fun s q => q ∈ s) s).card := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨_, h3, _⟩ := hT s hs.1
    have : (Q.erase p).bipartiteAbove (fun s q => q ∈ s) s = (Q.filter fun q => q ∈ s).erase p := by
      ext q; simp [Finset.bipartiteAbove, and_assoc]
    rw [this, Finset.card_erase_of_mem (by simp [hp, hs.2]), h3]
  -- two distinct points lie on at most two unit circles
  have hn : ∀ q ∈ Q.erase p, (S.bipartiteBelow (fun s q => q ∈ s) q).card ≤ 2 := by
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
    simp only [Finset.bipartiteBelow, Finset.mem_filter, hS] at ha hb hc
    have rad : ∀ s ∈ T, s.radius = 1 := fun s hs => (hT s hs).1
    have key : ∀ s ∈ T, p ∈ s → q ∈ s →
        s.center ∈ (⟨p, 1⟩ : Sphere ℝ²) ∧ s.center ∈ (⟨q, 1⟩ : Sphere ℝ²) := by
      intro s hs h1 h2
      rw [EuclideanGeometry.mem_sphere] at h1 h2 ⊢
      rw [EuclideanGeometry.mem_sphere]
      simp only at *
      rw [rad s hs] at h1 h2
      exact ⟨by rw [dist_comm]; exact h1, by rw [dist_comm]; exact h2⟩
    have hcen : ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → s₁.center ≠ s₂.center := by
      intro s₁ h₁ s₂ h₂ hne heq
      exact hne (EuclideanGeometry.Sphere.ext heq (by rw [rad s₁ h₁, rad s₂ h₂]))
    have hsph : (⟨p, 1⟩ : Sphere ℝ²) ≠ ⟨q, 1⟩ := by
      intro h; apply hqp; exact (congrArg Sphere.center h).symm
    have ka := key a ha.1.1 ha.1.2 ha.2
    have kb := key b hb.1.1 hb.1.2 hb.2
    have kc := key c hc.1.1 hc.1.2 hc.2
    have := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) hsph
      (hcen a ha.1.1 b hb.1.1 hab) ka.1 kb.1 kc.1 ka.2 kb.2 kc.2
    rcases this with h | h
    · exact hcen a ha.1.1 c hc.1.1 hac h.symm
    · exact hcen b hb.1.1 c hc.1.1 hbc h.symm
  have hcount := Finset.card_mul_le_card_mul (fun s q => q ∈ s) hm hn
  rw [Finset.card_erase_of_mem hp] at hcount
  have h1 : S.card ≤ Q.card - 1 := by omega
  have h2 : (Q.card : ℝ) ≤ (S.card : ℝ) := hdeg
  have h3 : Q.card ≤ S.card := by exact_mod_cast h2
  omega
