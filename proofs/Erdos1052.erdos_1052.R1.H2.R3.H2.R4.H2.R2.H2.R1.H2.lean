import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R4.H2.R2.H2.R1.H2: v is injective on [0, 2k). Take s = the values
-- v (2 j), j < k, and f (v (2 j)) = v (2 j + 1) (through an inverse of j -> v (2 j) on [0, k)). Even and
-- odd indices give different values, so s and its image are disjoint, and f is injective on s.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1.H2 := by
  show ∀ (v : ℕ → ℕ) (k : ℕ), (∀ i j : ℕ, i < j → j < 2*k → v i ≠ v j) →
    ∃ (s : Finset ℕ) (f : ℕ → ℕ), s.card = k ∧
      Set.InjOn f (s : Set ℕ) ∧ Disjoint s (s.image f) ∧
      ∀ p ∈ s, ∃ i : ℕ, i+1 < 2*k ∧ v i = p ∧ v (i+1) = f p
  intro v k hv
  have hinj : ∀ i j, i < 2*k → j < 2*k → v i = v j → i = j := by
    intro i j hi hj h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd h (hv i j hij hj)
    · exact hij
    · exact absurd h.symm (hv j i hij hi)
  classical
  let e : ℕ → ℕ := fun j => v (2*j)
  let g : ℕ → ℕ := Function.invFunOn e (Finset.range k : Set ℕ)
  have hg : ∀ p ∈ (Finset.range k).image e, g p ∈ Finset.range k ∧ e (g p) = p := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hex : ∃ a ∈ (Finset.range k : Set ℕ), e a = e j := ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    exact ⟨Finset.mem_coe.mp (Function.invFunOn_mem hex), Function.invFunOn_eq hex⟩
  refine ⟨(Finset.range k).image e, fun p => v (2 * g p + 1), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have h2 : 2 * i = 2 * j := hinj (2*i) (2*j) (by omega) (by omega) h
    omega
  · intro p1 hp1 p2 hp2 h
    obtain ⟨g1, e1⟩ := hg p1 (Finset.mem_coe.mp hp1)
    obtain ⟨g2, e2⟩ := hg p2 (Finset.mem_coe.mp hp2)
    have h1 := Finset.mem_range.mp g1
    have h2 := Finset.mem_range.mp g2
    have h3 : 2 * g p1 + 1 = 2 * g p2 + 1 := hinj _ _ (by omega) (by omega) h
    calc p1 = e (g p1) := e1.symm
      _ = e (g p2) := by
        show v (2 * g p1) = v (2 * g p2)
        congr 1
        omega
      _ = p2 := e2
  · rw [Finset.disjoint_left]
    intro p hp hpf
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hpf
    obtain ⟨gq, _⟩ := hg q hq
    have hgq := Finset.mem_range.mp gq
    have hj' := Finset.mem_range.mp hj
    have h3 : 2 * g q + 1 = 2 * j := hinj _ _ (by omega) (by omega) hqe
    omega
  · intro p hp
    obtain ⟨g1, e1⟩ := hg p hp
    have h1 := Finset.mem_range.mp g1
    exact ⟨2 * g p, by omega, e1, rfl⟩
