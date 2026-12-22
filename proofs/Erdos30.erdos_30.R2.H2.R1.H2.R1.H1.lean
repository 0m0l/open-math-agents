import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H2_R1
import Mathlib

-- x = min A, y = max A. Differences a - b (a != b) are distinct nonzero integers in [-(y-x), y-x];
-- the shift a -> a - x + 1 maps A injectively onto a Sidon subset of [1, y-x+1].

namespace OMA.P_E30R2H2R1H2R1H1

theorem h1 : OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1.H1 := by
  intro A hA h2
  classical
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hx : A.min' hne ∈ A := A.min'_mem hne
  have hy : A.max' hne ∈ A := A.max'_mem hne
  have hxa : ∀ a ∈ A, A.min' hne ≤ a := fun a ha => A.min'_le a ha
  have hay : ∀ a ∈ A, a ≤ A.max' hne := fun a ha => A.le_max' a ha
  set x := A.min' hne
  set y := A.max' hne
  have hxy : x ≤ y := hxa y hy
  refine ⟨x, hx, y, hy, hxy, ?_, ?_⟩
  · have hinj : Set.InjOn (fun z : ℕ × ℕ => (z.1 : ℤ) - z.2) (A.offDiag : Set (ℕ × ℕ)) := by
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hh
      simp only [Finset.mem_coe, Finset.mem_offDiag] at hab hcd
      simp only at hh
      have h' : a + d = c + b := by omega
      rcases hA a hab.1 c hcd.1 d hcd.2.1 b hab.2.1 h' with ⟨e1, e2⟩ | ⟨e1, _⟩
      · rw [e1, e2]
      · exact absurd e1 hab.2.2
    have hsub : A.offDiag.image (fun z : ℕ × ℕ => (z.1 : ℤ) - z.2) ⊆
        (Finset.Icc (-((y : ℤ) - x)) ((y : ℤ) - x)).erase 0 := by
      intro z hz
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_offDiag] at hab
      have h1 := hxa a hab.1
      have h2 := hay a hab.1
      have h3 := hxa b hab.2.1
      have h4 := hay b hab.2.1
      have h5 := hab.2.2
      simp only [Finset.mem_erase, Finset.mem_Icc]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    have hcard := Finset.card_le_card hsub
    have h0 : (0 : ℤ) ∈ Finset.Icc (-((y : ℤ) - x)) ((y : ℤ) - x) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.card_image_of_injOn hinj, Finset.offDiag_card, Finset.card_erase_of_mem h0,
      Int.card_Icc] at hcard
    have e : ((((y : ℤ) - x) + 1 - -((y : ℤ) - x))).toNat = 2 * (y - x) + 1 := by omega
    rw [e] at hcard
    rw [Nat.mul_sub_one]
    generalize A.card * A.card = s at hcard ⊢
    omega
  · set B := A.image (fun a => a - x + 1) with hB
    have hBinj : Set.InjOn (fun a => a - x + 1) (A : Set ℕ) := by
      intro a ha b hb hh
      simp only at hh
      have := hxa a ha
      have := hxa b hb
      omega
    have hBcard : B.card = A.card := Finset.card_image_of_injOn hBinj
    have hBsub : B ⊆ Finset.Icc 1 (y - x + 1) := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      have := hxa a ha
      have := hay a ha
      simp only [Finset.mem_Icc]
      omega
    have hBS : IsSidon (B : Set ℕ) := by
      intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
      simp only [hB, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
      obtain ⟨a1, ha1, rfl⟩ := hi₁
      obtain ⟨b1, hb1, rfl⟩ := hj₁
      obtain ⟨a2, ha2, rfl⟩ := hi₂
      obtain ⟨b2, hb2, rfl⟩ := hj₂
      have k1 := hxa a1 ha1
      have k2 := hxa b1 hb1
      have k3 := hxa a2 ha2
      have k4 := hxa b2 hb2
      rcases hA a1 ha1 b1 hb1 a2 ha2 b2 hb2 (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left
        exact ⟨by rw [e1], by rw [e2]⟩
      · right
        exact ⟨by rw [e1], by rw [e2]⟩
    rw [← hBcard]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBsub, hBS⟩)

end OMA.P_E30R2H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1.H1 := OMA.P_E30R2H2R1H2R1H1.h1
