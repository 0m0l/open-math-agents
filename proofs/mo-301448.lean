import OMAStatements.S_mo_301448
import Mathlib

namespace OMA301448

open Finset

theorem count (p : ℕ) [hp : Fact p.Prime] (w₁ w₂ : ZMod p → ℤ) (h1 : ∃ s t, w₁ s ≠ w₁ t)
    (h2 : ∃ s t, w₂ s ≠ w₂ t) :
    2 * p - 2 ≤ ((univ : Finset (ZMod p × ZMod p)).filter
      (fun st => w₁ st.1 + w₂ st.2 ≠ 0)).card := by
  obtain ⟨s1, s2, hs⟩ := h1
  obtain ⟨t1, t2, ht⟩ := h2
  have ht12 : t1 ≠ t2 := fun h => ht (h ▸ rfl)
  set σ : ZMod p → ZMod p := fun t => if w₁ s1 + w₂ t ≠ 0 then s1 else s2 with hσdef
  set τ : ZMod p → ZMod p := fun s => if w₁ s + w₂ t1 ≠ 0 then t1 else t2 with hτdef
  have hσ : ∀ t, w₁ (σ t) + w₂ t ≠ 0 := by
    intro t
    simp only [hσdef]
    split_ifs with h
    · exact h
    · push Not at h
      intro h'
      apply hs
      linarith
  have hτ : ∀ s, w₁ s + w₂ (τ s) ≠ 0 := by
    intro s
    simp only [hτdef]
    split_ifs with h
    · exact h
    · push Not at h
      intro h'
      apply ht
      linarith
  have hτv : ∀ s, τ s = t1 ∨ τ s = t2 := by
    intro s
    simp only [hτdef]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  set U : Finset (ZMod p) := ((univ : Finset (ZMod p)).erase t1).erase t2 with hU
  set A := U.image (fun t => (σ t, t)) with hA
  set B := (univ : Finset (ZMod p)).image (fun s => (s, τ s)) with hB
  have hUc : U.card = p - 2 := by
    rw [hU, card_erase_of_mem (mem_erase.2 ⟨ht12.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  have hAc : A.card = p - 2 := by
    rw [hA, card_image_of_injective _ (fun a b h => congrArg Prod.snd h), hUc]
  have hBc : B.card = p := by
    rw [hB, card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_univ, ZMod.card]
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    rw [hA, mem_image] at hxA
    rw [hB, mem_image] at hxB
    obtain ⟨t, htU, rfl⟩ := hxA
    obtain ⟨s, _, hst⟩ := hxB
    have h2 : τ s = t := congrArg Prod.snd hst
    rw [hU, mem_erase, mem_erase] at htU
    rcases hτv s with h | h
    · exact htU.2.1 (h2 ▸ h)
    · exact htU.1 (h2 ▸ h)
  have hsub : A ∪ B ⊆ (univ : Finset (ZMod p × ZMod p)).filter
      (fun st => w₁ st.1 + w₂ st.2 ≠ 0) := by
    intro x hx
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with h | h
    · rw [hA, mem_image] at h
      obtain ⟨t, _, rfl⟩ := h
      exact hσ t
    · rw [hB, mem_image] at h
      obtain ⟨s, _, rfl⟩ := h
      exact hτ s
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hAc, hBc] at this
  have := hp.out.two_le
  omega

end OMA301448

open OMA.S_mo_301448 in
theorem OMA.solution : type_of% @OMA.S_mo_301448.main := by
  intro p _ _ d₁ d₂ hd w₁ w₂ h1 h2
  have hinj : Function.Injective (fun x : ZMod p × ZMod p => (lineIdx p d₁ x, lineIdx p d₂ x)) := by
    intro x y hxy
    simp only [lineIdx, Prod.mk.injEq] at hxy
    obtain ⟨e1, e2⟩ := hxy
    have k1 : (d₁.1 * d₂.2 - d₁.2 * d₂.1) * (x.1 - y.1) = 0 := by
      linear_combination d₁.1 * e2 - d₂.1 * e1
    have k2 : (d₁.1 * d₂.2 - d₁.2 * d₂.1) * (x.2 - y.2) = 0 := by
      linear_combination d₁.2 * e2 - d₂.2 * e1
    rcases mul_eq_zero.mp k1 with h | h
    · exact absurd h hd
    rcases mul_eq_zero.mp k2 with h' | h'
    · exact absurd h' hd
    exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp h')
  have hbij : Function.Bijective (fun x : ZMod p × ZMod p => (lineIdx p d₁ x, lineIdx p d₂ x)) :=
    (Finite.injective_iff_bijective).mp hinj
  set e := Equiv.ofBijective _ hbij with he
  have hc := OMA301448.count p w₁ w₂ h1 h2
  refine le_trans hc (le_of_eq ?_)
  apply Finset.card_bij (fun x _ => e.symm x)
  · intro st hst
    rw [Finset.mem_filter] at hst ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have : e (e.symm st) = st := e.apply_symm_apply st
    rw [he, Equiv.ofBijective_apply] at this
    have h1' : lineIdx p d₁ (e.symm st) = st.1 := congrArg Prod.fst this
    have h2' : lineIdx p d₂ (e.symm st) = st.2 := congrArg Prod.snd this
    rw [h1', h2']
    exact hst.2
  · intro a _ b _ hab
    exact e.symm.injective hab
  · intro x hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2⟩
