import OMAStatements.S_mo_228553
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w6_228553

open OMA.S_mo_228553

theorem sigma_zero {J : Type} [AddCommGroup J] (sigma : J → J) (h : IsInvolutionHom sigma) :
    sigma 0 = 0 := by
  have := h.1 0 0
  simp at this
  exact this

theorem sigma_sum {J : Type} [AddCommGroup J] (sigma : J → J) (h : IsInvolutionHom sigma)
    {d : Nat} (f : Fin d → J) : sigma (∑ i, f i) = ∑ i, sigma (f i) := by
  let g : J →+ J := ⟨⟨sigma, sigma_zero sigma h⟩, h.1⟩
  exact map_sum g f Finset.univ

theorem part1 : ∀ {J J' : Type} [AddCommGroup J] [AddCommGroup J']
      (sigma : J → J) (push : J → J') (pull : J' → J),
      IsDoubleCoverData sigma push pull →
      (∀ z : J, InPrym sigma z → push z = 0 ∧ sigma z = -z) ∧
      (∀ y : J, push y = 0 → sigma y = -y ∧ InPrym sigma (y + y)) ∧
      (∀ z : J, (∃ w : J', z = pull w) → InPrym sigma z → z + z = 0) ∧
      (∀ x : J, x + x = pull (push x) + (x - sigma x)) := by
  intro J J' _ _ sigma push pull h
  obtain ⟨⟨hsa, hss⟩, hpa, hla, hpp, hps, hsp⟩ := h
  have hs0 : sigma 0 = 0 := by have := hsa 0 0; simp at this; exact this
  have hp0 : push 0 = 0 := by have := hpa 0 0; simp at this; exact this
  have hl0 : pull 0 = 0 := by have := hla 0 0; simp at this; exact this
  have hsneg : ∀ x, sigma (-x) = -sigma x := by
    intro x; have := hsa x (-x); rw [add_neg_cancel, hs0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hpneg : ∀ x, push (-x) = -push x := by
    intro x; have := hpa x (-x); rw [add_neg_cancel, hp0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hssub : ∀ x y, sigma (x - y) = sigma x - sigma y := by
    intro x y; rw [sub_eq_add_neg, hsa, hsneg, ← sub_eq_add_neg]
  have hpsub : ∀ x y, push (x - y) = push x - push y := by
    intro x y; rw [sub_eq_add_neg, hpa, hpneg, ← sub_eq_add_neg]
  have prym : ∀ z, InPrym sigma z → push z = 0 ∧ sigma z = -z := by
    rintro z ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hpsub, hps, sub_self]
    · rw [hssub, hss]; abel
  refine ⟨prym, ?_, ?_, ?_⟩
  · intro y hy
    have h1 := hpp y
    rw [hy, hl0] at h1
    have hsy : sigma y = -y := (neg_eq_of_add_eq_zero_right h1.symm).symm
    refine ⟨hsy, y, ?_⟩
    rw [hsy]; abel
  · rintro z ⟨w, rfl⟩ hz
    have h2 := (prym _ hz).2
    rw [hsp] at h2
    have : pull w + pull w = pull w - -pull w := by abel
    rw [this, ← h2, sub_self]
  · intro x
    rw [hpp]; abel

theorem part2 : ∀ {R : Type} [CommRing R] {g : Nat} (half : R)
      (T : (Fin g → R) → (Fin g → R)),
      (2 : R) * half = 1 →
      IsLinearInvolution T →
      (∀ u : Fin g → R,
        (∀ i : Fin g, projPlus half T u i + projMinus half T u i = u i) ∧
        T (projPlus half T u) = projPlus half T u ∧
        T (projMinus half T u) = (fun i => -(projMinus half T u i)) ∧
        projPlus half T (projPlus half T u) = projPlus half T u ∧
        projMinus half T (projMinus half T u) = projMinus half T u ∧
        projPlus half T (projMinus half T u) = (fun _ => 0) ∧
        projMinus half T (projPlus half T u) = (fun _ => 0)) ∧
      (∀ v : Fin g → Fin g → R,
        (∀ w : Fin g → R, ∃ c : Fin g → R, linComb c v = w) →
        ∀ w : Fin g → R, T w = (fun i => -(w i)) →
          ∃ c : Fin g → R, linComb c (fun j => projMinus half T (v j)) = w) := by
  intro R _ g half T h2 hT
  obtain ⟨hadd, hsmul, hinv⟩ := hT
  have T0 : T 0 = 0 := by
    have := hsmul 0 0
    simp only [zero_mul] at this
    exact this
  let L : (Fin g → R) →+ (Fin g → R) := ⟨⟨T, T0⟩, fun u v => hadd u v⟩
  have Tsub : ∀ u v : Fin g → R, T (fun j => u j - v j) = fun i => T u i - T v i := by
    intro u v
    have := L.map_sub u v
    exact this
  have TP : ∀ u, T (projPlus half T u) = fun i => half * (T u i + u i) := by
    intro u
    have e1 := hsmul half (fun j => u j + T u j)
    have e2 := hadd u (T u)
    rw [hinv] at e2
    change T (fun i => half * (u i + T u i)) = _
    rw [e1, e2]
  have TM : ∀ u, T (projMinus half T u) = fun i => half * (T u i - u i) := by
    intro u
    have e1 := hsmul half (fun j => u j - T u j)
    have e2 := Tsub u (T u)
    rw [hinv] at e2
    change T (fun i => half * (u i - T u i)) = _
    rw [e1, e2]
  refine ⟨fun u => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; simp only [projPlus, projMinus]
    linear_combination (u i) * h2
  · rw [TP]; funext i; simp only [projPlus]; ring
  · rw [TM]; funext i; simp only [projMinus]; ring
  · funext i
    change half * (projPlus half T u i + T (projPlus half T u) i) = _
    rw [TP]; simp only [projPlus]
    linear_combination (half * (u i + T u i)) * h2
  · funext i
    change half * (projMinus half T u i - T (projMinus half T u) i) = _
    rw [TM]; simp only [projMinus]
    linear_combination (half * (u i - T u i)) * h2
  · funext i
    change half * (projMinus half T u i + T (projMinus half T u) i) = _
    rw [TM]; simp only [projMinus]; ring
  · funext i
    change half * (projPlus half T u i - T (projPlus half T u) i) = _
    rw [TP]; simp only [projPlus]; ring
  · intro v hv w hw
    obtain ⟨c, hc⟩ := hv w
    refine ⟨c, ?_⟩
    have hlc : ∀ (c : Fin g → R) (v : Fin g → Fin g → R),
        linComb c v = ∑ j, c j • v j := by
      intro c v; funext i; simp [linComb, Finset.sum_apply]
    have hTw : T w = ∑ j, c j • T (v j) := by
      rw [← hc, hlc]
      change L (∑ j, c j • v j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact hsmul (c j) (v j)
    funext i
    have hwi := congrFun hTw i
    rw [hw] at hwi
    have hci := congrFun hc i
    simp only [linComb] at hci ⊢
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hwi
    simp only [projMinus]
    have : ∑ j, c j * (half * (v j i - T (v j) i)) =
        half * (∑ j, c j * v j i - ∑ j, c j * T (v j) i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_); ring
    rw [this, hci, ← hwi]
    linear_combination (w i) * h2

theorem part3 : ∀ {C J : Type} [AddCommGroup J] (alpha : C → J) (sigma : J → J) (d : Nat),
      IsInvolutionHom sigma →
      IsSymmetricMap d (abelPrymSum alpha sigma (d := d)) ∧
      (∀ p : Fin d → C, InPrym sigma (abelPrymSum alpha sigma p)) ∧
      ((∀ x : J, ∃ p : Fin d → C, ∑ i : Fin d, alpha (p i) = x) →
        ∀ z : J, InPrym sigma z → ∃ p : Fin d → C, abelPrymSum alpha sigma p = z) := by
  intro C J _ alpha sigma d hs
  have key : ∀ p : Fin d → C,
      abelPrymSum alpha sigma p = (∑ i, alpha (p i)) - sigma (∑ i, alpha (p i)) := by
    intro p
    rw [sigma_sum sigma hs, ← Finset.sum_sub_distrib]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro π πInv h1 h2 p
    let e : Fin d ≃ Fin d := ⟨π, πInv, h1, h2⟩
    exact Equiv.sum_comp e (fun i => alpha (p i) - sigma (alpha (p i)))
  · intro p
    exact ⟨_, key p⟩
  · intro hsurj z ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hsurj x
    exact ⟨p, by rw [key, hp, hx]⟩

theorem part4 : ∀ {C P Q : Type} [AddCommGroup P] (d N : Nat)
      (q : P → Q) (Gamma : P → Prop),
      (∀ y : Q, ∃ x : P, q x = y) →
      (∀ x y : P, q x = q y ↔ Gamma (x - y)) →
      (∀ γ : P, Gamma γ → N • γ = 0) →
      (∀ z : P, ∃ x : P, N • x = z) →
      ∃ chi : Q → P,
        (∀ x : P, chi (q x) = N • x) ∧
        (∀ chi' : Q → P, (∀ x : P, chi' (q x) = N • x) → chi' = chi) ∧
        (∀ x1 x2 : P, chi (q (x1 + x2)) = chi (q x1) + chi (q x2)) ∧
        (∀ z : P, ∃ y : Q, chi y = z) ∧
        (∀ psi : (Fin d → C) → Q,
          IsSymmetricMap d psi →
          (∀ y : Q, ∃ p : Fin d → C, psi p = y) →
          IsSymmetricMap d (fun p => chi (psi p)) ∧
          (∀ z : P, ∃ p : Fin d → C, chi (psi p) = z)) := by
  intro C P Q _ d N q Gamma hq hG hN hNs
  let chi : Q → P := fun y => N • Classical.choose (hq y)
  have hchi : ∀ x : P, chi (q x) = N • x := by
    intro x
    have h := Classical.choose_spec (hq (q x))
    have hg := (hG _ _).1 h
    have := hN _ hg
    rw [smul_sub, sub_eq_zero] at this
    exact this
  refine ⟨chi, hchi, ?_, ?_, ?_, ?_⟩
  · intro chi' h'
    funext y
    obtain ⟨x, rfl⟩ := hq y
    rw [h', hchi]
  · intro x1 x2
    rw [hchi, hchi, hchi, smul_add]
  · intro z
    obtain ⟨x, rfl⟩ := hNs z
    exact ⟨q x, hchi x⟩
  · intro psi hpsi hsurj
    refine ⟨?_, ?_⟩
    · intro π πInv h1 h2 p
      show chi (psi _) = chi (psi p)
      rw [hpsi π πInv h1 h2 p]
    · intro z
      obtain ⟨x, rfl⟩ := hNs z
      obtain ⟨p, hp⟩ := hsurj (q x)
      exact ⟨p, by rw [hp, hchi]⟩

end OMA.X210w6_228553

theorem OMA.solution : type_of% @OMA.S_mo_228553.main :=
  ⟨OMA.X210w6_228553.part1, OMA.X210w6_228553.part2, OMA.X210w6_228553.part3,
    OMA.X210w6_228553.part4⟩
