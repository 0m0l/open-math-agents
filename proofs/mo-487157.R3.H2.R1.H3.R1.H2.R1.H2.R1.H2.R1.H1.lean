import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.S_mo_487157

namespace OMA.P_mo_487157_H1

private lemma geom_sum_ne_zero {L : Type} [Field L] {p : ℕ} {c : L}
    (hc : (c = 1 ∧ (p : L) ≠ 0) ∨ c ^ p ≠ 1) :
    (∑ x ∈ Finset.range p, c ^ x) ≠ 0 := by
  rcases hc with ⟨rfl, hp⟩ | hpow
  · simpa using hp
  · intro hzero
    have hmul : (c - 1) * (∑ x ∈ Finset.range p, c ^ x) = c ^ p - 1 := by
      have := geom_sum_mul c p
      linear_combination this
    rw [hzero, mul_zero] at hmul
    exact hpow (sub_eq_zero.mp hmul.symm)

private lemma tile_sum_zero {L : Type} [Field L] {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    {T₁ T₂ : Finset Cell} (hcong : Congruent T₁ T₂)
    (hvan : ∀ sx sy : ℤ, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) → ∀ swap : Bool,
      (∑ z ∈ T₁,
        a ^ (if swap then sx * z.2 else sx * z.1) *
        b ^ (if swap then sy * z.1 else sy * z.2)) = 0) :
    (∑ z ∈ T₂, a ^ z.1 * b ^ z.2) = 0 := by
  obtain ⟨shift, sx, sy, swap, hsx, hsy, hmem⟩ := hcong
  let f : Cell → Cell := fun x =>
    let coords := if swap then (x.2, x.1) else x
    (shift.1 + sx * coords.1, shift.2 + sy * coords.2)
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    cases swap <;> simp only [f, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    · have h1 : x₁.1 = x₂.1 := by
        have h' := add_left_cancel h.1; rcases hsx with rfl | rfl <;> linarith
      have h2 : x₁.2 = x₂.2 := by
        have h' := add_left_cancel h.2; rcases hsy with rfl | rfl <;> linarith
      exact Prod.ext h1 h2
    · have h1 : x₁.2 = x₂.2 := by
        have h' := add_left_cancel h.1; rcases hsx with rfl | rfl <;> linarith
      have h2 : x₁.1 = x₂.1 := by
        have h' := add_left_cancel h.2; rcases hsy with rfl | rfl <;> linarith
      exact Prod.ext h2 h1
  have hT2_eq : T₂ = T₁.image f := by
    ext y
    simp only [Finset.mem_image, hmem y]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [hT2_eq, Finset.sum_image (fun x₁ _ x₂ _ h => hf_inj h)]
  have hfactor : ∀ x ∈ T₁,
      a ^ (f x).1 * b ^ (f x).2 =
        (a ^ shift.1 * b ^ shift.2) *
          (a ^ (if swap then sx * x.2 else sx * x.1) *
           b ^ (if swap then sy * x.1 else sy * x.2)) := by
    intro x _
    cases swap <;> simp only [f, Bool.false_eq_true, ↓reduceIte, zpow_add₀ ha, zpow_add₀ hb] <;> ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, hvan sx sy hsx hsy swap, mul_zero]

end OMA.P_mo_487157_H1

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p tiles hp _ _ hcong hdisj hcover
  rintro ⟨i, L, inst, a, b, ha, hb, hvan, hcond_a, hcond_b⟩
  letI := inst
  let board : Finset Cell :=
    (Finset.range p).biUnion fun (x : ℕ) => (Finset.range p).image fun (y : ℕ) => ((x : ℤ), (y : ℤ))
  have hboard_eq : Finset.univ.biUnion tiles = board := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hcover, board,
      Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · intro ⟨hx0, hx1, hy0, hy1⟩
      exact ⟨x.toNat, by omega, y.toNat, by omega, by omega, by omega⟩
    · rintro ⟨u, hu, v, hv, rfl, rfl⟩
      omega
  have hzero : (∑ z ∈ board, a ^ z.1 * b ^ z.2) = 0 := by
    rw [← hboard_eq, Finset.sum_biUnion]
    · apply Finset.sum_eq_zero; intro j _
      exact OMA.P_mo_487157_H1.tile_sum_zero ha hb (hcong i j) hvan
    · intro j₁ _ j₂ _ hne
      exact hdisj j₁ j₂ hne
  have hsum_board : (∑ z ∈ board, a ^ z.1 * b ^ z.2) =
      (∑ x ∈ Finset.range p, a ^ x) * (∑ y ∈ Finset.range p, b ^ y) := by
    unfold board
    rw [Finset.sum_biUnion]
    · have hinner : ∀ x ∈ Finset.range p,
          (∑ z ∈ (Finset.range p).image (fun (y : ℕ) => ((x : ℤ), (y : ℤ))), a ^ z.1 * b ^ z.2) =
            a ^ x * (∑ y ∈ Finset.range p, b ^ y) := by
        intro x _
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp [zpow_natCast]
        · intro y₁ _ y₂ _ h
          exact Int.ofNat.inj (congrArg Prod.snd h)
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    · intro x₁ _ x₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_image] at hz1 hz2
      obtain ⟨y₁, _, rfl⟩ := hz1
      obtain ⟨y₂, _, h⟩ := hz2
      have := congrArg Prod.fst h
      exact hne (Int.ofNat.inj this).symm
  rw [hsum_board] at hzero
  exact mul_ne_zero (OMA.P_mo_487157_H1.geom_sum_ne_zero hcond_a)
    (OMA.P_mo_487157_H1.geom_sum_ne_zero hcond_b) hzero
