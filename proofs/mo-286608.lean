import OMAStatements.S_mo_286608
import Mathlib

/-!
t is an eigenvalue, so there is a nonzero eigenvector u (an eigenvector basis vector).
(->) u flat and nonzero forces u 0 ≠ 0; v = (u 0)⁻¹ • u has v 0 = 1 and all coordinates of
norm 1. If w is another normalized eigenvector, w - v is an eigenvector with first coordinate
0; were it nonzero it would be flat, hence zero: contradiction.
(<-) For a nonzero eigenvector w, w 0 ≠ 0 (else v + w = v by uniqueness), so
(w 0)⁻¹ • w = v, and all ‖w i‖ equal ‖w 0‖.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  have htr : t ∈ Set.range hA.eigenvalues := ht.elim (fun h => h.1) (fun h => h.1)
  obtain ⟨j, hj⟩ := htr
  have hsmul : ∀ (c : ℂ) (w : Fin (n + 1) → ℂ), A *ᵥ w = (t : ℂ) • w →
      A *ᵥ (c • w) = (t : ℂ) • (c • w) := by
    intro c w hw
    rw [Matrix.mulVec_smul, hw, smul_comm]
  have hsub : ∀ w1 w2 : Fin (n + 1) → ℂ, A *ᵥ w1 = (t : ℂ) • w1 → A *ᵥ w2 = (t : ℂ) • w2 →
      A *ᵥ (w1 - w2) = (t : ℂ) • (w1 - w2) := by
    intro w1 w2 h1 h2
    rw [Matrix.mulVec_sub, h1, h2, smul_sub]
  have hadd : ∀ w1 w2 : Fin (n + 1) → ℂ, A *ᵥ w1 = (t : ℂ) • w1 → A *ᵥ w2 = (t : ℂ) • w2 →
      A *ᵥ (w1 + w2) = (t : ℂ) • (w1 + w2) := by
    intro w1 w2 h1 h2
    rw [Matrix.mulVec_add, h1, h2, smul_add]
  obtain ⟨u, hune, hu⟩ : ∃ u : Fin (n + 1) → ℂ, u ≠ 0 ∧ A *ᵥ u = (t : ℂ) • u := by
    refine ⟨_, (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero j), ?_⟩
    have h := hA.mulVec_eigenvectorBasis j
    rw [hj] at h
    exact h
  constructor
  · intro hflat
    have hu0 : u 0 ≠ 0 := by
      intro h0
      apply hune
      funext i
      have := hflat u hune hu i 0
      rw [h0, norm_zero] at this
      exact norm_eq_zero.1 this
    refine ⟨(u 0)⁻¹ • u, hsmul _ _ hu, ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hu0
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      rw [hflat u hune hu i 0]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)
    · intro w hw hw0
      by_contra hne
      have hd : w - (u 0)⁻¹ • u ≠ 0 := sub_ne_zero.2 hne
      have hEd := hsub w ((u 0)⁻¹ • u) hw (hsmul (u 0)⁻¹ u hu)
      have hd0 : (w - (u 0)⁻¹ • u) 0 = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw0, inv_mul_cancel₀ hu0, sub_self]
      apply hd
      funext i
      have := hflat _ hd hEd i 0
      rw [hd0, norm_zero] at this
      exact norm_eq_zero.1 this
  · rintro ⟨v, hEv, hv0, hv1, huniq⟩ w hw hEw
    have hw0 : w 0 ≠ 0 := by
      intro h0
      apply hw
      have := huniq (v + w) (hadd _ _ hEv hEw) (by simp only [Pi.add_apply, hv0, h0, add_zero])
      exact add_left_cancel (this.trans (add_zero v).symm)
    have hwv := huniq ((w 0)⁻¹ • w) (hsmul _ _ hEw)
      (by simp only [Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hw0)
    have hpos : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    have hnorm : ∀ i, ‖w i‖ = ‖w 0‖ := by
      intro i
      have h1 := congrFun hwv i
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 := hv1 i
      rw [← h1, norm_mul, norm_inv] at h2
      calc ‖w i‖ = ‖w 0‖ * (‖w 0‖⁻¹ * ‖w i‖) := (mul_inv_cancel_left₀ hpos _).symm
        _ = ‖w 0‖ := by rw [h2, mul_one]
    intro i k
    rw [hnorm i, hnorm k]
