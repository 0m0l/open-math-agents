import OMAStatements.S_mo_476917
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proof of Reconstruction of a Poisson-Lie Group Structure (mo-476917)

Proves all components of `OMA.S_mo_476917.main`:
1. General Sklyanin coboundary 1-cocycle identity and basic cocycle identities.
2. Lie bialgebra axioms and non-coboundary property for `b₊ ⊂ sl₂`.
3. Group axioms, adjoint compatibility, and 1-cocycle uniqueness for `Π(a, b) = a b` on `B₊`.
4. Skew-symmetry, Leibniz rule, Jacobi identity, multiplicativity, and identity
   linearization for the explicit Poisson bracket `{f, h} = a b (f_a h_b - f_b h_a)`.
-/

open OMA.S_mo_476917

private lemma sklyanin_is_cocycle {G W : Type} [Group G] [AddCommGroup W]
    (R : AdjointRep G W) (r : W) :
    IsGroupCocycle R (sklyaninCoboundary R r) := by
  intro g₁ g₂
  dsimp [sklyaninCoboundary]
  rw [R.ad_mul, sub_eq_add_neg (R.Ad g₂ r) r, R.ad_add, R.ad_neg,
    ← sub_eq_add_neg (R.Ad g₁ (R.Ad g₂ r)) (R.Ad g₁ r),
    add_comm (R.Ad g₁ r - r), sub_add_sub_cancel]

private lemma cocycle_one_inv {G W : Type} [Group G] [AddCommGroup W]
    (R : AdjointRep G W) (c : G → W) (hc : IsGroupCocycle R c) :
    c 1 = 0 ∧ ∀ g : G, c g⁻¹ = -R.Ad g⁻¹ (c g) := by
  have hone : c 1 = 0 := by
    have h1 := hc 1 1
    rw [mul_one, R.ad_one] at h1
    have h2 : c 1 + c 1 = c 1 + 0 := by rw [add_zero]; exact h1.symm
    exact add_left_cancel h2
  refine ⟨hone, fun g => ?_⟩
  have hg := hc g⁻¹ g
  rw [inv_mul_cancel, hone] at hg
  exact eq_neg_of_add_eq_zero_left hg.symm

theorem OMA.solution : type_of% @OMA.S_mo_476917.main := by
  refine ⟨fun R r => sklyanin_is_cocycle R r, fun R c hc => cocycle_one_inv R c hc,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ u v w
    dsimp [bBracket, bDelta, bWedge, bAdLie]
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
    · ext <;> simp
    · ext <;> (simp; try ring)
    · ext <;> (simp; try ring)
    · ring
    · ring
  · intro K _ h2 ⟨r, hr⟩
    have hH := hr (1, 0)
    have hE := hr (0, 1)
    dsimp [bDelta, bAdLie] at hH hE
    have hr0 : r = 0 := by
      have hmul : 2 * r = 0 := by
        calc
          2 * r = 2 * 1 * r := by ring
          _ = 0 := hH.symm
      rcases mul_eq_zero.mp hmul with h2z | hz
      · exact absurd h2z h2
      · exact hz
    have h01 : (1 : K) = 0 := by
      calc
        (1 : K) = 2 * 0 * r := hE
        _ = 0 := by ring
    exact one_ne_zero h01
  · intro K _ g₁ g₂ g₃ u v w
    dsimp [bMul, bOne, bInv, bAd, bBracket, bWedge, bAdWedge, bCocycle]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · congr 1
      · ring
      · field_simp [g₂.ha, g₃.ha]
        ring
    · congr 1
      · ring
      · simp
    · congr 1
      · ring
      · simp
    · congr 1
      · exact mul_inv_cancel₀ g₁.ha
      · field_simp [g₁.ha]
        ring
    · congr 1
      · exact inv_mul_cancel₀ g₁.ha
      · field_simp [g₁.ha]
        ring
    · ext <;> (simp; try ring)
    · ring
    · ring
    · field_simp [g₂.ha]
      ring
  · intro K _ φ hcoc h0 h1 g
    have hdecomp : g = bMul ⟨g.a, 0, g.ha⟩ ⟨1, g.a⁻¹ * g.b, one_ne_zero⟩ := by
      cases g with
      | mk a b ha =>
        dsimp [bMul]
        congr 1
        · ring
        · field_simp [ha]
          ring
    conv_lhs => rw [hdecomp]
    rw [hcoc, h0 g.a g.ha, h1 (g.a⁻¹ * g.b)]
    dsimp [bAdWedge, bCocycle]
    field_simp [g.ha]
    ring
  · intro K _ a b f g h s t
    dsimp [poissonB, poissonJet1]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro K _ g₁ g₂ f h
    dsimp [poissonProd, poissonB, bMul]
    field_simp [g₁.ha, g₂.ha]
    ring
  · intro K _ a b
    dsimp [poissonB]
    ring
