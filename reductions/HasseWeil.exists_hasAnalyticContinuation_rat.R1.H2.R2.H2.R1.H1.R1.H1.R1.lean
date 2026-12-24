import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H1.R1.H1.R1
-- Credit: @drdedge

/-!
# Semistable residual tests from classical eigenforms modulo prime ideals

An eigenvalue at a given good prime only has to agree with the point-count
trace modulo some prime above ℓ. Different good primes may use different
places. For a fixed level and prime, there are only finitely many possible
eigenvalues. Every nonzero algebraic integer divides a nonzero rational
integer, so a large enough ℓ makes every tested eigenvalue exact.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1

open UniqueFactorizationMonoid Filter

/-- Classical residual modularity on finitely many good primes. The level can
vary with ℓ and the test bound. The non-coprimality means that the eigenvalue
defect and ℓ vanish together in a residue field. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∀ B b : ℕ, ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧
      ∃ D : ℕ, 0 < D ∧ D ∣ radical W.Δ.natAbs ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
        a 1 = 1 ∧ ∀ p : ℕ, [Fact p.Prime] → p ≤ B → ¬ (p : ℤ) ∣ W.Δ →
          ∃ δ : integralClosure ℤ ℂ, ¬ IsCoprime (ℓ : integralClosure ℤ ℂ) δ ∧
          ∀ n : ℕ, 0 < n → a (p*n) =
            ((p : ℂ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point + δ.val) * a n -
              (if p ∣ n then (p : ℂ) * a (n/p) else 0)

/-- Finiteness of the possible eigenvalues of a single good Hecke operator. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    Set.Finite { x : ℂ |
      ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
        a 1 = 1 ∧ ∀ n : ℕ, 0 < n →
          a (p*n) = x * a n - (if p ∣ n then (p : ℂ) * a (n/p) else 0) }

section

open MatrixGroups CongruenceSubgroup

private lemma promote {D N : ℕ} [NeZero D] [NeZero N] (hd : D ∣ N)
    (f : CuspForm ((Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    ∃ g : CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      UpperHalfPlane.qExpansion 1 g = UpperHalfPlane.qExpansion 1 f := by
  let g : CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 := {
    toFun := f
    slash_action_eq' := by
      rintro _ ⟨A, hA, rfl⟩
      apply SlashInvariantFormClass.slash_action_eq f
      refine ⟨A, Gamma0_mem.mpr ?_, rfl⟩
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mpr
        ((Int.natCast_dvd_natCast.mpr hd).trans
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (Gamma0_mem.mp hA)))
    holo' := CuspFormClass.holo f
    zero_at_cusps' := by
      intro c hc
      apply CuspFormClass.zero_at_cusps
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
      exact hc }
  exact ⟨g, rfl⟩

private lemma separate (δ : integralClosure ℤ ℂ) :
    ∀ᶠ ℓ : ℕ in atTop, ℓ.Prime → ¬ IsCoprime (ℓ : integralClosure ℤ ℂ) δ → δ = 0 := by
  by_cases hδ : δ = 0
  · exact Eventually.of_forall fun _ _ _ => hδ
  obtain ⟨r, hr, hdiv⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) δ).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hδ)
  filter_upwards [eventually_gt_atTop r.natAbs] with ℓ hl hp hn
  exfalso
  apply hn
  have hcop : ℓ.Coprime r.natAbs := hp.coprime_iff_not_dvd.mpr
    (fun h => hl.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hr) h))
  refine (hcop.cast (R := integralClosure ℤ ℂ)).of_isCoprime_of_dvd_right (hdiv.trans ?_)
  simpa using map_dvd (algebraMap ℤ (integralClosure ℤ ℂ)) (Int.dvd_natAbs_self (a := r))

private lemma exactAt {S : Set ℂ} (hS : S.Finite) (t : ℂ) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ δ : integralClosure ℤ ℂ, t + δ.val ∈ S →
      ℓ.Prime → ¬ IsCoprime (ℓ : integralClosure ℤ ℂ) δ → δ = 0 := by
  let F : integralClosure ℤ ℂ → ℂ := fun δ => t + δ.val
  have hF : Function.Injective F := fun _ _ he => Subtype.ext (add_left_cancel he)
  exact (hS.preimage hF.injOn).eventually_all.mpr fun δ _ => separate δ

end

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro residual finiteSpec W hΔ hs B b
  let N := radical W.Δ.natAbs
  have hN : 0 < N := Nat.pos_of_ne_zero radical_ne_zero
  let I := {p : Fin (B+1) // p.val.Prime ∧ ¬ (p.val : ℤ) ∣ W.Δ}
  let p : I → ℕ := fun i => i.val.val
  let t : I → ℂ := fun i =>
    let : Fact (p i).Prime := ⟨i.property.1⟩
    (p i : ℂ) + 1 - Nat.card (W.baseChange (ZMod (p i))).toAffine.Point
  let S : I → Set ℂ := fun i => { x : ℂ |
    ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      a 1 = 1 ∧ ∀ n : ℕ, 0 < n →
        a (p i*n) = x * a n - (if p i ∣ n then (p i : ℂ) * a (n/p i) else 0) }
  have hS (i : I) : (S i).Finite := by
    refine finiteSpec N hN (p i) i.property.1 ?_
    intro hd
    have hd' : p i ∣ W.Δ.natAbs := hd.trans radical_dvd_self
    exact i.property.2 (Int.natAbs_dvd_natAbs.mp (by simpa using hd'))
  have ev : ∀ᶠ ℓ : ℕ in atTop, ∀ i : I, ∀ δ : integralClosure ℤ ℂ,
      t i + δ.val ∈ S i → ℓ.Prime → ¬ IsCoprime (ℓ : integralClosure ℤ ℂ) δ → δ = 0 :=
    eventually_all.mpr fun i => exactAt (hS i) (t i)
  obtain ⟨C, hc⟩ := eventually_atTop.mp ev
  obtain ⟨ℓ, hl, hp, D, hD, hd, f, h1, eig⟩ := residual W hΔ hs B (max b C)
  have : NeZero D := ⟨hD.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨g, hg⟩ := promote (N := N) hd f
  refine ⟨ℓ, lt_of_le_of_lt (le_max_left _ _) hl, hp, g, 1, ?_, ?_, ?_⟩
  · simpa only [hg, Int.cast_one] using h1
  · exact fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h))
  · intro q hq hB good n hn _
    let i : I := ⟨⟨q, Nat.lt_succ_of_le hB⟩, hq.out, good⟩
    obtain ⟨δ, hδ, rec'⟩ := eig q hB good
    have hm : t i + δ.val ∈ S i := ⟨g, by rw [hg]; exact ⟨h1, rec'⟩⟩
    have he := hc ℓ ((le_max_right b C).trans hl.le) i δ hm hp hδ
    refine ⟨0, ?_⟩
    simp only [hg, rec' n hn, he, Subalgebra.coe_zero, add_zero, sub_self, Int.cast_zero, mul_zero]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1
