import OMAStatements.S_mo_413979
import Mathlib

open OMA.S_mo_413979

private lemma rat_root_of_unity_prime {p : ℕ} (hp : Nat.Prime p) {ζ : ℚ}
    (hne : ζ ≠ 1) (hpow : ζ ^ p = 1) : p = 2 := by
  by_contra hp2
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have habs : |ζ| ^ p = 1 := by rw [← abs_pow, hpow, abs_one]
  have habs1 : |ζ| = 1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have := pow_lt_one₀ (abs_nonneg ζ) hlt hp.ne_zero; linarith
    · have := one_lt_pow₀ hgt hp.ne_zero; linarith
  rcases eq_or_eq_neg_of_abs_eq habs1 with rfl | rfl
  · exact hne rfl
  · rw [hodd.neg_one_pow] at hpow; norm_num at hpow

private lemma qbar_fixed_is_rat (x : Qbar) (hfix : ∀ σ : GQ, σ x = x) :
    ∃ q : ℚ, x = (q : Qbar) := by
  have halg : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  haveI : Algebra.IsAlgebraic ℚ Qbar := halg
  haveI : Normal ℚ Qbar := { toIsAlgebraic := halg, splits' := fun _ => IsAlgClosed.splits _ }
  haveI : Algebra.IsSeparable ℚ Qbar := ⟨fun y => (minpoly.irreducible (halg.isAlgebraic y).isIntegral).separable⟩
  haveI : IsGalois ℚ Qbar := IsGalois.mk
  have hmem : x ∈ (⊥ : IntermediateField ℚ Qbar) :=
    (InfiniteGalois.mem_bot_iff_fixed x).mpr fun σ => hfix σ
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  exact ⟨q, hq.symm.trans (by simp)⟩

private lemma weil_obs_gen (Γ K T : Type) [Group Γ] [Field K] [CharZero K]
    (actK : Γ →* (K ≃+* K)) (actT : Γ → T → T)
    (hfix : ∀ x : K, (∀ σ : Γ, actK σ x = x) → ∃ q : ℚ, x = q)
    (p : ℕ) (hp : Nat.Prime p) (e : T → T → Kˣ)
    (heq : ∀ σ x y, e (actT σ x) (actT σ y) = Units.map (actK σ).toRingHom.toMonoidHom (e x y))
    (hex : ∃ x y : T, (e x y : K) ≠ 1 ∧ (e x y : K) ^ p = 1)
    (htriv : ∀ σ x, actT σ x = x) : p = 2 := by
  obtain ⟨x, y, hne, hpow⟩ := hex
  have hinv : ∀ σ : Γ, actK σ (e x y : K) = (e x y : K) := by
    intro σ
    have h := congrArg Units.val (heq σ x y)
    rw [htriv σ x, htriv σ y] at h
    exact h.symm
  obtain ⟨q, hq⟩ := hfix (e x y : K) hinv
  rw [hq] at hne hpow
  have hne' : q ≠ 1 := fun h => hne (by rw [h]; norm_num)
  have hpow' : q ^ p = 1 := by
    have : ((q ^ p : ℚ) : K) = ((1 : ℚ) : K) := by push_cast; simpa using hpow
    exact Rat.cast_injective this
  exact rat_root_of_unity_prime hp hne' hpow'

theorem OMA.solution : type_of% @OMA.S_mo_413979.main := by
  refine ⟨?_, weil_obs_gen, ?_, ?_, ?_⟩
  · intro p hp
    constructor
    · rintro ⟨ζ, hne, hpow⟩; exact rat_root_of_unity_prime hp hne hpow
    · rintro rfl; exact ⟨-1, by norm_num, by norm_num⟩
  · intro T actT p hp e heq hex htriv
    let actK : GQ →* (Qbar ≃+* Qbar) :=
      { toFun := fun σ => σ.toRingEquiv
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    exact weil_obs_gen GQ Qbar T actK actT qbar_fixed_is_rat p hp e heq hex htriv
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have : x.1.val * x.2.val + x.2.val * x.1.val = 2 * (x.1.val * x.2.val) := by ring
      simp [weilTwo, this, pow_mul]
    · intro x y; simp [weilTwo, add_comm, mul_comm]
    · intro x hx
      have h1 := congrArg Units.val (hx (0, 1))
      have h2 := congrArg Units.val (hx (1, 0))
      have hneg : (-1 : Qbar) ≠ 1 := by norm_num
      rcases x with ⟨x1, x2⟩
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz2 x1 with rfl | rfl <;> rcases hz2 x2 with rfl | rfl
      · rfl
      · exfalso; change ((-1 : Qbar) ^ ((0 : ZMod 2).val * (0 : ZMod 2).val + (1 : ZMod 2).val * (1 : ZMod 2).val)) = 1 at h2
        norm_num [ZMod.val_zero, ZMod.val_one] at h2
      · exfalso; change ((-1 : Qbar) ^ ((1 : ZMod 2).val * (1 : ZMod 2).val + (0 : ZMod 2).val * (0 : ZMod 2).val)) = 1 at h1
        norm_num [ZMod.val_zero, ZMod.val_one] at h1
      · exfalso; change ((-1 : Qbar) ^ ((1 : ZMod 2).val * (1 : ZMod 2).val + (1 : ZMod 2).val * (0 : ZMod 2).val)) = 1 at h1
        norm_num [ZMod.val_zero, ZMod.val_one] at h1
    · intro σ x y
      apply Units.ext
      change ((-1 : Qbar) ^ (x.1.val * y.2.val + x.2.val * y.1.val)) =
        σ ((-1 : Qbar) ^ (x.1.val * y.2.val + x.2.val * y.1.val))
      rw [map_pow, map_neg, map_one]
    · simp only [weilTwo, ZMod.val_one, ZMod.val_zero, mul_one, mul_zero, add_zero, pow_one,
        Units.val_neg, Units.val_one]
      norm_num
  · intro p d hp _
    refine ⟨?_, ?_, ?_⟩
    · intro u
      rw [levelMat, Matrix.det_diagonal, Fintype.prod_sum_type]
      simp
    · rintro rfl u
      have hu : (u : ZMod 2) = 1 := by fin_cases u; rfl
      ext i j; simp only [levelMat, Matrix.diagonal_apply, Matrix.one_apply]
      cases i <;> cases j <;> simp [hu]
    · intro hp2
      have : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨η, hη⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Qbar) (by
        rw [Polynomial.degree_cyclotomic]
        exact fun h => (Nat.totient_pos.mpr hp.pos).ne' (WithBot.coe_inj.mp h))
      have hη_prim : IsPrimitiveRoot η p := by
        rw [Polynomial.isRoot_cyclotomic_iff] at hη; exact hη
      have hη_pow : η ^ p = 1 := hη_prim.pow_eq_one
      have hη_ne : η ≠ 1 := hη_prim.ne_one hp.one_lt
      refine ⟨η, hη_pow, hη_ne, ?_⟩
      by_contra hfix
      push Not at hfix
      obtain ⟨q, hq⟩ := qbar_fixed_is_rat η hfix
      rw [hq] at hη_pow hη_ne
      have hq_ne : q ≠ 1 := fun h => hη_ne (by rw [h]; norm_num)
      have hq_pow : q ^ p = 1 := by
        have : ((q ^ p : ℚ) : Qbar) = ((1 : ℚ) : Qbar) := by push_cast; simpa using hη_pow
        exact Rat.cast_injective this
      exact hp2 (rat_root_of_unity_prime hp hq_ne hq_pow)
