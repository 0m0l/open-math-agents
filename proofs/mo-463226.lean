import OMAStatements.S_mo_463226
import Mathlib

open OMA.S_mo_463226 in
/-- the shear automorphism `(g, h) ↦ (g, h * ψ g)` -/
def OMA.shear {G H : Type} [Group G] [CommGroup H] (ψ : G →* H) : MulAut (G × H) where
  toFun x := (x.1, x.2 * ψ x.1)
  invFun x := (x.1, x.2 * (ψ x.1)⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    ext
    · simp
    · simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
      exact mul_mul_mul_comm _ _ _ _

theorem OMA.shear_pow {G H : Type} [Group G] [CommGroup H] (ψ : G →* H) (n : ℕ) (x : G × H) :
    (OMA.shear ψ ^ n) x = (x.1, x.2 * ψ x.1 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    simp only [OMA.shear, MulEquiv.coe_mk, Equiv.coe_fn_mk, pow_succ, mul_assoc]

theorem OMA.inn_snd {G H : Type} [Group G] [CommGroup H] (σ : MulAut (G × H))
    (hσ : σ ∈ OMA.S_mo_463226.Inn (G × H)) : ∀ x, (σ x).2 = x.2 := by
  unfold OMA.S_mo_463226.Inn Subgroup.normalClosure at hσ
  induction hσ using Subgroup.closure_induction with
  | mem ρ hρ =>
    rw [Group.mem_conjugatesOfSet_iff] at hρ
    obtain ⟨b, ⟨c, rfl⟩, hb⟩ := hρ
    rw [isConj_iff] at hb
    obtain ⟨d, rfl⟩ := hb
    intro x
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self,
      Prod.snd_mul, Prod.snd_inv]
    exact mul_inv_cancel_comm _ _
  | one => intro x; rfl
  | mul ρ₁ ρ₂ _ _ h₁ h₂ => intro x; rw [MulAut.mul_apply, h₁, h₂]
  | inv ρ _ h =>
    intro x
    have := h (ρ⁻¹ x)
    rw [MulAut.apply_inv_self] at this
    exact this.symm

theorem OMA.solution : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hfi
  have h0 := hfi.index_ne_zero
  let ψ : FreeGroup (Fin k) →* Multiplicative (Fin a → ℤ) :=
    FreeGroup.lift (fun _ => Multiplicative.ofAdd (fun _ => (1 : ℤ)))
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h0
    (QuotientGroup.mk' _ (OMA.shear ψ))
  rw [← map_pow, Subgroup.mem_map] at hmem
  obtain ⟨p, ⟨q, rfl⟩, hp⟩ := hmem
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hp
  have hs := OMA.inn_snd _ hp
  have hfac : OMA.shear ψ ^ n
      = OMA.S_mo_463226.prodAut _ _ q * ((OMA.S_mo_463226.prodAut _ _ q)⁻¹ * OMA.shear ψ ^ n) := by
    group
  have hq : ∀ y : FreeGroup (Fin k) × Multiplicative (Fin a → ℤ),
      (OMA.S_mo_463226.prodAut _ _ q y).2 = q.2 y.2 := fun y => rfl
  have key : ((OMA.shear ψ ^ n) (FreeGroup.of ⟨0, hk⟩, 1)).2
      = q.2 (1 : Multiplicative (Fin a → ℤ)) := by
    conv_lhs => rw [hfac]
    rw [MulAut.mul_apply, hq, hs]
  rw [OMA.shear_pow] at key
  simp only [one_mul, map_one, ψ, FreeGroup.lift_apply_of] at key
  have h2 := congrArg (fun f : Multiplicative (Fin a → ℤ) => Multiplicative.toAdd f ⟨0, ha⟩) key
  simp at h2
  omega
