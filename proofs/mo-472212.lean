import OMAStatements.S_mo_472212
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_472212

private lemma normalizer_iff_inv {G : Type} [Group G] (H : Subgroup G) (a : G) :
    a ∈ Subgroup.normalizer (H : Set G) ↔ ∀ h : G, h ∈ H ↔ a⁻¹ * h * a ∈ H := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro ha h
    have h1 := ha (a⁻¹ * h * a)
    have hsimp : a * (a⁻¹ * h * a) * a⁻¹ = h := by group
    rw [hsimp] at h1
    exact h1.symm
  · intro ha h
    have h1 := ha (a * h * a⁻¹)
    have hsimp : a⁻¹ * (a * h * a⁻¹) * a = h := by group
    rw [hsimp] at h1
    exact h1.symm

private def rightMulPerm {G : Type} [Group G] (H : Subgroup G)
    (n : Subgroup.normalizer (H : Set G)) : Equiv.Perm (G ⧸ H) where
  toFun := Quotient.lift (fun g : G => (↑(g * n.1⁻¹) : G ⧸ H)) (by
    intro g₁ g₂ hrel
    have hrel' : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
    apply QuotientGroup.eq.mpr
    have hmem : n.1 * (g₁⁻¹ * g₂) * n.1⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.mp n.2 (g₁⁻¹ * g₂)).mp hrel'
    have heq : (g₁ * n.1⁻¹)⁻¹ * (g₂ * n.1⁻¹) = n.1 * (g₁⁻¹ * g₂) * n.1⁻¹ := by group
    rw [heq]
    exact hmem)
  invFun := Quotient.lift (fun g : G => (↑(g * n.1) : G ⧸ H)) (by
    intro g₁ g₂ hrel
    have hrel' : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
    apply QuotientGroup.eq.mpr
    have hmem : n.1⁻¹ * (g₁⁻¹ * g₂) * n.1 ∈ H :=
      ((normalizer_iff_inv H n.1).mp n.2 (g₁⁻¹ * g₂)).mp hrel'
    have heq : (g₁ * n.1)⁻¹ * (g₂ * n.1) = n.1⁻¹ * (g₁⁻¹ * g₂) * n.1 := by group
    rw [heq]
    exact hmem)
  left_inv x := Quotient.inductionOn' x fun g => by
    change (↑(g * n.1⁻¹ * n.1) : G ⧸ H) = (↑g : G ⧸ H)
    rw [mul_assoc, inv_mul_cancel, mul_one]
  right_inv x := Quotient.inductionOn' x fun g => by
    change (↑(g * n.1 * n.1⁻¹) : G ⧸ H) = (↑g : G ⧸ H)
    rw [mul_assoc, mul_inv_cancel, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_472212.main := by
  intro G _ H
  have : (H.subgroupOf (Subgroup.normalizer (H : Set G))).Normal :=
    Subgroup.normal_in_normalizer
  let φ : Subgroup.normalizer (H : Set G) →* equivAut G H :=
    { toFun := fun n => ⟨rightMulPerm H n, fun g x => Quotient.inductionOn' x fun a => by
        change (↑(g * a * n.1⁻¹) : G ⧸ H) = g • (↑(a * n.1⁻¹) : G ⧸ H)
        rw [mul_assoc]
        rfl⟩
      map_one' := by
        apply Subtype.ext
        ext x
        refine Quotient.inductionOn' x fun g => ?_
        change (↑(g * (1 : G)⁻¹) : G ⧸ H) = (↑g : G ⧸ H)
        simp
      map_mul' := fun n₁ n₂ => by
        apply Subtype.ext
        ext x
        refine Quotient.inductionOn' x fun g => ?_
        change (↑(g * (n₁.1 * n₂.1)⁻¹) : G ⧸ H) = (↑(g * n₂.1⁻¹ * n₁.1⁻¹) : G ⧸ H)
        rw [mul_inv_rev, mul_assoc] }
  have hker : φ.ker = H.subgroupOf (Subgroup.normalizer (H : Set G)) := by
    ext ⟨n, hn⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro h1
      have hval := congrArg (fun σ : equivAut G H => σ.1 (↑(1 : G) : G ⧸ H)) h1
      change (↑((1 : G) * n⁻¹) : G ⧸ H) = (↑(1 : G) : G ⧸ H) at hval
      rw [one_mul, QuotientGroup.eq] at hval
      simpa using hval
    · intro hnH
      apply Subtype.ext
      ext x
      refine Quotient.inductionOn' x fun g => ?_
      change (↑(g * n⁻¹) : G ⧸ H) = (↑g : G ⧸ H)
      rw [QuotientGroup.eq]
      have heq : (g * n⁻¹)⁻¹ * g = n := by group
      rw [heq]
      exact hnH
  have hsurj : Function.Surjective φ := by
    intro ⟨σ, hσ⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (σ (↑(1 : G) : G ⧸ H))
    have ha_norm : a ∈ Subgroup.normalizer (H : Set G) := by
      rw [normalizer_iff_inv]
      intro h
      have h1 : h ∈ H ↔ h • (↑(1 : G) : G ⧸ H) = (↑(1 : G) : G ⧸ H) := by
        change h ∈ H ↔ (↑(h * 1) : G ⧸ H) = (↑(1 : G) : G ⧸ H)
        rw [mul_one, QuotientGroup.eq]
        simp
      have h2 : h • (↑(1 : G) : G ⧸ H) = (↑(1 : G) : G ⧸ H) ↔
          σ (h • (↑(1 : G) : G ⧸ H)) = σ (↑(1 : G) : G ⧸ H) :=
        σ.injective.eq_iff.symm
      rw [hσ h (↑(1 : G) : G ⧸ H), ← ha] at h2
      have h3 : h • (↑a : G ⧸ H) = (↑a : G ⧸ H) ↔ a⁻¹ * h * a ∈ H := by
        change (↑(h * a) : G ⧸ H) = (↑a : G ⧸ H) ↔ a⁻¹ * h * a ∈ H
        rw [QuotientGroup.eq]
        have heq : (h * a)⁻¹ * a = (a⁻¹ * h * a)⁻¹ := by group
        rw [heq, H.inv_mem_iff]
      exact h1.trans (h2.trans h3)
    refine ⟨⟨a⁻¹, (Subgroup.normalizer (H : Set G)).inv_mem ha_norm⟩, ?_⟩
    apply Subtype.ext
    ext x
    refine Quotient.inductionOn' x fun g => ?_
    change (↑(g * (a⁻¹)⁻¹) : G ⧸ H) = σ (↑g : G ⧸ H)
    have hg : (↑g : G ⧸ H) = g • (↑(1 : G) : G ⧸ H) := by
      change (↑g : G ⧸ H) = (↑(g * 1) : G ⧸ H)
      rw [mul_one]
    rw [inv_inv, hg, hσ g (↑(1 : G) : G ⧸ H), ← ha]
    rfl
  have e1 := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  have e2 := QuotientGroup.quotientMulEquivOfEq hker
  exact ⟨(e2.symm.trans e1).symm⟩
