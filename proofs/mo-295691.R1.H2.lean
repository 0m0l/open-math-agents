import OMAReductions.R_mo_295691_R1
import Mathlib.Tactic.Group

-- Credit: @vavo
open OMA.S_mo_295691

theorem OMA.solution : OMA.R_mo_295691_R1.H2 := by
  intro k G V A _ _ _ _ H I ρ η cover unique
  have left (φ : indInvariants H ρ I) (y : I) (u : G) :
      φ.val.val (y.val * u) = φ.val.val u := by
    have e := congrArg (fun f : IndRep H ρ => f.val u) (φ.property _ (I.inv_mem y.property))
    change φ.val.val (y.val⁻¹⁻¹ * u) = _ at e
    rwa [inv_inv] at e
  have localValue (φ : indInvariants H ρ I) (a : A) :
      φ.val.val (η a) ∈ localInvariants H ρ I (η a) := by
    intro h hh
    have e := left φ ⟨_,I.inv_mem hh⟩ (η a)
    change φ.val.val ((η a * h.val * (η a)⁻¹)⁻¹ * η a) = _ at e
    rw [show (η a * h.val * (η a)⁻¹)⁻¹ * η a = η a * (h⁻¹ : H).val by
      rw [Subgroup.coe_inv]; group, φ.val.property, inv_inv] at e
    exact e
  let ev : indInvariants H ρ I →ₗ[k] (∀ a, localInvariants H ρ I (η a)) :=
    { toFun := fun φ a => ⟨_,localValue φ a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := by
    intro φ ψ he
    apply Subtype.ext
    apply Subtype.ext
    funext u
    obtain ⟨a,y,t,rfl⟩ := cover u
    have e : φ.val.val (η a) = ψ.val.val (η a) :=
      congrArg (fun f : ∀ a, localInvariants H ρ I (η a) => (f a).val) he
    rw [φ.val.property, ψ.val.property, left, left, e]
  have surj : Function.Surjective ev := by
    intro v
    choose idx l r fac using cover
    let f : G → V := fun u => ρ (r u)⁻¹ (v (idx u)).val
    -- Two right factors differ by a stabilizer element at the representative.
    have formula (u : G) (a : A) (y : I) (t : H) (hu : u = y.val * η a * t.val) :
        f u = ρ t⁻¹ (v a).val := by
      have eq := (fac u).symm.trans hu
      have ea : idx u = a := by
        apply unique _ _ ((l u)⁻¹ * y) (t * (r u)⁻¹)
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [show (l u).val⁻¹ * y.val * η a * (t.val * (r u).val⁻¹) =
          (l u).val⁻¹ * (y.val * η a * t.val) * (r u).val⁻¹ by group, ← eq]
        group
      rw [ea] at eq
      have hs : η a * (t * (r u)⁻¹ : H).val * (η a)⁻¹ ∈ I := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [show η a * (t.val * (r u).val⁻¹) * (η a)⁻¹ =
          y.val⁻¹ * (y.val * η a * t.val) * (r u).val⁻¹ * (η a)⁻¹ by group, ← eq]
        group
        rw [zpow_neg_one]
        exact I.mul_mem (I.inv_mem y.property) (l u).property
      have fix := (v a).property _ hs
      unfold f
      rw [ea]
      calc
        _ = ρ (t⁻¹ * (t * (r u)⁻¹)) (v a).val := by rw [inv_mul_cancel_left]
        _ = _ := by rw [map_mul, LinearEquiv.mul_apply, fix]
    have right (u : G) (h : H) : f (u * h.val) = ρ h⁻¹ (f u) := by
      rw [formula _ (idx u) (l u) (r u * h) (by
        rw [Subgroup.coe_mul, ← mul_assoc, ← fac])]
      rw [mul_inv_rev, map_mul, LinearEquiv.mul_apply]
    let φ : IndRep H ρ := ⟨f,right⟩
    have fixed : φ ∈ indInvariants H ρ I := by
      intro x hx
      apply Subtype.ext
      funext u
      change f (x⁻¹ * u) = f u
      apply formula _ (idx u) ((⟨x,hx⟩ : I)⁻¹ * l u) (r u)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
      exact congrArg (x⁻¹ * ·) (by simpa only [mul_assoc] using fac u)
    refine ⟨⟨φ,fixed⟩,?_⟩
    funext a
    apply Subtype.ext
    change f (η a) = (v a).val
    rw [formula _ a 1 1 (by simp)]
    simp
  exact ⟨LinearEquiv.ofBijective ev ⟨inj,surj⟩,fun _ _ => rfl⟩
