import OMAStatements.S_mo_495803

open OMA.S_mo_495803
open scoped MonoidAlgebra

namespace OMA.P_mo_495803

lemma dim_two {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ G V) (k x : G) (w : V) (hw : w ≠ 0)
    (hneq : ρ (k * x * k⁻¹) w ≠ ρ x w) : 2 ≤ Module.finrank ℂ V := by
  by_contra! h
  letI : Nontrivial V := ⟨⟨w, 0, hw⟩⟩
  have hpos : 0 < Module.finrank ℂ V := Module.finrank_pos
  have hone : Module.finrank ℂ V = 1 := by omega
  obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hone (ρ x)
  apply hneq
  rw [map_mul, map_mul, hc]
  simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  have hinv : ρ k (ρ k⁻¹ w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hinv]

lemma scalar_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {w : V} (hw : w ≠ 0) (c : ℂ) (h : w = c • w) : c = 1 := by
  apply smul_left_injective ℂ hw
  simpa using h.symm

end OMA.P_mo_495803

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_495803.main := by
  classical
  intro G _ _ _ g hn
  let H := Subgroup.zpowers g
  letI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let e : H ≃* rootsOfUnity (Nat.card H) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity (Nat.card H)).symm
  let χ : H →* ℂ := (Units.coeHom ℂ).comp ((rootsOfUnity (Nat.card H) ℂ).subtype.comp e.toMonoidHom)
  have hχ : Function.Injective χ := by
    intro x y he
    apply e.injective
    apply Subtype.ext
    apply Units.ext
    exact he
  let A := ℂ[G]
  let v : A := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm
    (fun y : G => if hy : y ∈ H then χ ⟨y, hy⟩ else 0))
  have hv (y : G) : v.coeff y = if hy : y ∈ H then χ ⟨y, hy⟩ else 0 := rfl
  have hv1 : v.coeff 1 = 1 := by
    rw [hv, dif_pos H.one_mem]
    exact χ.map_one
  let b : G →* A := MonoidAlgebra.of ℂ G
  have hb (x : H) : b (x : G) * v = χ x⁻¹ • v := by
    apply MonoidAlgebra.coeff_injective
    ext y
    change (MonoidAlgebra.single (x : G) 1 * v).coeff y = _
    rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, MonoidAlgebra.coeff_smul_apply, hv, hv]
    by_cases hy : y ∈ H
    · have hy' : (x : G)⁻¹ * y ∈ H := H.mul_mem (H.inv_mem x.prop) hy
      rw [dif_pos hy, dif_pos hy']
      change χ (x⁻¹ * ⟨y, hy⟩) = χ x⁻¹ * χ ⟨y, hy⟩
      exact χ.map_mul _ _
    · have hy' : (x : G)⁻¹ * y ∉ H := fun h => hy (by
        simpa using H.mul_mem x.prop h)
      rw [dif_neg hy, dif_neg hy', smul_zero]
  have hx : ∃ x : G, x ∈ H ∧ ∃ k : G, k * x * k⁻¹ ∉ H := by
    by_contra! h
    apply hn
    exact ⟨fun x hx k => h x hx k⟩
  obtain ⟨x, hx, k, hk⟩ := hx
  let a := k * x * k⁻¹
  have hd : b a * v ≠ b x * v := by
    intro h
    have hc := congrArg (fun z : A => z.coeff a) h
    change (MonoidAlgebra.single a 1 * v).coeff a =
      (MonoidAlgebra.single x 1 * v).coeff a at hc
    rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_single_mul_apply,
      inv_mul_cancel, one_mul, one_mul, hv1, hv] at hc
    have hh : x⁻¹ * a ∉ H := fun h => hk (by
      simpa [a] using H.mul_mem hx h)
    rw [dif_neg hh] at hc
    exact one_ne_zero hc
  letI : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨s, E, _, hsimple⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp A A
  have hE : E (b a * v) ≠ E (b x * v) := fun h => hd (E.injective h)
  obtain ⟨i, hi⟩ : ∃ i : s, E (b a * v) i ≠ E (b x * v) i := by
    by_contra! h
    exact hE (DFinsupp.ext h)
  let S := i.val
  let f : A →ₗ[A] S := (DFinsupp.lapply i).comp E.toLinearMap
  have hf : f (b a * v) ≠ f (b x * v) := hi
  let ρ : Representation ℂ G (RestrictScalars ℂ A S) := Representation.ofModule S
  let w : (RestrictScalars ℂ A S) := f v
  have hact (y : G) : ρ y w = (f (b y * v) : (RestrictScalars ℂ A S)) := by
    change b y • f v = f (b y * v)
    rw [← f.map_smul]
    rfl
  have hneq : ρ a w ≠ ρ x w := by
    rw [hact, hact]
    exact hf
  have hw : w ≠ 0 := by
    intro h
    exact hneq (by simp [h])
  have heig (z : H) : ρ (z : G) w = χ z⁻¹ • w := by
    rw [hact, hb, Algebra.smul_def]
    change f ((algebraMap ℂ A (χ z⁻¹)) • v) = (algebraMap ℂ A (χ z⁻¹)) • f v
    exact f.map_smul _ _
  let j : (RestrictScalars ℂ A S) →ₗ[ℂ] A :=
    { toFun := fun m => ((show S from m) : A)
      map_add' := fun _ _ => rfl
      map_smul' := fun c m => by
        change algebraMap ℂ A c * ((show S from m) : A) = c • ((show S from m) : A)
        rw [Algebra.smul_def] }
  letI fv : Module.Finite ℂ (RestrictScalars ℂ A S) := Module.Finite.of_injective j (fun _ _ h => Subtype.ext h)
  have hdim : 2 ≤ Module.finrank ℂ (RestrictScalars ℂ A S) :=
    @OMA.P_mo_495803.dim_two G (RestrictScalars ℂ A S) _ (instAddCommGroupRestrictScalars ℂ A S)
      (RestrictScalars.module ℂ A S) fv ρ k x w hw hneq
  have hker : ∀ y ∈ Subgroup.zpowers g, ρ y = 1 → y ∈ Subgroup.center G := by
    intro y hy hyρ
    have heq := heig ⟨y, hy⟩
    change ρ y w = χ (⟨y, hy⟩ : H)⁻¹ • w at heq
    rw [hyρ] at heq
    change w = χ (⟨y, hy⟩ : H)⁻¹ • w at heq
    have heq' : χ (⟨y, hy⟩ : H)⁻¹ = 1 := by
      exact @OMA.P_mo_495803.scalar_eq (RestrictScalars ℂ A S)
        (instAddCommGroupRestrictScalars ℂ A S) (RestrictScalars.module ℂ A S) w hw _ heq
    have hh : (⟨y, hy⟩ : H)⁻¹ = 1 := hχ (heq'.trans χ.map_one.symm)
    have : y = 1 := congrArg Subtype.val (inv_eq_one.mp hh)
    simp [this]
  exact ⟨(RestrictScalars ℂ A S), instAddCommGroupRestrictScalars ℂ A S, RestrictScalars.module ℂ A S, fv, ρ,
    (Representation.isSimpleModule_iff_irreducible_ofModule S).mp (hsimple i), hdim, hker⟩
