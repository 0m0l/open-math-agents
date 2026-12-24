import OMAStatements.S_mo_471913
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_471913
open MonoidAlgebra

theorem elt_eq {n : ℕ} (g : Sym n) : elt g = MonoidAlgebra.single g (1 : ℂ) := rfl

theorem avg_coeff {n : ℕ} (x : Alg n) (g : Sym n) :
    (average x).coeff g = (Fintype.card (Sym n) : ℂ)⁻¹ * ∑ h : Sym n, x.coeff (h⁻¹ * g * h) := by
  unfold average
  rw [coeff_smul_apply, coeff_sum, Finset.sum_apply']
  simp only [elt_eq, coeff_mul_single_apply, coeff_single_mul_apply, inv_inv, one_mul, mul_one,
    smul_eq_mul, mul_assoc]

theorem weight_mul {n : ℕ} (s : Bool) (a b : Sym n) : weight s (a * b) = weight s a * weight s b := by
  cases s <;> simp [weight]

theorem part1 : ∀ (n : ℕ) (R C : Subgroup (Sym n)) (signed : Bool) (g : Sym n),
      (average (subgroupSum R signed * subgroupSum C signed)).coeff g =
        coeffFormula R C signed g := by
  intro n R C signed g
  classical
  letI := Fintype.ofFinite R
  letI := Fintype.ofFinite C
  rw [avg_coeff]
  have hx : ∀ m : Sym n, (subgroupSum R signed * subgroupSum C signed).coeff m =
      ∑ r : R, ∑ c : C, weight signed (r.val * c.val) * (if r.val * c.val = m then 1 else 0) := by
    intro m
    unfold subgroupSum
    simp only [Finset.sum_mul, Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
    rw [smul_mul_smul_comm, coeff_smul_apply, elt_eq, elt_eq, single_mul_single, coeff_single,
      Finsupp.single_apply, weight_mul, smul_eq_mul, mul_one]
  simp only [hx]
  unfold coeffFormula conjugators
  rw [Finset.sum_comm, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_boole]
  congr 2
  congr 1
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro e; rw [e]; group
  · intro e; rw [← e]; group

end OMA.S_mo_471913

namespace OMA.S_mo_471913
open MonoidAlgebra

section P2
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Sym n) V)

theorem alg_eq_sum (u : Alg n) : u = ∑ h : Sym n, MonoidAlgebra.single h (u.coeff h) := by
  ext m
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single m (fun b _ hb => if_neg hb) (by simp)]
  simp

theorem rho_apply (u : Alg n) (v : V) :
    ρ.asAlgebraHom u v = ∑ h : Sym n, u.coeff h • ρ h v := by
  conv_lhs => rw [alg_eq_sum u]
  rw [map_sum, LinearMap.sum_apply]
  simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply]

theorem mul_coeff_one (a u : Alg n) :
    (a * u).coeff 1 = ∑ h : Sym n, a.coeff h⁻¹ * u.coeff h := by
  rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by simp)]
  simp

noncomputable def epsL (n : ℕ) : Alg n →ₗ[ℂ] ℂ where
  toFun a := a.coeff 1
  map_add' a b := rfl
  map_smul' c a := rfl

noncomputable def Psi (f : Module.Dual ℂ V) : V →ₗ[ℂ] Alg n :=
  ∑ h : Sym n, (f ∘ₗ ρ h⁻¹).smulRight (elt h)

theorem Psi_coeff (f : Module.Dual ℂ V) (v : V) (g : Sym n) :
    (Psi ρ f v).coeff g = f (ρ g⁻¹ v) := by
  unfold Psi
  rw [LinearMap.sum_apply, coeff_sum, Finsupp.finsetSum_apply]
  simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, coeff_smul_apply, elt_eq, coeff_single,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single g (fun b _ hb => if_neg hb) (by simp)]
  simp

theorem Psi_equiv (f : Module.Dual ℂ V) (k : Sym n) (v : V) :
    Psi ρ f (ρ k v) = elt k * Psi ρ f v := by
  ext g
  rw [Psi_coeff, elt_eq, coeff_single_mul_apply, Psi_coeff, one_mul, ← Module.End.mul_apply,
    ← map_mul, mul_inv_rev, inv_inv]

theorem Psi_mul (f : Module.Dual ℂ V) (v : V) (u : Alg n) :
    (Psi ρ f v * u).coeff 1 = f (ρ.asAlgebraHom u v) := by
  rw [mul_coeff_one, rho_apply, map_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Psi_coeff, inv_inv, map_smul, smul_eq_mul, mul_comm]

variable (x : Alg n)

theorem interw_val (φ : ρ.IntertwiningMap (leftRep x)) (v : V) :
    (φ v).val = Psi ρ (epsL n ∘ₗ (leftIdeal x).subtype ∘ₗ φ.toLinearMap) v := by
  ext g
  rw [Psi_coeff]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Representation.IntertwiningMap.toLinearMap_apply]
  rw [φ.isIntertwining]
  change (φ v).val.coeff g = (elt g⁻¹ * (φ v).val).coeff 1
  rw [elt_eq, coeff_single_mul_apply, inv_inv, mul_one, one_mul]

noncomputable def Theta : ρ.IntertwiningMap (leftRep x) →ₗ[ℂ] Module.Dual ℂ V where
  toFun φ := epsL n ∘ₗ (leftIdeal x).subtype ∘ₗ φ.toLinearMap
  map_add' a b := by ext v; simp [epsL]
  map_smul' c a := by ext v; simp [epsL]

theorem Theta_inj : Function.Injective (Theta ρ x) := by
  intro a b h
  apply Representation.IntertwiningMap.ext
  ext v : 1
  apply Subtype.ext
  rw [Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.toLinearMap_apply,
    interw_val, interw_val]
  exact congrArg (fun f => Psi ρ f v) h


noncomputable def mkInterw (f : Module.Dual ℂ V) : ρ.IntertwiningMap (leftRep x) where
  toLinearMap := (LinearMap.mulRight ℂ x ∘ₗ Psi ρ f).codRestrict (leftIdeal x)
    (fun v => ⟨Psi ρ f v, rfl⟩)
  isIntertwining' g := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    change Psi ρ f (ρ g v) * x = elt g * (Psi ρ f v * x)
    rw [Psi_equiv, mul_assoc]

theorem Theta_mk (f : Module.Dual ℂ V) : Theta ρ x (mkInterw ρ x f) = (ρ.asAlgebraHom x).dualMap f := by
  ext v
  change (Psi ρ f v * x).coeff 1 = f (ρ.asAlgebraHom x v)
  exact Psi_mul ρ f v x

theorem exists_split : ∃ y z : Alg n, y + z = 1 ∧ (∃ a : Alg n, a * x = y) ∧ x * z = 0 := by
  haveI : NeZero (Nat.card (Sym n) : ℂ) := ⟨by simp [Nat.card_eq_fintype_card]⟩
  obtain ⟨q, hq⟩ := MonoidAlgebra.Submodule.exists_isCompl (Submodule.span (Alg n) {x})
  have h1 : (1 : Alg n) ∈ Submodule.span (Alg n) {x} ⊔ q := by rw [hq.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨a • x, z, hyz, ⟨a, rfl⟩, ?_⟩
  have hzq : x * z ∈ q := q.smul_mem x hz
  have hzp : x * z ∈ Submodule.span (Alg n) {x} := by
    have : x * z = x - x * (a • x) := by
      rw [eq_sub_iff_add_eq, ← mul_add, add_comm z, hyz, mul_one]
    rw [this]
    refine Submodule.sub_mem _ (Submodule.mem_span_singleton_self x) ?_
    exact Submodule.mem_span_singleton.mpr ⟨x * a, by rw [smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  have := hq.disjoint.eq_bot ▸ (Submodule.mem_inf.mpr ⟨hzp, hzq⟩ : x * z ∈ Submodule.span (Alg n) {x} ⊓ q)
  simpa using this

theorem Theta_range : LinearMap.range (Theta ρ x) = LinearMap.range (ρ.asAlgebraHom x).dualMap := by
  apply le_antisymm
  · rintro f ⟨φ, rfl⟩
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    obtain ⟨y, z, hyz, ⟨a, ha⟩, hxz⟩ := exists_split x
    have hz : ∀ w : V, Theta ρ x φ (ρ.asAlgebraHom z w) = 0 := by
      intro w
      rw [← Psi_mul, show Psi ρ (Theta ρ x φ) w = (φ w).val from (interw_val ρ x φ w).symm]
      obtain ⟨b, hb⟩ := (φ w).2
      change b * x = (φ w).val at hb
      rw [← hb, mul_assoc, hxz, mul_zero]
      rfl
    have hzv : ρ.asAlgebraHom z v = v := by
      have : z = 1 - y := by rw [← hyz]; abel
      rw [this, map_sub, map_one, LinearMap.sub_apply, ← ha, map_mul, Module.End.mul_apply, hv,
        map_zero, Module.End.one_apply, sub_zero]
    rw [← hzv]; exact hz v
  · rintro f ⟨f', rfl⟩
    exact ⟨mkInterw ρ x f', Theta_mk ρ x f'⟩

theorem part2_one [FiniteDimensional ℂ V] :
    Module.finrank ℂ (ρ.IntertwiningMap (leftRep x)) = Module.finrank ℂ (ρ.asAlgebraHom x).range := by
  rw [← LinearMap.finrank_range_of_inj (Theta_inj ρ x), Theta_range,
    LinearMap.finrank_range_dualMap_eq_finrank_range]

end P2
end OMA.S_mo_471913

namespace OMA.S_mo_471913
open MonoidAlgebra

theorem ex_coeff (signed : Bool) (m : Sym 3) :
    (exampleProduct signed).coeff m =
      (if 1 = m then 1 else 0) + weight signed (Equiv.swap (0 : Fin 3) 1) *
        (if Equiv.swap (0 : Fin 3) 1 = m then 1 else 0) +
      weight signed (Equiv.swap (0 : Fin 3) 2) * (if Equiv.swap (0 : Fin 3) 2 = m then 1 else 0) +
      weight signed (Equiv.swap (0 : Fin 3) 1) * weight signed (Equiv.swap (0 : Fin 3) 2) *
        (if Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2 = m then 1 else 0) := by
  unfold exampleProduct
  simp only [mul_add, add_mul, one_mul, mul_one, elt_eq, smul_mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, single_mul_single, coeff_add, coeff_smul, Finsupp.add_apply, Finsupp.smul_apply,
    coeff_single, Finsupp.single_apply, MonoidAlgebra.one_def, smul_eq_mul]
  ring

theorem avg_one (signed : Bool) : (average (exampleProduct signed)).coeff 1 = 1 := by
  rw [avg_coeff]
  simp only [mul_one, inv_mul_cancel, ex_coeff]
  have h1 : (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 2) ≠ 1 := by decide
  have h3 : (Equiv.swap (0 : Fin 3) 1) * (Equiv.swap (0 : Fin 3) 2) ≠ 1 := by decide
  simp only [h1, h2, h3, if_true, if_false, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have : (Fintype.card (Sym 3) : ℂ) ≠ 0 := by simp
  field_simp

theorem card_sym3 : Fintype.card (Sym 3) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

theorem avg_swap (signed : Bool) :
    (average (exampleProduct signed)).coeff (Equiv.swap (0 : Fin 3) 1) =
      (2 / 3 : ℂ) * weight signed (Equiv.swap (0 : Fin 3) 1) := by
  classical
  rw [avg_coeff]
  simp only [ex_coeff, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  have hw : weight signed (Equiv.swap (0 : Fin 3) 2) = weight signed (Equiv.swap (0 : Fin 3) 1) := by
    cases signed <;> simp [weight, Equiv.Perm.sign_swap]
  have e1 : (Finset.univ.filter fun h : Sym 3 => 1 = h⁻¹ * Equiv.swap (0 : Fin 3) 1 * h).card = 0 := by decide
  have e2 : (Finset.univ.filter fun h : Sym 3 =>
    Equiv.swap (0 : Fin 3) 1 = h⁻¹ * Equiv.swap (0 : Fin 3) 1 * h).card = 2 := by decide
  have e3 : (Finset.univ.filter fun h : Sym 3 =>
    Equiv.swap (0 : Fin 3) 2 = h⁻¹ * Equiv.swap (0 : Fin 3) 1 * h).card = 2 := by decide
  have e4 : (Finset.univ.filter fun h : Sym 3 =>
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2 = h⁻¹ * Equiv.swap (0 : Fin 3) 1 * h).card = 0 := by
    decide
  rw [e1, e2, e3, e4, hw, card_sym3]
  push_cast
  ring

theorem char_inv {n : ℕ} (x : Alg n) (g : Sym n) (hg : g * g = 1) :
    ∃ k : ℕ, (leftRep x).character g = 2 * (k : ℂ) - Module.finrank ℂ (leftIdeal x) := by
  set T := leftRep x g with hTdef
  have hT : T * T = 1 := by rw [hTdef, ← map_mul, hg, map_one]
  set P : Module.End ℂ (leftIdeal x) := (1 / 2 : ℂ) • (1 + T) with hPdef
  have hP : IsIdempotentElem P := by
    unfold IsIdempotentElem
    rw [hPdef, smul_mul_smul_comm, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, hT]
    module
  refine ⟨Module.finrank ℂ (LinearMap.range P), ?_⟩
  haveI : Module.Free ℂ (LinearMap.range P) := by convert Module.Free.of_divisionRing ℂ (LinearMap.range P)
  haveI : Module.Free ℂ (LinearMap.ker P) := by convert Module.Free.of_divisionRing ℂ (LinearMap.ker P)
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hP).trace
  rw [hPdef, map_smul, map_add, LinearMap.trace_one] at htr
  unfold Representation.character
  rw [← hTdef, ← htr]
  ring

theorem finrank_alg3 : Module.finrank ℂ (Alg 3) = 6 := by
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Sym 3) ℂ), card_sym3]

noncomputable def psiHom (signed : Bool) : Sym 3 →* ℂ :=
  if signed then 1 else (Units.coeHom ℂ).comp ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp
    Equiv.Perm.sign)

theorem psi_ex (signed : Bool) :
    MonoidAlgebra.lift ℂ ℂ (Sym 3) (psiHom signed) (exampleProduct signed) = 0 := by
  unfold exampleProduct
  simp only [map_mul, map_add, map_one, map_smul, elt_eq, MonoidAlgebra.lift_single, one_smul]
  cases signed <;> simp [psiHom, weight, Equiv.Perm.sign_swap]

theorem part3 : ∀ signed : Bool, ¬ ∃ z : ℂ, ∀ g : Sym 3,
      (average (exampleProduct signed)).coeff g = z * (leftRep (exampleProduct signed)).character g := by
  intro signed ⟨z, hz⟩
  set x := exampleProduct signed with hx
  have h1 := hz 1
  rw [avg_one, Representation.char_one] at h1
  have h2 := hz (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨k, hk⟩ := char_inv x (Equiv.swap (0 : Fin 3) 1) (Equiv.swap_mul_self _ _)
  rw [avg_swap, hk] at h2
  set d := Module.finrank ℂ (leftIdeal x) with hd
  have hdle : d ≤ 6 := by
    rw [hd, ← finrank_alg3]; exact Submodule.finrank_le _
  have hd0 : (d : ℂ) ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact one_ne_zero h1
  have hz' : z = 1 / (d : ℂ) := by field_simp; rw [h1]
  rw [hz'] at h2
  have hw1 : weight signed (Equiv.swap (0 : Fin 3) 1) = if signed then -1 else 1 := by
    cases signed <;> simp [weight, Equiv.Perm.sign_swap']
  rw [hw1] at h2
  have hd6 : d = 6 := by
    cases signed
    · have h2' : (6 * k : ℂ) = 5 * d := by
        simp only [Bool.false_eq_true, if_true, if_false] at h2
        field_simp at h2
        linear_combination -h2
      have : 6 * k = 5 * d := by exact_mod_cast h2'
      have : d ≠ 0 := by intro h; apply hd0; rw [h]; simp
      omega
    · have h2' : (6 * k : ℂ) = d := by
        simp only [Bool.false_eq_true, if_true, if_false] at h2
        field_simp at h2
        linear_combination -h2
      have : 6 * k = d := by exact_mod_cast h2'
      have : d ≠ 0 := by intro h; apply hd0; rw [h]; simp
      omega
  have htop : leftIdeal x = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← hd, hd6, finrank_alg3]
  have h1mem : (1 : Alg 3) ∈ leftIdeal x := by rw [htop]; trivial
  obtain ⟨b, hb⟩ := h1mem
  change b * x = 1 at hb
  have := congrArg (MonoidAlgebra.lift ℂ ℂ (Sym 3) (psiHom signed)) hb
  rw [map_mul, hx, psi_ex, mul_zero, map_one] at this
  exact zero_ne_one this

end OMA.S_mo_471913

theorem OMA.solution : type_of% @OMA.S_mo_471913.main :=
  ⟨OMA.S_mo_471913.part1, fun _ x _ _ _ _ ρ _ => OMA.S_mo_471913.part2_one ρ x, OMA.S_mo_471913.part3⟩
