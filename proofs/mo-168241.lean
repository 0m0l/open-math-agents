import OMAStatements.S_mo_168241

open OMA.S_mo_168241 Finset

private theorem eq_ker {F K : Type*} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
    [DecidableEq K] (s : Finset (K × K)) (f : K → K) :
    f ∈ (equations F K s).ker ↔ (∀ a : F, ∀ x, f (a • x) = a • f x) ∧
      (∀ x, Algebra.trace F K (x * f x) = 0) ∧ (∀ p ∈ s, f p.1 = f p.2) := by
  simp only [LinearMap.mem_ker, equations, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
    funext_iff, Pi.zero_apply, sub_eq_zero, Prod.forall, Subtype.forall]

theorem OMA.solution : type_of% @OMA.S_mo_168241.main := by
  intro F K _ _ _ _ _ _ hd
  classical
  let W := {f : K → K // (∀ a : F, ∀ x, f (a • x) = a • f x) ∧ ∀ x, Algebra.trace F K (x * f x) = 0}
  let B : K × K → Finset W := fun p => Finset.univ.filter fun f => f.val p.1 = f.val p.2
  let U := (Finset.univ : Finset (K × K)).filter fun p => p.1 ≠ p.2
  let A := U.inf fun p => (B p)ᶜ
  have memA (f : W) : f ∈ A ↔ Function.Bijective f.val := by
    simp only [A, U, Finset.mem_inf, Finset.mem_compl, B, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.forall]
    constructor
    · intro h
      exact (Finite.injective_iff_bijective).mp (fun {a b} e => by_contra fun hn => h a b hn e)
    · intro h a b hab e
      exact hab (h.1 e)
  let e : {f : K → K // Function.Bijective f ∧ (∀ a : F, ∀ x, f (a • x) = a • f x) ∧
       (∀ x, Algebra.trace F K (x * f x) = 0)} ≃ ↥A :=
     {toFun := fun f => ⟨⟨f.val, f.property.2⟩, (memA _).mpr f.property.1⟩
      invFun := fun f => ⟨f.val.val, (memA _).mp f.property, f.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl}
  have ha := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α := ↥A), Fintype.card_coe] at ha
  rw [ha, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  have memB (f : W) : f ∈ s.inf B ↔ ∀ p ∈ s, f.val p.1 = f.val p.2 := by simp [B, Finset.mem_inf]
  let es : ↥(s.inf B) ≃ ↥(equations F K s).ker :=
    { toFun := fun f => ⟨f.val.val, (eq_ker s _).mpr ⟨f.val.property.1, f.val.property.2, (memB _).mp f.property⟩⟩
      invFun := fun f => ⟨⟨f.val, ((eq_ker s _).mp f.property).1, ((eq_ker s _).mp f.property).2.1⟩,
        (memB _).mpr ((eq_ker s _).mp f.property).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Nat.card_congr es
  rw [Nat.card_eq_fintype_card (α := ↥(s.inf B)), Fintype.card_coe,
    Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card] at hc
  have hr := (equations F K s).finrank_range_add_finrank_ker
  have hp : Module.finrank F (K → K) = 3 * Fintype.card K := by
    rw [Module.finrank_pi_fintype F (M := fun _ : K => K)]
    simp [hd, Nat.mul_comm]
  rw [hp] at hr
  have he : Module.finrank F (equations F K s).ker = 3 * Fintype.card K - Module.finrank F (equations F K s).range := by omega
  rw [he] at hc
  exact_mod_cast hc
