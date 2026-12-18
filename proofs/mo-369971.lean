import OMAStatements.S_mo_369971
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_369971

theorem OMA.single_of_supp {k : Type} [CommRing k] (f : AddMonoidAlgebra k ℤ) (a : ℤ)
    (h : ∀ x ∈ f.coeff.support, x = a) : f = AddMonoidAlgebra.single a (f.coeff a) := by
  ext m
  rw [AddMonoidAlgebra.coeff_single]
  by_cases hm : m = a
  · subst hm; simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
    by_contra hc
    exact hm (h m (Finsupp.mem_support_iff.2 hc))

theorem OMA.coeff_mul_top {k : Type} [CommRing k] (p q : AddMonoidAlgebra k ℤ) (ap aq : ℤ)
    (hp : ∀ x ∈ p.coeff.support, x ≤ ap) (hq : ∀ y ∈ q.coeff.support, y ≤ aq) :
    (p * q).coeff (ap + aq) = p.coeff ap * q.coeff aq := by
  classical
  simp_rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  rw [Finset.sum_eq_single ap, Finset.sum_eq_single aq, if_pos rfl]
  · refine fun a ha hne => if_neg (fun he => ?_)
    have := hq a ha; omega
  · intro h; rw [if_pos rfl, Finsupp.notMem_support_iff.1 h, mul_zero]
  · refine fun a ha hne => Finset.sum_eq_zero (fun a' ha' => if_neg <| fun he => ?_)
    have := hp a ha; have := hq a' ha'; omega
  · refine fun h => Finset.sum_eq_zero (fun a _ => ite_eq_right_iff.mpr <| fun _ => ?_)
    rw [Finsupp.notMem_support_iff.mp h, zero_mul]

theorem OMA.coeff_mul_bot {k : Type} [CommRing k] (p q : AddMonoidAlgebra k ℤ) (ap aq : ℤ)
    (hp : ∀ x ∈ p.coeff.support, ap ≤ x) (hq : ∀ y ∈ q.coeff.support, aq ≤ y) :
    (p * q).coeff (ap + aq) = p.coeff ap * q.coeff aq := by
  classical
  simp_rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  rw [Finset.sum_eq_single ap, Finset.sum_eq_single aq, if_pos rfl]
  · refine fun a ha hne => if_neg (fun he => ?_)
    have := hq a ha; omega
  · intro h; rw [if_pos rfl, Finsupp.notMem_support_iff.1 h, mul_zero]
  · refine fun a ha hne => Finset.sum_eq_zero (fun a' ha' => if_neg <| fun he => ?_)
    have := hp a ha; have := hq a' ha'; omega
  · refine fun h => Finset.sum_eq_zero (fun a _ => ite_eq_right_iff.mpr <| fun _ => ?_)
    rw [Finsupp.notMem_support_iff.mp h, zero_mul]

theorem OMA.unit_form {k : Type} [CommRing k] [IsDomain k] (f : AddMonoidAlgebra k ℤ)
    (hf : IsUnit f) : ∃ (c : kˣ) (m : ℤ), f = AddMonoidAlgebra.single m (c : k) := by
  obtain ⟨g, hfg⟩ := hf.exists_right_inv
  have hf0 : f ≠ 0 := left_ne_zero_of_mul_eq_one hfg
  have hg0 : g ≠ 0 := right_ne_zero_of_mul_eq_one hfg
  let D1 : ℤ → WithBot ℤ := fun a => (a : WithBot ℤ)
  let D2 : ℤ → WithBot ℤ := fun a => ((-a : ℤ) : WithBot ℤ)
  have hD1 : D1.Injective := WithBot.coe_injective
  have hD2 : D2.Injective := fun a b h => neg_inj.1 (WithBot.coe_injective h)
  have hadd1 : ∀ a b, D1 (a + b) = D1 a + D1 b := fun a b => WithBot.coe_add a b
  have hadd2 : ∀ a b, D2 (a + b) = D2 a + D2 b := fun a b => by
    simp only [D2, neg_add]; exact WithBot.coe_add _ _
  obtain ⟨af, haf, hafe⟩ := AddMonoidAlgebra.exists_supDegree_mem_support D1 hf0
  obtain ⟨ag, hag, hage⟩ := AddMonoidAlgebra.exists_supDegree_mem_support D1 hg0
  obtain ⟨bf, hbf, hbfe⟩ := AddMonoidAlgebra.exists_supDegree_mem_support D2 hf0
  obtain ⟨bg, hbg, hbge⟩ := AddMonoidAlgebra.exists_supDegree_mem_support D2 hg0
  have up : ∀ (p : AddMonoidAlgebra k ℤ) (a : ℤ), p.supDegree D1 = D1 a →
      ∀ x ∈ p.coeff.support, x ≤ a := by
    intro p a ha x hx
    have := Finset.le_sup (f := D1) hx
    have h' : D1 x ≤ D1 a := by rw [← ha]; exact this
    exact WithBot.coe_le_coe.1 h'
  have lo : ∀ (p : AddMonoidAlgebra k ℤ) (a : ℤ), p.supDegree D2 = D2 a →
      ∀ x ∈ p.coeff.support, a ≤ x := by
    intro p a ha x hx
    have := Finset.le_sup (f := D2) hx
    have h' : D2 x ≤ D2 a := by rw [← ha]; exact this
    have := WithBot.coe_le_coe.1 h'
    omega
  have zero_of : ∀ z : ℤ, (f * g).coeff z ≠ 0 → z = 0 := by
    intro z hz
    rw [hfg, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hz
    by_contra hne
    exact hz (Finsupp.single_eq_of_ne hne)
  have e1 : af + ag = 0 := by
    apply zero_of
    rw [OMA.coeff_mul_top f g af ag (up f af hafe) (up g ag hage)]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 haf) (Finsupp.mem_support_iff.1 hag)
  have e2 : bf + bg = 0 := by
    apply zero_of
    rw [OMA.coeff_mul_bot f g bf bg (lo f bf hbfe) (lo g bg hbge)]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 hbf) (Finsupp.mem_support_iff.1 hbg)
  have q1 := up f af hafe bf hbf
  have q2 := up g ag hage bg hbg
  have hsf : ∀ x ∈ f.coeff.support, x = af := fun x hx => by
    have := up f af hafe x hx; have := lo f bf hbfe x hx; omega
  have hsg : ∀ x ∈ g.coeff.support, x = ag := fun x hx => by
    have := up g ag hage x hx; have := lo g bg hbge x hx; omega
  have hf' := OMA.single_of_supp f af hsf
  have hg' := OMA.single_of_supp g ag hsg
  have hc : f.coeff af * g.coeff ag = 1 := by
    have := congrArg (fun p : AddMonoidAlgebra k ℤ => p.coeff 0) hfg
    rw [hf', hg', AddMonoidAlgebra.single_mul_single, e1, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_same] at this
    exact this
  exact ⟨Units.mkOfMulEqOne _ _ hc, af, hf'⟩

theorem OMA.unit_iff {k : Type} [CommRing k] [IsDomain k] (f : AddMonoidAlgebra k ℤ) :
    IsUnit f ↔ ∃ (c : kˣ) (m : ℤ), f = AddMonoidAlgebra.single m (c : k) := by
  refine ⟨OMA.unit_form f, ?_⟩
  rintro ⟨c, m, rfl⟩
  refine (Units.mkOfMulEqOne (AddMonoidAlgebra.single m (c : k)) (AddMonoidAlgebra.single (-m) ((c⁻¹ : kˣ) : k)) ?_).isUnit
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, Units.mul_inv,
    AddMonoidAlgebra.one_def]

def OMA.linA (n : ℕ) (a : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun v := ∑ i, a i * v i
  map_zero' := by simp
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]

theorem OMA.linA_single (n : ℕ) (a : Fin n → ℤ) (i : Fin n) :
    OMA.linA n a (Pi.single i 1) = a i := by
  simp [OMA.linA, Pi.single_apply]

noncomputable def OMA.phiA (k : Type) [CommRing k] (n : ℕ) (a : Fin n → ℤ) :
    AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k ℤ) (Fin n → ℤ)
    ((AddMonoidAlgebra.of k ℤ).comp (AddMonoidHom.toMultiplicative (OMA.linA n a)))

theorem OMA.phiA_single (k : Type) [CommRing k] (n : ℕ) (a : Fin n → ℤ) (v : Fin n → ℤ) (r : k) :
    OMA.phiA k n a (AddMonoidAlgebra.single v r) = AddMonoidAlgebra.single (OMA.linA n a v) r := by
  rw [OMA.phiA, AddMonoidAlgebra.lift_single]
  show r • AddMonoidAlgebra.single (OMA.linA n a v) (1 : k) = _
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem OMA.aug_single (k M : Type) [CommRing k] [AddMonoid M] (v : M) (r : k) :
    aug k M (AddMonoidAlgebra.single v r) = r := by
  simp [aug, AddMonoidAlgebra.lift_single]

theorem OMA.phiA_aug (k : Type) [CommRing k] (n : ℕ) (a : Fin n → ℤ) :
    (aug k ℤ).comp (OMA.phiA k n a) = aug k (Fin n → ℤ) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    rw [AlgHom.comp_apply, OMA.phiA_single, OMA.aug_single, OMA.aug_single]
  · exact Subsingleton.elim _ _

theorem OMA.solution : type_of% @OMA.S_mo_369971.main := by
  intro k _ _ n
  refine ⟨OMA.unit_iff, ?_⟩
  let F : (Fin n → ℤ) → {φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ //
      (aug k ℤ).comp φ = aug k (Fin n → ℤ)} := fun a => ⟨OMA.phiA k n a, OMA.phiA_aug k n a⟩
  have hinj : Function.Injective F := by
    intro a b h
    funext i
    have := congrArg (fun φ : {φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ //
      (aug k ℤ).comp φ = aug k (Fin n → ℤ)} =>
        (φ.1 (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k))).coeff) h
    simp only [F, OMA.phiA_single, OMA.linA_single, AddMonoidAlgebra.coeff_single] at this
    exact (Finsupp.single_left_inj one_ne_zero).1 this
  have hsurj : Function.Surjective F := by
    rintro ⟨φ, hφ⟩
    have hex : ∀ i : Fin n, ∃ m : ℤ,
        φ (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k)) = AddMonoidAlgebra.single m 1 := by
      intro i
      have hu : IsUnit (AddMonoidAlgebra.single (Pi.single i (1 : ℤ) : Fin n → ℤ) (1 : k)) :=
        (Units.mkOfMulEqOne (AddMonoidAlgebra.single (Pi.single i (1 : ℤ) : Fin n → ℤ) (1 : k))
          (AddMonoidAlgebra.single (-(Pi.single i (1 : ℤ) : Fin n → ℤ)) (1 : k)) (by
            rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
              AddMonoidAlgebra.one_def])).isUnit
      obtain ⟨c, m, hm⟩ := OMA.unit_form _ (hu.map φ)
      have haug := congrArg (fun ψ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] k =>
        ψ (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k))) hφ
      simp only [AlgHom.comp_apply, hm, OMA.aug_single] at haug
      exact ⟨m, by rw [hm, haug]⟩
    choose a ha using hex
    refine ⟨a, Subtype.ext ?_⟩
    show OMA.phiA k n a = φ
    apply (AddMonoidAlgebra.lift k (AddMonoidAlgebra k ℤ) (Fin n → ℤ)).symm.injective
    apply MonoidHom.toAdditiveRight.injective
    apply AddMonoidHom.functions_ext
    intro i z
    have key : (MonoidHom.toAdditiveRight
          ((AddMonoidAlgebra.lift k (AddMonoidAlgebra k ℤ) (Fin n → ℤ)).symm (OMA.phiA k n a))).comp
          (AddMonoidHom.single (fun _ : Fin n => ℤ) i) =
        (MonoidHom.toAdditiveRight
          ((AddMonoidAlgebra.lift k (AddMonoidAlgebra k ℤ) (Fin n → ℤ)).symm φ)).comp
          (AddMonoidHom.single (fun _ : Fin n => ℤ) i) := by
      apply AddMonoidHom.ext_int
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.single_apply,
        MonoidHom.coe_toAdditiveRight, Function.comp_apply, AddMonoidAlgebra.lift_symm_apply,
        toAdd_ofAdd]
      rw [ha i, OMA.phiA_single, OMA.linA_single]
    exact DFunLike.congr_fun key z
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun a i => by
    show OMA.phiA k n a _ = _
    rw [OMA.phiA_single, OMA.linA_single]⟩
