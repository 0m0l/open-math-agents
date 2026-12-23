import OMAStatements.S_mo_279254
import Mathlib

-- Problem: mo-279254
-- Upstream: https://mathoverflow.net/questions/279254
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_279254
namespace OMA.Aux_mo_279254
noncomputable section
variable {k : Type*} [Field k] {d : ℕ}
abbrev K (k : Type*) [Field k] (d : ℕ) := FractionRing (MvPolynomial (Fin d) k)

lemma indep : AlgebraicIndependent k (coordGen k (d := d)) :=
  (MvPolynomial.algebraicIndependent_X (Fin d) k).map'
    (f := IsScalarTower.toAlgHom k _ (K k d)) (IsFractionRing.injective _ _)

lemma ev (i : Fin d) : Function.Injective (Polynomial.aeval (R := k) (coordGen k i)) :=
  transcendental_iff_injective.mp (indep.transcendental i)

lemma nz (i : Fin d) : coordGen k i ≠ 0 :=
  by intro e; exact (indep (k := k)).transcendental i (e.symm ▸ isAlgebraic_zero)

lemma generate (L : IntermediateField k (K k d)) (h : ∀ i, coordGen k i ∈ L) :
    L = ⊤ := by
  have hp (p : MvPolynomial (Fin d) k) : algebraMap _ (K k d) p ∈ L := by
    induction p using MvPolynomial.induction_on with
    | C a => exact (IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (K k d) a) ▸ L.algebraMap_mem a
    | add p q a b => rw [map_add]; exact L.add_mem a b
    | mul_X p i a => rw [map_mul]; exact L.mul_mem a (h i)
  apply top_unique
  intro z _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin d) k) z
  exact L.div_mem (hp p) (hp q)

lemma unique (f g : CremonaGroup k d) (h : ∀ i, f (coordGen k i) = g (coordGen k i)) :
    f = g := by
  let L : IntermediateField k (K k d) := {
    toSubalgebra := f.toAlgHom.equalizer g.toAlgHom
    inv_mem' := by
      intro x hx
      change f x = g x at hx
      change f x⁻¹ = g x⁻¹
      rw [map_inv₀, map_inv₀, hx] }
  have H : L = ⊤ := generate L h
  exact AlgEquiv.ext fun z => show z ∈ L from by rw [H]; trivial

lemma make (x : Fin d → K k d)
    (h : ∀ L : IntermediateField k (K k d), (∀ i, x i ∈ L) → ∀ i, coordGen k i ∈ L) :
    ∃ f : CremonaGroup k d, ∀ i, f (coordGen k i) = x i := by
  have ht : IntermediateField.adjoin k (Set.range x) = ⊤ :=
    generate _ (h _ fun i => IntermediateField.subset_adjoin k _ ⟨i,rfl⟩)
  let A := Algebra.adjoin k (Set.range x)
  have hf : IsFractionRing A (K k d) := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin k (Set.range x) := by rw [ht]; trivial
    obtain ⟨a,ha,b,hb,eq⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,eq⟩
  have : Algebra.IsAlgebraic A (K k d) := IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  have hi := (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x
    (indep (k := k) (d := d)).lift_cardinalMk_le_trdeg).1
  refine ⟨hi.aevalEquivField.trans ((IntermediateField.equivOfEq ht).trans
    IntermediateField.topEquiv), fun i => ?_⟩
  change (hi.aevalEquivField (coordGen k i) : K k d) = _
  rw [coordGen, hi.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]

lemma shift (i : Fin d) (a : K k d)
    (ha : ∀ L : IntermediateField k (K k d), (∀ j, j ≠ i → coordGen k j ∈ L) → a ∈ L) :
    ∃ f : CremonaGroup k d, ∀ j, f (coordGen k j) =
      if j = i then coordGen k i + a else coordGen k j := by
  apply make
  intro L h
  have H (j) (hj : j ≠ i) : coordGen k j ∈ L := by simpa [hj] using h j
  intro j
  by_cases e : j = i
  · subst j
    simpa using L.sub_mem (show coordGen k i + a ∈ L by simpa using h i) (ha L H)
  exact H j e

lemma shifts (i j : Fin d) (hne : j ≠ i) :
    ∃ φ : Multiplicative (Polynomial k) →* CremonaGroup k d, Function.Injective φ := by
  have H (p : Polynomial k) := shift i (Polynomial.aeval (coordGen k j) p)
    (fun L h => (Algebra.adjoin_le (S := L.toSubalgebra)
      (Set.singleton_subset_iff.mpr (h j hne))) (Polynomial.aeval_mem_adjoin_singleton _ _))
  choose f hf using H
  have inj : Function.Injective f := by
    intro p q e
    apply ev j
    have := congrArg (fun g : CremonaGroup k d => g (coordGen k i)) e
    simpa [hf] using this
  refine ⟨{ toFun := fun p => f p.toAdd
            map_one' := ?_
            map_mul' := ?_ }, fun _ _ e => Multiplicative.toAdd.injective (inj e)⟩
  · apply unique
    intro l
    by_cases e : l = i <;> simp [hf,e]
  · intro p q
    apply unique
    intro l
    by_cases e : l = i
    · subst l
      simp [hf, ← Polynomial.aeval_algHom_apply, hne, add_assoc]
    simp [hf,e]

lemma shear (k : Type*) [Field k] (i j : Fin d) (hne : j ≠ i) :
    ∃ α β : CremonaGroup k d, (∀ m : ℕ, m ≠ 0 → α ^ m ≠ 1) ∧ α * β ≠ β * α := by
  let x := coordGen k (d := d)
  obtain ⟨a,ha⟩ := make (fun l => if l = i then x i * x j else x l) (by
    intro L h l
    by_cases e : l = i
    · subst l
      have u : x i * x j ∈ L := by simpa using h i
      have v : x j ∈ L := by simpa [hne] using h j
      simpa [x, nz] using L.div_mem u v
    simpa [e,x] using h l)
  have ai : a (x i) = x i * x j := by simpa using ha i
  have aj : a (x j) = x j := by simpa [hne] using ha j
  obtain ⟨b,hb⟩ := shift i (1 : K k d) (fun L _ => L.one_mem)
  have bi : b (x i) = x i + 1 := by simpa using hb i
  have bj : b (x j) = x j := by simpa [hne] using hb j
  have no (m : ℕ) (hm : m ≠ 0) : x j ^ m ≠ 1 := by
    intro e
    apply Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) (1 : k)
    apply ev j
    simp [x] at e
    simp [e]
  refine ⟨a,b,?_,?_⟩
  · intro m hm eq
    have H (n : ℕ) : (a ^ n) (x i) = x i * x j ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, ai, map_pow, aj,
                          mul_assoc, ← pow_succ']
    apply no m hm
    apply mul_left_cancel₀ (show x i ≠ 0 from nz i)
    rw [← H, eq, mul_one]
    rfl
  · intro eq
    have e : a (b (x i)) = b (a (x i)) := congrArg (fun g : CremonaGroup k d => g (x i)) eq
    rw [bi, ai, map_add, ai, map_one, map_mul, bi, bj, add_mul, one_mul] at e
    exact no 1 one_ne_zero (by rw [pow_one]; exact (add_left_cancel e).symm)

lemma small (k : Type*) [Field k] [Countable k] (d : ℕ) : Countable (CremonaGroup k d) := by
  let P := MvPolynomial (Fin d) k
  have : Countable P := by
    exact Function.Injective.countable (AddMonoidAlgebra.coeff_injective (R := k) (M := Fin d →₀ ℕ))
  have : Countable (K k d) := by
    apply Function.Surjective.countable (f := fun z : P × P =>
      algebraMap P (K k d) z.1 / algebraMap P (K k d) z.2)
    intro z
    obtain ⟨p,q,_,e⟩ := IsFractionRing.div_surjective P z
    exact ⟨(p,q),e⟩
  exact Function.Injective.countable (f := fun f : CremonaGroup k d => fun i => f (coordGen k i))
    fun f g e => unique f g (congrFun e)

lemma large (k : Type*) [Field k] (i : Fin d) :
    ∃ f : k → CremonaGroup k d, Function.Injective f := by
  choose f hf using fun c : k => shift i (algebraMap k (K k d) c)
    (fun L _ => L.algebraMap_mem c)
  refine ⟨f, fun a b e => (algebraMap k (K k d)).injective ?_⟩
  have := congrArg (fun g : CremonaGroup k d => g (coordGen k i)) e
  simpa [hf] using this
end
end OMA.Aux_mo_279254

open OMA.Aux_mo_279254
theorem OMA.solution : type_of% @OMA.S_mo_279254.main := by
  refine ⟨?_,?_,?_⟩
  · intro k _ d hd
    obtain ⟨f,hf⟩ := make (fun i : Fin d => (coordGen k i)⁻¹)
      (fun L h i => by simpa using L.inv_mem (h i))
    refine ⟨f,?_,?_,hf⟩
    · intro e
      let i : Fin d := ⟨0,hd⟩
      have h := hf i
      rw [e, AlgEquiv.one_apply] at h
      apply Polynomial.X_pow_sub_C_ne_zero (show 0 < 2 by decide) (1 : k)
      apply ev i
      simp only [map_sub,map_mul,Polynomial.aeval_X,map_one,map_zero,
        sub_eq_zero,pow_two]
      exact (congrArg (fun x => coordGen k i * x) h).trans (mul_inv_cancel₀ (nz i))
    · apply OMA.Aux_mo_279254.unique
      intro i
      simp [hf]
  · intro k _ d hd
    let i : Fin d := ⟨0,by omega⟩
    let j : Fin d := ⟨1,hd⟩
    have ne : j ≠ i := by simp [i,j]
    obtain ⟨φ,hφ⟩ := shifts (k := k) i j ne
    refine ⟨⟨φ,hφ,?_,?_⟩, Infinite.of_injective φ hφ, shear k i j ne⟩
    · intro p hp f
      rw [← map_pow, ← map_one φ]
      congr 1
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    · intro hc f hf m hm e
      rw [← map_pow, ← map_one φ] at e
      have h := congrArg Multiplicative.toAdd (hφ e)
      simp [nsmul_eq_mul, hm] at h
      exact hf (Multiplicative.toAdd.injective h)
  · intro k _ d
    refine ⟨fun _ => small k d, fun h => large k (d := d) ⟨0,h⟩, ?_⟩
    intro h hn hc
    obtain ⟨f,hf⟩ := large k (d := d) ⟨0,h⟩
    exact hn (Function.Injective.countable hf)
