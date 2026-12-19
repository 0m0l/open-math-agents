import OMAStatements.S_mo_469695

noncomputable section

namespace OMA.P_mo_469695

open OMA.S_mo_469695

local instance : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
local instance : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
local instance : TopologicalSpace (Multiplicative (ZMod 3)) := ⊥
local instance : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩

private theorem identity_action (v : A) : (1 : CoeffAut).toAdd v = v := rfl

private theorem sign_mul (u v : Multiplicative (ZMod 2)) :
    (u * v).toAdd = u.toAdd + v.toAdd := rfl

private theorem cocycle_conjugate_value {ρ : G →* CoeffAut} (f : Cocycles G ρ)
    {c d g : G} (hc : c * c = 1) (hd : d * d = 1) (h : d * g = g * c)
    (hρ : ρ d = 1) : f.value (d, d) = (ρ g).toAdd (f.value (c, c)) := by
  have h₁ := f.law g c c
  rw [hc, f.one_right, add_zero, ← h] at h₁
  have h₂ := f.law d g c
  rw [← h, hρ, identity_action] at h₂
  have h₃ := f.law d d g
  rw [hd, f.one_left, zero_add, hρ, identity_action] at h₃
  have htwo : ∀ a : A, a + a = 0 := by decide
  calc
    f.value (d, d) = f.value (d, g) + f.value (d, d * g) := h₃
    _ = f.value (d * g, c) + f.value (g, c) := by
      calc
        _ = (f.value (g, c) + f.value (g, c)) +
              (f.value (d, g) + f.value (d, d * g)) := by rw [htwo, zero_add]
        _ = (f.value (g, c) + f.value (d, d * g)) +
              (f.value (d, g) + f.value (g, c)) := by abel
        _ = (f.value (d * g, c) + f.value (d, g)) +
              (f.value (d, g) + f.value (g, c)) := by rw [← h₂]
        _ = _ := by
          rw [show (f.value (d * g, c) + f.value (d, g)) +
                (f.value (d, g) + f.value (g, c)) =
              f.value (d * g, c) + (f.value (d, g) + f.value (d, g)) + f.value (g, c) by abel,
              htwo, add_zero]
    _ = (ρ g).toAdd (f.value (c, c)) := h₁

private theorem same_pair_value {ρ : G →* CoeffAut}
    {f : Cocycles G ρ} {z : Cocycles ρ.ker (ρ.comp ρ.ker.subtype)}
    {b : ρ.ker → A} (hb : b 1 = 0)
    (h : ∀ x y : ρ.ker, z.value (x, y) = f.value (x, y) + (b x + b y - b (x * y)))
    {x : ρ.ker} (hx : (x : G) * x = 1) : z.value (x, x) = f.value (x, x) := by
  have hx' : x * x = 1 := Subtype.ext hx
  have htwo : ∀ a : A, a + a = 0 := by decide
  simpa only [hx', hb, htwo, sub_zero, add_zero] using h x x

private def cup {ρ : G →* CoeffAut} (ε : G →* Multiplicative (ZMod 2))
    (hε : Continuous ε) (a : A) : Cocycles ρ.ker (ρ.comp ρ.ker.subtype) where
  value xy := ((ε xy.1).toAdd * (ε xy.2).toAdd) • a
  continuous_value :=
    (continuous_of_discreteTopology (f := fun xy : Multiplicative (ZMod 2) × _ =>
      (xy.1.toAdd * xy.2.toAdd) • a)).comp
        ((hε.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (hε.comp (continuous_subtype_val.comp continuous_snd)))
  one_left x := by
    change ((ε 1).toAdd * (ε x).toAdd) • a = 0
    rw [map_one]
    change (0 * (ε x).toAdd) • a = 0
    rw [zero_mul, zero_smul]
  one_right x := by
    change ((ε x).toAdd * (ε 1).toAdd) • a = 0
    rw [map_one]
    change ((ε x).toAdd * 0) • a = 0
    rw [mul_zero, zero_smul]
  law x y z := by
    have hx : ρ x = 1 := x.property
    change ((ε (x * y)).toAdd * (ε z).toAdd) • a + ((ε x).toAdd * (ε y).toAdd) • a =
      (ρ x).toAdd (((ε y).toAdd * (ε z).toAdd) • a) + ((ε x).toAdd * (ε (y * z)).toAdd) • a
    simp only [map_mul, sign_mul, hx, identity_action, ← add_smul]
    congr 1
    ring

private theorem missing_class (ρ : G →* CoeffAut) (hρ : Continuous ρ)
    (hindex : ρ.ker.index = 3) (ε : G →* Multiplicative (ZMod 2)) (hε : Continuous ε)
    (c g : G) (hc : c * c = 1) (hcρ : ρ c = 1) (hcε : (ε c).toAdd = 1)
    (a : A) (ha : (ρ g).toAdd a ≠ a) : Counterexample := by
  let d := g * c * g⁻¹
  have hdg : d * g = g * c := by simp [d, mul_assoc]
  have hd : d * d = 1 := by
    calc
      d * d = (d * g) * c * g⁻¹ := by change d * (g * c * g⁻¹) = _; simp [mul_assoc]
      _ = g * (c * c) * g⁻¹ := by rw [hdg, mul_assoc g c c]
      _ = 1 := by simp [hc]
  have hdρ : ρ d = 1 := by simp [d, hcρ]
  have hdε : ε d = ε c := by
    simp [d, mul_assoc]
  let c' : ρ.ker := ⟨c, hcρ⟩
  let d' : ρ.ker := ⟨d, hdρ⟩
  let z := cup ε hε a (ρ := ρ)
  refine ⟨ρ, hρ, hindex, z, ?_⟩
  rintro ⟨f, b, _, hb, h⟩
  have hfc := (same_pair_value hb h (x := c') hc).symm
  have hfd := (same_pair_value hb h (x := d') hd).symm
  change f.value (c, c) = ((ε c).toAdd * (ε c).toAdd) • a at hfc
  change f.value (d, d) = ((ε d).toAdd * (ε d).toAdd) • a at hfd
  rw [hcε, one_mul, one_smul] at hfc
  rw [hdε, hcε, one_mul, one_smul] at hfd
  apply ha
  have := cocycle_conjugate_value f hc hd hdg hdρ
  rwa [hfc, hfd, eq_comm] at this

private def rotation : AddAut A where
  toFun v := (v.2, v.1 + v.2)
  invFun v := (v.1 + v.2, v.1)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

private def rotationAt (i : Multiplicative (ZMod 3)) : CoeffAut :=
  if i.toAdd = 0 then 1 else if i.toAdd = 1 then .ofAdd rotation
  else .ofAdd (rotation + rotation)

private def rotationHom : Multiplicative (ZMod 3) →* CoeffAut where
  toFun := rotationAt
  map_one' := rfl
  map_mul' i j := by
    apply AddEquiv.ext
    intro v
    exact (by decide : ∀ a b : ZMod 3, ∀ x : A,
      (rotationAt (.ofAdd (a + b))).toAdd x =
        (rotationAt (.ofAdd a)).toAdd ((rotationAt (.ofAdd b)).toAdd x)) i.toAdd j.toAdd v

private theorem rotationHom_injective : Function.Injective rotationHom := by
  intro i j h
  have he := congrArg (fun f : CoeffAut => f.toAdd ((1, 0) : A)) h
  exact (by decide : ∀ a b : ZMod 3,
    (rotationAt (.ofAdd a)).toAdd ((1, 0) : A) =
      (rotationAt (.ofAdd b)).toAdd ((1, 0) : A) → a = b) i.toAdd j.toAdd he

private def unitLabel (u : (ZMod 7)ˣ) : Multiplicative (ZMod 3) :=
  let n := (u : ZMod 7).val
  .ofAdd (if n = 1 ∨ n = 6 then 0 else if n = 2 ∨ n = 5 then 1 else 2)

private def unitToThree : (ZMod 7)ˣ →* Multiplicative (ZMod 3) where
  toFun := unitLabel
  map_one' := by decide
  map_mul' a b := (by decide : ∀ u v : (ZMod 7)ˣ, unitLabel (u * v) = unitLabel u * unitLabel v) a b

private theorem unitToThree_surjective : Function.Surjective unitToThree := by
  intro y
  exact (by decide : ∀ y : ZMod 3, ∃ x : (ZMod 7)ˣ, unitLabel x = .ofAdd y) y.toAdd

private def cyclotomicSeven : IntermediateField ℚ E :=
  IntermediateField.adjoin ℚ {b : E | ∃ n ∈ ({7} : Set ℕ), n ≠ 0 ∧ b ^ n = 1}

local instance : IsAlgClosure ℚ E := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsAlgClosed E := IsAlgClosure.isAlgClosed ℚ
local instance : Normal ℚ E := IsAlgClosure.normal ℚ E

local instance : IsCyclotomicExtension ({7} : Set ℕ) ℚ cyclotomicSeven := by
  apply IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
  intro n hn _
  have hn' : n = 7 := Set.mem_singleton_iff.mp hn
  subst n
  exact HasEnoughRootsOfUnity.prim

local instance : IsGalois ℚ cyclotomicSeven :=
  IsCyclotomicExtension.isGalois ({7} : Set ℕ) ℚ cyclotomicSeven

local instance cyclotomicSeven_normal : Normal ℚ cyclotomicSeven := IsGalois.to_normal

local instance : FiniteDimensional ℚ cyclotomicSeven :=
  IsCyclotomicExtension.finiteDimensional ({7} : Set ℕ) ℚ cyclotomicSeven

private def sevenGalEquiv : (cyclotomicSeven ≃ₐ[ℚ] cyclotomicSeven) ≃* (ZMod 7)ˣ :=
  IsCyclotomicExtension.autEquivPow cyclotomicSeven (Polynomial.cyclotomic.irreducible_rat (by decide))

private def threeCharacter : G →* Multiplicative (ZMod 3) :=
  unitToThree.comp (sevenGalEquiv.toMonoidHom.comp (AlgEquiv.restrictNormalHom cyclotomicSeven))

private theorem threeCharacter_surjective : Function.Surjective threeCharacter :=
  unitToThree_surjective.comp (sevenGalEquiv.surjective.comp
    (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (E := E) (K₁ := cyclotomicSeven)))

private theorem threeCharacter_continuous : Continuous threeCharacter :=
  (continuous_of_discreteTopology (f := unitToThree.comp sevenGalEquiv.toMonoidHom)).comp
    (@InfiniteGalois.restrictNormalHom_continuous ℚ E _ _ _ cyclotomicSeven cyclotomicSeven_normal)

private def coefficientAction : G →* CoeffAut := rotationHom.comp threeCharacter

private theorem coefficientAction_index : coefficientAction.ker.index = 3 := by
  have hk : coefficientAction.ker = threeCharacter.ker := by
    ext g
    change rotationHom (threeCharacter g) = 1 ↔ threeCharacter g = 1
    rw [← map_one rotationHom, rotationHom_injective.eq_iff]
  rw [hk, Subgroup.index_ker, MonoidHom.range_eq_top.mpr threeCharacter_surjective,
    Subgroup.card_top]
  exact Nat.card_zmod 3

private def imaginaryUnit : E := ⟨Complex.I, mem_algebraicClosure_iff'.2 <| by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [pow_two, Complex.I_mul_I]
  exact (isIntegral_one : IsIntegral ℚ (1 : ℂ)).neg⟩

private def complexConjugation : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

private def conjugate (x : E) : E :=
  ⟨complexConjugation (x : ℂ), mem_algebraicClosure_iff'.2
    (IsIntegral.map (A := ℚ) complexConjugation (mem_algebraicClosure_iff'.1 x.property))⟩

private def conjugation : G where
  toFun := conjugate
  invFun := conjugate
  left_inv x := Subtype.ext (Complex.conj_conj (x : ℂ))
  right_inv x := Subtype.ext (Complex.conj_conj (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul complexConjugation (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add complexConjugation (x : ℂ) (y : ℂ))
  commutes' q := Subtype.ext (complexConjugation.commutes q)

private theorem conjugation_square : conjugation * conjugation = 1 := by
  apply AlgEquiv.ext
  intro x
  exact Subtype.ext (Complex.conj_conj (x : ℂ))

private theorem conjugation_imaginaryUnit : conjugation imaginaryUnit = -imaginaryUnit := by
  exact Subtype.ext Complex.conj_I

private theorem imaginaryUnit_ne_neg : imaginaryUnit ≠ -imaginaryUnit := by
  intro h
  have hi := congrArg (fun z : E => (z : ℂ).im) h
  change Complex.I.im = (-Complex.I).im at hi
  norm_num at hi

private theorem imaginaryUnit_square : imaginaryUnit ^ 2 = -1 := by
  apply Subtype.ext
  change Complex.I ^ 2 = -1
  rw [pow_two, Complex.I_mul_I]

private theorem act_imaginaryUnit (g : G) : g imaginaryUnit = imaginaryUnit ∨
    g imaginaryUnit = -imaginaryUnit := by
  have hs : (g imaginaryUnit) ^ 2 = imaginaryUnit ^ 2 := by
    rw [← map_pow, imaginaryUnit_square, map_neg, map_one]
  exact eq_or_eq_neg_of_sq_eq_sq _ _ hs

private def signValue (g : G) : ZMod 2 := by
  classical
  exact if g imaginaryUnit = imaginaryUnit then 0 else 1

private theorem signValue_mul (g h : G) : signValue (g * h) = signValue g + signValue h := by
  classical
  change (if g (h imaginaryUnit) = imaginaryUnit then 0 else 1) =
    (if g imaginaryUnit = imaginaryUnit then 0 else 1) + (if h imaginaryUnit = imaginaryUnit then 0 else 1)
  rcases act_imaginaryUnit g with hg | hg <;> rcases act_imaginaryUnit h with hh | hh
  · rw [hh, hg]
    simp
  · rw [hh, map_neg, hg]
    simp [Ne.symm imaginaryUnit_ne_neg]
  · rw [hh, hg]
    simp [Ne.symm imaginaryUnit_ne_neg]
  · rw [hh, map_neg, hg, neg_neg]
    simp only [if_neg (Ne.symm imaginaryUnit_ne_neg)]
    decide

private def signCharacter : G →* Multiplicative (ZMod 2) where
  toFun g := .ofAdd (signValue g)
  map_one' := by
    classical
    change signValue 1 = 0
    simp [signValue]
  map_mul' g h := signValue_mul g h

private theorem signCharacter_conjugation : (signCharacter conjugation).toAdd = 1 := by
  classical
  change signValue conjugation = 1
  simp [signValue, conjugation_imaginaryUnit, Ne.symm imaginaryUnit_ne_neg]

private theorem signCharacter_continuous : Continuous signCharacter := by
  classical
  let H := MulAction.stabilizer G imaginaryUnit
  have ho : IsOpen (H : Set G) := stabilizer_isOpen_of_isIntegral imaginaryUnit
  have hc := H.isClosed_of_isOpen ho
  have hf : frontier (H : Set G) = ∅ := by
    rw [frontier, hc.closure_eq, ho.interior_eq, Set.sdiff_self]
  change Continuous (fun g : G => if g ∈ H then (1 : Multiplicative (ZMod 2)) else .ofAdd 1)
  apply Continuous.if _ continuous_const continuous_const
  intro g hg
  change g ∈ frontier (H : Set G) at hg
  rw [hf] at hg
  exact (Set.notMem_empty g hg).elim

theorem mainProof : Counterexample := by
  obtain ⟨g, hg⟩ := threeCharacter_surjective (.ofAdd 1)
  have hcs : threeCharacter conjugation * threeCharacter conjugation = 1 := by
    rw [← map_mul, conjugation_square, map_one]
  have hcz : threeCharacter conjugation = 1 :=
    (by decide : ∀ x : ZMod 3, x + x = 0 → x = 0) (threeCharacter conjugation).toAdd hcs
  have hcρ : coefficientAction conjugation = 1 := by
    change rotationHom (threeCharacter conjugation) = 1
    rw [hcz, map_one]
  have ha : (coefficientAction g).toAdd ((1, 0) : A) ≠ ((1, 0) : A) := by
    change (rotationHom (threeCharacter g)).toAdd ((1, 0) : A) ≠ ((1, 0) : A)
    rw [hg]
    decide
  apply missing_class coefficientAction _ coefficientAction_index signCharacter
    signCharacter_continuous conjugation g conjugation_square hcρ signCharacter_conjugation
    ((1, 0) : A) ha
  exact (continuous_of_discreteTopology (f := rotationHom)).comp threeCharacter_continuous

end OMA.P_mo_469695

theorem OMA.solution : type_of% @OMA.S_mo_469695.main :=
  OMA.P_mo_469695.mainProof
