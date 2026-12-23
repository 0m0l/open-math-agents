import OMAStatements.S_mo_377377

-- Problem: mo-377377
-- Credit: @apullin

namespace OMA.Mo377377

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

noncomputable section

def awayPoints (K : Type) [Field K] {R : Type} [CommRing R] (a : R) :
    (Localization.Away a →+* K) ≃ {f : R →+* K // f a ≠ 0} where
  toFun f := ⟨f.comp (algebraMap R (Localization.Away a)), by
    exact isUnit_iff_ne_zero.mp
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map f)⟩
  invFun f := IsLocalization.Away.lift a (isUnit_iff_ne_zero.mpr f.property)
  left_inv f := IsLocalization.ringHom_ext (Submonoid.powers a) (by
    exact IsLocalization.Away.lift_comp a _)
  right_inv f := Subtype.ext (IsLocalization.Away.lift_comp a _)

def mvPoints (K : Type) [Field K] {R : Type} [CommRing R] {ι : Type}
    (a : MvPolynomial ι R) :
    (Localization.Away a →+* K) ≃
      Σ f : R →+* K, {x : ι → K // MvPolynomial.eval₂Hom f x a ≠ 0} := by
  refine (awayPoints K a).trans ?_
  refine
    { toFun := fun f => ⟨f.val.comp MvPolynomial.C, ⟨f.val ∘ MvPolynomial.X, ?_⟩⟩
      invFun := fun x => ⟨MvPolynomial.eval₂Hom x.1 x.2.val, x.2.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · have e : MvPolynomial.eval₂Hom (f.val.comp MvPolynomial.C)
        (f.val ∘ MvPolynomial.X) = f.val := by
      apply MvPolynomial.ringHom_ext <;> simp
    simpa only [e] using f.property
  · intro f
    apply Subtype.ext
    apply MvPolynomial.ringHom_ext <;> simp
  · rintro ⟨f, x, hx⟩
    have hf : (MvPolynomial.eval₂Hom f x).comp MvPolynomial.C = f :=
      RingHom.ext (by simp)
    have hx' : (MvPolynomial.eval₂Hom f x) ∘ MvPolynomial.X = x := by
      funext i
      simp [Function.comp_apply]
    refine Sigma.ext hf ((Subtype.heq_iff_coe_eq ?_).mpr hx')
    intro y
    change (MvPolynomial.eval₂Hom ((MvPolynomial.eval₂Hom f x).comp MvPolynomial.C) y a ≠ 0) ↔ _
    rw [hf]

theorem card_avoid (K : Type) [Field K] [Finite K] {ι : Type} [Fintype ι]
    {a : ι → K} (ha : Function.Injective a) :
    (Nat.card {x : K // ∀ i, x ≠ a i} : ℤ) = (Nat.card K : ℤ) - Fintype.card ι := by
  classical
  let e : ι ≃ Set.range a := Equiv.ofInjective a ha
  let := Fintype.ofFinite K
  have hc : Fintype.card (Set.range a) = Fintype.card ι := Fintype.card_congr e.symm
  have hb : Fintype.card ι ≤ Fintype.card K := Fintype.card_le_of_injective _ ha
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h : {x : K | ∀ i, x ≠ a i} = (Set.range a)ᶜ := by
    ext x
    simp [eq_comm, not_exists]
  change (Fintype.card ↥{x : K | ∀ i, x ≠ a i} : ℤ) = _
  have h' : Fintype.card ↥{x : K | ∀ i, x ≠ a i} = Fintype.card K - Fintype.card ι := by
    trans Fintype.card ↥((Set.range a)ᶜ)
    · exact Fintype.card_congr (Equiv.setCongr h)
    rw [Fintype.card_compl_set, hc]
  rw [h', Nat.cast_sub hb]

/-- An affine scheme over the integers, presented by its coordinate ring. -/
structure Aff where
  R : Type
  [comm : CommRing R]
  [finiteType : Algebra.FiniteType ℤ R]
  pointsFinite (K : Type) [Field K] [Finite K] : Finite (R →+* K)

instance (A : Aff) : CommRing A.R := A.comm
instance (A : Aff) : Algebra.FiniteType ℤ A.R := A.finiteType

def Aff.count (A : Aff) (K : Type) [Field K] : ℤ := Nat.card (A.R →+* K)

def Aff.pointEquiv (A : Aff) (K : Type) [Field K] :
    (A.R →+* K) ≃ (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A.R)) where
  toFun f := Spec.map (CommRingCat.ofHom f)
  invFun f := (Spec.preimage f).hom
  left_inv f := by simp
  right_inv f := by simp

theorem Aff.realizable (A : Aff) (P : Polynomial ℤ)
    (h : ∀ (K : Type) [Field K] [Finite K], A.count K = P.eval (Nat.card K : ℤ)) :
    S_mo_377377.Realizable P := by
  let X := Spec (CommRingCat.of A.R)
  have heq : specZIsTerminal.from X = Spec.map (CommRingCat.ofHom (algebraMap ℤ A.R)) :=
    specZIsTerminal.hom_ext _ _
  refine ⟨X, inferInstance, ?_, inferInstance, ?_⟩
  · rw [heq, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr A.finiteType
  · intro K _ _
    have := A.pointsFinite K
    refine ⟨Finite.of_equiv _ (A.pointEquiv K), ?_⟩
    rw [← Nat.card_congr (A.pointEquiv K)]
    exact h K

theorem card_sigma_const {α : Type} {β : α → Type}
    [Finite α] [∀ x, Finite (β x)] {c : ℤ}
    (h : ∀ x, (Nat.card (β x) : ℤ) = c) :
    (Nat.card (Sigma β) : ℤ) = (Nat.card α : ℤ) * c := by
  classical
  let := Fintype.ofFinite α
  rw [Nat.card_sigma, Nat.cast_sum]
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

def avoidPoly {R : Type} [CommRing R] {m : ℕ} (a : Fin m → R) :
    MvPolynomial Unit R :=
  ∏ i, (MvPolynomial.X () - MvPolynomial.C (a i))

theorem avoidEval (K : Type) [Field K] {R : Type} [CommRing R]
    {m : ℕ} (a : Fin m → R) (f : R →+* K) (x : Unit → K) :
    MvPolynomial.eval₂Hom f x (avoidPoly a) ≠ 0 ↔ ∀ i, x () ≠ f (a i) := by
  classical
  simp [avoidPoly, Finset.prod_ne_zero_iff, sub_ne_zero]

def avoidPoints (K : Type) [Field K] {R : Type} [CommRing R]
    {m : ℕ} (a : Fin m → R) :
    (Localization.Away (avoidPoly a) →+* K) ≃
      Σ f : R →+* K, {x : K // ∀ i, x ≠ f (a i)} :=
  (mvPoints K (avoidPoly a)).trans <| Equiv.sigmaCongrRight fun f =>
    { toFun := fun x => ⟨x.val (), (avoidEval K a f x.val).mp x.property⟩
      invFun := fun x => ⟨fun _ => x.val, (avoidEval K a f _).mpr x.property⟩
      left_inv := fun _ => Subtype.ext (funext fun ⟨⟩ => rfl)
      right_inv := fun _ => rfl }

/-- The values of a code are distinct at every point over a finite field. -/
structure Code (N : ℕ) extends Aff where
  value : Fin N → R
  inj (K : Type) [Field K] [Finite K] (f : R →+* K) : Function.Injective (f ∘ value)

theorem finiteTypeInt {R : Type} [CommRing R] {a b : Algebra ℤ R}
    (h : @Algebra.FiniteType ℤ R _ _ a) : @Algebra.FiniteType ℤ R _ _ b :=
  Subsingleton.elim a b ▸ h

/-- Adjoin one coordinate avoiding the first m coded values. -/
def Code.step {N m : ℕ} (A : Code N) (hm : m ≤ N) : Code N where
  R := Localization.Away (avoidPoly (A.value ∘ Fin.castLE hm))
  comm := inferInstance
  finiteType := by
    have := A.toAff.finiteType
    exact finiteTypeInt (inferInstance : Algebra.FiniteType ℤ
      (Localization.Away (avoidPoly (A.value ∘ Fin.castLE hm))))
  pointsFinite K _ _ := by
    have := A.pointsFinite K
    exact Finite.of_equiv _ (avoidPoints K (A.value ∘ Fin.castLE hm)).symm
  value := fun i => algebraMap _ _ (MvPolynomial.C (A.value i))
  inj K _ _ f := A.inj K (f.comp ((algebraMap (MvPolynomial Unit A.R) _).comp MvPolynomial.C))

theorem Code.step_count {N m : ℕ} (A : Code N) (hm : m ≤ N)
    (K : Type) [Field K] [Finite K] :
    (A.step hm).toAff.count K = A.toAff.count K * ((Nat.card K : ℤ) - m) := by
  have := A.pointsFinite K
  unfold Aff.count
  change (Nat.card (Localization.Away (avoidPoly (A.value ∘ Fin.castLE hm)) →+* K) : ℤ) = _
  rw [Nat.card_congr (avoidPoints K (A.value ∘ Fin.castLE hm))]
  apply card_sigma_const
  intro f
  simpa only [Fintype.card_fin, Function.comp_apply] using
    (card_avoid K ((A.inj K f).comp (Fin.castLE_injective hm)))

def Code.steps {N : ℕ} (A : Code N) (l : List ℕ) (h : ∀ m ∈ l, m ≤ N) : Code N :=
  match l with
  | [] => A
  | m :: l => (A.step (h m (by simp))).steps l (fun k hk => h k (by simp [hk]))

theorem Code.steps_count {N : ℕ} (A : Code N) (l : List ℕ) (hl : ∀ m ∈ l, m ≤ N)
    (K : Type) [Field K] [Finite K] :
    (A.steps l hl).toAff.count K =
      A.toAff.count K * (l.map (fun m : ℕ => (Nat.card K : ℤ) - (m : ℤ))).prod := by
  induction l generalizing A with
  | nil => simp [steps]
  | cons m l ih => rw [steps, ih, step_count, List.map_cons, List.prod_cons, mul_assoc]

theorem factorial_nonzero (K : Type) [Field K] [Finite K] (n : ℕ) (f : ℤ →+* K) :
    f (n.factorial : ℤ) ≠ 0 ↔ ¬ ringChar K ≤ n := by
  rw [map_natCast, ne_eq, ringChar.spec, (CharP.prime_ringChar K).dvd_factorial]

/-- Invert the factorial to have distinct integer constants in large characteristic. -/
def largeCode (n : ℕ) : Code (n + 1) where
  R := Localization.Away (n.factorial : ℤ)
  comm := inferInstance
  finiteType := finiteTypeInt (inferInstance : Algebra.FiniteType ℤ (Localization.Away (n.factorial : ℤ)))
  pointsFinite K _ _ := Finite.of_equiv _ (awayPoints K (n.factorial : ℤ)).symm
  value i := i.val
  inj K _ _ f := by
    have h := (awayPoints K (n.factorial : ℤ) f).property
    have hp : n < ringChar K := lt_of_not_ge ((factorial_nonzero K n _).mp h)
    intro i j hij
    apply Fin.ext
    apply CharP.natCast_injOn_Iio K (ringChar K) (show i.val < ringChar K by omega)
      (show j.val < ringChar K by omega)
    simpa [Function.comp_apply, map_natCast] using hij

theorem largeCode_count (n : ℕ) (K : Type) [Field K] [Finite K] :
    (largeCode n).toAff.count K = if ringChar K ≤ n then 0 else 1 := by
  change (Nat.card (Localization.Away (n.factorial : ℤ) →+* K) : ℤ) = _
  rw [Nat.card_congr (awayPoints K (n.factorial : ℤ))]
  by_cases h : ringChar K ≤ n
  · have hempty : IsEmpty {f : ℤ →+* K // f (n.factorial : ℤ) ≠ 0} :=
      ⟨fun f => (factorial_nonzero K n f.val).mp f.property h⟩
    rw [if_pos h, Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]
  · have : Nonempty {f : ℤ →+* K // f (n.factorial : ℤ) ≠ 0} :=
      ⟨⟨Int.castRingHom K, (factorial_nonzero K n _).mpr h⟩⟩
    rw [Nat.card_unique]
    simp [h]

def linPoly (p k : ℕ) (c : Fin k → ZMod p) : MvPolynomial (Fin k) (ZMod p) :=
  ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i

def indepPoly (p k : ℕ) [Fact p.Prime] : MvPolynomial (Fin k) (ZMod p) := by
  classical
  exact ∏ c : Fin k → ZMod p, ∏ d : Fin k → ZMod p,
    if c = d then 1 else linPoly p k c - linPoly p k d

theorem indepPoly_eval (p k : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (f : ZMod p →+* K) (v : Fin k → K) :
    MvPolynomial.eval₂Hom f v (indepPoly p k) ≠ 0 ↔
      Function.Injective (fun c => MvPolynomial.eval₂Hom f v (linPoly p k c)) := by
  classical
  simp only [indepPoly, map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h c d heq
    by_contra hn
    exact h c d (by rw [if_neg hn, map_sub, sub_eq_zero]; exact heq)
  · intro h c d
    by_cases heq : c = d
    · simp [heq]
    · simpa [heq, sub_ne_zero] using (mt (@h c d) heq)

def coeffEquiv (p k : ℕ) [Fact p.Prime] : Fin (p ^ k) ≃ (Fin k → ZMod p) :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

theorem zmodFiniteType (p : ℕ) : Algebra.FiniteType ℤ (ZMod p) :=
  Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ZMod p)) ZMod.intCast_surjective

/-- In characteristic p, independent coordinates give p^k distinct linear combinations. -/
def primeCode (p k : ℕ) [Fact p.Prime] : Code (p ^ k) where
  R := Localization.Away (indepPoly p k)
  comm := inferInstance
  finiteType := by
    have := zmodFiniteType p
    exact finiteTypeInt (inferInstance : Algebra.FiniteType ℤ (Localization.Away (indepPoly p k)))
  pointsFinite K _ _ := Finite.of_equiv _ (mvPoints K (indepPoly p k)).symm
  value i := algebraMap _ _ (linPoly p k (coeffEquiv p k i))
  inj K _ _ g := by
    let f : MvPolynomial (Fin k) (ZMod p) →+* K := g.comp (algebraMap _ _)
    have hf : f (indepPoly p k) ≠ 0 := (awayPoints K (indepPoly p k) g).property
    have h : MvPolynomial.eval₂Hom (f.comp MvPolynomial.C) (f ∘ MvPolynomial.X) = f := by
      apply MvPolynomial.ringHom_ext <;> simp
    have hh := (indepPoly_eval p k K (f.comp MvPolynomial.C) (f ∘ MvPolynomial.X)).mp (by rwa [h])
    rw [h] at hh
    exact hh.comp (coeffEquiv p k).injective

theorem primeCode_other_count (p k : ℕ) [Fact p.Prime]
    (K : Type) [Field K] (hp : ringChar K ≠ p) :
    (primeCode p k).toAff.count K = 0 := by
  change (Nat.card (Localization.Away (indepPoly p k) →+* K) : ℤ) = 0
  rw [Nat.card_congr (mvPoints K (indepPoly p k))]
  have h : IsEmpty (Σ f : ZMod p →+* K,
      {x : Fin k → K // MvPolynomial.eval₂Hom f x (indepPoly p k) ≠ 0}) :=
    ⟨fun f => hp (ringChar.eq_iff.mpr ((f.1.charP_iff_charP p).mp inferInstance))⟩
  exact_mod_cast Nat.card_eq_zero.mpr (Or.inl h)

theorem indepPoly_eval_iff (p k : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (f : ZMod p →+* K) (v : Fin k → K) :
    letI : Algebra (ZMod p) K := f.toAlgebra
    MvPolynomial.eval₂Hom f v (indepPoly p k) ≠ 0 ↔ LinearIndependent (ZMod p) v := by
  let := f.toAlgebra
  rw [indepPoly_eval, linearIndependent_iff_injective_fintypeLinearCombination]
  have e : (fun c => MvPolynomial.eval₂Hom f v (linPoly p k c)) =
      ⇑(Fintype.linearCombination (ZMod p) v) := by
    funext c
    simp [linPoly, Fintype.linearCombination_apply, Algebra.smul_def]
    rfl
  rw [e]

theorem count_linearIndependent (p k : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Finite K] [Algebra (ZMod p) K] :
    (Nat.card {s : Fin k → K // LinearIndependent (ZMod p) s} : ℤ) =
      ∏ i ∈ Finset.range k, ((Nat.card K : ℤ) - (p ^ i : ℕ)) := by
  classical
  let := Fintype.ofFinite K
  let d := Module.finrank (ZMod p) K
  have hq : Nat.card K = p ^ d := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  rw [← Fin.prod_univ_eq_prod_range]
  by_cases hk : k ≤ d
  · rw [card_linearIndependent hk, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [ZMod.card, hq, Nat.cast_sub
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (i.isLt.le.trans hk))]
  · have : Module.Finite (ZMod p) K := Module.Finite.of_finite
    have hempty : IsEmpty {s : Fin k → K // LinearIndependent (ZMod p) s} :=
      ⟨fun s => hk (by simpa using s.property.fintype_card_le_finrank)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]
    symm
    refine Finset.prod_eq_zero (i := ⟨d, Nat.lt_of_not_ge hk⟩) (Finset.mem_univ _) ?_
    rw [hq, sub_self]

theorem primeCode_count (p k : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Finite K] [CharP K p] :
    (primeCode p k).toAff.count K =
      ∏ i ∈ Finset.range k, ((Nat.card K : ℤ) - (p ^ i : ℕ)) := by
  let f := ZMod.castHom (dvd_refl p) K
  have : Nonempty (ZMod p →+* K) := ⟨f⟩
  change (Nat.card (Localization.Away (indepPoly p k) →+* K) : ℤ) = _
  rw [Nat.card_congr (mvPoints K (indepPoly p k))]
  have h : ∀ g : ZMod p →+* K,
      (Nat.card {v : Fin k → K // MvPolynomial.eval₂Hom g v (indepPoly p k) ≠ 0} : ℤ) =
        ∏ i ∈ Finset.range k, ((Nat.card K : ℤ) - (p ^ i : ℕ)) := by
    intro g
    let := g.toAlgebra
    rw [Nat.card_congr (Equiv.subtypeEquivRight (indepPoly_eval_iff p k K g))]
    exact count_linearIndependent p k K
  rw [card_sigma_const h, Nat.card_unique, Nat.cast_one, one_mul]

theorem factorFst {R S K : Type} [CommRing R] [CommRing S] [Field K]
    (f : (R × S) →+* K) (h : f (1, 0) = 1) :
    ∃ g : R →+* K, g.comp (RingHom.fst R S) = f := by
  let g : R →+* K :=
    { toFun := fun r => f (r, 0)
      map_one' := h
      map_zero' := f.map_zero
      map_add' := fun a b => by simpa using f.map_add (a, 0) (b, 0)
      map_mul' := fun a b => by simpa using f.map_mul (a, 0) (b, 0) }
  have hs (s : S) : f (0, s) = 0 := by
    have hh := f.map_mul (1, 0) (0, s)
    have e : (1, 0) * (0, s) = (0 : R × S) := by ext <;> simp
    rw [e, map_zero, h, one_mul] at hh
    exact hh.symm
  refine ⟨g, RingHom.ext ?_⟩
  rintro ⟨r, s⟩
  change f (r, 0) = f (r, s)
  simpa [hs] using (f.map_add (r, 0) (0, s)).symm

def prodPoints (R S K : Type) [CommRing R] [CommRing S] [Field K] :
    ((R →+* K) ⊕ (S →+* K)) ≃ ((R × S) →+* K) := by
  let merge : ((R →+* K) ⊕ (S →+* K)) → ((R × S) →+* K) :=
    Sum.elim (fun f => f.comp (RingHom.fst R S)) (fun f => f.comp (RingHom.snd R S))
  apply Equiv.ofBijective merge
  constructor
  · rintro (f | f) (g | g) h
    · exact congrArg Sum.inl (RingHom.ext fun r => RingHom.congr_fun h (r, 0))
    · have he : f 1 = g 0 := RingHom.congr_fun h (1, 0)
      simp at he
    · have he : f 0 = g 1 := RingHom.congr_fun h (1, 0)
      simp at he
    · exact congrArg Sum.inr (RingHom.ext fun s => RingHom.congr_fun h (0, s))
  · intro f
    have h01 : f (1, 0) = 0 ∨ f (1, 0) = 1 := by
      apply eq_zero_or_one_of_sq_eq_self
      rw [← map_pow, pow_two]
      simp
    rcases h01 with h0 | h1
    · have h2 : f (0, 1) = 1 := by
        have h := f.map_add (1, 0) (0, 1)
        have he : (1, 0) + (0, 1) = (1 : R × S) := by ext <;> simp
        rwa [he, map_one, h0, zero_add, eq_comm] at h
      let t : S × R ≃+* R × S := RingEquiv.prodComm
      obtain ⟨g, hg⟩ := factorFst (f.comp t.toRingHom) h2
      exact ⟨Sum.inr g, RingHom.ext fun x => RingHom.congr_fun hg (x.2, x.1)⟩
    · obtain ⟨g, hg⟩ := factorFst f h1
      exact ⟨Sum.inl g, hg⟩

/-- The disjoint union corresponds to the product of coordinate rings. -/
def Aff.union (A B : Aff) : Aff where
  R := A.R × B.R
  comm := inferInstance
  finiteType := finiteTypeInt (inferInstance : Algebra.FiniteType ℤ (A.R × B.R))
  pointsFinite K _ _ := by
    have := A.pointsFinite K
    have := B.pointsFinite K
    exact Finite.of_equiv _ (prodPoints A.R B.R K)

theorem Aff.union_count (A B : Aff) (K : Type) [Field K] [Finite K] :
    (A.union B).count K = A.count K + B.count K := by
  have := A.pointsFinite K
  have := B.pointsFinite K
  change (Nat.card ((A.R × B.R) →+* K) : ℤ) = _
  rw [← Nat.card_congr (prodPoints A.R B.R K), Nat.card_sum, Nat.cast_add]
  rfl

def Aff.empty : Aff where
  R := ZMod 1
  comm := inferInstance
  finiteType := zmodFiniteType 1
  pointsFinite _ _ _ := inferInstance

theorem Aff.empty_count (K : Type) [Field K] : Aff.empty.count K = 0 := by
  change (Nat.card (ZMod 1 →+* K) : ℤ) = _
  have h : IsEmpty (ZMod 1 →+* K) :=
    ⟨fun f => zero_ne_one ((f.map_zero).symm.trans ((congrArg f (Subsingleton.elim 0 1)).trans f.map_one))⟩
  rw [Nat.card_eq_zero.mpr (Or.inl h), Nat.cast_zero]

def Aff.unions : List Aff → Aff
  | [] => Aff.empty
  | A :: l => A.union (Aff.unions l)

theorem Aff.unions_count (l : List Aff) (K : Type) [Field K] [Finite K] :
    (Aff.unions l).count K = (l.map (fun A => A.count K)).sum := by
  induction l with
  | nil => exact Aff.empty_count K
  | cons A l ih => rw [Aff.unions, Aff.union_count, ih, List.map_cons, List.sum_cons]

def primes (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime

@[simp] theorem mem_primes {p n : ℕ} : p ∈ primes n ↔ p ≤ n ∧ p.Prime := by
  simp [primes]

def block (n p : ℕ) : List ℕ :=
  (Finset.range (Nat.log p n + 1)).toList.map (fun i => p ^ i)

def sizes (n : ℕ) (s : Finset ℕ) : List ℕ := (n + 1) :: s.toList.flatMap (block n)

theorem sizes_le {n : ℕ} {s : Finset ℕ} (hs : s ⊆ primes n) :
    ∀ m ∈ sizes n s, m ≤ n + 1 := by
  intro m hm
  simp only [sizes, List.mem_cons] at hm
  rcases hm with rfl | hm
  · exact le_rfl
  · obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hm
    have hprime := (mem_primes.mp (hs (Finset.mem_toList.mp hp))).2
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have hi' : i ≤ Nat.log p n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_toList.mp hi))
    exact (Nat.pow_le_pow_right hprime.pos hi').trans (Nat.pow_log_le_add_one p n)

theorem prod_flatMap_map {ι β M : Type} [Monoid M] (l : List ι) (g : ι → List β) (f : β → M) :
    ((l.flatMap g).map f).prod = (l.map fun i => ((g i).map f).prod).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.flatMap_cons, List.prod_append, ih]

theorem sizes_product {M : Type} [CommMonoid M] (n : ℕ) (s : Finset ℕ) (f : ℕ → M) :
    ((sizes n s).map f).prod =
      f (n + 1) * ∏ p ∈ s, ∏ i ∈ Finset.range (Nat.log p n + 1), f (p ^ i) := by
  simp only [sizes, List.map_cons, List.prod_cons, prod_flatMap_map, Finset.prod_map_toList,
    block, List.map_map, Function.comp_apply]

def targetPoly (n : ℕ) : Polynomial ℤ :=
  ((sizes n (primes n)).map (fun m : ℕ => Polynomial.X - Polynomial.C (m : ℤ))).prod

theorem targetPoly_eval (n : ℕ) (q : ℤ) :
    (targetPoly n).eval q = ((sizes n (primes n)).map (fun m : ℕ => q - (m : ℤ))).prod := by
  simp [targetPoly, Polynomial.eval_list_prod, List.map_map, Function.comp_def]

theorem targetPoly_neg (n : ℕ) (hn : 0 < n) (h : ¬ IsPrimePow n) :
    (targetPoly n).eval (n : ℤ) < 0 := by
  rw [targetPoly_eval, sizes_product]
  apply mul_neg_of_neg_of_pos (show (n : ℤ) - ((n + 1 : ℕ) : ℤ) < 0 by omega)
  apply Finset.prod_pos
  intro p hp
  have hp' := mem_primes.mp hp
  apply Finset.prod_pos
  intro i hi
  apply sub_pos.mpr
  have hlt : p ^ i < n := by
    by_cases hzero : i = 0
    · simpa [hzero] using hp'.2.one_lt.trans_le hp'.1
    have hi' : i ≤ Nat.log p n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hle := (Nat.pow_le_pow_right hp'.2.pos hi').trans (Nat.pow_log_le_self p hn.ne')
    exact lt_of_le_of_ne hle (fun he => h (he ▸ hp'.2.isPrimePow.pow hzero))
  exact_mod_cast hlt

def largePiece (n : ℕ) : Aff :=
  ((largeCode n).steps (sizes n (primes n)) (sizes_le Finset.Subset.rfl)).toAff

def smallPiece (n p : ℕ) : Aff :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ((primeCode p (Nat.log p n + 1)).steps (sizes n ((primes n).erase p))
      (fun m hm => (sizes_le (Finset.erase_subset p (primes n)) m hm).trans
        (Nat.lt_pow_succ_log_self hp.one_lt n))).toAff
  else Aff.empty

theorem largePiece_count (n : ℕ) (K : Type) [Field K] [Finite K] :
    (largePiece n).count K =
      if ringChar K ≤ n then 0 else (targetPoly n).eval (Nat.card K : ℤ) := by
  rw [largePiece, Code.steps_count, largeCode_count, targetPoly_eval]
  split <;> simp

theorem smallPiece_other_count (n p : ℕ) (K : Type) [Field K] [Finite K]
    (h : ringChar K ≠ p) : (smallPiece n p).count K = 0 := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [smallPiece, dif_pos hp, Code.steps_count, primeCode_other_count p _ K h, zero_mul]
  · rw [smallPiece, dif_neg hp, Aff.empty_count]

theorem smallPiece_count (n p : ℕ) (K : Type) [Field K] [Finite K] [CharP K p]
    (hp : p ∈ primes n) :
    (smallPiece n p).count K = (targetPoly n).eval (Nat.card K : ℤ) := by
  have hprime := (mem_primes.mp hp).2
  have : Fact p.Prime := ⟨hprime⟩
  rw [smallPiece, dif_pos hprime, Code.steps_count, primeCode_count, targetPoly_eval,
    sizes_product, sizes_product]
  let f : ℕ → ℤ := fun q => ∏ i ∈ Finset.range (Nat.log q n + 1), ((Nat.card K : ℤ) - (q ^ i : ℕ))
  change f p * (((Nat.card K : ℤ) - ((n + 1 : ℕ) : ℤ)) * ∏ b ∈ (primes n).erase p, f b) =
    ((Nat.card K : ℤ) - ((n + 1 : ℕ) : ℤ)) * ∏ b ∈ primes n, f b
  rw [← Finset.mul_prod_erase (primes n) f hp, mul_left_comm]

/-- Over a finite field exactly one characteristic stratum can contribute points. -/
def model (n : ℕ) : Aff :=
  (largePiece n).union (Aff.unions ((primes n).toList.map (smallPiece n)))

theorem model_count (n : ℕ) (K : Type) [Field K] [Finite K] :
    (model n).count K = (targetPoly n).eval (Nat.card K : ℤ) := by
  rw [model, Aff.union_count, Aff.unions_count, List.map_map, Finset.sum_map_toList, largePiece_count]
  change (if ringChar K ≤ n then 0 else (targetPoly n).eval (Nat.card K : ℤ)) +
    (∑ p ∈ primes n, (smallPiece n p).count K) = _
  by_cases h : ringChar K ≤ n
  · have hm : ringChar K ∈ primes n := mem_primes.mpr ⟨h, CharP.prime_ringChar K⟩
    rw [if_pos h, zero_add, Finset.sum_eq_single_of_mem (ringChar K) hm]
    · exact smallPiece_count n (ringChar K) K hm
    · intro b _ hb
      exact smallPiece_other_count n b K (Ne.symm hb)
  · rw [if_neg h, Finset.sum_eq_zero, add_zero]
    intro p hp
    exact smallPiece_other_count n p K (fun e => h (e ▸ (mem_primes.mp hp).1))

end

end OMA.Mo377377

theorem OMA.solution : type_of% @OMA.S_mo_377377.main := by
  intro n hn h
  exact ⟨Mo377377.targetPoly n, (Mo377377.model n).realizable _ (Mo377377.model_count n),
    Mo377377.targetPoly_neg n hn h⟩
