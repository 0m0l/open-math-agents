import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3
-- Credit: @drdedge

/-!
# Local torsion comparison

Fix one place of the algebraic closure and one lift of arithmetic Frobenius
for both curves. For sufficiently large auxiliary primes the geometric
component groups contribute no torsion. Specialize inertia invariants to the
nonsingular points of the special fiber. Their torsion cardinality detects
the reduction type, and Frobenius detects the trace or the torus sign.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1

/-- Reduction on the identity component over the maximal unramified extension.
U is the subgroup specializing to that component. A positive m annihilates the
component group. The formal kernel is uniquely divisible away from p. -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) →
    (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x.val = y.val → y - x ^ (primesEquiv v).val ∈ Q) →
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    let X := (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let fixed := fun P : X => ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
      Affine.Point.map (W' := E.toAffine) τ.toAlgHom P = P
    ∃ (m : ℕ) (U : AddSubgroup X) (red : U →+ Y),
      0 < m ∧ Function.Surjective red ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ (primesEquiv v).val →
        Function.Bijective (fun P : red.ker => ℓ • P)) ∧
      (∀ P : U, fixed P.val) ∧ (∀ P : X, fixed P → m • P ∈ U) ∧
      (∀ P : U, ∃ P' : U, P'.val = Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val ∧
        red P' = Affine.Point.map (W' := D.toAffine)
          (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) (red P))

/-- Prime-to-characteristic geometric torsion on a smooth fiber. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k), D.IsElliptic →
    ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ Nat.card k →
    Nat.card (AddSubgroup.torsionBy (D.toAffine.baseChange (AlgebraicClosure k)).Point (ℓ : ℤ)) = ℓ ^ 2

/-- The Frobenius endomorphism equation on a smooth fiber. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k), D.IsElliptic →
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    ∀ P, F (F P) + (Nat.card k : ℤ) • P =
      ((Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point) • F P

/-- Singular special fibers. Nodal cubics give tori with arithmetic Frobenius
acting by q or -q. Cuspidal cubics have trivial prime-to-p torsion. -/
def H4 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := M.reduction R
    ¬ M.HasGoodReduction R →
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    if M.HasMultiplicativeReduction R then
      ∃ e : Y ≃+ Additive (AlgebraicClosure k)ˣ, ∀ P : Y,
        e (F P) = (if M.HasSplitMultiplicativeReduction R then (Nat.card k : ℤ)
          else -(Nat.card k : ℤ)) • e P
    else Nonempty (Y ≃+ AlgebraicClosure k)


/-- Lift arithmetic Frobenius through the profinite decomposition group. -/
lemma liftPlace (L : Type) [Field L] [CharZero L] [Algebra ℚ L] [IsGalois ℚ L]
    (p : ℕ) (hp : p.Prime) :
    ∃ (Q : Ideal (integralClosure ℤ L)) (σ : L ≃ₐ[ℚ] L),
    Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
    ∀ x y : integralClosure ℤ L, σ x.val = y.val → y - x^p ∈ Q := by
  let B := integralClosure ℤ L
  let G := L ≃ₐ[ℚ] L
  let P := Ideal.span {(p : ℤ)}
  let hP : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp hp).irreducible
  have hinj : Function.Injective (algebraMap ℤ B) := RingHom.injective_int _
  obtain ⟨Q, _, hQ, hcom⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B)
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  let hOver : Q.LiesOver P := ⟨hcom.symm⟩
  let hmax : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  let tB : TopologicalSpace B := ⊥
  let dB : DiscreteTopology B := ⟨rfl⟩
  let cs : ContinuousSMul G B := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro x
    have eq : (MulAction.stabilizer G x : Set G) =
        (MulAction.stabilizer G x.val : Set G) := by
      ext g
      exact ⟨fun h => congrArg Subtype.val (show g • x = x from h), fun h => Subtype.ext h⟩
    rw [eq]
    exact stabilizer_isOpen_of_isIntegral (K := ℚ) x.val
  let inv : Algebra.IsInvariant ℤ B G := by
    refine ⟨fun x hx => ?_⟩
    have fix : x.val ∈ (⊥ : IntermediateField ℚ L) :=
      (InfiniteGalois.mem_bot_iff_fixed x.val).mpr (fun g => congrArg Subtype.val (hx g))
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp fix
    have hi : IsIntegral ℤ x.val := x.property
    rw [← ha, isIntegral_algebraMap_iff (algebraMap ℚ L).injective] at hi
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    exact ⟨n, Subtype.ext (by simpa using ha)⟩
  let eqv : ℤ ⧸ P ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  let fact : Fact p.Prime := ⟨hp⟩
  let fp : Fintype (ℤ ⧸ P) := Fintype.ofEquiv (ZMod p) eqv.symm.toEquiv
  have size : Fintype.card (ℤ ⧸ P) = p := (Fintype.card_congr eqv.toEquiv).trans (ZMod.card p)
  let fP := Ideal.Quotient.field P
  let fQ := Ideal.Quotient.field Q
  let fr := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ P) (B ⧸ Q)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q fr
  refine ⟨Q, g.val, hQ, hOver, ?_⟩
  intro x y hxy
  have hy : g • x = y := Subtype.ext hxy
  have ht := Ideal.Quotient.stabilizerHom_apply Q P G g x
  rw [hg, hy] at ht
  change (Ideal.Quotient.mk Q x) ^ Fintype.card (ℤ ⧸ P) = _ at ht
  rw [size] at ht
  exact (Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_sub, map_pow, ht, sub_self])

lemma closureGal (k : Type) [Field k] [CharZero k] : IsGalois k (AlgebraicClosure k) :=
  IsGalois.mk

lemma ratGal : IsGalois ℚ (AlgebraicClosure ℚ) := by
  convert closureGal ℚ using 1
  exact Subsingleton.elim _ _

/-- A multiple in the identity component suffices on torsion once ℓ exceeds
a positive annihilator of the component group. -/
lemma inComponent {X : Type} [AddCommGroup X] (U : AddSubgroup X) {m ℓ : ℕ}
    (hm : 0 < m) (hlt : m < ℓ) (hl : ℓ.Prime) (x : X)
    (ht : ℓ • x = 0) (hx : m • x ∈ U) : x ∈ U := by
  have cop := hl.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr hlt) (Nat.le_of_dvd hm h))
  have bez := Nat.gcd_eq_gcd_ab ℓ m
  rw [cop, Nat.cast_one, mul_comm (ℓ : ℤ), mul_comm (m : ℤ)] at bez
  have eq := congrArg (fun a : ℤ => a • x) bez
  simp only [one_smul, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, ht, smul_zero, zero_add] at eq
  exact eq.symm ▸ U.zsmul_mem hx (Nat.gcdB ℓ m)

/-- A surjection with uniquely ℓ-divisible kernel has a unique torsion lift. -/
lemma liftTorsion {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (red : X →+ Y) (onto : Function.Surjective red) (ℓ : ℕ)
    (div : Function.Bijective (fun P : red.ker => ℓ • P)) :
    ∃ s : AddSubgroup.torsionBy Y (ℓ : ℤ) →+ X,
      (∀ P, red (s P) = P.val) ∧ (∀ P, ℓ • s P = 0) ∧
      (∀ x y : X, ℓ • x = 0 → ℓ • y = 0 → red x = red y → x = y) := by
  have unique (x y : X) (hx : ℓ • x = 0) (hy : ℓ • y = 0) (he : red x = red y) : x = y := by
    let z : red.ker := ⟨x-y, by rw [AddMonoidHom.mem_ker, map_sub, he, sub_self]⟩
    have hz : ℓ • z = ℓ • (0 : red.ker) := by
      apply Subtype.ext
      change ℓ • (x-y) = ℓ • (0 : X)
      rw [smul_sub, hx, hy, sub_zero, smul_zero]
    exact sub_eq_zero.mp (congrArg Subtype.val (div.1 hz))
  have lift (P : AddSubgroup.torsionBy Y (ℓ : ℤ)) : ∃ x, red x = P.val ∧ ℓ • x = 0 := by
    obtain ⟨x, hx⟩ := onto P.val
    let z : red.ker := ⟨ℓ • x, by
      rw [AddMonoidHom.mem_ker, map_nsmul, hx]
      exact AddSubgroup.torsionBy.nsmul_iff.mp P.property⟩
    obtain ⟨y, hy⟩ := div.2 z
    have hy' : ℓ • y.val = ℓ • x := congrArg Subtype.val hy
    exact ⟨x-y.val, by rw [map_sub, hx, AddMonoidHom.mem_ker.mp y.property, sub_zero],
      by rw [smul_sub, hy', sub_self]⟩
  choose s hs ht using lift
  exact ⟨{ toFun := s
           map_zero' := unique _ _ (ht _) (smul_zero _) (by rw [hs, map_zero]; rfl)
           map_add' := fun x y => unique _ _ (ht _) (by rw [smul_add, ht, ht, add_zero])
             (by rw [hs, map_add, hs, hs]; rfl) }, hs, ht, unique⟩

lemma torsionAction {Y : Type} [AddCommGroup Y] (u : Y →+ Y)
    (hu : Function.Bijective u) (ℓ : ℕ) :
    ∃ F : AddSubgroup.torsionBy Y (ℓ : ℤ) ≃+ AddSubgroup.torsionBy Y (ℓ : ℤ),
      ∀ P, (F P).val = u P.val := by
  let T := AddSubgroup.torsionBy Y (ℓ : ℤ)
  let m := (u.comp T.subtype).codRestrict T (fun P =>
    AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change ℓ • u P.val = 0
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero]))
  have hm : Function.Bijective m := by
    refine ⟨fun _ _ h => Subtype.ext (hu.1 (congrArg Subtype.val h)), ?_⟩
    intro Q
    obtain ⟨x, hx⟩ := hu.2 Q.val
    have ht : x ∈ T := AddSubgroup.torsionBy.nsmul_iff.mpr (hu.1 (by
      rw [map_nsmul, hx, map_zero]; exact AddSubgroup.torsionBy.nsmul_iff.mp Q.property))
    exact ⟨⟨x, ht⟩, Subtype.ext hx⟩
  exact ⟨AddEquiv.ofBijective m hm, fun _ => rfl⟩

lemma frobBij (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k) :
    Function.Bijective (Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))) := by
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  refine ⟨Affine.Point.map_injective _, fun P => ⟨Affine.Point.map f.symm.toAlgHom P, ?_⟩⟩
  rw [Affine.Point.map_map]
  have he : (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).comp f.symm.toAlgHom =
      AlgHom.id k (AlgebraicClosure k) := by
    ext x
    exact f.apply_symm_apply x
  rw [he]
  cases P <;> rfl

/-- Pass from a reduction map with finite component exponent and prime-to-p
divisible formal kernel to the required equivariant identification. -/
lemma inertiaTorsion {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (U : AddSubgroup X) (red : U →+ Y) (u : X →+ X) (w : Y →+ Y)
    (fixed : X → Prop) {m ℓ : ℕ} (hm : 0 < m) (hlt : m < ℓ) (hl : ℓ.Prime)
    (onto : Function.Surjective red) (div : Function.Bijective (fun P : red.ker => ℓ • P))
    (inside : ∀ P : U, fixed P.val) (bound : ∀ x, fixed x → m • x ∈ U)
    (act : ∀ P : U, ∃ Q : U, Q.val = u P.val ∧ red Q = w (red P))
    (hw : Function.Bijective w) :
    let T := AddSubgroup.torsionBy Y (ℓ : ℤ)
    ∃ (F : T ≃+ T) (j : T →+ AddSubgroup.torsionBy X (ℓ : ℤ)),
      Function.Injective j ∧ (∀ P, (∃ t, j t = P) ↔ fixed P.val) ∧
      (∀ P, (F P).val = w P.val) ∧ (∀ P, (j (F P)).val = u (j P).val) := by
  obtain ⟨s, hs, ht, unique⟩ := liftTorsion red onto ℓ div
  obtain ⟨F, hF⟩ := torsionAction w hw ℓ
  let j := (U.subtype.comp s).codRestrict (AddSubgroup.torsionBy X (ℓ : ℤ))
    (fun P => AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Subtype.val (ht P)))
  refine ⟨F, j, ?_, ?_, hF, ?_⟩
  · intro P Q h
    have he : s P = s Q := Subtype.ext (congrArg (fun z : AddSubgroup.torsionBy X (ℓ : ℤ) => z.val) h)
    exact Subtype.ext ((hs P).symm.trans ((congrArg red he).trans (hs Q)))
  · intro P
    constructor
    · rintro ⟨t, rfl⟩
      exact inside (s t)
    · intro h
      have htP := AddSubgroup.torsionBy.nsmul_iff.mp P.property
      let x : U := ⟨P.val, inComponent U hm hlt hl _ htP (bound _ h)⟩
      have hx : ℓ • x = 0 := Subtype.ext htP
      let t : AddSubgroup.torsionBy Y (ℓ : ℤ) := ⟨red x,
        AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← map_nsmul, hx, map_zero])⟩
      exact ⟨t, Subtype.ext (congrArg (fun z : U => z.val) (unique (s t) x (ht t) hx (hs t)))⟩
  · intro P
    obtain ⟨Q, hQ, hr⟩ := act (s P)
    have htQ : ℓ • Q = 0 := by
      apply Subtype.ext
      change ℓ • Q.val = (0 : X)
      rw [hQ, ← map_nsmul, show ℓ • (s P).val = 0 from congrArg Subtype.val (ht P), map_zero]
    have eq := unique (s (F P)) Q (ht _) htQ (by rw [hs, hF, hr, hs])
    exact (congrArg Subtype.val eq).trans hQ

set_option maxHeartbeats 800000 in
lemma specialize (spec : H1) :
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) →
    (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x.val = y.val → y - x ^ (primesEquiv v).val ∈ Q) →
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ b : ℕ,
    ∀ ℓ : ℕ, b < ℓ → ℓ.Prime → ℓ ≠ (primesEquiv v).val →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := (((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R)
    let T := AddSubgroup.torsionBy (D.toAffine.baseChange (AlgebraicClosure k)).Point (ℓ : ℤ)
    ∃ (F : T ≃+ T) (j : T →+ AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point (ℓ : ℤ)),
      Function.Injective j ∧
      (∀ P, (∃ t, j t = P) ↔
        ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
          Affine.Point.map (W' := E.toAffine) τ.toAlgHom P.val = P.val) ∧
      (∀ P : ↥T, (F P).val = Affine.Point.map (W' := D.toAffine)
        (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) P.val) ∧
      (∀ P, (j (F P)).val = Affine.Point.map (W' := E.toAffine) σ.toAlgHom (j P).val) := by
  intro v inst Q σ hQ hOver hσ E hE
  obtain ⟨m, U, red, hm, onto, div, inside, bound, act⟩ := spec v Q σ hQ hOver hσ E hE
  refine ⟨m, ?_⟩
  intro ℓ hlt hl hn R k D T
  exact inertiaTorsion U red _ _ _ hm hlt hl onto (div ℓ hl hn) inside bound act (frobBij k D)

/-- The parent states equivariance as preservation of the graph. The graph is
total on torsion since the action is additive. Hence it is also reflected. -/
lemma reflectGraph {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {ℓ : ℕ}
    (u : X →+ X) (w : Y →+ Y)
    (φ : AddSubgroup.torsionBy X (ℓ : ℤ) ≃+ AddSubgroup.torsionBy Y (ℓ : ℤ))
    (h : ∀ P Q, u P.val = Q.val → w (φ P).val = (φ Q).val)
    (P Q : AddSubgroup.torsionBy X (ℓ : ℤ)) :
    u P.val = Q.val ↔ w (φ P).val = (φ Q).val := by
  refine ⟨h P Q, fun hw => ?_⟩
  have ht := AddSubgroup.torsionBy.nsmul_iff.mp P.property
  let Z : AddSubgroup.torsionBy X (ℓ : ℤ) := ⟨u P.val,
    AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← map_nsmul, ht, map_zero])⟩
  have eq : Z = Q := φ.injective (Subtype.ext ((h P Z rfl).symm.trans hw))
  exact congrArg Subtype.val eq

/-- Transport a Galois equivalence through the two specialization embeddings. -/
lemma transport {S T X Y : Type} [AddCommGroup S] [AddCommGroup T]
    [AddCommGroup X] [AddCommGroup Y] (F : S ≃+ S) (G : T ≃+ T)
    (j : S →+ X) (k : T →+ Y) (hj : Function.Injective j) (hk : Function.Injective k)
    (φ : X ≃+ Y) (hr : ∀ P, (∃ t, j t = P) ↔ ∃ t, k t = φ P)
    (hc : ∀ x y, k y = φ (j x) → k (G y) = φ (j (F x))) :
    ∃ e : S ≃+ T, ∀ x, e (F x) = G (e x) := by
  choose f hf using fun x => (hr (j x)).mp ⟨x, rfl⟩
  let m : S →+ T := {
    toFun := f
    map_zero' := hk (by rw [hf, map_zero, map_zero, map_zero])
    map_add' := fun x y => hk (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  have hm : Function.Bijective m := by
    constructor
    · intro x y h
      exact hj (φ.injective ((hf x).symm.trans ((congrArg k h).trans (hf y))))
    · intro y
      obtain ⟨x, hx⟩ := (hr (φ.symm (k y))).mpr ⟨y, by simp⟩
      exact ⟨x, hk ((hf x).trans (by rw [hx, φ.apply_symm_apply]))⟩
  exact ⟨AddEquiv.ofBijective m hm, fun x => hk ((hf (F x)).trans (hc x (f x) (hf x)).symm)⟩

lemma detect {T : Type} [AddCommGroup T] {ℓ : ℕ} (hp : ℓ.Prime)
    (ht : ∀ P : T, ℓ • P = 0) (hn : Nat.card T ≠ 1)
    {a b : ℤ} (h : ∀ P : T, a • P = b • P) : (ℓ : ℤ) ∣ a - b := by
  have hnt : Nontrivial T := not_subsingleton_iff_nontrivial.mp
    (fun hs => hn (Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩))
  obtain ⟨P, hP⟩ := exists_ne (0 : T)
  let fact : Fact ℓ.Prime := ⟨hp⟩
  rw [← addOrderOf_eq_prime (ht P) hP, addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, h, sub_self]

/-- The good fiber has rank two. On a torus Frobenius acts by ±p, so the
scalar must be divided by p modulo ℓ. The additive case contributes zero. -/
lemma compareData {S T : Type} [AddCommGroup S] [AddCommGroup T]
    (F : S ≃+ S) (G : T ≃+ T) (e : S ≃+ T) (he : ∀ x, e (F x) = G (e x))
    {p ℓ : ℕ} (hl : ℓ.Prime) (hn : ¬ ℓ ∣ p) (ht : ∀ x : T, ℓ • x = 0)
    (a b c d : ℤ)
    (h : b = a*a - (if Nat.card S = ℓ^2 then (p : ℤ) else 0) ∧
      (if Nat.card S = ℓ^2 then ∀ x, F (F x) + (p : ℤ) • x = a • F x
       else if Nat.card S = ℓ then ∀ x, F x = (a * p) • x else a = 0))
    (h' : d = c*c - (if Nat.card T = ℓ^2 then (p : ℤ) else 0) ∧
      (if Nat.card T = ℓ^2 then ∀ x, G (G x) + (p : ℤ) • x = c • G x
       else if Nat.card T = ℓ then ∀ x, G x = (c * p) • x else c = 0)) :
    (ℓ : ℤ) ∣ a - c ∧ (ℓ : ℤ) ∣ b - d := by
  rw [Nat.card_congr e.toEquiv] at h
  obtain ⟨hb, ha⟩ := h
  obtain ⟨hd, hc⟩ := h'
  have hdiv : (ℓ : ℤ) ∣ a - c := by
    by_cases g : Nat.card T = ℓ^2
    · rw [if_pos g] at ha hc
      apply detect hl ht (by rw [g]; nlinarith [hl.one_lt])
      intro y
      obtain ⟨x, rfl⟩ := (G.surjective.comp e.surjective) y
      have eq := congrArg e (ha x)
      rw [map_add, map_zsmul, map_zsmul, he, he, hc] at eq
      exact eq.symm
    rw [if_neg g] at ha hc
    by_cases m : Nat.card T = ℓ
    · rw [if_pos m] at ha hc
      have mul : (ℓ : ℤ) ∣ a*p - c*p := by
        apply detect hl ht (by rw [m]; exact hl.ne_one)
        intro y
        obtain ⟨x, rfl⟩ := e.surjective y
        rw [← map_zsmul, ← ha, he, hc]
      rw [← sub_mul] at mul
      exact ((Nat.prime_iff_prime_int.mp hl).dvd_or_dvd mul).resolve_right
        (by exact_mod_cast hn)
    rw [if_neg m] at ha hc
    simp [ha, hc]
  exact ⟨hdiv, by rw [hb, hd, show a*a - _ - (c*c - _) = (a-c)*(a+c) by ring]
                  exact dvd_mul_of_dvd_left hdiv _⟩

open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2

open Polynomial in
lemma readFactor (v : HeightOneSpectrum (𝓞 ℚ)) (E : WeierstrassCurve ℚ)
    (a d : ℤ)
    (h : (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 - C a * X + C d * X ^ 2) :
    let p := (primesEquiv v).val
    E.LFunction p = a ∧ E.LFunction (p^2) = a*a - d := by
  let R := v.adicCompletionIntegers ℚ
  let W := E.baseChange (v.adicCompletion ℚ)
  have hc : (W.localPolynomial R : PowerSeries ℤ).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hi : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 hc
  change W.localPolynomial R = _ at h
  rw [h] at hi
  obtain ⟨h1, hr⟩ := inverseRec a d (W.localPowerSeries R)
    (by simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hi)
    (localPowerSeries_constantCoeff W)
  have h0 : PowerSeries.coeff 0 (W.localPowerSeries R) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, localPowerSeries_constantCoeff]
  have hfirst := localCoeff E v 1
  rw [pow_one] at hfirst
  exact ⟨hfirst.trans h1, (localCoeff E v 2).trans
    (by simpa only [h1, h0, mul_one] using hr 0)⟩

/-- Prime-to-characteristic torsion on a geometric torus is the group of
roots of unity. On the additive group multiplication by ℓ is injective. -/
lemma torusCount {Y K : Type} [AddCommGroup Y] [Field K] [IsAlgClosed K]
    (e : Y ≃+ Additive Kˣ) (ℓ : ℕ) [NeZero (ℓ : K)] :
    Nat.card (AddSubgroup.torsionBy Y (ℓ : ℤ)) = ℓ := by
  let nz : NeZero ℓ := .of_neZero_natCast K
  let f : Y ≃ Kˣ := e.toEquiv.trans Additive.toMul
  have equiv : ∀ x, x ∈ AddSubgroup.torsionBy Y (ℓ : ℤ) ↔ f x ∈ rootsOfUnity ℓ K := by
    intro x
    rw [AddSubgroup.torsionBy.nsmul_iff, mem_rootsOfUnity]
    change ℓ • x = 0 ↔ (e x).toMul ^ ℓ = 1
    change ℓ • x = 0 ↔ ℓ • e x = 0
    rw [← map_nsmul]
    exact ⟨fun h => by rw [h, map_zero], fun h => e.injective (h.trans (map_zero e).symm)⟩
  exact (Nat.card_congr (f.subtypeEquiv equiv)).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity K ℓ)

lemma cuspCount {Y K : Type} [AddCommGroup Y] [Field K]
    (e : Y ≃+ K) (ℓ : ℕ) [NeZero (ℓ : K)] :
    Nat.card (AddSubgroup.torsionBy Y (ℓ : ℤ)) = 1 := by
  have zero (P : AddSubgroup.torsionBy Y (ℓ : ℤ)) : P.val = 0 := by
    have h := congrArg e (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
    rw [map_nsmul, map_zero, nsmul_eq_mul] at h
    exact e.injective (by rw [map_zero]; exact (mul_eq_zero.mp h).resolve_left (NeZero.ne _))
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun P Q => Subtype.ext ((zero P).trans (zero Q).symm)⟩, inferInstance⟩

set_option maxHeartbeats 600000 in
lemma singularData (singular : H4) :
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := M.reduction R
    ¬ M.HasGoodReduction R →
    ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ Nat.card k →
    let T := AddSubgroup.torsionBy (D.toAffine.baseChange (AlgebraicClosure k)).Point (ℓ : ℤ)
    ∀ F : T ≃+ T, (∀ P : ↥T, (F P).val = Affine.Point.map (W' := D.toAffine)
        (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) P.val) →
    if M.HasMultiplicativeReduction R then
      Nat.card T = ℓ ∧ ∀ P : ↥T,
        F P = (if M.HasSplitMultiplicativeReduction R then (Nat.card k : ℤ)
          else -(Nat.card k : ℤ)) • P
    else Nat.card T = 1 := by
  intro v inst M hM R k D hg ℓ hl hn T F hF
  have hp : (Nat.card k).Prime := by
    rw [residueSize]
    exact (primesEquiv v).property
  have cp : CharP k (Nat.card k) :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero])
  have nz : NeZero (ℓ : k) := ⟨fun h => hn (by
    have he := (Nat.prime_dvd_prime_iff_eq hp hl).mp ((CharP.cast_eq_zero_iff k _ ℓ).mp h)
    exact he.symm.dvd)⟩
  have nz' : NeZero (ℓ : AlgebraicClosure k) :=
    nz.of_injective (algebraMap k (AlgebraicClosure k)).injective
  have hs := singular v M hg
  by_cases hm : M.HasMultiplicativeReduction R
  · rw [if_pos hm] at hs ⊢
    obtain ⟨e, he⟩ := hs
    refine ⟨torusCount e ℓ, fun P => ?_⟩
    apply Subtype.ext
    apply e.injective
    change e (F P).val = e ((if M.HasSplitMultiplicativeReduction R then (Nat.card k : ℤ)
      else -(Nat.card k : ℤ)) • P.val)
    rw [hF, he, map_zsmul]
  · rw [if_neg hm] at hs ⊢
    exact cuspCount hs.some ℓ

set_option maxHeartbeats 800000 in
/-- Compute both Euler coefficients using only the geometry of one fiber. -/
lemma fiberData (rank : H2) (smooth : H3) (singular : H4)
    (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (E : WeierstrassCurve ℚ) (ℓ : ℕ) (hl : ℓ.Prime) (hn : ¬ ℓ ∣ (primesEquiv v).val) :
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    let T := AddSubgroup.torsionBy (D.toAffine.baseChange (AlgebraicClosure k)).Point (ℓ : ℤ)
    let p := (primesEquiv v).val
    let a := E.LFunction p
    ∀ F : T ≃+ T, (∀ P : ↥T, (F P).val = Affine.Point.map (W' := D.toAffine)
        (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) P.val) →
    E.LFunction (p^2) = a*a - (if Nat.card T = ℓ^2 then (p : ℤ) else 0) ∧
      (if Nat.card T = ℓ^2 then ∀ x, F (F x) + (p : ℤ) • x = a • F x
       else if Nat.card T = ℓ then ∀ x, F x = (a * p) • x else a = 0) := by
  intro R k D T p a F hF
  let M := (E.baseChange (v.adicCompletion ℚ)).minimal R
  have hq : Nat.card k = p := residueSize v
  have hne : ¬ ℓ ∣ Nat.card k := hq.symm ▸ hn
  have hsq : ℓ ≠ ℓ^2 := by nlinarith [hl.one_lt]
  by_cases hg : M.HasGoodReduction R
  · have hd : D.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    have size := rank k D hd ℓ hl hne
    have eq (x : T) : F (F x) + (Nat.card k : ℤ) • x =
        ((Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point) • F x := by
      apply Subtype.ext
      change (F (F x)).val + (Nat.card k : ℤ) • x.val =
        ((Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point) • (F x).val
      rw [hF, hF]
      exact smooth k D hd x.val
    let t := (Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point
    have factor := readFactor v E t (Nat.card k) (by
      unfold localPolynomial
      exact if_pos hg)
    have ha : a = t := factor.1
    rw [if_pos size, if_pos size, ha]
    exact ⟨factor.2.trans (by rw [hq]), fun x => by rw [← hq]; exact eq x⟩
  have hs := singularData singular v M hg ℓ hl hne F hF
  by_cases hm : M.HasMultiplicativeReduction R
  · rw [if_pos hm] at hs
    obtain ⟨size, eq⟩ := hs
    rw [if_neg (size.trans_ne hsq), if_neg (size.trans_ne hsq), if_pos size]
    by_cases hsp : M.HasSplitMultiplicativeReduction R
    · have factor := readFactor v E 1 0 (by
        unfold localPolynomial
        rw [if_neg hg, if_pos hsp]
        simp)
      have ha : a = 1 := factor.1
      rw [ha]
      refine ⟨factor.2, fun x => ?_⟩
      rw [eq, if_pos hsp, hq, one_mul]
    · have factor := readFactor v E (-1) 0 (by
        unfold localPolynomial
        rw [if_neg hg, if_neg hsp, if_pos hm]
        simp)
      have ha : a = -1 := factor.1
      rw [ha]
      refine ⟨factor.2, fun x => ?_⟩
      rw [eq, if_neg hsp, hq, neg_one_mul]
  · rw [if_neg hm] at hs
    have hsp : ¬ M.HasSplitMultiplicativeReduction R := fun h => hm h.toHasMultiplicativeReduction
    have factor := readFactor v E 0 0 (by
      unfold localPolynomial
      rw [if_neg hg, if_neg hsp, if_neg hm]
      simp)
    have ha : a = 0 := factor.1
    have ns : Nat.card T ≠ ℓ ^ 2 := by rw [hs]; nlinarith [hl.one_lt]
    have nl : Nat.card T ≠ ℓ := by rw [hs]; exact hl.ne_one.symm
    rw [if_neg ns, if_neg ns, if_neg nl, ha]
    exact ⟨factor.2, rfl⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro spec rank smooth singular E A hE hA p hp
  let v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p, hp⟩
  have hv : (primesEquiv v).val = p :=
    congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let hk : Finite k := Nat.finite_of_card_ne_zero (by rw [residueSize, hv]; exact hp.ne_zero)
  let inst : Fintype k := Fintype.ofFinite k
  let gal := ratGal
  obtain ⟨r, σ, hQ, hOver, hσ⟩ := liftPlace (AlgebraicClosure ℚ) (primesEquiv v).val
    (primesEquiv v).property
  obtain ⟨b, hb⟩ := specialize spec v r σ hQ hOver hσ E hE
  obtain ⟨c, hc⟩ := specialize spec v r σ hQ hOver hσ A hA
  refine ⟨max b c, ?_⟩
  rintro ℓ hℓ hl hne ⟨φ, hφ⟩
  have ne : ℓ ≠ (primesEquiv v).val := by rwa [hv]
  have hn : ¬ ℓ ∣ (primesEquiv v).val :=
    fun h => ne ((Nat.prime_dvd_prime_iff_eq hl (primesEquiv v).property).mp h)
  obtain ⟨F, j, hj, jr, hf, jf⟩ := hb ℓ (lt_of_le_of_lt (le_max_left _ _) hℓ) hl ne
  obtain ⟨G, l, hl', lr, hg, lg⟩ := hc ℓ (lt_of_le_of_lt (le_max_right _ _) hℓ) hl ne
  obtain ⟨e, he⟩ := transport F G j l hj hl' φ (by
    intro P
    rw [jr, lr]
    exact forall_congr' fun τ => forall_congr' fun _ =>
      reflectGraph (Affine.Point.map (W' := E.toAffine) τ.toAlgHom)
        (Affine.Point.map (W' := A.toAffine) τ.toAlgHom) φ (hφ τ) P P)
    (by
      intro x y hy
      apply Subtype.ext
      rw [lg, hy]
      exact hφ σ _ _ (jf x).symm)
  rw [← hv]
  exact compareData F G e he hl hn (fun x => AddSubgroup.torsionBy.nsmul x)
    _ _ _ _ (fiberData rank smooth singular v E ℓ hl hn F hf)
    (fiberData rank smooth singular v A ℓ hl hn G hg)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1
