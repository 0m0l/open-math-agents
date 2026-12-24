import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H2.R2 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @drdedge

/-!
# Comparison of residual representations

Compare traces on Frobenius lifts, then everywhere by continuity.
A common good prime has a nonsquare discriminant. At unbounded
residual primes it has no eigenline. The span argument also covers the
case when the image algebra has no nonzero singular element.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2

open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum Matrix
open scoped Classical

/-- Arithmetic Frobenius lifts over rational primes avoiding a finite set
meet every nonempty Krull open. The choice of the place upstairs varies. -/
def H1 : Prop :=
  ∀ B : ℕ, 0 < B → ∀ U : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), IsOpen U → U.Nonempty →
    ∃ (v : HeightOneSpectrum (𝓞 ℚ))
      (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)),
      ¬ (primesEquiv v).val ∣ B ∧ Q.IsPrime ∧
      Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) ∧
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x.val = y.val → y - x ^ (primesEquiv v).val ∈ Q) ∧ σ ∈ U

/-- The residual representation of a single curve with its good-prime trace
and determinant. One finite exceptional set works for all auxiliary primes. -/
def H2 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ N : ℕ, 0 < N ∧
    ∀ ℓ : ℕ, ℓ.Prime →
    let T := AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point (ℓ:ℤ)
    ∃ (e : T ≃+ (Fin 2 → ZMod ℓ)) (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Matrix (Fin 2) (Fin 2) (ZMod ℓ)),
      Continuous ρ ∧ (∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (P Q : T),
        Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val = Q.val →
        (ρ σ) *ᵥ e P = e Q) ∧
      ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)),
        ¬ (primesEquiv v).val ∣ N → ℓ ≠ (primesEquiv v).val → Q.IsPrime →
        Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) →
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x.val = y.val → y - x ^ (primesEquiv v).val ∈ Q) →
        (ρ σ).trace = E.LFunction (primesEquiv v).val ∧ (ρ σ).det = (primesEquiv v).val

/- # Comparing finite-field representations by traces -/
namespace TraceComparison
open Matrix
open scoped Classical
variable {k : Type} [Field k] [Finite k] {G : Type} [Group G]

omit [Finite k] in
lemma separate (ρ : G →* (Matrix (Fin 2) (Fin 2) k)) (full : Submodule.span k (Set.range ρ) = ⊤)
    {M N : (Matrix (Fin 2) (Fin 2) k)} (eq : ∀ g, (ρ g * M).trace = (ρ g * N).trace) : M = N := by
  have all (A : (Matrix (Fin 2) (Fin 2) k)) : (A*M).trace = (A*N).trace := by
    have ha : A ∈ Submodule.span k (Set.range ρ) := by rw [full]; trivial
    induction ha using Submodule.span_induction with
    | mem x h => obtain ⟨g,rfl⟩ := h; exact eq g
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul,add_mul,trace_add,trace_add,hx,hy]
    | smul a x _ hx => rw [smul_mul_assoc,smul_mul_assoc,trace_smul,trace_smul,hx]
  ext i j
  simpa [trace_single_mul] using all (Matrix.single j i 1)

lemma regular (ρ τ : G →* (Matrix (Fin 2) (Fin 2) k)) (full : Submodule.span k (Set.range ρ) = ⊤)
    (eq : ∀ g, (ρ g).trace = (τ g).trace) :
    ∃ f : (Matrix (Fin 2) (Fin 2) k) →ₗ[k] (Matrix (Fin 2) (Fin 2) k), Function.Injective f ∧ ∀ g M, f (ρ g * M) = τ g * f M := by
  let R := fun M N : (Matrix (Fin 2) (Fin 2) k) => ∀ g, (ρ g * M).trace = (τ g * N).trace
  have total (M : (Matrix (Fin 2) (Fin 2) k)) : ∃ N, R M N := by
    have hm : M ∈ Submodule.span k (Set.range ρ) := by rw [full]; trivial
    induction hm using Submodule.span_induction with
    | mem x h =>
      obtain ⟨g,rfl⟩ := h
      exact ⟨τ g,fun s => by rw [← map_mul,← map_mul,eq]⟩
    | zero => exact ⟨0,by intro s; simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u+v,fun s => by rw [mul_add,mul_add,trace_add,trace_add,hu s,hv s]⟩
    | smul a x _ hx =>
      obtain ⟨u,hu⟩ := hx
      exact ⟨a • u, fun s => by rw [mul_smul_comm,mul_smul_comm,trace_smul,trace_smul,hu s]⟩
  choose f hf using total
  have unique (M N P : (Matrix (Fin 2) (Fin 2) k)) (h : R M P) (h' : R N P) : M = N :=
    separate ρ full (fun g => (h g).trans (h' g).symm)
  have inj : Function.Injective f := fun x y h => unique x y (f y) (h ▸ hf x) (hf y)
  have det (M N : (Matrix (Fin 2) (Fin 2) k)) (h : R M N) : f M = N := by
    obtain ⟨P,rfl⟩ := Finite.surjective_of_injective inj N
    exact congrArg f (unique M P (f P) h (hf P))
  let F : (Matrix (Fin 2) (Fin 2) k) →ₗ[k] (Matrix (Fin 2) (Fin 2) k) :=
    { toFun := f
      map_add' := fun x y => det _ _ (fun g => by
        rw [mul_add,mul_add,trace_add,trace_add,hf x g,hf y g])
      map_smul' := fun a x => det _ _ (fun g => by
        simp only [RingHom.id_apply,mul_smul_comm,trace_smul,hf x g]) }
  refine ⟨F,inj,fun g M => det _ _ ?_⟩
  intro s
  rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul]
  exact hf M (s*g)

omit [Finite k] in
lemma cyclic (x y : (Fin 2 → k)) (hx : x ≠ 0) : ∃ A : (Matrix (Fin 2) (Fin 2) k), A *ᵥ x = y := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at h
  refine ⟨Matrix.of fun j t => if t = i then y j / x i else 0,?_⟩
  ext j
  simp [mulVec,dotProduct,ite_mul,div_mul_cancel₀ _ h]

lemma traceIso (ρ τ : G →* (Matrix (Fin 2) (Fin 2) k)) (full : Submodule.span k (Set.range ρ) = ⊤)
    (eq : ∀ g, (ρ g).trace = (τ g).trace) :
    ∃ e : ((Fin 2 → k)) ≃+ ((Fin 2 → k)), ∀ g x, e (ρ g *ᵥ x) = τ g *ᵥ e x := by
  obtain ⟨f,inj,hf⟩ := regular ρ τ full eq
  let z : (Fin 2 → k) := fun _ => 1
  have nz : f (vecMulVec z z) ≠ 0 := by
    rw [← map_zero f,Ne,inj.eq_iff]
    intro h
    have := congrArg (fun A : (Matrix (Fin 2) (Fin 2) k) => A 0 0) h
    simp [z,vecMulVec] at this
  obtain ⟨w,hw⟩ : ∃ w : (Fin 2 → k), f (vecMulVec z z) *ᵥ w ≠ 0 := by
    by_contra! h
    exact nz (Matrix.mulVec_injective (by funext w; rw [h,zero_mulVec]))
  let u : ((Fin 2 → k)) →ₗ[k] ((Fin 2 → k)) :=
    { toFun := fun x => f (vecMulVec x z) *ᵥ w
      map_add' := fun x y => by
        rw [show vecMulVec (x+y) z = vecMulVec x z + vecMulVec y z by
          ext; simp [vecMulVec,add_mul],map_add,Matrix.add_mulVec]
      map_smul' := fun a x => by
        rw [show vecMulVec (a • x) z = a • vecMulVec x z by
          ext; simp [vecMulVec,mul_assoc],map_smul,Matrix.smul_mulVec]
        rfl }
  have act (g : G) (x : (Fin 2 → k)) : u (ρ g *ᵥ x) = τ g *ᵥ u x := by
    change f (vecMulVec (ρ g *ᵥ x) z) *ᵥ w = τ g *ᵥ (f (vecMulVec x z) *ᵥ w)
    rw [← Matrix.mul_vecMulVec,hf,Matrix.mulVec_mulVec]
  have iu : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro x hx
    by_contra hn
    obtain ⟨A,hA⟩ := cyclic x z hn
    have ha : A ∈ Submodule.span k (Set.range ρ) := by rw [full]; trivial
    apply hw
    change u z = 0
    rw [← hA]
    clear hA
    induction ha using Submodule.span_induction with
    | mem a h => obtain ⟨g,rfl⟩ := h; rw [act,hx,mulVec_zero]
    | zero => simp
    | add x y _ _ h j => rw [Matrix.add_mulVec,map_add,h,j,add_zero]
    | smul a x _ h => rw [Matrix.smul_mulVec,map_smul,h,smul_zero]
  exact ⟨AddEquiv.ofBijective u.toAddMonoidHom ⟨iu,Finite.surjective_of_injective iu⟩,act⟩

end TraceComparison

/- # Irreducibility and a singular matrix in dimension two -/
namespace TraceComparison
open Matrix
variable {k : Type} [Field k] {G : Type} [Group G]

lemma basisTwo (x y : (Fin 2 → k)) (hx : x ≠ 0) (hy : ∀ r : k, y ≠ r • x) (z : (Fin 2 → k)) :
    ∃ a b : k, z = a • x + b • y := by
  have hd : x 0 * y 1 - x 1 * y 0 ≠ 0 := by
    intro h
    by_cases hz : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro e
        exact hx (by ext i; fin_cases i <;> simp [e,hz])
      apply hy (y 1 / x 1)
      ext i
      fin_cases i <;> simp <;> field_simp; linear_combination -h
    · apply hy (y 0 / x 0)
      ext i
      fin_cases i <;> simp <;> field_simp; linear_combination h
  refine ⟨(z 0*y 1-z 1*y 0)/(x 0*y 1-x 1*y 0),
    (x 0*z 1-x 1*z 0)/(x 0*y 1-x 1*y 0),?_⟩
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,← add_div,eq_div_iff hd]
  fin_cases i <;> simp <;> ring

lemma closedProducts (ρ : G →* (Matrix (Fin 2) (Fin 2) k)) {M N : (Matrix (Fin 2) (Fin 2) k)}
    (hm : M ∈ Submodule.span k (Set.range ρ))
    (hn : N ∈ Submodule.span k (Set.range ρ)) :
    M*N ∈ Submodule.span k (Set.range ρ) := by
  let S := Submodule.span k (Set.range ρ)
  induction hm using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g,rfl⟩ := h
    induction hn using Submodule.span_induction with
    | mem y h =>
      obtain ⟨s,rfl⟩ := h
      rw [← map_mul]
      exact Submodule.subset_span ⟨_,rfl⟩
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ a b => rw [mul_add]; exact S.add_mem a b
    | smul a x _ h => rw [mul_smul_comm]; exact S.smul_mem _ h
  | zero => rw [zero_mul]; exact S.zero_mem
  | add x y _ _ a b => rw [add_mul]; exact S.add_mem a b
  | smul a x _ h => rw [smul_mul_assoc]; exact S.smul_mem _ h

lemma spanOfSingular (ρ : G →* (Matrix (Fin 2) (Fin 2) k))
    (irr : ∀ x : (Fin 2 → k), x ≠ 0 → ∃ g, ∀ r : k, ρ g *ᵥ x ≠ r • x)
    (A : (Matrix (Fin 2) (Fin 2) k)) (ha : A ∈ Submodule.span k (Set.range ρ)) (hn : A ≠ 0) (hd : A.det = 0) :
    Submodule.span k (Set.range ρ) = ⊤ := by
  let S := Submodule.span k (Set.range ρ)
  have transitive (x y : (Fin 2 → k)) (hx : x ≠ 0) : ∃ M ∈ S, M *ᵥ x = y := by
    obtain ⟨g,hg⟩ := irr x hx
    obtain ⟨a,b,h⟩ := basisTwo x _ hx hg y
    have one : (1 : (Matrix (Fin 2) (Fin 2) k)) ∈ S := Submodule.subset_span ⟨1,map_one ρ⟩
    refine ⟨a • (1:(Matrix (Fin 2) (Fin 2) k)) + b • ρ g, S.add_mem (S.smul_mem _ one)
      (S.smul_mem _ (Submodule.subset_span ⟨g,rfl⟩)),?_⟩
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,h]
  obtain ⟨x,hx,ax⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨y,ay⟩ : ∃ y : (Fin 2 → k), A *ᵥ y ≠ 0 := by
    by_contra! h
    exact hn (Matrix.mulVec_injective (by funext v; rw [h,zero_mulVec]))
  have indep (r : k) : y ≠ r • x := fun e =>
    ay (by rw [e,Matrix.mulVec_smul,ax,smul_zero])
  obtain ⟨M,hm,mx⟩ := transitive x y hx
  apply top_unique
  intro C _
  obtain ⟨D,hD,hdx⟩ := transitive (A *ᵥ y) (C *ᵥ x) ay
  let B := D * (A * M)
  have hb : B ∈ S := closedProducts ρ hD (closedProducts ρ ha hm)
  have bx : B *ᵥ x = C *ᵥ x := by
    unfold B
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,mx,hdx]
  obtain ⟨E,hE,hey⟩ := transitive (A *ᵥ y) ((C-B) *ᵥ y) ay
  have eq : C = B + E * A := by
    apply Matrix.mulVec_injective
    funext z
    obtain ⟨a,b,rfl⟩ := basisTwo x y hx indep z
    rw [Matrix.sub_mulVec] at hey
    have ex : (B+E*A) *ᵥ x = C *ᵥ x := by
      rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec x E A,ax,mulVec_zero,add_zero,bx]
    have ey : (B+E*A) *ᵥ y = C *ᵥ y := by
      rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec y E A,hey,add_sub_cancel]
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,ex,ey]
  rw [eq]
  exact S.add_mem hb (closedProducts ρ hE ha)

end TraceComparison

/- # Large primes giving distinct roots of a fixed Frobenius polynomial -/
namespace TraceComparison

lemma disc (a : ℤ) (p : ℕ) (hp : p.Prime) : a^2 - 4*(p:ℤ) ≠ 0 := by
  intro h
  have h2 : (2:ℤ) ∣ a :=
    Int.prime_two.dvd_of_dvd_pow (n := 2) (by rw [sub_eq_zero.mp h]; exact ⟨2*p,by ring⟩)
  obtain ⟨t,rfl⟩ := h2
  have he : p = t.natAbs*t.natAbs := by
    have e : (p:ℤ) = t*t := by nlinarith
    simpa [Int.natAbs_mul] using congrArg Int.natAbs e
  rw [he,Nat.prime_mul_iff] at hp
  rcases hp with ⟨u,v⟩|⟨u,v⟩ <;> exact u.ne_one v

end TraceComparison

lemma stable (E : WeierstrassCurve ℚ) (ℓ : ℕ) (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (P : AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point (ℓ:ℤ)) :
    ∃ Q : AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point (ℓ:ℤ),
      Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val = Q.val := by
  let f := Affine.Point.map (W' := E.toAffine) σ.toAlgHom
  refine ⟨⟨f P.val,AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩,rfl⟩
  rw [← map_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp P.property,map_zero]

namespace IsogenyCharacter
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1
open scoped Classical

private lemma count {k : Type} [Field k] [Finite k] (W : Affine k) :
    0 < Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card k + 1 := by
  let y₀ : k → k := fun x =>
    if h : ∃ y, W.Nonsingular x y then h.choose else 0
  have hy₀ (x y : k) (h : W.Nonsingular x y) : W.Nonsingular x (y₀ x) := by
    have he : ∃ z, W.Nonsingular x z := ⟨y,h⟩
    simp only [y₀, dif_pos he]
    exact he.choose_spec
  have alt (x y : k) (h : W.Nonsingular x y) (ne : y ≠ y₀ x) :
      y = W.negY x (y₀ x) := by
    by_contra nh
    exact ne (Affine.Y_eq_of_Y_ne h.1 (hy₀ x y h).1 rfl nh)
  let code : W.Point → Option (k × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y = y₀ x))
  have inj : Function.Injective code := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨z,w,g⟩) e
    · rfl
    · cases e
    · cases e
    have hp : (x, decide (y = y₀ x)) = (z, decide (w = y₀ z)) := Option.some.inj e
    obtain ⟨rfl,he⟩ := Prod.mk.inj hp
    have hyw : y = w := by
      by_cases hy : y = y₀ x <;> by_cases hw : w = y₀ x
      · exact hy.trans hw.symm
      · simp [hy,hw] at he
      · simp [hy,hw] at he
      · exact (alt x y h hy).trans (alt x w g hw).symm
    subst w
    rfl
  let _ : Finite W.Point := Finite.of_injective code inj
  let _ := Fintype.ofFinite k
  refine ⟨Nat.card_pos, (Nat.card_le_card_of_injective code inj).trans ?_⟩
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

open Polynomial in
private lemma localBound {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Finite (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve K) :
    |PowerSeries.coeff 1 (W.localPowerSeries R)| <
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  have hq : 0 < q := Nat.card_pos
  have hs : ∃ a d : ℤ, W.localPolynomial R = 1 - C a * X + C d * X ^ 2 ∧
      |a| < (q:ℤ) + 1 := by
    by_cases h : (W.minimal R).HasGoodReduction R
    · let U := ((W.minimal R).reduction R).toAffine
      refine ⟨(q:ℤ)+1-Nat.card U.Point, q, ?_, ?_⟩
      · simp [WeierstrassCurve.localPolynomial, h, U, q]
      obtain ⟨lo,hi⟩ := count U
      change Nat.card U.Point ≤ 2 * q + 1 at hi
      rw [abs_lt]
      omega
    · unfold WeierstrassCurve.localPolynomial
      simp only [if_neg h]
      split_ifs
      · exact ⟨1, 0, by simp, by rw [abs_one]; omega⟩
      · exact ⟨-1, 0, by simp, by rw [abs_neg, abs_one]; omega⟩
      · exact ⟨0, 0, by simp, by rw [abs_zero]; omega⟩
  obtain ⟨a,d,ha,hb⟩ := hs
  have hc : (W.localPolynomial R : PowerSeries ℤ).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hi : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 hc
  rw [ha] at hi
  have h1 := (inverseRec a d (W.localPowerSeries R)
    (by simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hi)
    (localPowerSeries_constantCoeff W)).1
  rw [h1]
  exact hb

theorem crude_bound (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    |E.LFunction p| < (p : ℤ) + 1 := by
  let v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p,hp⟩
  have hv : (primesEquiv v).val = p := 
    congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p,hp⟩)
  let R := v.adicCompletionIntegers ℚ
  have size : Nat.card (IsLocalRing.ResidueField R) = p := (residueSize v).trans hv
  let _ : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero (size.symm ▸ hp.ne_zero)
  have he := localCoeff E v 1
  rw [pow_one, hv] at he
  rw [he]
  have bound := localBound (R := R) (E.baseChange (v.adicCompletion ℚ))
  rw [size] at bound
  exact bound

private lemma sum_factors (p : ℕ) (hp : p.Prime) (k l : ℤ) (h : k*l = p) :
    |k+l| = (p:ℤ)+1 := by
  have he : p = k.natAbs*l.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h.symm
  rw [he, Nat.prime_mul_iff] at hp
  rcases hp with ⟨_,hl⟩ | ⟨_,hk⟩
  · rcases (show l = 1 ∨ l = -1 by omega) with rfl | rfl <;>
      simp only [mul_one,mul_neg_one] at h <;> rw [abs_eq_max_neg] <;> omega
  · rcases (show k = 1 ∨ k = -1 by omega) with rfl | rfl <;>
      simp only [one_mul,neg_one_mul] at h <;> rw [abs_eq_max_neg] <;> omega

private lemma nonsquare_of_bound (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : |a| < (p:ℤ)+1) :
    ¬ IsSquare (a^2 - 4*(p:ℤ)) := by
  rintro ⟨b,hb⟩
  have h2 : (2:ℤ) ∣ a-b := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    exact ⟨2*p - a*b + b^2, by linear_combination hb⟩
  obtain ⟨k,hk⟩ := h2
  have eq : k*(a-k) = p := by
    have e : b = a - 2*k := by omega
    rw [e] at hb
    nlinarith
  have hi := sum_factors p hp k (a-k) eq
  rw [show k+(a-k) = a by ring] at hi
  exact ha.ne hi

theorem disc_nonsquare (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    ¬ IsSquare ((E.LFunction p)^2 - 4 * (p : ℤ)) :=
  nonsquare_of_bound p hp _ (crude_bound E p hp)

end IsogenyCharacter



namespace SemiNonsquare

private lemma residue {D : Type} [CommRing D] [IsDomain D] {p : ℕ} (hp : p.Prime)
    [CharP D p] (hp2 : ¬ p ∣ 2) (d : ℤ) (hd : ¬ p ∣ d.natAbs)
    (x : D) (hx : x^2 = (d : D)) (hF : -x = x^p) :
    ¬ IsSquare (d : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let j := ZMod.castHom (dvd_refl p) D
  rintro ⟨a, e⟩
  have he : x^2 = (j a)^2 := by
    rw [hx, pow_two, ← map_mul, ← e, map_intCast]
  have image : ∃ b, x = j b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact ⟨a, h⟩
    · exact ⟨-a, by rw [map_neg, h]⟩
  have hf : x^p = x := by
    obtain ⟨b, hb⟩ := image
    rw [hb, ← map_pow, ZMod.pow_card]
  have h2 : (2 : D) ≠ 0 := by simpa using mt (CharP.cast_eq_zero_iff D p 2).mp hp2
  have hz : x = 0 := (mul_eq_zero.mp (show (2 : D) * x = 0 by
    rw [two_mul, ← sub_neg_eq_add, hF, hf, sub_self])).resolve_left h2
  have hd0 : (d : D) = 0 := by rw [← hx, hz]; simp
  exact hd (by simpa using Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff D p d).mp hd0))

private lemma inert {p : ℕ} (hp : p.Prime) (hp2 : ¬ p ∣ 2) (d : ℤ) (hd : ¬ p ∣ d.natAbs)
    {R : Type} [CommRing R] (Q : Ideal R) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (x : R) (hx : x^2 = (d : R)) (hF : -x - x^p ∈ Q) :
    ¬ IsSquare (d : ZMod p) := by
  let j := Ideal.Quotient.mk Q
  have hpQ : algebraMap ℤ R (p : ℤ) ∈ Q :=
    (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp (Ideal.subset_span (by simp))
  have : CharP (R ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hpQ))
  apply residue hp hp2 d hd (j x)
  · rw [← map_pow, hx, map_intCast]
  · rw [← map_neg, ← map_pow]
    exact Ideal.Quotient.eq.mpr hF

private lemma exchange (d : ℤ) (hd : ¬ IsSquare d) (x : AlgebraicClosure ℚ) (hx : x^2 = d) :
    ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), σ x = -x := by
  let A := AlgebraicClosure ℚ
  have : IsGalois ℚ A := {
    to_isSeparable := (AlgebraicClosure.isAlgebraic ℚ).isSeparable_of_perfectField
    to_normal := by
      have : IsAlgClosure ℚ A := ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
      exact IsAlgClosure.normal ℚ A }
  by_contra! h
  have fixed : ∀ σ : Gal(A/ℚ), σ x = x := by
    intro σ
    have hs : (σ x)^2 = x^2 := by rw [← map_pow, hx, map_intCast]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (h σ)
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (K := A) x).mpr fixed
  apply hd
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨q, (algebraMap ℚ A).injective ?_⟩
  rw [map_mul, hq, ← pow_two, hx, map_intCast]

/-- A nonsquare integer stays nonsquare modulo arbitrarily large primes. -/
theorem unbounded
    (dense : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2.H1)
    (d : ℤ) (hd : ¬ IsSquare d) (b : ℕ) :
    ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ¬ IsSquare (d : ZMod ℓ) := by
  let A := AlgebraicClosure ℚ
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (d : A) zero_lt_two
  obtain ⟨σ, hσ⟩ := exchange d hd x hx
  let U := (fun τ : Gal(A/ℚ) => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer Gal(A/ℚ) x : Set Gal(A/ℚ))
  have hU : IsOpen U := by
    have : Algebra.IsIntegral ℚ A :=
      ⟨fun y => ((AlgebraicClosure.isAlgebraic ℚ).1 y).isIntegral⟩
    exact (stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage
      (continuous_const.mul continuous_id)
  have mem : σ ∈ U := by simp [U]
  have dn : 0 < d.natAbs := Int.natAbs_pos.mpr (fun h => hd (h.symm ▸ IsSquare.zero))
  obtain ⟨v, Q, τ, avoid, hQ, hO, hF, hτ⟩ := dense (b.factorial * (2 * d.natAbs))
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos zero_lt_two dn)) U hU ⟨σ, mem⟩
  let p := (primesEquiv v).val
  have hp : p.Prime := (primesEquiv v).property
  have gt : b < p := by
    by_contra! h
    exact avoid (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos h) _)
  have avoid' : ¬ p ∣ 2 * d.natAbs := fun h => avoid (dvd_mul_of_dvd_right h _)
  have hp2 : ¬ p ∣ 2 := fun h => avoid' (dvd_mul_of_dvd_left h _)
  have hpd : ¬ p ∣ d.natAbs := fun h => avoid' (dvd_mul_of_dvd_right h _)
  change σ.symm (τ x) = x at hτ
  have flip : τ x = -x := (σ.symm_apply_eq.mp hτ).trans hσ
  let y : integralClosure ℤ A :=
    ⟨x, IsIntegral.of_pow zero_lt_two (by rw [hx]; exact isIntegral_intCast d)⟩
  refine ⟨p, gt, hp, @inert p hp hp2 d hpd _ _ Q hQ hO y ?_ (hF y (-y) flip)⟩
  exact Subtype.ext (by simpa [y] using hx)


end SemiNonsquare



namespace Bypass
open Matrix

open TraceComparison
open scoped Classical
variable {k : Type} [Field k] {G : Type} [Group G]


lemma noEigen (A : (Matrix (Fin 2) (Fin 2) k)) (h : ¬ IsSquare (A.trace ^ 2 - 4 * A.det))
    (x : (Fin 2 → k)) (hx : x ≠ 0) (a : k) : A *ᵥ x ≠ a • x := by
  intro he
  have hd : (A - a • (1 : (Matrix (Fin 2) (Fin 2) k))).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨x,hx,by rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,he,sub_self]⟩
  apply h
  refine ⟨A.trace - 2 * a, ?_⟩
  rw [trace_fin_two,det_fin_two]
  rw [det_fin_two] at hd
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at hd
  norm_num at hd
  linear_combination -4 * hd

lemma singZero (ρ : G →* (Matrix (Fin 2) (Fin 2) k))
    (irr : ∀ x : (Fin 2 → k), x ≠ 0 → ∃ g, ∀ r : k, ρ g *ᵥ x ≠ r • x)
    (nf : Submodule.span k (Set.range ρ) ≠ ⊤)
    {M : (Matrix (Fin 2) (Fin 2) k)} (hm : M ∈ Submodule.span k (Set.range ρ)) (hd : M.det = 0) : M = 0 := by
  by_contra hn
  exact nf (spanOfSingular ρ irr M hm hn hd)

lemma trZero (ρ : G →* (Matrix (Fin 2) (Fin 2) k)) (two : (2:k) ≠ 0)
    (irr : ∀ x : (Fin 2 → k), x ≠ 0 → ∃ g, ∀ r : k, ρ g *ᵥ x ≠ r • x)
    (nf : Submodule.span k (Set.range ρ) ≠ ⊤)
    {M : (Matrix (Fin 2) (Fin 2) k)} (hm : M ∈ Submodule.span k (Set.range ρ))
    (h : ∀ g, (ρ g * M).trace = 0) : M = 0 := by
  have h0 : M.trace = 0 := by simpa using h 1
  have ht (N : (Matrix (Fin 2) (Fin 2) k)) (hn : N ∈ Submodule.span k (Set.range ρ)) : (N * M).trace = 0 := by
    induction hn using Submodule.span_induction with
    | mem x hx => obtain ⟨g,rfl⟩ := hx; exact h g
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul,trace_add,hx,hy,add_zero]
    | smul a x _ hx => rw [smul_mul_assoc,trace_smul,hx,smul_zero]
  have hh := ht M hm
  apply singZero ρ irr nf hm
  apply (mul_eq_zero.mp (show (2:k) * M.det = 0 from ?_)).resolve_left two
  rw [det_fin_two]
  rw [trace_fin_two] at h0 hh
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at hh
  linear_combination (M 0 0 + M 1 1) * h0 - hh

set_option maxHeartbeats 1500000 in
theorem iso [Finite k] (ρ τ : G →* (Matrix (Fin 2) (Fin 2) k)) (two : (2:k) ≠ 0)
    (σ : G) (d : ¬ IsSquare ((ρ σ).trace ^ 2 - 4 * (ρ σ).det))
    (d' : ¬ IsSquare ((τ σ).trace ^ 2 - 4 * (τ σ).det))
    (eq : ∀ g, (ρ g).trace = (τ g).trace) :
    ∃ e : (Fin 2 → k) ≃+ (Fin 2 → k), ∀ g x, e (ρ g *ᵥ x) = τ g *ᵥ e x := by
  by_cases full : Submodule.span k (Set.range ρ) = ⊤
  · exact traceIso ρ τ full eq
  by_cases full' : Submodule.span k (Set.range τ) = ⊤
  · obtain ⟨e,he⟩ := traceIso τ ρ full' (fun g => (eq g).symm)
    refine ⟨e.symm,fun g x => e.injective ?_⟩
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  have ir : ∀ x : (Fin 2 → k), x ≠ 0 → ∃ g, ∀ r : k, ρ g *ᵥ x ≠ r • x :=
    fun x hx => ⟨σ,noEigen _ d x hx⟩
  have it : ∀ x : (Fin 2 → k), x ≠ 0 → ∃ g, ∀ r : k, τ g *ᵥ x ≠ r • x :=
    fun x hx => ⟨σ,noEigen _ d' x hx⟩
  let z : (Fin 2 → k) := fun _ => 1
  have nz : z ≠ 0 := by intro e; simpa [z] using congrFun e 0
  let S := Submodule.span k (Set.range ρ)
  let T := Submodule.span k (Set.range τ)
  let R := fun M N : (Matrix (Fin 2) (Fin 2) k) => M ∈ S ∧ N ∈ T ∧ ∀ g, (ρ g * M).trace = (τ g * N).trace
  have total (x : (Fin 2 → k)) : ∃ M N, R M N ∧ M *ᵥ z = x := by
    obtain ⟨a,b,h⟩ := basisTwo z _ nz (noEigen _ d z nz) x
    have mem (π : G →* (Matrix (Fin 2) (Fin 2) k)) : a • (1 : (Matrix (Fin 2) (Fin 2) k)) + b • π σ ∈ Submodule.span k (Set.range π) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,map_one π⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ,rfl⟩))
    refine ⟨_,_,⟨mem ρ,mem τ,?_⟩,?_⟩
    · intro g
      simp only [mul_add,mul_smul_comm,mul_one,trace_add,trace_smul,← map_mul,eq]
    · rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,← h]
  choose M N h using total
  let f := fun x => N x *ᵥ z
  have uniq (x : (Fin 2 → k)) (A B : (Matrix (Fin 2) (Fin 2) k)) (r : R A B) (hx : A *ᵥ z = x) : f x = B *ᵥ z := by
    have hM : M x - A = 0 := singZero ρ ir full (S.sub_mem (h x).1.1 r.1)
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,nz,by rw [Matrix.sub_mulVec,(h x).2,hx,sub_self]⟩)
    have hN : N x - B = 0 := by
      apply trZero τ two it full' (T.sub_mem (h x).1.2.1 r.2.1)
      intro g
      rw [mul_sub,trace_sub,← (h x).1.2.2 g,← r.2.2 g,sub_eq_zero.mp hM,sub_self]
    exact congrArg (fun Y : (Matrix (Fin 2) (Fin 2) k) => Y *ᵥ z) (sub_eq_zero.mp hN)
  let F : (Fin 2 → k) →+ (Fin 2 → k) :=
    { toFun := f
      map_zero' := by
        simpa using uniq 0 0 0 ⟨S.zero_mem,T.zero_mem,by simp⟩ (by simp)
      map_add' := fun x y => by
        rw [uniq (x+y) (M x + M y) (N x + N y)
          ⟨S.add_mem (h x).1.1 (h y).1.1,T.add_mem (h x).1.2.1 (h y).1.2.1,by
            intro g; rw [mul_add,mul_add,trace_add,trace_add,(h x).1.2.2 g,(h y).1.2.2 g]⟩
          (by rw [Matrix.add_mulVec,(h x).2,(h y).2]), Matrix.add_mulVec]
        }
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have n0 := singZero τ it full' (h x).1.2.1 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,nz,hx⟩)
    have m0 : M x = 0 := by
      apply trZero ρ two ir full (h x).1.1
      intro g
      rw [(h x).1.2.2 g,n0,mul_zero,trace_zero]
    exact (h x).2.symm.trans (by rw [m0,zero_mulVec])
  refine ⟨AddEquiv.ofBijective F ⟨inj,Finite.surjective_of_injective inj⟩,?_⟩
  intro g x
  change f _ = τ g *ᵥ (N x *ᵥ z)
  rw [Matrix.mulVec_mulVec]
  apply uniq _ (ρ g * M x)
  · refine ⟨closedProducts ρ (Submodule.subset_span ⟨g,rfl⟩) (h x).1.1,
      closedProducts τ (Submodule.subset_span ⟨g,rfl⟩) (h x).1.2.1,?_⟩
    intro s
    rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,(h x).1.2.2]
  · rw [← Matrix.mulVec_mulVec,(h x).2]

end Bypass



namespace Direct

open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum Matrix
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem comparison
    (unbounded : ∀ d : ℤ, ¬ IsSquare d → ∀ b : ℕ,
      ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ¬ IsSquare (d : ZMod ℓ))
    (nonsquare : ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → ∀ p : ℕ, p.Prime →
      ¬ IsSquare ((E.LFunction p)^2 - 4 * (p : ℤ))) : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro dense realize E A hE hA B hB away b
  obtain ⟨m,hm,em⟩ := realize E hE
  obtain ⟨n,hn,an⟩ := realize A hA
  obtain ⟨v,Q,σ,hout,hQ,ho,hs,_⟩ := dense (B*m*n) (by positivity) Set.univ isOpen_univ Set.univ_nonempty
  let p := (primesEquiv v).val
  have h : p.Prime := (primesEquiv v).property
  have hb : ¬ p ∣ B := fun t => hout (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left t _) _)
  have hm' : ¬ p ∣ m := fun t => hout (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right t _) _)
  have hn' : ¬ p ∣ n := fun t => hout (dvd_mul_of_dvd_right t _)
  obtain ⟨ℓ,hlt,hl,hd⟩ := unbounded _ (nonsquare E hE p h) (b+p+2)
  let fact : Fact ℓ.Prime := ⟨hl⟩
  have hne : ℓ ≠ p := by omega
  have two : (2 : ZMod ℓ) ≠ 0 := by
    have hn2 : ¬ ℓ ∣ 2 := fun t => by have := Nat.le_of_dvd (by decide : 0 < 2) t; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 ℓ).mp hn2
  obtain ⟨e,ρ,cr,ar,er⟩ := em ℓ hl
  obtain ⟨f,τ,ct,at',ta⟩ := an ℓ hl
  have ns : ¬ IsSquare ((E.LFunction p : ZMod ℓ)^2 - 4*(p : ZMod ℓ)) := by
    push_cast at hd
    exact hd
  have d : ¬ IsSquare ((ρ σ).trace ^ 2 - 4 * (ρ σ).det) := by
    obtain ⟨ht,hdet⟩ := er v Q σ hm' hne hQ ho hs
    rw [ht,hdet]; exact ns
  have d' : ¬ IsSquare ((τ σ).trace ^ 2 - 4 * (τ σ).det) := by
    obtain ⟨ht,hdet⟩ := ta v Q σ hn' hne hQ ho hs
    rw [ht,hdet]
    rw [away p h hb] at ns
    exact ns
  have traces (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) : (ρ σ).trace = (τ σ).trace := by
    by_contra hne
    let U := {s : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) | (ρ s).trace ≠ (τ s).trace}
    have op : IsOpen U :=
      (isClosed_eq (continuous_of_discreteTopology.comp cr : Continuous (Matrix.trace ∘ ρ))
        (continuous_of_discreteTopology.comp ct : Continuous (Matrix.trace ∘ τ))).isOpen_compl
    obtain ⟨v,Q,s,hout,hQ,ho,hs,hu⟩ := dense (B*m*n*ℓ) (by have := hl.pos; positivity)
      U op ⟨σ,hne⟩
    let p := (primesEquiv v).val
    have hb : ¬ p ∣ B := fun h => hout (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h _) _) _)
    have hm' : ¬ p ∣ m := fun h => hout (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h _) _) _)
    have hn' : ¬ p ∣ n := fun h => hout (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have hp : ℓ ≠ p := fun h => hout (dvd_mul_of_dvd_right (dvd_of_eq h.symm) _)
    have r := (er v Q s hm' hp hQ ho hs).1
    have t := (ta v Q s hn' hp hQ ho hs).1
    apply hu
    rw [r,t,away p (primesEquiv v).property hb]
  obtain ⟨i,hi⟩ := Bypass.iso ρ τ two σ d d' traces
  let φ := (e.trans i).trans f.symm
  refine ⟨ℓ,by omega,hl,φ,?_⟩
  intro σ P Q h
  obtain ⟨R,hR⟩ := stable A ℓ σ (φ P)
  have eq : R = φ Q := by
    apply f.injective
    rw [← at' σ _ _ hR]
    simp only [φ,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
    rw [← hi,ar σ P Q h]
  exact hR.trans (congrArg Subtype.val eq)

end Direct

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro dense realize
  exact Direct.comparison (SemiNonsquare.unbounded dense)
    (fun E _ p hp => IsogenyCharacter.disc_nonsquare E p hp) dense realize

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2
