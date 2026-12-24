import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @drdedge

/-!
# Comparison of residual representations

Compare traces on Frobenius lifts, then everywhere by continuity.
A single good prime supplies a nonscalar split matrix for unbounded ℓ.
With no invariant line the span of the first image is the matrix algebra.
Trace pairing and finiteness then construct an intertwining isomorphism.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R1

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

/-- For each curve over the rationals, sufficiently large prime torsion
has no Galois-stable cyclic subgroup of order ℓ. -/
def H2 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ b : ℕ, ∀ ℓ : ℕ, b < ℓ → ℓ.Prime →
    ∀ P : AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point (ℓ:ℤ), P ≠ 0 →
      ∃ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ∀ n : ℕ, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val ≠ n • P.val

/-- The residual representation of a single curve with its good-prime trace
and determinant. One finite exceptional set works for all auxiliary primes. -/
def H3 : Prop :=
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

lemma splitPrime (a : ℤ) (p : ℕ) (hp : p.Prime) (b : ℕ) :
    ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ℓ ≠ p ∧
      ∃ r : ZMod ℓ, r^2 - (a:ZMod ℓ)*r + p = 0 ∧ (a:ZMod ℓ)^2 - 4*p ≠ 0 := by
  let d := a^2 - 4*(p:ℤ)
  let N := b + p + d.natAbs
  let t : ℤ := (N.factorial:ℤ) * (a.natAbs + 1)
  have ht : (a.natAbs:ℤ) < t := by
    have h : 1 ≤ (N.factorial:ℤ) := by exact_mod_cast Nat.factorial_pos N
    unfold t
    nlinarith
  have pos : 0 < t := by omega
  let u : ℤ := t*((p:ℤ)*t-a)+1
  have hu : 1 < u := by
    have h : 1 ≤ (p:ℤ) := by exact_mod_cast hp.pos
    have ha : a < t := by omega
    have hpt : 0 < (p:ℤ)*t-a := by nlinarith
    exact lt_add_of_pos_left _ (mul_pos pos hpt)
  obtain ⟨ℓ,hl,hd⟩ := Nat.exists_prime_and_dvd (show u.natAbs ≠ 1 by omega)
  have hℓ : (ℓ:ℤ) ∣ u := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have big : N < ℓ := by
    by_contra! h
    have hf : (ℓ:ℤ) ∣ (N.factorial:ℤ) := by exact_mod_cast hl.dvd_factorial.mpr h
    have hdt : (ℓ:ℤ) ∣ t := dvd_mul_of_dvd_left hf _
    have h1 := dvd_sub hℓ (dvd_mul_of_dvd_left hdt ((p:ℤ)*t-a))
    have bad : (ℓ:ℤ) ∣ 1 := by simpa [u] using h1
    exact (Nat.prime_iff_prime_int.mp hl).not_dvd_one bad
  have dl : d.natAbs < ℓ := by unfold N at big; omega
  have hn : (d : ZMod ℓ) ≠ 0 := by
    rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro H
    have z := Int.natAbs_le_of_dvd_ne_zero H (disc a p hp)
    exact (not_le.mpr dl) (by simpa using z)
  unfold N at big
  refine ⟨ℓ,by omega,hl,by omega,(p:ZMod ℓ)*t,?_,?_⟩
  · have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hℓ
    unfold u at he
    push_cast at he
    linear_combination (p:ZMod ℓ) * he
  · unfold d at hn
    push_cast at hn
    exact hn
end TraceComparison

lemma stable (E : WeierstrassCurve ℚ) (ℓ : ℕ) (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (P : AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point (ℓ:ℤ)) :
    ∃ Q : AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point (ℓ:ℤ),
      Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val = Q.val := by
  let f := Affine.Point.map (W' := E.toAffine) σ.toAlgHom
  refine ⟨⟨f P.val,AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩,rfl⟩
  rw [← map_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp P.property,map_zero]

lemma spanCriterion {k : Type} [Field k] {G : Type} [Group G]
    (ρ : G →* Matrix (Fin 2) (Fin 2) k)
    (irr : ∀ x : Fin 2 → k, x ≠ 0 → ∃ g, ∀ r : k, ρ g *ᵥ x ≠ r • x)
    (σ : G) (r : k)
    (root : r^2 - (ρ σ).trace*r + (ρ σ).det = 0)
    (disc : (ρ σ).trace^2 - 4*(ρ σ).det ≠ 0) : Submodule.span k (Set.range ρ) = ⊤ := by
  let S := Submodule.span k (Set.range ρ)
  have one : (1 : Matrix (Fin 2) (Fin 2) k) ∈ S := Submodule.subset_span ⟨1,map_one ρ⟩
  apply TraceComparison.spanOfSingular ρ irr (ρ σ - r • (1 : Matrix (Fin 2) (Fin 2) k))
  · exact S.sub_mem (Submodule.subset_span ⟨σ,rfl⟩) (S.smul_mem r one)
  · intro e
    apply disc
    rw [sub_eq_zero.mp e,trace_fin_two,det_fin_two]
    simp
    ring
  · rw [trace_fin_two,det_fin_two] at root
    rw [det_fin_two]
    simp
    linear_combination root

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro dense noLine realize E A hE hA B hB away b
  obtain ⟨m,hm,em⟩ := realize E hE
  obtain ⟨n,hn,an⟩ := realize A hA
  obtain ⟨v,Q,σ,hout,hQ,ho,hs,_⟩ := dense m hm Set.univ isOpen_univ Set.univ_nonempty
  let p := (primesEquiv v).val
  have h : p.Prime := (primesEquiv v).property
  obtain ⟨c,hc⟩ := noLine E hE
  obtain ⟨ℓ,hlt,hl,hne,r,root,disc⟩ :=
    TraceComparison.splitPrime (E.LFunction p) p h (b+c)
  let fact : Fact ℓ.Prime := ⟨hl⟩
  obtain ⟨e,ρ,cr,ar,er⟩ := em ℓ hl
  obtain ⟨f,τ,ct,at',ta⟩ := an ℓ hl
  have hspan : Submodule.span (ZMod ℓ) (Set.range ρ) = ⊤ := by
    obtain ⟨ht,hd⟩ := er v Q σ hout hne hQ ho hs
    apply spanCriterion ρ _ σ r (by rw [ht,hd]; exact root) (by rw [ht,hd]; exact disc)
    intro x hx
    obtain ⟨P,rfl⟩ := e.surjective x
    have nz : P ≠ 0 := fun he => hx (he ▸ map_zero e)
    obtain ⟨τ,hτ⟩ := hc ℓ (by omega) hl P nz
    obtain ⟨R,hR⟩ := stable E ℓ τ P
    refine ⟨τ,?_⟩
    intro a ha
    apply hτ a.val
    have he : R = a.val • P := by
      apply e.injective
      rw [← ar τ P R hR,ha,map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod ℓ),ZMod.natCast_zmod_val]
    exact hR.trans (congrArg Subtype.val he)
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
  obtain ⟨i,hi⟩ := TraceComparison.traceIso ρ τ hspan traces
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

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R1
