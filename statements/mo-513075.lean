import Mathlib

/-!
# Do infinitely many $\mathbb{F}_p$-isogenous reductions force geometric isogeny?

Source: https://mathoverflow.net/questions/513075
Credit: @chenyangsu

Let $A$ and $B$ be two geometrically simple, non-CM abelian varieties over $\mathbb{Q}$, both of
dimension $> 1$. Let $A_p$ and $B_p$ denote their reductions modulo $p$ at primes $p$ of good
reduction. If $A_p$ and $B_p$ are $\mathbb{F}_p$-isogenous for infinitely many primes $p$ (not
necessarily a positive density subset), must $A$ and $B$ be $\overline{\mathbb{Q}}$-isogenous?

Formalization notes:
- The MathOverflow question was originally stated without a simplicity assumption and was edited
  by the author to require that both $A$ and $B$ are $\mathbb{Q}$-simple (or geometrically simple
  if needed), because products such as $E_1 \times E_2$ and $E_1 \times E_3$ (with $E_1$ non-CM
  and $E_2, E_3$ having CM by distinct imaginary quadratic fields) have $\mathbb{F}_p$-isogenous
  reductions for a positive density of primes without being $\overline{\mathbb{Q}}$-isogenous.
  We formalize the edited geometrically simple version, which rules out both products and
  potential products such as Weil restrictions of elliptic curves.
- An abelian variety over a field $k$ is formalized as a proper, geometrically integral group
  scheme over $\operatorname{Spec} k$ (following `Mathlib.AlgebraicGeometry.Group.Abelian`), with
  dimension given by `topologicalKrullDim A.left`.
- Every pair of abelian varieties $A, B$ over $\mathbb{Q}$ spreads out canonically (via the Neron
  mapping property of abelian schemes over Dedekind domains) to abelian schemes (smooth, proper
  group schemes with geometrically integral fibers) over $\operatorname{Spec} \mathbb{Z}[1/N]$ for
  some positive integer $N$. The generic fibers are the base changes to $\operatorname{Spec} \mathbb{Q}$,
  the geometric generic fibers are the base changes to $\operatorname{Spec} \overline{\mathbb{Q}}$,
  and for every prime $p \nmid N$ the reduction modulo $p$ is the base change to
  $\operatorname{Spec} \mathbb{F}_p$. Removing the finitely many primes dividing $N$ does not
  affect whether the set of primes with $\mathbb{F}_p$-isogenous reductions is infinite.
- Two abelian varieties $A, B$ over a field $k$ are $k$-isogenous iff there exists a finite
  surjective group-scheme morphism $A \to B$ over $\operatorname{Spec} k$.
- An abelian variety $A$ over a field $k$ is $k$-simple iff $\dim A > 0$ and $A$ contains no
  abelian subvariety $B \hookrightarrow A$ over $k$ (a proper, geometrically integral group scheme
  over $\operatorname{Spec} k$ with a closed-immersion group-scheme morphism $B \to A$) satisfying
  $0 < \dim B < \dim A$.
- An abelian variety $X$ over $\overline{\mathbb{Q}}$ has complex multiplication (CM) iff its
  endomorphism algebra $\operatorname{End}(X) \otimes_{\mathbb{Z}} \mathbb{Q}$ contains a
  commutative reduced (equivalently, commutative semisimple) $\mathbb{Q}$-subalgebra of
  $\mathbb{Q}$-dimension $2 \dim X$. For a simple abelian variety $X$ over $\overline{\mathbb{Q}}$,
  $\operatorname{End}^0(X)$ is a finite-dimensional division algebra over $\mathbb{Q}$, so by
  Albert classification this holds iff $\operatorname{End}^0(X)$ is a CM field of degree $2 \dim X$.
-/

namespace OMA.S_mo_513075

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct MonObj

noncomputable section

/-- The open subscheme `Spec Z[1/N]` of `Spec Z` for a positive integer `N`. -/
def baseSpec (N : ℕ) : Scheme :=
  Spec (CommRingCat.of (Localization.Away (N : ℤ)))

/-- The generic point morphism `Spec Q ⟶ Spec Z[1/N]` for `0 < N`. -/
def genericPointMor (N : ℕ) (hN : 0 < N) :
    Spec (CommRingCat.of ℚ) ⟶ baseSpec N :=
  have hUnit : IsUnit (Int.castRingHom ℚ (N : ℤ)) :=
    isUnit_iff_ne_zero.mpr (by
      rw [map_natCast]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  Spec.map (CommRingCat.ofHom
    (IsLocalization.Away.lift (S := Localization.Away (N : ℤ)) (N : ℤ) hUnit))

/-- The closed point morphism `Spec F_p ⟶ Spec Z[1/N]` for a prime `p` not dividing `N`. -/
def modPMor (N : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    Spec (CommRingCat.of (ZMod p)) ⟶ baseSpec N :=
  have hUnit : IsUnit (Int.castRingHom (ZMod p) (N : ℤ)) :=
    isUnit_iff_ne_zero.mpr (by
      rw [map_natCast]
      exact mt (ZMod.natCast_eq_zero_iff N p).mp hpN)
  Spec.map (CommRingCat.ofHom
    (IsLocalization.Away.lift (S := Localization.Away (N : ℤ)) (N : ℤ) hUnit))

/-- The generic fiber `𝒜_Q = 𝒜 ×_{Spec Z[1/N]} Spec Q` of a scheme over `Spec Z[1/N]`. -/
def genericFiber (N : ℕ) (hN : 0 < N) (𝒜 : Over (baseSpec N)) :
    Over (Spec (CommRingCat.of ℚ)) :=
  (Over.pullback (genericPointMor N hN)).obj 𝒜

/-- The base change `A ×_{Spec k} Spec (AlgebraicClosure k)` of a `k`-scheme to an algebraic
closure of `k`. -/
def geomBaseChange {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k))) :
    Over (Spec (CommRingCat.of (AlgebraicClosure k))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).obj A

/-- The reduction modulo `p`, `𝒜_p = 𝒜 ×_{Spec Z[1/N]} Spec F_p`, of a scheme over `Spec Z[1/N]`
at a prime `p` not dividing `N`. -/
def modPFiber (N : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (𝒜 : Over (baseSpec N)) :
    Over (Spec (CommRingCat.of (ZMod p))) :=
  (Over.pullback (modPMor N p hpN)).obj 𝒜

instance (N : ℕ) (hN : 0 < N) (𝒜 : Over (baseSpec N)) [IsProper 𝒜.hom] :
    IsProper (genericFiber N hN 𝒜).hom := by
  dsimp [genericFiber]; infer_instance

instance (N : ℕ) (hN : 0 < N) (𝒜 : Over (baseSpec N)) [GeometricallyIntegral 𝒜.hom] :
    GeometricallyIntegral (genericFiber N hN 𝒜).hom := by
  dsimp [genericFiber]; infer_instance

instance (N : ℕ) (hN : 0 < N) (𝒜 : Over (baseSpec N)) [GrpObj 𝒜] :
    GrpObj (genericFiber N hN 𝒜) :=
  Functor.grpObjObj

instance {k : Type} [Field k] (A : Over (Spec (CommRingCat.of k))) [IsProper A.hom] :
    IsProper (geomBaseChange A).hom := by
  dsimp [geomBaseChange]; infer_instance

instance {k : Type} [Field k] (A : Over (Spec (CommRingCat.of k))) [GeometricallyIntegral A.hom] :
    GeometricallyIntegral (geomBaseChange A).hom := by
  dsimp [geomBaseChange]; infer_instance

instance {k : Type} [Field k] (A : Over (Spec (CommRingCat.of k))) [GrpObj A] :
    GrpObj (geomBaseChange A) :=
  Functor.grpObjObj

instance (N : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (𝒜 : Over (baseSpec N))
    [IsProper 𝒜.hom] :
    IsProper (modPFiber N p hpN 𝒜).hom := by
  dsimp [modPFiber]; infer_instance

instance (N : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (𝒜 : Over (baseSpec N))
    [GeometricallyIntegral 𝒜.hom] :
    GeometricallyIntegral (modPFiber N p hpN 𝒜).hom := by
  dsimp [modPFiber]; infer_instance

instance (N : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (𝒜 : Over (baseSpec N))
    [GrpObj 𝒜] :
    GrpObj (modPFiber N p hpN 𝒜) :=
  Functor.grpObjObj

/-- Two abelian varieties `A` and `B` over a field `k` are `k`-isogenous iff there exists a finite
surjective group-scheme morphism `φ : A ⟶ B` over `Spec k`. -/
def IsIsogenous {k : Type} [Field k]
    (A B : Over (Spec (CommRingCat.of k))) [GrpObj A] [GrpObj B] : Prop :=
  ∃ φ : A ⟶ B, IsMonHom φ ∧ IsFinite φ.left ∧ AlgebraicGeometry.Surjective φ.left

/-- An abelian variety `A` over a field `k` is `k`-simple iff `dim A > 0` and it contains no
nontrivial proper abelian subvariety over `k`. -/
def IsSimpleAbelianVariety {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k))) [GrpObj A] : Prop :=
  (0 : WithBot ℕ∞) < topologicalKrullDim A.left ∧
  ¬ ∃ (B : Over (Spec (CommRingCat.of k)))
      (_ : IsProper B.hom) (_ : GeometricallyIntegral B.hom) (hG : GrpObj B),
      (0 : WithBot ℕ∞) < topologicalKrullDim B.left ∧
      topologicalKrullDim B.left < topologicalKrullDim A.left ∧
      ∃ j : B ⟶ A, (letI := hG; IsMonHom j) ∧ IsClosedImmersion j.left

/-- The endomorphism ring `End_k(A)` of an abelian variety `A` over a field `k`. -/
structure EndRing {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A] where
  toHom : Grp.mk A ⟶ Grp.mk A

instance {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A] :
    Ring (EndRing A) := by
  letI : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  exact
    { add := fun f g => ⟨f.toHom * g.toHom⟩
      zero := ⟨1⟩
      neg := fun f => ⟨f.toHom⁻¹⟩
      sub := fun f g => ⟨f.toHom / g.toHom⟩
      nsmul := fun n f => ⟨f.toHom ^ n⟩
      zsmul := fun n f => ⟨f.toHom ^ n⟩
      one := ⟨𝟙 (Grp.mk A)⟩
      mul := fun f g => ⟨g.toHom ≫ f.toHom⟩
      add_assoc := fun f g h => congrArg EndRing.mk (mul_assoc f.toHom g.toHom h.toHom)
      zero_add := fun f => congrArg EndRing.mk (one_mul f.toHom)
      add_zero := fun f => congrArg EndRing.mk (mul_one f.toHom)
      nsmul_zero := fun f => congrArg EndRing.mk (pow_zero f.toHom)
      nsmul_succ := fun n f => congrArg EndRing.mk (pow_succ f.toHom n)
      zsmul_zero' := fun f => congrArg EndRing.mk (zpow_zero f.toHom)
      zsmul_succ' := fun n f => congrArg EndRing.mk (zpow_add_one f.toHom (n : ℤ))
      zsmul_neg' := fun n f => congrArg EndRing.mk (by
        change f.toHom ^ Int.negSucc n = (f.toHom ^ ((n : ℤ) + 1))⁻¹
        rw [zpow_negSucc, ← Nat.cast_add_one, zpow_natCast])
      sub_eq_add_neg := fun f g => congrArg EndRing.mk (div_eq_mul_inv f.toHom g.toHom)
      neg_add_cancel := fun f => congrArg EndRing.mk (inv_mul_cancel f.toHom)
      add_comm := fun f g => congrArg EndRing.mk (mul_comm f.toHom g.toHom)
      mul_assoc := fun f g h => congrArg EndRing.mk (Category.assoc h.toHom g.toHom f.toHom).symm
      one_mul := fun f => congrArg EndRing.mk (Category.comp_id f.toHom)
      mul_one := fun f => congrArg EndRing.mk (Category.id_comp f.toHom)
      left_distrib := fun f g h => congrArg EndRing.mk (Grp.hom_ext _ _
        ((IsMonHom.monoidHom f.toHom.hom.hom A).map_mul g.toHom.hom.hom h.toHom.hom.hom))
      right_distrib := fun f g h => congrArg EndRing.mk (Grp.hom_ext _ _
        (((yonedaMonObj A).map h.toHom.hom.hom.op).hom.map_mul f.toHom.hom.hom g.toHom.hom.hom))
      zero_mul := fun f => congrArg EndRing.mk (Grp.hom_ext _ _
        (((yonedaMonObj A).map f.toHom.hom.hom.op).hom.map_one))
      mul_zero := fun f => congrArg EndRing.mk (Grp.hom_ext _ _
        ((IsMonHom.monoidHom f.toHom.hom.hom A).map_one)) }

/-- An abelian variety `A` over `AlgebraicClosure Q` has complex multiplication (CM) iff its
endomorphism algebra `Q ⊗_Z End(A)` contains a commutative reduced (equivalently, commutative
semisimple) `Q`-subalgebra of `Q`-dimension `2 * dim A`. -/
def HasCM (A : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ))))
    [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A] : Prop :=
  ∃ g : ℕ, topologicalKrullDim A.left = (g : WithBot ℕ∞) ∧
    ∃ S : Subalgebra ℚ (ℚ ⊗[ℤ] EndRing A),
      (∀ x y : S, x * y = y * x) ∧ IsReduced S ∧ Module.finrank ℚ S = 2 * g

/-- If two geometrically simple, non-CM abelian varieties `A` and `B` over `Q` of dimension `> 1`
(given by abelian schemes `𝒜` and `ℬ` over `Spec Z[1/N]` for some `N > 0`) have `F_p`-isogenous
reductions modulo `p` for infinitely many primes `p` not dividing `N`, then `A` and `B` are
geometrically isogenous over `AlgebraicClosure Q`. -/
theorem main :
    ∀ (N : ℕ) (hN : 0 < N)
      (𝒜 ℬ : Over (baseSpec N))
      [IsProper 𝒜.hom] [Smooth 𝒜.hom] [GeometricallyIntegral 𝒜.hom] [GrpObj 𝒜]
      [IsProper ℬ.hom] [Smooth ℬ.hom] [GeometricallyIntegral ℬ.hom] [GrpObj ℬ],
      (1 : WithBot ℕ∞) < topologicalKrullDim (genericFiber N hN 𝒜).left →
      (1 : WithBot ℕ∞) < topologicalKrullDim (genericFiber N hN ℬ).left →
      IsSimpleAbelianVariety (geomBaseChange (genericFiber N hN 𝒜)) →
      IsSimpleAbelianVariety (geomBaseChange (genericFiber N hN ℬ)) →
      ¬ HasCM (geomBaseChange (genericFiber N hN 𝒜)) →
      ¬ HasCM (geomBaseChange (genericFiber N hN ℬ)) →
      Set.Infinite {p : ℕ | ∃ (hp : p.Prime) (hpN : ¬ p ∣ N),
        letI : Fact p.Prime := ⟨hp⟩
        IsIsogenous (modPFiber N p hpN 𝒜) (modPFiber N p hpN ℬ)} →
      IsIsogenous (geomBaseChange (genericFiber N hN 𝒜))
        (geomBaseChange (genericFiber N hN ℬ)) := by
  sorry

end

end OMA.S_mo_513075
