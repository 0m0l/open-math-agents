import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_292883

/-!
# Godbillon's proof of strong excision in de Rham cohomology with compact support (mo-292883)

Godbillon's *Topologie Algébrique* (Theorem 3.1) asserts that for a closed submanifold
$N \subset M$, the extension-by-zero homomorphism $i'_* : H_c^k(M \setminus N) \to H_c^k(M, N)$
is an isomorphism. His proof takes a tubular neighborhood $T \supset N$ with a proper
retraction $r : T \to N$ and uses only that $k^* : H_c(T) \to H_c(N)$ is an isomorphism
to obtain $\beta \in \Omega_c^{k-1}(T)$ with $d\beta = \alpha|_T$, then extends $\beta$
to $\gamma \in \Omega_c^{k-1}(M)$ and sets $\alpha' = \alpha - d\gamma$. As pointed out
in the question and resolved in the answer, this only shows $\alpha'$ is cohomologous to
$\alpha$ in $\Omega_c(M)$ unless $\beta$ (and hence $\gamma$) vanishes on $N$.

When the deformation retract $r : T \to N$ is **strong** (fixing $N$ pointwise), the
associated cochain homotopy $L$ satisfies $k^* \circ L = 0$ on relative forms, yielding a
relative primitive $\beta = L(\alpha|_T) \in \Omega_c^{k-1}(T, N)$ and completing the
proof of strong excision in every degree $k \ge 0$.

We formalize:
1. The relative primitive theorem for a strong retraction cochain homotopy (`IsStrongHomotopy`).
2. Strong excision (`Function.Bijective` of $i'_* : H^k(\Omega_U) \to H^k(\Omega_M, \Omega_N)$
   in every degree $k$) for any tubular excision system (`ExcisionSystem`).
3. A non-degenerate positive witness with nontrivial $H^1(\Omega_U) \cong H^1(\Omega_M, \Omega_N)$
   and a relative $1$-cocycle outside the cochain-level image of $i_*$.
4. A negative counter-witness showing that a genuine linear retraction cochain homotopy
   (satisfying $k^* \circ r^* = \mathrm{id}$ and $1 - r^* k^* = dL + Ld$) can fail
   strongness on a relative $2$-cocycle, producing a primitive $\beta = L^2(\omega)$ with
   $d\beta = \omega$ but $k^*(\beta) \neq 0$.
-/

/-- A minimal constructive abelian group. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- Group subtraction `a - b := a + (-b)`. -/
def AbGroup.sub (A : AbGroup) (a b : A.carrier) : A.carrier :=
  A.add a (A.neg b)

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- A non-negatively graded cochain complex of abelian groups. -/
structure CochainComplex where
  obj : Nat → AbGroup
  d : (k : Nat) → AbHom (obj k) (obj (k + 1))
  d_comp_d : ∀ k x, (d (k + 1)).toFun ((d k).toFun x) = (obj (k + 2)).zero

/-- A cochain map between cochain complexes. -/
structure CochainMap (C D : CochainComplex) where
  f : (k : Nat) → AbHom (C.obj k) (D.obj k)
  comm_d : ∀ k x, (f (k + 1)).toFun ((C.d k).toFun x) = (D.d k).toFun ((f k).toFun x)

/-- Degree-`k` cocycles of a cochain complex `C`. -/
def Cocycle (C : CochainComplex) (k : Nat) : Type :=
  { x : (C.obj k).carrier // (C.d k).toFun x = (C.obj (k + 1)).zero }

/-- Degree-`k` coboundaries of `C`. -/
def IsCoboundary (C : CochainComplex) : (k : Nat) → (C.obj k).carrier → Prop
  | 0, x => x = (C.obj 0).zero
  | k + 1, x => ∃ y : (C.obj k).carrier, (C.d k).toFun y = x

/-- Cohomology relation on degree-`k` cocycles of `C`. -/
def Cohomologous (C : CochainComplex) (k : Nat) (x y : Cocycle C k) : Prop :=
  IsCoboundary C k ((C.obj k).sub x.val y.val)

/-- Degree-`k` cohomology group `H^k(C) = Z^k(C) / B^k(C)`. -/
def Cohomology (C : CochainComplex) (k : Nat) : Type :=
  Quot (Cohomologous C k)

/-- Degree-`k` relative cocycles `Z^k(M, N)` for a restriction cochain map `ρ : M → N`. -/
def RelCocycle (M N : CochainComplex) (ρ : CochainMap M N) (k : Nat) : Type :=
  { x : (M.obj k).carrier //
      (M.d k).toFun x = (M.obj (k + 1)).zero ∧ (ρ.f k).toFun x = (N.obj k).zero }

/-- Degree-`k` relative coboundaries `B^k(M, N)`: images `d y` of forms `y` vanishing on `N`. -/
def IsRelCoboundary (M N : CochainComplex) (ρ : CochainMap M N) :
    (k : Nat) → (M.obj k).carrier → Prop
  | 0, x => x = (M.obj 0).zero
  | k + 1, x =>
      ∃ y : (M.obj k).carrier, (ρ.f k).toFun y = (N.obj k).zero ∧ (M.d k).toFun y = x

/-- Relative cohomology relation on `Z^k(M, N)`. -/
def RelCohomologous (M N : CochainComplex) (ρ : CochainMap M N) (k : Nat)
    (x y : RelCocycle M N ρ k) : Prop :=
  IsRelCoboundary M N ρ k ((M.obj k).sub x.val y.val)

/-- Degree-`k` relative cohomology `H^k(M, N) = Z^k(M, N) / B^k(M, N)`. -/
def RelCohomology (M N : CochainComplex) (ρ : CochainMap M N) (k : Nat) : Type :=
  Quot (RelCohomologous M N ρ k)

/-- A retraction cochain homotopy between `id_T` and `r* ∘ k*`, where `k* ∘ r* = id_N`. -/
structure RetractHomotopy (T N : CochainComplex) (kMap : CochainMap T N) (rMap : CochainMap N T) where
  retract : ∀ k x, (kMap.f k).toFun ((rMap.f k).toFun x) = x
  L : (k : Nat) → AbHom (T.obj (k + 1)) (T.obj k)
  homotopy_zero : ∀ ω,
    (T.obj 0).sub ω ((rMap.f 0).toFun ((kMap.f 0).toFun ω)) =
      (L 0).toFun ((T.d 0).toFun ω)
  homotopy_succ : ∀ k ω,
    (T.obj (k + 1)).sub ω ((rMap.f (k + 1)).toFun ((kMap.f (k + 1)).toFun ω)) =
      (T.obj (k + 1)).add ((T.d k).toFun ((L k).toFun ω)) ((L (k + 1)).toFun ((T.d (k + 1)).toFun ω))

/-- Strongness of a retraction cochain homotopy: `L` maps relative forms (vanishing on `N`)
to relative forms (vanishing on `N`). -/
def IsStrongHomotopy {T N : CochainComplex} {kMap : CochainMap T N} {rMap : CochainMap N T}
    (H : RetractHomotopy T N kMap rMap) : Prop :=
  ∀ k ω, (kMap.f (k + 1)).toFun ω = (N.obj (k + 1)).zero →
    (kMap.f k).toFun ((H.L k).toFun ω) = (N.obj k).zero

/-- A closed tubular neighborhood `T` of `N` in `M` with a strong proper deformation retract
onto `N`, surjective restriction `l* : Ω_c(M) → Ω_c(T)`, and zero-on-`T` lifting to `Ω_c(M \ N)`. -/
structure TubularNeighborhood (U M N : CochainComplex)
    (iMap : CochainMap U M) (ρ : CochainMap M N) where
  T : CochainComplex
  lMap : CochainMap M T
  kMap : CochainMap T N
  rMap : CochainMap N T
  factor_ρ : ∀ k x, (kMap.f k).toFun ((lMap.f k).toFun x) = (ρ.f k).toFun x
  lMap_surj : ∀ k β, ∃ γ, (lMap.f k).toFun γ = β
  lift_zero_on_T : ∀ k ω, (lMap.f k).toFun ω = (T.obj k).zero → ∃ η, (iMap.f k).toFun η = ω
  H : RetractHomotopy T N kMap rMap
  strong : IsStrongHomotopy H

/-- Cochain-level data for strong excision of a closed submanifold `N ⊂ M`. -/
structure ExcisionSystem where
  U : CochainComplex
  M : CochainComplex
  N : CochainComplex
  iMap : CochainMap U M
  ρ : CochainMap M N
  iMap_inj : ∀ k x y, (iMap.f k).toFun x = (iMap.f k).toFun y → x = y
  ρ_comp_iMap : ∀ k η, (ρ.f k).toFun ((iMap.f k).toFun η) = (N.obj k).zero
  baseTubular : TubularNeighborhood U M N iMap ρ
  shrinkingTubular : ∀ k (η : Cocycle U k),
    ∃ T : TubularNeighborhood U M N iMap ρ,
      (T.lMap.f k).toFun ((iMap.f k).toFun η.val) = (T.T.obj k).zero

/-- The cocycle-level extension-by-zero map `Z^k(U) → Z^k(M, N)`. -/
def inducedCocycleMap (S : ExcisionSystem) (k : Nat) (η : Cocycle S.U k) :
    RelCocycle S.M S.N S.ρ k :=
  ⟨(S.iMap.f k).toFun η.val,
    ⟨by rw [← S.iMap.comm_d, η.property, (S.iMap.f (k + 1)).map_zero],
     S.ρ_comp_iMap k η.val⟩⟩

/-- The induced homomorphism in cohomology `i'_* : H^k(U) → H^k(M, N)`. -/
def inducedExcisionMap (S : ExcisionSystem) (k : Nat) :
    Cohomology S.U k → RelCohomology S.M S.N S.ρ k :=
  Quot.lift (fun η => Quot.mk (RelCohomologous S.M S.N S.ρ k) (inducedCocycleMap S k η))
    (fun a b hab => by
      apply Quot.sound
      cases k with
      | zero =>
        change (S.M.obj 0).add ((S.iMap.f 0).toFun a.val)
            ((S.M.obj 0).neg ((S.iMap.f 0).toFun b.val)) = (S.M.obj 0).zero
        rw [← (S.iMap.f 0).map_neg, ← (S.iMap.f 0).map_add]
        exact (congrArg (S.iMap.f 0).toFun hab).trans (S.iMap.f 0).map_zero
      | succ k =>
        rcases hab with ⟨y, hy⟩
        refine ⟨(S.iMap.f k).toFun y, S.ρ_comp_iMap k y, ?_⟩
        change (S.M.d k).toFun ((S.iMap.f k).toFun y) =
          (S.M.obj (k + 1)).add ((S.iMap.f (k + 1)).toFun a.val)
            ((S.M.obj (k + 1)).neg ((S.iMap.f (k + 1)).toFun b.val))
        rw [← S.iMap.comm_d, hy, AbGroup.sub, (S.iMap.f (k + 1)).map_add,
          (S.iMap.f (k + 1)).map_neg])

/-- Zero class in `RelCohomology`. -/
def zeroRelClass (M N : CochainComplex) (ρ : CochainMap M N) (k : Nat) :
    RelCohomology M N ρ k :=
  Quot.mk (RelCohomologous M N ρ k)
    ⟨(M.obj k).zero, ⟨(M.d k).map_zero, (ρ.f k).map_zero⟩⟩

/-- Main theorem for mo-292883:
1. Relative primitive lemma for a strong retraction homotopy (`IsStrongHomotopy`):
   every relative `0`-cocycle on `T` vanishes, and every relative `(k+1)`-cocycle `ω`
   on `T` has a primitive `β = L ω` with `d β = ω` and `k* β = 0`.
2. Godbillon's Theorem 3.1 (strong excision): for every `ExcisionSystem`, the induced map
   `i'_* : H^k(U) → H^k(M, N)` is bijective in every degree `k`.
3. Non-degenerate positive witness: there exists an `ExcisionSystem` with a degree-`1`
   cocycle `η` whose image `i'_*([η])` is nonzero in `H^1(M, N)` and a relative `1`-cocycle
   `α` outside the cochain-level image of `i_*`.
4. Negative counter-witness (diagnosis of Godbillon's gap): there exists a genuine linear
   retraction homotopy `H` (with `k* ∘ r* = id` and `1 - r* k* = dL + Ld`) and a relative
   `2`-cocycle `ω ∈ Z^2(T, N)` such that `β = L^2(ω)` satisfies `d β = ω` yet `k* β ≠ 0`
   (so `¬ IsStrongHomotopy H`). -/
theorem main :
    (∀ (T N : CochainComplex) (kMap : CochainMap T N) (rMap : CochainMap N T)
        (H : RetractHomotopy T N kMap rMap),
        IsStrongHomotopy H →
        (∀ ω : RelCocycle T N kMap 0, ω.val = (T.obj 0).zero) ∧
        (∀ (k : Nat) (ω : RelCocycle T N kMap (k + 1)),
          (T.d k).toFun ((H.L k).toFun ω.val) = ω.val ∧
          (kMap.f k).toFun ((H.L k).toFun ω.val) = (N.obj k).zero)) ∧
    (∀ (S : ExcisionSystem) (k : Nat),
        Function.Bijective (inducedExcisionMap S k)) ∧
    (∃ (S : ExcisionSystem) (η : Cocycle S.U 1) (α : RelCocycle S.M S.N S.ρ 1),
        inducedExcisionMap S 1 (Quot.mk (Cohomologous S.U 1) η) ≠
          zeroRelClass S.M S.N S.ρ 1 ∧
        ∀ ξ : (S.U.obj 1).carrier, (S.iMap.f 1).toFun ξ ≠ α.val) ∧
    (∃ (T N : CochainComplex) (kMap : CochainMap T N) (rMap : CochainMap N T)
        (H : RetractHomotopy T N kMap rMap) (ω : RelCocycle T N kMap 2),
        (T.d 1).toFun ((H.L 1).toFun ω.val) = ω.val ∧
        (kMap.f 1).toFun ((H.L 1).toFun ω.val) ≠ (N.obj 1).zero ∧
        ¬ IsStrongHomotopy H) := by
  sorry

end OMA.S_mo_292883
