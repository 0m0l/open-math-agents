import Mathlib.Init

/-!
# Problem mo-432288: What is the natural linearization on differentials?

Let `k` be a field (or commutative ring), `G` an algebraic group over `k` acting on a scheme `X`
over `k` with action morphism `σ : G × X → X` and projection `pr : G × X → X`.
A `G`-linearization on a quasi-coherent sheaf `F` is an isomorphism `φ : pr* F ≃ σ* F`
satisfying the unit and cocycle conditions.

We formalize and prove the canonical `G`-linearization on Kähler differentials `Ω_{X/k}`:
1. **Functor-of-points / pullback characterization**:
   For any `k`-algebra `A` with universal Kähler differentials `Ω_{A/k}` and any group action
   `L_g* : A ≃ A` over `k`, the pullback of differentials `dL_g : L_g* Ω_{A/k} ≃ Ω_{A/k}`
   sending `1 ⊗_{L_g*} da ↦ d(L_g* a)` is an isomorphism, and its inverse
   `φ_g = (dL_g)⁻¹ : Ω_{A/k} ≃ L_g* Ω_{A/k}` is the unique `G`-linearization satisfying
   `φ_g(da) = 1 ⊗_{L_g*} d(L_{g⁻¹}* a)`, the unit axiom `φ_e = id`, and the cocycle condition
   `φ_{g1 g2} = (L_{g2}* φ_{g1}) ∘ φ_{g2}` on `G × G × X`.
2. **Shearing isomorphism & relative differentials on `G × X`**:
   Given `B = O(G × X)` over `H = O(G)` with `pr*, σ* : A → B` related by the shearing
   `H`-algebra isomorphism `Ψ : B ≃ B` (`Ψ ∘ pr* = σ*`), whenever base change
   `bc : pr* Ω_{A/k} ≃ Ω_{B/H}` is an isomorphism, the relative differential map
   `η : σ* Ω_{A/k} → Ω_{B/H}` (`1 ⊗_{σ*} da ↦ d_{B/H}(σ* a)`) is an isomorphism and
   `φ = η⁻¹ ∘ bc : pr* Ω_{A/k} ≃ σ* Ω_{A/k}` is the canonical linearization.
3. **Concrete realization (`G_m` acting by scaling on `A^1_k = Spec k[x]`)**:
   Over any field `K`, we explicitly realize `k[x]`, its Kähler differentials `Ω_{k[x]/K} ≃ k[x] dx`,
   and the scaling action `L_t*(p)(x) = p(t x)` for `t ∈ K×`, showing that the canonical
   linearization acts on the generator `dx` by `φ_t(dx) = t⁻¹ ⊗_{L_t*} dx` (and
   `φ_t⁻¹(1 ⊗_{L_t*} dx) = t · dx`).
-/

namespace OMA.S_mo_432288

/-- Commutative ring structure. -/
structure CommRingObj where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Unital ring homomorphism `R → S`. -/
structure AlgHom (R S : CommRingObj) where
  toFun : R.carrier → S.carrier
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- Left `R`-module structure. -/
structure ModObj (R : CommRingObj) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- `R`-module homomorphism `M → N`. -/
structure ModHom {R : CommRingObj} (M N : ModObj R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Restriction of scalars of a `B`-module `M` along `f : A → B`. -/
def restrictMod {A B : CommRingObj} (f : AlgHom A B) (M : ModObj B) : ModObj A where
  carrier := M.carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  smul a x := M.smul (f.toFun a) x
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_left_neg := M.add_left_neg
  one_smul x := by rw [f.map_one, M.one_smul]
  mul_smul r s x := by rw [f.map_mul, M.mul_smul]
  smul_add r x y := M.smul_add (f.toFun r) x y
  add_smul r s x := by rw [f.map_add, M.add_smul]

/-- `k`-derivation `D : A → M` into an `A`-module `M` (vanishing on `k`). -/
structure KDeriv (k A : CommRingObj) (ι : AlgHom k A) (M : ModObj A) where
  toFun : A.carrier → M.carrier
  map_add : ∀ a b, toFun (A.add a b) = M.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (A.mul a b) = M.add (M.smul a (toFun b)) (M.smul b (toFun a))
  map_base : ∀ c, toFun (ι.toFun c) = M.zero

/-- Universal Kähler differential module `Ω^1_{A/k}` with universal `k`-derivation `d`. -/
structure KahlerDiff (k A : CommRingObj) (ι : AlgHom k A) where
  mod : ModObj A
  d : KDeriv k A ι mod
  lift : ∀ (M : ModObj A), KDeriv k A ι M → ModHom mod M
  lift_comp : ∀ M D a, (lift M D).toFun (d.toFun a) = D.toFun a
  lift_uniq : ∀ M D (f : ModHom mod M),
    (∀ a, f.toFun (d.toFun a) = D.toFun a) → ∀ ω, f.toFun ω = (lift M D).toFun ω

/-- Base change (pullback module) `f* M = B ⊗_A M` along `f : A → B`, via its universal property. -/
structure BaseChange {A B : CommRingObj} (f : AlgHom A B) (M : ModObj A) where
  mod : ModObj B
  unit : ModHom M (restrictMod f mod)
  lift : ∀ (N : ModObj B), ModHom M (restrictMod f N) → ModHom mod N
  lift_comp : ∀ N g m, (lift N g).toFun (unit.toFun m) = g.toFun m
  lift_uniq : ∀ N g (h : ModHom mod N),
    (∀ m, h.toFun (unit.toFun m) = g.toFun m) → ∀ x, h.toFun x = (lift N g).toFun x

/-- Group action on `Spec A` over `k`, given contravariantly by `k`-algebra automorphisms
`L_g* : A → A` (`pull (g1 * g2) = pull g2 ∘ pull g1`). -/
structure AlgAction (k A : CommRingObj) (ι : AlgHom k A) where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ g1 g2 g3, mul (mul g1 g2) g3 = mul g1 (mul g2 g3)
  one_mul : ∀ g, mul one g = g
  inv_mul_cancel : ∀ g, mul (inv g) g = one
  mul_inv_cancel : ∀ g, mul g (inv g) = one
  pull : G → AlgHom A A
  pull_one : ∀ a, (pull one).toFun a = a
  pull_mul : ∀ g1 g2 a, (pull (mul g1 g2)).toFun a = (pull g2).toFun ((pull g1).toFun a)
  pull_base : ∀ g c, (pull g).toFun (ι.toFun c) = ι.toFun c

/-- Canonical pullback `L_{g2}* u : L_{g2}* M → L_{g1 g2}* M` of a linearization map
`u : M → L_{g1}* M`, composed with the canonical identification `L_{g2}* L_{g1}* M ≃ L_{g1 g2}* M`. -/
def cocyclePullback {k A : CommRingObj} {ι : AlgHom k A} (act : AlgAction k A ι)
    {M : ModObj A} (pb : ∀ g : act.G, BaseChange (act.pull g) M)
    (g1 g2 : act.G) (u : ModHom M (pb g1).mod) :
    ModHom (pb g2).mod (pb (act.mul g1 g2)).mod :=
  let toComp : ModHom (pb g1).mod (restrictMod (act.pull g2) (pb (act.mul g1 g2)).mod) :=
    (pb g1).lift (restrictMod (act.pull g2) (pb (act.mul g1 g2)).mod) {
      toFun := (pb (act.mul g1 g2)).unit.toFun
      map_add := (pb (act.mul g1 g2)).unit.map_add
      map_smul := fun r x => by
        change (pb (act.mul g1 g2)).unit.toFun (M.smul r x) =
          (pb (act.mul g1 g2)).mod.smul ((act.pull g2).toFun ((act.pull g1).toFun r))
            ((pb (act.mul g1 g2)).unit.toFun x)
        rw [← act.pull_mul g1 g2 r]
        exact (pb (act.mul g1 g2)).unit.map_smul r x
    }
  (pb g2).lift (pb (act.mul g1 g2)).mod {
    toFun := fun x => toComp.toFun (u.toFun x)
    map_add := fun x y => by rw [u.map_add, toComp.map_add]
    map_smul := fun r x => by rw [u.map_smul, toComp.map_smul]
  }

/-- Field structure (commutative ring with nonzero `1` and multiplicative inverses) for the
concrete `G_m` action on `A^1_K = Spec K[x]`. -/
structure BaseField extends CommRingObj where
  inv : carrier → carrier
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Main theorem answering mo-432288:
1. Canonical `G`-linearization `φ_g : Ω^1_{A/k} ≃ L_g* Ω^1_{A/k}` (inverse to the differential
   pullback `dL_g : L_g* Ω^1_{A/k} ≃ Ω^1_{A/k}`) satisfying the generator formulas, unit axiom,
   cocycle condition `φ_{g1 g2} = (L_{g2}* φ_{g1}) ∘ φ_{g2}` on `G × G × X`, and uniqueness.
2. Shearing-automorphism / relative-differentials construction on `G × X`:
   `φ = η⁻¹ ∘ bc : pr* Ω^1_{A/k} ≃ Ω^1_{B/H} ≃ σ* Ω^1_{A/k}`.
3. Concrete `G_m`-scaling realization on `A^1_K = Spec K[x]` showing
   `φ_t(dx) = t⁻¹ ⊗_{L_t*} dx` and `φ_t⁻¹(1 ⊗_{L_t*} dx) = t · dx`. -/
theorem main :
    -- Part 1: Canonical G-linearization on Ω^1_{A/k} with cocycle, unit, and uniqueness
    (∀ (k A : CommRingObj) (ι : AlgHom k A) (Ω : KahlerDiff k A ι)
      (act : AlgAction k A ι) (pb : ∀ g : act.G, BaseChange (act.pull g) Ω.mod),
      ∃ (φ : ∀ g : act.G, ModHom Ω.mod (pb g).mod)
        (ψ : ∀ g : act.G, ModHom (pb g).mod Ω.mod),
        -- Isomorphism: φ_g and ψ_g are mutual inverses
        (∀ g ω, (ψ g).toFun ((φ g).toFun ω) = ω) ∧
        (∀ g z, (φ g).toFun ((ψ g).toFun z) = z) ∧
        -- Explicit generator formulas: ψ_g(1 ⊗ da) = d(L_g* a), φ_g(da) = 1 ⊗ d(L_{g⁻¹}* a)
        (∀ g a, (ψ g).toFun ((pb g).unit.toFun (Ω.d.toFun a)) =
          Ω.d.toFun ((act.pull g).toFun a)) ∧
        (∀ g a, (φ g).toFun (Ω.d.toFun a) =
          (pb g).unit.toFun (Ω.d.toFun ((act.pull (act.inv g)).toFun a))) ∧
        -- Unit axiom at e ∈ G
        (∀ ω, (ψ act.one).toFun ((pb act.one).unit.toFun ω) = ω) ∧
        (∀ ω, (φ act.one).toFun ω = (pb act.one).unit.toFun ω) ∧
        -- Cocycle condition on G × G × X (for ψ and for φ)
        (∀ g1 g2 ω,
          (ψ (act.mul g1 g2)).toFun ((pb (act.mul g1 g2)).unit.toFun ω) =
            (ψ g2).toFun ((pb g2).unit.toFun ((ψ g1).toFun ((pb g1).unit.toFun ω)))) ∧
        (∀ g1 g2 ω,
          (φ (act.mul g1 g2)).toFun ω =
            (cocyclePullback act pb g1 g2 (φ g1)).toFun ((φ g2).toFun ω)) ∧
        -- Uniqueness of ψ_g and φ_g
        (∀ g (ψ' : ModHom (pb g).mod Ω.mod),
          (∀ a, ψ'.toFun ((pb g).unit.toFun (Ω.d.toFun a)) = Ω.d.toFun ((act.pull g).toFun a)) →
          ∀ z, ψ'.toFun z = (ψ g).toFun z) ∧
        (∀ g (φ' : ModHom Ω.mod (pb g).mod),
          (∀ ω, (ψ g).toFun (φ'.toFun ω) = ω) →
          ∀ ω, φ'.toFun ω = (φ g).toFun ω)) ∧
    -- Part 2: Shearing-automorphism construction on G × X via relative differentials Ω_{B/H}
    (∀ (k H A B : CommRingObj) (ιA : AlgHom k A) (ιH : AlgHom H B)
      (pr σ : AlgHom A B) (Ψ Ψinv : AlgHom B B)
      (hΨ_inv1 : ∀ b, Ψ.toFun (Ψinv.toFun b) = b)
      (hΨ_inv2 : ∀ b, Ψinv.toFun (Ψ.toFun b) = b)
      (hΨ_H : ∀ h, Ψ.toFun (ιH.toFun h) = ιH.toFun h)
      (hΨ_pr : ∀ a, Ψ.toFun (pr.toFun a) = σ.toFun a)
      (hpr_k : ∀ c, ∃ h, pr.toFun (ιA.toFun c) = ιH.toFun h)
      (ΩA : KahlerDiff k A ιA) (ΩBH : KahlerDiff H B ιH)
      (pbPr : BaseChange pr ΩA.mod) (pbSig : BaseChange σ ΩA.mod)
      (bcInv : ModHom ΩBH.mod pbPr.mod)
      (hbc1 : ∀ a, bcInv.toFun (ΩBH.d.toFun (pr.toFun a)) = pbPr.unit.toFun (ΩA.d.toFun a))
      (hbc2 : ∀ w, (pbPr.lift ΩBH.mod (ΩA.lift (restrictMod pr ΩBH.mod) {
          toFun := fun a => ΩBH.d.toFun (pr.toFun a)
          map_add := fun a b => by rw [pr.map_add, ΩBH.d.map_add]; rfl
          map_mul := fun a b => by rw [pr.map_mul, ΩBH.d.map_mul]; rfl
          map_base := fun c => by rcases hpr_k c with ⟨h, hh⟩; rw [hh, ΩBH.d.map_base]; rfl
        })).toFun (bcInv.toFun w) = w),
      ∃ (φ : ModHom pbPr.mod pbSig.mod) (φInv : ModHom pbSig.mod pbPr.mod),
        (∀ x, φInv.toFun (φ.toFun x) = x) ∧
        (∀ y, φ.toFun (φInv.toFun y) = y) ∧
        (∀ a, φInv.toFun (pbSig.unit.toFun (ΩA.d.toFun a)) =
          bcInv.toFun (ΩBH.d.toFun (σ.toFun a)))) ∧
    -- Part 3: Concrete G_m-action on A^1_K = Spec K[x] with weight scaling φ_t(dx) = t⁻¹ ⊗ dx
    (∀ (K : BaseField),
      ∃ (A : CommRingObj) (ι : AlgHom K.toCommRingObj A)
        (x : A.carrier) (Ω : KahlerDiff K.toCommRingObj A ι)
        (act : AlgAction K.toCommRingObj A ι)
        (pb : ∀ g : act.G, BaseChange (act.pull g) Ω.mod)
        (eG : { t : K.carrier // t ≠ K.zero } → act.G)
        (φ : ∀ g : act.G, ModHom Ω.mod (pb g).mod)
        (ψ : ∀ g : act.G, ModHom (pb g).mod Ω.mod),
        -- Scaling action on coordinate x: L_t*(x) = t * x
        (∀ t : { t : K.carrier // t ≠ K.zero },
          (act.pull (eG t)).toFun x = A.mul (ι.toFun t.val) x) ∧
        -- Mutual inverses
        (∀ g ω, (ψ g).toFun ((φ g).toFun ω) = ω) ∧
        (∀ g z, (φ g).toFun ((ψ g).toFun z) = z) ∧
        -- Canonical linearization on generator dx:
        -- ψ_t(1 ⊗_{L_t*} dx) = t · dx  and  φ_t(dx) = t⁻¹ ⊗_{L_t*} dx
        (∀ t : { t : K.carrier // t ≠ K.zero },
          (ψ (eG t)).toFun ((pb (eG t)).unit.toFun (Ω.d.toFun x)) =
            Ω.mod.smul (ι.toFun t.val) (Ω.d.toFun x)) ∧
        (∀ t : { t : K.carrier // t ≠ K.zero },
          (φ (eG t)).toFun (Ω.d.toFun x) =
            (pb (eG t)).mod.smul (ι.toFun (K.inv t.val))
              ((pb (eG t)).unit.toFun (Ω.d.toFun x)))) := by
  sorry

end OMA.S_mo_432288
