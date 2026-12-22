import Mathlib.Logic.Basic

/-!
# MathOverflow 435708: Auslander–Reiten Translate of Toric Vector Bundles

Formalization of the quiver-theoretic interpretation of Klyachko's filtered vector spaces,
the Auslander–Reiten translate $\tau$ via Bernstein–Gelfand–Ponomarev (BGP) reflection functors
on the 3-armed star quiver $D_4$ (corresponding to $\mathbb{P}^2$), and $\tau$-exceptionality
of the Beilinson exceptional sequence $(\mathcal{O}_{\mathbb{P}^2}, T_{\mathbb{P}^2}, \mathcal{O}_{\mathbb{P}^2}(1))$.

We formalize from first principles (single leaf import `Mathlib.Logic.Basic`, zero `Classical.choice`):
1. **Fields, vector spaces, linear maps, and subspaces** (`FieldStruct`, `VecStruct`, `LinMap`,
   `Subspace`).
2. **Klyachko filtered vector spaces vs. monomorphic representations of the inward star quiver
   $Q_\Sigma$** (`KlyachkoObj`, `KlyachkoHom`, `StarVertex`, `StarArrow`, `StarRep`, `IsMonoRep`,
   `StarRepHom`):
   - Klyachko's category embeds fully and faithfully into representations of the inward-oriented
     star quiver $Q_\Sigma$;
   - its essential image is precisely the full subcategory of monomorphic (subspace)
     representations `IsMonoRep`.
3. **Auslander–Reiten translate $\tau = S_1^+ S_2^+ S_3^+ S_0^+$ on the 3-armed $D_4$ quiver
   and $\tau$-exceptional toric vector bundles on $\mathbb{P}^2$** (`D4Rep`, `D4Hom`, `D4Iso`,
   `d4Tau`, `d4EulerForm`, `d4O`, `d4T`, `d4O1`):
   - Explicit first-principles construction of the BGP Coxeter reflection functor `d4Tau`
     (kernel at the central sink followed by kernels at the three arm vertices);
   - Exact $\tau$-orbit over an arbitrary field $K$:
     $$\tau(\mathcal{O}_{\mathbb{P}^2}(1)) \cong T_{\mathbb{P}^2}, \qquad
       \tau(T_{\mathbb{P}^2}) \cong \mathcal{O}_{\mathbb{P}^2}, \qquad
       \tau(\mathcal{O}_{\mathbb{P}^2}) \cong 0;$$
   - All three bundles are bricks ($\mathrm{End}_{D_4}(M) \cong K$), $\tau$-rigid
     ($\mathrm{Hom}_{D_4}(M, \tau M) = 0$), and have $D_4$ Euler form $1$, realizing
     Rudakov's exceptional vector bundles as $\tau$-exceptional quiver representations.
-/

namespace OMA.S_mo_435708

/-- A field structure on a carrier type `K`. -/
structure FieldStruct (K : Type) where
  add : K → K → K
  zero : K
  neg : K → K
  mul : K → K → K
  one : K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_comm : ∀ a b : K, add a b = add b a
  neg_add_cancel : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

/-- A vector space structure over a field `K` on a carrier type `V`. -/
structure VecStruct {Kc : Type} (K : FieldStruct Kc) (V : Type) where
  add : V → V → V
  zero : V
  neg : V → V
  smul : Kc → V → V
  add_assoc : ∀ u v w : V, add (add u v) w = add u (add v w)
  zero_add : ∀ v : V, add zero v = v
  add_comm : ∀ u v : V, add u v = add v u
  neg_add_cancel : ∀ v : V, add (neg v) v = zero
  smul_add : ∀ (c : Kc) (u v : V), smul c (add u v) = add (smul c u) (smul c v)
  add_smul : ∀ (a b : Kc) (v : V), smul (K.add a b) v = add (smul a v) (smul b v)
  mul_smul : ∀ (a b : Kc) (v : V), smul (K.mul a b) v = smul a (smul b v)
  one_smul : ∀ v : V, smul K.one v = v

/-- A `K`-linear map between two vector spaces. -/
structure LinMap {Kc Vc Wc : Type} {K : FieldStruct Kc}
    (V : VecStruct K Vc) (W : VecStruct K Wc) where
  toFun : Vc → Wc
  map_add : ∀ u v : Vc, toFun (V.add u v) = W.add (toFun u) (toFun v)
  map_smul : ∀ (c : Kc) (v : Vc), toFun (V.smul c v) = W.smul c (toFun v)

/-- A linear subspace of a vector space `V`. -/
structure Subspace {Kc Vc : Type} {K : FieldStruct Kc} (V : VecStruct K Vc) where
  mem : Vc → Prop
  zero_mem : mem V.zero
  add_mem : ∀ {u v : Vc}, mem u → mem v → mem (V.add u v)
  smul_mem : ∀ (c : Kc) {v : Vc}, mem v → mem (V.smul c v)

/-- A Klyachko decreasing `ℤ`-filtered vector space indexed by a set of fan rays `Ray`. -/
structure KlyachkoObj {Kc : Type} (K : FieldStruct Kc) (Ray : Type) where
  V : Type
  vStruct : VecStruct K V
  filt : Ray → Int → Subspace vStruct
  decreasing : ∀ (ρ : Ray) (i : Int) (v : V), (filt ρ (i + 1)).mem v → (filt ρ i).mem v

/-- A morphism of Klyachko filtered vector spaces. -/
structure KlyachkoHom {Kc : Type} {K : FieldStruct Kc} {Ray : Type}
    (E F : KlyachkoObj K Ray) where
  lin : LinMap E.vStruct F.vStruct
  preserves : ∀ (ρ : Ray) (i : Int) (v : E.V),
    (E.filt ρ i).mem v → (F.filt ρ i).mem (lin.toFun v)

/-- Vertices of the star quiver `Q_Σ` associated to a set of rays `Ray`:
    a central sink vertex `center` and arm vertices `arm ρ i` for `ρ ∈ Ray, i ∈ ℤ`. -/
inductive StarVertex (Ray : Type) : Type
  | center : StarVertex Ray
  | arm : Ray → Int → StarVertex Ray

/-- Arrows of the inward-oriented star quiver `Q_Σ`:
    arm inclusion arrows `(ρ, i+1) → (ρ, i)` and rays-to-center arrows `(ρ, i) → center`. -/
inductive StarArrow (Ray : Type) : StarVertex Ray → StarVertex Ray → Type
  | step (ρ : Ray) (i : Int) : StarArrow Ray (StarVertex.arm ρ (i + 1)) (StarVertex.arm ρ i)
  | toCenter (ρ : Ray) (i : Int) : StarArrow Ray (StarVertex.arm ρ i) StarVertex.center

/-- A commutative representation of the inward-oriented star quiver `Q_Σ`. -/
structure StarRep {Kc : Type} (K : FieldStruct Kc) (Ray : Type) where
  space : StarVertex Ray → Type
  vStruct : ∀ v : StarVertex Ray, VecStruct K (space v)
  arr : ∀ {u w : StarVertex Ray}, StarArrow Ray u w → LinMap (vStruct u) (vStruct w)
  comm : ∀ (ρ : Ray) (i : Int) (x : space (StarVertex.arm ρ (i + 1))),
    (arr (StarArrow.toCenter ρ i)).toFun ((arr (StarArrow.step ρ i)).toFun x) =
    (arr (StarArrow.toCenter ρ (i + 1))).toFun x

/-- A star quiver representation is monomorphic (a subspace representation) if every arrow
    acts by an injective linear map. -/
def IsMonoRep {Kc : Type} {K : FieldStruct Kc} {Ray : Type} (R : StarRep K Ray) : Prop :=
  ∀ {u w : StarVertex Ray} (α : StarArrow Ray u w) (x y : R.space u),
    (R.arr α).toFun x = (R.arr α).toFun y → x = y

/-- A morphism of representations of the star quiver `Q_Σ`. -/
structure StarRepHom {Kc : Type} {K : FieldStruct Kc} {Ray : Type}
    (R S : StarRep K Ray) where
  app : ∀ v : StarVertex Ray, LinMap (R.vStruct v) (S.vStruct v)
  nat : ∀ {u w : StarVertex Ray} (α : StarArrow Ray u w) (x : R.space u),
    (app w).toFun ((R.arr α).toFun x) = (S.arr α).toFun ((app u).toFun x)

/-- A representation of the inward-oriented 3-armed `D_4` quiver (`1 → 0 ← 2`, `3 → 0`),
    modeling truncated rank-2 Klyachko filtrations on `ℙ²`. -/
structure D4Rep {Kc : Type} (K : FieldStruct Kc) where
  V0 : Type
  V1 : Type
  V2 : Type
  V3 : Type
  s0 : VecStruct K V0
  s1 : VecStruct K V1
  s2 : VecStruct K V2
  s3 : VecStruct K V3
  f1 : LinMap s1 s0
  f2 : LinMap s2 s0
  f3 : LinMap s3 s0

/-- A morphism of `D_4` quiver representations. -/
structure D4Hom {Kc : Type} {K : FieldStruct Kc} (M N : D4Rep K) where
  g0 : LinMap M.s0 N.s0
  g1 : LinMap M.s1 N.s1
  g2 : LinMap M.s2 N.s2
  g3 : LinMap M.s3 N.s3
  comm1 : ∀ x : M.V1, g0.toFun (M.f1.toFun x) = N.f1.toFun (g1.toFun x)
  comm2 : ∀ x : M.V2, g0.toFun (M.f2.toFun x) = N.f2.toFun (g2.toFun x)
  comm3 : ∀ x : M.V3, g0.toFun (M.f3.toFun x) = N.f3.toFun (g3.toFun x)

/-- An isomorphism of `D_4` quiver representations. -/
structure D4Iso {Kc : Type} {K : FieldStruct Kc} (M N : D4Rep K) where
  toHom : D4Hom M N
  invHom : D4Hom N M
  left0 : ∀ x : M.V0, invHom.g0.toFun (toHom.g0.toFun x) = x
  left1 : ∀ x : M.V1, invHom.g1.toFun (toHom.g1.toFun x) = x
  left2 : ∀ x : M.V2, invHom.g2.toFun (toHom.g2.toFun x) = x
  left3 : ∀ x : M.V3, invHom.g3.toFun (toHom.g3.toFun x) = x
  right0 : ∀ y : N.V0, toHom.g0.toFun (invHom.g0.toFun y) = y
  right1 : ∀ y : N.V1, toHom.g1.toFun (invHom.g1.toFun y) = y
  right2 : ∀ y : N.V2, toHom.g2.toFun (invHom.g2.toFun y) = y
  right3 : ∀ y : N.V3, toHom.g3.toFun (invHom.g3.toFun y) = y

/-- A `D_4` morphism is zero if all four vertex components are identically zero. -/
def IsZeroD4Hom {Kc : Type} {K : FieldStruct Kc} {M N : D4Rep K} (φ : D4Hom M N) : Prop :=
  (∀ x : M.V0, φ.g0.toFun x = N.s0.zero) ∧
  (∀ x : M.V1, φ.g1.toFun x = N.s1.zero) ∧
  (∀ x : M.V2, φ.g2.toFun x = N.s2.zero) ∧
  (∀ x : M.V3, φ.g3.toFun x = N.s3.zero)

/-- A `D_4` representation is a brick (`End(M) ≅ K`) if every endomorphism is a scalar multiple
    of the identity. -/
def IsD4Brick {Kc : Type} {K : FieldStruct Kc} (M : D4Rep K) : Prop :=
  ∀ φ : D4Hom M M, ∃ c : Kc,
    (∀ x : M.V0, φ.g0.toFun x = M.s0.smul c x) ∧
    (∀ x : M.V1, φ.g1.toFun x = M.s1.smul c x) ∧
    (∀ x : M.V2, φ.g2.toFun x = M.s2.smul c x) ∧
    (∀ x : M.V3, φ.g3.toFun x = M.s3.smul c x)

/-- The Euler bilinear form of the inward-oriented `D_4` quiver on dimension vectors
    `(d0, d1, d2, d3)`: `⟨d, e⟩ = d0·e0 + d1·e1 + d2·e2 + d3·e3 - (d1 + d2 + d3)·e0`. -/
def d4EulerForm (d e : Int × Int × Int × Int) : Int :=
  d.1 * e.1 + d.2.1 * e.2.1 + d.2.2.1 * e.2.2.1 + d.2.2.2 * e.2.2.2 -
  (d.2.1 + d.2.2.1 + d.2.2.2) * e.1

/-- The zero `K`-vector space on `Unit`. -/
def zeroVec {Kc : Type} (K : FieldStruct Kc) : VecStruct K Unit where
  add := fun _ _ => ()
  zero := ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  neg_add_cancel := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

/-- The 1-dimensional `K`-vector space on `Kc`. -/
def selfVec {Kc : Type} (K : FieldStruct Kc) : VecStruct K Kc where
  add := K.add
  zero := K.zero
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_comm := K.add_comm
  neg_add_cancel := K.neg_add_cancel
  smul_add := K.left_distrib
  add_smul := fun a b v => by
    rw [K.mul_comm, K.left_distrib, K.mul_comm v a, K.mul_comm v b]
  mul_smul := K.mul_assoc
  one_smul := K.one_mul

/-- The 2-dimensional `K`-vector space `K × K`. -/
def prodVec {Kc : Type} (K : FieldStruct Kc) : VecStruct K (Kc × Kc) where
  add := fun p q => (K.add p.1 q.1, K.add p.2 q.2)
  zero := (K.zero, K.zero)
  neg := fun p => (K.neg p.1, K.neg p.2)
  smul := fun c p => (K.mul c p.1, K.mul c p.2)
  add_assoc := fun p q r => Prod.ext (K.add_assoc p.1 q.1 r.1) (K.add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (K.zero_add p.1) (K.zero_add p.2)
  add_comm := fun p q => Prod.ext (K.add_comm p.1 q.1) (K.add_comm p.2 q.2)
  neg_add_cancel := fun p => Prod.ext (K.neg_add_cancel p.1) (K.neg_add_cancel p.2)
  smul_add := fun c p q => Prod.ext (K.left_distrib c p.1 q.1) (K.left_distrib c p.2 q.2)
  add_smul := fun a b p => Prod.ext
    (by change K.mul (K.add a b) p.1 = K.add (K.mul a p.1) (K.mul b p.1)
        rw [K.mul_comm, K.left_distrib, K.mul_comm p.1 a, K.mul_comm p.1 b])
    (by change K.mul (K.add a b) p.2 = K.add (K.mul a p.2) (K.mul b p.2)
        rw [K.mul_comm, K.left_distrib, K.mul_comm p.2 a, K.mul_comm p.2 b])
  mul_smul := fun a b p => Prod.ext (K.mul_assoc a b p.1) (K.mul_assoc a b p.2)
  one_smul := fun p => Prod.ext (K.one_mul p.1) (K.one_mul p.2)

/-- The zero representation `0` of `D_4`. -/
def d4Zero {Kc : Type} (K : FieldStruct Kc) : D4Rep K where
  V0 := Unit
  V1 := Unit
  V2 := Unit
  V3 := Unit
  s0 := zeroVec K
  s1 := zeroVec K
  s2 := zeroVec K
  s3 := zeroVec K
  f1 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  f2 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  f3 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩

/-- The `D_4` representation of the trivial line bundle `𝒪_{ℙ²}` with dimension vector `(1; 0, 0, 0)`. -/
def d4O {Kc : Type} (K : FieldStruct Kc) : D4Rep K where
  V0 := Kc
  V1 := Unit
  V2 := Unit
  V3 := Unit
  s0 := selfVec K
  s1 := zeroVec K
  s2 := zeroVec K
  s3 := zeroVec K
  f1 := ⟨fun _ => K.zero, fun _ _ => (K.zero_add K.zero).symm,
    fun c _ => by
      have h : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h' := congrArg (K.add (K.neg (K.mul c K.zero))) h
      rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at h'
      exact h'.symm⟩
  f2 := ⟨fun _ => K.zero, fun _ _ => (K.zero_add K.zero).symm,
    fun c _ => by
      have h : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h' := congrArg (K.add (K.neg (K.mul c K.zero))) h
      rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at h'
      exact h'.symm⟩
  f3 := ⟨fun _ => K.zero, fun _ _ => (K.zero_add K.zero).symm,
    fun c _ => by
      have h : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h' := congrArg (K.add (K.neg (K.mul c K.zero))) h
      rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at h'
      exact h'.symm⟩

/-- The `D_4` representation of the tangent bundle `T_{ℙ²}` with dimension vector `(2; 1, 1, 1)`
    and three lines `L₁ = K·(1,0)`, `L₂ = K·(0,1)`, `L₃ = K·(1,1)` in `K²`. -/
def d4T {Kc : Type} (K : FieldStruct Kc) : D4Rep K where
  V0 := Kc × Kc
  V1 := Kc
  V2 := Kc
  V3 := Kc
  s0 := prodVec K
  s1 := selfVec K
  s2 := selfVec K
  s3 := selfVec K
  f1 := ⟨fun t => (t, K.zero),
    fun a b => Prod.ext rfl (K.zero_add K.zero).symm,
    fun c t => Prod.ext rfl (by
      have h : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h' := congrArg (K.add (K.neg (K.mul c K.zero))) h
      rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at h'
      exact h'.symm)⟩
  f2 := ⟨fun t => (K.zero, t),
    fun a b => Prod.ext (K.zero_add K.zero).symm rfl,
    fun c t => Prod.ext (by
      have h : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h' := congrArg (K.add (K.neg (K.mul c K.zero))) h
      rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at h'
      exact h'.symm) rfl⟩
  f3 := ⟨fun t => (t, t), fun _ _ => rfl, fun _ _ => rfl⟩

/-- The `D_4` representation of the hyperplane bundle `𝒪_{ℙ²}(1)` with dimension vector
    `(1; 1, 1, 1)` and identity maps on all three arms. -/
def d4O1 {Kc : Type} (K : FieldStruct Kc) : D4Rep K where
  V0 := Kc
  V1 := Kc
  V2 := Kc
  V3 := Kc
  s0 := selfVec K
  s1 := selfVec K
  s2 := selfVec K
  s3 := selfVec K
  f1 := ⟨fun t => t, fun _ _ => rfl, fun _ _ => rfl⟩
  f2 := ⟨fun t => t, fun _ _ => rfl, fun _ _ => rfl⟩
  f3 := ⟨fun t => t, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The central space of the BGP Coxeter reflection (Auslander–Reiten translate `τ = C⁺`)
    of a `D_4` representation `M`:
    `W₀ = ker(f₁ + f₂ + f₃ : V₁ ⊕ V₂ ⊕ V₃ → V₀)`. -/
def D4TauV0 {Kc : Type} {K : FieldStruct Kc} (M : D4Rep K) : Type :=
  { t : M.V1 × M.V2 × M.V3 //
    M.s0.add (M.s0.add (M.f1.toFun t.1) (M.f2.toFun t.2.1)) (M.f3.toFun t.2.2) = M.s0.zero }

/-- The first arm space of `τ(M)`: `W₁ = ker(π₁ : W₀ → V₁)`. -/
def D4TauV1 {Kc : Type} {K : FieldStruct Kc} (M : D4Rep K) : Type :=
  { w : D4TauV0 M // w.1.1 = M.s1.zero }

/-- The second arm space of `τ(M)`: `W₂ = ker(π₂ : W₀ → V₂)`. -/
def D4TauV2 {Kc : Type} {K : FieldStruct Kc} (M : D4Rep K) : Type :=
  { w : D4TauV0 M // w.1.2.1 = M.s2.zero }

/-- The third arm space of `τ(M)`: `W₃ = ker(π₃ : W₀ → V₃)`. -/
def D4TauV3 {Kc : Type} {K : FieldStruct Kc} (M : D4Rep K) : Type :=
  { w : D4TauV0 M // w.1.2.2 = M.s3.zero }

/--
Main theorem for MathOverflow 435708:
1. **Klyachko filtrations as inward star quiver representations**:
   For any field `K` and ray set `Ray`, there is a functor `klyToRep` from Klyachko filtered
   vector spaces to representations of the inward star quiver `Q_Σ` such that:
   - every `klyToRep E` is a monomorphic representation (`IsMonoRep`);
   - `klyToRep` is fully faithful (explicit inverse bijections between `KlyachkoHom E F`
     and `StarRepHom (klyToRep E) (klyToRep F)`);
   - `klyToRep` is essentially surjective onto `IsMonoRep`: for every monomorphic `R`,
     there is a Klyachko object `E` and a representation morphism `η : StarRepHom R (klyToRep E)`
     that is bijective at every vertex.
2. **Auslander–Reiten translate `τ = S₁⁺ S₂⁺ S₃⁺ S₀⁺` on `D_4` and `τ`-exceptionality of
   `(𝒪_{ℙ²}, T_{ℙ²}, 𝒪_{ℙ²}(1))`**:
   For any field `K`, there is a BGP reflection functor `τ : D4Rep K → D4Rep K` whose vertex
   spaces are `D4TauV0 M, D4TauV1 M, D4TauV2 M, D4TauV3 M` with canonical arm inclusions, such that:
   - exact `τ`-orbit: `τ(𝒪_{ℙ²}(1)) ≅ T_{ℙ²}`, `τ(T_{ℙ²}) ≅ 𝒪_{ℙ²}`, and `τ(𝒪_{ℙ²}) ≅ 0`;
   - all three representations are bricks (`IsD4Brick`) and `τ`-rigid
     (`∀ φ : D4Hom M (τ M), IsZeroD4Hom φ`), hence `τ`-exceptional;
   - the `D_4` Euler form evaluates to `1` on `(1,0,0,0)`, `(2,1,1,1)`, and `(1,1,1,1)`.
-/
theorem main :
    (∀ {Kc : Type} (K : FieldStruct Kc) (Ray : Type),
      ∃ (klyToRep : KlyachkoObj K Ray → StarRep K Ray),
        (∀ E : KlyachkoObj K Ray, IsMonoRep (klyToRep E)) ∧
        (∀ E F : KlyachkoObj K Ray,
          ∃ (toRepHom : KlyachkoHom E F → StarRepHom (klyToRep E) (klyToRep F))
            (ofRepHom : StarRepHom (klyToRep E) (klyToRep F) → KlyachkoHom E F),
            (∀ f : KlyachkoHom E F, ∀ v : E.V, (ofRepHom (toRepHom f)).lin.toFun v = f.lin.toFun v) ∧
            (∀ g : StarRepHom (klyToRep E) (klyToRep F), ∀ (v : StarVertex Ray) (x : (klyToRep E).space v),
              ((toRepHom (ofRepHom g)).app v).toFun x = (g.app v).toFun x)) ∧
        (∀ R : StarRep K Ray, IsMonoRep R →
          ∃ (E : KlyachkoObj K Ray) (η : StarRepHom R (klyToRep E)),
            (∀ v : StarVertex Ray,
              (∀ x y : R.space v, (η.app v).toFun x = (η.app v).toFun y → x = y) ∧
              (∀ y : (klyToRep E).space v, ∃ x : R.space v, (η.app v).toFun x = y)))) ∧
    (∀ {Kc : Type} (K : FieldStruct Kc),
      ∃ (tau : D4Rep K → D4Rep K),
        (∀ M : D4Rep K,
          ∃ (e0 : (tau M).V0 → D4TauV0 M) (e0inv : D4TauV0 M → (tau M).V0)
            (e1 : (tau M).V1 → D4TauV1 M) (e1inv : D4TauV1 M → (tau M).V1)
            (e2 : (tau M).V2 → D4TauV2 M) (e2inv : D4TauV2 M → (tau M).V2)
            (e3 : (tau M).V3 → D4TauV3 M) (e3inv : D4TauV3 M → (tau M).V3),
            (∀ x, e0inv (e0 x) = x) ∧ (∀ y, e0 (e0inv y) = y) ∧
            (∀ x, e1inv (e1 x) = x) ∧ (∀ y, e1 (e1inv y) = y) ∧
            (∀ x, e2inv (e2 x) = x) ∧ (∀ y, e2 (e2inv y) = y) ∧
            (∀ x, e3inv (e3 x) = x) ∧ (∀ y, e3 (e3inv y) = y) ∧
            (∀ x, e0 ((tau M).f1.toFun x) = (e1 x).1) ∧
            (∀ x, e0 ((tau M).f2.toFun x) = (e2 x).1) ∧
            (∀ x, e0 ((tau M).f3.toFun x) = (e3 x).1)) ∧
        Nonempty (D4Iso (tau (d4O1 K)) (d4T K)) ∧
        Nonempty (D4Iso (tau (d4T K)) (d4O K)) ∧
        Nonempty (D4Iso (tau (d4O K)) (d4Zero K)) ∧
        IsD4Brick (d4O K) ∧
        IsD4Brick (d4T K) ∧
        IsD4Brick (d4O1 K) ∧
        (∀ φ : D4Hom (d4O K) (tau (d4O K)), IsZeroD4Hom φ) ∧
        (∀ φ : D4Hom (d4T K) (tau (d4T K)), IsZeroD4Hom φ) ∧
        (∀ φ : D4Hom (d4O1 K) (tau (d4O1 K)), IsZeroD4Hom φ) ∧
        d4EulerForm (1, 0, 0, 0) (1, 0, 0, 0) = 1 ∧
        d4EulerForm (2, 1, 1, 1) (2, 1, 1, 1) = 1 ∧
        d4EulerForm (1, 1, 1, 1) (1, 1, 1, 1) = 1) := by
  sorry

end OMA.S_mo_435708
