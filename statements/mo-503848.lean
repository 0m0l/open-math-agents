import Mathlib.Init

/-!
# Hochschild (Co)homology and Semiorthogonal Decompositions (MathOverflow 503848)

For a $k$-linear category $\mathcal{C} = \langle \mathcal{A}, \mathcal{B} \rangle_\phi$
obtained as the upper-triangular (semiorthogonal) gluing of two $k$-linear categories
$\mathcal{A}$ and $\mathcal{B}$ along an $\mathcal{A}$-$\mathcal{B}$-bimodule $\phi$
(so $\mathrm{Hom}_{\mathcal{C}}(B, A) = 0$ and $\mathrm{Hom}_{\mathcal{C}}(A, B) = \phi(A, B)$):

1. **Diagonal bimodule short exact sequence**: the extended gluing bimodule $\tilde{\phi}$
   embeds as a sub-bimodule of $\Delta_{\mathcal{C}}$ with quotient
   $\tilde{\Delta}_{\mathcal{A}} \oplus \tilde{\Delta}_{\mathcal{B}}$.
2. **Additivity of Hochschild homology**: the cyclic bar subcomplex
   $C_\bullet(\mathcal{C}, \tilde{\phi})$ vanishes identically, and the canonical chain maps
   yield strict chain isomorphisms $C_\bullet(\mathcal{C}) \cong C_\bullet(\mathcal{A}) \oplus C_\bullet(\mathcal{B})$,
   inducing canonical $k$-module isomorphisms
   $$HH_n(\mathcal{C}) \cong HH_n(\mathcal{A}) \oplus HH_n(\mathcal{B}) \qquad (\forall n \in \mathbb{N}).$$
3. **Cochain short exact sequence and shifted bimodule-Hom identification**:
   the Hochschild cochain complexes sit in a short exact sequence
   $$0 \longrightarrow C^\bullet(\mathcal{C}, \tilde{\phi}) \xrightarrow{\;\iota_*\;} C^\bullet(\mathcal{C}) \xrightarrow{\;\pi_*\;} C^\bullet(\mathcal{A}) \oplus C^\bullet(\mathcal{B}) \longrightarrow 0,$$
   with $C^0(\mathcal{C}, \tilde{\phi}) = 0$ and a strict shifted chain isomorphism
   $C^{\bullet+1}(\mathcal{C}, \tilde{\phi}) \cong \mathrm{BarHom}^\bullet_{\mathcal{A}\text{-}\mathcal{B}}(\phi, \phi)$.
4. **Distinguished triangle / long exact sequence in Hochschild cohomology**:
   the connecting homomorphism $\delta^n : HH^n(\mathcal{A}) \oplus HH^n(\mathcal{B}) \to \mathrm{Ext}^n_{\mathcal{A}\text{-}\mathcal{B}}(\phi, \phi)$
   fits into an exact sequence for every $n \in \mathbb{N}$:
   $$0 \to HH^0(\mathcal{C}) \xrightarrow{\pi^{*,0}} HH^0(\mathcal{A}) \oplus HH^0(\mathcal{B}) \xrightarrow{\delta^0} \mathrm{Ext}^0(\phi, \phi) \xrightarrow{j^{*,0}} HH^1(\mathcal{C}) \to \cdots$$
   $$\cdots \to HH^n(\mathcal{C}) \xrightarrow{\pi^{*,n}} HH^n(\mathcal{A}) \oplus HH^n(\mathcal{B}) \xrightarrow{\delta^n} \mathrm{Ext}^n(\phi, \phi) \xrightarrow{j^{*,n}} HH^{n+1}(\mathcal{C}) \xrightarrow{\pi^{*,n+1}} \cdots$$
   where $\delta^0(z_A, z_B)(m) = m \cdot z_B - z_A \cdot m$ is the difference of right and left center actions.
5. **Orthogonal splitting vs. non-additivity witness**: when $\phi = 0$,
   $HH^n(\mathcal{C}) \cong HH^n(\mathcal{A}) \oplus HH^n(\mathcal{B})$ for all $n$;
   conversely, for the upper-triangular $A_2$ gluing $T_2(\mathbb{Z}) = \langle \mathbb{Z}, \mathbb{Z} \rangle_{\mathbb{Z}}$,
   $HH_0(T_2(\mathbb{Z})) \cong \mathbb{Z} \oplus \mathbb{Z}$ whereas
   $HH^0(T_2(\mathbb{Z})) \cong \mathbb{Z}$ with $\delta^0 : \mathbb{Z} \oplus \mathbb{Z} \to \mathbb{Z}$
   surjective, showing that $HH^\bullet$ is genuinely non-additive whenever the gluing bimodule
   acts non-trivially.
-/

namespace OMA.S_mo_503848

/-! ## 1. Commutative Rings, Modules, and Linear Categories -/

/-- A commutative ring with identity. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- The ring of integers `ℤ`. -/
def intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add

/-- A module over a commutative ring `k`. -/
structure ModData (k : CommRingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (k.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (k.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul k.one a = a

/-- Subtraction in a `k`-module. -/
def ModData.sub {k : CommRingData} (M : ModData k) (a b : M.Carrier) : M.Carrier :=
  M.add a (M.neg b)

/-- Sign scaling `(-1)^n • x` in a `k`-module. -/
def ModData.signSmul {k : CommRingData} (M : ModData k) (n : Nat) (x : M.Carrier) : M.Carrier :=
  if n % 2 = 0 then x else M.neg x

/-- Finite sum `∑_{i < n} f i` in a `k`-module. -/
def ModData.finSum {k : CommRingData} (M : ModData k) : (n : Nat) → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (M.finSum n (fun i => f i.castSucc)) (f (Fin.last n))

private structure ModLaws {k : CommRingData} (M : ModData k) : Type where
  add_zero : ∀ x, M.add x M.zero = x
  neg_add_cancel : ∀ x, M.add (M.neg x) x = M.zero
  zero_eq_add_self : ∀ x, M.add x x = x → x = M.zero
  neg_unique : ∀ x y, M.add x y = M.zero → y = M.neg x
  neg_neg : ∀ x, M.neg (M.neg x) = x
  neg_add : ∀ x y, M.neg (M.add x y) = M.add (M.neg x) (M.neg y)
  smul_zero : ∀ r, M.smul r M.zero = M.zero
  smul_neg : ∀ r x, M.smul r (M.neg x) = M.neg (M.smul r x)

private def modLaws {k : CommRingData} (M : ModData k) : ModLaws M :=
  have add_zero : ∀ x, M.add x M.zero = x := fun x => by rw [M.add_comm, M.zero_add]
  have neg_add_cancel : ∀ x, M.add (M.neg x) x = M.zero := fun x => by rw [M.add_comm, M.add_neg]
  have zero_eq_add_self : ∀ x, M.add x x = x → x = M.zero := fun x h => by
    have h1 := congrArg (fun t => M.add t (M.neg x)) h
    rw [M.add_assoc, M.add_neg, add_zero] at h1
    exact h1
  have neg_unique : ∀ x y, M.add x y = M.zero → y = M.neg x := fun x y h => by
    have h1 := congrArg (M.add (M.neg x)) h
    rw [← M.add_assoc, neg_add_cancel, M.zero_add, add_zero] at h1
    exact h1
  have neg_neg : ∀ x, M.neg (M.neg x) = x := fun x =>
    (neg_unique (M.neg x) x (neg_add_cancel x)).symm
  have neg_add : ∀ x y, M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := fun x y => by
    symm
    apply neg_unique
    calc
      M.add (M.add x y) (M.add (M.neg x) (M.neg y))
        = M.add x (M.add y (M.add (M.neg x) (M.neg y))) := M.add_assoc _ _ _
      _ = M.add x (M.add (M.neg x) (M.add y (M.neg y))) := by
          rw [← M.add_assoc y (M.neg x), M.add_comm y (M.neg x), M.add_assoc]
      _ = M.add x (M.add (M.neg x) M.zero) := by rw [M.add_neg]
      _ = M.add x (M.neg x) := by rw [add_zero]
      _ = M.zero := M.add_neg x
  have smul_zero : ∀ r, M.smul r M.zero = M.zero := fun r => by
    apply zero_eq_add_self
    rw [← M.smul_add, M.zero_add]
  have smul_neg : ∀ r x, M.smul r (M.neg x) = M.neg (M.smul r x) := fun r x => by
    apply neg_unique
    rw [← M.smul_add, M.add_neg, smul_zero]
  ⟨add_zero, neg_add_cancel, zero_eq_add_self, neg_unique, neg_neg, neg_add, smul_zero, smul_neg⟩

/-- The zero `k`-module. -/
def zeroMod (k : CommRingData) : ModData k where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

/-- The regular `k`-module `k`. -/
def selfMod (k : CommRingData) : ModData k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_neg := k.add_neg
  smul_add := k.mul_add
  add_smul r s a := by
    rw [k.mul_comm, k.mul_add, k.mul_comm a r, k.mul_comm a s]
  mul_smul := k.mul_assoc
  one_smul := k.one_mul

/-- Direct sum `M ⊕ N` of two `k`-modules. -/
def prodMod {k : CommRingData} (M N : ModData k) : ModData k where
  Carrier := M.Carrier × N.Carrier
  zero := (M.zero, N.zero)
  add x y := (M.add x.1 y.1, N.add x.2 y.2)
  neg x := (M.neg x.1, N.neg x.2)
  smul r x := (M.smul r x.1, N.smul r x.2)
  add_assoc _ _ _ := Prod.ext (M.add_assoc _ _ _) (N.add_assoc _ _ _)
  add_comm _ _ := Prod.ext (M.add_comm _ _) (N.add_comm _ _)
  zero_add _ := Prod.ext (M.zero_add _) (N.zero_add _)
  add_neg _ := Prod.ext (M.add_neg _) (N.add_neg _)
  smul_add _ _ _ := Prod.ext (M.smul_add _ _ _) (N.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (M.add_smul _ _ _) (N.add_smul _ _ _)
  mul_smul _ _ _ := Prod.ext (M.mul_smul _ _ _) (N.mul_smul _ _ _)
  one_smul _ := Prod.ext (M.one_smul _) (N.one_smul _)

/-- A `k`-linear map between `k`-modules. -/
structure LinMap {k : CommRingData} (M N : ModData k) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ a b, toFun (M.add a b) = N.add (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (M.smul r a) = N.smul r (toFun a)

private structure LinMapLaws {k : CommRingData} {M N : ModData k} (f : LinMap M N) : Type where
  map_zero : f.toFun M.zero = N.zero
  map_neg : ∀ x, f.toFun (M.neg x) = N.neg (f.toFun x)

private def linMapLaws {k : CommRingData} {M N : ModData k} (f : LinMap M N) : LinMapLaws f :=
  have map_zero : f.toFun M.zero = N.zero := by
    apply (modLaws N).zero_eq_add_self
    rw [← f.map_add, M.zero_add]
  have map_neg : ∀ x, f.toFun (M.neg x) = N.neg (f.toFun x) := fun x => by
    apply (modLaws N).neg_unique
    rw [← f.map_add, M.add_neg, map_zero]
  ⟨map_zero, map_neg⟩

/-- A `k`-linear isomorphism between `k`-modules. -/
structure LinEquiv {k : CommRingData} (M N : ModData k) where
  toMap : LinMap M N
  invMap : LinMap N M
  left_inv : ∀ x, invMap.toFun (toMap.toFun x) = x
  right_inv : ∀ y, toMap.toFun (invMap.toFun y) = y

/-- A `k`-linear category (in diagrammatic composition order `seq : Hom(x,y) → Hom(y,z) → Hom(x,z)`). -/
structure LinearCat (k : CommRingData) where
  Obj : Type
  hom : Obj → Obj → ModData k
  id : (x : Obj) → (hom x x).Carrier
  seq : {x y z : Obj} → (hom x y).Carrier → (hom y z).Carrier → (hom x z).Carrier
  seq_assoc : ∀ {w x y z} (f : (hom w x).Carrier) (g : (hom x y).Carrier) (h : (hom y z).Carrier),
    seq (seq f g) h = seq f (seq g h)
  id_seq : ∀ {x y} (f : (hom x y).Carrier), seq (id x) f = f
  seq_id : ∀ {x y} (f : (hom x y).Carrier), seq f (id y) = f
  seq_add_left : ∀ {x y z} (f₁ f₂ : (hom x y).Carrier) (g : (hom y z).Carrier),
    seq ((hom x y).add f₁ f₂) g = (hom x z).add (seq f₁ g) (seq f₂ g)
  seq_add_right : ∀ {x y z} (f : (hom x y).Carrier) (g₁ g₂ : (hom y z).Carrier),
    seq f ((hom y z).add g₁ g₂) = (hom x z).add (seq f g₁) (seq f g₂)
  seq_smul_left : ∀ {x y z} (r : k.Carrier) (f : (hom x y).Carrier) (g : (hom y z).Carrier),
    seq ((hom x y).smul r f) g = (hom x z).smul r (seq f g)
  seq_smul_right : ∀ {x y z} (r : k.Carrier) (f : (hom x y).Carrier) (g : (hom y z).Carrier),
    seq f ((hom y z).smul r g) = (hom x z).smul r (seq f g)

/-- The one-object `k`-linear category corresponding to the ring `k`. -/
def ringCat (k : CommRingData) : LinearCat k where
  Obj := Unit
  hom _ _ := selfMod k
  id _ := k.one
  seq := k.mul
  seq_assoc := k.mul_assoc
  id_seq := k.one_mul
  seq_id a := (k.mul_comm a k.one).trans (k.one_mul a)
  seq_add_left f₁ f₂ g := by
    have h1 : k.mul (k.add f₁ f₂) g = k.mul g (k.add f₁ f₂) := k.mul_comm _ _
    have h2 : k.mul g (k.add f₁ f₂) = k.add (k.mul g f₁) (k.mul g f₂) := k.mul_add _ _ _
    rw [k.mul_comm g f₁, k.mul_comm g f₂] at h2
    exact h1.trans h2
  seq_add_right := k.mul_add
  seq_smul_left := k.mul_assoc
  seq_smul_right r f g := by
    have h1 : k.mul f (k.mul r g) = k.mul (k.mul f r) g := (k.mul_assoc f r g).symm
    have h2 : k.mul (k.mul f r) g = k.mul (k.mul r f) g := congrArg (fun t => k.mul t g) (k.mul_comm f r)
    exact (h1.trans h2).trans (k.mul_assoc r f g)

/-- An `A`-`B`-bimodule (a `k`-bilinear functor `A^op × B → Mod_k`). -/
structure Bimodule {k : CommRingData} (A B : LinearCat k) where
  hom : A.Obj → B.Obj → ModData k
  actL : {a₁ a₂ : A.Obj} → {b : B.Obj} →
    (A.hom a₁ a₂).Carrier → (hom a₂ b).Carrier → (hom a₁ b).Carrier
  actR : {a : A.Obj} → {b₁ b₂ : B.Obj} →
    (hom a b₁).Carrier → (B.hom b₁ b₂).Carrier → (hom a b₂).Carrier
  actL_id : ∀ {a b} (m : (hom a b).Carrier), actL (A.id a) m = m
  actR_id : ∀ {a b} (m : (hom a b).Carrier), actR m (B.id b) = m
  actL_seq : ∀ {a₁ a₂ a₃ b} (f : (A.hom a₁ a₂).Carrier) (g : (A.hom a₂ a₃).Carrier)
    (m : (hom a₃ b).Carrier), actL (A.seq f g) m = actL f (actL g m)
  actR_seq : ∀ {a b₁ b₂ b₃} (m : (hom a b₁).Carrier) (f : (B.hom b₁ b₂).Carrier)
    (g : (B.hom b₂ b₃).Carrier), actR m (B.seq f g) = actR (actR m f) g
  actL_actR : ∀ {a₁ a₂ b₁ b₂} (f : (A.hom a₁ a₂).Carrier) (m : (hom a₂ b₁).Carrier)
    (g : (B.hom b₁ b₂).Carrier), actR (actL f m) g = actL f (actR m g)
  actL_add_left : ∀ {a₁ a₂ b} (f₁ f₂ : (A.hom a₁ a₂).Carrier) (m : (hom a₂ b).Carrier),
    actL ((A.hom a₁ a₂).add f₁ f₂) m = (hom a₁ b).add (actL f₁ m) (actL f₂ m)
  actL_add_right : ∀ {a₁ a₂ b} (f : (A.hom a₁ a₂).Carrier) (m₁ m₂ : (hom a₂ b).Carrier),
    actL f ((hom a₂ b).add m₁ m₂) = (hom a₁ b).add (actL f m₁) (actL f m₂)
  actL_smul_left : ∀ {a₁ a₂ b} (r : k.Carrier) (f : (A.hom a₁ a₂).Carrier) (m : (hom a₂ b).Carrier),
    actL ((A.hom a₁ a₂).smul r f) m = (hom a₁ b).smul r (actL f m)
  actL_smul_right : ∀ {a₁ a₂ b} (r : k.Carrier) (f : (A.hom a₁ a₂).Carrier) (m : (hom a₂ b).Carrier),
    actL f ((hom a₂ b).smul r m) = (hom a₁ b).smul r (actL f m)
  actR_add_left : ∀ {a b₁ b₂} (m₁ m₂ : (hom a b₁).Carrier) (g : (B.hom b₁ b₂).Carrier),
    actR ((hom a b₁).add m₁ m₂) g = (hom a b₂).add (actR m₁ g) (actR m₂ g)
  actR_add_right : ∀ {a b₁ b₂} (m : (hom a b₁).Carrier) (g₁ g₂ : (B.hom b₁ b₂).Carrier),
    actR m ((B.hom b₁ b₂).add g₁ g₂) = (hom a b₂).add (actR m g₁) (actR m g₂)
  actR_smul_left : ∀ {a b₁ b₂} (r : k.Carrier) (m : (hom a b₁).Carrier) (g : (B.hom b₁ b₂).Carrier),
    actR ((hom a b₁).smul r m) g = (hom a b₂).smul r (actR m g)
  actR_smul_right : ∀ {a b₁ b₂} (r : k.Carrier) (m : (hom a b₁).Carrier) (g : (B.hom b₁ b₂).Carrier),
    actR m ((B.hom b₁ b₂).smul r g) = (hom a b₂).smul r (actR m g)

/-- The diagonal bimodule `Δ_A = Hom_A(-, -)` of a `k`-linear category `A`. -/
def diagBimodule {k : CommRingData} (A : LinearCat k) : Bimodule A A where
  hom := A.hom
  actL := A.seq
  actR := A.seq
  actL_id := A.id_seq
  actR_id := A.seq_id
  actL_seq := A.seq_assoc
  actR_seq m f g := (A.seq_assoc m f g).symm
  actL_actR := A.seq_assoc
  actL_add_left := A.seq_add_left
  actL_add_right := A.seq_add_right
  actL_smul_left := A.seq_smul_left
  actL_smul_right := A.seq_smul_right
  actR_add_left := A.seq_add_left
  actR_add_right := A.seq_add_right
  actR_smul_left := A.seq_smul_left
  actR_smul_right := A.seq_smul_right

/-- A morphism of `A`-`B`-bimodules. -/
structure BimoduleHom {k : CommRingData} {A B : LinearCat k} (M N : Bimodule A B) where
  toMap : (a : A.Obj) → (b : B.Obj) → LinMap (M.hom a b) (N.hom a b)
  map_actL : ∀ {a₁ a₂ b} (f : (A.hom a₁ a₂).Carrier) (m : (M.hom a₂ b).Carrier),
    (toMap a₁ b).toFun (M.actL f m) = N.actL f ((toMap a₂ b).toFun m)
  map_actR : ∀ {a b₁ b₂} (m : (M.hom a b₁).Carrier) (g : (B.hom b₁ b₂).Carrier),
    (toMap a b₂).toFun (M.actR m g) = N.actR ((toMap a b₁).toFun m) g

/-- Direct sum of two `A`-`B`-bimodules. -/
def prodBimodule {k : CommRingData} {A B : LinearCat k} (M N : Bimodule A B) : Bimodule A B where
  hom a b := prodMod (M.hom a b) (N.hom a b)
  actL f m := (M.actL f m.1, N.actL f m.2)
  actR m g := (M.actR m.1 g, N.actR m.2 g)
  actL_id m := Prod.ext (M.actL_id m.1) (N.actL_id m.2)
  actR_id m := Prod.ext (M.actR_id m.1) (N.actR_id m.2)
  actL_seq f g m := Prod.ext (M.actL_seq f g m.1) (N.actL_seq f g m.2)
  actR_seq m f g := Prod.ext (M.actR_seq m.1 f g) (N.actR_seq m.2 f g)
  actL_actR f m g := Prod.ext (M.actL_actR f m.1 g) (N.actL_actR f m.2 g)
  actL_add_left f₁ f₂ m := Prod.ext (M.actL_add_left f₁ f₂ m.1) (N.actL_add_left f₁ f₂ m.2)
  actL_add_right f m₁ m₂ := Prod.ext (M.actL_add_right f m₁.1 m₂.1) (N.actL_add_right f m₁.2 m₂.2)
  actL_smul_left r f m := Prod.ext (M.actL_smul_left r f m.1) (N.actL_smul_left r f m.2)
  actL_smul_right r f m := Prod.ext (M.actL_smul_right r f m.1) (N.actL_smul_right r f m.2)
  actR_add_left m₁ m₂ g := Prod.ext (M.actR_add_left m₁.1 m₂.1 g) (N.actR_add_left m₁.2 m₂.2 g)
  actR_add_right m g₁ g₂ := Prod.ext (M.actR_add_right m.1 g₁ g₂) (N.actR_add_right m.2 g₁ g₂)
  actR_smul_left r m g := Prod.ext (M.actR_smul_left r m.1 g) (N.actR_smul_left r m.2 g)
  actR_smul_right r m g := Prod.ext (M.actR_smul_right r m.1 g) (N.actR_smul_right r m.2 g)

/-! ## 2. Semiorthogonal Gluing `𝒞 = ⟨𝒜, ℬ⟩_φ` -/

/-- Hom-modules of the upper-triangular gluing `⟨A, B⟩_φ`, with `Hom(B, A) = 0`. -/
def gluedHom {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    Sum A.Obj B.Obj → Sum A.Obj B.Obj → ModData k
  | Sum.inl a₁, Sum.inl a₂ => A.hom a₁ a₂
  | Sum.inr b₁, Sum.inr b₂ => B.hom b₁ b₂
  | Sum.inl a, Sum.inr b => φ.hom a b
  | Sum.inr _, Sum.inl _ => zeroMod k

/-- Composition in the upper-triangular gluing `⟨A, B⟩_φ`. -/
def gluedSeq {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    {x y z : Sum A.Obj B.Obj} →
    (gluedHom A B φ x y).Carrier → (gluedHom A B φ y z).Carrier → (gluedHom A B φ x z).Carrier
  | Sum.inl _, Sum.inl _, Sum.inl _, f, g => A.seq f g
  | Sum.inl _, Sum.inl _, Sum.inr _, f, m => φ.actL f m
  | Sum.inl _, Sum.inr _, Sum.inr _, m, g => φ.actR m g
  | Sum.inr _, Sum.inr _, Sum.inr _, f, g => B.seq f g
  | Sum.inl a₁, Sum.inr _, Sum.inl a₂, _, _ => (A.hom a₁ a₂).zero
  | Sum.inr b₁, Sum.inl _, Sum.inr b₂, _, _ => (B.hom b₁ b₂).zero
  | Sum.inr _, Sum.inl _, Sum.inl _, _, _ => ()
  | Sum.inr _, Sum.inr _, Sum.inl _, _, _ => ()

private structure BimodZeroLaws {k : CommRingData} {A B : LinearCat k} (φ : Bimodule A B) : Type where
  actL_zero_left : ∀ {a₁ a₂ b} (m : (φ.hom a₂ b).Carrier), φ.actL (A.hom a₁ a₂).zero m = (φ.hom a₁ b).zero
  actL_zero_right : ∀ {a₁ a₂ b} (f : (A.hom a₁ a₂).Carrier), φ.actL f (φ.hom a₂ b).zero = (φ.hom a₁ b).zero
  actR_zero_left : ∀ {a b₁ b₂} (g : (B.hom b₁ b₂).Carrier), φ.actR (φ.hom a b₁).zero g = (φ.hom a b₂).zero
  actR_zero_right : ∀ {a b₁ b₂} (m : (φ.hom a b₁).Carrier), φ.actR m (B.hom b₁ b₂).zero = (φ.hom a b₂).zero

private def bimodZeroLaws {k : CommRingData} {A B : LinearCat k} (φ : Bimodule A B) : BimodZeroLaws φ :=
  ⟨fun m => (modLaws _).zero_eq_add_self _ (by rw [← φ.actL_add_left, (A.hom _ _).zero_add]),
   fun f => (modLaws _).zero_eq_add_self _ (by rw [← φ.actL_add_right, (φ.hom _ _).zero_add]),
   fun g => (modLaws _).zero_eq_add_self _ (by rw [← φ.actR_add_left, (φ.hom _ _).zero_add]),
   fun m => (modLaws _).zero_eq_add_self _ (by rw [← φ.actR_add_right, (B.hom _ _).zero_add])⟩

private structure CatZeroLaws {k : CommRingData} (A : LinearCat k) : Type where
  seq_zero_left : ∀ {x y z} (g : (A.hom y z).Carrier), A.seq (A.hom x y).zero g = (A.hom x z).zero
  seq_zero_right : ∀ {x y z} (f : (A.hom x y).Carrier), A.seq f (A.hom y z).zero = (A.hom x z).zero

private def catZeroLaws {k : CommRingData} (A : LinearCat k) : CatZeroLaws A :=
  ⟨fun g => (modLaws _).zero_eq_add_self _ (by rw [← A.seq_add_left, (A.hom _ _).zero_add]),
   fun f => (modLaws _).zero_eq_add_self _ (by rw [← A.seq_add_right, (A.hom _ _).zero_add])⟩

/-- The upper-triangular semiorthogonal gluing `𝒞 = ⟨A, B⟩_φ`. -/
def gluedCat {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) : LinearCat k where
  Obj := Sum A.Obj B.Obj
  hom := gluedHom A B φ
  id
    | Sum.inl a => A.id a
    | Sum.inr b => B.id b
  seq := gluedSeq A B φ
  seq_assoc {w x y z} f g h := match w, x, y, z, f, g, h with
    | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, f, g, h => A.seq_assoc f g h
    | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _, f, g, h => φ.actL_seq f g h
    | Sum.inl _, Sum.inl _, Sum.inr _, Sum.inl _, f, _, _ => ((catZeroLaws A).seq_zero_right f).symm
    | Sum.inl _, Sum.inl _, Sum.inr _, Sum.inr _, f, g, h => φ.actL_actR f g h
    | Sum.inl _, Sum.inr _, Sum.inl _, Sum.inl _, _, _, h => (catZeroLaws A).seq_zero_left h
    | Sum.inl _, Sum.inr _, Sum.inl _, Sum.inr _, f, _, h =>
        ((bimodZeroLaws φ).actL_zero_left h).trans ((bimodZeroLaws φ).actR_zero_right f).symm
    | Sum.inl _, Sum.inr _, Sum.inr _, Sum.inl _, _, _, _ => rfl
    | Sum.inl _, Sum.inr _, Sum.inr _, Sum.inr _, f, g, h => (φ.actR_seq f g h).symm
    | Sum.inr _, Sum.inl _, Sum.inl _, Sum.inl _, _, _, _ => rfl
    | Sum.inr _, Sum.inl _, Sum.inl _, Sum.inr _, _, _, _ => rfl
    | Sum.inr _, Sum.inl _, Sum.inr _, Sum.inl _, _, _, _ => rfl
    | Sum.inr _, Sum.inl _, Sum.inr _, Sum.inr _, _, _, h => (catZeroLaws B).seq_zero_left h
    | Sum.inr _, Sum.inr _, Sum.inl _, Sum.inl _, _, _, _ => rfl
    | Sum.inr _, Sum.inr _, Sum.inl _, Sum.inr _, f, _, _ => ((catZeroLaws B).seq_zero_right f).symm
    | Sum.inr _, Sum.inr _, Sum.inr _, Sum.inl _, _, _, _ => rfl
    | Sum.inr _, Sum.inr _, Sum.inr _, Sum.inr _, f, g, h => B.seq_assoc f g h
  id_seq {x y} f := by
    cases x <;> cases y
    · exact A.id_seq f
    · exact φ.actL_id f
    · exact rfl
    · exact B.id_seq f
  seq_id {x y} f := by
    cases x <;> cases y
    · exact A.seq_id f
    · exact φ.actR_id f
    · exact rfl
    · exact B.seq_id f
  seq_add_left {x y z} f₁ f₂ g := by
    cases x <;> cases y <;> cases z
    · exact A.seq_add_left f₁ f₂ g
    · exact φ.actL_add_left f₁ f₂ g
    · exact ((A.hom _ _).zero_add _).symm
    · exact φ.actR_add_left f₁ f₂ g
    · exact rfl
    · exact ((B.hom _ _).zero_add _).symm
    · exact rfl
    · exact B.seq_add_left f₁ f₂ g
  seq_add_right {x y z} f g₁ g₂ := by
    cases x <;> cases y <;> cases z
    · exact A.seq_add_right f g₁ g₂
    · exact φ.actL_add_right f g₁ g₂
    · exact ((A.hom _ _).zero_add _).symm
    · exact φ.actR_add_right f g₁ g₂
    · exact rfl
    · exact ((B.hom _ _).zero_add _).symm
    · exact rfl
    · exact B.seq_add_right f g₁ g₂
  seq_smul_left {x y z} r f g := by
    cases x <;> cases y <;> cases z
    · exact A.seq_smul_left r f g
    · exact φ.actL_smul_left r f g
    · exact ((modLaws (A.hom _ _)).smul_zero r).symm
    · exact φ.actR_smul_left r f g
    · exact rfl
    · exact ((modLaws (B.hom _ _)).smul_zero r).symm
    · exact rfl
    · exact B.seq_smul_left r f g
  seq_smul_right {x y z} r f g := by
    cases x <;> cases y <;> cases z
    · exact A.seq_smul_right r f g
    · exact φ.actL_smul_right r f g
    · exact ((modLaws (A.hom _ _)).smul_zero r).symm
    · exact φ.actR_smul_right r f g
    · exact rfl
    · exact ((modLaws (B.hom _ _)).smul_zero r).symm
    · exact rfl
    · exact B.seq_smul_right r f g

/-- The gluing bimodule `φ` extended by zero to a `𝒞`-`𝒞`-bimodule `φ̃`. -/
def extPhi {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    Bimodule (gluedCat A B φ) (gluedCat A B φ) where
  hom
    | Sum.inl a, Sum.inr b => φ.hom a b
    | _, _ => zeroMod k
  actL {x₁ x₂ y} f m := match x₁, x₂, y, f, m with
    | Sum.inl _, Sum.inl _, Sum.inr _, f, m => φ.actL f m
    | Sum.inl a, Sum.inr _, Sum.inr b, _, _ => (φ.hom a b).zero
    | Sum.inl _, Sum.inl _, Sum.inl _, _, _ => ()
    | Sum.inl _, Sum.inr _, Sum.inl _, _, _ => ()
    | Sum.inr _, _, _, _, _ => ()
  actR {x y₁ y₂} m g := match x, y₁, y₂, m, g with
    | Sum.inl _, Sum.inr _, Sum.inr _, m, g => φ.actR m g
    | Sum.inl a, Sum.inl _, Sum.inr b, _, _ => (φ.hom a b).zero
    | Sum.inl _, Sum.inl _, Sum.inl _, _, _ => ()
    | Sum.inl _, Sum.inr _, Sum.inl _, _, _ => ()
    | Sum.inr _, _, _, _, _ => ()
  actL_id {x y} m := by cases x <;> cases y <;> first | rfl | exact φ.actL_id m
  actR_id {x y} m := by cases x <;> cases y <;> first | rfl | exact φ.actR_id m
  actL_seq {x₁ x₂ x₃ y} f g m := by
    cases x₁ <;> cases x₂ <;> cases x₃ <;> cases y <;>
      first | rfl | exact φ.actL_seq f g m | exact ((bimodZeroLaws φ).actL_zero_right f).symm | exact (bimodZeroLaws φ).actL_zero_left m
  actR_seq {x y₁ y₂ y₃} m f g := by
    cases x <;> cases y₁ <;> cases y₂ <;> cases y₃ <;>
      first | rfl | exact φ.actR_seq m f g | exact ((bimodZeroLaws φ).actR_zero_left g).symm | exact (bimodZeroLaws φ).actR_zero_right m
  actL_actR {x₁ x₂ y₁ y₂} f m g := by
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact φ.actL_actR f m g | exact ((bimodZeroLaws φ).actL_zero_right f).symm | exact (bimodZeroLaws φ).actR_zero_left g
  actL_add_left {x₁ x₂ y} f₁ f₂ m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact φ.actL_add_left f₁ f₂ m | exact ((φ.hom _ _).zero_add _).symm
  actL_add_right {x₁ x₂ y} f m₁ m₂ := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact φ.actL_add_right f m₁ m₂ | exact ((φ.hom _ _).zero_add _).symm
  actL_smul_left {x₁ x₂ y} r f m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact φ.actL_smul_left r f m | exact ((modLaws (φ.hom _ _)).smul_zero r).symm
  actL_smul_right {x₁ x₂ y} r f m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact φ.actL_smul_right r f m | exact ((modLaws (φ.hom _ _)).smul_zero r).symm
  actR_add_left {x y₁ y₂} m₁ m₂ g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact φ.actR_add_left m₁ m₂ g | exact ((φ.hom _ _).zero_add _).symm
  actR_add_right {x y₁ y₂} m g₁ g₂ := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact φ.actR_add_right m g₁ g₂ | exact ((φ.hom _ _).zero_add _).symm
  actR_smul_left {x y₁ y₂} r m g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact φ.actR_smul_left r m g | exact ((modLaws (φ.hom _ _)).smul_zero r).symm
  actR_smul_right {x y₁ y₂} r m g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact φ.actR_smul_right r m g | exact ((modLaws (φ.hom _ _)).smul_zero r).symm

/-- The diagonal bimodule `Δ_A` extended by zero to a `𝒞`-`𝒞`-bimodule. -/
def extDiagA {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    Bimodule (gluedCat A B φ) (gluedCat A B φ) where
  hom
    | Sum.inl a₁, Sum.inl a₂ => A.hom a₁ a₂
    | _, _ => zeroMod k
  actL {x₁ x₂ y} f m := match x₁, x₂, y, f, m with
    | Sum.inl _, Sum.inl _, Sum.inl _, f, m => A.seq f m
    | Sum.inl a₁, Sum.inr _, Sum.inl a₂, _, _ => (A.hom a₁ a₂).zero
    | Sum.inl _, Sum.inl _, Sum.inr _, _, _ => ()
    | Sum.inl _, Sum.inr _, Sum.inr _, _, _ => ()
    | Sum.inr _, _, _, _, _ => ()
  actR {x y₁ y₂} m g := match x, y₁, y₂, m, g with
    | Sum.inl _, Sum.inl _, Sum.inl _, m, g => A.seq m g
    | Sum.inl a₁, Sum.inr _, Sum.inl a₂, _, _ => (A.hom a₁ a₂).zero
    | Sum.inl _, Sum.inl _, Sum.inr _, _, _ => ()
    | Sum.inl _, Sum.inr _, Sum.inr _, _, _ => ()
    | Sum.inr _, _, _, _, _ => ()
  actL_id {x y} m := by cases x <;> cases y <;> first | rfl | exact A.id_seq m
  actR_id {x y} m := by cases x <;> cases y <;> first | rfl | exact A.seq_id m
  actL_seq {x₁ x₂ x₃ y} f g m := by
    cases x₁ <;> cases x₂ <;> cases x₃ <;> cases y <;>
      first | rfl | exact A.seq_assoc f g m | exact ((catZeroLaws A).seq_zero_right f).symm | exact (catZeroLaws A).seq_zero_left m
  actR_seq {x y₁ y₂ y₃} m f g := by
    cases x <;> cases y₁ <;> cases y₂ <;> cases y₃ <;>
      first | rfl | exact (A.seq_assoc m f g).symm | exact ((catZeroLaws A).seq_zero_left g).symm | exact (catZeroLaws A).seq_zero_right m
  actL_actR {x₁ x₂ y₁ y₂} f m g := by
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact A.seq_assoc f m g | exact ((catZeroLaws A).seq_zero_right f).symm | exact (catZeroLaws A).seq_zero_left g
  actL_add_left {x₁ x₂ y} f₁ f₂ m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact A.seq_add_left f₁ f₂ m | exact ((A.hom _ _).zero_add _).symm
  actL_add_right {x₁ x₂ y} f m₁ m₂ := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact A.seq_add_right f m₁ m₂ | exact ((A.hom _ _).zero_add _).symm
  actL_smul_left {x₁ x₂ y} r f m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact A.seq_smul_left r f m | exact ((modLaws (A.hom _ _)).smul_zero r).symm
  actL_smul_right {x₁ x₂ y} r f m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact A.seq_smul_right r f m | exact ((modLaws (A.hom _ _)).smul_zero r).symm
  actR_add_left {x y₁ y₂} m₁ m₂ g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact A.seq_add_left m₁ m₂ g | exact ((A.hom _ _).zero_add _).symm
  actR_add_right {x y₁ y₂} m g₁ g₂ := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact A.seq_add_right m g₁ g₂ | exact ((A.hom _ _).zero_add _).symm
  actR_smul_left {x y₁ y₂} r m g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact A.seq_smul_left r m g | exact ((modLaws (A.hom _ _)).smul_zero r).symm
  actR_smul_right {x y₁ y₂} r m g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact A.seq_smul_right r m g | exact ((modLaws (A.hom _ _)).smul_zero r).symm

/-- The diagonal bimodule `Δ_B` extended by zero to a `𝒞`-`𝒞`-bimodule. -/
def extDiagB {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    Bimodule (gluedCat A B φ) (gluedCat A B φ) where
  hom
    | Sum.inr b₁, Sum.inr b₂ => B.hom b₁ b₂
    | _, _ => zeroMod k
  actL {x₁ x₂ y} f m := match x₁, x₂, y, f, m with
    | Sum.inr _, Sum.inr _, Sum.inr _, f, m => B.seq f m
    | Sum.inr b₁, Sum.inl _, Sum.inr b₂, _, _ => (B.hom b₁ b₂).zero
    | Sum.inr _, Sum.inr _, Sum.inl _, _, _ => ()
    | Sum.inr _, Sum.inl _, Sum.inl _, _, _ => ()
    | Sum.inl _, _, _, _, _ => ()
  actR {x y₁ y₂} m g := match x, y₁, y₂, m, g with
    | Sum.inr _, Sum.inr _, Sum.inr _, m, g => B.seq m g
    | Sum.inr b₁, Sum.inl _, Sum.inr b₂, _, _ => (B.hom b₁ b₂).zero
    | Sum.inr _, Sum.inr _, Sum.inl _, _, _ => ()
    | Sum.inr _, Sum.inl _, Sum.inl _, _, _ => ()
    | Sum.inl _, _, _, _, _ => ()
  actL_id {x y} m := by cases x <;> cases y <;> first | rfl | exact B.id_seq m
  actR_id {x y} m := by cases x <;> cases y <;> first | rfl | exact B.seq_id m
  actL_seq {x₁ x₂ x₃ y} f g m := by
    cases x₁ <;> cases x₂ <;> cases x₃ <;> cases y <;>
      first | rfl | exact B.seq_assoc f g m | exact ((catZeroLaws B).seq_zero_right f).symm | exact (catZeroLaws B).seq_zero_left m
  actR_seq {x y₁ y₂ y₃} m f g := by
    cases x <;> cases y₁ <;> cases y₂ <;> cases y₃ <;>
      first | rfl | exact (B.seq_assoc m f g).symm | exact ((catZeroLaws B).seq_zero_left g).symm | exact (catZeroLaws B).seq_zero_right m
  actL_actR {x₁ x₂ y₁ y₂} f m g := by
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact B.seq_assoc f m g | exact ((catZeroLaws B).seq_zero_right f).symm | exact (catZeroLaws B).seq_zero_left g
  actL_add_left {x₁ x₂ y} f₁ f₂ m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact B.seq_add_left f₁ f₂ m | exact ((B.hom _ _).zero_add _).symm
  actL_add_right {x₁ x₂ y} f m₁ m₂ := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact B.seq_add_right f m₁ m₂ | exact ((B.hom _ _).zero_add _).symm
  actL_smul_left {x₁ x₂ y} r f m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact B.seq_smul_left r f m | exact ((modLaws (B.hom _ _)).smul_zero r).symm
  actL_smul_right {x₁ x₂ y} r f m := by
    cases x₁ <;> cases x₂ <;> cases y <;>
      first | rfl | exact B.seq_smul_right r f m | exact ((modLaws (B.hom _ _)).smul_zero r).symm
  actR_add_left {x y₁ y₂} m₁ m₂ g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact B.seq_add_left m₁ m₂ g | exact ((B.hom _ _).zero_add _).symm
  actR_add_right {x y₁ y₂} m g₁ g₂ := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact B.seq_add_right m g₁ g₂ | exact ((B.hom _ _).zero_add _).symm
  actR_smul_left {x y₁ y₂} r m g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact B.seq_smul_left r m g | exact ((modLaws (B.hom _ _)).smul_zero r).symm
  actR_smul_right {x y₁ y₂} r m g := by
    cases x <;> cases y₁ <;> cases y₂ <;>
      first | rfl | exact B.seq_smul_right r m g | exact ((modLaws (B.hom _ _)).smul_zero r).symm

/-! ## 3. Hochschild Chain Complex `C_•(𝒞, M)` and Homology `HH_•(𝒞, M)` -/

/-- Binary quotient lift without `Classical.choice`. -/
def quotLift₂ {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (h1 : ∀ a b₁ b₂, rb b₁ b₂ → f a b₁ = f a b₂)
    (h2 : ∀ a₁ a₂ b, ra a₁ a₂ → f a₁ b = f a₂ b) :
    Quot ra → Quot rb → γ :=
  Quot.lift
    (fun a => Quot.lift (f a) (fun b₁ b₂ hb => h1 a b₁ b₂ hb))
    (fun a₁ a₂ ha => funext (fun qb => by induction qb using Quot.ind with | _ b => exact h2 a₁ a₂ b ha))

/-- Order-preserving injection `Fin n → Fin (n + 1)` skipping index `p`. -/
def finSuccAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then i.castSucc else i.succ

/-- Transporting an element of a two-indexed family `F x₁ y₁` along equalities `x₁ = x₂` and `y₁ = y₂`. -/
def castBi {α : Type} (F : α → α → Type) {x₁ x₂ y₁ y₂ : α}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (v : F x₁ y₁) : F x₂ y₂ :=
  hx ▸ hy ▸ v

/-- Formal expressions for degree-`n` Hochschild chains in `C_n(C, M)`. -/
inductive ChainExpr {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat) : Type
  | zero : ChainExpr C M n
  | gen (x : Fin (n + 1) → C.Obj)
        (m : (M.hom (x (Fin.last n)) (x 0)).Carrier)
        (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) : ChainExpr C M n
  | add : ChainExpr C M n → ChainExpr C M n → ChainExpr C M n
  | neg : ChainExpr C M n → ChainExpr C M n
  | smul : k.Carrier → ChainExpr C M n → ChainExpr C M n

/-- Replacing slot `j` in a composable `n`-tuple of morphisms. -/
def updateSlot {k : CommRingData} {C : LinearCat k} {n : Nat} {x : Fin (n + 1) → C.Obj}
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j : Fin n) (v : (C.hom (x j.castSucc) (x j.succ)).Carrier) :
    (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier :=
  fun i => if h : i = j then h ▸ v else f i

/-- Generating relations for the multilinear tensor product `C_n(C, M)`. -/
inductive ChainRel {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat) :
    ChainExpr C M n → ChainExpr C M n → Prop
  | add_assoc (a b c) : ChainRel C M n (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b) : ChainRel C M n (.add a b) (.add b a)
  | zero_add (a) : ChainRel C M n (.add .zero a) a
  | add_neg (a) : ChainRel C M n (.add a (.neg a)) .zero
  | smul_add (r a b) : ChainRel C M n (.smul r (.add a b)) (.add (.smul r a) (.smul r b))
  | add_smul (r s a) : ChainRel C M n (.smul (k.add r s) a) (.add (.smul r a) (.smul s a))
  | mul_smul (r s a) : ChainRel C M n (.smul (k.mul r s) a) (.smul r (.smul s a))
  | one_smul (a) : ChainRel C M n (.smul k.one a) a
  | cong_add_left {a₁ a₂} (b) : ChainRel C M n a₁ a₂ → ChainRel C M n (.add a₁ b) (.add a₂ b)
  | cong_add_right (a) {b₁ b₂} : ChainRel C M n b₁ b₂ → ChainRel C M n (.add a b₁) (.add a b₂)
  | cong_neg {a₁ a₂} : ChainRel C M n a₁ a₂ → ChainRel C M n (.neg a₁) (.neg a₂)
  | cong_smul (r) {a₁ a₂} : ChainRel C M n a₁ a₂ → ChainRel C M n (.smul r a₁) (.smul r a₂)
  | gen_add_m (x m₁ m₂ f) :
      ChainRel C M n (.gen x ((M.hom _ _).add m₁ m₂) f) (.add (.gen x m₁ f) (.gen x m₂ f))
  | gen_smul_m (x r m f) :
      ChainRel C M n (.gen x ((M.hom _ _).smul r m) f) (.smul r (.gen x m f))
  | gen_add_f (x m f j v₁ v₂) :
      ChainRel C M n
        (.gen x m (updateSlot f j ((C.hom _ _).add v₁ v₂)))
        (.add (.gen x m (updateSlot f j v₁)) (.gen x m (updateSlot f j v₂)))
  | gen_smul_f (x m f j r v) :
      ChainRel C M n
        (.gen x m (updateSlot f j ((C.hom _ _).smul r v)))
        (.smul r (.gen x m (updateSlot f j v)))

/-- The `k`-module `C_n(C, M)` of degree-`n` Hochschild chains. -/
def HHChain {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat) : ModData k where
  Carrier := Quot (ChainRel C M n)
  zero := Quot.mk (ChainRel C M n) .zero
  add := quotLift₂ (fun a b => Quot.mk (ChainRel C M n) (.add a b))
    (fun _ _ _ h => Quot.sound (.cong_add_right _ h))
    (fun _ _ _ h => Quot.sound (.cong_add_left _ h))
  neg := Quot.lift (fun a => Quot.mk (ChainRel C M n) (.neg a))
    (fun _ _ h => Quot.sound (.cong_neg h))
  smul r := Quot.lift (fun a => Quot.mk (ChainRel C M n) (.smul r a))
    (fun _ _ h => Quot.sound (.cong_smul r h))
  add_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact Quot.sound (ChainRel.add_assoc a b c)
  add_comm a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact Quot.sound (ChainRel.add_comm a b)
  zero_add a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (ChainRel.zero_add a)
  add_neg a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (ChainRel.add_neg a)
  smul_add r a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact Quot.sound (ChainRel.smul_add r a b)
  add_smul r s a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (ChainRel.add_smul r s a)
  mul_smul r s a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (ChainRel.mul_smul r s a)
  one_smul a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (ChainRel.one_smul a)

/-- Dropping index `j` from a tuple of `n + 2` objects. -/
def dropObj {α : Type} {n : Nat} (x : Fin (n + 2) → α) (j : Fin (n + 2)) : Fin (n + 1) → α :=
  fun i => x (finSuccAbove j i)

/-- Face `d_0` on raw cyclic chain generators: `actR m f_0`. -/
def chainFace0 {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    (HHChain C M n).Carrier :=
  Quot.mk (ChainRel C M n) (ChainExpr.gen (fun i => x i.succ)
    (M.actR m (f 0))
    (fun i => f i.succ))

/-- Inner face `d_{j+1}` (`0 ≤ j < n`) on raw cyclic chain generators: compose `f_j ≫ f_{j+1}`. -/
def chainFaceInner {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j : Fin n) : (HHChain C M n).Carrier :=
  let y : Fin (n + 1) → C.Obj := dropObj x j.succ.castSucc
  have hy0 : x 0 = y 0 := by
    change x 0 = x (finSuccAbove j.succ.castSucc 0)
    simp [finSuccAbove]
  have hylast : x (Fin.last (n + 1)) = y (Fin.last n) := by
    change x (Fin.last (n + 1)) = x (finSuccAbove j.succ.castSucc (Fin.last n))
    simp only [finSuccAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
    rw [if_neg (by omega)]
    rfl
  let m' : (M.hom (y (Fin.last n)) (y 0)).Carrier :=
    castBi (fun a b => (M.hom a b).Carrier) hylast hy0 m
  let f' : (i : Fin n) → (C.hom (y i.castSucc) (y i.succ)).Carrier := fun i =>
    if hlt : i.val < j.val then
      have h1 : x i.castSucc.castSucc = y i.castSucc := by
        change x i.castSucc.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]
      have h2 : x i.castSucc.succ = y i.succ := by
        change x i.castSucc.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]; rfl
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (f i.castSucc)
    else if heq : i.val = j.val then
      have h1 : x j.castSucc.castSucc = y i.castSucc := by
        change x j.castSucc.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]
        congr 1; exact Fin.ext heq.symm
      have h2 : x j.succ.succ = y i.succ := by
        change x j.succ.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]
        congr 1; exact Fin.ext (by simp [heq])
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq (f j.castSucc) (f j.succ))
    else
      have h1 : x i.succ.castSucc = y i.castSucc := by
        change x i.succ.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]; rfl
      have h2 : x i.succ.succ = y i.succ := by
        change x i.succ.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (f i.succ)
  Quot.mk (ChainRel C M n) (ChainExpr.gen y m' f')

/-- Last face `d_{n+1}` on raw cyclic chain generators: `actL f_n m`. -/
def chainFaceLast {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    (HHChain C M n).Carrier :=
  Quot.mk (ChainRel C M n) (ChainExpr.gen (fun i => x i.castSucc)
    (M.actL (f (Fin.last n)) m)
    (fun i => f i.castSucc))

/-- Alternating sum of faces `b_{n+1} : C_{n+1}(C, M) → C_n(C, M)` on a raw generator. -/
def chainBoundaryGen {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    (HHChain C M n).Carrier :=
  let M_n := HHChain C M n
  M_n.add
    (M_n.add (chainFace0 C M n x m f)
      (M_n.finSum n (fun j => M_n.signSmul (j.val + 1) (chainFaceInner C M n x m f j))))
    (M_n.signSmul (n + 1) (chainFaceLast C M n x m f))

/-- Predicate stating that a linear map `b : C_{n+1} → C_n` agrees with `chainBoundaryGen`
    on every generator. -/
def IsHochschildBoundary {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (b : LinMap (HHChain C M (n + 1)) (HHChain C M n)) : Prop :=
  ∀ x m f, b.toFun (Quot.mk (ChainRel C M (n + 1)) (ChainExpr.gen x m f)) = chainBoundaryGen C M n x m f

/-- Equivalence relation for homology `H = ker(b_out) / im(b_in)`. -/
def HomologyRel {k : CommRingData} {M_prev M_cur M_next : ModData k}
    (b_in : LinMap M_prev M_cur) (b_out : LinMap M_cur M_next)
    (c₁ c₂ : { c : M_cur.Carrier // b_out.toFun c = M_next.zero }) : Prop :=
  ∃ d : M_prev.Carrier, b_in.toFun d = M_cur.sub c₁.val c₂.val

/-- The homology `k`-module `ker(b_out) / im(b_in)`. -/
def HomologyMod {k : CommRingData} {M_prev M_cur M_next : ModData k}
    (b_in : LinMap M_prev M_cur) (b_out : LinMap M_cur M_next) : ModData k where
  Carrier := Quot (HomologyRel b_in b_out)
  zero := Quot.mk (HomologyRel b_in b_out) ⟨M_cur.zero, (linMapLaws b_out).map_zero⟩
  add := quotLift₂
    (fun a b => Quot.mk (HomologyRel b_in b_out) ⟨M_cur.add a.val b.val, by
      rw [b_out.map_add, a.property, b.property, M_next.zero_add]⟩)
    (fun a b₁ b₂ ⟨d, hd⟩ => Quot.sound ⟨d, by
      have h1 : M_cur.sub (M_cur.add a.val b₁.val) (M_cur.add a.val b₂.val) = M_cur.sub b₁.val b₂.val := by
        change M_cur.add (M_cur.add a.val b₁.val) (M_cur.neg (M_cur.add a.val b₂.val)) =
          M_cur.add b₁.val (M_cur.neg b₂.val)
        rw [(modLaws _).neg_add, M_cur.add_assoc, ← M_cur.add_assoc b₁.val (M_cur.neg a.val),
            M_cur.add_comm b₁.val (M_cur.neg a.val), M_cur.add_assoc (M_cur.neg a.val),
            ← M_cur.add_assoc a.val (M_cur.neg a.val), M_cur.add_neg, M_cur.zero_add]
      rw [h1]; exact hd⟩)
    (fun a₁ a₂ b ⟨d, hd⟩ => Quot.sound ⟨d, by
      have h1 : M_cur.sub (M_cur.add a₁.val b.val) (M_cur.add a₂.val b.val) = M_cur.sub a₁.val a₂.val := by
        change M_cur.add (M_cur.add a₁.val b.val) (M_cur.neg (M_cur.add a₂.val b.val)) =
          M_cur.add a₁.val (M_cur.neg a₂.val)
        rw [(modLaws _).neg_add, M_cur.add_assoc, M_cur.add_comm (M_cur.neg a₂.val) (M_cur.neg b.val),
            ← M_cur.add_assoc b.val (M_cur.neg b.val), M_cur.add_neg, M_cur.zero_add]
      rw [h1]; exact hd⟩)
  neg := Quot.lift
    (fun a => Quot.mk (HomologyRel b_in b_out) ⟨M_cur.neg a.val, by
      rw [(linMapLaws _).map_neg, a.property]
      exact ((modLaws M_next).neg_unique M_next.zero M_next.zero (M_next.zero_add _)).symm⟩)
    (fun a₁ a₂ ⟨d, hd⟩ => Quot.sound ⟨M_prev.neg d, by
      rw [(linMapLaws _).map_neg, hd]
      change M_cur.neg (M_cur.add a₁.val (M_cur.neg a₂.val)) =
        M_cur.add (M_cur.neg a₁.val) (M_cur.neg (M_cur.neg a₂.val))
      rw [(modLaws _).neg_add, (modLaws _).neg_neg]⟩)
  smul r := Quot.lift
    (fun a => Quot.mk (HomologyRel b_in b_out) ⟨M_cur.smul r a.val, by
      rw [b_out.map_smul, a.property, (modLaws _).smul_zero]⟩)
    (fun a₁ a₂ ⟨d, hd⟩ => Quot.sound ⟨M_prev.smul r d, by
      rw [b_in.map_smul, hd]
      change M_cur.smul r (M_cur.add a₁.val (M_cur.neg a₂.val)) =
        M_cur.add (M_cur.smul r a₁.val) (M_cur.neg (M_cur.smul r a₂.val))
      rw [M_cur.smul_add, (modLaws _).smul_neg]⟩)
  add_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact congrArg (Quot.mk (HomologyRel b_in b_out)) (Subtype.ext (M_cur.add_assoc a.val b.val c.val))
  add_comm a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact congrArg (Quot.mk (HomologyRel b_in b_out)) (Subtype.ext (M_cur.add_comm a.val b.val))
  zero_add a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (HomologyRel b_in b_out)) (Subtype.ext (M_cur.zero_add a.val))
  add_neg a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (HomologyRel b_in b_out)) (Subtype.ext (M_cur.add_neg a.val))
  smul_add r a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact congrArg (Quot.mk (HomologyRel b_in b_out)) (Subtype.ext (M_cur.smul_add r a.val b.val))
  add_smul r s a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (HomologyRel b_in b_out)) (Subtype.ext (M_cur.add_smul r s a.val))
  mul_smul r s a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (HomologyRel b_in b_out)) (Subtype.ext (M_cur.mul_smul r s a.val))
  one_smul a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (HomologyRel b_in b_out)) (Subtype.ext (M_cur.one_smul a.val))

/-! ## 4. Hochschild Cochain Complex `C^•(𝒞, M)` and Two-Sided Bar-Hom `BarHom^•(φ, φ)` -/

/-- A degree-`n` Hochschild cochain in `C^n(C, M)`: multilinear maps on composable `n`-tuples. -/
structure HHCochain {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat) where
  val : (x : Fin (n + 1) → C.Obj) →
        ((i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) →
        (M.hom (x 0) (x (Fin.last n))).Carrier
  map_add : ∀ x f (j : Fin n) v₁ v₂,
    val x (updateSlot f j ((C.hom _ _).add v₁ v₂)) =
      (M.hom (x 0) (x (Fin.last n))).add (val x (updateSlot f j v₁)) (val x (updateSlot f j v₂))
  map_smul : ∀ x f (j : Fin n) r v,
    val x (updateSlot f j ((C.hom _ _).smul r v)) =
      (M.hom (x 0) (x (Fin.last n))).smul r (val x (updateSlot f j v))

/-- The `k`-module `C^n(C, M)` of degree-`n` Hochschild cochains. -/
def HHCochainMod {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat) : ModData k where
  Carrier := HHCochain C M n
  zero :=
    { val := fun x _ => (M.hom (x 0) (x (Fin.last n))).zero
      map_add := fun x _ _ _ _ => ((M.hom _ _).zero_add _).symm
      map_smul := fun x _ _ r _ => ((modLaws (M.hom _ _)).smul_zero r).symm }
  add α β :=
    { val := fun x f => (M.hom (x 0) (x (Fin.last n))).add (α.val x f) (β.val x f)
      map_add := fun x f j v₁ v₂ => by
        rw [α.map_add, β.map_add]
        let H := M.hom (x 0) (x (Fin.last n))
        rw [H.add_assoc, ← H.add_assoc (α.val x (updateSlot f j v₂)),
            H.add_comm (α.val x (updateSlot f j v₂)), H.add_assoc, ← H.add_assoc]
      map_smul := fun x f j r v => by
        rw [α.map_smul, β.map_smul, (M.hom _ _).smul_add] }
  neg α :=
    { val := fun x f => (M.hom (x 0) (x (Fin.last n))).neg (α.val x f)
      map_add := fun x f j v₁ v₂ => by
        rw [α.map_add, (modLaws _).neg_add]
      map_smul := fun x f j r v => by
        rw [α.map_smul, ← (modLaws _).smul_neg] }
  smul r α :=
    { val := fun x f => (M.hom (x 0) (x (Fin.last n))).smul r (α.val x f)
      map_add := fun x f j v₁ v₂ => by rw [α.map_add, (M.hom _ _).smul_add]
      map_smul := fun x f j s v => by
        rw [α.map_smul, ← (M.hom _ _).mul_smul, k.mul_comm, (M.hom _ _).mul_smul] }
  add_assoc α β γ := by cases α; cases β; cases γ; congr; funext x f; exact (M.hom _ _).add_assoc _ _ _
  add_comm α β := by cases α; cases β; congr; funext x f; exact (M.hom _ _).add_comm _ _
  zero_add α := by cases α; congr; funext x f; exact (M.hom _ _).zero_add _
  add_neg α := by cases α; congr; funext x f; exact (M.hom _ _).add_neg _
  smul_add r α β := by cases α; cases β; congr; funext x f; exact (M.hom _ _).smul_add _ _ _
  add_smul r s α := by cases α; congr; funext x f; exact (M.hom _ _).add_smul _ _ _
  mul_smul r s α := by cases α; congr; funext x f; exact (M.hom _ _).mul_smul _ _ _
  one_smul α := by cases α; congr; funext x f; exact (M.hom _ _).one_smul _

/-- Inner coboundary face `j` (`0 ≤ j < n`) evaluating `α` on `f` with `f_j ≫ f_{j+1}` composed. -/
def cochainFaceInner {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (α : HHCochain C M n)
    (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (j : Fin n) : (M.hom (x 0) (x (Fin.last (n + 1)))).Carrier :=
  let y : Fin (n + 1) → C.Obj := dropObj x j.succ.castSucc
  have hy0 : y 0 = x 0 := by
    change x (finSuccAbove j.succ.castSucc 0) = x 0
    simp [finSuccAbove]
  have hylast : y (Fin.last n) = x (Fin.last (n + 1)) := by
    change x (finSuccAbove j.succ.castSucc (Fin.last n)) = x (Fin.last (n + 1))
    simp only [finSuccAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
    rw [if_neg (by omega)]
    rfl
  let f' : (i : Fin n) → (C.hom (y i.castSucc) (y i.succ)).Carrier := fun i =>
    if hlt : i.val < j.val then
      have h1 : x i.castSucc.castSucc = y i.castSucc := by
        change x i.castSucc.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]
      have h2 : x i.castSucc.succ = y i.succ := by
        change x i.castSucc.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]; rfl
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (f i.castSucc)
    else if heq : i.val = j.val then
      have h1 : x j.castSucc.castSucc = y i.castSucc := by
        change x j.castSucc.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]
        congr 1; exact Fin.ext heq.symm
      have h2 : x j.succ.succ = y i.succ := by
        change x j.succ.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]
        congr 1; exact Fin.ext (by simp [heq])
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq (f j.castSucc) (f j.succ))
    else
      have h1 : x i.succ.castSucc = y i.castSucc := by
        change x i.succ.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]; rfl
      have h2 : x i.succ.succ = y i.succ := by
        change x i.succ.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (f i.succ)
  castBi (fun a b => (M.hom a b).Carrier) hy0 hylast (α.val y f')

/-- Raw Hochschild coboundary value `(d^n α)(x, f)`. -/
def cochainCoboundaryVal {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (α : HHCochain C M n)
    (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    (M.hom (x 0) (x (Fin.last (n + 1)))).Carrier :=
  let H := M.hom (x 0) (x (Fin.last (n + 1)))
  let t0 := M.actL (f 0) (α.val (fun i => x i.succ) (fun i => f i.succ))
  let tMid := H.finSum n (fun j => H.signSmul (j.val + 1) (cochainFaceInner C M n α x f j))
  let tLast := H.signSmul (n + 1)
    (M.actR (α.val (fun i => x i.castSucc) (fun i => f i.castSucc)) (f (Fin.last n)))
  H.add (H.add t0 tMid) tLast

/-- Predicate stating that a linear map `d : C^n(C, M) → C^{n+1}(C, M)` is the Hochschild coboundary. -/
def IsHochschildCoboundary {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat)
    (d : LinMap (HHCochainMod C M n) (HHCochainMod C M (n + 1))) : Prop :=
  ∀ α x f, (d.toFun α).val x f = cochainCoboundaryVal C M n α x f

/-- Degree-`n` cochain in the two-sided bar-resolution bimodule-Hom complex
    `BarHom^n_{A-B}(φ, φ)` computing `RHom_{A-B}(φ, φ)`. -/
structure BarHom {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) where
  val : (p q : Nat) → (hpq : p + q = n) →
        (a : Fin (p + 1) → A.Obj) →
        (b : Fin (q + 1) → B.Obj) →
        ((i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier) →
        (φ.hom (a (Fin.last p)) (b 0)).Carrier →
        ((j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) →
        (φ.hom (a 0) (b (Fin.last q))).Carrier
  map_add_f : ∀ p q hpq a b f m g (i : Fin p) v₁ v₂,
    val p q hpq a b (updateSlot f i ((A.hom _ _).add v₁ v₂)) m g =
      (φ.hom (a 0) (b (Fin.last q))).add
        (val p q hpq a b (updateSlot f i v₁) m g)
        (val p q hpq a b (updateSlot f i v₂) m g)
  map_smul_f : ∀ p q hpq a b f m g (i : Fin p) r v,
    val p q hpq a b (updateSlot f i ((A.hom _ _).smul r v)) m g =
      (φ.hom (a 0) (b (Fin.last q))).smul r (val p q hpq a b (updateSlot f i v) m g)
  map_add_m : ∀ p q hpq a b f m₁ m₂ g,
    val p q hpq a b f ((φ.hom _ _).add m₁ m₂) g =
      (φ.hom (a 0) (b (Fin.last q))).add (val p q hpq a b f m₁ g) (val p q hpq a b f m₂ g)
  map_smul_m : ∀ p q hpq a b f r m g,
    val p q hpq a b f ((φ.hom _ _).smul r m) g =
      (φ.hom (a 0) (b (Fin.last q))).smul r (val p q hpq a b f m g)
  map_add_g : ∀ p q hpq a b f m g (j : Fin q) v₁ v₂,
    val p q hpq a b f m (updateSlot g j ((B.hom _ _).add v₁ v₂)) =
      (φ.hom (a 0) (b (Fin.last q))).add
        (val p q hpq a b f m (updateSlot g j v₁))
        (val p q hpq a b f m (updateSlot g j v₂))
  map_smul_g : ∀ p q hpq a b f m g (j : Fin q) r v,
    val p q hpq a b f m (updateSlot g j ((B.hom _ _).smul r v)) =
      (φ.hom (a 0) (b (Fin.last q))).smul r (val p q hpq a b f m (updateSlot g j v))

/-- The `k`-module `BarHom^n_{A-B}(φ, φ)`. -/
def BarHomMod {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat) : ModData k where
  Carrier := BarHom A B φ n
  zero :=
    { val := fun _ _ _ a b _ _ _ => (φ.hom (a 0) (b (Fin.last _))).zero
      map_add_f := fun _ _ _ _ _ _ _ _ _ _ _ => ((φ.hom _ _).zero_add _).symm
      map_smul_f := fun _ _ _ _ _ _ _ _ _ r _ => ((modLaws (φ.hom _ _)).smul_zero r).symm
      map_add_m := fun _ _ _ _ _ _ _ _ _ => ((φ.hom _ _).zero_add _).symm
      map_smul_m := fun _ _ _ _ _ _ r _ _ => ((modLaws (φ.hom _ _)).smul_zero r).symm
      map_add_g := fun _ _ _ _ _ _ _ _ _ _ _ => ((φ.hom _ _).zero_add _).symm
      map_smul_g := fun _ _ _ _ _ _ _ _ _ r _ => ((modLaws (φ.hom _ _)).smul_zero r).symm }
  add α β :=
    { val := fun p q hpq a b f m g =>
        (φ.hom (a 0) (b (Fin.last q))).add (α.val p q hpq a b f m g) (β.val p q hpq a b f m g)
      map_add_f := fun p q hpq a b f m g i v₁ v₂ => by
        rw [α.map_add_f, β.map_add_f]
        let H := φ.hom (a 0) (b (Fin.last q))
        rw [H.add_assoc, ← H.add_assoc (α.val p q hpq a b (updateSlot f i v₂) m g),
            H.add_comm (α.val p q hpq a b (updateSlot f i v₂) m g), H.add_assoc, ← H.add_assoc]
      map_smul_f := fun p q hpq a b f m g i r v => by
        rw [α.map_smul_f, β.map_smul_f, (φ.hom _ _).smul_add]
      map_add_m := fun p q hpq a b f m₁ m₂ g => by
        rw [α.map_add_m, β.map_add_m]
        let H := φ.hom (a 0) (b (Fin.last q))
        rw [H.add_assoc, ← H.add_assoc (α.val p q hpq a b f m₂ g),
            H.add_comm (α.val p q hpq a b f m₂ g), H.add_assoc, ← H.add_assoc]
      map_smul_m := fun p q hpq a b f r m g => by
        rw [α.map_smul_m, β.map_smul_m, (φ.hom _ _).smul_add]
      map_add_g := fun p q hpq a b f m g j v₁ v₂ => by
        rw [α.map_add_g, β.map_add_g]
        let H := φ.hom (a 0) (b (Fin.last q))
        rw [H.add_assoc, ← H.add_assoc (α.val p q hpq a b f m (updateSlot g j v₂)),
            H.add_comm (α.val p q hpq a b f m (updateSlot g j v₂)), H.add_assoc, ← H.add_assoc]
      map_smul_g := fun p q hpq a b f m g j r v => by
        rw [α.map_smul_g, β.map_smul_g, (φ.hom _ _).smul_add] }
  neg α :=
    { val := fun p q hpq a b f m g =>
        (φ.hom (a 0) (b (Fin.last q))).neg (α.val p q hpq a b f m g)
      map_add_f := fun p q hpq a b f m g i v₁ v₂ => by rw [α.map_add_f, (modLaws _).neg_add]
      map_smul_f := fun p q hpq a b f m g i r v => by rw [α.map_smul_f, ← (modLaws _).smul_neg]
      map_add_m := fun p q hpq a b f m₁ m₂ g => by rw [α.map_add_m, (modLaws _).neg_add]
      map_smul_m := fun p q hpq a b f r m g => by rw [α.map_smul_m, ← (modLaws _).smul_neg]
      map_add_g := fun p q hpq a b f m g j v₁ v₂ => by rw [α.map_add_g, (modLaws _).neg_add]
      map_smul_g := fun p q hpq a b f m g j r v => by rw [α.map_smul_g, ← (modLaws _).smul_neg] }
  smul r α :=
    { val := fun p q hpq a b f m g =>
        (φ.hom (a 0) (b (Fin.last q))).smul r (α.val p q hpq a b f m g)
      map_add_f := fun p q hpq a b f m g i v₁ v₂ => by rw [α.map_add_f, (φ.hom _ _).smul_add]
      map_smul_f := fun p q hpq a b f m g i s v => by
        rw [α.map_smul_f, ← (φ.hom _ _).mul_smul, k.mul_comm, (φ.hom _ _).mul_smul]
      map_add_m := fun p q hpq a b f m₁ m₂ g => by rw [α.map_add_m, (φ.hom _ _).smul_add]
      map_smul_m := fun p q hpq a b f s m g => by
        rw [α.map_smul_m, ← (φ.hom _ _).mul_smul, k.mul_comm, (φ.hom _ _).mul_smul]
      map_add_g := fun p q hpq a b f m g j v₁ v₂ => by rw [α.map_add_g, (φ.hom _ _).smul_add]
      map_smul_g := fun p q hpq a b f m g j s v => by
        rw [α.map_smul_g, ← (φ.hom _ _).mul_smul, k.mul_comm, (φ.hom _ _).mul_smul] }
  add_assoc α β γ := by cases α; cases β; cases γ; congr; funext p q hpq a b f m g; exact (φ.hom _ _).add_assoc _ _ _
  add_comm α β := by cases α; cases β; congr; funext p q hpq a b f m g; exact (φ.hom _ _).add_comm _ _
  zero_add α := by cases α; congr; funext p q hpq a b f m g; exact (φ.hom _ _).zero_add _
  add_neg α := by cases α; congr; funext p q hpq a b f m g; exact (φ.hom _ _).add_neg _
  smul_add r α β := by cases α; cases β; congr; funext p q hpq a b f m g; exact (φ.hom _ _).smul_add _ _ _
  add_smul r s α := by cases α; congr; funext p q hpq a b f m g; exact (φ.hom _ _).add_smul _ _ _
  mul_smul r s α := by cases α; congr; funext p q hpq a b f m g; exact (φ.hom _ _).mul_smul _ _ _
  one_smul α := by cases α; congr; funext p q hpq a b f m g; exact (φ.hom _ _).one_smul _

/-- Zero linear map between any two `k`-modules. -/
def zeroLinMap {k : CommRingData} (M N : ModData k) : LinMap M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add _).symm
  map_smul r _ := ((modLaws N).smul_zero r).symm

/-- Exactness of `M₁ →[f] M₂ →[g] M₃` at `M₂`: `im(f) = ker(g)`. -/
def IsExactAt {k : CommRingData} {M₁ M₂ M₃ : ModData k}
    (f : LinMap M₁ M₂) (g : LinMap M₂ M₃) : Prop :=
  (∀ x, g.toFun (f.toFun x) = M₃.zero) ∧
  (∀ y, g.toFun y = M₃.zero → ∃ x, f.toFun x = y)

/-! ## 5. Main Theorem (MathOverflow 503848) -/

/--
**Main Theorem (Hochschild (Co)homology of a Semiorthogonal Decomposition).**

For any commutative ring `k`, any `k`-linear categories `A` and `B`, and any
`A`-`B`-bimodule `φ`, let `𝒞 = ⟨A, B⟩_φ` be the upper-triangular semiorthogonal gluing
(`gluedCat A B φ`). Then:

1. **(Bimodule short exact sequence)** There exist `𝒞`-`𝒞`-bimodule morphisms
   `ι : φ̃ → Δ_𝒞` and `π : Δ_𝒞 → Δ̃_A ⊕ Δ̃_B` forming a degreewise exact short exact sequence
   `0 → φ̃ → Δ_𝒞 → Δ̃_A ⊕ Δ̃_B → 0` (injective `ι`, surjective `π`, `im(ι) = ker(π)`).
2. **(Additivity of Hochschild homology)** There exist Hochschild boundaries `b_𝒞, b_A, b_B`
   satisfying `b ∘ b = 0` such that:
   - the cyclic bar subcomplex `C_n(𝒞, φ̃)` vanishes identically for all `n`,
   - `C_n(𝒞) ≅ C_n(A) ⊕ C_n(B)` as chain complexes (commuting strictly with `b`), and
   - `HH_n(𝒞) ≅ HH_n(A) ⊕ HH_n(B)` as `k`-modules for every `n ∈ ℕ`.
3. **(Cochain short exact sequence & shifted `BarHom` identification)** There exist Hochschild
   coboundaries `d_𝒞, d_φ̃, d_A, d_B` (`d ∘ d = 0`) and a coboundary `d_Bar` on `BarHom^•(φ, φ)`
   (`d_Bar ∘ d_Bar = 0`) such that:
   - `0 → C^n(𝒞, φ̃) →[ι_*] C^n(𝒞) →[π_*] C^n(A) ⊕ C^n(B) → 0` is a short exact sequence of
     cochain complexes for every `n`,
   - `C^0(𝒞, φ̃) = 0`, and
   - `C^{n+1}(𝒞, φ̃) ≅ BarHom^n_{A-B}(φ, φ)` as cochain complexes for every `n`.
4. **(Long exact sequence / distinguished triangle in Hochschild cohomology)** Passing to
   cohomology `HH^n(𝒞)`, `HH^n(A) ⊕ HH^n(B)`, and `Ext^n_{A-B}(φ, φ) = H^n(BarHom^•(φ, φ))`,
   there exist `k`-linear maps `π^{*,n}`, `δ^n`, `j^{*,n}` making the sequence
   `0 → HH^0(𝒞) →[π^{*,0}] HH^0(A) ⊕ HH^0(B) →[δ^0] Ext^0(φ, φ) →[j^{*,0}] HH^1(𝒞) → ...`
   exact at every spot (`π^{*,0}` injective; exact at `HH^n(A) ⊕ HH^n(B)`, `Ext^n(φ, φ)`,
   and `HH^{n+1}(𝒞)` for all `n`), with `δ^0` given on degree-0 cocycles `(z_A, z_B)` by
   `m ↦ actR m (z_B b) - actL (z_A a) m`.
5. **(Orthogonal splitting vs. non-additivity witness)**
   - When `φ = 0`, `HH^n(𝒞) ≅ HH^n(A) ⊕ HH^n(B)` for all `n`.
   - For `A = B = ringCat intRing` and `φ = diagBimodule (ringCat intRing)` (the upper-triangular
     matrix ring `T_2(ℤ)`), `HH_0(T_2(ℤ)) ≅ ℤ ⊕ ℤ` whereas `HH^0(T_2(ℤ)) ≅ ℤ`,
     witnessing that `HH^0` is not additive.
-/
theorem main :
    (∀ (k : CommRingData) (A B : LinearCat k) (φ : Bimodule A B),
      let C := gluedCat A B φ
      -- Part 1: Bimodule short exact sequence 0 → φ̃ → Δ_𝒞 → Δ̃_A ⊕ Δ̃_B → 0
      (∃ (ι : BimoduleHom (extPhi A B φ) (diagBimodule C))
         (π : BimoduleHom (diagBimodule C) (prodBimodule (extDiagA A B φ) (extDiagB A B φ))),
        ∀ x y,
          (∀ u₁ u₂, (ι.toMap x y).toFun u₁ = (ι.toMap x y).toFun u₂ → u₁ = u₂) ∧
          (∀ w, ∃ v, (π.toMap x y).toFun v = w) ∧
          IsExactAt (ι.toMap x y) (π.toMap x y)) ∧
      -- Part 2: Additivity of Hochschild homology HH_n(𝒞) ≅ HH_n(A) ⊕ HH_n(B)
      (∃ (bC : ∀ n, LinMap (HHChain C (diagBimodule C) (n + 1)) (HHChain C (diagBimodule C) n))
         (bA : ∀ n, LinMap (HHChain A (diagBimodule A) (n + 1)) (HHChain A (diagBimodule A) n))
         (bB : ∀ n, LinMap (HHChain B (diagBimodule B) (n + 1)) (HHChain B (diagBimodule B) n))
         (eChain : ∀ n, LinEquiv (HHChain C (diagBimodule C) n)
           (prodMod (HHChain A (diagBimodule A) n) (HHChain B (diagBimodule B) n))),
        (∀ n, IsHochschildBoundary C (diagBimodule C) n (bC n) ∧
              IsHochschildBoundary A (diagBimodule A) n (bA n) ∧
              IsHochschildBoundary B (diagBimodule B) n (bB n)) ∧
        (∀ n x, (bC n).toFun ((bC (n + 1)).toFun x) = (HHChain C (diagBimodule C) n).zero) ∧
        (∀ n x, (bA n).toFun ((bA (n + 1)).toFun x) = (HHChain A (diagBimodule A) n).zero) ∧
        (∀ n x, (bB n).toFun ((bB (n + 1)).toFun x) = (HHChain B (diagBimodule B) n).zero) ∧
        (∀ n (c : (HHChain C (extPhi A B φ) n).Carrier), c = (HHChain C (extPhi A B φ) n).zero) ∧
        (∀ n c, (eChain n).toMap.toFun ((bC n).toFun c) =
          ((bA n).toFun ((eChain (n + 1)).toMap.toFun c).1,
           (bB n).toFun ((eChain (n + 1)).toMap.toFun c).2)) ∧
        (∀ n,
          let H_C := match n with
            | 0 => HomologyMod (bC 0) (zeroLinMap _ (zeroMod k))
            | m + 1 => HomologyMod (bC (m + 1)) (bC m)
          let H_A := match n with
            | 0 => HomologyMod (bA 0) (zeroLinMap _ (zeroMod k))
            | m + 1 => HomologyMod (bA (m + 1)) (bA m)
          let H_B := match n with
            | 0 => HomologyMod (bB 0) (zeroLinMap _ (zeroMod k))
            | m + 1 => HomologyMod (bB (m + 1)) (bB m)
          Nonempty (LinEquiv H_C (prodMod H_A H_B)))) ∧
      -- Parts 3 & 4: Cochain SES, BarHom shift iso, and long exact sequence in cohomology
      (∃ (dC : ∀ n, LinMap (HHCochainMod C (diagBimodule C) n) (HHCochainMod C (diagBimodule C) (n + 1)))
         (dP : ∀ n, LinMap (HHCochainMod C (extPhi A B φ) n) (HHCochainMod C (extPhi A B φ) (n + 1)))
         (dA : ∀ n, LinMap (HHCochainMod A (diagBimodule A) n) (HHCochainMod A (diagBimodule A) (n + 1)))
         (dB : ∀ n, LinMap (HHCochainMod B (diagBimodule B) n) (HHCochainMod B (diagBimodule B) (n + 1)))
         (dBar : ∀ n, LinMap (BarHomMod A B φ n) (BarHomMod A B φ (n + 1)))
         (ιc : ∀ n, LinMap (HHCochainMod C (extPhi A B φ) n) (HHCochainMod C (diagBimodule C) n))
         (πc : ∀ n, LinMap (HHCochainMod C (diagBimodule C) n)
           (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)))
         (shiftIso : ∀ n, LinEquiv (HHCochainMod C (extPhi A B φ) (n + 1)) (BarHomMod A B φ n)),
        (∀ n, IsHochschildCoboundary C (diagBimodule C) n (dC n) ∧
              IsHochschildCoboundary C (extPhi A B φ) n (dP n) ∧
              IsHochschildCoboundary A (diagBimodule A) n (dA n) ∧
              IsHochschildCoboundary B (diagBimodule B) n (dB n)) ∧
        (∀ n x, (dC (n + 1)).toFun ((dC n).toFun x) = (HHCochainMod C (diagBimodule C) (n + 2)).zero) ∧
        (∀ n x, (dA (n + 1)).toFun ((dA n).toFun x) = (HHCochainMod A (diagBimodule A) (n + 2)).zero) ∧
        (∀ n x, (dB (n + 1)).toFun ((dB n).toFun x) = (HHCochainMod B (diagBimodule B) (n + 2)).zero) ∧
        (∀ n x, (dBar (n + 1)).toFun ((dBar n).toFun x) = (BarHomMod A B φ (n + 2)).zero) ∧
        (∀ (α : (HHCochainMod C (extPhi A B φ) 0).Carrier), α = (HHCochainMod C (extPhi A B φ) 0).zero) ∧
        (∀ n,
          (∀ u₁ u₂, (ιc n).toFun u₁ = (ιc n).toFun u₂ → u₁ = u₂) ∧
          (∀ w, ∃ v, (πc n).toFun v = w) ∧
          IsExactAt (ιc n) (πc n) ∧
          (∀ u, (dC n).toFun ((ιc n).toFun u) = (ιc (n + 1)).toFun ((dP n).toFun u)) ∧
          (∀ v, (πc (n + 1)).toFun ((dC n).toFun v) =
            ((dA n).toFun ((πc n).toFun v).1, (dB n).toFun ((πc n).toFun v).2)) ∧
          (∀ u, (shiftIso (n + 1)).toMap.toFun ((dP (n + 1)).toFun u) =
            (dBar n).toFun ((shiftIso n).toMap.toFun u))) ∧
        (let HHC := fun n => match n with
           | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dC 0)
           | m + 1 => HomologyMod (dC m) (dC (m + 1))
         let HHA := fun n => match n with
           | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dA 0)
           | m + 1 => HomologyMod (dA m) (dA (m + 1))
         let HHB := fun n => match n with
           | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dB 0)
           | m + 1 => HomologyMod (dB m) (dB (m + 1))
         let ExtPhi := fun n => match n with
           | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dBar 0)
           | m + 1 => HomologyMod (dBar m) (dBar (m + 1))
         ∃ (πH : ∀ n, LinMap (HHC n) (prodMod (HHA n) (HHB n)))
           (δH : ∀ n, LinMap (prodMod (HHA n) (HHB n)) (ExtPhi n))
           (jH : ∀ n, LinMap (ExtPhi n) (HHC (n + 1))),
           (∀ x₁ x₂, (πH 0).toFun x₁ = (πH 0).toFun x₂ → x₁ = x₂) ∧
           (∀ n, IsExactAt (πH n) (δH n) ∧
                 IsExactAt (δH n) (jH n) ∧
                 IsExactAt (jH n) (πH (n + 1))) ∧
           (∀ (zA : { α : HHCochain A (diagBimodule A) 0 // (dA 0).toFun α = (HHCochainMod A (diagBimodule A) 1).zero })
              (zB : { β : HHCochain B (diagBimodule B) 0 // (dB 0).toFun β = (HHCochainMod B (diagBimodule B) 1).zero }),
              ∃ (w : { γ : BarHom A B φ 0 // (dBar 0).toFun γ = (BarHomMod A B φ 1).zero }),
                (δH 0).toFun (Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dA 0)) zA,
                              Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dB 0)) zB) =
                  Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dBar 0)) w ∧
                ∀ (a : A.Obj) (b : B.Obj) (m : (φ.hom a b).Carrier),
                  w.val.val 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) =
                    (φ.hom a b).sub
                      (φ.actR m (zB.val.val (fun _ => b) (fun i => Fin.elim0 i)))
                      (φ.actL (zA.val.val (fun _ => a) (fun i => Fin.elim0 i)) m)) ∧
           -- Part 5a: When φ = 0, HH^n(𝒞) ≅ HH^n(A) ⊕ HH^n(B) for all n
           ((∀ a b (m : (φ.hom a b).Carrier), m = (φ.hom a b).zero) →
             ∀ n, Nonempty (LinEquiv (HHC n) (prodMod (HHA n) (HHB n))))))) ∧
    -- Part 5b: Concrete non-additivity witness T_2(ℤ) = ⟨ℤ, ℤ⟩_ℤ
    (let Z := ringCat intRing
     let T2 := gluedCat Z Z (diagBimodule Z)
     (∃ (bT : ∀ n, LinMap (HHChain T2 (diagBimodule T2) (n + 1)) (HHChain T2 (diagBimodule T2) n)),
        IsHochschildBoundary T2 (diagBimodule T2) 0 (bT 0) ∧
        Nonempty (LinEquiv
          (HomologyMod (bT 0) (zeroLinMap _ (zeroMod intRing)))
          (prodMod (selfMod intRing) (selfMod intRing)))) ∧
     (∃ (dT : LinMap (HHCochainMod T2 (diagBimodule T2) 0) (HHCochainMod T2 (diagBimodule T2) 1)),
        IsHochschildCoboundary T2 (diagBimodule T2) 0 dT ∧
        Nonempty (LinEquiv
          (HomologyMod (zeroLinMap (zeroMod intRing) _) dT)
          (selfMod intRing)))) := by
  sorry

end OMA.S_mo_503848
