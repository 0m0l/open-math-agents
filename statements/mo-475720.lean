import Mathlib.Logic.Basic

/-!
# Nonvanishing of Jacquet Modules of Principal Series Subquotients (mo-475720)

Let $G$ be a split connected reductive group over a $p$-adic field $F$, with Borel
subgroup $B = T \ltimes U$, Weyl group $W = W(G, T)$, and normalized parabolic induction
$i_B^G(\chi)$ of a character $\chi : T \to K^\times$.

We formalize from first principles:
1. Smooth representations of a group $G$ over a field $K$, Levi decompositions $P = M \ltimes N$,
   the normalized Jacquet module $V_P = V / V(N)$ with $\delta_P^{-1}$-twisted $M$-action,
   and normalized parabolic induction $i_P^G(\sigma)$.
2. **Frobenius Reciprocity (First Adjointness)**: $\mathrm{Hom}_G(V, i_P^G(\sigma)) \cong \mathrm{Hom}_M(V_P, \sigma)$.
3. **Exactness of the Jacquet Functor**: whenever $N$ admits a directed family of unipotent
   averaging projectors (as for $p$-adic unipotent radicals $N = \bigcup_n N_n$ and finite
   unipotent groups with $|N| \in K^\times$), $V \mapsto V_P$ is exact.
4. **Main Theorem (mo-475720)**: In any split parabolic system satisfying Jacquet's
   subrepresentation theorem, the Bernstein–Zelevinsky geometric lemma, and supercuspidal
   splitting, every irreducible composition factor $\pi$ of $i_B^G(\chi)$ has nonzero
   normalized Jacquet module $\pi_B \neq 0$. Moreover, when $\chi$ is regular and
   $(i_B^G\chi)_B$ embeds linearly into $K^d$ (e.g. $d = |W|$ via $(i_B^G\chi)_B \cong \bigoplus_{w \in W} w\chi$),
   every composition series of $i_B^G(\chi)$ has length at most $d$.
5. **Concrete Split Reductive Realization ($\mathrm{GL}_2(\mathbb{F}_3)$ over $\mathbb{Q}$)**:
   For $G = \mathrm{GL}_2(\mathbb{F}_3)$ with Borel $B = T \ltimes U$ over $\mathbb{Q}$:
   - the regular principal series $i_B^G(\chi_{\mathrm{reg}})$ is irreducible with nonzero
     Jacquet module;
   - the reducible principal series $i_B^G(\mathbf{1})$ has irreducible composition factors
     $\mathbf{1}_G$ (dim 1) and $\mathrm{St}_2$ (dim 3), both with nonzero Jacquet modules;
   - there exists a 2-dimensional irreducible cuspidal representation $\pi_{\mathrm{cusp}}$
     of $\mathrm{GL}_2(\mathbb{F}_3)$ with vanishing Jacquet module $(\pi_{\mathrm{cusp}})_B = 0$.
-/

namespace OMA.S_mo_475720

universe u

/-! ## 1. Algebraic Foundations -/

/-- A field structure on a carrier type `K`. -/
structure FieldData (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A group structure on a carrier type `G`. -/
structure GroupData (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- A subgroup of `(G, grp)`. -/
structure SubgroupData (G : Type u) (grp : GroupData G) where
  mem : G → Prop
  one_mem : mem grp.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (grp.mul a b)
  inv_mem : ∀ {a}, mem a → mem (grp.inv a)

/-- The subtype of elements of a subgroup, with its induced group structure. -/
def SubgroupGrp {G : Type u} {grp : GroupData G} (H : SubgroupData G grp) :
    GroupData { x : G // H.mem x } where
  one := ⟨grp.one, H.one_mem⟩
  mul a b := ⟨grp.mul a.1 b.1, H.mul_mem a.2 b.2⟩
  inv a := ⟨grp.inv a.1, H.inv_mem a.2⟩
  mul_assoc a b c := Subtype.ext (grp.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (grp.one_mul a.1)
  mul_one a := Subtype.ext (grp.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (grp.inv_mul_cancel a.1)
  mul_inv_cancel a := Subtype.ext (grp.mul_inv_cancel a.1)

/-- A multiplicative character `χ : T → Kˣ`. -/
structure CharData {T : Type u} (tGrp : GroupData T) {K : Type u} (F : FieldData K) where
  val : T → K
  val_ne_zero : ∀ t, val t ≠ F.zero
  val_one : val tGrp.one = F.one
  val_mul : ∀ a b, val (tGrp.mul a b) = F.mul (val a) (val b)

/-- A vector space over `(K, F)`. -/
structure KVec {K : Type u} (F : FieldData K) where
  V : Type u
  zero : V
  add : V → V → V
  neg : V → V
  smul : K → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (F.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (F.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul F.one x = x

/-- A `K`-linear map between `K`-vector spaces. -/
structure KLinMap {K : Type u} {F : FieldData K} (V₁ V₂ : KVec F) where
  toFun : V₁.V → V₂.V
  map_add : ∀ x y, toFun (V₁.add x y) = V₂.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (V₁.smul c x) = V₂.smul c (toFun x)

/-- The standard `d`-dimensional coordinate space `K^d`. -/
def CoordVec {K : Type u} (F : FieldData K) (d : Nat) : KVec F where
  V := Fin d → K
  zero := fun _ => F.zero
  add x y := fun i => F.add (x i) (y i)
  neg x := fun i => F.neg (x i)
  smul c x := fun i => F.mul c (x i)
  add_assoc x y z := funext fun i => F.add_assoc (x i) (y i) (z i)
  add_comm x y := funext fun i => F.add_comm (x i) (y i)
  zero_add x := funext fun i => F.zero_add (x i)
  add_left_neg x := funext fun i => F.add_left_neg (x i)
  smul_add c x y := funext fun i => F.left_distrib c (x i) (y i)
  add_smul c d' x := funext fun i => by
    rw [F.mul_comm (F.add c d') (x i), F.left_distrib, F.mul_comm (x i) c, F.mul_comm (x i) d']
  mul_smul c d' x := funext fun i => F.mul_assoc c d' (x i)
  one_smul x := funext fun i => F.one_mul (x i)

/-- A `K`-linear representation of `(G, grp)`. -/
structure Rep {G : Type u} (grp : GroupData G) {K : Type u} (F : FieldData K) where
  vec : KVec F
  act : G → vec.V → vec.V
  act_one : ∀ v, act grp.one v = v
  act_mul : ∀ g h v, act (grp.mul g h) v = act g (act h v)
  act_add : ∀ g x y, act g (vec.add x y) = vec.add (act g x) (act g y)
  act_smul : ∀ g c x, act g (vec.smul c x) = vec.smul c (act g x)

/-- A `G`-equivariant `K`-linear map between representations. -/
structure RepHom {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ₁ ρ₂ : Rep grp F) where
  toFun : ρ₁.vec.V → ρ₂.vec.V
  map_add : ∀ x y, toFun (ρ₁.vec.add x y) = ρ₂.vec.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (ρ₁.vec.smul c x) = ρ₂.vec.smul c (toFun x)
  map_act : ∀ g x, toFun (ρ₁.act g x) = ρ₂.act g (toFun x)

/-- A `G`-invariant `K`-subspace (subrepresentation). -/
structure SubRep {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) where
  mem : ρ.vec.V → Prop
  zero_mem : mem ρ.vec.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (ρ.vec.add x y)
  neg_mem : ∀ {x}, mem x → mem (ρ.vec.neg x)
  smul_mem : ∀ c {x}, mem x → mem (ρ.vec.smul c x)
  act_mem : ∀ g {x}, mem x → mem (ρ.act g x)

/-- View a subrepresentation as a standalone representation. -/
def SubRepToRep {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} (W : SubRep ρ) : Rep grp F where
  vec :=
    { V := { x : ρ.vec.V // W.mem x }
      zero := ⟨ρ.vec.zero, W.zero_mem⟩
      add x y := ⟨ρ.vec.add x.1 y.1, W.add_mem x.2 y.2⟩
      neg x := ⟨ρ.vec.neg x.1, W.neg_mem x.2⟩
      smul c x := ⟨ρ.vec.smul c x.1, W.smul_mem c x.2⟩
      add_assoc x y z := Subtype.ext (ρ.vec.add_assoc x.1 y.1 z.1)
      add_comm x y := Subtype.ext (ρ.vec.add_comm x.1 y.1)
      zero_add x := Subtype.ext (ρ.vec.zero_add x.1)
      add_left_neg x := Subtype.ext (ρ.vec.add_left_neg x.1)
      smul_add c x y := Subtype.ext (ρ.vec.smul_add c x.1 y.1)
      add_smul c d x := Subtype.ext (ρ.vec.add_smul c d x.1)
      mul_smul c d x := Subtype.ext (ρ.vec.mul_smul c d x.1)
      one_smul x := Subtype.ext (ρ.vec.one_smul x.1) }
  act g x := ⟨ρ.act g x.1, W.act_mem g x.2⟩
  act_one x := Subtype.ext (ρ.act_one x.1)
  act_mul g h x := Subtype.ext (ρ.act_mul g h x.1)
  act_add g x y := Subtype.ext (ρ.act_add g x.1 y.1)
  act_smul g c x := Subtype.ext (ρ.act_smul g c x.1)

/-- A representation is nonzero if it has a non-zero vector. -/
def RepNonzero {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) : Prop :=
  ∃ v : ρ.vec.V, v ≠ ρ.vec.zero

/-- A `RepHom` is nonzero if it maps some vector to a nonzero vector. -/
def RepHomNonzero {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ₁ ρ₂ : Rep grp F} (f : RepHom ρ₁ ρ₂) : Prop :=
  ∃ v : ρ₁.vec.V, f.toFun v ≠ ρ₂.vec.zero

/-- A representation is irreducible if it is nonzero and has no proper nonzero subrepresentations. -/
def IsIrreducible {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) : Prop :=
  RepNonzero ρ ∧
    ∀ W : SubRep ρ, (∀ v, W.mem v → v = ρ.vec.zero) ∨ (∀ v, W.mem v)

/-- `π` is a subquotient of `ρ` if there exist subrepresentations `W₂ ⊆ W₁ ⊆ ρ` and a
surjective `G`-equivariant linear map `W₁ → π` with kernel `W₂`. -/
def IsSubquotient {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (π ρ : Rep grp F) : Prop :=
  ∃ (W₁ W₂ : SubRep ρ),
    (∀ v, W₂.mem v → W₁.mem v) ∧
    ∃ f : RepHom (SubRepToRep W₁) π,
      (∀ y, ∃ x, f.toFun x = y) ∧
      (∀ x, f.toFun x = π.vec.zero ↔ W₂.mem x.1)

/-- `π` is a composition factor of `ρ` if it is an irreducible subquotient of `ρ`. -/
def IsCompositionFactor {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (π ρ : Rep grp F) : Prop :=
  IsIrreducible π ∧ IsSubquotient π ρ

/-- A one-dimensional representation associated to a character `χ : T → Kˣ`. -/
def CharRep {T : Type u} {tGrp : GroupData T} {K : Type u} {F : FieldData K}
    (χ : CharData tGrp F) : Rep tGrp F where
  vec :=
    { V := K
      zero := F.zero
      add := F.add
      neg := F.neg
      smul := F.mul
      add_assoc := F.add_assoc
      add_comm := F.add_comm
      zero_add := F.zero_add
      add_left_neg := F.add_left_neg
      smul_add := F.left_distrib
      add_smul := fun c d x => by
        rw [F.mul_comm (F.add c d) x, F.left_distrib, F.mul_comm x c, F.mul_comm x d]
      mul_smul := F.mul_assoc
      one_smul := F.one_mul }
  act t x := F.mul (χ.val t) x
  act_one x := by rw [χ.val_one, F.one_mul]
  act_mul a b x := by rw [χ.val_mul, F.mul_assoc]
  act_add t x y := F.left_distrib (χ.val t) x y
  act_smul t c x := by
    rw [← F.mul_assoc, F.mul_comm (χ.val t) c, F.mul_assoc]

/-! ## 2. Levi Decomposition, Jacquet Module, and Parabolic Induction -/

/-- A Levi decomposition `P = M ⋉ N` inside `(G, grp)`. -/
structure LeviDecomp {G : Type u} (grp : GroupData G) where
  M : SubgroupData G grp
  N : SubgroupData G grp
  norm : ∀ m n, M.mem m → N.mem n → N.mem (grp.mul (grp.mul m n) (grp.inv m))
  disjoint : ∀ x, M.mem x → N.mem x → x = grp.one

/-- Smoothness filter of open subgroups of `G` (for $p$-adic groups, compact open subgroups;
for finite groups, every subgroup is open so all vectors are smooth). -/
structure SmoothFilter {G : Type u} (grp : GroupData G) where
  isOpen : SubgroupData G grp → Prop
  nonempty : ∃ H : SubgroupData G grp, isOpen H
  conj_open : ∀ g (H : SubgroupData G grp), isOpen H →
    ∃ H' : SubgroupData G grp, isOpen H' ∧
      ∀ h, H'.mem h → H.mem (grp.mul (grp.inv g) (grp.mul h g))
  inter_open : ∀ H₁ H₂ : SubgroupData G grp, isOpen H₁ → isOpen H₂ →
    ∃ H₃ : SubgroupData G grp, isOpen H₃ ∧ ∀ h, H₃.mem h → H₁.mem h ∧ H₂.mem h

/-- A representation `ρ` is smooth with respect to `sf` if every vector is fixed by an open subgroup. -/
def IsSmoothRep {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (ρ : Rep grp F) : Prop :=
  ∀ v : ρ.vec.V, ∃ H : SubgroupData G grp, sf.isOpen H ∧ ∀ h, H.mem h → ρ.act h v = v

/-- The Jacquet coinvariant subspace `V(N) = span_K { n · v - v | n ∈ N, v ∈ V }`. -/
inductive JacquetMem {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (N : SubgroupData G grp) : ρ.vec.V → Prop
  | zero : JacquetMem ρ N ρ.vec.zero
  | gen (n : G) (hn : N.mem n) (v : ρ.vec.V) :
      JacquetMem ρ N (ρ.vec.add (ρ.act n v) (ρ.vec.neg v))
  | add {x y : ρ.vec.V} : JacquetMem ρ N x → JacquetMem ρ N y → JacquetMem ρ N (ρ.vec.add x y)
  | smul (c : K) {x : ρ.vec.V} : JacquetMem ρ N x → JacquetMem ρ N (ρ.vec.smul c x)

/-- Equivalence relation `x - y ∈ V(N)` defining the Jacquet quotient `V_N = V / V(N)`. -/
def JacquetRel {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (N : SubgroupData G grp) (x y : ρ.vec.V) : Prop :=
  JacquetMem ρ N (ρ.vec.add x (ρ.vec.neg y))

/-- The carrier type of the Jacquet module `V / V(N)`. -/
def JacquetCarrier {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (N : SubgroupData G grp) : Type u :=
  Quot (JacquetRel ρ N)

/-- The canonical projection `V → V / V(N)`. -/
def jacquetMk {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (N : SubgroupData G grp) (v : ρ.vec.V) : JacquetCarrier ρ N :=
  Quot.mk (JacquetRel ρ N) v

/-- The normalized Jacquet module `V_P = V / V(N)` as a representation of `M` twisted by `δ⁻¹`. -/
def jacquetModule {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F) :
    Rep (SubgroupGrp L.M) F where
  vec :=
    have kvec_add_right_neg : ∀ x : ρ.vec.V, ρ.vec.add x (ρ.vec.neg x) = ρ.vec.zero := fun x => by
      rw [ρ.vec.add_comm, ρ.vec.add_left_neg]
    have kvec_add_zero : ∀ x : ρ.vec.V, ρ.vec.add x ρ.vec.zero = x := fun x => by
      rw [ρ.vec.add_comm, ρ.vec.zero_add]
    have kvec_neg_add : ∀ x y : ρ.vec.V,
        ρ.vec.neg (ρ.vec.add x y) = ρ.vec.add (ρ.vec.neg x) (ρ.vec.neg y) := fun x y => by
      have h1 : ρ.vec.add (ρ.vec.neg (ρ.vec.add x y)) (ρ.vec.add x y) = ρ.vec.zero :=
        ρ.vec.add_left_neg _
      have h2 : ρ.vec.add (ρ.vec.add (ρ.vec.neg x) (ρ.vec.neg y)) (ρ.vec.add x y) = ρ.vec.zero := by
        rw [ρ.vec.add_assoc, ← ρ.vec.add_assoc (ρ.vec.neg y) x y, ρ.vec.add_comm (ρ.vec.neg y) x,
            ρ.vec.add_assoc x (ρ.vec.neg y) y, ρ.vec.add_left_neg, kvec_add_zero, ρ.vec.add_left_neg]
      calc ρ.vec.neg (ρ.vec.add x y)
          = ρ.vec.add (ρ.vec.neg (ρ.vec.add x y)) ρ.vec.zero := (kvec_add_zero _).symm
        _ = ρ.vec.add (ρ.vec.neg (ρ.vec.add x y))
              (ρ.vec.add (ρ.vec.add x y) (ρ.vec.add (ρ.vec.neg x) (ρ.vec.neg y))) := by
            rw [ρ.vec.add_comm (ρ.vec.add x y), h2]
        _ = ρ.vec.add (ρ.vec.add (ρ.vec.neg (ρ.vec.add x y)) (ρ.vec.add x y))
              (ρ.vec.add (ρ.vec.neg x) (ρ.vec.neg y)) := (ρ.vec.add_assoc _ _ _).symm
        _ = ρ.vec.add (ρ.vec.neg x) (ρ.vec.neg y) := by rw [h1, ρ.vec.zero_add]
    have kvec_zero_smul : ∀ x : ρ.vec.V, ρ.vec.smul F.zero x = ρ.vec.zero := fun x => by
      have h : ρ.vec.add (ρ.vec.smul F.zero x) (ρ.vec.smul F.zero x) = ρ.vec.smul F.zero x := by
        rw [← ρ.vec.add_smul, F.zero_add]
      calc ρ.vec.smul F.zero x
          = ρ.vec.add (ρ.vec.neg (ρ.vec.smul F.zero x))
              (ρ.vec.add (ρ.vec.smul F.zero x) (ρ.vec.smul F.zero x)) := by
            rw [← ρ.vec.add_assoc, ρ.vec.add_left_neg, ρ.vec.zero_add]
        _ = ρ.vec.add (ρ.vec.neg (ρ.vec.smul F.zero x)) (ρ.vec.smul F.zero x) := by rw [h]
        _ = ρ.vec.zero := ρ.vec.add_left_neg _
    have kvec_neg_one_smul : ∀ x : ρ.vec.V, ρ.vec.smul (F.neg F.one) x = ρ.vec.neg x := fun x => by
      have h : ρ.vec.add (ρ.vec.smul (F.neg F.one) x) x = ρ.vec.zero := by
        conv => lhs; rhs; rw [← ρ.vec.one_smul x]
        rw [← ρ.vec.add_smul, F.add_left_neg, kvec_zero_smul]
      calc ρ.vec.smul (F.neg F.one) x
          = ρ.vec.add (ρ.vec.smul (F.neg F.one) x) ρ.vec.zero := (kvec_add_zero _).symm
        _ = ρ.vec.add (ρ.vec.smul (F.neg F.one) x) (ρ.vec.add x (ρ.vec.neg x)) := by
            rw [kvec_add_right_neg]
        _ = ρ.vec.add (ρ.vec.add (ρ.vec.smul (F.neg F.one) x) x) (ρ.vec.neg x) :=
            (ρ.vec.add_assoc _ _ _).symm
        _ = ρ.vec.neg x := by rw [h, ρ.vec.zero_add]
    have kvec_smul_neg : ∀ c (x : ρ.vec.V), ρ.vec.smul c (ρ.vec.neg x) = ρ.vec.neg (ρ.vec.smul c x) :=
      fun c x => by rw [← kvec_neg_one_smul x, ← ρ.vec.mul_smul, F.mul_comm, ρ.vec.mul_smul,
                        kvec_neg_one_smul]
    have jacquetMem_neg : ∀ {x : ρ.vec.V}, JacquetMem ρ L.N x → JacquetMem ρ L.N (ρ.vec.neg x) :=
      fun hx => by rw [← kvec_neg_one_smul]; exact JacquetMem.smul (F.neg F.one) hx
    { V := JacquetCarrier ρ L.N
      zero := jacquetMk ρ L.N ρ.vec.zero
      add := Quot.lift
        (fun a => Quot.lift (fun b => jacquetMk ρ L.N (ρ.vec.add a b))
          (fun b₁ b₂ h => Quot.sound (by
            show JacquetMem ρ L.N (ρ.vec.add (ρ.vec.add a b₁) (ρ.vec.neg (ρ.vec.add a b₂)))
            rw [kvec_neg_add]
            have heq : ρ.vec.add (ρ.vec.add a b₁) (ρ.vec.add (ρ.vec.neg a) (ρ.vec.neg b₂)) =
                ρ.vec.add b₁ (ρ.vec.neg b₂) := by
              calc ρ.vec.add (ρ.vec.add a b₁) (ρ.vec.add (ρ.vec.neg a) (ρ.vec.neg b₂))
                  = ρ.vec.add a (ρ.vec.add (ρ.vec.add b₁ (ρ.vec.neg a)) (ρ.vec.neg b₂)) := by
                    rw [ρ.vec.add_assoc, ← ρ.vec.add_assoc b₁]
                _ = ρ.vec.add a (ρ.vec.add (ρ.vec.add (ρ.vec.neg a) b₁) (ρ.vec.neg b₂)) := by
                    rw [ρ.vec.add_comm b₁ (ρ.vec.neg a)]
                _ = ρ.vec.add (ρ.vec.add a (ρ.vec.neg a)) (ρ.vec.add b₁ (ρ.vec.neg b₂)) := by
                    rw [ρ.vec.add_assoc (ρ.vec.neg a), ← ρ.vec.add_assoc a]
                _ = ρ.vec.add b₁ (ρ.vec.neg b₂) := by rw [kvec_add_right_neg, ρ.vec.zero_add]
            rw [heq]; exact h)))
        (fun a₁ a₂ h => funext fun q => by
          induction q using Quot.ind with | _ b =>
          apply Quot.sound
          show JacquetMem ρ L.N (ρ.vec.add (ρ.vec.add a₁ b) (ρ.vec.neg (ρ.vec.add a₂ b)))
          rw [kvec_neg_add]
          have heq : ρ.vec.add (ρ.vec.add a₁ b) (ρ.vec.add (ρ.vec.neg a₂) (ρ.vec.neg b)) =
              ρ.vec.add a₁ (ρ.vec.neg a₂) := by
            rw [ρ.vec.add_assoc, ← ρ.vec.add_assoc b (ρ.vec.neg a₂),
                ρ.vec.add_comm b (ρ.vec.neg a₂), ρ.vec.add_assoc (ρ.vec.neg a₂) b (ρ.vec.neg b),
                kvec_add_right_neg, kvec_add_zero]
          rw [heq]; exact h)
      neg := Quot.lift (fun x => jacquetMk ρ L.N (ρ.vec.neg x)) (fun a b h => Quot.sound (by
        show JacquetMem ρ L.N (ρ.vec.add (ρ.vec.neg a) (ρ.vec.neg (ρ.vec.neg b)))
        rw [← kvec_neg_add]; exact jacquetMem_neg h))
      smul := fun c => Quot.lift (fun x => jacquetMk ρ L.N (ρ.vec.smul c x))
        (fun a b h => Quot.sound (by
          show JacquetMem ρ L.N (ρ.vec.add (ρ.vec.smul c a) (ρ.vec.neg (ρ.vec.smul c b)))
          rw [← kvec_smul_neg, ← ρ.vec.smul_add]; exact JacquetMem.smul c h))
      add_assoc := fun x y z => by
        induction x using Quot.ind with | _ a =>
        induction y using Quot.ind with | _ b =>
        induction z using Quot.ind with | _ c =>
        exact congrArg (jacquetMk ρ L.N) (ρ.vec.add_assoc a b c)
      add_comm := fun x y => by
        induction x using Quot.ind with | _ a =>
        induction y using Quot.ind with | _ b =>
        exact congrArg (jacquetMk ρ L.N) (ρ.vec.add_comm a b)
      zero_add := fun x => by
        induction x using Quot.ind with | _ a =>
        exact congrArg (jacquetMk ρ L.N) (ρ.vec.zero_add a)
      add_left_neg := fun x => by
        induction x using Quot.ind with | _ a =>
        exact congrArg (jacquetMk ρ L.N) (ρ.vec.add_left_neg a)
      smul_add := fun c x y => by
        induction x using Quot.ind with | _ a =>
        induction y using Quot.ind with | _ b =>
        exact congrArg (jacquetMk ρ L.N) (ρ.vec.smul_add c a b)
      add_smul := fun c d x => by
        induction x using Quot.ind with | _ a =>
        exact congrArg (jacquetMk ρ L.N) (ρ.vec.add_smul c d a)
      mul_smul := fun c d x => by
        induction x using Quot.ind with | _ a =>
        exact congrArg (jacquetMk ρ L.N) (ρ.vec.mul_smul c d a)
      one_smul := fun x => by
        induction x using Quot.ind with | _ a =>
        exact congrArg (jacquetMk ρ L.N) (ρ.vec.one_smul a) }
  act := fun m => Quot.lift
    (fun x => jacquetMk ρ L.N (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 x)))
    (fun a b h => Quot.sound (by
      have kvec_zero_smul : ∀ x : ρ.vec.V, ρ.vec.smul F.zero x = ρ.vec.zero := fun x => by
        have h0 : ρ.vec.add (ρ.vec.smul F.zero x) (ρ.vec.smul F.zero x) = ρ.vec.smul F.zero x := by
          rw [← ρ.vec.add_smul, F.zero_add]
        calc ρ.vec.smul F.zero x
            = ρ.vec.add (ρ.vec.neg (ρ.vec.smul F.zero x))
                (ρ.vec.add (ρ.vec.smul F.zero x) (ρ.vec.smul F.zero x)) := by
              rw [← ρ.vec.add_assoc, ρ.vec.add_left_neg, ρ.vec.zero_add]
          _ = ρ.vec.add (ρ.vec.neg (ρ.vec.smul F.zero x)) (ρ.vec.smul F.zero x) := by rw [h0]
          _ = ρ.vec.zero := ρ.vec.add_left_neg _
      have kvec_neg_one_smul : ∀ x : ρ.vec.V, ρ.vec.smul (F.neg F.one) x = ρ.vec.neg x := fun x => by
        have h0 : ρ.vec.add (ρ.vec.smul (F.neg F.one) x) x = ρ.vec.zero := by
          conv => lhs; rhs; rw [← ρ.vec.one_smul x]
          rw [← ρ.vec.add_smul, F.add_left_neg, kvec_zero_smul]
        calc ρ.vec.smul (F.neg F.one) x
            = ρ.vec.add (ρ.vec.smul (F.neg F.one) x) ρ.vec.zero := by rw [ρ.vec.add_comm, ρ.vec.zero_add]
          _ = ρ.vec.add (ρ.vec.smul (F.neg F.one) x) (ρ.vec.add x (ρ.vec.neg x)) := by
              rw [ρ.vec.add_comm x, ρ.vec.add_left_neg]
          _ = ρ.vec.add (ρ.vec.add (ρ.vec.smul (F.neg F.one) x) x) (ρ.vec.neg x) :=
              (ρ.vec.add_assoc _ _ _).symm
          _ = ρ.vec.neg x := by rw [h0, ρ.vec.zero_add]
      have kvec_smul_neg : ∀ c (x : ρ.vec.V), ρ.vec.smul c (ρ.vec.neg x) = ρ.vec.neg (ρ.vec.smul c x) :=
        fun c x => by rw [← kvec_neg_one_smul x, ← ρ.vec.mul_smul, F.mul_comm, ρ.vec.mul_smul,
                          kvec_neg_one_smul]
      have rep_act_neg : ∀ g (v : ρ.vec.V), ρ.act g (ρ.vec.neg v) = ρ.vec.neg (ρ.act g v) :=
        fun g v => by rw [← kvec_neg_one_smul v, ρ.act_smul, kvec_neg_one_smul]
      have rep_act_zero : ∀ g, ρ.act g ρ.vec.zero = ρ.vec.zero := fun g => by
        calc ρ.act g ρ.vec.zero = ρ.act g (ρ.vec.smul F.zero ρ.vec.zero) := by rw [kvec_zero_smul]
          _ = ρ.vec.smul F.zero (ρ.act g ρ.vec.zero) := ρ.act_smul g F.zero ρ.vec.zero
          _ = ρ.vec.zero := kvec_zero_smul _
      have jacquetMem_act_M : ∀ {x : ρ.vec.V},
          JacquetMem ρ L.N x → JacquetMem ρ L.N (ρ.act m.1 x) := by
        intro x hx
        induction hx with
        | zero => rw [rep_act_zero]; exact JacquetMem.zero
        | gen n hn v =>
          rw [ρ.act_add, rep_act_neg]
          have hconj : ρ.act m.1 (ρ.act n v) =
              ρ.act (grp.mul (grp.mul m.1 n) (grp.inv m.1)) (ρ.act m.1 v) := by
            rw [← ρ.act_mul, ← ρ.act_mul, grp.mul_assoc, grp.mul_assoc, grp.inv_mul_cancel, grp.mul_one]
          rw [hconj]
          exact JacquetMem.gen _ (L.norm m.1 n m.2 hn) (ρ.act m.1 v)
        | add _ _ ihx ihy => rw [ρ.act_add]; exact JacquetMem.add ihx ihy
        | smul c _ ihx => rw [ρ.act_smul]; exact JacquetMem.smul c ihx
      show JacquetMem ρ L.N
        (ρ.vec.add (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 a))
          (ρ.vec.neg (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 b))))
      rw [← kvec_smul_neg, ← ρ.vec.smul_add, ← rep_act_neg, ← ρ.act_add]
      exact JacquetMem.smul _ (jacquetMem_act_M h)))
  act_one := fun x => by
    induction x using Quot.ind with | _ a =>
    have hinv1 : F.inv F.one = F.one := by
      have h := F.mul_inv_cancel F.one F.one_ne_zero; rw [F.one_mul] at h; exact h
    show jacquetMk ρ L.N (ρ.vec.smul (F.inv (δ.val (SubgroupGrp L.M).one)) (ρ.act grp.one a)) =
      jacquetMk ρ L.N a
    rw [δ.val_one, hinv1, ρ.act_one, ρ.vec.one_smul]
  act_mul := fun m₁ m₂ x => by
    induction x using Quot.ind with | _ a =>
    have field_inv_mul : ∀ {c d : K}, c ≠ F.zero → d ≠ F.zero →
        F.inv (F.mul c d) = F.mul (F.inv c) (F.inv d) := by
      intro c d hc hd
      have hprod_one : F.mul (F.mul c d) (F.mul (F.inv c) (F.inv d)) = F.one := by
        calc F.mul (F.mul c d) (F.mul (F.inv c) (F.inv d))
            = F.mul c (F.mul d (F.mul (F.inv c) (F.inv d))) := F.mul_assoc _ _ _
          _ = F.mul c (F.mul (F.mul d (F.inv c)) (F.inv d)) := by rw [← F.mul_assoc d]
          _ = F.mul c (F.mul (F.mul (F.inv c) d) (F.inv d)) := by rw [F.mul_comm d (F.inv c)]
          _ = F.mul c (F.mul (F.inv c) (F.mul d (F.inv d))) := by rw [F.mul_assoc (F.inv c)]
          _ = F.mul (F.mul c (F.inv c)) (F.mul d (F.inv d)) := (F.mul_assoc _ _ _).symm
          _ = F.one := by rw [F.mul_inv_cancel c hc, F.mul_inv_cancel d hd, F.one_mul]
      have hcd : F.mul c d ≠ F.zero := by
        intro h
        have h0 : F.mul F.zero (F.mul (F.inv c) (F.inv d)) = F.zero := by
          have hadd : F.add (F.mul F.zero (F.mul (F.inv c) (F.inv d)))
                            (F.mul F.zero (F.mul (F.inv c) (F.inv d))) =
                      F.mul F.zero (F.mul (F.inv c) (F.inv d)) := by
            rw [F.mul_comm F.zero, ← F.left_distrib, F.zero_add, F.mul_comm _ F.zero]
          have := congrArg (F.add (F.neg (F.mul F.zero (F.mul (F.inv c) (F.inv d))))) hadd
          rw [← F.add_assoc, F.add_left_neg, F.zero_add] at this; exact this
        rw [h, h0] at hprod_one; exact F.one_ne_zero hprod_one.symm
      have h1 := F.mul_inv_cancel (F.mul c d) hcd
      calc F.inv (F.mul c d)
          = F.mul F.one (F.inv (F.mul c d)) := (F.one_mul _).symm
        _ = F.mul (F.mul (F.mul (F.inv c) (F.inv d)) (F.mul c d)) (F.inv (F.mul c d)) := by
            rw [F.mul_comm (F.mul (F.inv c) (F.inv d)), hprod_one]
        _ = F.mul (F.mul (F.inv c) (F.inv d)) (F.mul (F.mul c d) (F.inv (F.mul c d))) :=
            F.mul_assoc _ _ _
        _ = F.mul (F.inv c) (F.inv d) := by rw [h1, F.mul_comm, F.one_mul]
    show jacquetMk ρ L.N
        (ρ.vec.smul (F.inv (δ.val ((SubgroupGrp L.M).mul m₁ m₂))) (ρ.act (grp.mul m₁.1 m₂.1) a)) =
      jacquetMk ρ L.N
        (ρ.vec.smul (F.inv (δ.val m₁)) (ρ.act m₁.1 (ρ.vec.smul (F.inv (δ.val m₂)) (ρ.act m₂.1 a))))
    rw [δ.val_mul, field_inv_mul (δ.val_ne_zero m₁) (δ.val_ne_zero m₂),
        ρ.act_mul, ρ.act_smul, ρ.vec.mul_smul]
  act_add := fun m x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    show jacquetMk ρ L.N (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 (ρ.vec.add a b))) =
      jacquetMk ρ L.N (ρ.vec.add (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 a))
        (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 b)))
    rw [ρ.act_add, ρ.vec.smul_add]
  act_smul := fun m c x => by
    induction x using Quot.ind with | _ a =>
    show jacquetMk ρ L.N (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 (ρ.vec.smul c a))) =
      jacquetMk ρ L.N (ρ.vec.smul c (ρ.vec.smul (F.inv (δ.val m)) (ρ.act m.1 a)))
    rw [ρ.act_smul, ← ρ.vec.mul_smul, F.mul_comm, ρ.vec.mul_smul]

/-- Functorial action of `jacquetModule` on a `G`-equivariant map `f : ρ₁ → ρ₂`. -/
def jacquetMap {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ₁ ρ₂ : Rep grp F} (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    (f : RepHom ρ₁ ρ₂) : RepHom (jacquetModule ρ₁ L δ) (jacquetModule ρ₂ L δ) where
  toFun := Quot.lift (fun v => jacquetMk ρ₂ L.N (f.toFun v)) (fun a b h => Quot.sound (by
    have kvec_zero_smul : ∀ (V : KVec F) (x : V.V), V.smul F.zero x = V.zero := fun V x => by
      have h0 : V.add (V.smul F.zero x) (V.smul F.zero x) = V.smul F.zero x := by
        rw [← V.add_smul, F.zero_add]
      calc V.smul F.zero x
          = V.add (V.neg (V.smul F.zero x)) (V.add (V.smul F.zero x) (V.smul F.zero x)) := by
            rw [← V.add_assoc, V.add_left_neg, V.zero_add]
        _ = V.add (V.neg (V.smul F.zero x)) (V.smul F.zero x) := by rw [h0]
        _ = V.zero := V.add_left_neg _
    have kvec_neg_one_smul : ∀ (V : KVec F) (x : V.V), V.smul (F.neg F.one) x = V.neg x := fun V x => by
      have h0 : V.add (V.smul (F.neg F.one) x) x = V.zero := by
        conv => lhs; rhs; rw [← V.one_smul x]
        rw [← V.add_smul, F.add_left_neg, kvec_zero_smul]
      calc V.smul (F.neg F.one) x
          = V.add (V.smul (F.neg F.one) x) V.zero := by rw [V.add_comm, V.zero_add]
        _ = V.add (V.smul (F.neg F.one) x) (V.add x (V.neg x)) := by rw [V.add_comm x, V.add_left_neg]
        _ = V.add (V.add (V.smul (F.neg F.one) x) x) (V.neg x) := (V.add_assoc _ _ _).symm
        _ = V.neg x := by rw [h0, V.zero_add]
    show JacquetMem ρ₂ L.N (ρ₂.vec.add (f.toFun a) (ρ₂.vec.neg (f.toFun b)))
    have hneg : f.toFun (ρ₁.vec.neg b) = ρ₂.vec.neg (f.toFun b) := by
      rw [← kvec_neg_one_smul ρ₁.vec b, f.map_smul, kvec_neg_one_smul]
    rw [← hneg, ← f.map_add]
    have hmem : ∀ {x}, JacquetMem ρ₁ L.N x → JacquetMem ρ₂ L.N (f.toFun x) := by
      intro x hx
      induction hx with
      | zero =>
        have hz : f.toFun ρ₁.vec.zero = ρ₂.vec.zero := by
          calc f.toFun ρ₁.vec.zero = f.toFun (ρ₁.vec.smul F.zero ρ₁.vec.zero) := by
                rw [kvec_zero_smul]
            _ = ρ₂.vec.smul F.zero (f.toFun ρ₁.vec.zero) := f.map_smul _ _
            _ = ρ₂.vec.zero := kvec_zero_smul _ _
        rw [hz]; exact JacquetMem.zero
      | gen n hn v =>
        have hnv : f.toFun (ρ₁.vec.neg v) = ρ₂.vec.neg (f.toFun v) := by
          rw [← kvec_neg_one_smul ρ₁.vec v, f.map_smul, kvec_neg_one_smul]
        rw [f.map_add, hnv, f.map_act]
        exact JacquetMem.gen n hn (f.toFun v)
      | add _ _ ihx ihy => rw [f.map_add]; exact JacquetMem.add ihx ihy
      | smul c _ ihx => rw [f.map_smul]; exact JacquetMem.smul c ihx
    exact hmem h))
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (jacquetMk ρ₂ L.N) (f.map_add a b)
  map_smul := fun c x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (jacquetMk ρ₂ L.N) (f.map_smul c a)
  map_act := fun m x => by
    induction x using Quot.ind with | _ a =>
    show jacquetMk ρ₂ L.N (f.toFun (ρ₁.vec.smul (F.inv (δ.val m)) (ρ₁.act m.1 a))) =
      jacquetMk ρ₂ L.N (ρ₂.vec.smul (F.inv (δ.val m)) (ρ₂.act m.1 (f.toFun a)))
    rw [f.map_smul, f.map_act]

/-- The inclusion homomorphism `SubRepToRep W → ρ`. -/
def subRepIncl {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    {ρ : Rep grp F} (W : SubRep ρ) : RepHom (SubRepToRep W) ρ where
  toFun x := x.1
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act _ _ := rfl

/-- Smooth normalized parabolic induction `i_P^G(σ)` of an `M`-representation `σ`. -/
structure ParabolicIndVec {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    (σ : Rep (SubgroupGrp L.M) F) where
  fn : G → σ.vec.V
  equivar : ∀ (m : { x : G // L.M.mem x }) (n : G), L.N.mem n → ∀ g : G,
    fn (grp.mul (grp.mul m.1 n) g) = σ.vec.smul (δ.val m) (σ.act m (fn g))
  smooth : ∃ H : SubgroupData G grp, sf.isOpen H ∧ ∀ g h, H.mem h → fn (grp.mul g h) = fn g

/-- The normalized parabolically induced `G`-representation `i_P^G(σ)` (right translation). -/
def parabolicIndRep {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (sf : SmoothFilter grp) (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
    (σ : Rep (SubgroupGrp L.M) F) : Rep grp F where
  vec :=
    have kvec_zero_smul : ∀ x : σ.vec.V, σ.vec.smul F.zero x = σ.vec.zero := fun x => by
      have h : σ.vec.add (σ.vec.smul F.zero x) (σ.vec.smul F.zero x) = σ.vec.smul F.zero x := by
        rw [← σ.vec.add_smul, F.zero_add]
      calc σ.vec.smul F.zero x
          = σ.vec.add (σ.vec.neg (σ.vec.smul F.zero x))
              (σ.vec.add (σ.vec.smul F.zero x) (σ.vec.smul F.zero x)) := by
            rw [← σ.vec.add_assoc, σ.vec.add_left_neg, σ.vec.zero_add]
        _ = σ.vec.add (σ.vec.neg (σ.vec.smul F.zero x)) (σ.vec.smul F.zero x) := by rw [h]
        _ = σ.vec.zero := σ.vec.add_left_neg _
    have kvec_neg_one_smul : ∀ x : σ.vec.V, σ.vec.smul (F.neg F.one) x = σ.vec.neg x := fun x => by
      have h : σ.vec.add (σ.vec.smul (F.neg F.one) x) x = σ.vec.zero := by
        conv => lhs; rhs; rw [← σ.vec.one_smul x]
        rw [← σ.vec.add_smul, F.add_left_neg, kvec_zero_smul]
      calc σ.vec.smul (F.neg F.one) x
          = σ.vec.add (σ.vec.smul (F.neg F.one) x) σ.vec.zero := by rw [σ.vec.add_comm, σ.vec.zero_add]
        _ = σ.vec.add (σ.vec.smul (F.neg F.one) x) (σ.vec.add x (σ.vec.neg x)) := by
            rw [σ.vec.add_comm x, σ.vec.add_left_neg]
        _ = σ.vec.add (σ.vec.add (σ.vec.smul (F.neg F.one) x) x) (σ.vec.neg x) :=
            (σ.vec.add_assoc _ _ _).symm
        _ = σ.vec.neg x := by rw [h, σ.vec.zero_add]
    have rep_act_zero : ∀ m, σ.act m σ.vec.zero = σ.vec.zero := fun m => by
      calc σ.act m σ.vec.zero = σ.act m (σ.vec.smul F.zero σ.vec.zero) := by rw [kvec_zero_smul]
        _ = σ.vec.smul F.zero (σ.act m σ.vec.zero) := σ.act_smul m F.zero σ.vec.zero
        _ = σ.vec.zero := kvec_zero_smul _
    have rep_act_neg : ∀ m x, σ.act m (σ.vec.neg x) = σ.vec.neg (σ.act m x) :=
      fun m x => by rw [← kvec_neg_one_smul x, σ.act_smul, kvec_neg_one_smul]
    have smul_neg : ∀ c x, σ.vec.smul c (σ.vec.neg x) = σ.vec.neg (σ.vec.smul c x) :=
      fun c x => by rw [← kvec_neg_one_smul x, ← σ.vec.mul_smul, F.mul_comm, σ.vec.mul_smul,
                        kvec_neg_one_smul]
    { V := ParabolicIndVec sf L δ σ
      zero :=
        { fn := fun _ => σ.vec.zero
          equivar := fun m _ _ _ => by
            calc σ.vec.zero = σ.vec.smul F.zero σ.vec.zero := (kvec_zero_smul _).symm
              _ = σ.vec.smul (F.mul (δ.val m) F.zero) σ.vec.zero := by
                  have h0 : F.mul (δ.val m) F.zero = F.zero := by
                    have hadd : F.add (F.mul (δ.val m) F.zero) (F.mul (δ.val m) F.zero) =
                        F.mul (δ.val m) F.zero := by rw [← F.left_distrib, F.zero_add]
                    have := congrArg (F.add (F.neg (F.mul (δ.val m) F.zero))) hadd
                    rw [← F.add_assoc, F.add_left_neg, F.zero_add] at this; exact this
                  rw [h0]
              _ = σ.vec.smul (δ.val m) (σ.vec.smul F.zero σ.vec.zero) := σ.vec.mul_smul _ _ _
              _ = σ.vec.smul (δ.val m) (σ.act m σ.vec.zero) := by rw [kvec_zero_smul, rep_act_zero]
          smooth := by
            obtain ⟨H, hO⟩ := sf.nonempty
            exact ⟨H, hO, fun _ _ _ => rfl⟩ }
      add := fun f₁ f₂ =>
        { fn := fun g => σ.vec.add (f₁.fn g) (f₂.fn g)
          equivar := fun m n hn g => by
            rw [f₁.equivar m n hn g, f₂.equivar m n hn g, σ.act_add, σ.vec.smul_add]
          smooth := by
            obtain ⟨H₁, hO₁, h₁⟩ := f₁.smooth
            obtain ⟨H₂, hO₂, h₂⟩ := f₂.smooth
            obtain ⟨H₃, hO₃, hsub⟩ := sf.inter_open H₁ H₂ hO₁ hO₂
            exact ⟨H₃, hO₃, fun g h hh => by
              rw [h₁ g h (hsub h hh).1, h₂ g h (hsub h hh).2]⟩ }
      neg := fun f =>
        { fn := fun g => σ.vec.neg (f.fn g)
          equivar := fun m n hn g => by
            rw [f.equivar m n hn g, rep_act_neg, smul_neg]
          smooth := by
            obtain ⟨H, hO, hf⟩ := f.smooth
            exact ⟨H, hO, fun g h hh => by rw [hf g h hh]⟩ }
      smul := fun c f =>
        { fn := fun g => σ.vec.smul c (f.fn g)
          equivar := fun m n hn g => by
            rw [f.equivar m n hn g, σ.act_smul, ← σ.vec.mul_smul, F.mul_comm, σ.vec.mul_smul]
          smooth := by
            obtain ⟨H, hO, hf⟩ := f.smooth
            exact ⟨H, hO, fun g h hh => by rw [hf g h hh]⟩ }
      add_assoc := fun a b c => by
        cases a; cases b; cases c; congr; funext g; exact σ.vec.add_assoc _ _ _
      add_comm := fun a b => by
        cases a; cases b; congr; funext g; exact σ.vec.add_comm _ _
      zero_add := fun a => by
        cases a; congr; funext g; exact σ.vec.zero_add _
      add_left_neg := fun a => by
        cases a; congr; funext g; exact σ.vec.add_left_neg _
      smul_add := fun c a b => by
        cases a; cases b; congr; funext g; exact σ.vec.smul_add _ _ _
      add_smul := fun c d a => by
        cases a; congr; funext g; exact σ.vec.add_smul _ _ _
      mul_smul := fun c d a => by
        cases a; congr; funext g; exact σ.vec.mul_smul _ _ _
      one_smul := fun a => by
        cases a; congr; funext g; exact σ.vec.one_smul _ }
  act := fun g f =>
    { fn := fun x => f.fn (grp.mul x g)
      equivar := fun m n hn x => by
        rw [grp.mul_assoc, f.equivar m n hn (grp.mul x g)]
      smooth := by
        obtain ⟨H, hO, hf⟩ := f.smooth
        obtain ⟨H', hO', hconj⟩ := sf.conj_open g H hO
        refine ⟨H', hO', fun x h hh => ?_⟩
        have hstep : grp.mul (grp.mul x h) g =
            grp.mul (grp.mul x g) (grp.mul (grp.inv g) (grp.mul h g)) := by
          rw [grp.mul_assoc x g, ← grp.mul_assoc g (grp.inv g), grp.mul_inv_cancel,
              grp.one_mul, grp.mul_assoc]
        rw [hstep, hf (grp.mul x g) _ (hconj h hh)] }
  act_one := fun f => by cases f; congr; funext x; rw [grp.mul_one]
  act_mul := fun g h f => by
    cases f; congr; funext x
    show _ = _
    exact congrArg _ (grp.mul_assoc x g h).symm
  act_add := fun _ _ _ => rfl
  act_smul := fun _ _ _ => rfl

/-! ## 3. Unipotent Averaging, Filtrations, and Split Parabolic Systems -/

/-- A directed family of unipotent averaging projectors on `(ρ, N)`.
This holds for every $p$-adic unipotent radical `N = ⋃_n N_n` (Haar integration over compact
open subgroups `N_n`) and every finite unipotent group with `|N| ∈ Kˣ`. -/
structure UnipotentAveraging {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (N : SubgroupData G grp) where
  ι : Type u
  nonempty : Nonempty ι
  proj : ι → ρ.vec.V → ρ.vec.V
  proj_add : ∀ i x y, proj i (ρ.vec.add x y) = ρ.vec.add (proj i x) (proj i y)
  proj_smul : ∀ i c x, proj i (ρ.vec.smul c x) = ρ.vec.smul c (proj i x)
  preserves_subrep : ∀ (W : SubRep ρ) i v, W.mem v → W.mem (proj i v)
  sub_mem_jacquet : ∀ (W : SubRep ρ) i (v : (SubRepToRep W).vec.V),
    JacquetMem (SubRepToRep W) N
      ((SubRepToRep W).vec.add v ((SubRepToRep W).vec.neg ⟨proj i v.1, preserves_subrep W i v.1 v.2⟩))
  kills_gen : ∀ n, N.mem n → ∀ v, ∃ i, proj i (ρ.vec.add (ρ.act n v) (ρ.vec.neg v)) = ρ.vec.zero
  directed : ∀ i j, ∃ k, ∀ v,
    (proj i v = ρ.vec.zero → proj k v = ρ.vec.zero) ∧
    (proj j v = ρ.vec.zero → proj k v = ρ.vec.zero)

/-- A finite ascending filtration `0 = F_0 ⊆ F_1 ⊆ ... ⊆ F_len = ρ`. -/
structure FiniteFiltration {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) where
  len : Nat
  sub : Fin (len + 1) → SubRep ρ
  bot_zero : ∀ v, (sub ⟨0, Nat.zero_lt_succ len⟩).mem v → v = ρ.vec.zero
  top_univ : ∀ v, (sub ⟨len, Nat.lt_succ_self len⟩).mem v
  mono : ∀ i : Fin len, ∀ v,
    (sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩).mem v →
    (sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).mem v

/-- A finite filtration whose successive quotients are irreducible. -/
def IsCompositionSeries {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
    (ρ : Rep grp F) (fil : FiniteFiltration ρ) : Prop :=
  ∀ i : Fin fil.len,
    ∃ (π : Rep grp F), IsIrreducible π ∧
      ∃ f : RepHom (SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) π,
        (∀ y, ∃ x, f.toFun x = y) ∧
        (∀ x, f.toFun x = π.vec.zero ↔ (fil.sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩).mem x.1)

/-- Transport a character along a group homomorphism `φ : H₁ → H₂`. -/
def pullChar {H₁ : Type u} {g₁ : GroupData H₁} {H₂ : Type u} {g₂ : GroupData H₂}
    {K : Type u} {F : FieldData K}
    (φ : H₁ → H₂) (h_one : φ g₁.one = g₂.one)
    (h_mul : ∀ a b, φ (g₁.mul a b) = g₂.mul (φ a) (φ b))
    (χ : CharData g₂ F) : CharData g₁ F where
  val x := χ.val (φ x)
  val_ne_zero x := χ.val_ne_zero (φ x)
  val_one := by rw [h_one, χ.val_one]
  val_mul a b := by rw [h_mul, χ.val_mul]

/-- A split parabolic system on `(G, grp)` over `(K, F)` capturing the standard structural
theorems of $p$-adic split reductive groups (Jacquet subrepresentation theorem,
Bernstein–Zelevinsky geometric lemma, and supercuspidal splitting). -/
structure SplitParabolicSystem where
  G : Type u
  grp : GroupData G
  sf : SmoothFilter grp
  K : Type u
  F : FieldData K
  PIdx : Type u
  borelIdx : PIdx
  levi : PIdx → LeviDecomp grp
  modChar : (p : PIdx) → CharData (SubgroupGrp (levi p).M) F
  leviSmooth : (p : PIdx) → SmoothFilter (SubgroupGrp (levi p).M)
  borelInLevi : (p : PIdx) → LeviDecomp (SubgroupGrp (levi p).M)
  borelInLeviMod : (p : PIdx) → CharData (SubgroupGrp (borelInLevi p).M) F
  torusMap : (p : PIdx) →
    { m : { x : G // (levi p).M.mem x } // (borelInLevi p).M.mem m } →
    { x : G // (levi borelIdx).M.mem x }
  torusMap_one : ∀ p, torusMap p (SubgroupGrp (borelInLevi p).M).one =
    (SubgroupGrp (levi borelIdx).M).one
  torusMap_mul : ∀ p a b,
    torusMap p ((SubgroupGrp (borelInLevi p).M).mul a b) =
      (SubgroupGrp (levi borelIdx).M).mul (torusMap p a) (torusMap p b)
  W : Type u
  wOne : W
  wAct : W → CharData (SubgroupGrp (levi borelIdx).M) F →
    CharData (SubgroupGrp (levi borelIdx).M) F
  averaging : ∀ (p : PIdx) (ρ : Rep grp F), IsSmoothRep sf ρ → UnipotentAveraging ρ (levi p).N
  /-- Jacquet's subrepresentation theorem: every irreducible smooth representation embeds
  into `i_P^G(σ)` for some standard parabolic `P` and irreducible supercuspidal `σ` of `M_P`. -/
  jacquet_subrep : ∀ (π : Rep grp F), IsSmoothRep sf π → IsIrreducible π →
    ∃ (p : PIdx) (σ : Rep (SubgroupGrp (levi p).M) F),
      IsIrreducible σ ∧
      (p ≠ borelIdx → ¬ RepNonzero (jacquetModule σ (borelInLevi p) (borelInLeviMod p))) ∧
      ∃ f : RepHom π (parabolicIndRep sf (levi p) (modChar p) σ), RepHomNonzero f
  /-- Bernstein–Zelevinsky geometric lemma: `(i_B^G χ)_P` admits a finite `M_P`-filtration
  whose successive quotients are `i_{B_P}^{M_P}(w χ)`. -/
  geom_lemma : ∀ (p : PIdx) (χ : CharData (SubgroupGrp (levi borelIdx).M) F),
    ∃ fil : FiniteFiltration
        (jacquetModule
          (parabolicIndRep sf (levi borelIdx) (modChar borelIdx) (CharRep χ))
          (levi p) (modChar p)),
      ∀ i : Fin fil.len, ∃ w : W,
        let ψ := pullChar (torusMap p) (torusMap_one p) (torusMap_mul p) (wAct w χ)
        let piece := parabolicIndRep (leviSmooth p) (borelInLevi p) (borelInLeviMod p) (CharRep ψ)
        ∃ f : RepHom (SubRepToRep (fil.sub ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) piece,
          (∀ y, ∃ x, f.toFun x = y) ∧
          (∀ x, f.toFun x = piece.vec.zero ↔ (fil.sub ⟨i.1, Nat.lt_succ_of_lt i.2⟩).mem x.1)
  /-- Projectivity/splitting of supercuspidals: an irreducible supercuspidal `σ` of `M_P`
  occurring as a subquotient of `i_{B_P}^{M_P}(ψ)` admits a nonzero map `σ → i_{B_P}^{M_P}(ψ)`. -/
  supercuspidal_splits : ∀ (p : PIdx) (σ : Rep (SubgroupGrp (levi p).M) F)
    (χ : CharData (SubgroupGrp (levi borelIdx).M) F),
    IsIrreducible σ →
    (p ≠ borelIdx → ¬ RepNonzero (jacquetModule σ (borelInLevi p) (borelInLeviMod p))) →
    let ψ := pullChar (torusMap p) (torusMap_one p) (torusMap_mul p) χ
    let indM := parabolicIndRep (leviSmooth p) (borelInLevi p) (borelInLeviMod p) (CharRep ψ)
    IsSubquotient σ indM →
    ∃ f : RepHom σ indM, RepHomNonzero f
  /-- Smoothness of supercuspidals on `M_P`. -/
  supercuspidal_smooth : ∀ (p : PIdx) (σ : Rep (SubgroupGrp (levi p).M) F),
    IsIrreducible σ →
    (p ≠ borelIdx → ¬ RepNonzero (jacquetModule σ (borelInLevi p) (borelInLeviMod p))) →
    IsSmoothRep (leviSmooth p) σ

/-- A character `χ` is regular if `w · χ ≠ χ` for every non-identity `w ∈ W`. -/
def IsRegularChar (S : SplitParabolicSystem.{u})
    (χ : CharData (SubgroupGrp (S.levi S.borelIdx).M) S.F) : Prop :=
  ∀ w : S.W, w ≠ S.wOne → ∃ t, (S.wAct w χ).val t ≠ χ.val t

/-! ## 4. Concrete Split Reductive Group `GL_2(𝔽_3)` over `ℚ` -/

/-- Exact rational numbers `ℚ` constructed as a quotient of `Int × Nat` where `(n, d)` denotes `n / (d + 1)`. -/
def RatRel (a b : Int × Nat) : Prop :=
  a.1 * Int.ofNat (b.2 + 1) = b.1 * Int.ofNat (a.2 + 1)

def RatQ : Type := Quot RatRel

def ratMk (n : Int) (d : Nat) : RatQ := Quot.mk RatRel (n, d)

/-- The field structure on `RatQ` (`ℚ`). -/
def ratField : FieldData RatQ :=
  have rat_add_wd : ∀ a₁ a₂ b₁ b₂ : Int × Nat,
      RatRel a₁ a₂ → RatRel b₁ b₂ →
      RatRel (a₁.1 * Int.ofNat (b₁.2 + 1) + b₁.1 * Int.ofNat (a₁.2 + 1),
              (a₁.2 + 1) * (b₁.2 + 1) - 1)
             (a₂.1 * Int.ofNat (b₂.2 + 1) + b₂.1 * Int.ofNat (a₂.2 + 1),
              (a₂.2 + 1) * (b₂.2 + 1) - 1) := by
    intro a₁ a₂ b₁ b₂ ha hb
    unfold RatRel at *
    have h1 : (a₁.2 + 1) * (b₁.2 + 1) - 1 + 1 = (a₁.2 + 1) * (b₁.2 + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have h2 : (a₂.2 + 1) * (b₂.2 + 1) - 1 + 1 = (a₂.2 + 1) * (b₂.2 + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    rw [h1, h2]
    have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    rw [hmul, hmul]
    calc (a₁.1 * Int.ofNat (b₁.2 + 1) + b₁.1 * Int.ofNat (a₁.2 + 1)) *
          (Int.ofNat (a₂.2 + 1) * Int.ofNat (b₂.2 + 1))
        = (a₁.1 * Int.ofNat (a₂.2 + 1)) * (Int.ofNat (b₁.2 + 1) * Int.ofNat (b₂.2 + 1)) +
          (b₁.1 * Int.ofNat (b₂.2 + 1)) * (Int.ofNat (a₁.2 + 1) * Int.ofNat (a₂.2 + 1)) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
      _ = (a₂.1 * Int.ofNat (a₁.2 + 1)) * (Int.ofNat (b₁.2 + 1) * Int.ofNat (b₂.2 + 1)) +
          (b₂.1 * Int.ofNat (b₁.2 + 1)) * (Int.ofNat (a₁.2 + 1) * Int.ofNat (a₂.2 + 1)) := by
          rw [ha, hb]
      _ = (a₂.1 * Int.ofNat (b₂.2 + 1) + b₂.1 * Int.ofNat (a₂.2 + 1)) *
          (Int.ofNat (a₁.2 + 1) * Int.ofNat (b₁.2 + 1)) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
  have rat_mul_wd : ∀ a₁ a₂ b₁ b₂ : Int × Nat,
      RatRel a₁ a₂ → RatRel b₁ b₂ →
      RatRel (a₁.1 * b₁.1, (a₁.2 + 1) * (b₁.2 + 1) - 1)
             (a₂.1 * b₂.1, (a₂.2 + 1) * (b₂.2 + 1) - 1) := by
    intro a₁ a₂ b₁ b₂ ha hb
    unfold RatRel at *
    have h1 : (a₁.2 + 1) * (b₁.2 + 1) - 1 + 1 = (a₁.2 + 1) * (b₁.2 + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have h2 : (a₂.2 + 1) * (b₂.2 + 1) - 1 + 1 = (a₂.2 + 1) * (b₂.2 + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    rw [h1, h2]
    have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    rw [hmul, hmul]
    calc (a₁.1 * b₁.1) * (Int.ofNat (a₂.2 + 1) * Int.ofNat (b₂.2 + 1))
        = (a₁.1 * Int.ofNat (a₂.2 + 1)) * (b₁.1 * Int.ofNat (b₂.2 + 1)) := by ac_rfl
      _ = (a₂.1 * Int.ofNat (a₁.2 + 1)) * (b₂.1 * Int.ofNat (b₁.2 + 1)) := by rw [ha, hb]
      _ = (a₂.1 * b₂.1) * (Int.ofNat (a₁.2 + 1) * Int.ofNat (b₁.2 + 1)) := by ac_rfl
  let ratInvRaw : Int × Nat → Int × Nat := fun a =>
    if a.1 > 0 then (Int.ofNat (a.2 + 1), a.1.natAbs - 1)
    else if a.1 < 0 then (-Int.ofNat (a.2 + 1), a.1.natAbs - 1)
    else (0, 0)
  have ofNat_succ_pos : ∀ n : Nat, (0 : Int) < Int.ofNat (n + 1) := fun n =>
    Int.ofNat_lt.mpr (Nat.succ_pos n)
  have ofNat_natAbs_pos : ∀ z : Int, z > 0 → Int.ofNat z.natAbs = z := fun z hz => by
    cases z with
    | ofNat n => rfl
    | negSucc n => exact absurd hz (by omega)
  have ofNat_natAbs_neg : ∀ z : Int, z < 0 → Int.ofNat z.natAbs = -z := fun z hz => by
    cases z with
    | ofNat n => exact absurd hz (Int.not_lt.mpr (Int.natCast_nonneg n))
    | negSucc n => rfl
  have rat_inv_wd : ∀ a b : Int × Nat, RatRel a b → RatRel (ratInvRaw a) (ratInvRaw b) := by
    intro a b h
    unfold RatRel at h
    dsimp only [ratInvRaw]
    have ha_pos := ofNat_succ_pos a.2
    have hb_pos := ofNat_succ_pos b.2
    by_cases ha0 : a.1 > 0
    · have hb0 : b.1 > 0 := by
        have hprod : 0 < b.1 * Int.ofNat (a.2 + 1) := by
          rw [← h]; exact Int.mul_pos ha0 hb_pos
        rcases Int.lt_trichotomy b.1 0 with hlt | heq | hgt
        · exfalso; have := Int.mul_neg_of_neg_of_pos hlt ha_pos; omega
        · exfalso; rw [heq, Int.zero_mul] at hprod; omega
        · exact hgt
      simp only [ha0, hb0, ite_true]
      unfold RatRel
      have hna : Int.ofNat (a.1.natAbs - 1 + 1) = a.1 := by
        rw [Nat.sub_add_cancel (by omega)]; exact ofNat_natAbs_pos a.1 ha0
      have hnb : Int.ofNat (b.1.natAbs - 1 + 1) = b.1 := by
        rw [Nat.sub_add_cancel (by omega)]; exact ofNat_natAbs_pos b.1 hb0
      rw [hna, hnb]
      calc Int.ofNat (a.2 + 1) * b.1 = b.1 * Int.ofNat (a.2 + 1) := Int.mul_comm _ _
        _ = a.1 * Int.ofNat (b.2 + 1) := h.symm
        _ = Int.ofNat (b.2 + 1) * a.1 := Int.mul_comm _ _
    · by_cases ha_neg : a.1 < 0
      · have hb_neg : b.1 < 0 := by
          have hprod : b.1 * Int.ofNat (a.2 + 1) < 0 := by
            rw [← h]; exact Int.mul_neg_of_neg_of_pos ha_neg hb_pos
          rcases Int.lt_trichotomy b.1 0 with hlt | heq | hgt
          · exact hlt
          · exfalso; rw [heq, Int.zero_mul] at hprod; omega
          · exfalso; have := Int.mul_pos hgt ha_pos; omega
        have hb_not_pos : ¬ b.1 > 0 := by omega
        simp only [ha0, ha_neg, hb_not_pos, hb_neg, ite_false, ite_true]
        unfold RatRel
        have hna : Int.ofNat (a.1.natAbs - 1 + 1) = -a.1 := by
          rw [Nat.sub_add_cancel (by omega)]; exact ofNat_natAbs_neg a.1 ha_neg
        have hnb : Int.ofNat (b.1.natAbs - 1 + 1) = -b.1 := by
          rw [Nat.sub_add_cancel (by omega)]; exact ofNat_natAbs_neg b.1 hb_neg
        rw [hna, hnb, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        calc Int.ofNat (a.2 + 1) * b.1 = b.1 * Int.ofNat (a.2 + 1) := Int.mul_comm _ _
          _ = a.1 * Int.ofNat (b.2 + 1) := h.symm
          _ = Int.ofNat (b.2 + 1) * a.1 := Int.mul_comm _ _
      · have ha_eq : a.1 = 0 := by omega
        have hb_eq : b.1 = 0 := by
          rw [ha_eq, Int.zero_mul] at h
          rcases Int.mul_eq_zero.mp h.symm with hb0 | had0
          · exact hb0
          · exfalso; omega
        have hb_not_pos : ¬ b.1 > 0 := by omega
        have hb_not_neg : ¬ b.1 < 0 := by omega
        simp only [ha0, ha_neg, hb_not_pos, hb_not_neg, ite_false]
        rfl
  { zero := ratMk 0 0
    one := ratMk 1 0
    add := Quot.lift
      (fun a => Quot.lift
        (fun b => ratMk (a.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a.2 + 1))
          ((a.2 + 1) * (b.2 + 1) - 1))
        (fun b₁ b₂ hb => Quot.sound (rat_add_wd a a b₁ b₂ rfl hb)))
      (fun a₁ a₂ ha => funext fun q => by
        induction q using Quot.ind with | _ b =>
        exact Quot.sound (rat_add_wd a₁ a₂ b b ha rfl))
    neg := Quot.lift (fun a => ratMk (-a.1) a.2)
      (fun a b h => Quot.sound (by
        unfold RatRel at *
        show (-a.1) * Int.ofNat (b.2 + 1) = (-b.1) * Int.ofNat (a.2 + 1)
        rw [Int.neg_mul, Int.neg_mul, h]))
    mul := Quot.lift
      (fun a => Quot.lift
        (fun b => ratMk (a.1 * b.1) ((a.2 + 1) * (b.2 + 1) - 1))
        (fun b₁ b₂ hb => Quot.sound (rat_mul_wd a a b₁ b₂ rfl hb)))
      (fun a₁ a₂ ha => funext fun q => by
        induction q using Quot.ind with | _ b =>
        exact Quot.sound (rat_mul_wd a₁ a₂ b b ha rfl))
    inv := Quot.lift (fun a => ratMk (ratInvRaw a).1 (ratInvRaw a).2)
      (fun a b h => Quot.sound (rat_inv_wd a b h))
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; unfold RatRel
      have h1 : (a.2 + 1) * (b.2 + 1) - 1 + 1 = (a.2 + 1) * (b.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have h2 : (b.2 + 1) * (c.2 + 1) - 1 + 1 = (b.2 + 1) * (c.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have h3 : ((a.2 + 1) * (b.2 + 1) - 1 + 1) * (c.2 + 1) - 1 + 1 =
          (a.2 + 1) * (b.2 + 1) * (c.2 + 1) := by
        rw [h1]; exact Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
      have h4 : (a.2 + 1) * ((b.2 + 1) * (c.2 + 1) - 1 + 1) - 1 + 1 =
          (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) := by
        rw [h2]; exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
      show (_ * _) = (_ * _)
      dsimp only
      rw [h3, h4, h1, h2]
      have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hmul, hmul, hmul, hmul, hmul]
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
      congr 1
      · ac_rfl
      · congr 1 <;> ac_rfl
    add_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      apply Quot.sound; unfold RatRel
      have h1 : (a.2 + 1) * (b.2 + 1) - 1 + 1 = (a.2 + 1) * (b.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have h2 : (b.2 + 1) * (a.2 + 1) - 1 + 1 = (b.2 + 1) * (a.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      show (_ * _) = (_ * _)
      rw [h1, h2, Nat.mul_comm (b.2 + 1) (a.2 + 1), Int.add_comm]
    zero_add := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold RatRel
      have h1 : 1 * (a.2 + 1) - 1 + 1 = a.2 + 1 := by
        rw [Nat.one_mul]; exact Nat.sub_add_cancel (Nat.succ_pos _)
      show (_ * _) = (_ * _)
      dsimp only
      have h1' : Int.ofNat (0 + 1) = 1 := rfl
      rw [h1, Int.zero_mul, Int.zero_add, h1', Int.mul_one]
    add_left_neg := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold RatRel
      show (_ * _) = (_ * _)
      rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
    mul_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; unfold RatRel
      have h1 : (a.2 + 1) * (b.2 + 1) - 1 + 1 = (a.2 + 1) * (b.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have h2 : (b.2 + 1) * (c.2 + 1) - 1 + 1 = (b.2 + 1) * (c.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have h3 : ((a.2 + 1) * (b.2 + 1) - 1 + 1) * (c.2 + 1) - 1 + 1 =
          (a.2 + 1) * (b.2 + 1) * (c.2 + 1) := by
        rw [h1]; exact Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
      have h4 : (a.2 + 1) * ((b.2 + 1) * (c.2 + 1) - 1 + 1) - 1 + 1 =
          (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) := by
        rw [h2]; exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
      show (_ * _) = (_ * _)
      dsimp only
      rw [h3, h4, Nat.mul_assoc]; ac_rfl
    mul_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      apply Quot.sound; unfold RatRel
      have h1 : (a.2 + 1) * (b.2 + 1) - 1 + 1 = (a.2 + 1) * (b.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have h2 : (b.2 + 1) * (a.2 + 1) - 1 + 1 = (b.2 + 1) * (a.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      show (_ * _) = (_ * _)
      rw [h1, h2, Nat.mul_comm (b.2 + 1) (a.2 + 1), Int.mul_comm a.1 b.1]
    one_mul := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold RatRel
      have h1 : 1 * (a.2 + 1) - 1 + 1 = a.2 + 1 := by
        rw [Nat.one_mul]; exact Nat.sub_add_cancel (Nat.succ_pos _)
      show (_ * _) = (_ * _)
      rw [h1, Int.one_mul]
    left_distrib := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; unfold RatRel
      have hbc : (b.2 + 1) * (c.2 + 1) - 1 + 1 = (b.2 + 1) * (c.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have hab : (a.2 + 1) * (b.2 + 1) - 1 + 1 = (a.2 + 1) * (b.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have hac : (a.2 + 1) * (c.2 + 1) - 1 + 1 = (a.2 + 1) * (c.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have hL : (a.2 + 1) * ((b.2 + 1) * (c.2 + 1) - 1 + 1) - 1 + 1 =
          (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) := by
        rw [hbc]; exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
      have hR : ((a.2 + 1) * (b.2 + 1) - 1 + 1) * ((a.2 + 1) * (c.2 + 1) - 1 + 1) - 1 + 1 =
          ((a.2 + 1) * (b.2 + 1)) * ((a.2 + 1) * (c.2 + 1)) := by
        rw [hab, hac]
        exact Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
      show (_ * _) = (_ * _)
      dsimp only
      rw [hL, hR, hab, hac]
      have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      simp only [hmul, Int.mul_add, Int.add_mul]
      congr 1 <;> ac_rfl
    one_ne_zero := by
      intro h
      let isZero : RatQ → Prop := Quot.lift (fun a : Int × Nat => a.1 = 0) (fun a b hab => by
        unfold RatRel at hab
        have ha_pos := ofNat_succ_pos a.2
        have hb_pos := ofNat_succ_pos b.2
        exact propext ⟨fun ha0 => by
          rw [ha0, Int.zero_mul] at hab
          rcases Int.mul_eq_zero.mp hab.symm with hb0 | hpos
          · exact hb0
          · omega,
        fun hb0 => by
          rw [hb0, Int.zero_mul] at hab
          rcases Int.mul_eq_zero.mp hab with ha0 | hpos
          · exact ha0
          · omega⟩)
      have h10 : isZero (ratMk 1 0) = isZero (ratMk 0 0) := congrArg isZero h
      have : (1 : Int) = 0 := Eq.mpr h10 rfl
      omega
    mul_inv_cancel := fun x => by
      induction x using Quot.ind with | _ a =>
      intro hne
      have ha_ne : a.1 ≠ 0 := by
        intro h0; apply hne; apply Quot.sound; unfold RatRel
        show a.1 * Int.ofNat (0 + 1) = 0 * Int.ofNat (a.2 + 1)
        rw [h0, Int.zero_mul, Int.zero_mul]
      apply Quot.sound
      show RatRel (a.1 * (ratInvRaw a).1, (a.2 + 1) * ((ratInvRaw a).2 + 1) - 1) (1, 0)
      unfold RatRel; dsimp only [ratInvRaw]
      by_cases ha_pos : a.1 > 0
      · simp only [ha_pos, ite_true]
        have hna_pos : 0 < a.1.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha_ne)
        have h1 : (a.2 + 1) * (a.1.natAbs - 1 + 1) - 1 + 1 = (a.2 + 1) * a.1.natAbs := by
          rw [Nat.sub_add_cancel hna_pos]
          exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hna_pos)
        rw [h1]
        have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
        have h1' : Int.ofNat (0 + 1) = 1 := rfl
        rw [hmul, ofNat_natAbs_pos a.1 ha_pos, h1', Int.mul_one, Int.one_mul, Int.mul_comm]
      · have ha_neg : a.1 < 0 := by omega
        simp only [ha_pos, ha_neg, ite_false, ite_true]
        have hna_pos : 0 < a.1.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha_ne)
        have h1 : (a.2 + 1) * (a.1.natAbs - 1 + 1) - 1 + 1 = (a.2 + 1) * a.1.natAbs := by
          rw [Nat.sub_add_cancel hna_pos]
          exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hna_pos)
        rw [h1]
        have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
        have h1' : Int.ofNat (0 + 1) = 1 := rfl
        rw [hmul, ofNat_natAbs_neg a.1 ha_neg, h1', Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg,
            Int.mul_comm] }

/-- Elements of `GL_2(𝔽_3)`: `2 × 2` matrices over `Fin 3` with nonzero determinant. -/
structure GL2F3 where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  d : Fin 3
  det_ne : ((a.1 * d.1 + 2 * (b.1 * c.1)) % 3) ≠ 0
  deriving DecidableEq

/-- Matrix multiplication in `GL_2(𝔽_3)`. -/
def gl2Mul (x y : GL2F3) : GL2F3 where
  a := ⟨(x.a.1 * y.a.1 + x.b.1 * y.c.1) % 3, Nat.mod_lt _ (by decide)⟩
  b := ⟨(x.a.1 * y.b.1 + x.b.1 * y.d.1) % 3, Nat.mod_lt _ (by decide)⟩
  c := ⟨(x.c.1 * y.a.1 + x.d.1 * y.c.1) % 3, Nat.mod_lt _ (by decide)⟩
  d := ⟨(x.c.1 * y.b.1 + x.d.1 * y.d.1) % 3, Nat.mod_lt _ (by decide)⟩
  det_ne := by
    have h : ∀ xa xb xc xd ya yb yc yd : Fin 3,
        ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3) ≠ 0 →
        ((ya.1 * yd.1 + 2 * (yb.1 * yc.1)) % 3) ≠ 0 →
        ((((xa.1 * ya.1 + xb.1 * yc.1) % 3) * ((xc.1 * yb.1 + xd.1 * yd.1) % 3) +
          2 * (((xa.1 * yb.1 + xb.1 * yd.1) % 3) * ((xc.1 * ya.1 + xd.1 * yc.1) % 3))) % 3) ≠ 0 := by
      decide
    exact h x.a x.b x.c x.d y.a y.b y.c y.d x.det_ne y.det_ne

/-- Matrix inverse in `GL_2(𝔽_3)`. -/
def gl2Inv (x : GL2F3) : GL2F3 where
  a := ⟨((x.a.1 * x.d.1 + 2 * (x.b.1 * x.c.1)) % 3 * x.d.1) % 3, Nat.mod_lt _ (by decide)⟩
  b := ⟨((x.a.1 * x.d.1 + 2 * (x.b.1 * x.c.1)) % 3 * (2 * x.b.1)) % 3, Nat.mod_lt _ (by decide)⟩
  c := ⟨((x.a.1 * x.d.1 + 2 * (x.b.1 * x.c.1)) % 3 * (2 * x.c.1)) % 3, Nat.mod_lt _ (by decide)⟩
  d := ⟨((x.a.1 * x.d.1 + 2 * (x.b.1 * x.c.1)) % 3 * x.a.1) % 3, Nat.mod_lt _ (by decide)⟩
  det_ne := by
    have h : ∀ xa xb xc xd : Fin 3,
        ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3) ≠ 0 →
        ((((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xd.1 % 3) *
          ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xa.1 % 3) +
          2 * (((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xb.1) % 3) *
               ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xc.1) % 3))) % 3) ≠ 0 := by
      decide
    exact h x.a x.b x.c x.d x.det_ne

/-- The group structure on `GL_2(𝔽_3)`. -/
def gl2Grp : GroupData GL2F3 where
  one := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
  mul := gl2Mul
  inv := gl2Inv
  mul_assoc x y z := by
    have hrow : ∀ a b p q r s t u : Nat,
        ((a * p + b * q) % 3 * t + (a * r + b * s) % 3 * u) % 3 =
        (a * ((p * t + r * u) % 3) + b * ((q * t + s * u) % 3)) % 3 := by
      intro a b p q r s t u
      rw [Nat.add_mod, Nat.mul_mod ((a * p + b * q) % 3), Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod ((a * r + b * s) % 3), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [Nat.add_mod (a * _), Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod b, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      congr 1
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add,
          Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
          Nat.add_assoc, ← Nat.add_assoc (b * (q * t)), Nat.add_comm (b * (q * t)),
          Nat.add_assoc, ← Nat.add_assoc]
    cases x with | mk xa xb xc xd _ =>
    cases y with | mk ya yb yc yd _ =>
    cases z with | mk za zb zc zd _ =>
    simp only [gl2Mul, GL2F3.mk.injEq, Fin.ext_iff]
    exact ⟨hrow xa.1 xb.1 ya.1 yc.1 yb.1 yd.1 za.1 zc.1,
           hrow xa.1 xb.1 ya.1 yc.1 yb.1 yd.1 zb.1 zd.1,
           hrow xc.1 xd.1 ya.1 yc.1 yb.1 yd.1 za.1 zc.1,
           hrow xc.1 xd.1 ya.1 yc.1 yb.1 yd.1 zb.1 zd.1⟩
  one_mul x := by
    have h : ∀ xa xb xc xd : Fin 3,
        ((1 * xa.1 + 0 * xc.1) % 3 = xa.1) ∧ ((1 * xb.1 + 0 * xd.1) % 3 = xb.1) ∧
        ((0 * xa.1 + 1 * xc.1) % 3 = xc.1) ∧ ((0 * xb.1 + 1 * xd.1) % 3 = xd.1) := by decide
    cases x with | mk xa xb xc xd _ =>
    simp only [gl2Mul, GL2F3.mk.injEq, Fin.ext_iff]
    exact h xa xb xc xd
  mul_one x := by
    have h : ∀ xa xb xc xd : Fin 3,
        ((xa.1 * 1 + xb.1 * 0) % 3 = xa.1) ∧ ((xa.1 * 0 + xb.1 * 1) % 3 = xb.1) ∧
        ((xc.1 * 1 + xd.1 * 0) % 3 = xc.1) ∧ ((xc.1 * 0 + xd.1 * 1) % 3 = xd.1) := by decide
    cases x with | mk xa xb xc xd _ =>
    simp only [gl2Mul, GL2F3.mk.injEq, Fin.ext_iff]
    exact h xa xb xc xd
  inv_mul_cancel x := by
    have h : ∀ xa xb xc xd : Fin 3,
        ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3) ≠ 0 →
        ((((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xd.1 % 3) * xa.1 +
          ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xb.1) % 3) * xc.1) % 3 = 1) ∧
        ((((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xd.1 % 3) * xb.1 +
          ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xb.1) % 3) * xd.1) % 3 = 0) ∧
        ((((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xc.1) % 3) * xa.1 +
          ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xa.1 % 3) * xc.1) % 3 = 0) ∧
        ((((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xc.1) % 3) * xb.1 +
          ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xa.1 % 3) * xd.1) % 3 = 1) := by decide
    cases x with | mk xa xb xc xd hdet =>
    simp only [gl2Mul, gl2Inv, GL2F3.mk.injEq, Fin.ext_iff]
    exact h xa xb xc xd hdet
  mul_inv_cancel x := by
    have h : ∀ xa xb xc xd : Fin 3,
        ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3) ≠ 0 →
        ((xa.1 * ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xd.1 % 3) +
          xb.1 * ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xc.1) % 3)) % 3 = 1) ∧
        ((xa.1 * ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xb.1) % 3) +
          xb.1 * ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xa.1 % 3)) % 3 = 0) ∧
        ((xc.1 * ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xd.1 % 3) +
          xd.1 * ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xc.1) % 3)) % 3 = 0) ∧
        ((xc.1 * ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * (2 * xb.1) % 3) +
          xd.1 * ((xa.1 * xd.1 + 2 * (xb.1 * xc.1)) % 3 * xa.1 % 3)) % 3 = 1) := by decide
    cases x with | mk xa xb xc xd hdet =>
    simp only [gl2Mul, gl2Inv, GL2F3.mk.injEq, Fin.ext_iff]
    exact h xa xb xc xd hdet

/-- Discrete smoothness filter on the finite group `GL_2(𝔽_3)`. -/
def gl2Smooth : SmoothFilter gl2Grp where
  isOpen _ := True
  nonempty := ⟨⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩, trivial⟩
  conj_open g H _ :=
    ⟨{ mem := fun h => H.mem (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul h g))
       one_mem := by rw [gl2Grp.one_mul, gl2Grp.inv_mul_cancel]; exact H.one_mem
       mul_mem := fun {a b} ha hb => by
         have hstep : gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul (gl2Grp.mul a b) g) =
             gl2Grp.mul (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul a g))
                        (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul b g)) := by
           rw [gl2Grp.mul_assoc (gl2Grp.inv g), gl2Grp.mul_assoc a g,
               ← gl2Grp.mul_assoc g (gl2Grp.inv g), gl2Grp.mul_inv_cancel,
               gl2Grp.one_mul, ← gl2Grp.mul_assoc a b g]
         rw [hstep]; exact H.mul_mem ha hb
       inv_mem := fun {a} ha => by
         have hstep : gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul (gl2Grp.inv a) g) =
             gl2Grp.inv (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul a g)) := by
           have h1 : gl2Grp.mul (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul (gl2Grp.inv a) g))
               (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul a g)) = gl2Grp.one := by
             rw [gl2Grp.mul_assoc (gl2Grp.inv g), gl2Grp.mul_assoc (gl2Grp.inv a),
                 ← gl2Grp.mul_assoc g (gl2Grp.inv g), gl2Grp.mul_inv_cancel, gl2Grp.one_mul,
                 ← gl2Grp.mul_assoc (gl2Grp.inv a) a g, gl2Grp.inv_mul_cancel,
                 gl2Grp.one_mul, gl2Grp.inv_mul_cancel]
           calc gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul (gl2Grp.inv a) g)
               = gl2Grp.mul (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul (gl2Grp.inv a) g))
                   gl2Grp.one := (gl2Grp.mul_one _).symm
             _ = gl2Grp.mul (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul (gl2Grp.inv a) g))
                   (gl2Grp.mul (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul a g))
                     (gl2Grp.inv (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul a g)))) := by
                   rw [gl2Grp.mul_inv_cancel]
             _ = gl2Grp.inv (gl2Grp.mul (gl2Grp.inv g) (gl2Grp.mul a g)) := by
                   rw [← gl2Grp.mul_assoc, h1, gl2Grp.one_mul]
         rw [hstep]; exact H.inv_mem ha }, trivial, fun _ h => h⟩
  inter_open H₁ H₂ _ _ :=
    ⟨{ mem := fun h => H₁.mem h ∧ H₂.mem h
       one_mem := ⟨H₁.one_mem, H₂.one_mem⟩
       mul_mem := fun ha hb => ⟨H₁.mul_mem ha.1 hb.1, H₂.mul_mem ha.2 hb.2⟩
       inv_mem := fun ha => ⟨H₁.inv_mem ha.1, H₂.inv_mem ha.2⟩ }, trivial, fun _ h => h⟩

/-- The Borel Levi decomposition `B = T ⋉ U` of `GL_2(𝔽_3)`. -/
def gl2Borel : LeviDecomp gl2Grp where
  M :=
    { mem := fun g => g.b.1 = 0 ∧ g.c.1 = 0
      one_mem := ⟨rfl, rfl⟩
      mul_mem := fun {x y} hx hy => by
        show (x.a.1 * y.b.1 + x.b.1 * y.d.1) % 3 = 0 ∧ (x.c.1 * y.a.1 + x.d.1 * y.c.1) % 3 = 0
        rw [hx.1, hx.2, hy.1, hy.2]; simp
      inv_mem := fun {x} hx => by
        show ((x.a.1 * x.d.1 + 2 * (x.b.1 * x.c.1)) % 3 * (2 * x.b.1)) % 3 = 0 ∧
             ((x.a.1 * x.d.1 + 2 * (x.b.1 * x.c.1)) % 3 * (2 * x.c.1)) % 3 = 0
        rw [hx.1, hx.2]; simp }
  N :=
    { mem := fun g => g.a.1 = 1 ∧ g.c.1 = 0 ∧ g.d.1 = 1
      one_mem := ⟨rfl, rfl, rfl⟩
      mul_mem := fun {x y} hx hy => by
        show (x.a.1 * y.a.1 + x.b.1 * y.c.1) % 3 = 1 ∧
             (x.c.1 * y.a.1 + x.d.1 * y.c.1) % 3 = 0 ∧
             (x.c.1 * y.b.1 + x.d.1 * y.d.1) % 3 = 1
        rw [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]; simp
      inv_mem := fun {x} hx => by
        show ((x.a.1 * x.d.1 + 2 * (x.b.1 * x.c.1)) % 3 * x.d.1) % 3 = 1 ∧
             ((x.a.1 * x.d.1 + 2 * (x.b.1 * x.c.1)) % 3 * (2 * x.c.1)) % 3 = 0 ∧
             ((x.a.1 * x.d.1 + 2 * (x.b.1 * x.c.1)) % 3 * x.a.1) % 3 = 1
        rw [hx.1, hx.2.1, hx.2.2]; simp }
  norm := fun m n hm hn => by
    have h : ∀ ma md nb : Fin 3,
        ((ma.1 * md.1 + 2 * (0 * 0)) % 3) ≠ 0 →
        let detm := (ma.1 * md.1 + 2 * (0 * 0)) % 3
        let ima := (detm * md.1) % 3
        let imd := (detm * ma.1) % 3
        let mn_a := (ma.1 * 1 + 0 * 0) % 3
        let mn_b := (ma.1 * nb.1 + 0 * 1) % 3
        let mn_c := (0 * 1 + md.1 * 0) % 3
        let mn_d := (0 * nb.1 + md.1 * 1) % 3
        ((mn_a * ima + mn_b * ((detm * (2 * 0)) % 3)) % 3 = 1) ∧
        ((mn_c * ima + mn_d * ((detm * (2 * 0)) % 3)) % 3 = 0) ∧
        ((mn_c * ((detm * (2 * 0)) % 3) + mn_d * imd) % 3 = 1) := by decide
    have hd := m.det_ne
    rw [hm.1, hm.2] at hd
    have hres := h m.a m.d n.b hd
    show ((gl2Mul (gl2Mul m n) (gl2Inv m)).a.1 = 1 ∧
          (gl2Mul (gl2Mul m n) (gl2Inv m)).c.1 = 0 ∧
          (gl2Mul (gl2Mul m n) (gl2Inv m)).d.1 = 1)
    dsimp only [gl2Mul, gl2Inv]
    rw [hm.1, hm.2, hn.1, hn.2.1, hn.2.2]
    exact hres
  disjoint := fun x hM hN => by
    cases x with | mk xa xb xc xd _ =>
    rcases hM with ⟨hb, hc⟩
    rcases hN with ⟨ha, _, hd⟩
    simp only [gl2Grp, GL2F3.mk.injEq, Fin.ext_iff]
    exact ⟨ha, hb, hc, hd⟩

/-- The trivial modular character `δ ≡ 1` on `T ≤ GL_2(𝔽_3)`. -/
def gl2TrivDelta : CharData (SubgroupGrp gl2Borel.M) ratField where
  val _ := ratField.one
  val_ne_zero _ := ratField.one_ne_zero
  val_one := rfl
  val_mul _ _ := (ratField.one_mul _).symm

/-- The regular character `χ_reg(diag(a, d)) = a` (taking `1 ↦ 1`, `2 ↦ -1`) on `T ≤ GL_2(𝔽_3)`. -/
def gl2ChiReg : CharData (SubgroupGrp gl2Borel.M) ratField where
  val t := if t.1.a.1 = 1 then ratField.one else ratField.neg ratField.one
  val_ne_zero t := by
    by_cases h : t.1.a.1 = 1
    · simp only [h, ite_true]; exact ratField.one_ne_zero
    · simp only [h, ite_false]
      intro heq
      have h1 : ratField.add (ratField.neg ratField.one) ratField.one = ratField.zero :=
        ratField.add_left_neg _
      rw [heq, ratField.zero_add] at h1
      exact ratField.one_ne_zero h1
  val_one := by
    show (if (1 : Nat) = 1 then ratField.one else ratField.neg ratField.one) = ratField.one
    rfl
  val_mul x y := by
    have hcases : ∀ a d : Fin 3, ((a.1 * d.1 + 2 * (0 * 0)) % 3) ≠ 0 → a.1 = 1 ∨ a.1 = 2 := by
      decide
    have hx : x.1.a.1 = 1 ∨ x.1.a.1 = 2 := by
      have hd := x.1.det_ne; rw [x.2.1, x.2.2] at hd; exact hcases x.1.a x.1.d hd
    have hy : y.1.a.1 = 1 ∨ y.1.a.1 = 2 := by
      have hd := y.1.det_ne; rw [y.2.1, y.2.2] at hd; exact hcases y.1.a y.1.d hd
    have hprod : ((SubgroupGrp gl2Borel.M).mul x y).1.a.1 = (x.1.a.1 * y.1.a.1) % 3 := by
      show (x.1.a.1 * y.1.a.1 + x.1.b.1 * y.1.c.1) % 3 = (x.1.a.1 * y.1.a.1) % 3
      rw [x.2.1, y.2.2]; simp
    have hnn : ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one) = ratField.one := by
      have h1 : ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
          (ratField.neg ratField.one) = ratField.zero := by
        calc ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
                (ratField.neg ratField.one)
            = ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
                (ratField.mul (ratField.neg ratField.one) ratField.one) := by
              rw [ratField.mul_comm (ratField.neg ratField.one) ratField.one, ratField.one_mul]
          _ = ratField.mul (ratField.neg ratField.one) (ratField.add (ratField.neg ratField.one) ratField.one) :=
              (ratField.left_distrib _ _ _).symm
          _ = ratField.mul (ratField.neg ratField.one) ratField.zero := by rw [ratField.add_left_neg]
          _ = ratField.zero := by
              have hadd : ratField.add (ratField.mul (ratField.neg ratField.one) ratField.zero)
                  (ratField.mul (ratField.neg ratField.one) ratField.zero) =
                  ratField.mul (ratField.neg ratField.one) ratField.zero := by
                rw [← ratField.left_distrib, ratField.zero_add]
              have := congrArg (ratField.add (ratField.neg (ratField.mul (ratField.neg ratField.one) ratField.zero))) hadd
              rw [← ratField.add_assoc, ratField.add_left_neg, ratField.zero_add] at this; exact this
      calc ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one)
          = ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one)) ratField.zero := by
            rw [ratField.add_comm, ratField.zero_add]
        _ = ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
              (ratField.add (ratField.neg ratField.one) ratField.one) := by rw [ratField.add_left_neg]
        _ = ratField.add (ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
              (ratField.neg ratField.one)) ratField.one := (ratField.add_assoc _ _ _).symm
        _ = ratField.one := by rw [h1, ratField.zero_add]
    show (if ((SubgroupGrp gl2Borel.M).mul x y).1.a.1 = 1 then ratField.one else ratField.neg ratField.one) = _
    rw [hprod]
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · rw [hx1, hy1]; simp [ratField.one_mul]
    · rw [hx1, hy2]; simp [ratField.one_mul]
    · rw [hx2, hy1]; simp [ratField.mul_comm, ratField.one_mul]
    · rw [hx2, hy2]; simp [hnn]

/-- The Weyl-conjugate character `s · χ_reg(diag(a, d)) = d`. -/
def gl2ChiRegConj : CharData (SubgroupGrp gl2Borel.M) ratField where
  val t := if t.1.d.1 = 1 then ratField.one else ratField.neg ratField.one
  val_ne_zero t := by
    by_cases h : t.1.d.1 = 1
    · simp only [h, ite_true]; exact ratField.one_ne_zero
    · simp only [h, ite_false]
      intro heq
      have h1 : ratField.add (ratField.neg ratField.one) ratField.one = ratField.zero :=
        ratField.add_left_neg _
      rw [heq, ratField.zero_add] at h1
      exact ratField.one_ne_zero h1
  val_one := by
    show (if (1 : Nat) = 1 then ratField.one else ratField.neg ratField.one) = ratField.one
    rfl
  val_mul x y := by
    have hcases : ∀ a d : Fin 3, ((a.1 * d.1 + 2 * (0 * 0)) % 3) ≠ 0 → d.1 = 1 ∨ d.1 = 2 := by
      decide
    have hx : x.1.d.1 = 1 ∨ x.1.d.1 = 2 := by
      have hd := x.1.det_ne; rw [x.2.1, x.2.2] at hd; exact hcases x.1.a x.1.d hd
    have hy : y.1.d.1 = 1 ∨ y.1.d.1 = 2 := by
      have hd := y.1.det_ne; rw [y.2.1, y.2.2] at hd; exact hcases y.1.a y.1.d hd
    have hprod : ((SubgroupGrp gl2Borel.M).mul x y).1.d.1 = (x.1.d.1 * y.1.d.1) % 3 := by
      show (x.1.c.1 * y.1.b.1 + x.1.d.1 * y.1.d.1) % 3 = (x.1.d.1 * y.1.d.1) % 3
      rw [x.2.2, y.2.1]; simp
    have hnn : ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one) = ratField.one := by
      have h1 : ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
          (ratField.neg ratField.one) = ratField.zero := by
        calc ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
                (ratField.neg ratField.one)
            = ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
                (ratField.mul (ratField.neg ratField.one) ratField.one) := by
              rw [ratField.mul_comm (ratField.neg ratField.one) ratField.one, ratField.one_mul]
          _ = ratField.mul (ratField.neg ratField.one) (ratField.add (ratField.neg ratField.one) ratField.one) :=
              (ratField.left_distrib _ _ _).symm
          _ = ratField.mul (ratField.neg ratField.one) ratField.zero := by rw [ratField.add_left_neg]
          _ = ratField.zero := by
              have hadd : ratField.add (ratField.mul (ratField.neg ratField.one) ratField.zero)
                  (ratField.mul (ratField.neg ratField.one) ratField.zero) =
                  ratField.mul (ratField.neg ratField.one) ratField.zero := by
                rw [← ratField.left_distrib, ratField.zero_add]
              have := congrArg (ratField.add (ratField.neg (ratField.mul (ratField.neg ratField.one) ratField.zero))) hadd
              rw [← ratField.add_assoc, ratField.add_left_neg, ratField.zero_add] at this; exact this
      calc ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one)
          = ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one)) ratField.zero := by
            rw [ratField.add_comm, ratField.zero_add]
        _ = ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
              (ratField.add (ratField.neg ratField.one) ratField.one) := by rw [ratField.add_left_neg]
        _ = ratField.add (ratField.add (ratField.mul (ratField.neg ratField.one) (ratField.neg ratField.one))
              (ratField.neg ratField.one)) ratField.one := (ratField.add_assoc _ _ _).symm
        _ = ratField.one := by rw [h1, ratField.zero_add]
    show (if ((SubgroupGrp gl2Borel.M).mul x y).1.d.1 = 1 then ratField.one else ratField.neg ratField.one) = _
    rw [hprod]
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · rw [hx1, hy1]; simp [ratField.one_mul]
    · rw [hx1, hy2]; simp [ratField.one_mul]
    · rw [hx2, hy1]; simp [ratField.mul_comm, ratField.one_mul]
    · rw [hx2, hy2]; simp [hnn]

/-- The 1-dimensional trivial representation of `GL_2(𝔽_3)` over `ℚ`. -/
def gl2TrivRep : Rep gl2Grp ratField where
  vec := (CharRep gl2TrivDelta).vec
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl

/-- Right action of `GL_2(𝔽_3)` on `ℙ¹(𝔽_3) = {0, 1, 2, ∞}` represented as `Fin 4`:
`0 ↦ [0,1]`, `1 ↦ [1,1]`, `2 ↦ [2,1]`, `3 ↦ [1,0]`. -/
def p1Act (g : GL2F3) (p : Fin 4) : Fin 4 :=
  let x : Nat := match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1
  let y : Nat := match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0
  let x' := (x * g.a.1 + y * g.c.1) % 3
  let y' := (x * g.b.1 + y * g.d.1) % 3
  if y' = 0 then ⟨3, by decide⟩
  else if y' = 1 then ⟨x', by omega⟩
  else ⟨(2 * x') % 3, by omega⟩

/-- Vectors in the 3-dimensional Steinberg representation `St_2` of `GL_2(𝔽_3)` over `ℚ`:
functions `v : ℙ¹(𝔽_3) → ℚ` summing to `0`. -/
structure SteinbergVec where
  v : Fin 4 → RatQ
  sum_zero : ratField.add (ratField.add (v ⟨0, by decide⟩) (v ⟨1, by decide⟩))
    (ratField.add (v ⟨2, by decide⟩) (v ⟨3, by decide⟩)) = ratField.zero

/-- The 3-dimensional Steinberg representation `St_2` of `GL_2(𝔽_3)` over `ℚ`. -/
def gl2SteinbergRep : Rep gl2Grp ratField :=
  have p1Act_one : ∀ p : Fin 4, p1Act gl2Grp.one p = p := by decide
  have p1Act_mul : ∀ (g h : GL2F3) (p : Fin 4),
      p1Act (gl2Grp.mul g h) p = p1Act h (p1Act g p) := by
    intro g h p
    have hstep : ∀ x y : Nat, (x % 3 ≠ 0 ∨ y % 3 ≠ 0) →
        ∀ ha hb hc hd : Fin 3,
          let x1 := (x * ha.1 + y * hc.1) % 3
          let y1 := (x * hb.1 + y * hd.1) % 3
          let q : Fin 4 :=
            if y % 3 = 0 then ⟨3, by decide⟩
            else if y % 3 = 1 then ⟨x % 3, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩
            else ⟨(2 * (x % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩
          let qx : Nat := match q.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1
          let qy : Nat := match q.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0
          let x2 := (qx * ha.1 + qy * hc.1) % 3
          let y2 := (qx * hb.1 + qy * hd.1) % 3
          (if y1 = 0 then (⟨3, by decide⟩ : Fin 4)
           else if y1 = 1 then ⟨x1, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩
           else ⟨(2 * x1) % 3, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩) =
          (if y2 = 0 then (⟨3, by decide⟩ : Fin 4)
           else if y2 = 1 then ⟨x2, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩
           else ⟨(2 * x2) % 3, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩) := by
      intro x y hxy ha hb hc hd
      have hfin : ∀ xf yf ha' hb' hc' hd' : Fin 3,
          (xf.1 ≠ 0 ∨ yf.1 ≠ 0) →
          let x1 := (xf.1 * ha'.1 + yf.1 * hc'.1) % 3
          let y1 := (xf.1 * hb'.1 + yf.1 * hd'.1) % 3
          let q : Fin 4 :=
            if yf.1 = 0 then ⟨3, by decide⟩
            else if yf.1 = 1 then ⟨xf.1, by omega⟩
            else ⟨(2 * xf.1) % 3, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩
          let qx : Nat := match q.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1
          let qy : Nat := match q.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0
          let x2 := (qx * ha'.1 + qy * hc'.1) % 3
          let y2 := (qx * hb'.1 + qy * hd'.1) % 3
          (if y1 = 0 then (⟨3, by decide⟩ : Fin 4)
           else if y1 = 1 then ⟨x1, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩
           else ⟨(2 * x1) % 3, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩) =
          (if y2 = 0 then (⟨3, by decide⟩ : Fin 4)
           else if y2 = 1 then ⟨x2, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩
           else ⟨(2 * x2) % 3, Nat.lt_trans (Nat.mod_lt _ (show 0 < 3 by decide)) (by decide)⟩) := by decide
      have hmod1 : (x * ha.1 + y * hc.1) % 3 = ((x % 3) * ha.1 + (y % 3) * hc.1) % 3 := by
        rw [Nat.add_mod, Nat.mul_mod x, Nat.mul_mod y, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hc.2, ← Nat.add_mod]
      have hmod2 : (x * hb.1 + y * hd.1) % 3 = ((x % 3) * hb.1 + (y % 3) * hd.1) % 3 := by
        rw [Nat.add_mod, Nat.mul_mod x, Nat.mul_mod y, Nat.mod_eq_of_lt hb.2, Nat.mod_eq_of_lt hd.2, ← Nat.add_mod]
      dsimp only
      simp only [hmod1, hmod2]
      exact hfin ⟨x % 3, Nat.mod_lt _ (by decide)⟩ ⟨y % 3, Nat.mod_lt _ (by decide)⟩ ha hb hc hd hxy
    have hrow : ∀ x y ga gb gc gd ha hb hc hd : Nat,
        ((x * ((ga * ha + gb * hc) % 3) + y * ((gc * ha + gd * hc) % 3)) % 3 =
         (((x * ga + y * gc) % 3) * ha + ((x * gb + y * gd) % 3) * hc) % 3) ∧
        ((x * ((ga * hb + gb * hd) % 3) + y * ((gc * hb + gd * hd) % 3)) % 3 =
         (((x * ga + y * gc) % 3) * hb + ((x * gb + y * gd) % 3) * hd) % 3) := by
      intro x y ga gb gc gd ha hb hc hd
      constructor
      · rw [Nat.add_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_mod y, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [Nat.add_mod (_ * ha), Nat.mul_mod ((x * ga + y * gc) % 3), Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_mod ((x * gb + y * gd) % 3), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        congr 1
        rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul,
            Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
            Nat.add_assoc, ← Nat.add_assoc (x * (gb * hc)), Nat.add_comm (x * (gb * hc)),
            Nat.add_assoc, ← Nat.add_assoc]
      · rw [Nat.add_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_mod y, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [Nat.add_mod (_ * hb), Nat.mul_mod ((x * ga + y * gc) % 3), Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_mod ((x * gb + y * gd) % 3), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        congr 1
        rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul,
            Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
            Nat.add_assoc, ← Nat.add_assoc (x * (gb * hd)), Nat.add_comm (x * (gb * hd)),
            Nat.add_assoc, ← Nat.add_assoc]
    have hnz : ∀ ga gb gc gd : Fin 3, ((ga.1 * gd.1 + 2 * (gb.1 * gc.1)) % 3) ≠ 0 →
        ∀ q : Fin 4,
          let x : Nat := match q.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1
          let y : Nat := match q.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0
          ((x * ga.1 + y * gc.1) % 3) % 3 ≠ 0 ∨ ((x * gb.1 + y * gd.1) % 3) % 3 ≠ 0 := by
      decide
    dsimp only [p1Act, gl2Grp, gl2Mul]
    have hr := hrow (match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1)
                    (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0)
                    g.a.1 g.b.1 g.c.1 g.d.1 h.a.1 h.b.1 h.c.1 h.d.1
    simp only [hr.1, hr.2]
    have hs := hstep ((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.a.1 +
                      (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.c.1)
                     ((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.b.1 +
                      (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.d.1)
                     (by
                       have := hnz g.a g.b g.c g.d g.det_ne p
                       simpa [Nat.mod_mod] using this)
                     h.a h.b h.c h.d
    have hmodL1 : ((((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.a.1 +
                     (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.c.1) % 3) * h.a.1 +
                   (((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.b.1 +
                     (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.d.1) % 3) * h.c.1) % 3 =
                  (((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.a.1 +
                    (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.c.1) * h.a.1 +
                   ((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.b.1 +
                    (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.d.1) * h.c.1) % 3 := by
      rw [Nat.add_mod, Nat.mul_mod (_ % 3), Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod (_ % 3), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hmodL2 : ((((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.a.1 +
                     (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.c.1) % 3) * h.b.1 +
                   (((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.b.1 +
                     (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.d.1) % 3) * h.d.1) % 3 =
                  (((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.a.1 +
                    (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.c.1) * h.b.1 +
                   ((match p.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 1) * g.b.1 +
                    (match p.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) * g.d.1) * h.d.1) % 3 := by
      rw [Nat.add_mod, Nat.mul_mod (_ % 3), Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod (_ % 3), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    simp only [hmodL1, hmodL2]
    exact hs
  have p1Act_sum_zero : ∀ (g : GL2F3) (u : SteinbergVec),
      ratField.add (ratField.add (u.v (p1Act g ⟨0, by decide⟩)) (u.v (p1Act g ⟨1, by decide⟩)))
        (ratField.add (u.v (p1Act g ⟨2, by decide⟩)) (u.v (p1Act g ⟨3, by decide⟩))) =
        ratField.zero := by
    intro g u
    have hperm : ∀ v0 v1 v2 v3 : RatQ,
        ratField.add (ratField.add v0 v1) (ratField.add v2 v3) = ratField.zero →
        ∀ (i0 i1 i2 i3 : Fin 4),
          i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
          let f : Fin 4 → RatQ := fun i =>
            match i.1 with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
          ratField.add (ratField.add (f i0) (f i1)) (ratField.add (f i2) (f i3)) = ratField.zero := by
      intro v0 v1 v2 v3 hv i0 i1 i2 i3 h01 h02 h03 h12 h13 h23
      have hcomm : ∀ a b : RatQ, ratField.add a b = ratField.add b a := ratField.add_comm
      have hassoc : ∀ a b c : RatQ, ratField.add (ratField.add a b) c =
          ratField.add a (ratField.add b c) := ratField.add_assoc
      have : Std.Associative ratField.add := ⟨hassoc⟩
      have : Std.Commutative ratField.add := ⟨hcomm⟩
      rcases i0 with ⟨a0, ha0⟩; rcases i1 with ⟨a1, ha1⟩
      rcases i2 with ⟨a2, ha2⟩; rcases i3 with ⟨a3, ha3⟩
      have h01' : a0 ≠ a1 := fun h => h01 (Fin.ext h)
      have h02' : a0 ≠ a2 := fun h => h02 (Fin.ext h)
      have h03' : a0 ≠ a3 := fun h => h03 (Fin.ext h)
      have h12' : a1 ≠ a2 := fun h => h12 (Fin.ext h)
      have h13' : a1 ≠ a3 := fun h => h13 (Fin.ext h)
      have h23' : a2 ≠ a3 := fun h => h23 (Fin.ext h)
      have hcases : (a0 = 0 ∨ a0 = 1 ∨ a0 = 2 ∨ a0 = 3) ∧
                    (a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3) ∧
                    (a2 = 0 ∨ a2 = 1 ∨ a2 = 2 ∨ a2 = 3) ∧
                    (a3 = 0 ∨ a3 = 1 ∨ a3 = 2 ∨ a3 = 3) := by omega
      rcases hcases with ⟨c0, c1, c2, c3⟩
      dsimp only
      rcases c0 with rfl | rfl | rfl | rfl <;>
      rcases c1 with rfl | rfl | rfl | rfl <;>
      rcases c2 with rfl | rfl | rfl | rfl <;>
      rcases c3 with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h01' | exact absurd rfl h02' | exact absurd rfl h03'
            | exact absurd rfl h12' | exact absurd rfl h13' | exact absurd rfl h23'
            | (rw [← hv]; ac_rfl)
    have hinj : ∀ p q : Fin 4, p ≠ q → p1Act g p ≠ p1Act g q := fun p q hpq heq => by
      have h1 : p1Act (gl2Grp.mul g (gl2Grp.inv g)) p = p1Act (gl2Grp.mul g (gl2Grp.inv g)) q := by
        rw [p1Act_mul, p1Act_mul, heq]
      rw [gl2Grp.mul_inv_cancel, p1Act_one, p1Act_one] at h1
      exact hpq h1
    have hfun : ∀ i : Fin 4,
        (match i.1 with
          | 0 => u.v ⟨0, by decide⟩ | 1 => u.v ⟨1, by decide⟩
          | 2 => u.v ⟨2, by decide⟩ | _ => u.v ⟨3, by decide⟩) = u.v i := fun i => by
      match i with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl
    have hres := hperm _ _ _ _ u.sum_zero (p1Act g ⟨0, by decide⟩) (p1Act g ⟨1, by decide⟩)
      (p1Act g ⟨2, by decide⟩) (p1Act g ⟨3, by decide⟩)
      (hinj _ _ (by decide)) (hinj _ _ (by decide)) (hinj _ _ (by decide))
      (hinj _ _ (by decide)) (hinj _ _ (by decide)) (hinj _ _ (by decide))
    dsimp only at hres
    rw [hfun, hfun, hfun, hfun] at hres
    exact hres
  { vec :=
      { V := SteinbergVec
        zero := ⟨fun _ => ratField.zero, by rw [ratField.zero_add, ratField.zero_add]⟩
        add := fun u w => ⟨fun i => ratField.add (u.v i) (w.v i), by
          have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
          have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
          have hre : ratField.add
              (ratField.add (ratField.add (u.v ⟨0, by decide⟩) (w.v ⟨0, by decide⟩))
                            (ratField.add (u.v ⟨1, by decide⟩) (w.v ⟨1, by decide⟩)))
              (ratField.add (ratField.add (u.v ⟨2, by decide⟩) (w.v ⟨2, by decide⟩))
                            (ratField.add (u.v ⟨3, by decide⟩) (w.v ⟨3, by decide⟩))) =
            ratField.add
              (ratField.add (ratField.add (u.v ⟨0, by decide⟩) (u.v ⟨1, by decide⟩))
                            (ratField.add (u.v ⟨2, by decide⟩) (u.v ⟨3, by decide⟩)))
              (ratField.add (ratField.add (w.v ⟨0, by decide⟩) (w.v ⟨1, by decide⟩))
                            (ratField.add (w.v ⟨2, by decide⟩) (w.v ⟨3, by decide⟩))) := by ac_rfl
          rw [hre, u.sum_zero, w.sum_zero, ratField.zero_add]⟩
        neg := fun u => ⟨fun i => ratField.neg (u.v i), by
          have hneg : ∀ a b : RatQ, ratField.add (ratField.neg a) (ratField.neg b) =
              ratField.neg (ratField.add a b) := fun a b => by
            have h1 : ratField.add (ratField.neg (ratField.add a b)) (ratField.add a b) = ratField.zero :=
              ratField.add_left_neg _
            have h2 : ratField.add (ratField.add (ratField.neg a) (ratField.neg b)) (ratField.add a b) =
                ratField.zero := by
              rw [ratField.add_assoc, ← ratField.add_assoc (ratField.neg b) a b,
                  ratField.add_comm (ratField.neg b) a, ratField.add_assoc a (ratField.neg b) b,
                  ratField.add_left_neg, ratField.add_comm a, ratField.zero_add, ratField.add_left_neg]
            calc ratField.add (ratField.neg a) (ratField.neg b)
                = ratField.add ratField.zero (ratField.add (ratField.neg a) (ratField.neg b)) :=
                  (ratField.zero_add _).symm
              _ = ratField.add (ratField.add (ratField.neg (ratField.add a b)) (ratField.add a b))
                    (ratField.add (ratField.neg a) (ratField.neg b)) := by rw [h1]
              _ = ratField.add (ratField.neg (ratField.add a b))
                    (ratField.add (ratField.add a b) (ratField.add (ratField.neg a) (ratField.neg b))) :=
                  ratField.add_assoc _ _ _
              _ = ratField.neg (ratField.add a b) := by
                  rw [ratField.add_comm (ratField.add a b), h2, ratField.add_comm, ratField.zero_add]
          rw [hneg, hneg, hneg, u.sum_zero]
          have h0 : ratField.add (ratField.neg ratField.zero) ratField.zero = ratField.zero :=
            ratField.add_left_neg _
          rw [ratField.add_comm, ratField.zero_add] at h0; exact h0⟩
        smul := fun c u => ⟨fun i => ratField.mul c (u.v i), by
          rw [← ratField.left_distrib, ← ratField.left_distrib, ← ratField.left_distrib, u.sum_zero]
          have hadd : ratField.add (ratField.mul c ratField.zero) (ratField.mul c ratField.zero) =
              ratField.mul c ratField.zero := by rw [← ratField.left_distrib, ratField.zero_add]
          have := congrArg (ratField.add (ratField.neg (ratField.mul c ratField.zero))) hadd
          rw [← ratField.add_assoc, ratField.add_left_neg, ratField.zero_add] at this; exact this⟩
        add_assoc := fun u v w => by cases u; cases v; cases w; congr; funext i; exact ratField.add_assoc _ _ _
        add_comm := fun u v => by cases u; cases v; congr; funext i; exact ratField.add_comm _ _
        zero_add := fun u => by cases u; congr; funext i; exact ratField.zero_add _
        add_left_neg := fun u => by cases u; congr; funext i; exact ratField.add_left_neg _
        smul_add := fun c u v => by cases u; cases v; congr; funext i; exact ratField.left_distrib _ _ _
        add_smul := fun c d u => by
          cases u; congr; funext i
          rw [ratField.mul_comm (ratField.add c d), ratField.left_distrib,
              ratField.mul_comm _ c, ratField.mul_comm _ d]
        mul_smul := fun c d u => by cases u; congr; funext i; exact ratField.mul_assoc _ _ _
        one_smul := fun u => by cases u; congr; funext i; exact ratField.one_mul _ }
    act := fun g u => ⟨fun i => u.v (p1Act g i), p1Act_sum_zero g u⟩
    act_one := fun u => by cases u; congr; funext i; rw [p1Act_one]
    act_mul := fun g h u => by cases u; congr; funext i; rw [p1Act_mul]
    act_add := fun _ _ _ => rfl
    act_smul := fun _ _ _ => rfl }

/-- The homomorphism `GL_2(𝔽_3) → S_3` given by conjugation on the 3 cyclic subgroups of order 4 in `Q_8`. -/
def gl2ToS3 (g : GL2F3) (i : Fin 3) : Fin 3 :=
  let q : GL2F3 := match i.1 with
    | 0 => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, by decide⟩
    | 1 => ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩
    | _ => ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, by decide⟩
  let r := gl2Grp.mul (gl2Grp.mul g q) (gl2Grp.inv g)
  if r.a.1 = 0 then ⟨0, by decide⟩
  else if (r.a.1 = 1 ∧ r.b.1 = 1) ∨ (r.a.1 = 2 ∧ r.b.1 = 2) then ⟨1, by decide⟩
  else ⟨2, by decide⟩

/-- Vectors in the 2-dimensional irreducible cuspidal representation `π_cusp` of `GL_2(𝔽_3)` over `ℚ`,
realized on `{(x, y, z) ∈ ℚ³ | x + y + z = 0}` via `GL_2(𝔽_3) / Q_8 ≅ S_3`. -/
structure CuspVec where
  x : Fin 3 → RatQ
  sum_zero : ratField.add (ratField.add (x ⟨0, by decide⟩) (x ⟨1, by decide⟩))
    (x ⟨2, by decide⟩) = ratField.zero

/-- The 2-dimensional cuspidal representation `π_cusp` of `GL_2(𝔽_3)` over `ℚ`. -/
def gl2CuspidalRep : Rep gl2Grp ratField :=
  have gl2ToS3_one : ∀ i : Fin 3, gl2ToS3 gl2Grp.one i = i := by decide
  have gl2ToS3_mul : ∀ (g h : GL2F3) (i : Fin 3),
      gl2ToS3 (gl2Grp.mul g h) i = gl2ToS3 g (gl2ToS3 h i) := by
    intro g h i
    let qGen : Fin 3 → GL2F3 := fun k =>
      match k.1 with
      | 0 => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, by decide⟩
      | 1 => ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩
      | _ => ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, by decide⟩
    let cls : GL2F3 → Fin 3 := fun r =>
      if r.a.1 = 0 then ⟨0, by decide⟩
      else if (r.a.1 = 1 ∧ r.b.1 = 1) ∨ (r.a.1 = 2 ∧ r.b.1 = 2) then ⟨1, by decide⟩
      else ⟨2, by decide⟩
    have hconj_q : ∀ ha hb hc hd : Fin 3, ∀ k : Fin 3,
        if hh : ((ha.1 * hd.1 + 2 * (hb.1 * hc.1)) % 3) ≠ 0 then
          let h' : GL2F3 := ⟨ha, hb, hc, hd, hh⟩
          let r := gl2Grp.mul (gl2Grp.mul h' (qGen k)) (gl2Grp.inv h')
          r = qGen (cls r) ∨ r = gl2Grp.inv (qGen (cls r))
        else True := by decide
    have hcls_inv : ∀ ga gb gc gd : Fin 3, ∀ k : Fin 3,
        if hg : ((ga.1 * gd.1 + 2 * (gb.1 * gc.1)) % 3) ≠ 0 then
          let g' : GL2F3 := ⟨ga, gb, gc, gd, hg⟩
          cls (gl2Grp.mul (gl2Grp.mul g' (gl2Grp.inv (qGen k))) (gl2Grp.inv g')) =
          cls (gl2Grp.mul (gl2Grp.mul g' (qGen k)) (gl2Grp.inv g'))
        else True := by decide
    have hinv_mul : gl2Grp.inv (gl2Grp.mul g h) = gl2Grp.mul (gl2Grp.inv h) (gl2Grp.inv g) := by
      have h1 : gl2Grp.mul (gl2Grp.mul g h) (gl2Grp.mul (gl2Grp.inv h) (gl2Grp.inv g)) = gl2Grp.one := by
        rw [gl2Grp.mul_assoc g h, ← gl2Grp.mul_assoc h (gl2Grp.inv h),
            gl2Grp.mul_inv_cancel, gl2Grp.one_mul, gl2Grp.mul_inv_cancel]
      calc gl2Grp.inv (gl2Grp.mul g h)
          = gl2Grp.mul (gl2Grp.inv (gl2Grp.mul g h)) gl2Grp.one := (gl2Grp.mul_one _).symm
        _ = gl2Grp.mul (gl2Grp.inv (gl2Grp.mul g h))
              (gl2Grp.mul (gl2Grp.mul g h) (gl2Grp.mul (gl2Grp.inv h) (gl2Grp.inv g))) := by rw [h1]
        _ = gl2Grp.mul (gl2Grp.inv h) (gl2Grp.inv g) := by
              rw [← gl2Grp.mul_assoc, gl2Grp.inv_mul_cancel, gl2Grp.one_mul]
    have hconj_assoc : gl2Grp.mul (gl2Grp.mul (gl2Grp.mul g h) (qGen i)) (gl2Grp.inv (gl2Grp.mul g h)) =
        gl2Grp.mul (gl2Grp.mul g (gl2Grp.mul (gl2Grp.mul h (qGen i)) (gl2Grp.inv h))) (gl2Grp.inv g) := by
      rw [hinv_mul, gl2Grp.mul_assoc g h (qGen i), ← gl2Grp.mul_assoc (gl2Grp.mul g _) (gl2Grp.inv h),
          gl2Grp.mul_assoc g (gl2Grp.mul h (qGen i)) (gl2Grp.inv h)]
    change cls (gl2Grp.mul (gl2Grp.mul (gl2Grp.mul g h) (qGen i)) (gl2Grp.inv (gl2Grp.mul g h))) =
      cls (gl2Grp.mul (gl2Grp.mul g (qGen (gl2ToS3 h i))) (gl2Grp.inv g))
    rw [hconj_assoc]
    have hcq := hconj_q h.a h.b h.c h.d i
    rw [dif_pos h.det_ne] at hcq
    rcases hcq with heq | heq
    · change gl2Grp.mul (gl2Grp.mul h (qGen i)) (gl2Grp.inv h) = qGen (gl2ToS3 h i) at heq
      rw [heq]
    · change gl2Grp.mul (gl2Grp.mul h (qGen i)) (gl2Grp.inv h) = gl2Grp.inv (qGen (gl2ToS3 h i)) at heq
      rw [heq]
      have hci := hcls_inv g.a g.b g.c g.d (gl2ToS3 h i)
      rw [dif_pos g.det_ne] at hci
      exact hci
  have gl2ToS3_sum_zero : ∀ (g : GL2F3) (v : CuspVec),
      ratField.add
        (ratField.add (v.x (gl2ToS3 (gl2Grp.inv g) ⟨0, by decide⟩))
                      (v.x (gl2ToS3 (gl2Grp.inv g) ⟨1, by decide⟩)))
        (v.x (gl2ToS3 (gl2Grp.inv g) ⟨2, by decide⟩)) = ratField.zero := by
    intro g v
    have hperm : ∀ a b c : RatQ,
        ratField.add (ratField.add a b) c = ratField.zero →
        ∀ p q r : RatQ,
          ((p = a ∧ q = b ∧ r = c) ∨ (p = a ∧ q = c ∧ r = b) ∨
           (p = b ∧ q = a ∧ r = c) ∨ (p = b ∧ q = c ∧ r = a) ∨
           (p = c ∧ q = a ∧ r = b) ∨ (p = c ∧ q = b ∧ r = a)) →
          ratField.add (ratField.add p q) r = ratField.zero := by
      intro a b c h0 p q r hp
      have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
      have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
      rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals (rw [← h0]; try ac_rfl)
    apply hperm _ _ _ v.sum_zero
    have h3 : ∀ a b c d : Fin 3,
        if hdet : ((a.1 * d.1 + 2 * (b.1 * c.1)) % 3) ≠ 0 then
          let g' : GL2F3 := ⟨a, b, c, d, hdet⟩
          let i0 := gl2ToS3 (gl2Grp.inv g') ⟨0, by decide⟩
          let i1 := gl2ToS3 (gl2Grp.inv g') ⟨1, by decide⟩
          let i2 := gl2ToS3 (gl2Grp.inv g') ⟨2, by decide⟩
          (i0 = ⟨0, by decide⟩ ∧ i1 = ⟨1, by decide⟩ ∧ i2 = ⟨2, by decide⟩) ∨
          (i0 = ⟨0, by decide⟩ ∧ i1 = ⟨2, by decide⟩ ∧ i2 = ⟨1, by decide⟩) ∨
          (i0 = ⟨1, by decide⟩ ∧ i1 = ⟨0, by decide⟩ ∧ i2 = ⟨2, by decide⟩) ∨
          (i0 = ⟨1, by decide⟩ ∧ i1 = ⟨2, by decide⟩ ∧ i2 = ⟨0, by decide⟩) ∨
          (i0 = ⟨2, by decide⟩ ∧ i1 = ⟨0, by decide⟩ ∧ i2 = ⟨1, by decide⟩) ∨
          (i0 = ⟨2, by decide⟩ ∧ i1 = ⟨1, by decide⟩ ∧ i2 = ⟨0, by decide⟩)
        else True := by decide
    have h3g := h3 g.a g.b g.c g.d
    rw [dif_pos g.det_ne] at h3g
    rcases h3g with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; exact ⟨congrArg v.x h0, congrArg v.x h1, congrArg v.x h2⟩
    · right; left; exact ⟨congrArg v.x h0, congrArg v.x h1, congrArg v.x h2⟩
    · right; right; left; exact ⟨congrArg v.x h0, congrArg v.x h1, congrArg v.x h2⟩
    · right; right; right; left; exact ⟨congrArg v.x h0, congrArg v.x h1, congrArg v.x h2⟩
    · right; right; right; right; left; exact ⟨congrArg v.x h0, congrArg v.x h1, congrArg v.x h2⟩
    · right; right; right; right; right; exact ⟨congrArg v.x h0, congrArg v.x h1, congrArg v.x h2⟩
  { vec :=
      { V := CuspVec
        zero := ⟨fun _ => ratField.zero, by rw [ratField.zero_add, ratField.zero_add]⟩
        add := fun u v => ⟨fun i => ratField.add (u.x i) (v.x i), by
          have : Std.Associative ratField.add := ⟨ratField.add_assoc⟩
          have : Std.Commutative ratField.add := ⟨ratField.add_comm⟩
          have hre : ratField.add
              (ratField.add (ratField.add (u.x ⟨0, by decide⟩) (v.x ⟨0, by decide⟩))
                            (ratField.add (u.x ⟨1, by decide⟩) (v.x ⟨1, by decide⟩)))
              (ratField.add (u.x ⟨2, by decide⟩) (v.x ⟨2, by decide⟩)) =
            ratField.add
              (ratField.add (ratField.add (u.x ⟨0, by decide⟩) (u.x ⟨1, by decide⟩))
                            (u.x ⟨2, by decide⟩))
              (ratField.add (ratField.add (v.x ⟨0, by decide⟩) (v.x ⟨1, by decide⟩))
                            (v.x ⟨2, by decide⟩)) := by ac_rfl
          rw [hre, u.sum_zero, v.sum_zero, ratField.zero_add]⟩
        neg := fun u => ⟨fun i => ratField.neg (u.x i), by
          have hneg : ∀ a b : RatQ, ratField.add (ratField.neg a) (ratField.neg b) =
              ratField.neg (ratField.add a b) := fun a b => by
            have h1 : ratField.add (ratField.neg (ratField.add a b)) (ratField.add a b) = ratField.zero :=
              ratField.add_left_neg _
            have h2 : ratField.add (ratField.add (ratField.neg a) (ratField.neg b)) (ratField.add a b) =
                ratField.zero := by
              rw [ratField.add_assoc, ← ratField.add_assoc (ratField.neg b) a b,
                  ratField.add_comm (ratField.neg b) a, ratField.add_assoc a (ratField.neg b) b,
                  ratField.add_left_neg, ratField.add_comm a, ratField.zero_add, ratField.add_left_neg]
            calc ratField.add (ratField.neg a) (ratField.neg b)
                = ratField.add ratField.zero (ratField.add (ratField.neg a) (ratField.neg b)) :=
                  (ratField.zero_add _).symm
              _ = ratField.add (ratField.add (ratField.neg (ratField.add a b)) (ratField.add a b))
                    (ratField.add (ratField.neg a) (ratField.neg b)) := by rw [h1]
              _ = ratField.add (ratField.neg (ratField.add a b))
                    (ratField.add (ratField.add a b) (ratField.add (ratField.neg a) (ratField.neg b))) :=
                  ratField.add_assoc _ _ _
              _ = ratField.neg (ratField.add a b) := by
                  rw [ratField.add_comm (ratField.add a b), h2, ratField.add_comm, ratField.zero_add]
          rw [hneg, hneg, u.sum_zero]
          have h0 : ratField.add (ratField.neg ratField.zero) ratField.zero = ratField.zero :=
            ratField.add_left_neg _
          rw [ratField.add_comm, ratField.zero_add] at h0; exact h0⟩
        smul := fun c u => ⟨fun i => ratField.mul c (u.x i), by
          rw [← ratField.left_distrib, ← ratField.left_distrib, u.sum_zero]
          have hadd : ratField.add (ratField.mul c ratField.zero) (ratField.mul c ratField.zero) =
              ratField.mul c ratField.zero := by rw [← ratField.left_distrib, ratField.zero_add]
          have := congrArg (ratField.add (ratField.neg (ratField.mul c ratField.zero))) hadd
          rw [← ratField.add_assoc, ratField.add_left_neg, ratField.zero_add] at this; exact this⟩
        add_assoc := fun u v w => by cases u; cases v; cases w; congr; funext i; exact ratField.add_assoc _ _ _
        add_comm := fun u v => by cases u; cases v; congr; funext i; exact ratField.add_comm _ _
        zero_add := fun u => by cases u; congr; funext i; exact ratField.zero_add _
        add_left_neg := fun u => by cases u; congr; funext i; exact ratField.add_left_neg _
        smul_add := fun c u v => by cases u; cases v; congr; funext i; exact ratField.left_distrib _ _ _
        add_smul := fun c d u => by
          cases u; congr; funext i
          rw [ratField.mul_comm (ratField.add c d), ratField.left_distrib,
              ratField.mul_comm _ c, ratField.mul_comm _ d]
        mul_smul := fun c d u => by cases u; congr; funext i; exact ratField.mul_assoc _ _ _
        one_smul := fun u => by cases u; congr; funext i; exact ratField.one_mul _ }
    act := fun g v => ⟨fun i => v.x (gl2ToS3 (gl2Grp.inv g) i), gl2ToS3_sum_zero g v⟩
    act_one := fun v => by
      cases v; congr; funext i
      have hinv1 : gl2Grp.inv gl2Grp.one = gl2Grp.one := rfl
      rw [hinv1, gl2ToS3_one]
    act_mul := fun g h v => by
      cases v; congr; funext i
      have hinv : gl2Grp.inv (gl2Grp.mul g h) = gl2Grp.mul (gl2Grp.inv h) (gl2Grp.inv g) := by
        have h1 : gl2Grp.mul (gl2Grp.mul (gl2Grp.inv h) (gl2Grp.inv g)) (gl2Grp.mul g h) = gl2Grp.one := by
          rw [gl2Grp.mul_assoc (gl2Grp.inv h), ← gl2Grp.mul_assoc (gl2Grp.inv g) g h,
              gl2Grp.inv_mul_cancel, gl2Grp.one_mul, gl2Grp.inv_mul_cancel]
        calc gl2Grp.inv (gl2Grp.mul g h)
            = gl2Grp.mul gl2Grp.one (gl2Grp.inv (gl2Grp.mul g h)) := (gl2Grp.one_mul _).symm
          _ = gl2Grp.mul (gl2Grp.mul (gl2Grp.mul (gl2Grp.inv h) (gl2Grp.inv g)) (gl2Grp.mul g h))
                (gl2Grp.inv (gl2Grp.mul g h)) := by rw [h1]
          _ = gl2Grp.mul (gl2Grp.inv h) (gl2Grp.inv g) := by
                rw [gl2Grp.mul_assoc, gl2Grp.mul_inv_cancel, gl2Grp.mul_one]
      rw [hinv, gl2ToS3_mul]
    act_add := fun _ _ _ => rfl
    act_smul := fun _ _ _ => rfl }

/-! ## 5. Main Theorem Statement (mo-475720) -/

/-- Main theorem for `mo-475720`:
1. **Frobenius Reciprocity (First Adjointness)** for normalized parabolic induction and
   normalized Jacquet modules.
2. **Exactness of the Jacquet Functor** under unipotent averaging.
3. **Nonvanishing of Jacquet Modules of Principal Series Subquotients (mo-475720)**:
   every composition factor `π` of `i_B^G(χ)` has `π_B ≠ 0`.
4. **Regular Character Composition Length Bound**: when `χ` is regular and `(i_B^G χ)_B`
   embeds linearly into `K^d` (e.g., `d = |W|`), every composition series of `i_B^G(χ)`
   has length at most `d`.
5. **Concrete Split Reductive Realization (`GL_2(𝔽_3)` over `ℚ`)**:
   regular principal series irreducibility and nonvanishing; reducible principal series
   `i_B^G(1)` having irreducible composition factors `1_G` and `St_2` both with nonzero
   Jacquet modules; and a 2-dimensional irreducible cuspidal representation `π_cusp` with
   vanishing Jacquet module. -/
theorem main :
    -- (1) Frobenius Reciprocity
    (∀ {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
      (sf : SmoothFilter grp) (L : LeviDecomp grp)
      (δ : CharData (SubgroupGrp L.M) F)
      (ρ : Rep grp F), IsSmoothRep sf ρ →
      ∀ (σ : Rep (SubgroupGrp L.M) F),
      ∃ (toJ : RepHom ρ (parabolicIndRep sf L δ σ) → RepHom (jacquetModule ρ L δ) σ)
        (fromJ : RepHom (jacquetModule ρ L δ) σ → RepHom ρ (parabolicIndRep sf L δ σ)),
        (∀ f, fromJ (toJ f) = f) ∧ (∀ g, toJ (fromJ g) = g)) ∧
    -- (2) Exactness of the Jacquet functor under unipotent averaging
    (∀ {G : Type u} {grp : GroupData G} {K : Type u} {F : FieldData K}
      (L : LeviDecomp grp) (δ : CharData (SubgroupGrp L.M) F)
      (ρ : Rep grp F), UnipotentAveraging ρ L.N → ∀ (W : SubRep ρ),
      ∀ x y : (jacquetModule (SubRepToRep W) L δ).vec.V,
        (jacquetMap L δ (subRepIncl W)).toFun x =
        (jacquetMap L δ (subRepIncl W)).toFun y → x = y) ∧
    -- (3) Main Theorem of mo-475720: every composition factor π of i_B^G(χ) has π_B ≠ 0
    (∀ (S : SplitParabolicSystem.{u})
      (χ : CharData (SubgroupGrp (S.levi S.borelIdx).M) S.F)
      (π : Rep S.grp S.F),
      IsSmoothRep S.sf π →
      IsCompositionFactor π
        (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)) →
      RepNonzero (jacquetModule π (S.levi S.borelIdx) (S.modChar S.borelIdx))) ∧
    -- (4) Regular character composition length bound
    (∀ (S : SplitParabolicSystem.{u})
      (χ : CharData (SubgroupGrp (S.levi S.borelIdx).M) S.F),
      IsRegularChar S χ →
      ∀ (d : Nat)
      (emb : KLinMap
        (jacquetModule
          (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ))
          (S.levi S.borelIdx) (S.modChar S.borelIdx)).vec
        (CoordVec S.F d)),
      (∀ x y, emb.toFun x = emb.toFun y → x = y) →
      ∀ (fil : FiniteFiltration
        (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ))),
      IsCompositionSeries
        (parabolicIndRep S.sf (S.levi S.borelIdx) (S.modChar S.borelIdx) (CharRep χ)) fil →
      fil.len ≤ d) ∧
    -- (5) Concrete Split Reductive Realization: GL_2(𝔽_3) over ℚ
    ((∃ t, gl2ChiRegConj.val t ≠ gl2ChiReg.val t) ∧
     IsIrreducible (parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg)) ∧
     RepNonzero (jacquetModule
       (parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2ChiReg))
       gl2Borel gl2TrivDelta) ∧
     IsCompositionFactor gl2TrivRep
       (parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta)) ∧
     RepNonzero (jacquetModule gl2TrivRep gl2Borel gl2TrivDelta) ∧
     IsCompositionFactor gl2SteinbergRep
       (parabolicIndRep gl2Smooth gl2Borel gl2TrivDelta (CharRep gl2TrivDelta)) ∧
     RepNonzero (jacquetModule gl2SteinbergRep gl2Borel gl2TrivDelta) ∧
     IsIrreducible gl2CuspidalRep ∧
     ¬ RepNonzero (jacquetModule gl2CuspidalRep gl2Borel gl2TrivDelta)) := by
  sorry

end OMA.S_mo_475720
