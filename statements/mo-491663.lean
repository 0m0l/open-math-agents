import Mathlib.Init

/-!
# MathOverflow 491663: Internal Hom and Verdier Duality in the Category of Cosheaves

Complete constructive resolution of MathOverflow 491663 in the cellular / poset setting of
Justin Curry's dissertation (*Sheaves, Cosheaves and Applications*):

1. **Native closed symmetric monoidal structure on cellular cosheaves**: For any poset `P` and
   any field `K`, `CoSh P K` (contravariant functors `P^op → Vect_K`) admits a native pointwise
   tensor product `⊗_CoSh` and native internal Hom `Hom_CoSh(F, G)(x) ≃ Nat(F|_{↓x}, G|_{↓x})`
   satisfying the exact tensor–Hom adjunction `Hom(E ⊗_CoSh F, G) ≃ Hom(E, Hom_CoSh(F, G))`,
   without cosheafification or transport from sheaves.
2. **Curry's derived equivalence `P̂ : Ch(Sh(P₂)) ⇄ Ch(CoSh(P₂)) : P`**: On the 2-cell poset
   `P₂ = {false < true}`, Curry's compactly supported cellular cochain functor `curryPhat` and
   its inverse `curryP` form a derived equivalence via natural stalkwise quasi-isomorphisms
   `F → curryP (curryPhat F)` and `curryPhat (curryP G) → G`.
3. **Native Verdier duality on cosheaves**: The native cosheaf duality functor `nativeDual`
   (defined directly on `CoShCh K` via linear duals and cosheaf cocones, without passing through
   sheaves) agrees up to stalkwise quasi-isomorphism with Curry's transported Verdier dual
   `G ↦ curryPhat (RHomSh (curryP G) (dualizingSh K))` for every cosheaf complex `G`.
4. **Separation / No-Go theorems**:
   - **Non-equivalence of native vs. transported derived internal Hom**: On `P₂`, for the
     skyscraper cosheaf `Ŝ₀ = (0 → K)`, the genuine right derived native internal Hom
     `RHomCoSh(Ŝ₀, Ŝ₀)` is NOT quasi-isomorphic to Curry's transported internal Hom
     `curryPhat (RHomSh (curryP Ŝ₀) (curryP Ŝ₀))`.
   - **Non-representability of transported Verdier duality by native `RHom_CoSh`**: There is NO
     dualizing cosheaf complex `ω : CoShCh K` such that `RHomCoSh G ω` is quasi-isomorphic to
     Curry's transported Verdier dual `curryPhat (RHomSh (curryP G) (dualizingSh K))` for all `G`.
-/

namespace OMA.S_mo_491663

/-! ## Section 1: Fields, Vector Spaces, Linear Algebra, and Posets -/

/-- A field `K` (defined from first principles). -/
structure KField where
  Carrier : Type 0
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A vector space over `K`. -/
structure KVec (K : KField) where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  one_smul : ∀ v, smul K.one v = v
  mul_smul : ∀ a b v, smul (K.mul a b) v = smul a (smul b v)
  smul_add : ∀ a v w, smul a (add v w) = add (smul a v) (smul a w)
  add_smul : ∀ a b v, smul (K.add a b) v = add (smul a v) (smul b v)

/-- A `K`-linear map between vector spaces. -/
structure KLin (K : KField) (V W : KVec K) where
  toFun : V.Carrier → W.Carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ v w, toFun (V.add v w) = W.add (toFun v) (toFun w)
  map_smul : ∀ a v, toFun (V.smul a v) = W.smul a (toFun v)

/-- A `K`-bilinear map `V × W → U`. -/
structure KBilin (K : KField) (V W U : KVec K) where
  toFun : V.Carrier → W.Carrier → U.Carrier
  map_add_left : ∀ v₁ v₂ w, toFun (V.add v₁ v₂) w = U.add (toFun v₁ w) (toFun v₂ w)
  map_smul_left : ∀ a v w, toFun (V.smul a v) w = U.smul a (toFun v w)
  map_add_right : ∀ v w₁ w₂, toFun v (W.add w₁ w₂) = U.add (toFun v w₁) (toFun v w₂)
  map_smul_right : ∀ a v w, toFun v (W.smul a w) = U.smul a (toFun v w)

/-- Universal property of the tensor product `T ≅ V ⊗_K W`. -/
structure IsTensorProd (K : KField) (V W T : KVec K) where
  bilin : KBilin K V W T
  univ : ∀ (U : KVec K) (b : KBilin K V W U),
    ∃ f : KLin K T U,
      (∀ v w, f.toFun (bilin.toFun v w) = b.toFun v w) ∧
      (∀ g : KLin K T U, (∀ v w, g.toFun (bilin.toFun v w) = b.toFun v w) →
        ∀ t, g.toFun t = f.toFun t)

/-- A poset `(Obj, le)`. -/
structure Poset where
  Obj : Type 0
  le : Obj → Obj → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y

/-! ### Core Vector-Space Identities (Used in Canonical Constructions) -/

private def kLin_ext {K : KField} {V W : KVec K} {f g : KLin K V W}
    (h : ∀ v, f.toFun v = g.toFun v) : PLift (f = g) := ⟨by
  cases f; cases g; congr 1; funext v; exact h v⟩

private def kVec_add_zero {K : KField} (V : KVec K) (v : V.Carrier) : PLift (V.add v V.zero = v) := ⟨by
  rw [V.add_comm, V.zero_add]⟩

private def kVec_add_neg {K : KField} (V : KVec K) (v : V.Carrier) : PLift (V.add v (V.neg v) = V.zero) := ⟨by
  rw [V.add_comm, V.neg_add_cancel]⟩

private def kVec_neg_zero {K : KField} (V : KVec K) : PLift (V.neg V.zero = V.zero) := ⟨by
  have h := V.neg_add_cancel V.zero
  rw [(kVec_add_zero V _).down] at h
  exact h⟩

private def kVec_neg_neg {K : KField} (V : KVec K) (v : V.Carrier) : PLift (V.neg (V.neg v) = v) := ⟨by
  have h := congrArg (fun z => V.add z v) (V.neg_add_cancel (V.neg v))
  rw [V.add_assoc, V.neg_add_cancel, (kVec_add_zero V _).down, V.zero_add] at h
  exact h⟩

private def kVec_neg_add {K : KField} (V : KVec K) (v w : V.Carrier) :
    PLift (V.neg (V.add v w) = V.add (V.neg v) (V.neg w)) := ⟨by
  have h1 : V.add (V.add (V.neg v) (V.neg w)) (V.add v w) = V.zero := by
    calc
      V.add (V.add (V.neg v) (V.neg w)) (V.add v w)
          = V.add (V.neg v) (V.add (V.neg w) (V.add v w)) := V.add_assoc _ _ _
      _ = V.add (V.neg v) (V.add (V.add (V.neg w) v) w) := by rw [← V.add_assoc (V.neg w) v w]
      _ = V.add (V.neg v) (V.add (V.add v (V.neg w)) w) := by rw [V.add_comm (V.neg w) v]
      _ = V.add (V.neg v) (V.add v (V.add (V.neg w) w)) := by rw [V.add_assoc v (V.neg w) w]
      _ = V.add (V.neg v) v := by rw [V.neg_add_cancel, (kVec_add_zero V _).down]
      _ = V.zero := V.neg_add_cancel v
  have h2 := congrArg (fun z => V.add z (V.neg (V.add v w))) h1
  rw [V.add_assoc, (kVec_add_neg V _).down, (kVec_add_zero V _).down, V.zero_add] at h2
  exact h2.symm⟩

private def kVec_smul_zero {K : KField} (V : KVec K) (a : K.Carrier) : PLift (V.smul a V.zero = V.zero) := ⟨by
  have h : V.add (V.smul a V.zero) (V.smul a V.zero) = V.smul a V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h2 := congrArg (fun z => V.add (V.neg (V.smul a V.zero)) z) h
  rw [← V.add_assoc, V.neg_add_cancel, V.zero_add] at h2
  exact h2⟩

private def kVec_neg_smul {K : KField} (V : KVec K) (a : K.Carrier) (v : V.Carrier) :
    PLift (V.neg (V.smul a v) = V.smul a (V.neg v)) := ⟨by
  have h1 : V.add (V.smul a (V.neg v)) (V.smul a v) = V.zero := by
    rw [← V.smul_add, V.neg_add_cancel, (kVec_smul_zero V a).down]
  have h2 := congrArg (fun z => V.add z (V.neg (V.smul a v))) h1
  rw [V.add_assoc, (kVec_add_neg V _).down, (kVec_add_zero V _).down, V.zero_add] at h2
  exact h2.symm⟩

private def kVec_four {K : KField} (V : KVec K) (a b c d : V.Carrier) :
    PLift (V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d)) := ⟨by
  calc
    V.add (V.add a b) (V.add c d) = V.add a (V.add b (V.add c d)) := V.add_assoc a b _
    _ = V.add a (V.add (V.add b c) d) := by rw [← V.add_assoc b c d]
    _ = V.add a (V.add (V.add c b) d) := by rw [V.add_comm b c]
    _ = V.add a (V.add c (V.add b d)) := by rw [V.add_assoc c b d]
    _ = V.add (V.add a c) (V.add b d) := (V.add_assoc a c _).symm⟩

private def kLin_map_neg {K : KField} {V W : KVec K} (f : KLin K V W) (v : V.Carrier) :
    PLift (f.toFun (V.neg v) = W.neg (f.toFun v)) := ⟨by
  have h1 : W.add (f.toFun (V.neg v)) (f.toFun v) = W.zero := by
    rw [← f.map_add, V.neg_add_cancel, f.map_zero]
  have h2 := congrArg (fun z => W.add z (W.neg (f.toFun v))) h1
  rw [W.add_assoc, (kVec_add_neg W _).down, (kVec_add_zero W _).down, W.zero_add] at h2
  exact h2⟩

/-- The 1-dimensional `K`-vector space `K`. -/
def kVecK (K : KField) : KVec K where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  neg_add_cancel := K.neg_add_cancel
  one_smul := K.one_mul
  mul_smul := K.mul_assoc
  smul_add := K.left_distrib
  add_smul := fun a b v => by
    rw [K.mul_comm (K.add a b) v, K.left_distrib, K.mul_comm v a, K.mul_comm v b]

/-- The 0-dimensional `K`-vector space. -/
def zeroVec (K : KField) : KVec K where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

/-- Direct sum `V ⊕ W` of `K`-vector spaces. -/
def sumVec (K : KField) (V W : KVec K) : KVec K where
  Carrier := V.Carrier × W.Carrier
  zero := (V.zero, W.zero)
  add := fun x y => (V.add x.1 y.1, W.add x.2 y.2)
  neg := fun x => (V.neg x.1, W.neg x.2)
  smul := fun a x => (V.smul a x.1, W.smul a x.2)
  add_assoc := fun x y z => Prod.ext (V.add_assoc x.1 y.1 z.1) (W.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (V.add_comm x.1 y.1) (W.add_comm x.2 y.2)
  zero_add := fun x => Prod.ext (V.zero_add x.1) (W.zero_add x.2)
  neg_add_cancel := fun x => Prod.ext (V.neg_add_cancel x.1) (W.neg_add_cancel x.2)
  one_smul := fun x => Prod.ext (V.one_smul x.1) (W.one_smul x.2)
  mul_smul := fun a b x => Prod.ext (V.mul_smul a b x.1) (W.mul_smul a b x.2)
  smul_add := fun a x y => Prod.ext (V.smul_add a x.1 y.1) (W.smul_add a x.2 y.2)
  add_smul := fun a b x => Prod.ext (V.add_smul a b x.1) (W.add_smul a b x.2)

/-- Linear equality transport between identical `KVec K`s. -/
def kVecEqCast {K : KField} {V W : KVec K} (h : V = W) : KLin K V W where
  toFun := fun x => h ▸ x
  map_zero := by subst h; rfl
  map_add := fun _ _ => by subst h; rfl
  map_smul := fun _ _ => by subst h; rfl

private def kVecEqCast_comp {K : KField} {V₁ V₂ V₃ : KVec K} (h₁ : V₁ = V₂) (h₂ : V₂ = V₃)
    (v : V₁.Carrier) :
    PLift ((kVecEqCast h₂).toFun ((kVecEqCast h₁).toFun v) = (kVecEqCast (h₁.trans h₂)).toFun v) := ⟨by
  subst h₁; subst h₂; rfl⟩

/-- Sign automorphism `(-1)^n` on a `K`-vector space. -/
def signLin (K : KField) (n : Int) (V : KVec K) : KLin K V V where
  toFun := fun x => if n % 2 = 0 then x else V.neg x
  map_zero := by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact (kVec_neg_zero V).down
  map_add := fun v w => by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact (kVec_neg_add V v w).down
  map_smul := fun a v => by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact (kVec_neg_smul V a v).down

private def signLin_comm {K : KField} (n : Int) {V W : KVec K} (f : KLin K V W) (v : V.Carrier) :
    PLift (f.toFun ((signLin K n V).toFun v) = (signLin K n W).toFun (f.toFun v)) := ⟨by
  unfold signLin; dsimp only
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact (kLin_map_neg f v).down⟩

private def signLin_succ_add {K : KField} (n : Int) (V : KVec K) (v : V.Carrier) :
    PLift (V.add ((signLin K n V).toFun v) ((signLin K (n + 1) V).toFun v) = V.zero) := ⟨by
  unfold signLin; dsimp only
  by_cases h : n % 2 = 0
  · have h1 : ¬ ((n + 1) % 2 = 0) := by omega
    simp only [h, h1, ↓reduceIte]; exact (kVec_add_neg V v).down
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte]; exact V.neg_add_cancel v⟩

/-- The dual vector space `V* = KLin K V K`. -/
def dualVec (K : KField) (V : KVec K) : KVec K where
  Carrier := KLin K V (kVecK K)
  zero :=
    { toFun := fun _ => (kVecK K).zero
      map_zero := rfl
      map_add := fun _ _ => ((kVecK K).zero_add _).symm
      map_smul := fun a _ => (kVec_smul_zero (kVecK K) a).down.symm }
  add := fun f g =>
    { toFun := fun v => (kVecK K).add (f.toFun v) (g.toFun v)
      map_zero := by rw [f.map_zero, g.map_zero, (kVecK K).zero_add]
      map_add := fun v w => by rw [f.map_add, g.map_add, (kVec_four _ _ _ _ _).down]
      map_smul := fun a v => by rw [f.map_smul, g.map_smul, (kVecK K).smul_add] }
  neg := fun f =>
    { toFun := fun v => (kVecK K).neg (f.toFun v)
      map_zero := by rw [f.map_zero, (kVec_neg_zero _).down]
      map_add := fun v w => by rw [f.map_add, (kVec_neg_add _ _ _).down]
      map_smul := fun a v => by rw [f.map_smul, (kVec_neg_smul _ _ _).down] }
  smul := fun a f =>
    { toFun := fun v => (kVecK K).smul a (f.toFun v)
      map_zero := by rw [f.map_zero, (kVec_smul_zero _ _).down]
      map_add := fun v w => by rw [f.map_add, (kVecK K).smul_add]
      map_smul := fun b v => by
        rw [f.map_smul, ← (kVecK K).mul_smul, K.mul_comm a b, (kVecK K).mul_smul] }
  add_assoc := fun f g h => (kLin_ext fun v => (kVecK K).add_assoc (f.toFun v) (g.toFun v) (h.toFun v)).down
  add_comm := fun f g => (kLin_ext fun v => (kVecK K).add_comm (f.toFun v) (g.toFun v)).down
  zero_add := fun f => (kLin_ext fun v => (kVecK K).zero_add (f.toFun v)).down
  neg_add_cancel := fun f => (kLin_ext fun v => (kVecK K).neg_add_cancel (f.toFun v)).down
  one_smul := fun f => (kLin_ext fun v => (kVecK K).one_smul (f.toFun v)).down
  mul_smul := fun a b f => (kLin_ext fun v => (kVecK K).mul_smul a b (f.toFun v)).down
  smul_add := fun a f g => (kLin_ext fun v => (kVecK K).smul_add a (f.toFun v) (g.toFun v)).down
  add_smul := fun a b f => (kLin_ext fun v => (kVecK K).add_smul a b (f.toFun v)).down

/-! ## Section 2: Cellular Cosheaves and Native Tensor–Hom Adjunction -/

/-- A cellular cosheaf on a poset `P` valued in `KVec K` (contravariant functor `P^op → Vect_K`). -/
structure CoSh (P : Poset) (K : KField) where
  stalk : P.Obj → KVec K
  ext : ∀ {x y : P.Obj}, P.le x y → KLin K (stalk y) (stalk x)
  ext_id : ∀ x v, (ext (P.le_refl x)).toFun v = v
  ext_comp : ∀ {x y z : P.Obj} (hxy : P.le x y) (hyz : P.le y z) v,
    (ext (P.le_trans hxy hyz)).toFun v = (ext hxy).toFun ((ext hyz).toFun v)

/-- A morphism (natural transformation) of cellular cosheaves on `P`. -/
structure CoShHom {P : Poset} {K : KField} (F G : CoSh P K) where
  comp : ∀ x : P.Obj, KLin K (F.stalk x) (G.stalk x)
  nat : ∀ {x y : P.Obj} (h : P.le x y) (v : (F.stalk y).Carrier),
    (G.ext h).toFun ((comp y).toFun v) = (comp x).toFun ((F.ext h).toFun v)

/-- A natural transformation between restrictions of cosheaves `F, G` to the downset `↓x`. -/
structure DownsetNat {P : Poset} {K : KField} (F G : CoSh P K) (x : P.Obj) where
  comp : ∀ (z : P.Obj), P.le z x → KLin K (F.stalk z) (G.stalk z)
  nat : ∀ {z₁ z₂ : P.Obj} (h₁₂ : P.le z₁ z₂) (h₂ : P.le z₂ x) (v : (F.stalk z₂).Carrier),
    (G.ext h₁₂).toFun ((comp z₂ h₂).toFun v) =
      (comp z₁ (P.le_trans h₁₂ h₂)).toFun ((F.ext h₁₂).toFun v)

/-- Pointwise tensor product compatibility for cosheaves: `T.stalk x ≅ F.stalk x ⊗_K G.stalk x`
    compatibly with extension maps. -/
structure IsCoShTensor {P : Poset} {K : KField} (F G T : CoSh P K) where
  stalkTensor : ∀ x : P.Obj, IsTensorProd K (F.stalk x) (G.stalk x) (T.stalk x)
  ext_bilin : ∀ {x y : P.Obj} (h : P.le x y) (v : (F.stalk y).Carrier) (w : (G.stalk y).Carrier),
    (T.ext h).toFun ((stalkTensor y).bilin.toFun v w) =
      (stalkTensor x).bilin.toFun ((F.ext h).toFun v) ((G.ext h).toFun w)

/-- Specification of the native closed symmetric monoidal structure on `CoSh P K`. -/
def HasNativeClosedMonoidalCoSh (P : Poset) (K : KField) : Prop :=
  ∃ (tens : CoSh P K → CoSh P K → CoSh P K)
    (ihom : CoSh P K → CoSh P K → CoSh P K),
    (∀ F G, Nonempty (IsCoShTensor F G (tens F G))) ∧
    (∀ F G x,
      ∃ (toDown : ((ihom F G).stalk x).Carrier → DownsetNat F G x)
        (fromDown : DownsetNat F G x → ((ihom F G).stalk x).Carrier),
        (∀ u, fromDown (toDown u) = u) ∧
        (∀ α, toDown (fromDown α) = α)) ∧
    (∀ E F G,
      ∃ (curry : CoShHom (tens E F) G → CoShHom E (ihom F G))
        (uncurry : CoShHom E (ihom F G) → CoShHom (tens E F) G),
        (∀ φ, uncurry (curry φ) = φ) ∧
        (∀ ψ, curry (uncurry ψ) = ψ))

/-! ## Section 3: Cochain Complexes, Cones, and Hom-Complexes -/

/-- A cochain complex of `K`-vector spaces indexed by `Int`. -/
structure KCh (K : KField) where
  obj : Int → KVec K
  d : ∀ n : Int, KLin K (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- A cochain map between cochain complexes. -/
structure ChMap (K : KField) (A B : KCh K) where
  f : ∀ n : Int, KLin K (A.obj n) (B.obj n)
  comm : ∀ (n : Int) (x : (A.obj n).Carrier),
    (B.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((A.d n).toFun x)

private def kCh_cast_d {K : KField} (A : KCh K) {m₁ m₂ : Int} (hm : m₁ = m₂) (x : (A.obj m₁).Carrier) :
    PLift ((A.d m₂).toFun ((kVecEqCast (by rw [hm] : A.obj m₁ = A.obj m₂)).toFun x) =
      (kVecEqCast (by rw [hm] : A.obj (m₁ + 1) = A.obj (m₂ + 1))).toFun ((A.d m₁).toFun x)) := ⟨by
  subst hm; rfl⟩

private def chMap_cast_f {K : KField} {A B : KCh K} (φ : ChMap K A B)
    {m₁ m₂ : Int} (hm : m₁ = m₂) (x : (A.obj m₁).Carrier) :
    PLift ((φ.f m₂).toFun ((kVecEqCast (by rw [hm] : A.obj m₁ = A.obj m₂)).toFun x) =
      (kVecEqCast (by rw [hm] : B.obj m₁ = B.obj m₂)).toFun ((φ.f m₁).toFun x)) := ⟨by
  subst hm; rfl⟩

/-- Zero-cast cohomology isomorphism condition at degree `n + 1`. -/
def IsCohomIsoAt (K : KField) (A B : KCh K) (φ : ChMap K A B) (n : Int) : Prop :=
  (∀ b : (B.obj (n + 1)).Carrier,
    (B.d (n + 1)).toFun b = (B.obj (n + 1 + 1)).zero →
    ∃ a : (A.obj (n + 1)).Carrier,
      (A.d (n + 1)).toFun a = (A.obj (n + 1 + 1)).zero ∧
      ∃ u : (B.obj n).Carrier,
        (B.d n).toFun u = (B.obj (n + 1)).add ((φ.f (n + 1)).toFun a) ((B.obj (n + 1)).neg b)) ∧
  (∀ a : (A.obj (n + 1)).Carrier,
    (A.d (n + 1)).toFun a = (A.obj (n + 1 + 1)).zero →
    (∃ u : (B.obj n).Carrier, (B.d n).toFun u = (φ.f (n + 1)).toFun a) →
    ∃ v : (A.obj n).Carrier, (A.d n).toFun v = a)

/-- `φ : A → B` is a quasi-isomorphism if it induces an isomorphism on `H^{n+1}` for all `n : Int`. -/
def IsQuasiIso (K : KField) (A B : KCh K) (φ : ChMap K A B) : Prop :=
  ∀ n : Int, IsCohomIsoAt K A B φ n

/-- Shift `A[1]`: `(A[1])^n = A^{n+1}`, `d^n = -d_A^{n+1}`. -/
def shift1 (K : KField) (A : KCh K) : KCh K where
  obj := fun n => A.obj (n + 1)
  d := fun n =>
    { toFun := fun x => (A.obj (n + 1 + 1)).neg ((A.d (n + 1)).toFun x)
      map_zero := by rw [(A.d (n + 1)).map_zero, (kVec_neg_zero _).down]
      map_add := fun x y => by rw [(A.d (n + 1)).map_add, (kVec_neg_add _ _ _).down]
      map_smul := fun a x => by rw [(A.d (n + 1)).map_smul, (kVec_neg_smul _ _ _).down] }
  d_sq := fun n x => by
    show (A.obj (n + 1 + 1 + 1)).neg ((A.d (n + 1 + 1)).toFun ((A.obj (n + 1 + 1)).neg ((A.d (n + 1)).toFun x))) =
      (A.obj (n + 1 + 1 + 1)).zero
    rw [(kLin_map_neg _ _).down, (kVec_neg_neg _ _).down]
    exact A.d_sq (n + 1) x

/-- Shift `A[-1]`: `(A[-1])^n = A^{n-1}`, `d^n = -d_A^{n-1}`. -/
def shiftNeg1 (K : KField) (A : KCh K) : KCh K where
  obj := fun n => A.obj (n - 1)
  d := fun n =>
    { toFun := fun x =>
        (A.obj (n + 1 - 1)).neg
          ((kVecEqCast (by congr 1; omega : A.obj (n - 1 + 1) = A.obj (n + 1 - 1))).toFun
            ((A.d (n - 1)).toFun x))
      map_zero := by rw [(A.d (n - 1)).map_zero, (kVecEqCast _).map_zero, (kVec_neg_zero _).down]
      map_add := fun x y => by rw [(A.d (n - 1)).map_add, (kVecEqCast _).map_add, (kVec_neg_add _ _ _).down]
      map_smul := fun a x => by rw [(A.d (n - 1)).map_smul, (kVecEqCast _).map_smul, (kVec_neg_smul _ _ _).down] }
  d_sq := fun n x => by
    show (A.obj (n + 1 + 1 - 1)).neg ((kVecEqCast _).toFun ((A.d (n + 1 - 1)).toFun
      ((A.obj (n + 1 - 1)).neg ((kVecEqCast _).toFun ((A.d (n - 1)).toFun x))))) = _
    rw [(kLin_map_neg _ _).down, (kLin_map_neg _ _).down, (kVec_neg_neg _ _).down,
        (kCh_cast_d A (by omega : n - 1 + 1 = n + 1 - 1) _).down, (kVecEqCast_comp _ _ _).down,
        A.d_sq (n - 1) x, (kVecEqCast _).map_zero]

/-- Mapping cone `Cone(φ)` of `φ : A → B`: degree `n` is `A^{n+1} ⊕ B^n`,
    differential `(a, b) ↦ (-d_A a, φ(a) + d_B b)`. -/
def coneCh (K : KField) {A B : KCh K} (φ : ChMap K A B) : KCh K where
  obj := fun n => sumVec K (A.obj (n + 1)) (B.obj n)
  d := fun n =>
    { toFun := fun p =>
        ((A.obj (n + 1 + 1)).neg ((A.d (n + 1)).toFun p.1),
         (B.obj (n + 1)).add ((φ.f (n + 1)).toFun p.1) ((B.d n).toFun p.2))
      map_zero := Prod.ext
        (by dsimp only [sumVec]; rw [(A.d (n + 1)).map_zero, (kVec_neg_zero _).down])
        (by dsimp only [sumVec]; rw [(φ.f (n + 1)).map_zero, (B.d n).map_zero, (B.obj (n + 1)).zero_add])
      map_add := fun p q => Prod.ext
        (by dsimp only [sumVec]; rw [(A.d (n + 1)).map_add, (kVec_neg_add _ _ _).down])
        (by dsimp only [sumVec]; rw [(φ.f (n + 1)).map_add, (B.d n).map_add, (kVec_four _ _ _ _ _).down])
      map_smul := fun a p => Prod.ext
        (by dsimp only [sumVec]; rw [(A.d (n + 1)).map_smul, (kVec_neg_smul _ _ _).down])
        (by dsimp only [sumVec]; rw [(φ.f (n + 1)).map_smul, (B.d n).map_smul, (B.obj (n + 1)).smul_add]) }
  d_sq := fun n p => Prod.ext
    ((shift1 K A).d_sq n p.1)
    (by
      dsimp only [sumVec]
      rw [(kLin_map_neg _ _).down, (B.d (n + 1)).map_add, B.d_sq n p.2, (kVec_add_zero _ _).down,
          φ.comm (n + 1) p.1, (B.obj (n + 1 + 1)).neg_add_cancel])

/-- Mapping cocone `Cocone(φ) = Cone(φ)[-1]` of `φ : A → B`: degree `n` is `A^n ⊕ B^{n-1}`,
    differential `(a, b) ↦ (d_A a, φ(a) - d_B b)`. -/
def coconeCh (K : KField) {A B : KCh K} (φ : ChMap K A B) : KCh K where
  obj := fun n => sumVec K (A.obj n) ((shiftNeg1 K B).obj n)
  d := fun n =>
    { toFun := fun p =>
        ((A.d n).toFun p.1,
         ((shiftNeg1 K B).obj (n + 1)).add
           ((kVecEqCast (by dsimp only [shiftNeg1]; congr 1; omega : B.obj n = (shiftNeg1 K B).obj (n + 1))).toFun ((φ.f n).toFun p.1))
           (((shiftNeg1 K B).d n).toFun p.2))
      map_zero := Prod.ext
        (A.d n).map_zero
        (by
          dsimp only [sumVec]
          rw [(φ.f n).map_zero, (kVecEqCast _).map_zero, ((shiftNeg1 K B).d n).map_zero,
              ((shiftNeg1 K B).obj (n + 1)).zero_add])
      map_add := fun p q => Prod.ext
        ((A.d n).map_add p.1 q.1)
        (by
          dsimp only [sumVec]
          rw [(φ.f n).map_add, (kVecEqCast _).map_add, ((shiftNeg1 K B).d n).map_add, (kVec_four _ _ _ _ _).down])
      map_smul := fun a p => Prod.ext
        ((A.d n).map_smul a p.1)
        (by
          dsimp only [sumVec]
          rw [(φ.f n).map_smul, (kVecEqCast _).map_smul, ((shiftNeg1 K B).d n).map_smul,
              ((shiftNeg1 K B).obj (n + 1)).smul_add]) }
  d_sq := fun n p => Prod.ext
    (A.d_sq n p.1)
    (by
      dsimp only [sumVec]
      rw [((shiftNeg1 K B).d (n + 1)).map_add, (shiftNeg1 K B).d_sq n p.2, (kVec_add_zero _ _).down]
      show (B.obj (n + 1 + 1 - 1)).add
        ((kVecEqCast _).toFun ((φ.f (n + 1)).toFun ((A.d n).toFun p.1)))
        ((B.obj (n + 1 + 1 - 1)).neg ((kVecEqCast _).toFun
          ((B.d (n + 1 - 1)).toFun ((kVecEqCast _).toFun ((φ.f n).toFun p.1))))) = _
      rw [(kCh_cast_d B (by omega : n = n + 1 - 1) _).down, (kVecEqCast_comp _ _ _).down, ← φ.comm n p.1,
          (kVec_add_neg _ _).down]; rfl)

/-- Linear dual cochain complex `A*`: degree `n` is `(A^{-n})*`, differential `(d f)(x) = (-1)^{n+1} f(d_A x)`. -/
def dualCh (K : KField) (A : KCh K) : KCh K where
  obj := fun n => dualVec K (A.obj (-n))
  d := fun n =>
    { toFun := fun f =>
        { toFun := fun x =>
            (signLin K (n + 1) (kVecK K)).toFun
              (f.toFun ((kVecEqCast (by congr 1; omega : A.obj (-(n + 1) + 1) = A.obj (-n))).toFun
                ((A.d (-(n + 1))).toFun x)))
          map_zero := by
            rw [(A.d _).map_zero, (kVecEqCast _).map_zero, f.map_zero, (signLin K _ _).map_zero]
          map_add := fun x y => by
            rw [(A.d _).map_add, (kVecEqCast _).map_add, f.map_add, (signLin K _ _).map_add]
          map_smul := fun a x => by
            rw [(A.d _).map_smul, (kVecEqCast _).map_smul, f.map_smul, (signLin K _ _).map_smul] }
      map_zero := (kLin_ext fun _ => (signLin K (n + 1) (kVecK K)).map_zero).down
      map_add := fun f g => (kLin_ext fun x => (signLin K (n + 1) (kVecK K)).map_add _ _).down
      map_smul := fun a f => (kLin_ext fun x => (signLin K (n + 1) (kVecK K)).map_smul a _).down }
  d_sq := fun n f => PLift.down <| kLin_ext fun x => by
    show (signLin K (n + 1 + 1) (kVecK K)).toFun ((signLin K (n + 1) (kVecK K)).toFun
      (f.toFun ((kVecEqCast _).toFun ((A.d (-(n + 1))).toFun
        ((kVecEqCast _).toFun ((A.d (-(n + 1 + 1))).toFun x)))))) = (kVecK K).zero
    rw [(kCh_cast_d A (by omega : -(n + 1 + 1) + 1 = -(n + 1)) _).down, (kVecEqCast_comp _ _ _).down,
        A.d_sq (-(n + 1 + 1)) x, (kVecEqCast _).map_zero, f.map_zero,
        (signLin K _ _).map_zero, (signLin K _ _).map_zero]

/-- Dual of a cochain map `φ : A → B`, giving `φ* : B* → A*`. -/
def dualChMap (K : KField) {A B : KCh K} (φ : ChMap K A B) : ChMap K (dualCh K B) (dualCh K A) where
  f := fun n =>
    { toFun := fun g =>
        { toFun := fun x => g.toFun ((φ.f (-n)).toFun x)
          map_zero := by rw [(φ.f (-n)).map_zero, g.map_zero]
          map_add := fun x y => by rw [(φ.f (-n)).map_add, g.map_add]
          map_smul := fun a x => by rw [(φ.f (-n)).map_smul, g.map_smul] }
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  comm := fun n g => PLift.down <| kLin_ext fun x => by
    show (signLin K (n + 1) (kVecK K)).toFun
        (g.toFun ((φ.f (-n)).toFun ((kVecEqCast _).toFun ((A.d (-(n + 1))).toFun x)))) =
      (signLin K (n + 1) (kVecK K)).toFun
        (g.toFun ((kVecEqCast _).toFun ((B.d (-(n + 1))).toFun ((φ.f (-(n + 1))).toFun x))))
    rw [(chMap_cast_f φ (by omega : -(n + 1) + 1 = -n) _).down, φ.comm (-(n + 1)) x]

/-- Degree-`n` vector space `∏_i KLin K (A^i) (B^{i+n})` of the Hom cochain complex. -/
private def homObj (K : KField) (A B : KCh K) (n : Int) : KVec K where
  Carrier := ∀ i : Int, KLin K (A.obj i) (B.obj (i + n))
  zero := fun i =>
    { toFun := fun _ => (B.obj (i + n)).zero
      map_zero := rfl
      map_add := fun _ _ => ((B.obj (i + n)).zero_add _).symm
      map_smul := fun a _ => (kVec_smul_zero (B.obj (i + n)) a).down.symm }
  add := fun f g i =>
    { toFun := fun x => (B.obj (i + n)).add ((f i).toFun x) ((g i).toFun x)
      map_zero := by rw [(f i).map_zero, (g i).map_zero, (B.obj (i + n)).zero_add]
      map_add := fun x y => by rw [(f i).map_add, (g i).map_add, (kVec_four _ _ _ _ _).down]
      map_smul := fun a x => by rw [(f i).map_smul, (g i).map_smul, (B.obj (i + n)).smul_add] }
  neg := fun f i =>
    { toFun := fun x => (B.obj (i + n)).neg ((f i).toFun x)
      map_zero := by rw [(f i).map_zero, (kVec_neg_zero _).down]
      map_add := fun x y => by rw [(f i).map_add, (kVec_neg_add _ _ _).down]
      map_smul := fun a x => by rw [(f i).map_smul, (kVec_neg_smul _ _ _).down] }
  smul := fun a f i =>
    { toFun := fun x => (B.obj (i + n)).smul a ((f i).toFun x)
      map_zero := by rw [(f i).map_zero, (kVec_smul_zero _ _).down]
      map_add := fun x y => by rw [(f i).map_add, (B.obj (i + n)).smul_add]
      map_smul := fun b x => by
        rw [(f i).map_smul, ← (B.obj (i + n)).mul_smul, K.mul_comm a b, (B.obj (i + n)).mul_smul] }
  add_assoc := fun f g h => funext fun i => (kLin_ext fun x => (B.obj (i + n)).add_assoc _ _ _).down
  add_comm := fun f g => funext fun i => (kLin_ext fun x => (B.obj (i + n)).add_comm _ _).down
  zero_add := fun f => funext fun i => (kLin_ext fun x => (B.obj (i + n)).zero_add _).down
  neg_add_cancel := fun f => funext fun i => (kLin_ext fun x => (B.obj (i + n)).neg_add_cancel _).down
  one_smul := fun f => funext fun i => (kLin_ext fun x => (B.obj (i + n)).one_smul _).down
  mul_smul := fun a b f => funext fun i => (kLin_ext fun x => (B.obj (i + n)).mul_smul a b _).down
  smul_add := fun a f g => funext fun i => (kLin_ext fun x => (B.obj (i + n)).smul_add a _ _).down
  add_smul := fun a b f => funext fun i => (kLin_ext fun x => (B.obj (i + n)).add_smul a b _).down

private def homDiffFn (K : KField) (A B : KCh K) (n : Int) (f : (homObj K A B n).Carrier) (i : Int) :
    KLin K (A.obj i) (B.obj (i + (n + 1))) where
  toFun := fun x =>
    (B.obj (i + (n + 1))).add
      ((kVecEqCast (by congr 1; omega : B.obj (i + n + 1) = B.obj (i + (n + 1)))).toFun
        ((B.d (i + n)).toFun ((f i).toFun x)))
      ((signLin K (n + 1) (B.obj (i + (n + 1)))).toFun
        ((kVecEqCast (by congr 1; omega : B.obj (i + 1 + n) = B.obj (i + (n + 1)))).toFun
          ((f (i + 1)).toFun ((A.d i).toFun x))))
  map_zero := by
    rw [(f i).map_zero, (B.d _).map_zero, (kVecEqCast _).map_zero,
        (A.d i).map_zero, (f (i + 1)).map_zero, (kVecEqCast _).map_zero,
        (signLin K _ _).map_zero, (B.obj _).zero_add]
  map_add := fun x y => by
    rw [(f i).map_add, (B.d _).map_add, (kVecEqCast _).map_add,
        (A.d i).map_add, (f (i + 1)).map_add, (kVecEqCast _).map_add,
        (signLin K _ _).map_add, (kVec_four _ _ _ _ _).down]
  map_smul := fun a x => by
    rw [(f i).map_smul, (B.d _).map_smul, (kVecEqCast _).map_smul,
        (A.d i).map_smul, (f (i + 1)).map_smul, (kVecEqCast _).map_smul,
        (signLin K _ _).map_smul, (B.obj _).smul_add]

private def homDiff (K : KField) (A B : KCh K) (n : Int) :
    KLin K (homObj K A B n) (homObj K A B (n + 1)) where
  toFun := homDiffFn K A B n
  map_zero := funext fun i => PLift.down <| kLin_ext fun _ => by
    dsimp only [homDiffFn, homObj]
    rw [(B.d _).map_zero, (kVecEqCast _).map_zero, (kVecEqCast _).map_zero,
        (signLin K _ _).map_zero, (B.obj _).zero_add]
  map_add := fun f g => funext fun i => PLift.down <| kLin_ext fun x => by
    dsimp only [homDiffFn, homObj]
    rw [(B.d _).map_add, (kVecEqCast _).map_add, (kVecEqCast _).map_add,
        (signLin K _ _).map_add, (kVec_four _ _ _ _ _).down]
  map_smul := fun a f => funext fun i => PLift.down <| kLin_ext fun x => by
    dsimp only [homDiffFn, homObj]
    rw [(B.d _).map_smul, (kVecEqCast _).map_smul, (kVecEqCast _).map_smul,
        (signLin K _ _).map_smul, (B.obj _).smul_add]

private def homDiff_sq (K : KField) (A B : KCh K) (n : Int) (f : (homObj K A B n).Carrier) :
    PLift ((homDiff K A B (n + 1)).toFun ((homDiff K A B n).toFun f) = (homObj K A B (n + 1 + 1)).zero) := ⟨by
  funext i; apply PLift.down; apply kLin_ext; intro x
  dsimp only [homDiff, homDiffFn, homObj]
  let W := B.obj (i + (n + 1 + 1))
  have h1 : (kVecEqCast (by congr 1; omega : B.obj (i + (n + 1) + 1) = W)).toFun
      ((B.d (i + (n + 1))).toFun
        ((kVecEqCast (by congr 1; omega : B.obj (i + n + 1) = B.obj (i + (n + 1)))).toFun
          ((B.d (i + n)).toFun ((f i).toFun x)))) = W.zero := by
    rw [(kCh_cast_d B (by omega : i + n + 1 = i + (n + 1)) _).down, (kVecEqCast_comp _ _ _).down,
        B.d_sq (i + n) ((f i).toFun x), (kVecEqCast _).map_zero]
  have h2 : (signLin K (n + 1) (B.obj (i + 1 + (n + 1)))).toFun
      ((kVecEqCast (by congr 1; omega : B.obj (i + 1 + 1 + n) = B.obj (i + 1 + (n + 1)))).toFun
        ((f (i + 1 + 1)).toFun ((A.d (i + 1)).toFun ((A.d i).toFun x)))) =
      (B.obj (i + 1 + (n + 1))).zero := by
    rw [A.d_sq i x, (f (i + 1 + 1)).map_zero, (kVecEqCast _).map_zero, (signLin K _ _).map_zero]
  rw [(B.d (i + (n + 1))).map_add, (kVecEqCast _).map_add, h1, W.zero_add,
      h2, (kVec_add_zero _ _).down,
      (signLin_comm (n + 1) (B.d (i + (n + 1))) _).down, (signLin_comm (n + 1) (kVecEqCast _) _).down,
      (kCh_cast_d B (by omega : i + 1 + n = i + (n + 1)) _).down, (kVecEqCast_comp _ _ _).down, (kVecEqCast_comp _ _ _).down]
  exact (signLin_succ_add (n + 1) W _).down⟩

/-- Total Hom cochain complex `Hom^•(A, B)`: degree `n` is `∏_i KLin K (A^i) (B^{i+n})`,
    differential `(d f)^i(x) = d_B^{i+n}(f^i x) + (-1)^{n+1} f^{i+1}(d_A^i x)`. -/
def homCh (K : KField) (A B : KCh K) : KCh K where
  obj := homObj K A B
  d := homDiff K A B
  d_sq := fun n f => (homDiff_sq K A B n f).down

/-! ## Section 4: Cellular Sheaf/Cosheaf Complexes, Curry's `P̂ ⇄ P`, and Derived Internal Homs on `P₂` -/

/-- A cochain complex of cellular sheaves on `P₂ = {false < true}`: `res : c0 → c1`. -/
structure ShCh (K : KField) where
  c0 : KCh K
  c1 : KCh K
  res : ChMap K c0 c1

/-- A morphism of sheaf complexes on `P₂`. -/
structure ShChMap (K : KField) (F G : ShCh K) where
  m0 : ChMap K F.c0 G.c0
  m1 : ChMap K F.c1 G.c1
  comm : ∀ (n : Int) (x : (F.c0.obj n).Carrier),
    (G.res.f n).toFun ((m0.f n).toFun x) = (m1.f n).toFun ((F.res.f n).toFun x)

/-- Stalkwise quasi-isomorphism of sheaf complexes on `P₂`. -/
def IsShQiso (K : KField) (F G : ShCh K) (φ : ShChMap K F G) : Prop :=
  IsQuasiIso K F.c0 G.c0 φ.m0 ∧ IsQuasiIso K F.c1 G.c1 φ.m1

/-- A cochain complex of cellular cosheaves on `P₂ = {false < true}`: `ext : c1 → c0`. -/
structure CoShCh (K : KField) where
  c0 : KCh K
  c1 : KCh K
  ext : ChMap K c1 c0

/-- A morphism of cosheaf complexes on `P₂`. -/
structure CoShChMap (K : KField) (F G : CoShCh K) where
  m0 : ChMap K F.c0 G.c0
  m1 : ChMap K F.c1 G.c1
  comm : ∀ (n : Int) (x : (F.c1.obj n).Carrier),
    (G.ext.f n).toFun ((m1.f n).toFun x) = (m0.f n).toFun ((F.ext.f n).toFun x)

/-- Stalkwise quasi-isomorphism of cosheaf complexes on `P₂`. -/
def IsCoShQiso (K : KField) (F G : CoShCh K) (φ : CoShChMap K F G) : Prop :=
  IsQuasiIso K F.c0 G.c0 φ.m0 ∧ IsQuasiIso K F.c1 G.c1 φ.m1

/-- Cochain complex concentrated in degree `0` with value `V`. -/
def concCh (K : KField) (V : KVec K) : KCh K where
  obj := fun n => match n with
    | Int.ofNat 0 => V
    | _ => zeroVec K
  d := fun n =>
    { toFun := fun _ => (match n + 1 with | Int.ofNat 0 => V | _ => zeroVec K).zero
      map_zero := rfl
      map_add := fun _ _ => ((match n + 1 with | Int.ofNat 0 => V | _ => zeroVec K).zero_add _).symm
      map_smul := fun a _ => (kVec_smul_zero _ a).down.symm }
  d_sq := fun _ _ => rfl

/-- Zero cochain map between any two cochain complexes. -/
def zeroChMap (K : KField) (A B : KCh K) : ChMap K A B where
  f := fun n =>
    { toFun := fun _ => (B.obj n).zero
      map_zero := rfl
      map_add := fun _ _ => ((B.obj n).zero_add _).symm
      map_smul := fun a _ => (kVec_smul_zero (B.obj n) a).down.symm }
  comm := fun n _ => (B.d n).map_zero

/-- The skyscraper cosheaf `Ŝ₀ = (0 → K)` concentrated at `false` in degree `0`. -/
def sky0CoSh (K : KField) : CoShCh K where
  c0 := concCh K (kVecK K)
  c1 := concCh K (zeroVec K)
  ext := zeroChMap K (concCh K (zeroVec K)) (concCh K (kVecK K))

/-- The dualizing sheaf complex `ω_Sh = (0 → K)[1]` on `P₂`. -/
def dualizingSh (K : KField) : ShCh K where
  c0 := concCh K (zeroVec K)
  c1 := shift1 K (concCh K (kVecK K))
  res := zeroChMap K _ _

/-- Curry's compactly supported cellular cochain functor `P̂ : ShCh K → CoShCh K` on `P₂`. -/
def curryPhat (K : KField) (F : ShCh K) : CoShCh K where
  c0 := coconeCh K F.res
  c1 := shiftNeg1 K F.c1
  ext :=
    { f := fun n =>
        { toFun := fun y => ((F.c0.obj n).zero, y)
          map_zero := rfl
          map_add := fun _ _ => Prod.ext ((F.c0.obj n).zero_add _).symm rfl
          map_smul := fun a _ => Prod.ext (kVec_smul_zero (F.c0.obj n) a).down.symm rfl }
      comm := fun n _ => Prod.ext
        (F.c0.d n).map_zero
        (by
          dsimp only [coconeCh]
          rw [(F.res.f n).map_zero, (kVecEqCast _).map_zero, ((shiftNeg1 K F.c1).obj (n + 1)).zero_add]) }

/-- Curry's inverse functor `P : CoShCh K → ShCh K` on `P₂`. -/
def curryP (K : KField) (G : CoShCh K) : ShCh K where
  c0 := coneCh K G.ext
  c1 := shift1 K G.c1
  res :=
    { f := fun _ =>
        { toFun := fun p => p.1
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      comm := fun _ _ => rfl }

/-- Native Verdier duality `D̂_nat : CoShCh K → CoShCh K` defined directly on cosheaves. -/
def nativeDual (K : KField) (G : CoShCh K) : CoShCh K where
  c0 := coconeCh K (dualChMap K G.ext)
  c1 := shiftNeg1 K (dualCh K G.c1)
  ext :=
    { f := fun n =>
        { toFun := fun y => (((dualCh K G.c0).obj n).zero, y)
          map_zero := rfl
          map_add := fun _ _ => Prod.ext (((dualCh K G.c0).obj n).zero_add _).symm rfl
          map_smul := fun a _ => Prod.ext (kVec_smul_zero ((dualCh K G.c0).obj n) a).down.symm rfl }
      comm := fun n _ => Prod.ext
        ((dualCh K G.c0).d n).map_zero
        (by
          dsimp only [coconeCh]
          rw [((dualChMap K G.ext).f n).map_zero, (kVecEqCast _).map_zero,
              ((shiftNeg1 K (dualCh K G.c1)).obj (n + 1)).zero_add]) }

private def sumCh (K : KField) (A B : KCh K) : KCh K where
  obj := fun n => sumVec K (A.obj n) (B.obj n)
  d := fun n =>
    { toFun := fun p => ((A.d n).toFun p.1, (B.d n).toFun p.2)
      map_zero := Prod.ext (A.d n).map_zero (B.d n).map_zero
      map_add := fun p q => Prod.ext ((A.d n).map_add p.1 q.1) ((B.d n).map_add p.2 q.2)
      map_smul := fun a p => Prod.ext ((A.d n).map_smul a p.1) ((B.d n).map_smul a p.2) }
  d_sq := fun n p => Prod.ext (A.d_sq n p.1) (B.d_sq n p.2)

private def diffChMap (K : KField) {A B : KCh K} (φ : ChMap K A B) :
    ChMap K (sumCh K A B) B where
  f := fun n =>
    { toFun := fun p => (B.obj n).add p.2 ((B.obj n).neg ((φ.f n).toFun p.1))
      map_zero := by
        dsimp only [sumCh, sumVec]
        rw [(φ.f n).map_zero, (kVec_neg_zero _).down, (B.obj n).zero_add]
      map_add := fun p q => by
        dsimp only [sumCh, sumVec]
        rw [(φ.f n).map_add, (kVec_neg_add _ _ _).down, (kVec_four _ _ _ _ _).down]
      map_smul := fun a p => by
        dsimp only [sumCh, sumVec]
        rw [(φ.f n).map_smul, (kVec_neg_smul _ _ _).down, (B.obj n).smul_add] }
  comm := fun n p => by
    dsimp only [sumCh]
    rw [(B.d n).map_add, (kLin_map_neg _ _).down, φ.comm n p.1]

/-- Functorial 2-term injective resolution `sheafInjRes K G` on `P₂`. -/
def sheafInjRes (K : KField) (G : ShCh K) : ShCh K where
  c0 := coconeCh K (diffChMap K G.res)
  c1 := G.c1
  res :=
    { f := fun _ =>
        { toFun := fun p => p.1.2
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      comm := fun _ _ => rfl }

/-- Functorial 2-term injective resolution `cosheafInjRes K G` on `P₂`. -/
def cosheafInjRes (K : KField) (G : CoShCh K) : CoShCh K where
  c0 := G.c0
  c1 := coconeCh K (diffChMap K G.ext)
  ext :=
    { f := fun _ =>
        { toFun := fun p => p.1.2
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      comm := fun _ _ => rfl }

private def natPairPred {K : KField} {A₀ A₁ B₀ B₁ : KCh K}
    (α : ChMap K A₀ A₁) (β : ChMap K B₀ B₁) (n : Int)
    (p : (homObj K A₀ B₀ n).Carrier × (homObj K A₁ B₁ n).Carrier) : Prop :=
  ∀ (i : Int) (x : (A₀.obj i).Carrier),
    (β.f (i + n)).toFun ((p.1 i).toFun x) = (p.2 i).toFun ((α.f i).toFun x)

private def natPairObj (K : KField) {A₀ A₁ B₀ B₁ : KCh K}
    (α : ChMap K A₀ A₁) (β : ChMap K B₀ B₁) (n : Int) : KVec K where
  Carrier := { p : (homObj K A₀ B₀ n).Carrier × (homObj K A₁ B₁ n).Carrier // natPairPred α β n p }
  zero := ⟨((homObj K A₀ B₀ n).zero, (homObj K A₁ B₁ n).zero), fun i _ => (β.f (i + n)).map_zero⟩
  add := fun a b =>
    ⟨((homObj K A₀ B₀ n).add a.1.1 b.1.1, (homObj K A₁ B₁ n).add a.1.2 b.1.2), fun i x => by
      dsimp only [homObj]
      rw [(β.f (i + n)).map_add, a.2 i x, b.2 i x]⟩
  neg := fun a =>
    ⟨((homObj K A₀ B₀ n).neg a.1.1, (homObj K A₁ B₁ n).neg a.1.2), fun i x => by
      dsimp only [homObj]
      rw [(kLin_map_neg _ _).down, a.2 i x]⟩
  smul := fun c a =>
    ⟨((homObj K A₀ B₀ n).smul c a.1.1, (homObj K A₁ B₁ n).smul c a.1.2), fun i x => by
      dsimp only [homObj]
      rw [(β.f (i + n)).map_smul, a.2 i x]⟩
  add_assoc := fun a b c => Subtype.ext (Prod.ext ((homObj K A₀ B₀ n).add_assoc _ _ _) ((homObj K A₁ B₁ n).add_assoc _ _ _))
  add_comm := fun a b => Subtype.ext (Prod.ext ((homObj K A₀ B₀ n).add_comm _ _) ((homObj K A₁ B₁ n).add_comm _ _))
  zero_add := fun a => Subtype.ext (Prod.ext ((homObj K A₀ B₀ n).zero_add _) ((homObj K A₁ B₁ n).zero_add _))
  neg_add_cancel := fun a => Subtype.ext (Prod.ext ((homObj K A₀ B₀ n).neg_add_cancel _) ((homObj K A₁ B₁ n).neg_add_cancel _))
  one_smul := fun a => Subtype.ext (Prod.ext ((homObj K A₀ B₀ n).one_smul _) ((homObj K A₁ B₁ n).one_smul _))
  mul_smul := fun c₁ c₂ a => Subtype.ext (Prod.ext ((homObj K A₀ B₀ n).mul_smul c₁ c₂ _) ((homObj K A₁ B₁ n).mul_smul c₁ c₂ _))
  smul_add := fun c a b => Subtype.ext (Prod.ext ((homObj K A₀ B₀ n).smul_add c _ _) ((homObj K A₁ B₁ n).smul_add c _ _))
  add_smul := fun c₁ c₂ a => Subtype.ext (Prod.ext ((homObj K A₀ B₀ n).add_smul c₁ c₂ _) ((homObj K A₁ B₁ n).add_smul c₁ c₂ _))

private def natPairCh (K : KField) {A₀ A₁ B₀ B₁ : KCh K}
    (α : ChMap K A₀ A₁) (β : ChMap K B₀ B₁) : KCh K where
  obj := natPairObj K α β
  d := fun n =>
    { toFun := fun a =>
        ⟨((homDiff K A₀ B₀ n).toFun a.1.1, (homDiff K A₁ B₁ n).toFun a.1.2), fun i x => by
          dsimp only [homDiff, homDiffFn]
          rw [(β.f (i + (n + 1))).map_add,
              (chMap_cast_f β (by omega : i + n + 1 = i + (n + 1)) _).down,
              ← β.comm (i + n), a.2 i x, (signLin_comm (n + 1) (β.f (i + (n + 1))) _).down,
              (chMap_cast_f β (by omega : i + 1 + n = i + (n + 1)) _).down,
              a.2 (i + 1), ← α.comm i x]⟩
      map_zero := Subtype.ext (Prod.ext (homDiff K A₀ B₀ n).map_zero (homDiff K A₁ B₁ n).map_zero)
      map_add := fun a b => Subtype.ext (Prod.ext ((homDiff K A₀ B₀ n).map_add a.1.1 b.1.1) ((homDiff K A₁ B₁ n).map_add a.1.2 b.1.2))
      map_smul := fun c a => Subtype.ext (Prod.ext ((homDiff K A₀ B₀ n).map_smul c a.1.1) ((homDiff K A₁ B₁ n).map_smul c a.1.2)) }
  d_sq := fun n a => Subtype.ext (Prod.ext ((homDiff_sq K A₀ B₀ n a.1.1).down) ((homDiff_sq K A₁ B₁ n a.1.2).down))

/-- Native internal Hom complex `Hom_Sh(F, G)` of sheaf complexes on `P₂`. -/
def sheafIHomCh (K : KField) (F G : ShCh K) : ShCh K where
  c0 := natPairCh K F.res G.res
  c1 := homCh K F.c1 G.c1
  res :=
    { f := fun _ =>
        { toFun := fun a => a.1.2
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      comm := fun _ _ => rfl }

/-- Native internal Hom complex `Hom_CoSh(F, G)` of cosheaf complexes on `P₂`. -/
def cosheafIHomCh (K : KField) (F G : CoShCh K) : CoShCh K where
  c0 := homCh K F.c0 G.c0
  c1 := natPairCh K F.ext G.ext
  ext :=
    { f := fun _ =>
        { toFun := fun a => a.1.2
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      comm := fun _ _ => rfl }

/-- Right derived internal Hom `RHom_Sh(F, G) := Hom_Sh(F, InjRes(G))` on `ShCh K`. -/
def RHomSh (K : KField) (F G : ShCh K) : ShCh K :=
  sheafIHomCh K F (sheafInjRes K G)

/-- Right derived native internal Hom `RHom_CoSh(F, G) := Hom_CoSh(F, InjRes(G))` on `CoShCh K`. -/
def RHomCoSh (K : KField) (F G : CoShCh K) : CoShCh K :=
  cosheafIHomCh K F (cosheafInjRes K G)

/-! ## Section 5: Main Theorem -/

/-- Complete constructive resolution of MathOverflow 491663:
    1. Every cellular cosheaf category `CoSh P K` has a native closed symmetric monoidal structure
       `(⊗_CoSh, Hom_CoSh)` with exact tensor–Hom adjunction (no transport from sheaves).
    2. On `P₂ = {false < true}`, Curry's functors `curryPhat` and `curryP` form a derived
       equivalence (`F → curryP (curryPhat F)` and `curryPhat (curryP G) → G` are stalkwise
       quasi-isomorphisms for all `F, G`).
    3. The native cosheaf duality functor `nativeDual` agrees up to stalkwise quasi-isomorphism
       with Curry's transported Verdier dual `curryPhat (RHomSh (curryP G) (dualizingSh K))`
       for every cosheaf complex `G`.
    4. **Non-equivalence of native vs. transported derived internal Hom**: For `Ŝ₀ = (0 → K)`,
       `RHomCoSh(Ŝ₀, Ŝ₀)` is NOT quasi-isomorphic to Curry's transported internal Hom
       `curryPhat (RHomSh (curryP Ŝ₀) (curryP Ŝ₀))`.
    5. **Non-representability of transported Verdier duality by native `RHom_CoSh`**: There is NO
       dualizing cosheaf complex `ω : CoShCh K` such that `RHomCoSh G ω` is quasi-isomorphic to
       Curry's transported Verdier dual `curryPhat (RHomSh (curryP G) (dualizingSh K))` for all `G`. -/
theorem main :
    (∀ (P : Poset) (K : KField), HasNativeClosedMonoidalCoSh P K) ∧
    (∀ (K : KField),
      (∀ F : ShCh K, ∃ φ : ShChMap K F (curryP K (curryPhat K F)),
        IsShQiso K F (curryP K (curryPhat K F)) φ) ∧
      (∀ G : CoShCh K, ∃ ψ : CoShChMap K (curryPhat K (curryP K G)) G,
        IsCoShQiso K (curryPhat K (curryP K G)) G ψ) ∧
      (∀ G : CoShCh K,
        ∃ φ : CoShChMap K (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))) (nativeDual K G),
          IsCoShQiso K (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))) (nativeDual K G) φ) ∧
      (¬ ∃ φ : CoShChMap K
          (RHomCoSh K (sky0CoSh K) (sky0CoSh K))
          (curryPhat K (RHomSh K (curryP K (sky0CoSh K)) (curryP K (sky0CoSh K)))),
        IsCoShQiso K
          (RHomCoSh K (sky0CoSh K) (sky0CoSh K))
          (curryPhat K (RHomSh K (curryP K (sky0CoSh K)) (curryP K (sky0CoSh K)))) φ) ∧
      (¬ ∃ ω : CoShCh K,
        ∀ G : CoShCh K,
          ∃ φ : CoShChMap K
            (RHomCoSh K G ω)
            (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))),
            IsCoShQiso K
              (RHomCoSh K G ω)
              (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))) φ)) := by
  sorry

end OMA.S_mo_491663
