import Mathlib.Init

/-!
# Formalization of `mo-419793`: Flat descent and cohomology of quasicoherent sheaves

This statement formalizes from first principles the mathematical relationship between
faithfully flat (fpqc) descent via the Amitsur complex and the vanishing of Čech cohomology
of quasicoherent sheaves on affine schemes:

1. **Split Amitsur Acyclicity**:
   For any commutative ring homomorphism `φ : A → B` admitting an `A`-linear section `s : B → A`
   and any `A`-module `M`, the augmented Amitsur complex
   `0 → M → M ⊗_A B → M ⊗_A B ⊗_A B → ...`
   is contractible (admits an explicit contracting homotopy) and hence exact in all degrees.

2. **Faithfully Flat Descent (Amitsur Exactness & Descent of Morphisms)**:
   For any faithfully flat `A`-algebra `B` and any `A`-module `M`, the augmented Amitsur complex
   `0 → M → M ⊗_A B → M ⊗_A B^{⊗ 2} → ...` is exact in all degrees. Moreover, morphisms of
   `A`-modules satisfy fpqc descent: any `B`-linear map `g : M ⊗_A B → N ⊗_A B` compatible with
   the two coface maps into `N ⊗_A B ⊗_A B` descends uniquely to an `A`-linear map `f : M → N`.

3. **Zariski Čech Complex as a Faithfully Flat Amitsur Complex (Formal Consequence)**:
   Given any finite principal open covering `Spec A = ⋃_{i < k} D(f_i)` (i.e., `∑ a_i f_i = 1`):
   - The product of localizations `B = ∏_{i < k} A_{f_i}` is a faithfully flat `A`-algebra.
   - For every `A`-module `M`, the augmented Amitsur complex `C^•(B/A, M)` is naturally
     isomorphic as a cochain complex to the augmented Čech complex `Č^•({D(f_i)}, M~)`.
   - As a direct formal consequence, the Čech cohomology of `M~` satisfies
     `ČH^0({D(f_i)}, M~) ≅ M` (sheaf gluing) and `ČH^n({D(f_i)}, M~) = 0` for all `n ≥ 1`.

4. **Necessity of Faithfulness (Non-Triviality Witness)**:
   For `A = ℤ` and the non-covering localization `B = ℤ[1/2]`, `ℤ → ℤ[1/2]` is flat but not
   faithfully flat, and for the nontrivial module `M = ℤ/2ℤ` the augmentation `M → M ⊗_ℤ ℤ[1/2]`
   fails to be injective.
-/

namespace OMA.S_mo_419793

/-! ## Section 1: Abelian Groups, Commutative Rings, Modules, and Algebras -/

abbrev quotLift2 {α β γ : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b)
    (qa : Quot r) (qb : Quot s) : γ :=
  Quot.lift (fun a => Quot.lift (f a) (hr a) qb)
    (fun a₁ a₂ h => @Quot.ind β s
      (fun q => Quot.lift (f a₁) (hr a₁) q = Quot.lift (f a₂) (hr a₂) q)
      (fun b => hl a₁ a₂ b h) qb) qa

structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_neg : ∀ a, toFun (A.neg a) = B.neg (toFun a)

def abFinSum (G : AbGroup) : ∀ k : Nat, (Fin k → G.Carrier) → G.Carrier
  | 0, _ => G.zero
  | k + 1, f => G.add (abFinSum G k (fun i => f i.castSucc)) (f (Fin.last k))

def applySign (G : AbGroup) (i : Nat) (x : G.Carrier) : G.Carrier :=
  if i % 2 == 0 then x else G.neg x

structure CommRing extends AbGroup where
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

def ringPow (A : CommRing) (f : A.Carrier) : Nat → A.Carrier
  | 0 => A.one
  | n + 1 => A.mul (ringPow A f n) f

structure Mod (A : CommRing) extends AbGroup where
  act : A.Carrier → Carrier → Carrier
  act_add : ∀ a x y, act a (add x y) = add (act a x) (act a y)
  add_act : ∀ a b x, act (A.add a b) x = add (act a x) (act b x)
  mul_act : ∀ a b x, act (A.mul a b) x = act a (act b x)
  one_act : ∀ x, act A.one x = x

structure ModHom {A : CommRing} (M N : Mod A) extends AbHom M.toAbGroup N.toAbGroup where
  map_act : ∀ a x, toFun (M.act a x) = N.act a (toFun x)

def ModHom.id {A : CommRing} (M : Mod A) : ModHom M M where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

def IsZeroMod {A : CommRing} (M : Mod A) : Prop :=
  ∀ x : M.Carrier, x = M.zero

def IsModExactAt {A : CommRing} {L M N : Mod A}
    (f : ModHom L M) (g : ModHom M N) : Prop :=
  ∀ m : M.Carrier, g.toFun m = N.zero ↔ ∃ l : L.Carrier, f.toFun l = m

def IsModIso {A : CommRing} {M N : Mod A} (f : ModHom M N) : Prop :=
  ∃ g : ModHom N M,
    (∀ x, g.toFun (f.toFun x) = x) ∧
    (∀ y, f.toFun (g.toFun y) = y)

structure Alg (A : CommRing) extends CommRing where
  algMap : A.Carrier → Carrier
  algMap_zero : algMap A.zero = zero
  algMap_one : algMap A.one = one
  algMap_add : ∀ a₁ a₂, algMap (A.add a₁ a₂) = add (algMap a₁) (algMap a₂)
  algMap_neg : ∀ a, algMap (A.neg a) = neg (algMap a)
  algMap_mul : ∀ a₁ a₂, algMap (A.mul a₁ a₂) = mul (algMap a₁) (algMap a₂)

abbrev Alg.toMod {A : CommRing} (B : Alg A) : Mod A where
  toAbGroup := B.toAbGroup
  act := fun a b => B.mul (B.algMap a) b
  act_add := fun a x y => B.left_distrib (B.algMap a) x y
  add_act := fun a₁ a₂ x => by rw [B.algMap_add, B.right_distrib]
  mul_act := fun a₁ a₂ x => by rw [B.algMap_mul, B.mul_assoc]
  one_act := fun x => by rw [B.algMap_one, B.one_mul]

/-! ## Section 2: Free Abelian Groups, Quotients, and Relative Tensor Product `M ⊗_A N` -/

inductive FreeTerm (α : Type) : Type where
  | zero : FreeTerm α
  | of : α → FreeTerm α
  | add : FreeTerm α → FreeTerm α → FreeTerm α
  | neg : FreeTerm α → FreeTerm α

inductive FreeRel (α : Type) : FreeTerm α → FreeTerm α → Prop where
  | refl (x) : FreeRel α x x
  | symm {x y} : FreeRel α x y → FreeRel α y x
  | trans {x y z} : FreeRel α x y → FreeRel α y z → FreeRel α x z
  | add_congr {x₁ x₂ y₁ y₂} : FreeRel α x₁ x₂ → FreeRel α y₁ y₂ →
      FreeRel α (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr {x y} : FreeRel α x y → FreeRel α (.neg x) (.neg y)
  | add_assoc (x y z) : FreeRel α (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : FreeRel α (.add .zero x) x
  | add_zero (x) : FreeRel α (.add x .zero) x
  | add_left_neg (x) : FreeRel α (.add (.neg x) x) .zero
  | add_comm (x y) : FreeRel α (.add x y) (.add y x)

abbrev FreeAb (α : Type) : AbGroup where
  Carrier := Quot (FreeRel α)
  zero := Quot.mk _ .zero
  add := quotLift2 (fun x y => Quot.mk _ (.add x y))
    (fun _ _ _ h => Quot.sound (.add_congr (.refl _) h))
    (fun _ _ _ h => Quot.sound (.add_congr h (.refl _)))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x))
    (fun _ _ h => Quot.sound (.neg_congr h))
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact Quot.sound (.add_assoc x y z)
  zero_add := Quot.ind (fun x => Quot.sound (.zero_add x))
  add_zero := Quot.ind (fun x => Quot.sound (.add_zero x))
  add_left_neg := Quot.ind (fun x => Quot.sound (.add_left_neg x))
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Quot.sound (.add_comm x y)

abbrev freeAbOf {α : Type} (a : α) : (FreeAb α).Carrier :=
  Quot.mk _ (.of a)

def freeTermEval {α : Type} {B : AbGroup} (f : α → B.Carrier) : FreeTerm α → B.Carrier
  | .zero => B.zero
  | .of a => f a
  | .add x y => B.add (freeTermEval f x) (freeTermEval f y)
  | .neg x => B.neg (freeTermEval f x)

abbrev freeAbLift {α : Type} {B : AbGroup} (f : α → B.Carrier) : AbHom (FreeAb α) B where
  toFun := Quot.lift (freeTermEval f) (by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => dsimp only [freeTermEval]; rw [ih1, ih2]
    | neg_congr _ ih => exact congrArg B.neg ih
    | add_assoc _ _ _ => exact B.add_assoc _ _ _
    | zero_add _ => exact B.zero_add _
    | add_zero _ => exact B.add_zero _
    | add_left_neg _ => exact B.add_left_neg _
    | add_comm _ _ => exact B.add_comm _ _)
  map_zero := rfl
  map_add := fun a b => by
    induction a using Quot.ind with | _ _ =>
    induction b using Quot.ind with | _ _ => rfl
  map_neg := fun a => by
    induction a using Quot.ind with | _ _ => rfl

inductive AbCong (G : AbGroup) (r : G.Carrier → G.Carrier → Prop) :
    G.Carrier → G.Carrier → Prop where
  | rel {x y} : r x y → AbCong G r x y
  | refl (x) : AbCong G r x x
  | symm {x y} : AbCong G r x y → AbCong G r y x
  | trans {x y z} : AbCong G r x y → AbCong G r y z → AbCong G r x z
  | add_congr {x₁ x₂ y₁ y₂} : AbCong G r x₁ x₂ → AbCong G r y₁ y₂ →
      AbCong G r (G.add x₁ y₁) (G.add x₂ y₂)
  | neg_congr {x y} : AbCong G r x y → AbCong G r (G.neg x) (G.neg y)

abbrev AbQuot (G : AbGroup) (r : G.Carrier → G.Carrier → Prop) : AbGroup where
  Carrier := Quot (AbCong G r)
  zero := Quot.mk _ G.zero
  add := quotLift2 (fun x y => Quot.mk _ (G.add x y))
    (fun _ _ _ h => Quot.sound (.add_congr (.refl _) h))
    (fun _ _ _ h => Quot.sound (.add_congr h (.refl _)))
  neg := Quot.lift (fun x => Quot.mk _ (G.neg x))
    (fun _ _ h => Quot.sound (.neg_congr h))
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk _) (G.add_assoc x y z)
  zero_add := Quot.ind (fun x => congrArg (Quot.mk _) (G.zero_add x))
  add_zero := Quot.ind (fun x => congrArg (Quot.mk _) (G.add_zero x))
  add_left_neg := Quot.ind (fun x => congrArg (Quot.mk _) (G.add_left_neg x))
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) (G.add_comm x y)

abbrev abQuotLift {G H : AbGroup} {r : G.Carrier → G.Carrier → Prop}
    (f : AbHom G H) (hr : ∀ x y, r x y → f.toFun x = f.toFun y) :
    AbHom (AbQuot G r) H where
  toFun := Quot.lift f.toFun (by
    intro x y h
    induction h with
    | rel hxy => exact hr _ _ hxy
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => rw [f.map_add, f.map_add, ih1, ih2]
    | neg_congr _ ih => rw [f.map_neg, f.map_neg, ih])
  map_zero := f.map_zero
  map_add := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact f.map_add x y
  map_neg := fun a => by
    induction a using Quot.ind with | _ x =>
    exact f.map_neg x

inductive TensorRel (A : CommRing) (M N : Mod A) :
    (FreeAb (M.Carrier × N.Carrier)).Carrier →
    (FreeAb (M.Carrier × N.Carrier)).Carrier → Prop where
  | add_left (m₁ m₂ : M.Carrier) (n : N.Carrier) :
      TensorRel A M N (freeAbOf (M.add m₁ m₂, n))
        ((FreeAb _).add (freeAbOf (m₁, n)) (freeAbOf (m₂, n)))
  | add_right (m : M.Carrier) (n₁ n₂ : N.Carrier) :
      TensorRel A M N (freeAbOf (m, N.add n₁ n₂))
        ((FreeAb _).add (freeAbOf (m, n₁)) (freeAbOf (m, n₂)))
  | act_mid (a : A.Carrier) (m : M.Carrier) (n : N.Carrier) :
      TensorRel A M N (freeAbOf (M.act a m, n)) (freeAbOf (m, N.act a n))

abbrev TensorAb (A : CommRing) (M N : Mod A) : AbGroup :=
  AbQuot (FreeAb (M.Carrier × N.Carrier)) (TensorRel A M N)

abbrev tensorPure {A : CommRing} {M N : Mod A} (m : M.Carrier) (n : N.Carrier) :
    (TensorAb A M N).Carrier :=
  Quot.mk _ (freeAbOf (m, n))

abbrev tensorLift {A : CommRing} {M N : Mod A} {H : AbGroup}
    (f : M.Carrier → N.Carrier → H.Carrier)
    (hl : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = H.add (f m₁ n) (f m₂ n))
    (hr : ∀ m n₁ n₂, f m (N.add n₁ n₂) = H.add (f m n₁) (f m n₂))
    (ha : ∀ a m n, f (M.act a m) n = f m (N.act a n)) :
    AbHom (TensorAb A M N) H :=
  abQuotLift (freeAbLift (fun p => f p.1 p.2)) (by
    intro x y h
    cases h with
    | add_left m₁ m₂ n => exact hl m₁ m₂ n
    | add_right m n₁ n₂ => exact hr m n₁ n₂
    | act_mid a m n => exact ha a m n)

def tensor_eq_of_pure {A : CommRing} {M N : Mod A} {H : AbGroup}
    (f g : AbHom (TensorAb A M N) H)
    (h : ∀ m n, f.toFun (tensorPure m n) = g.toFun (tensorPure m n)) :
    PLift (∀ x, f.toFun x = g.toFun x) :=
  ⟨fun x => by
    induction x using Quot.ind with | _ a =>
    induction a using Quot.ind with | _ t =>
    induction t with
    | zero => exact f.map_zero.trans g.map_zero.symm
    | of p => exact h p.1 p.2
    | add s₁ s₂ ih1 ih2 =>
      change f.toFun ((TensorAb A M N).add (Quot.mk _ (Quot.mk _ s₁)) (Quot.mk _ (Quot.mk _ s₂))) =
             g.toFun ((TensorAb A M N).add (Quot.mk _ (Quot.mk _ s₁)) (Quot.mk _ (Quot.mk _ s₂)))
      rw [f.map_add, g.map_add, ih1, ih2]
    | neg s ih =>
      change f.toFun ((TensorAb A M N).neg (Quot.mk _ (Quot.mk _ s))) =
             g.toFun ((TensorAb A M N).neg (Quot.mk _ (Quot.mk _ s)))
      rw [f.map_neg, g.map_neg, ih]⟩

abbrev tensorActHom {A : CommRing} (M N : Mod A) (a : A.Carrier) :
    AbHom (TensorAb A M N) (TensorAb A M N) :=
  tensorLift (fun m n => tensorPure (M.act a m) n)
    (fun m₁ m₂ n => by rw [M.act_add]; exact Quot.sound (.rel (.add_left _ _ _)))
    (fun m n₁ n₂ => Quot.sound (.rel (.add_right _ _ _)))
    (fun b m n => by
      rw [← M.mul_act, A.mul_comm, M.mul_act]
      exact Quot.sound (.rel (.act_mid b (M.act a m) n)))

def ModTensor (A : CommRing) (M N : Mod A) : Mod A where
  toAbGroup := TensorAb A M N
  act := fun a x => (tensorActHom M N a).toFun x
  act_add := fun a x y => (tensorActHom M N a).map_add x y
  add_act := fun a₁ a₂ x =>
    (tensor_eq_of_pure (tensorActHom M N (A.add a₁ a₂))
      { toFun := fun z => (TensorAb A M N).add ((tensorActHom M N a₁).toFun z)
            ((tensorActHom M N a₂).toFun z)
        map_zero := by rw [(tensorActHom M N a₁).map_zero, (tensorActHom M N a₂).map_zero,
            (TensorAb A M N).zero_add]
        map_add := fun u v => by
          let T := TensorAb A M N
          rw [(tensorActHom M N a₁).map_add, (tensorActHom M N a₂).map_add,
              T.add_assoc, ← T.add_assoc ((tensorActHom M N a₁).toFun v),
              T.add_comm ((tensorActHom M N a₁).toFun v),
              T.add_assoc ((tensorActHom M N a₂).toFun u), ← T.add_assoc]
        map_neg := fun u => by
          let T := TensorAb A M N
          rw [(tensorActHom M N a₁).map_neg, (tensorActHom M N a₂).map_neg]
          have h : ∀ x y : T.Carrier, T.add (T.neg x) (T.neg y) = T.neg (T.add x y) := fun x y => by
            have hsum : T.add (T.add (T.neg x) (T.neg y)) (T.add x y) = T.zero := by
              rw [T.add_assoc, ← T.add_assoc (T.neg y), T.add_comm (T.neg y) x,
                  T.add_assoc x, T.add_left_neg, T.add_zero, T.add_left_neg]
            have h2 := congrArg (fun q => T.add q (T.neg (T.add x y))) hsum
            rw [T.add_assoc, T.add_comm (T.add x y), T.add_left_neg, T.add_zero, T.zero_add] at h2
            exact h2
          exact h _ _ }
      (fun m n => by
        change @tensorPure A M N (M.act (A.add a₁ a₂) m) n =
          (TensorAb A M N).add (@tensorPure A M N (M.act a₁ m) n) (@tensorPure A M N (M.act a₂ m) n)
        rw [M.add_act]; exact Quot.sound (.rel (.add_left _ _ _)))).down x
  mul_act := fun a₁ a₂ x =>
    (tensor_eq_of_pure (tensorActHom M N (A.mul a₁ a₂))
      { toFun := fun z => (tensorActHom M N a₁).toFun ((tensorActHom M N a₂).toFun z)
        map_zero := by rw [(tensorActHom M N a₂).map_zero, (tensorActHom M N a₁).map_zero]
        map_add := fun u v => by rw [(tensorActHom M N a₂).map_add, (tensorActHom M N a₁).map_add]
        map_neg := fun u => by rw [(tensorActHom M N a₂).map_neg, (tensorActHom M N a₁).map_neg] }
      (fun m n => by
        change @tensorPure A M N (M.act (A.mul a₁ a₂) m) n =
          @tensorPure A M N (M.act a₁ (M.act a₂ m)) n
        rw [M.mul_act])).down x
  one_act := fun x =>
    (tensor_eq_of_pure (tensorActHom M N A.one)
      { toFun := fun z => z, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      (fun m n => by
        change @tensorPure A M N (M.act A.one m) n = @tensorPure A M N m n
        rw [M.one_act])).down x

def modTensorMap {A : CommRing} {M₁ M₂ N₁ N₂ : Mod A}
    (f : ModHom M₁ M₂) (g : ModHom N₁ N₂) :
    ModHom (ModTensor A M₁ N₁) (ModTensor A M₂ N₂) where
  toAbHom := tensorLift (fun m n => tensorPure (f.toFun m) (g.toFun n))
    (fun m₁ m₂ n => by rw [f.map_add]; exact Quot.sound (.rel (.add_left _ _ _)))
    (fun m n₁ n₂ => by rw [g.map_add]; exact Quot.sound (.rel (.add_right _ _ _)))
    (fun a m n => by rw [f.map_act, g.map_act]; exact Quot.sound (.rel (.act_mid a _ _)))
  map_act := fun a x =>
    (tensor_eq_of_pure
      { toFun := fun z => (tensorLift (fun m n => @tensorPure A M₂ N₂ (f.toFun m) (g.toFun n))
            (fun m₁ m₂ n => by rw [f.map_add]; exact Quot.sound (.rel (.add_left _ _ _)))
            (fun m n₁ n₂ => by rw [g.map_add]; exact Quot.sound (.rel (.add_right _ _ _)))
            (fun r m n => by rw [f.map_act, g.map_act]; exact Quot.sound (.rel (.act_mid r _ _)))).toFun
          ((tensorActHom M₁ N₁ a).toFun z)
        map_zero := by rw [(tensorActHom M₁ N₁ a).map_zero, AbHom.map_zero]
        map_add := fun u v => by rw [(tensorActHom M₁ N₁ a).map_add, AbHom.map_add]
        map_neg := fun u => by rw [(tensorActHom M₁ N₁ a).map_neg, AbHom.map_neg] }
      { toFun := fun z => (tensorActHom M₂ N₂ a).toFun
          ((tensorLift (fun m n => @tensorPure A M₂ N₂ (f.toFun m) (g.toFun n))
            (fun m₁ m₂ n => by rw [f.map_add]; exact Quot.sound (.rel (.add_left _ _ _)))
            (fun m n₁ n₂ => by rw [g.map_add]; exact Quot.sound (.rel (.add_right _ _ _)))
            (fun r m n => by rw [f.map_act, g.map_act]; exact Quot.sound (.rel (.act_mid r _ _)))).toFun z)
        map_zero := by rw [AbHom.map_zero, (tensorActHom M₂ N₂ a).map_zero]
        map_add := fun u v => by rw [AbHom.map_add, (tensorActHom M₂ N₂ a).map_add]
        map_neg := fun u => by rw [AbHom.map_neg, (tensorActHom M₂ N₂ a).map_neg] }
      (fun m n => by
        change @tensorPure A M₂ N₂ (f.toFun (M₁.act a m)) (g.toFun n) =
          @tensorPure A M₂ N₂ (M₂.act a (f.toFun m)) (g.toFun n)
        rw [f.map_act])).down x

/-! ## Section 3: Flatness, Faithfully Flat Algebras, and the Amitsur Complex -/

def IsFlat {A : CommRing} (B : Alg A) : Prop :=
  ∀ {L M N : Mod A} (f : ModHom L M) (g : ModHom M N),
    IsModExactAt f g →
    IsModExactAt (modTensorMap f (ModHom.id B.toMod)) (modTensorMap g (ModHom.id B.toMod))

def IsFaithfullyFlat {A : CommRing} (B : Alg A) : Prop :=
  IsFlat B ∧ ∀ (M : Mod A), IsZeroMod (ModTensor A M B.toMod) → IsZeroMod M

def HasAlgSection {A : CommRing} (B : Alg A) : Prop :=
  ∃ s : B.Carrier → A.Carrier,
    s B.one = A.one ∧
    (∀ b₁ b₂, s (B.add b₁ b₂) = A.add (s b₁) (s b₂)) ∧
    (∀ a b, s (B.mul (B.algMap a) b) = A.mul a (s b))

def amitsurObj {A : CommRing} (B : Alg A) (M : Mod A) : Nat → Mod A
  | 0 => M
  | n + 1 => ModTensor A (amitsurObj B M n) B.toMod

def insertOneRight {A : CommRing} (B : Alg A) (N : Mod A) :
    ModHom N (ModTensor A N B.toMod) where
  toFun := fun x => @tensorPure A N B.toMod x B.one
  map_zero := by
    let T := TensorAb A N B.toMod
    have h1 : @tensorPure A N B.toMod N.zero B.one =
        T.add (@tensorPure A N B.toMod N.zero B.one) (@tensorPure A N B.toMod N.zero B.one) := by
      have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A N B.toMod N.zero N.zero B.one))
      rw [N.zero_add] at hr; exact hr
    have h2 := congrArg (T.add (T.neg (@tensorPure A N B.toMod N.zero B.one))) h1
    rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
    exact h2.symm
  map_add := fun x y => Quot.sound (AbCong.rel (@TensorRel.add_left A N B.toMod x y B.one))
  map_neg := fun x => by
    let T := TensorAb A N B.toMod
    have h0 : @tensorPure A N B.toMod N.zero B.one = T.zero := by
      have h1 : @tensorPure A N B.toMod N.zero B.one =
          T.add (@tensorPure A N B.toMod N.zero B.one) (@tensorPure A N B.toMod N.zero B.one) := by
        have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A N B.toMod N.zero N.zero B.one))
        rw [N.zero_add] at hr; exact hr
      have h2 := congrArg (T.add (T.neg (@tensorPure A N B.toMod N.zero B.one))) h1
      rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
      exact h2.symm
    have hsum : T.add (@tensorPure A N B.toMod (N.neg x) B.one) (@tensorPure A N B.toMod x B.one) = T.zero := by
      have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A N B.toMod (N.neg x) x B.one))
      rw [N.add_left_neg] at hr
      exact hr.symm.trans h0
    have h2 := congrArg (fun q => T.add q (T.neg (@tensorPure A N B.toMod x B.one))) hsum
    rw [T.add_assoc, T.add_comm (@tensorPure A N B.toMod x B.one), T.add_left_neg, T.add_zero, T.zero_add] at h2
    exact h2
  map_act := fun _ _ => rfl

def amitsurCoface {A : CommRing} (B : Alg A) (M : Mod A) :
    ∀ n : Nat, Fin (n + 1) → ModHom (amitsurObj B M n) (amitsurObj B M (n + 1))
  | 0, _ => insertOneRight B M
  | n + 1, i =>
    if h : i.val < n + 1 then
      modTensorMap (amitsurCoface B M n ⟨i.val, h⟩) (ModHom.id B.toMod)
    else
      insertOneRight B (amitsurObj B M (n + 1))

def amitsurDiff {A : CommRing} (B : Alg A) (M : Mod A) (n : Nat) :
    ModHom (amitsurObj B M n) (amitsurObj B M (n + 1)) where
  toFun := fun x =>
    abFinSum (amitsurObj B M (n + 1)).toAbGroup (n + 1)
      (fun i => applySign (amitsurObj B M (n + 1)).toAbGroup i.val ((amitsurCoface B M n i).toFun x))
  map_zero := by
    let G := (amitsurObj B M (n + 1)).toAbGroup
    have hsign0 : ∀ r : Nat, applySign G r G.zero = G.zero := fun r => by
      dsimp only [applySign]; cases r % 2 == 0 with
      | true => rfl
      | false =>
        have h1 := G.zero_add (G.neg G.zero)
        have h2 : G.add G.zero (G.neg G.zero) = G.zero := by rw [G.add_comm]; exact G.add_left_neg _
        exact h1.symm.trans h2
    have hsum0 : ∀ (k : Nat) (f : Fin k → G.Carrier), (∀ i, f i = G.zero) → abFinSum G k f = G.zero := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f hf
        change G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)) = G.zero
        rw [ih _ (fun i => hf i.castSucc), hf (Fin.last m), G.zero_add]
    exact hsum0 (n + 1) _ (fun i => by rw [(amitsurCoface B M n i).map_zero, hsign0])
  map_add := fun x y => by
    let G := (amitsurObj B M (n + 1)).toAbGroup
    have hsign_add : ∀ (r : Nat) (u v : G.Carrier),
        applySign G r (G.add u v) = G.add (applySign G r u) (applySign G r v) := fun r u v => by
      dsimp only [applySign]; cases r % 2 == 0 with
      | true => rfl
      | false =>
        have hsum : G.add (G.add (G.neg u) (G.neg v)) (G.add u v) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg v), G.add_comm (G.neg v) u,
              G.add_assoc u, G.add_left_neg, G.add_zero, G.add_left_neg]
        have h2 := congrArg (fun q => G.add q (G.neg (G.add u v))) hsum
        rw [G.add_assoc, G.add_comm (G.add u v), G.add_left_neg, G.add_zero, G.zero_add] at h2
        exact h2.symm
    have hsum_add : ∀ (k : Nat) (f g : Fin k → G.Carrier),
        abFinSum G k (fun i => G.add (f i) (g i)) = G.add (abFinSum G k f) (abFinSum G k g) := by
      intro k
      induction k with
      | zero => intro _ _; exact (G.zero_add G.zero).symm
      | succ m ih =>
        intro f g
        change G.add (abFinSum G m (fun i => G.add (f i.castSucc) (g i.castSucc))) (G.add (f (Fin.last m)) (g (Fin.last m))) =
          G.add (G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)))
                (G.add (abFinSum G m (fun i => g i.castSucc)) (g (Fin.last m)))
        rw [ih]
        rw [G.add_assoc, ← G.add_assoc (abFinSum G m (fun i => g i.castSucc)),
            G.add_comm (abFinSum G m (fun i => g i.castSucc)) (f (Fin.last m)),
            G.add_assoc (f (Fin.last m)), ← G.add_assoc]
    have hfun : (fun i : Fin (n + 1) => applySign G i.val ((amitsurCoface B M n i).toFun ((amitsurObj B M n).add x y))) =
        (fun i : Fin (n + 1) => G.add (applySign G i.val ((amitsurCoface B M n i).toFun x))
          (applySign G i.val ((amitsurCoface B M n i).toFun y))) := by
      funext i; rw [(amitsurCoface B M n i).map_add, hsign_add]
    rw [hfun, hsum_add]
  map_neg := fun x => by
    let G := (amitsurObj B M (n + 1)).toAbGroup
    have hsign_neg : ∀ (r : Nat) (u : G.Carrier), applySign G r (G.neg u) = G.neg (applySign G r u) := fun r u => by
      dsimp only [applySign]; cases r % 2 == 0 <;> rfl
    have hneg_add : ∀ u v : G.Carrier, G.add (G.neg u) (G.neg v) = G.neg (G.add u v) := fun u v => by
      have hsum : G.add (G.add (G.neg u) (G.neg v)) (G.add u v) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc (G.neg v), G.add_comm (G.neg v) u,
            G.add_assoc u, G.add_left_neg, G.add_zero, G.add_left_neg]
      have h2 := congrArg (fun q => G.add q (G.neg (G.add u v))) hsum
      rw [G.add_assoc, G.add_comm (G.add u v), G.add_left_neg, G.add_zero, G.zero_add] at h2
      exact h2
    have hneg0 : G.neg G.zero = G.zero := by
      have h1 := G.zero_add (G.neg G.zero)
      have h2 : G.add G.zero (G.neg G.zero) = G.zero := by rw [G.add_comm]; exact G.add_left_neg _
      exact h1.symm.trans h2
    have hsum_neg : ∀ (k : Nat) (f : Fin k → G.Carrier),
        abFinSum G k (fun i => G.neg (f i)) = G.neg (abFinSum G k f) := by
      intro k
      induction k with
      | zero => intro _; exact hneg0.symm
      | succ m ih =>
        intro f
        change G.add (abFinSum G m (fun i => G.neg (f i.castSucc))) (G.neg (f (Fin.last m))) =
          G.neg (G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)))
        rw [ih, hneg_add]
    have hfun : (fun i : Fin (n + 1) => applySign G i.val ((amitsurCoface B M n i).toFun ((amitsurObj B M n).neg x))) =
        (fun i : Fin (n + 1) => G.neg (applySign G i.val ((amitsurCoface B M n i).toFun x))) := by
      funext i; rw [(amitsurCoface B M n i).map_neg, hsign_neg]
    rw [hfun, hsum_neg]
  map_act := fun a x => by
    let N := amitsurObj B M (n + 1)
    have hact0 : N.act a N.zero = N.zero := by
      have h0 : N.act a N.zero = N.add (N.act a N.zero) (N.act a N.zero) := by
        conv => lhs; rw [← N.zero_add N.zero]
        exact N.act_add a N.zero N.zero
      have h1 := congrArg (N.add (N.neg (N.act a N.zero))) h0
      rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h1
      exact h1.symm
    have hact_neg : ∀ u : N.Carrier, N.act a (N.neg u) = N.neg (N.act a u) := fun u => by
      have h0 : N.add (N.act a (N.neg u)) (N.act a u) = N.zero := by
        rw [← N.act_add, N.add_left_neg, hact0]
      have h1 := congrArg (fun q => N.add q (N.neg (N.act a u))) h0
      rw [N.add_assoc, N.add_comm (N.act a u), N.add_left_neg, N.add_zero, N.zero_add] at h1
      exact h1
    have hsign_act : ∀ (r : Nat) (u : N.Carrier),
        applySign N.toAbGroup r (N.act a u) = N.act a (applySign N.toAbGroup r u) := fun r u => by
      dsimp only [applySign]; cases r % 2 == 0 with
      | true => rfl
      | false => exact (hact_neg u).symm
    have hsum_act : ∀ (k : Nat) (f : Fin k → N.Carrier),
        abFinSum N.toAbGroup k (fun i => N.act a (f i)) = N.act a (abFinSum N.toAbGroup k f) := by
      intro k
      induction k with
      | zero => intro _; exact hact0.symm
      | succ m ih =>
        intro f
        change N.add (abFinSum N.toAbGroup m (fun i => N.act a (f i.castSucc))) (N.act a (f (Fin.last m))) =
          N.act a (N.add (abFinSum N.toAbGroup m (fun i => f i.castSucc)) (f (Fin.last m)))
        rw [ih, N.act_add]
    have hfun : (fun i : Fin (n + 1) => applySign N.toAbGroup i.val ((amitsurCoface B M n i).toFun ((amitsurObj B M n).act a x))) =
        (fun i : Fin (n + 1) => N.act a (applySign N.toAbGroup i.val ((amitsurCoface B M n i).toFun x))) := by
      funext i; rw [(amitsurCoface B M n i).map_act, hsign_act]
    rw [hfun, hsum_act]

def IsBLinear {A : CommRing} {B : Alg A} {M N : Mod A}
    (g : ModHom (ModTensor A M B.toMod) (ModTensor A N B.toMod)) : Prop :=
  ∀ (b : B.Carrier) (m : M.Carrier) (b' : B.Carrier),
    g.toFun (@tensorPure A M B.toMod m (B.mul b b')) =
      (@tensorLift A N B.toMod (TensorAb A N B.toMod) (fun n b'' => @tensorPure A N B.toMod n (B.mul b b''))
        (fun n₁ n₂ b'' => Quot.sound (AbCong.rel (@TensorRel.add_left A N B.toMod n₁ n₂ (B.mul b b''))))
        (fun n b₁ b₂ => by
          change @tensorPure A N B.toMod n (B.mul b (B.add b₁ b₂)) = _
          rw [B.left_distrib]
          exact Quot.sound (AbCong.rel (@TensorRel.add_right A N B.toMod n (B.mul b b₁) (B.mul b b₂))))
        (fun a n b'' => by
          change @tensorPure A N B.toMod (N.act a n) (B.mul b b'') =
            @tensorPure A N B.toMod n (B.mul b (B.mul (B.algMap a) b''))
          rw [← B.mul_assoc, B.mul_comm b (B.algMap a), B.mul_assoc]
          exact Quot.sound (AbCong.rel (@TensorRel.act_mid A N B.toMod a n (B.mul b b''))))).toFun
        (g.toFun (@tensorPure A M B.toMod m b'))

/-! ## Section 4: Localizations, Principal Open Coverings, and the Čech Complex -/

def LocModRel (A : CommRing) (f : A.Carrier) (M : Mod A)
    (p q : M.Carrier × Nat) : Prop :=
  ∃ t : Nat,
    M.act (ringPow A f t)
      (M.add (M.act (ringPow A f q.2) p.1) (M.neg (M.act (ringPow A f p.2) q.1))) = M.zero

def LocMod (A : CommRing) (f : A.Carrier) (M : Mod A) : Mod A where
  Carrier := Quot (LocModRel A f M)
  zero := Quot.mk _ (M.zero, 0)
  add := quotLift2
    (fun p q => Quot.mk _ (M.add (M.act (ringPow A f q.2) p.1) (M.act (ringPow A f p.2) q.1), p.2 + q.2))
    (fun p q₁ q₂ h => by
      rcases h with ⟨t, ht⟩
      apply Quot.sound
      refine ⟨t, ?_⟩
      have hpow : ∀ m n : Nat, ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
        intro m n; induction n with
        | zero => exact (A.mul_one _).symm
        | succ k ih => change A.mul (ringPow A f (m + k)) f = _; rw [ih, A.mul_assoc]; rfl
      have hact0 : ∀ r : A.Carrier, M.act r M.zero = M.zero := fun r => by
        have h0 : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
          conv => lhs; rw [← M.zero_add M.zero]
          exact M.act_add r M.zero M.zero
        have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h0
        rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
        exact h1.symm
      have hact_neg : ∀ (r : A.Carrier) (u : M.Carrier), M.act r (M.neg u) = M.neg (M.act r u) := fun r u => by
        have h0 : M.add (M.act r (M.neg u)) (M.act r u) = M.zero := by
          rw [← M.act_add, M.add_left_neg, hact0]
        have h1 := congrArg (fun w => M.add w (M.neg (M.act r u))) h0
        rw [M.add_assoc, M.add_comm (M.act r u), M.add_left_neg, M.add_zero, M.zero_add] at h1
        exact h1
      have hneg_add : ∀ u v : M.Carrier, M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := fun u v => by
        have hsum : M.add (M.add (M.neg u) (M.neg v)) (M.add u v) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (M.neg v), M.add_comm (M.neg v) u,
              M.add_assoc u, M.add_left_neg, M.add_zero, M.add_left_neg]
        have h2 := congrArg (fun w => M.add w (M.neg (M.add u v))) hsum
        rw [M.add_assoc, M.add_comm (M.add u v), M.add_left_neg, M.add_zero, M.zero_add] at h2
        exact h2.symm
      dsimp only []
      rw [hpow p.2 q₂.2, hpow p.2 q₁.2]
      have hinner : M.add (M.act (A.mul (ringPow A f p.2) (ringPow A f q₂.2))
            (M.add (M.act (ringPow A f q₁.2) p.1) (M.act (ringPow A f p.2) q₁.1)))
          (M.neg (M.act (A.mul (ringPow A f p.2) (ringPow A f q₁.2))
            (M.add (M.act (ringPow A f q₂.2) p.1) (M.act (ringPow A f p.2) q₂.1)))) =
          M.act (A.mul (ringPow A f p.2) (ringPow A f p.2))
            (M.add (M.act (ringPow A f q₂.2) q₁.1) (M.neg (M.act (ringPow A f q₁.2) q₂.1))) := by
        rw [M.act_add, M.act_add, hneg_add]
        have hcancel : M.act (A.mul (ringPow A f p.2) (ringPow A f q₂.2)) (M.act (ringPow A f q₁.2) p.1) =
            M.act (A.mul (ringPow A f p.2) (ringPow A f q₁.2)) (M.act (ringPow A f q₂.2) p.1) := by
          rw [← M.mul_act, ← M.mul_act, A.mul_assoc, A.mul_assoc, A.mul_comm (ringPow A f q₂.2) (ringPow A f q₁.2)]
        rw [hcancel]
        have hrearr : ∀ a b c : M.Carrier, M.add (M.add a b) (M.add (M.neg a) c) = M.add b c := fun a b c => by
          rw [M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a), M.add_assoc (M.neg a),
              ← M.add_assoc a, M.add_comm a (M.neg a), M.add_left_neg, M.zero_add]
        rw [hrearr, M.act_add, hact_neg, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
        congr 1
        · congr 1
          rw [A.mul_assoc (ringPow A f p.2) (ringPow A f q₂.2) (ringPow A f p.2),
              A.mul_comm (ringPow A f q₂.2) (ringPow A f p.2), ← A.mul_assoc]
        · congr 1; congr 1
          rw [A.mul_assoc (ringPow A f p.2) (ringPow A f q₁.2) (ringPow A f p.2),
              A.mul_comm (ringPow A f q₁.2) (ringPow A f p.2), ← A.mul_assoc]
      rw [hinner, ← M.mul_act, A.mul_comm (ringPow A f t), M.mul_act, ht, hact0])
    (fun p₁ p₂ q h => by
      rcases h with ⟨t, ht⟩
      apply Quot.sound
      refine ⟨t, ?_⟩
      have hpow : ∀ m n : Nat, ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
        intro m n; induction n with
        | zero => exact (A.mul_one _).symm
        | succ k ih => change A.mul (ringPow A f (m + k)) f = _; rw [ih, A.mul_assoc]; rfl
      have hact0 : ∀ r : A.Carrier, M.act r M.zero = M.zero := fun r => by
        have h0 : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
          conv => lhs; rw [← M.zero_add M.zero]
          exact M.act_add r M.zero M.zero
        have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h0
        rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
        exact h1.symm
      have hact_neg : ∀ (r : A.Carrier) (u : M.Carrier), M.act r (M.neg u) = M.neg (M.act r u) := fun r u => by
        have h0 : M.add (M.act r (M.neg u)) (M.act r u) = M.zero := by
          rw [← M.act_add, M.add_left_neg, hact0]
        have h1 := congrArg (fun w => M.add w (M.neg (M.act r u))) h0
        rw [M.add_assoc, M.add_comm (M.act r u), M.add_left_neg, M.add_zero, M.zero_add] at h1
        exact h1
      have hneg_add : ∀ u v : M.Carrier, M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := fun u v => by
        have hsum : M.add (M.add (M.neg u) (M.neg v)) (M.add u v) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (M.neg v), M.add_comm (M.neg v) u,
              M.add_assoc u, M.add_left_neg, M.add_zero, M.add_left_neg]
        have h2 := congrArg (fun w => M.add w (M.neg (M.add u v))) hsum
        rw [M.add_assoc, M.add_comm (M.add u v), M.add_left_neg, M.add_zero, M.zero_add] at h2
        exact h2.symm
      dsimp only []
      rw [hpow p₂.2 q.2, hpow p₁.2 q.2]
      have hinner : M.add (M.act (A.mul (ringPow A f p₂.2) (ringPow A f q.2))
            (M.add (M.act (ringPow A f q.2) p₁.1) (M.act (ringPow A f p₁.2) q.1)))
          (M.neg (M.act (A.mul (ringPow A f p₁.2) (ringPow A f q.2))
            (M.add (M.act (ringPow A f q.2) p₂.1) (M.act (ringPow A f p₂.2) q.1)))) =
          M.act (A.mul (ringPow A f q.2) (ringPow A f q.2))
            (M.add (M.act (ringPow A f p₂.2) p₁.1) (M.neg (M.act (ringPow A f p₁.2) p₂.1))) := by
        rw [M.act_add, M.act_add, hneg_add]
        have hcancel : M.act (A.mul (ringPow A f p₂.2) (ringPow A f q.2)) (M.act (ringPow A f p₁.2) q.1) =
            M.act (A.mul (ringPow A f p₁.2) (ringPow A f q.2)) (M.act (ringPow A f p₂.2) q.1) := by
          rw [← M.mul_act, ← M.mul_act, A.mul_assoc, A.mul_assoc, A.mul_comm (ringPow A f q.2) (ringPow A f p₁.2),
              ← A.mul_assoc, A.mul_comm (ringPow A f p₂.2) (ringPow A f p₁.2), A.mul_assoc,
              A.mul_comm (ringPow A f p₂.2) (ringPow A f q.2), ← A.mul_assoc]
        rw [hcancel]
        have hrearr : ∀ a b c : M.Carrier, M.add (M.add b a) (M.add c (M.neg a)) = M.add b c := fun a b c => by
          rw [M.add_assoc, ← M.add_assoc a, M.add_comm a c, M.add_assoc c,
              M.add_comm a (M.neg a), M.add_left_neg, M.add_zero]
        rw [hrearr, M.act_add, hact_neg, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
        congr 1
        · congr 1; rw [A.mul_assoc, A.mul_comm (ringPow A f p₂.2)]
        · congr 1; congr 1; rw [A.mul_assoc, A.mul_comm (ringPow A f p₁.2)]
      rw [hinner, ← M.mul_act, A.mul_comm (ringPow A f t), M.mul_act, ht, hact0])
  neg := Quot.lift (fun p => Quot.mk _ (M.neg p.1, p.2)) (fun p q h => by
    rcases h with ⟨t, ht⟩
    apply Quot.sound
    refine ⟨t, ?_⟩
    have hact0 : ∀ r : A.Carrier, M.act r M.zero = M.zero := fun r => by
      have h0 : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
        conv => lhs; rw [← M.zero_add M.zero]
        exact M.act_add r M.zero M.zero
      have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    have hact_neg : ∀ (r : A.Carrier) (u : M.Carrier), M.act r (M.neg u) = M.neg (M.act r u) := fun r u => by
      have h0 : M.add (M.act r (M.neg u)) (M.act r u) = M.zero := by
        rw [← M.act_add, M.add_left_neg, hact0]
      have h1 := congrArg (fun w => M.add w (M.neg (M.act r u))) h0
      rw [M.add_assoc, M.add_comm (M.act r u), M.add_left_neg, M.add_zero, M.zero_add] at h1
      exact h1
    have hneg_add : ∀ u v : M.Carrier, M.add (M.neg u) (M.neg v) = M.neg (M.add u v) := fun u v => by
      have hsum : M.add (M.add (M.neg u) (M.neg v)) (M.add u v) = M.zero := by
        rw [M.add_assoc, ← M.add_assoc (M.neg v), M.add_comm (M.neg v) u,
            M.add_assoc u, M.add_left_neg, M.add_zero, M.add_left_neg]
      have h2 := congrArg (fun w => M.add w (M.neg (M.add u v))) hsum
      rw [M.add_assoc, M.add_comm (M.add u v), M.add_left_neg, M.add_zero, M.zero_add] at h2
      exact h2
    have hneg0 : M.neg M.zero = M.zero := by
      have h1 := M.zero_add (M.neg M.zero)
      have h2 : M.add M.zero (M.neg M.zero) = M.zero := by rw [M.add_comm]; exact M.add_left_neg _
      exact h1.symm.trans h2
    rw [hact_neg, hact_neg, hneg_add, hact_neg, ht, hneg0])
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hpow : ∀ m n : Nat, ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
      intro m n; induction n with
      | zero => exact (A.mul_one _).symm
      | succ k ih => change A.mul (ringPow A f (m + k)) f = _; rw [ih, A.mul_assoc]; rfl
    have heq : M.act (ringPow A f (p.2 + (q.2 + r.2)))
        (M.add (M.act (ringPow A f r.2) (M.add (M.act (ringPow A f q.2) p.1) (M.act (ringPow A f p.2) q.1)))
               (M.act (ringPow A f (p.2 + q.2)) r.1)) =
        M.act (ringPow A f ((p.2 + q.2) + r.2))
        (M.add (M.act (ringPow A f (q.2 + r.2)) p.1)
               (M.act (ringPow A f p.2) (M.add (M.act (ringPow A f r.2) q.1) (M.act (ringPow A f q.2) r.1)))) := by
      have hnat : p.2 + (q.2 + r.2) = (p.2 + q.2) + r.2 := by omega
      rw [hnat]; congr 1
      rw [M.act_add, M.act_add, hpow q.2 r.2, hpow p.2 q.2, M.add_assoc]
      congr 1
      · rw [← M.mul_act, A.mul_comm]
      · congr 1
        · rw [← M.mul_act, ← M.mul_act, A.mul_comm]
        · rw [← M.mul_act]
    dsimp only [ringPow]
    rw [heq, M.add_comm, M.add_left_neg, M.one_act]
  zero_add := fun a => by
    induction a using Quot.ind with | _ p =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hact0 : ∀ r : A.Carrier, M.act r M.zero = M.zero := fun r => by
      have h0 : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
        conv => lhs; rw [← M.zero_add M.zero]
        exact M.act_add r M.zero M.zero
      have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    change M.act A.one (M.add (M.act (ringPow A f p.2) (M.add (M.act (ringPow A f p.2) M.zero) (M.act A.one p.1)))
      (M.neg (M.act (ringPow A f (0 + p.2)) p.1))) = M.zero
    have h0p : 0 + p.2 = p.2 := by omega
    rw [hact0, M.zero_add, M.one_act, h0p, M.one_act, M.add_comm, M.add_left_neg]
  add_zero := fun a => by
    induction a using Quot.ind with | _ p =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hact0 : ∀ r : A.Carrier, M.act r M.zero = M.zero := fun r => by
      have h0 : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
        conv => lhs; rw [← M.zero_add M.zero]
        exact M.act_add r M.zero M.zero
      have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    change M.act A.one (M.add (M.act (ringPow A f p.2) (M.add (M.act A.one p.1) (M.act (ringPow A f p.2) M.zero)))
      (M.neg (M.act (ringPow A f (p.2 + 0)) p.1))) = M.zero
    have hp0 : p.2 + 0 = p.2 := by omega
    rw [hact0, M.add_zero, M.one_act, hp0, M.one_act, M.add_comm, M.add_left_neg]
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hact0 : ∀ r : A.Carrier, M.act r M.zero = M.zero := fun r => by
      have h0 : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
        conv => lhs; rw [← M.zero_add M.zero]
        exact M.act_add r M.zero M.zero
      have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    have hneg0 : M.neg M.zero = M.zero := by
      have h1 := M.zero_add (M.neg M.zero)
      have h2 : M.add M.zero (M.neg M.zero) = M.zero := by rw [M.add_comm]; exact M.add_left_neg _
      exact h1.symm.trans h2
    change M.act A.one (M.add (M.act A.one (M.add (M.act (ringPow A f p.2) (M.neg p.1)) (M.act (ringPow A f p.2) p.1)))
      (M.neg (M.act (ringPow A f (p.2 + p.2)) M.zero))) = M.zero
    rw [← M.act_add, M.add_left_neg, hact0, hact0, hact0, hneg0, M.add_zero, M.one_act]
  add_comm := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hnat : p.2 + q.2 = q.2 + p.2 := by omega
    dsimp only [ringPow]
    rw [hnat, M.add_comm (M.act (ringPow A f q.2) p.1) (M.act (ringPow A f p.2) q.1),
        M.add_comm, M.add_left_neg, M.one_act]
  act := fun a => Quot.lift (fun p => Quot.mk _ (M.act a p.1, p.2)) (fun p q h => by
    rcases h with ⟨t, ht⟩
    apply Quot.sound; refine ⟨t, ?_⟩
    have hact0 : ∀ r : A.Carrier, M.act r M.zero = M.zero := fun r => by
      have h0 : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
        conv => lhs; rw [← M.zero_add M.zero]
        exact M.act_add r M.zero M.zero
      have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    have hact_neg : ∀ (r : A.Carrier) (u : M.Carrier), M.act r (M.neg u) = M.neg (M.act r u) := fun r u => by
      have h0 : M.add (M.act r (M.neg u)) (M.act r u) = M.zero := by
        rw [← M.act_add, M.add_left_neg, hact0]
      have h1 := congrArg (fun w => M.add w (M.neg (M.act r u))) h0
      rw [M.add_assoc, M.add_comm (M.act r u), M.add_left_neg, M.add_zero, M.zero_add] at h1
      exact h1
    have heq : M.add (M.act (ringPow A f q.2) (M.act a p.1)) (M.neg (M.act (ringPow A f p.2) (M.act a q.1))) =
        M.act a (M.add (M.act (ringPow A f q.2) p.1) (M.neg (M.act (ringPow A f p.2) q.1))) := by
      rw [M.act_add, hact_neg, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act,
          A.mul_comm (ringPow A f q.2) a, A.mul_comm (ringPow A f p.2) a]
    rw [heq, ← M.mul_act, A.mul_comm (ringPow A f t) a, M.mul_act, ht, hact0])
  act_add := fun a x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have heq : M.act a (M.add (M.act (ringPow A f q.2) p.1) (M.act (ringPow A f p.2) q.1)) =
        M.add (M.act (ringPow A f q.2) (M.act a p.1)) (M.act (ringPow A f p.2) (M.act a q.1)) := by
      rw [M.act_add, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act,
          A.mul_comm a (ringPow A f q.2), A.mul_comm a (ringPow A f p.2)]
    dsimp only [ringPow]
    rw [heq, M.add_comm, M.add_left_neg, M.one_act]
  add_act := fun a b x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hpow : ringPow A f (p.2 + p.2) = A.mul (ringPow A f p.2) (ringPow A f p.2) := by
      have h : ∀ m n : Nat, ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
        intro m n; induction n with
        | zero => exact (A.mul_one _).symm
        | succ k ih => change A.mul (ringPow A f (m + k)) f = _; rw [ih, A.mul_assoc]; rfl
      exact h p.2 p.2
    have heq : M.act (ringPow A f (p.2 + p.2)) (M.act (A.add a b) p.1) =
        M.act (ringPow A f p.2) (M.add (M.act (ringPow A f p.2) (M.act a p.1))
          (M.act (ringPow A f p.2) (M.act b p.1))) := by
      rw [M.add_act, hpow, M.mul_act, M.act_add, M.act_add]
    dsimp only [ringPow]
    rw [heq, M.add_comm, M.add_left_neg, M.one_act]
  mul_act := fun a b x => by
    induction x using Quot.ind with | _ p =>
    exact congrArg (Quot.mk _) (Prod.ext (M.mul_act a b p.1) rfl)
  one_act := fun x => by
    induction x using Quot.ind with | _ p =>
    exact congrArg (Quot.mk _) (Prod.ext (M.one_act p.1) rfl)

abbrev selfMod (A : CommRing) : Mod A where
  toAbGroup := A.toAbGroup
  act := A.mul
  act_add := A.left_distrib
  add_act := A.right_distrib
  mul_act := A.mul_assoc
  one_act := A.one_mul

def LocAlg (A : CommRing) (f : A.Carrier) : Alg A where
  toAbGroup := (LocMod A f (selfMod A)).toAbGroup
  one := Quot.mk _ (A.one, 0)
  mul := quotLift2 (fun p q => Quot.mk _ (A.mul p.1 q.1, p.2 + q.2))
    (fun p q₁ q₂ h => by
      rcases h with ⟨t, ht⟩
      apply Quot.sound; refine ⟨t, ?_⟩
      have hpow : ∀ m n : Nat, ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
        intro m n; induction n with
        | zero => exact (A.mul_one _).symm
        | succ k ih => change A.mul (ringPow A f (m + k)) f = _; rw [ih, A.mul_assoc]; rfl
      have hmul0 : ∀ r : A.Carrier, A.mul r A.zero = A.zero := fun r => by
        have h0 : A.mul r A.zero = A.add (A.mul r A.zero) (A.mul r A.zero) := by
          conv => lhs; rw [← A.zero_add A.zero]
          exact A.left_distrib r A.zero A.zero
        have h1 := congrArg (A.add (A.neg (A.mul r A.zero))) h0
        rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
        exact h1.symm
      have hmul_neg : ∀ r u : A.Carrier, A.mul r (A.neg u) = A.neg (A.mul r u) := fun r u => by
        have h0 : A.add (A.mul r (A.neg u)) (A.mul r u) = A.zero := by
          rw [← A.left_distrib, A.add_left_neg, hmul0]
        have h1 := congrArg (fun w => A.add w (A.neg (A.mul r u))) h0
        rw [A.add_assoc, A.add_comm (A.mul r u), A.add_left_neg, A.add_zero, A.zero_add] at h1
        exact h1
      change A.mul (ringPow A f t) (A.add (A.mul (ringPow A f (p.2 + q₂.2)) (A.mul p.1 q₁.1))
        (A.neg (A.mul (ringPow A f (p.2 + q₁.2)) (A.mul p.1 q₂.1)))) = A.zero
      have heq : A.add (A.mul (ringPow A f (p.2 + q₂.2)) (A.mul p.1 q₁.1))
          (A.neg (A.mul (ringPow A f (p.2 + q₁.2)) (A.mul p.1 q₂.1))) =
          A.mul (A.mul (ringPow A f p.2) p.1)
            (A.add (A.mul (ringPow A f q₂.2) q₁.1) (A.neg (A.mul (ringPow A f q₁.2) q₂.1))) := by
        rw [A.left_distrib, hmul_neg, hpow p.2 q₂.2, hpow p.2 q₁.2]
        congr 1
        · rw [A.mul_assoc, ← A.mul_assoc (ringPow A f q₂.2) p.1, A.mul_comm (ringPow A f q₂.2) p.1, A.mul_assoc, ← A.mul_assoc]
        · congr 1
          rw [A.mul_assoc, ← A.mul_assoc (ringPow A f q₁.2) p.1, A.mul_comm (ringPow A f q₁.2) p.1, A.mul_assoc, ← A.mul_assoc]
      change A.mul (ringPow A f t) (A.add (A.mul (ringPow A f q₂.2) q₁.1) (A.neg (A.mul (ringPow A f q₁.2) q₂.1))) = A.zero at ht
      rw [heq, ← A.mul_assoc, A.mul_comm (ringPow A f t), A.mul_assoc, ht, hmul0])
    (fun p₁ p₂ q h => by
      rcases h with ⟨t, ht⟩
      apply Quot.sound; refine ⟨t, ?_⟩
      have hpow : ∀ m n : Nat, ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
        intro m n; induction n with
        | zero => exact (A.mul_one _).symm
        | succ k ih => change A.mul (ringPow A f (m + k)) f = _; rw [ih, A.mul_assoc]; rfl
      have hmul0 : ∀ r : A.Carrier, A.mul r A.zero = A.zero := fun r => by
        have h0 : A.mul r A.zero = A.add (A.mul r A.zero) (A.mul r A.zero) := by
          conv => lhs; rw [← A.zero_add A.zero]
          exact A.left_distrib r A.zero A.zero
        have h1 := congrArg (A.add (A.neg (A.mul r A.zero))) h0
        rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
        exact h1.symm
      have hmul_neg : ∀ r u : A.Carrier, A.mul r (A.neg u) = A.neg (A.mul r u) := fun r u => by
        have h0 : A.add (A.mul r (A.neg u)) (A.mul r u) = A.zero := by
          rw [← A.left_distrib, A.add_left_neg, hmul0]
        have h1 := congrArg (fun w => A.add w (A.neg (A.mul r u))) h0
        rw [A.add_assoc, A.add_comm (A.mul r u), A.add_left_neg, A.add_zero, A.zero_add] at h1
        exact h1
      change A.mul (ringPow A f t) (A.add (A.mul (ringPow A f (p₂.2 + q.2)) (A.mul p₁.1 q.1))
        (A.neg (A.mul (ringPow A f (p₁.2 + q.2)) (A.mul p₂.1 q.1)))) = A.zero
      have heq : A.add (A.mul (ringPow A f (p₂.2 + q.2)) (A.mul p₁.1 q.1))
          (A.neg (A.mul (ringPow A f (p₁.2 + q.2)) (A.mul p₂.1 q.1))) =
          A.mul (A.mul (ringPow A f q.2) q.1)
            (A.add (A.mul (ringPow A f p₂.2) p₁.1) (A.neg (A.mul (ringPow A f p₁.2) p₂.1))) := by
        rw [A.left_distrib, hmul_neg, hpow p₂.2 q.2, hpow p₁.2 q.2]
        congr 1
        · rw [A.mul_comm (ringPow A f p₂.2) (ringPow A f q.2), A.mul_assoc (ringPow A f q.2),
              ← A.mul_assoc (ringPow A f p₂.2) p₁.1 q.1, A.mul_comm (A.mul (ringPow A f p₂.2) p₁.1) q.1,
              ← A.mul_assoc]
        · congr 1
          rw [A.mul_comm (ringPow A f p₁.2) (ringPow A f q.2), A.mul_assoc (ringPow A f q.2),
              ← A.mul_assoc (ringPow A f p₁.2) p₂.1 q.1, A.mul_comm (A.mul (ringPow A f p₁.2) p₂.1) q.1,
              ← A.mul_assoc]
      change A.mul (ringPow A f t) (A.add (A.mul (ringPow A f p₂.2) p₁.1) (A.neg (A.mul (ringPow A f p₁.2) p₂.1))) = A.zero at ht
      rw [heq, ← A.mul_assoc, A.mul_comm (ringPow A f t), A.mul_assoc, ht, hmul0])
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    exact congrArg (Quot.mk _) (Prod.ext (A.mul_assoc p.1 q.1 r.1) (by omega))
  one_mul := fun a => by
    induction a using Quot.ind with | _ p =>
    exact congrArg (Quot.mk _) (Prod.ext (A.one_mul p.1) (by omega))
  mul_one := fun a => by
    induction a using Quot.ind with | _ p =>
    exact congrArg (Quot.mk _) (Prod.ext (A.mul_one p.1) (by omega))
  mul_comm := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    exact congrArg (Quot.mk _) (Prod.ext (A.mul_comm p.1 q.1) (by omega))
  left_distrib := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hpow : ∀ m n : Nat, ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
      intro m n; induction n with
      | zero => exact (A.mul_one _).symm
      | succ k ih => change A.mul (ringPow A f (m + k)) f = _; rw [ih, A.mul_assoc]; rfl
    change A.mul A.one (A.add
      (A.mul (ringPow A f ((p.2 + q.2) + (p.2 + r.2)))
        (A.mul p.1 (A.add (A.mul (ringPow A f r.2) q.1) (A.mul (ringPow A f q.2) r.1))))
      (A.neg (A.mul (ringPow A f (p.2 + (q.2 + r.2)))
        (A.add (A.mul (ringPow A f (p.2 + r.2)) (A.mul p.1 q.1))
               (A.mul (ringPow A f (p.2 + q.2)) (A.mul p.1 r.1)))))) = A.zero
    have heq : A.mul (ringPow A f ((p.2 + q.2) + (p.2 + r.2)))
        (A.mul p.1 (A.add (A.mul (ringPow A f r.2) q.1) (A.mul (ringPow A f q.2) r.1))) =
        A.mul (ringPow A f (p.2 + (q.2 + r.2)))
        (A.add (A.mul (ringPow A f (p.2 + r.2)) (A.mul p.1 q.1))
               (A.mul (ringPow A f (p.2 + q.2)) (A.mul p.1 r.1))) := by
      rw [A.left_distrib, A.left_distrib, A.left_distrib]
      congr 1
      · rw [← A.mul_assoc, ← A.mul_assoc, ← A.mul_assoc, ← A.mul_assoc]
        congr 1
        rw [A.mul_assoc _ p.1 (ringPow A f r.2), A.mul_comm p.1 (ringPow A f r.2), ← A.mul_assoc]
        congr 1; rw [← hpow, ← hpow]; congr 1; omega
      · rw [← A.mul_assoc, ← A.mul_assoc, ← A.mul_assoc, ← A.mul_assoc]
        congr 1
        rw [A.mul_assoc _ p.1 (ringPow A f q.2), A.mul_comm p.1 (ringPow A f q.2), ← A.mul_assoc]
        congr 1; rw [← hpow, ← hpow]; congr 1; omega
    rw [heq, A.add_comm, A.add_left_neg, A.one_mul]
  right_distrib := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hpow : ∀ m n : Nat, ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
      intro m n; induction n with
      | zero => exact (A.mul_one _).symm
      | succ k ih => change A.mul (ringPow A f (m + k)) f = _; rw [ih, A.mul_assoc]; rfl
    change A.mul A.one (A.add
      (A.mul (ringPow A f ((p.2 + r.2) + (q.2 + r.2)))
        (A.mul (A.add (A.mul (ringPow A f q.2) p.1) (A.mul (ringPow A f p.2) q.1)) r.1))
      (A.neg (A.mul (ringPow A f ((p.2 + q.2) + r.2))
        (A.add (A.mul (ringPow A f (q.2 + r.2)) (A.mul p.1 r.1))
               (A.mul (ringPow A f (p.2 + r.2)) (A.mul q.1 r.1)))))) = A.zero
    have heq : A.mul (ringPow A f ((p.2 + r.2) + (q.2 + r.2)))
        (A.mul (A.add (A.mul (ringPow A f q.2) p.1) (A.mul (ringPow A f p.2) q.1)) r.1) =
        A.mul (ringPow A f ((p.2 + q.2) + r.2))
        (A.add (A.mul (ringPow A f (q.2 + r.2)) (A.mul p.1 r.1))
               (A.mul (ringPow A f (p.2 + r.2)) (A.mul q.1 r.1))) := by
      rw [A.right_distrib, A.left_distrib, A.left_distrib]
      congr 1
      · rw [← A.mul_assoc (ringPow A f (p.2 + r.2 + (q.2 + r.2))),
            ← A.mul_assoc (ringPow A f (p.2 + r.2 + (q.2 + r.2))),
            A.mul_assoc (A.mul (ringPow A f (p.2 + r.2 + (q.2 + r.2))) (ringPow A f q.2)) p.1 r.1,
            ← A.mul_assoc (ringPow A f (p.2 + q.2 + r.2)),
            ← hpow, ← hpow]
        congr 1; congr 1; omega
      · rw [← A.mul_assoc (ringPow A f (p.2 + r.2 + (q.2 + r.2))),
            ← A.mul_assoc (ringPow A f (p.2 + r.2 + (q.2 + r.2))),
            A.mul_assoc (A.mul (ringPow A f (p.2 + r.2 + (q.2 + r.2))) (ringPow A f p.2)) q.1 r.1,
            ← A.mul_assoc (ringPow A f (p.2 + q.2 + r.2)),
            ← hpow, ← hpow]
        congr 1; congr 1; omega
    rw [heq, A.add_comm, A.add_left_neg, A.one_mul]
  algMap := fun a => Quot.mk _ (a, 0)
  algMap_zero := rfl
  algMap_one := rfl
  algMap_add := fun a₁ a₂ => by
    apply Quot.sound; refine ⟨0, ?_⟩
    change A.mul A.one (A.add (A.mul A.one (A.add a₁ a₂))
      (A.neg (A.mul A.one (A.add (A.mul A.one a₁) (A.mul A.one a₂))))) = A.zero
    rw [A.one_mul, A.one_mul, A.one_mul, A.one_mul, A.one_mul, A.add_comm, A.add_left_neg]
  algMap_neg := fun _ => rfl
  algMap_mul := fun _ _ => rfl

def ProdLocAlg (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) : Alg A where
  Carrier := ∀ i : Fin k, (LocAlg A (f i)).Carrier
  zero := fun i => (LocAlg A (f i)).zero
  add := fun x y i => (LocAlg A (f i)).add (x i) (y i)
  neg := fun x i => (LocAlg A (f i)).neg (x i)
  add_assoc := fun x y z => funext fun i => (LocAlg A (f i)).add_assoc (x i) (y i) (z i)
  zero_add := fun x => funext fun i => (LocAlg A (f i)).zero_add (x i)
  add_zero := fun x => funext fun i => (LocAlg A (f i)).add_zero (x i)
  add_left_neg := fun x => funext fun i => (LocAlg A (f i)).add_left_neg (x i)
  add_comm := fun x y => funext fun i => (LocAlg A (f i)).add_comm (x i) (y i)
  one := fun i => (LocAlg A (f i)).one
  mul := fun x y i => (LocAlg A (f i)).mul (x i) (y i)
  mul_assoc := fun x y z => funext fun i => (LocAlg A (f i)).mul_assoc (x i) (y i) (z i)
  one_mul := fun x => funext fun i => (LocAlg A (f i)).one_mul (x i)
  mul_one := fun x => funext fun i => (LocAlg A (f i)).mul_one (x i)
  mul_comm := fun x y => funext fun i => (LocAlg A (f i)).mul_comm (x i) (y i)
  left_distrib := fun x y z => funext fun i => (LocAlg A (f i)).left_distrib (x i) (y i) (z i)
  right_distrib := fun x y z => funext fun i => (LocAlg A (f i)).right_distrib (x i) (y i) (z i)
  algMap := fun a i => (LocAlg A (f i)).algMap a
  algMap_zero := funext fun i => (LocAlg A (f i)).algMap_zero
  algMap_one := funext fun i => (LocAlg A (f i)).algMap_one
  algMap_add := fun a₁ a₂ => funext fun i => (LocAlg A (f i)).algMap_add a₁ a₂
  algMap_neg := fun a => funext fun i => (LocAlg A (f i)).algMap_neg a
  algMap_mul := fun a₁ a₂ => funext fun i => (LocAlg A (f i)).algMap_mul a₁ a₂

def IsUnitCovering {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) : Prop :=
  ∃ a : Fin k → A.Carrier, abFinSum A.toAbGroup k (fun i => A.mul (a i) (f i)) = A.one

def tupleProd (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) :
    ∀ n : Nat, (Fin n → Fin k) → A.Carrier
  | 0, _ => A.one
  | n + 1, σ => A.mul (tupleProd A f n (fun j => σ j.castSucc)) (f (σ (Fin.last n)))

def omitIdx {n : Nat} (r : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < r.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

def locResHom {A : CommRing} (M : Mod A) (g h : A.Carrier) :
    ModHom (LocMod A g M) (LocMod A (A.mul g h) M) where
  toFun := Quot.lift (fun p => Quot.mk _ (M.act (ringPow A h p.2) p.1, p.2)) (fun p q hpq => by
    rcases hpq with ⟨t, ht⟩
    apply Quot.sound; refine ⟨t, ?_⟩
    have hpowMul : ∀ n : Nat, ringPow A (A.mul g h) n = A.mul (ringPow A g n) (ringPow A h n) := by
      intro n; induction n with
      | zero => exact (A.one_mul A.one).symm
      | succ m ih =>
        change A.mul (ringPow A (A.mul g h) m) (A.mul g h) =
          A.mul (A.mul (ringPow A g m) g) (A.mul (ringPow A h m) h)
        rw [ih, A.mul_assoc, ← A.mul_assoc (ringPow A h m) g, A.mul_comm (ringPow A h m) g,
            A.mul_assoc g, ← A.mul_assoc]
    have hact0 : ∀ r : A.Carrier, M.act r M.zero = M.zero := fun r => by
      have h0 : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
        conv => lhs; rw [← M.zero_add M.zero]
        exact M.act_add r M.zero M.zero
      have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    have hact_neg : ∀ (r : A.Carrier) (u : M.Carrier), M.act r (M.neg u) = M.neg (M.act r u) := fun r u => by
      have h0 : M.add (M.act r (M.neg u)) (M.act r u) = M.zero := by
        rw [← M.act_add, M.add_left_neg, hact0]
      have h1 := congrArg (fun w => M.add w (M.neg (M.act r u))) h0
      rw [M.add_assoc, M.add_comm (M.act r u), M.add_left_neg, M.add_zero, M.zero_add] at h1
      exact h1
    rw [hpowMul t, hpowMul q.2, hpowMul p.2]
    have heq : M.add (M.act (A.mul (ringPow A g q.2) (ringPow A h q.2)) (M.act (ringPow A h p.2) p.1))
        (M.neg (M.act (A.mul (ringPow A g p.2) (ringPow A h p.2)) (M.act (ringPow A h q.2) q.1))) =
        M.act (A.mul (ringPow A h p.2) (ringPow A h q.2))
          (M.add (M.act (ringPow A g q.2) p.1) (M.neg (M.act (ringPow A g p.2) q.1))) := by
      rw [M.act_add, hact_neg, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
      congr 1
      · congr 1
        rw [A.mul_assoc, A.mul_comm (ringPow A h q.2) (ringPow A h p.2), A.mul_comm (ringPow A g q.2)]
      · congr 1; congr 1
        rw [A.mul_assoc, A.mul_comm (ringPow A g p.2)]
    rw [heq, ← M.mul_act, A.mul_comm (A.mul (ringPow A g t) (ringPow A h t)),
        A.mul_assoc, A.mul_comm (ringPow A g t) (ringPow A h t),
        M.mul_act, M.mul_act, M.mul_act, ht, hact0, hact0, hact0])
  map_zero := congrArg (Quot.mk _) (Prod.ext (M.one_act M.zero) rfl)
  map_add := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hpow : ∀ (x : A.Carrier) (m n : Nat), ringPow A x (m + n) = A.mul (ringPow A x m) (ringPow A x n) := by
      intro x m n; induction n with
      | zero => exact (A.mul_one _).symm
      | succ k ih => change A.mul (ringPow A x (m + k)) x = _; rw [ih, A.mul_assoc]; rfl
    have hpowMul : ∀ n : Nat, ringPow A (A.mul g h) n = A.mul (ringPow A g n) (ringPow A h n) := by
      intro n; induction n with
      | zero => exact (A.one_mul A.one).symm
      | succ m ih =>
        change A.mul (ringPow A (A.mul g h) m) (A.mul g h) =
          A.mul (A.mul (ringPow A g m) g) (A.mul (ringPow A h m) h)
        rw [ih, A.mul_assoc, ← A.mul_assoc (ringPow A h m) g, A.mul_comm (ringPow A h m) g,
            A.mul_assoc g, ← A.mul_assoc]
    have heq : M.act (ringPow A h (p.2 + q.2)) (M.add (M.act (ringPow A g q.2) p.1) (M.act (ringPow A g p.2) q.1)) =
        M.add (M.act (ringPow A (A.mul g h) q.2) (M.act (ringPow A h p.2) p.1))
              (M.act (ringPow A (A.mul g h) p.2) (M.act (ringPow A h q.2) q.1)) := by
      rw [M.act_add, hpow h p.2 q.2, hpowMul q.2, hpowMul p.2,
          ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
      congr 1
      · congr 1
        rw [A.mul_assoc, A.mul_comm (ringPow A h q.2) (ringPow A g q.2), ← A.mul_assoc,
            A.mul_comm (ringPow A h p.2) (ringPow A g q.2), A.mul_assoc, A.mul_comm (ringPow A h p.2),
            ← A.mul_assoc]
      · congr 1
        rw [A.mul_assoc, A.mul_comm (ringPow A h q.2) (ringPow A g p.2), ← A.mul_assoc,
            A.mul_comm (ringPow A h p.2) (ringPow A g p.2), A.mul_assoc, ← A.mul_assoc]
    dsimp only [ringPow]
    rw [heq, M.add_comm, M.add_left_neg, M.one_act]
  map_neg := fun x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; refine ⟨0, ?_⟩
    have hact0 : ∀ r : A.Carrier, M.act r M.zero = M.zero := fun r => by
      have h0 : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
        conv => lhs; rw [← M.zero_add M.zero]
        exact M.act_add r M.zero M.zero
      have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    have hact_neg : ∀ (r : A.Carrier) (u : M.Carrier), M.act r (M.neg u) = M.neg (M.act r u) := fun r u => by
      have h0 : M.add (M.act r (M.neg u)) (M.act r u) = M.zero := by
        rw [← M.act_add, M.add_left_neg, hact0]
      have h1 := congrArg (fun w => M.add w (M.neg (M.act r u))) h0
      rw [M.add_assoc, M.add_comm (M.act r u), M.add_left_neg, M.add_zero, M.zero_add] at h1
      exact h1
    change M.act A.one (M.add (M.act (ringPow A (A.mul g h) p.2) (M.act (ringPow A h p.2) (M.neg p.1)))
      (M.neg (M.act (ringPow A (A.mul g h) p.2) (M.neg (M.act (ringPow A h p.2) p.1))))) = M.zero
    rw [hact_neg, M.add_comm, M.add_left_neg, M.one_act]
  map_act := fun a x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; refine ⟨0, ?_⟩
    change M.act A.one (M.add (M.act (ringPow A (A.mul g h) p.2) (M.act (ringPow A h p.2) (M.act a p.1)))
      (M.neg (M.act (ringPow A (A.mul g h) p.2) (M.act a (M.act (ringPow A h p.2) p.1))))) = M.zero
    rw [← M.mul_act (ringPow A h p.2) a, ← M.mul_act a (ringPow A h p.2),
        A.mul_comm (ringPow A h p.2) a, M.add_comm, M.add_left_neg, M.one_act]

def tupleProd_omit (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) :
    ∀ (n : Nat) (r : Fin (n + 1)) (σ : Fin (n + 1) → Fin k),
      PLift (A.mul (tupleProd A f n (fun j => σ (omitIdx r j))) (f (σ r)) = tupleProd A f (n + 1) σ)
  | 0, r, σ => PLift.up (by
    have hr : r = Fin.last 0 := Fin.ext (by omega)
    rw [hr]; rfl)
  | n + 1, r, σ => PLift.up (by
    by_cases hlast : r.val < n + 1
    · have hcast : ∀ j : Fin n, omitIdx r j.castSucc = (omitIdx ⟨r.val, hlast⟩ j).castSucc := by
        intro j; apply Fin.ext
        dsimp only [omitIdx, Fin.castSucc]
        by_cases hj : j.val < r.val <;> simp [hj]
      have hlast_eq : omitIdx r (Fin.last n) = Fin.last (n + 1) := by
        apply Fin.ext; dsimp only [omitIdx, Fin.last]
        split
        · omega
        · rfl
      have hσ_r : σ r = (fun j : Fin (n + 1) => σ j.castSucc) ⟨r.val, hlast⟩ := rfl
      change A.mul (A.mul (tupleProd A f n (fun j => σ (omitIdx r j.castSucc)))
        (f (σ (omitIdx r (Fin.last n))))) (f (σ r)) =
        A.mul (tupleProd A f (n + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (n + 1))))
      rw [hlast_eq]
      have hfun : (fun j : Fin n => σ (omitIdx r j.castSucc)) =
          (fun j : Fin n => (fun l : Fin (n + 1) => σ l.castSucc) (omitIdx ⟨r.val, hlast⟩ j)) := by
        funext j; rw [hcast j]
      rw [hfun, A.mul_assoc, A.mul_comm (f (σ (Fin.last (n + 1)))) (f (σ r)), ← A.mul_assoc, hσ_r,
          (tupleProd_omit A f n ⟨r.val, hlast⟩ (fun l => σ l.castSucc)).down]
    · have hr : r = Fin.last (n + 1) := Fin.ext (by
        have hlt := r.isLt
        change r.val = n + 1; omega)
      subst hr
      have hfun : (fun j : Fin (n + 1) => σ (omitIdx (Fin.last (n + 1)) j)) =
          (fun j : Fin (n + 1) => σ j.castSucc) := by
        funext j
        congr 1
        apply Fin.ext
        have hj : j.val < (Fin.last (n + 1)).val := j.isLt
        dsimp only [omitIdx, Fin.castSucc, Fin.castAdd, Fin.castLE]
        rw [dif_pos hj]
      rw [hfun]; rfl)

abbrev cechObj (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) : Nat → Mod A
  | 0 => M
  | n + 1 =>
    { Carrier := ∀ σ : Fin (n + 1) → Fin k, (LocMod A (tupleProd A f (n + 1) σ) M).Carrier
      zero := fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).zero
      add := fun x y σ => (LocMod A (tupleProd A f (n + 1) σ) M).add (x σ) (y σ)
      neg := fun x σ => (LocMod A (tupleProd A f (n + 1) σ) M).neg (x σ)
      add_assoc := fun x y z => funext fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).add_assoc (x σ) (y σ) (z σ)
      zero_add := fun x => funext fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).zero_add (x σ)
      add_zero := fun x => funext fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).add_zero (x σ)
      add_left_neg := fun x => funext fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).add_left_neg (x σ)
      add_comm := fun x y => funext fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).add_comm (x σ) (y σ)
      act := fun a x σ => (LocMod A (tupleProd A f (n + 1) σ) M).act a (x σ)
      act_add := fun a x y => funext fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).act_add a (x σ) (y σ)
      add_act := fun a b x => funext fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).add_act a b (x σ)
      mul_act := fun a b x => funext fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).mul_act a b (x σ)
      one_act := fun x => funext fun σ => (LocMod A (tupleProd A f (n + 1) σ) M).one_act (x σ) }

def locModCast {A : CommRing} (M : Mod A) {g₁ g₂ : A.Carrier} (h : g₁ = g₂) :
    ModHom (LocMod A g₁ M) (LocMod A g₂ M) :=
  h ▸ ModHom.id (LocMod A g₁ M)

def cechCoface (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, Fin (n + 1) → ModHom (cechObj A f M n) (cechObj A f M (n + 1))
  | 0, _ =>
    { toFun := fun m σ => Quot.mk _ (m, 0)
      map_zero := rfl
      map_add := fun m₁ m₂ => funext fun σ => by
        apply Quot.sound; refine ⟨0, ?_⟩
        change M.act A.one (M.add (M.act A.one (M.add m₁ m₂))
          (M.neg (M.act A.one (M.add (M.act A.one m₁) (M.act A.one m₂))))) = M.zero
        rw [M.one_act, M.one_act, M.one_act, M.one_act, M.one_act, M.add_comm, M.add_left_neg]
      map_neg := fun _ => rfl
      map_act := fun _ _ => rfl }
  | n + 1, r =>
    { toFun := fun x σ =>
        (locModCast M (tupleProd_omit A f (n + 1) r σ).down).toFun
          ((locResHom M (tupleProd A f (n + 1) (fun j => σ (omitIdx r j))) (f (σ r))).toFun
            (x (fun j => σ (omitIdx r j))))
      map_zero := funext fun σ => by
        rw [(locResHom M _ _).map_zero, (locModCast M _).map_zero]
      map_add := fun x y => funext fun σ => by
        rw [(locResHom M _ _).map_add, (locModCast M _).map_add]
      map_neg := fun x => funext fun σ => by
        rw [(locResHom M _ _).map_neg, (locModCast M _).map_neg]
      map_act := fun a x => funext fun σ => by
        rw [(locResHom M _ _).map_act, (locModCast M _).map_act] }

def cechDiff (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) (n : Nat) :
    ModHom (cechObj A f M n) (cechObj A f M (n + 1)) where
  toFun := fun x =>
    abFinSum (cechObj A f M (n + 1)).toAbGroup (n + 1)
      (fun r => applySign (cechObj A f M (n + 1)).toAbGroup r.val ((cechCoface A f M n r).toFun x))
  map_zero := by
    let G := (cechObj A f M (n + 1)).toAbGroup
    have hsign0 : ∀ r : Nat, applySign G r G.zero = G.zero := fun r => by
      dsimp only [applySign]; cases r % 2 == 0 with
      | true => rfl
      | false =>
        have h1 := G.zero_add (G.neg G.zero)
        have h2 : G.add G.zero (G.neg G.zero) = G.zero := by rw [G.add_comm]; exact G.add_left_neg _
        exact h1.symm.trans h2
    have hsum0 : ∀ (m : Nat) (g : Fin m → G.Carrier), (∀ i, g i = G.zero) → abFinSum G m g = G.zero := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ l ih =>
        intro g hg
        change G.add (abFinSum G l (fun i => g i.castSucc)) (g (Fin.last l)) = G.zero
        rw [ih _ (fun i => hg i.castSucc), hg (Fin.last l), G.zero_add]
    exact hsum0 (n + 1) _ (fun r => by rw [(cechCoface A f M n r).map_zero, hsign0])
  map_add := fun x y => by
    let G := (cechObj A f M (n + 1)).toAbGroup
    have hsign_add : ∀ (r : Nat) (u v : G.Carrier),
        applySign G r (G.add u v) = G.add (applySign G r u) (applySign G r v) := fun r u v => by
      dsimp only [applySign]; cases r % 2 == 0 with
      | true => rfl
      | false =>
        have hsum : G.add (G.add (G.neg u) (G.neg v)) (G.add u v) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg v), G.add_comm (G.neg v) u,
              G.add_assoc u, G.add_left_neg, G.add_zero, G.add_left_neg]
        have h2 := congrArg (fun q => G.add q (G.neg (G.add u v))) hsum
        rw [G.add_assoc, G.add_comm (G.add u v), G.add_left_neg, G.add_zero, G.zero_add] at h2
        exact h2.symm
    have hsum_add : ∀ (m : Nat) (g₁ g₂ : Fin m → G.Carrier),
        abFinSum G m (fun i => G.add (g₁ i) (g₂ i)) = G.add (abFinSum G m g₁) (abFinSum G m g₂) := by
      intro m; induction m with
      | zero => intro _ _; exact (G.zero_add G.zero).symm
      | succ l ih =>
        intro g₁ g₂
        change G.add (abFinSum G l (fun i => G.add (g₁ i.castSucc) (g₂ i.castSucc))) (G.add (g₁ (Fin.last l)) (g₂ (Fin.last l))) =
          G.add (G.add (abFinSum G l (fun i => g₁ i.castSucc)) (g₁ (Fin.last l)))
                (G.add (abFinSum G l (fun i => g₂ i.castSucc)) (g₂ (Fin.last l)))
        rw [ih, G.add_assoc, ← G.add_assoc (abFinSum G l (fun i => g₂ i.castSucc)),
            G.add_comm (abFinSum G l (fun i => g₂ i.castSucc)) (g₁ (Fin.last l)),
            G.add_assoc (g₁ (Fin.last l)), ← G.add_assoc]
    have hfun : (fun r : Fin (n + 1) => applySign G r.val ((cechCoface A f M n r).toFun ((cechObj A f M n).add x y))) =
        (fun r : Fin (n + 1) => G.add (applySign G r.val ((cechCoface A f M n r).toFun x))
          (applySign G r.val ((cechCoface A f M n r).toFun y))) := by
      funext r; rw [(cechCoface A f M n r).map_add, hsign_add]
    rw [hfun, hsum_add]
  map_neg := fun x => by
    let G := (cechObj A f M (n + 1)).toAbGroup
    have hsign_neg : ∀ (r : Nat) (u : G.Carrier), applySign G r (G.neg u) = G.neg (applySign G r u) := fun r u => by
      dsimp only [applySign]; cases r % 2 == 0 <;> rfl
    have hneg_add : ∀ u v : G.Carrier, G.add (G.neg u) (G.neg v) = G.neg (G.add u v) := fun u v => by
      have hsum : G.add (G.add (G.neg u) (G.neg v)) (G.add u v) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc (G.neg v), G.add_comm (G.neg v) u,
            G.add_assoc u, G.add_left_neg, G.add_zero, G.add_left_neg]
      have h2 := congrArg (fun q => G.add q (G.neg (G.add u v))) hsum
      rw [G.add_assoc, G.add_comm (G.add u v), G.add_left_neg, G.add_zero, G.zero_add] at h2
      exact h2
    have hneg0 : G.neg G.zero = G.zero := by
      have h1 := G.zero_add (G.neg G.zero)
      have h2 : G.add G.zero (G.neg G.zero) = G.zero := by rw [G.add_comm]; exact G.add_left_neg _
      exact h1.symm.trans h2
    have hsum_neg : ∀ (m : Nat) (g : Fin m → G.Carrier),
        abFinSum G m (fun i => G.neg (g i)) = G.neg (abFinSum G m g) := by
      intro m; induction m with
      | zero => intro _; exact hneg0.symm
      | succ l ih =>
        intro g
        change G.add (abFinSum G l (fun i => G.neg (g i.castSucc))) (G.neg (g (Fin.last l))) =
          G.neg (G.add (abFinSum G l (fun i => g i.castSucc)) (g (Fin.last l)))
        rw [ih, hneg_add]
    have hfun : (fun r : Fin (n + 1) => applySign G r.val ((cechCoface A f M n r).toFun ((cechObj A f M n).neg x))) =
        (fun r : Fin (n + 1) => G.neg (applySign G r.val ((cechCoface A f M n r).toFun x))) := by
      funext r; rw [(cechCoface A f M n r).map_neg, hsign_neg]
    rw [hfun, hsum_neg]
  map_act := fun a x => by
    let N := cechObj A f M (n + 1)
    have hact0 : N.act a N.zero = N.zero := by
      have h0 : N.act a N.zero = N.add (N.act a N.zero) (N.act a N.zero) := by
        conv => lhs; rw [← N.zero_add N.zero]
        exact N.act_add a N.zero N.zero
      have h1 := congrArg (N.add (N.neg (N.act a N.zero))) h0
      rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h1
      exact h1.symm
    have hact_neg : ∀ u : N.Carrier, N.act a (N.neg u) = N.neg (N.act a u) := fun u => by
      have h0 : N.add (N.act a (N.neg u)) (N.act a u) = N.zero := by
        rw [← N.act_add, N.add_left_neg, hact0]
      have h1 := congrArg (fun q => N.add q (N.neg (N.act a u))) h0
      rw [N.add_assoc, N.add_comm (N.act a u), N.add_left_neg, N.add_zero, N.zero_add] at h1
      exact h1
    have hsign_act : ∀ (r : Nat) (u : N.Carrier),
        applySign N.toAbGroup r (N.act a u) = N.act a (applySign N.toAbGroup r u) := fun r u => by
      dsimp only [applySign]; cases r % 2 == 0 with
      | true => rfl
      | false => exact (hact_neg u).symm
    have hsum_act : ∀ (m : Nat) (g : Fin m → N.Carrier),
        abFinSum N.toAbGroup m (fun i => N.act a (g i)) = N.act a (abFinSum N.toAbGroup m g) := by
      intro m; induction m with
      | zero => intro _; exact hact0.symm
      | succ l ih =>
        intro g
        change N.add (abFinSum N.toAbGroup l (fun i => N.act a (g i.castSucc))) (N.act a (g (Fin.last l))) =
          N.act a (N.add (abFinSum N.toAbGroup l (fun i => g i.castSucc)) (g (Fin.last l)))
        rw [ih, N.act_add]
    have hfun : (fun r : Fin (n + 1) => applySign N.toAbGroup r.val ((cechCoface A f M n r).toFun ((cechObj A f M n).act a x))) =
        (fun r : Fin (n + 1) => N.act a (applySign N.toAbGroup r.val ((cechCoface A f M n r).toFun x))) := by
      funext r; rw [(cechCoface A f M n r).map_act, hsign_act]
    rw [hfun, hsum_act]

/-! ## Section 5: Concrete Non-Faithful Flat Localization Witness `ℤ → ℤ[1/2]` -/

abbrev IntRing : CommRing where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  one := 1
  mul := Int.mul
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

def ZMod2 : Mod IntRing where
  Carrier := Bool
  zero := false
  add := Bool.xor
  neg := fun b => b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  act := fun k b => if k % 2 == 0 then false else b
  act_add := fun k x y => by
    by_cases hk : k % 2 == 0 <;> cases x <;> cases y <;> simp [hk]
  add_act := fun (k₁ k₂ : Int) (x : Bool) => by
    change (if (k₁ + k₂) % 2 == 0 then false else x) =
      Bool.xor (if k₁ % 2 == 0 then false else x) (if k₂ % 2 == 0 then false else x)
    have h1 : k₁ % 2 = 0 ∨ k₁ % 2 = 1 := by omega
    have h2 : k₂ % 2 = 0 ∨ k₂ % 2 = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      (have hsum : (k₁ + k₂) % 2 = (k₁ % 2 + k₂ % 2) % 2 := by omega) <;>
      cases x <;> simp [hsum, h1, h2]
  mul_act := fun (k₁ k₂ : Int) (x : Bool) => by
    change (if (k₁ * k₂) % 2 == 0 then false else x) =
      if k₁ % 2 == 0 then false else (if k₂ % 2 == 0 then false else x)
    have hmod : (k₁ * k₂) % 2 = ((k₁ % 2) * (k₂ % 2)) % 2 := Int.mul_emod k₁ k₂ 2
    have h1 : k₁ % 2 = 0 ∨ k₁ % 2 = 1 := by omega
    have h2 : k₂ % 2 = 0 ∨ k₂ % 2 = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> cases x <;> simp [hmod, h1, h2]
  one_act := fun x => by cases x <;> rfl

/-! ## Main Theorem (`OMA.S_mo_419793.main`) -/

theorem main :
    -- 1. Split Amitsur acyclicity: a section s : B → A yields a contracting homotopy & exactness
    (∀ (A : CommRing) (B : Alg A) (M : Mod A),
      HasAlgSection B →
      (∃ h : ∀ n : Nat, ModHom (amitsurObj B M (n + 1)) (amitsurObj B M n),
        (∀ m, (h 0).toFun ((amitsurDiff B M 0).toFun m) = m) ∧
        (∀ n x,
          (amitsurObj B M (n + 1)).add
            ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun x))
            ((amitsurDiff B M n).toFun ((h n).toFun x)) = x)) ∧
      (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
      (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1)))) ∧
    -- 2. Faithfully flat descent: Amitsur complex exactness & fpqc descent of module morphisms
    (∀ (A : CommRing) (B : Alg A),
      IsFaithfullyFlat B →
      (∀ (M : Mod A),
        (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
        (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1)))) ∧
      (∀ (M N : Mod A) (g : ModHom (ModTensor A M B.toMod) (ModTensor A N B.toMod)),
        IsBLinear g →
        (∀ m : M.Carrier,
          (amitsurCoface B N 1 ⟨0, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one)) =
          (amitsurCoface B N 1 ⟨1, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one))) →
        ∃ f : ModHom M N, modTensorMap f (ModHom.id B.toMod) = g ∧
          ∀ f' : ModHom M N, modTensorMap f' (ModHom.id B.toMod) = g → f' = f)) ∧
    -- 3. Formal consequence for affine Zariski coverings:
    --    ProdLocAlg is faithfully flat, Amitsur ≅ Čech as cochain complexes, and Čech cohomology vanishes
    (∀ (A : CommRing) (k : Nat) (f : Fin k → A.Carrier),
      IsUnitCovering f →
      IsFaithfullyFlat (ProdLocAlg A f) ∧
      (∀ (M : Mod A),
        (∃ Φ : ∀ n : Nat, ModHom (amitsurObj (ProdLocAlg A f) M n) (cechObj A f M n),
          (∀ n, IsModIso (Φ n)) ∧
          (∀ n x, (Φ (n + 1)).toFun ((amitsurDiff (ProdLocAlg A f) M n).toFun x) =
                  (cechDiff A f M n).toFun ((Φ n).toFun x))) ∧
        (∀ m₁ m₂, (cechDiff A f M 0).toFun m₁ = (cechDiff A f M 0).toFun m₂ → m₁ = m₂) ∧
        (∀ n : Nat, IsModExactAt (cechDiff A f M n) (cechDiff A f M (n + 1))))) ∧
    -- 4. Necessity of faithfulness: ℤ → ℤ[1/2] is flat, not faithfully flat, and fails exactness on ℤ/2ℤ
    (IsFlat (LocAlg IntRing (2 : Int)) ∧
      ¬ IsFaithfullyFlat (LocAlg IntRing (2 : Int)) ∧
      ¬ IsZeroMod ZMod2 ∧
      IsZeroMod (ModTensor IntRing ZMod2 (LocAlg IntRing (2 : Int)).toMod) ∧
      ¬ (∀ m₁ m₂ : ZMod2.Carrier,
        (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₁ =
        (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₂ → m₁ = m₂)) := by
  sorry

end OMA.S_mo_419793
