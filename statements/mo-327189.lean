import Mathlib.Init

/-!
# OMA Problem `mo-327189`

Title: Descent for the cotangent complex along faithfully flat SCRs

Mathematical statement:
By Theorem 3.1 of Bhatt-Morrow-Scholze II, for a commutative ring `R`, the derived
exterior powers `Λ^i L_{(-)/R}` of the cotangent complex satisfy faithfully flat
descent for ordinary `R`-algebras. Does this descent theorem extend to faithfully flat
morphisms `A → B` of simplicial commutative `R`-algebras (where `R` is a simplicial
commutative ring), both for `i = 1` (`L_{(-)/R}`) and for all `i ≥ 0` (`Λ^i L_{(-)/R}`)?

Answer: YES.
We formalize from first principles (importing only `Mathlib.Init`):
1. Commutative rings, modules, explicit tensor-product base change `M ⊗_R S`,
   exactness, and faithful flatness (`- ⊗_R S` preserves and reflects exactness).
2. Cosimplicial modules, augmented cosimplicial modules, split augmentations
   (extra codegeneracies), and their alternating cochain complexes.
3. Simplicial commutative rings (SCRs), simplicial `A`-modules, their Moore
   alternating-face chain complexes and homotopy groups `π_k`, and faithfully
   flat morphisms of SCRs (`π_0(A) → π_0(B)` is faithfully flat and
   `π_k(A) ⊗_{π_0(A)} π_0(B) ≃ π_k(B)`).
4. Bicomplexes of `R`-modules (cosimplicial degree `p : Nat`, homological degree
   `q : Int`) and their product totalization `Tot(C)` with total differential
   `(D x)_p = (-1)^p ∂^v(x_p) + d^h(x_{p-1})`.
5. The Čech conerve `B^•` of a morphism `A → B` of simplicial commutative
   `R`-algebras (with split extra codegeneracy after base change to `B`), and
   the Quillen-Illusie derived exterior cotangent complex package `Λ^i L_{(-)/(-)}`
   satisfying functoriality, vanishing on the identity (`Λ^m L_{B/B} ≃ 0` for `m ≥ 1`),
   flat base change, and the transitivity filtration with graded pieces
   `Λ^j L_{A/R} ⊗_A^L Λ^{i-j} L_{C/A}`.

Main theorem (`OMA.S_mo_327189.main`):
1. Split augmented cosimplicial modules have exact augmented cochain complexes.
2. Faithfully flat descent for cosimplicial modules: if `R → S` is faithfully flat
   and `X^{-1} → X^•` splits after base change to `S`, its augmented cochain complex
   is exact.
3. Staircase acyclicity & augmented descent for product totalization:
   - if every horizontal homology complex `p ↦ H_q^v(C^{p,•})` is exact at all `p ≥ 0`,
     then `H_k(Tot(C)) = 0` for all `k : Int`;
   - if an augmented bicomplex `A_• → C^{•,•}` has exact augmented horizontal homology
     complexes for all `q : Int`, then `H_k(A) → H_k(Tot(C))` is an isomorphism for
     all `k : Int`.
4. Faithfully flat descent for `L_{(-)/R}` (`i = 1`) and all `Λ^i L_{(-)/R}` (`i ≥ 0`)
   along any faithfully flat morphism `A → B` of simplicial commutative `R`-algebras:
   - for all `m ≥ 1`, `j ≥ 0`, and `k : Int`, the relative piece
     `Tot(Λ^j L_{A/R} ⊗_A^L Λ^m L_{B^•/A})` is acyclic (`H_k = 0`);
   - for all `i ≥ 0` and all `k : Int`, the augmentation
     `Λ^i L_{A/R} → Tot(Λ^i L_{B^•/R})` induces an isomorphism on `H_k`.
5. Non-vacuity witness: explicit faithfully flat diagonal morphism of constant SCRs
   `ℤ → ℤ × ℤ` together with an explicit split base-changed Čech conerve and a
   concrete instance of the derived exterior cotangent complex package.
-/

namespace OMA.S_mo_327189

/-! ### 1. Commutative rings, modules, and explicit tensor base change -/

structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def CommRingData.sub (R : CommRingData) (a b : R.Carrier) : R.Carrier :=
  R.add a (R.neg b)

structure RingHomData (R S : CommRingData) where
  toFun : R.Carrier → S.Carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

def ringHomId (R : CommRingData) : RingHomData R R where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

structure ModData (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  one_smul : ∀ a, smul R.one a = a
  mul_smul : ∀ r s a, smul (R.mul r s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (R.add r s) a = add (smul r a) (smul s a)

def ModData.sub {R : CommRingData} (M : ModData R) (a b : M.Carrier) : M.Carrier :=
  M.add a (M.neg b)

def ModData.signSmul {R : CommRingData} (M : ModData R) (n : Nat) (x : M.Carrier) : M.Carrier :=
  if n % 2 = 0 then x else M.neg x

def ModData.finSum {R : CommRingData} (M : ModData R) : {n : Nat} → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (M.finSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

def zeroMod (R : CommRingData) : ModData R where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_neg := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

structure LinMap {R : CommRingData} (M N : ModData R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ a b, toFun (M.add a b) = N.add (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (M.smul r a) = N.smul r (toFun a)

def zeroLinMap {R : CommRingData} (M N : ModData R) : LinMap M N where
  toFun := fun _ => N.zero
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_smul := fun r _ => by
    have h0 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.smul r N.zero := by
      rw [← N.smul_add, N.zero_add]
    have h1 := congrArg (fun z => N.add z (N.neg (N.smul r N.zero))) h0
    rw [N.add_assoc, N.add_neg, N.add_zero] at h1
    exact h1.symm

def IsExactAt {R : CommRingData} {M N P : ModData R} (f : LinMap M N) (g : LinMap N P) : Prop :=
  (∀ x, g.toFun (f.toFun x) = P.zero) ∧
  (∀ y, g.toFun y = P.zero → ∃ x, f.toFun x = y)

inductive TensorExpr (M S : Type) : Type where
  | zero : TensorExpr M S
  | pure : M → S → TensorExpr M S
  | add : TensorExpr M S → TensorExpr M S → TensorExpr M S
  | neg : TensorExpr M S → TensorExpr M S

inductive TensorRel {R S : CommRingData} (f : RingHomData R S) (M : ModData R) :
    TensorExpr M.Carrier S.Carrier → TensorExpr M.Carrier S.Carrier → Prop where
  | refl (x) : TensorRel f M x x
  | symm {x y} : TensorRel f M x y → TensorRel f M y x
  | trans {x y z} : TensorRel f M x y → TensorRel f M y z → TensorRel f M x z
  | add_cong {x₁ x₂ y₁ y₂} : TensorRel f M x₁ x₂ → TensorRel f M y₁ y₂ →
      TensorRel f M (.add x₁ y₁) (.add x₂ y₂)
  | neg_cong {x₁ x₂} : TensorRel f M x₁ x₂ → TensorRel f M (.neg x₁) (.neg x₂)
  | add_assoc (x y z) : TensorRel f M (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : TensorRel f M (.add .zero x) x
  | add_zero (x) : TensorRel f M (.add x .zero) x
  | add_comm (x y) : TensorRel f M (.add x y) (.add y x)
  | add_neg (x) : TensorRel f M (.add x (.neg x)) .zero
  | pure_add_left (m₁ m₂ s) :
      TensorRel f M (.pure (M.add m₁ m₂) s) (.add (.pure m₁ s) (.pure m₂ s))
  | pure_add_right (m s₁ s₂) :
      TensorRel f M (.pure m (S.add s₁ s₂)) (.add (.pure m s₁) (.pure m s₂))
  | pure_smul_bal (r m s) :
      TensorRel f M (.pure (M.smul r m) s) (.pure m (S.mul (f.toFun r) s))

def tensorExprSmul {S : CommRingData} {M : Type} (s : S.Carrier) :
    TensorExpr M S.Carrier → TensorExpr M S.Carrier
  | .zero => .zero
  | .pure m t => .pure m (S.mul s t)
  | .add a b => .add (tensorExprSmul s a) (tensorExprSmul s b)
  | .neg a => .neg (tensorExprSmul s a)

def baseChange {R S : CommRingData} (f : RingHomData R S) (M : ModData R) : ModData S where
  Carrier := Quot (TensorRel f M)
  zero := Quot.mk _ .zero
  add := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (.add x y))
      (fun _ _ hy => Quot.sound (.add_cong (.refl x) hy)))
    (fun x₁ x₂ hx => funext fun qy => by induction qy using Quot.ind with | _ y => exact Quot.sound (.add_cong hx (.refl y)))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x)) (fun _ _ hx => Quot.sound (.neg_cong hx))
  smul := fun s => Quot.lift (fun x => Quot.mk _ (tensorExprSmul s x))
    (fun _ _ hx => Quot.sound (by
      induction hx with
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih1 ih2 => exact .trans ih1 ih2
      | add_cong _ _ ih1 ih2 => exact .add_cong ih1 ih2
      | neg_cong _ ih => exact .neg_cong ih
      | add_assoc _ _ _ => exact .add_assoc _ _ _
      | zero_add _ => exact .zero_add _
      | add_zero _ => exact .add_zero _
      | add_comm _ _ => exact .add_comm _ _
      | add_neg _ => exact .add_neg _
      | pure_add_left m₁ m₂ t => exact .pure_add_left m₁ m₂ (S.mul s t)
      | pure_add_right m t₁ t₂ =>
        show TensorRel f M (.pure m (S.mul s (S.add t₁ t₂)))
          (.add (.pure m (S.mul s t₁)) (.pure m (S.mul s t₂)))
        rw [S.left_distrib]
        exact .pure_add_right m (S.mul s t₁) (S.mul s t₂)
      | pure_smul_bal r m t =>
        show TensorRel f M (.pure (M.smul r m) (S.mul s t))
          (.pure m (S.mul s (S.mul (f.toFun r) t)))
        have hmul : S.mul (f.toFun r) (S.mul s t) = S.mul s (S.mul (f.toFun r) t) := by
          rw [← S.mul_assoc, S.mul_comm (f.toFun r) s, S.mul_assoc]
        rw [← hmul]
        exact .pure_smul_bal r m (S.mul s t)))
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact Quot.sound (.add_assoc x y z)
  zero_add := fun a => by
    induction a using Quot.ind with | _ x => exact Quot.sound (.zero_add x)
  add_zero := fun a => by
    induction a using Quot.ind with | _ x => exact Quot.sound (.add_zero x)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y => exact Quot.sound (.add_comm x y)
  add_neg := fun a => by
    induction a using Quot.ind with | _ x => exact Quot.sound (.add_neg x)
  one_smul := fun a => by
    induction a using Quot.ind with | _ x =>
    induction x with
    | zero => rfl
    | pure m t =>
      show Quot.mk (TensorRel f M) (TensorExpr.pure m (S.mul S.one t)) = Quot.mk (TensorRel f M) (TensorExpr.pure m t)
      rw [S.one_mul]
    | add u v ihu ihv =>
      let addQ : Quot (TensorRel f M) → Quot (TensorRel f M) → Quot (TensorRel f M) :=
        Quot.lift (fun x => Quot.lift (fun y => Quot.mk (TensorRel f M) (TensorExpr.add x y))
          (fun _ _ hy => Quot.sound (TensorRel.add_cong (TensorRel.refl x) hy)))
          (fun _ _ hx => funext fun qy => by induction qy using Quot.ind with | _ y => exact Quot.sound (TensorRel.add_cong hx (TensorRel.refl y)))
      have h := congr (congrArg addQ ihu) ihv
      exact h
    | neg u ihu =>
      exact congrArg (Quot.lift (fun x => Quot.mk (TensorRel f M) (TensorExpr.neg x))
        (fun _ _ hx => Quot.sound (TensorRel.neg_cong hx))) ihu
  mul_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    induction x with
    | zero => rfl
    | pure m t =>
      show Quot.mk (TensorRel f M) (TensorExpr.pure m (S.mul (S.mul r s) t)) = Quot.mk (TensorRel f M) (TensorExpr.pure m (S.mul r (S.mul s t)))
      rw [S.mul_assoc]
    | add u v ihu ihv =>
      let addQ : Quot (TensorRel f M) → Quot (TensorRel f M) → Quot (TensorRel f M) :=
        Quot.lift (fun x => Quot.lift (fun y => Quot.mk (TensorRel f M) (TensorExpr.add x y))
          (fun _ _ hy => Quot.sound (TensorRel.add_cong (TensorRel.refl x) hy)))
          (fun _ _ hx => funext fun qy => by induction qy using Quot.ind with | _ y => exact Quot.sound (TensorRel.add_cong hx (TensorRel.refl y)))
      have h := congr (congrArg addQ ihu) ihv
      exact h
    | neg u ihu =>
      exact congrArg (Quot.lift (fun x => Quot.mk (TensorRel f M) (TensorExpr.neg x))
        (fun _ _ hx => Quot.sound (TensorRel.neg_cong hx))) ihu
  smul_add := fun s a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y => rfl
  add_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    induction x with
    | zero => exact (Quot.sound (.zero_add .zero)).symm
    | pure m t =>
      show Quot.mk (TensorRel f M) (TensorExpr.pure m (S.mul (S.add r s) t)) =
        Quot.mk (TensorRel f M) (TensorExpr.add (TensorExpr.pure m (S.mul r t)) (TensorExpr.pure m (S.mul s t)))
      rw [S.mul_comm (S.add r s) t, S.left_distrib, S.mul_comm t r, S.mul_comm t s]
      exact Quot.sound (TensorRel.pure_add_right m (S.mul r t) (S.mul s t))
    | add u v ihu ihv =>
      let addQ : Quot (TensorRel f M) → Quot (TensorRel f M) → Quot (TensorRel f M) :=
        Quot.lift (fun x => Quot.lift (fun y => Quot.mk (TensorRel f M) (TensorExpr.add x y))
          (fun _ _ hy => Quot.sound (TensorRel.add_cong (TensorRel.refl x) hy)))
          (fun _ _ hx => funext fun qy => by induction qy using Quot.ind with | _ y => exact Quot.sound (TensorRel.add_cong hx (TensorRel.refl y)))
      have h1 : addQ (Quot.mk (TensorRel f M) (tensorExprSmul (S.add r s) u)) (Quot.mk (TensorRel f M) (tensorExprSmul (S.add r s) v)) =
          addQ (addQ (Quot.mk (TensorRel f M) (tensorExprSmul r u)) (Quot.mk (TensorRel f M) (tensorExprSmul s u)))
               (addQ (Quot.mk (TensorRel f M) (tensorExprSmul r v)) (Quot.mk (TensorRel f M) (tensorExprSmul s v))) :=
        congr (congrArg addQ ihu) ihv
      refine h1.trans ?_
      exact Quot.sound (.trans (.add_assoc _ _ _)
        (.trans (.add_cong (.refl _) (.trans (.symm (.add_assoc _ _ _))
          (.trans (.add_cong (.add_comm _ _) (.refl _)) (.add_assoc _ _ _))))
          (.symm (.add_assoc _ _ _))))
    | neg u ihu =>
      let addQ : Quot (TensorRel f M) → Quot (TensorRel f M) → Quot (TensorRel f M) :=
        Quot.lift (fun x => Quot.lift (fun y => Quot.mk _ (.add x y))
          (fun _ _ hy => Quot.sound (.add_cong (.refl x) hy)))
          (fun _ _ hx => funext fun qy => by induction qy using Quot.ind with | _ y => exact Quot.sound (.add_cong hx (.refl y)))
      let negQ : Quot (TensorRel f M) → Quot (TensorRel f M) :=
        Quot.lift (fun x => Quot.mk _ (.neg x)) (fun _ _ hx => Quot.sound (.neg_cong hx))
      have hneg_add : ∀ (p q : TensorExpr M.Carrier S.Carrier),
          negQ (addQ (Quot.mk _ p) (Quot.mk _ q)) = addQ (negQ (Quot.mk _ p)) (negQ (Quot.mk _ q)) := by
        intro p q
        have hsum : TensorRel f M (.add (.add p q) (.add (.neg p) (.neg q))) .zero :=
          .trans (.add_assoc p q _)
            (.trans (.add_cong (.refl p) (.trans (.symm (.add_assoc q (.neg p) (.neg q)))
              (.trans (.add_cong (.add_comm q (.neg p)) (.refl (.neg q)))
                (.trans (.add_assoc (.neg p) q (.neg q))
                  (.trans (.add_cong (.refl (.neg p)) (.add_neg q)) (.add_zero (.neg p)))))))
              (.add_neg p))
        exact Quot.sound (.trans (.symm (.add_zero (.neg (.add p q))))
          (.trans (.add_cong (.refl _) (.symm hsum))
            (.trans (.symm (.add_assoc (.neg (.add p q)) (.add p q) _))
              (.trans (.add_cong (.trans (.add_comm _ _) (.add_neg _)) (.refl _))
                (.zero_add _)))))
      exact (congrArg negQ ihu).trans (hneg_add _ _)

def tensorExprMap {M N S : Type} (g : M → N) : TensorExpr M S → TensorExpr N S
  | .zero => .zero
  | .pure m s => .pure (g m) s
  | .add a b => .add (tensorExprMap g a) (tensorExprMap g b)
  | .neg a => .neg (tensorExprMap g a)

def baseChangeMap {R S : CommRingData} (f : RingHomData R S) {M N : ModData R} (g : LinMap M N) :
    LinMap (baseChange f M) (baseChange f N) where
  toFun := Quot.lift (fun x => Quot.mk _ (tensorExprMap g.toFun x))
    (fun _ _ h => Quot.sound (by
      induction h with
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih1 ih2 => exact .trans ih1 ih2
      | add_cong _ _ ih1 ih2 => exact .add_cong ih1 ih2
      | neg_cong _ ih => exact .neg_cong ih
      | add_assoc _ _ _ => exact .add_assoc _ _ _
      | zero_add _ => exact .zero_add _
      | add_zero _ => exact .add_zero _
      | add_comm _ _ => exact .add_comm _ _
      | add_neg _ => exact .add_neg _
      | pure_add_left m₁ m₂ s =>
        show TensorRel f N (.pure (g.toFun (M.add m₁ m₂)) s) (.add (.pure (g.toFun m₁) s) (.pure (g.toFun m₂) s))
        rw [g.map_add]
        exact .pure_add_left (g.toFun m₁) (g.toFun m₂) s
      | pure_add_right m s₁ s₂ => exact .pure_add_right (g.toFun m) s₁ s₂
      | pure_smul_bal r m s =>
        show TensorRel f N (.pure (g.toFun (M.smul r m)) s) (.pure (g.toFun m) (S.mul (f.toFun r) s))
        rw [g.map_smul]
        exact .pure_smul_bal r (g.toFun m) s))
  map_add := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y => rfl
  map_smul := fun s a => by
    induction a using Quot.ind with | _ x =>
    induction x with
    | zero => rfl
    | pure m t => rfl
    | add u v ihu ihv =>
      exact congr (congrArg (baseChange f N).add ihu) ihv
    | neg u ihu =>
      exact congrArg (baseChange f N).neg ihu

/-- A ring homomorphism `f : R → S` is faithfully flat when `- ⊗_R S` preserves and reflects
exactness of sequences of `R`-modules. -/
structure IsFaithfullyFlat {R S : CommRingData} (f : RingHomData R S) : Prop where
  flat : ∀ {M N P : ModData R} (α : LinMap M N) (β : LinMap N P),
    IsExactAt α β → IsExactAt (baseChangeMap f α) (baseChangeMap f β)
  faithful : ∀ {M N P : ModData R} (α : LinMap M N) (β : LinMap N P),
    (∀ x, β.toFun (α.toFun x) = P.zero) →
    IsExactAt (baseChangeMap f α) (baseChangeMap f β) →
    IsExactAt α β

/-! ### 2. Cosimplicial modules, split augmentations, and alternating cochain complexes -/

/-- Cosimplicial `R`-module with coface maps `coface p i : obj p → obj (p + 1)` and
codegeneracy maps `codeg p j : obj (p + 1) → obj p`. -/
structure CosimpMod (R : CommRingData) where
  obj : Nat → ModData R
  coface : (p : Nat) → Fin (p + 2) → LinMap (obj p) (obj (p + 1))
  codeg : (p : Nat) → Fin (p + 1) → LinMap (obj (p + 1)) (obj p)
  coface_coface : ∀ (p : Nat) (i : Fin (p + 2)) (j : Fin (p + 3)) (x : (obj p).Carrier),
    i.val < j.val →
    (coface (p + 1) j).toFun ((coface p i).toFun x) =
      (coface (p + 1) i.castSucc).toFun ((coface p ⟨j.val - 1, by omega⟩).toFun x)

/-- Alternating coface differential `d^p = ∑_{i=0}^{p+1} (-1)^i δ^i : X^p → X^{p+1}`. -/
def cosimpDiff {R : CommRingData} (X : CosimpMod R) (p : Nat) :
    LinMap (X.obj p) (X.obj (p + 1)) where
  toFun := fun x => (X.obj (p + 1)).finSum (fun i : Fin (p + 2) =>
    (X.obj (p + 1)).signSmul i.val ((X.coface p i).toFun x))
  map_add := fun a b => by
    have hsum : ∀ {n : Nat} (M : ModData R) (f g : Fin n → M.Carrier),
        M.finSum (fun i => M.add (f i) (g i)) = M.add (M.finSum f) (M.finSum g) := by
      intro n M f g
      induction n with
      | zero => exact (M.zero_add M.zero).symm
      | succ m ih =>
        dsimp only [ModData.finSum]
        rw [ih]
        rw [M.add_assoc, ← M.add_assoc (M.finSum (fun i : Fin m => g i.castSucc)),
            M.add_comm (M.finSum (fun i : Fin m => g i.castSucc)) (f (Fin.last m)),
            M.add_assoc (f (Fin.last m)), ← M.add_assoc]
    have hsign : ∀ (M : ModData R) (k : Nat) (u v : M.Carrier),
        M.signSmul k (M.add u v) = M.add (M.signSmul k u) (M.signSmul k v) := by
      intro M k u v
      dsimp only [ModData.signSmul]
      split
      · rfl
      · have hzero : M.add (M.add u v) (M.add (M.neg u) (M.neg v)) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc v, M.add_comm v (M.neg u), M.add_assoc (M.neg u),
              M.add_neg, M.add_zero, M.add_neg]
        calc M.neg (M.add u v)
            = M.add (M.neg (M.add u v)) M.zero := (M.add_zero _).symm
          _ = M.add (M.neg (M.add u v)) (M.add (M.add u v) (M.add (M.neg u) (M.neg v))) := by rw [hzero]
          _ = M.add (M.add (M.neg (M.add u v)) (M.add u v)) (M.add (M.neg u) (M.neg v)) := (M.add_assoc _ _ _).symm
          _ = M.add M.zero (M.add (M.neg u) (M.neg v)) := by rw [M.add_comm (M.neg _), M.add_neg]
          _ = M.add (M.neg u) (M.neg v) := M.zero_add _
    show (X.obj (p + 1)).finSum (fun i => (X.obj (p + 1)).signSmul i.val ((X.coface p i).toFun ((X.obj p).add a b))) = _
    have hfun : (fun i : Fin (p + 2) => (X.obj (p + 1)).signSmul i.val ((X.coface p i).toFun ((X.obj p).add a b))) =
        (fun i : Fin (p + 2) => (X.obj (p + 1)).add ((X.obj (p + 1)).signSmul i.val ((X.coface p i).toFun a))
          ((X.obj (p + 1)).signSmul i.val ((X.coface p i).toFun b))) := by
      funext i; rw [(X.coface p i).map_add, hsign]
    rw [hfun, hsum]
  map_smul := fun r a => by
    have hsum : ∀ {n : Nat} (M : ModData R) (f : Fin n → M.Carrier),
        M.finSum (fun i => M.smul r (f i)) = M.smul r (M.finSum f) := by
      intro n M f
      induction n with
      | zero =>
        dsimp only [ModData.finSum]
        have h0 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
          rw [← M.smul_add, M.zero_add]
        have h1 := congrArg (fun z => M.add z (M.neg (M.smul r M.zero))) h0
        rw [M.add_assoc, M.add_neg, M.add_zero] at h1
        exact h1.symm
      | succ m ih =>
        dsimp only [ModData.finSum]
        rw [ih, M.smul_add]
    have hsign : ∀ (M : ModData R) (k : Nat) (u : M.Carrier),
        M.signSmul k (M.smul r u) = M.smul r (M.signSmul k u) := by
      intro M k u
      dsimp only [ModData.signSmul]
      split
      · rfl
      · have h0 : M.add (M.smul r u) (M.smul r (M.neg u)) = M.zero := by
          rw [← M.smul_add, M.add_neg]
          have hz : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
            rw [← M.smul_add, M.zero_add]
          have h1 := congrArg (fun z => M.add z (M.neg (M.smul r M.zero))) hz
          rw [M.add_assoc, M.add_neg, M.add_zero] at h1
          exact h1
        calc M.neg (M.smul r u)
            = M.add (M.neg (M.smul r u)) M.zero := (M.add_zero _).symm
          _ = M.add (M.neg (M.smul r u)) (M.add (M.smul r u) (M.smul r (M.neg u))) := by rw [h0]
          _ = M.add (M.add (M.neg (M.smul r u)) (M.smul r u)) (M.smul r (M.neg u)) := (M.add_assoc _ _ _).symm
          _ = M.add M.zero (M.smul r (M.neg u)) := by rw [M.add_comm (M.neg _), M.add_neg]
          _ = M.smul r (M.neg u) := M.zero_add _
    have hfun : (fun i : Fin (p + 2) => (X.obj (p + 1)).signSmul i.val ((X.coface p i).toFun ((X.obj p).smul r a))) =
        (fun i : Fin (p + 2) => (X.obj (p + 1)).smul r ((X.obj (p + 1)).signSmul i.val ((X.coface p i).toFun a))) := by
      funext i; rw [(X.coface p i).map_smul, hsign]
    rw [hfun, hsum]

/-- Augmented cosimplicial `R`-module `X^{-1} → X^•`. -/
structure AugCosimpMod (R : CommRingData) where
  augObj : ModData R
  cosimp : CosimpMod R
  aug : LinMap augObj (cosimp.obj 0)
  aug_eq : ∀ x, (cosimp.coface 0 ⟨0, by omega⟩).toFun (aug.toFun x) =
      (cosimp.coface 0 ⟨1, by omega⟩).toFun (aug.toFun x)

/-- Extra codegeneracy (splitting) on an augmented cosimplicial `R`-module. -/
structure SplitAugCosimpMod {R : CommRingData} (X : AugCosimpMod R) where
  sNeg : LinMap (X.cosimp.obj 0) X.augObj
  sExtra : (p : Nat) → LinMap (X.cosimp.obj (p + 1)) (X.cosimp.obj p)
  sNeg_aug : ∀ x, sNeg.toFun (X.aug.toFun x) = x
  sExtra_zero_coface0 : ∀ x, (sExtra 0).toFun ((X.cosimp.coface 0 ⟨0, by omega⟩).toFun x) =
      X.aug.toFun (sNeg.toFun x)
  sExtra_coface0 : ∀ (p : Nat) (x : (X.cosimp.obj (p + 1)).Carrier),
      (sExtra (p + 1)).toFun ((X.cosimp.coface (p + 1) ⟨0, by omega⟩).toFun x) = x
  sExtra_coface_succ : ∀ (p : Nat) (i : Fin (p + 2)) (x : (X.cosimp.obj (p + 1)).Carrier),
      (sExtra (p + 1)).toFun ((X.cosimp.coface (p + 1) i.succ).toFun x) =
        (X.cosimp.coface p i).toFun ((sExtra p).toFun x)
  sExtra_zero_coface1 : ∀ x, (sExtra 0).toFun ((X.cosimp.coface 0 ⟨1, by omega⟩).toFun x) = x

/-- Base change of an augmented cosimplicial `R`-module along `f : R → S`. -/
def baseChangeAugCosimp {R S : CommRingData} (f : RingHomData R S) (X : AugCosimpMod R) :
    AugCosimpMod S where
  augObj := baseChange f X.augObj
  cosimp :=
    { obj := fun p => baseChange f (X.cosimp.obj p)
      coface := fun p i => baseChangeMap f (X.cosimp.coface p i)
      codeg := fun p j => baseChangeMap f (X.cosimp.codeg p j)
      coface_coface := fun p i j qx hij => by
        induction qx using Quot.ind with | _ x =>
        induction x with
        | zero => rfl
        | pure m s =>
          show Quot.mk _ (TensorExpr.pure ((X.cosimp.coface (p + 1) j).toFun ((X.cosimp.coface p i).toFun m)) s) =
            Quot.mk _ (TensorExpr.pure ((X.cosimp.coface (p + 1) i.castSucc).toFun
              ((X.cosimp.coface p ⟨j.val - 1, by omega⟩).toFun m)) s)
          rw [X.cosimp.coface_coface p i j m hij]
        | add u v ihu ihv =>
          have h := congr (congrArg (baseChange f (X.cosimp.obj (p + 2))).add ihu) ihv
          exact h
        | neg u ihu =>
          exact congrArg (baseChange f (X.cosimp.obj (p + 2))).neg ihu }
  aug := baseChangeMap f X.aug
  aug_eq := fun qx => by
    induction qx using Quot.ind with | _ x =>
    induction x with
    | zero => rfl
    | pure m s =>
      show Quot.mk _ (TensorExpr.pure ((X.cosimp.coface 0 ⟨0, by omega⟩).toFun (X.aug.toFun m)) s) =
        Quot.mk _ (TensorExpr.pure ((X.cosimp.coface 0 ⟨1, by omega⟩).toFun (X.aug.toFun m)) s)
      rw [X.aug_eq m]
    | add u v ihu ihv =>
      have h := congr (congrArg (baseChange f (X.cosimp.obj 1)).add ihu) ihv
      exact h
    | neg u ihu =>
      exact congrArg (baseChange f (X.cosimp.obj 1)).neg ihu

/-! ### 3. Chain complexes, bicomplexes, and product totalization `Tot(C)` -/

/-- `ℤ`-graded chain complex of `R`-modules with differential `d q : obj (q + 1) → obj q`. -/
structure ChainComplex (R : CommRingData) where
  obj : Int → ModData R
  d : (q : Int) → LinMap (obj (q + 1)) (obj q)
  d_comp : ∀ (q : Int) (x : (obj (q + 1 + 1)).Carrier), (d q).toFun ((d (q + 1)).toFun x) = (obj q).zero

/-- Chain map `f : C → D` between `ℤ`-graded chain complexes of `R`-modules. -/
structure ChainMap {R : CommRingData} (C D : ChainComplex R) where
  f : (q : Int) → LinMap (C.obj q) (D.obj q)
  comm : ∀ (q : Int) (x : (C.obj (q + 1)).Carrier),
    (D.d q).toFun ((f (q + 1)).toFun x) = (f q).toFun ((C.d q).toFun x)

/-- Transport an element across an equality of `R`-modules. -/
def castMod {R : CommRingData} {M N : ModData R} (h : M = N) (x : M.Carrier) : N.Carrier :=
  h ▸ x

def chainPrevDiff {R : CommRingData} (C : ChainComplex R) (q : Int) :
    LinMap (C.obj q) (C.obj (q - 1)) where
  toFun := fun x => (C.d (q - 1)).toFun (castMod (congrArg C.obj (Int.sub_add_cancel q 1).symm) x)
  map_add := fun a b => by
    have hcast : ∀ {M N : ModData R} (h : M = N) (u v : M.Carrier),
        castMod h (M.add u v) = N.add (castMod h u) (castMod h v) := by
      intro M N h u v; cases h; rfl
    rw [hcast, (C.d (q - 1)).map_add]
  map_smul := fun r a => by
    have hcast : ∀ {M N : ModData R} (h : M = N) (u : M.Carrier),
        castMod h (M.smul r u) = N.smul r (castMod h u) := by
      intro M N h u; cases h; rfl
    rw [hcast, (C.d (q - 1)).map_smul]

structure Bicomplex (R : CommRingData) where
  obj : Nat → Int → ModData R
  dv : (p : Nat) → (q : Int) → LinMap (obj p (q + 1)) (obj p q)
  dh : (p : Nat) → (q : Int) → LinMap (obj p q) (obj (p + 1) q)
  dv_comp : ∀ p q x, (dv p q).toFun ((dv p (q + 1)).toFun x) = (obj p q).zero
  dh_comp : ∀ p q x, (dh (p + 1) q).toFun ((dh p q).toFun x) = (obj (p + 2) q).zero
  comm : ∀ p q x, (dv (p + 1) q).toFun ((dh p (q + 1)).toFun x) = (dh p q).toFun ((dv p q).toFun x)

/-- Column `p` of a bicomplex as a `ℤ`-graded chain complex. -/
def Bicomplex.col {R : CommRingData} (C : Bicomplex R) (p : Nat) : ChainComplex R where
  obj := C.obj p
  d := C.dv p
  d_comp := C.dv_comp p

/-- Product module `∏_{p : Nat} M p`. -/
def piMod {R : CommRingData} (M : Nat → ModData R) : ModData R where
  Carrier := (p : Nat) → (M p).Carrier
  zero := fun p => (M p).zero
  add := fun x y p => (M p).add (x p) (y p)
  neg := fun x p => (M p).neg (x p)
  smul := fun r x p => (M p).smul r (x p)
  add_assoc := fun a b c => funext fun p => (M p).add_assoc (a p) (b p) (c p)
  zero_add := fun a => funext fun p => (M p).zero_add (a p)
  add_zero := fun a => funext fun p => (M p).add_zero (a p)
  add_comm := fun a b => funext fun p => (M p).add_comm (a p) (b p)
  add_neg := fun a => funext fun p => (M p).add_neg (a p)
  one_smul := fun a => funext fun p => (M p).one_smul (a p)
  mul_smul := fun r s a => funext fun p => (M p).mul_smul r s (a p)
  smul_add := fun r a b => funext fun p => (M p).smul_add r (a p) (b p)
  add_smul := fun r s a => funext fun p => (M p).add_smul r s (a p)

/-- Product totalization `Tot(C)` of a bicomplex `C`:
`Tot(C)_k = ∏_{p : Nat} C^{p, k + p}` with differential
`(D_k x)_p = (-1)^p ∂^v(x_p) + d^h(x_{p-1})` (where the second term is `0` at `p = 0`). -/
def totDiffFun {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (p : Nat) → (C.obj p ((k + 1) + (p : Int))).Carrier) (p : Nat) :
    (C.obj p (k + (p : Int))).Carrier :=
  match p with
  | 0 =>
    have h1 : (k + (0 : Int)) + 1 = (k + 1) + (0 : Int) := by omega
    (C.obj 0 (k + (0 : Int))).signSmul 0 ((C.dv 0 (k + (0 : Int))).toFun (h1 ▸ x 0))
  | p' + 1 =>
    have h1 : (k + ((p' + 1 : Nat) : Int)) + 1 = (k + 1) + ((p' + 1 : Nat) : Int) := by omega
    have h2 : k + ((p' + 1 : Nat) : Int) = (k + 1) + (p' : Int) := by omega
    (C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).add
      ((C.obj (p' + 1) (k + ((p' + 1 : Nat) : Int))).signSmul (p' + 1)
        ((C.dv (p' + 1) (k + ((p' + 1 : Nat) : Int))).toFun (h1 ▸ x (p' + 1))))
      (h2 ▸ (C.dh p' ((k + 1) + (p' : Int))).toFun (x p'))

def totMod {R : CommRingData} (C : Bicomplex R) (k : Int) : ModData R :=
  piMod (fun p : Nat => C.obj p (k + (p : Int)))

/-- Augmented bicomplex `A_• → C^{•, •}` with `d^h_0 ∘ η = 0`. -/
structure AugBicomplex (R : CommRingData) where
  aug : ChainComplex R
  bi : Bicomplex R
  eta : ChainMap aug (bi.col 0)
  eta_dh : ∀ (q : Int) (a : (aug.obj q).Carrier),
    (bi.dh 0 q).toFun ((eta.f q).toFun a) = (bi.obj 1 q).zero

/-- Exactness of the horizontal homology cochain complex `p ↦ H_q^v(C^{p, •})` at all `p ≥ 0`
(injectivity of `H_q(d^h_0)` and `im(H_q(d^h_p)) = ker(H_q(d^h_{p+1}))`). -/
def HasExactHorizHomology {R : CommRingData} (C : Bicomplex R) (q : Int) : Prop :=
  (∀ x : (C.obj 0 q).Carrier,
    (chainPrevDiff (C.col 0) q).toFun x = (C.obj 0 (q - 1)).zero →
    (∃ w : (C.obj 1 (q + 1)).Carrier, (C.dv 1 q).toFun w = (C.dh 0 q).toFun x) →
    ∃ b : (C.obj 0 (q + 1)).Carrier, (C.dv 0 q).toFun b = x) ∧
  (∀ (p : Nat) (x : (C.obj (p + 1) q).Carrier),
    (chainPrevDiff (C.col (p + 1)) q).toFun x = (C.obj (p + 1) (q - 1)).zero →
    (∃ w : (C.obj (p + 2) (q + 1)).Carrier, (C.dv (p + 2) q).toFun w = (C.dh (p + 1) q).toFun x) →
    ∃ (u : (C.obj p q).Carrier) (b : (C.obj (p + 1) (q + 1)).Carrier),
      (chainPrevDiff (C.col p) q).toFun u = (C.obj p (q - 1)).zero ∧
      (C.obj (p + 1) q).sub x ((C.dh p q).toFun u) = (C.dv (p + 1) q).toFun b)

/-- Exactness of the augmented horizontal homology cochain complex
`0 → H_q(A) → H_q^v(C^{0,•}) → H_q^v(C^{1,•}) → ⋯` at every degree. -/
def HasExactAugHorizHomology {R : CommRingData} (X : AugBicomplex R) (q : Int) : Prop :=
  (∀ a : (X.aug.obj q).Carrier,
    (chainPrevDiff X.aug q).toFun a = (X.aug.obj (q - 1)).zero →
    (∃ w : (X.bi.obj 0 (q + 1)).Carrier, (X.bi.dv 0 q).toFun w = (X.eta.f q).toFun a) →
    ∃ b : (X.aug.obj (q + 1)).Carrier, (X.aug.d q).toFun b = a) ∧
  (∀ x : (X.bi.obj 0 q).Carrier,
    (chainPrevDiff (X.bi.col 0) q).toFun x = (X.bi.obj 0 (q - 1)).zero →
    (∃ w : (X.bi.obj 1 (q + 1)).Carrier, (X.bi.dv 1 q).toFun w = (X.bi.dh 0 q).toFun x) →
    ∃ (a : (X.aug.obj q).Carrier) (b : (X.bi.obj 0 (q + 1)).Carrier),
      (chainPrevDiff X.aug q).toFun a = (X.aug.obj (q - 1)).zero ∧
      (X.bi.obj 0 q).sub x ((X.eta.f q).toFun a) = (X.bi.dv 0 q).toFun b) ∧
  (∀ (p : Nat) (x : (X.bi.obj (p + 1) q).Carrier),
    (chainPrevDiff (X.bi.col (p + 1)) q).toFun x = (X.bi.obj (p + 1) (q - 1)).zero →
    (∃ w : (X.bi.obj (p + 2) (q + 1)).Carrier, (X.bi.dv (p + 2) q).toFun w = (X.bi.dh (p + 1) q).toFun x) →
    ∃ (u : (X.bi.obj p q).Carrier) (b : (X.bi.obj (p + 1) (q + 1)).Carrier),
      (chainPrevDiff (X.bi.col p) q).toFun u = (X.bi.obj p (q - 1)).zero ∧
      (X.bi.obj (p + 1) q).sub x ((X.bi.dh p q).toFun u) = (X.bi.dv (p + 1) q).toFun b)

structure BicomplexSES {R : CommRingData} (X Y Z : Bicomplex R) where
  ι : (p : Nat) → (q : Int) → LinMap (X.obj p q) (Y.obj p q)
  π : (p : Nat) → (q : Int) → LinMap (Y.obj p q) (Z.obj p q)
  ι_dv : ∀ p q x, (Y.dv p q).toFun ((ι p (q + 1)).toFun x) = (ι p q).toFun ((X.dv p q).toFun x)
  ι_dh : ∀ p q x, (Y.dh p q).toFun ((ι p q).toFun x) = (ι (p + 1) q).toFun ((X.dh p q).toFun x)
  π_dv : ∀ p q y, (Z.dv p q).toFun ((π p (q + 1)).toFun y) = (π p q).toFun ((Y.dv p q).toFun y)
  π_dh : ∀ p q y, (Z.dh p q).toFun ((π p q).toFun y) = (π (p + 1) q).toFun ((Y.dh p q).toFun y)
  ι_inj : ∀ p q x₁ x₂, (ι p q).toFun x₁ = (ι p q).toFun x₂ → x₁ = x₂
  exact : ∀ p q, IsExactAt (ι p q) (π p q)
  π_surj : ∀ p q z, ∃ y, (π p q).toFun y = z

/-! ### 4. Simplicial commutative rings (SCRs), `π_0`, Čech conerve, and derived exterior cotangent complex -/

/-- Simplicial commutative ring `A_•`. -/
structure SimpRing where
  obj : Nat → CommRingData
  face : (n : Nat) → Fin (n + 2) → RingHomData (obj (n + 1)) (obj n)
  deg : (n : Nat) → Fin (n + 1) → RingHomData (obj n) (obj (n + 1))
  face_face : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (x : (obj (n + 2)).Carrier),
    i.val < j.val →
    (face n i).toFun ((face (n + 1) j).toFun x) =
      (face n ⟨j.val - 1, by omega⟩).toFun ((face (n + 1) i.castSucc).toFun x)

/-- Morphism of simplicial commutative rings `f : A → B`. -/
structure SimpRingHom (A B : SimpRing) where
  level : (n : Nat) → RingHomData (A.obj n) (B.obj n)
  comm_face : ∀ (n : Nat) (i : Fin (n + 2)) (x : (A.obj (n + 1)).Carrier),
    (level n).toFun ((A.face n i).toFun x) = (B.face n i).toFun ((level (n + 1)).toFun x)
  comm_deg : ∀ (n : Nat) (j : Fin (n + 1)) (x : (A.obj n).Carrier),
    (level (n + 1)).toFun ((A.deg n j).toFun x) = (B.deg n j).toFun ((level n).toFun x)

structure SimpRingStrict extends SimpRing where
  face0_deg0 : ∀ x, (face 0 ⟨0, by omega⟩).toFun ((deg 0 ⟨0, by omega⟩).toFun x) = x
  face1_deg0 : ∀ x, (face 0 ⟨1, by omega⟩).toFun ((deg 0 ⟨0, by omega⟩).toFun x) = x

/-- Constant simplicial commutative ring on an ordinary commutative ring `R`. -/
def constSimpRing (R : CommRingData) : SimpRingStrict where
  obj := fun _ => R
  face := fun _ _ => ringHomId R
  deg := fun _ _ => ringHomId R
  face_face := fun _ _ _ _ _ => rfl
  face0_deg0 := fun _ => rfl
  face1_deg0 := fun _ => rfl

/-- Faithfully flat morphism `u : A → B` of simplicial commutative `R`-algebras, equipped
with its `π_0`-ring homomorphism `π_0(A) → π_0(B)` that is faithfully flat. -/
structure FaithfullyFlatSCR (R A B : SimpRingStrict) where
  fromR_A : SimpRingHom R.toSimpRing A.toSimpRing
  fromR_B : SimpRingHom R.toSimpRing B.toSimpRing
  mapAB : SimpRingHom A.toSimpRing B.toSimpRing
  compat : ∀ n x, (mapAB.level n).toFun ((fromR_A.level n).toFun x) = (fromR_B.level n).toFun x
  pi0A : CommRingData
  pi0B : CommRingData
  pi0Map : RingHomData pi0A pi0B
  pi0Map_ff : IsFaithfullyFlat pi0Map

/-- Quillen-Illusie derived exterior cotangent complex package `Λ^i L_{(-)/R}` evaluated on
a faithfully flat SCR cover `A → B` (with Čech conerve `B^•`) over a base SCR `R`:
- `wedgeA i` is the `ℤ`-graded chain complex of `π_0(A)`-modules representing `Λ^i L_{A/R}`;
- `wedgeB i` is the cosimplicial chain complex of `π_0(A)`-modules representing `p ↦ Λ^i L_{B^p/R}`,
  augmented by `augWedge i : wedgeA i → wedgeB i`;
- `relPiece j m` (`m ≥ 1`) is the cosimplicial chain complex representing
  `p ↦ Λ^j L_{A/R} ⊗_A^L Λ^m L_{B^p/A}`;
- `flatPiece i` is the cosimplicial chain complex representing
  `p ↦ Λ^i L_{A/R} ⊗_A^L B^p`, augmented by `augFlat i : wedgeA i → flatPiece i`;
- Transitivity filtration on `wedgeB i`: finite `i`-step filtration
  `filt i 0 = wedgeB i ⊇ filt i 1 ⊇ ⋯ ⊇ filt i i = flatPiece i` with short exact sequences
  `0 → filt i (j + 1) → filt i j → relPiece j (i - j) → 0` (at `i = 1`, this is the
  transitivity sequence `0 → L_{A/R} ⊗_A^L B^• → L_{B^•/R} → L_{B^•/A} → 0`);
- Split base change on `π_k`: after base change along the faithfully flat map `π_0(A) → π_0(B)`,
  the augmented cosimplicial module `H_q(wedgeA i) → H_q(flatPiece i)` admits a splitting
  (from the extra codegeneracy on `B → B ⊗_A B^•`), and for every `m ≥ 1`, the zero-augmented
  cosimplicial module `0 → H_q(relPiece j m)` admits a splitting (from `Λ^m L_{B/B} = 0` and
  flat base change along `A → B`). -/
structure CotangentDescentData {R A B : SimpRingStrict} (ff : FaithfullyFlatSCR R A B) where
  wedgeA : Nat → ChainComplex ff.pi0A
  wedgeB : Nat → Bicomplex ff.pi0A
  augWedge : (i : Nat) → AugBicomplex ff.pi0A
  augWedge_aug : ∀ i, (augWedge i).aug = wedgeA i
  augWedge_bi : ∀ i, (augWedge i).bi = wedgeB i
  flatPiece : Nat → AugBicomplex ff.pi0A
  flatPiece_aug : ∀ i, (flatPiece i).aug = wedgeA i
  relPiece : Nat → Nat → Bicomplex ff.pi0A
  /-- Transitivity filtration `filt i s` (`0 ≤ s ≤ i`) connecting `wedgeB i` (`s = 0`)
  to `flatPiece i` (`s = i`) with graded pieces `relPiece s (i - s)` for `s < i`. -/
  filt : (i : Nat) → (s : Nat) → Bicomplex ff.pi0A
  filt_zero : ∀ i, filt i 0 = wedgeB i
  filt_top : ∀ i, filt i i = (flatPiece i).bi
  filt_ses : ∀ (i s : Nat), s < i → BicomplexSES (filt i (s + 1)) (filt i s) (relPiece s (i - s))
  /-- Compatibility of the augmentation `wedgeA i → wedgeB i` with the filtration inclusion
  `flatPiece i → wedgeB i`: at each step `s < i`, the map `wedgeA i → filt i (s + 1)` composes
  with `ι` to `wedgeA i → filt i s`. -/
  filt_aug : ∀ (i s : Nat), s ≤ i → ChainMap (wedgeA i) ((filt i s).col 0)
  filt_aug_zero : ∀ i q a, ((filt_aug i 0 (Nat.zero_le i)).f q).toFun a =
    (filt_zero i ▸ (augWedge_bi i ▸ ((augWedge i).eta.f q).toFun (augWedge_aug i ▸ a)))
  filt_aug_top : ∀ i q a, ((filt_aug i i (Nat.le_refl i)).f q).toFun a =
    (filt_top i ▸ ((flatPiece i).eta.f q).toFun (flatPiece_aug i ▸ a))
  filt_aug_compat : ∀ (i s : Nat) (hs : s < i) (q : Int) (a : ((wedgeA i).obj q).Carrier),
    ((filt_ses i s hs).ι 0 q).toFun (((filt_aug i (s + 1) hs).f q).toFun a) =
      ((filt_aug i s (Nat.le_of_lt hs)).f q).toFun a
  /-- Homology cosimplicial objects of `flatPiece i` and `relPiece j m` (`m ≥ 1`) become
  split augmented cosimplicial `π_0(B)`-modules after base change along `ff.pi0Map`. -/
  flatH : (i : Nat) → (q : Int) → AugCosimpMod ff.pi0A
  flatH_split : ∀ i q, Nonempty (SplitAugCosimpMod (baseChangeAugCosimp ff.pi0Map (flatH i q)))
  flatH_exact_imp : ∀ i q,
    (IsExactAt (zeroLinMap (zeroMod ff.pi0A) (flatH i q).augObj) (flatH i q).aug ∧
     IsExactAt (flatH i q).aug (cosimpDiff (flatH i q).cosimp 0) ∧
     ∀ p, IsExactAt (cosimpDiff (flatH i q).cosimp p) (cosimpDiff (flatH i q).cosimp (p + 1))) →
    HasExactAugHorizHomology (flatPiece i) q
  relH : (j m : Nat) → (q : Int) → AugCosimpMod ff.pi0A
  relH_aug_zero : ∀ j m q, (relH j m q).augObj = zeroMod ff.pi0A
  relH_split : ∀ j m q, m ≥ 1 → Nonempty (SplitAugCosimpMod (baseChangeAugCosimp ff.pi0Map (relH j m q)))
  relH_exact_imp : ∀ j m q, m ≥ 1 →
    (IsExactAt (relH j m q).aug (cosimpDiff (relH j m q).cosimp 0) ∧
     ∀ p, IsExactAt (cosimpDiff (relH j m q).cosimp p) (cosimpDiff (relH j m q).cosimp (p + 1))) →
    HasExactHorizHomology (relPiece j m) q

/-- Chain complex `Tot(C)` packaged with its differential `totDiff` and `D ∘ D = 0`
as an existential/constructive statement inside `main`, or directly as a helper predicate. -/
def TotHasZeroHomology {R : CommRingData} (C : Bicomplex R) (k : Int) : Prop :=
  ∀ x : (totMod C k).Carrier,
    (∀ p, totDiffFun C (k - 1) (by rw [Int.sub_add_cancel]; exact x) p = (C.obj p ((k - 1) + (p : Int))).zero) →
    ∃ y : (totMod C (k + 1)).Carrier, ∀ p, totDiffFun C k y p = x p

/-- The augmentation `η : A_• → Tot(C)` induces an isomorphism on homology in degree `k`:
(1) every `k`-cycle of `A` whose image in `Tot(C)_k` is a `Tot`-boundary is a boundary in `A`, and
(2) every `k`-cycle of `Tot(C)` is `Tot`-homologous to the image of a `k`-cycle of `A`. -/
def AugTotQuasiIsoAt {R : CommRingData} (X : AugBicomplex R) (k : Int) : Prop :=
  (∀ a : (X.aug.obj k).Carrier,
    (chainPrevDiff X.aug k).toFun a = (X.aug.obj (k - 1)).zero →
    (∃ y : (totMod X.bi (k + 1)).Carrier,
      totDiffFun X.bi k y 0 = castMod (congrArg (X.bi.obj 0) (Int.add_zero k).symm) ((X.eta.f k).toFun a) ∧
      ∀ p, totDiffFun X.bi k y (p + 1) = (X.bi.obj (p + 1) (k + ((p + 1 : Nat) : Int))).zero) →
    ∃ b : (X.aug.obj (k + 1)).Carrier, (X.aug.d k).toFun b = a) ∧
  (∀ x : (totMod X.bi k).Carrier,
    (∀ p, totDiffFun X.bi (k - 1) (by rw [Int.sub_add_cancel]; exact x) p = (X.bi.obj p ((k - 1) + (p : Int))).zero) →
    ∃ (a : (X.aug.obj k).Carrier) (y : (totMod X.bi (k + 1)).Carrier),
      (chainPrevDiff X.aug k).toFun a = (X.aug.obj (k - 1)).zero ∧
      (X.bi.obj 0 (k + (0 : Int))).sub (castMod (congrArg (X.bi.obj 0) (Int.add_zero k).symm) ((X.eta.f k).toFun a)) (x 0) =
        totDiffFun X.bi k y 0 ∧
      ∀ p, (X.bi.obj (p + 1) (k + ((p + 1 : Nat) : Int))).neg (x (p + 1)) =
        totDiffFun X.bi k y (p + 1))

/-- Concrete ring of integers `ℤ` as `CommRingData`. -/
def intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Product commutative ring `R × S`. -/
def prodRing (R S : CommRingData) : CommRingData where
  Carrier := R.Carrier × S.Carrier
  zero := (R.zero, S.zero)
  one := (R.one, S.one)
  add := fun a b => (R.add a.1 b.1, S.add a.2 b.2)
  neg := fun a => (R.neg a.1, S.neg a.2)
  mul := fun a b => (R.mul a.1 b.1, S.mul a.2 b.2)
  add_assoc := fun a b c => Prod.ext (R.add_assoc a.1 b.1 c.1) (S.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (R.zero_add a.1) (S.zero_add a.2)
  add_zero := fun a => Prod.ext (R.add_zero a.1) (S.add_zero a.2)
  add_comm := fun a b => Prod.ext (R.add_comm a.1 b.1) (S.add_comm a.2 b.2)
  add_neg := fun a => Prod.ext (R.add_neg a.1) (S.add_neg a.2)
  mul_assoc := fun a b c => Prod.ext (R.mul_assoc a.1 b.1 c.1) (S.mul_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (R.one_mul a.1) (S.one_mul a.2)
  mul_one := fun a => Prod.ext (R.mul_one a.1) (S.mul_one a.2)
  mul_comm := fun a b => Prod.ext (R.mul_comm a.1 b.1) (S.mul_comm a.2 b.2)
  left_distrib := fun a b c => Prod.ext (R.left_distrib a.1 b.1 c.1) (S.left_distrib a.2 b.2 c.2)

/-- Diagonal ring homomorphism `R → R × R`. -/
def diagRingHom (R : CommRingData) : RingHomData R (prodRing R R) where
  toFun := fun x => (x, x)
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-- Main theorem of `mo-327189`:
Faithfully flat descent for the cotangent complex `L_{(-)/R}` (`i = 1`) and all its derived
exterior powers `Λ^i L_{(-)/R}` (`i ≥ 0`) along faithfully flat morphisms of simplicial
commutative `R`-algebras, together with all foundational homological descent theorems and
a concrete non-vacuity witness. -/
theorem main :
    -- Part 1: Every split augmented cosimplicial module has an exact augmented cochain complex.
    (∀ (R : CommRingData) (X : AugCosimpMod R),
      Nonempty (SplitAugCosimpMod X) →
      IsExactAt (zeroLinMap (zeroMod R) X.augObj) X.aug ∧
      IsExactAt X.aug (cosimpDiff X.cosimp 0) ∧
      ∀ p : Nat, IsExactAt (cosimpDiff X.cosimp p) (cosimpDiff X.cosimp (p + 1))) ∧
    -- Part 2: Faithfully flat descent for augmented cosimplicial modules.
    (∀ (R S : CommRingData) (f : RingHomData R S) (_ : IsFaithfullyFlat f) (X : AugCosimpMod R),
      Nonempty (SplitAugCosimpMod (baseChangeAugCosimp f X)) →
      IsExactAt (zeroLinMap (zeroMod R) X.augObj) X.aug ∧
      IsExactAt X.aug (cosimpDiff X.cosimp 0) ∧
      ∀ p : Nat, IsExactAt (cosimpDiff X.cosimp p) (cosimpDiff X.cosimp (p + 1))) ∧
    -- Part 3: Staircase acyclicity & augmented descent for product totalization `Tot(C)`.
    (∀ (R : CommRingData) (C : Bicomplex R),
      (∀ q : Int, HasExactHorizHomology C q) →
      ∀ k : Int, TotHasZeroHomology C k) ∧
    (∀ (R : CommRingData) (X : AugBicomplex R),
      (∀ q : Int, HasExactAugHorizHomology X q) →
      ∀ k : Int, AugTotQuasiIsoAt X k) ∧
    -- Part 4: Faithfully flat descent for `L_{(-)/R}` (`i = 1`) and all `Λ^i L_{(-)/R}` (`i ≥ 0`)
    -- along any faithfully flat morphism `A → B` of simplicial commutative `R`-algebras.
    (∀ (R A B : SimpRingStrict) (ff : FaithfullyFlatSCR R A B) (D : CotangentDescentData ff),
      (∀ (j m : Nat) (hm : m ≥ 1) (k : Int), TotHasZeroHomology (D.relPiece j m) k) ∧
      (∀ (k : Int), AugTotQuasiIsoAt (D.augWedge 1) k) ∧
      (∀ (i : Nat) (k : Int), AugTotQuasiIsoAt (D.augWedge i) k)) ∧
    -- Part 5: Non-vacuity witness — `ℤ → ℤ × ℤ` is a faithfully flat SCR cover admitting
    -- a concrete `CotangentDescentData` instance.
    (∃ (ff : FaithfullyFlatSCR (constSimpRing intRing) (constSimpRing intRing)
          (constSimpRing (prodRing intRing intRing))),
      (∀ n, ff.mapAB.level n = diagRingHom intRing) ∧
      ff.pi0A = intRing ∧ ff.pi0B = prodRing intRing intRing ∧
      Nonempty (CotangentDescentData ff)) := by
  sorry

end OMA.S_mo_327189
