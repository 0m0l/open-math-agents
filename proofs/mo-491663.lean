import OMAStatements.S_mo_491663

/-!
# Constructive Proof of MathOverflow 491663

Zero-`Classical.choice` proof of `OMA.S_mo_491663.main`, structured in five parts:
1. Native closed symmetric monoidal structure `(⊗_CoSh, Hom_CoSh)` on `CoSh P K` for any poset `P`
   and field `K`, via a quotient tensor product and downset natural transformations.
2. Chain-homotopy equivalence infrastructure and Curry's derived equivalence `P̂ ⇄ P` on `P₂`.
3. Direct stalkwise chain-homotopy equivalence `curryPhat (RHomSh (curryP G) (dualizingSh K)) → nativeDual G`.
4. Separation of native `RHomCoSh` from Curry's transported internal Hom on `sky0CoSh K`.
5. Non-representability of transported Verdier duality by native `RHomCoSh (-, ω)` for any `ω`.
-/

namespace OMA

open OMA.S_mo_491663

/-! ## Section 1: Constructive Linear Algebra & Cochain Helpers -/

private lemma pKLinExt {K : KField} {V W : KVec K} {f g : KLin K V W}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; congr 1; funext v; exact h v

private lemma pAddZero {K : KField} (V : KVec K) (v : V.Carrier) : V.add v V.zero = v := by
  rw [V.add_comm, V.zero_add]

private lemma pAddNeg {K : KField} (V : KVec K) (v : V.Carrier) : V.add v (V.neg v) = V.zero := by
  rw [V.add_comm, V.neg_add_cancel]

private lemma pNegZero {K : KField} (V : KVec K) : V.neg V.zero = V.zero := by
  have h := V.neg_add_cancel V.zero
  rw [pAddZero] at h
  exact h

private lemma pNegNeg {K : KField} (V : KVec K) (v : V.Carrier) : V.neg (V.neg v) = v := by
  have h := congrArg (fun z => V.add z v) (V.neg_add_cancel (V.neg v))
  rw [V.add_assoc, V.neg_add_cancel, pAddZero, V.zero_add] at h
  exact h

private lemma pNegAdd {K : KField} (V : KVec K) (v w : V.Carrier) :
    V.neg (V.add v w) = V.add (V.neg v) (V.neg w) := by
  have h1 : V.add (V.add (V.neg v) (V.neg w)) (V.add v w) = V.zero := by
    calc
      V.add (V.add (V.neg v) (V.neg w)) (V.add v w)
          = V.add (V.neg v) (V.add (V.neg w) (V.add v w)) := V.add_assoc _ _ _
      _ = V.add (V.neg v) (V.add (V.add (V.neg w) v) w) := by rw [← V.add_assoc (V.neg w) v w]
      _ = V.add (V.neg v) (V.add (V.add v (V.neg w)) w) := by rw [V.add_comm (V.neg w) v]
      _ = V.add (V.neg v) (V.add v (V.add (V.neg w) w)) := by rw [V.add_assoc v (V.neg w) w]
      _ = V.add (V.neg v) v := by rw [V.neg_add_cancel, pAddZero]
      _ = V.zero := V.neg_add_cancel v
  have h2 := congrArg (fun z => V.add z (V.neg (V.add v w))) h1
  rw [V.add_assoc, pAddNeg, pAddZero, V.zero_add] at h2
  exact h2.symm

private lemma pSmulZero {K : KField} (V : KVec K) (a : K.Carrier) : V.smul a V.zero = V.zero := by
  have h : V.add (V.smul a V.zero) (V.smul a V.zero) = V.smul a V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h2 := congrArg (fun z => V.add (V.neg (V.smul a V.zero)) z) h
  rw [← V.add_assoc, V.neg_add_cancel, V.zero_add] at h2
  exact h2

private lemma pNegSmul {K : KField} (V : KVec K) (a : K.Carrier) (v : V.Carrier) :
    V.neg (V.smul a v) = V.smul a (V.neg v) := by
  have h1 : V.add (V.smul a (V.neg v)) (V.smul a v) = V.zero := by
    rw [← V.smul_add, V.neg_add_cancel, pSmulZero]
  have h2 := congrArg (fun z => V.add z (V.neg (V.smul a v))) h1
  rw [V.add_assoc, pAddNeg, pAddZero, V.zero_add] at h2
  exact h2.symm

private lemma pFour {K : KField} (V : KVec K) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  calc
    V.add (V.add a b) (V.add c d) = V.add a (V.add b (V.add c d)) := V.add_assoc a b _
    _ = V.add a (V.add (V.add b c) d) := by rw [← V.add_assoc b c d]
    _ = V.add a (V.add (V.add c b) d) := by rw [V.add_comm b c]
    _ = V.add a (V.add c (V.add b d)) := by rw [V.add_assoc c b d]
    _ = V.add (V.add a c) (V.add b d) := (V.add_assoc a c _).symm

private lemma pMapNeg {K : KField} {V W : KVec K} (f : KLin K V W) (v : V.Carrier) :
    f.toFun (V.neg v) = W.neg (f.toFun v) := by
  have h1 : W.add (f.toFun (V.neg v)) (f.toFun v) = W.zero := by
    rw [← f.map_add, V.neg_add_cancel, f.map_zero]
  have h2 := congrArg (fun z => W.add z (W.neg (f.toFun v))) h1
  rw [W.add_assoc, pAddNeg, pAddZero, W.zero_add] at h2
  exact h2

private lemma pCastComp {K : KField} {V₁ V₂ V₃ : KVec K} (h₁ : V₁ = V₂) (h₂ : V₂ = V₃)
    (v : V₁.Carrier) :
    (kVecEqCast h₂).toFun ((kVecEqCast h₁).toFun v) = (kVecEqCast (h₁.trans h₂)).toFun v := by
  subst h₁; subst h₂; rfl

private lemma pCastRefl {K : KField} {V : KVec K} (h : V = V) (v : V.Carrier) :
    (kVecEqCast h).toFun v = v := rfl

private lemma pCastD {K : KField} (A : KCh K) {m₁ m₂ : Int} (hm : m₁ = m₂) (x : (A.obj m₁).Carrier) :
    (A.d m₂).toFun ((kVecEqCast (by rw [hm] : A.obj m₁ = A.obj m₂)).toFun x) =
      (kVecEqCast (by rw [hm] : A.obj (m₁ + 1) = A.obj (m₂ + 1))).toFun ((A.d m₁).toFun x) := by
  subst hm; rfl

private lemma pSignIdem {K : KField} (n : Int) (V : KVec K) (v : V.Carrier) :
    (signLin K n V).toFun ((signLin K n V).toFun v) = v := by
  unfold signLin; dsimp only
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact pNegNeg V v

private lemma pSignSucc {K : KField} (n : Int) (V : KVec K) (v : V.Carrier) :
    (signLin K (n + 1) V).toFun v = V.neg ((signLin K n V).toFun v) := by
  unfold signLin; dsimp only
  by_cases h : n % 2 = 0
  · have h1 : ¬ ((n + 1) % 2 = 0) := by omega
    simp only [h, h1, ↓reduceIte]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte]; exact (pNegNeg V v).symm

private lemma pSignCongr {K : KField} {m n : Int} (h : m % 2 = n % 2) (V : KVec K) (v : V.Carrier) :
    (signLin K m V).toFun v = (signLin K n V).toFun v := by
  unfold signLin; dsimp only; rw [h]

private lemma pSignComm {K : KField} (n : Int) {V W : KVec K} (f : KLin K V W) (v : V.Carrier) :
    f.toFun ((signLin K n V).toFun v) = (signLin K n W).toFun (f.toFun v) := by
  unfold signLin; dsimp only
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact pMapNeg f v

private lemma pSignDualEval {K : KField} (m : Int) (V : KVec K)
    (g : (dualVec K V).Carrier) (v : V.Carrier) :
    ((signLin K m (dualVec K V)).toFun g).toFun v = (signLin K m (kVecK K)).toFun (g.toFun v) := by
  unfold signLin; dsimp only
  by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> rfl

private lemma pSignNeg {K : KField} (m : Int) (V : KVec K) (v : V.Carrier) :
    (signLin K m V).toFun (V.neg v) = V.neg ((signLin K m V).toFun v) := by
  unfold signLin; dsimp only
  by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte]

private lemma pDualCastEval {K : KField} (A : KCh K) {m₁ m₂ : Int} (hm : m₁ = m₂)
    (g : ((dualCh K A).obj m₁).Carrier) (x : (A.obj (-m₂)).Carrier) :
    ((kVecEqCast (by rw [hm] : (dualCh K A).obj m₁ = (dualCh K A).obj m₂)).toFun g).toFun x =
    g.toFun ((kVecEqCast (by rw [hm] : A.obj (-m₂) = A.obj (-m₁))).toFun x) := by
  subst hm; rfl

private lemma pShiftNeg1DualD {K : KField} (A : KCh K) (n : Int)
    (g : ((shiftNeg1 K (dualCh K A)).obj n).Carrier) (x : (A.obj (-(n + 1 - 1))).Carrier) :
    (((shiftNeg1 K (dualCh K A)).d n).toFun g).toFun x =
    (kVecK K).neg ((signLin K (n - 1 + 1) (kVecK K)).toFun
      (g.toFun ((kVecEqCast (by congr 1; omega : A.obj (-(n - 1 + 1) + 1) = A.obj (-(n - 1)))).toFun
        ((A.d (-(n - 1 + 1))).toFun
          ((kVecEqCast (by congr 1; omega : A.obj (-(n + 1 - 1)) = A.obj (-(n - 1 + 1)))).toFun x))))) := by
  show (kVecK K).neg
    (((kVecEqCast (by congr 1; omega :
      (dualCh K A).obj (n - 1 + 1) = (dualCh K A).obj (n + 1 - 1))).toFun
      (((dualCh K A).d (n - 1)).toFun g)).toFun x) = _
  rw [pDualCastEval A (by omega : n - 1 + 1 = n + 1 - 1)]
  rfl

/-! ## Section 2: Native Closed Symmetric Monoidal Structure on `CoSh P K` -/

private inductive TensorExpr (K : KField) (V W : KVec K) : Type 0 where
  | zero : TensorExpr K V W
  | pure : V.Carrier → W.Carrier → TensorExpr K V W
  | add : TensorExpr K V W → TensorExpr K V W → TensorExpr K V W
  | neg : TensorExpr K V W → TensorExpr K V W
  | smul : K.Carrier → TensorExpr K V W → TensorExpr K V W

private inductive TensorRel (K : KField) (V W : KVec K) :
    TensorExpr K V W → TensorExpr K V W → Prop where
  | add_assoc (a b c) : TensorRel K V W (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b) : TensorRel K V W (.add a b) (.add b a)
  | zero_add (a) : TensorRel K V W (.add .zero a) a
  | neg_add_cancel (a) : TensorRel K V W (.add (.neg a) a) .zero
  | one_smul (a) : TensorRel K V W (.smul K.one a) a
  | mul_smul (r s a) : TensorRel K V W (.smul (K.mul r s) a) (.smul r (.smul s a))
  | smul_add (r a b) : TensorRel K V W (.smul r (.add a b)) (.add (.smul r a) (.smul r b))
  | add_smul (r s a) : TensorRel K V W (.smul (K.add r s) a) (.add (.smul r a) (.smul s a))
  | pure_add_left (v₁ v₂ w) :
      TensorRel K V W (.pure (V.add v₁ v₂) w) (.add (.pure v₁ w) (.pure v₂ w))
  | pure_smul_left (r v w) :
      TensorRel K V W (.pure (V.smul r v) w) (.smul r (.pure v w))
  | pure_add_right (v w₁ w₂) :
      TensorRel K V W (.pure v (W.add w₁ w₂)) (.add (.pure v w₁) (.pure v w₂))
  | pure_smul_right (r v w) :
      TensorRel K V W (.pure v (W.smul r w)) (.smul r (.pure v w))
  | add_congr_l {a₁ a₂} (b) : TensorRel K V W a₁ a₂ → TensorRel K V W (.add a₁ b) (.add a₂ b)
  | add_congr_r (a) {b₁ b₂} : TensorRel K V W b₁ b₂ → TensorRel K V W (.add a b₁) (.add a b₂)
  | neg_congr {a₁ a₂} : TensorRel K V W a₁ a₂ → TensorRel K V W (.neg a₁) (.neg a₂)
  | smul_congr (r) {a₁ a₂} : TensorRel K V W a₁ a₂ → TensorRel K V W (.smul r a₁) (.smul r a₂)

private def tensorAdd {K : KField} {V W : KVec K} :
    Quot (TensorRel K V W) → Quot (TensorRel K V W) → Quot (TensorRel K V W) :=
  fun a b =>
    Quot.lift
      (fun x => Quot.lift (fun y => Quot.mk (TensorRel K V W) (.add x y))
        (fun _ _ h => Quot.sound (.add_congr_r x h)) b)
      (fun _ _ h => by induction b using Quot.ind with | _ y => exact Quot.sound (.add_congr_l y h))
      a

private def tensorNeg {K : KField} {V W : KVec K} :
    Quot (TensorRel K V W) → Quot (TensorRel K V W) :=
  Quot.lift (fun x => Quot.mk (TensorRel K V W) (.neg x))
    (fun _ _ h => Quot.sound (.neg_congr h))

private def tensorSmul {K : KField} {V W : KVec K} (r : K.Carrier) :
    Quot (TensorRel K V W) → Quot (TensorRel K V W) :=
  Quot.lift (fun x => Quot.mk (TensorRel K V W) (.smul r x))
    (fun _ _ h => Quot.sound (.smul_congr r h))

private def tensorVec (K : KField) (V W : KVec K) : KVec K where
  Carrier := Quot (TensorRel K V W)
  zero := Quot.mk _ .zero
  add := tensorAdd
  neg := tensorNeg
  smul := tensorSmul
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact Quot.sound (TensorRel.add_assoc x y z)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Quot.sound (TensorRel.add_comm x y)
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (TensorRel.zero_add x)
  neg_add_cancel := fun a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (TensorRel.neg_add_cancel x)
  one_smul := fun a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (TensorRel.one_smul x)
  mul_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (TensorRel.mul_smul r s x)
  smul_add := fun r a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Quot.sound (TensorRel.smul_add r x y)
  add_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact Quot.sound (TensorRel.add_smul r s x)

private def tensorBilin (K : KField) (V W : KVec K) : KBilin K V W (tensorVec K V W) where
  toFun := fun v w => Quot.mk (TensorRel K V W) (.pure v w)
  map_add_left := fun v₁ v₂ w => Quot.sound (TensorRel.pure_add_left v₁ v₂ w)
  map_smul_left := fun r v w => Quot.sound (TensorRel.pure_smul_left r v w)
  map_add_right := fun v w₁ w₂ => Quot.sound (TensorRel.pure_add_right v w₁ w₂)
  map_smul_right := fun r v w => Quot.sound (TensorRel.pure_smul_right r v w)

private def tensorEval {K : KField} {V W U : KVec K} (b : KBilin K V W U) :
    TensorExpr K V W → U.Carrier
  | .zero => U.zero
  | .pure v w => b.toFun v w
  | .add x y => U.add (tensorEval b x) (tensorEval b y)
  | .neg x => U.neg (tensorEval b x)
  | .smul r x => U.smul r (tensorEval b x)

private lemma tensorEval_resp {K : KField} {V W U : KVec K} (b : KBilin K V W U)
    {x y : TensorExpr K V W} (h : TensorRel K V W x y) :
    tensorEval b x = tensorEval b y := by
  induction h with
  | add_assoc a b' c => exact U.add_assoc _ _ _
  | add_comm a b' => exact U.add_comm _ _
  | zero_add a => exact U.zero_add _
  | neg_add_cancel a => exact U.neg_add_cancel _
  | one_smul a => exact U.one_smul _
  | mul_smul r s a => exact U.mul_smul r s _
  | smul_add r a b' => exact U.smul_add r _ _
  | add_smul r s a => exact U.add_smul r s _
  | pure_add_left v₁ v₂ w => exact b.map_add_left v₁ v₂ w
  | pure_smul_left r v w => exact b.map_smul_left r v w
  | pure_add_right v w₁ w₂ => exact b.map_add_right v w₁ w₂
  | pure_smul_right r v w => exact b.map_smul_right r v w
  | add_congr_l _ _ ih => exact congrArg (fun z => U.add z _) ih
  | add_congr_r _ _ ih => exact congrArg (fun z => U.add _ z) ih
  | neg_congr _ ih => exact congrArg U.neg ih
  | smul_congr r _ ih => exact congrArg (U.smul r) ih

private def tensorLift {K : KField} {V W U : KVec K} (b : KBilin K V W U) :
    KLin K (tensorVec K V W) U where
  toFun := Quot.lift (tensorEval b) (fun _ _ h => tensorEval_resp b h)
  map_zero := rfl
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b => rfl
  map_smul := fun _ x => by
    induction x using Quot.ind with | _ a => rfl

private lemma tensorLin_ext {K : KField} {V W U : KVec K} {f g : KLin K (tensorVec K V W) U}
    (h : ∀ v w, f.toFun ((tensorBilin K V W).toFun v w) = g.toFun ((tensorBilin K V W).toFun v w)) :
    ∀ t, f.toFun t = g.toFun t := by
  intro t
  induction t using Quot.ind with | _ e =>
  induction e with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | pure v w => exact h v w
  | add x y ihx ihy =>
    show f.toFun ((tensorVec K V W).add (Quot.mk _ x) (Quot.mk _ y)) =
      g.toFun ((tensorVec K V W).add (Quot.mk _ x) (Quot.mk _ y))
    erw [f.map_add, g.map_add, ihx, ihy]
  | neg x ihx =>
    show f.toFun ((tensorVec K V W).neg (Quot.mk _ x)) =
      g.toFun ((tensorVec K V W).neg (Quot.mk _ x))
    erw [pMapNeg f, pMapNeg g, ihx]
  | smul r x ihx =>
    show f.toFun ((tensorVec K V W).smul r (Quot.mk _ x)) =
      g.toFun ((tensorVec K V W).smul r (Quot.mk _ x))
    erw [f.map_smul, g.map_smul, ihx]

private def isTensorProd_tensorVec (K : KField) (V W : KVec K) :
    IsTensorProd K V W (tensorVec K V W) where
  bilin := tensorBilin K V W
  univ := fun _ b =>
    ⟨tensorLift b, fun _ _ => rfl, fun _ hg => tensorLin_ext (fun v w => hg v w)⟩

private def tensorMap {K : KField} {V₁ V₂ W₁ W₂ : KVec K}
    (f : KLin K V₁ V₂) (g : KLin K W₁ W₂) :
    KLin K (tensorVec K V₁ W₁) (tensorVec K V₂ W₂) :=
  tensorLift
    { toFun := fun v w => (tensorBilin K V₂ W₂).toFun (f.toFun v) (g.toFun w)
      map_add_left := fun v₁ v₂ w => by
        rw [f.map_add, (tensorBilin K V₂ W₂).map_add_left]
      map_smul_left := fun r v w => by
        rw [f.map_smul, (tensorBilin K V₂ W₂).map_smul_left]
      map_add_right := fun v w₁ w₂ => by
        rw [g.map_add, (tensorBilin K V₂ W₂).map_add_right]
      map_smul_right := fun r v w => by
        rw [g.map_smul, (tensorBilin K V₂ W₂).map_smul_right] }

private def coShTens {P : Poset} {K : KField} (F G : CoSh P K) : CoSh P K where
  stalk := fun x => tensorVec K (F.stalk x) (G.stalk x)
  ext := fun h => tensorMap (F.ext h) (G.ext h)
  ext_id := fun x t => by
    let idLin : KLin K (tensorVec K (F.stalk x) (G.stalk x)) (tensorVec K (F.stalk x) (G.stalk x)) :=
      { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    exact tensorLin_ext (f := tensorMap (F.ext (P.le_refl x)) (G.ext (P.le_refl x)))
      (g := idLin) (fun v w => by
        show (tensorBilin K (F.stalk x) (G.stalk x)).toFun
            ((F.ext (P.le_refl x)).toFun v) ((G.ext (P.le_refl x)).toFun w) =
          (tensorBilin K (F.stalk x) (G.stalk x)).toFun v w
        rw [F.ext_id x v, G.ext_id x w]) t
  ext_comp := fun {x y z} hxy hyz t => by
    let compLin : KLin K (tensorVec K (F.stalk z) (G.stalk z)) (tensorVec K (F.stalk x) (G.stalk x)) :=
      { toFun := fun u => (tensorMap (F.ext hxy) (G.ext hxy)).toFun ((tensorMap (F.ext hyz) (G.ext hyz)).toFun u)
        map_zero := by rw [(tensorMap _ _).map_zero, (tensorMap _ _).map_zero]
        map_add := fun a b => by rw [(tensorMap _ _).map_add, (tensorMap _ _).map_add]
        map_smul := fun r a => by rw [(tensorMap _ _).map_smul, (tensorMap _ _).map_smul] }
    exact tensorLin_ext (f := tensorMap (F.ext (P.le_trans hxy hyz)) (G.ext (P.le_trans hxy hyz)))
      (g := compLin) (fun v w => by
        show (tensorBilin K (F.stalk x) (G.stalk x)).toFun
            ((F.ext (P.le_trans hxy hyz)).toFun v) ((G.ext (P.le_trans hxy hyz)).toFun w) =
          (tensorBilin K (F.stalk x) (G.stalk x)).toFun
            ((F.ext hxy).toFun ((F.ext hyz).toFun v)) ((G.ext hxy).toFun ((G.ext hyz).toFun w))
        rw [F.ext_comp hxy hyz v, G.ext_comp hxy hyz w]) t

private lemma downsetNat_ext {P : Poset} {K : KField} {F G : CoSh P K} {x : P.Obj}
    {α β : DownsetNat F G x}
    (h : ∀ z (hz : P.le z x) v, (α.comp z hz).toFun v = (β.comp z hz).toFun v) :
    α = β := by
  cases α; cases β; congr 1; funext z hz; exact pKLinExt (h z hz)

private def downsetNatVec {P : Poset} {K : KField} (F G : CoSh P K) (x : P.Obj) : KVec K where
  Carrier := DownsetNat F G x
  zero :=
    { comp := fun z _ =>
        { toFun := fun _ => (G.stalk z).zero
          map_zero := rfl
          map_add := fun _ _ => ((G.stalk z).zero_add _).symm
          map_smul := fun r _ => (pSmulZero (G.stalk z) r).symm }
      nat := fun h₁₂ _ _ => (G.ext h₁₂).map_zero }
  add := fun α β =>
    { comp := fun z hz =>
        { toFun := fun v => (G.stalk z).add ((α.comp z hz).toFun v) ((β.comp z hz).toFun v)
          map_zero := by rw [(α.comp z hz).map_zero, (β.comp z hz).map_zero, (G.stalk z).zero_add]
          map_add := fun v w => by rw [(α.comp z hz).map_add, (β.comp z hz).map_add, pFour]
          map_smul := fun r v => by rw [(α.comp z hz).map_smul, (β.comp z hz).map_smul, (G.stalk z).smul_add] }
      nat := fun h₁₂ h₂ v => by
        show (G.ext h₁₂).toFun ((G.stalk _).add ((α.comp _ h₂).toFun v) ((β.comp _ h₂).toFun v)) = _
        rw [(G.ext h₁₂).map_add, α.nat h₁₂ h₂ v, β.nat h₁₂ h₂ v] }
  neg := fun α =>
    { comp := fun z hz =>
        { toFun := fun v => (G.stalk z).neg ((α.comp z hz).toFun v)
          map_zero := by rw [(α.comp z hz).map_zero, pNegZero]
          map_add := fun v w => by rw [(α.comp z hz).map_add, pNegAdd]
          map_smul := fun r v => by rw [(α.comp z hz).map_smul, pNegSmul] }
      nat := fun h₁₂ h₂ v => by
        show (G.ext h₁₂).toFun ((G.stalk _).neg ((α.comp _ h₂).toFun v)) = _
        rw [pMapNeg (G.ext h₁₂), α.nat h₁₂ h₂ v] }
  smul := fun r α =>
    { comp := fun z hz =>
        { toFun := fun v => (G.stalk z).smul r ((α.comp z hz).toFun v)
          map_zero := by rw [(α.comp z hz).map_zero, pSmulZero]
          map_add := fun v w => by rw [(α.comp z hz).map_add, (G.stalk z).smul_add]
          map_smul := fun s v => by
            rw [(α.comp z hz).map_smul, ← (G.stalk z).mul_smul, K.mul_comm r s, (G.stalk z).mul_smul] }
      nat := fun h₁₂ h₂ v => by
        show (G.ext h₁₂).toFun ((G.stalk _).smul r ((α.comp _ h₂).toFun v)) = _
        rw [(G.ext h₁₂).map_smul, α.nat h₁₂ h₂ v] }
  add_assoc := fun α β γ => downsetNat_ext fun z _ _ => (G.stalk z).add_assoc _ _ _
  add_comm := fun α β => downsetNat_ext fun z _ _ => (G.stalk z).add_comm _ _
  zero_add := fun α => downsetNat_ext fun z _ _ => (G.stalk z).zero_add _
  neg_add_cancel := fun α => downsetNat_ext fun z _ _ => (G.stalk z).neg_add_cancel _
  one_smul := fun α => downsetNat_ext fun z _ _ => (G.stalk z).one_smul _
  mul_smul := fun r s α => downsetNat_ext fun z _ _ => (G.stalk z).mul_smul r s _
  smul_add := fun r α β => downsetNat_ext fun z _ _ => (G.stalk z).smul_add r _ _
  add_smul := fun r s α => downsetNat_ext fun z _ _ => (G.stalk z).add_smul r s _

private def coShIHom {P : Poset} {K : KField} (F G : CoSh P K) : CoSh P K where
  stalk := downsetNatVec F G
  ext := fun hxy =>
    { toFun := fun α =>
        { comp := fun z hzx => α.comp z (P.le_trans hzx hxy)
          nat := fun h₁₂ h₂ v => α.nat h₁₂ (P.le_trans h₂ hxy) v }
      map_zero := downsetNat_ext fun _ _ _ => rfl
      map_add := fun _ _ => downsetNat_ext fun _ _ _ => rfl
      map_smul := fun _ _ => downsetNat_ext fun _ _ _ => rfl }
  ext_id := fun _ _ => downsetNat_ext fun _ _ _ => rfl
  ext_comp := fun _ _ _ => downsetNat_ext fun _ _ _ => rfl

private lemma coShHom_ext {P : Poset} {K : KField} {F G : CoSh P K} {φ ψ : CoShHom F G}
    (h : ∀ x v, (φ.comp x).toFun v = (ψ.comp x).toFun v) : φ = ψ := by
  cases φ; cases ψ; congr 1; funext x; exact pKLinExt (h x)

private lemma bilin_zero_right {K : KField} {V W U : KVec K} (b : KBilin K V W U) (v : V.Carrier) :
    b.toFun v W.zero = U.zero := by
  have h1 : U.add (b.toFun v W.zero) (b.toFun v W.zero) = b.toFun v W.zero := by
    rw [← b.map_add_right, W.zero_add]
  have h2 := congrArg (fun u => U.add (U.neg (b.toFun v W.zero)) u) h1
  rw [← U.add_assoc, U.neg_add_cancel, U.zero_add] at h2
  exact h2

private lemma bilin_zero_left {K : KField} {V W U : KVec K} (b : KBilin K V W U) (w : W.Carrier) :
    b.toFun V.zero w = U.zero := by
  have h1 : U.add (b.toFun V.zero w) (b.toFun V.zero w) = b.toFun V.zero w := by
    rw [← b.map_add_left, V.zero_add]
  have h2 := congrArg (fun u => U.add (U.neg (b.toFun V.zero w)) u) h1
  rw [← U.add_assoc, U.neg_add_cancel, U.zero_add] at h2
  exact h2

private def coShCurry {P : Poset} {K : KField} {E F G : CoSh P K}
    (φ : CoShHom (coShTens E F) G) : CoShHom E (coShIHom F G) where
  comp := fun x =>
    { toFun := fun e =>
        { comp := fun z hzx =>
            { toFun := fun w =>
                (φ.comp z).toFun ((tensorBilin K (E.stalk z) (F.stalk z)).toFun ((E.ext hzx).toFun e) w)
              map_zero := by
                rw [bilin_zero_right (tensorBilin K (E.stalk z) (F.stalk z))]
                exact (φ.comp z).map_zero
              map_add := fun w₁ w₂ => by
                rw [(tensorBilin K (E.stalk z) (F.stalk z)).map_add_right]
                exact (φ.comp z).map_add _ _
              map_smul := fun r w => by
                rw [(tensorBilin K (E.stalk z) (F.stalk z)).map_smul_right]
                exact (φ.comp z).map_smul r _ }
          nat := fun {z₁ z₂} h₁₂ h₂ w => by
            have hnat := φ.nat h₁₂ ((tensorBilin K (E.stalk z₂) (F.stalk z₂)).toFun ((E.ext h₂).toFun e) w)
            dsimp only [coShTens] at hnat
            rw [hnat]
            show (φ.comp z₁).toFun
                ((tensorBilin K (E.stalk z₁) (F.stalk z₁)).toFun ((E.ext h₁₂).toFun ((E.ext h₂).toFun e)) ((F.ext h₁₂).toFun w)) = _
            rw [← E.ext_comp h₁₂ h₂ e] }
      map_zero := downsetNat_ext fun z hzx w => by
        show (φ.comp z).toFun ((tensorBilin K (E.stalk z) (F.stalk z)).toFun ((E.ext hzx).toFun (E.stalk x).zero) w) =
          (G.stalk z).zero
        rw [(E.ext hzx).map_zero, bilin_zero_left (tensorBilin K (E.stalk z) (F.stalk z))]
        exact (φ.comp z).map_zero
      map_add := fun e₁ e₂ => downsetNat_ext fun z hzx w => by
        show (φ.comp z).toFun ((tensorBilin K (E.stalk z) (F.stalk z)).toFun ((E.ext hzx).toFun ((E.stalk x).add e₁ e₂)) w) = _
        rw [(E.ext hzx).map_add, (tensorBilin K (E.stalk z) (F.stalk z)).map_add_left]
        exact (φ.comp z).map_add _ _
      map_smul := fun r e => downsetNat_ext fun z hzx w => by
        show (φ.comp z).toFun ((tensorBilin K (E.stalk z) (F.stalk z)).toFun ((E.ext hzx).toFun ((E.stalk x).smul r e)) w) = _
        rw [(E.ext hzx).map_smul, (tensorBilin K (E.stalk z) (F.stalk z)).map_smul_left]
        exact (φ.comp z).map_smul r _ }
  nat := fun hxy e => downsetNat_ext fun z hzx w => by
    show (φ.comp z).toFun ((tensorBilin K (E.stalk z) (F.stalk z)).toFun ((E.ext (P.le_trans hzx hxy)).toFun e) w) =
      (φ.comp z).toFun ((tensorBilin K (E.stalk z) (F.stalk z)).toFun ((E.ext hzx).toFun ((E.ext hxy).toFun e)) w)
    rw [E.ext_comp hzx hxy e]

private def coShUncurryBilin {P : Poset} {K : KField} {E F G : CoSh P K}
    (ψ : CoShHom E (coShIHom F G)) (x : P.Obj) :
    KBilin K (E.stalk x) (F.stalk x) (G.stalk x) where
  toFun := fun e w => (((ψ.comp x).toFun e).comp x (P.le_refl x)).toFun w
  map_add_left := fun e₁ e₂ w => by rw [(ψ.comp x).map_add]; rfl
  map_smul_left := fun r e w => by rw [(ψ.comp x).map_smul]; rfl
  map_add_right := fun e w₁ w₂ => (((ψ.comp x).toFun e).comp x (P.le_refl x)).map_add w₁ w₂
  map_smul_right := fun r e w => (((ψ.comp x).toFun e).comp x (P.le_refl x)).map_smul r w

private def coShUncurry {P : Poset} {K : KField} {E F G : CoSh P K}
    (ψ : CoShHom E (coShIHom F G)) : CoShHom (coShTens E F) G where
  comp := fun x => tensorLift (coShUncurryBilin ψ x)
  nat := fun {x y} hxy t => by
    let lhsLin : KLin K (tensorVec K (E.stalk y) (F.stalk y)) (G.stalk x) :=
      { toFun := fun u => (G.ext hxy).toFun ((tensorLift (coShUncurryBilin ψ y)).toFun u)
        map_zero := by rw [(tensorLift _).map_zero, (G.ext hxy).map_zero]
        map_add := fun a b => by rw [(tensorLift _).map_add, (G.ext hxy).map_add]
        map_smul := fun r a => by rw [(tensorLift _).map_smul, (G.ext hxy).map_smul] }
    let rhsLin : KLin K (tensorVec K (E.stalk y) (F.stalk y)) (G.stalk x) :=
      { toFun := fun u => (tensorLift (coShUncurryBilin ψ x)).toFun
            ((tensorMap (E.ext hxy) (F.ext hxy)).toFun u)
        map_zero := by rw [(tensorMap _ _).map_zero, (tensorLift _).map_zero]
        map_add := fun a b => by rw [(tensorMap _ _).map_add, (tensorLift _).map_add]
        map_smul := fun r a => by rw [(tensorMap _ _).map_smul, (tensorLift _).map_smul] }
    exact tensorLin_ext (f := lhsLin) (g := rhsLin) (fun e w => by
      show (G.ext hxy).toFun ((((ψ.comp y).toFun e).comp y (P.le_refl y)).toFun w) =
        (((ψ.comp x).toFun ((E.ext hxy).toFun e)).comp x (P.le_refl x)).toFun ((F.ext hxy).toFun w)
      rw [((ψ.comp y).toFun e).nat hxy (P.le_refl y) w, ← ψ.nat hxy e]
      rfl) t

private theorem part1_nativeClosedMonoidal (P : Poset) (K : KField) :
    HasNativeClosedMonoidalCoSh P K := by
  refine ⟨coShTens, coShIHom, ?_, ?_, ?_⟩
  · intro F G
    exact ⟨{ stalkTensor := fun x => isTensorProd_tensorVec K (F.stalk x) (G.stalk x)
             ext_bilin := fun _ _ _ => rfl }⟩
  · intro F G x
    exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  · intro E F G
    refine ⟨coShCurry, coShUncurry, ?_, ?_⟩
    · intro φ
      apply coShHom_ext
      intro x t
      exact tensorLin_ext (f := (coShUncurry (coShCurry φ)).comp x) (g := φ.comp x) (fun e w => by
        show (φ.comp x).toFun ((tensorBilin K (E.stalk x) (F.stalk x)).toFun ((E.ext (P.le_refl x)).toFun e) w) =
          (φ.comp x).toFun ((tensorBilin K (E.stalk x) (F.stalk x)).toFun e w)
        rw [E.ext_id x e]) t
    · intro ψ
      apply coShHom_ext
      intro x e
      apply downsetNat_ext
      intro z hzx w
      show (((ψ.comp z).toFun ((E.ext hzx).toFun e)).comp z (P.le_refl z)).toFun w =
        (((ψ.comp x).toFun e).comp z hzx).toFun w
      rw [← ψ.nat hzx e]
      rfl

/-! ## Section 3: Chain Homotopy Equivalences and Curry's Derived Equivalence `P̂ ⇄ P` -/

private structure ChHomotopyEquiv (K : KField) (A B : KCh K) where
  toMap : ChMap K A B
  invMap : ChMap K B A
  hA : ∀ n : Int, KLin K (A.obj (n + 1)) (A.obj n)
  hB : ∀ n : Int, KLin K (B.obj (n + 1)) (B.obj n)
  left_inv : ∀ (n : Int) (x : (A.obj (n + 1)).Carrier),
    (A.obj (n + 1)).add ((A.d n).toFun ((hA n).toFun x)) ((hA (n + 1)).toFun ((A.d (n + 1)).toFun x)) =
      (A.obj (n + 1)).add x ((A.obj (n + 1)).neg ((invMap.f (n + 1)).toFun ((toMap.f (n + 1)).toFun x)))
  right_inv : ∀ (n : Int) (y : (B.obj (n + 1)).Carrier),
    (B.obj (n + 1)).add ((B.d n).toFun ((hB n).toFun y)) ((hB (n + 1)).toFun ((B.d (n + 1)).toFun y)) =
      (B.obj (n + 1)).add y ((B.obj (n + 1)).neg ((toMap.f (n + 1)).toFun ((invMap.f (n + 1)).toFun y)))

private lemma chHomotopyEquiv_isQuasiIso {K : KField} {A B : KCh K} (e : ChHomotopyEquiv K A B) :
    IsQuasiIso K A B e.toMap := by
  intro n
  constructor
  · intro b hb
    refine ⟨(e.invMap.f (n + 1)).toFun b, ?_, (B.obj n).neg ((e.hB n).toFun b), ?_⟩
    · rw [e.invMap.comm (n + 1) b, hb, (e.invMap.f (n + 1 + 1)).map_zero]
    · have hr := e.right_inv n b
      rw [hb, (e.hB (n + 1)).map_zero, pAddZero] at hr
      rw [pMapNeg (B.d n), hr, pNegAdd, pNegNeg, (B.obj (n + 1)).add_comm]
  · intro a ha ⟨u, hu⟩
    refine ⟨(A.obj n).add ((e.invMap.f n).toFun u) ((e.hA n).toFun a), ?_⟩
    have hl := e.left_inv n a
    rw [ha, (e.hA (n + 1)).map_zero, pAddZero] at hl
    rw [(A.d n).map_add, e.invMap.comm n u, hu, hl,
        (A.obj (n + 1)).add_comm ((e.invMap.f (n + 1)).toFun ((e.toMap.f (n + 1)).toFun a)),
        (A.obj (n + 1)).add_assoc a,
        (A.obj (n + 1)).neg_add_cancel, pAddZero]

private def chIsoToHomotopy {K : KField} {A B : KCh K}
    (f : ChMap K A B) (g : ChMap K B A)
    (hfg : ∀ n y, (f.f n).toFun ((g.f n).toFun y) = y)
    (hgf : ∀ n x, (g.f n).toFun ((f.f n).toFun x) = x) : ChHomotopyEquiv K A B where
  toMap := f
  invMap := g
  hA := fun n =>
    { toFun := fun _ => (A.obj n).zero
      map_zero := rfl
      map_add := fun _ _ => ((A.obj n).zero_add _).symm
      map_smul := fun r _ => (pSmulZero (A.obj n) r).symm }
  hB := fun n =>
    { toFun := fun _ => (B.obj n).zero
      map_zero := rfl
      map_add := fun _ _ => ((B.obj n).zero_add _).symm
      map_smul := fun r _ => (pSmulZero (B.obj n) r).symm }
  left_inv := fun n x => by
    dsimp only
    rw [(A.d n).map_zero, (A.obj (n + 1)).zero_add, hgf (n + 1) x, pAddNeg]
  right_inv := fun n y => by
    dsimp only
    rw [(B.d n).map_zero, (B.obj (n + 1)).zero_add, hfg (n + 1) y, pAddNeg]

/-- Strict cochain isomorphism `A ≅ shift1 (shiftNeg1 A)`. -/
private def shift1ShiftNeg1Iso (K : KField) (A : KCh K) :
    ChHomotopyEquiv K A (shift1 K (shiftNeg1 K A)) :=
  chIsoToHomotopy
    { f := fun n => kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega)
      comm := fun n x => by
        show (A.obj (n + 1 + 1 - 1)).neg ((A.obj (n + 1 + 1 - 1)).neg
            ((kVecEqCast _).toFun ((A.d (n + 1 - 1)).toFun ((kVecEqCast _).toFun x)))) =
          (kVecEqCast _).toFun ((A.d n).toFun x)
        rw [pNegNeg, pCastD A (by omega : n = n + 1 - 1), pCastComp] }
    { f := fun n => kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega)
      comm := fun n y => by
        dsimp only [shift1, shiftNeg1] at y ⊢
        show (A.d n).toFun ((kVecEqCast (by congr 1; omega : A.obj (n + 1 - 1) = A.obj n)).toFun y) =
          (kVecEqCast _).toFun ((A.obj (n + 1 + 1 - 1)).neg ((A.obj (n + 1 + 1 - 1)).neg
            ((kVecEqCast _).toFun ((A.d (n + 1 - 1)).toFun y))))
        have hD := pCastD A (by omega : n + 1 - 1 = n) y
        rw [pNegNeg, hD]; erw [pCastComp] }
    (fun n y => by rw [pCastComp]; rfl)
    (fun n x => by rw [pCastComp]; rfl)

/-- Strict cochain isomorphism `shiftNeg1 (shift1 A) ≅ A`. -/
private def shiftNeg1Shift1Iso (K : KField) (A : KCh K) :
    ChHomotopyEquiv K (shiftNeg1 K (shift1 K A)) A :=
  chIsoToHomotopy
    { f := fun n => kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega)
      comm := fun n y => by
        dsimp only [shift1, shiftNeg1] at y ⊢
        show (A.d n).toFun ((kVecEqCast (by congr 1; omega : A.obj (n - 1 + 1) = A.obj n)).toFun y) =
          (kVecEqCast _).toFun ((A.obj (n + 1 - 1 + 1)).neg ((kVecEqCast (by congr 1; omega :
            A.obj (n - 1 + 1 + 1) = A.obj (n + 1 - 1 + 1))).toFun
            ((A.obj (n - 1 + 1 + 1)).neg ((A.d (n - 1 + 1)).toFun y))))
        have hD := pCastD A (by omega : n - 1 + 1 = n) y
        rw [pMapNeg (kVecEqCast _), pNegNeg, hD]; erw [pCastComp] }
    { f := fun n => kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega)
      comm := fun n x => by
        dsimp only [shift1, shiftNeg1]
        show (A.obj (n + 1 - 1 + 1)).neg ((kVecEqCast (by congr 1; omega :
            A.obj (n - 1 + 1 + 1) = A.obj (n + 1 - 1 + 1))).toFun
            ((A.obj (n - 1 + 1 + 1)).neg ((A.d (n - 1 + 1)).toFun
              ((kVecEqCast (by congr 1; omega : A.obj n = A.obj (n - 1 + 1))).toFun x)))) =
          (kVecEqCast _).toFun ((A.d n).toFun x)
        rw [pMapNeg (kVecEqCast _), pNegNeg, pCastD A (by omega : n = n - 1 + 1), pCastComp] }
    (fun n x => by rw [pCastComp]; rfl)
    (fun n y => by rw [pCastComp]; rfl)

private def unitShM0 (K : KField) (F : ShCh K) :
    ChMap K F.c0 (curryP K (curryPhat K F)).c0 where
  f := fun n =>
    { toFun := fun x =>
        ((kVecEqCast (by dsimp only [shiftNeg1]; congr 1; omega :
            F.c1.obj n = (shiftNeg1 K F.c1).obj (n + 1))).toFun ((F.res.f n).toFun x),
         ((F.c0.obj n).neg x, ((shiftNeg1 K F.c1).obj n).zero))
      map_zero := Prod.ext
        (by rw [(F.res.f n).map_zero, (kVecEqCast _).map_zero]; rfl)
        (Prod.ext (pNegZero (F.c0.obj n)) rfl)
      map_add := fun x y => Prod.ext
        (by rw [(F.res.f n).map_add, (kVecEqCast _).map_add]; rfl)
        (Prod.ext (pNegAdd (F.c0.obj n) x y) (((shiftNeg1 K F.c1).obj n).zero_add _).symm)
      map_smul := fun r x => Prod.ext
        (by rw [(F.res.f n).map_smul, (kVecEqCast _).map_smul]; rfl)
        (Prod.ext (pNegSmul (F.c0.obj n) r x) (pSmulZero ((shiftNeg1 K F.c1).obj n) r).symm) }
  comm := fun n x => Prod.ext
    (by
      show (F.c1.obj (n + 1 + 1 - 1)).neg ((F.c1.obj (n + 1 + 1 - 1)).neg
          ((kVecEqCast _).toFun ((F.c1.d (n + 1 - 1)).toFun ((kVecEqCast _).toFun ((F.res.f n).toFun x))))) =
        (kVecEqCast _).toFun ((F.res.f (n + 1)).toFun ((F.c0.d n).toFun x))
      rw [pNegNeg, pCastD F.c1 (by omega : n = n + 1 - 1), pCastComp, F.res.comm n x])
    (Prod.ext
      (by
        show (F.c0.obj (n + 1)).add (F.c0.obj (n + 1)).zero ((F.c0.d n).toFun ((F.c0.obj n).neg x)) = _
        rw [(F.c0.obj (n + 1)).zero_add, pMapNeg (F.c0.d n)])
      (by
        show ((shiftNeg1 K F.c1).obj (n + 1)).add
            ((kVecEqCast _).toFun ((F.res.f n).toFun x))
            (((shiftNeg1 K F.c1).obj (n + 1)).add
              ((kVecEqCast _).toFun ((F.res.f n).toFun ((F.c0.obj n).neg x)))
              (((shiftNeg1 K F.c1).d n).toFun ((shiftNeg1 K F.c1).obj n).zero)) = _
        rw [((shiftNeg1 K F.c1).d n).map_zero, pAddZero,
            pMapNeg (F.res.f n), pMapNeg (kVecEqCast _), pAddNeg]))

private def unitShRetract (K : KField) (F : ShCh K) :
    ChMap K (curryP K (curryPhat K F)).c0 F.c0 where
  f := fun n =>
    { toFun := fun p => (F.c0.obj n).neg p.2.1
      map_zero := pNegZero (F.c0.obj n)
      map_add := fun p q => pNegAdd (F.c0.obj n) p.2.1 q.2.1
      map_smul := fun r p => pNegSmul (F.c0.obj n) r p.2.1 }
  comm := fun n p => by
    show (F.c0.d n).toFun ((F.c0.obj n).neg p.2.1) =
      (F.c0.obj (n + 1)).neg ((F.c0.obj (n + 1)).add (F.c0.obj (n + 1)).zero ((F.c0.d n).toFun p.2.1))
    rw [pMapNeg (F.c0.d n), (F.c0.obj (n + 1)).zero_add]

private theorem part2_curryUnit (K : KField) (F : ShCh K) :
    ∃ φ : ShChMap K F (curryP K (curryPhat K F)), IsShQiso K F (curryP K (curryPhat K F)) φ := by
  let e1 := shift1ShiftNeg1Iso K F.c1
  let φ : ShChMap K F (curryP K (curryPhat K F)) :=
    { m0 := unitShM0 K F
      m1 := e1.toMap
      comm := fun _ _ => rfl }
  refine ⟨φ, ?_, chHomotopyEquiv_isQuasiIso e1⟩
  let e0 : ChHomotopyEquiv K F.c0 (curryP K (curryPhat K F)).c0 :=
    { toMap := unitShM0 K F
      invMap := unitShRetract K F
      hA := fun n =>
        { toFun := fun _ => (F.c0.obj n).zero
          map_zero := rfl
          map_add := fun _ _ => ((F.c0.obj n).zero_add _).symm
          map_smul := fun r _ => (pSmulZero (F.c0.obj n) r).symm }
      hB := fun n =>
        { toFun := fun p => (p.2.2, ((F.c0.obj n).zero, ((shiftNeg1 K F.c1).obj n).zero))
          map_zero := rfl
          map_add := fun _ _ => Prod.ext rfl (Prod.ext ((F.c0.obj n).zero_add _).symm
            (((shiftNeg1 K F.c1).obj n).zero_add _).symm)
          map_smul := fun r _ => Prod.ext rfl (Prod.ext (pSmulZero (F.c0.obj n) r).symm
            (pSmulZero ((shiftNeg1 K F.c1).obj n) r).symm) }
      left_inv := fun n x => by
        show (F.c0.obj (n + 1)).add ((F.c0.d n).toFun (F.c0.obj n).zero) (F.c0.obj (n + 1)).zero =
          (F.c0.obj (n + 1)).add x ((F.c0.obj (n + 1)).neg ((F.c0.obj (n + 1)).neg ((F.c0.obj (n + 1)).neg x)))
        rw [(F.c0.d n).map_zero, (F.c0.obj (n + 1)).zero_add, pNegNeg, pAddNeg]
      right_inv := fun n p => Prod.ext
        (by
          let V := (shiftNeg1 K F.c1).obj (n + 1 + 1)
          let a := ((shiftNeg1 K F.c1).d (n + 1)).toFun p.2.2
          let b := (kVecEqCast (by dsimp only [shiftNeg1]; congr 1; omega :
            F.c1.obj (n + 1) = (shiftNeg1 K F.c1).obj (n + 1 + 1))).toFun ((F.res.f (n + 1)).toFun p.2.1)
          show V.add (V.neg a) (V.add p.1 (V.add b a)) =
            V.add p.1 (V.neg ((kVecEqCast _).toFun ((F.res.f (n + 1)).toFun ((F.c0.obj (n + 1)).neg p.2.1))))
          rw [pMapNeg (F.res.f (n + 1)), pMapNeg (kVecEqCast _), pNegNeg]
          calc
            V.add (V.neg a) (V.add p.1 (V.add b a))
                = V.add (V.neg a) (V.add (V.add p.1 b) a) := by rw [← V.add_assoc p.1 b a]
            _ = V.add (V.neg a) (V.add a (V.add p.1 b)) := by rw [V.add_comm (V.add p.1 b) a]
            _ = V.add (V.add (V.neg a) a) (V.add p.1 b) := (V.add_assoc (V.neg a) a _).symm
            _ = V.add p.1 b := by rw [V.neg_add_cancel, V.zero_add])
        (Prod.ext
          (by
            show (F.c0.obj (n + 1)).add
                ((F.c0.obj (n + 1)).add (F.c0.obj (n + 1)).zero ((F.c0.d n).toFun (F.c0.obj n).zero))
                (F.c0.obj (n + 1)).zero =
              (F.c0.obj (n + 1)).add p.2.1 ((F.c0.obj (n + 1)).neg ((F.c0.obj (n + 1)).neg ((F.c0.obj (n + 1)).neg p.2.1)))
            rw [(F.c0.d n).map_zero, (F.c0.obj (n + 1)).zero_add, (F.c0.obj (n + 1)).zero_add,
                pNegNeg, pAddNeg])
          (by
            show ((shiftNeg1 K F.c1).obj (n + 1)).add
                (((shiftNeg1 K F.c1).obj (n + 1)).add p.2.2
                  (((shiftNeg1 K F.c1).obj (n + 1)).add
                    ((kVecEqCast _).toFun ((F.res.f n).toFun (F.c0.obj n).zero))
                    (((shiftNeg1 K F.c1).d n).toFun ((shiftNeg1 K F.c1).obj n).zero)))
                ((shiftNeg1 K F.c1).obj (n + 1)).zero =
              ((shiftNeg1 K F.c1).obj (n + 1)).add p.2.2
                (((shiftNeg1 K F.c1).obj (n + 1)).neg ((shiftNeg1 K F.c1).obj (n + 1)).zero)
            rw [(F.res.f n).map_zero, (kVecEqCast _).map_zero, ((shiftNeg1 K F.c1).d n).map_zero,
                ((shiftNeg1 K F.c1).obj (n + 1)).zero_add, pAddZero, pAddZero, pNegZero, pAddZero])) }
  exact chHomotopyEquiv_isQuasiIso e0

private def counitCoShM0 (K : KField) (G : CoShCh K) :
    ChMap K (curryPhat K (curryP K G)).c0 G.c0 where
  f := fun n =>
    { toFun := fun p =>
        (G.c0.obj n).add ((G.c0.obj n).neg p.1.2)
          ((G.ext.f n).toFun ((kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
            (shiftNeg1 K (shift1 K G.c1)).obj n = G.c1.obj n)).toFun p.2))
      map_zero := by
        show (G.c0.obj n).add ((G.c0.obj n).neg (G.c0.obj n).zero)
          ((G.ext.f n).toFun ((kVecEqCast _).toFun ((shiftNeg1 K (shift1 K G.c1)).obj n).zero)) = _
        rw [pNegZero, (kVecEqCast _).map_zero, (G.ext.f n).map_zero, (G.c0.obj n).zero_add]
      map_add := fun p q => by
        let c := kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
          (shiftNeg1 K (shift1 K G.c1)).obj n = G.c1.obj n)
        show (G.c0.obj n).add ((G.c0.obj n).neg ((G.c0.obj n).add p.1.2 q.1.2))
          ((G.ext.f n).toFun (c.toFun (((shiftNeg1 K (shift1 K G.c1)).obj n).add p.2 q.2))) = _
        rw [pNegAdd]; erw [c.map_add]; rw [(G.ext.f n).map_add, pFour]
      map_smul := fun r p => by
        let c := kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
          (shiftNeg1 K (shift1 K G.c1)).obj n = G.c1.obj n)
        show (G.c0.obj n).add ((G.c0.obj n).neg ((G.c0.obj n).smul r p.1.2))
          ((G.ext.f n).toFun (c.toFun (((shiftNeg1 K (shift1 K G.c1)).obj n).smul r p.2))) = _
        rw [pNegSmul]; erw [c.map_smul]; rw [(G.ext.f n).map_smul, (G.c0.obj n).smul_add] }
  comm := fun n p => by
    show (G.c0.d n).toFun ((G.c0.obj n).add ((G.c0.obj n).neg p.1.2)
        ((G.ext.f n).toFun ((kVecEqCast _).toFun p.2))) =
      (G.c0.obj (n + 1)).add
        ((G.c0.obj (n + 1)).neg ((G.c0.obj (n + 1)).add ((G.ext.f (n + 1)).toFun p.1.1) ((G.c0.d n).toFun p.1.2)))
        ((G.ext.f (n + 1)).toFun ((kVecEqCast _).toFun
          (((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).add
            ((kVecEqCast _).toFun p.1.1)
            (((shiftNeg1 K (shift1 K G.c1)).d n).toFun p.2))))
    rw [(G.c0.d n).map_add, pMapNeg (G.c0.d n), G.ext.comm n,
        pNegAdd, (kVecEqCast _).map_add, (G.ext.f (n + 1)).map_add]
    have hcast : (kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
        (shiftNeg1 K (shift1 K G.c1)).obj (n + 1) = G.c1.obj (n + 1))).toFun
        ((kVecEqCast (by dsimp only [curryP, shift1, shiftNeg1]; congr 1; omega :
          (curryP K G).c1.obj n = (shiftNeg1 K (curryP K G).c1).obj (n + 1))).toFun p.1.1) = p.1.1 := by
      have h1 := pCastComp
        (by dsimp only [curryP, shift1, shiftNeg1]; congr 1; omega : (curryP K G).c1.obj n = (shiftNeg1 K (shift1 K G.c1)).obj (n + 1))
        (by dsimp only [shift1, shiftNeg1]; congr 1; omega : (shiftNeg1 K (shift1 K G.c1)).obj (n + 1) = G.c1.obj (n + 1))
        p.1.1
      exact h1
    have hd : (kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
        (shiftNeg1 K (shift1 K G.c1)).obj (n + 1) = G.c1.obj (n + 1))).toFun
        (((shiftNeg1 K (shift1 K G.c1)).d n).toFun p.2) =
        (G.c1.d n).toFun ((kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
          (shiftNeg1 K (shift1 K G.c1)).obj n = G.c1.obj n)).toFun p.2) :=
      ((shiftNeg1Shift1Iso K G.c1).toMap.comm n p.2).symm
    erw [hcast, hd]
    let V := G.c0.obj (n + 1)
    let u := (G.ext.f (n + 1)).toFun p.1.1
    let v := (G.c0.d n).toFun p.1.2
    let w := (G.ext.f (n + 1)).toFun ((G.c1.d n).toFun ((kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
      (shiftNeg1 K (shift1 K G.c1)).obj n = G.c1.obj n)).toFun p.2))
    show V.add (V.neg v) w = V.add (V.add (V.neg u) (V.neg v)) (V.add u w)
    calc
      V.add (V.neg v) w = V.add V.zero (V.add (V.neg v) w) := (V.zero_add _).symm
      _ = V.add (V.add (V.neg u) u) (V.add (V.neg v) w) := by rw [V.neg_add_cancel]
      _ = V.add (V.add (V.neg u) (V.neg v)) (V.add u w) := pFour V (V.neg u) u (V.neg v) w

private def counitCoShSection (K : KField) (G : CoShCh K) :
    ChMap K G.c0 (curryPhat K (curryP K G)).c0 where
  f := fun n =>
    { toFun := fun y => (((G.c1.obj (n + 1)).zero, (G.c0.obj n).neg y), ((shiftNeg1 K (shift1 K G.c1)).obj n).zero)
      map_zero := Prod.ext (Prod.ext rfl (pNegZero (G.c0.obj n))) rfl
      map_add := fun y₁ y₂ => Prod.ext
        (Prod.ext ((G.c1.obj (n + 1)).zero_add _).symm (pNegAdd (G.c0.obj n) y₁ y₂))
        (((shiftNeg1 K (shift1 K G.c1)).obj n).zero_add _).symm
      map_smul := fun r y => Prod.ext
        (Prod.ext (pSmulZero (G.c1.obj (n + 1)) r).symm (pNegSmul (G.c0.obj n) r y))
        (pSmulZero ((shiftNeg1 K (shift1 K G.c1)).obj n) r).symm }
  comm := fun n y => Prod.ext
    (Prod.ext
      (by
        show (G.c1.obj (n + 1 + 1)).neg ((G.c1.d (n + 1)).toFun (G.c1.obj (n + 1)).zero) = _
        rw [(G.c1.d (n + 1)).map_zero, pNegZero])
      (by
        show (G.c0.obj (n + 1)).add ((G.ext.f (n + 1)).toFun (G.c1.obj (n + 1)).zero)
          ((G.c0.d n).toFun ((G.c0.obj n).neg y)) = _
        rw [(G.ext.f (n + 1)).map_zero, (G.c0.obj (n + 1)).zero_add, pMapNeg (G.c0.d n)]))
    (by
      let c := kVecEqCast (by dsimp only [curryP, shift1, shiftNeg1]; congr 1; omega :
        (curryP K G).c1.obj n = (shiftNeg1 K (shift1 K G.c1)).obj (n + 1))
      show ((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).add
          (c.toFun ((curryP K G).c1.obj n).zero)
          (((shiftNeg1 K (shift1 K G.c1)).d n).toFun ((shiftNeg1 K (shift1 K G.c1)).obj n).zero) = _
      rw [c.map_zero, ((shiftNeg1 K (shift1 K G.c1)).d n).map_zero,
          ((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).zero_add])

private theorem part2_curryCounit (K : KField) (G : CoShCh K) :
    ∃ ψ : CoShChMap K (curryPhat K (curryP K G)) G, IsCoShQiso K (curryPhat K (curryP K G)) G ψ := by
  let e1 := shiftNeg1Shift1Iso K G.c1
  let ψ : CoShChMap K (curryPhat K (curryP K G)) G :=
    { m0 := counitCoShM0 K G
      m1 := e1.toMap
      comm := fun n z => by
        show (G.ext.f n).toFun ((kVecEqCast _).toFun z) =
          (G.c0.obj n).add ((G.c0.obj n).neg (G.c0.obj n).zero) ((G.ext.f n).toFun ((kVecEqCast _).toFun z))
        rw [pNegZero, (G.c0.obj n).zero_add] }
  refine ⟨ψ, ?_, chHomotopyEquiv_isQuasiIso e1⟩
  let e0 : ChHomotopyEquiv K (curryPhat K (curryP K G)).c0 G.c0 :=
    { toMap := counitCoShM0 K G
      invMap := counitCoShSection K G
      hA := fun n =>
        { toFun := fun p =>
            (((kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
                (shiftNeg1 K (shift1 K G.c1)).obj (n + 1) = G.c1.obj (n + 1))).toFun p.2,
              (G.c0.obj n).zero),
             ((shiftNeg1 K (shift1 K G.c1)).obj n).zero)
          map_zero := Prod.ext (Prod.ext (kVecEqCast _).map_zero rfl) rfl
          map_add := fun p q => Prod.ext
            (Prod.ext ((kVecEqCast _).map_add p.2 q.2) ((G.c0.obj n).zero_add _).symm)
            (((shiftNeg1 K (shift1 K G.c1)).obj n).zero_add _).symm
          map_smul := fun r p => Prod.ext
            (Prod.ext ((kVecEqCast _).map_smul r p.2) (pSmulZero (G.c0.obj n) r).symm)
            (pSmulZero ((shiftNeg1 K (shift1 K G.c1)).obj n) r).symm }
      hB := fun n =>
        { toFun := fun _ => (G.c0.obj n).zero
          map_zero := rfl
          map_add := fun _ _ => ((G.c0.obj n).zero_add _).symm
          map_smul := fun r _ => (pSmulZero (G.c0.obj n) r).symm }
      left_inv := fun n p => Prod.ext
        (Prod.ext
          (by
            show (G.c1.obj (n + 1 + 1)).add
                ((G.c1.obj (n + 1 + 1)).neg ((G.c1.d (n + 1)).toFun ((kVecEqCast _).toFun p.2)))
                ((kVecEqCast _).toFun (((shiftNeg1 K (shift1 K G.c1)).obj (n + 1 + 1)).add
                  ((kVecEqCast _).toFun p.1.1)
                  (((shiftNeg1 K (shift1 K G.c1)).d (n + 1)).toFun p.2))) =
              (G.c1.obj (n + 1 + 1)).add p.1.1 ((G.c1.obj (n + 1 + 1)).neg (G.c1.obj (n + 1 + 1)).zero)
            rw [(kVecEqCast _).map_add, pNegZero, pAddZero]
            have hcast : (kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
                (shiftNeg1 K (shift1 K G.c1)).obj (n + 1 + 1) = G.c1.obj (n + 1 + 1))).toFun
                ((kVecEqCast (by dsimp only [curryP, shift1, shiftNeg1]; congr 1; omega :
                  (curryP K G).c1.obj (n + 1) = (shiftNeg1 K (curryP K G).c1).obj (n + 1 + 1))).toFun p.1.1) =
                p.1.1 :=
              pCastComp
                (by dsimp only [curryP, shift1, shiftNeg1]; congr 1; omega : (curryP K G).c1.obj (n + 1) = (shiftNeg1 K (shift1 K G.c1)).obj (n + 1 + 1))
                (by dsimp only [shift1, shiftNeg1]; congr 1; omega : (shiftNeg1 K (shift1 K G.c1)).obj (n + 1 + 1) = G.c1.obj (n + 1 + 1))
                p.1.1
            have hd : (kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
                (shiftNeg1 K (shift1 K G.c1)).obj (n + 1 + 1) = G.c1.obj (n + 1 + 1))).toFun
                (((shiftNeg1 K (shift1 K G.c1)).d (n + 1)).toFun p.2) =
                (G.c1.d (n + 1)).toFun ((kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
                  (shiftNeg1 K (shift1 K G.c1)).obj (n + 1) = G.c1.obj (n + 1))).toFun p.2) :=
              ((shiftNeg1Shift1Iso K G.c1).toMap.comm (n + 1) p.2).symm
            erw [hcast, hd]
            rw [(G.c1.obj (n + 1 + 1)).add_comm p.1.1, ← (G.c1.obj (n + 1 + 1)).add_assoc]
            erw [(G.c1.obj (n + 1 + 1)).neg_add_cancel, (G.c1.obj (n + 1 + 1)).zero_add])
          (by
            show (G.c0.obj (n + 1)).add
                ((G.c0.obj (n + 1)).add ((G.ext.f (n + 1)).toFun ((kVecEqCast _).toFun p.2))
                  ((G.c0.d n).toFun (G.c0.obj n).zero))
                (G.c0.obj (n + 1)).zero =
              (G.c0.obj (n + 1)).add p.1.2
                ((G.c0.obj (n + 1)).neg ((G.c0.obj (n + 1)).neg
                  ((G.c0.obj (n + 1)).add ((G.c0.obj (n + 1)).neg p.1.2)
                    ((G.ext.f (n + 1)).toFun ((kVecEqCast _).toFun p.2)))))
            rw [(G.c0.d n).map_zero, pAddZero, pAddZero, pNegNeg,
                ← (G.c0.obj (n + 1)).add_assoc, pAddNeg, (G.c0.obj (n + 1)).zero_add]))
        (by
          show ((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).add
              (((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).add
                ((kVecEqCast _).toFun ((kVecEqCast _).toFun p.2))
                (((shiftNeg1 K (shift1 K G.c1)).d n).toFun ((shiftNeg1 K (shift1 K G.c1)).obj n).zero))
              ((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).zero =
            ((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).add p.2
              (((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).neg ((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).zero)
          have hcast : (kVecEqCast (by dsimp only [curryP, shift1, shiftNeg1]; congr 1; omega :
              (curryP K G).c1.obj n = (shiftNeg1 K (curryP K G).c1).obj (n + 1))).toFun
              ((kVecEqCast (by dsimp only [shift1, shiftNeg1]; congr 1; omega :
                (shiftNeg1 K (shift1 K G.c1)).obj (n + 1) = G.c1.obj (n + 1))).toFun p.2) = p.2 :=
            pCastComp
              (by dsimp only [shift1, shiftNeg1]; congr 1; omega : (shiftNeg1 K (shift1 K G.c1)).obj (n + 1) = G.c1.obj (n + 1))
              (by dsimp only [curryP, shift1, shiftNeg1]; congr 1; omega : G.c1.obj (n + 1) = (shiftNeg1 K (shift1 K G.c1)).obj (n + 1))
              p.2
          erw [hcast, ((shiftNeg1 K (shift1 K G.c1)).d n).map_zero,
              pAddZero, pAddZero, pNegZero, pAddZero])
      right_inv := fun n y => by
        show (G.c0.obj (n + 1)).add ((G.c0.d n).toFun (G.c0.obj n).zero) (G.c0.obj (n + 1)).zero =
          (G.c0.obj (n + 1)).add y ((G.c0.obj (n + 1)).neg
            ((G.c0.obj (n + 1)).add ((G.c0.obj (n + 1)).neg ((G.c0.obj (n + 1)).neg y))
              ((G.ext.f (n + 1)).toFun ((kVecEqCast _).toFun ((shiftNeg1 K (shift1 K G.c1)).obj (n + 1)).zero))))
        rw [(G.c0.d n).map_zero, (G.c0.obj (n + 1)).zero_add, pNegNeg,
            (kVecEqCast _).map_zero, (G.ext.f (n + 1)).map_zero, pAddZero, pAddNeg] }
  exact chHomotopyEquiv_isQuasiIso e0

/-! ## Section 4: Native Verdier Duality vs. Curry's Transported Verdier Duality -/

private lemma concCh_zero_of_ne (K : KField) (V : KVec K) {m : Int} (hm : m ≠ 0)
    (v : ((concCh K V).obj m).Carrier) : v = ((concCh K V).obj m).zero := by
  have hEq : (concCh K V).obj m = zeroVec K := by
    dsimp only [concCh]
    cases m with
    | ofNat k =>
      cases k with
      | zero => exact False.elim (hm rfl)
      | succ _ => rfl
    | negSucc _ => rfl
  have hcast : ∀ (W : KVec K) (hW : W = zeroVec K) (u : W.Carrier), u = W.zero := by
    intro W hW u; subst hW; cases u; rfl
  exact hcast _ hEq v

private lemma dualShC1_zero_of_ne (K : KField) {m : Int} (hm : m ≠ -1)
    (v : ((dualizingSh K).c1.obj m).Carrier) : v = ((dualizingSh K).c1.obj m).zero :=
  concCh_zero_of_ne K (kVecK K) (by omega : m + 1 ≠ 0) v

private lemma dualShC1_d_zero (K : KField) (m : Int) (v : ((dualizingSh K).c1.obj m).Carrier) :
    ((dualizingSh K).c1.d m).toFun v = ((dualizingSh K).c1.obj (m + 1)).zero := by
  show ((concCh K (kVecK K)).obj (m + 1 + 1)).neg ((concCh K (kVecK K)).obj (m + 1 + 1)).zero = _
  exact pNegZero _

private lemma dualShC0_zero (K : KField) (m : Int) (v : ((dualizingSh K).c0.obj m).Carrier) :
    v = ((dualizingSh K).c0.obj m).zero := by
  have hEq : (dualizingSh K).c0.obj m = zeroVec K := by
    dsimp only [dualizingSh, concCh]
    cases m with
    | ofNat k => cases k <;> rfl
    | negSucc _ => rfl
  have hcast : ∀ (W : KVec K) (hW : W = zeroVec K) (u : W.Carrier), u = W.zero := by
    intro W hW u; subst hW; cases u; rfl
  exact hcast _ hEq v

/-- Extract `(dualCh K G.c1).obj n` from `(homCh K (curryP K G).c1 (dualizingSh K).c1).obj n`. -/
private def homToDualC1 (K : KField) (G : CoShCh K) (n : Int) :
    KLin K ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj n) ((dualCh K G.c1).obj n) where
  toFun := fun f =>
    { toFun := fun x =>
        (kVecEqCast (by
          show (dualizingSh K).c1.obj (-1 - n + n) = kVecK K
          have h : (-1 - n + n : Int) = -1 := by omega
          rw [h]; rfl)).toFun
          ((f (-1 - n)).toFun
            ((kVecEqCast (by
              show G.c1.obj (-n) = (curryP K G).c1.obj (-1 - n)
              dsimp only [curryP, shift1]; congr 1; omega)).toFun x))
      map_zero := by rw [(kVecEqCast _).map_zero, (f _).map_zero, (kVecEqCast _).map_zero]
      map_add := fun x y => by rw [(kVecEqCast _).map_add, (f _).map_add, (kVecEqCast _).map_add]
      map_smul := fun r x => by rw [(kVecEqCast _).map_smul, (f _).map_smul, (kVecEqCast _).map_smul] }
  map_zero := pKLinExt fun _ => (kVecEqCast _).map_zero
  map_add := fun _ _ => pKLinExt fun _ => (kVecEqCast _).map_add _ _
  map_smul := fun _ _ => pKLinExt fun _ => (kVecEqCast _).map_smul _ _

private def dualC1ToHomAt (K : KField) (G : CoShCh K) (n : Int)
    (g : ((dualCh K G.c1).obj n).Carrier) (i : Int) :
    KLin K ((curryP K G).c1.obj i) ((dualizingSh K).c1.obj (i + n)) :=
  if h : i + n = -1 then
    { toFun := fun x =>
        (kVecEqCast (by
          show kVecK K = (dualizingSh K).c1.obj (i + n)
          rw [h]; rfl)).toFun
          (g.toFun ((kVecEqCast (by
            show (curryP K G).c1.obj i = G.c1.obj (-n)
            dsimp only [curryP, shift1]; congr 1; omega)).toFun x))
      map_zero := by rw [(kVecEqCast _).map_zero, g.map_zero, (kVecEqCast _).map_zero]
      map_add := fun x y => by rw [(kVecEqCast _).map_add, g.map_add, (kVecEqCast _).map_add]
      map_smul := fun r x => by rw [(kVecEqCast _).map_smul, g.map_smul, (kVecEqCast _).map_smul] }
  else
    { toFun := fun _ => ((dualizingSh K).c1.obj (i + n)).zero
      map_zero := rfl
      map_add := fun _ _ => (((dualizingSh K).c1.obj (i + n)).zero_add _).symm
      map_smul := fun r _ => (pSmulZero ((dualizingSh K).c1.obj (i + n)) r).symm }

/-- Embed `(dualCh K G.c1).obj n` into `(homCh K (curryP K G).c1 (dualizingSh K).c1).obj n`. -/
private def dualC1ToHom (K : KField) (G : CoShCh K) (n : Int) :
    KLin K ((dualCh K G.c1).obj n) ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj n) where
  toFun := fun g i => dualC1ToHomAt K G n g i
  map_zero := funext fun i => by
    dsimp only [dualC1ToHomAt]
    by_cases h : i + n = -1
    · simp only [h, ↓reduceDIte]; apply pKLinExt; intro _; exact (kVecEqCast _).map_zero
    · simp only [h, ↓reduceDIte]; rfl
  map_add := fun g₁ g₂ => funext fun i => pKLinExt fun x => by
    change (dualC1ToHomAt K G n (((dualCh K G.c1).obj n).add g₁ g₂) i).toFun x =
      ((dualizingSh K).c1.obj (i + n)).add
        ((dualC1ToHomAt K G n g₁ i).toFun x) ((dualC1ToHomAt K G n g₂ i).toFun x)
    dsimp only [dualC1ToHomAt]
    by_cases h : i + n = -1
    · simp only [h, ↓reduceDIte]; exact (kVecEqCast _).map_add _ _
    · simp only [h, ↓reduceDIte]; exact (((dualizingSh K).c1.obj (i + n)).zero_add _).symm
  map_smul := fun r g => funext fun i => pKLinExt fun x => by
    change (dualC1ToHomAt K G n (((dualCh K G.c1).obj n).smul r g) i).toFun x =
      ((dualizingSh K).c1.obj (i + n)).smul r ((dualC1ToHomAt K G n g i).toFun x)
    dsimp only [dualC1ToHomAt]
    by_cases h : i + n = -1
    · simp only [h, ↓reduceDIte]; exact (kVecEqCast _).map_smul r _
    · simp only [h, ↓reduceDIte]; exact (pSmulZero ((dualizingSh K).c1.obj (i + n)) r).symm

private lemma homToDualC1_dualC1ToHom (K : KField) (G : CoShCh K) (n : Int)
    (g : ((dualCh K G.c1).obj n).Carrier) :
    (homToDualC1 K G n).toFun ((dualC1ToHom K G n).toFun g) = g := by
  apply pKLinExt; intro x
  dsimp only [homToDualC1, dualC1ToHom, dualC1ToHomAt]
  have h : (-1 - n + n : Int) = -1 := by omega
  simp only [h, ↓reduceDIte]
  rw [pCastComp, pCastRefl, pCastComp, pCastRefl]

private lemma dualC1ToHom_homToDualC1 (K : KField) (G : CoShCh K) (n : Int)
    (f : ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj n).Carrier) :
    (dualC1ToHom K G n).toFun ((homToDualC1 K G n).toFun f) = f := by
  funext i; apply pKLinExt; intro x
  dsimp only [dualC1ToHom, dualC1ToHomAt, homToDualC1]
  by_cases h : i + n = -1
  · simp only [h, ↓reduceDIte]
    have hi : i = -1 - n := by omega
    subst hi
    rw [pCastComp, pCastRefl, pCastComp, pCastRefl]
  · simp only [h, ↓reduceDIte]
    exact (dualShC1_zero_of_ne K h _).symm

/-- Key differential formula for `homToDualC1` on `homCh`. -/
private lemma homToDualC1_d (K : KField) (G : CoShCh K) (m : Int)
    (f : ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj m).Carrier)
    (x : (G.c1.obj (-(m + 1))).Carrier) :
    ((homToDualC1 K G (m + 1)).toFun
      (((homCh K (curryP K G).c1 (dualizingSh K).c1).d m).toFun f)).toFun x =
    (signLin K (m + 1) (kVecK K)).toFun
      ((kVecK K).neg
        (((homToDualC1 K G m).toFun f).toFun
          ((kVecEqCast (by congr 1; omega : G.c1.obj (-(m + 1) + 1) = G.c1.obj (-m))).toFun
            ((G.c1.d (-(m + 1))).toFun x)))) := by
  dsimp only [homToDualC1]
  change (kVecEqCast _).toFun
    (((dualizingSh K).c1.obj (-1 - (m + 1) + (m + 1))).add
      ((kVecEqCast _).toFun (((dualizingSh K).c1.d (-1 - (m + 1) + m)).toFun _))
      ((signLin K (m + 1) _).toFun ((kVecEqCast _).toFun
        ((f (-1 - (m + 1) + 1)).toFun
          (((curryP K G).c1.d (-1 - (m + 1))).toFun ((kVecEqCast _).toFun x)))))) = _
  rw [dualShC1_d_zero, (kVecEqCast _).map_zero, ((dualizingSh K).c1.obj _).zero_add,
      pSignComm (m + 1) (kVecEqCast _)]
  congr 1
  show (kVecEqCast _).toFun ((kVecEqCast _).toFun
    ((f (-1 - (m + 1) + 1)).toFun
      (((curryP K G).c1.obj (-1 - (m + 1) + 1)).neg
        ((G.c1.d (-1 - (m + 1) + 1)).toFun ((kVecEqCast _).toFun x))))) = _
  erw [pMapNeg (f _), pMapNeg (kVecEqCast _), pMapNeg (kVecEqCast _)]
  congr 1
  rw [pCastComp]
  have hfi : ∀ (i₁ i₂ : Int) (hi : i₁ = i₂) (h0 : i₁ + m = -1) (u : ((curryP K G).c1.obj i₁).Carrier),
      (kVecEqCast (by
        show (dualizingSh K).c1.obj (i₂ + m) = kVecK K
        have : i₂ + m = -1 := by omega
        rw [this]; rfl)).toFun ((f i₂).toFun ((kVecEqCast (by rw [hi])).toFun u)) =
      (kVecEqCast (by
        show (dualizingSh K).c1.obj (i₁ + m) = kVecK K
        have : i₁ + m = -1 := by omega
        rw [this]; rfl)).toFun ((f i₁).toFun u) := by
    intro i₁ i₂ hi _ u; subst hi; rfl
  have hEq := hfi (-1 - (m + 1) + 1) (-1 - m) (by omega) (by omega)
    ((G.c1.d (-1 - (m + 1) + 1)).toFun ((kVecEqCast (by congr 1; omega)).toFun x))
  rw [← hEq]
  congr 1
  have hD := pCastD G.c1 (by omega : -(m + 1) = -1 - (m + 1) + 1) x
  dsimp only [curryP, shift1]
  erw [hD, pCastComp, pCastComp]

/-- Strict cochain isomorphism `(curryPhat (RHomSh (curryP G) dualizingSh)).c1 ≅ (nativeDual G).c1`. -/
private def transpC1ToNatC1 (K : KField) (G : CoShCh K) :
    ChMap K (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1 (nativeDual K G).c1 where
  f := fun n =>
    { toFun := fun f =>
        (signLin K (n + 1) ((nativeDual K G).c1.obj n)).toFun ((homToDualC1 K G (n - 1)).toFun f)
      map_zero := by
        dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, nativeDual, shiftNeg1]
        rw [(homToDualC1 K G (n - 1)).map_zero, (signLin K _ _).map_zero]
      map_add := fun a b => by
        dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, nativeDual, shiftNeg1]
        erw [(homToDualC1 K G (n - 1)).map_add, (signLin K _ _).map_add]
      map_smul := fun r a => by
        dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, nativeDual, shiftNeg1]
        erw [(homToDualC1 K G (n - 1)).map_smul, (signLin K _ _).map_smul] }
  comm := fun n f => pKLinExt fun x => by
    change (((shiftNeg1 K (dualCh K G.c1)).d n).toFun
        ((signLin K (n + 1) ((nativeDual K G).c1.obj n)).toFun ((homToDualC1 K G (n - 1)).toFun f))).toFun x =
      ((signLin K (n + 1 + 1) ((nativeDual K G).c1.obj (n + 1))).toFun
        ((homToDualC1 K G (n + 1 - 1)).toFun
          (((shiftNeg1 K (homCh K (curryP K G).c1 (dualizingSh K).c1)).d n).toFun f))).toFun x
    erw [pShiftNeg1DualD G.c1 n]
    erw [pSignDualEval, pSignDualEval]
    have hcast : ∀ (m₁ m₂ : Int) (hm : m₁ = m₂)
        (u : ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj m₁).Carrier) (y : (G.c1.obj (-m₂)).Carrier),
        ((homToDualC1 K G m₂).toFun ((kVecEqCast (by rw [hm])).toFun u)).toFun y =
        ((homToDualC1 K G m₁).toFun u).toFun ((kVecEqCast (by rw [hm])).toFun y) := by
      intro m₁ m₂ hm u y; subst hm; rfl
    have hNegEval : ∀ (m : Int) (u : ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj m).Carrier)
        (y : (G.c1.obj (-m)).Carrier),
        ((homToDualC1 K G m).toFun (((homCh K (curryP K G).c1 (dualizingSh K).c1).obj m).neg u)).toFun y =
        (kVecK K).neg (((homToDualC1 K G m).toFun u).toFun y) := by
      intro m u y
      rw [pMapNeg (homToDualC1 K G m)]; rfl
    change _ = (signLin K (n + 1 + 1) (kVecK K)).toFun
      (((homToDualC1 K G (n + 1 - 1)).toFun
        (((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1 - 1)).neg
          ((kVecEqCast _).toFun (((homCh K (curryP K G).c1 (dualizingSh K).c1).d (n - 1)).toFun f)))).toFun x)
    rw [hNegEval, hcast (n - 1 + 1) (n + 1 - 1) (by omega), homToDualC1_d K G (n - 1) f,
        pSignNeg, pSignNeg, pSignNeg, pNegNeg,
        pSignCongr (by omega : (n + 1 + 1) % 2 = (n - 1 + 1) % 2), pSignIdem]
    -- On LHS: neg (sign (n - 1 + 1) (sign (n + 1) v)) = v!
    rw [pSignCongr (by omega : (n + 1) % 2 = (n - 1 + 1 + 1) % 2), pSignSucc,
        pNegNeg, pSignCongr (by omega : (n - 1 + 1 + 1) % 2 = (n - 1) % 2), pSignIdem]

private def natC1ToTranspC1 (K : KField) (G : CoShCh K) :
    ChMap K (nativeDual K G).c1 (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1 where
  f := fun n =>
    { toFun := fun g =>
        (dualC1ToHom K G (n - 1)).toFun ((signLin K (n + 1) ((nativeDual K G).c1.obj n)).toFun g)
      map_zero := by
        dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, nativeDual, shiftNeg1]
        rw [(signLin K _ _).map_zero, (dualC1ToHom K G (n - 1)).map_zero]
      map_add := fun a b => by
        dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, nativeDual, shiftNeg1]
        erw [(signLin K _ _).map_add, (dualC1ToHom K G (n - 1)).map_add]
      map_smul := fun r a => by
        dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, nativeDual, shiftNeg1]
        erw [(signLin K _ _).map_smul, (dualC1ToHom K G (n - 1)).map_smul] }
  comm := fun n g => by
    have hinj : ∀ a b : ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).Carrier,
        ((transpC1ToNatC1 K G).f (n + 1)).toFun a = ((transpC1ToNatC1 K G).f (n + 1)).toFun b → a = b := by
      intro a b hab
      have h1 := congrArg (fun z => (dualC1ToHom K G (n + 1 - 1)).toFun
        ((signLin K (n + 1 + 1) ((nativeDual K G).c1.obj (n + 1))).toFun z)) hab
      dsimp only [transpC1ToNatC1, nativeDual, shiftNeg1] at h1
      erw [pSignIdem, pSignIdem, dualC1ToHom_homToDualC1, dualC1ToHom_homToDualC1] at h1
      exact h1
    apply hinj
    rw [← (transpC1ToNatC1 K G).comm n]
    show ((nativeDual K G).c1.d n).toFun
        ((signLin K (n + 1) ((dualCh K G.c1).obj (n - 1))).toFun
          ((homToDualC1 K G (n - 1)).toFun ((dualC1ToHom K G (n - 1)).toFun
            ((signLin K (n + 1) ((dualCh K G.c1).obj (n - 1))).toFun g)))) =
      (signLin K (n + 1 + 1) ((dualCh K G.c1).obj (n + 1 - 1))).toFun
        ((homToDualC1 K G (n + 1 - 1)).toFun ((dualC1ToHom K G (n + 1 - 1)).toFun
          ((signLin K (n + 1 + 1) ((dualCh K G.c1).obj (n + 1 - 1))).toFun (((nativeDual K G).c1.d n).toFun g))))
    erw [homToDualC1_dualC1ToHom, pSignIdem, homToDualC1_dualC1ToHom, pSignIdem]

private lemma transpC1_isQuasiIso (K : KField) (G : CoShCh K) :
    IsQuasiIso K (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1
      (nativeDual K G).c1 (transpC1ToNatC1 K G) :=
  chHomotopyEquiv_isQuasiIso (chIsoToHomotopy (transpC1ToNatC1 K G) (natC1ToTranspC1 K G)
    (fun n g => by
      show (signLin K (n + 1) ((dualCh K G.c1).obj (n - 1))).toFun ((homToDualC1 K G (n - 1)).toFun
        ((dualC1ToHom K G (n - 1)).toFun ((signLin K (n + 1) ((dualCh K G.c1).obj (n - 1))).toFun g))) = g
      erw [homToDualC1_dualC1ToHom, pSignIdem])
    (fun n f => by
      show (dualC1ToHom K G (n - 1)).toFun ((signLin K (n + 1) ((dualCh K G.c1).obj (n - 1))).toFun
        ((signLin K (n + 1) ((dualCh K G.c1).obj (n - 1))).toFun ((homToDualC1 K G (n - 1)).toFun f))) = f
      erw [pSignIdem, dualC1ToHom_homToDualC1]))

/-- Extract `(dualCh K G.c0).obj n` from `(RHomSh K (curryP K G) (dualizingSh K)).c0.obj n`. -/
private def extractG0 (K : KField) (G : CoShCh K) (n : Int) :
    KLin K ((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n) ((dualCh K G.c0).obj n) where
  toFun := fun a =>
    { toFun := fun x0 =>
        (kVecEqCast (by
          show (dualizingSh K).c1.obj (-n + n - 1) = kVecK K
          have h : (-n + n - 1 : Int) = -1 := by omega
          rw [h]; rfl)).toFun
          (((a.1.1 (-n)).toFun ((G.c1.obj (-n + 1)).zero, x0)).2)
      map_zero := by
        have h0 : ((G.c1.obj (-n + 1)).zero, (G.c0.obj (-n)).zero) = ((curryP K G).c0.obj (-n)).zero := rfl
        rw [h0, (a.1.1 (-n)).map_zero]; exact (kVecEqCast _).map_zero
      map_add := fun x y => by
        have ha : (((G.c1.obj (-n + 1)).zero, (G.c0.obj (-n)).add x y) : ((curryP K G).c0.obj (-n)).Carrier) =
            ((curryP K G).c0.obj (-n)).add ((G.c1.obj (-n + 1)).zero, x) ((G.c1.obj (-n + 1)).zero, y) :=
          Prod.ext ((G.c1.obj (-n + 1)).zero_add _).symm rfl
        have h1 := congrArg (fun u => ((a.1.1 (-n)).toFun u).2) ha
        erw [(a.1.1 (-n)).map_add] at h1
        exact (congrArg (kVecEqCast _).toFun h1).trans ((kVecEqCast _).map_add _ _)
      map_smul := fun r x => by
        have hs : (((G.c1.obj (-n + 1)).zero, (G.c0.obj (-n)).smul r x) : ((curryP K G).c0.obj (-n)).Carrier) =
            ((curryP K G).c0.obj (-n)).smul r ((G.c1.obj (-n + 1)).zero, x) :=
          Prod.ext (pSmulZero (G.c1.obj (-n + 1)) r).symm rfl
        have h1 := congrArg (fun u => ((a.1.1 (-n)).toFun u).2) hs
        erw [(a.1.1 (-n)).map_smul] at h1
        exact (congrArg (kVecEqCast _).toFun h1).trans ((kVecEqCast _).map_smul r _) }
  map_zero := pKLinExt fun _ => (kVecEqCast _).map_zero
  map_add := fun _ _ => pKLinExt fun _ => (kVecEqCast _).map_add _ _
  map_smul := fun _ _ => pKLinExt fun _ => (kVecEqCast _).map_smul _ _

/-- Extract `(nativeDual K G).c1.obj n` from `(RHomSh K (curryP K G) (dualizingSh K)).c0.obj n`. -/
private def extractG1 (K : KField) (G : CoShCh K) (n : Int) :
    KLin K ((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n) ((nativeDual K G).c1.obj n) where
  toFun := fun a =>
    { toFun := fun x1 =>
        (kVecEqCast (by
          show (dualizingSh K).c1.obj (-n + n - 1) = kVecK K
          have h : (-n + n - 1 : Int) = -1 := by omega
          rw [h]; rfl)).toFun
          (((a.1.1 (-n)).toFun
            ((kVecEqCast (by congr 1; omega : G.c1.obj (-(n - 1)) = G.c1.obj (-n + 1))).toFun x1,
             (G.c0.obj (-n)).zero)).2)
      map_zero := by
        rw [(kVecEqCast _).map_zero]
        have h0 : ((G.c1.obj (-n + 1)).zero, (G.c0.obj (-n)).zero) = ((curryP K G).c0.obj (-n)).zero := rfl
        rw [h0, (a.1.1 (-n)).map_zero]; exact (kVecEqCast _).map_zero
      map_add := fun x y => by
        let c1 := kVecEqCast (by congr 1; omega : G.c1.obj (-(n - 1)) = G.c1.obj (-n + 1))
        have ha : ((c1.toFun ((G.c1.obj (-(n - 1))).add x y), (G.c0.obj (-n)).zero) : ((curryP K G).c0.obj (-n)).Carrier) =
            ((curryP K G).c0.obj (-n)).add (c1.toFun x, (G.c0.obj (-n)).zero) (c1.toFun y, (G.c0.obj (-n)).zero) :=
          Prod.ext (c1.map_add x y) ((G.c0.obj (-n)).zero_add _).symm
        have h1 := congrArg (fun u => ((a.1.1 (-n)).toFun u).2) ha
        erw [(a.1.1 (-n)).map_add] at h1
        exact (congrArg (kVecEqCast _).toFun h1).trans ((kVecEqCast _).map_add _ _)
      map_smul := fun r x => by
        let c1 := kVecEqCast (by congr 1; omega : G.c1.obj (-(n - 1)) = G.c1.obj (-n + 1))
        have hs : ((c1.toFun ((G.c1.obj (-(n - 1))).smul r x), (G.c0.obj (-n)).zero) : ((curryP K G).c0.obj (-n)).Carrier) =
            ((curryP K G).c0.obj (-n)).smul r (c1.toFun x, (G.c0.obj (-n)).zero) :=
          Prod.ext (c1.map_smul r x) (pSmulZero (G.c0.obj (-n)) r).symm
        have h1 := congrArg (fun u => ((a.1.1 (-n)).toFun u).2) hs
        erw [(a.1.1 (-n)).map_smul] at h1
        exact (congrArg (kVecEqCast _).toFun h1).trans ((kVecEqCast _).map_smul r _) }
  map_zero := pKLinExt fun _ => (kVecEqCast _).map_zero
  map_add := fun _ _ => pKLinExt fun _ => (kVecEqCast _).map_add _ _
  map_smul := fun _ _ => pKLinExt fun _ => (kVecEqCast _).map_smul _ _

/-- Compute the `.2` component of `((sheafInjRes K (dualizingSh K)).c0.d m).toFun w`. -/
private lemma injDualSh_d_snd (K : KField) (m : Int)
    (w : ((sheafInjRes K (dualizingSh K)).c0.obj m).Carrier) :
    (((sheafInjRes K (dualizingSh K)).c0.d m).toFun w).2 =
    (kVecEqCast (by dsimp only [shiftNeg1]; congr 1; omega :
      (dualizingSh K).c1.obj m = (shiftNeg1 K (dualizingSh K).c1).obj (m + 1))).toFun w.1.2 := by
  show ((shiftNeg1 K (dualizingSh K).c1).obj (m + 1)).add
      ((kVecEqCast _).toFun (((dualizingSh K).c1.obj m).add w.1.2
        (((dualizingSh K).c1.obj m).neg ((dualizingSh K).c1.obj m).zero)))
      (((shiftNeg1 K (dualizingSh K).c1).d m).toFun w.2) = _
  rw [pNegZero, pAddZero]
  have hd : (((shiftNeg1 K (dualizingSh K).c1).d m).toFun w.2) =
      ((shiftNeg1 K (dualizingSh K).c1).obj (m + 1)).zero := by
    show ((dualizingSh K).c1.obj (m + 1 - 1)).neg ((kVecEqCast _).toFun (((dualizingSh K).c1.d (m - 1)).toFun w.2)) = _
    rw [dualShC1_d_zero K (m - 1) w.2, (kVecEqCast _).map_zero, pNegZero]; rfl
  rw [hd, pAddZero]

/-- Differential formula for `extractG0` on `H.c0.d n a`. -/
private lemma extractG0_d (K : KField) (G : CoShCh K) (n : Int)
    (a : ((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n).Carrier) :
    (extractG0 K G (n + 1)).toFun (((RHomSh K (curryP K G) (dualizingSh K)).c0.d n).toFun a) =
    ((dualCh K G.c0).d n).toFun ((extractG0 K G n).toFun a) := by
  apply pKLinExt; intro x0
  show (kVecEqCast _).toFun
    ((((sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + (n + 1))).add
      ((kVecEqCast _).toFun (((sheafInjRes K (dualizingSh K)).c0.d (-(n + 1) + n)).toFun
        ((a.1.1 (-(n + 1))).toFun ((G.c1.obj (-(n + 1) + 1)).zero, x0))))
      ((signLin K (n + 1) _).toFun ((kVecEqCast _).toFun
        ((a.1.1 (-(n + 1) + 1)).toFun (((curryP K G).c0.d (-(n + 1))).toFun
          ((G.c1.obj (-(n + 1) + 1)).zero, x0)))))).2) = _
  -- Evaluate the first term: by naturality of a, ((a.1.1 (-(n+1))) (0, x0)).1.2 = (a.1.2 _) 0 = 0!
  have h1 : (((kVecEqCast (by congr 1; omega :
      (sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + n + 1) =
      (sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + (n + 1)))).toFun
        (((sheafInjRes K (dualizingSh K)).c0.d (-(n + 1) + n)).toFun
          ((a.1.1 (-(n + 1))).toFun ((G.c1.obj (-(n + 1) + 1)).zero, x0)))).2) =
      ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).zero := by
    have hproj : ∀ {m₁ m₂ : Int} (hm : m₁ = m₂)
        (u : ((sheafInjRes K (dualizingSh K)).c0.obj m₁).Carrier),
        (((kVecEqCast (by rw [hm] : (sheafInjRes K (dualizingSh K)).c0.obj m₁ =
          (sheafInjRes K (dualizingSh K)).c0.obj m₂)).toFun u).2) =
        (kVecEqCast (by dsimp only [sheafInjRes, coconeCh, shiftNeg1]; congr 1; omega :
          (shiftNeg1 K (dualizingSh K).c1).obj m₁ = (shiftNeg1 K (dualizingSh K).c1).obj m₂)).toFun u.2 := by
      intro m₁ m₂ hm u; subst hm; rfl
    rw [hproj (by omega : -(n + 1) + n + 1 = -(n + 1) + (n + 1)), injDualSh_d_snd]
    have hnat := a.2 (-(n + 1)) ((G.c1.obj (-(n + 1) + 1)).zero, x0)
    change ((a.1.1 (-(n + 1))).toFun ((G.c1.obj (-(n + 1) + 1)).zero, x0)).1.2 =
      (a.1.2 (-(n + 1))).toFun ((curryP K G).c1.obj (-(n + 1))).zero at hnat
    rw [hnat, (a.1.2 _).map_zero]; erw [(kVecEqCast _).map_zero, (kVecEqCast _).map_zero]
  change (kVecEqCast _).toFun
    (((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).add
      (((kVecEqCast (by congr 1; omega :
          (sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + n + 1) =
          (sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + (n + 1)))).toFun
        (((sheafInjRes K (dualizingSh K)).c0.d (-(n + 1) + n)).toFun
          ((a.1.1 (-(n + 1))).toFun ((G.c1.obj (-(n + 1) + 1)).zero, x0)))).2)
      (((signLin K (n + 1) ((sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + (n + 1)))).toFun
        ((kVecEqCast (by congr 1; omega :
          (sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + 1 + n) =
          (sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + (n + 1)))).toFun
          ((a.1.1 (-(n + 1) + 1)).toFun (((curryP K G).c0.d (-(n + 1))).toFun
            ((G.c1.obj (-(n + 1) + 1)).zero, x0))))).2)) = _
  rw [h1, ((shiftNeg1 K (dualizingSh K).c1).obj _).zero_add]
  have hsign2 : ∀ (V W : KVec K) (m : Int) (p : (sumVec K V W).Carrier),
      (((signLin K m (sumVec K V W)).toFun p).2) = (signLin K m W).toFun p.2 := by
    intro V W m p; unfold signLin; dsimp only; by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> rfl
  dsimp only [sheafInjRes, coconeCh]
  rw [hsign2, pSignComm (n + 1) (kVecEqCast _)]
  show (signLin K (n + 1) (kVecK K)).toFun _ = (signLin K (n + 1) (kVecK K)).toFun _
  congr 1
  -- Inside: ((curryP K G).c0.d (-(n+1))) (0, x0) = (0, G.c0.d (-(n+1)) x0)
  have hd0 : ((curryP K G).c0.d (-(n + 1))).toFun ((G.c1.obj (-(n + 1) + 1)).zero, x0) =
      ((G.c1.obj (-(n + 1) + 1 + 1)).zero, (G.c0.d (-(n + 1))).toFun x0) := by
    apply Prod.ext
    · show (G.c1.obj _).neg ((G.c1.d _).toFun (G.c1.obj _).zero) = _
      rw [(G.c1.d _).map_zero, pNegZero]
    · show (G.c0.obj _).add ((G.ext.f _).toFun (G.c1.obj _).zero) ((G.c0.d _).toFun x0) = _
      rw [(G.ext.f _).map_zero, (G.c0.obj _).zero_add]
  rw [hd0]
  -- Cast index -(n+1)+1 = -n
  have hidx : ∀ (i₁ i₂ : Int) (hi : i₁ = i₂) (h0 : i₁ + n = 0) (u : ((curryP K G).c0.obj i₁).Carrier),
      (kVecEqCast (by
        show (dualizingSh K).c1.obj (i₂ + n - 1) = kVecK K
        have : i₂ + n - 1 = -1 := by omega
        rw [this]; rfl)).toFun (((a.1.1 i₂).toFun ((kVecEqCast (by rw [hi])).toFun u)).2) =
      (kVecEqCast (by
        show (dualizingSh K).c1.obj (i₁ + n - 1) = kVecK K
        have : i₁ + n - 1 = -1 := by omega
        rw [this]; rfl)).toFun (((a.1.1 i₁).toFun u).2) := by
    intro i₁ i₂ hi _ u; subst hi; rfl
  have hproj2 : ∀ {m₁ m₂ : Int} (hm : m₁ = m₂)
      (u : ((sheafInjRes K (dualizingSh K)).c0.obj m₁).Carrier),
      (((kVecEqCast (by rw [hm] : (sheafInjRes K (dualizingSh K)).c0.obj m₁ =
        (sheafInjRes K (dualizingSh K)).c0.obj m₂)).toFun u).2) =
      (kVecEqCast (by dsimp only [sheafInjRes, coconeCh, shiftNeg1]; congr 1; omega :
        (shiftNeg1 K (dualizingSh K).c1).obj m₁ = (shiftNeg1 K (dualizingSh K).c1).obj m₂)).toFun u.2 := by
    intro m₁ m₂ hm u; subst hm; rfl
  erw [hproj2 (by omega : -(n + 1) + 1 + n = -(n + 1) + (n + 1)), pCastComp,
      ← hidx (-(n + 1) + 1) (-n) (by omega) (by omega)]
  have hPairCast : ∀ (m₁ m₂ : Int) (hm : m₁ = m₂) (y : (G.c0.obj m₁).Carrier),
      (kVecEqCast (by rw [hm] : (curryP K G).c0.obj m₁ = (curryP K G).c0.obj m₂)).toFun
        ((G.c1.obj (m₁ + 1)).zero, y) =
      ((G.c1.obj (m₂ + 1)).zero, (kVecEqCast (by rw [hm])).toFun y) := by
    intro m₁ m₂ hm y; subst hm; rfl
  rw [hPairCast (-(n + 1) + 1) (-n) (by omega) ((G.c0.d (-(n + 1))).toFun x0)]
  rfl

/-- Differential formula for `extractG1` on `H.c0.d n a`. -/
private lemma extractG1_d (K : KField) (G : CoShCh K) (n : Int)
    (a : ((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n).Carrier)
    (x1 : (G.c1.obj (-(n + 1 - 1))).Carrier) :
    ((extractG1 K G (n + 1)).toFun (((RHomSh K (curryP K G) (dualizingSh K)).c0.d n).toFun a)).toFun x1 =
    (kVecK K).add
      (((homToDualC1 K G n).toFun a.1.2).toFun ((kVecEqCast (by congr 1; omega)).toFun x1))
      ((signLin K (n + 1) (kVecK K)).toFun
        ((kVecK K).add
          (((extractG0 K G n).toFun a).toFun ((G.ext.f (-n)).toFun ((kVecEqCast (by congr 1; omega)).toFun x1)))
          ((kVecK K).neg
            (((extractG1 K G n).toFun a).toFun
              ((kVecEqCast (by congr 1; omega : G.c1.obj (-(n + 1 - 1) + 1) = G.c1.obj (-(n - 1)))).toFun
                ((G.c1.d (-(n + 1 - 1))).toFun x1)))))) := by
  let x1' := (kVecEqCast (by congr 1; omega : G.c1.obj (-(n + 1 - 1)) = G.c1.obj (-(n + 1) + 1))).toFun x1
  show (kVecEqCast _).toFun
    ((((sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + (n + 1))).add
      ((kVecEqCast _).toFun (((sheafInjRes K (dualizingSh K)).c0.d (-(n + 1) + n)).toFun
        ((a.1.1 (-(n + 1))).toFun (x1', (G.c0.obj (-(n + 1))).zero))))
      ((signLin K (n + 1) _).toFun ((kVecEqCast _).toFun
        ((a.1.1 (-(n + 1) + 1)).toFun (((curryP K G).c0.d (-(n + 1))).toFun
          (x1', (G.c0.obj (-(n + 1))).zero)))))).2) = _
  change (kVecEqCast _).toFun
    (((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).add _ _) = _
  rw [(kVecEqCast _).map_add]
  have hproj : ∀ {m₁ m₂ : Int} (hm : m₁ = m₂)
      (u : ((sheafInjRes K (dualizingSh K)).c0.obj m₁).Carrier),
      (((kVecEqCast (by rw [hm] : (sheafInjRes K (dualizingSh K)).c0.obj m₁ =
        (sheafInjRes K (dualizingSh K)).c0.obj m₂)).toFun u).2) =
      (kVecEqCast (by dsimp only [sheafInjRes, coconeCh, shiftNeg1]; congr 1; omega :
        (shiftNeg1 K (dualizingSh K).c1).obj m₁ = (shiftNeg1 K (dualizingSh K).c1).obj m₂)).toFun u.2 := by
    intro m₁ m₂ hm u; subst hm; rfl
  have hsign2 : ∀ (V W : KVec K) (m : Int) (p : (sumVec K V W).Carrier),
      (((signLin K m (sumVec K V W)).toFun p).2) = (signLin K m W).toFun p.2 := by
    intro V W m p; unfold signLin; dsimp only; by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> rfl
  congr 1
  · -- First summand: from I.c0.d and naturality a.2, equals (homToDualC1 K G n a.1.2) x1
    rw [hproj (by omega : -(n + 1) + n + 1 = -(n + 1) + (n + 1)), injDualSh_d_snd, pCastComp, pCastComp]
    have hnat := a.2 (-(n + 1)) (x1', (G.c0.obj (-(n + 1))).zero)
    change ((a.1.1 (-(n + 1))).toFun (x1', (G.c0.obj (-(n + 1))).zero)).1.2 =
      (a.1.2 (-(n + 1))).toFun x1' at hnat
    rw [hnat]
    have hfi : ∀ (i₁ i₂ : Int) (hi : i₁ = i₂) (h0 : i₁ + n = -1) (u : ((curryP K G).c1.obj i₁).Carrier),
        (kVecEqCast (by
          show (dualizingSh K).c1.obj (i₂ + n) = kVecK K
          have : i₂ + n = -1 := by omega
          rw [this]; rfl)).toFun ((a.1.2 i₂).toFun ((kVecEqCast (by rw [hi])).toFun u)) =
        (kVecEqCast (by
          show (dualizingSh K).c1.obj (i₁ + n) = kVecK K
          have : i₁ + n = -1 := by omega
          rw [this]; rfl)).toFun ((a.1.2 i₁).toFun u) := by
      intro i₁ i₂ hi _ u; subst hi; rfl
    erw [← hfi (-(n + 1)) (-1 - n) (by omega) (by omega) x1']
    dsimp only [homToDualC1, x1']
    congr 2
    dsimp only [curryP, shift1]
    erw [pCastComp, pCastComp]
  · -- Second summand: from (curryP K G).c0.d (-(n+1)) (x1', 0) = (-G.c1.d x1', G.ext x1')
    dsimp only [sheafInjRes, coconeCh]
    rw [hsign2, pSignComm (n + 1) (kVecEqCast _)]
    congr 1
    erw [hproj (by omega : -(n + 1) + 1 + n = -(n + 1) + (n + 1)), pCastComp]
    have hidx : ∀ (i₁ i₂ : Int) (hi : i₁ = i₂) (h0 : i₁ + n = 0) (u : ((curryP K G).c0.obj i₁).Carrier),
        (kVecEqCast (by
          show (dualizingSh K).c1.obj (i₂ + n - 1) = kVecK K
          have : i₂ + n - 1 = -1 := by omega
          rw [this]; rfl)).toFun (((a.1.1 i₂).toFun ((kVecEqCast (by rw [hi])).toFun u)).2) =
        (kVecEqCast (by
          show (dualizingSh K).c1.obj (i₁ + n - 1) = kVecK K
          have : i₁ + n - 1 = -1 := by omega
          rw [this]; rfl)).toFun (((a.1.1 i₁).toFun u).2) := by
      intro i₁ i₂ hi _ u; subst hi; rfl
    erw [← hidx (-(n + 1) + 1) (-n) (by omega) (by omega)]
    have hPairCast : ∀ (m₁ m₂ : Int) (hm : m₁ = m₂) (u1 : (G.c1.obj (m₁ + 1)).Carrier) (u0 : (G.c0.obj m₁).Carrier),
        (kVecEqCast (by rw [hm] : (curryP K G).c0.obj m₁ = (curryP K G).c0.obj m₂)).toFun (u1, u0) =
        ((kVecEqCast (by rw [hm])).toFun u1, (kVecEqCast (by rw [hm])).toFun u0) := by
      intro m₁ m₂ hm u1 u0; subst hm; rfl
    have hd1 : ((curryP K G).c0.d (-(n + 1))).toFun (x1', (G.c0.obj (-(n + 1))).zero) =
        ((G.c1.obj (-(n + 1) + 1 + 1)).neg ((G.c1.d (-(n + 1) + 1)).toFun x1'),
         (G.ext.f (-(n + 1) + 1)).toFun x1') := by
      apply Prod.ext
      · rfl
      · show (G.c0.obj _).add ((G.ext.f _).toFun x1') ((G.c0.d _).toFun (G.c0.obj _).zero) = _
        rw [(G.c0.d _).map_zero, pAddZero]
    rw [hd1, hPairCast (-(n + 1) + 1) (-n) (by omega)]
    -- Split (u1, u0) = (0, u0) + (u1, 0)
    have hsplit : ∀ (u1 : (G.c1.obj (-n + 1)).Carrier) (u0 : (G.c0.obj (-n)).Carrier),
        (u1, u0) = ((curryP K G).c0.obj (-n)).add ((G.c1.obj (-n + 1)).zero, u0) (u1, (G.c0.obj (-n)).zero) := by
      intro u1 u0; exact Prod.ext ((G.c1.obj (-n + 1)).zero_add u1).symm (pAddZero (G.c0.obj (-n)) u0).symm
    erw [hsplit, (a.1.1 (-n)).map_add]
    change (kVecEqCast _).toFun (((shiftNeg1 K (dualizingSh K).c1).obj (-n + n)).add _ _) = _
    rw [(kVecEqCast _).map_add]
    congr 1
    · -- G.ext part
      have hExtCast : ∀ (m₁ m₂ : Int) (hm : m₁ = m₂) (u : (G.c1.obj m₁).Carrier),
          (kVecEqCast (by rw [hm])).toFun ((G.ext.f m₁).toFun u) =
          (G.ext.f m₂).toFun ((kVecEqCast (by rw [hm])).toFun u) := by
        intro m₁ m₂ hm u; subst hm; rfl
      rw [hExtCast (-(n + 1) + 1) (-n) (by omega) x1']
      dsimp only [extractG0, x1']
      rw [pCastComp]
    · -- -G.c1.d part
      rw [pMapNeg (kVecEqCast _)]
      have hNegPair : ∀ (u1 : (G.c1.obj (-n + 1)).Carrier),
          ((G.c1.obj (-n + 1)).neg u1, (G.c0.obj (-n)).zero) =
          ((curryP K G).c0.obj (-n)).neg (u1, (G.c0.obj (-n)).zero) := by
        intro u1; exact Prod.ext rfl (pNegZero (G.c0.obj (-n))).symm
      erw [hNegPair, pMapNeg (a.1.1 (-n))]
      change (kVecEqCast _).toFun (((shiftNeg1 K (dualizingSh K).c1).obj (-n + n)).neg _) = _
      rw [pMapNeg (kVecEqCast _)]
      congr 1
      dsimp only [extractG1, x1']
      congr 3
      rw [pCastD G.c1 (by omega : -(n + 1 - 1) = -(n + 1) + 1), pCastComp, pCastComp]

/-- Direct cochain map `φ.m0 : (curryPhat (RHomSh (curryP G) dualizingSh)).c0 → (nativeDual G).c0`. -/
private def transpC0ToNatC0 (K : KField) (G : CoShCh K) :
    ChMap K (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0 (nativeDual K G).c0 where
  f := fun n =>
    { toFun := fun p =>
        ((extractG0 K G n).toFun p.1,
         ((nativeDual K G).c1.obj n).add
           ((signLin K n ((nativeDual K G).c1.obj n)).toFun ((extractG1 K G n).toFun p.1))
           (((transpC1ToNatC1 K G).f n).toFun p.2))
      map_zero := Prod.ext
        (extractG0 K G n).map_zero
        (by
          show ((nativeDual K G).c1.obj n).add
            ((signLin K n ((nativeDual K G).c1.obj n)).toFun
              ((extractG1 K G n).toFun ((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n).zero))
            (((transpC1ToNatC1 K G).f n).toFun
              ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).zero) = _
          rw [(extractG1 K G n).map_zero, (signLin K _ _).map_zero,
              ((transpC1ToNatC1 K G).f n).map_zero, ((nativeDual K G).c1.obj n).zero_add]; rfl)
      map_add := fun p q => Prod.ext
        ((extractG0 K G n).map_add p.1 q.1)
        (by
          show ((nativeDual K G).c1.obj n).add
            ((signLin K n ((nativeDual K G).c1.obj n)).toFun
              ((extractG1 K G n).toFun (((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n).add p.1 q.1)))
            (((transpC1ToNatC1 K G).f n).toFun
              (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).add p.2 q.2)) = _
          erw [(extractG1 K G n).map_add, (signLin K _ _).map_add,
              ((transpC1ToNatC1 K G).f n).map_add, pFour]; rfl)
      map_smul := fun r p => Prod.ext
        ((extractG0 K G n).map_smul r p.1)
        (by
          show ((nativeDual K G).c1.obj n).add
            ((signLin K n ((nativeDual K G).c1.obj n)).toFun
              ((extractG1 K G n).toFun (((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n).smul r p.1)))
            (((transpC1ToNatC1 K G).f n).toFun
              (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).smul r p.2)) = _
          erw [(extractG1 K G n).map_smul, (signLin K _ _).map_smul,
              ((transpC1ToNatC1 K G).f n).map_smul, ← ((nativeDual K G).c1.obj n).smul_add]; rfl) }
  comm := fun n p => Prod.ext
    ((extractG0_d K G n p.1).symm)
    (pKLinExt fun x1 => by
      -- LHS: ((nativeDual K G).c0.d n (m0 n p)).2 evaluated at x1
      -- RHS: (m0 (n+1) (d n p)).2 evaluated at x1
      show (kVecK K).add
          (((kVecEqCast (by dsimp only [nativeDual, shiftNeg1]; congr 1; omega :
            (dualCh K G.c1).obj n = (nativeDual K G).c1.obj (n + 1))).toFun
            (((dualChMap K G.ext).f n).toFun ((extractG0 K G n).toFun p.1))).toFun x1)
          ((((nativeDual K G).c1.d n).toFun
            (((nativeDual K G).c1.obj n).add
              ((signLin K n _).toFun ((extractG1 K G n).toFun p.1))
              (((transpC1ToNatC1 K G).f n).toFun p.2))).toFun x1) =
        (kVecK K).add
          (((signLin K (n + 1) _).toFun ((extractG1 K G (n + 1)).toFun
            (((RHomSh K (curryP K G) (dualizingSh K)).c0.d n).toFun p.1))).toFun x1)
          ((((transpC1ToNatC1 K G).f (n + 1)).toFun
            (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).add
              ((kVecEqCast _).toFun p.1.1.2)
              (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.d n).toFun p.2))).toFun x1)
      erw [pDualCastEval G.c1 (by omega : n = n + 1 - 1)]
      -- Use linearity and comm of transpC1ToNatC1 on the p.2 part!
      rw [((nativeDual K G).c1.d n).map_add, ((transpC1ToNatC1 K G).f (n + 1)).map_add,
          ← (transpC1ToNatC1 K G).comm n p.2]
      -- Now evaluate extractG1_d on RHS and simplify signs!
      erw [pSignDualEval, extractG1_d K G n p.1 x1, (signLin K (n + 1) (kVecK K)).map_add,
          pSignIdem, (kVecK K).add_assoc]
      -- Notice: the homToDualC1 term from extractG1_d and from transpC1ToNatC1 (cast p.1.1.2) CANCEL!
      have hCancel : (kVecK K).add
          ((signLin K (n + 1) (kVecK K)).toFun
            (((homToDualC1 K G n).toFun p.1.1.2).toFun ((kVecEqCast (by congr 1; omega)).toFun x1)))
          ((((transpC1ToNatC1 K G).f (n + 1)).toFun
            ((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
              (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n =
              (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1))).toFun p.1.1.2)).toFun x1) =
          (kVecK K).zero := by
        have hcast : ∀ (m₁ m₂ : Int) (hm : m₁ = m₂)
            (u : ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj m₁).Carrier) (y : (G.c1.obj (-m₂)).Carrier),
            ((homToDualC1 K G m₂).toFun ((kVecEqCast (by rw [hm])).toFun u)).toFun y =
            ((homToDualC1 K G m₁).toFun u).toFun ((kVecEqCast (by rw [hm])).toFun y) := by
          intro m₁ m₂ hm u y; subst hm; rfl
        show (kVecK K).add ((signLin K (n + 1) (kVecK K)).toFun _)
          (((signLin K (n + 1 + 1) _).toFun ((homToDualC1 K G (n + 1 - 1)).toFun
            ((kVecEqCast _).toFun p.1.1.2))).toFun x1) = _
        erw [pSignDualEval, hcast n (n + 1 - 1) (by omega) p.1.1.2 x1, pSignSucc,
            pSignCongr (by omega : (n + 1 + 1) % 2 = n % 2), (kVecK K).add_comm, pAddNeg]
      -- Simplify LHS ((nativeDual K G).c1.d n (signLin n (extractG1 p.1))) x1:
      have hG1term : ((((nativeDual K G).c1.d n).toFun
          ((signLin K n _).toFun ((extractG1 K G n).toFun p.1))).toFun x1) =
          (kVecK K).neg (((extractG1 K G n).toFun p.1).toFun
            ((kVecEqCast (by congr 1; omega : G.c1.obj (-(n + 1 - 1) + 1) = G.c1.obj (-(n - 1)))).toFun
              ((G.c1.d (-(n + 1 - 1))).toFun x1))) := by
        erw [pShiftNeg1DualD G.c1 n]
        erw [pSignDualEval, pSignCongr (by omega : (n - 1 + 1) % 2 = n % 2), pSignIdem]
        congr 2
        erw [pCastD G.c1 (by omega : -(n + 1 - 1) = -(n - 1 + 1)), pCastComp]
      change (kVecK K).add _ ((kVecK K).add _ _) = (kVecK K).add _ ((kVecK K).add _ ((kVecK K).add _ _))
      rw [hG1term]
      let A := ((extractG0 K G n).toFun p.1).toFun ((G.ext.f (-n)).toFun ((kVecEqCast (by congr 1; omega : G.c1.obj (-(n + 1 - 1)) = G.c1.obj (-n))).toFun x1))
      let B := (kVecK K).neg (((extractG1 K G n).toFun p.1).toFun
        ((kVecEqCast (by congr 1; omega : G.c1.obj (-(n + 1 - 1) + 1) = G.c1.obj (-(n - 1)))).toFun
          ((G.c1.d (-(n + 1 - 1))).toFun x1)))
      let C := (((nativeDual K G).c1.d n).toFun (((transpC1ToNatC1 K G).f n).toFun p.2)).toFun x1
      let S := (signLin K (n + 1) (kVecK K)).toFun
        (((homToDualC1 K G n).toFun p.1.1.2).toFun ((kVecEqCast (by congr 1; omega)).toFun x1))
      let T := (((transpC1ToNatC1 K G).f (n + 1)).toFun
        ((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
          (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n =
          (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1))).toFun p.1.1.2)).toFun x1
      show (kVecK K).add A ((kVecK K).add B C) = (kVecK K).add S ((kVecK K).add ((kVecK K).add A B) ((kVecK K).add T C))
      calc
        (kVecK K).add A ((kVecK K).add B C)
            = (kVecK K).add ((kVecK K).add A B) C := ((kVecK K).add_assoc A B C).symm
        _ = (kVecK K).add (kVecK K).zero ((kVecK K).add ((kVecK K).add A B) C) := ((kVecK K).zero_add _).symm
        _ = (kVecK K).add ((kVecK K).add S T) ((kVecK K).add ((kVecK K).add A B) C) := by rw [hCancel]
        _ = (kVecK K).add S ((kVecK K).add T ((kVecK K).add ((kVecK K).add A B) C)) := (kVecK K).add_assoc S T _
        _ = (kVecK K).add S ((kVecK K).add ((kVecK K).add T ((kVecK K).add A B)) C) := by
              rw [← (kVecK K).add_assoc T ((kVecK K).add A B) C]
        _ = (kVecK K).add S ((kVecK K).add ((kVecK K).add ((kVecK K).add A B) T) C) := by
              rw [(kVecK K).add_comm T ((kVecK K).add A B)]
        _ = (kVecK K).add S ((kVecK K).add ((kVecK K).add A B) ((kVecK K).add T C)) := by
              rw [(kVecK K).add_assoc ((kVecK K).add A B) T C])

/-- Helper: build an element of `(RHomSh K (curryP K G) (dualizingSh K)).c0.obj n` from `(g0, h1)` with `f1 = 0`. -/
private def natC0ToTranspC0F0 (K : KField) (G : CoShCh K) (n : Int)
    (q : ((nativeDual K G).c0.obj n).Carrier) (i : Int) :
    KLin K ((curryP K G).c0.obj i) ((sheafInjRes K (dualizingSh K)).c0.obj (i + n)) :=
  if h : i + n = 0 then
    { toFun := fun x =>
        ((((dualizingSh K).c0.obj (i + n)).zero, ((dualizingSh K).c1.obj (i + n)).zero),
         (kVecEqCast (by
           show kVecK K = (shiftNeg1 K (dualizingSh K).c1).obj (i + n)
           dsimp only [shiftNeg1]; rw [h]; rfl)).toFun
           ((kVecK K).add
             (q.1.toFun ((kVecEqCast (by congr 1; omega : G.c0.obj i = G.c0.obj (-n))).toFun x.2))
             ((signLin K n (kVecK K)).toFun
               (q.2.toFun ((kVecEqCast (by congr 1; omega : G.c1.obj (i + 1) = G.c1.obj (-(n - 1)))).toFun x.1)))))
      map_zero := Prod.ext (Prod.ext rfl rfl) (by
        let cOut := kVecEqCast (by show kVecK K = (shiftNeg1 K (dualizingSh K).c1).obj (i + n); dsimp only [shiftNeg1]; rw [h]; rfl)
        let c0 := kVecEqCast (by congr 1; omega : G.c0.obj i = G.c0.obj (-n))
        let c1 := kVecEqCast (by congr 1; omega : G.c1.obj (i + 1) = G.c1.obj (-(n - 1)))
        show cOut.toFun ((kVecK K).add (q.1.toFun (c0.toFun (G.c0.obj i).zero))
          ((signLin K n (kVecK K)).toFun (q.2.toFun (c1.toFun (G.c1.obj (i + 1)).zero)))) = _
        rw [c0.map_zero, q.1.map_zero, c1.map_zero, q.2.map_zero,
            (signLin K n (kVecK K)).map_zero, (kVecK K).zero_add, cOut.map_zero]; rfl)
      map_add := fun x y => Prod.ext
        (Prod.ext (((dualizingSh K).c0.obj (i + n)).zero_add _).symm (((dualizingSh K).c1.obj (i + n)).zero_add _).symm)
        (by
          let cOut := kVecEqCast (by show kVecK K = (shiftNeg1 K (dualizingSh K).c1).obj (i + n); dsimp only [shiftNeg1]; rw [h]; rfl)
          let c0 := kVecEqCast (by congr 1; omega : G.c0.obj i = G.c0.obj (-n))
          let c1 := kVecEqCast (by congr 1; omega : G.c1.obj (i + 1) = G.c1.obj (-(n - 1)))
          show cOut.toFun ((kVecK K).add (q.1.toFun (c0.toFun ((G.c0.obj i).add x.2 y.2)))
            ((signLin K n (kVecK K)).toFun (q.2.toFun (c1.toFun ((G.c1.obj (i + 1)).add x.1 y.1))))) = _
          rw [c0.map_add, q.1.map_add, c1.map_add, q.2.map_add,
              (signLin K n (kVecK K)).map_add, pFour, cOut.map_add]; rfl)
      map_smul := fun r x => Prod.ext
        (Prod.ext (pSmulZero ((dualizingSh K).c0.obj (i + n)) r).symm (pSmulZero ((dualizingSh K).c1.obj (i + n)) r).symm)
        (by
          let cOut := kVecEqCast (by show kVecK K = (shiftNeg1 K (dualizingSh K).c1).obj (i + n); dsimp only [shiftNeg1]; rw [h]; rfl)
          let c0 := kVecEqCast (by congr 1; omega : G.c0.obj i = G.c0.obj (-n))
          let c1 := kVecEqCast (by congr 1; omega : G.c1.obj (i + 1) = G.c1.obj (-(n - 1)))
          show cOut.toFun ((kVecK K).add (q.1.toFun (c0.toFun ((G.c0.obj i).smul r x.2)))
            ((signLin K n (kVecK K)).toFun (q.2.toFun (c1.toFun ((G.c1.obj (i + 1)).smul r x.1))))) = _
          rw [c0.map_smul, q.1.map_smul, c1.map_smul, q.2.map_smul,
              (signLin K n (kVecK K)).map_smul, ← (kVecK K).smul_add, cOut.map_smul]; rfl) }
  else
    { toFun := fun _ => ((sheafInjRes K (dualizingSh K)).c0.obj (i + n)).zero
      map_zero := rfl
      map_add := fun _ _ => (((sheafInjRes K (dualizingSh K)).c0.obj (i + n)).zero_add _).symm
      map_smul := fun r _ => (pSmulZero ((sheafInjRes K (dualizingSh K)).c0.obj (i + n)) r).symm }

private def natC0ToTranspC0Obj (K : KField) (G : CoShCh K) (n : Int) :
    KLin K ((nativeDual K G).c0.obj n) ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.obj n) where
  toFun := fun q =>
    (⟨(natC0ToTranspC0F0 K G n q, ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj n).zero),
      fun i x => by
        dsimp only [natC0ToTranspC0F0]
        by_cases h : i + n = 0
        · simp only [h, ↓reduceDIte]; rfl
        · simp only [h, ↓reduceDIte]; rfl⟩,
     ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).zero)
  map_zero := by
    apply Prod.ext
    · apply Subtype.ext; apply Prod.ext
      · funext i
        dsimp only [natC0ToTranspC0F0]
        by_cases h : i + n = 0
        · simp only [h, ↓reduceDIte]; apply pKLinExt; intro x
          apply Prod.ext
          · rfl
          · show (kVecEqCast _).toFun ((kVecK K).add (kVecK K).zero ((signLin K n (kVecK K)).toFun (kVecK K).zero)) = _
            rw [(signLin K _ _).map_zero, (kVecK K).zero_add, (kVecEqCast _).map_zero]; rfl
        · simp only [h, ↓reduceDIte]; rfl
      · rfl
    · rfl
  map_add := fun q₁ q₂ => by
    apply Prod.ext
    · apply Subtype.ext; apply Prod.ext
      · funext i; apply pKLinExt; intro x
        change ((natC0ToTranspC0F0 K G n (((nativeDual K G).c0.obj n).add q₁ q₂) i).toFun x) =
          ((sheafInjRes K (dualizingSh K)).c0.obj (i + n)).add
            ((natC0ToTranspC0F0 K G n q₁ i).toFun x) ((natC0ToTranspC0F0 K G n q₂ i).toFun x)
        dsimp only [natC0ToTranspC0F0]
        by_cases h : i + n = 0
        · simp only [h, ↓reduceDIte]
          apply Prod.ext
          · apply Prod.ext
            · exact (((dualizingSh K).c0.obj (i + n)).zero_add _).symm
            · exact (((dualizingSh K).c1.obj (i + n)).zero_add _).symm
          · show (kVecEqCast _).toFun ((kVecK K).add ((kVecK K).add _ _) ((signLin K n (kVecK K)).toFun ((kVecK K).add _ _))) = _
            erw [(signLin K _ _).map_add, pFour, (kVecEqCast _).map_add]; rfl
        · simp only [h, ↓reduceDIte]
          exact (((sheafInjRes K (dualizingSh K)).c0.obj (i + n)).zero_add _).symm
      · exact (((homCh K (curryP K G).c1 (dualizingSh K).c1).obj n).zero_add _).symm
    · exact (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).zero_add _).symm
  map_smul := fun r q => by
    apply Prod.ext
    · apply Subtype.ext; apply Prod.ext
      · funext i; apply pKLinExt; intro x
        change ((natC0ToTranspC0F0 K G n (((nativeDual K G).c0.obj n).smul r q) i).toFun x) =
          ((sheafInjRes K (dualizingSh K)).c0.obj (i + n)).smul r ((natC0ToTranspC0F0 K G n q i).toFun x)
        dsimp only [natC0ToTranspC0F0]
        by_cases h : i + n = 0
        · simp only [h, ↓reduceDIte]
          apply Prod.ext
          · apply Prod.ext
            · exact (pSmulZero ((dualizingSh K).c0.obj (i + n)) r).symm
            · exact (pSmulZero ((dualizingSh K).c1.obj (i + n)) r).symm
          · show (kVecEqCast _).toFun ((kVecK K).add ((kVecK K).smul r _) ((signLin K n (kVecK K)).toFun ((kVecK K).smul r _))) = _
            erw [(signLin K _ _).map_smul, ← (kVecK K).smul_add, (kVecEqCast _).map_smul]; rfl
        · simp only [h, ↓reduceDIte]
          exact (pSmulZero ((sheafInjRes K (dualizingSh K)).c0.obj (i + n)) r).symm
      · exact (pSmulZero ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj n) r).symm
    · exact (pSmulZero ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n) r).symm

private def natC0ToTranspC0 (K : KField) (G : CoShCh K) :
    ChMap K (nativeDual K G).c0 (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0 where
  f := natC0ToTranspC0Obj K G
  comm := fun n q => by
    apply Prod.ext
    · apply Subtype.ext; apply Prod.ext
      · funext i; apply pKLinExt; intro x
        -- Compare at index i: both sides have .1.1 = () and .1.2 = 0; only .2 at i + (n+1) = 0 can be nonzero!
        apply Prod.ext
        · apply Prod.ext
          · exact (dualShC0_zero K _ _).trans (dualShC0_zero K _ _).symm
          · -- .1.2 component is determined by naturality with f1 = 0!
            have hL : ((((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.d n).toFun
                ((natC0ToTranspC0Obj K G n).toFun q)).1.1.1 i).toFun x |>.1.2 =
                ((dualizingSh K).c1.obj (i + (n + 1))).zero := by
              have hnat := ((((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.d n).toFun
                ((natC0ToTranspC0Obj K G n).toFun q)).1).2 i x
              refine hnat.trans ?_
              change ((((homCh K (curryP K G).c1 (dualizingSh K).c1).d n).toFun
                ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj n).zero) i).toFun _ = _
              rw [((homCh K (curryP K G).c1 (dualizingSh K).c1).d n).map_zero]; rfl
            have hR : (((natC0ToTranspC0Obj K G (n + 1)).toFun (((nativeDual K G).c0.d n).toFun q)).1.1.1 i).toFun x |>.1.2 =
                ((dualizingSh K).c1.obj (i + (n + 1))).zero := by
              dsimp only [natC0ToTranspC0Obj, natC0ToTranspC0F0]
              by_cases h : i + (n + 1) = 0 <;> simp only [h, ↓reduceDIte] <;> rfl
            exact hL.trans hR.symm
        · -- .2 component: zero unless i + (n+1) = 0!
          by_cases h : i + (n + 1) = 0
          · have hi : i = -(n + 1) := by omega
            subst hi
            -- On LHS, compute .2 at i = -(n+1) via extractG0_d and extractG1_d? Even simpler: compute directly!
            show (((((RHomSh K (curryP K G) (dualizingSh K)).c0.d n).toFun
              ((natC0ToTranspC0Obj K G n).toFun q).1).1.1 (-(n + 1))).toFun x).2 = _
            have hproj : ∀ {m₁ m₂ : Int} (hm : m₁ = m₂)
                (u : ((sheafInjRes K (dualizingSh K)).c0.obj m₁).Carrier),
                (((kVecEqCast (by rw [hm] : (sheafInjRes K (dualizingSh K)).c0.obj m₁ =
                  (sheafInjRes K (dualizingSh K)).c0.obj m₂)).toFun u).2) =
                (kVecEqCast (by dsimp only [sheafInjRes, coconeCh, shiftNeg1]; congr 1; omega :
                  (shiftNeg1 K (dualizingSh K).c1).obj m₁ = (shiftNeg1 K (dualizingSh K).c1).obj m₂)).toFun u.2 := by
              intro m₁ m₂ hm u; subst hm; rfl
            have hsign2 : ∀ (V W : KVec K) (m : Int) (p : (sumVec K V W).Carrier),
                (((signLin K m (sumVec K V W)).toFun p).2) = (signLin K m W).toFun p.2 := by
              intro V W m p; unfold signLin; dsimp only; by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> rfl
            change ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).add _ _ = _
            -- First term: I.c0.d (-(n+1)+n) (f0 (-(n+1)) x) = 0 since f0 (-(n+1)) = 0 (-(n+1)+n = -1 ≠ 0)
            have hfirst : (((kVecEqCast (by congr 1; omega :
                (sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + n + 1) =
                (sheafInjRes K (dualizingSh K)).c0.obj (-(n + 1) + (n + 1)))).toFun
                  (((sheafInjRes K (dualizingSh K)).c0.d (-(n + 1) + n)).toFun
                    ((natC0ToTranspC0F0 K G n q (-(n + 1))).toFun x))).2) =
                ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).zero := by
              rw [hproj (by omega : -(n + 1) + n + 1 = -(n + 1) + (n + 1)), injDualSh_d_snd]
              dsimp only [natC0ToTranspC0F0]
              have hne : ¬ (-(n + 1) + n = 0) := by omega
              simp only [hne, ↓reduceDIte]
              erw [(kVecEqCast _).map_zero, (kVecEqCast _).map_zero]
            erw [hfirst, ((shiftNeg1 K (dualizingSh K).c1).obj _).zero_add]
            dsimp only [sheafInjRes, coconeCh]
            erw [hsign2, hproj (by omega : -(n + 1) + 1 + n = -(n + 1) + (n + 1))]
            dsimp only [natC0ToTranspC0Obj, natC0ToTranspC0F0]
            have h0 : (-(n + 1) + 1 + n : Int) = 0 := by omega
            simp only [h, h0, ↓reduceDIte]
            rw [pCastComp, ← pSignComm (n + 1) (kVecEqCast _)]
            congr 1
            -- Now both sides are in kVecK K!
            show (signLin K (n + 1) (kVecK K)).toFun ((kVecK K).add
              (q.1.toFun ((kVecEqCast _).toFun ((G.c0.obj (-(n + 1) + 1)).add
                ((G.ext.f (-(n + 1) + 1)).toFun x.1) ((G.c0.d (-(n + 1))).toFun x.2))))
              ((signLin K n (kVecK K)).toFun (q.2.toFun ((kVecEqCast _).toFun
                ((G.c1.obj (-(n + 1) + 1 + 1)).neg ((G.c1.d (-(n + 1) + 1)).toFun x.1)))))) =
              (kVecK K).add
                ((signLin K (n + 1) (kVecK K)).toFun (q.1.toFun ((kVecEqCast _).toFun ((G.c0.d (-(n + 1))).toFun x.2))))
                ((signLin K (n + 1) (kVecK K)).toFun ((kVecK K).add
                  (((kVecEqCast (by dsimp only [nativeDual, shiftNeg1]; congr 1; omega :
                    (dualCh K G.c1).obj n = (nativeDual K G).c1.obj (n + 1))).toFun
                    (((dualChMap K G.ext).f n).toFun q.1)).toFun ((kVecEqCast _).toFun x.1))
                  ((((shiftNeg1 K (dualCh K G.c1)).d n).toFun q.2).toFun ((kVecEqCast _).toFun x.1))))
            erw [pDualCastEval G.c1 (by omega : n = n + 1 - 1), pShiftNeg1DualD G.c1 n]
            rw [(kVecEqCast _).map_add, q.1.map_add, pMapNeg (kVecEqCast _), pMapNeg q.2,
                pSignNeg, (signLin K (n + 1) (kVecK K)).map_add, (signLin K (n + 1) (kVecK K)).map_add,
                (signLin K (n + 1) (kVecK K)).map_add, (kVecK K).add_comm
                  ((signLin K (n + 1) (kVecK K)).toFun (q.1.toFun ((kVecEqCast _).toFun ((G.ext.f (-(n + 1) + 1)).toFun x.1)))),
                (kVecK K).add_assoc]
            have hadd : ∀ {a₁ a₂ b₁ b₂ : K.Carrier}, a₁ = a₂ → b₁ = b₂ →
                (kVecK K).add a₁ b₁ = (kVecK K).add a₂ b₂ := fun h1 h2 => by rw [h1, h2]
            refine hadd ?_ ?_
            · -- q.1 (G.c0.d x.2)
              rfl
            · refine hadd ?_ ?_
              · -- q.1 (G.ext x.1)
                have hExtCast : ∀ (m₁ m₂ : Int) (hm : m₁ = m₂) (u : (G.c1.obj m₁).Carrier),
                    (kVecEqCast (by rw [hm])).toFun ((G.ext.f m₁).toFun u) =
                    (G.ext.f m₂).toFun ((kVecEqCast (by rw [hm])).toFun u) := by
                  intro m₁ m₂ hm u; subst hm; rfl
                congr 1
                change q.1.toFun ((kVecEqCast (by rw [show -(n + 1) + 1 = -n by omega])).toFun ((G.ext.f (-(n + 1) + 1)).toFun x.1)) =
                  q.1.toFun ((G.ext.f (-n)).toFun ((kVecEqCast _).toFun ((kVecEqCast _).toFun x.1)))
                rw [hExtCast (-(n + 1) + 1) (-n) (by omega) x.1]
                congr 2; erw [pCastComp]
              · -- -q.2 (G.c1.d x.1)
                congr 1; congr 1
                rw [pSignCongr (by omega : (n - 1 + 1) % 2 = n % 2)]
                congr 2
                erw [pCastComp, pCastD G.c1 (by omega : -(n + 1) + 1 = -(n - 1 + 1)), pCastComp]
          · -- i + (n + 1) ≠ 0: target (dualizingSh K).c1.obj (i + (n + 1) - 1) has index ≠ -1, so both sides are zero!
            exact (dualShC1_zero_of_ne K (by omega : i + (n + 1) - 1 ≠ -1) _).trans
              (dualShC1_zero_of_ne K (by omega : i + (n + 1) - 1 ≠ -1) _).symm
      · show ((homCh K (curryP K G).c1 (dualizingSh K).c1).d n).toFun
          ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj n).zero = _
        exact ((homCh K (curryP K G).c1 (dualizingSh K).c1).d n).map_zero
    · show ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).add
          ((kVecEqCast _).toFun ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj n).zero)
          (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.d n).toFun
            ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).zero) = _
      erw [(kVecEqCast _).map_zero,
          ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.d n).map_zero,
          ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).zero_add]; rfl

/-- Lift `b : (homCh (curryP G).c1 dualizingSh.c1).obj n` to `H.c0.obj n` with `f0.2 = 0` and `f1 = b`. -/
private def liftBToH0 (K : KField) (G : CoShCh K) (n : Int) :
    KLin K ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1))
      ((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n) where
  toFun := fun b =>
    let b' := (kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
      (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
      (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)).toFun b
    ⟨(fun i =>
      { toFun := fun x =>
          ((((dualizingSh K).c0.obj (i + n)).zero, (b' i).toFun x.1),
           ((shiftNeg1 K (dualizingSh K).c1).obj (i + n)).zero)
        map_zero := Prod.ext (Prod.ext rfl (b' i).map_zero) rfl
        map_add := fun x y => Prod.ext
          (Prod.ext (((dualizingSh K).c0.obj (i + n)).zero_add _).symm ((b' i).map_add x.1 y.1))
          (((shiftNeg1 K (dualizingSh K).c1).obj (i + n)).zero_add _).symm
        map_smul := fun r x => Prod.ext
          (Prod.ext (pSmulZero ((dualizingSh K).c0.obj (i + n)) r).symm ((b' i).map_smul r x.1))
          (pSmulZero ((shiftNeg1 K (dualizingSh K).c1).obj (i + n)) r).symm },
      b'),
     fun _ _ => rfl⟩
  map_zero := by
    let c := kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
      (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
      (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)
    apply Subtype.ext; apply Prod.ext
    · funext i; apply pKLinExt; intro _
      show ((((dualizingSh K).c0.obj (i + n)).zero, ((c.toFun _ i).toFun _)), _) = _
      rw [c.map_zero]; rfl
    · exact c.map_zero
  map_add := fun b₁ b₂ => by
    let c := kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
      (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
      (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)
    apply Subtype.ext; apply Prod.ext
    · funext i; apply pKLinExt; intro x
      show ((((dualizingSh K).c0.obj (i + n)).zero, ((c.toFun _ i).toFun x.1)), _) = _
      rw [c.map_add b₁ b₂]
      exact Prod.ext (Prod.ext (((dualizingSh K).c0.obj (i + n)).zero_add _).symm rfl)
        (((shiftNeg1 K (dualizingSh K).c1).obj (i + n)).zero_add _).symm
    · exact c.map_add b₁ b₂
  map_smul := fun r b => by
    let c := kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
      (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
      (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)
    apply Subtype.ext; apply Prod.ext
    · funext i; apply pKLinExt; intro x
      show ((((dualizingSh K).c0.obj (i + n)).zero, ((c.toFun _ i).toFun x.1)), _) = _
      rw [c.map_smul r b]
      exact Prod.ext (Prod.ext (pSmulZero ((dualizingSh K).c0.obj (i + n)) r).symm rfl)
        (pSmulZero ((shiftNeg1 K (dualizingSh K).c1).obj (i + n)) r).symm
    · exact c.map_smul r b

private lemma transpC0_isQuasiIso (K : KField) (G : CoShCh K) :
    IsQuasiIso K (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0
      (nativeDual K G).c0 (transpC0ToNatC0 K G) := by
  let e0 : ChHomotopyEquiv K (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0 (nativeDual K G).c0 :=
    { toMap := transpC0ToNatC0 K G
      invMap := natC0ToTranspC0 K G
      hA := fun n =>
        { toFun := fun p => ((liftBToH0 K G n).toFun p.2,
            ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).zero)
          map_zero := Prod.ext (liftBToH0 K G n).map_zero rfl
          map_add := fun p q => Prod.ext ((liftBToH0 K G n).map_add p.2 q.2)
            (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).zero_add _).symm
          map_smul := fun r p => Prod.ext ((liftBToH0 K G n).map_smul r p.2)
            (pSmulZero ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n) r).symm }
      hB := fun n =>
        { toFun := fun _ => ((nativeDual K G).c0.obj n).zero
          map_zero := rfl
          map_add := fun _ _ => (((nativeDual K G).c0.obj n).zero_add _).symm
          map_smul := fun r _ => (pSmulZero ((nativeDual K G).c0.obj n) r).symm }
      left_inv := fun n p => by
        apply Prod.ext
        · apply Subtype.ext; apply Prod.ext
          · funext i; apply pKLinExt; intro x
            -- First prove the f1 component equality so we can use naturality for .1.2!
            have hf1 : (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.obj (n + 1)).add
                (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.d n).toFun
                  ((liftBToH0 K G n).toFun p.2, ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).zero))
                ((liftBToH0 K G (n + 1)).toFun
                  ((((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.d (n + 1)).toFun p).2),
                  ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).zero)).1.1.2 =
                p.1.1.2 := by
              -- f1 is: H.c1.d n (cast p.2) + cast (cast p.1.1.2 + (shiftNeg1 H.c1).d (n+1) p.2) = p.1.1.2!
              show ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).add
                  (((homCh K (curryP K G).c1 (dualizingSh K).c1).d n).toFun ((kVecEqCast _).toFun p.2))
                  ((kVecEqCast _).toFun
                    (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1 + 1)).add
                      ((kVecEqCast _).toFun p.1.1.2)
                      (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.d (n + 1)).toFun p.2))) = p.1.1.2
              rw [(kVecEqCast _).map_add]
              have hcast1 : (kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                  (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1 + 1) =
                  (homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1))).toFun
                  ((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                    (homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1) =
                    (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1 + 1))).toFun p.1.1.2) =
                  p.1.1.2 := by
                dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]
                erw [pCastComp, pCastRefl]
              have hd2 : (kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                  (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1 + 1) =
                  (homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1))).toFun
                  (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.d (n + 1)).toFun p.2) =
                  ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).neg
                    (((homCh K (curryP K G).c1 (dualizingSh K).c1).d n).toFun
                      ((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                        (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
                        (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)).toFun p.2)) := by
                dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]
                erw [pMapNeg (kVecEqCast _)]
                congr 1
                erw [pCastD (homCh K (curryP K G).c1 (dualizingSh K).c1) (by omega : n + 1 - 1 = n), pCastComp]
              erw [hcast1, hd2]
              erw [((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).add_comm p.1.1.2,
                  ← ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).add_assoc,
                  pAddNeg, ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).zero_add]
            apply Prod.ext
            · apply Prod.ext
              · exact (dualShC0_zero K _ _).trans (dualShC0_zero K _ _).symm
              · -- .1.2 follows from naturality and hf1!
                have hnatL := (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.obj (n + 1)).add
                  (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.d n).toFun
                    ((liftBToH0 K G n).toFun p.2, ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).zero))
                  ((liftBToH0 K G (n + 1)).toFun
                    ((((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.d (n + 1)).toFun p).2),
                    ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).zero)).1.2 i x
                have hnatR := (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.obj (n + 1)).add p
                  (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c0.obj (n + 1)).neg
                    (((natC0ToTranspC0 K G).f (n + 1)).toFun (((transpC0ToNatC0 K G).f (n + 1)).toFun p)))).1.2 i x
                refine hnatL.trans (Eq.trans ?_ hnatR.symm)
                rw [hf1]
                show (p.1.1.2 i).toFun x.1 =
                  (((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).add p.1.1.2
                    (((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).neg
                      ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).zero) i).toFun x.1
                erw [pNegZero, pAddZero]
            · -- .2 component: zero unless i + (n+1) = 0!
              by_cases h : i + (n + 1) = 0
              · have hi : i = -(n + 1) := by omega
                subst hi
                -- On LHS: first term is d(liftBToH0 n p.2).2 = cast (b' (-(n+1)) x.1), second term is 0!
                have hproj : ∀ {m₁ m₂ : Int} (hm : m₁ = m₂)
                    (u : ((sheafInjRes K (dualizingSh K)).c0.obj m₁).Carrier),
                    (((kVecEqCast (by rw [hm] : (sheafInjRes K (dualizingSh K)).c0.obj m₁ =
                      (sheafInjRes K (dualizingSh K)).c0.obj m₂)).toFun u).2) =
                    (kVecEqCast (by dsimp only [sheafInjRes, coconeCh, shiftNeg1]; congr 1; omega :
                      (shiftNeg1 K (dualizingSh K).c1).obj m₁ = (shiftNeg1 K (dualizingSh K).c1).obj m₂)).toFun u.2 := by
                  intro m₁ m₂ hm u; subst hm; rfl
                have hsign2 : ∀ (V W : KVec K) (m : Int) (q : (sumVec K V W).Carrier),
                    (((signLin K m (sumVec K V W)).toFun q).2) = (signLin K m W).toFun q.2 := by
                  intro V W m q; unfold signLin; dsimp only; by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> rfl
                change ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).add
                  (((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).add _ _)
                  ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).zero =
                  ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).add
                    (((p.1.1.1 (-(n + 1))).toFun x).2)
                    (((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).neg _)
                rw [pAddZero]
                erw [hproj (by omega : -(n + 1) + n + 1 = -(n + 1) + (n + 1)), injDualSh_d_snd]
                dsimp only [sheafInjRes, coconeCh]
                erw [hsign2, hproj (by omega : -(n + 1) + 1 + n = -(n + 1) + (n + 1))]
                -- The second inner term on LHS is 0 because (liftBToH0 n p.2) has .2 = 0!
                have hzero2 : (signLin K (n + 1) ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1)))).toFun
                    ((kVecEqCast (by dsimp only [sheafInjRes, coconeCh, shiftNeg1]; congr 1; omega)).toFun
                      ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + 1 + n)).zero) =
                    ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).zero := by
                  rw [(kVecEqCast _).map_zero, (signLin K _ _).map_zero]
                erw [hzero2, pAddZero]
                -- Now compare both sides by casting to kVecK K!
                have hEqK : (shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1)) = kVecK K := by
                  dsimp only [shiftNeg1]
                  have hm1 : (-(n + 1) + (n + 1) - 1 : Int) = -1 := by omega
                  rw [hm1]; rfl
                have hinjK : ∀ a b : ((shiftNeg1 K (dualizingSh K).c1).obj (-(n + 1) + (n + 1))).Carrier,
                    (kVecEqCast hEqK).toFun a = (kVecEqCast hEqK).toFun b → a = b := by
                  intro a b hab
                  have h1 := congrArg (kVecEqCast hEqK.symm).toFun hab
                  rw [pCastComp, pCastRefl, pCastComp, pCastRefl] at h1
                  exact h1
                apply hinjK
                rw [(kVecEqCast _).map_add, pMapNeg (kVecEqCast _)]
                dsimp only [natC0ToTranspC0, natC0ToTranspC0Obj, natC0ToTranspC0F0]
                simp only [h, ↓reduceDIte]
                rw [pCastComp, pCastRefl, pCastComp, pCastComp]
                -- Unfold transpC0ToNatC0 on p at n+1!
                let castB := kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                  (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
                  (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)
                show (kVecEqCast _).toFun (((castB.toFun p.2) (-(n + 1))).toFun x.1) =
                  (kVecK K).add
                    ((kVecEqCast _).toFun (((p.1.1.1 (-(n + 1))).toFun x).2))
                    ((kVecK K).neg ((kVecK K).add
                      ((kVecEqCast _).toFun (((p.1.1.1 (-(n + 1))).toFun ((G.c1.obj (-(n + 1) + 1)).zero, x.2)).2))
                      ((signLin K (n + 1) (kVecK K)).toFun ((kVecK K).add
                        (((signLin K (n + 1) _).toFun ((extractG1 K G (n + 1)).toFun p.1)).toFun _)
                        ((((transpC1ToNatC1 K G).f (n + 1)).toFun p.2).toFun _)))))
                erw [pSignDualEval, (signLin K (n + 1) (kVecK K)).map_add, pSignIdem]
                -- Split x = (0, x.2) + (x.1, 0) in (p.1.1.1 (-(n+1))).toFun x!
                have hsplit : x = ((curryP K G).c0.obj (-(n + 1))).add
                    ((G.c1.obj (-(n + 1) + 1)).zero, x.2) (x.1, (G.c0.obj (-(n + 1))).zero) :=
                  Prod.ext ((G.c1.obj (-(n + 1) + 1)).zero_add x.1).symm (pAddZero (G.c0.obj (-(n + 1))) x.2).symm
                have hpAdd : (kVecEqCast hEqK).toFun (((p.1.1.1 (-(n + 1))).toFun x).2) =
                    (kVecK K).add
                      ((kVecEqCast hEqK).toFun (((p.1.1.1 (-(n + 1))).toFun ((G.c1.obj (-(n + 1) + 1)).zero, x.2)).2))
                      ((kVecEqCast hEqK).toFun (((p.1.1.1 (-(n + 1))).toFun (x.1, (G.c0.obj (-(n + 1))).zero)).2)) := by
                  have h1 := congrArg (fun u => ((p.1.1.1 (-(n + 1))).toFun u).2) hsplit
                  erw [(p.1.1.1 (-(n + 1))).map_add] at h1
                  exact (congrArg (kVecEqCast hEqK).toFun h1).trans ((kVecEqCast hEqK).map_add _ _)
                rw [hpAdd]

                -- Also simplify the extractG1 term and the transpC1ToNatC1 term!
                have hG1eq : ((extractG1 K G (n + 1)).toFun p.1).toFun
                    ((kVecEqCast (by congr 1; omega : G.c1.obj (-(n + 1) + 1) = G.c1.obj (-(n + 1 - 1)))).toFun x.1) =
                    (kVecEqCast hEqK).toFun (((p.1.1.1 (-(n + 1))).toFun (x.1, (G.c0.obj (-(n + 1))).zero)).2) := by
                  dsimp only [extractG1]; rw [pCastComp, pCastRefl]
                have hBterm : (signLin K (n + 1) (kVecK K)).toFun
                    ((((transpC1ToNatC1 K G).f (n + 1)).toFun p.2).toFun
                      ((kVecEqCast (by congr 1; omega : G.c1.obj (-(n + 1) + 1) = G.c1.obj (-(n + 1 - 1)))).toFun x.1)) =
                    (kVecK K).neg ((kVecEqCast (by
                      show (dualizingSh K).c1.obj (-(n + 1) + n) = kVecK K
                      have : -(n + 1) + n = -1 := by omega
                      rw [this]; rfl)).toFun
                      ((((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                        (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
                        (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)).toFun p.2) (-(n + 1))).toFun x.1)) := by
                  show (signLin K (n + 1) (kVecK K)).toFun
                    (((signLin K (n + 1 + 1) _).toFun ((homToDualC1 K G (n + 1 - 1)).toFun p.2)).toFun _) = _
                  erw [pSignDualEval, pSignSucc, pSignCongr (by omega : (n + 1 + 1) % 2 = n % 2), pSignIdem]
                  congr 1
                  have hcast : ∀ (m₁ m₂ : Int) (hm : m₁ = m₂)
                      (u : ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj m₁).Carrier) (y : (G.c1.obj (-m₂)).Carrier),
                      ((homToDualC1 K G m₂).toFun ((kVecEqCast (by rw [hm])).toFun u)).toFun y =
                      ((homToDualC1 K G m₁).toFun u).toFun ((kVecEqCast (by rw [hm])).toFun y) := by
                    intro m₁ m₂ hm u y; subst hm; rfl
                  have hEq := (hcast (n + 1 - 1) n (by omega) p.2
                    ((kVecEqCast (by congr 1; omega : G.c1.obj (-(n + 1) + 1) = G.c1.obj (-n))).toFun x.1)).symm
                  rw [pCastComp] at hEq
                  rw [hEq]
                  dsimp only [homToDualC1]
                  have hfi : ∀ (i₁ i₂ : Int) (hi : i₁ = i₂) (h1 : i₁ + n = -1) (u : ((curryP K G).c1.obj i₁).Carrier),
                      (kVecEqCast (by
                        show (dualizingSh K).c1.obj (i₂ + n) = kVecK K
                        have : i₂ + n = -1 := by omega
                        rw [this]; rfl)).toFun
                        ((((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                          (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
                          (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)).toFun p.2) i₂).toFun
                          ((kVecEqCast (by rw [hi])).toFun u)) =
                      (kVecEqCast (by
                        show (dualizingSh K).c1.obj (i₁ + n) = kVecK K
                        rw [h1]; rfl)).toFun
                        ((((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                          (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
                          (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)).toFun p.2) i₁).toFun u) := by
                    intro i₁ i₂ hi h1 u; subst hi; rfl
                  rw [← hfi (-(n + 1)) (-1 - n) (by omega) (by omega) x.1]
                  congr 2; erw [pCastComp]; rfl
                rw [hG1eq, hBterm]
                let A := (kVecEqCast hEqK).toFun (((p.1.1.1 (-(n + 1))).toFun ((G.c1.obj (-(n + 1) + 1)).zero, x.2)).2)
                let B := (kVecEqCast hEqK).toFun (((p.1.1.1 (-(n + 1))).toFun (x.1, (G.c0.obj (-(n + 1))).zero)).2)
                let C := (kVecEqCast (by
                  show (dualizingSh K).c1.obj (-(n + 1) + n) = kVecK K
                  have : -(n + 1) + n = -1 := by omega
                  rw [this]; rfl)).toFun ((castB.toFun p.2 (-(n + 1))).toFun x.1)
                show C = (kVecK K).add ((kVecK K).add A B)
                  ((kVecK K).neg ((kVecK K).add A ((kVecK K).add B ((kVecK K).neg C))))
                rw [← (kVecK K).add_assoc A B ((kVecK K).neg C), pNegAdd, pNegNeg,
                    ← (kVecK K).add_assoc, pAddNeg, (kVecK K).zero_add]
              · exact (dualShC1_zero_of_ne K (by omega : i + (n + 1) - 1 ≠ -1) _).trans
                  (dualShC1_zero_of_ne K (by omega : i + (n + 1) - 1 ≠ -1) _).symm
          · -- f1 component equality (identical to hf1 above)
            show ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).add
                (((homCh K (curryP K G).c1 (dualizingSh K).c1).d n).toFun ((kVecEqCast _).toFun p.2))
                ((kVecEqCast _).toFun
                  (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1 + 1)).add
                    ((kVecEqCast _).toFun p.1.1.2)
                    (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.d (n + 1)).toFun p.2))) =
              ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).add p.1.1.2
                (((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).neg
                  ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).zero)
            erw [(kVecEqCast _).map_add, pNegZero, pAddZero]
            have hcast1 : (kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1 + 1) =
                (homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1))).toFun
                ((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                  (homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1) =
                  (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1 + 1))).toFun p.1.1.2) =
                p.1.1.2 := by
              dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]
              erw [pCastComp, pCastRefl]
            have hd2 : (kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1 + 1) =
                (homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1))).toFun
                (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.d (n + 1)).toFun p.2) =
                ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).neg
                  (((homCh K (curryP K G).c1 (dualizingSh K).c1).d n).toFun
                    ((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                      (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
                      (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)).toFun p.2)) := by
              dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]
              erw [pMapNeg (kVecEqCast _)]
              congr 1
              erw [pCastD (homCh K (curryP K G).c1 (dualizingSh K).c1) (by omega : n + 1 - 1 = n), pCastComp]
            erw [hcast1, hd2]
            erw [((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).add_comm p.1.1.2,
                ← ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).add_assoc,
                pAddNeg, ((homCh K (curryP K G).c1 (dualizingSh K).c1).obj (n + 1)).zero_add]
        · -- .2 component of (curryPhat H).c0: cast (cast p.2) + 0 + 0 = p.2 - 0!
          show ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).add
              (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).add
                ((kVecEqCast _).toFun ((kVecEqCast _).toFun p.2))
                (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.d n).toFun
                  ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj n).zero))
              ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).zero =
            ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).add p.2
              (((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).neg
                ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1)).zero)
          have hcast : (kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
              (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n =
              (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1))).toFun
              ((kVecEqCast (by dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]; congr 1; omega :
                (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.obj (n + 1) =
                (homCh K (curryP K G).c1 (dualizingSh K).c1).obj n)).toFun p.2) = p.2 := by
            dsimp only [curryPhat, RHomSh, sheafIHomCh, sheafInjRes, shiftNeg1]
            erw [pCastComp, pCastRefl]
          erw [hcast, ((curryPhat K (RHomSh K (curryP K G) (dualizingSh K))).c1.d n).map_zero,
              pAddZero, pAddZero, pNegZero, pAddZero]
      right_inv := fun n q => by
        show ((nativeDual K G).c0.obj (n + 1)).add
            (((nativeDual K G).c0.d n).toFun ((nativeDual K G).c0.obj n).zero)
            ((nativeDual K G).c0.obj (n + 1)).zero =
          ((nativeDual K G).c0.obj (n + 1)).add q
            (((nativeDual K G).c0.obj (n + 1)).neg
              (((transpC0ToNatC0 K G).f (n + 1)).toFun (((natC0ToTranspC0 K G).f (n + 1)).toFun q)))
        rw [((nativeDual K G).c0.d n).map_zero, ((nativeDual K G).c0.obj (n + 1)).zero_add]
        have hsec : (((transpC0ToNatC0 K G).f (n + 1)).toFun (((natC0ToTranspC0 K G).f (n + 1)).toFun q)) = q := by
          apply Prod.ext
          · apply pKLinExt; intro x0
            dsimp only [transpC0ToNatC0, natC0ToTranspC0, natC0ToTranspC0Obj, natC0ToTranspC0F0, extractG0]
            have h0 : (-(n + 1) + (n + 1) : Int) = 0 := by omega
            simp only [h0, ↓reduceDIte]
            rw [pCastComp, pCastRefl, pCastRefl, (kVecEqCast _).map_zero, q.2.map_zero,
                (signLin K _ _).map_zero, pAddZero]
          · apply pKLinExt; intro x1
            dsimp only [transpC0ToNatC0, natC0ToTranspC0, natC0ToTranspC0Obj, natC0ToTranspC0F0, extractG1]
            erw [((transpC1ToNatC1 K G).f (n + 1)).map_zero, pAddZero, pSignDualEval]
            have h0 : (-(n + 1) + (n + 1) : Int) = 0 := by omega
            simp only [h0, ↓reduceDIte]
            rw [pCastComp, pCastRefl, (kVecEqCast _).map_zero, q.1.map_zero, (kVecK K).zero_add,
                pSignIdem, pCastComp, pCastRefl]
        rw [hsec, pAddNeg] }
  exact chHomotopyEquiv_isQuasiIso e0

private theorem part3_nativeVerdier (K : KField) (G : CoShCh K) :
    ∃ φ : CoShChMap K (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))) (nativeDual K G),
      IsCoShQiso K (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))) (nativeDual K G) φ :=
  ⟨{ m0 := transpC0ToNatC0 K G
     m1 := transpC1ToNatC1 K G
     comm := fun n b => Prod.ext
       (by
         show ((dualCh K G.c0).obj n).zero = (extractG0 K G n).toFun ((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n).zero
         exact (extractG0 K G n).map_zero.symm)
       (by
         show ((transpC1ToNatC1 K G).f n).toFun b =
           ((nativeDual K G).c1.obj n).add
             ((signLin K n _).toFun ((extractG1 K G n).toFun ((RHomSh K (curryP K G) (dualizingSh K)).c0.obj n).zero))
             (((transpC1ToNatC1 K G).f n).toFun b)
         rw [(extractG1 K G n).map_zero, (signLin K _ _).map_zero, ((nativeDual K G).c1.obj n).zero_add]) },
   transpC0_isQuasiIso K G, transpC1_isQuasiIso K G⟩

/-! ## Section 5: Separation & No-Go Theorems -/

private lemma concCh_d_zero (K : KField) (V : KVec K) (n : Int) (x : ((concCh K V).obj n).Carrier) :
    ((concCh K V).d n).toFun x = ((concCh K V).obj (n + 1)).zero := rfl

private theorem part4_separation (K : KField) :
    ¬ ∃ φ : CoShChMap K
        (RHomCoSh K (sky0CoSh K) (sky0CoSh K))
        (curryPhat K (RHomSh K (curryP K (sky0CoSh K)) (curryP K (sky0CoSh K)))),
      IsCoShQiso K
        (RHomCoSh K (sky0CoSh K) (sky0CoSh K))
        (curryPhat K (RHomSh K (curryP K (sky0CoSh K)) (curryP K (sky0CoSh K)))) φ := by
  rintro ⟨φ, _, hq1⟩
  -- Build a nonzero degree-0 cocycle `a` in `(RHomCoSh K (sky0CoSh K) (sky0CoSh K)).c1.obj (-1 + 1)`
  let idC0 : ∀ i : Int, KLin K ((sky0CoSh K).c0.obj i) ((cosheafInjRes K (sky0CoSh K)).c0.obj (i + (-1 + 1))) :=
    fun i => kVecEqCast (by dsimp only [cosheafInjRes]; congr 1; omega)
  let a : ((RHomCoSh K (sky0CoSh K) (sky0CoSh K)).c1.obj (-1 + 1)).Carrier :=
    ⟨(((homCh K (sky0CoSh K).c1 (cosheafInjRes K (sky0CoSh K)).c1).obj (-1 + 1)).zero, idC0),
     fun i _ =>
       (((cosheafInjRes K (sky0CoSh K)).ext.f (i + (-1 + 1))).map_zero).trans (idC0 i).map_zero.symm⟩
  have ha_cocycle : ((RHomCoSh K (sky0CoSh K) (sky0CoSh K)).c1.d (-1 + 1)).toFun a =
      ((RHomCoSh K (sky0CoSh K) (sky0CoSh K)).c1.obj (-1 + 1 + 1)).zero := by
    apply Subtype.ext; apply Prod.ext
    · exact ((homCh K (sky0CoSh K).c1 (cosheafInjRes K (sky0CoSh K)).c1).d (-1 + 1)).map_zero
    · funext i; apply pKLinExt; intro x
      show ((sky0CoSh K).c0.obj (i + (-1 + 1 + 1))).add
          ((kVecEqCast _).toFun (((concCh K (kVecK K)).d (i + (-1 + 1))).toFun _))
          ((signLin K (-1 + 1 + 1) _).toFun ((kVecEqCast _).toFun
            ((idC0 (i + 1)).toFun (((concCh K (kVecK K)).d i).toFun x)))) = _
      erw [concCh_d_zero K (kVecK K), (kVecEqCast _).map_zero, concCh_d_zero K (kVecK K),
          (idC0 (i + 1)).map_zero, (kVecEqCast _).map_zero, (signLin K _ _).map_zero,
          ((sky0CoSh K).c0.obj _).zero_add]; rfl
  -- On the target side, `(curryP K (sky0CoSh K)).c1` is zero in every degree, so `(φ.m1.f 0) a = 0`!
  have htarget_zero : ((φ.m1.f (-1 + 1)).toFun a) =
      ((curryPhat K (RHomSh K (curryP K (sky0CoSh K)) (curryP K (sky0CoSh K)))).c1.d (-1)).toFun
        ((curryPhat K (RHomSh K (curryP K (sky0CoSh K)) (curryP K (sky0CoSh K)))).c1.obj (-1)).zero := by
    rw [((curryPhat K (RHomSh K (curryP K (sky0CoSh K)) (curryP K (sky0CoSh K)))).c1.d (-1)).map_zero]
    funext i; apply pKLinExt; intro x
    have hEq : (curryP K (sky0CoSh K)).c1.obj (i + (-1 + 1 - 1)) = zeroVec K := by
      dsimp only [curryP, sky0CoSh, shift1, concCh]
      cases (i + (-1 + 1 - 1) + 1) with
      | ofNat k => cases k <;> rfl
      | negSucc _ => rfl
    have hcast : ∀ (W : KVec K) (hW : W = zeroVec K) (u : W.Carrier), u = W.zero := by
      intro W hW u; subst hW; cases u; rfl
    exact hcast _ hEq _
  obtain ⟨v, hv⟩ := (hq1 (-1)).2 a ha_cocycle ⟨_, htarget_zero.symm⟩
  -- Evaluate `((d (-1) v).1.2 0) K.one` vs `(a.1.2 0) K.one`!
  have h1 := congrArg (fun u => ((u.1.2 0).toFun K.one)) hv
  have hL : ((((RHomCoSh K (sky0CoSh K) (sky0CoSh K)).c1.d (-1)).toFun v).1.2 0).toFun K.one = K.zero := by
    show (kVecK K).add
        ((kVecEqCast _).toFun (((concCh K (kVecK K)).d (0 + -1)).toFun _))
        ((signLin K (-1 + 1) (kVecK K)).toFun ((kVecEqCast _).toFun
          ((v.1.2 (0 + 1)).toFun (((concCh K (kVecK K)).d 0).toFun K.one)))) = K.zero
    erw [concCh_d_zero K (kVecK K), (kVecEqCast _).map_zero, concCh_d_zero K (kVecK K),
        (v.1.2 1).map_zero]
    exact (kVecK K).zero_add K.zero
  have hR : (a.1.2 0).toFun K.one = K.one := rfl
  rw [hL, hR] at h1
  exact K.zero_ne_one h1

private def constCoShCh (K : KField) : CoShCh K where
  c0 := concCh K (kVecK K)
  c1 := concCh K (kVecK K)
  ext :=
    { f := fun _ =>
        { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
      comm := fun _ _ => rfl }

private theorem part5_nonRepresentability (K : KField) :
    ¬ ∃ ω : CoShCh K,
      ∀ G : CoShCh K,
        ∃ φ : CoShChMap K
          (RHomCoSh K G ω)
          (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))),
          IsCoShQiso K
            (RHomCoSh K G ω)
            (curryPhat K (RHomSh K (curryP K G) (dualizingSh K))) φ := by
  rintro ⟨ω, hω⟩
  obtain ⟨φ₁, hqφ₁, _⟩ := hω (constCoShCh K)
  obtain ⟨φ₂, hqφ₂, _⟩ := hω (sky0CoSh K)
  obtain ⟨ψ₁, hqψ₁, _⟩ := part3_nativeVerdier K (constCoShCh K)
  obtain ⟨ψ₂, hqψ₂, _⟩ := part3_nativeVerdier K (sky0CoSh K)
  -- Step 1: Build nonzero degree-0 cocycle `b_sky = (id_K, 0)` in `(nativeDual K (sky0CoSh K)).c0.obj 0`
  let idK : ((dualCh K (sky0CoSh K).c0).obj 0).Carrier :=
    { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  let b_sky : ((nativeDual K (sky0CoSh K)).c0.obj (-1 + 1)).Carrier :=
    (idK, ((nativeDual K (sky0CoSh K)).c1.obj 0).zero)
  have hb_cocycle : ((nativeDual K (sky0CoSh K)).c0.d (-1 + 1)).toFun b_sky =
      ((nativeDual K (sky0CoSh K)).c0.obj (-1 + 1 + 1)).zero := by
    apply Prod.ext
    · apply pKLinExt; intro x
      show (signLin K (-1 + 1 + 1) (kVecK K)).toFun (idK.toFun ((kVecEqCast (rfl :
        (concCh K (kVecK K)).obj (-(-1 + 1 + 1) + 1) = (sky0CoSh K).c0.obj (-(-1 + 1)))).toFun
        (((concCh K (kVecK K)).d (-(-1 + 1 + 1))).toFun x))) = K.zero
      erw [concCh_d_zero K (kVecK K)]
      exact (signLin K (-1 + 1 + 1) (kVecK K)).map_zero
    · apply pKLinExt; intro x
      show (kVecK K).add
        (((kVecEqCast (rfl :
          (dualCh K (sky0CoSh K).c1).obj (-1 + 1) = (nativeDual K (sky0CoSh K)).c1.obj (-1 + 1 + 1))).toFun
          (((dualChMap K (sky0CoSh K).ext).f (-1 + 1)).toFun idK)).toFun x)
        ((((nativeDual K (sky0CoSh K)).c1.d (-1 + 1)).toFun ((nativeDual K (sky0CoSh K)).c1.obj (-1 + 1)).zero).toFun x) = K.zero
      erw [pDualCastEval (sky0CoSh K).c1 (by omega : (-1 + 1 : Int) = -1 + 1 + 1 - 1),
           ((nativeDual K (sky0CoSh K)).c1.d (-1 + 1)).map_zero]
      exact (kVecK K).zero_add K.zero
  -- Pull `b_sky` back along `ψ₂.m0` and then `φ₂.m0` to a cocycle `x` in `X := (RHomCoSh K (sky0CoSh K) ω).c0`
  obtain ⟨c₂, hc₂_coc, u₂, hu₂⟩ := (hqψ₂ (-1)).1 b_sky hb_cocycle
  obtain ⟨x, hx_coc, v₂, hv₂⟩ := (hqφ₂ (-1)).1 c₂ hc₂_coc
  -- Step 2: Notice `(RHomCoSh K (constCoShCh K) ω).c0` is definitionally equal to `(RHomCoSh K (sky0CoSh K) ω).c0`!
  -- Push `x` forward along `ψ₁.m0 ∘ φ₁.m0` into `(nativeDual K (constCoShCh K)).c0`!
  let y := ((ψ₁.m0.f (-1 + 1)).toFun ((φ₁.m0.f (-1 + 1)).toFun x))
  have hy_coc : ((nativeDual K (constCoShCh K)).c0.d (-1 + 1)).toFun y =
      ((nativeDual K (constCoShCh K)).c0.obj (-1 + 1 + 1)).zero := by
    show ((nativeDual K (constCoShCh K)).c0.d (-1 + 1)).toFun
      ((ψ₁.m0.f (-1 + 1)).toFun ((φ₁.m0.f (-1 + 1)).toFun x)) = _
    erw [ψ₁.m0.comm (-1 + 1), φ₁.m0.comm (-1 + 1), hx_coc,
        (φ₁.m0.f (-1 + 1 + 1)).map_zero, (ψ₁.m0.f (-1 + 1 + 1)).map_zero]
  -- Every degree-0 cocycle in `(nativeDual K (constCoShCh K)).c0` is literally `zero`!
  have hy_zero : y = ((nativeDual K (constCoShCh K)).c0.obj (-1 + 1)).zero := by
    apply Prod.ext
    · -- From `(d 0 y).2 = 0`, we get `y.1 = 0`!
      have h2 := congrArg Prod.snd hy_coc
      apply pKLinExt; intro k
      have hk := congrArg (fun f => f.toFun k) h2
      have hd1 : (((nativeDual K (constCoShCh K)).c1.d (-1 + 1)).toFun y.2).toFun k = K.zero := by
        erw [pShiftNeg1DualD (constCoShCh K).c1 (-1 + 1), concCh_d_zero K (kVecK K),
             (kVecEqCast _).map_zero, y.2.map_zero, pNegZero]; rfl
      show y.1.toFun k = K.zero
      change (kVecK K).add (y.1.toFun k) ((((nativeDual K (constCoShCh K)).c1.d (-1 + 1)).toFun y.2).toFun k) = K.zero at hk
      erw [hd1, pAddZero] at hk
      exact hk
    · -- `y.2 : dualVec K ((concCh K (kVecK K)).obj 1)` where `obj 1 = zeroVec K`, so `y.2 = 0`!
      apply pKLinExt; intro z
      erw [concCh_zero_of_ne K (kVecK K) (by omega : (-(-1 + 1 - 1) : Int) ≠ 0) z, y.2.map_zero]
      rfl
  -- Step 3: Pull back coboundary `d (-1) 0 = y` along `ψ₁.m0` and `φ₁.m0` to get `x = d (-1) w`!
  have hφ₁x_coc : ((curryPhat K (RHomSh K (curryP K (constCoShCh K)) (dualizingSh K))).c0.d (-1 + 1)).toFun
      ((φ₁.m0.f (-1 + 1)).toFun x) =
      ((curryPhat K (RHomSh K (curryP K (constCoShCh K)) (dualizingSh K))).c0.obj (-1 + 1 + 1)).zero := by
    erw [φ₁.m0.comm (-1 + 1), hx_coc, (φ₁.m0.f (-1 + 1 + 1)).map_zero]
  obtain ⟨w₁, hw₁⟩ := (hqψ₁ (-1)).2 ((φ₁.m0.f (-1 + 1)).toFun x) hφ₁x_coc
    ⟨((nativeDual K (constCoShCh K)).c0.obj (-1)).zero,
     (((nativeDual K (constCoShCh K)).c0.d (-1)).map_zero).trans hy_zero.symm⟩
  obtain ⟨w, hw⟩ := (hqφ₁ (-1)).2 x hx_coc ⟨w₁, hw₁⟩
  -- Step 4: Push `x = d (-1) w` forward to show `b_sky` is a coboundary in `(nativeDual K (sky0CoSh K)).c0`!
  have hb_cob : ∃ u : ((nativeDual K (sky0CoSh K)).c0.obj (-1)).Carrier,
      ((nativeDual K (sky0CoSh K)).c0.d (-1)).toFun u = b_sky := by
    let u := ((nativeDual K (sky0CoSh K)).c0.obj (-1)).add
      ((ψ₂.m0.f (-1)).toFun ((φ₂.m0.f (-1)).toFun w))
      (((nativeDual K (sky0CoSh K)).c0.obj (-1)).neg
        (((nativeDual K (sky0CoSh K)).c0.obj (-1)).add ((ψ₂.m0.f (-1)).toFun v₂) u₂))
    refine ⟨u, ?_⟩
    let V := (nativeDual K (sky0CoSh K)).c0.obj (-1 + 1)
    have hψv₂ : ((nativeDual K (sky0CoSh K)).c0.d (-1)).toFun ((ψ₂.m0.f (-1)).toFun v₂) =
        V.add ((ψ₂.m0.f (-1 + 1)).toFun ((φ₂.m0.f (-1 + 1)).toFun x))
          (V.neg ((ψ₂.m0.f (-1 + 1)).toFun c₂)) := by
      rw [ψ₂.m0.comm (-1), hv₂, (ψ₂.m0.f (-1 + 1)).map_add, pMapNeg (ψ₂.m0.f (-1 + 1))]
    have hψφw : ((nativeDual K (sky0CoSh K)).c0.d (-1)).toFun ((ψ₂.m0.f (-1)).toFun ((φ₂.m0.f (-1)).toFun w)) =
        (ψ₂.m0.f (-1 + 1)).toFun ((φ₂.m0.f (-1 + 1)).toFun x) := by
      erw [ψ₂.m0.comm (-1), φ₂.m0.comm (-1), hw]
    dsimp only [u]
    rw [((nativeDual K (sky0CoSh K)).c0.d (-1)).map_add, pMapNeg ((nativeDual K (sky0CoSh K)).c0.d (-1)),
        ((nativeDual K (sky0CoSh K)).c0.d (-1)).map_add, hψφw, hψv₂, hu₂]
    let A := (ψ₂.m0.f (-1 + 1)).toFun ((φ₂.m0.f (-1 + 1)).toFun x)
    let C := (ψ₂.m0.f (-1 + 1)).toFun c₂
    show V.add A (V.neg (V.add (V.add A (V.neg C)) (V.add C (V.neg b_sky)))) = b_sky
    have hmid : V.add (V.add A (V.neg C)) (V.add C (V.neg b_sky)) = V.add A (V.neg b_sky) := by
      calc
        V.add (V.add A (V.neg C)) (V.add C (V.neg b_sky))
            = V.add A (V.add (V.neg C) (V.add C (V.neg b_sky))) := V.add_assoc _ _ _
        _ = V.add A (V.add (V.add (V.neg C) C) (V.neg b_sky)) := by rw [← V.add_assoc (V.neg C) C]
        _ = V.add A (V.neg b_sky) := by rw [V.neg_add_cancel, V.zero_add]
    rw [hmid, pNegAdd, pNegNeg, ← V.add_assoc, pAddNeg, V.zero_add]
  -- Step 5: Evaluate `(d (-1) u).1 K.one = K.zero` vs `b_sky.1 K.one = K.one`!
  obtain ⟨u, hu⟩ := hb_cob
  have h1 := congrArg (fun p => p.1.toFun K.one) hu
  have hL : ((((nativeDual K (sky0CoSh K)).c0.d (-1)).toFun u).1).toFun K.one = K.zero := by
    show (signLin K (-1 + 1) (kVecK K)).toFun
      (u.1.toFun ((kVecEqCast _).toFun (((concCh K (kVecK K)).d (-(-1 + 1))).toFun _))) = K.zero
    erw [concCh_d_zero K (kVecK K), (kVecEqCast _).map_zero, u.1.map_zero]
    rfl
  have hR : b_sky.1.toFun K.one = K.one := rfl
  rw [hL, hR] at h1
  exact K.zero_ne_one h1

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_491663.main :=
  ⟨OMA.part1_nativeClosedMonoidal, fun K =>
    ⟨OMA.part2_curryUnit K, OMA.part2_curryCounit K, OMA.part3_nativeVerdier K,
     OMA.part4_separation K, OMA.part5_nonRepresentability K⟩⟩
