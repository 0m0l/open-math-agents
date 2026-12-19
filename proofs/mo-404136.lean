import OMAStatements.S_mo_404136

namespace OMA.P_mo_404136

open OMA.S_mo_404136

-- ============================================================================
-- Part 0: Generic transport and ring / category helpers
-- ============================================================================

private lemma ndrec_const {G : Int → Type} (φ : ∀ n, G n)
    {m n : Int} (h : m = n) :
    (h ▸ φ m : G n) = φ n := by
  cases h; rfl

private lemma ndrec_app {F G : Int → Type} (φ : ∀ n, F n → G n)
    {m n : Int} (h : m = n) (x : F m) :
    (h ▸ φ m x : G n) = φ n (h ▸ x) := by
  cases h; rfl

private lemma ndrec_app2 {F G H : Int → Type} (φ : ∀ n, F n → G n → H n)
    {m n : Int} (h : m = n) (x : F m) (y : G m) :
    (h ▸ φ m x y : H n) = φ n (h ▸ x) (h ▸ y) := by
  cases h; rfl

private lemma ndrec_app_const {A : Type} {F G : Int → Type} (φ : ∀ n, A → F n → G n)
    {m n : Int} (h : m = n) (a : A) (x : F m) :
    (h ▸ φ m a x : G n) = φ n a (h ▸ x) := by
  cases h; rfl

private lemma ndrec_app_const_right {B : Type} {F G : Int → Type} (φ : ∀ n, F n → B → G n)
    {m n : Int} (h : m = n) (x : F m) (b : B) :
    (h ▸ φ m x b : G n) = φ n (h ▸ x) b := by
  cases h; rfl

private lemma ndrec_trans {α : Type} {F : α → Type} {a b c : α} (h1 : a = b) (h2 : b = c)
    (x : F a) :
    Eq.ndrec (Eq.ndrec x h1) h2 = Eq.ndrec x (h1.trans h2) := by
  cases h1; cases h2; rfl


private noncomputable def X50 {α : Type} {s : Setoid α} (q : Quotient s) : α :=
  Classical.choose (Quotient.exists_rep q)

private lemma quotOut_eq {α : Type} {s : Setoid α} (q : Quotient s) :
    Quotient.mk s (X50 q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

private lemma ring_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma ring_neg_add (R : CommRingData) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma ring_add_left_cancel (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, ring_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private lemma ring_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply ring_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero]

private lemma ring_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private lemma ring_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma ring_right_distrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma ring_neg_unique (R : CommRingData) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply ring_add_left_cancel R (a := a)
  rw [h, R.add_neg]

private lemma ring_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply ring_neg_unique R
  rw [← R.left_distrib, R.add_neg, ring_mul_zero]

private lemma ring_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

private lemma ext_incl_neg {k K : CommRingData} (E : SplitRingExt k K) (a : k.Carrier) :
    E.incl (k.neg a) = K.neg (E.incl a) := by
  apply ring_neg_unique K
  rw [← E.incl_add, k.add_neg, E.incl_zero]

private lemma ext_incl_ringSign {k K : CommRingData} (E : SplitRingExt k K) (n : Int) :
    E.incl (ringSign k n) = ringSign K n := by
  unfold ringSign
  split
  · exact E.incl_one
  · rw [ext_incl_neg, E.incl_one]

private lemma ext_retr_zero {k K : CommRingData} (E : SplitRingExt k K) :
    E.retr K.zero = k.zero := by
  apply ring_add_left_cancel k (a := E.retr K.zero)
  rw [← E.retr_add, K.zero_add, ring_add_zero]

private lemma ext_retr_neg {k K : CommRingData} (E : SplitRingExt k K) (x : K.Carrier) :
    E.retr (K.neg x) = k.neg (E.retr x) := by
  apply ring_neg_unique k
  rw [← E.retr_add, K.add_neg, ext_retr_zero]

-- ============================================================================
-- Part 1: General Compactness Descent Along a Retractable Additive Adjunction
-- ============================================================================

private lemma comp_finiteSum {C : AddCatWithCoprods} {M : C.Obj} {I : Type}
    {N : I → C.Obj} {Z : C.Obj} (h : C.Hom (C.coprod N) Z)
    (L : List (Σ i : I, C.Hom M (N i))) :
    C.comp h (finiteSum N L) =
      L.foldr (fun p acc => C.add (C.comp (C.comp h (C.inj N p.1)) p.2) acc) (C.zero M Z) := by
  induction L with
  | nil =>
    dsimp only [finiteSum, List.foldr]
    exact C.comp_zero h
  | cons p ps ih =>
    dsimp only [finiteSum, List.foldr] at ih ⊢
    rw [C.comp_add, C.comp_assoc, ih]

private lemma toFun_finiteSum {C D : AddCatWithCoprods} {L : AddFunctor C D} {R : AddFunctor D C}
    (adj : AddAdjunction L R) {M : C.Obj} {I : Type}
    {N : I → D.Obj} (ls : List (Σ i : I, D.Hom (L.obj M) (N i))) :
    adj.toFun (finiteSum N ls) =
      ls.foldr (fun p acc => C.add (C.comp (R.map (D.inj N p.1)) (adj.toFun p.2)) acc)
        (C.zero M (R.obj (D.coprod N))) := by
  induction ls with
  | nil =>
    dsimp only [finiteSum, List.foldr]
    exact adj.toFun_zero
  | cons p ps ih =>
    dsimp only [finiteSum, List.foldr] at ih ⊢
    rw [adj.toFun_add, adj.toFun_nat_right, ih]

private lemma foldr_comp_left {C : AddCatWithCoprods} {M Y Z : C.Obj} {α : Type}
    (h : C.Hom Y Z) (f : α → C.Hom M Y) (ls : List α) :
    C.comp h (ls.foldr (fun p acc => C.add (f p) acc) (C.zero M Y)) =
      ls.foldr (fun p acc => C.add (C.comp h (f p)) acc) (C.zero M Z) := by
  induction ls with
  | nil => exact C.comp_zero h
  | cons p ps ih =>
    dsimp only [List.foldr]
    rw [C.comp_add, ih]

private lemma foldr_map_eq {C : AddCatWithCoprods} {M Z : C.Obj} {α β : Type}
    (g : α → β) (f : β → C.Hom M Z) (ls : List α) :
    (ls.map g).foldr (fun p acc => C.add (f p) acc) (C.zero M Z) =
      ls.foldr (fun p acc => C.add (f (g p)) acc) (C.zero M Z) := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [List.map, List.foldr]
    rw [ih]

private lemma compact_descent
    (C D : AddCatWithCoprods) (L : AddFunctor C D) (R : AddFunctor D C)
    (adj : AddAdjunction L R) (nr : NaturalRetraction adj) (M : C.Obj)
    (hM : IsCompact D (L.obj M)) :
    IsCompact C M := by
  intro I N f
  let LN : I → D.Obj := fun i => L.obj (N i)
  let extInv : D.Hom (D.coprod LN) (L.obj (C.coprod N)) :=
    D.desc LN (L.obj (C.coprod N)) (fun i => L.map (C.inj N i))
  let extFwd : D.Hom (L.obj (C.coprod N)) (D.coprod LN) :=
    adj.invFun (C.desc N (R.obj (D.coprod LN)) (fun i => adj.toFun (D.inj LN i)))
  have hext_inv_fwd : D.comp extInv extFwd = D.id (L.obj (C.coprod N)) := by
    have hto : adj.toFun (D.comp extInv extFwd) = adj.toFun (D.id (L.obj (C.coprod N))) := by
      have h1 : adj.toFun (D.comp extInv extFwd) =
          C.desc N (R.obj (L.obj (C.coprod N)))
            (fun i => C.comp (adj.toFun (D.id (L.obj (C.coprod N)))) (C.inj N i)) := by
        apply C.desc_uniq
        intro i
        rw [adj.toFun_nat_right, C.comp_assoc, adj.right_inv, C.desc_inj]
        rw [← adj.toFun_nat_right, D.desc_inj]
        rw [← adj.toFun_nat_left, D.id_comp]
      have h2 : adj.toFun (D.id (L.obj (C.coprod N))) =
          C.desc N (R.obj (L.obj (C.coprod N)))
            (fun i => C.comp (adj.toFun (D.id (L.obj (C.coprod N)))) (C.inj N i)) := by
        apply C.desc_uniq
        intro _
        rfl
      rw [h1, ← h2]
    have hinv := congrArg adj.invFun hto
    rw [adj.left_inv, adj.left_inv] at hinv
    exact hinv
  let f1 : C.Hom M (R.obj (D.coprod LN)) :=
    C.comp (R.map extFwd) (C.comp (adjUnit adj (C.coprod N)) f)
  let f2 : D.Hom (L.obj M) (D.coprod LN) := adj.invFun f1
  rcases hM I LN f2 with ⟨ls, hls⟩
  let ls' : List (Σ i : I, C.Hom M (N i)) :=
    ls.map (fun p => ⟨p.1, C.comp (nr.retr (N p.1)) (adj.toFun p.2)⟩)
  refine ⟨ls', ?_⟩
  have hlhs : C.comp (nr.retr (C.coprod N)) (C.comp (R.map extInv) (adj.toFun f2)) = f := by
    dsimp only [f2]
    rw [adj.right_inv]
    dsimp only [f1]
    rw [← C.comp_assoc (R.map extInv) (R.map extFwd), ← R.map_comp, hext_inv_fwd, R.map_id,
      C.id_comp, ← C.comp_assoc, nr.retr_unit, C.id_comp]
  rw [← hlhs, hls, toFun_finiteSum adj ls]
  rw [foldr_comp_left (R.map extInv), foldr_comp_left (nr.retr (C.coprod N))]
  dsimp only [finiteSum, ls']
  rw [foldr_map_eq]
  congr 1
  funext p acc
  congr 1
  rw [← C.comp_assoc (R.map extInv), ← R.map_comp]
  have hdi : D.comp extInv (D.inj LN p.1) = L.map (C.inj N p.1) := D.desc_inj LN _ _ p.1
  rw [hdi, ← C.comp_assoc (nr.retr (C.coprod N)), nr.retr_nat, C.comp_assoc]

-- ============================================================================
-- Part 2: Universal R-Modules, Tensor Products (V ⊗_R S), and Direct Sums
-- ============================================================================

private structure RMod (R : CommRingData) where
  Val : Type
  zero : Val
  add : Val → Val → Val
  neg : Val → Val
  smul : R.Carrier → Val → Val
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

private lemma rmod_add_zero {R : CommRingData} (V : RMod R) (x : V.Val) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma rmod_neg_add {R : CommRingData} (V : RMod R) (x : V.Val) :
    V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg]

private lemma rmod_add_left_cancel {R : CommRingData} (V : RMod R) {a b c : V.Val}
    (h : V.add a b = V.add a c) : b = c := by
  have h1 := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, ← V.add_assoc, rmod_neg_add, V.zero_add, V.zero_add] at h1
  exact h1

private lemma rmod_neg_unique {R : CommRingData} (V : RMod R) {a b : V.Val}
    (h : V.add a b = V.zero) : b = V.neg a := by
  apply rmod_add_left_cancel V (a := a)
  rw [h, V.add_neg]

private lemma rmod_neg_zero {R : CommRingData} (V : RMod R) :
    V.neg V.zero = V.zero := by
  exact (rmod_neg_unique V (V.zero_add V.zero)).symm

private lemma rmod_neg_neg {R : CommRingData} (V : RMod R) (x : V.Val) :
    V.neg (V.neg x) = x := by
  exact (rmod_neg_unique V (rmod_neg_add V x)).symm

private lemma rmod_neg_add_dist {R : CommRingData} (V : RMod R) (x y : V.Val) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  symm
  apply rmod_neg_unique V
  rw [V.add_assoc, ← V.add_assoc y (V.neg x), V.add_comm y (V.neg x),
    V.add_assoc (V.neg x), V.add_neg, rmod_add_zero, V.add_neg]

private lemma rmod_smul_zero {R : CommRingData} (V : RMod R) (r : R.Carrier) :
    V.smul r V.zero = V.zero := by
  apply rmod_add_left_cancel V (a := V.smul r V.zero)
  rw [← V.smul_add, V.zero_add, rmod_add_zero]

private lemma rmod_zero_smul {R : CommRingData} (V : RMod R) (x : V.Val) :
    V.smul R.zero x = V.zero := by
  apply rmod_add_left_cancel V (a := V.smul R.zero x)
  rw [← V.add_smul, R.zero_add, rmod_add_zero]

private lemma rmod_smul_neg {R : CommRingData} (V : RMod R) (r : R.Carrier) (x : V.Val) :
    V.smul r (V.neg x) = V.neg (V.smul r x) := by
  apply rmod_neg_unique V
  rw [← V.smul_add, V.add_neg, rmod_smul_zero]

private lemma rmod_neg_smul {R : CommRingData} (V : RMod R) (r : R.Carrier) (x : V.Val) :
    V.smul (R.neg r) x = V.neg (V.smul r x) := by
  apply rmod_neg_unique V
  rw [← V.add_smul, R.add_neg, rmod_zero_smul]

private lemma rmod_add_swap {R : CommRingData} (V : RMod R) (a b c d : V.Val) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private lemma rmod_add_hom_zero {R1 R2 : CommRingData} {V : RMod R1} {W : RMod R2} (f : V.Val → W.Val)
    (hf : ∀ x y, f (V.add x y) = W.add (f x) (f y)) : f V.zero = W.zero := by
  apply rmod_add_left_cancel W (a := f V.zero)
  rw [← hf, V.zero_add, rmod_add_zero]

private lemma rmod_add_hom_neg {R1 R2 : CommRingData} {V : RMod R1} {W : RMod R2} (f : V.Val → W.Val)
    (hf : ∀ x y, f (V.add x y) = W.add (f x) (f y)) (x : V.Val) :
    f (V.neg x) = W.neg (f x) := by
  apply rmod_neg_unique W
  rw [← hf, V.add_neg, rmod_add_hom_zero f hf]

private abbrev X2 {R : CommRingData} (A : DgCat R) (X Y : A.Obj) (n : Int) : RMod R where
  Val := A.Hom X Y n
  zero := A.zero X Y n
  add := A.add
  neg := A.neg
  smul := A.smul
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_neg := A.add_neg
  one_smul := A.one_smul
  mul_smul := A.mul_smul
  smul_add := A.smul_add
  add_smul := A.add_smul

private abbrev X0 {R : CommRingData} {A : DgCat R} (M : DgMod A) (X : A.Obj) (n : Int) : RMod R where
  Val := M.Val X n
  zero := M.zero X n
  add := M.add
  neg := M.neg
  smul := M.smul
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_neg := M.add_neg
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  smul_add := M.smul_add
  add_smul := M.add_smul

-- --- Tensor Product V ⊗_k K ---

private inductive X29 (V K : Type) where
  | zero : X29 V K
  | pure : V → K → X29 V K
  | add : X29 V K → X29 V K → X29 V K
  | neg : X29 V K → X29 V K

private inductive TensorRel {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k) :
    X29 V.Val K.Carrier → X29 V.Val K.Carrier → Prop where
  | refl e : TensorRel E V e e
  | symm {e1 e2} : TensorRel E V e1 e2 → TensorRel E V e2 e1
  | trans {e1 e2 e3} : TensorRel E V e1 e2 → TensorRel E V e2 e3 → TensorRel E V e1 e3
  | add_congr {a1 a2 b1 b2} : TensorRel E V a1 a2 → TensorRel E V b1 b2 →
      TensorRel E V (.add a1 b1) (.add a2 b2)
  | neg_congr {a1 a2} : TensorRel E V a1 a2 → TensorRel E V (.neg a1) (.neg a2)
  | add_assoc a b c : TensorRel E V (.add (.add a b) c) (.add a (.add b c))
  | add_comm a b : TensorRel E V (.add a b) (.add b a)
  | zero_add a : TensorRel E V (.add .zero a) a
  | add_neg a : TensorRel E V (.add a (.neg a)) .zero
  | pure_add_left x y c : TensorRel E V (.pure (V.add x y) c) (.add (.pure x c) (.pure y c))
  | pure_add_right x c d : TensorRel E V (.pure x (K.add c d)) (.add (.pure x c) (.pure x d))
  | pure_smul r x c : TensorRel E V (.pure (V.smul r x) c) (.pure x (K.mul (E.incl r) c))

private def X26 {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k) :
    Setoid (X29 V.Val K.Carrier) where
  r := TensorRel E V
  iseqv := ⟨TensorRel.refl, TensorRel.symm, TensorRel.trans⟩

private abbrev X3 {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k) : Type :=
  Quotient (X26 E V)

private def X1 {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    (v : V.Val) (c : K.Carrier) : X3 E V :=
  Quotient.mk (X26 E V) (.pure v c)

private def X24 {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k) :
    X3 E V :=
  Quotient.mk (X26 E V) .zero

private def X5 {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k) :
    X3 E V → X3 E V → X3 E V :=
  Quotient.lift₂ (fun a b => Quotient.mk (X26 E V) (.add a b))
    (fun _ _ _ _ h1 h2 => Quotient.sound (TensorRel.add_congr h1 h2))

private def X22 {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k) :
    X3 E V → X3 E V :=
  Quotient.lift (fun a => Quotient.mk (X26 E V) (.neg a))
    (fun _ _ h => Quotient.sound (TensorRel.neg_congr h))

private def X39 {k K : CommRingData} {V : RMod k} {R : CommRingData} (W : RMod R)
    (φ : V.Val → K.Carrier → W.Val) : X29 V.Val K.Carrier → W.Val
  | .zero => W.zero
  | .pure v c => φ v c
  | .add a b => W.add (X39 W φ a) (X39 W φ b)
  | .neg a => W.neg (X39 W φ a)

private def X15 {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    {R : CommRingData} (W : RMod R)
    (φ : V.Val → K.Carrier → W.Val)
    (h_add_l : ∀ x y c, φ (V.add x y) c = W.add (φ x c) (φ y c))
    (h_add_r : ∀ x c d, φ x (K.add c d) = W.add (φ x c) (φ x d))
    (h_smul : ∀ r x c, φ (V.smul r x) c = φ x (K.mul (E.incl r) c)) :
    X3 E V → W.Val :=
  Quotient.lift (X39 W φ) (by
    intro a b hab
    induction hab with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => dsimp only [X39]; rw [ih1, ih2]
    | neg_congr _ ih => dsimp only [X39]; rw [ih]
    | add_assoc _ _ _ => exact W.add_assoc _ _ _
    | add_comm _ _ => exact W.add_comm _ _
    | zero_add _ => exact W.zero_add _
    | add_neg _ => exact W.add_neg _
    | pure_add_left x y c => exact h_add_l x y c
    | pure_add_right x c d => exact h_add_r x c d
    | pure_smul r x c => exact h_smul r x c)

private lemma tensorLift_add {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    {R : CommRingData} (W : RMod R) (φ : V.Val → K.Carrier → W.Val)
    (h1 : ∀ x y c, φ (V.add x y) c = W.add (φ x c) (φ y c))
    (h2 : ∀ x c d, φ x (K.add c d) = W.add (φ x c) (φ x d))
    (h3 : ∀ r x c, φ (V.smul r x) c = φ x (K.mul (E.incl r) c))
    (x y : X3 E V) :
    X15 E V W φ h1 h2 h3 (X5 E V x y) =
      W.add (X15 E V W φ h1 h2 h3 x) (X15 E V W φ h1 h2 h3 y) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b => rfl

private lemma tensorLift_zero {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    {R : CommRingData} (W : RMod R) (φ : V.Val → K.Carrier → W.Val)
    (h1 : ∀ x y c, φ (V.add x y) c = W.add (φ x c) (φ y c))
    (h2 : ∀ x c d, φ x (K.add c d) = W.add (φ x c) (φ x d))
    (h3 : ∀ r x c, φ (V.smul r x) c = φ x (K.mul (E.incl r) c)) :
    X15 E V W φ h1 h2 h3 (X24 E V) = W.zero := rfl

private lemma tensorLift_neg {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    {R : CommRingData} (W : RMod R) (φ : V.Val → K.Carrier → W.Val)
    (h1 : ∀ x y c, φ (V.add x y) c = W.add (φ x c) (φ y c))
    (h2 : ∀ x c d, φ x (K.add c d) = W.add (φ x c) (φ x d))
    (h3 : ∀ r x c, φ (V.smul r x) c = φ x (K.mul (E.incl r) c))
    (x : X3 E V) :
    X15 E V W φ h1 h2 h3 (X22 E V x) =
      W.neg (X15 E V W φ h1 h2 h3 x) := by
  induction x using Quotient.ind with
  | _ a => rfl

private lemma tensor_ind_add {k K : CommRingData} {E : SplitRingExt k K} {V : RMod k}
    {P : X3 E V → Prop}
    (h0 : P (X24 E V))
    (hpure : ∀ v c, P (X1 E V v c))
    (hadd : ∀ a b, P a → P b → P (X5 E V a b))
    (hneg : ∀ a, P a → P (X22 E V a))
    (x : X3 E V) : P x := by
  induction x using Quotient.ind with
  | _ e =>
    induction e with
    | zero => exact h0
    | pure v c => exact hpure v c
    | add a b iha ihb => exact hadd _ _ iha ihb
    | neg a iha => exact hneg _ iha

private def X38 {k K : CommRingData} {V : RMod k} (s : K.Carrier) :
    X29 V.Val K.Carrier → X29 V.Val K.Carrier
  | .zero => .zero
  | .pure v c => .pure v (K.mul s c)
  | .add a b => .add (X38 s a) (X38 s b)
  | .neg a => .neg (X38 s a)

private def X7 {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    (s : K.Carrier) : X3 E V → X3 E V :=
  Quotient.lift (fun e => Quotient.mk (X26 E V) (X38 s e)) (by
    intro a b hab
    induction hab with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 =>
      exact Quotient.sound (TensorRel.add_congr (Quotient.exact ih1) (Quotient.exact ih2))
    | neg_congr _ ih =>
      exact Quotient.sound (TensorRel.neg_congr (Quotient.exact ih))
    | add_assoc _ _ _ => exact Quotient.sound (TensorRel.add_assoc _ _ _)
    | add_comm _ _ => exact Quotient.sound (TensorRel.add_comm _ _)
    | zero_add _ => exact Quotient.sound (TensorRel.zero_add _)
    | add_neg _ => exact Quotient.sound (TensorRel.add_neg _)
    | pure_add_left x y c => exact Quotient.sound (TensorRel.pure_add_left x y (K.mul s c))
    | pure_add_right x c d =>
      dsimp only [X38]
      rw [K.left_distrib]
      exact Quotient.sound (TensorRel.pure_add_right x (K.mul s c) (K.mul s d))
    | pure_smul r x c =>
      dsimp only [X38]
      rw [← K.mul_assoc, K.mul_comm s (E.incl r), K.mul_assoc]
      exact Quotient.sound (TensorRel.pure_smul r x (K.mul s c)))

private abbrev X4 {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k) : RMod K where
  Val := X3 E V
  zero := X24 E V
  add := X5 E V
  neg := X22 E V
  smul := X7 E V
  add_assoc x y z := by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        induction z using Quotient.ind with
        | _ c => exact Quotient.sound (TensorRel.add_assoc a b c)
  add_comm x y := by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b => exact Quotient.sound (TensorRel.add_comm a b)
  zero_add x := by
    induction x using Quotient.ind with
    | _ a => exact Quotient.sound (TensorRel.zero_add a)
  add_neg x := by
    induction x using Quotient.ind with
    | _ a => exact Quotient.sound (TensorRel.add_neg a)
  one_smul x := by
    induction x using Quotient.ind with
    | _ e =>
      induction e with
      | zero => rfl
      | pure v c => exact congrArg (X1 E V v) (K.one_mul c)
      | add a b iha ihb =>
        exact Quotient.sound (TensorRel.add_congr (Quotient.exact iha) (Quotient.exact ihb))
      | neg a iha =>
        exact Quotient.sound (TensorRel.neg_congr (Quotient.exact iha))
  mul_smul r s x := by
    induction x using Quotient.ind with
    | _ e =>
      induction e with
      | zero => rfl
      | pure v c => exact congrArg (X1 E V v) (K.mul_assoc r s c)
      | add a b iha ihb =>
        exact Quotient.sound (TensorRel.add_congr (Quotient.exact iha) (Quotient.exact ihb))
      | neg a iha =>
        exact Quotient.sound (TensorRel.neg_congr (Quotient.exact iha))
  smul_add r x y := by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b => rfl
  add_smul r s x := by
    induction x using Quotient.ind with
    | _ e =>
      induction e with
      | zero => exact (Quotient.sound (TensorRel.zero_add .zero)).symm
      | pure v c =>
        show X1 E V v (K.mul (K.add r s) c) =
          X5 E V (X1 E V v (K.mul r c)) (X1 E V v (K.mul s c))
        rw [ring_right_distrib]
        exact Quotient.sound (TensorRel.pure_add_right v _ _)
      | add a b iha ihb =>
        have h : ∀ (u1 u2 v1 v2 : X3 E V),
            X5 E V (X5 E V u1 v1) (X5 E V u2 v2) =
              X5 E V (X5 E V u1 u2) (X5 E V v1 v2) := by
          intro u1 u2 v1 v2
          induction u1 using Quotient.ind with
          | _ x1 =>
            induction u2 using Quotient.ind with
            | _ x2 =>
              induction v1 using Quotient.ind with
              | _ y1 =>
                induction v2 using Quotient.ind with
                | _ y2 =>
                  exact Quotient.sound
                    (TensorRel.trans (TensorRel.add_assoc _ _ _)
                      (TensorRel.trans
                        (TensorRel.add_congr (TensorRel.refl _)
                          (TensorRel.trans (TensorRel.symm (TensorRel.add_assoc _ _ _))
                            (TensorRel.trans (TensorRel.add_congr (TensorRel.add_comm _ _) (TensorRel.refl _))
                              (TensorRel.add_assoc _ _ _))))
                        (TensorRel.symm (TensorRel.add_assoc _ _ _))))
        change X5 E V (X7 E V (K.add r s) (Quotient.mk _ a))
          (X7 E V (K.add r s) (Quotient.mk _ b)) = _
        rw [iha, ihb]
        exact h _ _ _ _
      | neg a iha =>
        change X22 E V (X7 E V (K.add r s) (Quotient.mk _ a)) = _
        rw [iha]
        have hneg : ∀ (u v : X3 E V),
            X22 E V (X5 E V u v) = X5 E V (X22 E V u) (X22 E V v) := by
          intro u v
          induction u using Quotient.ind with
          | _ x =>
            induction v using Quotient.ind with
            | _ y =>
              -- Use uniqueness of inverse in tensor quotient
              have hsum : X5 E V (X5 E V (Quotient.mk (X26 E V) x) (Quotient.mk (X26 E V) y))
                  (X5 E V (X22 E V (Quotient.mk (X26 E V) x)) (X22 E V (Quotient.mk (X26 E V) y))) =
                  X24 E V := by
                exact Quotient.sound
                  (TensorRel.trans (TensorRel.add_assoc _ _ _)
                    (TensorRel.trans
                      (TensorRel.add_congr (TensorRel.refl _)
                        (TensorRel.trans (TensorRel.symm (TensorRel.add_assoc _ _ _))
                          (TensorRel.trans (TensorRel.add_congr (TensorRel.add_comm _ _) (TensorRel.refl _))
                            (TensorRel.trans (TensorRel.add_assoc _ _ _)
                              (TensorRel.trans (TensorRel.add_congr (TensorRel.refl _) (TensorRel.add_neg _))
                                (TensorRel.trans (TensorRel.add_comm _ _) (TensorRel.zero_add _)))))))
                      (TensorRel.add_neg _)))
              have h1 := congrArg (X5 E V (X22 E V (X5 E V (Quotient.mk (X26 E V) x) (Quotient.mk (X26 E V) y)))) hsum
              have hcancel : ∀ (p q : X3 E V),
                  X5 E V (X22 E V p) (X5 E V p q) = q := by
                intro p q
                induction p using Quotient.ind with
                | _ p' =>
                  induction q using Quotient.ind with
                  | _ q' =>
                    exact Quotient.sound
                      (TensorRel.trans (TensorRel.symm (TensorRel.add_assoc _ _ _))
                        (TensorRel.trans (TensorRel.add_congr (TensorRel.trans (TensorRel.add_comm _ _) (TensorRel.add_neg _)) (TensorRel.refl _))
                          (TensorRel.zero_add _)))
              have hr0 : ∀ (p : X3 E V), X5 E V p (X24 E V) = p := by
                intro p
                induction p using Quotient.ind with
                | _ p' =>
                  exact Quotient.sound (TensorRel.trans (TensorRel.add_comm _ _) (TensorRel.zero_add _))
              rw [hcancel, hr0] at h1
              exact h1.symm
        exact hneg _ _

private lemma tensorLift_smul {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    (W : RMod K) (φ : V.Val → K.Carrier → W.Val)
    (h1 : ∀ x y c, φ (V.add x y) c = W.add (φ x c) (φ y c))
    (h2 : ∀ x c d, φ x (K.add c d) = W.add (φ x c) (φ x d))
    (h3 : ∀ r x c, φ (V.smul r x) c = φ x (K.mul (E.incl r) c))
    (h4 : ∀ s x c, φ x (K.mul s c) = W.smul s (φ x c))
    (s : K.Carrier) (x : X3 E V) :
    X15 E V W φ h1 h2 h3 (X7 E V s x) =
      W.smul s (X15 E V W φ h1 h2 h3 x) := by
  induction x using tensor_ind_add with
  | h0 => exact (rmod_smul_zero W s).symm
  | hpure v c => exact h4 s v c
  | hadd a b iha ihb =>
    have hsm : X7 E V s (X5 E V a b) =
        X5 E V (X7 E V s a) (X7 E V s b) := (X4 E V).smul_add s a b
    rw [hsm, tensorLift_add, iha, ihb, tensorLift_add, W.smul_add]
  | hneg a iha =>
    have hsm : X7 E V s (X22 E V a) =
        X22 E V (X7 E V s a) := rmod_smul_neg (X4 E V) s a
    rw [hsm, tensorLift_neg, iha, tensorLift_neg, rmod_smul_neg]

private lemma tensor_eq_of_pure {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    {R : CommRingData} (W : RMod R) (f g : X3 E V → W.Val)
    (hf : ∀ x y, f (X5 E V x y) = W.add (f x) (f y))
    (hg : ∀ x y, g (X5 E V x y) = W.add (g x) (g y))
    (hpure : ∀ v c, f (X1 E V v c) = g (X1 E V v c))
    (x : X3 E V) : f x = g x := by
  have hf0 : f (X24 E V) = W.zero :=
    rmod_add_hom_zero (V := X4 E V) (W := W) f hf
  have hg0 : g (X24 E V) = W.zero :=
    rmod_add_hom_zero (V := X4 E V) (W := W) g hg
  have hfneg : ∀ a, f (X22 E V a) = W.neg (f a) :=
    rmod_add_hom_neg (V := X4 E V) (W := W) f hf
  have hgneg : ∀ a, g (X22 E V a) = W.neg (g a) :=
    rmod_add_hom_neg (V := X4 E V) (W := W) g hg
  induction x using tensor_ind_add with
  | h0 => rw [hf0, hg0]
  | hpure v c => exact hpure v c
  | hadd a b iha ihb => rw [hf, hg, iha, ihb]
  | hneg a iha => rw [hfneg, hgneg, iha]

-- Double bilinear lift: TensorVal E V1 → TensorVal E V2 → W.Val
private def X13 {k K : CommRingData} (E : SplitRingExt k K)
    (V1 V2 : RMod k) (W : RMod K)
    (ψ : V1.Val → V2.Val → W.Val)
    (h_add1 : ∀ x1 x2 y, ψ (V1.add x1 x2) y = W.add (ψ x1 y) (ψ x2 y))
    (h_add2 : ∀ x y1 y2, ψ x (V2.add y1 y2) = W.add (ψ x y1) (ψ x y2))
    (h_smul1 : ∀ r x y, ψ (V1.smul r x) y = W.smul (E.incl r) (ψ x y))
    (h_smul2 : ∀ r x y, ψ x (V2.smul r y) = W.smul (E.incl r) (ψ x y)) :
    X3 E V1 → X3 E V2 → W.Val :=
  fun x y =>
    X15 E V1 W
      (fun v1 c1 =>
        X15 E V2 W
          (fun v2 c2 => W.smul (K.mul c1 c2) (ψ v1 v2))
          (fun y1 y2 c2 => by rw [h_add2, W.smul_add])
          (fun y1 c2 d2 => by rw [K.left_distrib, W.add_smul])
          (fun r y1 c2 => by
            rw [h_smul2, ← W.mul_smul, ← K.mul_assoc, K.mul_comm (K.mul c1 c2) (E.incl r),
              ← K.mul_assoc, K.mul_comm (E.incl r) c1, K.mul_assoc])
          y)
      (fun x1 x2 c1 => by
        have h := tensor_eq_of_pure E V2 W
          (fun u => X15 E V2 W (fun v2 c2 => W.smul (K.mul c1 c2) (ψ (V1.add x1 x2) v2))
            (fun y1 y2 c2 => by rw [h_add2, W.smul_add])
            (fun y1 c2 d2 => by rw [K.left_distrib, W.add_smul])
            (fun r y1 c2 => by
              rw [h_smul2, ← W.mul_smul, ← K.mul_assoc, K.mul_comm (K.mul c1 c2) (E.incl r),
                ← K.mul_assoc, K.mul_comm (E.incl r) c1, K.mul_assoc]) u)
          (fun u => W.add
            (X15 E V2 W (fun v2 c2 => W.smul (K.mul c1 c2) (ψ x1 v2))
              (fun y1 y2 c2 => by rw [h_add2, W.smul_add])
              (fun y1 c2 d2 => by rw [K.left_distrib, W.add_smul])
              (fun r y1 c2 => by
                rw [h_smul2, ← W.mul_smul, ← K.mul_assoc, K.mul_comm (K.mul c1 c2) (E.incl r),
                  ← K.mul_assoc, K.mul_comm (E.incl r) c1, K.mul_assoc]) u)
            (X15 E V2 W (fun v2 c2 => W.smul (K.mul c1 c2) (ψ x2 v2))
              (fun y1 y2 c2 => by rw [h_add2, W.smul_add])
              (fun y1 c2 d2 => by rw [K.left_distrib, W.add_smul])
              (fun r y1 c2 => by
                rw [h_smul2, ← W.mul_smul, ← K.mul_assoc, K.mul_comm (K.mul c1 c2) (E.incl r),
                  ← K.mul_assoc, K.mul_comm (E.incl r) c1, K.mul_assoc]) u))
          (fun a b => tensorLift_add E V2 W _ _ _ _ a b)
          (fun a b => by rw [tensorLift_add, tensorLift_add]; exact rmod_add_swap W _ _ _ _)
          (fun v2 c2 => by
            show W.smul (K.mul c1 c2) (ψ (V1.add x1 x2) v2) =
              W.add (W.smul (K.mul c1 c2) (ψ x1 v2)) (W.smul (K.mul c1 c2) (ψ x2 v2))
            rw [h_add1, W.smul_add])
          y
        exact h)
      (fun x1 c1 d1 => by
        have h := tensor_eq_of_pure E V2 W
          (fun u => X15 E V2 W (fun v2 c2 => W.smul (K.mul (K.add c1 d1) c2) (ψ x1 v2))
            (fun y1 y2 c2 => by rw [h_add2, W.smul_add])
            (fun y1 c2 d2 => by rw [K.left_distrib, W.add_smul])
            (fun r y1 c2 => by
              rw [h_smul2, ← W.mul_smul, ← K.mul_assoc, K.mul_comm (K.mul (K.add c1 d1) c2) (E.incl r),
                ← K.mul_assoc, K.mul_comm (E.incl r) (K.add c1 d1), K.mul_assoc]) u)
          (fun u => W.add
            (X15 E V2 W (fun v2 c2 => W.smul (K.mul c1 c2) (ψ x1 v2))
              (fun y1 y2 c2 => by rw [h_add2, W.smul_add])
              (fun y1 c2 d2 => by rw [K.left_distrib, W.add_smul])
              (fun r y1 c2 => by
                rw [h_smul2, ← W.mul_smul, ← K.mul_assoc, K.mul_comm (K.mul c1 c2) (E.incl r),
                  ← K.mul_assoc, K.mul_comm (E.incl r) c1, K.mul_assoc]) u)
            (X15 E V2 W (fun v2 c2 => W.smul (K.mul d1 c2) (ψ x1 v2))
              (fun y1 y2 c2 => by rw [h_add2, W.smul_add])
              (fun y1 c2 d2 => by rw [K.left_distrib, W.add_smul])
              (fun r y1 c2 => by
                rw [h_smul2, ← W.mul_smul, ← K.mul_assoc, K.mul_comm (K.mul d1 c2) (E.incl r),
                  ← K.mul_assoc, K.mul_comm (E.incl r) d1, K.mul_assoc]) u))
          (fun a b => tensorLift_add E V2 W _ _ _ _ a b)
          (fun a b => by rw [tensorLift_add, tensorLift_add]; exact rmod_add_swap W _ _ _ _)
          (fun v2 c2 => by
            show W.smul (K.mul (K.add c1 d1) c2) (ψ x1 v2) =
              W.add (W.smul (K.mul c1 c2) (ψ x1 v2)) (W.smul (K.mul d1 c2) (ψ x1 v2))
            rw [ring_right_distrib, W.add_smul])
          y
        exact h)
      (fun r x1 c1 => by
        have h := tensor_eq_of_pure E V2 W
          (fun u => X15 E V2 W (fun v2 c2 => W.smul (K.mul c1 c2) (ψ (V1.smul r x1) v2))
            (fun y1 y2 c2 => by rw [h_add2, W.smul_add])
            (fun y1 c2 d2 => by rw [K.left_distrib, W.add_smul])
            (fun r' y1 c2 => by
              rw [h_smul2, ← W.mul_smul, ← K.mul_assoc, K.mul_comm (K.mul c1 c2) (E.incl r'),
                ← K.mul_assoc, K.mul_comm (E.incl r') c1, K.mul_assoc]) u)
          (fun u => X15 E V2 W (fun v2 c2 => W.smul (K.mul (K.mul (E.incl r) c1) c2) (ψ x1 v2))
            (fun y1 y2 c2 => by rw [h_add2, W.smul_add])
            (fun y1 c2 d2 => by rw [K.left_distrib, W.add_smul])
            (fun r' y1 c2 => by
              rw [h_smul2, ← W.mul_smul, ← K.mul_assoc, K.mul_comm (K.mul (K.mul (E.incl r) c1) c2) (E.incl r'),
                ← K.mul_assoc, K.mul_comm (E.incl r') (K.mul (E.incl r) c1), K.mul_assoc]) u)
          (fun a b => tensorLift_add E V2 W _ _ _ _ a b)
          (fun a b => tensorLift_add E V2 W _ _ _ _ a b)
          (fun v2 c2 => by
            show W.smul (K.mul c1 c2) (ψ (V1.smul r x1) v2) =
              W.smul (K.mul (K.mul (E.incl r) c1) c2) (ψ x1 v2)
            rw [h_smul1, ← W.mul_smul, K.mul_comm (K.mul c1 c2) (E.incl r), ← K.mul_assoc])
          y
        exact h)
      x

private lemma tensorLift2_pure {k K : CommRingData} (E : SplitRingExt k K)
    (V1 V2 : RMod k) (W : RMod K) (ψ : V1.Val → V2.Val → W.Val)
    (h1 h2 h3 h4) (v1 : V1.Val) (c1 : K.Carrier) (v2 : V2.Val) (c2 : K.Carrier) :
    X13 E V1 V2 W ψ h1 h2 h3 h4 (X1 E V1 v1 c1) (X1 E V2 v2 c2) =
      W.smul (K.mul c1 c2) (ψ v1 v2) := rfl

private lemma tensorLift2_add_left {k K : CommRingData} (E : SplitRingExt k K)
    (V1 V2 : RMod k) (W : RMod K) (ψ : V1.Val → V2.Val → W.Val)
    (h1 h2 h3 h4) (x1 x2 : X3 E V1) (y : X3 E V2) :
    X13 E V1 V2 W ψ h1 h2 h3 h4 (X5 E V1 x1 x2) y =
      W.add (X13 E V1 V2 W ψ h1 h2 h3 h4 x1 y)
            (X13 E V1 V2 W ψ h1 h2 h3 h4 x2 y) :=
  tensorLift_add E V1 W _ _ _ _ x1 x2

private lemma tensorLift2_add_right {k K : CommRingData} (E : SplitRingExt k K)
    (V1 V2 : RMod k) (W : RMod K) (ψ : V1.Val → V2.Val → W.Val)
    (h1 h2 h3 h4) (x : X3 E V1) (y1 y2 : X3 E V2) :
    X13 E V1 V2 W ψ h1 h2 h3 h4 x (X5 E V2 y1 y2) =
      W.add (X13 E V1 V2 W ψ h1 h2 h3 h4 x y1)
            (X13 E V1 V2 W ψ h1 h2 h3 h4 x y2) := by
  apply tensor_eq_of_pure E V1 W
    (fun u => X13 E V1 V2 W ψ h1 h2 h3 h4 u (X5 E V2 y1 y2))
    (fun u => W.add (X13 E V1 V2 W ψ h1 h2 h3 h4 u y1)
                    (X13 E V1 V2 W ψ h1 h2 h3 h4 u y2))
    (fun a b => tensorLift2_add_left E V1 V2 W ψ h1 h2 h3 h4 a b _)
    (fun a b => by rw [tensorLift2_add_left, tensorLift2_add_left]; exact rmod_add_swap W _ _ _ _)
    (fun v1 c1 => by
      induction y1 using Quotient.ind with
      | _ a =>
        induction y2 using Quotient.ind with
        | _ b => rfl)
    x

private lemma tensorLift2_smul_left {k K : CommRingData} (E : SplitRingExt k K)
    (V1 V2 : RMod k) (W : RMod K) (ψ : V1.Val → V2.Val → W.Val)
    (h1 h2 h3 h4) (s : K.Carrier) (x : X3 E V1) (y : X3 E V2) :
    X13 E V1 V2 W ψ h1 h2 h3 h4 (X7 E V1 s x) y =
      W.smul s (X13 E V1 V2 W ψ h1 h2 h3 h4 x y) := by
  apply tensor_eq_of_pure E V1 W
    (fun u => X13 E V1 V2 W ψ h1 h2 h3 h4 (X7 E V1 s u) y)
    (fun u => W.smul s (X13 E V1 V2 W ψ h1 h2 h3 h4 u y))
    (fun a b => by
      have : X7 E V1 s (X5 E V1 a b) =
        X5 E V1 (X7 E V1 s a) (X7 E V1 s b) := (X4 E V1).smul_add s a b
      rw [this, tensorLift2_add_left])
    (fun a b => by rw [tensorLift2_add_left, W.smul_add])
    (fun v1 c1 => by
      apply tensor_eq_of_pure E V2 W
        (fun w => X13 E V1 V2 W ψ h1 h2 h3 h4 (X7 E V1 s (X1 E V1 v1 c1)) w)
        (fun w => W.smul s (X13 E V1 V2 W ψ h1 h2 h3 h4 (X1 E V1 v1 c1) w))
        (fun a b => tensorLift2_add_right E V1 V2 W ψ h1 h2 h3 h4 _ a b)
        (fun a b => by rw [tensorLift2_add_right, W.smul_add])
        (fun v2 c2 => by
          show W.smul (K.mul (K.mul s c1) c2) (ψ v1 v2) = W.smul s (W.smul (K.mul c1 c2) (ψ v1 v2))
          rw [K.mul_assoc, W.mul_smul])
        y)
    x

private lemma tensorLift2_smul_right {k K : CommRingData} (E : SplitRingExt k K)
    (V1 V2 : RMod k) (W : RMod K) (ψ : V1.Val → V2.Val → W.Val)
    (h1 h2 h3 h4) (s : K.Carrier) (x : X3 E V1) (y : X3 E V2) :
    X13 E V1 V2 W ψ h1 h2 h3 h4 x (X7 E V2 s y) =
      W.smul s (X13 E V1 V2 W ψ h1 h2 h3 h4 x y) := by
  apply tensor_eq_of_pure E V1 W
    (fun u => X13 E V1 V2 W ψ h1 h2 h3 h4 u (X7 E V2 s y))
    (fun u => W.smul s (X13 E V1 V2 W ψ h1 h2 h3 h4 u y))
    (fun a b => tensorLift2_add_left E V1 V2 W ψ h1 h2 h3 h4 a b _)
    (fun a b => by rw [tensorLift2_add_left, W.smul_add])
    (fun v1 c1 => by
      apply tensor_eq_of_pure E V2 W
        (fun w => X13 E V1 V2 W ψ h1 h2 h3 h4 (X1 E V1 v1 c1) (X7 E V2 s w))
        (fun w => W.smul s (X13 E V1 V2 W ψ h1 h2 h3 h4 (X1 E V1 v1 c1) w))
        (fun a b => by
          have : X7 E V2 s (X5 E V2 a b) =
            X5 E V2 (X7 E V2 s a) (X7 E V2 s b) := (X4 E V2).smul_add s a b
          rw [this, tensorLift2_add_right])
        (fun a b => by rw [tensorLift2_add_right, W.smul_add])
        (fun v2 c2 => by
          show W.smul (K.mul c1 (K.mul s c2)) (ψ v1 v2) = W.smul s (W.smul (K.mul c1 c2) (ψ v1 v2))
          rw [← K.mul_assoc, K.mul_comm c1 s, K.mul_assoc, W.mul_smul])
        y)
    x

-- --- Direct Sum ⨁_{i : I} V i ---

private inductive X37 (I : Type) (V : I → Type) where
  | zero : X37 I V
  | inj : (i : I) → V i → X37 I V
  | add : X37 I V → X37 I V → X37 I V
  | neg : X37 I V → X37 I V

private inductive SumRel {R : CommRingData} {I : Type} (V : I → RMod R) :
    X37 I (fun i => (V i).Val) → X37 I (fun i => (V i).Val) → Prop where
  | refl e : SumRel V e e
  | symm {e1 e2} : SumRel V e1 e2 → SumRel V e2 e1
  | trans {e1 e2 e3} : SumRel V e1 e2 → SumRel V e2 e3 → SumRel V e1 e3
  | add_congr {a1 a2 b1 b2} : SumRel V a1 a2 → SumRel V b1 b2 →
      SumRel V (.add a1 b1) (.add a2 b2)
  | neg_congr {a1 a2} : SumRel V a1 a2 → SumRel V (.neg a1) (.neg a2)
  | add_assoc a b c : SumRel V (.add (.add a b) c) (.add a (.add b c))
  | add_comm a b : SumRel V (.add a b) (.add b a)
  | zero_add a : SumRel V (.add .zero a) a
  | add_neg a : SumRel V (.add a (.neg a)) .zero
  | inj_add i x y : SumRel V (.inj i ((V i).add x y)) (.add (.inj i x) (.inj i y))

private def X10 {R : CommRingData} {I : Type} (V : I → RMod R) :
    Setoid (X37 I (fun i => (V i).Val)) where
  r := SumRel V
  iseqv := ⟨SumRel.refl, SumRel.symm, SumRel.trans⟩

private abbrev X20 {R : CommRingData} {I : Type} (V : I → RMod R) : Type :=
  Quotient (X10 V)

private def X23 {R : CommRingData} {I : Type} (V : I → RMod R) : X20 V :=
  Quotient.mk (X10 V) .zero

private def X12 {R : CommRingData} {I : Type} (V : I → RMod R) (i : I) (x : (V i).Val) :
    X20 V :=
  Quotient.mk (X10 V) (.inj i x)

private def X14 {R : CommRingData} {I : Type} (V : I → RMod R) :
    X20 V → X20 V → X20 V :=
  Quotient.lift₂ (fun a b => Quotient.mk (X10 V) (.add a b))
    (fun _ _ _ _ h1 h2 => Quotient.sound (SumRel.add_congr h1 h2))

private def X42 {R : CommRingData} {I : Type} (V : I → RMod R) :
    X20 V → X20 V :=
  Quotient.lift (fun a => Quotient.mk (X10 V) (.neg a))
    (fun _ _ h => Quotient.sound (SumRel.neg_congr h))

private def X43 {R : CommRingData} {I : Type} {V : I → RMod R} (W : RMod R)
    (φ : ∀ i, (V i).Val → W.Val) : X37 I (fun i => (V i).Val) → W.Val
  | .zero => W.zero
  | .inj i x => φ i x
  | .add a b => W.add (X43 W φ a) (X43 W φ b)
  | .neg a => W.neg (X43 W φ a)

private def X33 {R : CommRingData} {I : Type} (V : I → RMod R) (W : RMod R)
    (φ : ∀ i, (V i).Val → W.Val)
    (h_add : ∀ i x y, φ i ((V i).add x y) = W.add (φ i x) (φ i y)) :
    X20 V → W.Val :=
  Quotient.lift (X43 W φ) (by
    intro a b hab
    induction hab with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => dsimp only [X43]; rw [ih1, ih2]
    | neg_congr _ ih => dsimp only [X43]; rw [ih]
    | add_assoc _ _ _ => exact W.add_assoc _ _ _
    | add_comm _ _ => exact W.add_comm _ _
    | zero_add _ => exact W.zero_add _
    | add_neg _ => exact W.add_neg _
    | inj_add i x y => exact h_add i x y)

private lemma sumLift_add {R : CommRingData} {I : Type} (V : I → RMod R) (W : RMod R)
    (φ : ∀ i, (V i).Val → W.Val) (h_add : ∀ i x y, φ i ((V i).add x y) = W.add (φ i x) (φ i y))
    (x y : X20 V) :
    X33 V W φ h_add (X14 V x y) = W.add (X33 V W φ h_add x) (X33 V W φ h_add y) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b => rfl

private lemma sumLift_neg {R : CommRingData} {I : Type} (V : I → RMod R) (W : RMod R)
    (φ : ∀ i, (V i).Val → W.Val) (h_add : ∀ i x y, φ i ((V i).add x y) = W.add (φ i x) (φ i y))
    (x : X20 V) :
    X33 V W φ h_add (X42 V x) = W.neg (X33 V W φ h_add x) := by
  induction x using Quotient.ind with
  | _ a => rfl

private def X48 {R : CommRingData} {I : Type} (V : I → RMod R) (r : R.Carrier) :
    X37 I (fun i => (V i).Val) → X37 I (fun i => (V i).Val)
  | .zero => .zero
  | .inj i x => .inj i ((V i).smul r x)
  | .add a b => .add (X48 V r a) (X48 V r b)
  | .neg a => .neg (X48 V r a)

private def X35 {R : CommRingData} {I : Type} (V : I → RMod R) (r : R.Carrier) :
    X20 V → X20 V :=
  Quotient.lift (fun e => Quotient.mk (X10 V) (X48 V r e)) (by
    intro a b hab
    induction hab with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 =>
      exact Quotient.sound (SumRel.add_congr (Quotient.exact ih1) (Quotient.exact ih2))
    | neg_congr _ ih =>
      exact Quotient.sound (SumRel.neg_congr (Quotient.exact ih))
    | add_assoc _ _ _ => exact Quotient.sound (SumRel.add_assoc _ _ _)
    | add_comm _ _ => exact Quotient.sound (SumRel.add_comm _ _)
    | zero_add _ => exact Quotient.sound (SumRel.zero_add _)
    | add_neg _ => exact Quotient.sound (SumRel.add_neg _)
    | inj_add i x y =>
      dsimp only [X48]
      rw [(V i).smul_add]
      exact Quotient.sound (SumRel.inj_add i _ _))

private abbrev X18 {R : CommRingData} {I : Type} (V : I → RMod R) : RMod R where
  Val := X20 V
  zero := X23 V
  add := X14 V
  neg := X42 V
  smul := X35 V
  add_assoc x y z := by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        induction z using Quotient.ind with
        | _ c => exact Quotient.sound (SumRel.add_assoc a b c)
  add_comm x y := by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b => exact Quotient.sound (SumRel.add_comm a b)
  zero_add x := by
    induction x using Quotient.ind with
    | _ a => exact Quotient.sound (SumRel.zero_add a)
  add_neg x := by
    induction x using Quotient.ind with
    | _ a => exact Quotient.sound (SumRel.add_neg a)
  one_smul x := by
    induction x using Quotient.ind with
    | _ e =>
      induction e with
      | zero => rfl
      | inj i v => exact congrArg (X12 V i) ((V i).one_smul v)
      | add a b iha ihb =>
        exact Quotient.sound (SumRel.add_congr (Quotient.exact iha) (Quotient.exact ihb))
      | neg a iha =>
        exact Quotient.sound (SumRel.neg_congr (Quotient.exact iha))
  mul_smul r s x := by
    induction x using Quotient.ind with
    | _ e =>
      induction e with
      | zero => rfl
      | inj i v => exact congrArg (X12 V i) ((V i).mul_smul r s v)
      | add a b iha ihb =>
        exact Quotient.sound (SumRel.add_congr (Quotient.exact iha) (Quotient.exact ihb))
      | neg a iha =>
        exact Quotient.sound (SumRel.neg_congr (Quotient.exact iha))
  smul_add r x y := by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b => rfl
  add_smul r s x := by
    induction x using Quotient.ind with
    | _ e =>
      induction e with
      | zero => exact (Quotient.sound (SumRel.zero_add .zero)).symm
      | inj i v =>
        show X12 V i ((V i).smul (R.add r s) v) =
          X14 V (X12 V i ((V i).smul r v)) (X12 V i ((V i).smul s v))
        rw [(V i).add_smul]
        exact Quotient.sound (SumRel.inj_add i _ _)
      | add a b iha ihb =>
        have h : ∀ (u1 u2 v1 v2 : X20 V),
            X14 V (X14 V u1 v1) (X14 V u2 v2) =
              X14 V (X14 V u1 u2) (X14 V v1 v2) := by
          intro u1 u2 v1 v2
          induction u1 using Quotient.ind with
          | _ x1 =>
            induction u2 using Quotient.ind with
            | _ x2 =>
              induction v1 using Quotient.ind with
              | _ y1 =>
                induction v2 using Quotient.ind with
                | _ y2 =>
                  exact Quotient.sound
                    (SumRel.trans (SumRel.add_assoc _ _ _)
                      (SumRel.trans
                        (SumRel.add_congr (SumRel.refl _)
                          (SumRel.trans (SumRel.symm (SumRel.add_assoc _ _ _))
                            (SumRel.trans (SumRel.add_congr (SumRel.add_comm _ _) (SumRel.refl _))
                              (SumRel.add_assoc _ _ _))))
                        (SumRel.symm (SumRel.add_assoc _ _ _))))
        change X14 V (X35 V (R.add r s) (Quotient.mk _ a))
          (X35 V (R.add r s) (Quotient.mk _ b)) = _
        rw [iha, ihb]
        exact h _ _ _ _
      | neg a iha =>
        change X42 V (X35 V (R.add r s) (Quotient.mk _ a)) = _
        rw [iha]
        have hneg : ∀ (u v : X20 V),
            X42 V (X14 V u v) = X14 V (X42 V u) (X42 V v) := by
          intro u v
          induction u using Quotient.ind with
          | _ x =>
            induction v using Quotient.ind with
            | _ y =>
              have hsum : X14 V (X14 V (Quotient.mk (X10 V) x) (Quotient.mk (X10 V) y))
                  (X14 V (X42 V (Quotient.mk (X10 V) x)) (X42 V (Quotient.mk (X10 V) y))) =
                  X23 V :=
                Quotient.sound
                  (SumRel.trans (SumRel.add_assoc _ _ _)
                    (SumRel.trans
                      (SumRel.add_congr (SumRel.refl _)
                        (SumRel.trans (SumRel.symm (SumRel.add_assoc _ _ _))
                          (SumRel.trans (SumRel.add_congr (SumRel.add_comm _ _) (SumRel.refl _))
                            (SumRel.trans (SumRel.add_assoc _ _ _)
                              (SumRel.trans (SumRel.add_congr (SumRel.refl _) (SumRel.add_neg _))
                                (SumRel.trans (SumRel.add_comm _ _) (SumRel.zero_add _)))))))
                      (SumRel.add_neg _)))
              have h1 := congrArg (X14 V (X42 V (X14 V (Quotient.mk (X10 V) x) (Quotient.mk (X10 V) y)))) hsum
              have hcancel : ∀ (p q : X20 V), X14 V (X42 V p) (X14 V p q) = q := by
                intro p q
                induction p using Quotient.ind with
                | _ p' =>
                  induction q using Quotient.ind with
                  | _ q' =>
                    exact Quotient.sound
                      (SumRel.trans (SumRel.symm (SumRel.add_assoc _ _ _))
                        (SumRel.trans (SumRel.add_congr (SumRel.trans (SumRel.add_comm _ _) (SumRel.add_neg _)) (SumRel.refl _))
                          (SumRel.zero_add _)))
              have hr0 : ∀ (p : X20 V), X14 V p (X23 V) = p := by
                intro p
                induction p using Quotient.ind with
                | _ p' =>
                  exact Quotient.sound (SumRel.trans (SumRel.add_comm _ _) (SumRel.zero_add _))
              rw [hcancel, hr0] at h1
              exact h1.symm
        exact hneg _ _

private lemma sum_ind_add {R : CommRingData} {I : Type} {V : I → RMod R}
    {P : X20 V → Prop}
    (h0 : P (X23 V))
    (hinj : ∀ i x, P (X12 V i x))
    (hadd : ∀ a b, P a → P b → P (X14 V a b))
    (hneg : ∀ a, P a → P (X42 V a))
    (x : X20 V) : P x := by
  induction x using Quotient.ind with
  | _ e =>
    induction e with
    | zero => exact h0
    | inj i v => exact hinj i v
    | add a b iha ihb => exact hadd _ _ iha ihb
    | neg a iha => exact hneg _ iha

private lemma sum_eq_of_inj {R : CommRingData} {I : Type} (V : I → RMod R) (W : RMod R)
    (f g : X20 V → W.Val)
    (hf : ∀ x y, f (X14 V x y) = W.add (f x) (f y))
    (hg : ∀ x y, g (X14 V x y) = W.add (g x) (g y))
    (hinj : ∀ i x, f (X12 V i x) = g (X12 V i x))
    (x : X20 V) : f x = g x := by
  have hf0 : f (X23 V) = W.zero :=
    rmod_add_hom_zero (V := X18 V) (W := W) f hf
  have hg0 : g (X23 V) = W.zero :=
    rmod_add_hom_zero (V := X18 V) (W := W) g hg
  have hfneg : ∀ a, f (X42 V a) = W.neg (f a) :=
    rmod_add_hom_neg (V := X18 V) (W := W) f hf
  have hgneg : ∀ a, g (X42 V a) = W.neg (g a) :=
    rmod_add_hom_neg (V := X18 V) (W := W) g hg
  induction x using sum_ind_add with
  | h0 => rw [hf0, hg0]
  | hinj i v => exact hinj i v
  | hadd a b iha ihb => rw [hf, hg, iha, ihb]
  | hneg a iha => rw [hfneg, hgneg, iha]

private lemma sumLift_smul {R : CommRingData} {I : Type} (V : I → RMod R) (W : RMod R)
    (φ : ∀ i, (V i).Val → W.Val)
    (h_add : ∀ i x y, φ i ((V i).add x y) = W.add (φ i x) (φ i y))
    (h_smul : ∀ i r x, φ i ((V i).smul r x) = W.smul r (φ i x))
    (r : R.Carrier) (x : X20 V) :
    X33 V W φ h_add (X35 V r x) = W.smul r (X33 V W φ h_add x) := by
  apply sum_eq_of_inj V W
    (fun u => X33 V W φ h_add (X35 V r u))
    (fun u => W.smul r (X33 V W φ h_add u))
    (fun a b => by
      have : X35 V r (X14 V a b) = X14 V (X35 V r a) (X35 V r b) :=
        (X18 V).smul_add r a b
      rw [this, sumLift_add])
    (fun a b => by rw [sumLift_add, W.smul_add])
    (fun i v => h_smul i r v)
    x

-- ============================================================================

private lemma dg_neg_add {R : CommRingData} {A : DgCat R} (M : DgMod A) {X : A.Obj} {n : Int}
    (x : M.Val X n) : M.add (M.neg x) x = M.zero X n :=
  rmod_neg_add (X0 M X n) x

private lemma dg_neg_neg {R : CommRingData} {A : DgCat R} (M : DgMod A) {X : A.Obj} {n : Int}
    (x : M.Val X n) : M.neg (M.neg x) = x :=
  rmod_neg_neg (X0 M X n) x

private lemma dg_neg_add_dist {R : CommRingData} {A : DgCat R} (M : DgMod A) {X : A.Obj} {n : Int}
    (x y : M.Val X n) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) :=
  rmod_neg_add_dist (X0 M X n) x y

private lemma dg_add_swap {R : CommRingData} {A : DgCat R} (M : DgMod A) {X : A.Obj} {n : Int}
    (a b c d : M.Val X n) : M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) :=
  rmod_add_swap (X0 M X n) a b c d

private lemma dg_ndrec_neg {R : CommRingData} {A : DgCat R} (M : DgMod A) {X : A.Obj} {m n : Int}
    (h : m = n) (x : M.Val X m) : (h ▸ M.neg x : M.Val X n) = M.neg (h ▸ x) := by
  cases h; rfl

private lemma dg_ndrec_add {R : CommRingData} {A : DgCat R} (M : DgMod A) {X : A.Obj} {m n : Int}
    (h : m = n) (x y : M.Val X m) :
    (h ▸ M.add x y : M.Val X n) = M.add (h ▸ x) (h ▸ y) := by
  cases h; rfl

private lemma dg_ndrec_fn {R : CommRingData} {A : DgCat R} {M N : DgMod A} (f : DgModHom M N)
    {X : A.Obj} {m n : Int} (h : m = n) (x : M.Val X m) :
    (h ▸ f.fn x : N.Val X n) = f.fn (h ▸ x) := by
  cases h; rfl

private lemma dg_ndrec_smul {R : CommRingData} {A : DgCat R} (M : DgMod A) {X : A.Obj} {m n : Int}
    (h : m = n) (r : R.Carrier) (x : M.Val X m) :
    (h ▸ M.smul r x : M.Val X n) = M.smul r (h ▸ x) := by
  cases h; rfl

-- Part 3: Concrete Homotopy Category K(A) with Arbitrary Coproducts
-- ============================================================================

private def dgHomId {R : CommRingData} {A : DgCat R} (M : DgMod A) : DgModHom M M where
  fn x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_d _ := rfl
  map_act _ _ := rfl

private def X25 {R : CommRingData} {A : DgCat R} {L M N : DgMod A}
    (g : DgModHom M N) (f : DgModHom L M) : DgModHom L N where
  fn x := g.fn (f.fn x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]
  map_d x := by rw [f.map_d, g.map_d]
  map_act x a := by rw [f.map_act, g.map_act]

private def dgHomZero {R : CommRingData} {A : DgCat R} (M N : DgMod A) : DgModHom M N where
  fn {X n} _ := N.zero X n
  map_add _ _ := (N.zero_add _).symm
  map_smul r _ := (rmod_smul_zero (X0 N _ _) r).symm
  map_d _ := (rmod_add_hom_zero (V := X0 N _ _) (W := X0 N _ _) N.d N.d_add).symm
  map_act _ a := (rmod_add_hom_zero (V := X0 N _ _) (W := X0 N _ _)
    (fun y => N.act y a) (fun y z => N.act_add_left y z a)).symm

private def X46 {R : CommRingData} {A : DgCat R} {M N : DgMod A}
    (f g : DgModHom M N) : DgModHom M N where
  fn x := N.add (f.fn x) (g.fn x)
  map_add x y := by
    rw [f.map_add, g.map_add, N.add_assoc, ← N.add_assoc (f.fn y) (g.fn x),
      N.add_comm (f.fn y) (g.fn x), N.add_assoc (g.fn x), ← N.add_assoc]
  map_smul r x := by rw [f.map_smul, g.map_smul, N.smul_add]
  map_d x := by rw [f.map_d, g.map_d, N.d_add]
  map_act x a := by rw [f.map_act, g.map_act, N.act_add_left]

private def dgHomNeg {R : CommRingData} {A : DgCat R} {M N : DgMod A}
    (f : DgModHom M N) : DgModHom M N where
  fn x := N.neg (f.fn x)
  map_add x y := by
    rw [f.map_add]
    exact rmod_neg_add_dist (X0 N _ _) (f.fn x) (f.fn y)
  map_smul r x := by
    rw [f.map_smul]
    exact (rmod_smul_neg (X0 N _ _) r (f.fn x)).symm
  map_d x := by
    rw [f.map_d]
    exact (rmod_add_hom_neg (V := X0 N _ _) (W := X0 N _ _) N.d N.d_add (f.fn x)).symm
  map_act x a := by
    rw [f.map_act]
    exact (rmod_add_hom_neg (V := X0 N _ _) (W := X0 N _ _)
      (fun y => N.act y a) (fun y z => N.act_add_left y z a) (f.fn x)).symm

private lemma dgHomotopy_refl {R : CommRingData} {A : DgCat R} {M N : DgMod A}
    (f : DgModHom M N) : DgHomotopy f f := by
  refine ⟨fun {X n} _ => N.zero X (n - 1), ?_, ?_, ?_, ?_⟩
  · intro X n _ _; exact (N.zero_add _).symm
  · intro X n r _; exact (rmod_smul_zero (X0 N X (n - 1)) r).symm
  · intro X Y p q _ a
    have h0 : N.act (N.zero Y (p - 1)) a = N.zero X ((p - 1) + q) :=
      rmod_add_hom_zero (V := X0 N Y (p - 1)) (W := X0 N X ((p - 1) + q))
        (fun y => N.act y a) (fun y z => N.act_add_left y z a)
    rw [h0]
    exact ndrec_const (fun m => N.zero X m) _
  · intro X n x
    rw [N.add_neg]
    have hd0 : N.d (N.zero X (n - 1)) = N.zero X ((n - 1) + 1) :=
      rmod_add_hom_zero (V := X0 N X (n - 1)) (W := X0 N X ((n - 1) + 1)) N.d N.d_add
    rw [hd0]
    have hz1 : Eq.ndrec (N.zero X ((n - 1) + 1)) (Int.sub_add_cancel n 1) = N.zero X n :=
      ndrec_const (fun m => N.zero X m) (Int.sub_add_cancel n 1)
    have hz2 : Eq.ndrec (N.zero X ((n + 1) - 1)) (Int.add_sub_cancel n 1) = N.zero X n :=
      ndrec_const (fun m => N.zero X m) (Int.add_sub_cancel n 1)
    rw [hz1, hz2, N.zero_add]

private lemma dgHomotopy_symm {R : CommRingData} {A : DgCat R} {M N : DgMod A}
    {f g : DgModHom M N} (h : DgHomotopy f g) : DgHomotopy g f := by
  rcases h with ⟨s, hs_add, hs_smul, hs_act, hs_eq⟩
  refine ⟨fun x => N.neg (s x), ?_, ?_, ?_, ?_⟩
  · intro X n x y
    dsimp only
    rw [hs_add]
    exact dg_neg_add_dist N (s x) (s y)
  · intro X n r x
    dsimp only
    rw [hs_smul]
    exact (rmod_smul_neg (X0 N X (n - 1)) r (s x)).symm
  · intro X Y p q x a
    dsimp only
    dsimp only [Eq.ndrec] at hs_act
    rw [dg_ndrec_neg N, hs_act]
    exact (rmod_add_hom_neg (V := X0 N Y (p - 1)) (W := X0 N X ((p - 1) + q))
      (fun y => N.act y a) (fun y z => N.act_add_left y z a) (s x)).symm
  · intro X n x
    dsimp only
    have h1 := congrArg N.neg (hs_eq x)
    dsimp only [Eq.ndrec] at h1
    rw [dg_neg_add_dist N, dg_neg_neg N, N.add_comm] at h1
    rw [dg_neg_add_dist N] at h1
    rw [h1]
    have hdneg : N.d (N.neg (s x)) = N.neg (N.d (s x)) :=
      rmod_add_hom_neg (V := X0 N X (n - 1)) (W := X0 N X ((n - 1) + 1)) N.d N.d_add (s x)
    rw [hdneg, dg_ndrec_neg N (Int.sub_add_cancel n 1) (N.d (s x)),
      dg_ndrec_neg N (Int.add_sub_cancel n 1) (s (M.d x))]

private lemma dgHomotopy_trans {R : CommRingData} {A : DgCat R} {M N : DgMod A}
    {f g h : DgModHom M N} (h1 : DgHomotopy f g) (h2 : DgHomotopy g h) : DgHomotopy f h := by
  rcases h1 with ⟨s1, hs1_add, hs1_smul, hs1_act, hs1_eq⟩
  rcases h2 with ⟨s2, hs2_add, hs2_smul, hs2_act, hs2_eq⟩
  refine ⟨fun x => N.add (s1 x) (s2 x), ?_, ?_, ?_, ?_⟩
  · intro X n x y
    dsimp only
    rw [hs1_add, hs2_add, N.add_assoc, ← N.add_assoc (s1 y) (s2 x),
      N.add_comm (s1 y) (s2 x), N.add_assoc (s2 x), ← N.add_assoc]
  · intro X n r x
    dsimp only
    rw [hs1_smul, hs2_smul, N.smul_add]
  · intro X Y p q x a
    dsimp only
    dsimp only [Eq.ndrec] at hs1_act hs2_act
    rw [dg_ndrec_add N, hs1_act, hs2_act, N.act_add_left]
  · intro X n x
    dsimp only
    have hsum : N.add (f.fn x) (N.neg (h.fn x)) =
        N.add (N.add (f.fn x) (N.neg (g.fn x))) (N.add (g.fn x) (N.neg (h.fn x))) := by
      rw [N.add_assoc, ← N.add_assoc (N.neg (g.fn x)) (g.fn x), dg_neg_add N,
        N.zero_add]
    rw [hsum, hs1_eq x, hs2_eq x, N.d_add]
    rw [dg_ndrec_add N (Int.sub_add_cancel n 1) (N.d (s1 x)) (N.d (s2 x)),
      dg_ndrec_add N (Int.add_sub_cancel n 1) (s1 (M.d x)) (s2 (M.d x))]
    rw [N.add_assoc, ← N.add_assoc (Eq.ndrec (s1 (M.d x)) _),
      N.add_comm (Eq.ndrec (s1 (M.d x)) _) (Eq.ndrec (N.d (s2 x)) _),
      N.add_assoc (Eq.ndrec (N.d (s2 x)) _), ← N.add_assoc]

private def X11 {R : CommRingData} {A : DgCat R} (M N : DgMod A) :
    Setoid (DgModHom M N) where
  r := DgHomotopy
  iseqv := ⟨dgHomotopy_refl, dgHomotopy_symm, dgHomotopy_trans⟩

private lemma dgHomotopy_comp_left {R : CommRingData} {A : DgCat R} {L M N : DgMod A}
    (g : DgModHom M N) {f1 f2 : DgModHom L M} (h : DgHomotopy f1 f2) :
    DgHomotopy (X25 g f1) (X25 g f2) := by
  rcases h with ⟨s, hs_add, hs_smul, hs_act, hs_eq⟩
  refine ⟨fun x => g.fn (s x), ?_, ?_, ?_, ?_⟩
  · intro X n x y; dsimp only; rw [hs_add, g.map_add]
  · intro X n r x; dsimp only; rw [hs_smul, g.map_smul]
  · intro X Y p q x a
    dsimp only
    dsimp only [Eq.ndrec] at hs_act
    rw [dg_ndrec_fn g, hs_act, g.map_act]
  · intro X n x
    dsimp only [X25]
    have h1 := congrArg g.fn (hs_eq x)
    rw [g.map_add, rmod_add_hom_neg (V := X0 M X n) (W := X0 N X n) g.fn g.map_add,
      g.map_add] at h1
    dsimp only [X0] at h1
    rw [h1, ← dg_ndrec_fn g (Int.sub_add_cancel n 1) (M.d (s x)), g.map_d,
      ← dg_ndrec_fn g (Int.add_sub_cancel n 1) (s (L.d x))]

private lemma dgHomotopy_comp_right {R : CommRingData} {A : DgCat R} {L M N : DgMod A}
    {g1 g2 : DgModHom M N} (h : DgHomotopy g1 g2) (f : DgModHom L M) :
    DgHomotopy (X25 g1 f) (X25 g2 f) := by
  rcases h with ⟨s, hs_add, hs_smul, hs_act, hs_eq⟩
  refine ⟨fun x => s (f.fn x), ?_, ?_, ?_, ?_⟩
  · intro X n x y; dsimp only; rw [f.map_add, hs_add]
  · intro X n r x; dsimp only; rw [f.map_smul, hs_smul]
  · intro X Y p q x a; dsimp only; rw [f.map_act]; exact hs_act (f.fn x) a
  · intro X n x
    dsimp only [X25]
    rw [hs_eq (f.fn x), f.map_d]

private lemma dgHomotopy_add {R : CommRingData} {A : DgCat R} {M N : DgMod A}
    {f1 f2 g1 g2 : DgModHom M N} (hf : DgHomotopy f1 f2) (hg : DgHomotopy g1 g2) :
    DgHomotopy (X46 f1 g1) (X46 f2 g2) := by
  rcases hf with ⟨s1, hs1_add, hs1_smul, hs1_act, hs1_eq⟩
  rcases hg with ⟨s2, hs2_add, hs2_smul, hs2_act, hs2_eq⟩
  refine ⟨fun x => N.add (s1 x) (s2 x), ?_, ?_, ?_, ?_⟩
  · intro X n x y
    dsimp only
    rw [hs1_add, hs2_add, N.add_assoc, ← N.add_assoc (s1 y) (s2 x),
      N.add_comm (s1 y) (s2 x), N.add_assoc (s2 x), ← N.add_assoc]
  · intro X n r x; dsimp only; rw [hs1_smul, hs2_smul, N.smul_add]
  · intro X Y p q x a
    dsimp only
    dsimp only [Eq.ndrec] at hs1_act hs2_act
    rw [dg_ndrec_add N, hs1_act, hs2_act, N.act_add_left]
  · intro X n x
    dsimp only [X46]
    dsimp only [Eq.ndrec] at hs1_eq hs2_eq
    rw [dg_neg_add_dist N, N.add_assoc, ← N.add_assoc (g1.fn x) (N.neg (f2.fn x)),
      N.add_comm (g1.fn x) (N.neg (f2.fn x)), N.add_assoc (N.neg (f2.fn x)), ← N.add_assoc,
      hs1_eq x, hs2_eq x, N.d_add, dg_ndrec_add N (Int.sub_add_cancel n 1) (N.d (s1 x)) (N.d (s2 x)),
      dg_ndrec_add N (Int.add_sub_cancel n 1) (s1 (M.d x)) (s2 (M.d x)),
      N.add_assoc, ← N.add_assoc (Eq.ndrec (s1 (M.d x)) _),
      N.add_comm (Eq.ndrec (s1 (M.d x)) _) (Eq.ndrec (N.d (s2 x)) _),
      N.add_assoc (Eq.ndrec (N.d (s2 x)) _), ← N.add_assoc]

private lemma dgHomotopy_neg {R : CommRingData} {A : DgCat R} {M N : DgMod A}
    {f1 f2 : DgModHom M N} (hf : DgHomotopy f1 f2) :
    DgHomotopy (dgHomNeg f1) (dgHomNeg f2) := by
  rcases hf with ⟨s, hs_add, hs_smul, hs_act, hs_eq⟩
  refine ⟨fun x => N.neg (s x), ?_, ?_, ?_, ?_⟩
  · intro X n x y; dsimp only; rw [hs_add]; exact dg_neg_add_dist N _ _
  · intro X n r x; dsimp only; rw [hs_smul]; exact (rmod_smul_neg (X0 N X (n - 1)) r _).symm
  · intro X Y p q x a
    dsimp only
    dsimp only [Eq.ndrec] at hs_act
    rw [dg_ndrec_neg N, hs_act]
    exact (rmod_add_hom_neg (V := X0 N Y (p - 1)) (W := X0 N X ((p - 1) + q))
      (fun y => N.act y a) (fun y z => N.act_add_left y z a) (s x)).symm
  · intro X n x
    dsimp only [dgHomNeg]
    have h1 := congrArg N.neg (hs_eq x)
    dsimp only [Eq.ndrec] at h1
    rw [dg_neg_add_dist N, dg_neg_add_dist N] at h1
    rw [h1]
    have hdneg : N.d (N.neg (s x)) = N.neg (N.d (s x)) :=
      rmod_add_hom_neg (V := X0 N X (n - 1)) (W := X0 N X ((n - 1) + 1)) N.d N.d_add (s x)
    rw [hdneg, dg_ndrec_neg N (Int.sub_add_cancel n 1) (N.d (s x)),
      dg_ndrec_neg N (Int.add_sub_cancel n 1) (s (M.d x))]

-- --- Coproducts of DG-modules ---

private def X31 {R : CommRingData} {A : DgCat R} {I : Type} (N : I → DgMod A)
    {X : A.Obj} {n : Int} :
    X20 (fun i => X0 (N i) X n) → X20 (fun i => X0 (N i) X (n + 1)) :=
  X33 (fun i => X0 (N i) X n) (X18 (fun i => X0 (N i) X (n + 1)))
    (fun i x => X12 (fun j => X0 (N j) X (n + 1)) i ((N i).d x))
    (fun i x y => by
      dsimp only [X0]
      rw [(N i).d_add]
      exact Quotient.sound (SumRel.inj_add i _ _))

private def X21 {R : CommRingData} {A : DgCat R} {I : Type} (N : I → DgMod A)
    {X Y : A.Obj} {p q : Int}
    (x : X20 (fun i => X0 (N i) Y p)) (a : A.Hom X Y q) :
    X20 (fun i => X0 (N i) X (p + q)) :=
  X33 (fun i => X0 (N i) Y p) (X18 (fun i => X0 (N i) X (p + q)))
    (fun i v => X12 (fun j => X0 (N j) X (p + q)) i ((N i).act v a))
    (fun i u v => by
      dsimp only [X0]
      rw [(N i).act_add_left]
      exact Quotient.sound (SumRel.inj_add i _ _))
    x


private lemma dgCoprodD_add {R : CommRingData} {A : DgCat R} {I : Type} (N : I → DgMod A)
    {X : A.Obj} {n : Int} (a b : X20 (fun i => X0 (N i) X n)) :
    X31 N (X14 _ a b) = X14 _ (X31 N a) (X31 N b) :=
  sumLift_add _ _ _ _ a b

private lemma dgCoprodAct_add_left {R : CommRingData} {A : DgCat R} {I : Type} (N : I → DgMod A)
    {X Y : A.Obj} {p q : Int} (a b : X20 (fun i => X0 (N i) Y p)) (f : A.Hom X Y q) :
    X21 N (X14 _ a b) f = X14 _ (X21 N a f) (X21 N b f) :=
  sumLift_add _ _ _ _ a b

private lemma sumInj_zero {R : CommRingData} {I : Type} (V : I → RMod R) (i : I) :
    X12 V i (V i).zero = X23 V :=
  rmod_add_hom_zero (V := V i) (W := X18 V) (X12 V i)
    (fun a b => Quotient.sound (SumRel.inj_add i a b))


private lemma sumInj_ndrec {R : CommRingData} {A : DgCat R} {I : Type} (N : I → DgMod A)
    {X : A.Obj} (i : I) {m n : Int} (h : m = n) (v : (N i).Val X m) :
    (h ▸ X12 (fun j => X0 (N j) X m) i v : X20 (fun j => X0 (N j) X n)) =
      X12 (fun j => X0 (N j) X n) i (h ▸ v) := by
  cases h; rfl

private lemma sumSmul_add {R : CommRingData} {I : Type} (V : I → RMod R) (r : R.Carrier)
    (a b : X20 V) : X35 V r (X14 V a b) = X14 V (X35 V r a) (X35 V r b) :=
  (X18 V).smul_add r a b

private lemma sumAdd_ndrec {R : CommRingData} {A : DgCat R} {I : Type} (N : I → DgMod A)
    {X : A.Obj} {m n : Int} (h : m = n)
    (u v : X20 (fun j => X0 (N j) X m)) :
    (h ▸ X14 (fun j => X0 (N j) X m) u v : X20 (fun j => X0 (N j) X n)) =
      X14 (fun j => X0 (N j) X n) (h ▸ u) (h ▸ v) := by
  cases h; rfl

private def X41 {R : CommRingData} {A : DgCat R} {I : Type} (N : I → DgMod A) : DgMod A where
  Val X n := X20 (fun i => X0 (N i) X n)
  zero X n := X23 (fun i => X0 (N i) X n)
  add := X14 _
  neg := X42 _
  smul := X35 _
  add_assoc := (X18 _).add_assoc
  add_comm := (X18 _).add_comm
  zero_add := (X18 _).zero_add
  add_neg := (X18 _).add_neg
  one_smul := (X18 _).one_smul
  mul_smul := (X18 _).mul_smul
  smul_add := (X18 _).smul_add
  add_smul := (X18 _).add_smul
  d := X31 N
  d_add x y := sumLift_add _ _ _ _ x y
  d_smul r x := sumLift_smul _ _ _ _ (fun i r v => by
    dsimp only [X0]; rw [(N i).d_smul]; rfl) r x
  d_d x := by
    apply sum_eq_of_inj (fun i => X0 (N i) _ _) (X18 (fun i => X0 (N i) _ _))
      (fun u => X31 N (X31 N u))
      (fun _ => X23 _)
      (fun a b => by rw [dgCoprodD_add, dgCoprodD_add])
      (fun _ _ => (Quotient.sound (SumRel.zero_add .zero)).symm)
      (fun i v => by
        show X12 (fun j => X0 (N j) _ _) i ((N i).d ((N i).d v)) = X23 _
        rw [(N i).d_d]; exact sumInj_zero _ i)
      x
  act := X21 N
  act_id := fun {X n} x => by
    apply sum_eq_of_inj (fun i => X0 (N i) X n) (X18 (fun i => X0 (N i) X n))
      (fun u => (Int.add_zero n ▸ X21 N u (A.id X) : X20 (fun i => X0 (N i) X n)))
      (fun u => u)
      (fun a b => by rw [dgCoprodAct_add_left, sumAdd_ndrec N (Int.add_zero n)])
      (fun _ _ => rfl)
      (fun i v => by
        show (Int.add_zero n ▸ X12 (fun j => X0 (N j) X (n + 0)) i ((N i).act v (A.id X)) :
            X20 (fun j => X0 (N j) X n)) = X12 (fun j => X0 (N j) X n) i v
        rw [sumInj_ndrec N i (Int.add_zero n)]
        exact congrArg (X12 _ i) ((N i).act_id v))
      x
  act_comp := fun {W X Y p q r} x g f => by
    apply sum_eq_of_inj (fun i => X0 (N i) Y p) (X18 (fun i => X0 (N i) W (p + (q + r))))
      (fun u => (Int.add_assoc p q r ▸ X21 N (X21 N u g) f : X20 (fun i => X0 (N i) W (p + (q + r)))))
      (fun u => X21 N u (A.comp g f))
      (fun a b => by rw [dgCoprodAct_add_left, dgCoprodAct_add_left, sumAdd_ndrec N (Int.add_assoc p q r)])
      (fun a b => dgCoprodAct_add_left N a b _)
      (fun i v => by
        show (Int.add_assoc p q r ▸ X12 (fun j => X0 (N j) W ((p + q) + r)) i ((N i).act ((N i).act v g) f) :
            X20 (fun j => X0 (N j) W (p + (q + r)))) =
          X12 (fun j => X0 (N j) W (p + (q + r))) i ((N i).act v (A.comp g f))
        rw [sumInj_ndrec N i (Int.add_assoc p q r)]
        exact congrArg (X12 _ i) ((N i).act_comp v g f))
      x
  act_add_left x y f := sumLift_add _ _ _ _ x y
  act_add_right := fun {X Y p q} x f g => by
    apply sum_eq_of_inj (fun i => X0 (N i) Y p) (X18 (fun i => X0 (N i) X (p + q)))
      (fun u => X21 N u (A.add f g))
      (fun u => X14 (fun i => X0 (N i) X (p + q)) (X21 N u f) (X21 N u g))
      (fun a b => sumLift_add _ _ _ _ a b)
      (fun a b => by
        rw [dgCoprodAct_add_left, dgCoprodAct_add_left]
        exact rmod_add_swap (X18 (fun i => X0 (N i) X (p + q))) _ _ _ _)
      (fun i v => by
        show X12 (fun j => X0 (N j) X (p + q)) i ((N i).act v (A.add f g)) =
          X14 (fun j => X0 (N j) X (p + q))
            (X12 (fun j => X0 (N j) X (p + q)) i ((N i).act v f))
            (X12 (fun j => X0 (N j) X (p + q)) i ((N i).act v g))
        rw [(N i).act_add_right]
        exact Quotient.sound (SumRel.inj_add (V := fun j => X0 (N j) X (p + q)) i _ _))
      x
  act_smul_left r x f := sumLift_smul _ _ _ _ (fun i r v => by
    dsimp only [X0]; rw [(N i).act_smul_left]; rfl) r x
  act_smul_right := fun {X Y p q} r x f => by
    apply sum_eq_of_inj (fun i => X0 (N i) Y p) (X18 (fun i => X0 (N i) X (p + q)))
      (fun u => X21 N u (A.smul r f))
      (fun u => X35 (fun i => X0 (N i) X (p + q)) r (X21 N u f))
      (fun a b => sumLift_add _ _ _ _ a b)
      (fun a b => by rw [dgCoprodAct_add_left]; exact (X18 (fun i => X0 (N i) X (p + q))).smul_add r _ _)
      (fun i v => by
        show X12 (fun j => X0 (N j) X (p + q)) i ((N i).act v (A.smul r f)) =
          X35 (fun j => X0 (N j) X (p + q)) r (X12 (fun j => X0 (N j) X (p + q)) i ((N i).act v f))
        rw [(N i).act_smul_right]; rfl)
      x
  d_act := fun {X Y p q} x f => by
    apply sum_eq_of_inj (fun i => X0 (N i) Y p) (X18 (fun i => X0 (N i) X (p + q + 1)))
      (fun u => X31 N (X21 N u f))
      (fun u => X14 (fun i => X0 (N i) X (p + q + 1))
        (Int.add_right_comm p 1 q ▸ X21 N (X31 N u) f : X20 (fun i => X0 (N i) X (p + q + 1)))
        (X35 (fun i => X0 (N i) X (p + q + 1)) (ringSign R p)
          ((Int.add_assoc p q 1).symm ▸ X21 N u (A.d f) : X20 (fun i => X0 (N i) X (p + q + 1)))))
      (fun a b => by rw [dgCoprodAct_add_left, dgCoprodD_add])
      (fun a b => by
        rw [dgCoprodD_add, dgCoprodAct_add_left, dgCoprodAct_add_left,
          sumAdd_ndrec N (Int.add_right_comm p 1 q), sumAdd_ndrec N (Int.add_assoc p q 1).symm,
          sumSmul_add]
        exact rmod_add_swap (X18 (fun i => X0 (N i) X (p + q + 1))) _ _ _ _)
      (fun i v => by
        show X12 (fun j => X0 (N j) X (p + q + 1)) i ((N i).d ((N i).act v f)) =
          X14 (fun j => X0 (N j) X (p + q + 1))
            (Int.add_right_comm p 1 q ▸ X12 (fun j => X0 (N j) X (p + 1 + q)) i ((N i).act ((N i).d v) f) :
              X20 (fun j => X0 (N j) X (p + q + 1)))
            (X35 (fun j => X0 (N j) X (p + q + 1)) (ringSign R p)
              ((Int.add_assoc p q 1).symm ▸ X12 (fun j => X0 (N j) X (p + (q + 1))) i ((N i).act v (A.d f)) :
                X20 (fun j => X0 (N j) X (p + q + 1))))
        rw [(N i).d_act, sumInj_ndrec N i (Int.add_right_comm p 1 q), sumInj_ndrec N i (Int.add_assoc p q 1).symm]
        exact Quotient.sound (SumRel.inj_add (V := fun j => X0 (N j) X (p + q + 1)) i _ _))
      x

private def dgInj {R : CommRingData} {A : DgCat R} {I : Type} (N : I → DgMod A) (i : I) :
    DgModHom (N i) (X41 N) where
  fn x := X12 (fun j => X0 (N j) _ _) i x
  map_add {X n} x y := Quotient.sound (SumRel.inj_add (V := fun j => X0 (N j) X n) i x y)
  map_smul _ _ := rfl
  map_d _ := rfl
  map_act _ _ := rfl

private def X47 {R : CommRingData} {A : DgCat R} {I : Type} (N : I → DgMod A) (Z : DgMod A)
    (φ : ∀ i, DgModHom (N i) Z) : DgModHom (X41 N) Z where
  fn {X n} x := X33 (fun i => X0 (N i) X n) (X0 Z X n)
    (fun i v => (φ i).fn v) (fun i u v => (φ i).map_add u v) x
  map_add x y := sumLift_add _ _ _ _ x y
  map_smul r x := sumLift_smul _ _ _ _ (fun i r v => (φ i).map_smul r v) r x
  map_d {X n} x := by
    apply sum_eq_of_inj (fun i => X0 (N i) X n) (X0 Z X (n + 1))
      (fun u => X33 _ (X0 Z X (n + 1)) (fun i v => (φ i).fn v)
        (fun i a b => (φ i).map_add a b) (X31 N u))
      (fun u => Z.d (X33 _ (X0 Z X n) (fun i v => (φ i).fn v)
        (fun i a b => (φ i).map_add a b) u))
      (fun a b => by rw [dgCoprodD_add, sumLift_add])
      (fun a b => by rw [sumLift_add, Z.d_add])
      (fun i v => by exact (φ i).map_d v)
      x
  map_act {X Y p q} x a := by
    apply sum_eq_of_inj (fun i => X0 (N i) Y p) (X0 Z X (p + q))
      (fun u => X33 _ (X0 Z X (p + q)) (fun i v => (φ i).fn v)
        (fun i u1 u2 => (φ i).map_add u1 u2) (X21 N u a))
      (fun u => Z.act (X33 _ (X0 Z Y p) (fun i v => (φ i).fn v)
        (fun i u1 u2 => (φ i).map_add u1 u2) u) a)
      (fun u1 u2 => by rw [dgCoprodAct_add_left, sumLift_add])
      (fun u1 u2 => by rw [sumLift_add, Z.act_add_left])
      (fun i v => by exact (φ i).map_act v a)
      x

private lemma dgDesc_homotopy_congr {R : CommRingData} {A : DgCat R} {I : Type}
    (N : I → DgMod A) (Z : DgMod A) {φ ψ : ∀ i, DgModHom (N i) Z}
    (h : ∀ i, DgHomotopy (φ i) (ψ i)) :
    DgHomotopy (X47 N Z φ) (X47 N Z ψ) := by
  unfold DgHomotopy at h
  let s_fam : (i : I) → {X : A.Obj} → {n : Int} → (N i).Val X n → Z.Val X (n - 1) :=
    fun i {X n} x => Classical.choose (h i) x
  have hs_spec : ∀ i,
      (∀ {X n} (x y : (N i).Val X n), s_fam i ((N i).add x y) = Z.add (s_fam i x) (s_fam i y)) ∧
      (∀ {X n} (r : R.Carrier) (x : (N i).Val X n), s_fam i ((N i).smul r x) = Z.smul r (s_fam i x)) ∧
      (∀ {X Y p q} (x : (N i).Val Y p) (a : A.Hom X Y q),
        Eq.ndrec (s_fam i ((N i).act x a)) (show p + q - 1 = (p - 1) + q by omega) = Z.act (s_fam i x) a) ∧
      (∀ {X n} (x : (N i).Val X n),
        Z.add ((φ i).fn x) (Z.neg ((ψ i).fn x)) =
          Z.add (Eq.ndrec (Z.d (s_fam i x)) (Int.sub_add_cancel n 1))
                (Eq.ndrec (s_fam i ((N i).d x)) (Int.add_sub_cancel n 1))) :=
    fun i => Classical.choose_spec (h i)
  let S : ∀ {X n}, X20 (fun i => X0 (N i) X n) → Z.Val X (n - 1) :=
    fun {X n} x => X33 (fun i => X0 (N i) X n) (X0 Z X (n - 1))
      (fun i v => s_fam i v) (fun i a b => (hs_spec i).1 a b) x
  have hS_add : ∀ {X n} (u1 u2 : X20 (fun i => X0 (N i) X n)),
      S (X14 _ u1 u2) = Z.add (S u1) (S u2) := fun u1 u2 => sumLift_add _ _ _ _ u1 u2
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro X n x y; exact hS_add x y
  · intro X n r x; exact sumLift_smul _ _ _ _ (fun i r v => (hs_spec i).2.1 r v) r x
  · intro X Y p q x a
    apply sum_eq_of_inj (fun i => X0 (N i) Y p) (X0 Z X ((p - 1) + q))
      (fun u => ((show p + q - 1 = (p - 1) + q by omega) ▸ S (X21 N u a) : Z.Val X ((p - 1) + q)))
      (fun u => Z.act (S u) a)
      (fun u1 u2 => by
        rw [dgCoprodAct_add_left, hS_add, dg_ndrec_add Z])
      (fun u1 u2 => by rw [hS_add, Z.act_add_left])
      (fun i v => (hs_spec i).2.2.1 v a)
      x
  · intro X n x
    apply sum_eq_of_inj (fun i => X0 (N i) X n) (X0 Z X n)
      (fun u => Z.add ((X47 N Z φ).fn u) (Z.neg ((X47 N Z ψ).fn u)))
      (fun u => Z.add (Int.sub_add_cancel n 1 ▸ Z.d (S u) : Z.Val X n)
                      (Int.add_sub_cancel n 1 ▸ S (X31 N u) : Z.Val X n))
      (fun u1 u2 => by
        dsimp only [X47]
        rw [sumLift_add, sumLift_add]
        dsimp only [X0]
        rw [dg_neg_add_dist Z]
        exact rmod_add_swap (X0 Z X n) _ _ _ _)
      (fun u1 u2 => by
        rw [hS_add, Z.d_add, dgCoprodD_add, hS_add,
          dg_ndrec_add Z (Int.sub_add_cancel n 1),
          dg_ndrec_add Z (Int.add_sub_cancel n 1)]
        exact rmod_add_swap (X0 Z X n) _ _ _ _)
      (fun i v => (hs_spec i).2.2.2 v)
      x

private lemma dgHom_eq_of_fn {R : CommRingData} {A : DgCat R} {M N : DgMod A}
    {f g : DgModHom M N} (h : ∀ {X n} (x : M.Val X n), f.fn x = g.fn x) : f = g := by
  cases f; cases g
  congr
  funext X n x
  exact h x

private lemma dgHom_desc_uniq {R : CommRingData} {A : DgCat R} {I : Type}
    (N : I → DgMod A) (Z : DgMod A) (f : DgModHom (X41 N) Z) :
    f = X47 N Z (fun i => X25 f (dgInj N i)) := by
  apply dgHom_eq_of_fn
  intro X n x
  apply sum_eq_of_inj (fun i => X0 (N i) X n) (X0 Z X n)
    (fun u => f.fn u)
    (fun u => (X47 N Z (fun i => X25 f (dgInj N i))).fn u)
    (fun u1 u2 => f.map_add u1 u2)
    (fun u1 u2 => by dsimp only [X47]; exact sumLift_add _ _ _ _ u1 u2)
    (fun i v => rfl)
    x

private noncomputable def X34 {R : CommRingData} (A : DgCat R) : AddCatWithCoprods where
  Obj := DgMod A
  Hom M N := Quotient (X11 M N)
  id M := Quotient.mk (X11 M M) (dgHomId M)
  comp := Quotient.lift₂ (fun g f => Quotient.mk (X11 _ _) (X25 g f))
    (fun g1 f1 g2 f2 hg hf => Quotient.sound
      (dgHomotopy_trans (dgHomotopy_comp_right hg f1) (dgHomotopy_comp_left g2 hf)))
  id_comp f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  comp_id f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  comp_assoc h g f := by
    induction h using Quotient.ind with
    | _ h' =>
      induction g using Quotient.ind with
      | _ g' =>
        induction f using Quotient.ind with
        | _ f' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  zero M N := Quotient.mk (X11 M N) (dgHomZero M N)
  add := Quotient.lift₂ (fun f g => Quotient.mk (X11 _ _) (X46 f g))
    (fun _ _ _ _ hf hg => Quotient.sound (dgHomotopy_add hf hg))
  neg := Quotient.lift (fun f => Quotient.mk (X11 _ _) (dgHomNeg f))
    (fun _ _ hf => Quotient.sound (dgHomotopy_neg hf))
  add_assoc f g h := by
    induction f using Quotient.ind with
    | _ f' =>
      induction g using Quotient.ind with
      | _ g' =>
        induction h using Quotient.ind with
        | _ h' =>
          exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun x => _root_.OMA.S_mo_404136.DgMod.add_assoc _ _ _ _))
  add_comm f g := by
    induction f using Quotient.ind with
    | _ f' =>
      induction g using Quotient.ind with
      | _ g' =>
        exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun x => _root_.OMA.S_mo_404136.DgMod.add_comm _ _ _))
  zero_add f := by
    induction f using Quotient.ind with
    | _ f' =>
      exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun x => _root_.OMA.S_mo_404136.DgMod.zero_add _ _))
  add_neg f := by
    induction f using Quotient.ind with
    | _ f' =>
      exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun x => _root_.OMA.S_mo_404136.DgMod.add_neg _ _))
  comp_zero f := by
    induction f using Quotient.ind with
    | _ f' =>
      exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ =>
        rmod_add_hom_zero (V := X0 _ _ _) (W := X0 _ _ _) f'.fn f'.map_add))
  zero_comp f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  comp_add h f g := by
    induction h using Quotient.ind with
    | _ h' =>
      induction f using Quotient.ind with
      | _ f' =>
        induction g using Quotient.ind with
        | _ g' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun x => h'.map_add (f'.fn x) (g'.fn x)))
  add_comp f g h := by
    induction f using Quotient.ind with
    | _ f' =>
      induction g using Quotient.ind with
      | _ g' =>
        induction h using Quotient.ind with
        | _ h' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  coprod N := X41 N
  inj N i := Quotient.mk (X11 _ _) (dgInj N i)
  desc N Z φ := Quotient.mk (X11 _ _) (X47 N Z (fun i => X50 (φ i)))
  desc_inj N Z φ i := by
    have hcomp : X25 (X47 N Z (fun j => X50 (φ j))) (dgInj N i) =
        X50 (φ i) := dgHom_eq_of_fn (fun _ => rfl)
    change Quotient.mk (X11 _ _)
      (X25 (X47 N Z (fun j => X50 (φ j))) (dgInj N i)) = φ i
    rw [hcomp, quotOut_eq]
  desc_uniq N Z φ h hh := by
    induction h using Quotient.ind with
    | _ f =>
      have h1 : f = X47 N Z (fun i => X25 f (dgInj N i)) := dgHom_desc_uniq N Z f
      have h2 : ∀ i, DgHomotopy (X25 f (dgInj N i)) (X50 (φ i)) := by
        intro i
        have hi := hh i
        change Quotient.mk (X11 (N i) Z) (X25 f (dgInj N i)) = φ i at hi
        rw [← quotOut_eq (φ i)] at hi
        exact Quotient.exact hi
      rw [h1]
      exact Quotient.sound (dgDesc_homotopy_congr N Z h2)

private noncomputable def mkHomotopyCatData {R : CommRingData} (A : DgCat R) :
    HomotopyCatData A where
  cat := X34 A
  mkObj M := M
  mkObj_surj M := ⟨M, rfl⟩
  mkHom f := Quotient.mk (X11 _ _) f
  mkHom_surj h := by
    induction h using Quotient.ind with
    | _ f => exact ⟨f, rfl⟩
  mkHom_ker f g := ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

-- ============================================================================
-- Part 4: Concrete Base Change A ⊗_k K, M ⊗_k K, Res, Adjunction & Retraction
-- ============================================================================

private def X36 {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k)
    {X Y : A.Obj} {n : Int} :
    X3 E (X2 A X Y n) → X3 E (X2 A X Y (n + 1)) :=
  X15 E (X2 A X Y n) (X4 E (X2 A X Y (n + 1)))
    (fun f c => X1 E (X2 A X Y (n + 1)) (A.d f) c)
    (fun f1 f2 c => by
      dsimp only [X2]; rw [A.d_add]
      exact Quotient.sound (TensorRel.pure_add_left _ _ c))
    (fun f c1 c2 => Quotient.sound (TensorRel.pure_add_right _ c1 c2))
    (fun r f c => by
      dsimp only [X2]; rw [A.d_smul]
      exact Quotient.sound (TensorRel.pure_smul r _ c))

private def X9 {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k)
    {X Y Z : A.Obj} {p q : Int} :
    X3 E (X2 A Y Z p) → X3 E (X2 A X Y q) →
      X3 E (X2 A X Z (p + q)) :=
  X13 E (X2 A Y Z p) (X2 A X Y q) (X4 E (X2 A X Z (p + q)))
    (fun g f => X1 E (X2 A X Z (p + q)) (A.comp g f) K.one)
    (fun g1 g2 f => by
      dsimp only [X2]; rw [A.comp_add_left]
      exact Quotient.sound (TensorRel.pure_add_left _ _ K.one))
    (fun g f1 f2 => by
      dsimp only [X2]; rw [A.comp_add_right]
      exact Quotient.sound (TensorRel.pure_add_left _ _ K.one))
    (fun r g f => by
      dsimp only [X2]; rw [A.comp_smul_left]
      exact Quotient.sound (TensorRel.pure_smul (E := E) (V := X2 A X Z (p + q)) r (A.comp g f) K.one))
    (fun r g f => by
      dsimp only [X2]; rw [A.comp_smul_right]
      exact Quotient.sound (TensorRel.pure_smul (E := E) (V := X2 A X Z (p + q)) r (A.comp g f) K.one))

private lemma baseCatComp_pure {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k)
    {X Y Z : A.Obj} {p q : Int} (g : A.Hom Y Z p) (c1 : K.Carrier)
    (f : A.Hom X Y q) (c2 : K.Carrier) :
    X9 E A (X1 E (X2 A Y Z p) g c1) (X1 E (X2 A X Y q) f c2) =
      X1 E (X2 A X Z (p + q)) (A.comp g f) (K.mul c1 c2) := by
  change X7 E (X2 A X Z (p + q)) (K.mul c1 c2)
    (X1 E (X2 A X Z (p + q)) (A.comp g f) K.one) = _
  show X1 E (X2 A X Z (p + q)) (A.comp g f) (K.mul (K.mul c1 c2) K.one) = _
  rw [ring_mul_one]


private lemma tensorPure_zero {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k) (c : K.Carrier) :
    X1 E V V.zero c = X24 E V :=
  rmod_add_hom_zero (V := V) (W := X4 E V) (fun v => X1 E V v c)
    (fun x y => Quotient.sound (TensorRel.pure_add_left x y c))

private lemma tensorPure_add_left {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    (x y : V.Val) (c : K.Carrier) :
    X1 E V (V.add x y) c = X5 E V (X1 E V x c) (X1 E V y c) :=
  Quotient.sound (TensorRel.pure_add_left x y c)

private lemma tensorSmul_add {k K : CommRingData} (E : SplitRingExt k K) (V : RMod k)
    (s : K.Carrier) (a b : X3 E V) :
    X7 E V s (X5 E V a b) = X5 E V (X7 E V s a) (X7 E V s b) :=
  (X4 E V).smul_add s a b

private lemma tensorAdd_ndrec {k K : CommRingData} (E : SplitRingExt k K) (V : Int → RMod k)
    {m n : Int} (h : m = n) (u v : X3 E (V m)) :
    (h ▸ X5 E (V m) u v : X3 E (V n)) =
      X5 E (V n) (h ▸ u) (h ▸ v) := by
  cases h; rfl

private lemma tensorPure_ndrec_cat {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k)
    {X Y : A.Obj} {m n : Int} (h : m = n) (v : A.Hom X Y m) (c : K.Carrier) :
    (h ▸ X1 E (X2 A X Y m) v c : X3 E (X2 A X Y n)) =
      X1 E (X2 A X Y n) (Eq.ndrec v h) c := by
  cases h; rfl

private lemma tensorPure_ndrec_mod {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    (M : DgMod A) {X : A.Obj} {m n : Int} (h : m = n) (v : M.Val X m) (c : K.Carrier) :
    (h ▸ X1 E (X0 M X m) v c : X3 E (X0 M X n)) =
      X1 E (X0 M X n) (Eq.ndrec v h) c := by
  cases h; rfl

private lemma baseCatD_add {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k)
    {X Y : A.Obj} {n : Int} (a b : X3 E (X2 A X Y n)) :
    X36 E A (X5 E _ a b) = X5 E _ (X36 E A a) (X36 E A b) :=
  tensorLift_add _ _ _ _ _ _ _ a b

private lemma baseCatComp_add_left {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k)
    {X Y Z : A.Obj} {p q : Int} (a b : X3 E (X2 A Y Z p)) (f : X3 E (X2 A X Y q)) :
    X9 E A (X5 E _ a b) f = X5 E _ (X9 E A a f) (X9 E A b f) :=
  tensorLift2_add_left _ _ _ _ _ _ _ _ _ a b f

private lemma baseCatComp_add_right {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k)
    {X Y Z : A.Obj} {p q : Int} (g : X3 E (X2 A Y Z p)) (a b : X3 E (X2 A X Y q)) :
    X9 E A g (X5 E _ a b) = X5 E _ (X9 E A g a) (X9 E A g b) :=
  tensorLift2_add_right _ _ _ _ _ _ _ _ _ g a b

private abbrev X17 {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k) : DgCat K where
  Obj := A.Obj
  Hom X Y n := X3 E (X2 A X Y n)
  zero X Y n := X24 E (X2 A X Y n)
  add := X5 E _
  neg := X22 E _
  smul := X7 E _
  add_assoc := (X4 E _).add_assoc
  add_comm := (X4 E _).add_comm
  zero_add := (X4 E _).zero_add
  add_neg := (X4 E _).add_neg
  one_smul := (X4 E _).one_smul
  mul_smul := (X4 E _).mul_smul
  smul_add := (X4 E _).smul_add
  add_smul := (X4 E _).add_smul
  d := X36 E A
  d_add f g := baseCatD_add E A f g
  d_smul s f := tensorLift_smul _ _ _ _ _ _ _ (fun _ _ _ => rfl) s f
  d_d := fun {X Y n} f => by
    apply tensor_eq_of_pure E (X2 A X Y n) (X4 E (X2 A X Y (n + 1 + 1)))
      (fun u => X36 E A (X36 E A u))
      (fun _ => X24 E (X2 A X Y (n + 1 + 1)))
      (fun a b => by rw [baseCatD_add, baseCatD_add])
      (fun _ _ => (Quotient.sound (TensorRel.zero_add .zero)).symm)
      (fun g c => by
        show X1 E (X2 A X Y (n + 1 + 1)) (A.d (A.d g)) c = X24 E _
        rw [A.d_d]; exact tensorPure_zero E _ c)
      f
  id X := X1 E (X2 A X X 0) (A.id X) K.one
  d_id X := by
    show X1 E (X2 A X X (0 + 1)) (A.d (A.id X)) K.one = X24 E _
    rw [A.d_id]; exact tensorPure_zero E _ K.one
  comp := X9 E A
  id_comp := fun {X Y n} f => by
    apply tensor_eq_of_pure E (X2 A X Y n) (X4 E (X2 A X Y n))
      (fun u => (Int.zero_add n ▸ X9 E A (X1 E (X2 A Y Y 0) (A.id Y) K.one) u :
        X3 E (X2 A X Y n)))
      (fun u => u)
      (fun a b => by
        rw [baseCatComp_add_right, tensorAdd_ndrec E (fun m => X2 A X Y m) (Int.zero_add n)])
      (fun _ _ => rfl)
      (fun g c => by
        rw [baseCatComp_pure, K.one_mul,
          tensorPure_ndrec_cat E A (Int.zero_add n),
          A.id_comp])
      f
  comp_id := fun {X Y n} f => by
    apply tensor_eq_of_pure E (X2 A X Y n) (X4 E (X2 A X Y n))
      (fun u => (Int.add_zero n ▸ X9 E A u (X1 E (X2 A X X 0) (A.id X) K.one) :
        X3 E (X2 A X Y n)))
      (fun u => u)
      (fun a b => by
        rw [baseCatComp_add_left, tensorAdd_ndrec E (fun m => X2 A X Y m) (Int.add_zero n)])
      (fun _ _ => rfl)
      (fun g c => by
        rw [baseCatComp_pure, ring_mul_one,
          tensorPure_ndrec_cat E A (Int.add_zero n),
          A.comp_id])
      f
  comp_assoc := fun {W X Y Z p q r} h g f => by
    apply tensor_eq_of_pure E (X2 A Y Z p) (X4 E (X2 A W Z (p + (q + r))))
      (fun u => (Int.add_assoc p q r ▸ X9 E A (X9 E A u g) f :
        X3 E (X2 A W Z (p + (q + r)))))
      (fun u => X9 E A u (X9 E A g f))
      (fun a b => by
        rw [baseCatComp_add_left, baseCatComp_add_left,
          tensorAdd_ndrec E (fun m => X2 A W Z m) (Int.add_assoc p q r)])
      (fun a b => baseCatComp_add_left E A a b _)
      (fun h' c1 => by
        apply tensor_eq_of_pure E (X2 A X Y q) (X4 E (X2 A W Z (p + (q + r))))
          (fun v => (Int.add_assoc p q r ▸ X9 E A (X9 E A (X1 E _ h' c1) v) f :
            X3 E (X2 A W Z (p + (q + r)))))
          (fun v => X9 E A (X1 E _ h' c1) (X9 E A v f))
          (fun a b => by
            rw [baseCatComp_add_right, baseCatComp_add_left,
              tensorAdd_ndrec E (fun m => X2 A W Z m) (Int.add_assoc p q r)])
          (fun a b => by rw [baseCatComp_add_left, baseCatComp_add_right])
          (fun g' c2 => by
            apply tensor_eq_of_pure E (X2 A W X r) (X4 E (X2 A W Z (p + (q + r))))
              (fun w => (Int.add_assoc p q r ▸ X9 E A (X9 E A (X1 E _ h' c1) (X1 E _ g' c2)) w :
                X3 E (X2 A W Z (p + (q + r)))))
              (fun w => X9 E A (X1 E _ h' c1) (X9 E A (X1 E _ g' c2) w))
              (fun a b => by
                rw [baseCatComp_add_right,
                  tensorAdd_ndrec E (fun m => X2 A W Z m) (Int.add_assoc p q r)])
              (fun a b => by rw [baseCatComp_add_right, baseCatComp_add_right])
              (fun f' c3 => by
                rw [baseCatComp_pure, baseCatComp_pure, baseCatComp_pure, baseCatComp_pure,
                  tensorPure_ndrec_cat E A (Int.add_assoc p q r),
                  A.comp_assoc, K.mul_assoc])
              f)
          g)
      h
  comp_add_left g1 g2 f := baseCatComp_add_left E A g1 g2 f
  comp_add_right g f1 f2 := baseCatComp_add_right E A g f1 f2
  comp_smul_left s g f := tensorLift2_smul_left _ _ _ _ _ _ _ _ _ s g f
  comp_smul_right s g f := tensorLift2_smul_right _ _ _ _ _ _ _ _ _ s g f
  d_comp := fun {X Y Z p q} g f => by
    apply tensor_eq_of_pure E (X2 A Y Z p) (X4 E (X2 A X Z (p + q + 1)))
      (fun u => X36 E A (X9 E A u f))
      (fun u => X5 E (X2 A X Z (p + q + 1))
        (Int.add_right_comm p 1 q ▸ X9 E A (X36 E A u) f : X3 E (X2 A X Z (p + q + 1)))
        (X7 E (X2 A X Z (p + q + 1)) (ringSign K p)
          ((Int.add_assoc p q 1).symm ▸ X9 E A u (X36 E A f) : X3 E (X2 A X Z (p + q + 1)))))
      (fun a b => by rw [baseCatComp_add_left, baseCatD_add])
      (fun a b => by
        rw [baseCatD_add, baseCatComp_add_left, baseCatComp_add_left,
          tensorAdd_ndrec E (fun m => X2 A X Z m) (Int.add_right_comm p 1 q),
          tensorAdd_ndrec E (fun m => X2 A X Z m) (Int.add_assoc p q 1).symm,
          tensorSmul_add]
        exact rmod_add_swap (X4 E (X2 A X Z (p + q + 1))) _ _ _ _)
      (fun g' c1 => by
        apply tensor_eq_of_pure E (X2 A X Y q) (X4 E (X2 A X Z (p + q + 1)))
          (fun w => X36 E A (X9 E A (X1 E _ g' c1) w))
          (fun w => X5 E (X2 A X Z (p + q + 1))
            (Int.add_right_comm p 1 q ▸ X9 E A (X36 E A (X1 E _ g' c1)) w :
              X3 E (X2 A X Z (p + q + 1)))
            (X7 E (X2 A X Z (p + q + 1)) (ringSign K p)
              ((Int.add_assoc p q 1).symm ▸ X9 E A (X1 E _ g' c1) (X36 E A w) :
                X3 E (X2 A X Z (p + q + 1)))))
          (fun a b => by rw [baseCatComp_add_right, baseCatD_add])
          (fun a b => by
            rw [baseCatComp_add_right, baseCatD_add, baseCatComp_add_right,
              tensorAdd_ndrec E (fun m => X2 A X Z m) (Int.add_right_comm p 1 q),
              tensorAdd_ndrec E (fun m => X2 A X Z m) (Int.add_assoc p q 1).symm,
              tensorSmul_add]
            exact rmod_add_swap (X4 E (X2 A X Z (p + q + 1))) _ _ _ _)
          (fun f' c2 => by
            rw [baseCatComp_pure]
            change X1 E (X2 A X Z (p + q + 1)) (A.d (A.comp g' f')) (K.mul c1 c2) =
              X5 E (X2 A X Z (p + q + 1))
                (Int.add_right_comm p 1 q ▸ X9 E A (X1 E _ (A.d g') c1) (X1 E _ f' c2) :
                  X3 E (X2 A X Z (p + q + 1)))
                (X7 E (X2 A X Z (p + q + 1)) (ringSign K p)
                  ((Int.add_assoc p q 1).symm ▸ X9 E A (X1 E _ g' c1) (X1 E _ (A.d f') c2) :
                    X3 E (X2 A X Z (p + q + 1))))
            rw [baseCatComp_pure, baseCatComp_pure,
              tensorPure_ndrec_cat E A (Int.add_right_comm p 1 q),
              tensorPure_ndrec_cat E A (Int.add_assoc p q 1).symm,
              A.d_comp]
            have hsign : X1 E (X2 A X Z (p + q + 1))
                (A.smul (ringSign k p) (Eq.ndrec (A.comp g' (A.d f')) (Int.add_assoc p q 1).symm)) (K.mul c1 c2) =
                X7 E (X2 A X Z (p + q + 1)) (ringSign K p)
                  (X1 E (X2 A X Z (p + q + 1))
                    (Eq.ndrec (A.comp g' (A.d f')) (Int.add_assoc p q 1).symm) (K.mul c1 c2)) := by
              rw [← ext_incl_ringSign E p]
              exact Quotient.sound (TensorRel.pure_smul (E := E) (V := X2 A X Z (p + q + 1)) (ringSign k p) _ (K.mul c1 c2))
            rw [← hsign]
            exact Quotient.sound (TensorRel.pure_add_left (E := E) (V := X2 A X Z (p + q + 1)) _ _ (K.mul c1 c2)))
          f)
      g

private def X30 {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k} (M : DgMod A)
    {X : A.Obj} {n : Int} :
    X3 E (X0 M X n) → X3 E (X0 M X (n + 1)) :=
  X15 E (X0 M X n) (X4 E (X0 M X (n + 1)))
    (fun x c => X1 E (X0 M X (n + 1)) (M.d x) c)
    (fun x1 x2 c => by
      dsimp only [X0]; rw [M.d_add]
      exact Quotient.sound (TensorRel.pure_add_left _ _ c))
    (fun x c1 c2 => Quotient.sound (TensorRel.pure_add_right _ c1 c2))
    (fun r x c => by
      dsimp only [X0]; rw [M.d_smul]
      exact Quotient.sound (TensorRel.pure_smul r _ c))

private def X8 {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k} (M : DgMod A)
    {X Y : A.Obj} {p q : Int} :
    X3 E (X0 M Y p) → X3 E (X2 A X Y q) →
      X3 E (X0 M X (p + q)) :=
  X13 E (X0 M Y p) (X2 A X Y q) (X4 E (X0 M X (p + q)))
    (fun x a => X1 E (X0 M X (p + q)) (M.act x a) K.one)
    (fun x1 x2 a => by
      dsimp only [X0]; rw [M.act_add_left]
      exact Quotient.sound (TensorRel.pure_add_left _ _ K.one))
    (fun x a1 a2 => by
      dsimp only [X2]; rw [M.act_add_right]
      exact Quotient.sound (TensorRel.pure_add_left _ _ K.one))
    (fun r x a => by
      dsimp only [X0]; rw [M.act_smul_left]
      exact Quotient.sound (TensorRel.pure_smul (E := E) (V := X0 M X (p + q)) r (M.act x a) K.one))
    (fun r x a => by
      dsimp only [X2]; rw [M.act_smul_right]
      exact Quotient.sound (TensorRel.pure_smul (E := E) (V := X0 M X (p + q)) r (M.act x a) K.one))

private lemma baseModAct_pure {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    (M : DgMod A) {X Y : A.Obj} {p q : Int} (x : M.Val Y p) (c1 : K.Carrier)
    (a : A.Hom X Y q) (c2 : K.Carrier) :
    X8 E M (X1 E (X0 M Y p) x c1) (X1 E (X2 A X Y q) a c2) =
      X1 E (X0 M X (p + q)) (M.act x a) (K.mul c1 c2) := by
  change X7 E (X0 M X (p + q)) (K.mul c1 c2)
    (X1 E (X0 M X (p + q)) (M.act x a) K.one) = _
  show X1 E (X0 M X (p + q)) (M.act x a) (K.mul (K.mul c1 c2) K.one) = _
  rw [ring_mul_one]

private lemma baseModD_add {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    (M : DgMod A) {X : A.Obj} {n : Int} (a b : X3 E (X0 M X n)) :
    X30 E M (X5 E _ a b) = X5 E _ (X30 E M a) (X30 E M b) :=
  tensorLift_add _ _ _ _ _ _ _ a b

private lemma baseModAct_add_left {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    (M : DgMod A) {X Y : A.Obj} {p q : Int} (a b : X3 E (X0 M Y p))
    (f : X3 E (X2 A X Y q)) :
    X8 E M (X5 E _ a b) f = X5 E _ (X8 E M a f) (X8 E M b f) :=
  tensorLift2_add_left _ _ _ _ _ _ _ _ _ a b f

private lemma baseModAct_add_right {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    (M : DgMod A) {X Y : A.Obj} {p q : Int} (x : X3 E (X0 M Y p))
    (a b : X3 E (X2 A X Y q)) :
    X8 E M x (X5 E _ a b) = X5 E _ (X8 E M x a) (X8 E M x b) :=
  tensorLift2_add_right _ _ _ _ _ _ _ _ _ x a b

private abbrev X32 {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    (M : DgMod A) : DgMod (X17 E A) where
  Val X n := X3 E (X0 M X n)
  zero X n := X24 E (X0 M X n)
  add := X5 E _
  neg := X22 E _
  smul := X7 E _
  add_assoc := (X4 E _).add_assoc
  add_comm := (X4 E _).add_comm
  zero_add := (X4 E _).zero_add
  add_neg := (X4 E _).add_neg
  one_smul := (X4 E _).one_smul
  mul_smul := (X4 E _).mul_smul
  smul_add := (X4 E _).smul_add
  add_smul := (X4 E _).add_smul
  d := X30 E M
  d_add x y := baseModD_add E M x y
  d_smul s x := tensorLift_smul _ _ _ _ _ _ _ (fun _ _ _ => rfl) s x
  d_d := fun {X n} x => by
    change A.Obj at X
    apply tensor_eq_of_pure E (X0 M X n) (X4 E (X0 M X (n + 1 + 1)))
      (fun u => X30 E M (X30 E M u))
      (fun _ => X24 E (X0 M X (n + 1 + 1)))
      (fun a b => by rw [baseModD_add, baseModD_add])
      (fun _ _ => (Quotient.sound (TensorRel.zero_add .zero)).symm)
      (fun v c => by
        show X1 E (X0 M X (n + 1 + 1)) (M.d (M.d v)) c = X24 E _
        rw [M.d_d]; exact tensorPure_zero E _ c)
      x
  act := X8 E M
  act_id := fun {X n} x => by
    change A.Obj at X
    apply tensor_eq_of_pure E (X0 M X n) (X4 E (X0 M X n))
      (fun u => (Int.add_zero n ▸ X8 E M u (X1 E (X2 A X X 0) (A.id X) K.one) :
        X3 E (X0 M X n)))
      (fun u => u)
      (fun a b => by
        rw [baseModAct_add_left, tensorAdd_ndrec E (fun m => X0 M X m) (Int.add_zero n)])
      (fun _ _ => rfl)
      (fun v c => by
        rw [baseModAct_pure, ring_mul_one,
          tensorPure_ndrec_mod E M (Int.add_zero n),
          M.act_id])
      x
  act_comp := fun {W X Y p q r} x g f => by
    change A.Obj at W X Y
    change X3 E (X2 A X Y q) at g
    change X3 E (X2 A W X r) at f
    apply tensor_eq_of_pure E (X0 M Y p) (X4 E (X0 M W (p + (q + r))))
      (fun u => (Int.add_assoc p q r ▸ X8 E M (X8 E M u g) f :
        X3 E (X0 M W (p + (q + r)))))
      (fun u => X8 E M u (X9 E A g f))
      (fun a b => by
        rw [baseModAct_add_left, baseModAct_add_left,
          tensorAdd_ndrec E (fun m => X0 M W m) (Int.add_assoc p q r)])
      (fun a b => baseModAct_add_left E M a b _)
      (fun v c1 => by
        apply tensor_eq_of_pure E (X2 A X Y q) (X4 E (X0 M W (p + (q + r))))
          (fun w => (Int.add_assoc p q r ▸ X8 E M (X8 E M (X1 E _ v c1) w) f :
            X3 E (X0 M W (p + (q + r)))))
          (fun w => X8 E M (X1 E _ v c1) (X9 E A w f))
          (fun a b => by
            rw [baseModAct_add_right, baseModAct_add_left,
              tensorAdd_ndrec E (fun m => X0 M W m) (Int.add_assoc p q r)])
          (fun a b => by rw [baseCatComp_add_left, baseModAct_add_right])
          (fun g' c2 => by
            apply tensor_eq_of_pure E (X2 A W X r) (X4 E (X0 M W (p + (q + r))))
              (fun z => (Int.add_assoc p q r ▸ X8 E M (X8 E M (X1 E _ v c1) (X1 E _ g' c2)) z :
                X3 E (X0 M W (p + (q + r)))))
              (fun z => X8 E M (X1 E _ v c1) (X9 E A (X1 E _ g' c2) z))
              (fun a b => by
                rw [baseModAct_add_right,
                  tensorAdd_ndrec E (fun m => X0 M W m) (Int.add_assoc p q r)])
              (fun a b => by rw [baseCatComp_add_right, baseModAct_add_right])
              (fun f' c3 => by
                rw [baseModAct_pure, baseModAct_pure, baseCatComp_pure, baseModAct_pure,
                  tensorPure_ndrec_mod E M (Int.add_assoc p q r),
                  M.act_comp, K.mul_assoc])
              f)
          g)
      x
  act_add_left x y a := baseModAct_add_left E M x y a
  act_add_right x a b := baseModAct_add_right E M x a b
  act_smul_left s x a := tensorLift2_smul_left _ _ _ _ _ _ _ _ _ s x a
  act_smul_right s x a := tensorLift2_smul_right _ _ _ _ _ _ _ _ _ s x a
  d_act := fun {X Y p q} x f => by
    change A.Obj at X Y
    change X3 E (X2 A X Y q) at f
    apply tensor_eq_of_pure E (X0 M Y p) (X4 E (X0 M X (p + q + 1)))
      (fun u => X30 E M (X8 E M u f))
      (fun u => X5 E (X0 M X (p + q + 1))
        (Int.add_right_comm p 1 q ▸ X8 E M (X30 E M u) f : X3 E (X0 M X (p + q + 1)))
        (X7 E (X0 M X (p + q + 1)) (ringSign K p)
          ((Int.add_assoc p q 1).symm ▸ X8 E M u (X36 E A f) : X3 E (X0 M X (p + q + 1)))))
      (fun a b => by rw [baseModAct_add_left, baseModD_add])
      (fun a b => by
        rw [baseModD_add, baseModAct_add_left, baseModAct_add_left,
          tensorAdd_ndrec E (fun m => X0 M X m) (Int.add_right_comm p 1 q),
          tensorAdd_ndrec E (fun m => X0 M X m) (Int.add_assoc p q 1).symm,
          tensorSmul_add]
        exact rmod_add_swap (X4 E (X0 M X (p + q + 1))) _ _ _ _)
      (fun v c1 => by
        apply tensor_eq_of_pure E (X2 A X Y q) (X4 E (X0 M X (p + q + 1)))
          (fun w => X30 E M (X8 E M (X1 E _ v c1) w))
          (fun w => X5 E (X0 M X (p + q + 1))
            (Int.add_right_comm p 1 q ▸ X8 E M (X30 E M (X1 E _ v c1)) w :
              X3 E (X0 M X (p + q + 1)))
            (X7 E (X0 M X (p + q + 1)) (ringSign K p)
              ((Int.add_assoc p q 1).symm ▸ X8 E M (X1 E _ v c1) (X36 E A w) :
                X3 E (X0 M X (p + q + 1)))))
          (fun a b => by rw [baseModAct_add_right, baseModD_add])
          (fun a b => by
            rw [baseModAct_add_right, baseCatD_add, baseModAct_add_right,
              tensorAdd_ndrec E (fun m => X0 M X m) (Int.add_right_comm p 1 q),
              tensorAdd_ndrec E (fun m => X0 M X m) (Int.add_assoc p q 1).symm,
              tensorSmul_add]
            exact rmod_add_swap (X4 E (X0 M X (p + q + 1))) _ _ _ _)
          (fun f' c2 => by
            rw [baseModAct_pure]
            change X1 E (X0 M X (p + q + 1)) (M.d (M.act v f')) (K.mul c1 c2) =
              X5 E (X0 M X (p + q + 1))
                (Int.add_right_comm p 1 q ▸ X8 E M (X1 E _ (M.d v) c1) (X1 E _ f' c2) :
                  X3 E (X0 M X (p + q + 1)))
                (X7 E (X0 M X (p + q + 1)) (ringSign K p)
                  ((Int.add_assoc p q 1).symm ▸ X8 E M (X1 E _ v c1) (X1 E _ (A.d f') c2) :
                    X3 E (X0 M X (p + q + 1))))
            rw [baseModAct_pure, baseModAct_pure,
              tensorPure_ndrec_mod E M (Int.add_right_comm p 1 q),
              tensorPure_ndrec_mod E M (Int.add_assoc p q 1).symm,
              M.d_act]
            have hsign : X1 E (X0 M X (p + q + 1))
                (M.smul (ringSign k p) (Eq.ndrec (M.act v (A.d f')) (Int.add_assoc p q 1).symm)) (K.mul c1 c2) =
                X7 E (X0 M X (p + q + 1)) (ringSign K p)
                  (X1 E (X0 M X (p + q + 1))
                    (Eq.ndrec (M.act v (A.d f')) (Int.add_assoc p q 1).symm) (K.mul c1 c2)) := by
              rw [← ext_incl_ringSign E p]
              exact Quotient.sound (TensorRel.pure_smul (E := E) (V := X0 M X (p + q + 1)) (ringSign k p) _ (K.mul c1 c2))
            rw [← hsign]
            exact Quotient.sound (TensorRel.pure_add_left (E := E) (V := X0 M X (p + q + 1)) _ _ (K.mul c1 c2)))
          f)
      x

private def X6 {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {M N : DgMod A} (f : DgModHom M N) {X : A.Obj} {n : Int} :
    X3 E (X0 M X n) → X3 E (X0 N X n) :=
  X15 E (X0 M X n) (X4 E (X0 N X n))
    (fun v c => X1 E (X0 N X n) (f.fn v) c)
    (fun v1 v2 c => by
      dsimp only [X0]; rw [f.map_add]
      exact Quotient.sound (TensorRel.pure_add_left (E := E) (V := X0 N X n) _ _ c))
    (fun v c1 c2 => Quotient.sound (TensorRel.pure_add_right (E := E) (V := X0 N X n) _ c1 c2))
    (fun r v c => by
      dsimp only [X0]; rw [f.map_smul]
      exact Quotient.sound (TensorRel.pure_smul (E := E) (V := X0 N X n) r _ c))

private lemma baseChangeDgModHomFn_add {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {M N : DgMod A} (f : DgModHom M N) {X : A.Obj} {n : Int}
    (a b : X3 E (X0 M X n)) :
    X6 E f (X5 E _ a b) =
      X5 E _ (X6 E f a) (X6 E f b) :=
  tensorLift_add _ _ _ _ _ _ _ a b

private def baseChangeDgModHom {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {M N : DgMod A} (f : DgModHom M N) :
    DgModHom (X32 E M) (X32 E N) where
  fn {X n} x := X6 E f (X := X) (n := n) x
  map_add x y := baseChangeDgModHomFn_add E f x y
  map_smul s x := tensorLift_smul _ _ _ _ _ _ _ (fun _ _ _ => rfl) s x
  map_d {X n} x := by
    change A.Obj at X
    apply tensor_eq_of_pure E (X0 M X n) (X4 E (X0 N X (n + 1)))
      (fun u => X6 E f (X30 E M u))
      (fun u => X30 E N (X6 E f u))
      (fun a b => by rw [baseModD_add, baseChangeDgModHomFn_add])
      (fun a b => by rw [baseChangeDgModHomFn_add, baseModD_add])
      (fun v c => by
        show X1 E (X0 N X (n + 1)) (f.fn (M.d v)) c =
          X1 E (X0 N X (n + 1)) (N.d (f.fn v)) c
        rw [f.map_d])
      x
  map_act {X Y p q} x a := by
    change A.Obj at X Y
    change X3 E (X2 A X Y q) at a
    apply tensor_eq_of_pure E (X0 M Y p) (X4 E (X0 N X (p + q)))
      (fun u => X6 E f (X8 E M u a))
      (fun u => X8 E N (X6 E f u) a)
      (fun u1 u2 => by rw [baseModAct_add_left, baseChangeDgModHomFn_add])
      (fun u1 u2 => by rw [baseChangeDgModHomFn_add, baseModAct_add_left])
      (fun v c1 => by
        apply tensor_eq_of_pure E (X2 A X Y q) (X4 E (X0 N X (p + q)))
          (fun w => X6 E f (X8 E M (X1 E _ v c1) w))
          (fun w => X8 E N (X1 E _ (f.fn v) c1) w)
          (fun w1 w2 => by rw [baseModAct_add_right, baseChangeDgModHomFn_add])
          (fun w1 w2 => baseModAct_add_right E N _ w1 w2)
          (fun a' c2 => by
            rw [baseModAct_pure, baseModAct_pure]
            show X1 E (X0 N X (p + q)) (f.fn (M.act v a')) (K.mul c1 c2) = _
            rw [f.map_act])
          a)
      x

private lemma baseChangeDgModHom_homotopy {k K : CommRingData} (E : SplitRingExt k K)
    {A : DgCat k} {M N : DgMod A} {f g : DgModHom M N} (h : DgHomotopy f g) :
    DgHomotopy (baseChangeDgModHom E f) (baseChangeDgModHom E g) := by
  rcases h with ⟨s, hs_add, hs_smul, hs_act, hs_eq⟩
  let S : ∀ {X : A.Obj} {n : Int}, X3 E (X0 M X n) → X3 E (X0 N X (n - 1)) :=
    fun {X n} x => X15 E (X0 M X n) (X4 E (X0 N X (n - 1)))
      (fun v c => X1 E (X0 N X (n - 1)) (s v) c)
      (fun v1 v2 c => by
        dsimp only [X0]; rw [hs_add]
        exact Quotient.sound (TensorRel.pure_add_left (E := E) (V := X0 N X (n - 1)) _ _ c))
      (fun v c1 c2 => Quotient.sound (TensorRel.pure_add_right (E := E) (V := X0 N X (n - 1)) _ c1 c2))
      (fun r v c => by
        dsimp only [X0]; rw [hs_smul]
        exact Quotient.sound (TensorRel.pure_smul (E := E) (V := X0 N X (n - 1)) r _ c))
      x
  have hS_add : ∀ {X : A.Obj} {n : Int} (u1 u2 : X3 E (X0 M X n)),
      S (X5 E _ u1 u2) = X5 E _ (S u1) (S u2) :=
    fun u1 u2 => tensorLift_add _ _ _ _ _ _ _ u1 u2
  refine ⟨fun {X n} x => S (X := X) (n := n) x, ?_, ?_, ?_, ?_⟩
  · intro X n x y; exact hS_add x y
  · intro X n r x; exact tensorLift_smul _ _ _ _ _ _ _ (fun _ _ _ => rfl) r x
  · intro X Y p q x a
    change A.Obj at X Y
    change X3 E (X2 A X Y q) at a
    apply tensor_eq_of_pure E (X0 M Y p) (X4 E (X0 N X ((p - 1) + q)))
      (fun u => ((show p + q - 1 = (p - 1) + q by omega) ▸ S (X8 E M u a) :
        X3 E (X0 N X ((p - 1) + q))))
      (fun u => X8 E N (S u) a)
      (fun u1 u2 => by
        rw [baseModAct_add_left, hS_add,
          tensorAdd_ndrec E (fun m => X0 N X m) (show p + q - 1 = (p - 1) + q by omega)])
      (fun u1 u2 => by rw [hS_add, baseModAct_add_left])
      (fun v c1 => by
        apply tensor_eq_of_pure E (X2 A X Y q) (X4 E (X0 N X ((p - 1) + q)))
          (fun w => ((show p + q - 1 = (p - 1) + q by omega) ▸ S (X8 E M (X1 E _ v c1) w) :
            X3 E (X0 N X ((p - 1) + q))))
          (fun w => X8 E N (X1 E _ (s v) c1) w)
          (fun w1 w2 => by
            rw [baseModAct_add_right, hS_add,
              tensorAdd_ndrec E (fun m => X0 N X m) (show p + q - 1 = (p - 1) + q by omega)])
          (fun w1 w2 => baseModAct_add_right E N _ w1 w2)
          (fun a' c2 => by
            rw [baseModAct_pure, baseModAct_pure]
            show ((show p + q - 1 = (p - 1) + q by omega) ▸
              X1 E (X0 N X (p + q - 1)) (s (M.act v a')) (K.mul c1 c2) :
              X3 E (X0 N X ((p - 1) + q))) = _
            rw [tensorPure_ndrec_mod E N, hs_act])
          a)
      x
  · intro X n x
    change A.Obj at X
    apply tensor_eq_of_pure E (X0 M X n) (X4 E (X0 N X n))
      (fun u => X5 E (X0 N X n) (X6 E f u)
        (X22 E (X0 N X n) (X6 E g u)))
      (fun u => X5 E (X0 N X n)
        (Int.sub_add_cancel n 1 ▸ X30 E N (S u) : X3 E (X0 N X n))
        (Int.add_sub_cancel n 1 ▸ S (X30 E M u) : X3 E (X0 N X n)))
      (fun u1 u2 => by
        rw [baseChangeDgModHomFn_add, baseChangeDgModHomFn_add]
        have hneg : X22 E (X0 N X n)
            (X5 E (X0 N X n) (X6 E g u1) (X6 E g u2)) =
            X5 E (X0 N X n)
              (X22 E (X0 N X n) (X6 E g u1))
              (X22 E (X0 N X n) (X6 E g u2)) :=
          rmod_neg_add_dist (X4 E (X0 N X n)) _ _
        rw [hneg]
        exact rmod_add_swap (X4 E (X0 N X n)) _ _ _ _)
      (fun u1 u2 => by
        rw [hS_add, baseModD_add, baseModD_add, hS_add,
          tensorAdd_ndrec E (fun m => X0 N X m) (Int.sub_add_cancel n 1),
          tensorAdd_ndrec E (fun m => X0 N X m) (Int.add_sub_cancel n 1)]
        exact rmod_add_swap (X4 E (X0 N X n)) _ _ _ _)
      (fun v c => by
        have hneg : X22 E (X0 N X n) (X1 E _ (g.fn v) c) =
            X1 E _ (N.neg (g.fn v)) c :=
          (rmod_add_hom_neg (V := X0 N X n) (W := X4 E (X0 N X n))
            (fun w => X1 E _ w c)
            (fun a b => Quotient.sound (TensorRel.pure_add_left a b c)) (g.fn v)).symm
        change X5 E (X0 N X n) (X1 E _ (f.fn v) c) (X22 E _ (X1 E _ (g.fn v) c)) =
          X5 E (X0 N X n)
            (Int.sub_add_cancel n 1 ▸ X1 E (X0 N X ((n - 1) + 1)) (N.d (s v)) c :
              X3 E (X0 N X n))
            (Int.add_sub_cancel n 1 ▸ X1 E (X0 N X ((n + 1) - 1)) (s (M.d v)) c :
              X3 E (X0 N X n))
        rw [hneg,
          tensorPure_ndrec_mod E N (Int.sub_add_cancel n 1),
          tensorPure_ndrec_mod E N (Int.add_sub_cancel n 1),
          ← tensorPure_add_left E (X0 N X n) (f.fn v) (N.neg (g.fn v)) c,
          ← tensorPure_add_left E (X0 N X n) _ _ c]
        exact congrArg (fun z => X1 E (X0 N X n) z c) (hs_eq v))
      x

-- Restriction of scalars Res : DgMod (A ⊗_k K) → DgMod A
private abbrev X44 {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    (P : DgMod (X17 E A)) : DgMod A where
  Val X n := P.Val X n
  zero X n := P.zero X n
  add := P.add
  neg := P.neg
  smul r x := P.smul (E.incl r) x
  add_assoc := P.add_assoc
  add_comm := P.add_comm
  zero_add := P.zero_add
  add_neg := P.add_neg
  one_smul x := by rw [E.incl_one, P.one_smul]
  mul_smul r s x := by rw [E.incl_mul, P.mul_smul]
  smul_add r x y := P.smul_add (E.incl r) x y
  add_smul r s x := by rw [E.incl_add, P.add_smul]
  d := P.d
  d_add := P.d_add
  d_smul r x := P.d_smul (E.incl r) x
  d_d := P.d_d
  act x a := P.act x (X1 E (X2 A _ _ _) a K.one)
  act_id x := P.act_id x
  act_comp := fun {W X Y p q r} x g f => by
    have h := P.act_comp x (X1 E (X2 A X Y q) g K.one)
      (X1 E (X2 A W X r) f K.one)
    rw [h]
    change P.act x (X9 E A (X1 E (X2 A X Y q) g K.one)
      (X1 E (X2 A W X r) f K.one)) = _
    rw [baseCatComp_pure, K.one_mul]
  act_add_left x y a := P.act_add_left x y _
  act_add_right := fun {X Y p q} x a b => by
    rw [← P.act_add_right]
    exact congrArg (P.act x) (Quotient.sound (TensorRel.pure_add_left (E := E) (V := X2 A X Y q) a b K.one))
  act_smul_left r x a := P.act_smul_left (E.incl r) x _
  act_smul_right := fun {X Y p q} r x a => by
    have hp : X1 E (X2 A X Y q) (A.smul r a) K.one =
        X7 E (X2 A X Y q) (E.incl r) (X1 E (X2 A X Y q) a K.one) :=
      Quotient.sound (TensorRel.pure_smul (E := E) (V := X2 A X Y q) r a K.one)
    rw [hp]
    exact P.act_smul_right (E.incl r) x (X1 E (X2 A X Y q) a K.one)
  d_act := fun {X Y p q} x a => by
    have h := P.d_act x (X1 E (X2 A X Y q) a K.one)
    rw [h, ext_incl_ringSign E p]
    rfl

private def resDgModHom {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {P Q : DgMod (X17 E A)} (g : DgModHom P Q) :
    DgModHom (X44 E P) (X44 E Q) where
  fn x := g.fn x
  map_add x y := g.map_add x y
  map_smul r x := g.map_smul (E.incl r) x
  map_d x := g.map_d x
  map_act x a := g.map_act x (X1 E (X2 A _ _ _) a K.one)

private lemma resDgModHom_homotopy {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {P Q : DgMod (X17 E A)} {g1 g2 : DgModHom P Q} (h : DgHomotopy g1 g2) :
    DgHomotopy (resDgModHom E g1) (resDgModHom E g2) := by
  rcases h with ⟨s, hs_add, hs_smul, hs_act, hs_eq⟩
  exact ⟨s, hs_add, fun r x => hs_smul (E.incl r) x,
    fun x a => hs_act x (X1 E (X2 A _ _ _) a K.one), hs_eq⟩

private noncomputable def extFunctor {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k) :
    AddFunctor (X34 A) (X34 (X17 E A)) where
  obj M := X32 E M
  map := Quotient.lift (fun f => Quotient.mk (X11 _ _) (baseChangeDgModHom E f))
    (fun _ _ h => Quotient.sound (baseChangeDgModHom_homotopy E h))
  map_id M := congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun {X n} x => by
    change A.Obj at X
    exact tensor_eq_of_pure E (X0 M X n) (X4 E (X0 M X n))
      (fun u => X6 E (dgHomId M) u)
      (fun u => u)
      (fun a b => baseChangeDgModHomFn_add E (dgHomId M) a b)
      (fun _ _ => rfl)
      (fun _ _ => rfl)
      x))
  map_comp := fun {L M N} g f => by
    change DgMod A at L M N
    induction g using Quotient.ind with
    | _ g' =>
      induction f using Quotient.ind with
      | _ f' =>
        exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun {X n} x => by
          change A.Obj at X
          exact tensor_eq_of_pure E (X0 L X n) (X4 E (X0 N X n))
            (fun u => X6 E (X25 g' f') u)
            (fun u => X6 E g' (X6 E f' u))
            (fun a b => baseChangeDgModHomFn_add E (X25 g' f') a b)
            (fun a b => by rw [baseChangeDgModHomFn_add, baseChangeDgModHomFn_add])
            (fun _ _ => rfl)
            x))
  map_add := fun {M N} f g => by
    change DgMod A at M N
    induction f using Quotient.ind with
    | _ f' =>
      induction g using Quotient.ind with
      | _ g' =>
        exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun {X n} x => by
          change A.Obj at X
          exact tensor_eq_of_pure E (X0 M X n) (X4 E (X0 N X n))
            (fun u => X6 E (X46 f' g') u)
            (fun u => X5 E (X0 N X n) (X6 E f' u) (X6 E g' u))
            (fun a b => baseChangeDgModHomFn_add E (X46 f' g') a b)
            (fun a b => by
              rw [baseChangeDgModHomFn_add, baseChangeDgModHomFn_add]
              exact rmod_add_swap (X4 E (X0 N X n)) _ _ _ _)
            (fun v c => Quotient.sound (TensorRel.pure_add_left (E := E) (V := X0 N X n) (f'.fn v) (g'.fn v) c))
            x))
  map_zero M N := congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun {X n} x => by
    change A.Obj at X
    exact tensor_eq_of_pure E (X0 M X n) (X4 E (X0 N X n))
      (fun u => X6 E (dgHomZero M N) u)
      (fun _ => X24 E (X0 N X n))
      (fun a b => baseChangeDgModHomFn_add E (dgHomZero M N) a b)
      (fun _ _ => (Quotient.sound (TensorRel.zero_add .zero)).symm)
      (fun _ c => tensorPure_zero E (X0 N X n) c)
      x))

private noncomputable def resFunctor {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k) :
    AddFunctor (X34 (X17 E A)) (X34 A) where
  obj P := X44 E P
  map := Quotient.lift (fun g => Quotient.mk (X11 _ _) (resDgModHom E g))
    (fun _ _ h => Quotient.sound (resDgModHom_homotopy E h))
  map_id _ := congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  map_comp g f := by
    induction g using Quotient.ind with
    | _ g' =>
      induction f using Quotient.ind with
      | _ f' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  map_add f g := by
    induction f using Quotient.ind with
    | _ f' =>
      induction g using Quotient.ind with
      | _ g' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  map_zero _ _ := congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))

-- Adjunction maps on DgModHom
private def X51 {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {M : DgMod A} {P : DgMod (X17 E A)}
    (φ : DgModHom (X32 E M) P) : DgModHom M (X44 E P) where
  fn {X n} x := φ.fn (X1 E (X0 M X n) x K.one)
  map_add {X n} x y := by
    rw [← φ.map_add]
    exact congrArg φ.fn (Quotient.sound (TensorRel.pure_add_left (E := E) (V := X0 M X n) x y K.one))
  map_smul {X n} r x := by
    have hp : X1 E (X0 M X n) (M.smul r x) K.one =
        X7 E (X0 M X n) (E.incl r) (X1 E (X0 M X n) x K.one) :=
      Quotient.sound (TensorRel.pure_smul (E := E) (V := X0 M X n) r x K.one)
    rw [hp]
    exact φ.map_smul (E.incl r) (X1 E (X0 M X n) x K.one)
  map_d {X n} x := φ.map_d (X1 E (X0 M X n) x K.one)
  map_act {X Y p q} x a := by
    have hp : X1 E (X0 M X (p + q)) (M.act x a) K.one =
        X8 E M (X1 E (X0 M Y p) x K.one)
          (X1 E (X2 A X Y q) a K.one) := by
      rw [baseModAct_pure, K.one_mul]
    rw [hp]
    exact φ.map_act (X1 E (X0 M Y p) x K.one) (X1 E (X2 A X Y q) a K.one)

private lemma adjToHom_homotopy {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {M : DgMod A} {P : DgMod (X17 E A)}
    {φ1 φ2 : DgModHom (X32 E M) P} (h : DgHomotopy φ1 φ2) :
    DgHomotopy (X51 E φ1) (X51 E φ2) := by
  rcases h with ⟨s, hs_add, hs_smul, hs_act, hs_eq⟩
  refine ⟨fun {X n} x => s (X1 E (X0 M X n) x K.one), ?_, ?_, ?_, ?_⟩
  · intro X n x y
    rw [← hs_add]
    exact congrArg s (Quotient.sound (TensorRel.pure_add_left (E := E) (V := X0 M X n) x y K.one))
  · intro X n r x
    dsimp only
    have hp : X1 E (X0 M X n) (M.smul r x) K.one =
        X7 E (X0 M X n) (E.incl r) (X1 E (X0 M X n) x K.one) :=
      Quotient.sound (TensorRel.pure_smul (E := E) (V := X0 M X n) r x K.one)
    rw [hp]
    exact hs_smul (E.incl r) (X1 E (X0 M X n) x K.one)
  · intro X Y p q x a
    dsimp only
    have hp : X1 E (X0 M X (p + q)) (M.act x a) K.one =
        X8 E M (X1 E (X0 M Y p) x K.one)
          (X1 E (X2 A X Y q) a K.one) := by
      rw [baseModAct_pure, K.one_mul]
    rw [hp]
    exact hs_act (X1 E (X0 M Y p) x K.one) (X1 E (X2 A X Y q) a K.one)
  · intro X n x
    exact hs_eq (X1 E (X0 M X n) x K.one)

private def X28 {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {M : DgMod A} {P : DgMod (X17 E A)}
    (ψ : DgModHom M (X44 E P)) {X : A.Obj} {n : Int} :
    X3 E (X0 M X n) → P.Val X n :=
  X15 E (X0 M X n) (X0 P X n)
    (fun v c => P.smul c (ψ.fn v))
    (fun v1 v2 c => by dsimp only [X0]; rw [ψ.map_add, P.smul_add])
    (fun v c1 c2 => P.add_smul c1 c2 (ψ.fn v))
    (fun r v c => by
      dsimp only [X0]
      have hsm : ψ.fn (M.smul r v) = P.smul (E.incl r) (ψ.fn v) := ψ.map_smul r v
      rw [hsm, ← P.mul_smul, K.mul_comm c (E.incl r)])

private lemma adjInvHomFn_add {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {M : DgMod A} {P : DgMod (X17 E A)}
    (ψ : DgModHom M (X44 E P)) {X : A.Obj} {n : Int}
    (a b : X3 E (X0 M X n)) :
    X28 E ψ (X5 E _ a b) = P.add (X28 E ψ a) (X28 E ψ b) :=
  tensorLift_add _ _ _ _ _ _ _ a b

private def adjInvHom {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {M : DgMod A} {P : DgMod (X17 E A)}
    (ψ : DgModHom M (X44 E P)) : DgModHom (X32 E M) P where
  fn {X n} x := X28 E ψ (X := X) (n := n) x
  map_add x y := adjInvHomFn_add E ψ x y
  map_smul s x := tensorLift_smul _ _ _ _ _ _ _
    (fun s' v c => P.mul_smul s' c (ψ.fn v)) s x
  map_d {X n} x := by
    change A.Obj at X
    apply tensor_eq_of_pure E (X0 M X n) (X0 P X (n + 1))
      (fun u => X28 E ψ (X30 E M u))
      (fun u => P.d (X28 E ψ u))
      (fun a b => by rw [baseModD_add, adjInvHomFn_add])
      (fun a b => by rw [adjInvHomFn_add, P.d_add])
      (fun v c => by
        show P.smul c (ψ.fn (M.d v)) = P.d (P.smul c (ψ.fn v))
        rw [ψ.map_d, P.d_smul])
      x
  map_act {X Y p q} x a := by
    change A.Obj at X Y
    change X3 E (X2 A X Y q) at a
    apply tensor_eq_of_pure E (X0 M Y p) (X0 P X (p + q))
      (fun u => X28 E ψ (X8 E M u a))
      (fun u => P.act (X28 E ψ u) a)
      (fun u1 u2 => by rw [baseModAct_add_left, adjInvHomFn_add])
      (fun u1 u2 => by rw [adjInvHomFn_add, P.act_add_left])
      (fun v c1 => by
        apply tensor_eq_of_pure E (X2 A X Y q) (X0 P X (p + q))
          (fun w => X28 E ψ (X8 E M (X1 E _ v c1) w))
          (fun w => P.act (P.smul c1 (ψ.fn v)) w)
          (fun w1 w2 => by rw [baseModAct_add_right, adjInvHomFn_add])
          (fun w1 w2 => P.act_add_right _ w1 w2)
          (fun a' c2 => by
            rw [baseModAct_pure]
            show P.smul (K.mul c1 c2) (ψ.fn (M.act v a')) =
              P.act (P.smul c1 (ψ.fn v)) (X1 E (X2 A X Y q) a' c2)
            have ha' : X1 E (X2 A X Y q) a' c2 =
                X7 E (X2 A X Y q) c2 (X1 E (X2 A X Y q) a' K.one) := by
              show X1 E _ a' c2 = X1 E _ a' (K.mul c2 K.one)
              rw [ring_mul_one]
            rw [ha', P.act_smul_left, P.act_smul_right, ← P.mul_smul, ψ.map_act])
          a)
      x

private lemma adjInvHom_homotopy {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k}
    {M : DgMod A} {P : DgMod (X17 E A)}
    {ψ1 ψ2 : DgModHom M (X44 E P)} (h : DgHomotopy ψ1 ψ2) :
    DgHomotopy (adjInvHom E ψ1) (adjInvHom E ψ2) := by
  rcases h with ⟨t, ht_add, ht_smul, ht_act, ht_eq⟩
  let S : ∀ {X : A.Obj} {n : Int}, X3 E (X0 M X n) → P.Val X (n - 1) :=
    fun {X n} x => X15 E (X0 M X n) (X0 P X (n - 1))
      (fun v c => P.smul c (t v))
      (fun v1 v2 c => by dsimp only [X0]; rw [ht_add, P.smul_add])
      (fun v c1 c2 => P.add_smul c1 c2 (t v))
      (fun r v c => by
        dsimp only [X0]
        have hsm : t (M.smul r v) = P.smul (E.incl r) (t v) := ht_smul r v
        rw [hsm, ← P.mul_smul, K.mul_comm c (E.incl r)])
      x
  have hS_add : ∀ {X : A.Obj} {n : Int} (u1 u2 : X3 E (X0 M X n)),
      S (X5 E _ u1 u2) = P.add (S u1) (S u2) :=
    fun u1 u2 => tensorLift_add _ _ _ _ _ _ _ u1 u2
  refine ⟨fun {X n} x => S (X := X) (n := n) x, ?_, ?_, ?_, ?_⟩
  · intro X n x y; exact hS_add x y
  · intro X n s x; exact tensorLift_smul _ _ _ _ _ _ _ (fun s' v c => P.mul_smul s' c (t v)) s x
  · intro X Y p q x a
    change A.Obj at X Y
    change X3 E (X2 A X Y q) at a
    apply tensor_eq_of_pure E (X0 M Y p) (X0 P X ((p - 1) + q))
      (fun u => ((show p + q - 1 = (p - 1) + q by omega) ▸ S (X8 E M u a) : P.Val X ((p - 1) + q)))
      (fun u => P.act (S u) a)
      (fun u1 u2 => by
        rw [baseModAct_add_left, hS_add, dg_ndrec_add P])
      (fun u1 u2 => by rw [hS_add, P.act_add_left])
      (fun v c1 => by
        apply tensor_eq_of_pure E (X2 A X Y q) (X0 P X ((p - 1) + q))
          (fun w => ((show p + q - 1 = (p - 1) + q by omega) ▸ S (X8 E M (X1 E _ v c1) w) :
            P.Val X ((p - 1) + q)))
          (fun w => P.act (P.smul c1 (t v)) w)
          (fun w1 w2 => by
            rw [baseModAct_add_right, hS_add, dg_ndrec_add P])
          (fun w1 w2 => P.act_add_right _ w1 w2)
          (fun a' c2 => by
            rw [baseModAct_pure]
            show ((show p + q - 1 = (p - 1) + q by omega) ▸ P.smul (K.mul c1 c2) (t (M.act v a')) :
              P.Val X ((p - 1) + q)) =
              P.act (P.smul c1 (t v)) (X1 E (X2 A X Y q) a' c2)
            have ha' : X1 E (X2 A X Y q) a' c2 =
                X7 E (X2 A X Y q) c2 (X1 E (X2 A X Y q) a' K.one) := by
              show X1 E _ a' c2 = X1 E _ a' (K.mul c2 K.one)
              rw [ring_mul_one]
            dsimp only [Eq.ndrec] at ht_act
            rw [dg_ndrec_smul P, ht_act v a', ha', P.act_smul_left, P.act_smul_right, ← P.mul_smul])
          a)
      x
  · intro X n x
    change A.Obj at X
    apply tensor_eq_of_pure E (X0 M X n) (X0 P X n)
      (fun u => P.add (X28 E ψ1 u) (P.neg (X28 E ψ2 u)))
      (fun u => P.add (Int.sub_add_cancel n 1 ▸ P.d (S u) : P.Val X n)
                      (Int.add_sub_cancel n 1 ▸ S (X30 E M u) : P.Val X n))
      (fun u1 u2 => by
        rw [adjInvHomFn_add, adjInvHomFn_add, dg_neg_add_dist P]
        exact rmod_add_swap (X0 P X n) _ _ _ _)
      (fun u1 u2 => by
        rw [hS_add, P.d_add, baseModD_add, hS_add,
          dg_ndrec_add P (Int.sub_add_cancel n 1),
          dg_ndrec_add P (Int.add_sub_cancel n 1)]
        exact rmod_add_swap (X0 P X n) _ _ _ _)
      (fun v c => by
        change P.add (P.smul c (ψ1.fn v)) (P.neg (P.smul c (ψ2.fn v))) =
          P.add (Int.sub_add_cancel n 1 ▸ P.d (P.smul c (t v)) : P.Val X n)
                (Int.add_sub_cancel n 1 ▸ P.smul c (t (M.d v)) : P.Val X n)
        dsimp only [Eq.ndrec] at ht_eq
        have hsn : P.neg (P.smul c (ψ2.fn v)) = P.smul c (P.neg (ψ2.fn v)) :=
          (rmod_smul_neg (X0 P X n) c (ψ2.fn v)).symm
        rw [hsn, ← P.smul_add, ht_eq v, P.smul_add, P.d_smul,
          dg_ndrec_smul P (Int.sub_add_cancel n 1),
          dg_ndrec_smul P (Int.add_sub_cancel n 1)])
      x

private noncomputable def dgBaseChangeAdj {k K : CommRingData} (E : SplitRingExt k K) (A : DgCat k) :
    AddAdjunction (extFunctor E A) (resFunctor E A) where
  toFun := Quotient.lift (fun φ => Quotient.mk (X11 _ _) (X51 E φ))
    (fun _ _ h => Quotient.sound (adjToHom_homotopy E h))
  invFun := Quotient.lift (fun ψ => Quotient.mk (X11 _ _) (adjInvHom E ψ))
    (fun _ _ h => Quotient.sound (adjInvHom_homotopy E h))
  left_inv := fun {M P} f => by
    change DgMod A at M
    change DgMod (X17 E A) at P
    induction f using Quotient.ind with
    | _ φ =>
      exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun {X n} x => by
        change A.Obj at X
        exact tensor_eq_of_pure E (X0 M X n) (X0 P X n)
          (fun u => X28 E (X51 E φ) u)
          (fun u => φ.fn u)
          (fun a b => adjInvHomFn_add E (X51 E φ) a b)
          (fun a b => φ.map_add a b)
          (fun v c => by
            show P.smul c (φ.fn (X1 E (X0 M X n) v K.one)) =
              φ.fn (X1 E (X0 M X n) v c)
            have h1 : φ.fn (X7 E (X0 M X n) c (X1 E (X0 M X n) v K.one)) =
                P.smul c (φ.fn (X1 E (X0 M X n) v K.one)) :=
              φ.map_smul c (X1 E (X0 M X n) v K.one)
            have h2 : X7 E (X0 M X n) c (X1 E (X0 M X n) v K.one) =
                X1 E (X0 M X n) v c := by
              show X1 E _ v (K.mul c K.one) = X1 E _ v c
              rw [ring_mul_one]
            exact h1.symm.trans (congrArg φ.fn h2))
          x))
  right_inv := fun {M P} g => by
    induction g using Quotient.ind with
    | _ ψ =>
      exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun {X n} x => by
        show P.smul K.one (ψ.fn x) = ψ.fn x
        exact P.one_smul (ψ.fn x)))
  toFun_add f g := by
    induction f using Quotient.ind with
    | _ φ1 =>
      induction g using Quotient.ind with
      | _ φ2 => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  toFun_zero := congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  toFun_nat_right h f := by
    induction h using Quotient.ind with
    | _ h' =>
      induction f using Quotient.ind with
      | _ f' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))
  toFun_nat_left f g := by
    induction f using Quotient.ind with
    | _ f' =>
      induction g using Quotient.ind with
      | _ g' => exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun _ => rfl))

-- Natural retraction ρ_M : Res(M ⊗_k K) → M
private def X27 {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k} (M : DgMod A)
    {X : A.Obj} {n : Int} : X3 E (X0 M X n) → M.Val X n :=
  X15 E (X0 M X n) (X0 M X n)
    (fun v c => M.smul (E.retr c) v)
    (fun v1 v2 c => M.smul_add (E.retr c) v1 v2)
    (fun v c1 c2 => by dsimp only [X0]; rw [E.retr_add, M.add_smul])
    (fun r v c => by
      dsimp only [X0]
      rw [E.retr_smul, ← M.mul_smul, k.mul_comm (E.retr c) r, M.mul_smul])

private lemma dgRetrHomFn_add {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k} (M : DgMod A)
    {X : A.Obj} {n : Int} (a b : X3 E (X0 M X n)) :
    X27 E M (X5 E _ a b) = M.add (X27 E M a) (X27 E M b) :=
  tensorLift_add _ _ _ _ _ _ _ a b

private def dgRetrHom {k K : CommRingData} (E : SplitRingExt k K) {A : DgCat k} (M : DgMod A) :
    DgModHom (X44 E (X32 E M)) M where
  fn {X n} x := X27 E M x
  map_add x y := dgRetrHomFn_add E M x y
  map_smul {X n} r x := by
    apply tensor_eq_of_pure E (X0 M X n) (X0 M X n)
      (fun u => X27 E M (X7 E (X0 M X n) (E.incl r) u))
      (fun u => M.smul r (X27 E M u))
      (fun a b => by rw [tensorSmul_add, dgRetrHomFn_add])
      (fun a b => by rw [dgRetrHomFn_add, M.smul_add])
      (fun v c => by
        show M.smul (E.retr (K.mul (E.incl r) c)) v = M.smul r (M.smul (E.retr c) v)
        rw [E.retr_smul, M.mul_smul])
      x
  map_d {X n} x := by
    apply tensor_eq_of_pure E (X0 M X n) (X0 M X (n + 1))
      (fun u => X27 E M (X30 E M u))
      (fun u => M.d (X27 E M u))
      (fun a b => by rw [baseModD_add, dgRetrHomFn_add])
      (fun a b => by rw [dgRetrHomFn_add, M.d_add])
      (fun v c => by
        show M.smul (E.retr c) (M.d v) = M.d (M.smul (E.retr c) v)
        rw [M.d_smul])
      x
  map_act {X Y p q} x a := by
    apply tensor_eq_of_pure E (X0 M Y p) (X0 M X (p + q))
      (fun u => X27 E M (X8 E M u (X1 E (X2 A X Y q) a K.one)))
      (fun u => M.act (X27 E M u) a)
      (fun u1 u2 => by rw [baseModAct_add_left, dgRetrHomFn_add])
      (fun u1 u2 => by rw [dgRetrHomFn_add, M.act_add_left])
      (fun v c => by
        rw [baseModAct_pure, ring_mul_one]
        show M.smul (E.retr c) (M.act v a) = M.act (M.smul (E.retr c) v) a
        rw [M.act_smul_left])
      x

private noncomputable def dgBaseChangeRetr {k K : CommRingData} (E : SplitRingExt k K)
    (A : DgCat k) : NaturalRetraction (dgBaseChangeAdj E A) where
  retr M := Quotient.mk (X11 _ _) (dgRetrHom E M)
  retr_unit M := congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun {X n} x => by
    show M.smul (E.retr K.one) x = x
    rw [E.retr_one, M.one_smul]))
  retr_nat {M N} f := by
    change DgMod A at M N
    induction f using Quotient.ind with
    | _ f' =>
      exact congrArg (Quotient.mk _) (dgHom_eq_of_fn (fun {X n} x =>
        tensor_eq_of_pure E (X0 M X n) (X0 N X n)
          (fun u => X27 E N (X6 E f' u))
          (fun u => f'.fn (X27 E M u))
          (fun a b => by rw [baseChangeDgModHomFn_add, dgRetrHomFn_add])
          (fun a b => by rw [dgRetrHomFn_add, f'.map_add])
          (fun v c => by
            show N.smul (E.retr c) (f'.fn v) = f'.fn (M.smul (E.retr c) v)
            rw [f'.map_smul])
          x))

private noncomputable def mkDgBaseChangeData {k K : CommRingData} (E : SplitRingExt k K)
    (A : DgCat k) : DgBaseChangeData E A where
  catK := X17 E A
  homA := mkHomotopyCatData A
  homAK := mkHomotopyCatData (X17 E A)
  ext := extFunctor E A
  res := resFunctor E A
  adj := dgBaseChangeAdj E A
  retr := dgBaseChangeRetr E A

-- ============================================================================
-- Part 5: Non-Vacuity Witness (Field Extension F_2 ↪ F_4 & Compact DG-Module)
-- ============================================================================

private abbrev f2Ring : CommRingData where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg x := x
  mul := and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

private lemma f2Ring_isField : IsFieldRing f2Ring := by
  refine ⟨by intro h; exact Bool.noConfusion h, ?_⟩
  intro x hx
  cases x
  · exact False.elim (hx rfl)
  · exact ⟨true, rfl⟩

private def f4Add (x y : Bool × Bool) : Bool × Bool :=
  (xor x.1 y.1, xor x.2 y.2)

private def f4Mul (x y : Bool × Bool) : Bool × Bool :=
  (xor (and x.1 y.1) (and x.2 y.2),
   xor (xor (and x.1 y.2) (and x.2 y.1)) (and x.2 y.2))

private def f4Ring : CommRingData where
  Carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add := f4Add
  neg x := x
  mul := f4Mul
  add_assoc a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  add_comm a b := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  zero_add a := by
    cases a with | mk a1 a2 =>
    cases a1 <;> cases a2 <;> rfl
  add_neg a := by
    cases a with | mk a1 a2 =>
    cases a1 <;> cases a2 <;> rfl
  mul_assoc a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_comm a b := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  one_mul a := by
    cases a with | mk a1 a2 =>
    cases a1 <;> cases a2 <;> rfl
  left_distrib a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

private lemma f4Ring_isField : IsFieldRing f4Ring := by
  refine ⟨by intro h; injection h with h1 _; exact Bool.noConfusion h1, ?_⟩
  intro x hx
  cases x with
  | mk a b =>
    cases a <;> cases b
    · exact False.elim (hx rfl)
    · exact ⟨(true, true), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(false, true), rfl⟩

private def f2ToF4 : SplitRingExt f2Ring f4Ring where
  incl a := (a, false)
  incl_zero := rfl
  incl_one := rfl
  incl_add a b := by cases a <;> cases b <;> rfl
  incl_mul a b := by cases a <;> cases b <;> rfl
  retr x := x.1
  retr_add x y := by
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  retr_smul a x := by
    cases x with | mk x1 x2 =>
    cases a <;> cases x1 <;> cases x2 <;> rfl
  retr_one := rfl

private lemma f2ToF4_not_surj : ∃ y : f4Ring.Carrier, ∀ x : f2Ring.Carrier, f2ToF4.incl x ≠ y := by
  refine ⟨(false, true), ?_⟩
  intro x h
  injection h with _ h2
  exact Bool.noConfusion h2

-- 1-object dg-category over F_2 concentrated in degree 0
private abbrev F2Deg (n : Int) : Type := if n = 0 then Bool else PUnit

private def X19 (n : Int) : F2Deg n := by
  dsimp only [F2Deg]; split
  · exact false
  · exact PUnit.unit

private def f2DegAdd {n : Int} : F2Deg n → F2Deg n → F2Deg n := by
  dsimp only [F2Deg]; split
  · exact xor
  · exact fun _ _ => PUnit.unit

private def f2DegSmul {n : Int} (r : Bool) : F2Deg n → F2Deg n := by
  dsimp only [F2Deg]; split
  · exact and r
  · exact fun _ => PUnit.unit

private def X40 {p q : Int} (x : F2Deg p) (y : F2Deg q) : F2Deg (p + q) :=
  if hp : p = 0 then
    if hq : q = 0 then
      (show (0 : Int) + 0 = p + q by omega) ▸ (and (hp ▸ x : F2Deg 0) (hq ▸ y : F2Deg 0) : F2Deg (0 + 0))
    else X19 (p + q)
  else X19 (p + q)

private lemma f2Deg_eq_of_ne {n : Int} (hn : n ≠ 0) (x y : F2Deg n) : x = y := by
  revert x y
  dsimp only [F2Deg]
  rw [if_neg hn]
  intro x y; cases x; cases y; rfl

private lemma f2DegZero_ndrec {m n : Int} (h : m = n) :
    (Eq.ndrec (X19 m) h : F2Deg n) = X19 n := by
  cases h; rfl

private lemma f2DegMul_eq_zero_of_ne_left {p q : Int} (hp : p ≠ 0) (x : F2Deg p) (y : F2Deg q) :
    X40 x y = X19 (p + q) := by
  dsimp only [X40]
  rw [dif_neg hp]

private lemma f2DegMul_eq_zero_of_ne_right {p q : Int} (hq : q ≠ 0) (x : F2Deg p) (y : F2Deg q) :
    X40 x y = X19 (p + q) := by
  dsimp only [X40]
  split
  · rfl
  · rfl

private lemma f2DegZero_add_zero {n : Int} : f2DegAdd (X19 n) (X19 n) = X19 n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · exact f2Deg_eq_of_ne hn _ _

private lemma f2DegSmul_zero {n : Int} (r : Bool) : f2DegSmul r (X19 n) = X19 n := by
  by_cases hn : n = 0
  · subst hn; cases r <;> rfl
  · exact f2Deg_eq_of_ne hn _ _

private abbrev f2DgCat : DgCat f2Ring where
  Obj := PUnit
  Hom _ _ n := F2Deg n
  zero _ _ n := X19 n
  add := f2DegAdd
  neg x := x
  smul := f2DegSmul
  add_assoc {X Y n} f g h := by
    by_cases hn : n = 0
    · subst hn; cases f <;> cases g <;> cases h <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  add_comm {X Y n} f g := by
    by_cases hn : n = 0
    · subst hn; cases f <;> cases g <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  zero_add {X Y n} f := by
    by_cases hn : n = 0
    · subst hn; cases f <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  add_neg {X Y n} f := by
    by_cases hn : n = 0
    · subst hn; cases f <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  one_smul {X Y n} f := by
    by_cases hn : n = 0
    · subst hn; cases f <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  mul_smul {X Y n} r s f := by
    by_cases hn : n = 0
    · subst hn; cases r <;> cases s <;> cases f <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  smul_add {X Y n} r f g := by
    by_cases hn : n = 0
    · subst hn; cases r <;> cases f <;> cases g <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  add_smul {X Y n} r s f := by
    by_cases hn : n = 0
    · subst hn; cases r <;> cases s <;> cases f <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  d {_ _ n} _ := X19 (n + 1)
  d_add {_ _ n} _ _ := f2DegZero_add_zero.symm
  d_smul {_ _ n} r _ := (f2DegSmul_zero r).symm
  d_d _ := rfl
  id _ := (true : F2Deg 0)
  d_id _ := rfl
  comp := X40
  id_comp {_ _ n} f := by
    by_cases hn : n = 0
    · subst hn; cases f <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  comp_id {_ _ n} f := by
    by_cases hn : n = 0
    · subst hn; cases f <;> rfl
    · exact f2Deg_eq_of_ne hn _ _
  comp_assoc {_ _ _ _ p q r} h g f := by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · by_cases hr : r = 0
        · subst hp; subst hq; subst hr
          cases h <;> cases g <;> cases f <;> rfl
        · rw [f2DegMul_eq_zero_of_ne_right hr, f2DegMul_eq_zero_of_ne_right (by omega : q + r ≠ 0),
            f2DegZero_ndrec (Int.add_assoc p q r)]
      · by_cases hr : r = 0
        · rw [f2DegMul_eq_zero_of_ne_left (by omega : p + q ≠ 0), f2DegMul_eq_zero_of_ne_right (by omega : q + r ≠ 0),
            f2DegZero_ndrec (Int.add_assoc p q r)]
        · rw [f2DegMul_eq_zero_of_ne_right hr]
          by_cases hqr : q + r = 0
          · rw [f2DegMul_eq_zero_of_ne_left hq]
            have hz : X40 h (X19 (q + r)) = X19 (p + (q + r)) := by
              subst hp; rw [hqr]; cases h <;> rfl
            rw [hz, f2DegZero_ndrec (Int.add_assoc p q r)]
          · rw [f2DegMul_eq_zero_of_ne_right hqr, f2DegZero_ndrec (Int.add_assoc p q r)]
    · rw [f2DegMul_eq_zero_of_ne_left hp]
      by_cases hr : r = 0
      · by_cases hpq : p + q = 0
        · rw [f2DegMul_eq_zero_of_ne_left hp]
          have hz : X40 (X19 (p + q)) f = X19 ((p + q) + r) := by
            subst hr; rw [hpq]; cases f <;> rfl
          rw [hz, f2DegZero_ndrec (Int.add_assoc p q r)]
        · rw [f2DegMul_eq_zero_of_ne_left hpq, f2DegMul_eq_zero_of_ne_left hp,
            f2DegZero_ndrec (Int.add_assoc p q r)]
      · rw [f2DegMul_eq_zero_of_ne_right hr, f2DegMul_eq_zero_of_ne_left hp,
          f2DegZero_ndrec (Int.add_assoc p q r)]
  comp_add_left {_ _ _ p q} g1 g2 f := by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp; subst hq; cases g1 <;> cases g2 <;> cases f <;> rfl
      · rw [f2DegMul_eq_zero_of_ne_right hq, f2DegMul_eq_zero_of_ne_right hq,
          f2DegMul_eq_zero_of_ne_right hq, f2DegZero_add_zero]
    · rw [f2DegMul_eq_zero_of_ne_left hp, f2DegMul_eq_zero_of_ne_left hp,
        f2DegMul_eq_zero_of_ne_left hp, f2DegZero_add_zero]
  comp_add_right {_ _ _ p q} g f1 f2 := by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp; subst hq; cases g <;> cases f1 <;> cases f2 <;> rfl
      · rw [f2DegMul_eq_zero_of_ne_right hq, f2DegMul_eq_zero_of_ne_right hq,
          f2DegMul_eq_zero_of_ne_right hq, f2DegZero_add_zero]
    · rw [f2DegMul_eq_zero_of_ne_left hp, f2DegMul_eq_zero_of_ne_left hp,
        f2DegMul_eq_zero_of_ne_left hp, f2DegZero_add_zero]
  comp_smul_left {_ _ _ p q} r g f := by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp; subst hq; cases r <;> cases g <;> cases f <;> rfl
      · rw [f2DegMul_eq_zero_of_ne_right hq, f2DegMul_eq_zero_of_ne_right hq, f2DegSmul_zero]
    · rw [f2DegMul_eq_zero_of_ne_left hp, f2DegMul_eq_zero_of_ne_left hp, f2DegSmul_zero]
  comp_smul_right {_ _ _ p q} r g f := by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp; subst hq; cases r <;> cases g <;> cases f <;> rfl
      · rw [f2DegMul_eq_zero_of_ne_right hq, f2DegMul_eq_zero_of_ne_right hq, f2DegSmul_zero]
    · rw [f2DegMul_eq_zero_of_ne_left hp, f2DegMul_eq_zero_of_ne_left hp, f2DegSmul_zero]
  d_comp {_ _ _ p q} g f := by
    by_cases hpq1 : p + q + 1 = 0
    · have h1 : X40 (X19 (p + 1)) f = X19 (p + 1 + q) := by
        by_cases hq : q = 0
        · have hp1 : p + 1 = 0 := by omega
          subst hq; revert f; rw [hp1]; intro f; cases f <;> rfl
        · exact f2DegMul_eq_zero_of_ne_right hq _ _
      have h2 : X40 g (X19 (q + 1)) = X19 (p + (q + 1)) := by
        by_cases hp : p = 0
        · have hq1 : q + 1 = 0 := by omega
          subst hp; revert g; rw [hq1]; intro g; cases g <;> rfl
        · exact f2DegMul_eq_zero_of_ne_left hp _ _
      rw [h1, h2,
        f2DegZero_ndrec (Int.add_right_comm p 1 q),
        f2DegZero_ndrec (Int.add_assoc p q 1).symm,
        f2DegSmul_zero, f2DegZero_add_zero]
    · exact f2Deg_eq_of_ne hpq1 _ _

-- Representable dg-module over f2DgCat
private abbrev f2RepMod : DgMod f2DgCat where
  Val _ n := F2Deg n
  zero _ n := X19 n
  add := f2DegAdd
  neg x := x
  smul := f2DegSmul
  add_assoc := f2DgCat.add_assoc (X := PUnit.unit) (Y := PUnit.unit)
  add_comm := f2DgCat.add_comm (X := PUnit.unit) (Y := PUnit.unit)
  zero_add := f2DgCat.zero_add (X := PUnit.unit) (Y := PUnit.unit)
  add_neg := f2DgCat.add_neg (X := PUnit.unit) (Y := PUnit.unit)
  one_smul := f2DgCat.one_smul (X := PUnit.unit) (Y := PUnit.unit)
  mul_smul := f2DgCat.mul_smul (X := PUnit.unit) (Y := PUnit.unit)
  smul_add := f2DgCat.smul_add (X := PUnit.unit) (Y := PUnit.unit)
  add_smul := f2DgCat.add_smul (X := PUnit.unit) (Y := PUnit.unit)
  d {_ n} _ := X19 (n + 1)
  d_add := f2DgCat.d_add (X := PUnit.unit) (Y := PUnit.unit)
  d_smul := f2DgCat.d_smul (X := PUnit.unit) (Y := PUnit.unit)
  d_d := f2DgCat.d_d (X := PUnit.unit) (Y := PUnit.unit)
  act := X40
  act_id := f2DgCat.comp_id (X := PUnit.unit) (Y := PUnit.unit)
  act_comp := f2DgCat.comp_assoc (W := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit)
  act_add_left := f2DgCat.comp_add_left (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit)
  act_add_right := f2DgCat.comp_add_right (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit)
  act_smul_left := f2DgCat.comp_smul_left (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit)
  act_smul_right := f2DgCat.comp_smul_right (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit)
  d_act := f2DgCat.d_comp (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit)

private def f2RepHomOfCycle (N : DgMod f2DgCat) (x0 : N.Val PUnit.unit 0)
    (hx0 : N.d x0 = N.zero PUnit.unit (0 + 1)) : DgModHom f2RepMod N where
  fn {X n} v :=
    if hn : n = 0 then
      hn.symm ▸ (Bool.casesOn (hn ▸ v : F2Deg 0) (N.zero PUnit.unit 0) x0)
    else N.zero X n
  map_add {X n} u v := by
    cases X
    by_cases hn : n = 0
    · subst hn
      dsimp only [dif_pos]
      cases (u : Bool) <;> cases (v : Bool)
      · exact (N.zero_add _).symm
      · exact (N.zero_add _).symm
      · exact (rmod_add_zero (X0 N PUnit.unit 0) x0).symm
      · have h2 : N.add x0 x0 = N.zero PUnit.unit 0 := by
          have hsm : N.smul (f2Ring.add true true) x0 = N.add (N.smul true x0) (N.smul true x0) :=
            N.add_smul true true x0
          rw [N.one_smul] at hsm
          rw [← hsm]
          exact rmod_zero_smul (X0 N PUnit.unit 0) x0
        exact h2.symm
    · simp only [dif_neg hn]
      exact (N.zero_add _).symm
  map_smul {X n} r v := by
    cases X
    by_cases hn : n = 0
    · subst hn
      dsimp only [dif_pos]
      cases r <;> cases (v : Bool)
      · exact (rmod_smul_zero (X0 N PUnit.unit 0) false).symm
      · exact (rmod_zero_smul (X0 N PUnit.unit 0) x0).symm
      · exact (rmod_smul_zero (X0 N PUnit.unit 0) true).symm
      · exact (N.one_smul x0).symm
    · simp only [dif_neg hn]
      exact (rmod_smul_zero (X0 N PUnit.unit n) r).symm
  map_d {X n} v := by
    cases X
    by_cases hn : n = 0
    · subst hn
      have h1 : (0 : Int) + 1 ≠ 0 := by omega
      simp only [dif_neg h1]
      cases (v : Bool)
      · exact (rmod_add_hom_zero (V := X0 N PUnit.unit 0) (W := X0 N PUnit.unit 1) N.d N.d_add).symm
      · exact hx0.symm
    · by_cases hn1 : n + 1 = 0
      · have hnm1 : n = -1 := by omega
        subst hnm1
        simp only [dif_neg hn]
        exact (rmod_add_hom_zero (V := X0 N PUnit.unit (-1)) (W := X0 N PUnit.unit (-1 + 1)) N.d N.d_add).symm
      · simp only [dif_neg hn1, dif_neg hn]
        exact (rmod_add_hom_zero (V := X0 N PUnit.unit n) (W := X0 N PUnit.unit (n + 1)) N.d N.d_add).symm
  map_act {X Y p q} x a := by
    cases X; cases Y
    by_cases hp : p = 0
    · subst hp
      by_cases hq : q = 0
      · subst hq
        dsimp only [dif_pos]
        cases (x : Bool) <;> cases (a : Bool)
        · exact (rmod_add_hom_zero (V := X0 N PUnit.unit 0) (W := X0 N PUnit.unit 0)
            (fun y => N.act (X := PUnit.unit) (Y := PUnit.unit) (p := 0) (q := 0) y (false : F2Deg 0))
            (fun y z => N.act_add_left (X := PUnit.unit) (Y := PUnit.unit) (p := 0) (q := 0) y z (false : F2Deg 0))).symm
        · exact (rmod_add_hom_zero (V := X0 N PUnit.unit 0) (W := X0 N PUnit.unit 0)
            (fun y => N.act (X := PUnit.unit) (Y := PUnit.unit) (p := 0) (q := 0) y (true : F2Deg 0))
            (fun y z => N.act_add_left (X := PUnit.unit) (Y := PUnit.unit) (p := 0) (q := 0) y z (true : F2Deg 0))).symm
        · exact (rmod_add_hom_zero (V := X2 f2DgCat PUnit.unit PUnit.unit 0) (W := X0 N PUnit.unit 0)
            (fun b => N.act (X := PUnit.unit) (Y := PUnit.unit) (p := 0) (q := 0) x0 b)
            (fun b1 b2 => N.act_add_right (X := PUnit.unit) (Y := PUnit.unit) (p := 0) (q := 0) x0 b1 b2)).symm
        · exact (N.act_id x0).symm
      · have hpq : (0 : Int) + q ≠ 0 := by omega
        simp only [dif_neg hpq]
        have ha : a = f2DgCat.zero PUnit.unit PUnit.unit q := f2Deg_eq_of_ne hq a _
        rw [ha]
        cases (x : Bool)
        · exact (rmod_add_hom_zero (V := X0 N PUnit.unit 0) (W := X0 N PUnit.unit (0 + q))
            (fun y => N.act y _) (fun y z => N.act_add_left y z _)).symm
        · exact (rmod_add_hom_zero (V := X2 f2DgCat PUnit.unit PUnit.unit q)
            (W := X0 N PUnit.unit (0 + q))
            (fun b => N.act x0 b) (fun b1 b2 => N.act_add_right x0 b1 b2)).symm
    · have h0 : N.act (N.zero PUnit.unit p) a = N.zero PUnit.unit (p + q) :=
        rmod_add_hom_zero (V := X0 N PUnit.unit p) (W := X0 N PUnit.unit (p + q))
          (fun y => N.act y a) (fun y z => N.act_add_left y z a)
      by_cases hpq : p + q = 0
      · have hq : q = -p := by omega
        subst hq
        simp only [dif_neg hp, h0]
        have hmul : X40 x a = X19 (p + -p) := f2DegMul_eq_zero_of_ne_left hp x a
        rw [hmul]
        have h00 : p + -p = 0 := by omega
        rw [dif_pos h00]
        have hz : ∀ (m : Int) (hm : m = 0),
            (hm.symm ▸ (Bool.casesOn (hm ▸ X19 m : F2Deg 0) (N.zero PUnit.unit 0) x0) : N.Val PUnit.unit m) =
              N.zero PUnit.unit m := by
          intro m hm; subst hm; rfl
        exact hz (p + -p) h00
      · simp only [dif_neg hpq, dif_neg hp, h0]

private lemma f2RepMod_hom_ext {N : DgMod f2DgCat} {f g : DgModHom f2RepMod N}
    (h : f.fn (X := PUnit.unit) (n := 0) (true : F2Deg 0) = g.fn (X := PUnit.unit) (n := 0) (true : F2Deg 0)) :
    f = g := by
  apply dgHom_eq_of_fn
  intro X n v
  cases X
  by_cases hn : n = 0
  · subst hn
    cases (v : Bool)
    · have hf0 : f.fn (X := PUnit.unit) (n := 0) (f2RepMod.zero PUnit.unit 0) = N.zero PUnit.unit 0 :=
        rmod_add_hom_zero (V := X0 f2RepMod PUnit.unit 0) (W := X0 N PUnit.unit 0)
          (fun (u : f2RepMod.Val PUnit.unit 0) => f.fn (X := PUnit.unit) (n := 0) u)
          (fun (u w : f2RepMod.Val PUnit.unit 0) => f.map_add (X := PUnit.unit) (n := 0) u w)
      have hg0 : g.fn (X := PUnit.unit) (n := 0) (f2RepMod.zero PUnit.unit 0) = N.zero PUnit.unit 0 :=
        rmod_add_hom_zero (V := X0 f2RepMod PUnit.unit 0) (W := X0 N PUnit.unit 0)
          (fun (u : f2RepMod.Val PUnit.unit 0) => g.fn (X := PUnit.unit) (n := 0) u)
          (fun (u w : f2RepMod.Val PUnit.unit 0) => g.map_add (X := PUnit.unit) (n := 0) u w)
      exact hf0.trans hg0.symm
    · exact h
  · have hv : v = f2RepMod.zero PUnit.unit n := f2Deg_eq_of_ne hn v _
    rw [hv]
    have hf0 : f.fn (X := PUnit.unit) (n := n) (f2RepMod.zero PUnit.unit n) = N.zero PUnit.unit n :=
      rmod_add_hom_zero (V := X0 f2RepMod PUnit.unit n) (W := X0 N PUnit.unit n)
        (fun (u : f2RepMod.Val PUnit.unit n) => f.fn (X := PUnit.unit) (n := n) u)
        (fun (u w : f2RepMod.Val PUnit.unit n) => f.map_add (X := PUnit.unit) (n := n) u w)
    have hg0 : g.fn (X := PUnit.unit) (n := n) (f2RepMod.zero PUnit.unit n) = N.zero PUnit.unit n :=
      rmod_add_hom_zero (V := X0 f2RepMod PUnit.unit n) (W := X0 N PUnit.unit n)
        (fun (u : f2RepMod.Val PUnit.unit n) => g.fn (X := PUnit.unit) (n := n) u)
        (fun (u w : f2RepMod.Val PUnit.unit n) => g.map_add (X := PUnit.unit) (n := n) u w)
    exact hf0.trans hg0.symm

-- Coordinate projection for DirectSum using Classical.decEq
private noncomputable def X16 {R : CommRingData} {I : Type} (V : I → RMod R) (i : I) :
    X20 V → (V i).Val := by
  classical
  exact X33 V (V i)
    (fun j x => if h : j = i then h ▸ x else (V i).zero)
    (fun j x y => by
      split
      · rename_i h; subst h; rfl
      · exact ((V i).zero_add _).symm)

private lemma sumProj_inj_self {R : CommRingData} {I : Type} (V : I → RMod R) (i : I) (x : (V i).Val) :
    X16 V i (X12 V i x) = x := by
  classical
  change (if h : i = i then h ▸ x else (V i).zero) = x
  rw [dif_pos rfl]

private lemma sumProj_inj_ne {R : CommRingData} {I : Type} (V : I → RMod R) {i j : I} (hne : j ≠ i)
    (x : (V j).Val) :
    X16 V i (X12 V j x) = (V i).zero := by
  classical
  change (if h : j = i then h ▸ x else (V i).zero) = (V i).zero
  rw [dif_neg hne]

private def X49 {I : Type} {V : I → Type} : X37 I V → List I
  | .zero => []
  | .inj i _ => [i]
  | .add a b => X49 a ++ X49 b
  | .neg a => X49 a

private noncomputable def X45 {I : Type} : List I → List I
  | [] => []
  | x :: xs =>
    let r := X45 xs
    haveI : Decidable (x ∈ r) := Classical.propDecidable _
    if x ∈ r then r else x :: r

private lemma mem_dedupList {I : Type} (l : List I) (x : I) : x ∈ X45 l ↔ x ∈ l := by
  classical
  induction l with
  | nil => simp [X45]
  | cons a as ih =>
    dsimp only [X45]
    split
    · rename_i h
      simp only [List.mem_cons]
      constructor
      · intro hx; exact Or.inr (ih.mp hx)
      · rintro (rfl | hx)
        · exact h
        · exact ih.mpr hx
    · simp only [List.mem_cons]
      constructor
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr (ih.mp hx)
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr hx)

private lemma nodup_dedupList {I : Type} (l : List I) : (X45 l).Nodup := by
  classical
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    dsimp only [X45]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, ih⟩

private lemma foldr_sumZero {R : CommRingData} {I : Type} (V : I → RMod R) (l : List I) :
    l.foldr (fun i acc => X14 V (X12 V i (V i).zero) acc) (X23 V) = X23 V := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    dsimp only [List.foldr]
    have hz : X12 V i (V i).zero = X23 V :=
      rmod_add_hom_zero (V := V i) (W := X18 V) (X12 V i)
        (fun a b => Quotient.sound (SumRel.inj_add i a b))
    rw [hz, ih]
    exact (X18 V).zero_add (X23 V)

private lemma foldr_sumInj_single {R : CommRingData} {I : Type} (V : I → RMod R)
    (k : I) (v : (V k).Val) (l : List I) (hnd : l.Nodup) (hk : k ∈ l) :
    l.foldr (fun i acc => X14 V (X12 V i (X16 V i (X12 V k v))) acc) (X23 V) =
      X12 V k v := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hk)
  | cons a as ih =>
    dsimp only [List.foldr]
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_as⟩
    rcases List.mem_cons.mp hk with rfl | hk_as
    · rw [sumProj_inj_self]
      have hrest : as.foldr (fun i acc => X14 V (X12 V i (X16 V i (X12 V k v))) acc) (X23 V) =
          X23 V := by
        clear ih hnd hk
        induction as with
        | nil => rfl
        | cons b bs ihb =>
          dsimp only [List.foldr]
          have hne : k ≠ b := fun heq => ha_not (List.mem_cons.mpr (Or.inl heq))
          have hk_bs : k ∉ bs := fun h => ha_not (List.mem_cons.mpr (Or.inr h))
          rw [sumProj_inj_ne V hne]
          have hz : X12 V b (V b).zero = X23 V :=
            rmod_add_hom_zero (V := V b) (W := X18 V) (X12 V b)
              (fun x y => Quotient.sound (SumRel.inj_add b x y))
          rw [hz, ihb (List.nodup_cons.mp hnd_as).2 hk_bs]
          exact (X18 V).zero_add (X23 V)
      rw [hrest]
      exact rmod_add_zero (X18 V) (X12 V k v)
    · have hne : k ≠ a := fun heq => ha_not (heq ▸ hk_as)
      rw [sumProj_inj_ne V hne]
      have hz : X12 V a (V a).zero = X23 V :=
        rmod_add_hom_zero (V := V a) (W := X18 V) (X12 V a)
          (fun x y => Quotient.sound (SumRel.inj_add a x y))
      rw [hz, ih hnd_as hk_as]
      exact (X18 V).zero_add (X12 V k v)

private lemma sumExpr_eq_foldr_proj {R : CommRingData} {I : Type} (V : I → RMod R)
    (e : X37 I (fun i => (V i).Val)) (l : List I) (hnd : l.Nodup)
    (hsub : ∀ j ∈ X49 e, j ∈ l) :
    Quotient.mk (X10 V) e =
      l.foldr (fun i acc => X14 V (X12 V i (X16 V i (Quotient.mk (X10 V) e))) acc) (X23 V) := by
  induction e with
  | zero =>
    have h0 : ∀ i, X16 V i (X23 V) = (V i).zero := fun _ => rfl
    change X23 V = l.foldr (fun i acc => X14 V (X12 V i (X16 V i (X23 V))) acc) (X23 V)
    have hfun : (fun i acc => X14 V (X12 V i (X16 V i (X23 V))) acc) =
        (fun i acc => X14 V (X12 V i (V i).zero) acc) := by
      funext i acc; rw [h0]
    rw [hfun]
    exact (foldr_sumZero V l).symm
  | inj k v =>
    exact (foldr_sumInj_single V k v l hnd (hsub k (List.mem_cons.mpr (Or.inl rfl)))).symm
  | add a b iha ihb =>
    have ha := iha (fun j hj => hsub j (List.mem_append.mpr (Or.inl hj)))
    have hb := ihb (fun j hj => hsub j (List.mem_append.mpr (Or.inr hj)))
    change X14 V (Quotient.mk (X10 V) a) (Quotient.mk (X10 V) b) = _
    rw [ha, hb]
    clear ha hb iha ihb hsub hnd
    induction l with
    | nil => exact (X18 V).zero_add (X23 V)
    | cons i is ih =>
      dsimp only [List.foldr]
      have hp : X16 V i (Quotient.mk (X10 V) (a.add b)) =
          (V i).add (X16 V i (Quotient.mk (X10 V) a)) (X16 V i (Quotient.mk (X10 V) b)) :=
        sumLift_add V (V i) _ _ (Quotient.mk (X10 V) a) (Quotient.mk (X10 V) b)
      have hinj_add : X12 V i ((V i).add (X16 V i (Quotient.mk (X10 V) a))
          (X16 V i (Quotient.mk (X10 V) b))) =
          X14 V (X12 V i (X16 V i (Quotient.mk (X10 V) a)))
                   (X12 V i (X16 V i (Quotient.mk (X10 V) b))) :=
        Quotient.sound (SumRel.inj_add (V := V) i _ _)
      rw [hp, hinj_add, ← ih]
      exact rmod_add_swap (X18 V)
        (X12 V i (X16 V i (Quotient.mk (X10 V) a)))
        (is.foldr (fun i acc => X14 V (X12 V i (X16 V i (Quotient.mk (X10 V) a))) acc) (X23 V))
        (X12 V i (X16 V i (Quotient.mk (X10 V) b)))
        (is.foldr (fun i acc => X14 V (X12 V i (X16 V i (Quotient.mk (X10 V) b))) acc) (X23 V))
  | neg a iha =>
    have ha := iha hsub
    change X42 V (Quotient.mk (X10 V) a) = _
    rw [ha]
    clear ha iha hsub hnd
    induction l with
    | nil => exact rmod_neg_zero (X18 V)
    | cons i is ih =>
      dsimp only [List.foldr]
      have hp : X16 V i (Quotient.mk (X10 V) a.neg) =
          (V i).neg (X16 V i (Quotient.mk (X10 V) a)) :=
        sumLift_neg V (V i) _ _ (Quotient.mk (X10 V) a)
      have hinj_neg : X12 V i ((V i).neg (X16 V i (Quotient.mk (X10 V) a))) =
          X42 V (X12 V i (X16 V i (Quotient.mk (X10 V) a))) :=
        rmod_add_hom_neg (V := V i) (W := X18 V) (X12 V i)
          (fun x y => Quotient.sound (SumRel.inj_add i x y)) _
      rw [hp, hinj_neg, ← ih]
      exact rmod_neg_add_dist (X18 V) (X12 V i (X16 V i (Quotient.mk (X10 V) a)))
        (is.foldr (fun i acc => X14 V (X12 V i (X16 V i (Quotient.mk (X10 V) a))) acc) (X23 V))

private lemma sumProj_add {R : CommRingData} {I : Type} (V : I → RMod R) (i : I)
    (a b : X20 V) : X16 V i (X14 V a b) = (V i).add (X16 V i a) (X16 V i b) := by
  classical
  exact sumLift_add V (V i) _ _ a b

private lemma sumProj_dgCoprodD {R : CommRingData} {A : DgCat R} {I : Type}
    (N : I → DgMod A) (i : I) {X : A.Obj} {n : Int}
    (u : (X41 N).Val X n) :
    X16 (fun j => X0 (N j) X (n + 1)) i (X31 N u) =
      (N i).d (X16 (fun j => X0 (N j) X n) i u) := by
  apply sum_eq_of_inj (fun j => X0 (N j) X n) (X0 (N i) X (n + 1))
    (fun w => X16 (fun j => X0 (N j) X (n + 1)) i (X31 N w))
    (fun w => (N i).d (X16 (fun j => X0 (N j) X n) i w))
    (fun a b => by rw [dgCoprodD_add, sumProj_add])
    (fun a b => by rw [sumProj_add, (N i).d_add])
    (fun j v => by
      classical
      by_cases h : j = i
      · subst h
        change X16 (fun k => X0 (N k) X (n + 1)) j (X12 _ j ((N j).d v)) =
          (N j).d (X16 (fun k => X0 (N k) X n) j (X12 _ j v))
        rw [sumProj_inj_self, sumProj_inj_self]
      · change X16 (fun k => X0 (N k) X (n + 1)) i (X12 _ j ((N j).d v)) =
          (N i).d (X16 (fun k => X0 (N k) X n) i (X12 _ j v))
        rw [sumProj_inj_ne _ h, sumProj_inj_ne _ h]
        exact (rmod_add_hom_zero (V := X0 (N i) X n) (W := X0 (N i) X (n + 1))
          (N i).d (N i).d_add).symm)
    u

private lemma f2RepMod_compact : IsCompact (X34 f2DgCat) f2RepMod := by
  intro I N h
  change I → DgMod f2DgCat at N
  induction h using Quotient.ind with
  | _ f =>
    change DgModHom f2RepMod (X41 N) at f
    let val0 : (X41 N).Val PUnit.unit 0 := f.fn (X := PUnit.unit) (n := 0) (true : F2Deg 0)
    have hcycle_all : ∀ i : I,
        (N i).d (X16 (fun j => X0 (N j) PUnit.unit 0) i val0) = (N i).zero PUnit.unit (0 + 1) := by
      intro i
      rw [← sumProj_dgCoprodD N i val0]
      have hd0 : X31 N val0 = (X41 N).zero PUnit.unit (0 + 1) := by
        change (X41 N).d (f.fn (X := PUnit.unit) (n := 0) (true : F2Deg 0)) = _
        rw [← f.map_d]
        exact rmod_add_hom_zero (V := X0 f2RepMod PUnit.unit 1)
          (W := X0 (X41 N) PUnit.unit 1)
          (fun (u : f2RepMod.Val PUnit.unit 1) => f.fn (X := PUnit.unit) (n := 1) u)
          (fun (u w : f2RepMod.Val PUnit.unit 1) => f.map_add (X := PUnit.unit) (n := 1) u w)
      rw [hd0]
      rfl
    have hex : ∃ e : X37 I (fun i => (N i).Val PUnit.unit 0),
        Quotient.mk (X10 (fun i => X0 (N i) PUnit.unit 0)) e = val0 :=
      Quotient.exists_rep val0
    rcases hex with ⟨e, he⟩
    let l : List I := X45 (X49 e)
    let L : List (Σ i : I, (X34 f2DgCat).Hom f2RepMod (N i)) :=
      l.map (fun i => ⟨i, Quotient.mk (X11 _ _)
        (f2RepHomOfCycle (N i) (X16 (fun j => X0 (N j) PUnit.unit 0) i val0) (hcycle_all i))⟩)
    refine ⟨L, ?_⟩
    have hfold_hom : finiteSum (C := X34 f2DgCat) N L =
        Quotient.mk (X11 _ _)
          (l.foldr (fun i acc => X46 (X25 (dgInj N i)
            (f2RepHomOfCycle (N i) (X16 (fun j => X0 (N j) PUnit.unit 0) i val0) (hcycle_all i))) acc)
            (dgHomZero f2RepMod (X41 N))) := by
      dsimp only [L, finiteSum]
      clear he
      induction l with
      | nil => rfl
      | cons i is ih =>
        dsimp only [List.map, List.foldr]
        rw [ih]
        rfl
    rw [hfold_hom]
    apply congrArg (Quotient.mk (X11 _ _))
    apply f2RepMod_hom_ext
    have heq := sumExpr_eq_foldr_proj (fun i => X0 (N i) PUnit.unit 0) e l
      (nodup_dedupList _) (fun j hj => (mem_dedupList _ j).mpr hj)
    rw [he] at heq
    refine heq.trans ?_
    clear heq he
    induction l with
    | nil => rfl
    | cons i is ih =>
      dsimp only [List.foldr, X46, X25, dgInj, f2RepHomOfCycle]
      rw [ih]
      rfl

private lemma f2RepMod_nontrivial :
    (X34 f2DgCat).id f2RepMod ≠ (X34 f2DgCat).zero f2RepMod f2RepMod := by
  intro h
  rcases Quotient.exact h with ⟨s, hs_add, _, _, hs_eq⟩
  have h0 := hs_eq (X := PUnit.unit) (n := 0) (true : F2Deg 0)
  have hd_zero : Eq.ndrec (f2RepMod.d (s (X := PUnit.unit) (n := 0) (true : F2Deg 0))) (Int.sub_add_cancel 0 1) =
      (false : F2Deg 0) :=
    f2DegZero_ndrec (Int.sub_add_cancel 0 1)
  have hs_zero : s (X := PUnit.unit) (n := 0 + 1) (f2RepMod.d (X := PUnit.unit) (n := 0) (true : F2Deg 0)) =
      X19 ((0 + 1) - 1) :=
    rmod_add_hom_zero (V := X0 f2RepMod PUnit.unit (0 + 1))
      (W := X0 f2RepMod PUnit.unit ((0 + 1) - 1))
      (fun (u : f2RepMod.Val PUnit.unit (0 + 1)) => s (X := PUnit.unit) (n := 0 + 1) u)
      (fun (u w : f2RepMod.Val PUnit.unit (0 + 1)) => hs_add (X := PUnit.unit) (n := 0 + 1) u w)
  rw [hd_zero, hs_zero, f2DegZero_ndrec (Int.add_sub_cancel 0 1)] at h0
  exact Bool.noConfusion h0

end OMA.P_mo_404136

theorem OMA.solution : type_of% @OMA.S_mo_404136.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.P_mo_404136.compact_descent
  · intro k K E A
    refine ⟨OMA.P_mo_404136.mkDgBaseChangeData E A, ?_⟩
    intro M hM
    exact OMA.P_mo_404136.compact_descent
      (OMA.P_mo_404136.mkDgBaseChangeData E A).homA.cat
      (OMA.P_mo_404136.mkDgBaseChangeData E A).homAK.cat
      (OMA.P_mo_404136.mkDgBaseChangeData E A).ext
      (OMA.P_mo_404136.mkDgBaseChangeData E A).res
      (OMA.P_mo_404136.mkDgBaseChangeData E A).adj
      (OMA.P_mo_404136.mkDgBaseChangeData E A).retr
      M hM
  · exact ⟨OMA.P_mo_404136.f2Ring, OMA.P_mo_404136.f4Ring, OMA.P_mo_404136.f2ToF4,
      OMA.P_mo_404136.f2DgCat, OMA.P_mo_404136.mkDgBaseChangeData OMA.P_mo_404136.f2ToF4 OMA.P_mo_404136.f2DgCat,
      OMA.P_mo_404136.f2Ring_isField, OMA.P_mo_404136.f4Ring_isField, OMA.P_mo_404136.f2ToF4_not_surj,
      OMA.P_mo_404136.f2RepMod, OMA.P_mo_404136.f2RepMod_compact, OMA.P_mo_404136.f2RepMod_nontrivial⟩
