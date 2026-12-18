import OMAStatements.S_mo_120251

open OMA.S_mo_120251
namespace CechProof
noncomputable section
variable {X Y Z : Type} {A : AbGroup X} {B : AbGroup Y} {D : AbGroup Z}

def Lin (A : AbGroup X) (B : AbGroup Y) (f : X → Y) :=
  ∀ x y, f (A.add x y) = B.add (f x) (f y)

lemma az (A : AbGroup X) (x) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

lemma nz (A : AbGroup X) : A.neg A.zero = A.zero := by
  simpa only [A.zero_add] using A.add_neg_cancel A.zero

lemma sub (A : AbGroup X) (x y) : A.add x (A.neg y) = A.zero ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun t => A.add t y) h
    rwa [A.add_assoc, A.add_comm (A.neg y), A.add_neg_cancel, az, A.zero_add] at e
  · rintro rfl
    exact A.add_neg_cancel _

lemma solve (A : AbGroup X) {x y z} (h : A.add x y = z) : x = A.add z (A.neg y) := by
  rw [← h, A.add_assoc, A.add_neg_cancel, az]

lemma Lin.zero {f : X → Y} (h : Lin A B f) : f A.zero = B.zero := by
  have e := h A.zero A.zero
  rw [A.zero_add] at e
  exact (solve B e.symm).trans (B.add_neg_cancel _)

lemma Lin.neg {f : X → Y} (h : Lin A B f) (x) : f (A.neg x) = B.neg (f x) := by
  have e := h x (A.neg x)
  rw [A.add_neg_cancel, h.zero, B.add_comm] at e
  exact (solve B e.symm).trans (B.zero_add _)

lemma Lin.comp {f : X → Y} {g : Y → Z} (hg : Lin B D g) (hf : Lin A B f) :
    Lin A D (fun x => g (f x)) := by
  intro x y
  dsimp only
  rw [hf, hg]

lemma mix (A : AbGroup X) (a b c d) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b, A.add_assoc c, ← A.add_assoc]

lemma negLin (A : AbGroup X) : Lin A A A.neg := by
  intro x y
  have h : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_comm, mix, A.add_neg_cancel, A.add_neg_cancel, A.zero_add]
  exact ((solve A h).trans (A.zero_add _)).symm

lemma Lin.plus {f g : X → Y} (hf : Lin A B f) (hg : Lin A B g) :
    Lin A B (fun x => B.add (f x) (g x)) := by
  intro x y
  dsimp only
  rw [hf, hg, mix]

lemma Lin.inj {f : X → Y} (hf : Lin A B f)
    (h : ∀ x, f x = B.zero → x = A.zero) : Function.Injective f := by
  intro x y e
  apply (sub A _ _).mp
  apply h
  rw [hf, hf.neg, e, B.add_neg_cancel]

def alt (A : AbGroup X) {n : Nat} (u : Fin n → X) :=
  abFinSum A (fun i => abSign A i.val (u i))

lemma Lin.alt {f : X → Y} (h : Lin A B f) {n} (u : Fin n → X) :
    f (alt A u) = alt B (fun i => f (u i)) := by
  unfold CechProof.alt abFinSum
  suffices ∀ k (e : k ≤ n),
      f (abFinSumAux A k n e (fun i => abSign A i.val (u i))) =
      abFinSumAux B k n e (fun i => abSign B i.val (f (u i))) from this n (Nat.le_refl _)
  intro k e
  induction k with
  | zero => exact h.zero
  | succ k ih =>
    dsimp only [abFinSumAux]
    rw [h, ih]
    unfold abSign
    split <;> simp only [h.neg]

lemma altS (A : AbGroup X) {n} (u : Fin (n+1) → X) :
    alt A u = A.add (u 0) (A.neg (alt A (fun i : Fin n => u i.succ))) := by
  unfold alt abFinSum
  suffices ∀ k (e : k ≤ n),
      abFinSumAux A (k+1) (n+1) (Nat.succ_le_succ e) (fun i => abSign A i.val (u i)) =
      A.add (u 0) (A.neg (abFinSumAux A k n e (fun i => abSign A i.val (u i.succ)))) from
    this n (Nat.le_refl _)
  intro k e
  induction k with
  | zero => change A.add A.zero (u 0) = A.add _ (A.neg A.zero)
            rw [A.zero_add, nz, az]
  | succ k ih =>
    rw [abFinSumAux, ih (Nat.le_of_succ_le e), abFinSumAux.eq_2 A n,
      negLin A, A.add_assoc]
    have nn (x : X) : A.neg (A.neg x) = x := by
      exact ((solve A (show A.add x (A.neg x) = A.zero from A.add_neg_cancel x)).trans
        (A.zero_add _)).symm
    unfold abSign
    dsimp only
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_neg (by omega)]
      rfl
    · rw [if_neg h, if_pos (by omega), nn]
      rfl

lemma altLin (A : AbGroup X) (B : AbGroup Y) {n} (f : Fin n → X → Y)
    (h : ∀ i, Lin A B (f i)) : Lin A B (fun x => alt B (fun i => f i x)) := by
  induction n with
  | zero => exact fun _ _ => (B.zero_add B.zero).symm
  | succ n ih =>
    simp only [altS B (n := n)]
    exact (h 0).plus ((negLin B).comp (ih (fun i => f i.succ) (fun i => h _)))

lemma altCancel (A : AbGroup X) {n} (g : Fin (n+1) → Fin n → X)
    (h : ∀ (i : Fin (n+1)) (j : Fin n) (e : i.val ≤ j.val),
      g i j = g j.succ ⟨i.val, by omega⟩) :
    alt A (fun i => alt A (g i)) = A.zero := by
  induction n with
  | zero => rw [altS]; exact (A.zero_add _).trans (nz A)
  | succ n ih =>
    rw [altS]
    apply (sub A _ _).mpr
    have e := ih (fun i j => g i.succ j.succ)
      (fun i j hij => h i.succ j.succ (Nat.succ_le_succ hij))
    have step (i : Fin (n+1)) : alt A (g i.succ) =
        A.add (g 0 i) (A.neg (alt A (fun j : Fin n => g i.succ j.succ))) := by
      rw [altS, h 0 i (Nat.zero_le _)]
      rfl
    simp only [step]
    let H : AbGroup (Fin (n+1) → X) := {
      zero := fun _ => A.zero
      add := fun a b i => A.add (a i) (b i)
      neg := fun a i => A.neg (a i)
      add_assoc := fun _ _ _ => funext fun _ => A.add_assoc _ _ _
      add_comm := fun _ _ => funext fun _ => A.add_comm _ _
      zero_add := fun _ => funext fun _ => A.zero_add _
      add_neg_cancel := fun _ => funext fun _ => A.add_neg_cancel _ }
    have l : Lin H A (alt A) :=
      altLin H A (fun i x => x i) (fun _ _ _ => rfl)
    let v := fun i : Fin (n+1) => alt A (fun j : Fin n => g i.succ j.succ)
    change alt A (g 0) = alt A (H.add (g 0) (H.neg v))
    rw [l, l.neg, show alt A v = A.zero from e, nz, az]

abbrev FG := freeAbGroup
def gen (x : X) : FreeAb X := Quot.mk freeAbRel [(1,x)]

lemma liftGen (A : AbGroup X) (f : Y → X) (x) : freeAbLift A f (gen x) = f x := by
  change A.add (A.add A.zero (f x)) A.zero = _
  rw [A.zero_add, az]

lemma mapGen (f : X → Y) (x) : freeAbMap f (gen x) = gen (f x) :=
  liftGen (FG Y) (fun y => gen (f y)) x

lemma liftLin (A : AbGroup X) (f : Y → X) : Lin (FG Y) A (freeAbLift A f) := by
  intro x y
  induction x using Quot.ind with | _ l =>
  induction y using Quot.ind with | _ m =>
  change freeAbEvalRaw A f (l ++ m) = A.add (freeAbEvalRaw A f l) (freeAbEvalRaw A f m)
  induction l with
  | nil => exact (A.zero_add _).symm
  | cons p l ih =>
    cases p
    rw [List.cons_append, freeAbEvalRaw, freeAbEvalRaw, ih, A.add_assoc]

lemma mapLin (f : X → Y) : Lin (FG X) (FG Y) (freeAbMap f) :=
  liftLin _ _

lemma freeInd (P : FreeAb X → Prop) (hz : P (FG X).zero)
    (hg : ∀ x, P (gen x))
    (ha : ∀ x y, P x → P y → P ((FG X).add x y))
    (hn : ∀ x, P x → P ((FG X).neg x)) (z) : P z := by
  have hc (x : X) (c : Int) : P (Quot.mk freeAbRel [(c,x)]) := by
    have hu (n : Nat) : P (Quot.mk freeAbRel [(Int.ofNat n,x)]) := by
      induction n with
      | zero =>
        have e : Quot.mk freeAbRel [(Int.ofNat 0,x)] = (FG X).zero := by
          apply Quot.sound
          intro y
          simp only [freeAbCoeff]
          split <;> rfl
        rwa [e]
      | succ n ih =>
        have e : Quot.mk freeAbRel [(Int.ofNat (n+1),x)] =
            (FG X).add (Quot.mk freeAbRel [(Int.ofNat n,x)]) (gen x) := by
          apply Quot.sound
          intro y
          simp only [List.cons_append, List.nil_append, freeAbCoeff]
          split <;> rfl
        rw [e]
        exact ha _ _ ih (hg _)
    cases c with
    | ofNat n => exact hu n
    | negSucc n => exact hn _ (hu (n+1))
  induction z using Quot.ind with | _ l =>
  induction l with
  | nil => exact hz
  | cons p l ih => exact ha _ _ (hc p.2 p.1) ih

lemma agree {f g : FreeAb X → Y} (hf : Lin (FG X) B f) (hg : Lin (FG X) B g)
    (h : ∀ x, f (gen x) = g (gen x)) (z) : f z = g z := by
  apply freeInd (fun t => f t = g t) _ h _ _ z
  · rw [hf.zero, hg.zero]
  · intro x y a b
    rw [hf, hg, a, b]
  · intro x a
    rw [hf.neg, hg.neg, a]

lemma mapComp (g : Y → Z) (f : X → Y) (z) :
    freeAbMap g (freeAbMap f z) = freeAbMap (fun x => g (f x)) z :=
  agree ((mapLin g).comp (mapLin f)) (mapLin _) (by
    intro x
    rw [mapGen, mapGen, mapGen]) z

variable {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)

def L : Nat → Presheaf C
  | 0 => G
  | n+1 => cechNerve f n

def face : (n : Nat) → Fin (n+1) → PresheafHom (L f (n+1)) (L f n)
  | 0, _ => cechAug f
  | n+1, i => cechFace f n i

abbrev chains (n) (U) := FreeAb ((L f n).sec U)

def bd : (n : Nat) → (U : C.Obj) → chains f (n+1) U → chains f n U
  | 0 => freeAbCechAug f
  | n+1 => freeAbCechDiff f n

lemma bdAlt (n U z) : bd f n U z =
    alt (FG _) (fun i => freeAbMap ((face f n i).app U) z) := by
  cases n with
  | zero => rw [altS, show ∀ v : Fin 0 → chains f 0 U, alt (FG _) v = (FG _).zero from
               fun _ => rfl, nz, az]
            rfl
  | succ => rfl

lemma bdLin (n U) : Lin (FG _) (FG _) (bd f n U) := by
  simp only [show bd f n U = _ from funext (bdAlt f n U)]
  exact altLin _ _ (fun i => freeAbMap ((face f n i).app U)) (fun _ => mapLin _)

lemma bdGen (n U x) : bd f n U (gen x) =
    alt (FG _) (fun i => gen ((face f n i).app U x)) := by
  simp only [bdAlt, mapGen]

lemma homExt {a b : PresheafHom F G} (h : ∀ U x, a.app U x = b.app U x) : a = b := by
  have e : a.app = b.app := funext fun U => funext (h U)
  cases a
  cases b
  cases e
  rfl

lemma faces (n) (i : Fin (n+2)) (j : Fin (n+1)) (h : i.val ≤ j.val) :
    preComp (face f n j) (face f (n+1) i) =
    preComp (face f n ⟨i.val, by omega⟩) (face f (n+1) j.succ) := by
  apply homExt
  intro U x
  cases n with
  | zero => exact x.property _ _
  | succ n =>
    apply Subtype.ext
    funext k
    dsimp only [preComp, face, cechFace]
    apply congrArg x.val
    apply Fin.ext
    unfold skipIdx
    simp only [Fin.val_succ]
    repeat' split
    all_goals simp only at * <;> omega

lemma square (n U z) : bd f n U (bd f (n+1) U z) = (FG _).zero := by
  refine agree ((bdLin f n U).comp (bdLin f (n+1) U))
    (g := fun _ => (FG _).zero) (fun _ _ => ((FG _).zero_add _).symm) ?_ z
  intro x
  rw [bdGen, (bdLin f n U).alt]
  simp only [bdGen]
  apply altCancel (FG _) (fun i j =>
    gen ((face f n j).app U ((face f (n+1) i).app U x)))
  intro i j h
  exact congrArg (fun t => gen (t.app U x)) (faces f n i j h)

def liftOne (U : C.Obj) (y : G.sec U) (h : ∃ a, f.app U a = y) :
    (L f 1).sec U := ⟨fun _ => Classical.choose h, fun _ _ => rfl⟩

def cone (n U) (x : (L f (n+1)).sec U) : (L f (n+2)).sec U := by
  let y := f.app U (x.val 0)
  let a := Classical.choose (show ∃ a, f.app U a = y from ⟨_, rfl⟩)
  have ha : f.app U a = y := Classical.choose_spec (show ∃ a, f.app U a = y from ⟨_, rfl⟩)
  let t : Fin (n+2) → F.sec U := Fin.cases a x.val
  have ht (i) : f.app U (t i) = y := by
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact x.property i 0
  exact ⟨t, fun i j => (ht i).trans (ht j).symm⟩

def s (U : C.Obj) : (n : Nat) → (L f n).sec U → chains f (n+1) U
  | 0, y => by
    classical
    exact if h : ∃ a, f.app U a = y then gen (liftOne f U y h) else (FG _).zero
  | n+1, x => gen (cone f n U x)

lemma faceZero (n U x) : (face f (n+1) 0).app U (cone f n U x) = x := by
  apply Subtype.ext
  funext k
  change (cone f n U x).val (skipIdx 0 k) = _
  unfold skipIdx
  rw [if_neg (by change ¬ k.val < 0; omega)]
  rfl

lemma faceSucc (n U x) (i : Fin (n+1)) :
    gen ((face f (n+1) i.succ).app U (cone f n U x)) =
    s f U n ((face f n i).app U x) := by
  cases n with
  | zero =>
    have e : ∃ a, f.app U a = (face f 0 i).app U x := ⟨x.val 0, rfl⟩
    rw [s, dif_pos e]
    apply congrArg gen
    apply Subtype.ext
    funext k
    have hk : k = 0 := Fin.ext (by exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt))
    rw [hk]
    change (cone f 0 U x).val (skipIdx i.succ 0) = _
    rw [skipIdx, if_pos (by change 0 < i.val+1; omega)]
    rfl
  | succ n =>
    rw [s]
    apply congrArg gen
    apply Subtype.ext
    funext k
    change (cone f (n+1) U x).val (skipIdx i.succ k) = _
    cases k using Fin.cases with
    | zero =>
      rw [skipIdx, if_pos (by change 0 < i.val+1; omega)]
      have eq : ∀ (y z : G.sec U) (hy : ∃ a, f.app U a = y) (hz : ∃ a, f.app U a = z),
          y = z → Classical.choose hy = Classical.choose hz := by
        rintro y _ _ _ rfl
        rfl
      exact eq _ _ _ _ (x.property 0 (skipIdx i 0))
    | succ k =>
      have e : skipIdx i.succ k.succ = (skipIdx i k).succ := by
        simp only [skipIdx, Fin.val_succ, Nat.succ_lt_succ_iff]
        split <;> rfl
      rw [e]
      rfl

lemma exactBd (n U z) (hz : bd f n U z = (FG _).zero) :
    ∃ w, bd f (n+1) U w = z := by
  let H := fun k => freeAbLift (FG _) (s f U k)
  have l (k) : Lin (FG _) (FG _) (H k) := liftLin _ _
  have hom : (FG _).add (bd f (n+1) U (H (n+1) z)) (H n (bd f n U z)) = z := by
    refine agree (((bdLin f (n+1) U).comp (l (n+1))).plus
      ((l n).comp (bdLin f n U))) (g := id) (fun _ _ => rfl) ?_ z
    intro x
    have he (k y) : H k (gen y) = s f U k y := liftGen _ _ _
    rw [he, s, bdGen, altS, faceZero, bdGen, (l n).alt]
    simp only [faceSucc, he, id]
    rw [(FG _).add_assoc, (FG _).add_comm ((FG _).neg _), (FG _).add_neg_cancel, az]
  rw [hz, (l n).zero, az] at hom
  exact ⟨_, hom⟩

def freeP (T : Presheaf C) : AbPresheaf C where
  toPSh := {
    sec := fun U => FreeAb (T.sec U)
    res := fun h => freeAbMap (T.res h)
    res_id := fun U => agree (mapLin _) (g := id) (fun _ _ => rfl)
      (fun x => by rw [mapGen, T.res_id]; rfl)
    res_comp := fun g h x => by
      rw [mapComp, show T.res (C.comp g h) = _ from funext (T.res_comp g h)] }
  ab := fun _ => FG _
  res_add := fun h => mapLin _

def boundary (n) : AbPresheafHom (freeP (L f (n+1))) (freeP (L f n)) where
  toHom := {
    app := bd f n
    nat := fun {U V} h z => by
      change chains f (n+1) U at z
      change bd f n V (freeAbMap _ z) = freeAbMap _ (bd f n U z)
      rw [bdAlt, bdAlt, (mapLin _).alt]
      congr 1
      funext i
      rw [mapComp, mapComp, show (fun x => (face f n i).app V ((L f _).res h x)) = _
        from funext ((face f n i).nat h)] }
  app_add := bdLin f n

variable {J : GrothTop C}

lemma covAnd {U} (S T R : Sieve C U) (hs : J.Cov U S) (ht : J.Cov U T)
    (e : ∀ {V} (h : C.Hom V U), S.mem h → T.mem h → R.mem h) : J.Cov U R := by
  apply J.trans S R hs
  intro V h hh
  apply J.trans _ _ (J.stab T h ht)
  intro W g hg
  have a := e (C.comp g h) (S.down_closed h g hh) hg
  have eq : sievePullback (sievePullback R h) g = maxSieve C W := by
    have m : ∀ {Z} (k : C.Hom Z W), (sievePullback (sievePullback R h) g).mem k := by
      intro Z k
      change R.mem (C.comp (C.comp k g) h)
      rw [C.comp_assoc]
      exact R.down_closed _ _ a
    generalize sievePullback (sievePullback R h) g = Q at *
    cases Q
    unfold maxSieve
    congr 1
    funext Z k
    exact propext ⟨fun _ => trivial, fun _ => m k⟩
  rw [eq]
  exact J.max_cov _

lemma localAug (hf : IsLocallySurjective J f) (U) (z : FreeAb (G.sec U)) :
    J.Cov U (imgSieve (boundary f 0).toHom z) := by
  let S := fun z : FreeAb (G.sec U) => imgSieve (boundary f 0).toHom z
  change J.Cov U (S z)
  induction z using freeInd with
  | hz =>
    apply covAnd _ _ _ (J.max_cov U) (J.max_cov U)
    intro V h _ _
    exact ⟨(FG _).zero, ((bdLin f 0 V).zero).trans (mapLin (G.res h)).zero.symm⟩
  | hg x =>
    apply covAnd _ _ _ (hf U x) (J.max_cov U)
    rintro V h ⟨a, ha⟩ _
    refine ⟨gen ⟨fun _ => a, fun _ _ => rfl⟩, ?_⟩
    change freeAbMap ((cechAug f).app V) (gen ⟨fun _ => a, fun _ _ => rfl⟩) = freeAbMap (G.res h) (gen x)
    rw [mapGen, ← ha]
    exact mapGen ((cechAug f).app V) ⟨fun _ => a, fun _ _ => rfl⟩
  | ha x y hx hy =>
    apply covAnd _ _ _ hx hy
    rintro V h ⟨a, ea⟩ ⟨b, eb⟩
    exact ⟨(FG _).add a b, ((bdLin f 0 V) a b).trans
      ((congrArg₂ (FG _).add ea eb).trans (mapLin (G.res h) x y).symm)⟩
  | hn x hx =>
    apply covAnd _ _ _ hx hx
    rintro V h ⟨a, ea⟩ _
    exact ⟨(FG _).neg a, ((bdLin f 0 V).neg a).trans
      ((congrArg (FG _).neg ea).trans ((mapLin (G.res h)).neg x).symm)⟩

lemma localBd (J : GrothTop C) (n U z) (hz : bd f n U z = (FG _).zero) :
    ∃ S : Sieve C U, J.Cov U S ∧ ∀ V (h : C.Hom V U), S.mem h →
      ∃ w, bd f (n+1) V w = freeAbMap ((L f (n+1)).res h) z := by
  obtain ⟨w, rfl⟩ := exactBd f n U z hz
  exact ⟨_, J.max_cov U, fun _ h _ =>
    ⟨_, (boundary f (n+1)).toHom.nat h w⟩⟩

variable {M N I : AbPresheaf C}

lemma linApp (g : AbPresheafHom M N) (U) :
    Lin (M.ab U) (N.ab U) (g.toHom.app U) := g.app_add U

def graph (d : AbPresheafHom M N) (t : AbPresheafHom M I) : AbPresheaf C where
  toPSh := {
    sec := fun U => {p : N.toPSh.sec U × I.toPSh.sec U //
      ∃ x, d.toHom.app U x = p.1 ∧ t.toHom.app U x = p.2}
    res := fun {U V} h p => ⟨(N.toPSh.res h p.val.1, I.toPSh.res h p.val.2), by
      obtain ⟨x, e, a⟩ := p.property
      exact ⟨M.toPSh.res h x, by rw [d.toHom.nat, e], by rw [t.toHom.nat, a]⟩⟩
    res_id := fun U p => Subtype.ext (Prod.ext (N.toPSh.res_id _ _) (I.toPSh.res_id _ _))
    res_comp := fun g h p => Subtype.ext (Prod.ext (N.toPSh.res_comp g h _)
      (I.toPSh.res_comp g h _)) }
  ab := fun U => {
    zero := ⟨((N.ab U).zero, (I.ab U).zero), (M.ab U).zero,
      (linApp d U).zero, (linApp t U).zero⟩
    add := fun p q => ⟨((N.ab U).add p.val.1 q.val.1, (I.ab U).add p.val.2 q.val.2), by
      obtain ⟨x, e, a⟩ := p.property
      obtain ⟨y, b, c⟩ := q.property
      exact ⟨(M.ab U).add x y, by rw [d.app_add, e, b], by rw [t.app_add, a, c]⟩⟩
    neg := fun p => ⟨((N.ab U).neg p.val.1, (I.ab U).neg p.val.2), by
      obtain ⟨x, e, a⟩ := p.property
      exact ⟨(M.ab U).neg x, by rw [(linApp d U).neg, e], by rw [(linApp t U).neg, a]⟩⟩
    add_assoc := fun _ _ _ => Subtype.ext (Prod.ext ((N.ab U).add_assoc _ _ _)
      ((I.ab U).add_assoc _ _ _))
    add_comm := fun _ _ => Subtype.ext (Prod.ext ((N.ab U).add_comm _ _)
      ((I.ab U).add_comm _ _))
    zero_add := fun _ => Subtype.ext (Prod.ext ((N.ab U).zero_add _) ((I.ab U).zero_add _))
    add_neg_cancel := fun _ => Subtype.ext (Prod.ext ((N.ab U).add_neg_cancel _)
      ((I.ab U).add_neg_cancel _)) }
  res_add := fun h _ _ => Subtype.ext (Prod.ext (N.res_add h _ _) (I.res_add h _ _))

lemma extend (hi : IsInjectiveAbSheaf J I) (d : AbPresheafHom M N) (t : AbPresheafHom M I)
    (h : ∀ U x, d.toHom.app U x = (N.ab U).zero → t.toHom.app U x = (I.ab U).zero) :
    ∃ b : AbPresheafHom N I, ∀ U x, b.toHom.app U (d.toHom.app U x) = t.toHom.app U x := by
  let l : AbPresheafHom (graph d t) N :=
    ⟨⟨fun _ p => p.val.1, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  let r : AbPresheafHom (graph d t) I :=
    ⟨⟨fun _ p => p.val.2, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  have inj (U) : Function.Injective (l.toHom.app U) := by
    apply (linApp l U).inj
    intro p hp
    apply Subtype.ext
    apply Prod.ext hp
    obtain ⟨x, e, a⟩ := p.property
    exact a.symm.trans (h U x (e.trans hp))
  obtain ⟨b, hb⟩ := hi.2 _ _ l (fun U _ _ e => inj U e) r
  exact ⟨b, fun U x => hb U ⟨(_, _), x, rfl, rfl⟩⟩

def ev {T : Presheaf C} (t : PresheafHom T I.toPSh) : AbPresheafHom (freeP T) I where
  toHom := {
    app := fun U => freeAbLift (I.ab U) (t.app U)
    nat := fun {U V} h => by
      have l : Lin (I.ab U) (I.ab V) (I.toPSh.res h) := I.res_add h
      refine agree ((liftLin (I.ab V) (t.app V)).comp (mapLin (T.res h)))
        (l.comp (liftLin (I.ab U) (t.app U))) ?_
      intro x
      dsimp only [freeP]
      rw [mapGen, liftGen, liftGen, t.nat] }
  app_add := fun _ => liftLin _ _

lemma evGen {T : Presheaf C} (t : PresheafHom T I.toPSh) (U x) :
    (ev t).toHom.app U (gen x) = t.app U x := liftGen _ _ _

def dual (n) (t : PresheafHom (L f n) I.toPSh) :=
  alt (homAbGroup (L f (n+1)) I) (fun i => preComp t (face f n i))

lemma dualZero (t : PresheafHom G I.toPSh) : dual f 0 t = preComp t (cechAug f) := by
  unfold dual
  rw [altS, show ∀ v : Fin 0 → _, alt (homAbGroup (L f 1) I) v =
    (homAbGroup (L f 1) I).zero from fun _ => rfl, nz, az]
  rfl

lemma pairing (n) (t : PresheafHom (L f n) I.toPSh) (U x) :
    (ev t).toHom.app U (bd f n U (gen x)) = (dual f n t).app U x := by
  have l : Lin (homAbGroup (L f (n+1)) I) (I.ab U)
      (fun a => a.app U x) := fun _ _ => rfl
  unfold dual
  erw [bdGen, (linApp (ev t) U).alt]
  exact (congrArg (alt (I.ab U)) (funext fun i => evGen t U ((face f n i).app U x))).trans
    (l.alt (fun i => preComp t (face f n i))).symm

lemma row (hi : IsInjectiveAbSheaf J I) (n) (t : PresheafHom (L f (n+1)) I.toPSh)
    (ht : dual f (n+1) t = (homAbGroup _ I).zero) :
    ∃ a : PresheafHom (L f n) I.toPSh, dual f n a = t := by
  have kill (U z) (hz : bd f n U z = (FG _).zero) :
      (ev t).toHom.app U z = (I.ab U).zero := by
    obtain ⟨w, rfl⟩ := exactBd f n U z hz
    refine agree ((linApp (ev t) U).comp (bdLin f (n+1) U))
      (g := fun _ => (I.ab U).zero) (fun _ _ => ((I.ab U).zero_add _).symm) ?_ w
    intro x
    rw [pairing, ht]
    rfl
  obtain ⟨b, hb⟩ := extend hi (boundary f n) (ev t) kill
  let a : PresheafHom (L f n) I.toPSh := {
    app := fun U x => b.toHom.app U (gen x)
    nat := fun {U V} h x => (congrArg (b.toHom.app V) (mapGen ((L f n).res h) x).symm).trans
      (b.toHom.nat h (gen x)) }
  refine ⟨a, homExt ?_⟩
  intro U x
  rw [← pairing]
  exact (agree (linApp (ev a) U) (linApp b U) (evGen a U) _).trans
    ((hb U (gen x)).trans (evGen t U x))

lemma rows {P : AbPresheaf C} (R : InjectiveResolution J P) (hf : IsLocallySurjective J f) :
    HasExactRows (homComplex G R) (cechBicomplex f R) (cechAugmentation f R) := by
  intro q
  refine ⟨?_, ?_, fun p => row f (R.inj q) (p+1)⟩
  · intro a ha
    change PresheafHom G (R.res q).toPSh at a
    change preComp a (cechAug f) = (homAbGroup _ (R.res q)).zero at ha
    change a = (homAbGroup G (R.res q)).zero
    apply homExt
    intro U g
    apply (R.inj q).1.1 U _ (hf U g)
    rintro V h ⟨x, e⟩
    rw [← a.nat, ← PresheafHom.nat, ← e]
    exact congrArg (fun t => t.app V ⟨fun _ => x, fun _ _ => rfl⟩) ha
  · intro x hx
    obtain ⟨a, e⟩ := row f (R.inj q) 0 x hx
    exact ⟨a, (dualZero f a).symm.trans e⟩

section Total
variable (T : CochainComplex)

def R : (n : Nat) → T.obj n → T.obj n → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, (T.ab _).add (T.d n z) y = x

lemma dl (n) : Lin (T.ab n) (T.ab _) (T.d n) := T.d_add n

lemma reflR (n x) : R T n x x := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨(T.ab n).zero, by rw [(dl T n).zero, (T.ab _).zero_add]⟩

lemma symR {n x y} (h : R T n x y) : R T n y x := by
  cases n with
  | zero => exact Eq.symm h
  | succ n =>
    obtain ⟨z, rfl⟩ := h
    exact ⟨(T.ab n).neg z, by
      rw [(dl T n).neg, ← (T.ab _).add_assoc, (T.ab _).add_comm ((T.ab _).neg _),
        (T.ab _).add_neg_cancel, (T.ab _).zero_add]⟩

lemma transR {n x y z} (h : R T n x y) (k : R T n y z) : R T n x z := by
  cases n with
  | zero => exact Eq.trans h k
  | succ n =>
    obtain ⟨a, rfl⟩ := h
    obtain ⟨b, rfl⟩ := k
    exact ⟨(T.ab n).add a b, by rw [T.d_add, (T.ab _).add_assoc]⟩

lemma dR {n x y} (h : R T n x y) : T.d n x = T.d n y := by
  cases n with
  | zero => exact congrArg (T.d 0) h
  | succ n =>
    obtain ⟨z, rfl⟩ := h
    rw [T.d_add, T.d_sq, (T.ab _).zero_add]

lemma equivR (n) (x y : { x // IsCocycle T n x }) :
    cohomRel T n x y ↔ R T n x.val y.val := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    constructor
    · rintro ⟨z, e⟩
      exact ⟨z, by rw [e, (T.ab _).add_assoc, (T.ab _).add_comm ((T.ab _).neg _),
        (T.ab _).add_neg_cancel, az]⟩
    · rintro ⟨z, e⟩
      exact ⟨z, solve _ e⟩

lemma eqR (n) (x y : { x // IsCocycle T n x })
    (e : Quot.mk (cohomRel T n) x = Quot.mk (cohomRel T n) y) : R T n x.val y.val := by
  let test : CohomGroup T n → Prop := Quot.lift (fun t => R T n x.val t.val) (by
    intro a b h
    have r := (equivR T n a b).mp h
    exact propext ⟨fun u => transR T u r, fun u => transR T u (symR T r)⟩)
  have he := congrArg test e
  exact he.mp (reflR T n _)

variable {E : CochainComplex} {K : FirstQuadBicomplex} {a : BicomplexAugmentation E K}

def Below {n} (x : totalObj K n) (m : Nat) :=
  ∀ p q (h : p+q=n), m ≤ p → x p q h = (K.ab p q).zero

lemma leading {n} (x : totalObj K n) (p q) (e : p+q=n) (h : Below x (p+1)) :
    totalDiff K n x (p+1) q (by omega) = K.dh p q (x p q e) := by
  cases q with
  | zero => rfl
  | succ q =>
    dsimp only [totalDiff]
    have l : Lin (K.ab (p+1) q) (K.ab _ _) (K.dv (p+1) q) := K.dv_add _ _
    rw [h _ _ _ (Nat.le_refl _), l.zero]
    unfold abSign
    split <;> simp only [nz, az]

lemma dBelow {n m} {x : totalObj K n} (h : Below x m) :
    Below (totalDiff K n x) (m+1) := by
  intro p q e hp
  cases p with
  | zero => omega
  | succ p =>
    have l : Lin (K.ab p q) (K.ab _ _) (K.dh p q) := K.dh_add _ _
    rw [leading x p q (by omega) (fun _ _ _ _ => h _ _ _ (by omega)),
        h _ _ _ (by omega), l.zero]

def spike {n} (p q) (_e : p+q=n) (v : K.obj p q) : totalObj K n :=
  fun i j _ => if h : p = i ∧ q = j then
    (show K.obj p q = K.obj i j by rw [h.1,h.2]) ▸ v else (K.ab i j).zero

lemma normalize (hr : HasExactRows E K a) {n} (k) (x : totalObj K n)
    (hx : Below x (k+1)) (hd : Below (totalDiff K n x) 1) :
    ∃ b, R (totalComplex K) n x ((augToTotal E K a).f n b) := by
  induction k generalizing x with
  | zero =>
    have h := hd 1 n (by omega) (Nat.le_refl _)
    rw [leading x 0 n (by omega) hx] at h
    obtain ⟨b, eb⟩ := (hr n).2.1 _ h
    refine ⟨b, ?_⟩
    have eq : x = (augToTotal E K a).f n b := by
      funext p q e
      cases p with
      | zero =>
        have : q = n := by omega
        subst q
        exact eb.symm
      | succ p => exact hx _ _ _ (by omega)
    rw [eq]
    exact reflR _ _ _
  | succ k ih =>
    by_cases small : n < k+1
    · exact ih x (fun p q e hp => by omega) hd
    cases n with
    | zero => omega
    | succ n =>
      let q := n-k
      have eq : k+q=n := by unfold q; omega
      have h := hd (k+2) q (by omega) (by omega)
      rw [leading x (k+1) q (by omega) hx] at h
      obtain ⟨v, ev⟩ := (hr q).2.2 k _ h
      let y := spike (K := K) k q eq v
      have hy : Below y (k+1) := by
        intro i j e hi
        unfold y spike
        rw [dif_neg (by omega)]
      have top : totalDiff K n y (k+1) q (by omega) = x (k+1) q (by omega) := by
        rw [leading y k q eq hy]
        rw [show y k q eq = v by unfold y spike; rw [dif_pos ⟨rfl,rfl⟩]]
        exact ev
      let z := (totalAb K (n+1)).add x ((totalAb K (n+1)).neg (totalDiff K n y))
      have rel : R (totalComplex K) (n+1) x z := by
        refine ⟨y, ?_⟩
        dsimp only [totalComplex, z]
        rw [(totalAb K _).add_comm x, ← (totalAb K _).add_assoc,
          (totalAb K _).add_neg_cancel, (totalAb K _).zero_add]
      have hz : Below z (k+1) := by
        intro p j e hp
        apply (sub (K.ab p j) _ _).mpr
        by_cases he : p = k+1
        · have : j = q := by omega
          subst p j
          exact top.symm
        · exact (hx p j e (by omega)).trans (dBelow hy p j e (by omega)).symm
      have ed : totalDiff K (n+1) x = totalDiff K (n+1) z := dR _ rel
      obtain ⟨b, eb⟩ := ih z hz (ed ▸ hd)
      exact ⟨b, transR _ rel eb⟩

lemma reduce (hr : HasExactRows E K a) (n) (x : totalObj K n) (b)
    (e : totalDiff K n x = (augToTotal E K a).f (n+1) b) :
    ∃ c, R (totalComplex K) n x ((augToTotal E K a).f n c) ∧ E.d n c = b := by
  have hd : Below (totalDiff K n x) 1 := by
    rw [e]
    intro p q eq h
    cases p with
    | zero => omega
    | succ => rfl
  obtain ⟨c, hc⟩ := normalize hr n x (fun p q eq hp => by omega) hd
  refine ⟨c, hc, ?_⟩
  have l : Lin (E.ab (n+1)) (K.ab _ _) (a.aug (n+1)) := a.aug_add _
  apply l.inj (hr _).1
  have eq := ((augToTotal E K a).comm n c).symm.trans ((dR _ hc).symm.trans e)
  exact congrArg (fun t : totalObj K (n+1) => t 0 (n+1) (by omega)) eq

lemma quasi (E K a) (hr : HasExactRows E K a) : IsQuasiIso (augToTotal E K a) := by
  let u := augToTotal E K a
  have l (n) : Lin (E.ab n) ((totalComplex K).ab n) (u.f n) := u.f_add n
  have back (n) (x y : E.obj n)
      (e : R (totalComplex K) n (u.f n x) (u.f n y)) : R E n x y := by
    cases n with
    | zero =>
      have la : Lin (E.ab 0) (K.ab 0 0) (a.aug 0) := a.aug_add _
      exact la.inj (hr 0).1 (congrArg (fun t : totalObj K 0 => t 0 0 rfl) e)
    | succ n =>
      obtain ⟨z, ez⟩ := e
      let v := (E.ab (n+1)).add x ((E.ab (n+1)).neg y)
      have eq : totalDiff K n z = u.f (n+1) v := by
        unfold v
        rw [l, (l _).neg]
        exact solve _ ez
      obtain ⟨c, _, hc⟩ := reduce hr n z v eq
      refine ⟨c, ?_⟩
      rw [hc]
      unfold v
      rw [(E.ab _).add_assoc, (E.ab _).add_comm ((E.ab _).neg _),
        (E.ab _).add_neg_cancel, az]
  intro n
  have cyc (x : {x // IsCocycle E n x}) : IsCocycle (totalComplex K) n (u.f n x.val) := by
    unfold IsCocycle
    rw [u.comm, x.property, (l _).zero]
  constructor
  · intro x y
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    intro h
    exact Quot.sound ((equivR E n x y).mpr (back n _ _ (eqR _ n
      ⟨_, cyc x⟩ ⟨_, cyc y⟩ h)))
  · intro z
    induction z using Quot.ind with | _ z =>
    obtain ⟨c, hc, ec⟩ := reduce hr n z.val (E.ab _).zero
      (z.property.trans (l _).zero.symm)
    let x : {x // IsCocycle E n x} := ⟨c, ec⟩
    exact ⟨Quot.mk _ x, Quot.sound ((equivR _ n ⟨_, cyc x⟩ z).mpr (symR _ hc))⟩

end Total

def trivialTop (C : SmallCat) : GrothTop C where
  Cov := fun U S => S.mem (C.id U)
  max_cov := fun _ => trivial
  stab := fun {U V} S h e => by
    change S.mem (C.comp (C.id V) h)
    rw [C.id_comp]
    simpa only [C.comp_id] using S.down_closed _ h e
  trans := fun {U} S T e h => by
    have a : T.mem (C.comp (C.id U) (C.id U)) := h (C.id U) e
    rwa [C.id_comp] at a

lemma trivialSheaf (T : Presheaf C) : IsSheaf (trivialTop C) T := by
  constructor
  · intro U S hs x y e
    simpa only [T.res_id] using e U (C.id U) hs
  · intro U S hs t ht
    refine ⟨t U (C.id U) hs, fun V h hh => ?_⟩
    have e := ht U V (C.id U) hs h
    simpa only [C.comp_id] using e

open TwoPtOpen

def source : Presheaf twoPtCat where
  sec := fun _ => Bool
  res := fun _ x => x
  res_id := fun _ _ => rfl
  res_comp := fun _ _ _ => rfl

lemma up {U V : TwoPtOpen} (h : twoPtCat.Hom V U) (e : V = whole) : U = whole := by
  subst V
  cases U <;> first | rfl | exact False.elim h.down

def target : Presheaf twoPtCat where
  sec := fun U => U = whole → Bool
  res := fun h x e => x (up h e)
  res_id := fun _ _ => rfl
  res_comp := fun _ _ _ => rfl

def projection : PresheafHom source target where
  app := fun _ b _ => b
  nat := fun _ _ => rfl

lemma onto : IsLocallySurjective (trivialTop twoPtCat) projection := by
  intro U g
  by_cases e : U = whole
  · exact ⟨g e, rfl⟩
  · exact ⟨true, funext fun h => False.elim (e h)⟩

lemma nonsplit : ¬ ∃ t : PresheafHom target source, ∀ U g, projection.app U (t.app U g) = g := by
  rintro ⟨t, h⟩
  let k : twoPtCat.Hom empty whole := ⟨trivial⟩
  have eq (b : Bool) : t.app whole (fun _ => b) = b :=
    congrFun (h whole (fun _ => b)) rfl
  have e : target.res k (fun _ => true) = target.res k (fun _ => false) := by
    funext he
    cases he
  have a : true = false := (eq true).symm.trans ((t.nat k (fun _ => true)).symm.trans
    ((congrArg (t.app empty) e).trans ((t.nat k (fun _ => false)).trans (eq false))))
  cases a

end
end CechProof

open CechProof

theorem OMA.solution : type_of% @OMA.S_mo_120251.main := by
  refine ⟨?_, quasi, ?_, ?_⟩
  · intro C J F G f hf
    exact ⟨fun p => faces f (p+1), square f 0, fun p => square f (p+1),
      fun U z => ⟨_, localAug f hf U z, fun _ _ h => h⟩,
      localBd f J 0, fun p => localBd f J (p+1)⟩
  · intro C J F G f P I hf
    exact ⟨rows f I hf, quasi _ _ _ (rows f I hf)⟩
  · exact ⟨trivialTop twoPtCat, source, target, projection,
      trivialSheaf _, trivialSheaf _, onto, nonsplit,
      fun I => quasi _ _ _ (rows projection I onto)⟩
