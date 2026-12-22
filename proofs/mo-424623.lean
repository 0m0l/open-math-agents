import OMAStatements.S_mo_424623
import Mathlib

-- Problem: mo-424623
-- Upstream: https://mathoverflow.net/questions/424623
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_424623
open OMA.S_mo_424623

def Arrow (x y : Bool) := {b : Bool // b = true → x = true ∧ y = true}

def model : PreTannakianCat where
  Obj := Bool
  Hom := Arrow
  id x := ⟨x, fun h => ⟨h,h⟩⟩
  comp g f := ⟨g.val && f.val, by grind⟩
  id_comp := by intro x y f; apply Subtype.ext; simp; grind
  comp_id := by intro x y f; apply Subtype.ext; simp; grind
  comp_assoc := by intros; apply Subtype.ext; simp [Bool.and_assoc]
  zeroHom := ⟨false, by simp⟩
  comp_zero := by intros; apply Subtype.ext; simp
  zero_comp := by intros; apply Subtype.ext; simp
  sub f g := ⟨xor f.val g.val, by grind⟩
  sub_self := by intros; apply Subtype.ext; simp
  eq_of_sub_eq_zero := by
    intro x y f g h
    apply Subtype.ext
    have := congrArg Subtype.val h
    grind
  image_factor := by
    intro x y f
    refine ⟨f.val, ⟨f.val, by grind⟩, ⟨f.val, by grind⟩, ?_, ?_, ?_⟩
    · apply Subtype.ext; simp
    all_goals
      intro z u v h
      apply Subtype.ext
      have := congrArg Subtype.val h
      grind
  unit := true
  tensor := Bool.and
  tensorHom f g := ⟨f.val && g.val, by grind⟩
  tensorHom_id := by intros; rfl
  tensorHom_zero_right := by intros; apply Subtype.ext; simp
  dual := id
  ev x := ⟨x, by simp⟩
  coev x := ⟨x, by simp⟩
  lUnitorInv x := ⟨x, by simp⟩
  rUnitor x := ⟨x, by simp⟩
  assoc x y z := ⟨x && y && z, by simp [Bool.and_assoc]⟩
  zigzag := by intro x; cases x <;> rfl
  unit_nonzero := by intro h; cases h
  unit_simple := by
    intro x f
    by_cases h : f.val = false
    · exact Or.inl (Subtype.ext h)
    right
    intro z u v e
    apply Subtype.ext
    have := congrArg Subtype.val e
    grind

lemma reflectZero {C D : PreTannakianCat} (F : TensorExactFunctor C D)
    (X : C.Obj) (h : D.id (F.obj X) = D.zeroHom) : C.id X = C.zeroHom := by
  rcases C.unit_simple (C.ev X) with he|he
  · rw [← C.zigzag X, he, C.tensorHom_zero_right, C.zero_comp, C.comp_zero]
  let i := F.mapTensorIso (C.dual X) X
  have hz : D.id (F.obj (C.tensor (C.dual X) X)) = D.zeroHom := by
    have e : i.hom = D.zeroHom := by
      rw [← D.id_comp i.hom, ← D.tensorHom_id, h, D.tensorHom_zero_right, D.zero_comp]
    rw [← i.inv_hom, e, D.comp_zero]
  have hu : D.id (F.obj C.unit) = D.zeroHom := by
    apply F.map_epi he
    rw [D.id_comp, D.zero_comp, ← D.comp_id (F.map (C.ev X)), hz, D.comp_zero]
  let j := F.mapUnitIso
  exfalso; apply D.unit_nonzero
  rw [← j.hom_inv, ← D.comp_id j.hom, hu, D.comp_zero, D.zero_comp]

lemma faithful {C D : PreTannakianCat} (F : TensorExactFunctor C D)
    (X Y : C.Obj) (u v : C.Hom X Y) (h : F.map u = F.map v) : u = v := by
  obtain ⟨I,e,m,fac,he,hm⟩ := C.image_factor (C.sub u v)
  have hi : C.id I = C.zeroHom := by
    apply reflectZero F
    apply F.map_epi he
    apply F.map_mono hm
    rw [D.id_comp, D.zero_comp, D.comp_zero, ← F.map_comp, fac, F.map_sub, h, D.sub_self]
  apply C.eq_of_sub_eq_zero
  rw [← fac, ← C.comp_id m, hi, C.comp_zero, C.zero_comp]

variable {m n : Nat} {H : FinGroup m} {G : FinGroup n} (K : FieldData)

def reg (G : FinGroup n) : FinRep K G where
  dim := n
  act g v x := v (G.mul x g)
  act_add := by intros; rfl
  act_smul := by intros; rfl
  act_one := by intros; rw [G.mul_one]
  act_mul := by intros; rw [← G.mul_assoc]

lemma mz (a : K.K) : K.mul a K.zero = K.zero := by
  have e := congrArg (K.add (K.neg (K.mul a K.zero))) (K.left_distrib a K.zero K.zero)
  rw [K.zero_add, K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at e
  exact e.symm

variable (p : FinGroupHom H G)

lemma inside (x : Fin n) (h : Fin m) :
    (∃ a, p.toFun a = G.mul x (p.toFun h)) ↔ ∃ a, p.toFun a = x := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨H.mul a (H.inv h), ?_⟩
    have e : H.mul h (H.inv h) = H.one := by
      calc
        _ = H.mul (H.mul (H.inv (H.inv h)) (H.inv h)) (H.mul h (H.inv h)) := by
          rw [H.inv_mul_cancel, H.one_mul]
        _ = _ := by rw [H.mul_assoc, ← H.mul_assoc (H.inv h), H.inv_mul_cancel,
          H.one_mul, H.inv_mul_cancel]
    rw [p.map_mul, ha, G.mul_assoc, ← p.map_mul, e, p.map_one, G.mul_one]
  · rintro ⟨a,rfl⟩
    exact ⟨_, p.map_mul a h⟩

lemma ofFull (hf : ∀ (V W : FinRep K G) (f : RepHom K (resRep p V) (resRep p W)),
    ∃ f' : RepHom K V W, (resHom p f').toFun = f.toFun) :
    ∀ g, ∃ h, p.toFun h = g := by
  classical
  let f : RepHom K (resRep p (repOne K G)) (resRep p (reg K G)) :=
    { toFun := fun v x => if ∃ a, p.toFun a = x then v (0 : Fin 1) else K.zero
      map_add := by intro v w i; split <;> simp [K.zero_add]
      map_smul := by intro c v i; split <;> simp [mz]
      map_act := by intro h v i; simp only [resRep, repOne, reg, inside p i h] }
  obtain ⟨t,ht⟩ := hf _ _ f
  change t.toFun = f.toFun at ht
  intro g
  have e := t.map_act g (fun _ => K.one) G.one
  rw [ht] at e
  by_contra hn
  have ho : ∃ a, p.toFun a = G.one := ⟨_,p.map_one⟩
  simp only [repOne, reg, f, G.one_mul, if_pos ho, if_neg hn] at e
  exact K.zero_ne_one e.symm

lemma liftSub (hp : ∀ g, ∃ h, p.toFun h = g) (V : FinRep K G)
    (S : SubRep K (resRep p V)) : ∃ T : SubRep K V, T.carrier = S.carrier := by
  refine ⟨⟨S.carrier, S.zero_mem, S.add_mem, S.smul_mem, ?_⟩, rfl⟩
  intro g v hv
  obtain ⟨h,rfl⟩ := hp g
  exact S.act_mem h hv

lemma ofSub (hs : ∀ (V : FinRep K G) (S : SubRep K (resRep p V)),
    ∃ T : SubRep K V, T.carrier = S.carrier) : ∀ g, ∃ h, p.toFun h = g := by
  classical
  let S : SubRep K (resRep p (reg K G)) :=
    { carrier := fun v => ∀ x, ¬ (∃ a, p.toFun a = x) → v x = K.zero
      zero_mem := fun _ _ => rfl
      add_mem := fun hv hw x hx => by dsimp only; rw [hv x hx, hw x hx, K.zero_add]
      smul_mem := fun c _ hv x hx => by dsimp only; rw [hv x hx, mz]
      act_mem := fun h _ hv x hx => hv _ (fun e => hx ((inside p x h).mp e)) }
  obtain ⟨T,ht⟩ := hs _ S
  intro g
  by_contra hn
  let v : Fin n → K.K := fun x => if x = G.one then K.one else K.zero
  have hv : T.carrier v := by
    rw [ht]
    intro x hx
    exact if_neg (fun e => hx ⟨_,p.map_one.trans e.symm⟩)
  have he := T.act_mem (G.inv g) hv
  rw [ht] at he
  have e := he g hn
  change v (G.mul g (G.inv g)) = K.zero at e
  have hi : G.mul g (G.inv g) = G.one := by
    calc
      _ = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) (G.mul g (G.inv g)) := by
        rw [G.inv_mul_cancel, G.one_mul]
      _ = _ := by rw [G.mul_assoc, ← G.mul_assoc (G.inv g), G.inv_mul_cancel,
        G.one_mul, G.inv_mul_cancel]
  exact K.zero_ne_one (by simpa [v, hi] using e.symm)

def shift (G : FinGroup n) (d : Nat) : FinRep K G where
  dim := n * d
  act g v i := let x : Fin n × Fin d := finProdFinEquiv.symm i;
                v (finProdFinEquiv (G.mul x.1 g, x.2))
  act_add := by intros; rfl
  act_smul := by intros; rfl
  act_one := by intro v i; simp only [G.mul_one, Prod.mk.eta, Equiv.apply_symm_apply]
  act_mul := by intro g h v i; simp [G.mul_assoc]

lemma embed (hp : Function.Injective p.toFun) (W : FinRep K H) :
    ∃ (X : FinRep K G) (f : RepHom K W (resRep p X)), Function.Injective f.toFun := by
  classical
  let L (w : Fin W.dim → K.K) (x : Fin n) (j : Fin W.dim) :=
    if e : ∃ a, p.toFun a = x then W.act e.choose w j else K.zero
  have onIm (w : Fin W.dim → K.K) (a : Fin m) (j : Fin W.dim) :
      L w (p.toFun a) j = W.act a w j := by
    have e : ∃ b, p.toFun b = p.toFun a := ⟨a,rfl⟩
    unfold L
    rw [dif_pos e, hp e.choose_spec]
  have transL (h : Fin m) (w : Fin W.dim → K.K) (x : Fin n) (j : Fin W.dim) :
      L (W.act h w) x j = L w (G.mul x (p.toFun h)) j := by
    by_cases e : ∃ a, p.toFun a = x
    · obtain ⟨a,rfl⟩ := e
      rw [← p.map_mul, onIm, onIm, W.act_mul]
    · simp [L, inside p x h, e]
  let f : RepHom K W (resRep p (shift K G W.dim)) :=
    { toFun := fun w (i : Fin (n * W.dim)) => L w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      map_add := by intro v w i; unfold L; split <;> simp [W.act_add, K.zero_add]
      map_smul := by intro c v i; unfold L; split <;> simp [W.act_smul, mz]
      map_act := by intro h v i; simp only [resRep, shift, Equiv.symm_apply_apply, transL] }
  refine ⟨_, f, ?_⟩
  intro v w e
  funext j
  have h := congrFun e (finProdFinEquiv (p.toFun H.one,j))
  simpa only [f, Equiv.symm_apply_apply, onIm, W.act_one] using h

lemma quotientOfEmbedding {W X : FinRep K H} (f : RepHom K W X)
    (hf : Function.Injective f.toFun) : IsSubquotient W X := by
  let U : SubRep K X :=
    { carrier := Set.range f.toFun
      zero_mem := by
        refine ⟨fun _ => K.zero, ?_⟩
        funext i
        have zm (a : K.K) : K.mul K.zero a = K.zero := by rw [K.mul_comm, mz]
        simpa only [zm] using f.map_smul K.zero (fun _ => K.zero) i
      add_mem := by
        rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
        exact ⟨_, funext (f.map_add v w)⟩
      smul_mem := by
        rintro c _ ⟨v,rfl⟩
        exact ⟨_, funext (f.map_smul c v)⟩
      act_mem := by
        rintro h _ ⟨v,rfl⟩
        exact ⟨_, funext (f.map_act h v)⟩ }
  let q (x : {u // U.carrier u}) := Classical.choose (show ∃ v, f.toFun v = x.val from x.property)
  have eq (x : {u // U.carrier u}) : f.toFun (q x) = x.val := Classical.choose_spec x.property
  refine ⟨U,q,?_,?_,?_,?_⟩
  · intro x y i
    exact congrFun (hf ((eq ⟨_,U.add_mem x.property y.property⟩).trans (by rw [funext (f.map_add (q x) (q y)), eq, eq]))) i
  · intro c x i
    exact congrFun (hf ((eq ⟨_,U.smul_mem c x.property⟩).trans (by rw [funext (f.map_smul c (q x)), eq]))) i
  · intro h x i
    exact congrFun (hf ((eq _).trans (by rw [funext (f.map_act h (q x)), eq]))) i
  · intro w
    exact ⟨⟨_,w,rfl⟩, hf (eq _)⟩

lemma ofQuot (hq : ∀ W : FinRep K H, ∃ X : FinRep K G, IsSubquotient W (resRep p X)) :
    Function.Injective p.toFun := by
  intro a b hab
  obtain ⟨X,U,q,_,_,act,sur⟩ := hq (reg K H)
  let v : Fin m → K.K := fun j => if j = a then K.one else K.zero
  obtain ⟨x,hx⟩ := sur v
  have e : (⟨(resRep p X).act a x.val,U.act_mem a x.property⟩ : {u // U.carrier u}) =
      ⟨(resRep p X).act b x.val,U.act_mem b x.property⟩ := by
    apply Subtype.ext
    exact congrArg (fun z => X.act z x.val) hab
  have he := act a x H.one
  rw [e] at he
  have he := (act b x H.one).symm.trans he
  rw [hx] at he
  by_contra hn
  exact K.zero_ne_one (by simpa [reg, v, H.one_mul, Ne.symm hn] using he)

lemma fixed (v : Fin 2 → Bool)
    (h : c3Irred2.act 1 v = v ∨ c3Irred2.act 1 v = fun _ => false) :
    v = fun _ => false := by
  have e : (v 1 = v 0 ∧ xor (v 0) (v 1) = v 1) ∨
      (v 1 = false ∧ xor (v 0) (v 1) = false) := by
    rcases h with h|h
    · exact Or.inl ⟨congrFun h (0 : Fin 2), congrFun h (1 : Fin 2)⟩
    · exact Or.inr ⟨congrFun h (0 : Fin 2), congrFun h (1 : Fin 2)⟩
  funext i
  fin_cases i <;> simp_all <;> grind

def line : SubRep f2Field (resRep c1ToC3 c3Irred2) where
  carrier v := v (1 : Fin 2) = false
  zero_mem := rfl
  add_mem := by intro v w hv hw; dsimp only; rw [hv,hw]; rfl
  smul_mem := by intro c v hv; dsimp only; rw [hv]; cases c <;> rfl
  act_mem := fun _ _ h => h

lemma separation (T : SubRep f2Field c3Irred2) :
    ¬ Nonempty (SubRepIso f2Field (resSubRep c1ToC3 T) line) := by
  rintro ⟨f⟩
  let A := {v // T.carrier v}
  let z : A := ⟨_, T.zero_mem⟩
  let b (x : A) : Bool := (f.toFun x).val (0 : Fin 2)
  have inj : Function.Injective b := by
    intro x y h
    apply Function.LeftInverse.injective f.left_inv
    apply Subtype.ext
    funext i
    change Fin 2 at i
    fin_cases i
    · exact h
    · exact Eq.trans (show (f.toFun x).val (1 : Fin 2) = false from (f.toFun x).property)
        (Eq.symm (show (f.toFun y).val (1 : Fin 2) = false from (f.toFun y).property))
  have allz (x : A) : x = z := by
    by_cases h : b x = b z
    · exact inj h
    let y : A := ⟨_, T.act_mem 1 x.property⟩
    have d : b y = b x ∨ b y = b z := (show ∀ a c d : Bool, a ≠ c → d = a ∨ d = c by decide) _ _ _ h
    apply Subtype.ext
    apply fixed
    exact d.imp (fun e => congrArg Subtype.val (inj e)) (fun e => congrArg Subtype.val (inj e))
  let u : {v // line.carrier v} := ⟨fun _ => false, rfl⟩
  let w : {v // line.carrier v} := ⟨fun i => decide (i.val = 0), rfl⟩
  have e := Function.RightInverse.injective f.right_inv ((allz (f.invFun u)).trans (allz (f.invFun w)).symm)
  exact Bool.false_ne_true (congrArg (fun t => t.val (0 : Fin 2)) e)

lemma same {V : FinRep K G} (S T : SubRep K V) (h : S.carrier = T.carrier) :
    Nonempty (SubRepIso K S T) := by
  have e : S = T := by cases S; cases T; congr
  subst T
  exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl⟩⟩

end OMA.Aux_mo_424623

open OMA.S_mo_424623 OMA.Aux_mo_424623

theorem OMA.solution : type_of% @OMA.S_mo_424623.main := by
  refine ⟨⟨fun C D F => ⟨reflectZero F, faithful F⟩,
    ⟨model, _, _, model.unit_nonzero⟩⟩, ?_, ?_, ?_, ⟨line, separation⟩⟩
  · intro K m n H G p
    exact ⟨fun _ _ _ _ e => e, fun _ _ _ _ _ => Iff.rfl, rfl, fun _ _ => rfl⟩
  · intro K m n H G p
    refine ⟨⟨?_, ofFull K p⟩, ⟨liftSub K p, ofSub K p⟩, ?_⟩
    · intro hp V W f
      refine ⟨⟨f.toFun, f.map_add, f.map_smul, ?_⟩, rfl⟩
      intro g v i
      obtain ⟨h,rfl⟩ := hp g
      exact f.map_act h v i
    · intro hp V Y
      obtain ⟨T,ht⟩ := liftSub K p hp V Y
      exact ⟨T,same K _ _ ht⟩
  · intro K m n H G p
    have step (he : ∀ W : FinRep K H, ∃ (X : FinRep K G) (f : RepHom K W (resRep p X)),
        Function.Injective f.toFun) (W : FinRep K H) :
        ∃ X : FinRep K G, IsSubquotient W (resRep p X) := by
      obtain ⟨X,f,hf⟩ := he W
      exact ⟨X,quotientOfEmbedding K f hf⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hp W
      obtain ⟨X,f,hf⟩ := embed K p (fun {_ _} => hp _ _) W
      exact ⟨X,f,fun _ _ e => hf e⟩
    · intro he a b hab
      apply ofQuot K p _ hab
      apply step
      intro W
      obtain ⟨X,f,hf⟩ := he W
      exact ⟨X,f,fun {_ _} => hf _ _⟩
    · intro hp
      exact step (embed K p (fun {_ _} => hp _ _))
    · exact fun h _ _ e => ofQuot K p h e
