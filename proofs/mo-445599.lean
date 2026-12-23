import OMAStatements.S_mo_445599
namespace OMA.S_mo_445599
open Atom
variable {A B C D W R Q : Type}

private theorem reflE : emb A A := ⟨id,fun _ _ h => h⟩
private theorem transE (h : emb A B) (k : emb B C) : emb A C := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨fun x => g (f x),fun _ _ e => hf (hg e)⟩

private theorem combine (h : emb A C) (k : emb B D) : emb (A ⊕ B) (C ⊕ D) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨Sum.map f g,?_⟩
  rintro (a|a) (b|b) e <;> simp only [Sum.map,Sum.inl.injEq,Sum.inr.injEq] at e ⊢
  · exact hf (Sum.inl.inj e)
  · contradiction
  · contradiction
  · exact hg (Sum.inr.inj e)

private theorem both (h : emb A C) (k : emb B D) : emb (A × B) (C × D) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨fun p => (f p.1,g p.2),fun _ _ e =>
    Prod.ext (hf (congrArg Prod.fst e)) (hg (congrArg Prod.snd e))⟩

private theorem duplicate (h : emb (A ⊕ A) A) (k : emb (B ⊕ B) B) :
    emb ((A ⊕ B) ⊕ (A ⊕ B)) (A ⊕ B) := by
  apply transE _ (combine h k)
  refine ⟨fun x => match x with
    | .inl (.inl a) => .inl (.inl a)
    | .inr (.inl a) => .inl (.inr a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inr b) => .inr (.inr b),?_⟩
  rintro ((a|a)|(a|a)) ((b|b)|(b|b)) h' <;> simp_all only [Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq]

private theorem dprod (h : emb (A ⊕ A) A) : emb ((A × B) ⊕ (A × B)) (A × B) := by
  apply transE _ (both h reflE)
  refine ⟨Sum.elim (fun p => (.inl p.1,p.2)) (fun p => (.inr p.1,p.2)),?_⟩
  rintro (a|a) (b|b) e <;> simp [Prod.ext_iff] at e ⊢ <;> exact e

private theorem square (h : emb (A × A) A) (k : emb (B × B) B) :
    emb ((A × B) × (A × B)) (A × B) := by
  apply transE _ (both h k)
  refine ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),?_⟩
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,i⟩⟩ r
  simp at r ⊢
  exact ⟨⟨r.1.1,r.2.1⟩,r.1.2,r.2.2⟩

private theorem dupAtom (d : Codes W R Q) (a : Atom) :
    emb (den W R Q a ⊕ den W R Q a) (den W R Q a) := by
  cases a
  · exact d.rw
  · exact d.rr
  · exact d.qq
  · exact dprod d.rw
  · exact dprod d.rw

private theorem leftE (b : B) : emb A (A × B) :=
  ⟨fun a => (a,b),fun _ _ h => congrArg Prod.fst h⟩
private theorem rightE (a : A) : emb B (A × B) :=
  ⟨fun b => (a,b),fun _ _ h => congrArg Prod.snd h⟩
private theorem inlE : emb A (A ⊕ B) := ⟨Sum.inl,fun _ _ e => Sum.inl.inj e⟩
private theorem inrE : emb B (A ⊕ B) := ⟨Sum.inr,fun _ _ e => Sum.inr.inj e⟩
private theorem voidE : emb Empty A := ⟨Empty.elim,fun x => x.elim⟩

private theorem eqSmall (em : ∀ p : Prop, p ∨ ¬p) (d : Data W R Q)
    (f : Q → W × R) (s : Q → Prop) (h : onSet f s) : d.quotient.small s := by
  obtain ⟨r,hr⟩ := d.collapse fun x => (f x).2
  have sm := d.quotient.thin (fun x => (f x).1) (fun x => s x ∧ (f x).2 = r)
    (fun x y hx hy e => h x y hx.1 hy.1 (Prod.ext e (hx.2.trans hy.2.symm)))
  apply d.quotient.down _ _ (d.quotient.union _ _ hr sm)
  intro x hx
  exact (em ((f x).2 = r)).elim (fun e => Or.inr ⟨hx,e⟩) Or.inl

private theorem noBox (d : Data W R Q) (c : Category A W) (b : B)
    (thin : ∀ f : A → B, ∀ s, onSet f s → c.small s) : ¬ emb (W × A) (B ⊕ Q) := by
  rintro ⟨f,h⟩
  obtain ⟨g,_⟩ := d.rq
  let L := fun x w => ∃ a : B, f (w,x) = Sum.inl a
  have allL : ∀ x, ∃ w, L x w := by
    intro x
    let p : W → Q := fun w => Sum.elim (fun _ => g d.r) id (f (w,x))
    let S := fun w => ∃ q : Q, f (w,x) = Sum.inr q
    have pin : onSet p S := by
      rintro u v ⟨q,hq⟩ ⟨z,hz⟩ e
      simp only [p,hq,hz,Sum.elim_inr,id_eq] at e
      exact congrArg Prod.fst (h (hq.trans ((congrArg Sum.inr e).trans hz.symm)))
    obtain ⟨w,hw⟩ := d.bounded p S pin
    refine ⟨w,?_⟩
    cases he : f (w,x) with
    | inl a => exact ⟨a,he⟩
    | inr q => exact False.elim (d.irr w (hw w ⟨q,he⟩))
  obtain ⟨w,hw⟩ := c.cover L allL
  apply hw
  apply thin (fun x => Sum.elim id (fun _ => b) (f (w,x)))
  rintro x y ⟨u,hu⟩ ⟨v,hv⟩ e
  simp only [hu,hv,Sum.elim_inl,id_eq] at e
  exact congrArg Prod.snd (h (hu.trans ((congrArg Sum.inl e).trans hv.symm)))

private def bar (W R Q : Type) : Atom → Type
  | w => Q
  | r => W
  | q => W × R
  | wr => W ⊕ Q
  | wq => (W × R) ⊕ Q

private theorem separate (em : ∀ p : Prop, p ∨ ¬p) (d : Data W R Q) (a : Atom) :
    ¬ emb (den W R Q a) (bar W R Q a) := by
  cases a with
  | w =>
    rintro ⟨f,h⟩
    obtain ⟨b,hb⟩ := d.bounded f (fun _ => True) (fun _ _ _ _ e => h e)
    exact d.irr b (hb b True.intro)
  | r =>
    rintro ⟨f,h⟩
    exact d.reals.proper (d.reals.thin f _ (fun _ _ _ _ e => h e))
  | q =>
    rintro ⟨f,h⟩
    exact d.quotient.proper (eqSmall em d f _ (fun _ _ _ _ e => h e))
  | wr => exact noBox d d.reals d.w d.reals.thin
  | wq => exact noBox d d.quotient (d.w,d.r) (eqSmall em d)

private theorem dupBar (d : Codes W R Q) (a : Atom) :
    emb (bar W R Q a ⊕ bar W R Q a) (bar W R Q a) := by
  cases a
  · exact d.qq
  · exact d.rw
  · exact dprod d.rw
  · exact duplicate d.rw d.qq
  · exact duplicate (dprod d.rw) d.qq

private theorem misses (d : Codes W R Q) (a b : Atom) (h : ¬ below a b) :
    emb (den W R Q b) (bar W R Q a) := by
  cases a <;> cases b <;> simp [below,join] at h
  · exact d.rq
  · exact reflE
  · exact reflE
  · exact leftE d.r
  · exact rightE d.w
  · exact reflE
  · exact inlE
  · exact transE d.rq inrE
  · exact inrE
  · exact transE (leftE d.r) inlE
  · exact transE (rightE d.w) inlE
  · exact inrE
  · exact inlE

private theorem up (d : Codes W R Q) (a b : Atom) (h : below a b) :
    emb (den W R Q a) (den W R Q b) := by
  obtain ⟨g,_⟩ := d.rq
  cases a <;> cases b <;> simp [below,join] at h
  · exact reflE
  · exact leftE d.r
  · exact leftE (g d.r)
  · exact reflE
  · exact d.rq
  · exact rightE d.w
  · exact transE d.rq (rightE d.w)
  · exact reflE
  · exact rightE d.w
  · exact reflE
  · exact both reflE d.rq
  · exact reflE

private theorem sqAtom (d : Codes W R Q) (a : Atom) :
    emb (den W R Q a × den W R Q a) (den W R Q a) := by
  cases a
  · exact d.wrPair
  · exact d.rrPair
  · exact d.qqPair
  · exact square d.wrPair d.rrPair
  · exact square d.wrPair d.qqPair

private theorem inhabitedA (d : Codes W R Q) (a : Atom) : Nonempty (den W R Q a) := by
  obtain ⟨g,_⟩ := d.rq
  cases a
  · exact ⟨d.w⟩
  · exact ⟨d.r⟩
  · exact ⟨g d.r⟩
  · exact ⟨d.w,d.r⟩
  · exact ⟨d.w,g d.r⟩

private theorem mulBack (d : Codes W R Q) (a b : Atom) :
    emb (den W R Q (join a b)) (den W R Q a × den W R Q b) := by
  obtain ⟨x⟩ := inhabitedA d a
  obtain ⟨y⟩ := inhabitedA d b
  have swap {A B : Type} : emb (A × B) (B × A) :=
    ⟨Prod.swap,fun _ _ h => congrArg Prod.swap h⟩
  have eq1 : emb (W × Q) ((W × R) × Q) :=
    both (leftE d.r) reflE
  have eq2 : emb (W × Q) (Q × (W × R)) := transE eq1 swap
  cases a <;> cases b <;> first
    | exact leftE y
    | exact rightE x
    | exact reflE
    | exact swap
    | exact eq1
    | exact eq2

private theorem dupBag (d : Codes W R Q) (as : List Atom) :
    emb (bag W R Q as ⊕ bag W R Q as) (bag W R Q as) := by
  induction as with
  | nil =>
    refine ⟨Sum.elim id id,?_⟩
    rintro (a|a) <;> exact a.elim
  | cons a as ih => exact duplicate (dupAtom d a) ih

private theorem intoBag {a : Atom} {as : List Atom} (h : a ∈ as) :
    emb (den W R Q a) (bag W R Q as) := by
  induction as with
  | nil => cases h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with e|m
    · subst b; exact inlE
    · exact transE (ih m) inrE

private theorem foldBag {as : List Atom} (dbl : emb (A ⊕ A) A)
    (h : ∀ a ∈ as, emb (den W R Q a) A) : emb (bag W R Q as) A := by
  induction as with
  | nil => exact voidE
  | cons b bs ih =>
    exact transE (combine (h b (.head _)) (ih fun a ha => h a (.tail _ ha))) dbl

private def same (A B : Type) := emb A B ∧ emb B A
private theorem selfS : same A A := ⟨reflE,reflE⟩
private theorem seqS (h : same A B) (g : same B C) : same A C :=
  ⟨transE h.1 g.1,transE g.2 h.2⟩
private theorem sumS (h : same A C) (g : same B D) : same (A ⊕ B) (C ⊕ D) :=
  ⟨combine h.1 g.1,combine h.2 g.2⟩
private theorem prodS (h : same A C) (g : same B D) : same (A × B) (C × D) :=
  ⟨both h.1 g.1,both h.2 g.2⟩
private theorem invertible (f : A → B) (g : B → A)
    (l : ∀ a, g (f a) = a) (r : ∀ b, f (g b) = b) : same A B :=
  ⟨⟨f,fun x y e => (l x).symm.trans ((congrArg g e).trans (l y))⟩,
   ⟨g,fun x y e => (r x).symm.trans ((congrArg f e).trans (r y))⟩⟩

private theorem unitS : same A (A ⊕ Empty) := by
  apply invertible Sum.inl (Sum.elim id Empty.elim)
  · intro; rfl
  · rintro (a|a)
    · rfl
    · exact a.elim

private theorem switchS : same (A × B) (B × A) :=
  invertible Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)

private theorem assocS : same ((A ⊕ B) ⊕ C) (A ⊕ (B ⊕ C)) := by
  apply invertible
    (Sum.elim (Sum.elim Sum.inl (fun b => .inr (.inl b))) (fun c => .inr (.inr c)))
    (Sum.elim (fun a => .inl (.inl a)) (Sum.elim (fun b => .inl (.inr b)) Sum.inr))
  · rintro ((a|b)|c) <;> rfl
  · rintro (a|(b|c)) <;> rfl

private theorem splitS : same (A × (B ⊕ C)) ((A × B) ⊕ (A × C)) := by
  apply invertible
    (fun p => Sum.elim (fun b => Sum.inl (p.1,b)) (fun c => Sum.inr (p.1,c)) p.2)
    (Sum.elim (fun p => (p.1,.inl p.2)) (fun p => (p.1,.inr p.2)))
  · rintro ⟨a,b|c⟩ <;> rfl
  · rintro (a|b) <;> rfl

private theorem nullS : same (A × Empty) Empty := by
  refine ⟨⟨Prod.snd,?_⟩,voidE⟩
  intro p
  exact p.2.elim

private theorem appendS (as bs : List Atom) :
    same (bag W R Q as ⊕ bag W R Q bs) (bag W R Q (as ++ bs)) := by
  induction as with
  | nil =>
    apply invertible (Sum.elim Empty.elim id) Sum.inr
    · rintro (a|a)
      · exact Empty.elim a
      · rfl
    · intro; rfl
  | cons a as ih => exact seqS assocS (sumS selfS ih)

private theorem productS (d : Codes W R Q) (a b : Atom) :
    same (den W R Q a × den W R Q b) (den W R Q (join a b)) := by
  have l : below a (join a b) := by cases a <;> cases b <;> rfl
  have r : below b (join a b) := by cases a <;> cases b <;> rfl
  exact ⟨transE (both (up d _ _ l) (up d _ _ r)) (sqAtom d _),mulBack d a b⟩

private theorem rowS (d : Codes W R Q) (a : Atom) (bs : List Atom) :
    same (den W R Q a × bag W R Q bs) (bag W R Q (bs.map (join a))) := by
  induction bs with
  | nil => exact nullS
  | cons b bs ih => exact seqS splitS (sumS (productS d a b) ih)

private theorem gridS (d : Codes W R Q) (as bs : List Atom) :
    same (bag W R Q as × bag W R Q bs)
      (bag W R Q (as.flatMap fun a => bs.map (join a))) := by
  induction as with
  | nil => exact seqS switchS nullS
  | cons a as ih =>
    rw [List.flatMap_cons]
    exact seqS switchS (seqS splitS (seqS
      (sumS (seqS switchS (rowS d a bs)) (seqS switchS ih)) (appendS _ _)))

private theorem normal (d : Codes W R Q) (x : Expr) :
    same (value W R Q x) (bag W R Q (expansion x)) := by
  induction x with
  | ordinal | real | classes => exact unitS
  | zero => exact selfS
  | add x y h g => exact seqS (sumS h g) (appendS _ _)
  | mul x y h g => exact seqS (prodS h g) (gridS d _ _)

private theorem force (d : Codes W R Q) {x y : Expr} (h : covered (expansion x) (expansion y)) :
    emb (value W R Q x) (value W R Q y) := by
  apply transE (normal d x).1
  apply transE _ (normal d y).2
  apply foldBag (dupBag d _)
  intro a ha
  obtain ⟨b,hb,le⟩ := h a ha
  exact transE (up d a b le) (intoBag hb)

end OMA.S_mo_445599
open OMA.S_mo_445599

theorem OMA.solution : type_of% @OMA.S_mo_445599.main := by
  intro em W R Q d x y
  have necessary : emb (value W R Q x) (value W R Q y) →
      covered (expansion x) (expansion y) := by
    intro h a ha
    apply (em _).resolve_right
    intro hn
    apply separate em d a
    apply transE (intoBag ha)
    apply transE (normal d.toCodes x).2
    apply transE h
    apply transE (normal d.toCodes y).1
    apply foldBag (dupBar d.toCodes a)
    intro b hb
    exact misses d.toCodes a b (fun le => hn ⟨b,hb,le⟩)
  exact ⟨⟨necessary, force d.toCodes⟩,
    ⟨fun h _ _ _ c => force c (necessary h),fun h => h W R Q d.toCodes⟩⟩
