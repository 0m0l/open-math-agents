import OMAStatements.S_mo_192181

open OMA.S_mo_192181

namespace OMA.P_mo_192181

variable (T : ProvTheory)

theorem wk {a b : T.Form} (h : T.Thm b) : T.Thm (T.imp a b) :=
  T.mp _ _ (T.axK b a) h

theorem sR {a b c : T.Form} (h1 : T.Thm (T.imp a (T.imp b c))) (h2 : T.Thm (T.imp a b)) :
    T.Thm (T.imp a c) :=
  T.mp _ _ (T.mp _ _ (T.axS a b c) h1) h2

theorem idT (a : T.Form) : T.Thm (T.imp a a) :=
  sR T (T.axK a (T.imp a a)) (T.axK a a)

theorem syl {a b c : T.Form} (h1 : T.Thm (T.imp a b)) (h2 : T.Thm (T.imp b c)) :
    T.Thm (T.imp a c) :=
  sR T (wk T h2) h1

theorem s2 {h a b c : T.Form} (h1 : T.Thm (T.imp h (T.imp a (T.imp b c))))
    (h2 : T.Thm (T.imp h (T.imp a b))) : T.Thm (T.imp h (T.imp a c)) :=
  sR T (sR T (wk T (T.axS a b c)) h1) h2

theorem s3 {h g a b c : T.Form} (h1 : T.Thm (T.imp h (T.imp g (T.imp a (T.imp b c)))))
    (h2 : T.Thm (T.imp h (T.imp g (T.imp a b)))) : T.Thm (T.imp h (T.imp g (T.imp a c))) :=
  s2 T (s2 T (wk T (wk T (T.axS a b c))) h1) h2

theorem pmp (a b : T.Form) : T.Thm (T.imp a (T.imp (T.imp a b) b)) :=
  s2 T (h := a) (a := T.imp a b) (b := a) (c := b) (wk T (idT T (T.imp a b))) (T.axK a (T.imp a b))

theorem contra {a b : T.Form} (c : T.Form) (hab : T.Thm (T.imp a b)) :
    T.Thm (T.imp (T.imp b c) (T.imp a c)) :=
  s2 T (h := T.imp b c) (a := a) (b := b) (c := c) (T.axK (T.imp b c) a) (wk T hab)

theorem post {x y : T.Form} (a : T.Form) (hxy : T.Thm (T.imp x y)) :
    T.Thm (T.imp (T.imp a x) (T.imp a y)) :=
  s2 T (h := T.imp a x) (a := a) (b := x) (c := y) (wk T (wk T hxy)) (idT T (T.imp a x))

theorem nn {x : T.Form} (hx : T.Thm x) : T.Thm (T.imp (T.imp x T.bot) T.bot) :=
  T.mp _ _ (pmp T x T.bot) hx

theorem andE1 {a b : T.Form} : T.Thm (T.imp (tAnd T a b) a) := by
  have k : T.Thm (T.imp (T.imp (T.imp a (T.imp b T.bot)) T.bot)
      (T.imp (T.imp a T.bot) T.bot)) :=
    s2 T (h := T.imp (T.imp a (T.imp b T.bot)) T.bot) (a := T.imp a T.bot)
      (b := T.imp a (T.imp b T.bot)) (c := T.bot)
      (T.axK _ _) (wk T (post T a (T.axK T.bot b)))
  exact syl T k (T.axDN a)

theorem andE2 {a b : T.Form} : T.Thm (T.imp (tAnd T a b) b) := by
  have k : T.Thm (T.imp (T.imp (T.imp a (T.imp b T.bot)) T.bot)
      (T.imp (T.imp b T.bot) T.bot)) :=
    s2 T (h := T.imp (T.imp a (T.imp b T.bot)) T.bot) (a := T.imp b T.bot)
      (b := T.imp a (T.imp b T.bot)) (c := T.bot)
      (T.axK _ _) (wk T (T.axK (T.imp b T.bot) a))
  exact syl T k (T.axDN b)

theorem andI {a b : T.Form} : T.Thm (T.imp a (T.imp b (tAnd T a b))) := by
  have h1 : T.Thm (T.imp a (T.imp b (T.imp (T.imp a (T.imp b T.bot)) (T.imp b T.bot)))) :=
    s3 T (h := a) (g := b) (a := T.imp a (T.imp b T.bot)) (b := a) (c := T.imp b T.bot)
      (wk T (wk T (idT T _))) (syl T (T.axK a _) (T.axK _ b))
  exact s3 T (h := a) (g := b) (a := T.imp a (T.imp b T.bot)) (b := b) (c := T.bot)
    h1 (wk T (T.axK b _))

theorem lob (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T) (hd : HasNegBoxDiag T) (ψ : T.Form)
    (hψ : T.Thm (T.imp (T.Box ψ) ψ)) : T.Thm ψ := by
  obtain ⟨d, hd⟩ := hd ψ
  have e1 : T.Thm (T.imp d (T.imp (T.Box d) ψ)) := T.mp _ _ (andE1 T) hd
  have e2 : T.Thm (T.imp (T.imp (T.Box d) ψ) d) := T.mp _ _ (andE2 T) hd
  have q3 : T.Thm (T.imp (T.Box d) (T.Box (T.imp (T.Box d) ψ))) :=
    T.mp _ _ (h2 _ _) (h1 _ e1)
  have q5 : T.Thm (T.imp (T.Box d) (T.imp (T.Box (T.Box d)) (T.Box ψ))) := syl T q3 (h2 _ _)
  have q7 : T.Thm (T.imp (T.Box d) (T.Box ψ)) := sR T q5 (h3 d)
  have q8 : T.Thm (T.imp (T.Box d) ψ) := syl T q7 hψ
  have q9 : T.Thm d := T.mp _ _ e2 q8
  exact T.mp _ _ q8 (h1 _ q9)

theorem g2 (hc : Consistent T) (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T)
    (hd : HasNegBoxDiag T) : ¬ T.Thm (tNeg T (T.Box T.bot)) :=
  fun hn => hc (lob T h1 h2 h3 hd T.bot hn)

abbrev GLT : ProvTheory where
  Form := ModalForm
  bot := ModalForm.bot
  imp := ModalForm.imp
  Box := ModalForm.box
  Thm := GLProof
  axK := GLProof.axK
  axS := GLProof.axS
  axDN := fun φ => GLProof.axDN φ
  mp := fun _ _ h1 h2 => GLProof.mp h1 h2

theorem gdist {x y : ModalForm} (h : GLProof (.imp x y)) : GLProof (.imp (.box x) (.box y)) :=
  GLProof.mp (GLProof.axDist _ _) (GLProof.nec h)

theorem gl4 (φ : ModalForm) : GLProof (.imp (.box φ) (.box (.box φ))) := by
  have a1 : GLT.Thm (GLT.imp (tAnd GLT φ (.box φ)) φ) := andE1 GLT
  have a2 : GLT.Thm (GLT.imp (tAnd GLT φ (.box φ)) (.box φ)) := andE2 GLT
  have b : GLT.Thm (GLT.imp (.box (tAnd GLT φ (.box φ))) (.box φ)) := gdist a1
  have c : GLT.Thm (GLT.imp φ (GLT.imp (.box (tAnd GLT φ (.box φ))) (tAnd GLT φ (.box φ)))) :=
    s2 GLT (s2 GLT (wk GLT (wk GLT (andI GLT))) (GLT.axK φ _)) (wk GLT b)
  have d : GLT.Thm (GLT.imp (.box φ) (.box (tAnd GLT φ (.box φ)))) :=
    syl GLT (gdist c) (GLProof.axLob _)
  exact syl GLT d (gdist a2)

theorem glcon : GLProof (mIff mCon (mNeg (.box mCon))) := by
  have L : GLT.Thm (GLT.imp (.box mCon) (.box .bot)) := GLProof.axLob ModalForm.bot
  have c1 : GLT.Thm (GLT.imp mCon (mNeg (.box mCon))) := contra GLT ModalForm.bot L
  have E : GLT.Thm (GLT.imp ModalForm.bot mCon) := GLT.axK _ _
  have c2 : GLT.Thm (GLT.imp (mNeg (.box mCon)) mCon) :=
    contra GLT ModalForm.bot (gdist E)
  exact GLT.mp _ _ (GLT.mp _ _ (andI GLT) c1) c2

theorem sound (F : KripkeFrame) (hF : IsGLFrame F) :
    ∀ φ : ModalForm, GLProof φ → ValidInFrame F φ := by
  intro φ h
  induction h with
  | axK φ ψ => intro V w; exact fun a _ => a
  | axS φ ψ χ => intro V w; exact fun f g x => f x (g x)
  | axDN φ => intro V w; exact fun h => Classical.byContradiction h
  | axDist φ ψ => intro V w; exact fun f g u hu => f u hu (g u hu)
  | axLob φ =>
    intro V w hL u hu
    refine hF.2.induction (C := fun u => F.Rel w u → Forces F V u φ) u ?_ hu
    intro u ih hwu
    exact hL u hwu (fun v huv => ih v huv (hF.1 _ _ _ hwu huv))
  | @mp φ ψ _ _ ih1 ih2 => intro V w; exact ih1 V w (ih2 V w)
  | @nec φ _ ih => intro V w u _; exact ih V u

def natF : KripkeFrame := ⟨Nat, fun a b => b < a⟩

theorem natF_GL : IsGLFrame natF :=
  ⟨fun _ _ _ h1 h2 => Nat.lt_trans h2 h1, Nat.lt_wfRel.wf⟩

def propT (B : Prop → Prop) : ProvTheory where
  Form := Prop
  bot := False
  imp := fun a b => a → b
  Box := B
  Thm := fun p => p
  axK := fun _ _ a _ => a
  axS := fun _ _ _ f g x => f x (g x)
  axDN := fun _ h => Classical.byContradiction h
  mp := fun _ _ f x => f x

def pairT : ProvTheory where
  Form := Prop × Prop
  bot := (False, False)
  imp := fun a b => (a.1 → b.1, False)
  Box := fun a => (a.1 ∨ a.2, False)
  Thm := fun a => a.1
  axK := fun _ _ a _ => a
  axS := fun _ _ _ f g x => f x (g x)
  axDN := fun _ h => Classical.byContradiction h
  mp := fun _ _ f x => f x

def natT : ProvTheory where
  Form := Nat → Prop
  bot := fun _ => False
  imp := fun a b n => a n → b n
  Box := fun a n => a (n + 1)
  Thm := fun a => ∀ n, a n
  axK := fun _ _ n a _ => a
  axS := fun _ _ _ n f g x => f x (g x)
  axDN := fun _ n h => Classical.byContradiction h
  mp := fun _ _ f x n => f n (x n)

end OMA.P_mo_192181

open OMA.P_mo_192181 in
theorem OMA.solution : type_of% @OMA.S_mo_192181.main := by
  refine ⟨fun T h1 h2 h3 hd => lob T h1 h2 h3 hd, fun T hc h1 h2 h3 hd => g2 T hc h1 h2 h3 hd,
    ?_, gl4, glcon, sound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hc hn
    by_cases a : HBL1 T
    · by_cases b : HBL2 T
      · by_cases c : HBL3 T
        · by_cases d : HasNegBoxDiag T
          · exact absurd hn (g2 T hc a b c d)
          · exact Or.inr (Or.inr (Or.inr d))
        · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inl b)
    · exact Or.inl a
  · refine ⟨fun h => sound natF natF_GL _ h (fun _ _ => True) (0 : Nat), fun h => ?_,
      fun h => ?_⟩
    · exact sound natF natF_GL _ h (fun _ _ => True) (0 : Nat)
        (fun u hu => Nat.not_lt_zero u hu)
    · exact sound natF natF_GL _ h (fun _ _ => True) (1 : Nat) (0 : Nat) Nat.zero_lt_one
  · intro T hc h1 h2 h3 hd
    refine ⟨nn T (pmp T (T.Box T.bot) T.bot), ?_, ?_⟩
    · intro φ ψ
      have q1 : T.Thm (T.imp (tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)))
          (T.imp (tAnd T (T.Box φ) (tNeg T (T.Box T.bot))) (T.Box (T.imp φ ψ)))) :=
        syl T (andE1 T) (T.axK _ _)
      have q2 : T.Thm (T.imp (tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)))
          (T.imp (tAnd T (T.Box φ) (tNeg T (T.Box T.bot))) (T.Box φ))) :=
        wk T (andE1 T)
      have q5 := s2 T (s2 T (wk T (wk T (h2 φ ψ))) q1) q2
      have q6 : T.Thm (T.imp (tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)))
          (T.imp (tAnd T (T.Box φ) (tNeg T (T.Box T.bot))) (tNeg T (T.Box T.bot)))) :=
        wk T (andE2 T)
      exact s2 T (s2 T (wk T (wk T (andI T))) q5) q6
    · intro hg
      have hx : T.Thm (tAnd T (T.Box (T.imp T.bot T.bot)) (tNeg T (T.Box T.bot))) :=
        hg (T.imp T.bot T.bot) (idT T T.bot)
      exact g2 T hc h1 h2 h3 hd (T.mp _ _ (andE2 T) hx)
  · exact ⟨propT (fun _ => False), fun h => h, fun h => h, fun _ _ h => h.elim,
      fun h => h True trivial⟩
  · refine ⟨pairT, fun h => h, fun h => h.elim (fun x => x) (fun x => x),
      fun _ h => Or.inl h, fun _ h => Or.inl h, fun h => ?_⟩
    exact (h (False, True) (False, False) (Or.inl id) (Or.inr trivial)).elim id id
  · refine ⟨natT, fun h => h 0, fun _ h => h, fun _ h n => h (n + 1), fun _ _ _ f x => f x,
      fun h => ?_⟩
    exact absurd (show (2 : Nat) = 1 from h (fun n => n = 1) 0 rfl) (by decide)
  · refine ⟨propT id, fun h => h, fun h => h, fun _ h => h, fun _ _ f x => f x,
      fun _ h => h, fun h => ?_⟩
    obtain ⟨d, hd⟩ := h False
    exact hd (fun h1 h2 => (fun nd => nd (h2 nd)) (fun x => h1 x x))
