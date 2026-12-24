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
  s2 T (wk T (idT T _)) (T.axK _ _)

theorem contra {a b : T.Form} (c : T.Form) (hab : T.Thm (T.imp a b)) :
    T.Thm (T.imp (T.imp b c) (T.imp a c)) :=
  s2 T (T.axK _ _) (wk T hab)

theorem andE1 {a b : T.Form} : T.Thm (T.imp (tAnd T a b) a) :=
  syl T (contra T _ (T.mp _ _ (T.axS _ _ _) (wk T (T.axK T.bot b)))) (T.axDN a)

theorem andE2 {a b : T.Form} : T.Thm (T.imp (tAnd T a b) b) :=
  syl T (contra T _ (T.axK _ a)) (T.axDN b)

theorem andI {a b : T.Form} : T.Thm (T.imp a (T.imp b (tAnd T a b))) :=
  s3 T (s3 T (wk T (wk T (idT T _))) (syl T (T.axK a _) (T.axK _ b))) (wk T (T.axK b _))

theorem lob (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T) (hd : HasNegBoxDiag T) (ψ : T.Form)
    (hψ : T.Thm (T.imp (T.Box ψ) ψ)) : T.Thm ψ := by
  obtain ⟨d, hd⟩ := hd ψ
  have q := syl T (sR T (syl T (T.mp _ _ (h2 _ _) (h1 _ (T.mp _ _ (andE1 T) hd))) (h2 _ _))
    (h3 d)) hψ
  exact T.mp _ _ q (h1 _ (T.mp _ _ (T.mp _ _ (andE2 T) hd) q))

abbrev GLT : ProvTheory :=
  ⟨_, .bot, .imp, .box, GLProof, .axK, .axS, .axDN, fun _ _ => .mp⟩

theorem gdist {x y : ModalForm} (h : GLProof (.imp x y)) : GLProof (.imp (.box x) (.box y)) :=
  .mp (.axDist _ _) (.nec h)

theorem gl4 (φ : ModalForm) : GLProof (.imp (.box φ) (.box (.box φ))) :=
  syl GLT (syl GLT (gdist (s2 GLT (s2 GLT (wk GLT (wk GLT (andI GLT))) (GLT.axK φ _))
    (wk GLT (gdist (andE1 GLT (b := .box φ)))))) (.axLob _)) (gdist (andE2 GLT))

theorem glcon : GLProof (mIff mCon (mNeg (.box mCon))) :=
  GLT.mp _ _ (GLT.mp _ _ (andI GLT) (contra GLT .bot (.axLob .bot)))
    (contra GLT .bot (gdist (.axK _ _)))

theorem sound (F : KripkeFrame) (hF : IsGLFrame F) (φ : ModalForm) (h : GLProof φ) :
    ValidInFrame F φ := by
  induction h with
  | axK => exact fun _ _ a _ => a
  | axS => exact fun _ _ f g x => f x (g x)
  | axDN => exact fun _ _ => Classical.byContradiction
  | axDist => exact fun _ _ f g u hu => f u hu (g u hu)
  | axLob φ =>
    intro V w hL u
    exact hF.2.induction (C := fun u => F.Rel w u → Forces F V u φ) u
      fun u ih hu => hL u hu fun v hv => ih v hv (hF.1 _ _ _ hu hv)
  | mp _ _ ih1 ih2 => exact fun V w => ih1 V w (ih2 V w)
  | nec _ ih => exact fun V _ u _ => ih V u

def mdl {ι : Type} (S : ι → Prop) (B : (ι → Prop) → ι → Prop) : ProvTheory where
  Form := ι → Prop
  bot := fun _ => False
  imp := fun a b n => a n → b n
  Box := B
  Thm := fun a => ∀ n, S n → a n
  axK := fun _ _ _ _ a _ => a
  axS := fun _ _ _ _ _ f g x => f x (g x)
  axDN := fun _ _ _ => Classical.byContradiction
  mp := fun _ _ f x n h => f n h (x n h)

end OMA.P_mo_192181

open OMA.P_mo_192181 in
theorem OMA.solution : type_of% @OMA.S_mo_192181.main := by
  refine ⟨lob, fun T hc h1 h2 h3 hd hn => hc (lob T h1 h2 h3 hd _ hn),
    ?_, gl4, glcon, sound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hc hn
    simp only [Classical.or_iff_not_imp_left, Classical.not_not]
    exact fun a b c d => hc (lob T a b c d _ hn)
  · have s := sound ⟨Nat, fun a b => b < a⟩
      ⟨fun _ _ _ h1 h2 => Nat.lt_trans h2 h1, Nat.lt_wfRel.wf⟩
    exact ⟨fun h => s _ h (fun _ _ => True) (0 : Nat),
      fun h => s _ h (fun _ _ => True) (0 : Nat) Nat.not_lt_zero,
      fun h => s _ h (fun _ _ => True) (1 : Nat) (0 : Nat) Nat.zero_lt_one⟩
  · intro T hc h1 h2 h3 hd
    refine ⟨T.mp _ _ (pmp T _ _) (pmp T _ _), fun φ ψ => ?_, fun hg => ?_⟩
    · exact s2 T (s2 T (wk T (wk T (andI T))) (s2 T (s2 T (wk T (wk T (h2 φ ψ)))
        (syl T (andE1 T) (T.axK _ _))) (wk T (andE1 T)))) (wk T (andE2 T))
    · exact hc (lob T h1 h2 h3 hd _ (T.mp _ _ (andE2 T) (hg _ (idT T T.bot))))
  · exact ⟨mdl (fun _ : Unit => True) (fun _ _ => False), fun h => h () ⟨⟩, fun _ _ h => h,
      fun _ _ _ _ h => h.elim, fun h => h (fun _ => True) (fun _ _ => ⟨⟩) () ⟨⟩⟩
  · refine ⟨mdl (· = true) (fun a _ => a true ∨ a false), fun h => h _ rfl,
      fun _ _ h => h.elim id id, fun _ h _ _ => .inl (h _ rfl),
      fun _ _ _ => .inl, fun h => ?_⟩
    exact (h (· = false) (fun _ => False) true rfl (.inl (by simp [mdl]))
      (.inr rfl)).elim id id
  · refine ⟨mdl (fun _ : Nat => True) (fun a n => a (n + 1)), fun h => h 0 ⟨⟩,
      fun _ _ h => h, fun _ h _ _ => h _ ⟨⟩, fun _ _ _ _ f => f, fun h => ?_⟩
    exact absurd (show (2 : Nat) = 1 from h (· = 1) 0 ⟨⟩ rfl) (by decide)
  · refine ⟨mdl (fun _ : Unit => True) id, fun h => h () ⟨⟩, fun _ _ h => h, fun _ h => h,
      fun _ _ _ _ f => f, fun _ _ _ h => h, fun h => ?_⟩
    obtain ⟨d, hd⟩ := h (fun _ => False)
    exact hd () ⟨⟩ fun h1 h2 => (fun nd => nd (h2 nd)) fun x => h1 x x
