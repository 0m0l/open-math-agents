import OMAStatements.S_mo_299149

open OMA.S_mo_299149

namespace OMA.P_mo_299149

theorem shiftIdx_zero_succ (d k : Nat) : shiftIdx d (k + 1) 0 = 0 := by
  simp [shiftIdx]

theorem substIdx_zero_succ (k v : Nat) : substIdx (k + 1) v 0 = 0 := by
  simp [substIdx]

theorem substIdx_self (k v : Nat) : substIdx k v k = v := by
  simp [substIdx]

theorem elim_shift (c : SetCoding) (d : Nat) (p : TwoSortedForm) : ∀ k : Nat,
    elimSort c (shift2 d k p) = shift1 d k (elimSort c p) := by
  induction p <;> intro k <;>
    simp [elimSort, shift2, shift1, c.shift_dom, c.shift_isZero, c.shift_isSucc,
      c.shift_isAdd, c.shift_isMul, shiftIdx_zero_succ, *]

theorem elim_subst (c : SetCoding) (p : TwoSortedForm) : ∀ k v : Nat,
    elimSort c (subst2 k v p) = subst1 k v (elimSort c p) := by
  induction p <;> intro k v <;>
    simp [elimSort, subst2, subst1, c.subst_dom, c.subst_isZero, c.subst_isSucc,
      c.subst_isAdd, c.subst_isMul, substIdx_zero_succ, *]

theorem embed1_shift (d : Nat) (p : SetForm) : ∀ k : Nat,
    embed1 (shift1 d k p) = shift2 d k (embed1 p) := by
  induction p <;> intro k <;> simp [embed1, shift2, shift1, *]

theorem embed1_subst (p : SetForm) : ∀ k v : Nat,
    embed1 (subst1 k v p) = subst2 k v (embed1 p) := by
  induction p <;> intro k v <;> simp [embed1, subst2, subst1, *]

theorem elim_embed1 (c : SetCoding) (p : SetForm) : elimSort c (embed1 p) = p := by
  induction p <;> simp [embed1, elimSort, *]

theorem transl (c : SetCoding) {IZF : SetForm → Prop} {ZFI : TwoSortedForm → Prop}
    (hZ : ∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ)) {Ψ : TwoSortedForm}
    (h : IProv2 ZFI Ψ) : IProv1 IZF (elimSort c Ψ) := by
  induction h with
  | ax hp => exact hZ _ hp
  | k => exact IProv1.k
  | s => exact IProv1.s
  | efq => exact IProv1.efq
  | andIntro => exact IProv1.andIntro
  | andElimL => exact IProv1.andElimL
  | andElimR => exact IProv1.andElimR
  | orIntroL => exact IProv1.orIntroL
  | orIntroR => exact IProv1.orIntroR
  | orElim => exact IProv1.orElim
  | @allSElim p v =>
    simp only [elimSort, elim_subst]
    exact IProv1.allElim v
  | @allSIntro p q _ ih =>
    simp only [elimSort, elim_shift] at ih ⊢
    exact IProv1.allIntro ih
  | @exSIntro p v =>
    simp only [elimSort, elim_subst]
    exact IProv1.exIntro v
  | @exSElim p q _ ih =>
    simp only [elimSort, elim_shift] at ih ⊢
    exact IProv1.exElim ih
  | @allNElim p v =>
    have := IProv1.allElim (S := IZF) (p := .imp (c.dom 0) (elimSort c p)) v
    simp only [subst1, c.subst_dom, substIdx_self] at this
    simp only [elimSort, elim_subst]
    exact this
  | @allNIntro p q _ ih =>
    simp only [elimSort, elim_shift] at ih ⊢
    exact IProv1.allIntro ih
  | @exNIntro p v =>
    have := IProv1.exIntro (S := IZF) (p := .and (c.dom 0) (elimSort c p)) v
    simp only [subst1, c.subst_dom, substIdx_self] at this
    simp only [elimSort, elim_subst]
    exact this
  | @exNElim p q _ ih =>
    simp only [elimSort, elim_shift] at ih ⊢
    exact IProv1.exElim ih
  | mp _ _ ih1 ih2 => exact IProv1.mp ih1 ih2

theorem emb {IZF : SetForm → Prop} {ZFI : TwoSortedForm → Prop}
    (hI : ∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ)) {ψ : SetForm}
    (h : IProv1 IZF ψ) : IProv2 ZFI (embed1 ψ) := by
  induction h with
  | ax hp => exact hI _ hp
  | k => exact IProv2.k
  | s => exact IProv2.s
  | efq => exact IProv2.efq
  | andIntro => exact IProv2.andIntro
  | andElimL => exact IProv2.andElimL
  | andElimR => exact IProv2.andElimR
  | orIntroL => exact IProv2.orIntroL
  | orIntroR => exact IProv2.orIntroR
  | orElim => exact IProv2.orElim
  | @allElim p v =>
    simp only [embed1, embed1_subst]
    exact IProv2.allSElim v
  | @allIntro p q _ ih =>
    simp only [embed1, embed1_shift] at ih ⊢
    exact IProv2.allSIntro ih
  | @exIntro p v =>
    simp only [embed1, embed1_subst]
    exact IProv2.exSIntro v
  | @exElim p q _ ih =>
    simp only [embed1, embed1_shift] at ih ⊢
    exact IProv2.exSElim ih
  | mp _ _ ih1 ih2 => exact IProv2.mp ih1 ih2

theorem key2 (c : SetCoding) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop)
    (hI : ∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ))
    (hZ : ∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ))
    (hB : ∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c φ)))) (φ : ArithForm) :
    IProv1 IZF (arithCode c φ) ↔ IProv2 ZFI (embedA φ) := by
  constructor
  · intro h
    have hb : IProv2 ZFI (.and (.imp (embedA φ) (embed1 (arithCode c φ)))
        (.imp (embed1 (arithCode c φ)) (embedA φ))) := hB φ
    exact IProv2.mp (IProv2.mp IProv2.andElimR hb) (emb hI h)
  · intro h
    exact transl c hZ h

theorem peano_iso {α β : Type} (P1 : PeanoStructure α) (P2 : PeanoStructure β) :
    ∃ f : α → β, ∃ g : β → α,
        (∀ x, g (f x) = x) ∧
        (∀ y, f (g y) = y) ∧
        f P1.zero = P2.zero ∧
        (∀ x, f (P1.succ x) = P2.succ (f x)) ∧
        (∀ x y, f (P1.add x y) = P2.add (f x) (f y)) ∧
        (∀ x y, f (P1.mul x y) = P2.mul (f x) (f y)) ∧
        (∀ h : α → β, h P1.zero = P2.zero → (∀ x, h (P1.succ x) = P2.succ (h x)) →
          ∀ x, h x = f x) ∧
        (∀ φ ρ, evalArith P1.toArithStructure ρ φ ↔
                evalArith P2.toArithStructure (fun n => f (ρ n)) φ) := by
  obtain ⟨f, f0, fs⟩ : ∃ f : α → β, f P1.zero = P2.zero ∧
      ∀ x, f (P1.succ x) = P2.succ (f x) :=
    ⟨_, P1.primRec_zero _ _, P1.primRec_succ _ _⟩
  obtain ⟨g, g0, gs⟩ : ∃ g : β → α, g P2.zero = P1.zero ∧
      ∀ x, g (P2.succ x) = P1.succ (g x) :=
    ⟨_, P2.primRec_zero _ _, P2.primRec_succ _ _⟩
  have gf : ∀ x, g (f x) = x := by
    refine P1.ind (fun x => g (f x) = x) ?_ ?_
    · show g (f P1.zero) = P1.zero
      rw [f0, g0]
    · intro x ih
      show g (f (P1.succ x)) = P1.succ x
      rw [fs, gs, ih]
  have fg : ∀ y, f (g y) = y := by
    refine P2.ind (fun y => f (g y) = y) ?_ ?_
    · show f (g P2.zero) = P2.zero
      rw [g0, f0]
    · intro y ih
      show f (g (P2.succ y)) = P2.succ y
      rw [gs, fs, ih]
  have finj : ∀ a b, f a = f b → a = b := fun a b h => by rw [← gf a, ← gf b, h]
  have fadd : ∀ x y, f (P1.add x y) = P2.add (f x) (f y) := by
    intro x
    refine P1.ind (fun y => f (P1.add x y) = P2.add (f x) (f y)) ?_ ?_
    · show f (P1.add x P1.zero) = P2.add (f x) (f P1.zero)
      rw [P1.add_zero, f0, P2.add_zero]
    · intro y ih
      show f (P1.add x (P1.succ y)) = P2.add (f x) (f (P1.succ y))
      rw [P1.add_succ, fs, ih, fs, P2.add_succ]
  have fmul : ∀ x y, f (P1.mul x y) = P2.mul (f x) (f y) := by
    intro x
    refine P1.ind (fun y => f (P1.mul x y) = P2.mul (f x) (f y)) ?_ ?_
    · show f (P1.mul x P1.zero) = P2.mul (f x) (f P1.zero)
      rw [P1.mul_zero, f0, P2.mul_zero]
    · intro y ih
      show f (P1.mul x (P1.succ y)) = P2.mul (f x) (f (P1.succ y))
      rw [P1.mul_succ, fadd, ih, fs, P2.mul_succ]
  have uniq : ∀ h : α → β, h P1.zero = P2.zero → (∀ x, h (P1.succ x) = P2.succ (h x)) →
      ∀ x, h x = f x := by
    intro h h0 hs
    refine P1.ind (fun x => h x = f x) ?_ ?_
    · show h P1.zero = f P1.zero
      rw [h0, f0]
    · intro x ih
      show h (P1.succ x) = f (P1.succ x)
      rw [hs, fs, ih]
  have hc : ∀ (a : α) (b : β) (ρ : Nat → α) (σ : Nat → β), b = f a →
      (∀ n, σ n = f (ρ n)) → ∀ n, consEnv b σ n = f (consEnv a ρ n) := by
    intro a b ρ σ hb hσ n
    cases n with
    | zero => exact hb
    | succ n => exact hσ n
  have ev : ∀ φ (ρ : Nat → α) (σ : Nat → β), (∀ n, σ n = f (ρ n)) →
      (evalArith P1.toArithStructure ρ φ ↔ evalArith P2.toArithStructure σ φ) := by
    intro φ
    induction φ with
    | eq x y =>
      intro ρ σ hσ
      show ρ x = ρ y ↔ σ x = σ y
      rw [hσ x, hσ y]
      exact ⟨fun h => by rw [h], finj _ _⟩
    | isZero x =>
      intro ρ σ hσ
      show ρ x = P1.zero ↔ σ x = P2.zero
      rw [hσ x, ← f0]
      exact ⟨fun h => by rw [h], finj _ _⟩
    | isSucc x y =>
      intro ρ σ hσ
      show P1.succ (ρ x) = ρ y ↔ P2.succ (σ x) = σ y
      rw [hσ x, hσ y, ← fs]
      exact ⟨fun h => by rw [h], finj _ _⟩
    | isAdd x y z =>
      intro ρ σ hσ
      show P1.add (ρ x) (ρ y) = ρ z ↔ P2.add (σ x) (σ y) = σ z
      rw [hσ x, hσ y, hσ z, ← fadd]
      exact ⟨fun h => by rw [h], finj _ _⟩
    | isMul x y z =>
      intro ρ σ hσ
      show P1.mul (ρ x) (ρ y) = ρ z ↔ P2.mul (σ x) (σ y) = σ z
      rw [hσ x, hσ y, hσ z, ← fmul]
      exact ⟨fun h => by rw [h], finj _ _⟩
    | bot => intro ρ σ _; exact Iff.rfl
    | imp p q ihp ihq =>
      intro ρ σ hσ
      exact imp_congr (ihp ρ σ hσ) (ihq ρ σ hσ)
    | and p q ihp ihq =>
      intro ρ σ hσ
      exact and_congr (ihp ρ σ hσ) (ihq ρ σ hσ)
    | or p q ihp ihq =>
      intro ρ σ hσ
      exact or_congr (ihp ρ σ hσ) (ihq ρ σ hσ)
    | all p ih =>
      intro ρ σ hσ
      show (∀ a, evalArith P1.toArithStructure (consEnv a ρ) p) ↔
        ∀ b, evalArith P2.toArithStructure (consEnv b σ) p
      constructor
      · intro h b
        exact (ih (consEnv (g b) ρ) (consEnv b σ) (hc _ _ ρ σ (fg b).symm hσ)).1 (h (g b))
      · intro h a
        exact (ih (consEnv a ρ) (consEnv (f a) σ) (hc _ _ ρ σ rfl hσ)).2 (h (f a))
    | ex p ih =>
      intro ρ σ hσ
      show (∃ a, evalArith P1.toArithStructure (consEnv a ρ) p) ↔
        ∃ b, evalArith P2.toArithStructure (consEnv b σ) p
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨f a, (ih (consEnv a ρ) (consEnv (f a) σ) (hc _ _ ρ σ rfl hσ)).1 ha⟩
      · rintro ⟨b, hb⟩
        exact ⟨g b, (ih (consEnv (g b) ρ) (consEnv b σ) (hc _ _ ρ σ (fg b).symm hσ)).2 hb⟩
  exact ⟨f, g, gf, fg, f0, fs, fadd, fmul, uniq, fun φ ρ => ev φ ρ _ (fun _ => rfl)⟩

theorem transport {α : Type} (to : Nat → α) (fr : α → Nat) (h1 : ∀ n, fr (to n) = n)
    (h2 : ∀ a, to (fr a) = a) : Nonempty (PeanoStructure α) :=
  ⟨{ zero := to 0
     succ := fun a => to (fr a + 1)
     add := fun a b => to (fr a + fr b)
     mul := fun a b => to (fr a * fr b)
     succ_ne_zero := fun x h => by
       have := congrArg fr h
       simp only [h1] at this
       omega
     succ_inj := fun x y h => by
       have := congrArg fr h
       simp only [h1] at this
       have h' : fr x = fr y := by omega
       calc x = to (fr x) := (h2 x).symm
         _ = to (fr y) := by rw [h']
         _ = y := h2 y
     add_zero := fun x => by
       show to (fr x + fr (to 0)) = x
       rw [h1, Nat.add_zero, h2]
     add_succ := fun x y => by
       show to (fr x + fr (to (fr y + 1))) = to (fr (to (fr x + fr y)) + 1)
       rw [h1, h1]
       congr 1
     mul_zero := fun x => by
       show to (fr x * fr (to 0)) = to 0
       rw [h1, Nat.mul_zero]
     mul_succ := fun x y => by
       show to (fr x * fr (to (fr y + 1))) = to (fr (to (fr x * fr y)) + fr x)
       rw [h1, h1, Nat.mul_add, Nat.mul_one]
     ind := fun P h0 hs x => by
       have key : ∀ n, P (to n) := by
         intro n
         induction n with
         | zero => exact h0
         | succ n ih =>
           have := hs (to n) ih
           simp only [h1] at this
           exact this
       rw [← h2 x]
       exact key _
     primRec := fun {γ} z s x => Nat.rec (motive := fun _ => γ) z (fun n r => s (to n) r) (fr x)
     primRec_zero := fun {γ} z s => by
       show Nat.rec (motive := fun _ => γ) z (fun n r => s (to n) r) (fr (to 0)) = z
       rw [h1]
       rfl
     primRec_succ := fun {γ} z s x => by
       show Nat.rec (motive := fun _ => γ) z (fun n r => s (to n) r) (fr (to (fr x + 1))) =
         s x (Nat.rec (motive := fun _ => γ) z (fun n r => s (to n) r) (fr x))
       rw [h1]
       show s (to (fr x)) _ = _
       rw [h2] }⟩

theorem transport_sub (e : Nat → HFTree) (he : ∀ m n, e m = e n → m = n) :
    Nonempty (PeanoStructure { t : HFTree // ∃ n : Nat, e n = t }) := by
  refine transport (fun n => ⟨e n, n, rfl⟩) (fun t => Classical.choose t.2) ?_ ?_
  · intro n
    exact he _ _ (Classical.choose_spec (⟨n, rfl⟩ : ∃ m, e m = e n))
  · intro t
    exact Subtype.eq (Classical.choose_spec t.2)

theorem hfvN (n : Nat) : hfCard (vN n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vN]
    cases h : vN n with
    | mk xs =>
      rw [h] at ih
      simp only [hfCard, List.length_cons] at ih ⊢
      omega

theorem zinj : ∀ m n, zermelo m = zermelo n → m = n := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => simp [zermelo] at h
  | succ m ih =>
    intro n h
    cases n with
    | zero => simp [zermelo] at h
    | succ n =>
      simp only [zermelo, HFTree.mk.injEq, List.cons.injEq, and_true] at h
      rw [ih n h]

theorem tiNat : TIPrinciple (fun m n : Nat => m < n) := by
  intro P h x
  have key : ∀ n, ∀ m, m < n → P m := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ n ih =>
      intro m hm
      apply h
      intro y hy
      have hy' : y < m := hy
      exact ih y (by omega)
  exact key (x + 1) x (Nat.lt_succ_self x)

theorem tiLex : TIPrinciple lexLt := by
  intro P h x
  have key : ∀ a b, P (a, b) := by
    intro a
    refine tiNat (fun a => ∀ b, P (a, b)) ?_ a
    intro a iha b
    refine tiNat (fun b => P (a, b)) ?_ b
    intro b ihb
    apply h
    rintro ⟨y1, y2⟩ hy
    rcases hy with hy | ⟨hy1, hy2⟩
    · exact iha y1 hy y2
    · have e1 : y1 = a := hy1
      have e2 : y2 < b := hy2
      subst e1
      exact ihb y2 e2
  exact key x.1 x.2

theorem consShift {α : Type} (a : α) (ρ σ : Nat → α) (d k : Nat)
    (h : ∀ x, σ x = ρ (shiftIdx d k x)) :
    ∀ x, consEnv a σ x = consEnv a ρ (shiftIdx d (k + 1) x) := by
  intro x
  cases x with
  | zero => rw [shiftIdx_zero_succ]; rfl
  | succ n =>
    show σ n = consEnv a ρ (shiftIdx d (k + 1) (n + 1))
    rw [h n]
    unfold shiftIdx
    by_cases hn : n < k
    · rw [if_pos hn, if_pos (by omega)]; rfl
    · rw [if_neg hn, if_neg (by omega), show n + 1 + d = (n + d) + 1 by omega]; rfl

theorem consSubst {α : Type} (a : α) (ρ σ : Nat → α) (k v : Nat)
    (h : ∀ x, σ x = ρ (substIdx k v x)) :
    ∀ x, consEnv a σ x = consEnv a ρ (substIdx (k + 1) (v + 1) x) := by
  intro x
  cases x with
  | zero => rw [substIdx_zero_succ]; rfl
  | succ n =>
    show σ n = consEnv a ρ (substIdx (k + 1) (v + 1) (n + 1))
    rw [h n]
    unfold substIdx
    by_cases hn : n < k
    · rw [if_pos hn, if_pos (by omega)]; rfl
    · by_cases hk : n = k
      · rw [if_neg hn, if_pos hk, if_neg (by omega), if_pos (by omega)]; rfl
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [if_neg hn, if_neg hk, if_neg (by omega), if_neg (by omega),
          show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
        rfl

theorem evalShift {α : Type} (M : ArithStructure α) (d : Nat) (p : ArithForm) :
    ∀ (k : Nat) (ρ σ : Nat → α), (∀ x, σ x = ρ (shiftIdx d k x)) →
      (evalArith M ρ (shiftA d k p) ↔ evalArith M σ p) := by
  induction p with
  | imp p q ihp ihq =>
    intro k ρ σ h; exact imp_congr (ihp k ρ σ h) (ihq k ρ σ h)
  | and p q ihp ihq =>
    intro k ρ σ h; exact and_congr (ihp k ρ σ h) (ihq k ρ σ h)
  | or p q ihp ihq =>
    intro k ρ σ h; exact or_congr (ihp k ρ σ h) (ihq k ρ σ h)
  | all p ih =>
    intro k ρ σ h
    exact forall_congr' (fun a => ih (k + 1) _ _ (consShift a ρ σ d k h))
  | ex p ih =>
    intro k ρ σ h
    exact exists_congr (fun a => ih (k + 1) _ _ (consShift a ρ σ d k h))
  | bot => intro k ρ σ _; exact Iff.rfl
  | _ => intro k ρ σ h; simp only [shiftA, evalArith, h]

theorem evalSubst {α : Type} (M : ArithStructure α) (p : ArithForm) :
    ∀ (k v : Nat) (ρ σ : Nat → α), (∀ x, σ x = ρ (substIdx k v x)) →
      (evalArith M ρ (substA k v p) ↔ evalArith M σ p) := by
  induction p with
  | imp p q ihp ihq =>
    intro k v ρ σ h; exact imp_congr (ihp k v ρ σ h) (ihq k v ρ σ h)
  | and p q ihp ihq =>
    intro k v ρ σ h; exact and_congr (ihp k v ρ σ h) (ihq k v ρ σ h)
  | or p q ihp ihq =>
    intro k v ρ σ h; exact or_congr (ihp k v ρ σ h) (ihq k v ρ σ h)
  | all p ih =>
    intro k v ρ σ h
    exact forall_congr' (fun a => ih (k + 1) (v + 1) _ _ (consSubst a ρ σ k v h))
  | ex p ih =>
    intro k v ρ σ h
    exact exists_congr (fun a => ih (k + 1) (v + 1) _ _ (consSubst a ρ σ k v h))
  | bot => intro k v ρ σ _; exact Iff.rfl
  | _ => intro k v ρ σ h; simp only [substA, evalArith, h]

theorem cond0 {α : Type} (ρ : Nat → α) (v : Nat) :
    ∀ x, consEnv (ρ v) ρ x = ρ (substIdx 0 v x) := by
  intro x
  cases x with
  | zero => simp [substIdx, consEnv]
  | succ n => simp [substIdx, consEnv]

theorem cond1 {α : Type} (a : α) (ρ : Nat → α) :
    ∀ x, ρ x = consEnv a ρ (shiftIdx 1 0 x) := by
  intro x
  simp [shiftIdx, consEnv]

theorem sound : ∀ φ, IProv HAStarAxioms φ → ∀ ρ, evalArith natPeano.toArithStructure ρ φ := by
  intro φ h
  induction h with
  | ax hp => exact hp
  | k => intro ρ; exact fun a _ => a
  | s => intro ρ; exact fun f g a => f a (g a)
  | efq => intro ρ; exact fun h => h.elim
  | andIntro => intro ρ; exact fun a b => ⟨a, b⟩
  | andElimL => intro ρ; exact fun h => h.1
  | andElimR => intro ρ; exact fun h => h.2
  | orIntroL => intro ρ; exact Or.inl
  | orIntroR => intro ρ; exact Or.inr
  | orElim => intro ρ; exact fun f g h => h.elim f g
  | @allElim p v =>
    intro ρ hall
    exact (evalSubst _ p 0 v ρ (consEnv (ρ v) ρ) (cond0 ρ v)).2 (hall (ρ v))
  | @allIntro p q _ ih =>
    intro ρ hp a
    exact ih (consEnv a ρ) ((evalShift _ 1 p 0 (consEnv a ρ) ρ (cond1 a ρ)).2 hp)
  | @exIntro p v =>
    intro ρ hp
    exact ⟨ρ v, (evalSubst _ p 0 v ρ (consEnv (ρ v) ρ) (cond0 ρ v)).1 hp⟩
  | @exElim p q _ ih =>
    intro ρ hex
    obtain ⟨a, ha⟩ := hex
    exact (evalShift _ 1 q 0 (consEnv a ρ) ρ (cond1 a ρ)).1 (ih (consEnv a ρ) ha)
  | mp _ _ ih1 ih2 => intro ρ; exact ih1 ρ (ih2 ρ)

theorem consistent : ¬ IProv HAStarAxioms .bot := fun h => sound _ h (fun _ => 0)

end OMA.P_mo_299149

open OMA.P_mo_299149
theorem OMA.solution : type_of% @OMA.S_mo_299149.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c IZF ZFI hZ
    refine ⟨fun Ψ h => transl c hZ h, fun ψ h => ?_⟩
    have := transl c hZ h
    rwa [elim_embed1] at this
  · intro c T IZF ZFI hI hZ hT hB φ
    have key := key2 c IZF ZFI hI hZ hB φ
    exact ⟨key, key.trans (hT φ)⟩
  · intro c1 c2 IZF ZFI hI hZ1 hZ2 hB1 hB2 φ
    exact (key2 c1 IZF ZFI hI hZ1 hB1 φ).trans (key2 c2 IZF ZFI hI hZ2 hB2 φ).symm
  · intro α β P1 P2
    exact peano_iso P1 P2
  · obtain ⟨PV⟩ : Nonempty (PeanoStructure VNNum) :=
      transport_sub vN (fun m n h => by
        have := congrArg hfCard h
        rwa [hfvN, hfvN] at this)
    obtain ⟨PZ⟩ : Nonempty (PeanoStructure ZermeloNum) := transport_sub zermelo zinj
    obtain ⟨f, _, _, _, _, _, _, _, _, hev⟩ := peano_iso PV PZ
    have h2 : hfCard (vN 2) = 2 := hfvN 2
    have h3 : hfCard (zermelo 2) = 1 := rfl
    refine ⟨PV, PZ, f, h2, h3, fun h => ?_, hev⟩
    exact absurd (h2.symm.trans ((congrArg hfCard h).trans h3)) (by decide)
  · refine ⟨fun ρ => ⟨false, true, false, rfl, rfl, rfl, rfl⟩, fun ρ h => ?_⟩
    obtain ⟨a, b, c, h0, h1, h2, h3⟩ := h
    have e0 : a = 0 := h0
    have e1 : a + 1 = b := h1
    have e2 : b + 1 = c := h2
    have e3 : c = a := h3
    omega
  · refine ⟨tiNat, tiLex, sound, consistent, ?_⟩
    intro c IZF ZFI hI hZ hT hB h
    exact consistent ((hT .bot).1 ((key2 c IZF ZFI hI hZ hB .bot).1 h))
