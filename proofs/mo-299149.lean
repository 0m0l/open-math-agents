import OMAStatements.S_mo_299149

open OMA.S_mo_299149

/-! ### Section 1: Shifting and substitution commutation for `elimSort` and `embed1` -/

private lemma elimSort_shift (c : SetCoding) (d k : Nat) (Ψ : TwoSortedForm) :
    elimSort c (shift2 d k Ψ) = shift1 d k (elimSort c Ψ) := by
  induction Ψ generalizing k with
  | eq x y => rfl
  | mem x y => rfl
  | isNat x => exact (c.shift_dom d k x).symm
  | isZero x => exact (c.shift_isZero d k x).symm
  | isSucc x y => exact (c.shift_isSucc d k x y).symm
  | isAdd x y z => exact (c.shift_isAdd d k x y z).symm
  | isMul x y z => exact (c.shift_isMul d k x y z).symm
  | bot => rfl
  | imp p q ihp ihq => simp only [shift2, elimSort, shift1, ihp, ihq]
  | and p q ihp ihq => simp only [shift2, elimSort, shift1, ihp, ihq]
  | or p q ihp ihq => simp only [shift2, elimSort, shift1, ihp, ihq]
  | allS p ihp => simp only [shift2, elimSort, shift1, ihp]
  | exS p ihp => simp only [shift2, elimSort, shift1, ihp]
  | allN p ihp =>
    simp only [shift2, elimSort, shift1, ihp]
    rw [c.shift_dom d (k + 1) 0]
    simp [shiftIdx]
  | exN p ihp =>
    simp only [shift2, elimSort, shift1, ihp]
    rw [c.shift_dom d (k + 1) 0]
    simp [shiftIdx]

private lemma elimSort_subst (c : SetCoding) (k v : Nat) (Ψ : TwoSortedForm) :
    elimSort c (subst2 k v Ψ) = subst1 k v (elimSort c Ψ) := by
  induction Ψ generalizing k v with
  | eq x y => rfl
  | mem x y => rfl
  | isNat x => exact (c.subst_dom k v x).symm
  | isZero x => exact (c.subst_isZero k v x).symm
  | isSucc x y => exact (c.subst_isSucc k v x y).symm
  | isAdd x y z => exact (c.subst_isAdd k v x y z).symm
  | isMul x y z => exact (c.subst_isMul k v x y z).symm
  | bot => rfl
  | imp p q ihp ihq => simp only [subst2, elimSort, subst1, ihp, ihq]
  | and p q ihp ihq => simp only [subst2, elimSort, subst1, ihp, ihq]
  | or p q ihp ihq => simp only [subst2, elimSort, subst1, ihp, ihq]
  | allS p ihp => simp only [subst2, elimSort, subst1, ihp]
  | exS p ihp => simp only [subst2, elimSort, subst1, ihp]
  | allN p ihp =>
    simp only [subst2, elimSort, subst1, ihp]
    rw [c.subst_dom (k + 1) (v + 1) 0]
    simp [substIdx]
  | exN p ihp =>
    simp only [subst2, elimSort, subst1, ihp]
    rw [c.subst_dom (k + 1) (v + 1) 0]
    simp [substIdx]

private lemma elimSort_embed1 (c : SetCoding) (ψ : SetForm) :
    elimSort c (embed1 ψ) = ψ := by
  induction ψ with
  | eq x y => rfl
  | mem x y => rfl
  | bot => rfl
  | imp p q ihp ihq => simp only [embed1, elimSort, ihp, ihq]
  | and p q ihp ihq => simp only [embed1, elimSort, ihp, ihq]
  | or p q ihp ihq => simp only [embed1, elimSort, ihp, ihq]
  | all p ihp => simp only [embed1, elimSort, ihp]
  | ex p ihp => simp only [embed1, elimSort, ihp]

private lemma embed1_shift (d k : Nat) (ψ : SetForm) :
    embed1 (shift1 d k ψ) = shift2 d k (embed1 ψ) := by
  induction ψ generalizing k with
  | eq x y => rfl
  | mem x y => rfl
  | bot => rfl
  | imp p q ihp ihq => simp only [shift1, embed1, shift2, ihp, ihq]
  | and p q ihp ihq => simp only [shift1, embed1, shift2, ihp, ihq]
  | or p q ihp ihq => simp only [shift1, embed1, shift2, ihp, ihq]
  | all p ihp => simp only [shift1, embed1, shift2, ihp]
  | ex p ihp => simp only [shift1, embed1, shift2, ihp]

private lemma embed1_subst (k v : Nat) (ψ : SetForm) :
    embed1 (subst1 k v ψ) = subst2 k v (embed1 ψ) := by
  induction ψ generalizing k v with
  | eq x y => rfl
  | mem x y => rfl
  | bot => rfl
  | imp p q ihp ihq => simp only [subst1, embed1, subst2, ihp, ihq]
  | and p q ihp ihq => simp only [subst1, embed1, subst2, ihp, ihq]
  | or p q ihp ihq => simp only [subst1, embed1, subst2, ihp, ihq]
  | all p ihp => simp only [subst1, embed1, subst2, ihp]
  | ex p ihp => simp only [subst1, embed1, subst2, ihp]

/-! ### Section 3: Parts 1, 2, 3 — Sort Elimination, Transfer, and Coding Invariance -/

private lemma part1 (c : SetCoding) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop)
    (hax : ∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ)) :
    (∀ Ψ, IProv2 ZFI Ψ → IProv1 IZF (elimSort c Ψ)) ∧
    (∀ ψ, IProv2 ZFI (embed1 ψ) → IProv1 IZF ψ) := by
  have hmain : ∀ Ψ, IProv2 ZFI Ψ → IProv1 IZF (elimSort c Ψ) := by
    intro Ψ h
    induction h with
    | ax hZ => exact hax _ hZ
    | k => exact IProv1.k
    | s => exact IProv1.s
    | efq => exact IProv1.efq
    | andIntro => exact IProv1.andIntro
    | andElimL => exact IProv1.andElimL
    | andElimR => exact IProv1.andElimR
    | orIntroL => exact IProv1.orIntroL
    | orIntroR => exact IProv1.orIntroR
    | orElim => exact IProv1.orElim
    | allSElim v =>
      dsimp only [elimSort]
      rw [elimSort_subst]
      exact IProv1.allElim v
    | allSIntro _ ih =>
      dsimp only [elimSort] at ih ⊢
      rw [elimSort_shift] at ih
      exact IProv1.allIntro ih
    | exSIntro v =>
      dsimp only [elimSort]
      rw [elimSort_subst]
      exact IProv1.exIntro v
    | exSElim _ ih =>
      dsimp only [elimSort] at ih ⊢
      rw [elimSort_shift] at ih
      exact IProv1.exElim ih
    | @allNElim p v =>
      dsimp only [elimSort]
      have h1 := IProv1.allElim (S := IZF) (p := .imp (c.dom 0) (elimSort c p)) v
      dsimp only [subst1] at h1
      rw [c.subst_dom 0 v 0] at h1
      simp only [substIdx, Nat.lt_irrefl, ite_false, ite_true] at h1
      rw [elimSort_subst]
      exact h1
    | allNIntro _ ih =>
      dsimp only [elimSort] at ih ⊢
      rw [elimSort_shift] at ih
      exact IProv1.allIntro ih
    | @exNIntro p v =>
      dsimp only [elimSort]
      have h1 := IProv1.exIntro (S := IZF) (p := .and (c.dom 0) (elimSort c p)) v
      dsimp only [subst1] at h1
      rw [c.subst_dom 0 v 0] at h1
      simp only [substIdx, Nat.lt_irrefl, ite_false, ite_true] at h1
      rw [elimSort_subst]
      exact h1
    | exNElim _ ih =>
      dsimp only [elimSort] at ih ⊢
      rw [elimSort_shift] at ih
      exact IProv1.exElim ih
    | mp _ _ ih1 ih2 => exact IProv1.mp ih1 ih2
  refine ⟨hmain, fun ψ h => ?_⟩
  have h1 := hmain (embed1 ψ) h
  rw [elimSort_embed1] at h1
  exact h1

private lemma iprov1_to_iprov2 {IZF : SetForm → Prop} {ZFI : TwoSortedForm → Prop}
    (hext : ∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ)) :
    ∀ ψ, IProv1 IZF ψ → IProv2 ZFI (embed1 ψ) := by
  intro ψ h
  induction h with
  | ax hI => exact hext _ hI
  | k => exact IProv2.k
  | s => exact IProv2.s
  | efq => exact IProv2.efq
  | andIntro => exact IProv2.andIntro
  | andElimL => exact IProv2.andElimL
  | andElimR => exact IProv2.andElimR
  | orIntroL => exact IProv2.orIntroL
  | orIntroR => exact IProv2.orIntroR
  | orElim => exact IProv2.orElim
  | allElim v =>
    dsimp only [embed1]
    rw [embed1_subst]
    exact IProv2.allSElim v
  | allIntro _ ih =>
    dsimp only [embed1] at ih ⊢
    rw [embed1_shift] at ih
    exact IProv2.allSIntro ih
  | exIntro v =>
    dsimp only [embed1]
    rw [embed1_subst]
    exact IProv2.exSIntro v
  | exElim _ ih =>
    dsimp only [embed1] at ih ⊢
    rw [embed1_shift] at ih
    exact IProv2.exSElim ih
  | mp _ _ ih1 ih2 => exact IProv2.mp ih1 ih2

private lemma coding_bridge_iff (c : SetCoding) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop)
    (hext : ∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ))
    (helim : ∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ))
    (hbridge : ∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c φ)))) (φ : ArithForm) :
    IProv1 IZF (arithCode c φ) ↔ IProv2 ZFI (embedA φ) := by
  constructor
  · intro h1
    have h2 : IProv2 ZFI (embed1 (arithCode c φ)) := iprov1_to_iprov2 hext _ h1
    have hba : IProv2 ZFI (.imp (embed1 (arithCode c φ)) (embedA φ)) :=
      IProv2.mp IProv2.andElimR (hbridge φ)
    exact IProv2.mp hba h2
  · intro h2
    exact (part1 c IZF ZFI helim).1 (embedA φ) h2

private lemma part2 (c : SetCoding) (T : ArithForm → Prop)
    (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop)
    (hext : ∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ))
    (helim : ∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ))
    (hcons : ∀ φ, IProv2 ZFI (embedA φ) ↔ IProv T φ)
    (hbridge : ∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c φ))))
    (φ : ArithForm) :
    (IProv1 IZF (arithCode c φ) ↔ IProv2 ZFI (embedA φ)) ∧
    (IProv1 IZF (arithCode c φ) ↔ IProv T φ) := by
  have h1 := coding_bridge_iff c IZF ZFI hext helim hbridge φ
  exact ⟨h1, h1.trans (hcons φ)⟩

private lemma part3 (c1 c2 : SetCoding) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop)
    (hext : ∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ))
    (helim1 : ∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c1 Ψ))
    (helim2 : ∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c2 Ψ))
    (hbridge1 : ∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c1 φ))))
    (hbridge2 : ∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c2 φ))))
    (φ : ArithForm) :
    IProv1 IZF (arithCode c1 φ) ↔ IProv1 IZF (arithCode c2 φ) :=
  (coding_bridge_iff c1 IZF ZFI hext helim1 hbridge1 φ).trans
    (coding_bridge_iff c2 IZF ZFI hext helim2 hbridge2 φ).symm

/-! ### Section 4: Part 4 — Constructive Dedekind-Peano Categoricity -/

private lemma part4 {α β : Type} (P1 : PeanoStructure α) (P2 : PeanoStructure β) :
    ∃ f : α → β, ∃ g : β → α,
      (∀ x, g (f x) = x) ∧
      (∀ y, f (g y) = y) ∧
      f P1.zero = P2.zero ∧
      (∀ x, f (P1.succ x) = P2.succ (f x)) ∧
      (∀ x y, f (P1.add x y) = P2.add (f x) (f y)) ∧
      (∀ x y, f (P1.mul x y) = P2.mul (f x) (f y)) ∧
      (∀ h : α → β, h P1.zero = P2.zero → (∀ x, h (P1.succ x) = P2.succ (h x)) → ∀ x, h x = f x) ∧
      (∀ φ ρ, evalArith P1.toArithStructure ρ φ ↔
              evalArith P2.toArithStructure (fun n => f (ρ n)) φ) := by
  let f : α → β := P1.primRec P2.zero (fun _ acc => P2.succ acc)
  let g : β → α := P2.primRec P1.zero (fun _ acc => P1.succ acc)
  have hf0 : f P1.zero = P2.zero := P1.primRec_zero _ _
  have hfs : ∀ x, f (P1.succ x) = P2.succ (f x) := fun x => P1.primRec_succ _ _ x
  have hg0 : g P2.zero = P1.zero := P2.primRec_zero _ _
  have hgs : ∀ y, g (P2.succ y) = P1.succ (g y) := fun y => P2.primRec_succ _ _ y
  have hgf : ∀ x, g (f x) = x :=
    P1.ind (fun x => g (f x) = x) (by rw [hf0, hg0]) (fun x ih => by rw [hfs, hgs, ih])
  have hfg : ∀ y, f (g y) = y :=
    P2.ind (fun y => f (g y) = y) (by rw [hg0, hf0]) (fun y ih => by rw [hgs, hfs, ih])
  have hf_inj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂ := fun x₁ x₂ h => by
    have := congrArg g h
    rw [hgf, hgf] at this
    exact this
  have hf_add : ∀ x y, f (P1.add x y) = P2.add (f x) (f y) := fun x =>
    P1.ind (fun y => f (P1.add x y) = P2.add (f x) (f y))
      (by rw [P1.add_zero, hf0, P2.add_zero])
      (fun y ih => by rw [P1.add_succ, hfs, ih, hfs, P2.add_succ])
  have hf_mul : ∀ x y, f (P1.mul x y) = P2.mul (f x) (f y) := fun x =>
    P1.ind (fun y => f (P1.mul x y) = P2.mul (f x) (f y))
      (by rw [P1.mul_zero, hf0, P2.mul_zero])
      (fun y ih => by rw [P1.mul_succ, hf_add, ih, hfs, P2.mul_succ])
  have huniq : ∀ h : α → β, h P1.zero = P2.zero → (∀ x, h (P1.succ x) = P2.succ (h x)) →
      ∀ x, h x = f x := fun h h0 hs =>
    P1.ind (fun x => h x = f x) (by rw [h0, hf0]) (fun x ih => by rw [hs, hfs, ih])
  have heval : ∀ φ ρ, evalArith P1.toArithStructure ρ φ ↔
      evalArith P2.toArithStructure (fun n => f (ρ n)) φ := by
    intro φ
    induction φ with
    | eq x y =>
      intro ρ
      exact ⟨fun h => congrArg f h, fun h => hf_inj _ _ h⟩
    | isZero x =>
      intro ρ
      dsimp only [evalArith]
      exact ⟨fun h => by rw [h, hf0], fun h => hf_inj _ _ (by rw [h, hf0])⟩
    | isSucc x y =>
      intro ρ
      dsimp only [evalArith]
      exact ⟨fun h => by rw [← hfs, h], fun h => hf_inj _ _ (by rw [hfs, h])⟩
    | isAdd x y z =>
      intro ρ
      dsimp only [evalArith]
      exact ⟨fun h => by rw [← hf_add, h], fun h => hf_inj _ _ (by rw [hf_add, h])⟩
    | isMul x y z =>
      intro ρ
      dsimp only [evalArith]
      exact ⟨fun h => by rw [← hf_mul, h], fun h => hf_inj _ _ (by rw [hf_mul, h])⟩
    | bot => intro _; exact Iff.rfl
    | imp p q ihp ihq =>
      intro ρ
      exact ⟨fun h hp => (ihq ρ).mp (h ((ihp ρ).mpr hp)),
             fun h hp => (ihq ρ).mpr (h ((ihp ρ).mp hp))⟩
    | and p q ihp ihq =>
      intro ρ
      exact ⟨fun ⟨hp, hq⟩ => ⟨(ihp ρ).mp hp, (ihq ρ).mp hq⟩,
             fun ⟨hp, hq⟩ => ⟨(ihp ρ).mpr hp, (ihq ρ).mpr hq⟩⟩
    | or p q ihp ihq =>
      intro ρ
      exact ⟨fun h => h.elim (fun hp => Or.inl ((ihp ρ).mp hp)) (fun hq => Or.inr ((ihq ρ).mp hq)),
             fun h => h.elim (fun hp => Or.inl ((ihp ρ).mpr hp)) (fun hq => Or.inr ((ihq ρ).mpr hq))⟩
    | all p ihp =>
      intro ρ
      constructor
      · intro h b
        have h1 := (ihp (consEnv (g b) ρ)).mp (h (g b))
        have henv : (fun n => f (consEnv (g b) ρ n)) = consEnv b (fun n => f (ρ n)) := by
          funext n; cases n with
          | zero => exact hfg b
          | succ n => rfl
        rw [henv] at h1
        exact h1
      · intro h a
        have h1 := h (f a)
        have henv : consEnv (f a) (fun n => f (ρ n)) = (fun n => f (consEnv a ρ n)) := by
          funext n; cases n with
          | zero => rfl
          | succ n => rfl
        rw [henv] at h1
        exact (ihp (consEnv a ρ)).mpr h1
    | ex p ihp =>
      intro ρ
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨f a, ?_⟩
        have h1 := (ihp (consEnv a ρ)).mp ha
        have henv : (fun n => f (consEnv a ρ n)) = consEnv (f a) (fun n => f (ρ n)) := by
          funext n; cases n with
          | zero => rfl
          | succ n => rfl
        rw [henv] at h1
        exact h1
      · rintro ⟨b, hb⟩
        refine ⟨g b, ?_⟩
        have henv : consEnv b (fun n => f (ρ n)) = (fun n => f (consEnv (g b) ρ n)) := by
          funext n; cases n with
          | zero => exact (hfg b).symm
          | succ n => rfl
        rw [henv] at hb
        exact (ihp (consEnv (g b) ρ)).mpr hb
  exact ⟨f, g, hgf, hfg, hf0, hfs, hf_add, hf_mul, huniq, heval⟩

/-! ### Section 5: Part 5 — Concrete von Neumann vs. Zermelo Witness -/

private lemma hfCard_vN (n : Nat) : hfCard (vN n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold vN
    cases h : vN n with
    | mk xs =>
      rw [h] at ih
      exact congrArg Nat.succ ih

private def hfDepth : HFTree → Nat
  | .mk [] => 0
  | .mk (x :: _) => hfDepth x + 1

private lemma hfDepth_zermelo (n : Nat) : hfDepth (zermelo n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private def transportPeano {α : Type} (toA : Nat → α) (fromA : α → Nat)
    (hleft : ∀ n, fromA (toA n) = n) (hright : ∀ a, toA (fromA a) = a) : PeanoStructure α where
  zero := toA 0
  succ a := toA (fromA a + 1)
  add a b := toA (fromA a + fromA b)
  mul a b := toA (fromA a * fromA b)
  succ_ne_zero a h := by
    have := congrArg fromA h
    rw [hleft, hleft] at this
    exact Nat.succ_ne_zero _ this
  succ_inj a b h := by
    have := congrArg fromA h
    rw [hleft, hleft] at this
    have h2 : fromA a = fromA b := Nat.succ.inj this
    rw [← hright a, ← hright b, h2]
  add_zero a := by rw [hleft, Nat.add_zero, hright]
  add_succ a b := by rw [hleft, hleft, Nat.add_succ]
  mul_zero a := by rw [hleft, Nat.mul_zero]
  mul_succ a b := by rw [hleft, hleft, Nat.mul_succ]
  ind P h0 hs a := by
    have hnat : ∀ n, P (toA n) := fun n =>
      Nat.rec h0 (fun k ih => by
        have hstep := hs (toA k) ih
        rw [hleft] at hstep
        exact hstep) n
    rw [← hright a]
    exact hnat (fromA a)
  primRec z s a := Nat.rec z (fun k acc => s (toA k) acc) (fromA a)
  primRec_zero z s := by rw [hleft]; rfl
  primRec_succ z s a := by rw [hleft]; dsimp only; rw [hright]

private lemma part5 :
    ∃ (PV : PeanoStructure VNNum) (PZ : PeanoStructure ZermeloNum) (f : VNNum → ZermeloNum),
      hfCard (vN 2) = 2 ∧ hfCard (zermelo 2) = 1 ∧ vN 2 ≠ zermelo 2 ∧
      (∀ φ ρ, evalArith PV.toArithStructure ρ φ ↔
              evalArith PZ.toArithStructure (fun n => f (ρ n)) φ) := by
  let PV : PeanoStructure VNNum :=
    transportPeano (fun n => ⟨vN n, ⟨n, rfl⟩⟩) (fun t => hfCard t.1)
      (fun n => hfCard_vN n)
      (fun ⟨t, ⟨n, hn⟩⟩ => Subtype.ext (by subst hn; rw [hfCard_vN]))
  let PZ : PeanoStructure ZermeloNum :=
    transportPeano (fun n => ⟨zermelo n, ⟨n, rfl⟩⟩) (fun t => hfDepth t.1)
      (fun n => hfDepth_zermelo n)
      (fun ⟨t, ⟨n, hn⟩⟩ => Subtype.ext (by subst hn; rw [hfDepth_zermelo]))
  rcases part4 PV PZ with ⟨f, _, _, _, _, _, _, _, _, heval⟩
  have hc1 : hfCard (vN 2) = 2 := rfl
  have hc2 : hfCard (zermelo 2) = 1 := rfl
  have hne : vN 2 ≠ zermelo 2 := fun h => by
    have := congrArg hfCard h
    rw [hc1, hc2] at this
    omega
  exact ⟨PV, PZ, f, hc1, hc2, hne, heval⟩

/-! ### Section 6: Part 6 — Non-Peano Coding Obstruction -/

private lemma part6 :
    (∀ ρ, evalArith mod2Structure ρ sentTwoEqZero) ∧
    (∀ ρ, ¬ evalArith natPeano.toArithStructure ρ sentTwoEqZero) := by
  constructor
  · intro ρ
    exact ⟨false, true, false, rfl, rfl, rfl, rfl⟩
  · intro ρ ⟨x, y, z, hx, hxy, hyz, hzx⟩
    dsimp only [sentTwoEqZero, evalArith, natPeano, consEnv] at hx hxy hyz hzx
    omega

/-! ### Section 7: Part 7 — Soundness of `HA*`, `TIPrinciple`, and Consistency -/

private lemma ti_nat : TIPrinciple (fun m n : Nat => m < n) := by
  intro P hstep n
  have hstrong : ∀ k, ∀ m, m ≤ k → P m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      exact hstep 0 (fun y hy => False.elim (Nat.not_lt_zero y hy))
    | succ k ih =>
      intro m hm
      exact hstep m (fun y hy => ih y (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hy hm)))
  exact hstrong n n (Nat.le_refl n)

private lemma ti_lexLt : TIPrinciple lexLt := by
  intro P hstep p
  have houter : ∀ a : Nat, ∀ b : Nat, P (a, b) :=
    ti_nat (fun a => ∀ b : Nat, P (a, b)) (fun a iha =>
      ti_nat (fun b => P (a, b)) (fun b ihb =>
        hstep (a, b) (fun y hy => by
          rcases hy with h1 | ⟨h1, h2⟩
          · exact iha y.1 h1 y.2
          · cases y with
            | mk y1 y2 =>
              dsimp only at h1 h2
              subst h1
              exact ihb y2 h2)))
  exact houter p.1 p.2

private lemma evalArith_shift {α : Type} (M : ArithStructure α) (φ : ArithForm) :
    ∀ (c : Nat) (ρ ρ' : Nat → α),
      (∀ x, ρ' (shiftIdx 1 c x) = ρ x) →
      (evalArith M ρ' (shiftA 1 c φ) ↔ evalArith M ρ φ) := by
  induction φ with
  | eq x y => intro c ρ ρ' h; simp only [shiftA, evalArith, h]
  | isZero x => intro c ρ ρ' h; simp only [shiftA, evalArith, h]
  | isSucc x y => intro c ρ ρ' h; simp only [shiftA, evalArith, h]
  | isAdd x y z => intro c ρ ρ' h; simp only [shiftA, evalArith, h]
  | isMul x y z => intro c ρ ρ' h; simp only [shiftA, evalArith, h]
  | bot => intro _ _ _ _; exact Iff.rfl
  | imp p q ihp ihq =>
    intro c ρ ρ' h
    exact ⟨fun hpq hp => (ihq c ρ ρ' h).mp (hpq ((ihp c ρ ρ' h).mpr hp)),
           fun hpq hp => (ihq c ρ ρ' h).mpr (hpq ((ihp c ρ ρ' h).mp hp))⟩
  | and p q ihp ihq =>
    intro c ρ ρ' h
    exact ⟨fun ⟨hp, hq⟩ => ⟨(ihp c ρ ρ' h).mp hp, (ihq c ρ ρ' h).mp hq⟩,
           fun ⟨hp, hq⟩ => ⟨(ihp c ρ ρ' h).mpr hp, (ihq c ρ ρ' h).mpr hq⟩⟩
  | or p q ihp ihq =>
    intro c ρ ρ' h
    exact ⟨fun hpq => hpq.elim (fun hp => Or.inl ((ihp c ρ ρ' h).mp hp)) (fun hq => Or.inr ((ihq c ρ ρ' h).mp hq)),
           fun hpq => hpq.elim (fun hp => Or.inl ((ihp c ρ ρ' h).mpr hp)) (fun hq => Or.inr ((ihq c ρ ρ' h).mpr hq))⟩
  | all p ihp =>
    intro c ρ ρ' h
    have hcons : ∀ a x, consEnv a ρ' (shiftIdx 1 (c + 1) x) = consEnv a ρ x := by
      intro a x
      cases x with
      | zero => rfl
      | succ x =>
        dsimp only [shiftIdx]
        by_cases hx : x < c
        · rw [if_pos (Nat.succ_lt_succ hx)]
          have h1 := h x; dsimp only [shiftIdx] at h1; rw [if_pos hx] at h1; exact h1
        · rw [if_neg (fun h' => hx (Nat.lt_of_succ_lt_succ h'))]
          have h1 := h x; dsimp only [shiftIdx] at h1; rw [if_neg hx] at h1; exact h1
    exact ⟨fun hp a => (ihp (c + 1) (consEnv a ρ) (consEnv a ρ') (hcons a)).mp (hp a),
           fun hp a => (ihp (c + 1) (consEnv a ρ) (consEnv a ρ') (hcons a)).mpr (hp a)⟩
  | ex p ihp =>
    intro c ρ ρ' h
    have hcons : ∀ a x, consEnv a ρ' (shiftIdx 1 (c + 1) x) = consEnv a ρ x := by
      intro a x
      cases x with
      | zero => rfl
      | succ x =>
        dsimp only [shiftIdx]
        by_cases hx : x < c
        · rw [if_pos (Nat.succ_lt_succ hx)]
          have h1 := h x; dsimp only [shiftIdx] at h1; rw [if_pos hx] at h1; exact h1
        · rw [if_neg (fun h' => hx (Nat.lt_of_succ_lt_succ h'))]
          have h1 := h x; dsimp only [shiftIdx] at h1; rw [if_neg hx] at h1; exact h1
    exact ⟨fun ⟨a, ha⟩ => ⟨a, (ihp (c + 1) (consEnv a ρ) (consEnv a ρ') (hcons a)).mp ha⟩,
           fun ⟨a, ha⟩ => ⟨a, (ihp (c + 1) (consEnv a ρ) (consEnv a ρ') (hcons a)).mpr ha⟩⟩

private lemma evalArith_subst {α : Type} (M : ArithStructure α) (φ : ArithForm) :
    ∀ (k v : Nat) (ρ ρ' : Nat → α),
      (∀ x, ρ' (substIdx k v x) = ρ x) →
      (evalArith M ρ' (substA k v φ) ↔ evalArith M ρ φ) := by
  induction φ with
  | eq x y => intro k v ρ ρ' h; simp only [substA, evalArith, h]
  | isZero x => intro k v ρ ρ' h; simp only [substA, evalArith, h]
  | isSucc x y => intro k v ρ ρ' h; simp only [substA, evalArith, h]
  | isAdd x y z => intro k v ρ ρ' h; simp only [substA, evalArith, h]
  | isMul x y z => intro k v ρ ρ' h; simp only [substA, evalArith, h]
  | bot => intro _ _ _ _ _; exact Iff.rfl
  | imp p q ihp ihq =>
    intro k v ρ ρ' h
    exact ⟨fun hpq hp => (ihq k v ρ ρ' h).mp (hpq ((ihp k v ρ ρ' h).mpr hp)),
           fun hpq hp => (ihq k v ρ ρ' h).mpr (hpq ((ihp k v ρ ρ' h).mp hp))⟩
  | and p q ihp ihq =>
    intro k v ρ ρ' h
    exact ⟨fun ⟨hp, hq⟩ => ⟨(ihp k v ρ ρ' h).mp hp, (ihq k v ρ ρ' h).mp hq⟩,
           fun ⟨hp, hq⟩ => ⟨(ihp k v ρ ρ' h).mpr hp, (ihq k v ρ ρ' h).mpr hq⟩⟩
  | or p q ihp ihq =>
    intro k v ρ ρ' h
    exact ⟨fun hpq => hpq.elim (fun hp => Or.inl ((ihp k v ρ ρ' h).mp hp)) (fun hq => Or.inr ((ihq k v ρ ρ' h).mp hq)),
           fun hpq => hpq.elim (fun hp => Or.inl ((ihp k v ρ ρ' h).mpr hp)) (fun hq => Or.inr ((ihq k v ρ ρ' h).mpr hq))⟩
  | all p ihp =>
    intro k v ρ ρ' h
    have hcons : ∀ a x, consEnv a ρ' (substIdx (k + 1) (v + 1) x) = consEnv a ρ x := by
      intro a x
      cases x with
      | zero => rfl
      | succ x =>
        dsimp only [substIdx]
        by_cases hx : x < k
        · rw [if_pos (Nat.succ_lt_succ hx)]
          have h1 := h x; dsimp only [substIdx] at h1; rw [if_pos hx] at h1; exact h1
        · rw [if_neg (fun h' => hx (Nat.lt_of_succ_lt_succ h'))]
          by_cases heq : x = k
          · rw [if_pos (congrArg Nat.succ heq)]
            have h1 := h x; dsimp only [substIdx] at h1; rw [if_neg hx, if_pos heq] at h1; exact h1
          · rw [if_neg (fun h' => heq (Nat.succ.inj h'))]
            have hgt : 1 ≤ x := by omega
            have h1 := h x; dsimp only [substIdx] at h1; rw [if_neg hx, if_neg heq] at h1
            have hsub : x + 1 - 1 = (x - 1) + 1 := by omega
            rw [hsub]
            exact h1
    exact ⟨fun hp a => (ihp (k + 1) (v + 1) (consEnv a ρ) (consEnv a ρ') (hcons a)).mp (hp a),
           fun hp a => (ihp (k + 1) (v + 1) (consEnv a ρ) (consEnv a ρ') (hcons a)).mpr (hp a)⟩
  | ex p ihp =>
    intro k v ρ ρ' h
    have hcons : ∀ a x, consEnv a ρ' (substIdx (k + 1) (v + 1) x) = consEnv a ρ x := by
      intro a x
      cases x with
      | zero => rfl
      | succ x =>
        dsimp only [substIdx]
        by_cases hx : x < k
        · rw [if_pos (Nat.succ_lt_succ hx)]
          have h1 := h x; dsimp only [substIdx] at h1; rw [if_pos hx] at h1; exact h1
        · rw [if_neg (fun h' => hx (Nat.lt_of_succ_lt_succ h'))]
          by_cases heq : x = k
          · rw [if_pos (congrArg Nat.succ heq)]
            have h1 := h x; dsimp only [substIdx] at h1; rw [if_neg hx, if_pos heq] at h1; exact h1
          · rw [if_neg (fun h' => heq (Nat.succ.inj h'))]
            have h1 := h x; dsimp only [substIdx] at h1; rw [if_neg hx, if_neg heq] at h1
            have hsub : x + 1 - 1 = (x - 1) + 1 := by omega
            rw [hsub]
            exact h1
    exact ⟨fun ⟨a, ha⟩ => ⟨a, (ihp (k + 1) (v + 1) (consEnv a ρ) (consEnv a ρ') (hcons a)).mp ha⟩,
           fun ⟨a, ha⟩ => ⟨a, (ihp (k + 1) (v + 1) (consEnv a ρ) (consEnv a ρ') (hcons a)).mpr ha⟩⟩

private lemma haStar_sound (φ : ArithForm) (h : IProv HAStarAxioms φ) :
    ∀ ρ : Nat → Nat, evalArith natPeano.toArithStructure ρ φ := by
  induction h with
  | ax hA => exact hA
  | k => intro _ hp _; exact hp
  | s => intro _ hpqr hpq hp; exact hpqr hp (hpq hp)
  | efq => intro _ hbot; exact False.elim hbot
  | andIntro => intro _ hp hq; exact ⟨hp, hq⟩
  | andElimL => intro _ h; exact h.1
  | andElimR => intro _ h; exact h.2
  | orIntroL => intro _ hp; exact Or.inl hp
  | orIntroR => intro _ hq; exact Or.inr hq
  | orElim => intro _ hpr hqr hpq; exact hpq.elim hpr hqr
  | @allElim p v =>
    intro ρ hall
    have hsub := evalArith_subst natPeano.toArithStructure p 0 v (consEnv (ρ v) ρ) ρ (fun x => by
      cases x with
      | zero => rfl
      | succ x => rfl)
    exact hsub.mpr (hall (ρ v))
  | @allIntro p q _ ih =>
    intro ρ hp a
    have hsh := evalArith_shift natPeano.toArithStructure p 0 ρ (consEnv a ρ) (fun _ => rfl)
    exact ih (consEnv a ρ) (hsh.mpr hp)
  | @exIntro p v =>
    intro ρ hsubp
    have hsub := evalArith_subst natPeano.toArithStructure p 0 v (consEnv (ρ v) ρ) ρ (fun x => by
      cases x with
      | zero => rfl
      | succ x => rfl)
    exact ⟨ρ v, hsub.mp hsubp⟩
  | @exElim p q _ ih =>
    intro ρ ⟨a, ha⟩
    have hsh := evalArith_shift natPeano.toArithStructure q 0 ρ (consEnv a ρ) (fun _ => rfl)
    exact hsh.mp (ih (consEnv a ρ) ha)
  | mp _ _ ih1 ih2 => intro ρ; exact ih1 ρ (ih2 ρ)

private lemma part7 :
    TIPrinciple (fun m n : Nat => m < n) ∧
    TIPrinciple lexLt ∧
    (∀ φ, IProv HAStarAxioms φ → ∀ ρ, evalArith natPeano.toArithStructure ρ φ) ∧
    ¬ IProv HAStarAxioms .bot ∧
    (∀ (c : SetCoding) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop),
      (∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ)) →
      (∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ)) →
      (∀ φ, IProv2 ZFI (embedA φ) ↔ IProv HAStarAxioms φ) →
      (∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c φ)))) →
      ¬ IProv1 IZF (arithCode c .bot)) := by
  have hcons_ha : ¬ IProv HAStarAxioms .bot := fun h => haStar_sound .bot h (fun _ => 0)
  refine ⟨ti_nat, ti_lexLt, haStar_sound, hcons_ha, ?_⟩
  intro c IZF ZFI hext helim hcons hbridge hbot
  exact hcons_ha ((part2 c HAStarAxioms IZF ZFI hext helim hcons hbridge .bot).2.mp hbot)

/-! ### Section 8: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_299149.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7⟩
