import OMAStatements.S_mo_152703
import Mathlib
-- Credit: @pankajarm

namespace OMA.X152

open OMA.S_mo_152703

variable {Atom ι : Type} {Idx : ι → Type}

theorem insMono {S T : Form Atom Idx → Prop} (a : Form Atom Idx) (h : ∀ x, S x → T x) :
    ∀ x, seqInsert a S x → seqInsert a T x := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h x hx)

theorem wk {Γ Δ : Form Atom Idx → Prop} (h : CFProof Atom Idx Γ Δ) :
    ∀ {Γ' Δ' : Form Atom Idx → Prop}, (∀ x, Γ x → Γ' x) → (∀ x, Δ x → Δ' x) →
      CFProof Atom Idx Γ' Δ' := by
  induction h with
  | ax p h1 h2 => intro Γ' Δ' hg hd; exact .ax p (hg _ h1) (hd _ h2)
  | negL A h1 _ ih => intro Γ' Δ' hg hd; exact .negL A (hg _ h1) (ih hg (insMono _ hd))
  | negR A h1 _ ih => intro Γ' Δ' hg hd; exact .negR A (hd _ h1) (ih (insMono _ hg) hd)
  | conjL i f k h1 _ ih => intro Γ' Δ' hg hd; exact .conjL i f k (hg _ h1) (ih (insMono _ hg) hd)
  | conjR i f h1 _ ih =>
    intro Γ' Δ' hg hd; exact .conjR i f (hd _ h1) (fun k => ih k hg (insMono _ hd))
  | disjL i f h1 _ ih =>
    intro Γ' Δ' hg hd; exact .disjL i f (hg _ h1) (fun k => ih k (insMono _ hg) hd)
  | disjR i f k h1 _ ih => intro Γ' Δ' hg hd; exact .disjR i f k (hd _ h1) (ih hg (insMono _ hd))

theorem invNegR (B : Form Atom Idx) {Γ' Δ' : Form Atom Idx → Prop} (h : CFProof Atom Idx Γ' Δ') :
    ∀ Γ Δ, (∀ x, Γ' x → Γ x) → (∀ x, Δ' x → seqInsert (Form.neg B) Δ x) →
      CFProof Atom Idx (seqInsert B Γ) Δ := by
  induction h with
  | ax p h1 h2 =>
    intro Γ Δ hg hd
    rcases hd _ h2 with e | e
    · cases e
    · exact .ax p (Or.inr (hg _ h1)) e
  | negL A h1 _ ih =>
    intro Γ Δ hg hd
    exact .negL A (Or.inr (hg _ h1)) (ih Γ _ hg (fun x hx => by
      rcases hx with hx | hx
      · exact Or.inr (Or.inl hx)
      · rcases hd x hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)))
  | negR A h1 _ ih =>
    intro Γ Δ hg hd
    rcases hd _ h1 with e | e
    · cases e
      exact wk (ih _ Δ (insMono _ hg) hd) (fun x hx => by
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact hx) (fun x hx => hx)
    · exact .negR A e (wk (ih (seqInsert A Γ) Δ (insMono _ hg) hd)
        (fun x hx => by
          rcases hx with hx | hx | hx
          · exact Or.inr (Or.inl hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)) (fun x hx => hx))
  | conjL i f k h1 _ ih =>
    intro Γ Δ hg hd
    exact .conjL i f k (Or.inr (hg _ h1)) (wk (ih (seqInsert (f k) Γ) Δ (insMono _ hg) hd)
        (fun x hx => by
          rcases hx with hx | hx | hx
          · exact Or.inr (Or.inl hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)) (fun x hx => hx))
  | conjR i f h1 _ ih =>
    intro Γ Δ hg hd
    rcases hd _ h1 with e | e
    · cases e
    · exact .conjR i f e (fun k => ih k Γ _ hg (fun x hx => by
        rcases hx with hx | hx
        · exact Or.inr (Or.inl hx)
        · rcases hd x hx with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)))
  | disjL i f h1 _ ih =>
    intro Γ Δ hg hd
    exact .disjL i f (Or.inr (hg _ h1)) (fun k => wk (ih k (seqInsert (f k) Γ) Δ (insMono _ hg) hd)
        (fun x hx => by
          rcases hx with hx | hx | hx
          · exact Or.inr (Or.inl hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)) (fun x hx => hx))
  | disjR i f k h1 _ ih =>
    intro Γ Δ hg hd
    rcases hd _ h1 with e | e
    · cases e
    · exact .disjR i f k e (ih Γ _ hg (fun x hx => by
        rcases hx with hx | hx
        · exact Or.inr (Or.inl hx)
        · rcases hd x hx with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)))

theorem swapI {S : Form Atom Idx → Prop} (a b : Form Atom Idx) :
    ∀ x, seqInsert a (seqInsert b S) x → seqInsert b (seqInsert a S) x := by
  intro x hx
  rcases hx with hx | hx | hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inl hx
  · exact Or.inr (Or.inr hx)

theorem dupI {S : Form Atom Idx → Prop} (a : Form Atom Idx) :
    ∀ x, seqInsert a (seqInsert a S) x → seqInsert a S x := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact hx

theorem subI {S : Form Atom Idx → Prop} (a b : Form Atom Idx) :
    ∀ x, seqInsert a S x → seqInsert a (seqInsert b S) x := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (Or.inr hx)

theorem condR {S T : Form Atom Idx → Prop} (X Y : Form Atom Idx)
    (h : ∀ x, S x → seqInsert X T x) :
    ∀ x, seqInsert Y S x → seqInsert X (seqInsert Y T) x := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inr (Or.inl hx)
  · rcases h x hx with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

theorem idI {S : Form Atom Idx → Prop} : ∀ x, S x → S x := fun _ hx => hx

theorem orI {S : Form Atom Idx → Prop} (a : Form Atom Idx) : ∀ x, S x → seqInsert a S x :=
  fun _ hx => Or.inr hx

theorem invConjR (i : ι) (f : Idx i → Form Atom Idx) (k : Idx i) {Γ' Δ' : Form Atom Idx → Prop}
    (h : CFProof Atom Idx Γ' Δ') :
    ∀ Γ Δ, (∀ x, Γ' x → Γ x) → (∀ x, Δ' x → seqInsert (Form.conj i f) Δ x) →
      CFProof Atom Idx Γ (seqInsert (f k) Δ) := by
  induction h with
  | ax p h1 h2 =>
    intro Γ Δ hg hd
    rcases hd _ h2 with e | e
    · cases e
    · exact .ax p (hg _ h1) (Or.inr e)
  | negL A h1 _ ih =>
    intro Γ Δ hg hd
    exact .negL A (hg _ h1) (wk (ih Γ _ hg (condR _ _ hd)) idI (swapI _ _))
  | negR A h1 _ ih =>
    intro Γ Δ hg hd
    rcases hd _ h1 with e | e
    · cases e
    · exact .negR A (Or.inr e) (ih _ Δ (insMono _ hg) hd)
  | conjL i' f' k' h1 _ ih =>
    intro Γ Δ hg hd
    exact .conjL i' f' k' (hg _ h1) (ih _ Δ (insMono _ hg) hd)
  | conjR i' f' h1 _ ih =>
    intro Γ Δ hg hd
    rcases hd _ h1 with e | e
    · cases e
      exact wk (ih k Γ _ hg (condR _ _ hd)) idI (dupI _)
    · exact .conjR i' f' (Or.inr e) (fun k' => wk (ih k' Γ _ hg (condR _ _ hd)) idI (swapI _ _))
  | disjL i' f' h1 _ ih =>
    intro Γ Δ hg hd
    exact .disjL i' f' (hg _ h1) (fun k' => ih k' _ Δ (insMono _ hg) hd)
  | disjR i' f' k' h1 _ ih =>
    intro Γ Δ hg hd
    rcases hd _ h1 with e | e
    · cases e
    · exact .disjR i' f' k' (Or.inr e) (wk (ih Γ _ hg (condR _ _ hd)) idI (swapI _ _))

theorem invDisjL (i : ι) (f : Idx i → Form Atom Idx) (k : Idx i) {Γ' Δ' : Form Atom Idx → Prop}
    (h : CFProof Atom Idx Γ' Δ') :
    ∀ Γ Δ, (∀ x, Γ' x → seqInsert (Form.disj i f) Γ x) → (∀ x, Δ' x → Δ x) →
      CFProof Atom Idx (seqInsert (f k) Γ) Δ := by
  induction h with
  | ax p h1 h2 =>
    intro Γ Δ hg hd
    rcases hg _ h1 with e | e
    · cases e
    · exact .ax p (Or.inr e) (hd _ h2)
  | negL A h1 _ ih =>
    intro Γ Δ hg hd
    rcases hg _ h1 with e | e
    · cases e
    · exact .negL A (Or.inr e) (ih Γ _ hg (insMono _ hd))
  | negR A h1 _ ih =>
    intro Γ Δ hg hd
    exact .negR A (hd _ h1) (wk (ih _ Δ (condR _ _ hg) hd) (swapI _ _) idI)
  | conjL i' f' k' h1 _ ih =>
    intro Γ Δ hg hd
    rcases hg _ h1 with e | e
    · cases e
    · exact .conjL i' f' k' (Or.inr e) (wk (ih _ Δ (condR _ _ hg) hd) (swapI _ _) idI)
  | conjR i' f' h1 _ ih =>
    intro Γ Δ hg hd
    exact .conjR i' f' (hd _ h1) (fun k' => ih k' Γ _ hg (insMono _ hd))
  | disjL i' f' h1 _ ih =>
    intro Γ Δ hg hd
    rcases hg _ h1 with e | e
    · cases e
      exact wk (ih k _ Δ (condR _ _ hg) hd) (dupI _) idI
    · exact .disjL i' f' (Or.inr e) (fun k' => wk (ih k' _ Δ (condR _ _ hg) hd) (swapI _ _) idI)
  | disjR i' f' k' h1 _ ih =>
    intro Γ Δ hg hd
    exact .disjR i' f' k' (hd _ h1) (ih Γ _ hg (insMono _ hd))

theorem leftInd (A : Form Atom Idx)
    (HN : ∀ B Γ Δ, Form.neg B = A → CFProof Atom Idx (seqInsert B Γ) Δ →
      CFProof Atom Idx (seqInsert A Γ) Δ → CFProof Atom Idx Γ Δ)
    (HC : ∀ (i : ι) (f : Idx i → Form Atom Idx) Γ Δ, Form.conj i f = A →
      (∀ k, CFProof Atom Idx Γ (seqInsert (f k) Δ)) →
      CFProof Atom Idx (seqInsert A Γ) Δ → CFProof Atom Idx Γ Δ)
    (HD : ∀ (i : ι) (f : Idx i → Form Atom Idx) k Γ Δ, Form.disj i f = A →
      CFProof Atom Idx Γ (seqInsert (f k) Δ) →
      CFProof Atom Idx (seqInsert A Γ) Δ → CFProof Atom Idx Γ Δ)
    {Γ Δ' : Form Atom Idx → Prop} (h : CFProof Atom Idx Γ Δ') :
    ∀ Δ, (∀ x, Δ' x → seqInsert A Δ x) → CFProof Atom Idx (seqInsert A Γ) Δ →
      CFProof Atom Idx Γ Δ := by
  induction h with
  | ax p h1 h2 =>
    intro Δ hd h2'
    rcases hd _ h2 with e | e
    · subst e
      exact wk h2' (fun x hx => by
        rcases hx with hx | hx
        · rw [hx]; exact h1
        · exact hx) idI
    · exact .ax p h1 e
  | negL B h1 _ ih =>
    intro Δ hd h2'
    exact .negL B h1 (ih _ (condR _ _ hd) (wk h2' idI (orI _)))
  | negR B h1 _ ih =>
    intro Δ hd h2'
    have := ih Δ hd (wk h2' (subI _ _) idI)
    rcases hd _ h1 with e | e
    · exact HN B _ Δ e this h2'
    · exact .negR B e this
  | conjL i f k h1 _ ih =>
    intro Δ hd h2'
    exact .conjL i f k h1 (ih Δ hd (wk h2' (subI _ _) idI))
  | conjR i f h1 _ ih =>
    intro Δ hd h2'
    have := fun k => ih k _ (condR _ _ hd) (wk h2' idI (orI _))
    rcases hd _ h1 with e | e
    · exact HC i f _ Δ e this h2'
    · exact .conjR i f e this
  | disjL i f h1 _ ih =>
    intro Δ hd h2'
    exact .disjL i f h1 (fun k => ih k Δ hd (wk h2' (subI _ _) idI))
  | disjR i f k h1 _ ih =>
    intro Δ hd h2'
    have := ih _ (condR _ _ hd) (wk h2' idI (orI _))
    rcases hd _ h1 with e | e
    · exact HD i f k _ Δ e this h2'
    · exact .disjR i f k e this

theorem rightInd (A : Form Atom Idx)
    (HN : ∀ B Γ Δ, Form.neg B = A → CFProof Atom Idx Γ (seqInsert B Δ) →
      CFProof Atom Idx Γ (seqInsert A Δ) → CFProof Atom Idx Γ Δ)
    (HC : ∀ (i : ι) (f : Idx i → Form Atom Idx) k Γ Δ, Form.conj i f = A →
      CFProof Atom Idx (seqInsert (f k) Γ) Δ →
      CFProof Atom Idx Γ (seqInsert A Δ) → CFProof Atom Idx Γ Δ)
    (HD : ∀ (i : ι) (f : Idx i → Form Atom Idx) Γ Δ, Form.disj i f = A →
      (∀ k, CFProof Atom Idx (seqInsert (f k) Γ) Δ) →
      CFProof Atom Idx Γ (seqInsert A Δ) → CFProof Atom Idx Γ Δ)
    {Γ' Δ : Form Atom Idx → Prop} (h : CFProof Atom Idx Γ' Δ) :
    ∀ Γ, (∀ x, Γ' x → seqInsert A Γ x) → CFProof Atom Idx Γ (seqInsert A Δ) →
      CFProof Atom Idx Γ Δ := by
  induction h with
  | ax p h1 h2 =>
    intro Γ hg h1'
    rcases hg _ h1 with e | e
    · subst e
      exact wk h1' idI (fun x hx => by
        rcases hx with hx | hx
        · rw [hx]; exact h2
        · exact hx)
    · exact .ax p e h2
  | negL B h1 _ ih =>
    intro Γ hg h1'
    have := ih Γ hg (wk h1' idI (subI _ _))
    rcases hg _ h1 with e | e
    · exact HN B Γ _ e this h1'
    · exact .negL B e this
  | negR B h1 _ ih =>
    intro Γ hg h1'
    exact .negR B h1 (ih _ (condR _ _ hg) (wk h1' (orI _) idI))
  | conjL i f k h1 _ ih =>
    intro Γ hg h1'
    have := ih _ (condR _ _ hg) (wk h1' (orI _) idI)
    rcases hg _ h1 with e | e
    · exact HC i f k Γ _ e this h1'
    · exact .conjL i f k e this
  | conjR i f h1 _ ih =>
    intro Γ hg h1'
    exact .conjR i f h1 (fun k => ih k Γ hg (wk h1' idI (subI _ _)))
  | disjL i f h1 _ ih =>
    intro Γ hg h1'
    have := fun k => ih k _ (condR _ _ hg) (wk h1' (orI _) idI)
    rcases hg _ h1 with e | e
    · exact HD i f Γ _ e this h1'
    · exact .disjL i f e this
  | disjR i f k h1 _ ih =>
    intro Γ hg h1'
    exact .disjR i f k h1 (ih Γ hg (wk h1' idI (subI _ _)))

theorem cutAll (A : Form Atom Idx) : ∀ Γ Δ, CFProof Atom Idx Γ (seqInsert A Δ) →
    CFProof Atom Idx (seqInsert A Γ) Δ → CFProof Atom Idx Γ Δ := by
  induction A with
  | atom p =>
    intro Γ Δ h1 h2
    exact leftInd _ (fun _ _ _ e _ _ => by cases e) (fun _ _ _ _ e _ _ => by cases e)
      (fun _ _ _ _ _ e _ _ => by cases e) h1 Δ idI h2
  | neg B ih =>
    intro Γ Δ h1 h2
    refine rightInd _ ?_ (fun _ _ _ _ _ e _ _ => by cases e)
      (fun _ _ _ _ e _ _ => by cases e) h2 Γ idI h1
    intro B' Γ0 Δ0 e hB hA
    cases e
    exact ih Γ0 Δ0 hB (invNegR _ hA Γ0 Δ0 idI idI)
  | conj i f ih =>
    intro Γ Δ h1 h2
    refine rightInd _ (fun _ _ _ e _ _ => by cases e) ?_
      (fun _ _ _ _ e _ _ => by cases e) h2 Γ idI h1
    intro i' f' k Γ0 Δ0 e hk hA
    cases e
    exact ih k Γ0 Δ0 (invConjR _ _ k hA Γ0 Δ0 idI idI) hk
  | disj i f ih =>
    intro Γ Δ h1 h2
    refine leftInd _ (fun _ _ _ e _ _ => by cases e) (fun _ _ _ _ e _ _ => by cases e) ?_
      h1 Δ idI h2
    intro i' f' k Γ0 Δ0 e hk hA
    cases e
    exact ih k Γ0 Δ0 hk (invDisjL _ _ k hA Γ0 Δ0 idI idI)

theorem unionIns {S T : Form Atom Idx → Prop} (a : Form Atom Idx) :
    ∀ x, seqUnion S (seqInsert a T) x → seqInsert a (seqUnion S T) x := by
  intro x hx
  rcases hx with hx | hx | hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inl hx
  · exact Or.inr (Or.inr hx)

theorem unionIns2 {S T : Form Atom Idx → Prop} (a b : Form Atom Idx) :
    ∀ x, seqUnion S (seqInsert a T) x → seqInsert a (seqInsert b (seqUnion S T)) x := by
  intro x hx
  rcases unionIns a x hx with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem condU {J : Type} (A : J → Form Atom Idx) {S T : Form Atom Idx → Prop} (Y : Form Atom Idx)
    (h : ∀ x, S x → seqRange A x ∨ T x) :
    ∀ x, seqInsert Y S x → seqRange A x ∨ seqInsert Y T x := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inr (Or.inl hx)
  · rcases h x hx with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

theorem absorb {J : Type} (A : J → Form Atom Idx) {Γ Δ Γ' Θ Λ : Form Atom Idx → Prop}
    (hl : ∀ α, CFProof Atom Idx Γ (seqInsert (A α) Δ))
    (hg : ∀ x, Γ' x → seqRange A x ∨ Θ x) {X : Form Atom Idx} (hX : Γ' X)
    (h : CFProof Atom Idx (seqInsert X (seqUnion Γ Θ)) (seqUnion Δ Λ)) :
    CFProof Atom Idx (seqUnion Γ Θ) (seqUnion Δ Λ) := by
  rcases hg X hX with ⟨α, rfl⟩ | hθ
  · refine cutAll (A α) _ _ (wk (hl α) (fun x hx => Or.inl hx) ?_) h
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  · exact wk h (fun x hx => by
      rcases hx with hx | hx
      · rw [hx]; exact Or.inr hθ
      · exact hx) idI

theorem simCF {J : Type} (A : J → Form Atom Idx) {Γ Δ : Form Atom Idx → Prop}
    (hl : ∀ α, CFProof Atom Idx Γ (seqInsert (A α) Δ)) {Γ' Λ : Form Atom Idx → Prop}
    (h : CFProof Atom Idx Γ' Λ) :
    ∀ Θ, (∀ x, Γ' x → seqRange A x ∨ Θ x) → CFProof Atom Idx (seqUnion Γ Θ) (seqUnion Δ Λ) := by
  induction h with
  | ax p h1 h2 =>
    intro Θ hg
    exact absorb A hl hg h1 (.ax p (Or.inl rfl) (Or.inr h2))
  | negL B h1 _ ih =>
    intro Θ hg
    exact absorb A hl hg h1 (.negL B (Or.inl rfl) (wk (ih Θ hg) (orI _) (unionIns _)))
  | negR B h1 _ ih =>
    intro Θ hg
    exact .negR B (Or.inr h1) (wk (ih _ (condU A _ hg)) (unionIns _) idI)
  | conjL i f k h1 _ ih =>
    intro Θ hg
    exact absorb A hl hg h1 (.conjL i f k (Or.inl rfl)
      (wk (ih _ (condU A _ hg)) (unionIns2 _ _) idI))
  | conjR i f h1 _ ih =>
    intro Θ hg
    exact .conjR i f (Or.inr h1) (fun k => wk (ih k Θ hg) idI (unionIns _))
  | disjL i f h1 _ ih =>
    intro Θ hg
    exact absorb A hl hg h1 (.disjL i f (Or.inl rfl)
      (fun k => wk (ih k _ (condU A _ hg)) (unionIns2 _ _) idI))
  | disjR i f k h1 _ ih =>
    intro Θ hg
    exact .disjR i f k (Or.inr h1) (wk (ih Θ hg) idI (unionIns _))

theorem toCF {Γ Δ : Form Atom Idx → Prop} (h : Proof Atom Idx Γ Δ) : CFProof Atom Idx Γ Δ := by
  induction h with
  | ax p h1 h2 => exact .ax p h1 h2
  | negL A h1 _ ih => exact .negL A h1 ih
  | negR A h1 _ ih => exact .negR A h1 ih
  | conjL i f k h1 _ ih => exact .conjL i f k h1 ih
  | conjR i f h1 _ ih => exact .conjR i f h1 ih
  | disjL i f h1 _ ih => exact .disjL i f h1 ih
  | disjR i f k h1 _ ih => exact .disjR i f k h1 ih
  | simCut A _ _ ihl ihr => exact simCF A ihl ihr _ idI

theorem ofCF {Γ Δ : Form Atom Idx → Prop} (h : CFProof Atom Idx Γ Δ) : Proof Atom Idx Γ Δ := by
  induction h with
  | ax p h1 h2 => exact .ax p h1 h2
  | negL A h1 _ ih => exact .negL A h1 ih
  | negR A h1 _ ih => exact .negR A h1 ih
  | conjL i f k h1 _ ih => exact .conjL i f k h1 ih
  | conjR i f h1 _ ih => exact .conjR i f h1 ih
  | disjL i f h1 _ ih => exact .disjL i f h1 ih
  | disjR i f k h1 _ ih => exact .disjR i f k h1 ih

theorem idt (A : Form Atom Idx) : ∀ Γ Δ : Form Atom Idx → Prop, Γ A → Δ A → CFProof Atom Idx Γ Δ := by
  induction A with
  | atom p => intro Γ Δ h1 h2; exact .ax p h1 h2
  | neg B ih =>
    intro Γ Δ h1 h2
    exact .negL B h1 (.negR B (Or.inr h2) (ih _ _ (Or.inl rfl) (Or.inl rfl)))
  | conj i f ih =>
    intro Γ Δ h1 h2
    exact .conjR i f h2 (fun k => .conjL i f k h1 (ih k _ _ (Or.inl rfl) (Or.inl rfl)))
  | disj i f ih =>
    intro Γ Δ h1 h2
    exact .disjL i f h1 (fun k => .disjR i f k h2 (ih k _ _ (Or.inl rfl) (Or.inl rfl)))

theorem toIn (P : Form Atom Idx → Prop) (hn : ∀ B, P (Form.neg B) → P B)
    (hc : ∀ (i : ι) (f : Idx i → Form Atom Idx) k, P (Form.conj i f) → P (f k))
    (hd : ∀ (i : ι) (f : Idx i → Form Atom Idx) k, P (Form.disj i f) → P (f k))
    {Γ Δ : Form Atom Idx → Prop} (h : CFProof Atom Idx Γ Δ) :
    (∀ x, Γ x → P x) → (∀ x, Δ x → P x) → CFProofIn Atom Idx P Γ Δ := by
  have ins : ∀ (S : Form Atom Idx → Prop) a, (∀ x, S x → P x) → P a →
      ∀ x, seqInsert a S x → P x := by
    intro S a hS ha x hx
    rcases hx with hx | hx
    · rw [hx]; exact ha
    · exact hS x hx
  induction h with
  | ax p h1 h2 => intro hg hdd; exact .ax p (hg _ h1) h1 h2
  | negL A h1 _ ih =>
    intro hg hdd
    have := hn A (hg _ h1)
    exact .negL A (hg _ h1) this h1 (ih hg (ins _ _ hdd this))
  | negR A h1 _ ih =>
    intro hg hdd
    have := hn A (hdd _ h1)
    exact .negR A (hdd _ h1) this h1 (ih (ins _ _ hg this) hdd)
  | conjL i f k h1 _ ih =>
    intro hg hdd
    have := hc i f k (hg _ h1)
    exact .conjL i f k (hg _ h1) this h1 (ih (ins _ _ hg this) hdd)
  | conjR i f h1 _ ih =>
    intro hg hdd
    have := fun k => hc i f k (hdd _ h1)
    exact .conjR i f (hdd _ h1) this h1 (fun k => ih k hg (ins _ _ hdd (this k)))
  | disjL i f h1 _ ih =>
    intro hg hdd
    have := fun k => hd i f k (hg _ h1)
    exact .disjL i f (hg _ h1) this h1 (fun k => ih k (ins _ _ hg (this k)) hdd)
  | disjR i f k h1 _ ih =>
    intro hg hdd
    have := hd i f k (hdd _ h1)
    exact .disjR i f k (hdd _ h1) this h1 (ih hg (ins _ _ hdd this))

theorem sfTrans {C A : Form Atom Idx} (h2 : Subform C A) :
    ∀ {B : Form Atom Idx}, Subform B C → Subform B A := by
  induction h2 with
  | refl => intro B h; exact h
  | neg _ ih => intro B h; exact .neg (ih h)
  | conj k _ ih => intro B h; exact .conj k (ih h)
  | disj k _ ih => intro B h; exact .disj k (ih h)

theorem noEmpty {Γ Δ : Form Atom Idx → Prop} (h : CFProof Atom Idx Γ Δ) (hg : ∀ x, ¬ Γ x)
    (hd : ∀ x, ¬ Δ x) : False := by
  cases h with
  | ax p h1 h2 => exact hg _ h1
  | negL A h1 _ => exact hg _ h1
  | negR A h1 _ => exact hd _ h1
  | conjL i f k h1 _ => exact hg _ h1
  | conjR i f h1 _ => exact hd _ h1
  | disjL i f h1 _ => exact hg _ h1
  | disjR i f k h1 _ => exact hd _ h1

theorem allParts (Atom ι : Type) (Idx : ι → Type) :
      (∀ (Γ Δ : Form Atom Idx → Prop), Proof Atom Idx Γ Δ ↔ CFProof Atom Idx Γ Δ) ∧
      (∀ (Γ Δ Θ Λ : Form Atom Idx → Prop) (J : Type) (A : J → Form Atom Idx),
        (∀ α : J, CFProof Atom Idx Γ (seqInsert (A α) Δ)) →
        CFProof Atom Idx (seqUnion (seqRange A) Θ) Λ →
        CFProof Atom Idx (seqUnion Γ Θ) (seqUnion Δ Λ)) ∧
      (∀ (Γ Δ : Form Atom Idx → Prop) (A : Form Atom Idx),
        Γ A → Δ A → CFProof Atom Idx Γ Δ) ∧
      (∀ (Γ Δ : Form Atom Idx → Prop),
        Proof Atom Idx Γ Δ →
        CFProofIn Atom Idx (fun B => ∃ A, seqUnion Γ Δ A ∧ Subform B A) Γ Δ) ∧
      ¬ Proof Atom Idx (fun _ => False) (fun _ => False) := by
  refine ⟨fun Γ Δ => ⟨toCF, ofCF⟩, fun Γ Δ Θ Λ J A hl hr => simCF A hl hr Θ idI,
    fun Γ Δ A h1 h2 => idt A Γ Δ h1 h2, fun Γ Δ h => ?_,
    fun h => noEmpty (toCF h) (fun _ h => h) (fun _ h => h)⟩
  refine toIn _ ?_ ?_ ?_ (toCF h) (fun x hx => ⟨x, Or.inl hx, .refl x⟩)
    (fun x hx => ⟨x, Or.inr hx, .refl x⟩)
  · rintro B ⟨A, hA, hs⟩
    exact ⟨A, hA, sfTrans hs (.neg (.refl B))⟩
  · rintro i f k ⟨A, hA, hs⟩
    exact ⟨A, hA, sfTrans hs (.conj k (.refl _))⟩
  · rintro i f k ⟨A, hA, hs⟩
    exact ⟨A, hA, sfTrans hs (.disj k (.refl _))⟩

end OMA.X152

theorem OMA.solution : type_of% @OMA.S_mo_152703.main := fun Atom ι Idx =>
  OMA.X152.allParts Atom ι Idx
