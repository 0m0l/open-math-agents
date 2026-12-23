import OMAStatements.S_mo_490891

namespace OMA.Lindenbaum490891

open OMA.S_mo_490891

private lemma eval_subst {H : Type} [HeytingAlgebra H] (v : ℕ → H) (σ : ℕ → Formula)
    (a : Formula) :
    eval v (subst σ a) = eval (fun n => eval v (σ n)) a := by
  induction a <;> simp_all only [subst, eval]

private lemma apply_imp {H : Type} [HeytingAlgebra H] {x a b : H}
    (f : x ≤ a ⇨ b) (g : x ≤ a) : x ≤ b :=
  (le_inf le_rfl g).trans (le_himp_iff.mp f)

private lemma soundness {Λ : Set Formula} {a : Formula} (h : Provable Λ a) :
    ∀ (H : Type) [HeytingAlgebra H], (∀ ψ ∈ Λ, ValidIn H ψ) → ValidIn H a := by
  intro H _ hΛ v
  induction h with
  | ax_extra hψ σ =>
    rw [eval_subst]
    exact hΛ _ hψ _
  | ax_top => rfl
  | ax_k a b =>
    simp only [eval, himp_eq_top_iff, le_himp_iff, inf_le_left]
  | ax_s a b c =>
    simp only [eval, himp_eq_top_iff, le_himp_iff]
    exact apply_imp (apply_imp (inf_le_left.trans inf_le_left) inf_le_right)
      (apply_imp (inf_le_left.trans inf_le_right) inf_le_right)
  | ax_and_left a b => exact himp_eq_top_iff.mpr inf_le_left
  | ax_and_right a b => exact himp_eq_top_iff.mpr inf_le_right
  | ax_and_intro a b => exact himp_eq_top_iff.mpr (le_himp_iff.mpr le_rfl)
  | ax_or_left a b => exact himp_eq_top_iff.mpr le_sup_left
  | ax_or_right a b => exact himp_eq_top_iff.mpr le_sup_right
  | ax_or_elim a b c =>
    simp only [eval, himp_eq_top_iff, le_himp_iff]
    rw [inf_sup_left]
    exact sup_le (apply_imp (inf_le_left.trans inf_le_left) inf_le_right)
      (apply_imp (inf_le_left.trans inf_le_right) inf_le_right)
  | ax_bot a => exact himp_eq_top_iff.mpr bot_le
  | mp _ _ ih₁ ih₂ =>
    rw [eval, ih₂, top_himp] at ih₁
    exact ih₁

variable {Λ : Set Formula} {a b c d : Formula}

private lemma ident (Λ : Set Formula) (a : Formula) : Provable Λ (.imp a a) :=
  .mp (.mp (.ax_s a (.imp a a) a) (.ax_k a (.imp a a))) (.ax_k a a)

private lemma weaken (h : Provable Λ b) : Provable Λ (.imp a b) :=
  .mp (.ax_k b a) h

private lemma compose (f : Provable Λ (.imp a b)) (g : Provable Λ (.imp b c)) :
    Provable Λ (.imp a c) :=
  .mp (.mp (.ax_s a b c) (weaken g)) f

private lemma pair (f : Provable Λ (.imp a b)) (g : Provable Λ (.imp a c)) :
    Provable Λ (.imp a (.and b c)) :=
  .mp (.mp (.ax_s a c (.and b c)) (compose f (.ax_and_intro b c))) g

private lemma split_or (f : Provable Λ (.imp a c)) (g : Provable Λ (.imp b c)) :
    Provable Λ (.imp (.or a b) c) :=
  .mp (.mp (.ax_or_elim a b c) f) g

private lemma curry_iff :
    Provable Λ (.imp a (.imp b c)) ↔ Provable Λ (.imp (.and a b) c) := by
  constructor
  · intro h
    exact .mp (.mp (.ax_s (.and a b) b c) (compose (.ax_and_left a b) h)) (.ax_and_right a b)
  · intro h
    exact compose (.ax_and_intro a b) (.mp (.ax_s b (.and a b) c) (weaken h))

private lemma map_imp (f : Provable Λ (.imp c a)) (g : Provable Λ (.imp b d)) :
    Provable Λ (.imp (.imp a b) (.imp c d)) :=
  curry_iff.mpr (compose (pair (.ax_and_left _ _) (compose (.ax_and_right _ _) f))
    (compose (curry_iff.mp (ident Λ (.imp a b))) g))

private def rel (Λ : Set Formula) : Setoid Formula where
  r a b := Provable Λ (.imp a b) ∧ Provable Λ (.imp b a)
  iseqv :=
    { refl := fun a => ⟨ident Λ a, ident Λ a⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun f g => ⟨compose f.1 g.1, compose g.2 f.2⟩ }

private abbrev Model (Λ : Set Formula) := Quotient (rel Λ)

private def cls (Λ : Set Formula) (a : Formula) : Model Λ := Quotient.mk (rel Λ) a

private instance lattice (Λ : Set Formula) : Lattice (Model Λ) where
  le := Quotient.lift₂ (fun a b => Provable Λ (.imp a b))
    (fun _ _ _ _ f g => propext
      ⟨fun h => compose f.2 (compose h g.1), fun h => compose f.1 (compose h g.2)⟩)
  inf := Quotient.lift₂ (fun a b => cls Λ (.and a b))
    (fun _ _ _ _ f g => Quotient.sound
      ⟨pair (compose (.ax_and_left _ _) f.1) (compose (.ax_and_right _ _) g.1),
       pair (compose (.ax_and_left _ _) f.2) (compose (.ax_and_right _ _) g.2)⟩)
  sup := Quotient.lift₂ (fun a b => cls Λ (.or a b))
    (fun _ _ _ _ f g => Quotient.sound
      ⟨split_or (compose f.1 (.ax_or_left _ _)) (compose g.1 (.ax_or_right _ _)),
       split_or (compose f.2 (.ax_or_left _ _)) (compose g.2 (.ax_or_right _ _))⟩)
  le_refl x := Quotient.inductionOn x (fun a => ident Λ a)
  le_trans x y z := Quotient.inductionOn₃ x y z (fun _ _ _ f g => compose f g)
  le_antisymm x y := Quotient.inductionOn₂ x y (fun _ _ f g => Quotient.sound ⟨f, g⟩)
  inf_le_left x y := Quotient.inductionOn₂ x y (fun a b => Provable.ax_and_left a b)
  inf_le_right x y := Quotient.inductionOn₂ x y (fun a b => Provable.ax_and_right a b)
  le_inf x y z := Quotient.inductionOn₃ x y z (fun _ _ _ f g => pair f g)
  le_sup_left x y := Quotient.inductionOn₂ x y (fun a b => Provable.ax_or_left a b)
  le_sup_right x y := Quotient.inductionOn₂ x y (fun a b => Provable.ax_or_right a b)
  sup_le x y z := Quotient.inductionOn₃ x y z (fun _ _ _ f g => split_or f g)

private instance bounds (Λ : Set Formula) : BoundedOrder (Model Λ) where
  top := cls Λ .top
  bot := cls Λ .bot
  le_top x := Quotient.inductionOn x (fun _ => weaken Provable.ax_top)
  bot_le x := Quotient.inductionOn x (fun a => Provable.ax_bot a)

private def arrow : Model Λ → Model Λ → Model Λ :=
  Quotient.lift₂ (fun a b => cls Λ (.imp a b))
    (fun _ _ _ _ f g => Quotient.sound ⟨map_imp f.2 g.1, map_imp f.1 g.2⟩)

private lemma adj (x y z : Model Λ) : x ≤ arrow y z ↔ x ⊓ y ≤ z :=
  Quotient.inductionOn₃ x y z (fun _ _ _ => curry_iff)

private instance distrib (Λ : Set Formula) : DistribLattice (Model Λ) where
  le_sup_inf x y z := by
    rw [← adj]
    refine sup_le (by rw [adj]; exact inf_le_left.trans le_sup_left) ?_
    rw [adj, inf_comm, ← adj]
    refine sup_le (by rw [adj]; exact inf_le_left.trans le_sup_left) ?_
    rw [adj, inf_comm]
    exact le_sup_right

private instance algebra (Λ : Set Formula) : HeytingAlgebra (Model Λ) :=
  HeytingAlgebra.ofHImp arrow adj

private lemma cls_top (a : Formula) : cls Λ a = ⊤ ↔ Provable Λ a := by
  rw [← top_le_iff]
  change Provable Λ (.imp .top a) ↔ Provable Λ a
  exact ⟨fun h => .mp h .ax_top, fun h => weaken h⟩

private def vars (Λ : Set Formula) (n : ℕ) : Model Λ := cls Λ (.var n)

private lemma canonical (Λ : Set Formula) (a : Formula) :
    eval (vars Λ) a = cls Λ a := by
  induction a <;> simp_all only [eval] <;> rfl

private lemma schemas (Λ : Set Formula) : ∀ a ∈ Λ, ValidIn (Model Λ) a := by
  intro a ha v
  let σ : ℕ → Formula := fun n => (v n).out
  have hv : (fun n => eval (vars Λ) (σ n)) = v := by
    funext n
    rw [canonical]
    exact Quotient.out_eq (v n)
  have h := (cls_top (Λ := Λ) (subst σ a)).mpr (.ax_extra ha σ)
  rw [← canonical, eval_subst, hv] at h
  exact h

end OMA.Lindenbaum490891

open OMA.Lindenbaum490891 in
theorem OMA.solution : type_of% @OMA.S_mo_490891.main := by
  intro Λ a
  refine ⟨soundness, fun h => ?_⟩
  have ha := h (Model Λ) (schemas Λ) (vars Λ)
  rw [canonical, cls_top] at ha
  exact ha
