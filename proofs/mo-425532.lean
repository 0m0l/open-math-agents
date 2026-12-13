import OMAStatements.S_mo_425532

namespace OMA.S_mo_425532

universe u v w

private theorem term_respects {L : Vocabulary.{v}} {M : Type u}
    {A : Model L M} {E : Setoid M} (hE : Congruence A E)
    {k : ℕ} (a b : Fin k → M) (h : ∀ i, E.r (a i) (b i)) (t : Term L k) :
    E.r (t.eval A a) (t.eval A b) := by
  induction t with
  | var i => exact h i
  | app f _ ih => exact hE.func f _ _ ih

private theorem cons_respects {M : Type u} {E : Setoid M} {k : ℕ}
    {a b : Fin k → M} (h : ∀ i, E.r (a i) (b i)) (x : M) (i : Fin (k + 1)) :
    E.r ((Fin.cons x a : Fin (k + 1) → M) i)
      ((Fin.cons x b : Fin (k + 1) → M) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using h j

-- Each definable set in an equicardinality formula stays literally the same when
-- the parameters change to congruent ones inside the original structure.
private theorem hartig_respects {L : Vocabulary.{v}} {M : Type u} {A : Model L M}
    {E : Setoid M} (hE : Congruence A E) : EqualityLike hartigLogic A E := by
  intro k φ
  change ∀ (a b : Fin k → M), (∀ i, E.r (a i) (b i)) → (φ.sat A a ↔ φ.sat A b)
  induction φ with
  | rel R t =>
    intro a b h
    exact hE.rel R _ _ fun i => term_respects hE a b h (t i)
  | bot => intros; rfl
  | imp φ ψ ihφ ihψ =>
    intro a b h
    exact imp_congr (ihφ a b h) (ihψ a b h)
  | all φ ih =>
    intro a b h
    exact forall_congr' fun x => ih _ _ (cons_respects h x)
  | equicard φ ψ ihφ ihψ =>
    intro a b h
    change Nonempty ({x // φ.sat A (Fin.cons x a)} ≃ {x // ψ.sat A (Fin.cons x a)}) ↔
      Nonempty ({x // φ.sat A (Fin.cons x b)} ≃ {x // ψ.sat A (Fin.cons x b)})
    have hφ : (fun x => φ.sat A (Fin.cons x a)) = fun x => φ.sat A (Fin.cons x b) :=
      funext fun x => propext (ihφ _ _ (cons_respects h x))
    have hψ : (fun x => ψ.sat A (Fin.cons x a)) = fun x => ψ.sat A (Fin.cons x b) :=
      funext fun x => propext (ihψ _ _ (cons_respects h x))
    rw [hφ, hψ]

private def Witness := (Bool × Fin 2) ⊕ (Bool × Fin 3)

private def color {α β : Type} : α ⊕ β → Prop
  | .inl _ => True
  | .inr _ => False

private def key : Witness → Bool × Bool
  | .inl a => (true, a.1)
  | .inr b => (false, b.1)

private theorem color_key (a : Witness) : color a ↔ (key a).1 = true := by
  cases a <;> simp [color, key]

private def witnessSetoid : Setoid Witness := Setoid.ker key

private def unary : Vocabulary.{0} where
  func _ := Empty
  rel n := PLift (n = 1)

private def colored : Model unary Witness where
  nonempty := ⟨Sum.inl (false, 0)⟩
  func f _ := nomatch f
  rel R a := color (a (Fin.cast R.down.symm 0))

private theorem colored_congruence : Congruence colored witnessSetoid where
  func f := nomatch f
  rel R a b h := by
    let i : Fin _ := Fin.cast R.down.symm 0
    change color (a i) ↔ color (b i)
    have hi : key (a i) = key (b i) := h i
    rw [color_key (a i), color_key (b i), hi]

private def unaryColor : HartigFormula unary.withBinary 1 :=
  .rel (.inl ⟨rfl⟩) (fun _ : Fin 1 => .var 0)

private def colorBalance : HartigFormula unary.withBinary 0 :=
  .equicard unaryColor (.imp unaryColor .bot)

private def leftColor (α β : Type) : {a : α ⊕ β // color a} ≃ α where
  toFun
    | ⟨.inl a, _⟩ => a
    | ⟨.inr _, h⟩ => False.elim h
  invFun a := ⟨.inl a, trivial⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, h⟩ => False.elim h
  right_inv _ := rfl

private def rightColor (α β : Type) : {a : α ⊕ β // ¬ color a} ≃ β where
  toFun
    | ⟨.inl _, h⟩ => False.elim (h trivial)
    | ⟨.inr b, _⟩ => b
  invFun b := ⟨.inr b, id⟩
  left_inv
    | ⟨.inl _, h⟩ => False.elim (h trivial)
    | ⟨.inr _, _⟩ => rfl
  right_inv _ := rfl

private theorem original_unbalanced :
    ¬ colorBalance.sat (colored.expand witnessSetoid.r) Fin.elim0 := by
  change ¬ Nonempty ({x : Witness // color x} ≃ {x : Witness // ¬ color x})
  rintro ⟨e⟩
  have h := Fintype.card_congr
    ((leftColor (Bool × Fin 2) (Bool × Fin 3)).symm.trans
      (e.trans (rightColor (Bool × Fin 2) (Bool × Fin 3))))
  norm_num at h

private def quotientKey : Quotient witnessSetoid → Bool × Bool :=
  Quotient.lift key (fun _ _ h => h)

private noncomputable def quotientKeyEquiv : Quotient witnessSetoid ≃ Bool × Bool :=
  Equiv.ofBijective quotientKey (by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y h
      exact Quotient.sound h
    · rintro ⟨c, b⟩
      cases c
      · exact ⟨Quotient.mk witnessSetoid (.inr (b, 0)), rfl⟩
      · exact ⟨Quotient.mk witnessSetoid (.inl (b, 0)), rfl⟩)

private def subtypeEquiv {α β : Type u} {P : α → Prop} {Q : β → Prop}
    (e : α ≃ β) (h : ∀ a, P a ↔ Q (e a)) : {a // P a} ≃ {b // Q b} where
  toFun a := ⟨e a, (h a).mp a.property⟩
  invFun b := ⟨e.symm b, (h (e.symm b)).mpr (by simpa using b.property)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a)
  right_inv b := Subtype.ext (e.apply_symm_apply b)

private theorem equicard_congr {M N : Type u}
    {P Q : M → Prop} {P' Q' : N → Prop}
    (e : {x // P x} ≃ {x // P' x}) (f : {x // Q x} ≃ {x // Q' x}) :
    Nonempty ({x // P x} ≃ {x // Q x}) ↔ Nonempty ({x // P' x} ≃ {x // Q' x}) :=
  ⟨fun ⟨g⟩ => ⟨e.symm.trans (g.trans f)⟩, fun ⟨g⟩ => ⟨e.trans (g.trans f.symm)⟩⟩

private theorem cons_comp {M N : Type u} {k : ℕ} (f : M → N) (x : M)
    (a : Fin k → M) : f ∘ Fin.cons x a = Fin.cons (f x) (f ∘ a) := by
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

private theorem term_iso {L : Vocabulary.{v}} {M N : Type u}
    {A : Model L M} {B : Model L N} {e : M ≃ N} (h : ModelIso A B e)
    {k : ℕ} (t : Term L k) (a : Fin k → M) :
    e (t.eval A a) = t.eval B (e ∘ a) := by
  induction t with
  | var i => rfl
  | app f t ih =>
    simp only [Term.eval, h.func]
    exact congrArg (B.func f) (funext ih)

private theorem hartig_iso {L : Vocabulary.{v}} {M N : Type u}
    {A : Model L M} {B : Model L N} (e : M ≃ N) (h : ModelIso A B e)
    {k : ℕ} (φ : HartigFormula L k) (a : Fin k → M) :
    φ.sat A a ↔ φ.sat B (e ∘ a) := by
  induction φ with
  | rel R t =>
    change A.rel R (fun i => (t i).eval A a) ↔ B.rel R (fun i => (t i).eval B (e ∘ a))
    rw [← show (e ∘ fun i => (t i).eval A a) = (fun i => (t i).eval B (e ∘ a)) from
      funext (fun i => term_iso h (t i) a)]
    exact h.rel R _
  | bot => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ a) (ihψ a)
  | all φ ih =>
    change (∀ x, φ.sat A (Fin.cons x a)) ↔ ∀ y, φ.sat B (Fin.cons y (e ∘ a))
    have hx x : φ.sat A (Fin.cons x a) ↔ φ.sat B (Fin.cons (e x) (e ∘ a)) := by
      rw [← cons_comp]
      exact ih _
    exact ⟨fun h y => by simpa using (hx (e.symm y)).mp (h (e.symm y)),
      fun h x => (hx x).mpr (h (e x))⟩
  | equicard φ ψ ihφ ihψ =>
    exact equicard_congr
      (subtypeEquiv e (fun x => by simpa only [cons_comp] using ihφ (Fin.cons x a)))
      (subtypeEquiv e (fun x => by simpa only [cons_comp] using ihψ (Fin.cons x a)))

private def renameTerm {L K : Vocabulary.{v}} (ι : L.Map K) {k : ℕ} :
    Term L k → Term K k
  | .var i => .var i
  | .app f t => .app (ι.func f) (fun i => renameTerm ι (t i))

private def renameFormula {L K : Vocabulary.{v}} (ι : L.Map K) :
    {k : ℕ} → HartigFormula L k → HartigFormula K k
  | _, .rel R t => .rel (ι.rel R) (fun i => renameTerm ι (t i))
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (renameFormula ι φ) (renameFormula ι ψ)
  | _, .all φ => .all (renameFormula ι φ)
  | _, .equicard φ ψ => .equicard (renameFormula ι φ) (renameFormula ι ψ)

private theorem renameTerm_eval {L K : Vocabulary.{v}} (ι : L.Map K) {M : Type u}
    (B : Model K M) {k : ℕ} (t : Term L k) (a : Fin k → M) :
    t.eval (B.reduct ι) a = (renameTerm ι t).eval B a := by
  induction t with
  | var i => rfl
  | app f t ih =>
    simp only [Term.eval, renameTerm, Model.reduct]
    exact congrArg (B.func (ι.func f)) (funext ih)

private theorem renameFormula_sat {L K : Vocabulary.{v}} (ι : L.Map K) {M : Type u}
    (B : Model K M) {k : ℕ} (φ : HartigFormula L k) (a : Fin k → M) :
    φ.sat (B.reduct ι) a ↔ (renameFormula ι φ).sat B a := by
  induction φ with
  | rel R t =>
    change B.rel (ι.rel R) (fun i => (t i).eval (B.reduct ι) a) ↔
      B.rel (ι.rel R) (fun i => (renameTerm ι (t i)).eval B a)
    simp only [renameTerm_eval]
  | bot => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ a) (ihψ a)
  | all φ ih => exact forall_congr' (fun x => ih (Fin.cons x a))
  | equicard φ ψ ihφ ihψ =>
    exact equicard_congr
      (subtypeEquiv (Equiv.refl M) (fun x => ihφ (Fin.cons x a)))
      (subtypeEquiv (Equiv.refl M) (fun x => ihψ (Fin.cons x a)))

private def liftSlots {k m : ℕ} (ρ : Fin k → Fin m) : Fin (k + 1) → Fin (m + 1) :=
  Fin.cons 0 (Fin.succ ∘ ρ)

private theorem slot_cons {M : Type u} {k m : ℕ} (ρ : Fin k → Fin m)
    (x : M) (a : Fin m → M) : Fin.cons x a ∘ liftSlots ρ = Fin.cons x (a ∘ ρ) := by
  funext i
  exact Fin.cases (by simp [liftSlots]) (fun j => by simp [liftSlots]) i

private def abstractTerm {L : Vocabulary.{v}} {k : ℕ} (t : Term L.withConstant k)
    {m : ℕ} (ρ : Fin k → Fin m) (j : Fin m) : Term L m :=
  match t with
  | .var i => .var (ρ i)
  | .app (.inl f) ts => .app f (fun i => abstractTerm (ts i) ρ j)
  | .app (.inr _) _ => .var j

private def abstractConstant {L : Vocabulary.{v}} {k : ℕ}
    (φ : HartigFormula L.withConstant k) {m : ℕ} (ρ : Fin k → Fin m) (j : Fin m) :
    HartigFormula L m :=
  match φ with
  | .rel R t => .rel R (fun i => abstractTerm (t i) ρ j)
  | .bot => .bot
  | .imp φ ψ => .imp (abstractConstant φ ρ j) (abstractConstant ψ ρ j)
  | .all φ => .all (abstractConstant φ (liftSlots ρ) j.succ)
  | .equicard φ ψ =>
    .equicard (abstractConstant φ (liftSlots ρ) j.succ)
      (abstractConstant ψ (liftSlots ρ) j.succ)

private theorem abstractTerm_eval {L : Vocabulary.{v}} {M : Type u} (A : Model L M)
    {k : ℕ} (t : Term L.withConstant k) {m : ℕ} (ρ : Fin k → Fin m) (j : Fin m)
    (a : Fin m → M) : (abstractTerm t ρ j).eval A a = t.eval (A.name (a j)) (a ∘ ρ) := by
  induction t with
  | var i => rfl
  | app f t ih =>
    cases f with
    | inl f =>
      simp only [abstractTerm, Term.eval, Model.name]
      exact congrArg (A.func f) (funext ih)
    | inr f => rfl

private theorem abstractConstant_sat {L : Vocabulary.{v}} {M : Type u} (A : Model L M)
    {k : ℕ} (φ : HartigFormula L.withConstant k) {m : ℕ} (ρ : Fin k → Fin m)
    (j : Fin m) (a : Fin m → M) :
    (abstractConstant φ ρ j).sat A a ↔ φ.sat (A.name (a j)) (a ∘ ρ) := by
  induction φ generalizing m with
  | rel R t =>
    change A.rel R (fun i => (abstractTerm (t i) ρ j).eval A a) ↔
      A.rel R (fun i => (t i).eval (A.name (a j)) (a ∘ ρ))
    simp only [abstractTerm_eval]
  | bot => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ ρ j a) (ihψ ρ j a)
  | all φ ih =>
    refine forall_congr' (fun x => ?_)
    simpa only [slot_cons, Fin.cons_succ] using ih (liftSlots ρ) j.succ (Fin.cons x a)
  | equicard φ ψ ihφ ihψ =>
    apply equicard_congr
    · refine subtypeEquiv (Equiv.refl M) (fun x => ?_)
      simpa only [slot_cons, Fin.cons_succ, Equiv.refl_apply] using
        ihφ (liftSlots ρ) j.succ (Fin.cons x a)
    · refine subtypeEquiv (Equiv.refl M) (fun x => ?_)
      simpa only [slot_cons, Fin.cons_succ, Equiv.refl_apply] using
        ihψ (liftSlots ρ) j.succ (Fin.cons x a)

private def existsFormula {L : Vocabulary.{v}} {k : ℕ} (φ : HartigFormula L (k + 1)) :
    HartigFormula L k :=
  .imp (.all (.imp φ .bot)) .bot

private theorem existsFormula_sat {L : Vocabulary.{v}} {M : Type u} (A : Model L M)
    {k : ℕ} (φ : HartigFormula L (k + 1)) (a : Fin k → M) :
    (existsFormula φ).sat A a ↔ ∃ x, φ.sat A (Fin.cons x a) := by
  change (¬ ∀ x, ¬ φ.sat A (Fin.cons x a)) ↔ ∃ x, φ.sat A (Fin.cons x a)
  simp only [not_forall, not_not]

private theorem hartig_regular : RegularWithoutEquality (hartigLogic.{u, v}) where
  isomorphism e h φ a := hartig_iso e h φ a
  vocabulary ι φ := ⟨renameFormula ι φ, fun B a => renameFormula_sat ι B φ a⟩
  atom R t := ⟨.rel R t, fun _ _ => Iff.rfl⟩
  negation φ := ⟨.imp φ .bot, fun _ _ => Iff.rfl⟩
  conjunction φ ψ :=
    ⟨.imp (.imp φ (.imp ψ .bot)) .bot, fun A a => by
      change (¬ (φ.sat A a → ¬ ψ.sat A a)) ↔ (φ.sat A a ∧ ψ.sat A a)
      classical
      tauto⟩
  particularization φ := ⟨existsFormula φ, fun A a => existsFormula_sat A φ a⟩
  particularizeConstant := by
    intro L φ
    change HartigFormula L.withConstant 0 at φ
    refine ⟨existsFormula (abstractConstant φ Fin.elim0 0), ?_⟩
    intro M A
    change (existsFormula (abstractConstant φ Fin.elim0 0)).sat A Fin.elim0 ↔
      ∃ x, φ.sat (A.name x) Fin.elim0
    rw [existsFormula_sat]
    refine exists_congr (fun x => ?_)
    have hEmpty : Fin.cons x Fin.elim0 ∘ (Fin.elim0 : Fin 0 → Fin 1) =
        (Fin.elim0 : Fin 0 → M) := by
      funext i
      exact i.elim0
    simpa only [Fin.cons_zero, hEmpty] using
      abstractConstant_sat A φ Fin.elim0 0 (Fin.cons x Fin.elim0)

private def flipColor : (Bool × Bool) ≃ (Bool × Bool) where
  toFun a := (!a.1, a.2)
  invFun a := (!a.1, a.2)
  left_inv a := by rcases a with ⟨a, b⟩; cases a <;> rfl
  right_inv a := by rcases a with ⟨a, b⟩; cases a <;> rfl

private theorem quotient_balanced :
    colorBalance.sat ((quotientModel colored witnessSetoid).expand Eq) Fin.elim0 := by
  change Nonempty ({q : Quotient witnessSetoid // color q.out} ≃
    {q : Quotient witnessSetoid // ¬ color q.out})
  have h (q : Quotient witnessSetoid) : color q.out ↔ (quotientKeyEquiv q).1 = true := by
    rw [color_key]
    change (quotientKey (Quotient.mk witnessSetoid q.out)).1 = true ↔ (quotientKey q).1 = true
    rw [Quotient.out_eq]
  let e := subtypeEquiv quotientKeyEquiv
    (P := fun q => color q.out) (Q := fun b => b.1 = true) h
  let e' := subtypeEquiv quotientKeyEquiv
    (P := fun q => ¬ color q.out) (Q := fun b => b.1 ≠ true)
    (fun q => not_congr (h q))
  let flip := subtypeEquiv flipColor
    (P := fun a => a.1 = true) (Q := fun a => a.1 ≠ true)
    (by rintro ⟨a, b⟩; cases a <;> simp [flipColor])
  exact ⟨e.trans (flip.trans e'.symm)⟩

private theorem hartig_counterexample : ¬ SimpleForEquality (hartigLogic.{0, 0}) := by
  intro h
  have hL : unary.IsRelational := fun _ => ⟨fun e => nomatch e⟩
  have equiv := h hL colored witnessSetoid (hartig_respects colored_congruence)
  exact original_unbalanced ((equiv colorBalance).mpr quotient_balanced)

private theorem hartig_congruence_counterexample :
    ¬ SimpleForEqualityOnCongruences (hartigLogic.{0, 0}) := by
  intro h
  have equiv := h colored witnessSetoid colored_congruence (hartig_respects colored_congruence)
  exact original_unbalanced ((equiv colorBalance).mpr quotient_balanced)

private def functionLanguage : Vocabulary.{0} where
  func n := PLift (n = 1)
  rel _ := Empty

private def functionModel : Model functionLanguage (Bool × Bool) where
  nonempty := ⟨(false, false)⟩
  func f a := ((a (Fin.cast f.down.symm 0)).2, false)
  rel R := nomatch R

private theorem relationless_assignments {L : Vocabulary.{v}} {M : Type u}
    (A : Model L M) (hL : ∀ n, IsEmpty (L.rel n))
    {k : ℕ} (φ : HartigFormula L k) (a b : Fin k → M) :
    φ.sat A a ↔ φ.sat A b := by
  induction φ with
  | rel R _ => exact (hL _).false R |>.elim
  | bot => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ a b) (ihψ a b)
  | all φ ih => exact forall_congr' (fun x => ih _ _)
  | equicard φ ψ ihφ ihψ =>
    exact equicard_congr
      (subtypeEquiv (Equiv.refl M) (fun x => ihφ (Fin.cons x a) (Fin.cons x b)))
      (subtypeEquiv (Equiv.refl M) (fun x => ihψ (Fin.cons x a) (Fin.cons x b)))

private theorem functional_obstruction :
    ∃ (L : Vocabulary.{0}) (A : Model L (Bool × Bool)) (E : Setoid (Bool × Bool)),
      EqualityLike hartigLogic A E ∧ ¬ Congruence A E := by
  refine ⟨functionLanguage, functionModel, Setoid.ker Prod.fst, ?_, ?_⟩
  · intro k φ a b _
    exact relationless_assignments functionModel (fun _ => ⟨fun e => nomatch e⟩) φ a b
  · intro h
    have hf := h.func (n := 1) ⟨rfl⟩ (fun _ => (false, false))
      (fun _ => (false, true)) (fun _ => rfl)
    change false = true at hf
    contradiction

private theorem relational_congruence {Λ : Logic.{u, v, w}} (h : RegularWithoutEquality Λ)
    {L : Vocabulary.{v}} {M : Type u} (hL : L.IsRelational)
    (A : Model L M) (E : Setoid M) (he : EqualityLike Λ A E) : Congruence A E where
  func f _ _ _ := (hL _).false f |>.elim
  rel R a b hab := by
    obtain ⟨φ, hφ⟩ := h.atom R Term.var
    exact (hφ A a).symm.trans ((he φ a b hab).trans (hφ A b))

private theorem rep_related {M : Type u} {E : Setoid M} {a : M} {q : Quotient E}
    (h : Quotient.mk E a = q) : E.r a q.out :=
  Quotient.exact (h.trans (Quotient.out_eq q).symm)

private theorem admitsQuotient_iff {L : Vocabulary.{v}} {M : Type u}
    (A : Model L M) (E : Setoid M) : AdmitsQuotient A E ↔ Congruence A E := by
  constructor
  · rintro ⟨B, hf, hr⟩
    refine ⟨?_, ?_⟩
    · intro n f a b h
      have hab : Quotient.mk E ∘ a = Quotient.mk E ∘ b :=
        funext (fun i => Quotient.sound (h i))
      exact Quotient.exact ((hf f a).trans ((congrArg (B.func f) hab).trans (hf f b).symm))
    · intro n R a b h
      have hab : Quotient.mk E ∘ a = Quotient.mk E ∘ b :=
        funext (fun i => Quotient.sound (h i))
      rw [hr R a, hr R b, hab]
  · intro h
    refine ⟨quotientModel A E, ?_, ?_⟩
    · intro n f a
      exact Quotient.sound (h.func f _ _ (fun i => rep_related rfl))
    · intro n R a
      exact h.rel R _ _ (fun i => rep_related rfl)

-- The quotient map preserves all functions and preserves and reflects all
-- relations. Its graph is total and onto even after naming the equivalence.
private theorem quotient_weak_iso {L : Vocabulary.{v}} {M : Type u} (A : Model L M)
    (E : Setoid M) (hE : Congruence A E)
    (F : Set (Σ n, L.withBinary.func n)) (P : Set (Σ n, L.withBinary.rel n)) :
    WeakIsoOn (A.expand E.r) ((quotientModel A E).expand Eq) F P
      (fun a q => Quotient.mk E a = q) where
  forth a := ⟨Quotient.mk E a, rfl⟩
  back q := ⟨q.out, Quotient.out_eq q⟩
  func f _ a b h := Quotient.sound (hE.func f _ _ fun i => rep_related (h i))
  rel R _ a b h := by
    cases R with
    | inl R => exact hE.rel R _ _ fun i => rep_related (h i)
    | inr e =>
      let i := Fin.cast e.down.symm 0
      let j := Fin.cast e.down.symm 1
      change E.r (a i) (a j) ↔ b i = b j
      rw [← h i, ← h j]
      exact ⟨Quotient.sound, Quotient.exact⟩

private theorem weak_iso_sufficient {Λ : Logic.{u, v, w}} (hreg : RegularWithoutEquality Λ)
    (h : WeakIsomorphismProperty Λ) :
    SimpleForEquality Λ ∧ SimpleForEqualityOnCongruences Λ := by
  constructor
  · intro L M hL A E he
    exact h _ _ _ (quotient_weak_iso A E (relational_congruence hreg hL A E he) Set.univ Set.univ)
  · intro L M A E hE _
    exact h _ _ _ (quotient_weak_iso A E hE Set.univ Set.univ)

private theorem finite_dependence_sufficient {Λ : Logic.{u, v, w}}
    (hreg : RegularWithoutEquality Λ) (h : FiniteWeakDependence Λ) :
    SimpleForEquality Λ ∧ SimpleForEqualityOnCongruences Λ := by
  apply weak_iso_sufficient hreg
  intro L M N A B r hr φ
  obtain ⟨F, P, _, _, hφ⟩ := h φ
  exact hφ A B r ⟨hr.forth, hr.back, fun f _ => hr.func f (Set.mem_univ _),
    fun R _ => hr.rel R (Set.mem_univ _)⟩

end OMA.S_mo_425532

theorem OMA.solution : type_of% @OMA.S_mo_425532.main := by
  open OMA.S_mo_425532 in
  exact ⟨hartig_regular, hartig_counterexample, hartig_congruence_counterexample,
    (by
      obtain ⟨L, A, E, h, hc⟩ := functional_obstruction
      exact ⟨L, A, E, h, fun hq => hc ((admitsQuotient_iff A E).mp hq)⟩),
    admitsQuotient_iff, fun _ h =>
    ⟨relational_congruence h, weak_iso_sufficient h, finite_dependence_sufficient h⟩⟩
