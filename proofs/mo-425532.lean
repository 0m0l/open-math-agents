import OMAStatements.S_mo_425532

open OMA.S_mo_425532

namespace OMA.P_mo_425532

universe u v w

lemma cardiff {M N : Type u} (e : M ≃ N) {p q : M → Prop} {p' q' : N → Prop}
    (hp : ∀ x, p x ↔ p' (e x)) (hq : ∀ x, q x ↔ q' (e x)) :
    Nonempty (Subtype p ≃ Subtype q) ↔ Nonempty (Subtype p' ≃ Subtype q') := by
  let ep := e.subtypeEquiv hp
  let eq := e.subtypeEquiv hq
  exact ⟨fun ⟨f⟩ => ⟨ep.symm.trans (f.trans eq)⟩, fun ⟨f⟩ => ⟨ep.trans (f.trans eq.symm)⟩⟩

lemma conscomp {M N : Type u} (e : M ≃ N) {k : ℕ} (x : M) (a : Fin k → M) :
    e ∘ Fin.cons x a = Fin.cons (e x) (e ∘ a) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]

lemma evaliso {L : Vocabulary.{v}} {M N : Type u} {A : Model L M} {B : Model L N}
    (e : M ≃ N) (h : ModelIso A B e) {k} (t : Term L k) (a : Fin k → M) :
    e (t.eval A a) = t.eval B (e ∘ a) := by
  induction t with
  | var i => rfl
  | app f t ih =>
    simp only [Term.eval, h.func, Function.comp_def, ih]

lemma satiso {L : Vocabulary.{v}} {M N : Type u} {A : Model L M} {B : Model L N}
    (e : M ≃ N) (h : ModelIso A B e) {k} (φ : HartigFormula L k) (a : Fin k → M) :
    φ.sat A a ↔ φ.sat B (e ∘ a) := by
  induction φ with
  | rel R t =>
    simp only [HartigFormula.sat]
    rw [h.rel R]
    simp only [Function.comp_def, evaliso e h]
  | bot => rfl
  | imp φ ψ ih jh => simp only [HartigFormula.sat, ih, jh]
  | all φ ih =>
    simp only [HartigFormula.sat]
    simp only [ih, conscomp]
    exact e.forall_congr (fun _ => Iff.rfl)
  | equicard φ ψ ih jh =>
    apply cardiff e <;> intro x <;> simp only [← conscomp, ← ih, ← jh]

def mapTerm {L K : Vocabulary.{v}} (ι : L.Map K) {k} : Term L k → Term K k
  | .var i => .var i
  | .app f t => .app (ι.func f) (fun i => mapTerm ι (t i))

def mapFormula {L K : Vocabulary.{v}} (ι : L.Map K) : {k : ℕ} → HartigFormula L k → HartigFormula K k
  | _, .rel R t => .rel (ι.rel R) (fun i => mapTerm ι (t i))
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (mapFormula ι φ) (mapFormula ι ψ)
  | _, .all φ => .all (mapFormula ι φ)
  | _, .equicard φ ψ => .equicard (mapFormula ι φ) (mapFormula ι ψ)

lemma evalmap {L K : Vocabulary.{v}} (ι : L.Map K) {M : Type u} (B : Model K M)
    {k} (t : Term L k) (a : Fin k → M) :
    (mapTerm ι t).eval B a = t.eval (B.reduct ι) a := by
  induction t with
  | var => rfl
  | app f t ih => simp only [mapTerm, Term.eval, Model.reduct, ih]

lemma satmap {L K : Vocabulary.{v}} (ι : L.Map K) {M : Type u} (B : Model K M)
    {k} (φ : HartigFormula L k) (a : Fin k → M) :
    (mapFormula ι φ).sat B a ↔ φ.sat (B.reduct ι) a := by
  induction φ with
  | rel R t => simp only [mapFormula, HartigFormula.sat, evalmap, Model.reduct]
  | bot => rfl
  | imp φ ψ ih jh => simp only [mapFormula, HartigFormula.sat, ih, jh]
  | all φ ih => simp only [mapFormula, HartigFormula.sat, ih]
  | equicard φ ψ ih jh =>
    apply cardiff (Equiv.refl M) <;> intro x <;> simp only [Equiv.refl_apply, ih, jh]

def unnameTerm {L : Vocabulary.{v}} {k} : Term L.withConstant k → Term L (k+1)
  | .var i => .var i.castSucc
  | .app (.inl f) t => .app f (fun i => unnameTerm (t i))
  | .app (.inr _) _ => .var (Fin.last k)

def unnameFormula {L : Vocabulary.{v}} : {k : ℕ} → HartigFormula L.withConstant k → HartigFormula L (k+1)
  | _, .rel R t => .rel R (fun i => unnameTerm (t i))
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (unnameFormula φ) (unnameFormula ψ)
  | _, .all φ => .all (unnameFormula φ)
  | _, .equicard φ ψ => .equicard (unnameFormula φ) (unnameFormula ψ)

lemma evalunname {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (x : M)
    {k} (t : Term L.withConstant k) (a : Fin k → M) :
    (unnameTerm t).eval A (Fin.snoc a x) = t.eval (A.name x) a := by
  induction t with
  | var => simp [unnameTerm, Term.eval, Fin.snoc_castSucc]
  | app f t ih =>
    cases f <;> simp [unnameTerm, Term.eval, Model.name, Fin.snoc_last, ih]

lemma satunname {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (x : M)
    {k} (φ : HartigFormula L.withConstant k) (a : Fin k → M) :
    (unnameFormula φ).sat A (Fin.snoc a x) ↔ φ.sat (A.name x) a := by
  induction φ with
  | rel R t => simp only [unnameFormula, HartigFormula.sat, evalunname, Model.name]
  | bot => rfl
  | imp φ ψ ih jh => simp only [unnameFormula, HartigFormula.sat, ih, jh]
  | all φ ih => simp only [unnameFormula, HartigFormula.sat, Fin.cons_snoc_eq_snoc_cons, ih]
  | equicard φ ψ ih jh =>
    apply cardiff (Equiv.refl M) <;> intro y <;>
      simp only [Equiv.refl_apply, unnameFormula, HartigFormula.sat, Fin.cons_snoc_eq_snoc_cons, ih, jh]

lemma regular : RegularWithoutEquality (hartigLogic.{u,v}) := by
  classical
  constructor
  · intro L k M N A B e he φ a
    exact satiso e he φ a
  · intro L K k ι φ
    exact ⟨mapFormula ι φ, fun B a => (satmap ι B φ a).symm⟩
  · intro L k n R t
    exact ⟨.rel R t, fun A a => Iff.rfl⟩
  · intro L k φ
    exact ⟨.imp φ .bot, fun A a => Iff.rfl⟩
  · intro L k φ ψ
    refine ⟨.imp (.imp φ (.imp ψ .bot)) .bot, ?_⟩
    intro M A a
    change (¬ (_ → _ → False)) ↔ _ ∧ _
    tauto
  · intro L k φ
    refine ⟨.imp (.all (.imp φ .bot)) .bot, ?_⟩
    intro M A a
    change (¬ ∀ x, ¬ φ.sat A (Fin.cons x a)) ↔ ∃ x, φ.sat A (Fin.cons x a)
    push_neg
    rfl
  · intro L φ
    refine ⟨.imp (.all (.imp (unnameFormula φ) .bot)) .bot, ?_⟩
    intro M A
    change (¬ ∀ x, ¬ (unnameFormula φ).sat A (Fin.cons x Fin.elim0)) ↔ _
    push_neg
    apply exists_congr
    intro x
    change (unnameFormula (φ : HartigFormula L.withConstant 0)).sat A (Fin.cons x Fin.elim0) ↔ φ.sat (A.name x) Fin.elim0
    have hx : Fin.cons x (Fin.elim0 : Fin 0 → M) = @Fin.snoc 0 (fun _ => M) Fin.elim0 x := by
      funext i
      fin_cases i
      rfl
    rw [hx]
    exact satunname A x φ Fin.elim0

lemma noRel {L : Vocabulary.{v}} (h : ∀ n, IsEmpty (L.rel n)) {M : Type u} (A : Model L M)
    {k} (φ : HartigFormula L k) (a b : Fin k → M) : φ.sat A a ↔ φ.sat A b := by
  induction φ with
  | rel R t => exact (h _).false R |>.elim
  | bot => rfl
  | imp φ ψ ih jh => exact imp_congr (ih a b) (jh a b)
  | all φ ih => exact forall_congr' (fun x => ih _ _)
  | equicard φ ψ ih jh => exact cardiff (Equiv.refl M) (fun x => ih _ _) (fun x => jh _ _)

def emptyL : Vocabulary.{0} := ⟨fun _ => Empty, fun _ => Empty⟩

def emptyA : Model emptyL (Bool × Bool) :=
  ⟨⟨(false,false)⟩, fun f _ => f.elim, fun r _ => r.elim⟩

def unequalE : Setoid (Bool × Bool) where
  r a b := (a.1 && a.2) = (b.1 && b.2)
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h j => h.trans j⟩

def testSentence (L : Vocabulary.{v}) : HartigFormula L.withBinary 0 :=
  .all (.all (.equicard (.rel (Sum.inr ⟨rfl⟩ : L.withBinary.rel 2)
    (fun i => .var (if i = 0 then 0 else 1))) (.rel (Sum.inr ⟨rfl⟩ : L.withBinary.rel 2)
    (fun i => .var (if i = 0 then 0 else 2)))))

lemma testSat {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (r : M → M → Prop) :
    (testSentence L).sat (A.expand r) Fin.elim0 ↔
      ∀ x y : M, Nonempty ({z // r z y} ≃ {z // r z x}) := by
  rfl

lemma notTest : ¬ (testSentence emptyL).sat (emptyA.expand unequalE.r) Fin.elim0 := by
  rw [testSat]
  intro h
  obtain ⟨e⟩ := h (true,true) (false,false)
  let a : {z // unequalE.r z (false,false)} := ⟨(false,false), rfl⟩
  let b : {z // unequalE.r z (false,false)} := ⟨(false,true), rfl⟩
  have single : ∀ z : {z // unequalE.r z (true,true)}, z.val = (true,true) := by
    rintro ⟨⟨_ | _, _ | _⟩, h⟩ <;> first | rfl | contradiction
  have hab := e.injective (Subtype.ext ((single (e a)).trans (single (e b)).symm))
  have := congrArg (fun z => z.val.2) hab
  contradiction

lemma eqTest {L : Vocabulary.{v}} {M : Type u} (A : Model L M) :
    (testSentence L).sat (A.expand Eq) Fin.elim0 := by
  rw [testSat]
  intro x y
  exact ⟨⟨fun _ => ⟨x,rfl⟩, fun _ => ⟨y,rfl⟩,
    fun z => Subtype.ext z.property.symm, fun z => Subtype.ext z.property.symm⟩⟩

def swapL : Vocabulary.{0} := ⟨fun _ => Unit, fun _ => Empty⟩
def swapA : Model swapL (Bool × Bool) :=
  ⟨⟨(false,false)⟩, fun {n} _ a => if h : n = 1 then (a ⟨0, by omega⟩).swap else (false,false), fun r _ => r.elim⟩
def fstE : Setoid (Bool × Bool) where
  r a b := a.1 = b.1
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h j => h.trans j⟩

lemma quotient_iff {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (E : Setoid M) :
    AdmitsQuotient A E ↔ Congruence A E := by
  constructor
  · rintro ⟨B, hf, hr⟩
    constructor
    · intro n f a b hab
      apply Quotient.exact
      have he : Quotient.mk E ∘ a = Quotient.mk E ∘ b := funext (fun i => Quotient.sound (hab i))
      rw [hf, hf, he]
    · intro n R a b hab
      have he : Quotient.mk E ∘ a = Quotient.mk E ∘ b := funext (fun i => Quotient.sound (hab i))
      rw [hr R a, hr R b, he]
  · intro h
    have he {n} (a : Fin n → M) : ∀ i, E.r (a i) ((Quotient.mk E (a i)).out) :=
      fun i => Quotient.exact (Quotient.out_eq _).symm
    exact ⟨quotientModel A E, fun f a => Quotient.sound (h.func f _ _ (he a)), fun R a => h.rel R _ _ (he a)⟩

lemma quotWeak {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (E : Setoid M)
    (h : Congruence A E) (F : Set (Σ n, L.withBinary.func n)) (P : Set (Σ n, L.withBinary.rel n)) :
    WeakIsoOn (A.expand E.r) ((quotientModel A E).expand Eq) F P (fun a b => Quotient.mk E a = b) := by
  obtain ⟨_, _, _⟩ := (quotient_iff A E).2 h
  have he {n} (a : Fin n → M) (b : Fin n → Quotient E)
      (hab : ∀ i, Quotient.mk E (a i) = b i) : ∀ i, E.r (a i) (b i).out :=
    fun i => Quotient.exact ((hab i).trans (Quotient.out_eq _).symm)
  constructor
  · exact fun a => ⟨_, rfl⟩
  · exact fun b => ⟨b.out, Quotient.out_eq b⟩
  · intro n f _ a b hab
    exact Quotient.sound (h.func f _ _ (he a b hab))
  · intro n R _ a b hab
    cases R with
    | inl R => exact h.rel R _ _ (he a b hab)
    | inr p =>
      change E.r _ _ ↔ _ = _
      rw [← hab, ← hab]
      exact ⟨Quotient.sound, Quotient.exact⟩

lemma relCong {Λ : Logic.{u,v,w}} (h : RegularWithoutEquality Λ)
    {L : Vocabulary.{v}} {M : Type u} (hl : L.IsRelational)
    (A : Model L M) (E : Setoid M) (he : EqualityLike Λ A E) : Congruence A E := by
  constructor
  · intro n f
    exact (hl n).false f |>.elim
  · intro n R a b hab
    obtain ⟨φ, hφ⟩ := h.atom R (fun i => Term.var i)
    simpa only [hφ, Term.eval] using he φ a b hab

end OMA.P_mo_425532

open OMA.P_mo_425532

theorem OMA.solution : type_of% @OMA.S_mo_425532.main := by
  classical
  have eqLike : EqualityLike hartigLogic emptyA unequalE :=
    fun φ a b _ => noRel (fun _ => inferInstanceAs (IsEmpty Empty)) emptyA φ a b
  have failE : ¬ ElementaryEquivalent hartigLogic (emptyA.expand unequalE.r) ((quotientModel emptyA unequalE).expand Eq) :=
    fun h => notTest ((h (testSentence emptyL)).2 (eqTest _))
  refine ⟨regular, fun h => failE (h (fun _ => inferInstanceAs (IsEmpty Empty)) emptyA unequalE eqLike),
    fun h => failE (h emptyA unequalE ⟨fun f => f.elim, fun R => R.elim⟩ eqLike), ?_, quotient_iff, ?_⟩
  · refine ⟨swapL, swapA, fstE, fun φ a b _ => noRel (fun _ => inferInstanceAs (IsEmpty Empty)) swapA φ a b, ?_⟩
    intro h
    have hc := (quotient_iff swapA fstE).1 h
    have hf := hc.func (n := 1) () (fun _ => (false,false)) (fun _ => (false,true)) (fun _ => rfl)
    contradiction
  · intro Λ h
    refine ⟨fun hl A E he => relCong h hl A E he, ?_, ?_⟩
    · intro hw
      have hs : SimpleForEqualityOnCongruences Λ := fun A E hc _ =>
        hw _ _ _ (quotWeak A E hc Set.univ Set.univ)
      exact ⟨fun hl A E he => hs A E (relCong h hl A E he) he, hs⟩
    · intro hw
      have hs : SimpleForEqualityOnCongruences Λ := by
        intro L M A E hc _ φ
        obtain ⟨F,P,_,_,hφ⟩ := hw φ
        exact hφ _ _ _ (quotWeak A E hc F P)
      exact ⟨fun hl A E he => hs A E (relCong h hl A E he) he, hs⟩
