import OMAStatements.S_mo_463310
import Mathlib

-- Problem: mo-463310
-- Upstream: https://mathoverflow.net/questions/463310
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_463310
open OMA.S_mo_463310 AForm
variable {U T : AForm → Prop} {a b c d : AForm}

theorem ident : Provable U (imp a a) :=
  .mp (.mp (.logic (.propS a (imp a a) a)) (.logic (.propK _ _))) (.logic (.propK _ _))

theorem k (h : Provable U a) : Provable U (imp b a) :=
  .mp (.logic (.propK _ _)) h

theorem s (h : Provable U (imp a (imp b c))) (g : Provable U (imp a b)) :
    Provable U (imp a c) := .mp (.mp (.logic (.propS _ _ _)) h) g

theorem comp (h : Provable U (imp a b)) (g : Provable U (imp b c)) :
    Provable U (imp a c) := s (k g) h

theorem liftAll (x : Nat) (h : Provable U (imp a b)) :
    Provable U (imp (all x a) (all x b)) :=
  .mp (.logic (.allDist _ _ _)) (.gen h)

theorem pairI : Provable U (imp a (imp b (and a b))) :=
  (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.mp (.logic (.propS _ _ _)) ident))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident)))))) (.mp (.logic (.propK _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident)))

theorem leftI : Provable U (imp (and a b) a) :=
  (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propDNE _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident))) (.mp (.logic (.propK _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident))) (.mp (.logic (.propK _ _)) ident))))))

theorem rightI : Provable U (imp (and a b) b) :=
  (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propDNE _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident))) (.mp (.logic (.propK _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident))) (.mp (.logic (.propK _ _)) ident))))))

theorem curryI : Provable U (imp (imp (and a b) c) (imp a (imp b c))) :=
  (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident))))) (.mp (.logic (.propK _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) pairI)) ident)))) (.mp (.logic (.propK _ _)) ident))))

theorem uncurryI : Provable U (imp (imp a (imp b c)) (imp (and a b) c)) :=
  (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident))) (.mp (.logic (.propK _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) leftI)) ident))))) (.mp (.logic (.propK _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) rightI)) ident)))

theorem chainI : Provable U (imp (imp a b) (imp (imp b c) (imp a c))) :=
  (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident))))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propS _ _ _)))) (.mp (.mp (.logic (.propS _ _ _)) (.mp (.logic (.propK _ _)) (.logic (.propK _ _)))) ident))) (.mp (.logic (.propK _ _)) ident))))


def E (U : AForm → Prop) (a b : AForm) := Provable U (imp a b) ∧ Provable U (imp b a)

theorem unpack (h : Provable U (iff a b)) : E U a b :=
  ⟨.mp leftI h, .mp rightI h⟩

theorem pack (h : E U a b) : Provable U (iff a b) :=
  .mp (.mp pairI h.1) h.2

theorem reflE : E U a a := ⟨ident, ident⟩

theorem mapI (h : Provable U (imp c a)) (g : Provable U (imp b d)) :
    Provable U (imp (imp a b) (imp c d)) :=
  comp (.mp chainI h) (.mp (.logic (.propS _ _ _)) (k g))

theorem mapE (h : E U a b) (g : E U c d) : E U (imp a c) (imp b d) :=
  ⟨mapI h.2 g.1, mapI h.1 g.2⟩

theorem transE (h : E U a b) (g : E U b c) : E U a c :=
  ⟨comp h.1 g.1, comp g.2 h.2⟩

def translate (dom : Nat → AForm) (f : AForm → AForm) : AForm → AForm
  | eq t u => f (eq t u)
  | bot => bot
  | imp p q => imp (translate dom f p) (translate dom f q)
  | all x p => all x (imp (dom x) (translate dom f p))

def build (dom : Nat → AForm) (f : AForm → AForm) : Interp :=
  ⟨dom, translate dom f, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem truth (D : DefinableHenkinCompletion U T) (p : AForm) :
    E U ((build D.dom D.H).tr p) (D.H p) := by
  induction p with
  | eq => exact reflE
  | bot => exact ⟨(unpack D.H_bot).2, (unpack D.H_bot).1⟩
  | imp p q hp hq =>
    have h := unpack (D.H_imp p q)
    exact transE (mapE hp hq) ⟨h.2, h.1⟩
  | all x p hp =>
    have h := unpack (D.H_all x p)
    have g := mapE (a := D.dom x) reflE hp
    exact transE ⟨liftAll x g.1, liftAll x g.2⟩ ⟨h.2, h.1⟩

theorem preserve (D : DefinableHenkinCompletion U T) (p : AForm) (h : Provable T p) :
    Provable U ((build D.dom D.H).tr p) := by
  induction h with
  | ax h => exact .mp (truth D _).2 (D.H_ax _ h)
  | logic h => exact .mp (truth D _).2 (D.H_logic _ h)
  | mp _ _ h g => exact .mp h g
  | gen _ h => exact .gen (k h)

theorem existsI (D : DefinableHenkinCompletion U T) : InterpretableIn U T :=
  ⟨build D.dom D.H, D.dom_nonempty, preserve D⟩

def direct (h : ∀ p, T p → U p) : DefinableHenkinCompletion U T where
  dom := fun _ => eq .zero .zero
  dom_nonempty := by
    have g : Provable U (imp (all 0 (neg (eq .zero .zero))) (neg (eq .zero .zero))) :=
      .logic (.allInst 0 .zero (neg (eq .zero .zero)) rfl)
    exact s g (k (.logic (.eqRefl _)))
  H := id
  H_ax := fun p hp => .ax (h p hp)
  H_logic := fun _ hp => .logic hp
  H_bot := pack reflE
  H_imp := fun _ _ => pack reflE
  H_all := fun x p => pack ⟨liftAll x (.logic (.propK _ _)),
    liftAll x (s ident (k (.logic (.eqRefl _))))⟩


theorem composeI {W : AForm → Prop} (h : InterpretableIn W U) (g : InterpretableIn U T) :
    InterpretableIn W T := by
  obtain ⟨i, _, hi⟩ := h
  obtain ⟨j, hj, hj'⟩ := g
  apply existsI
  refine { dom := fun x => and (i.dom x) (i.tr (j.dom x))
           dom_nonempty := ?_
           H := fun p => i.tr (j.tr p)
           H_ax := fun p hp => hi _ (hj' p (.ax hp))
           H_logic := fun p hp => hi _ (hj' p (.logic hp))
           H_bot := ?_
           H_imp := ?_
           H_all := ?_ }
  · have e := hi _ hj
    unfold ex neg at e ⊢
    rw [i.tr_imp, i.tr_all, i.tr_imp, i.tr_bot] at e
    exact comp (liftAll 0 curryI) e
  · rw [j.tr_bot, i.tr_bot]
    exact pack reflE
  · intro p q
    rw [j.tr_imp, i.tr_imp]
    exact pack reflE
  · intro x p
    rw [j.tr_all, i.tr_all, i.tr_imp]
    exact pack ⟨liftAll x uncurryI, liftAll x curryI⟩

theorem irreflC (x : CNF) : ¬ cnfLt x x := by
  induction x with
  | zero => exact id
  | cons a b ha hb =>
    intro h
    rcases (show cnfLt a a ∨ a = a ∧ cnfLt b b from h) with h | h
    · exact ha h
    · exact hb h.2

theorem transC (x y z : CNF) (h : cnfLt x y) (g : cnfLt y z) : cnfLt x z := by
  induction x generalizing y z with
  | zero => cases y <;> cases z <;> simp [cnfLt] at *
  | cons a b ha hb =>
    cases y <;> cases z <;> simp [cnfLt] at *
    rcases h with h | ⟨rfl,h⟩ <;> rcases g with g | ⟨rfl,g⟩
    · exact .inl (ha _ _ h g)
    · exact .inl h
    · exact .inl g
    · exact .inr ⟨rfl,hb _ _ h g⟩

theorem tower (n : Nat) : ordLt (ordTower n) (ordTower (n+1)) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact Or.inl ih


def R (x y : CNF) := cnfNorm x ∧ cnfLt x y

theorem az : Acc R .zero := by
  constructor
  rintro (_ | ⟨_,_⟩) h <;> exact False.elim h.2

theorem totalC (x y : CNF) : cnfLt x y ∨ x = y ∨ cnfLt y x := by
  induction x generalizing y with
  | zero => cases y <;> simp [cnfLt]
  | cons a b ha hb =>
    cases y with
    | zero => exact Or.inr (Or.inr True.intro)
    | cons c d =>
      simp only [cnfLt, CNF.cons.injEq]
      rcases ha c with h | rfl | h
      · exact .inl (.inl h)
      · rcases hb d with h | rfl | h
        · exact .inl (.inr ⟨rfl,h⟩)
        · exact .inr (.inl ⟨rfl,rfl⟩)
        · exact .inr (.inr (.inr ⟨rfl,h⟩))
      · exact .inr (.inr (.inl h))

theorem normParts {a b : CNF} (h : cnfNorm (.cons a b)) : cnfNorm a ∧ cnfNorm b := by
  cases b with
  | zero => exact ⟨h,True.intro⟩
  | cons => exact ⟨h.1,h.2.1⟩

theorem ac (a : CNF) (ha : Acc R a) (b : CNF) (hb : Acc R b) :
    Acc R (.cons a b) := by
  induction ha generalizing b with
  | intro a _ ia =>
    have small (c d : CNF) (h : cnfNorm (.cons c d)) (l : cnfLt c a) :
        Acc R (.cons c d) := by
      induction d generalizing c with
      | zero => exact ia c ⟨h,l⟩ _ az
      | cons e f _ ih =>
        apply ia c ⟨h.1,l⟩
        apply ih e h.2.1
        rcases totalC e c with he | rfl | he
        · exact transC _ _ _ he l
        · exact l
        · exact False.elim (h.2.2 he)
    induction hb with
    | intro b _ ib =>
      constructor
      intro x hx
      cases x with
      | zero => exact az
      | cons c d =>
        rcases (show cnfLt c a ∨ c = a ∧ cnfLt d b from hx.2) with l | ⟨rfl,l⟩
        · exact small c d hx.1 l
        · exact ib d ⟨(normParts hx.1).2,l⟩

theorem wf : WellFounded ordLt := by
  have acc (x : CNF) : Acc R x := by
    induction x with
    | zero => exact az
    | cons _ _ ha hb => exact ac _ ha _ hb
  constructor
  rintro ⟨x,h⟩
  induction acc x with
  | intro x _ ih =>
    constructor
    rintro ⟨y,g⟩ l
    exact ih y ⟨g,l⟩ g


def upd (r : Nat → Nat) (x v : Nat) := fun n => if n == x then v else r n

theorem same (r : Nat → Nat) (x v w : Nat) :
    upd (upd r x v) x w = upd r x w := by
  funext n
  by_cases h : n = x <;> simp [upd,h]

theorem swap (r : Nat → Nat) {x y : Nat} (h : y ≠ x) (v w : Nat) :
    upd (upd r x v) y w = upd (upd r y w) x v := by
  funext n
  by_cases g : n = y
  · subst n
    simp [upd,h]
  · simp [upd,g]

theorem unusedT (r : Nat → Nat) (x v : Nat) (t : ATerm) (h : freeInTerm x t = false) :
    evalTerm (upd r x v) t = evalTerm r t := by
  induction t <;> simp [freeInTerm] at h <;> simp_all [evalTerm,upd]

theorem unused (r : Nat → Nat) (x v : Nat) (p : AForm) (h : freeInForm x p = false) :
    Sat (upd r x v) p ↔ Sat r p := by
  induction p generalizing r with
  | bot => rfl
  | eq t u =>
    simp [freeInForm] at h
    rw [Sat, Sat, unusedT r x v t h.1, unusedT r x v u h.2]
  | imp p q hp hq =>
    simp [freeInForm] at h
    rw [Sat, Sat, hp r h.1, hq r h.2]
  | all y p ih =>
    apply forall_congr'
    intro w
    change Sat (upd (upd r x v) y w) p ↔ Sat (upd r y w) p
    by_cases g : y = x
    · subst y
      rw [same]
    · rw [swap r g]
      exact ih _ (by simpa [freeInForm,g] using h)

theorem subT (r : Nat → Nat) (x : Nat) (u t : ATerm) :
    evalTerm r (substTerm x u t) = evalTerm (upd r x (evalTerm r u)) t := by
  induction t with
  | var n => by_cases h : n = x <;> simp [substTerm,evalTerm,upd,h]
  | _ => simp_all [substTerm,evalTerm]

theorem noSub (x : Nat) (u : ATerm) (p : AForm) (h : freeInForm x p = false) :
    substForm x u p = p := by
  have aux (t : ATerm) (g : freeInTerm x t = false) : substTerm x u t = t := by
    induction t <;> simp [freeInTerm] at g <;> simp_all [substTerm]
  induction p with
  | bot => rfl
  | eq t v =>
    simp [freeInForm] at h
    rw [substForm, aux t h.1, aux v h.2]
  | imp p q hp hq =>
    simp [freeInForm] at h
    rw [substForm,hp h.1,hq h.2]
  | all y p ih =>
    by_cases g : y = x
    · simp [substForm,g]
    · simp [freeInForm,g] at h
      simp [substForm,g,ih h]


theorem sub (r : Nat → Nat) (x : Nat) (u : ATerm) (p : AForm) (h : freeFor x u p = true) :
    Sat r (substForm x u p) ↔ Sat (upd r x (evalTerm r u)) p := by
  induction p generalizing r with
  | bot => rfl
  | eq t v => simp only [substForm,Sat,subT]
  | imp p q hp hq =>
    simp [freeFor] at h
    rw [substForm,Sat,Sat,hp r h.1,hq r h.2]
  | all y p ih =>
    by_cases g : y = x
    · subst y
      simp only [substForm,beq_self_eq_true,if_true]
      exact (unused r x _ (all x p) (by simp [freeInForm])).symm
    by_cases f : freeInForm x p = false
    · have e : freeInForm x (all y p) = false := by simp [freeInForm,g,f]
      rw [noSub x u _ e]
      exact (unused r x _ _ e).symm
    simp [freeFor,g,f] at h
    simp only [substForm, show (y == x) = false by simpa using g, Bool.false_eq_true, if_false]
    apply forall_congr'
    intro w
    change Sat (upd r y w) (substForm x u p) ↔ Sat (upd (upd r x (evalTerm r u)) y w) p
    rw [ih _ h.2, unusedT r y w u h.1, swap r g]

theorem logical (r : Nat → Nat) {p : AForm} (h : LogicAxiom p) : Sat r p := by
  cases h with
  | allInst x u p hf =>
    intro g
    exact (sub r x u p hf).mpr (g _)
  | allVac x p hf =>
    intro g v
    exact (unused r x v p hf).mpr g
  | allDist => exact fun g f v => g v (f v)
  | propDNE => exact Classical.byContradiction
  | propK => exact fun h _ => h
  | propS => exact fun h g f => h f (g f)
  | eqRefl => rfl
  | eqSymm => exact Eq.symm
  | eqTrans => exact Eq.trans
  | eqSucc => exact fun h => congrArg Nat.succ h
  | eqAdd => simp only [Sat,evalTerm]; intro h g; rw [h,g]
  | eqMul => simp only [Sat,evalTerm]; intro h g; rw [h,g]

theorem qvalid (r : Nat → Nat) {p : AForm} (h : isQAx p) : Sat r p := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun n => Nat.succ_ne_zero n
  · exact fun _ _ => Nat.succ.inj
  · intro n hn g
    cases n with
    | zero => exact hn rfl
    | succ n => exact g n rfl
  · exact fun _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ => rfl
  · exact fun _ _ => rfl


theorem pvalid (r : Nat → Nat) {p : AForm} (h : isPAAx p) : Sat r p := by
  rcases h with h | ⟨x,q,hf,rfl⟩
  · exact qvalid r h
  have z (p : AForm) : freeFor x .zero p = true := by
    induction p with
    | all y p ih => by_cases g : y = x <;> simp [freeFor,g,freeInTerm,ih]
    | _ => simp_all [freeFor]
  intro base step n
  change Sat (upd r x n) q
  induction n with
  | zero => exact (sub r x .zero q (z q)).mp base
  | succ n ih =>
    have g := (sub (upd r x n) x _ q hf).mp (step n ih)
    rw [same] at g
    simpa [evalTerm,upd] using g

theorem sound {p : AForm} (h : Provable isPAAx p) (r : Nat → Nat) : Sat r p := by
  induction h generalizing r with
  | ax h => exact pvalid r h
  | logic h => exact logical r h
  | mp _ _ h g => exact h r (g r)
  | gen _ h => exact fun _ => h _

theorem monoP (h : ∀ p, T p → U p) {p : AForm} (g : Provable T p) : Provable U p := by
  induction g with
  | ax g => exact .ax (h _ g)
  | logic g => exact .logic g
  | mp _ _ g f => exact .mp g f
  | gen _ g => exact .gen g

theorem frag {n : Nat} {p : AForm} : Provable (isPAFragAx n) p → Provable isPAAx p := by
  apply monoP
  rintro q (h | ⟨x,t,_,g,rfl⟩)
  · exact .inl h
  · exact .inr ⟨x,t,g,rfl⟩

theorem larger {n m : Nat} (h : n ≤ m) {p : AForm} :
    Provable (isPAFragAx n) p → Provable (isPAFragAx m) p := by
  apply monoP
  rintro q (g | ⟨x,t,l,g,rfl⟩)
  · exact .inl g
  · exact .inr ⟨x,t,Nat.le_trans l h,g,rfl⟩

theorem compact (p : AForm) : Provable isPAAx p ↔ ∃ n, Provable (isPAFragAx n) p := by
  refine ⟨fun h => ?_, fun ⟨_,g⟩ => frag g⟩
  induction h with
  | ax h =>
    rcases h with g | ⟨x,t,g,rfl⟩
    · exact ⟨0,.ax (.inl g)⟩
    · exact ⟨formDepth t,.ax (.inr ⟨x,t,Nat.le_refl _,g,rfl⟩)⟩
  | logic g => exact ⟨0,.logic g⟩
  | mp _ _ h g =>
    obtain ⟨n,h⟩ := h
    obtain ⟨m,g⟩ := g
    exact ⟨max n m,.mp (larger (Nat.le_max_left _ _) h) (larger (Nat.le_max_right _ _) g)⟩
  | gen _ h =>
    obtain ⟨n,h⟩ := h
    exact ⟨n,.gen h⟩


theorem valid (a : OrdEps0) (Γ : List AForm) (h : GentzenDeriv a Γ) : SeqValid Γ := by
  induction h with
  | init h => exact h
  | weaken _ sub _ ih =>
    intro r
    obtain ⟨p,h,g⟩ := ih r
    exact ⟨p,sub p h,g⟩
  | cut _ _ _ _ ih ig =>
    intro r
    obtain ⟨p,h,g⟩ := ih r
    rcases List.mem_cons.mp h with rfl | l
    · obtain ⟨q,f,e⟩ := ig r
      rcases List.mem_cons.mp f with rfl | l
      · exact False.elim (e g)
      · exact ⟨_,l,e⟩
    · exact ⟨_,l,g⟩

theorem witness : ∃ Γ, GentzenDeriv (ordTower 2) Γ ∧ SeqValid Γ := by
  have v : SeqValid [eq .zero .zero] := fun _ => ⟨_,List.mem_cons_self,rfl⟩
  refine ⟨_,.cut (φ := bot) (tower 1) (tower 1) (.init ?_) (.init ?_),v⟩
  all_goals
    intro r
    obtain ⟨p,h,g⟩ := v r
    exact ⟨p,List.mem_cons_of_mem _ h,g⟩

end OMA.Aux_mo_463310

open OMA.S_mo_463310 OMA.Aux_mo_463310

theorem OMA.solution : type_of% @OMA.S_mo_463310.main := by
  have con : Consistent isPAAx := fun h => sound h (fun _ => 0)
  refine ⟨⟨fun _ => existsI (direct (fun _ h => h)), fun _ _ _ => composeI, ?_⟩,
    ⟨fun a => irreflC a.val, fun a b c => transC a.val b.val c.val, tower, wf⟩,
    ⟨valid, ?_, compact, fun _ h => con (frag h), con⟩, ?_,
    ⟨fun _ h => existsI (direct h), fun _ ⟨D⟩ => existsI D,
      ⟨direct (fun _ h => h)⟩, existsI (direct (fun _ h => Or.inl h)), witness⟩⟩
  · rintro U T ⟨i,_,h⟩ g f
    have e := h _ f
    rw [i.tr_bot] at e
    exact g e
  · intro a h
    obtain ⟨p,g,_⟩ := valid a [] h (fun _ => 0)
    exact List.not_mem_nil g
  · intro U T D
    exact ⟨build D.dom D.H,D.dom_nonempty,fun p => pack (truth D p),preserve D⟩

