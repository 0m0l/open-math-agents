import OMAStatements.S_mo_124576

namespace OMA.P_mo_124576
open OMA.S_mo_124576 Set

private lemma renameSat {M} (R : M → M → Prop) (p : Form) (v : ℕ → M) (f : ℕ → ℕ) :
    sat R v (ren f p) ↔ sat R (v ∘ f) p := by
  induction p generalizing v f with
  | bot | eqv | mem => rfl
  | imp p q ih jh => simp only [ren,sat,ih,jh]
  | all p ih =>
    simp only [ren,sat]
    apply forall_congr'
    intro a
    rw [ih]
    have e : push a v ∘ push 0 (fun n => f n+1) = push a (v ∘ f) := by
      funext n; cases n <;> rfl
    rw [e]

private lemma instSat {M} (R : M → M → Prop) (p : Form) (v : ℕ → M) (i : ℕ) :
    sat R v (instanceAt i p) ↔ sat R (push (v i) v) p := by
  rw [instanceAt,renameSat]
  have e : v ∘ push i id = push (v i) v := by funext n; cases n <;> rfl
  rw [e]

private lemma negSat {M} (R : M → M → Prop) (v : ℕ → M) (p : Form) :
    sat R v (neg p) ↔ ¬sat R v p := Iff.rfl

private lemma conjSat {M} (R : M → M → Prop) (v : ℕ → M) (p q : Form) :
    sat R v (conj p q) ↔ sat R v p ∧ sat R v q := by
  simp only [conj,negSat,sat]
  tauto

private lemma disjSat {M} (R : M → M → Prop) (v : ℕ → M) (p q : Form) :
    sat R v (disj p q) ↔ sat R v p ∨ sat R v q := by
  simp only [disj,sat,negSat]
  tauto

private lemma iffSat {M} (R : M → M → Prop) (v : ℕ → M) (p q : Form) :
    sat R v (equivF p q) ↔ (sat R v p ↔ sat R v q) := by
  simp only [equivF,conjSat,sat]
  tauto

private lemma exSat {M} (R : M → M → Prop) (v : ℕ → M) (p : Form) :
    sat R v (ex p) ↔ ∃ x, sat R (push x v) p := by simp [ex,negSat,sat]

private lemma soundLogic {p} (h : logical p) {M} (R : M → M → Prop) (v : ℕ → M) :
    sat R v p := by
  cases h with
  | k | s | classicalD | allImp => simp only [sat,negSat]; tauto
  | gen p =>
    intro h a
    apply (renameSat _ _ _ _).mpr
    exact h
  | inst p i => intro h; exact (instSat _ _ _ _).mpr (h (v i))
  | refl => rfl
  | subst p i j =>
    change v i = v j → _ → _
    simp only [instSat]
    intro he; rw [he]; exact id

private lemma soundTrace {M} {R : M → M → Prop} (model : ZF R) (ps : List Form)
    (h : traceOK ps) : ∀ p ∈ ps, ∀ v, sat R v p := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    obtain ⟨ht,ha⟩ := h
    intro p hp v
    rcases List.mem_cons.mp hp with rfl | hprev
    · rcases ha with h | h | ⟨q,hq,hi⟩ | ⟨q,hq,rfl⟩
      · exact model _ h v
      · exact soundLogic h _ _
      · exact (ih ht _ hi v) (ih ht _ hq v)
      · exact fun x => ih ht _ hq (push x v)
    · exact ih ht _ hprev v

private lemma separation {M} {R : M → M → Prop} (model : ZF R) (a : M)
    (p : Form) (v : ℕ → M) : ∃ b, ∀ x, R x b ↔ R x a ∧ sat R (push x v) p := by
  have h := model _ (Or.inr (Or.inl ⟨p,rfl⟩)) v a
  obtain ⟨b,hb⟩ := (exSat _ _ _).mp h
  refine ⟨b,fun x => ?_⟩
  specialize hb x
  simp only [iffSat,conjSat,sat,renameSat] at hb
  have e : push x (push b (push a v)) ∘ push 0 (fun n => n+3) = push x v := by
    funext i
    cases i <;> rfl
  exact e ▸ hb

private lemma inductionOn {M} {R : M → M → Prop} (model : ZF R) (O : Omega R)
    (p : Form) (v : ℕ → M) (base : sat R (push O.z v) p)
    (step : ∀ x, R x O.ω → sat R (push x v) p → sat R (push (O.s x) v) p) :
    ∀ x, R x O.ω → sat R (push x v) p := by
  obtain ⟨b,hb⟩ := separation model O.ω p v
  have incl := O.least b ((hb _).mpr ⟨O.zero_nat,base⟩) (fun x hx => by
    obtain ⟨hn,hp⟩ := (hb _).mp hx
    exact (hb _).mpr ⟨O.succ_nat _ hn,step _ hn hp⟩)
  exact fun x hx => ((hb _).mp (incl _ hx)).2

private lemma extM {M} {R : M → M → Prop} (model : ZF R) (a b : M) :
    (∀ x, R x a ↔ R x b) → a = b := by
  have h := model (fixed[0]) (Or.inl (by simp [fixed])) (fun _ => a) a b
  simpa only [fixed,List.getElem_cons_zero,sat,iffSat,push] using h

private lemma noSelf {M} {R : M → M → Prop} (model : ZF R) (x : M) : ¬R x x := by
  have pair := model (fixed[2]) (Or.inl (by simp [fixed])) (fun _ => x) x x
  obtain ⟨a,ha⟩ := (exSat _ _ _).mp pair
  have ea : ∀ y, R y a ↔ y=x := by
    intro y
    simpa only [iffSat,disjSat,sat,push,or_self] using ha y
  have foundation := model (fixed[6]) (Or.inl (by simp [fixed])) (fun _ => x) a
  have hne : ∃ y, R y a := ⟨x,(ea _).mpr rfl⟩
  obtain ⟨b,hb⟩ := (exSat _ _ _).mp (foundation ((exSat _ _ _).mpr hne))
  obtain ⟨hba,h⟩ := (conjSat _ _ _ _).mp hb
  have hbx := (ea b).mp hba
  subst b
  exact h x ((ea _).mpr rfl)

private lemma extSucc {M} {R : M → M → Prop} (O : Omega R) (x : M) :
    {y | R y (O.s x)} = insert x {y | R y x} := by
  ext y
  simpa only [mem_setOf_eq,mem_insert_iff,or_comm] using O.succ_mem y x

private lemma natCases {M} {R : M → M → Prop} (model : ZF R) (O : Omega R) :
    ∀ x, R x O.ω → x = O.z ∨ ∃ y, R y O.ω ∧ x=O.s y := by
  let p := disj (.eqv 0 1) (ex (conj (.mem 0 3) (succF 0 1)))
  let v := push O.z (fun _ => O.ω)
  have he (x : M) : sat R (push x v) p ↔ x = O.z ∨ ∃ y, R y O.ω ∧ x=O.s y := by
    simp only [p,v,disjSat,exSat,conjSat,succF,sat,iffSat,disjSat,push]
    apply or_congr_right
    apply exists_congr
    intro y
    apply and_congr_right
    intro _
    constructor
    · intro hy
      exact extM model _ _ (fun z => (hy z).trans (O.succ_mem z y).symm)
    · rintro rfl
      exact fun z => O.succ_mem z y
  have h := inductionOn model O p v ((he _).mpr (.inl rfl))
    (fun x hx _ => (he _).mpr (.inr ⟨x,hx,rfl⟩))
  exact fun x hx => (he _).mp (h x hx)

private lemma standard {M} {R : M → M → Prop} (model : ZF R) (O : Omega R)
    (x : M) (hx : R x O.ω) (hf : {y | R y x}.Finite) : ∃ n, x = numeral O n := by
  generalize he : {y | R y x}.ncard = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    obtain rfl | ⟨p,hp,rfl⟩ := natCases model O x hx
    · exact ⟨0,rfl⟩
    · rw [extSucc] at hf he
      have hfp : {y | R y p}.Finite := hf.subset (subset_insert _ _)
      rw [Set.ncard_insert_of_notMem (by exact noSelf model p) hfp] at he
      obtain ⟨n,rfl⟩ := ih _ (by omega) p hp hfp rfl
      exact ⟨n+1,by simp [numeral,Function.iterate_succ_apply']⟩

end OMA.P_mo_124576

open OMA.P_mo_124576 OMA.S_mo_124576 Set in
theorem OMA.solution : type_of% @OMA.S_mo_124576.main := by
  intro prf rep M R model O hbad hdef
  obtain ⟨P,hP⟩ := hdef
  let p := ren (fun _ => 0) P
  have he (x : M) : sat R (push x (fun _ => O.z)) p ↔ {y | R y x}.Finite :=
    (renameSat _ _ _ _).trans (hP x)
  have hem : {y | R y O.z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr O.empty_mem
  have h := inductionOn model O p (fun _ => O.z)
    ((he _).mpr (hem ▸ Set.finite_empty)) (fun x _ hx => (he _).mpr (by
      rw [extSucc]; exact ((he x).mp hx).insert _))
  obtain ⟨x,hx,hh⟩ := hbad
  obtain ⟨n,rfl⟩ := standard model O x hx ((he _).mp (h x hx))
  obtain ⟨ps,htr,_⟩ := (rep M R model O n).mp hh
  exact soundTrace model (.bot::ps) htr .bot (by simp) (fun _ => O.z)
