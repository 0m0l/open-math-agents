import OMAStatements.S_mo_153957

open OMA.S_mo_153957

namespace Quadratic

abbrev V := K × K
abbrev M : HomFamily Unit := fun _ _ => ModuleCat.of K V

def grade : Grading M := fun _ _ d => if d = 1 then ⊤ else ⊥

lemma internal (X Y : Unit) : DirectSum.IsInternal (grade X Y) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    by_cases h : i = 1
    · subst i
      have hz : (⨆ j, ⨆ _ : j ≠ (1 : ℤ), grade X Y j) ≤ ⊥ := by
        exact iSup_le fun j => iSup_le fun hj => by simp [grade, hj]
      exact Disjoint.mono_right hz disjoint_bot_right
    · simp [grade, h]
  · exact top_unique (le_iSup_of_le 1 (by simp [grade]))

abbrev C : AInfCat where
  Obj := Unit
  hom := M
  grade := grade
  internal := internal
  m := fun _ => 0
  linear := by
    constructor
    · intros
      rfl
    · intros
      simp
  uncurved := fun _ => rfl
  degree := by
    intros X Y w d hw
    exact Submodule.zero_mem _
  stasheff := by
    intros X Y w
    simp [Taylor.insert]

def op (a b c : K) : Taylor M M id
  | _, _, .nil _ => 0
  | _, _, .cons x (.nil _) => (a * (x : V).1, b * (x : V).2)
  | _, _, .cons x (.cons y (.nil _)) => (c * (x : V).1 * (y : V).2, 0)
  | _, _, .cons _ (.cons _ (.cons _ _)) => 0

lemma linear (a b c : K) : Taylor.linear (op a b c) := by
  constructor
  · intro X Y w
    cases w with
    | nil => simp [Word.hasZero]
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [Word.hasZero, or_false]
        rintro rfl
        simp [op]
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [Word.hasZero, or_false]
          rintro (rfl | rfl) <;> simp [op]
        | cons => simp [op]
  · intro A X Y B p q x y t
    cases p with
    | nil =>
      cases q with
      | nil =>
        simp [Word.append, op, mul_add, mul_left_comm]
      | cons z zs =>
        cases zs with
        | nil =>
          simp [Word.append, op, mul_add, mul_comm, mul_left_comm]
        | cons => simp [Word.append, op]
    | cons z zs =>
      cases zs with
      | nil =>
        cases q with
        | nil =>
          simp [Word.append, op, mul_add, mul_comm, mul_left_comm]
        | cons => simp [Word.append, op]
      | cons u us => cases us <;> simp [Word.append, op]

lemma graded {X Y : Unit} {w : Word M X Y} {d : ℤ}
    (h : w.Graded grade d) (hn : ¬ w.hasZero) : d = w.length := by
  induction h with
  | nil => rfl
  | @cons X Y Z d e x xs hx hs ih =>
    simp only [Word.hasZero, not_or] at hn
    have hd : d = 1 := by
      by_contra hne
      exact hn.1 (by simpa [grade, hne] using hx)
    simp [Word.length, hd, ih hn.2, add_comm]

lemma inserted {X Y : Unit} (w : Word M X Y) :
    ∀ v ∈ w.insertTerms (fun _ => 0), v.hasZero := by
  induction w with
  | nil => simp [Word.insertTerms]
  | cons x xs ih =>
    intro v hv
    rw [Word.insertTerms, List.mem_append] at hv
    rcases hv with h | h
    · obtain ⟨⟨Z,p,q⟩, _, rfl⟩ := List.mem_map.mp h
      exact Or.inl rfl
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact Or.inr (ih u hu)

lemma insert_zero {B : AInfCat} {f : Unit → B.Obj} (F : Taylor M B.hom f)
    (h : F.linear) {X Y : Unit} (w : Word M X Y) :
    Taylor.insert F (fun _ => 0) w = 0 := by
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact h.1 v (inserted w v hv)

def functor (a b c : K) : AInfFunctor C C where
  obj := id
  map := op a b c
  linear := linear a b c
  uncurved := fun _ => rfl
  degree := by
    intro X Y w d hw
    change op a b c w ∈ grade X Y (d + 1 - (w.length : ℤ))
    by_cases h : w.hasZero
    · have he : op a b c w = (0 : V) := (linear a b c).1 w h
      rw [he]
      exact Submodule.zero_mem _
    · have hd : d = (w.length : ℤ) := graded hw h
      rw [hd, show (w.length : ℤ) + 1 - w.length = 1 by omega]
      simp [grade]
  commutes := by
    intro X Y w
    exact (show Taylor.convolve C.m (op a b c) w = 0 by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
      rfl).trans
        (insert_zero (B := C) (op a b c) (linear a b c) w).symm

section
variable {O P Q : Type} {D : HomFamily O} {N : HomFamily P} {L : HomFamily Q}
  {f : O → P} {g : P → Q}

lemma conv_zero (G : Taylor N L g) (F : Taylor D N f) (hn : G.uncurved)
    (hc : ∀ {X Y Z : O} (u : Word D X Y) (q : Word D Y Z) (n : ℕ)
      (v : Word N (f Y) (f Z)), v ∈ q.expand F n → G (.cons (F u) v) = 0)
    {X Y} (w : Word D X Y) : Taylor.convolve G F w = 0 := by
  cases w with
  | nil => simp [Taylor.convolve, Word.expand, Word.length, hn _]
  | cons x xs =>
    unfold Taylor.convolve
    rw [Word.length, Word.expand]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    obtain ⟨⟨Z,p,q⟩, _, hq⟩ := List.mem_flatMap.mp hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    exact hc (.cons x p) q _ t ht

lemma conv_const (G : Taylor N L g) (h : G.linear) (hn : G.uncurved)
    {X Y} (w : Word D X Y) :
    Taylor.convolve G (f := f) (fun _ => 0) w = 0 := by
  apply conv_zero G _ hn
  intros
  exact h.1 _ (Or.inl rfl)

end

def constF (E : AInfCat) (e : E.Obj) : AInfFunctor C E where
  obj := fun _ => e
  map := fun _ => 0
  linear := by
    constructor
    · intros
      rfl
    · intros
      simp
  uncurved := fun _ => rfl
  degree := by
    intro X Y w d hw
    exact Submodule.zero_mem _
  commutes := by
    intro X Y w
    exact (conv_const (f := fun _ => e) E.m E.linear E.uncurved w).trans (by
      symm
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
      rfl)

lemma op_axis (a b : K) (h : a = 0 ∨ b = 0)
    {X Y Z : Unit} (u : Word M X Y) (v : Word M Y Z) :
    (op a b 0 u : V).1 * (op a b 0 v : V).2 = 0 := by
  rcases h with rfl | rfl
  · apply mul_eq_zero_of_left
    cases u with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => simp [op]
      | cons y ys => cases ys <;> simp [op]
  · apply mul_eq_zero_of_right
    cases v with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => simp [op]
      | cons y ys => cases ys <;> simp [op]

lemma vanish (a b : K) (h : a = 0 ∨ b = 0) {X Y : Unit} (w : Word M X Y) :
    Taylor.convolve (op 0 0 1) (op a b 0) w = 0 := by
  apply conv_zero _ _ (fun _ => rfl)
  intro X Y Z u q n v hv
  cases q with
  | nil =>
    simp [Word.expand] at hv
    subst v
    simp [op]
  | cons x xs =>
    cases n with
    | zero => simp [Word.expand] at hv
    | succ n =>
      rw [Word.expand] at hv
      obtain ⟨⟨T,p,q⟩, _, hm⟩ := List.mem_flatMap.mp hv
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      cases t with
      | nil =>
        change ((1 : K) * (op a b 0 u : V).1 * (op a b 0 (.cons x p) : V).2, (0 : K)) = (0 : V)
        rw [one_mul, op_axis a b h]
        rfl
      | cons => rfl

abbrev F := functor 0 0 1
abbrev G := constF C ()

lemma agrees (a b : K) (h : a = 0 ∨ b = 0) :
    F.toTaylorData.comp (functor a b 0).toTaylorData =
    G.toTaylorData.comp (functor a b 0).toTaylorData := by
  unfold TaylorData.comp
  congr 1
  funext X Y w
  exact (vanish a b h w).trans (by
    symm
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
    rfl)

lemma comp_const {E : AInfCat} (i : AInfFunctor E C) (e : E.Obj) :
    i.toTaylorData.comp (constF E e).toTaylorData = G.toTaylorData := by
  unfold TaylorData.comp G constF
  congr 1
  funext X Y w
  exact conv_const (f := fun _ => e) i.map i.linear i.uncurved w

lemma eval_eq {A : AInfCat} {s t : TaylorData A C} (h : s = t)
    {X Y : A.Obj} (w : Word A.hom X Y) : (s.map w : V) = (t.map w : V) :=
  congrArg (fun z : TaylorData A C => (z.map w : V)) h

lemma obstruction {E : AInfCat} (i : AInfFunctor E C)
    (hi : F.toTaylorData.comp i.toTaylorData = G.toTaylorData.comp i.toTaylorData)
    {e : E.Obj} (x y : E.hom e e) :
    (i.map (.cons x (.nil e)) : V).1 * (i.map (.cons y (.nil e)) : V).2 = 0 := by
  have he := eval_eq hi (.cons x (.cons y (.nil e)))
  simpa [F, G, functor, constF, TaylorData.comp, Taylor.convolve,
    Word.length, Word.expand, Word.splits, op] using he

lemma lift_value {E : AInfCat} (i : AInfFunctor E C) (a b : K) (k : AInfFunctor C E)
    (hk : i.toTaylorData.comp k.toTaylorData = (functor a b 0).toTaylorData) :
    ∃ x : E.hom (k.obj ()) (k.obj ()), (i.map (.cons x (.nil _)) : V) = (a,b) := by
  let w : Word M () () := .cons ((1 : K), (1 : K)) (.nil ())
  refine ⟨k.map w, ?_⟩
  have he := eval_eq hk w
  simpa [w, functor, TaylorData.comp, Taylor.convolve, Word.length,
    Word.expand, Word.splits, op] using he

lemma impossible (h : HasEqualizer aInfData (A := C) (B := C) F G) : False := by
  obtain ⟨E,i,hi,hu⟩ := h
  change AInfCat at E
  change AInfFunctor E C at i
  change ∀ (T : AInfCat) (j : AInfFunctor T C),
    F.toTaylorData.comp j.toTaylorData = G.toTaylorData.comp j.toTaylorData →
    ∃! k : AInfFunctor T E, i.toTaylorData.comp k.toTaylorData = j.toTaylorData at hu
  have uniq (e e' : E.Obj) : e = e' := by
    have hh := hu C G ((comp_const F ()).trans (comp_const G ()).symm)
    have he := hh.unique (comp_const i e) (comp_const i e')
    exact congrArg (fun k : AInfFunctor C E => k.obj ()) he
  obtain ⟨k,hk,_⟩ := hu C (functor 1 0 0) (agrees 1 0 (Or.inr rfl))
  obtain ⟨l,hl,_⟩ := hu C (functor 0 1 0) (agrees 0 1 (Or.inl rfl))
  obtain ⟨x,hx⟩ := lift_value i 1 0 k hk
  have hy := lift_value i 0 1 l hl
  rw [uniq (l.obj ()) (k.obj ())] at hy
  obtain ⟨y,hy⟩ := hy
  have hz := obstruction i hi x y
  rw [hx, hy] at hz
  simp at hz

end Quadratic

open Quadratic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153957.main) := by
  intro h
  exact impossible (h.2.2.1.2 (A := C) (B := C) F G)
