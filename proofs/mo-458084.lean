import OMAStatements.S_mo_458084

open OMA.S_mo_458084

namespace OMA.P_mo_458084

inductive Obj : Type 1
  | atom : Ordinal.{0} → Obj
  | node (α : Type) (f : α → Obj) : Obj

def idx : Obj → Type
  | .atom _ => Empty
  | .node α _ => α

def child : (o : Obj) → idx o → Obj
  | .atom _, i => Empty.elim i
  | .node _ f, i => f i

def E (z a : Obj) : Prop := ∃ i : idx a, child a i = z

noncomputable def C : Obj → Obj
  | .atom a => .atom a
  | .node α f => by
    classical
    exact if h : Nonempty α then f (Classical.choice h) else .node α f

def step (o : Obj) : Obj := .node (Option (idx o)) (fun i => i.elim o (child o))

def num : ℕ → Obj
  | 0 => .node Empty Empty.elim
  | n+1 => step (num n)

@[simp] theorem enode (z : Obj) (α : Type) (f : α → Obj) :
    E z (.node α f) ↔ ∃ i, f i = z := Iff.rfl

@[simp] theorem eatom (z : Obj) (t : Ordinal.{0}) : ¬ E z (.atom t) :=
  fun ⟨i, _⟩ => Empty.elim i

theorem acc (a : Obj) : Acc E a := by
  induction a with
  | atom a => exact Acc.intro _ (fun y h => (eatom y a h).elim)
  | node α f ih =>
    refine Acc.intro _ ?_
    rintro y ⟨i, rfl⟩
    exact ih i

theorem model : Models E C := by
  classical
  constructor
  · exact ⟨.atom 0, fun z => eatom z 0⟩
  · intro x y
    refine ⟨.node Bool (fun b => if b then x else y), ?_⟩
    intro z
    simp only [enode]
    constructor
    · rintro ⟨b, rfl⟩
      cases b <;> simp
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  · intro a
    refine ⟨.node (Σ i : idx a, idx (child a i)) (fun i => child (child a i.1) i.2), ?_⟩
    intro z
    simp only [enode]
    constructor
    · rintro ⟨⟨i,j⟩, h⟩
      exact ⟨child a i, ⟨i,rfl⟩, ⟨j,h⟩⟩
    · rintro ⟨_, ⟨i,rfl⟩, ⟨j,h⟩⟩
      exact ⟨⟨i,j⟩,h⟩
  · refine ⟨.node ℕ num, ⟨num 0, ⟨(0 : ℕ),rfl⟩, ?_⟩, ?_⟩
    · rintro z ⟨i,h⟩
      exact Empty.elim i
    · rintro x ⟨n,rfl⟩
      change ℕ at n
      refine ⟨num (n+1), ⟨n+1,rfl⟩, fun z => ?_⟩
      change E z (step (num n)) ↔ _
      simp only [step,enode]
      constructor
      · rintro ⟨i,rfl⟩
        cases i with
        | none => exact Or.inr rfl
        | some j => exact Or.inl ⟨j,rfl⟩
      · rintro (⟨i,h⟩ | rfl)
        · exact ⟨some i,h⟩
        · exact ⟨none,rfl⟩
  · intro a h
    obtain ⟨x,hx,hmin⟩ := (show WellFounded E from ⟨acc⟩).has_min {x | E x a} h
    exact ⟨x,hx,fun z hz hza => hmin z hza hz⟩
  · intro n p v a
    refine ⟨.node {i : idx a // p.eval E C (Fin.cons (child a i) v)} (fun i => child a i.1), ?_⟩
    intro z
    constructor
    · rintro ⟨⟨i,hi⟩,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  · intro n p v a
    dsimp only
    intro h
    choose f hf using fun i : idx a => h (child a i) ⟨i,rfl⟩
    refine ⟨.node (idx a) f, ?_⟩
    rintro x ⟨i,rfl⟩
    exact ⟨f i,⟨i,rfl⟩,hf i⟩
  · intro a
    refine ⟨.node (idx a → Prop) (fun P => .node {i : idx a // P i} (fun i => child a i.1)), ?_⟩
    intro s hs
    refine ⟨_, ⟨fun i => E (child a i) s,rfl⟩, ?_⟩
    intro z
    constructor
    · rintro ⟨⟨i,hi⟩,rfl⟩
      exact hi
    · intro hz
      obtain ⟨i,rfl⟩ := hs z hz
      exact ⟨⟨i,hz⟩,rfl⟩
  · intro a h
    cases a with
    | atom t => obtain ⟨x,hx⟩ := h; exact (eatom x t hx).elim
    | node α f =>
      obtain ⟨x,i,rfl⟩ := h
      have hα : Nonempty α := ⟨i⟩
      simp only [C,dif_pos hα]
      exact ⟨Classical.choice hα,rfl⟩
  · intro a h
    cases a with
    | atom => rfl
    | node α f =>
      have hn : ¬ Nonempty α := fun ⟨i⟩ => h (f i) ⟨i,rfl⟩
      simp [C,hn]

def map (g : Ordinal.{0} → Ordinal.{0}) : Obj → Obj
  | .atom a => .atom (g a)
  | .node α f => .node α (fun i => map g (f i))

theorem map_inv (g : Ordinal.{0} ≃ Ordinal.{0}) (o : Obj) :
    map g.symm (map g o) = o := by
  induction o with
  | atom a => simp [map]
  | node α f ih => simp only [map]; congr; funext i; exact ih i

theorem map_inj (g : Ordinal.{0} ≃ Ordinal.{0}) :
    Function.Injective (map g) :=
  fun x y h => by simpa only [map_inv] using congrArg (map g.symm) h

theorem map_surj (g : Ordinal.{0} ≃ Ordinal.{0}) :
    Function.Surjective (map g) := fun o => ⟨map g.symm o, map_inv g.symm o⟩

theorem map_mem (g : Ordinal.{0} ≃ Ordinal.{0}) (x y : Obj) :
    E (map g x) (map g y) ↔ E x y := by
  cases y <;> simp [map, map_inj g |>.eq_iff]

theorem map_C (g : Ordinal.{0} ≃ Ordinal.{0}) (o : Obj) :
    C (map g o) = map g (C o) := by
  cases o with
  | atom => rfl
  | node α f => by_cases h : Nonempty α <;> simp [C,map,h]

theorem term_map (g : Ordinal.{0} ≃ Ordinal.{0}) {n} (t : Term n) (v : Fin n → Obj) :
    t.eval C (map g ∘ v) = map g (t.eval C v) := by
  induction t with
  | var => rfl
  | choose t ih => simp only [Term.eval,ih,map_C]

theorem form_map (g : Ordinal.{0} ≃ Ordinal.{0}) {n} (p : Formula n) (v : Fin n → Obj) :
    p.eval E C (map g ∘ v) ↔ p.eval E C v := by
  induction p with
  | falsum => rfl
  | eq s t => simp only [Formula.eval,term_map,(map_inj g).eq_iff]
  | mem s t => simp only [Formula.eval,term_map,map_mem]
  | imp p q hp hq => simp only [Formula.eval,hp,hq]
  | all p ih =>
    simp only [Formula.eval]
    have h (x : Obj) : Fin.cons (map g x) (map g ∘ v) = map g ∘ Fin.cons x v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
    constructor
    · intro H x
      rw [← ih (Fin.cons x v), ← h]
      exact H _
    · intro H x
      obtain ⟨y,rfl⟩ := map_surj g x
      rw [h,ih]
      exact H y

noncomputable def sw (a b : Ordinal.{0}) : Ordinal.{0} ≃ Ordinal.{0} := by
  classical
  exact Equiv.swap a b

theorem bounded (o : Obj) : ∃ t : Ordinal.{0}, ∀ a b, t < a → t < b → map (sw a b) o = o := by
  classical
  induction o with
  | atom t =>
    exact ⟨t,fun a b ha hb => congrArg Obj.atom (Equiv.swap_apply_of_ne_of_ne ha.ne hb.ne)⟩
  | node α f ih =>
    choose t ht using ih
    refine ⟨⨆ i, t i, fun a b ha hb => ?_⟩
    simp only [map]
    congr
    funext i
    exact ht i a b ((Ordinal.le_iSup t i).trans_lt ha) ((Ordinal.le_iSup t i).trans_lt hb)

end OMA.P_mo_458084

open OMA.P_mo_458084

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458084.main) := by
  classical
  intro H
  obtain ⟨n,p,v,hirr,htrans,htotal,_⟩ := H Obj E C model
  choose t ht using fun i => bounded (v i)
  let a : Ordinal.{0} := (⨆ i, t i) + 1
  let b : Ordinal.{0} := a + 1
  have hab : a < b := by simp [b]
  have hfix (i : Fin n) : map (sw a b) (v i) = v i :=
    ht i a b ((Ordinal.le_iSup t i).trans_lt (by simp [a])) ((Ordinal.le_iSup t i).trans_lt ((by simp [a] : (⨆ i, t i) < a).trans hab))
  let x := Obj.atom a
  let y := Obj.atom b
  have hxy : x ≠ y := fun h => hab.ne (Obj.atom.inj h)
  have hx : map (sw a b) x = y := congrArg Obj.atom (Equiv.swap_apply_left a b)
  have hy : map (sw a b) y = x := congrArg Obj.atom (Equiv.swap_apply_right a b)
  have hv : map (sw a b) ∘ Fin.cons x (Fin.cons y v) = Fin.cons y (Fin.cons x v) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simpa [Function.comp_def] using hx
    · simpa [Function.comp_def] using hy
    · simpa [Function.comp_def] using hfix k
  have hs := form_map (sw a b) p (Fin.cons x (Fin.cons y v))
  rw [hv] at hs
  rcases htotal x y hxy with h | h
  · exact hirr x (htrans x y x h (hs.mpr h))
  · exact hirr x (htrans x y x (hs.mp h) h)
