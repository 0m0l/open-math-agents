import OMAStatements.S_mo_426528
import Mathlib

-- Problem: mo-426528
-- Upstream: https://mathoverflow.net/questions/426528
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_426528
open OMA.S_mo_426528

variable {N : Nat}
abbrev V (n : Nat) := Fin n → ℤ
abbrev D := Nat → ℤ
def Eqns (w : List (Fin N × Fin N)) (a : Nat → Bool) (x : V N) (d : D) :=
  ∀ i u v, w[i]? = some (u,v) → a i = true → x v - x u = d i

def Good (E : V N → D → Prop) :=
  (∀ x, E x 0 → ∀ u v, x u = x v) ∧ (∀ d, ∃ x, E x d)

lemma same {w : List (Fin N × Fin N)} {a : Nat → Bool} {x : V N} {d : D}
    (h : Eqns w a x d) {u v t} (p : EdgeWalk w a u v t)
    (z : ∀ i ∈ t, d i = 0) : x u = x v := by
  induction p with
  | nil => rfl
  | @step u b v i t ha he _ ih =>
    have e := ih (fun j hj => z j (List.mem_cons_of_mem _ hj))
    have f := z i (by simp)
    rcases he with he | he <;> have := h i _ _ he ha <;> omega

lemma tree {w : List (Fin N × Fin N)} {a : Nat → Bool}
    (g : Good (Eqns w a)) : IsTree N w a := by
  classical
  constructor
  · intro u v
    let x : V N := fun b => if Reachable w a b v then 1 else 0
    have e : Eqns w a x 0 := by
      intro i b c he ha
      have r : Reachable w a b v ↔ Reachable w a c v := by
        constructor
        · rintro ⟨t,p⟩
          exact ⟨_, .step ha (.inr he) p⟩
        · rintro ⟨t,p⟩
          exact ⟨_, .step ha (.inl he) p⟩
      simp [x,r]
    have := g.1 x e u v
    have rv : Reachable w a v v := ⟨_, .nil _⟩
    simpa [x,rv] using this
  · intro u t ne nd p
    cases p with
    | nil => contradiction
    | @step _ b _ i t ha he p =>
      obtain ⟨x,h⟩ := g.2 (fun j => if i = j then 1 else 0)
      have e := same h p (by
        intro j hj
        exact if_neg (by rintro rfl; exact (List.nodup_cons.mp nd).1 hj))
      rcases he with he | he <;> have := h i _ _ he ha <;> simp [e] at this

def Bounded (P : ProofCircuit) :=
  ∀ c, P.kind c = .sw → P.swLeft c < P.wires.length ∧ P.swRight c < P.wires.length

def Valid (P : ProofCircuit) :=
  Bounded P ∧ ∀ s, Good (Eqns P.wires (wireActive P s))

lemma active (P : ProofCircuit) (s : Switching P) (i : Nat) :
    wireActive P s i = true ↔ ∀ c, P.kind c = .sw →
      i ≠ (if s c then P.swLeft c else P.swRight c) := by
  simp only [wireActive, List.all_eq_true, List.mem_finRange, forall_const]
  apply forall_congr'
  intro c
  cases P.kind c <;> cases s c <;> simp

lemma appendE (l r : List (Fin N × Fin N)) (a : Nat → Bool) (x : V N) (d : D) :
    Eqns (l ++ r) a x d ↔ Eqns l a x d ∧
      Eqns r (fun i => a (l.length+i)) x (fun i => d (l.length+i)) := by
  constructor
  · intro h
    constructor
    · intro i u v e
      exact h i u v (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]; exact e)
    · intro i u v e
      exact h _ u v (by rw [List.getElem?_append_right (by omega)]; simpa using e)
  · rintro ⟨hl,hr⟩ i u v e
    by_cases b : i < l.length
    · rw [List.getElem?_append_left b] at e
      exact hl _ _ _ e
    · rw [List.getElem?_append_right (by omega)] at e
      simpa [Nat.add_sub_of_le (Nat.le_of_not_gt b)] using hr _ _ _ e

lemma consE (u v : Fin N) (l : List (Fin N × Fin N)) (a : Nat → Bool) (x : V N) (d : D) :
    Eqns ((u,v)::l) a x d ↔ (a 0 = true → x v - x u = d 0) ∧
      Eqns l (fun i => a (i+1)) x (fun i => d (i+1)) := by
  constructor
  · exact fun h => ⟨h 0 u v rfl, fun i => h (i+1)⟩
  · rintro ⟨h,t⟩ (_|i) b c e
    · simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact h
    · exact t i b c e

lemma nilE (a : Nat → Bool) (x : V N) (d : D) : Eqns [] a x d := by
  intro i u v h
  simp at h

lemma mapE {M : Nat} (w : List (Fin N × Fin N)) (f : Fin N → Fin M)
    {a b : Nat → Bool} (x : V M) (d : D)
    (ha : ∀ i, i < w.length → (a i = true ↔ b i = true)) :
    Eqns (w.map fun e => (f e.1,f e.2)) a x d ↔ Eqns w b (x ∘ f) d := by
  constructor
  · intro h i u v e t
    exact h i _ _ (by simp [e]) ((ha i (List.getElem?_eq_some_iff.mp e).choose).mpr t)
  · intro h i u v e t
    rw [List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨⟨j,k⟩,r,q⟩ := e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    exact h _ _ _ r ((ha i (List.getElem?_eq_some_iff.mp r).choose).mp t)

def AllSw (P : ProofCircuit) (F : Fin P.numNodes → Nat → Nat → Prop) :=
  ∀ c, P.kind c = .sw → F c (P.swLeft c) (P.swRight c)

def Both (P Q R : ProofCircuit) (L : Fin P.numNodes → Fin R.numNodes)
    (J : Fin Q.numNodes → Fin R.numNodes) :=
  ∀ F, AllSw R F ↔ AllSw P (fun c => F (L c)) ∧
    AllSw Q (fun c i j => F (J c) (P.wires.length+i) (P.wires.length+j))

lemma shift {w : List (Fin N × Fin N)} {a x d} (h : Eqns w a x d) (k : ℤ) :
    Eqns w a (fun i => x i + k) d := by
  intro i u v e b
  have := h i u v e b
  dsimp
  omega

lemma combine {P Q R : ProofCircuit} {L : Fin P.numNodes → Fin R.numNodes}
    {J : Fin Q.numNodes → Fin R.numNodes} (p : Valid P) (q : Valid Q)
    (b : Both P Q R L J) (t : List (Fin R.numNodes × Fin R.numNodes))
    (w : R.wires = (P.wires.map fun e => (L e.1,L e.2)) ++
      ((Q.wires.map fun e => (J e.1,J e.2)) ++ t))
    (glue : ∀ (s : Switching P) (r : Switching Q),
      Good (fun x d => Eqns P.wires (wireActive P s) (x ∘ L) d ∧
        Eqns Q.wires (wireActive Q r) (x ∘ J) (fun i => d (P.wires.length+i)) ∧
        Eqns t (fun _ => true) x (fun i => d (P.wires.length+(Q.wires.length+i))))) :
    Valid R := by
  have bp := p.1
  have bq := q.1
  constructor
  · apply (b (fun _ i j => i < R.wires.length ∧ j < R.wires.length)).mpr
    rw [w]
    simp only [List.length_append,List.length_map,AllSw]
    constructor
    · intro c h
      have := bp c h
      omega
    · intro c h
      have := bq c h
      omega
  intro s
  have act (i : Nat) : wireActive R s i = true ↔
      wireActive P (s ∘ L) i = true ∧
      AllSw Q (fun c j k => i ≠ P.wires.length + (if s (J c) then j else k)) := by
    rw [active, active]
    simpa only [AllSw, Function.comp_apply, ← apply_ite (fun n => P.wires.length + n)] using
      b (fun c j k => i ≠ if s c then j else k)
  have past (i) (hi : P.wires.length ≤ i) : wireActive P (s ∘ L) i = true := by
    rw [active]
    intro c h
    have := bp c h
    split <;> omega
  have al (i) (hi : i < P.wires.length) :
      wireActive R s i = true ↔ wireActive P (s ∘ L) i = true := by
    rw [act]
    exact and_iff_left (fun _ _ => by omega)
  have ar (i) : wireActive R s (P.wires.length+i) = true ↔ wireActive Q (s ∘ J) i = true := by
    rw [act, and_iff_right (past _ (by omega)), active]
    simp [AllSw]
  have atail : (fun i => wireActive R s (P.wires.length+(Q.wires.length+i))) =
      fun _ => true := by
    funext i
    apply (ar _).mpr
    rw [active]
    intro c h
    have := bq c h
    split <;> omega
  rw [w]
  simp only [Good,appendE,List.length_map,mapE P.wires L _ _ al,
    mapE Q.wires J _ _ (fun i _ => ar i),atail]
  exact glue (s ∘ L) (s ∘ J)

lemma bothCut (P Q : ProofCircuit) (u : Fin P.numNodes) (v : Fin Q.numNodes) :
    Both P Q (cutCircuit P Q u v) liftLeft liftRight := by
  intro F
  constructor
  · intro h
    constructor
    · intro c hc
      simpa [cutCircuit, liftLeft, c.isLt] using
        h (liftLeft c) (by simp [cutCircuit,liftLeft,c.isLt,hc])
    · intro c hc
      simpa [cutCircuit,liftRight] using
        h (liftRight c) (by simp [cutCircuit,liftRight,hc])
  · rintro ⟨l,r⟩ ⟨i,hi⟩ h
    change i < P.numNodes + Q.numNodes at hi
    by_cases e : i < P.numNodes
    · simpa [cutCircuit,e,liftLeft] using l ⟨i,e⟩ (by simpa [cutCircuit,e] using h)
    · simpa [cutCircuit,e,liftRight,Nat.add_sub_of_le (Nat.le_of_not_gt e)] using
        r ⟨i-P.numNodes,by omega⟩ (by simpa [cutCircuit,e] using h)

variable {m n : Nat}
def merge (x : V m) (y : V n) : V (m+n) :=
  fun i => if h : i.val < m then x ⟨i.val,h⟩ else y ⟨i.val-m,by omega⟩

lemma cover (i : Fin (m+n)) : (∃ j : Fin m, i = liftLeft j) ∨
    (∃ j : Fin n, i = liftRight j) := by
  by_cases h : i.val < m
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  · exact .inr ⟨⟨i.val-m,by omega⟩,Fin.ext (by simp [liftRight]; omega)⟩

lemma cutV {P Q : ProofCircuit} (p : Valid P) (q : Valid Q)
    (u : Fin P.numNodes) (v : Fin Q.numNodes) : Valid (cutCircuit P Q u v) := by
  apply combine p q (bothCut P Q u v) [(liftLeft u,liftRight v)] (List.append_assoc ..)
  intro s r
  dsimp only [cutCircuit]
  simp only [Good,consE,nilE, and_true, true_implies,add_zero]
  constructor
  · rintro x ⟨l,h,e⟩
    have a := (p.2 s).1 _ l
    have b := (q.2 r).1 _ h
    change x (liftRight v) - x (liftLeft u) = 0 at e
    suffices z : ∀ i, x i = x (liftLeft u) from fun i j => (z i).trans (z j).symm
    intro i
    rcases cover i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact a j u
    · exact (b j v).trans (sub_eq_zero.mp e)
  · intro d
    obtain ⟨x,h⟩ := (p.2 s).2 d
    obtain ⟨y,k⟩ := (q.2 r).2 (fun i => d (P.wires.length+i))
    let c := d (P.wires.length+Q.wires.length) + x u - y v
    refine ⟨merge x (fun i => y i + c), ?_⟩
    refine ⟨?_,?_,?_⟩
    · simpa [Function.comp_def,merge,liftLeft] using h
    · simpa [Function.comp_def,merge,liftRight] using shift k c
    · simp [merge,liftLeft,liftRight,c]

def jl (i : Fin m) : Fin (m+n+1) := (liftLeft i : Fin (m+n)).castSucc
def jr (i : Fin n) : Fin (m+n+1) := (liftRight i : Fin (m+n)).castSucc

lemma bothJoin (P Q : ProofCircuit) (u : Fin P.numNodes) (v : Fin Q.numNodes) :
    Both P Q (joinNonSwCircuit P Q u v) jl jr := by
  intro F
  constructor
  · intro h
    constructor
    · intro c hc
      simpa [joinNonSwCircuit,jl,liftLeft,c.isLt] using
        h (jl c) (by simp [joinNonSwCircuit,jl,liftLeft,c.isLt,hc])
    · intro c hc
      simpa [joinNonSwCircuit,jr,liftRight,c.isLt] using
        h (jr c) (by simp [joinNonSwCircuit,jr,liftRight,c.isLt,hc])
  · rintro ⟨l,r⟩ ⟨i,hi⟩ h
    by_cases e : i < P.numNodes
    · simpa [joinNonSwCircuit,e,jl,liftLeft] using l ⟨i,e⟩ (by simpa [joinNonSwCircuit,e] using h)
    by_cases f : i < P.numNodes + Q.numNodes
    · simpa [joinNonSwCircuit,e,f,jr,liftRight,Nat.add_sub_of_le (Nat.le_of_not_gt e)] using
        r ⟨i-P.numNodes,by omega⟩ (by simpa [joinNonSwCircuit,e,f] using h)
    simp [joinNonSwCircuit,e,f] at h

lemma joinV {P Q : ProofCircuit} (p : Valid P) (q : Valid Q)
    (u : Fin P.numNodes) (v : Fin Q.numNodes) : Valid (joinNonSwCircuit P Q u v) := by
  let z := Fin.last (P.numNodes + Q.numNodes)
  apply combine p q (bothJoin P Q u v) [(jl u,z),(jr v,z)] (List.append_assoc ..)
  intro s r
  dsimp only [joinNonSwCircuit]
  simp only [Good,consE,nilE, and_true, true_implies,add_zero]
  constructor
  · rintro x ⟨l,h,e,f⟩
    have a := (p.2 s).1 _ l
    have b := (q.2 r).1 _ h
    suffices w : ∀ i, x i = x z from fun i j => (w i).trans (w j).symm
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rfl
    rcases cover j with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact (a k u).trans (sub_eq_zero.mp e).symm
    · exact (b k v).trans (sub_eq_zero.mp f).symm
  · intro d
    obtain ⟨x,h⟩ := (p.2 s).2 d
    obtain ⟨y,k⟩ := (q.2 r).2 (fun i => d (P.wires.length+i))
    let c := -d (P.wires.length+Q.wires.length) - x u
    let b := -d (P.wires.length+(Q.wires.length+1)) - y v
    refine ⟨Fin.snoc (merge (fun i => x i + c) (fun i => y i + b)) 0, ?_,?_,?_,?_⟩
    · simp only [Function.comp_def,jl,Fin.snoc_castSucc]
      simpa [merge,liftLeft] using shift h c
    · simp only [Function.comp_def,jr,Fin.snoc_castSucc]
      simpa [merge,liftRight] using shift k b
    · simp only [jl,Fin.snoc_castSucc]
      simp [z,merge,liftLeft,c]
    · simp only [jr,Fin.snoc_castSucc]
      simp [z,merge,liftRight,b]

lemma swV {P : ProofCircuit} (p : Valid P) (u v : Fin P.numNodes) :
    Valid (addSwCircuit P u v) := by
  let R := addSwCircuit P u v
  let z := Fin.last P.numNodes
  have splitR (F) : AllSw R F ↔ AllSw P (fun c => F c.castSucc) ∧
      F z P.wires.length (P.wires.length+1) := by
    constructor
    · intro h
      constructor
      · intro c hc
        simpa [R,addSwCircuit,c.isLt] using
          h c.castSucc (by simp [R,addSwCircuit,c.isLt,hc])
      · simpa [R,addSwCircuit,z] using h z (by simp [R,z,addSwCircuit])
    · rintro ⟨l,r⟩
      unfold AllSw
      refine Fin.lastCases ?_ (fun c => ?_)
      · simpa [R,addSwCircuit,z] using r
      · simpa [R,addSwCircuit,c.isLt] using l c
  constructor
  · apply (splitR (fun _ i j => i < R.wires.length ∧ j < R.wires.length)).mpr
    simp [R,addSwCircuit,AllSw]
    intro c h
    have := p.1 c h
    omega
  intro s
  let r : Switching P := fun i => s i.castSucc
  have act (i) : wireActive R s i = true ↔ wireActive P r i = true ∧
      i ≠ (if s z then P.wires.length else P.wires.length+1) := by
    rw [active, active]
    exact splitR (fun c j k => i ≠ if s c then j else k)
  have old (i) (hi : i < P.wires.length) : wireActive R s i = true ↔
      wireActive P r i = true := by
    rw [act]
    exact and_iff_left (by split <;> omega)
  have past (i) (hi : P.wires.length ≤ i) : wireActive P r i = true := by
    rw [active]
    intro c h
    have := p.1 c h
    split <;> omega
  have a := past P.wires.length le_rfl
  have b := past (P.wires.length+1) (by omega)
  change Good (Eqns ((P.wires.map fun e => (e.1.castSucc,e.2.castSucc)) ++
    [(u.castSucc,z),(v.castSucc,z)]) (wireActive R s))
  simp only [Good,appendE,List.length_map,mapE P.wires Fin.castSucc _ _ old,
    consE,nilE,and_true,add_zero,act,a,b,true_and]
  constructor
  · rintro x ⟨h,e,f⟩
    have t := (p.2 r).1 _ h
    suffices w : ∀ i, x i = x z from fun i j => (w i).trans (w j).symm
    refine Fin.lastCases rfl (fun i => ?_)
    cases k : s z
    · exact (t i u).trans (sub_eq_zero.mp (e (by simp [k]))).symm
    · exact (t i v).trans (sub_eq_zero.mp (f (by simp [k]))).symm
  · intro d
    obtain ⟨x,h⟩ := (p.2 r).2 d
    refine ⟨Fin.snoc x (if s z then d (P.wires.length+1) + x v else
      d P.wires.length + x u), ?_,?_⟩
    · simpa [Function.comp_def] using h
    · cases k : s z <;> simp [k,z] at *

lemma atomic (i o) : Valid (compTwoSided i o).circuit := by
  constructor
  · intro c h
    contradiction
  intro s
  constructor
  · intro x _ u v
    exact congrArg x (Subsingleton.elim (α := Fin 1) u v)
  · exact fun _ => ⟨0,nilE _ _ _⟩

lemma sound {P} (d : NonPlanarDeriv P) : Valid P.circuit := by
  induction d with
  | comp i o => exact atomic i o
  | tensorI _ _ _ _ a _ _ b _ _ _ l r
  | parE _ _ _ _ a _ _ b _ _ _ l r => exact joinV l r a.node b.node
  | parI _ _ _ _ a b _ _ h
  | tensorE _ _ _ _ a b _ _ h => exact swV h a.node b.node
  | cut _ _ _ _ a _ _ b _ _ _ l r => exact cutV l r a.node b.node

noncomputable def embed {P} (d : PlanarDeriv P) : NonPlanarDeriv P := by
  induction d with
  | comp i o => exact .comp i o
  | tensorI _ _ l a b r h k n x y =>
    simpa using NonPlanarDeriv.tensorI x y l [] a [] r b h k n
  | parE _ _ l a b r h k n x y =>
    simpa using NonPlanarDeriv.parE x y l [] a [] r b h k n
  | parI _ l r a b h n x =>
    simpa using NonPlanarDeriv.parI x l [] r a b (by simpa using h) n
  | tensorE _ l r a b h n x =>
    simpa using NonPlanarDeriv.tensorE x l [] r a b (by simpa using h) n
  | cutLR _ _ l a b r h k e x y =>
    simpa [cutCircuit] using NonPlanarDeriv.cut x y l [] a [] r b h k e
  | cutRL _ _ a r l b h k e x y =>
    simpa [cutCircuit] using NonPlanarDeriv.cut x y [] r a l [] b h k e
  | cutTop _ _ a l r b h k e x y =>
    simpa [cutCircuit] using NonPlanarDeriv.cut x y [] [] a l r b h k e
  | cutBot _ _ l r a b h k e x y =>
    simpa [cutCircuit] using NonPlanarDeriv.cut x y l r a [] [] b h k e

lemma pos {P} (d : PlanarDeriv P) : 0 < P.circuit.numNodes := by
  induction d <;> simp only [compTwoSided,cutCircuit,joinNonSwCircuit,addSwCircuit] <;> omega

lemma one {P} (d : PlanarDeriv P) (h : P.circuit.numNodes = 1) :
    ∃ i o, P = compTwoSided i o := by
  cases d with
  | comp i o => exact ⟨i,o,rfl⟩
  | parI x _ _ _ _ _ _ | tensorE x _ _ _ _ _ _ =>
    have := pos x
    simp only [addSwCircuit] at h
    omega
  | tensorI x y _ _ _ _ _ _ _ | parE x y _ _ _ _ _ _ _ =>
    have := pos x
    simp only [joinNonSwCircuit] at h
    omega
  | cutLR x y _ _ _ _ _ _ _ | cutRL x y _ _ _ _ _ _ _ 
  | cutTop x y _ _ _ _ _ _ _ | cutBot x y _ _ _ _ _ _ _ =>
    have := pos x
    have := pos y
    simp only [cutCircuit] at h
    omega

def Sigs (P Q : TwoSidedCircuit) :=
  ∃ i j : Fin (P.circuit.numNodes + Q.circuit.numNodes), i ≠ j ∧
    cutCompSig P.compIn Q.compIn i = [0] ∧ cutCompSig P.compOut Q.compOut i = [1,2,3] ∧
    cutCompSig P.compIn Q.compIn j = [4,2,5] ∧ cutCompSig P.compOut Q.compOut j = [6]

lemma noCut {P Q} (x : PlanarDeriv P) (y : PlanarDeriv Q)
    (a : PortRef P.circuit.numNodes) (b : PortRef Q.circuit.numNodes)
    (e : a.label = b.label) (sz : P.circuit.numNodes + Q.circuit.numNodes = 2)
    (sg : Sigs P Q) (ma : a ∈ P.outputs) (mb : b ∈ Q.inputs)
    (side : P.outputs.getLast? = some a ∨ P.outputs.head? = some a ∨ Q.inputs = [b]) :
    False := by
  have := pos x
  have := pos y
  obtain ⟨i,o,rfl⟩ := one x (by omega)
  obtain ⟨j,t,rfl⟩ := one y (by simp only [compTwoSided] at sz; omega)
  simp [Sigs,compTwoSided,Fin.exists_fin_succ,cutCompSig] at sg
  dsimp only [compTwoSided] at a b
  rcases sg with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · simp [compTwoSided] at side mb
    rcases side with rfl | rfl <;> rcases List.mem_cons.mp mb with rfl | m <;> try contradiction
    all_goals rcases List.mem_cons.mp m with rfl | t <;> try contradiction
    all_goals
      have := List.mem_singleton.mp t
      subst b
      contradiction
  · simp [compTwoSided] at ma mb
    have := List.mem_singleton.mp ma
    have := List.mem_singleton.mp mb
    subst a b
    contradiction

lemma impossible {P} (d : PlanarDeriv P) (h : RealizesTarget P) : False := by
  obtain ⟨sz,k,_,sg⟩ := h
  cases d with
  | comp _ _ => contradiction
  | tensorI x y _ _ _ _ _ _ _ | parE x y _ _ _ _ _ _ _ =>
    have := pos x
    have := pos y
    simp only [joinNonSwCircuit] at sz
    omega
  | @parI P _ _ _ _ _ _ _ | @tensorE P _ _ _ _ _ _ _ =>
    have := k (Fin.last P.circuit.numNodes)
    simp [addSwCircuit] at this
  | cutLR x y _ a b _ l r e | cutRL x y a _ _ b l r e 
  | cutTop x y a _ _ b l r e | cutBot x y _ _ a b l r e =>
    apply noCut x y a b e sz sg <;> simp [l,r]

lemma witness : NetCriterion empireWitness := by
  intro s
  apply tree
  change Good (Eqns (N := 4) [(0,1),(2,1),(1,3),(2,3),(0,2)] (wireActive empireWitness s))
  have act (i : Nat) : wireActive empireWitness s i = true ↔
      i ≠ (if s (1 : Fin 4) then 0 else 1) ∧ i ≠ (if s (3 : Fin 4) then 2 else 3) := by
    rw [active]
    change (∀ c : Fin 4, _ ) ↔ _
    simp [Fin.forall_fin_succ,empireWitness]
  simp only [Good,consE,nilE,and_true,act]
  constructor
  · intro x h
    suffices w : ∀ i, x i = x 0 from fun i j => (w i).trans (w j).symm
    intro i
    have vals : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    cases a : s (1 : Fin 4) <;> cases b : s (3 : Fin 4) <;>
      simp [a,b,sub_eq_zero] at h <;> rcases vals i with rfl | rfl | rfl | rfl <;> omega
  · intro d
    let y := if s (1 : Fin 4) then d 1 + d 4 else d 0
    let z := if s (3 : Fin 4) then d 3 + d 4 else d 2 + y
    refine ⟨![0,y,d 4,z],?_⟩
    cases a : s (1 : Fin 4) <;> cases b : s (3 : Fin 4) <;> simp [z,y,a,b]

lemma exampleD : Nonempty (NonPlanarDeriv planarCounterex) := by
  exact ⟨NonPlanarDeriv.cut (.comp [0] [1,2,3]) (.comp [4,2,5] [6])
    [⟨1,⟨0,by decide⟩⟩] [⟨3,⟨0,by decide⟩⟩] ⟨2,⟨0,by decide⟩⟩
    [⟨4,⟨0,by decide⟩⟩] [⟨5,⟨0,by decide⟩⟩] ⟨2,⟨0,by decide⟩⟩ rfl rfl rfl⟩

lemma outside : ¬ SwitchingEmpire empireWitness ⟨1,by decide⟩ ⟨3,by decide⟩ := by
  intro h
  obtain ⟨t,p⟩ := h (fun _ => false)
  let x : V 4 := ![0,0,0,1]
  have e : Eqns (N := 4) [(0,1),(2,1),(1,3),(2,3),(0,2)]
      (fun i => wireActive empireWitness (fun _ => false) i && decide (i ≠ 2)) x 0 := by
    simp only [consE,nilE,and_true]
    decide
  have := same e p (by simp)
  change (0 : ℤ) = 1 at this
  omega

lemma forgetWalk {w : List (Fin N × Fin N)} {a b : Nat → Bool} {u v t}
    (h : EdgeWalk w (fun i => a i && b i) u v t) : EdgeWalk w b u v t := by
  induction h with
  | nil => exact .nil _
  | step h e _ ih => exact .step (Bool.and_eq_true _ _ |>.mp h).2 e ih

end OMA.Aux_mo_426528

open OMA.S_mo_426528 OMA.Aux_mo_426528

theorem OMA.solution : type_of% @OMA.S_mo_426528.main := by
  have net (P : TwoSidedCircuit) (h : Nonempty (NonPlanarDeriv P)) : NetCriterion P.circuit :=
    fun s => tree ((sound h.some).2 s)
  refine ⟨?_,⟨witness,rfl,?_,outside⟩,fun _ h => ⟨embed h.some⟩,net,
    net _ exampleD,?_,exampleD,fun _ h d => impossible d.some h⟩
  · intro P c
    refine ⟨fun _ => ⟨_,.nil _⟩,?_,fun _ _ h v hv s => h s v hv⟩
    intro v h
    obtain ⟨t,p⟩ := h (fun _ => false)
    exact ⟨t,forgetWalk p⟩
  · exact ⟨[1,3],.step (v := ⟨2,by decide⟩) (by decide) (.inr rfl)
      (.step (by decide) (.inl rfl) (.nil _))⟩
  · refine ⟨rfl,?_,rfl,⟨0,by decide⟩,⟨1,by decide⟩,by decide,rfl,rfl,rfl,rfl⟩
    decide
