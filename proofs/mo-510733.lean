import OMAStatements.S_mo_510733
/-
MO 510733, Conjecture 1. Credit for the mathematics and original Lean proof:
Geir Barstein, The Arithmetic Structure of Friedman's TREE Function (2026),
https://hexagonmath.org/2612.03285v1, Corollary 8.1 and section 9.
Uppercase-TREE-proof 1.0.0-rc1, https://tree-arithmetic-barstein.barstein.chatgpt.site/
revision 9ee5e48e06eb868be19577b70ce8b858c5b86f43, Apache License 2.0.
Port and comparison by @zebramaster with Codex. Adapted to Lean 4.33.1,
combined modules, pruned unused declarations, shortened names and formatting,
replaced unsupported attributes and options and repaired affected proofs.

Reading guide. TR1.RT represents trees by finite meet tables. ST1.TREE
maximizes the length of a bad sequence. The arithmetic argument reduces
the game by exchanges to restricted games and derives nontrivial factors
in AllTreeArithmetic.composite. Connect510733.tree_eq compares the two
definitions for all colour counts. The upper bound encodes recursive trees
as tables, reflecting embeddings. For the lower bound we decode a maximum
sequence without increasing sizes and transport embeddings back to tables.
-/

section

namespace TR1 -- TreeResearch
structure RT (q:Nat) where
 n:Nat
 nonempty:0 < n
 col1:Fin n→Fin q
 meet:Fin n→Fin n→Fin n
 idem:∀x,meet x x=x
 comm:∀x y,meet x y=meet y x
 assoc:∀x y z,meet (meet x y) z=meet x (meet y z)
 ancestorsLinear:∀x y z,meet x z=x→ meet y z=y→
  meet x y=x∨meet y x=y
structure EmbT {q:Nat} (s t:RT q) where
 f:Fin s.n→Fin t.n
 inj:∀{x y},f x=f y→ x=y
 label:∀x,t.col1 (f x)=s.col1 x
 infimum:∀x y,f (s.meet x y)=t.meet (f x) (f y)
def EmbT.comp {q:Nat} {a b c:RT q}
  (g:EmbT b c) (h:EmbT a b):EmbT a c where
 f x:=g.f (h.f x)
 inj eq:=h.inj (g.inj eq)
 label x:=(g.label (h.f x)).trans (h.label x)
 infimum x y:=(congrArg g.f (h.infimum x y)).trans (g.infimum (h.f x) (h.f y))
def Legal {α:Type} (le:α→α→Prop) (weight:α→Nat):Nat→List α→Prop
 | _,[]=>True
 | k,x::xs=>weight x ≤ k∧(∀y ∈ xs,¬ le x y)∧Legal le weight (k+1) xs
def TL {q:Nat} (k:Nat) (xs:List (RT q)):Prop:=
 Legal (fun s t=>Nonempty (EmbT s t)) RT.n k xs
def IsTREE (q n:Nat):Prop:=
 (∃xs:List (RT q),TL 1 xs∧xs.length=n)∧
 (∀xs:List (RT q),TL 1 xs→ xs.length ≤ n)
variable {α:Type} {le:α→α→Prop} {w:α→Nat}
lemma relax {k j:Nat} {xs:List α} (h:Legal le w k xs) (hk:k ≤ j):
  Legal le w j xs:=by
 induction xs generalizing k j with
 | nil=>trivial
 | cons a xs ih=>
  obtain ⟨ha,bad,tail⟩:=h
  exact ⟨Nat.le_trans ha hk,bad,ih tail (by omega)⟩
lemma tra {β:Type} {le':β→β→Prop} {w':β→Nat} (f:α→β)
  (reflects:∀{x y},le' (f x) (f y)→ le x y)
  (weight:∀x,w' (f x) ≤ w x) {k:Nat} {xs:List α} (h:Legal le w k xs):
  Legal le' w' k (xs.map f):=by
 induction xs generalizing k with
 | nil=>trivial
 | cons a xs ih=>
  obtain ⟨fits,bad,tail⟩:=h
  refine ⟨Nat.le_trans (weight a) fits,?_,ih tail⟩
  intro y hy e
  obtain ⟨z,hz,eq⟩:=List.mem_map.mp hy
  subst y
  exact bad z hz (reflects e)
end TR1

namespace TR1.Fan -- TreeResearch
end TR1.Fan
end

namespace MB -- MinimalBad
variable {α:Type}
def Bad (R:α→α→Prop) (f:Nat→α):=∀i j,i<j→¬R (f i) (f j)
def Good (R:α→α→Prop):=∀f,¬Bad R f
def Agree (n:Nat) (f g:Nat→α):=∀i,i<n→ f i=g i
lemma minimum {P:Nat→Prop} (h:∃n,P n):∃n,P n∧∀m,P m→ n≤ m:=by
 obtain ⟨n,h⟩:=h
 induction n using Nat.strongRecOn with
 | ind n ih=>
  by_cases small:∃m,m<n∧P m
  ·obtain ⟨m,lt,ok⟩:=small
   exact ih m lt ok
  ·exact ⟨n,h,fun m hm=>by
    by_cases lt:m<n
    ·exact False.elim (small ⟨m,lt,hm⟩)
    ·omega⟩
private lemma stepExists {R:α→α→Prop} (rank:α→Nat)
  (g:{f // Bad R f}) (n:Nat):
  ∃next:{f // Bad R f},Agree n next.val g.val∧
   ∀h,Bad R h→Agree n h g.val→ rank (next.val n)≤rank (h n):=by
 let P (k:Nat):=∃h,Bad R h∧Agree n h g.val∧rank (h n)=k
 obtain ⟨k,⟨h,bad,agree,eq⟩,lowest⟩:=minimum (P:=P)
  ⟨rank (g.val n),g.val,g.property,fun _ _=>rfl,rfl⟩
 exact ⟨⟨h,bad⟩,agree,fun f hf ha=>eq▸lowest _ ⟨f,hf,ha,rfl⟩⟩
lemma minimal {R:α→α→Prop} (rank:α→Nat) (start:∃f,Bad R f):
  ∃f,Bad R f∧∀n h,Bad R h→Agree n h f→ rank (f n)≤rank (h n):=by
 classical
 let stage:Nat→{f // Bad R f}:=
  Nat.rec ⟨start.choose,start.choose_spec⟩ (fun n g=>(stepExists rank g n).choose)
 have rule (n:Nat):=(stepExists rank (stage n) n).choose_spec
 let f (i:Nat):=(stage (i+1)).val i
 have locked (n:Nat):Agree n (stage n).val f:=by
  induction n with
  | zero=>intro i hi;omega
  | succ n ih=>
   intro i hi
   by_cases e:i=n
   ·subst i;rfl
   ·have lt:i<n:=by omega
    exact ((rule n).1 i lt).trans (ih i lt)
 refine ⟨f,?_,?_⟩
 ·intro i j lt
  rw [←locked (j+1) i (by omega),←locked (j+1) j (by omega)]
  exact (stage (j+1)).property i j lt
 ·intro n h hb ha
  exact (rule n).2 h hb (fun i hi=>(ha i hi).trans (locked n i hi).symm)
def Under (child:α→α→Prop) (f:Nat→α):={x:α // ∃n,child x (f n)}
lemma smallGood {R child:α→α→Prop} {rank:α→Nat} {f:Nat→α}
  (bad:Bad R f)
  (least:∀n h,Bad R h→Agree n h f→ rank (f n)≤rank (h n))
  (drop:∀{x y},child x y→ rank x<rank y)
  (dive:∀{x y z},R x y→ child y z→R x z):
  Good (fun x y:Under child f=>R x.val y.val):=by
 classical
 intro g gb
 let parent (i:Nat):=(g i).property.choose
 obtain ⟨p,⟨k,hk⟩,low⟩:=minimum (P:=fun p=>∃k,parent k=p)
  ⟨parent 0,0,rfl⟩
 let h (i:Nat):=if i<p then f i else (g (k+(i-p))).val
 have agreement:Agree p h f:=fun i lt=>by simp [h,lt]
 have hb:Bad R h:=by
  intro i j lt
  by_cases jp:j<p
  ·simpa [h,jp,show i<p by omega] using bad i j lt
  by_cases ip:i<p
  ·simp only [h,if_pos ip,if_neg jp]
   intro r
   have up:=dive r (g (k+(j-p))).property.choose_spec
   apply bad i (parent (k+(j-p))) _ up
   have bound:=low _ ⟨k+(j-p),rfl⟩
   omega
  ·simpa [h,ip,jp] using gb (k+(i-p)) (k+(j-p)) (by omega)
 have impossible:=least p h hb agreement
 have hp:=(g k).property.choose_spec
 change child (g k).val (f (parent k)) at hp
 rw [hk] at hp
 have:=drop hp
 simp [h] at impossible
 omega
lemma pigeon (k:Nat) (f:Nat→Nat) (bound:∀i,i≤k→ f i<k):
  ∃i j,i<j∧j≤k∧f i=f j:=by
 induction k generalizing f with
 | zero=>exact (Nat.not_lt_zero _ (bound 0 (by omega))).elim
 | succ k ih=>
  by_cases h:∃i,i≤k∧f i=f (k+1)
  ·obtain ⟨i,small,eq⟩:=h
   exact ⟨i,k+1,by omega,by omega,eq⟩
  ·let drop (x:Nat):=if x<f (k+1) then x else x-1
   have ne (i:Nat) (hi:i≤k):f i ≠ f (k+1):=fun eq=>h ⟨i,hi,eq⟩
   have top:=bound (k+1) (by omega)
   obtain ⟨i,j,lt,le,eq⟩:=ih (fun i=>drop (f i)) (by
    intro i hi
    have:=bound i (by omega)
    have:=ne i hi
    dsimp [drop];split<;>omega)
   refine ⟨i,j,lt,by omega,?_⟩
   have:=ne i (by omega)
   have:=ne j le
   dsimp [drop] at eq
   split at eq<;>split at eq<;>omega
end MB
section

namespace ST1 -- StandardTree
open TR1
abbrev V (t:RT q):=Fin t.n
def Anc (t:RT q) (a b:V t):=t.meet a b=a
variable {t:RT q} {a b c d:V t}
lemma refl (a:V t):Anc t a a:=t.idem a
lemma anti (ab:Anc t a b) (ba:Anc t b a):a=b:=by
 exact ab.symm.trans ((t.comm _ _).trans ba)
lemma trans (ab:Anc t a b) (bc:Anc t b c):Anc t a c:=by
 unfold Anc at *
 calc t.meet a c=t.meet (t.meet a b) c:=by rw [ab]
      _=t.meet a (t.meet b c):=t.assoc _ _ _
      _=a:=by rw [bc,ab]
lemma left (a b:V t):Anc t (t.meet a b) a:=by
 unfold Anc
 rw [t.comm (t.meet _ _) a,←t.assoc,t.idem]
lemma right (a b:V t):Anc t (t.meet a b) b:=by
 unfold Anc
 rw [t.assoc,t.idem]
lemma glb (ab:Anc t a b) (ac:Anc t a c):Anc t a (t.meet b c):=by
 unfold Anc at *;rw [←t.assoc,ab,ac]
lemma along (ac:Anc t a c) (bc:Anc t b c):Anc t a b∨Anc t b a:=
 t.ancestorsLinear _ _ _ ac bc
lemma memAll (v:Fin n):v ∈ List.finRange n:=by
 rw [List.finRange,List.mem_ofFn];exact ⟨v,rfl⟩
private lemma strictCount {α:Type} (P Q:α→Bool) (l:List α)
  (incl:∀x,P x=true→Q x=true):
  (l.filter P).length ≤ (l.filter Q).length∧
  ((∃x ∈ l,P x=false∧Q x=true)→(l.filter P).length < (l.filter Q).length):=by
 induction l with
 | nil=>simp
 | cons x xs ih=>
  obtain ⟨weak,strong⟩:=ih
  have step (h:P x=true):=incl x h
  constructor
  ·simp only [List.filter_cons]
   cases px:P x<;>cases qx:Q x<;>simp_all<;>omega
  ·rintro ⟨z,hz,hp,hq⟩
   rcases List.mem_cons.mp hz with eq|mem
   ·subst z;simp [List.filter_cons,hp,hq];omega
   ·have lt:=strong ⟨z,mem,hp,hq⟩
    simp only [List.filter_cons]
    cases px:P x<;>cases qx:Q x<;>simp_all<;>omega
noncomputable def depth (t:RT q) (a:V t):=by
 classical exact ((List.finRange t.n).filter (fun x=>decide (Anc t x a))).length
lemma depS (ab:Anc t a b) (ne:a≠b):depth t a<depth t b:=by
 classical
 apply (strictCount _ _ _ (fun x h=>by
  simp only [decide_eq_true_eq] at h ⊢;exact trans h ab)).2
 exact ⟨b,memAll b,by simpa using fun ba=>ne (anti ab ba),by simpa using refl b⟩
lemma depthBound (a:V t):depth t a≤t.n:=by
 classical
 simpa [depth] using List.length_filter_le (fun x=>decide (Anc t x a)) (List.finRange t.n)
lemma rooE (t:RT q):∃r:V t,∀x,Anc t r x:=by
 let v:V t:=⟨0,t.nonempty⟩
 obtain ⟨_,⟨r,rfl⟩,low⟩:=MB.minimum (P:=fun n=>∃x,depth t x=n) ⟨_,v,rfl⟩
 refine ⟨r,fun x=>?_⟩
 change t.meet r x=r
 apply Classical.byContradiction
 intro ne
 have:=depS (left r x) ne
 have:=low _ ⟨t.meet r x,rfl⟩
 omega
def Child (t:RT q) (r i:V t):=Anc t r i∧r≠i∧
 ∀j,Anc t r j→Anc t j i→ r=j∨j=i
lemma brEx (rx:Anc t a b) (ne:a≠b):
  ∃i,Child t a i∧Anc t i b:=by
 let P (j:V t):=Anc t a j∧a≠j∧Anc t j b
 obtain ⟨_,⟨i,hi,rfl⟩,low⟩:=MB.minimum
  (P:=fun n=>∃j,P j∧depth t j=n) ⟨_,b,⟨rx,ne,refl b⟩,rfl⟩
 refine ⟨i,⟨hi.1,hi.2.1,?_⟩,hi.2.2⟩
 intro j rj ji
 by_cases eq:a=j
 ·exact Or.inl eq
 ·right;apply Classical.byContradiction;intro nij
  have:=depS ji nij
  have:=low _ ⟨j,⟨rj,eq,trans ji hi.2.2⟩,rfl⟩
  omega
lemma uniqBr {r i j x:V t} (a:Child t r i) (b:Child t r j)
  (ix:Anc t i x) (jx:Anc t j x):i=j:=by
 rcases along ix jx with ij|ji
 ·exact (b.2.2 i a.1 ij).resolve_left a.2.1
 ·exact ((a.2.2 j b.1 ji).resolve_left b.2.1).symm
lemma splitMeet {r i j x y:V t} (a:Child t r i) (b:Child t r j)
  (ix:Anc t i x) (jy:Anc t j y) (ne:i≠j):t.meet x y=r:=by
 have below:=glb (trans a.1 ix) (trans b.1 jy)
 by_cases eq:r=t.meet x y
 ·exact eq.symm
 ·obtain ⟨k,kc,km⟩:=brEx below eq
  have ki:=uniqBr kc a (trans km (left x y)) ix
  have kj:=uniqBr kc b (trans km (right x y)) jy
  exact False.elim (ne (ki.symm.trans kj))
end ST1
end

namespace NWQO -- NativeWQO
open MB
def Often (P:Nat→Prop):=∀k,∃n,k<n∧P n
def Increasing (s:Nat→Nat):=∀i j,i<j→ s i< s j
lemma splitOften {P:Nat→Prop} (inf:Often P) (Q:Nat→Prop):
  Often (fun n=>P n∧Q n)∨Often (fun n=>P n∧¬Q n):=by
 classical
 by_cases yes:Often (fun n=>P n∧Q n)
 ·exact Or.inl yes
 ·right
  obtain ⟨cut,none⟩:=Classical.not_forall.mp yes
  intro k
  obtain ⟨n,gt,ok⟩:=inf (max k cut)
  exact ⟨n,by omega,ok,fun h=>none ⟨n,by omega,ok,h⟩⟩
lemma thin {P:Nat→Prop} (inf:Often P):
  ∃s,Increasing s∧∀i,P (s i):=by
 let s:Nat→Nat:=Nat.rec (inf 0).choose (fun _ x=>(inf x).choose)
 have grow (i:Nat):s i< s (i+1):=(inf (s i)).choose_spec.1
 refine ⟨s,?_,?_⟩
 ·intro i j lt
  induction j with
  | zero=>omega
  | succ j ih=>
   by_cases eq:i=j
   ·subst i;exact grow j
   ·exact Nat.lt_trans (ih (by omega)) (grow j)
 ·intro i;cases i with
  | zero=>exact (inf 0).choose_spec.2
  | succ i=>exact (inf (s i)).choose_spec.2
lemma ramsey (C:Nat→Nat→Prop):
  ∃s,Increasing s∧((∀i j,i<j→ C (s i) (s j))∨
             (∀i j,i<j→¬C (s i) (s j))):=by
 classical
 let Cell:={P:Nat→Prop // Often P}
 let top:Cell:=⟨fun _=>True,fun k=>⟨k+1,by omega,trivial⟩⟩
 let pick (c:Cell):=(c.property 0).choose
 let tone (c:Cell):=Often (fun n=>c.val n∧C (pick c) n)
 let sub (c:Cell) (n:Nat):=c.val n∧pick c<n∧(C (pick c) n↔tone c)
 have inf (c:Cell):Often (sub c):=by
  intro k
  by_cases b:tone c
  ·obtain ⟨n,gt,ok,r⟩:=b (max k (pick c))
   exact ⟨n,by omega,ok,by omega,fun _=>b,fun _=>r⟩
  ·have neg:=(splitOften c.property (C (pick c))).resolve_left b
   obtain ⟨n,gt,ok,r⟩:=neg (max k (pick c))
   exact ⟨n,by omega,ok,by omega,fun h=>(r h).elim,fun h=>(b h).elim⟩
 let cell:Nat→ Cell:=Nat.rec top (fun _ c=>⟨sub c,inf c⟩)
 have nested {i j x:Nat} (ij:i≤j) (hx:(cell j).val x):(cell i).val x:=by
  induction j with
  | zero=>
   have eq:i=0:=by omega
   simpa [eq] using hx
  | succ j ih=>
   by_cases e:i=j+1
   ·simpa [e] using hx
   ·exact ih (by omega) hx.1
 have pair {i j:Nat} (lt:i<j):
   pick (cell i)<pick (cell j)∧(C (pick (cell i)) (pick (cell j))↔tone (cell i)):=
  (nested (i:=i+1) (j:=j) (by omega) ((cell j).property 0).choose_spec.2).2
 rcases splitOften top.property (fun i=>tone (cell i)) with yes|no
 ·obtain ⟨s,inc,h⟩:=thin yes
  exact ⟨fun i=>pick (cell (s i)),fun _ _ lt=>(pair (inc _ _ lt)).1,
   Or.inl fun i j lt=>(pair (inc i j lt)).2.mpr (h i).2⟩
 ·obtain ⟨s,inc,h⟩:=thin no
  exact ⟨fun i=>pick (cell (s i)),fun _ _ lt=>(pair (inc _ _ lt)).1,
   Or.inr fun i j lt r=>(h i).2 ((pair (inc i j lt)).2.mp r)⟩
lemma clique {α:Type} {R:α→α→Prop} (good:Good R) (f:Nat→α):
  ∃s,Increasing s∧∀i j,i<j→R (f (s i)) (f (s j)):=by
 obtain ⟨s,inc,alt⟩:=ramsey (fun i j=>R (f i) (f j))
 exact ⟨s,inc,alt.resolve_right (good (fun i=>f (s i)))⟩
inductive Sub {α:Type} (R:α→α→Prop):List α→List α→Prop where
 | nil:Sub R [] []
 | skip:Sub R xs ys→Sub R xs (y::ys)
 | take:R x y→Sub R xs ys→Sub R (x::xs) (y::ys)
lemma nilSub {α:Type} {R:α→α→Prop} (ys:List α):Sub R [] ys:=by
 induction ys with
 | nil=>exact .nil
 | cons _ _ ih=>exact .skip ih
lemma mapSub {α β:Type} {R:β→β→Prop} (f:α→β) {u v:List α}
  (h:Sub (fun x y=>R (f x) (f y)) u v):Sub R (u.map f) (v.map f):=by
 induction h with
 | nil=>exact .nil
 | skip _ ih=>exact .skip ih
 | take rel _ ih=>exact .take rel ih
lemma higman {α:Type} {R:α→α→Prop} (good:Good R):Good (Sub R):=by
 classical
 intro original bad
 obtain ⟨f,fb,least⟩:=minimal List.length ⟨original,bad⟩
 have nonempty (i:Nat):∃a xs,f i=a::xs:=by
  cases e:f i with
  | nil=>exact False.elim (fb i (i+1) (by omega) (e▸nilSub _))
  | cons a xs=>exact ⟨a,xs,rfl⟩
 let a (i:Nat):=(nonempty i).choose
 let tail (i:Nat):=(nonempty i).choose_spec.choose
 have eqn (i:Nat):f i=a i::tail i:=(nonempty i).choose_spec.choose_spec
 let child (x y:List α):=∃a,y=a::x
 have tails:=smallGood (child:=child) fb least (by
  rintro x _ ⟨a,rfl⟩;simp) (by rintro x y _ r ⟨a,rfl⟩;exact .skip r)
 obtain ⟨s,inc,heads⟩:=clique good a
 apply tails (fun i=>⟨tail (s i),s i,a (s i),eqn (s i)⟩)
 intro i j lt le
 apply fb (s i) (s j) (inc i j lt)
 rw [eqn (s i),eqn (s j)]
 exact .take (heads i j lt) le
end NWQO
section

namespace NWQO -- NativeWQO
open MB
lemma kruskal {α:Type} {R:α→α→Prop} {q:Nat}
  (root:α→Fin q) (kidsT:α→List α) (rank:α→Nat)
  (drop:∀{x y},x ∈ kidsT y→ rank x<rank y)
  (dive:∀{x y z},R x y→ y ∈ kidsT z→R x z)
  (matchRoot:∀{x y},root x=root y→Sub R (kidsT x) (kidsT y)→R x y):
  Good R:=by
 classical
 intro original bad
 obtain ⟨f,fb,least⟩:=minimal rank ⟨original,bad⟩
 let child (x y:α):=x ∈ kidsT y
 have sma:=smallGood (child:=child) fb least drop dive
 have finite:Good (fun i j:Fin q=>i=j):=by
  intro g gb
  obtain ⟨i,j,ij,_,eq⟩:=pigeon q (fun i=>(g i).val) (fun i _=>(g i).isLt)
  exact gb i j ij (Fin.ext eq)
 obtain ⟨s,inc,col⟩:=clique finite (fun i=>root (f i))
 let word (n:Nat):List (Under child f):=
  (kidsT (f (s n))).attachWith _ (fun _ hx=>⟨s n,hx⟩)
 have proj (n:Nat):(word n).map Subtype.val=kidsT (f (s n)):=by
  simp [word]
 apply higman sma word
 intro i j ij sub
 apply fb (s i) (s j) (inc i j ij)
 apply matchRoot (col i j ij)
 rw [←proj i,←proj j]
 exact mapSub Subtype.val sub
lemma select {α:Type} {R:α→α→Prop} {xs ys:List α} (sub:Sub R xs ys)
  (unique:ys.Nodup):
  ∃g:{x // x∈xs}→{y // y∈ys},
   (∀x z,g x=g z→ x=z)∧∀x,R x.val (g x).val:=by
 classical
 induction sub with
 | nil=>exact ⟨fun x=>False.elim (List.not_mem_nil x.property),
         fun x=>False.elim (List.not_mem_nil x.property),
         fun x=>False.elim (List.not_mem_nil x.property)⟩
 | @skip xs ys y sub ih=>
  obtain ⟨g,inj,rel⟩:=ih (List.nodup_cons.mp unique).2
  exact ⟨fun x=>⟨(g x).val,List.mem_cons_of_mem y (g x).property⟩,
   fun _ _ eq=>inj _ _ (Subtype.ext (congrArg (fun t:{b // b∈y::ys}=>t.val) eq)),rel⟩
 | @take x y xs ys xy sub ih=>
  obtain ⟨g,inj,rel⟩:=ih (List.nodup_cons.mp unique).2
  let f (a:{a // a∈x::xs}):{b // b∈y::ys}:=
   if e:a.val=x then ⟨y,by simp⟩ else
    let b:=g ⟨a.val,(List.mem_cons.mp a.property).resolve_left e⟩
    ⟨b.val,List.mem_cons_of_mem y b.property⟩
  refine ⟨f,?_,?_⟩
  ·intro a b eq
   have val:=congrArg Subtype.val eq
   dsimp [f] at val
   split at val<;>split at val
   ·rename_i ea eb;exact Subtype.ext (ea.trans eb.symm)
   ·rename_i ea eb
    let t:=g ⟨b.val,(List.mem_cons.mp b.property).resolve_left eb⟩
    change y=t.val at val
    exact False.elim ((List.nodup_cons.mp unique).1 (val.symm▸t.property))
   ·rename_i ea eb
    let t:=g ⟨a.val,(List.mem_cons.mp a.property).resolve_left ea⟩
    change t.val=y at val
    exact False.elim ((List.nodup_cons.mp unique).1 (val▸t.property))
   ·exact Subtype.ext (congrArg (fun t:{b // b∈xs}=>t.val) (inj _ _ (Subtype.ext val)))
  ·intro a
   dsimp [f];split
   ·rename_i e;simpa [e] using xy
   ·rename_i ne;exact rel ⟨a.val,(List.mem_cons.mp a.property).resolve_left ne⟩
end NWQO
end

namespace ST1 -- StandardTree
open MB TR1 NWQO
structure Pt (q:Nat) where
 tree:RT q
 root:V tree
abbrev Br (p:Pt q):={i:V p.tree // Child p.tree p.root i}
def pt1 (p:Pt q) (i:Br p):Pt q:=⟨p.tree,i.val⟩
structure MapBelow (p r:Pt q) where
 f:V p.tree→V r.tree
 region:∀{x},Anc p.tree p.root x→Anc r.tree r.root (f x)
 inj:∀{x y},Anc p.tree p.root x→Anc p.tree p.root y→ f x=f y→ x=y
 col1:∀{x},Anc p.tree p.root x→ r.tree.col1 (f x)=p.tree.col1 x
 inf:∀{x y},Anc p.tree p.root x→Anc p.tree p.root y→
   f (p.tree.meet x y)=r.tree.meet (f x) (f y)
abbrev Below (p r:Pt q):=Nonempty (MapBelow p r)
private lemma rootOr {p:Pt q} {x:V p.tree} (hx:Anc p.tree p.root x):
  x=p.root∨∃i:Br p,Anc p.tree i.val x:=by
 by_cases e:x=p.root
 ·exact Or.inl e
 ·obtain ⟨i,hi,ix⟩:=brEx hx (Ne.symm e);exact Or.inr ⟨⟨i,hi⟩,ix⟩
private lemma apart {p:Pt q} (i:Br p) {x:V p.tree} (h:Anc p.tree i.val x):
  p.root≠x:=fun eq=>i.property.2.1 (anti i.property.1 (eq▸h))
lemma glue {p r:Pt q} (lab:p.tree.col1 p.root=r.tree.col1 r.root)
  (g:Br p→Br r) (inj:∀i j,g i=g j→ i=j)
  (childMap:∀i,Below (pt1 p i) (pt1 r (g i))):Below p r:=by
 classical
 let e (i:Br p):=Classical.choice (childMap i)
 let run (i:Br p) (x:V p.tree):V r.tree:=(e i).f x
 let chooseBranch (x:V p.tree):=∃i:Br p,Anc p.tree i.val x
 let f (x:V p.tree):=if h:chooseBranch x then run h.choose x else r.root
 have atRoot:f p.root=r.root:=by
  have none:¬chooseBranch p.root:=fun h=>apart h.choose h.choose_spec rfl
  simp [f,none]
 have atC (i:Br p) {x:V p.tree} (ix:Anc p.tree i.val x):f x=(e i).f x:=by
  have yes:chooseBranch x:=⟨i,ix⟩
  have eq:yes.choose=i:=Subtype.ext (uniqBr yes.choose.property i.property yes.choose_spec ix)
  simp only [f,dif_pos yes]
  exact congrArg (fun j=>run j x) eq
 have region (i:Br p) {x:V p.tree} (h:Anc p.tree i.val x):
   Anc r.tree (g i).val (f x):=by rw [atC i h];exact (e i).region h
 refine ⟨⟨f,?_,?_,?_,?_⟩⟩
 ·intro x hx
  rcases rootOr hx with eq | ⟨i,ix⟩
  ·rw [eq,atRoot];exact refl _
  ·exact trans (g i).property.1 (region i ix)
 ·intro x y hx hy eq
  rcases rootOr hx with ex | ⟨i,ix⟩
  ·subst x
   rcases rootOr hy with ey | ⟨j,jy⟩
   ·exact ey.symm
   ·exact False.elim (apart (g j) (region j jy) (atRoot.symm.trans eq))
  ·rcases rootOr hy with ey | ⟨j,jy⟩
   ·subst y;exact False.elim (apart (g i) (region i ix) (atRoot.symm.trans eq.symm))
   ·have ij:=inj i j (Subtype.ext (uniqBr (g i).property (g j).property
     (region i ix) (eq.symm▸region j jy)))
    subst j
    rw [atC i ix,atC i jy] at eq
    exact (e i).inj ix jy eq
 ·intro x hx
  rcases rootOr hx with eq | ⟨i,ix⟩
  ·rw [eq,atRoot];exact lab.symm
  ·rw [atC i ix];exact (e i).col1 ix
 ·intro x y hx hy
  rcases rootOr hx with ex | ⟨i,ix⟩
  ·subst x;change p.tree.meet p.root y=p.root at hy
   rw [hy,atRoot]
   rcases rootOr (p:=p) (x:=y) hy with ey|⟨j,jy⟩
   ·rw [ey,atRoot,r.tree.idem]
   ·exact (trans (g j).property.1 (region j jy)).symm
  ·rcases rootOr hy with ey|⟨j,jy⟩
   ·subst y;rw [p.tree.comm x p.root,hx,atRoot,r.tree.comm (f x) r.root]
    exact (trans (g i).property.1 (region i ix)).symm
   ·by_cases eq:i=j
    ·subst j;rw [atC i (glb ix jy),atC i ix,atC i jy]
     exact (e i).inf ix jy
    ·have src:=splitMeet i.property j.property ix jy (fun h=>eq (Subtype.ext h))
     have dst:=splitMeet (g i).property (g j).property (region i ix) (region j jy)
      (fun h=>eq (inj _ _ (Subtype.ext h)))
     rw [src,atRoot,dst]
noncomputable def brs (p:Pt q):List (Br p):=by
 classical
 let candidates:=(List.finRange p.tree.n).filter (fun i=>decide (Child p.tree p.root i))
 exact candidates.attachWith _ (fun _ hi=>of_decide_eq_true (List.mem_filter.mp hi).2)
lemma inBr (p:Pt q) (i:Br p):i∈brs p:=by
 classical
 simp [brs,List.mem_attachWith,memAll,i.property]
noncomputable def kidsT (p:Pt q):List (Pt q):=(brs p).map (pt1 p)
private lemma samePoint {p:Pt q} {i j:Br p} (eq:pt1 p i=pt1 p j):
  i=j:=Subtype.ext (Fin.ext (congrArg (fun s:Pt _=>s.root.val) eq))
lemma dis1 (p:Pt q):(kidsT p).Nodup:=by
 classical
 unfold kidsT
 apply List.Pairwise.map (R:=fun a b:Br p=>a≠b)
 ·intro a b ne e;exact ne (samePoint e)
 unfold brs
 apply List.pairwise_iff_getElem.mpr
 intro i j ib jb lt eq
 have he:=congrArg Subtype.val eq
 simp only [List.getElem_attachWith] at he
 have nd:(List.finRange p.tree.n).Nodup:=by
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb lt eq
  have h:=congrArg Fin.val eq
  simp [List.finRange] at h
  omega
 exact List.pairwise_iff_getElem.mp (List.Pairwise.filter _ nd) i j _ _ lt he
lemma nativeGood (q:Nat):Good (@Below q):=by
 classical
 apply kruskal (fun p=>p.tree.col1 p.root) kidsT (fun p=>p.tree.n-depth p.tree p.root)
 ·intro x y mem
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
  have lt:=depS i.property.1 i.property.2.1
  have ub:=depthBound i.val
  dsimp [pt1];omega
 ·intro x y z ⟨e⟩ mem
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
  exact ⟨⟨e.f,fun h=>trans i.property.1 (e.region h),e.inj,e.col1,e.inf⟩⟩
 ·intro x y lab sub
  obtain ⟨sel,inject,rel⟩:=select sub (dis1 y)
  let obj (i:Br x):{z // z∈kidsT x}:=
   ⟨pt1 x i,List.mem_map.mpr ⟨i,inBr x i,rfl⟩⟩
  have origin (i:Br x):=List.mem_map.mp (sel (obj i)).property
  let g (i:Br x):=(origin i).choose
  have eqn (i:Br x):pt1 y (g i)=(sel (obj i)).val:=(origin i).choose_spec.2
  apply glue lab g
  ·intro i j eq
   have same:=inject (obj i) (obj j) (Subtype.ext ((eqn i).symm.trans ((congrArg (pt1 y) eq).trans (eqn j))))
   exact samePoint (congrArg (fun t:{z // z∈kidsT x}=>t.val) same)
  ·intro i;rw [eqn i];exact rel (obj i)
lemma friedmanKruskal (q:Nat):Good (fun a b:RT q=>Nonempty (EmbT a b)):=by
 classical
 intro f bad
 let pt (i:Nat):Pt q:=⟨f i,(rooE (f i)).choose⟩
 apply nativeGood q pt
 intro i j lt ⟨e⟩
 have all (k:Nat) (x:V (f k)):Anc (f k) (pt k).root x:=(rooE _).choose_spec x
 apply bad i j lt
 exact ⟨⟨e.f,fun {x y} eq=>e.inj (all i x) (all i y) eq,
      fun x=>e.col1 (all i x),fun x y=>e.inf (all i x) (all i y)⟩⟩
end ST1
section

namespace ST1 -- StandardTree
open TR1 MB
private def tables (alphabet:List α):(n:Nat)→List (Fin n→α)
 | 0=>[fun x=>x.elim0]
 | n+1=>alphabet.flatMap (fun head=>(tables alphabet n).map (fun tail=>Fin.cases head tail))
private lemma everyTable (alphabet:List α) (f:Fin n→α) (h:∀i,f i∈alphabet):
  f∈tables alphabet n:=by
 induction n with
 | zero=>
  simp only [tables,List.mem_singleton]
  funext i;exact i.elim0
 | succ n ih=>
  apply List.mem_flatMap.mpr
  refine ⟨f 0,h 0,List.mem_map.mpr ⟨fun i=>f i.succ,ih _ (fun i=>h i.succ),?_⟩⟩
  funext i;induction i using Fin.cases<;>rfl
private def Laws (n:Nat) (m:Fin n→Fin n→Fin n):=
 0<n∧(∀x,m x x=x)∧(∀x y,m x y=m y x)∧
 (∀x y z,m (m x y) z=m x (m y z))∧
 ∀x y z,m x z=x→ m y z=y→ m x y=x∨m y x=y
private noncomputable def pack (n q:Nat) (c:Fin n→Fin q)
  (m:Fin n→Fin n→Fin n):Option (RT q):=by
 classical
 exact if h:Laws n m then some ⟨n,h.1,c,m,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩ else none
private noncomputable def level (q n:Nat):List (RT q):=
 (tables (List.finRange q) n).flatMap (fun c=>
  (tables (tables (List.finRange n) n) n).filterMap (pack n q c))
private lemma atLevel (T:RT q):T∈level q T.n:=by
 classical
 apply List.mem_flatMap.mpr
 refine ⟨T.col1,everyTable _ _ (fun i=>memAll _),List.mem_filterMap.mpr ?_⟩
 refine ⟨T.meet,everyTable _ _ (fun _=>everyTable _ _ (fun _=>memAll _)),?_⟩
 have laws:Laws T.n T.meet:=⟨T.nonempty,T.idem,T.comm,T.assoc,T.ancestorsLinear⟩
 simp [pack,laws]
noncomputable def budget (q t:Nat):=(List.range (t+1)).flatMap (level q)
lemma inBudget (x:RT q) (h:x.n≤t):x∈budget q t:=
 List.mem_flatMap.mpr ⟨x.n,List.mem_range.mpr (by omega),atLevel x⟩
abbrev Permit (A:RT q→Prop) (xs:List (RT q)):=∀x∈xs,A x
def Unb (t:Nat) (A:RT q→Prop):=
 ∀b,∃xs,TL t xs∧Permit A xs∧b≤xs.length
def residual (A:RT q→Prop) (x y:RT q):=A y∧¬Nonempty (EmbT x y)
private lemma sumBound {n:Nat} {l:List Nat} (h:n∈l):n≤l.sum:=by
 induction l with
 | nil=>contradiction
 | cons x xs ih=>
  rcases List.mem_cons.mp h with rfl|mem
  ·simp
  ·have:=ih mem;simp;omega
private lemma extend {A:RT q→Prop} (unb:Unb t A):
  ∃x:RT q,A x∧x.n≤t∧Unb (t+1) (residual A x):=by
 classical
 apply Classical.byContradiction
 intro none
 have bound (x:RT q):∃b,A x→ x.n≤t→
   ∀ys,TL (t+1) ys→Permit (residual A x) ys→ ys.length < b:=by
  by_cases h:A x∧x.n≤t
  ·have nu:¬Unb (t+1) (residual A x):=fun u=>none ⟨x,h.1,h.2,u⟩
   obtain ⟨b,fail⟩:=Classical.not_forall.mp nu
   exact ⟨b,fun _ _ ys le ok=>Nat.lt_of_not_ge (fun big=>fail ⟨ys,le,ok,big⟩)⟩
  ·exact ⟨0,fun a b=>False.elim (h ⟨a,b⟩)⟩
 let sizes:=(budget q t).map (fun x=>(bound x).choose)
 obtain ⟨xs,legal,permit,long⟩:=unb (sizes.sum+2)
 cases xs with
 | nil=>simp at long
 | cons x tail=>
  obtain ⟨fit,bad,le⟩:=legal
  have small:=(bound x).choose_spec (permit _ (by simp)) fit tail le (fun y hy=>
   ⟨permit y (List.mem_cons_of_mem x hy),bad y hy⟩)
  have cap:(bound x).choose≤ sizes.sum:=sumBound (List.mem_map.mpr ⟨x,inBudget _ fit,rfl⟩)
  simp at long;omega
private structure State (q:Nat) where
 turn:Nat
 remaining:RT q→Prop
 unbounded:Unb turn remaining
lemma bou (q t:Nat) (A:RT q→Prop):¬Unb t A:=by
 classical
 intro unb
 let move (s:State q):=(extend s.unbounded).choose
 let next (s:State q):State q:=
  ⟨s.turn+1,residual s.remaining (move s),(extend s.unbounded).choose_spec.2.2⟩
 let s:Nat→State q:=Nat.rec ⟨t,A,unb⟩ (fun _ old=>next old)
 have nested {i j:Nat} {x:RT q} (ij:i≤j) (hx:(s j).remaining x):(s i).remaining x:=by
  induction j with
  | zero=>have eq:i=0:=by omega
          simpa [eq] using hx
  | succ j ih=>
   by_cases eq:i=j+1
   ·simpa [eq] using hx
   ·exact ih (by omega) hx.1
 apply friedmanKruskal q (fun i=>move (s i))
 intro i j lt
 have alive:=(extend (s j).unbounded).choose_spec.1
 exact (nested (i:=i+1) (j:=j) (x:=move (s j)) (by omega) alive).2
lemma attained (q t:Nat) (A:RT q→Prop):
  ∃n,(∃xs,TL t xs∧Permit A xs∧xs.length=n)∧
        ∀xs,TL t xs→Permit A xs→ xs.length≤n:=by
 classical
 have bound:=bou q t A
 obtain ⟨b,cap⟩:=Classical.not_forall.mp bound
 let upper (n:Nat):=∀xs,TL t xs→Permit A xs→ xs.length≤n
 have existsCap:∃n,upper n:=⟨b,fun xs h a=>by
  apply Nat.le_of_not_gt;intro gt;exact cap ⟨xs,h,a,by omega⟩⟩
 obtain ⟨n,ub,least⟩:=minimum existsCap
 refine ⟨n,?_,ub⟩
 cases n with
 | zero=>exact ⟨[],trivial,fun _ none=>False.elim (List.not_mem_nil none),rfl⟩
 | succ n=>
  apply Classical.byContradiction;intro fail
  have better:upper n:=by
   intro xs h a
   have b:=ub xs h a
   have ne:xs.length≠n+1:=fun eq=>fail ⟨xs,h,a,eq⟩
   omega
  have:=least n better;omega
lemma existsTREE (q:Nat):∃n,IsTREE q n:=by
 obtain ⟨n,⟨xs,h,_,len⟩,ub⟩:=attained q 1 (fun _=>True)
 exact ⟨n,⟨xs,h,len⟩,fun ys valid=>ub ys valid (fun _ _=>trivial)⟩
noncomputable def TREE (q:Nat):Nat:=(existsTREE q).choose
lemma spe (q:Nat):IsTREE q (TREE q):=(existsTREE q).choose_spec
end ST1
end

namespace ST1 -- StandardTree
open TR1
lemma mapsAnc {p r:Pt q} (e:MapBelow p r) {x y:V p.tree}
  (rx:Anc p.tree p.root x) (xy:Anc p.tree x y):Anc r.tree (e.f x) (e.f y):=by
 unfold Anc
 rw [←e.inf rx (trans rx xy),xy]
def Restriction {p r:Pt q} (e:MapBelow p r) (i:Br p) (j:Br r)
  (h:Anc r.tree j.val (e.f i.val)):MapBelow (pt1 p i) (pt1 r j) where
 f:=e.f
 region ix:=trans h (mapsAnc e i.property.1 ix)
 inj hx hy:=e.inj (trans i.property.1 hx) (trans i.property.1 hy)
 col1 hx:=e.col1 (trans i.property.1 hx)
 inf hx hy:=e.inf (trans i.property.1 hx) (trans i.property.1 hy)
def Align (p r:Pt q):=p.tree.col1 p.root=r.tree.col1 r.root∧
 ∃g:Br p→Br r,(∀i j,g i=g j→ i=j)∧
  ∀i,Below (pt1 p i) (pt1 r (g i))
lemma matchDive (p r:Pt q):
  Below p r↔Align p r∨∃j:Br r,Below p (pt1 r j):=by
 classical
 constructor
 ·rintro ⟨e⟩
  by_cases root:e.f p.root=r.root
  ·left
   have image (i:Br p):∃j:Br r,Anc r.tree j.val (e.f i.val):=by
    have strict:r.root≠e.f i.val:=fun eq=>i.property.2.1
     (e.inj (refl _) i.property.1 (root.trans eq))
    obtain ⟨j,hj,le⟩:=brEx (e.region i.property.1) strict
    exact ⟨⟨j,hj⟩,le⟩
   let g (i:Br p):=(image i).choose
   have sits (i:Br p):Anc r.tree (g i).val (e.f i.val):=(image i).choose_spec
   refine ⟨by simpa [root] using (e.col1 (refl _)).symm,g,?_,
    fun i=>⟨Restriction e i (g i) (sits i)⟩⟩
   intro i j eq
   apply Classical.byContradiction;intro ne
   have meet:=e.inf i.property.1 j.property.1
   rw [splitMeet i.property j.property (refl i.val) (refl j.val) (fun h=>ne (Subtype.ext h)),root] at meet
   have under:=glb (sits i) (show Anc r.tree (g i).val (e.f j.val) by rw [eq];exact sits j)
   rw [←meet] at under
   exact (g i).property.2.1 (anti (g i).property.1 under)
  ·obtain ⟨j,c,le⟩:=brEx (e.region (refl _)) (Ne.symm root)
   exact Or.inr ⟨⟨j,c⟩,⟨⟨e.f,fun {x} h=>trans le (mapsAnc e (refl _) h),e.inj,e.col1,e.inf⟩⟩⟩
 ·intro ans
  rcases ans with ⟨lab,g,inj,maps⟩|⟨j,⟨e⟩⟩
  ·exact glue lab g inj maps
  ·exact ⟨⟨e.f,fun h=>trans j.property.1 (e.region h),e.inj,e.col1,e.inf⟩⟩
end ST1
section

namespace NB -- NativeBranches
abbrev Adr:=List Nat
def meet:Adr→Adr→Adr
 | i::u,j::v=>if i=j then i::meet u v else []
 | _,_=>[]
@[simp] lemma meet_nil (u:Adr):meet u []=[]:=by cases u<;>rfl
@[simp] lemma nil_meet (u:Adr):meet [] u=[]:=by cases u<;>rfl
@[simp] lemma same (i:Nat) (u v:Adr):
  meet (i::u) (i::v)=i::meet u v:=by simp [meet]
structure RT (q:Nat) where
 nodes:List Adr
 dis1:nodes.Nodup
 root:[] ∈ nodes
 prefixClosed:∀{p s},p++s ∈ nodes→ p ∈ nodes
 col1:Adr→Fin q
def At (T:RT q) (p u:Adr):=p++u ∈ T.nodes
lemma first {T:RT q} {p:Adr} {i:Nat} {u:Adr}
  (h:At T p (i::u)):At T p [i]:=by
 apply T.prefixClosed (s:=u)
 simpa [At,List.append_assoc] using h
lemma stem {T:RT q} {p u:Adr} {i:Nat}:
  At T (p++[i]) u↔At T p (i::u):=by simp [At,List.append_assoc]
lemma meet_left (a b:Adr):∃tail,meet a b ++ tail=a:=by
 induction a generalizing b with
 | nil=>exact ⟨[],by simp⟩
 | cons i u ih=>
  cases b with
  | nil=>exact ⟨i::u,rfl⟩
  | cons j v=>
   by_cases eq:i=j
   ·subst j
    obtain ⟨tail,h⟩:=ih v
    exact ⟨tail,by simp [h]⟩
   ·exact ⟨i::u,by simp [meet,eq]⟩
lemma meetAt {T:RT q} {p a:Adr} (b:Adr) (h:At T p a):
  At T p (meet a b):=by
 obtain ⟨tail,ht⟩:=meet_left a b
 apply T.prefixClosed (s:=tail)
 simpa [List.append_assoc,ht,At] using h
structure MapAt (S T:RT q) (p r:Adr) where
 f:Adr→Adr
 valid:∀{u},At S p u→At T r (f u)
 injective:∀{u v},At S p u→At S p v→ f u=f v→ u=v
 label:∀{u},At S p u→T.col1 (r++f u)=S.col1 (p++u)
 infimum:∀{u v},At S p u→At S p v→ f (meet u v)=meet (f u) (f v)
abbrev Emb (S T:RT q) (p r:Adr):=Nonempty (MapAt S T p r)
def Br (S:RT q) (p:Adr):={i:Nat // At S p [i]}
structure Match (S T:RT q) (p r:Adr) where
 label:S.col1 p=T.col1 r
 assign:Br S p→Br T r
 injective:∀i k,assign i=assign k→ i=k
 maps:∀i,Emb S T (p++[i.val]) (r++[(assign i).val])
lemma hasHead {i:Nat} {s v:Adr} (h:meet (i::s) v=i::s):
  ∃w,v=i::w:=by
 cases v with
 | nil=>simp at h
 | cons j w=>
  by_cases e:i=j
  ·exact ⟨w,by rw [e]⟩
  ·simp [meet,e] at h
def peel {S T:RT q} {p r:Adr} (e:MapAt S T p r)
  {i:Nat} (all:∀{u},At S p u→∃w,e.f u=i::w):
  MapAt S T p (r++[i]) where
 f u:=(e.f u).tail
 valid:=by
  intro u h
  obtain ⟨w,hw⟩:=all h
  apply stem.mpr
  simpa [hw] using e.valid h
 injective:=by
  intro u v hu hv eq
  apply e.injective hu hv
  obtain ⟨a,ha⟩:=all hu
  obtain ⟨b,hb⟩:=all hv
  simpa [ha,hb] using eq
 label:=by
  intro u h
  obtain ⟨a,ha⟩:=all h
  simpa [ha,List.append_assoc] using e.label h
 infimum:=by
  intro u v hu hv
  obtain ⟨a,ha⟩:=all hu
  obtain ⟨b,hb⟩:=all hv
  simpa [ha,hb] using congrArg List.tail (e.infimum hu hv)
def downSource {S T:RT q} {p r:Adr} (e:MapAt S T p r) (i:Nat):
  MapAt S T (p++[i]) r where
 f u:=e.f (i::u)
 valid h:=e.valid (stem.mp h)
 injective hu hv eq:=List.cons.inj (e.injective (stem.mp hu) (stem.mp hv) eq) |>.2
 label h:=by simpa [List.append_assoc] using e.label (stem.mp h)
 infimum hu hv:=by simpa using e.infimum (stem.mp hu) (stem.mp hv)
def liftTarget {S T:RT q} {p r:Adr} {i:Nat} (e:MapAt S T p (r++[i])):
  MapAt S T p r where
 f u:=i::e.f u
 valid h:=stem.mp (e.valid h)
 injective hu hv eq:=e.injective hu hv (List.cons.inj eq).2
 label h:=by simpa [List.append_assoc] using e.label h
 infimum hu hv:=by simp [e.infimum hu hv]
private lemma rootMatch {S T:RT q} {p r:Adr} (e:MapAt S T p r)
  (hp:At S p []) (root:e.f []=[]):Nonempty (Match S T p r):=by
 classical
 have branchImage (i:Br S p):∃j a,e.f [i.val]=j::a:=by
  cases h:e.f [i.val] with
  | nil=>have bad:=e.injective i.property hp (h.trans root.symm);contradiction
  | cons j a=>exact ⟨j,a,rfl⟩
 let j (i:Br S p):=(branchImage i).choose
 have hj (i:Br S p):=(branchImage i).choose_spec.choose_spec
 let asn (i:Br S p):Br T r:=
  ⟨j i,first (hj i▸e.valid i.property)⟩
 refine ⟨⟨by simpa [root] using (e.label hp).symm,asn,?_,?_⟩⟩
 ·intro i k eq
  apply Subtype.ext
  apply Classical.byContradiction
  intro different
  have h:=e.infimum i.property k.property
  have equalHeads:j i=j k:=congrArg Subtype.val eq
  rw [show meet [i.val] [k.val]=[] by simp [meet,different],root,hj i,hj k] at h
  change (branchImage i).choose=(branchImage k).choose at equalHeads
  have bad (a b:Nat) (u v:Adr) (eq:a=b):meet (a::u) (b::v) ≠ []:=by subst b;simp
  exact bad _ _ _ _ equalHeads h.symm
 ·intro i
  refine ⟨peel (downSource e i.val) ?_⟩
  intro u hu
  have h:=e.infimum i.property (stem.mp hu)
  rw [same,nil_meet,hj i] at h
  exact hasHead h.symm
private noncomputable def glue {S T:RT q} {p r:Adr} (m:Match S T p r) (hr:At T r []):
  MapAt S T p r:=by
 classical
 let fn:Adr→Adr
  | []=>[]
  | i::u=>if hi:At S p [i] then
    (m.assign ⟨i,hi⟩).val::(Classical.choice (m.maps ⟨i,hi⟩)).f u else []
 have consEq (i:Nat) (u:Adr) (hi:At S p [i]):
   fn (i::u)=(m.assign ⟨i,hi⟩).val::(Classical.choice (m.maps ⟨i,hi⟩)).f u:=by simp [fn,hi]
 refine ⟨fn,?_,?_,?_,?_⟩
 ·intro u hu
  cases u with
  | nil=>
   exact hr
  | cons i u=>
   rw [consEq i u (first hu)]
   exact stem.mp ((Classical.choice (m.maps ⟨i,first hu⟩)).valid (stem.mpr hu))
 ·intro u v hu hv eq
  cases u with
  | nil=>cases v with
       | nil=>rfl
       | cons j v=>rw [consEq j v (first hv)] at eq;contradiction
  | cons i u=>
   cases v with
   | nil=>rw [consEq i u (first hu)] at eq;contradiction
   | cons j v=>
    rw [consEq i u (first hu),consEq j v (first hv)] at eq
    have sameIndex:=m.injective ⟨i,first hu⟩ ⟨j,first hv⟩ (Subtype.ext (List.cons.inj eq).1)
    have ij:i=j:=congrArg Subtype.val sameIndex
    subst j
    exact congrArg (i::·) ((Classical.choice (m.maps ⟨i,first hu⟩)).injective (stem.mpr hu) (stem.mpr hv) (List.cons.inj eq).2)
 ·intro u hu
  cases u with
  | nil=>simpa [fn] using m.label.symm
  | cons i u=>
   rw [consEq i u (first hu)]
   simpa [List.append_assoc] using (Classical.choice (m.maps ⟨i,first hu⟩)).label (stem.mpr hu)
 ·intro u v hu hv
  cases u with
  | nil=>simp [fn]
  | cons i u=>
   cases v with
   | nil=>simp [fn]
   | cons j v=>
    rw [consEq i u (first hu),consEq j v (first hv)]
    by_cases ij:i=j
    ·subst j
     simp only [same]
     rw [consEq i _ (first hu)]
     exact congrArg (_::·) ((Classical.choice (m.maps ⟨i,first hu⟩)).infimum (stem.mpr hu) (stem.mpr hv))
    ·have different:(m.assign ⟨i,first hu⟩).val ≠ (m.assign ⟨j,first hv⟩).val:=by
      intro he
      exact ij (congrArg Subtype.val (m.injective _ _ (Subtype.ext he)))
     simp [meet,ij,different,fn]
lemma rootsOrDive {S T:RT q} {p r:Adr} (hp:At S p []) (hr:At T r []):
  Emb S T p r↔Nonempty (Match S T p r)∨∃j:Br T r,Emb S T p (r++[j.val]):=by
 constructor
 ·rintro ⟨e⟩
  cases eq:e.f [] with
  | nil=>exact Or.inl (rootMatch e hp eq)
  | cons j a=>
   have firstHit:=e.valid hp
   rw [eq] at firstHit
   refine Or.inr ⟨⟨j,first firstHit⟩,⟨peel e ?_⟩⟩
   intro u hu
   have h:=e.infimum hp hu
   rw [nil_meet,eq] at h
   exact hasHead h.symm
 ·intro alt
  rcases alt with matchCase | ⟨j,⟨e⟩⟩
  ·exact ⟨glue (Classical.choice matchCase) hr⟩
  ·exact ⟨liftTarget e⟩
end NB
end

namespace NB -- NativeBranches
lemma meetSelf (u:Adr):meet u u=u:=by
 induction u<;>simp_all
lemma meetComm (u v:Adr):meet u v=meet v u:=by
 induction u generalizing v with
 | nil=>simp
 | cons i u ih=>
  cases v with
  | nil=>simp
  | cons j v=>
   by_cases e:i=j
   ·subst j;simp [ih]
   ·simp [meet,e,Ne.symm e]
lemma meetAssoc (u v w:Adr):meet (meet u v) w=meet u (meet v w):=by
 induction u generalizing v w with
 | nil=>simp
 | cons i a ih=>
  cases v with
  | nil=>simp
  | cons j b=>
   cases w with
   | nil=>simp
   | cons k c=>
    by_cases e:i=j<;>by_cases h:j=k
    ·subst j;subst k;simp [ih]
    ·subst j;simp [meet,h]
    ·subst k;simp [meet,e]
    ·simp [meet,e,h]
lemma meetPrefix {a b:Adr}:meet a b=a↔a <+:b:=by
 constructor
 ·intro e
  obtain ⟨z,h⟩:=meet_left b a
  rw [meetComm b a,e] at h
  exact ⟨z,h⟩
 ·rintro ⟨z,rfl⟩
  induction a<;>simp_all
def adr (T:RT q) (i:Fin T.nodes.length):=T.nodes.get i
lemma adrMem (T:RT q) (i:Fin T.nodes.length):adr T i∈T.nodes:=T.nodes.get_mem i
noncomputable def number (T:RT q) (a:Adr) (h:a∈T.nodes):=(List.get_of_mem h).choose
lemma numS (T:RT q) (a:Adr) (h:a∈T.nodes):adr T (number T a h)=a:=
 (List.get_of_mem h).choose_spec
lemma adrI (T:RT q) {i j:Fin T.nodes.length} (e:adr T i=adr T j):i=j:=by
 apply Fin.ext
 apply (List.getElem?_inj i.isLt T.dis1).mp
 rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
 exact congrArg some e
private lemma meetMem (T:RT q) (a b:Fin T.nodes.length):meet (adr T a) (adr T b) ∈ T.nodes:=by
 exact meetAt (T:=T) (p:=[]) (adr T b) (adrMem T a)
noncomputable def real (T:RT q):TR1.RT q where
 n:=T.nodes.length
 nonempty:=List.length_pos_of_mem T.root
 col1 i:=T.col1 (adr T i)
 meet i j:=number T (meet (adr T i) (adr T j)) (meetMem T i j)
 idem i:=adrI T (by rw [numS,meetSelf])
 comm i j:=adrI T (by rw [numS,numS,meetComm])
 assoc i j k:=adrI T (by simp only [numS,meetAssoc])
 ancestorsLinear:=by
  intro x y z hx hy
  have px:=congrArg (adr T) hx
  have py:=congrArg (adr T) hy
  simp only [numS,meetPrefix] at px py
  rcases List.prefix_or_prefix_of_prefix px py with xy|yx
  ·left;apply adrI T;rw [numS];exact meetPrefix.mpr xy
  ·right;apply adrI T;rw [numS];exact meetPrefix.mpr yx
lemma addM (T:RT q) (i j:Fin T.nodes.length):
  adr T ((real T).meet i j)=meet (adr T i) (adr T j):=numS T _ (meetMem T i j)
lemma exact (S T:RT q):
  Emb S T [] []↔Nonempty (TR1.EmbT (real S) (real T)):=by
 classical
 constructor
 ·rintro ⟨e⟩
  let g (i:Fin S.nodes.length):=number T (e.f (adr S i)) (e.valid (adrMem S i))
  have spec (i):adr T (g i)=e.f (adr S i):=numS ..
  refine ⟨⟨g,?_,?_,?_⟩⟩
  ·intro i j h
   exact adrI S (e.injective (adrMem S i) (adrMem S j) ((spec i).symm.trans ((congrArg (adr T) h).trans (spec j))))
  ·intro i;change T.col1 (adr T (g i))=S.col1 (adr S i)
   erw [spec];exact e.label (adrMem S i)
  ·intro i j;apply adrI T
   erw [spec,addM,addM,spec,spec]
   exact e.infimum (adrMem S i) (adrMem S j)
 ·rintro ⟨e⟩
  let f (a:Adr):=if h:a∈S.nodes then adr T (e.f (number S a h)) else []
  have eval {a:Adr} (h:a∈S.nodes):f a=adr T (e.f (number S a h)):=by simp [f,h]
  refine ⟨⟨f,?_,?_,?_,?_⟩⟩
  ·intro a ha;change a∈S.nodes at ha;change f a∈T.nodes;rw [eval ha];exact adrMem T _
  ·intro a b ha hb eq
   change a∈S.nodes at ha;change b∈S.nodes at hb
   rw [eval ha,eval hb] at eq
   exact (numS S a ha).symm.trans ((congrArg (adr S) (e.inj (adrI T eq))).trans (numS S b hb))
  ·intro a ha
   change a∈S.nodes at ha
   change T.col1 (f a)=S.col1 a
   rw [eval ha]
   exact (e.label (number S a ha)).trans (congrArg S.col1 (numS S a ha))
  ·intro a b ha hb
   change a∈S.nodes at ha;change b∈S.nodes at hb
   have hm:meet a b∈S.nodes:=meetAt (p:=[]) b ha
   have src:number S (meet a b) hm=(real S).meet (number S a ha) (number S b hb):=by
    apply adrI S;rw [addM,numS,numS,numS]
   erw [eval hm,src,e.infimum,addM,eval ha,eval hb]
end NB
section

namespace NA -- NativeAddresses
open ST1 TR1
open NB (Adr)
noncomputable def root (T:RT q):=(rooE T).choose
lemma above (T:RT q) (x:V T):Anc T (root T) x:=(rooE T).choose_spec x
end NA
end

namespace FOB -- FriedmanOrderBridge
def Indexed {α:Type} (w:α→Nat) (R:α→α→Prop) {n:Nat} (t:Nat) (trees:Fin n→α):=
 (∀i,w (trees i)≤t+i.val)∧∀i j,i.val<j.val→¬R (trees i) (trees j)
lemma indexedIff {α:Type} (w:α→Nat) (R:α→α→Prop) {n:Nat} (t:Nat) (f:Fin n→α):
  Indexed w R t f↔TR1.Legal R w t (List.ofFn f):=by
 induction n generalizing t with
 | zero=>exact ⟨fun _=>trivial,fun _=>⟨fun i=>i.elim0,fun i=>i.elim0⟩⟩
 | succ n ih=>
  rw [List.ofFn_succ]
  constructor
  ·rintro ⟨cost,bad⟩
   refine ⟨by simpa using cost 0,?_,(ih _ _).mp ⟨?_,?_⟩⟩
   ·intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact bad 0 i.succ (by simp)
   ·intro i;simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cost i.succ
   ·intro i j lt;exact bad i.succ j.succ (by simpa using lt)
  ·rintro ⟨fee,no,tail⟩
   obtain ⟨cost,bad⟩:=(ih _ _).mpr tail
   constructor
   ·intro i;refine Fin.cases (by simpa using fee) (fun i=>?_) i
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cost i
   ·intro i j;refine Fin.cases (fun h=>?_) (fun a h=>?_) i
    ·refine Fin.cases (fun lt=>?_) (fun b _=>?_) j h
     ·omega
     ·exact no _ (List.mem_ofFn.mpr ⟨b,rfl⟩)
    ·refine Fin.cases (fun lt=>?_) (fun b lt=>?_) j h
     ·exact (Nat.not_lt_zero _ lt).elim
     ·exact bad a b (by simpa using lt)
end FOB
section

namespace NB -- NativeBranches
def kAdr (kids:Fin d→RT q):=
 (List.finRange d).flatMap (fun i=>(kids i).nodes.map (i.val::·))
private lemma inR (i:Fin d):i∈List.finRange d:=by
 rw [List.finRange,List.mem_ofFn];exact ⟨i,rfl⟩
private lemma inArms (kids:Fin d→RT q) (a:Adr):
  a∈kAdr kids↔∃i:Fin d,∃u∈(kids i).nodes,i.val::u=a:=by
 simp [kAdr,List.mem_flatMap,List.mem_map,inR]
private lemma forestDistinct (kids:Fin d→RT q):(kAdr kids).Nodup:=by
 apply List.pairwise_flatMap.mpr
 constructor
 ·intro i _
  exact List.Pairwise.map (R:=fun a b:Adr=>a≠b) (i.val::·) (fun _ _ ne eq=>ne (List.cons.inj eq).2) (kids i).dis1
 ·have diff:(List.finRange d).Nodup:=by
   apply List.pairwise_iff_getElem.mpr
   intro i j hi hj lt eq
   have h:=congrArg Fin.val eq
   simp [List.finRange] at h
   omega
  apply List.Pairwise.imp _ diff
  rintro i j ne _ hx _ hy eq
  obtain ⟨u,_,rfl⟩:=List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp hy
  exact ne (Fin.ext (List.cons.inj eq).1)
def gft (c:Fin q) (kids:Fin d→RT q):RT q where
 nodes:=[]::kAdr kids
 dis1:=List.nodup_cons.mpr ⟨by
  intro h;obtain ⟨_,_,_,eq⟩:=(inArms ..).mp h;contradiction,forestDistinct kids⟩
 root:=by simp
 prefixClosed:=by
  intro p s h
  cases p with
  | nil=>simp
  | cons k p=>
   right
   have hs:=(List.mem_cons.mp h).resolve_left (by simp)
   obtain ⟨i,u,hu,eq⟩:=(inArms ..).mp hs
   obtain ⟨ik,up⟩:=List.cons.inj eq
   apply (inArms ..).mpr
   exact ⟨i,p,(kids i).prefixClosed (up▸hu),by rw [ik]⟩
 col1
  | []=>c
  | j::u=>if h:j<d then (kids ⟨j,h⟩).col1 u else c
lemma atArm (c:Fin q) (kids:Fin d→RT q) (i:Fin d) (u:Adr):
  At (gft c kids) [i.val] u↔At (kids i) [] u:=by
 change i.val::u ∈ []::kAdr kids↔u∈(kids i).nodes
 rw [List.mem_cons,inArms]
 constructor
 ·rintro (h | ⟨j,v,mem,eq⟩)
  ·contradiction
  ·have ji:=Fin.ext (List.cons.inj eq).1
   subst j;rwa [←(List.cons.inj eq).2]
 ·intro h;exact Or.inr ⟨i,u,h,rfl⟩
def branchOf (c:Fin q) (ks:Fin d→RT q) (i:Fin d):Br (gft c ks) []:=
 ⟨i.val,(atArm c ks i []).mpr (ks i).root⟩
def indexOf {c:Fin q} {ks:Fin d→RT q} (i:Br (gft c ks) []):Fin d:=
 ⟨i.val,by
  obtain ⟨k,_,_,eq⟩:=(inArms ..).mp ((List.mem_cons.mp i.property).resolve_left (by simp))
  have h:=(List.cons.inj eq).1;exact h▸k.isLt⟩
lemma labelArm (c:Fin q) (ks:Fin d→RT q) (i:Fin d) (u:Adr):
  (gft c ks).col1 ([i.val]++u)=(ks i).col1 u:=by simp [gft,i.isLt]
structure SameView (S:RT q) (p:Adr) (T:RT q) (r:Adr):Prop where
 region:∀u,At S p u↔At T r u
 col1:∀u,At S p u→S.col1 (p++u)=T.col1 (r++u)
lemma armView (c:Fin q) (ks:Fin d→RT q) (i:Fin d):
  SameView (gft c ks) [i.val] (ks i) []:=
 ⟨atArm c ks i,fun u _=>labelArm c ks i u⟩
lemma identical (S:RT q) (p:Adr):SameView S p S p:=⟨fun _=>Iff.rfl,fun _ _=>rfl⟩
lemma flip (h:SameView S p T r):SameView T r S p:=
 ⟨fun u=>(h.region u).symm,fun u hu=>(h.col1 u ((h.region u).mpr hu)).symm⟩
lemma tra1 (s:SameView S p S' p') (t:SameView T r T' r')
  (emb:Emb S T p r):Emb S' T' p' r':=by
 obtain ⟨e⟩:=emb
 refine ⟨⟨e.f,fun h=>(t.region _).mp (e.valid ((s.region _).mpr h)),
  fun a b eq=>e.injective ((s.region _).mpr a) ((s.region _).mpr b) eq,?_,
  fun a b=>e.infimum ((s.region _).mpr a) ((s.region _).mpr b)⟩⟩
 intro u h
 have hu:=(s.region _).mpr h
 exact (t.col1 _ (e.valid hu)).symm.trans ((e.label hu).trans (s.col1 _ hu))
abbrev Ent (s t:RT q):=Emb s t [] []
lemma ctorLaw (c t:Fin q) (a:Fin n→RT q) (b:Fin m→RT q):
  Ent (gft c a) (gft t b)↔
   (c=t∧∃f:Fin n→Fin m,(∀i j,f i=f j→ i=j)∧∀i,Ent (a i) (b (f i)))∨
   ∃j,Ent (gft c a) (b j):=by
 rw [Ent,rootsOrDive (S:=gft c a) (T:=gft t b) (p:=[]) (r:=[]) (gft c a).root (gft t b).root]
 constructor
 ·intro result
  rcases result with matched | ⟨j,e⟩
  ·obtain ⟨h⟩:=matched
   let f (i:Fin n):=indexOf (h.assign (branchOf c a i))
   refine Or.inl ⟨h.label,f,?_,?_⟩
   ·intro i j eq
    have eq':=h.injective _ _ (Subtype.ext (congrArg Fin.val eq))
    exact Fin.ext (congrArg Subtype.val eq')
   ·intro i;exact tra1 (armView c a i) (armView t b (f i)) (h.maps (branchOf c a i))
  ·exact Or.inr ⟨indexOf j,tra1 (identical _ _) (armView t b (indexOf j)) e⟩
 ·rintro (⟨eq,f,inj,ok⟩|⟨j,e⟩)
  ·refine Or.inl ⟨⟨eq,fun i=>branchOf t b (f (indexOf i)),?_,?_⟩⟩
   ·intro i j he
    exact Subtype.ext (congrArg Fin.val (inj _ _ (Fin.ext (congrArg Subtype.val he))))
   ·intro i;exact tra1 (flip (armView c a (indexOf i))) (flip (armView t b (f (indexOf i)))) (ok _)
  ·exact Or.inr ⟨branchOf t b j,tra1 (identical _ _) (flip (armView t b j)) e⟩
lemma fDive (c t:Fin q) (a:Fin n→RT q) (b:Fin m→RT q) (lt:m<n)
  (e:Ent (gft c a) (gft t b)):∃j,Ent (gft c a) (b j):=by
 rcases (ctorLaw ..).mp e with ⟨_,f,inj,_⟩ | ok
 ·let run (i:Nat):=if h:i<n then (f ⟨i,h⟩).val else 0
  obtain ⟨i,j,ij,jm,eq⟩:=MB.pigeon m run (fun i hi=>by
   have h:i<n:=by omega
   simp [run,h])
  have ib:i<n:=by omega
  have jb:j<n:=by omega
  simp [run,ib,jb] at eq
  have v:=congrArg Fin.val (inj ⟨i,ib⟩ ⟨j,jb⟩ (Fin.ext eq))
  exact False.elim ((Nat.ne_of_lt ij) v)
 ·exact ok
end NB
end

namespace CF -- CombFrontier
def native (source:List Nat):List Nat→Bool
 | []=>source.isEmpty
 | b::v=>
  match source with
  | []=>true
  | a::u=>(decide (a≤b) && native u v) || native (a::u) v
def greedy (source:List Nat):List Nat→Bool
 | []=>source.isEmpty
 | b::v=>
  match source with
  | []=>true
  | a::u=>if a≤b then greedy u v else greedy (a::u) v
lemma empty (v:List Nat):native [] v=true:=by
 cases v<;>rfl
lemma drop (a:Nat) (u v:List Nat):native (a::u) v=true→ native u v=true:=by
 induction v generalizing a u with
 | nil=>simp [native]
 | cons b v ih=>
  simp only [native,Bool.or_eq_true,Bool.and_eq_true]
  intro h
  cases u with
  | nil=>rfl
  | cons c u=>
   simp only [Bool.or_eq_true,Bool.and_eq_true]
   right
   rcases h with ⟨_,h⟩ | h
   ·exact h
   ·exact ih a (c::u) h
lemma gree (u v:List Nat):greedy u v=native u v:=by
 induction v generalizing u with
 | nil=>rfl
 | cons b v ih=>
  cases u with
  | nil=>rfl
  | cons a u=>
   by_cases h:a≤b
   ·simp only [greedy,native,h,if_true,decide_true,Bool.true_and,ih]
    cases hu:native u v with
    | true=>rfl
    | false=>
     cases hs:native (a::u) v with
     | false=>rfl
     | true=>have:=drop a u v hs;simp_all
   ·simp [greedy,native,h,ih]
lemma cancel (initial u v:List Nat):
  native (initial++u) (initial++v)=native u v:=by
 simp only [←gree]
 induction initial with
 | nil=>rfl
 | cons a w ih=>simpa [greedy] using ih
end CF
section

namespace NC2 -- NativeComb
open NB
abbrev MT:=RT 1
def leaf:MT:=gft 0 (d:=0) Fin.elim0
lemma ident (s:MT):Ent s s:=
 ⟨⟨id,fun h=>h,fun _ _ eq=>eq,fun _=>rfl,fun _ _=>rfl⟩⟩
lemma compose {s t u:MT} (a:Ent s t) (b:Ent t u):Ent s u:=by
 obtain ⟨f⟩:=a;obtain ⟨g⟩:=b
 exact ⟨⟨g.f ∘ f.f,fun h=>g.valid (f.valid h),fun hx hy eq=>f.injective hx hy
  (g.injective (f.valid hx) (f.valid hy) eq),fun h=>(g.label (f.valid h)).trans (f.label h),
  fun hx hy=>(congrArg g.f (f.infimum hx hy)).trans (g.infimum (f.valid hx) (f.valid hy))⟩⟩
lemma leafAt (t:MT):Ent leaf t:=by
 have only {a:Adr} (h:At leaf [] a):a=[]:=by
  change a∈[]::List.flatMap _ (List.finRange 0) at h
  simpa [List.finRange] using h
 exact ⟨⟨fun _=>[],fun _=>t.root,fun ha hb _=>(only ha).trans (only hb).symm,
   fun _=>Subsingleton.elim _ _,fun _ _=>rfl⟩⟩
def arity:Bool→Nat | false=>1 | true=>2
def arms (a:Bool) (s:MT) (i:Fin (arity a)):=if i.val=0 then s else leaf
def push (a:Bool) (s:MT):=gft 0 (arms a s)
def zero (a:Bool):Fin (arity a):=⟨0,by cases a<;>decide⟩
lemma notLeaf (a:Bool) (s:MT):¬ Ent (push a s) leaf:=by
 intro h
 obtain ⟨j,_⟩:=fDive _ _ (arms a s) (dumb s) (by cases a<;>decide) h
 exact j.elim0
where dumb (_:MT):Fin 0→MT:=Fin.elim0
private lemma sizeOrder {a b:Bool} (f:Fin (arity a)→Fin (arity b))
  (inj:∀i j,f i=f j→ i=j):arity a≤arity b:=by
 cases a<;>cases b<;>try decide
 change Fin 2→Fin 1 at f
 have A:=(f 0).isLt
 have B:=(f 1).isLt
 change (f 0).val<1 at A;change (f 1).val<1 at B
 have eq:=inj (0:Fin 2) (1:Fin 2) (Fin.ext (by omega))
 exact False.elim ((by decide:(0:Fin 2)≠1) eq)
lemma step (a b:Bool) (s t:MT):
  Ent (push a s) (push b t)↔
   (arity a≤arity b∧Ent s t)∨Ent (push a s) t:=by
 rw [push,push,ctorLaw]
 constructor
 ·rintro (⟨_,f,inj,kidsT⟩|⟨j,e⟩)
  ·left;refine ⟨sizeOrder f inj,?_⟩
   have e:=kidsT (zero a)
   change Ent s (arms b t (f (zero a))) at e
   unfold arms at e
   split at e
   ·exact e
   ·exact compose e (leafAt t)
  ·unfold arms at e
   split at e
   ·exact Or.inr e
   ·exact False.elim (notLeaf a s e)
 ·rintro (⟨le,sub⟩|dive)
  ·refine Or.inl ⟨rfl,fun i=>⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩,
    fun i j eq=>Fin.ext (congrArg (fun z:Fin (arity b)=>z.val) eq),?_⟩
   intro i
   by_cases z:i.val=0
   ·simpa [arms,z] using sub
   ·simpa [arms,z] using ident leaf
  ·exact Or.inr ⟨zero b,by simpa [arms,zero] using dive⟩
def tree:List Bool→MT
 | []=>leaf
 | a::xs=>push a (tree xs)
lemma exactWords (u v:List Bool):
  Ent (tree u) (tree v)↔CF.native (u.map arity) (v.map arity)=true:=by
 induction v generalizing u with
 | nil=>
  cases u with
  | nil=>exact ⟨fun _=>rfl,fun _=>ident leaf⟩
  | cons a u=>simp [List.map,CF.native,tree,notLeaf]
 | cons b v ih=>
  cases u with
  | nil=>exact ⟨fun _=>rfl,fun _=>leafAt _⟩
  | cons a u=>
   change Ent (push a (tree u)) (push b (tree v))↔_
   rw [step,ih u,show push a (tree u)=tree (a::u) from rfl,ih (a::u)]
   simp [CF.native]
lemma sizePush (a:Bool) (s:MT):(push a s).nodes.length=arity a+s.nodes.length:=by
 cases a<;>simp [push,gft,NB.kAdr,arms,arity,List.finRange,List.ofFn_succ,leaf,Nat.add_comm,Nat.add_assoc]<;>omega
lemma sizeTree (w:List Bool):(tree w).nodes.length=1+(w.map arity).sum:=by
 induction w with
 | nil=>rfl
 | cons a w ih=>simp [tree,sizePush,ih];omega
lemma natW (u v:List Bool):
  Nonempty (TR1.EmbT (real (tree u)) (real (tree v)))↔
   CF.native (u.map arity) (v.map arity)=true:=
 (NB.exact ..).symm.trans (exactWords u v)
end NC2
end

namespace FS1 -- FundingShapes
open NB
abbrev Bi:=NB.RT 2
def B:Fin 2:=0
def C:Fin 2:=1
def leaf (c:Fin 2):Bi:=gft c (d:=0) Fin.elim0
def unary (c:Fin 2) (t:Bi):Bi:=gft c (fun _:Fin 1=>t)
def fork (c:Fin 2) (s t:Bi):Bi:=gft c (fun i:Fin 2=>if i.val=0 then s else t)
def stem (c:Fin 2):Nat→Bi→Bi
 | 0,t=>t
 | n+1,t=>unary c (stem c n t)
def marked (a:Nat):Nat→Bi
 | 0=>stem C (a+1) (leaf B)
 | y+1=>stem C (a+1) (unary B (stem C y (leaf C)))
def pureC (t:NB.RT 1):Bi:=
 ⟨t.nodes,t.dis1,t.root,t.prefixClosed,fun _=>C⟩
def wrap (t:NB.RT 1):Bi:=unary B (pureC t)
end FS1
section

namespace OQ -- OrdinaryQuadrant
open TR1
abbrev Cell:=Nat × Nat
def below (a b:Cell):=a.1 ≤ b.1∧a.2 ≤ b.2
def weight (a:Cell):=1+a.1+a.2
abbrev Play:=Legal below weight
def Covered (p r:Nat) (extra xs:List Cell):=
 ∀z ∈ xs,z.1 < p∨z.2 < r∨z ∈ extra
def rect (a b m n:Nat):List Cell:=
 (List.range m).flatMap (fun i=>(List.range n).map (fun j=>(a+i,b+j)))
lemma rectLength (a b m n:Nat):(rect a b m n).length=m*n:=by
 induction m with
 | zero=>simp [rect]
 | succ m ih=>
  simp [rect,List.range_succ,List.flatMap_append,Nat.add_mul] at ih ⊢
lemma inRect (z:Cell) {a b m n:Nat}
  (x:a ≤ z.1∧z.1 < a+m) (y:b ≤ z.2∧z.2 < b+n):
  z ∈ rect a b m n:=by
 apply List.mem_flatMap.mpr
 refine ⟨z.1-a,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
 exact ⟨z.2-b,List.mem_range.mpr (by omega),Prod.ext (by dsimp;omega) (by dsimp;omega)⟩
def afterCut (p r:Nat) (x:Cell) (extra:List Cell):=
 extra ++ rect x.1 r (p-x.1) (x.2-r) ++ rect p x.2 (x.1-p) (r-x.2)
lemma coverCut {p r:Nat} {x:Cell} {xs extra:List Cell}
  (cover:Covered p r extra (x::xs)) (bad:∀z ∈ xs,¬below x z):
  Covered (min p x.1) (min r x.2) (afterCut p r x extra) xs:=by
 intro z hz
 by_cases smallX:z.1 < min p x.1
 ·exact Or.inl smallX
 by_cases smallY:z.2 < min r x.2
 ·exact Or.inr (Or.inl smallY)
 right;right
 have no:=bad z hz
 simp only [below,not_and] at no
 simp only [afterCut,List.mem_append]
 rcases cover z (List.mem_cons_of_mem _ hz) with h | h | h
 ·left;right;apply inRect<;>constructor<;>omega
 ·right;apply inRect<;>constructor<;>omega
 ·exact Or.inl (Or.inl h)
lemma linearPow (k:Nat):k+1 ≤ 2^k:=by
 induction k with
 | zero=>decide
 | succ k ih=>rw [Nat.pow_succ];omega
lemma pay (B A:Nat) (h:B+2 ≤ A) (d:Nat) (pos:0<d):
  A+1+d*B+d*d ≤ 2^d*A:=by
 cases d with
 | zero=>omega
 | succ k=>
  induction k with
  | zero=>simp<;>omega
  | succ k ih=>
   let d:=k+1
   specialize ih (by omega)
   change A+1+d*B+d*d ≤ 2^d*A at ih
   change A+1+(d+1)*B+(d+1)*(d+1) ≤ 2^(d+1)*A
   have extra:B+2*d+1 ≤ 2^d*A:=by
    have t:=Nat.mul_le_mul_right A (linearPow d)
    have u:=Nat.mul_le_mul_left d (by omega:2≤A)
    rw [Nat.add_mul] at t
    omega
   rw [Nat.pow_succ,Nat.mul_assoc,show 2*A=A+A by omega,Nat.mul_add]
   simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
   omega
lemma stripCost {k k' w e d t:Nat} (clock:k+2≤w) (drop:k=k'+d)
  (pos:0<d) (span:t+1≤w-k+d):
  2^k'*(w+1+(e+d*t)-k'+2) ≤ 2^k*(w+e-k+2):=by
 let B:=w-k
 let A:=w+e-k+2
 have a:B+2 ≤ A:=by dsimp [B,A];omega
 have budget:=pay B A a d pos
 have avail:t+1 ≤ B+d:=span
 have u:=Nat.mul_le_mul_left d avail
 simp only [Nat.mul_add,Nat.mul_one] at u
 have inside:w+1+(e+d*t)-k'+2 ≤ 2^d*A:=by
  dsimp only [A] at *
  omega
 rw [drop,Nat.pow_add,Nat.mul_assoc]
 dsimp [A] at inside
 rw [drop] at inside
 exact Nat.mul_le_mul_left _ inside
lemma anyCutCost {p r w e:Nat} {x:Cell} (clock:p+r+2≤w)
  (afford:weight x ≤ w) (hit:x.1 < p∨x.2 < r):
  let k':=min p x.1 + min r x.2
  2^k'*(w+1+(e+(p-x.1)*(x.2-r)+(x.1-p)*(r-x.2))-k'+2) ≤
   2^(p+r)*(w+e-(p+r)+2):=by
 dsimp only
 unfold weight at afford
 by_cases hp:x.1<p<;>by_cases hr:x.2<r
 ·have h1:=Nat.min_eq_right (Nat.le_of_lt hp)
  have h2:=Nat.min_eq_right (Nat.le_of_lt hr)
  rw [h1,h2,Nat.sub_eq_zero_of_le (Nat.le_of_lt hr),Nat.sub_eq_zero_of_le (Nat.le_of_lt hp)]
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  have result:=stripCost (k:=p+r) (k':=x.1+x.2) (e:=e) (d:=p+r-(x.1+x.2))
   (t:=0) clock (by omega) (by omega) (by omega)
  simpa using result
 ·rw [Nat.min_eq_right (Nat.le_of_lt hp),Nat.min_eq_left (by omega:r≤x.2),
   Nat.sub_eq_zero_of_le (Nat.le_of_lt hp)]
  simp only [Nat.zero_mul,Nat.add_zero]
  exact stripCost clock (by omega) (by omega) (by omega)
 ·rw [Nat.min_eq_left (by omega:p≤x.1),Nat.min_eq_right (Nat.le_of_lt hr),
   Nat.sub_eq_zero_of_le (Nat.le_of_lt hr)]
  simp only [Nat.mul_zero,Nat.add_zero]
  rw [Nat.mul_comm (x.1-p)]
  exact stripCost clock (by omega) (by omega) (by omega)
 ·omega
lemma coverUpper {xs:List Cell} {p r w:Nat} {extra:List Cell}
  (legal:Play w xs) (cover:Covered p r extra xs) (clock:p+r+2≤w):
  w+xs.length+2 ≤ 2^(p+r)*(w+extra.length-(p+r)+2):=by
 induction xs generalizing p r w extra with
 | nil=>
  simp only [List.length_nil,Nat.add_zero]
  let A:=w+extra.length-(p+r)+2
  have size:w+2 ≤ A+(p+r):=by dsimp [A];omega
  have h:=Nat.mul_le_mul_right A (linearPow (p+r))
  have h':=Nat.mul_le_mul_left (p+r) (by dsimp [A];omega:1≤A)
  rw [Nat.add_mul,Nat.one_mul] at h
  simp only [Nat.mul_one] at h'
  change w+2 ≤ 2^(p+r)*A
  omega
 | cons x xs ih=>
  obtain ⟨afford,bad,tail⟩:=legal
  by_cases hit:x.1<p∨x.2<r
  ·have ub:=ih tail (coverCut cover bad) (by omega)
   have cost:=anyCutCost (e:=extra.length) clock afford hit
   simp only [afterCut,List.length_append,rectLength] at ub
   simp only [List.length_cons]
   omega
  ·have hx:=cover x (List.mem_cons_self ..)
   have mem:x ∈ extra:=hx.elim (fun h=>(hit (Or.inl h)).elim) (fun h=>h.resolve_left (fun e=>hit (Or.inr e)))
   have cov:Covered p r (extra.erase x) xs:=by
    intro z hz
    rcases cover z (List.mem_cons_of_mem x hz) with h | h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h)
    ·have neq:z ≠ x:=by
      rintro rfl
      exact bad z hz ⟨Nat.le_refl _,Nat.le_refl _⟩
     exact Or.inr (Or.inr ((List.mem_erase_of_ne neq).mpr h))
   have ub:=ih tail cov (by omega)
   have len:=List.length_erase_of_mem mem
   have eq:w+1+(extra.erase x).length-(p+r)+2=w+extra.length-(p+r)+2:=by
    have positive:=List.length_pos_of_mem mem
    omega
   rw [eq] at ub
   simp only [List.length_cons]
   omega
lemma allUpper {xs:List Cell} {s:Nat} (legal:Play s xs):
  s+xs.length+2 ≤ 2^(s+1):=by
 cases xs with
 | nil=>
  simp only [List.length_nil,Nat.add_zero]
  exact linearPow (s+1)
 | cons x xs=>
  obtain ⟨afford,bad,tail⟩:=legal
  unfold weight at afford
  have cov:Covered x.1 x.2 [] xs:=by
   intro z hz
   have h:=bad z hz
   simp only [below,not_and] at h
   by_cases c:z.1<x.1
   ·exact Or.inl c
   ·exact Or.inr (Or.inl (by have:=h (by omega);omega))
  let k:=x.1+x.2
  let t:=s-1-k
  have idx:s+1=k+(t+2):=by dsimp [k,t];omega
  have coef:s+1+(0:Nat)-k+2=t+4:=by dsimp [k,t];omega
  have upper:=coverUpper tail cov (by omega)
  simp only [List.length_nil] at upper
  change s+1+xs.length+2 ≤ 2^k*(s+1+0-k+2) at upper
  rw [coef] at upper
  have h:=linearPow t
  have po:=Nat.two_pow_pos t
  have shift:t+4 ≤ 2^(t+2):=by rw [Nat.pow_succ,Nat.pow_succ];omega
  have fit:=Nat.mul_le_mul_left (2^k) shift
  rw [idx,Nat.pow_add]
  simp only [List.length_cons]
  omega
def row (i:Nat):Nat→List Cell
 | 0=>[]
 | m+1=>(i,m)::row i m
lemma rowLength (i m:Nat):(row i m).length=m:=by
 induction m with
 | zero=>rfl
 | succ m ih=>simp [row,ih]
lemma rowMember {i m:Nat} {z:Cell} (h:z∈row i m):z.1=i∧z.2< m:=by
 induction m with
 | zero=>simp [row] at h
 | succ m ih=>
  rcases List.mem_cons.mp h with rfl | mem
  ·exact ⟨rfl,Nat.lt_succ_self _⟩
  ·obtain ⟨a,b⟩:=ih mem
   exact ⟨a,by omega⟩
lemma rowPlay {i m w:Nat} (fits:i+m≤w):Play w (row i m):=by
 induction m generalizing w with
 | zero=>trivial
 | succ m ih=>
  refine ⟨by dsimp [weight];omega,?_,ih (by omega)⟩
  intro z hz cmp
  have less:=(rowMember hz).2
  exact Nat.not_le_of_lt less cmp.2
lemma appendPlay {xs ys:List Cell} {w:Nat} (a:Play w xs)
  (b:Play (w+xs.length) ys) (cross:∀x∈xs,∀y∈ys,¬below x y):
  Play w (xs++ys):=by
 induction xs generalizing w with
 | nil=>simpa using b
 | cons x xs ih=>
  refine ⟨a.1,?_,?_⟩
  ·intro z hz
   exact (List.mem_append.mp hz).elim (a.2.1 z) (cross x (by simp) z)
  ·apply ih a.2.2
   ·simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b
   ·exact fun z hz=>cross z (List.mem_cons_of_mem _ hz)
lemma reachColumns (m w:Nat) (sized:m≤w):
  ∃xs,Play w xs∧(∀z∈xs,z.1< m)∧w+xs.length+2=2^m*(w-m+2):=by
 induction m generalizing w with
 | zero=>exact ⟨[],trivial,by simp,by simp⟩
 | succ m ih=>
  let line:=row m (w-m)
  have len:line.length=w-m:=rowLength ..
  let t:=w+line.length
  obtain ⟨ys,hy,small,clock⟩:=ih t (by dsimp [t];omega)
  have hp:Play w line:=rowPlay (by omega)
  refine ⟨line++ys,appendPlay hp hy ?_,?_,?_⟩
  ·intro x hx y hy' cmp
   have a:=(rowMember hx).1
   have b:=small y hy'
   have c:=cmp.1
   omega
  ·intro z hz
   rcases List.mem_append.mp hz with h | h
   ·have:=(rowMember h).1
    omega
   ·have:=small z h
    omega
  ·have c:t-m+2=2*(w-(m+1)+2):=by dsimp [t];omega
   rw [c] at clock
   simp only [List.length_append,Nat.pow_succ,Nat.mul_assoc]
   dsimp [t] at clock
   omega
lemma exaC (s:Nat):
  (∃xs,Play s xs∧s+xs.length+2=2^(s+1))∧
  (∀xs,Play s xs→ s+xs.length+2≤2^(s+1)):=by
 obtain ⟨xs,legal,_,eq⟩:=reachColumns s s (Nat.le_refl _)
 refine ⟨⟨xs,legal,?_⟩,fun _ h=>allUpper h⟩
 simpa [Nat.pow_succ] using eq
end OQ
end

namespace DE -- DecimalExchange
open TR1
lemma outsidePlay {α:Type} (R:α→α→Prop) (cost:α→Nat)
  (inside:α→Bool) {xs:List α} {old w:Nat}
  (h:Legal R cost old xs)
  (fits:∀x ∈ xs,inside x=false→ cost x ≤ w):
  Legal R cost w (xs.filter (fun x=>!(inside x))):=by
 induction xs generalizing old w with
 | nil=>trivial
 | cons x xs ih=>
  have tail:=h.2.2
  by_cases take:inside x=false
  ·simp only [List.filter_cons,Bool.not_eq_true',take,if_true]
   refine ⟨fits x (List.mem_cons_self ..) take,?_,?_⟩
   ·intro y hy
    exact h.2.1 y (List.mem_filter.mp hy).1
   ·exact ih tail (fun y hy e=>Nat.le_trans (fits y (List.mem_cons_of_mem _ hy) e) (by omega))
  ·have yes:inside x=true:=by cases a:inside x<;>simp_all
   simp [yes]
   exact ih tail (fun y hy e=>fits y (List.mem_cons_of_mem _ hy) e)
lemma insidePlay {α:Type} (R:α→α→Prop) (cost:α→Nat)
  (inside:α→Bool) {xs:List α} {j:Nat} (h:Legal R cost j xs):
  Legal R cost (j+(xs.filter fun x=>!(inside x)).length) (xs.filter inside):=by
 induction xs generalizing j with
 | nil=>trivial
 | cons x xs ih=>
  cases e:inside x with
  | false=>
   simp only [List.filter_cons,e,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons]
   have v:=ih h.2.2
   simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v
  | true=>
   simp [e]
   refine ⟨Nat.le_trans h.1 (by omega),?_,?_⟩
   ·intro z hz
    exact h.2.1 z (List.mem_filter.mp hz).1
   ·simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2.2
lemma join {α:Type} {R:α→α→Prop} {cost:α→Nat} {xs ys:List α}
  {j:Nat} (a:Legal R cost j xs) (b:Legal R cost (j+xs.length) ys)
  (cross:∀x∈xs,∀y∈ys,¬R x y):Legal R cost j (xs++ys):=by
 induction xs generalizing j with
 | nil=>simpa using b
 | cons x xs ih=>
  refine ⟨a.1,?_,?_⟩
  ·intro z hz
   exact (List.mem_append.mp hz).elim (a.2.1 z) (cross x (by simp) z)
  ·apply ih a.2.2
   ·simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b
   ·exact fun y hy=>cross y (List.mem_cons_of_mem _ hy)
lemma moveOutsidersFirst {α:Type} {R:α→α→Prop} {cost:α→Nat}
  (inside:α→Bool) (ideal:∀x y,R x y→ inside y=true→ inside x=true)
  {j:Nat} {xs:List α} (h:Legal R cost j xs)
  (fits:∀x ∈ xs,inside x=false→ cost x≤j):
  let ys:=(xs.filter fun x=>!(inside x)) ++ xs.filter inside
  Legal R cost j ys∧ys.length=xs.length:=by
 dsimp only
 constructor
 ·apply join (outsidePlay _ _ inside h fits) (insidePlay _ _ inside h)
  intro x hx y hy rel
  have a:=(List.mem_filter.mp hx).2
  have b:=(List.mem_filter.mp hy).2
  simp [ideal x y rel b] at a
 ·clear fits h
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
   simp only [List.length_append,List.filter_cons,List.length_cons] at *
   cases e:inside x<;>simp [e] at *<;>omega
lemma additiveReplay {α β:Type} {R:α→α→Prop} {S:β→β→Prop}
  {f:α→β} {a:α→Nat} {b:β→Nat} {c w:Nat}
  (reflect:∀x y,S (f x) (f y)→R x y)
  (cost:∀x,b (f x) ≤ a x+c) {xs:List α} (h:Legal R a w xs):
  Legal S b (w+c) (xs.map f):=by
 induction xs generalizing w with
 | nil=>trivial
 | cons x xs ih=>
  refine ⟨by have:=cost x;have:=h.1;omega,?_,?_⟩
  ·intro y hy rel
   obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
   exact h.2.1 z hz (reflect x z rel)
  ·simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using ih h.2.2
end DE
section

namespace FP1 -- FundingPaths
open FS1 NB
private lemma nodU (c:Fin 2) (T:Bi) (v:Adr):
  v∈(unary c T).nodes↔v=[]∨∃u∈T.nodes,v=0::u:=by
 simp [unary,gft,kAdr,List.finRange,List.ofFn_succ,List.mem_map,eq_comm]
private lemma colUnary (c:Fin 2) (T:Bi) (u:Adr):
  (unary c T).col1 (0::u)=T.col1 u:=by
 exact labelArm c (fun _:Fin 1=>T) 0 u
private def tailB:Nat→Bi
 | 0=>leaf B
 | y+1=>unary B (stem C y (leaf C))
private def path (x y:Nat):=stem C x (tailB y)
private lemma asPath (a b:Nat):marked a b=path (a+1) b:=by cases b<;>rfl
private lemma steS (c:Fin 2) (n:Nat) (T:Bi):
  (stem c n T).nodes.length=n+T.nodes.length:=by
 induction n with
 | zero=>simp [FS1.stem]
 | succ n ih=>
  simp [FS1.stem,unary,gft,kAdr,List.finRange,List.ofFn_succ,ih,Nat.add_assoc,Nat.add_comm];omega
private lemma tailSize (y:Nat):(tailB y).nodes.length=1+y:=by
 cases y with
 | zero=>rfl
 | succ n=>
  change (stem B 1 (stem C n (leaf C))).nodes.length=_
  rw [steS,steS];change 1+(n+1)=1+(n+1);rfl
lemma markedCost (a b:Nat):(real (marked a b)).n=2+a+b:=by
 change (marked a b).nodes.length=_
 rw [asPath,path,steS,tailSize];omega
private def HasB (T:Bi):=∃u∈T.nodes,T.col1 u=B
private def AllC (T:Bi):=∀u∈T.nodes,T.col1 u=C
private lemma carries {S T:Bi} (e:Ent S T) (h:HasB S):HasB T:=by
 obtain ⟨map⟩:=e;obtain ⟨u,hu,col⟩:=h
 exact ⟨map.f u,map.valid hu,(map.label hu).trans col⟩
private lemma incompatible {T:Bi} (pure:AllC T) (h:HasB T):False:=by
 obtain ⟨u,hu,col⟩:=h
 exact (by decide:C≠B) ((pure u hu).symm.trans col)
private lemma stemC_pure {T:Bi} (h:AllC T) (n:Nat):AllC (stem C n T):=by
 induction n with
 | zero=>exact h
 | succ n ih=>
  intro u hu;rcases (nodU ..).mp hu with rfl|⟨v,hv,rfl⟩
  ·rfl
  ·exact (colUnary ..).trans (ih v hv)
private lemma cLeaf:AllC (leaf C):=by
 intro u hu
 have eq:u=[]:=by simpa [leaf,gft,kAdr,List.finRange] using hu
 subst u;rfl
private lemma tailContains (y:Nat):HasB (tailB y):=by
 refine ⟨[],(tailB y).root,?_⟩
 cases y<;>rfl
private lemma pathContains (x y:Nat):HasB (path x y):=by
 induction x with
 | zero=>exact tailContains _
 | succ x ih=>
  obtain ⟨u,hu,col⟩:=ih
  exact ⟨0::u,(nodU ..).mpr (Or.inr ⟨u,hu,rfl⟩),(colUnary ..).trans col⟩
lemma markedContains (a b:Nat):∃v,(real (marked a b)).col1 v=B:=by
 rw [asPath]
 obtain ⟨u,hu,col⟩:=pathContains (a+1) b
 exact ⟨number _ u hu,(congrArg (path (a+1) b).col1 (numS _ _ _)).trans col⟩
private lemma unaryCases {a b:Fin 2} {S T:Bi} (e:Ent (unary a S) (unary b T)):
  (a=b∧Ent S T)∨Ent (unary a S) T:=by
 rcases (ctorLaw ..).mp e with ⟨eq,_,_,m⟩|⟨_,d⟩
 ·exact Or.inl ⟨eq,m 0⟩
 ·exact Or.inr d
private lemma leafToUnary {a b:Fin 2} {T:Bi} (e:Ent (leaf a) (unary b T)):
  a=b∨Ent (leaf a) T:=by
 rcases (ctorLaw ..).mp e with ⟨eq,_⟩|⟨_,d⟩
 ·exact Or.inl eq
 ·exact Or.inr d
private lemma tailIntoUnary (y:Nat) (T:Bi) (e:Ent (tailB y) (unary C T)):
  Ent (tailB y) T:=by
 cases y with
 | zero=>exact (leafToUnary e).resolve_left (by decide)
 | succ n=>
  rcases unaryCases e with ⟨eq,_⟩ | d
  ·exact False.elim ((by decide:B≠C) eq)
  ·exact d
private lemma notUnderB (x y:Nat) {S:Bi} (h:AllC S):
  ¬Ent (path (x+1) y) (unary B S):=by
 intro e
 rcases unaryCases e with ⟨eq,_⟩ | dive
 ·exact (by decide:C≠B) eq
 ·exact incompatible h (carries dive (pathContains (x+1) y))
private lemma notTail (x y z:Nat):¬Ent (path (x+1) y) (tailB z):=by
 cases z with
 | zero=>
  intro e
  obtain ⟨j,_⟩:=fDive C B (fun _:Fin 1=>path x y) (m:=0) Fin.elim0 (by decide) e
  exact j.elim0
 | succ z=>exact notUnderB _ _ (stemC_pure cLeaf _)
lemma addressSize {S T:NB.RT q} (e:Ent S T):
  S.nodes.length≤T.nodes.length:=by
 obtain ⟨f⟩:=(NB.exact ..).mp e
 apply Nat.le_of_not_gt;intro small
 let v (i:Nat):=if h:i<S.nodes.length then (f.f ⟨i,h⟩).val else 0
 obtain ⟨i,j,ij,jb,eq⟩:=MB.pigeon T.nodes.length v (fun i h=>by
  have z:i<S.nodes.length:=by omega
  simp only [v,dif_pos z];exact (f.f ⟨i,z⟩).isLt)
 have u:i<S.nodes.length:=by omega
 have w:j<S.nodes.length:=by omega
 simp only [v,dif_pos u,dif_pos w] at eq
 exact (Nat.ne_of_lt ij) (congrArg Fin.val (f.inj (Fin.ext eq)))
private lemma reflectPath (x y z t:Nat) (e:Ent (path x y) (path z t)):
  x≤z∧y≤t:=by
 induction z generalizing x with
 | zero=>
  cases x with
  | zero=>
   have h:=addressSize e
   change (tailB y).nodes.length≤(tailB t).nodes.length at h
   rw [tailSize,tailSize] at h;omega
  | succ x=>exact (notTail x y t e).elim
 | succ z ih=>
  cases x with
  | zero=>
   obtain ⟨_,bound⟩:=ih 0 (tailIntoUnary y _ e)
   exact ⟨Nat.zero_le _,bound⟩
  | succ x=>
   rcases unaryCases e with ⟨_,match_⟩ | dive
   ·have h:=ih x match_
    exact ⟨Nat.succ_le_succ h.1,h.2⟩
   ·have h:=ih (x+1) dive
    exact ⟨Nat.le_trans h.1 (Nat.le_succ _),h.2⟩
lemma markedReflect (a b c d:Nat)
  (e:Nonempty (TR1.EmbT (real (marked a b)) (real (marked c d)))):
  a≤c∧b≤d:=by
 rw [asPath,asPath] at e
 obtain ⟨a',b'⟩:=reflectPath _ _ _ _ ((NB.exact ..).mpr e)
 exact ⟨by omega,b'⟩
lemma markedVsWrap (a b:Nat) (T:NB.RT 1):
  ¬Nonempty (TR1.EmbT (real (marked a b)) (real (wrap T))):=by
 intro e;rw [asPath] at e
 exact notUnderB _ _ (fun _ _=>rfl:AllC (pureC T)) ((NB.exact ..).mpr e)
lemma sch:∃xs:List (TR1.RT 2),TR1.TL 8 xs∧xs.length=247∧
  ∀T∈xs,∃a b,T=real (marked a b):=by
 obtain ⟨⟨ys,ok,time⟩,_⟩:=OQ.exaC 7
 let f (p:OQ.Cell):=real (marked p.1 p.2)
 have replay:TR1.TL (7+1) (ys.map f):=
  DE.additiveReplay (c:=1)
   (fun p r e=>markedReflect p.1 p.2 r.1 r.2 e)
   (by intro p;change (real (marked p.1 p.2)).n≤OQ.weight p+1
       rw [markedCost];unfold OQ.weight;omega) ok
 have n:ys.length=247:=by change 7+ys.length+2=256 at time;omega
 refine ⟨ys.map f,replay,by simpa using n,?_⟩
 intro T ht;obtain ⟨p,_,rfl⟩:=List.mem_map.mp ht
 exact ⟨p.1,p.2,rfl⟩
private def UniqueB (T:Bi):=∀u v,u∈T.nodes→ v∈T.nodes→
 T.col1 u=B→T.col1 v=B→ u=v
private def Linear (T:Bi):=∀u v,u∈T.nodes→ v∈T.nodes→
 meet u v=u∨meet u v=v
private lemma leafOnly {c:Fin 2} {u:Adr} (h:u∈(leaf c).nodes):u=[]:=by
 simpa [leaf,gft,kAdr,List.finRange] using h
private lemma uniqueAtStem {T:Bi} (h:UniqueB T) (n:Nat):
  UniqueB (FS1.stem C n T):=by
 induction n with
 | zero=>exact h
 | succ n ih=>
  intro u v hu hv cu cv
  rcases (nodU ..).mp hu with rfl|⟨i,hi,rfl⟩
  ·exact ((by decide:C≠B) cu).elim
  rcases (nodU ..).mp hv with rfl|⟨j,hj,rfl⟩
  ·exact ((by decide:C≠B) cv).elim
  exact congrArg (0::·) (ih i j hi hj ((colUnary ..).symm.trans cu) ((colUnary ..).symm.trans cv))
lemma markedUniqueB (a b:Nat):∀u v,u∈(marked a b).nodes→ v∈(marked a b).nodes→
  (marked a b).col1 u=B→(marked a b).col1 v=B→ u=v:=by
 rw [asPath,path]
 apply uniqueAtStem
 cases b with
 | zero=>intro u v hu hv _ _;exact (leafOnly hu).trans (leafOnly hv).symm
 | succ n=>
  let T:=FS1.stem C n (leaf C)
  have only {u} (hu:u∈(unary B T).nodes) (cu:(unary B T).col1 u=B):u=[]:=by
   rcases (nodU ..).mp hu with rfl|⟨v,hv,rfl⟩
   ·rfl
   ·have both:=((stemC_pure cLeaf n v hv).symm.trans ((colUnary ..).symm.trans cu))
    exact ((by decide:C≠B) both).elim
  intro u v hu hv cu cv;exact (only hu cu).trans (only hv cv).symm
private lemma linearLeaf (c:Fin 2):Linear (leaf c):=by
 intro u v hu hv;obtain rfl:=leafOnly hu;exact Or.inl rfl
private lemma linearUnary (c:Fin 2) {T:Bi} (h:Linear T):Linear (unary c T):=by
 intro u v hu hv
 rcases (nodU ..).mp hu with rfl|⟨a,ha,rfl⟩
 ·exact Or.inl rfl
 rcases (nodU ..).mp hv with rfl|⟨b,hb,rfl⟩
 ·exact Or.inr rfl
 rcases h a b ha hb with eq|eq
 ·exact Or.inl (by rw [same,eq])
 ·exact Or.inr (by rw [same,eq])
private lemma linearStem (n:Nat) {T:Bi} (h:Linear T):Linear (FS1.stem C n T):=by
 induction n with
 | zero=>exact h
 | succ n ih=>exact linearUnary _ ih
lemma markedLinear (a b:Nat):∀u v,u∈(marked a b).nodes→ v∈(marked a b).nodes→
  meet u v=u∨meet u v=v:=by
 rw [asPath,path];apply linearStem
 cases b with
 | zero=>exact linearLeaf _
 | succ n=>exact linearUnary _ (linearStem n (linearLeaf _))
end FP1
end

namespace GE1 -- GlobalExchange
open TR1 ST1
noncomputable def peak {q:Nat} (t:Nat) (A:RT q→Prop):=(attained q t A).choose
lemma peakS {q:Nat} (t:Nat) (A:RT q→Prop):
  (∃xs,TL t xs∧Permit A xs∧xs.length=peak t A)∧
  ∀xs,TL t xs→Permit A xs→ xs.length≤peak t A:=
 (attained q t A).choose_spec
lemma splitL {α:Type} {R:α→α→Prop} {w:α→Nat} {xs ys:List α} {t:Nat}
  (good:Legal R w t (xs++ys)):
  Legal R w t xs∧Legal R w (t+xs.length) ys∧∀x∈xs,∀y∈ys,¬R x y:=by
 induction xs generalizing t with
 | nil=>exact ⟨trivial,good,by simp⟩
 | cons x xs ih=>
  obtain ⟨le,ok,cross⟩:=ih good.2.2
  refine ⟨⟨good.1,fun y hy=>good.2.1 _ (List.mem_append_left _ hy),le⟩,
   by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok,?_⟩
  intro z hz y hy
  rcases List.mem_cons.mp hz with rfl|mem
  ·exact good.2.1 y (List.mem_append_right _ hy)
  ·exact cross z mem y hy
lemma splitAt {α:Type} (P:α→Prop) (xs:List α):
  ∃pre tail,xs=pre++tail∧(∀z∈pre,¬P z)∧
    (tail=[]∨∃y rest,tail=y::rest∧P y):=by
 classical
 induction xs with
 | nil=>exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
 | cons x xs ih=>
  by_cases hx:P x
  ·exact ⟨[],x::xs,rfl,by simp,Or.inr ⟨x,xs,rfl,hx⟩⟩
  ·obtain ⟨pre,tail,eq,all,kind⟩:=ih
   exact ⟨x::pre,tail,by rw [eq];rfl,by
    intro y hy;rcases List.mem_cons.mp hy with rfl | mem
    ·exact hx
    ·exact all y mem,kind⟩
def Out (A I:RT q→Prop) (x:RT q):=A x∧¬I x
def Inside (A I:RT q→Prop) (x:RT q):=A x∧I x
def Aff {q:Nat} (t:Nat) (A I:RT q→Prop):=
 ∀(pre:List (RT q)) (y:RT q) (rest:List (RT q)),
  TL t (pre++y::rest)→Permit A (pre++y::rest)→
  (pre++y::rest).length=peak t A→(∀x∈pre,¬I x)→I y→
  ∀x∈rest,¬I x→ x.n≤t+pre.length
lemma affH {q t:Nat} (A I:RT q→Prop)
  (ideal:∀x y:RT q,Nonempty (EmbT x y)→I y→I x)
  (pre tail:List (RT q)) (play:TL t (pre++tail)) (perm:Permit A (pre++tail))
  (out:∀x∈pre,¬I x) (cheap:∀x∈tail,¬I x→ x.n≤t+pre.length):
  (pre++tail).length≤peak t (Out A I)+peak (t+peak t (Out A I)) (Inside A I):=by
 classical
 let o:=peak t (Out A I)
 let v:=peak (t+o) (Inside A I)
 change _≤o+v
 obtain ⟨prefixOk,after,cross⟩:=splitL play
 let test (x:RT q):=decide (I x)
 let evacuated:=tail.filter (fun x=>!(test x))
 let kept:=tail.filter test
 have fits:∀x∈tail,test x=false→ x.n≤t+pre.length:=
  fun x hx neg=>cheap x hx (by simpa [test] using neg)
 have sorted:=DE.moveOutsidersFirst
  (R:=fun x y:RT q=>Nonempty (EmbT x y)) (cost:=RT.n) test
  (fun x y e h=>by simpa [test] using ideal x y e (of_decide_eq_true h)) after fits
 obtain ⟨evOk,keepOk,_⟩:=splitL (xs:=evacuated) (ys:=kept) sorted.1
 have outLegal:TL t (pre++evacuated):=
  DE.join prefixOk evOk (fun x hx y hy=>cross x hx y (List.mem_filter.mp hy).1)
 have bound:(pre++evacuated).length≤o:=(peakS t (Out A I)).2 _ outLegal (by
  intro x hx
  rcases List.mem_append.mp hx with a|b
  ·exact ⟨perm x (List.mem_append_left _ a),out x a⟩
  ·have both:=List.mem_filter.mp b
   exact ⟨perm x (List.mem_append_right _ both.1),by simpa [test] using both.2⟩)
 have legalIn:TL (t+o) kept:=relax keepOk (by simp at bound;omega)
 have boundIn:kept.length≤v:=(peakS _ (Inside A I)).2 _ legalIn (by
  intro x hx
  have both:=List.mem_filter.mp hx
  exact ⟨perm x (List.mem_append_right _ both.1),of_decide_eq_true both.2⟩)
 have len:evacuated.length+kept.length=tail.length:=by simpa using sorted.2
 simp only [List.length_append] at bound ⊢
 omega
lemma factor {q t:Nat} (A I:RT q→Prop)
  (ideal:∀x y:RT q,Nonempty (EmbT x y)→I y→I x)
  (afford:Aff t A I):
  peak t A=peak t (Out A I)+peak (t+peak t (Out A I)) (Inside A I):=by
 classical
 let o:=peak t (Out A I)
 let v:=peak (t+o) (Inside A I)
 change peak t A=o+v
 apply Nat.le_antisymm
 ·obtain ⟨xs,play,perm,maximal⟩:=(peakS t A).1
  obtain ⟨pre,tail,eq,out,kind⟩:=splitAt I xs
  subst xs
  rw [←maximal]
  apply affH A I ideal pre tail play perm out
  intro x hx ni
  rcases kind with rfl|⟨y,rest,rfl,iy⟩
  ·contradiction
  ·rcases List.mem_cons.mp hx with rfl|mem
   ·exact (ni iy).elim
   ·exact afford pre y rest play perm maximal out iy x mem ni
 ·obtain ⟨pre,lp,ap,hp⟩:=(peakS t (Out A I)).1
  obtain ⟨tail,lt,at_,ht⟩:=(peakS (t+o) (Inside A I)).1
  have play:TL t (pre++tail):=DE.join lp
   (by change TL (t+pre.length) tail;rw [hp];exact lt)
   (fun x hx y hy e=>(ap x hx).2 (ideal x y e (at_ y hy).2))
  have:=(peakS t A).2 _ play (fun x hx=>(List.mem_append.mp hx).elim
   (fun h=>(ap x h).1) (fun h=>(at_ x h).1))
  simpa [List.length_append,hp,ht] using this
end GE1
section

namespace CO -- ColourOpening
open TR1 ST1
def single (c:Fin q):RT q where
 n:=1
 nonempty:=by decide
 meet _ _:=0
 col1 _:=c
 idem x:=Subsingleton.elim _ _
 comm _ _:=rfl
 assoc _ _ _:=rfl
 ancestorsLinear _ _ _ _ _:=Or.inl (Subsingleton.elim _ _)
lemma hit (c:Fin q) (T:RT q):
  Nonempty (EmbT (single c) T)↔∃x,T.col1 x=c:=by
 constructor
 ·rintro ⟨e⟩;exact ⟨e.f ⟨0,Nat.zero_lt_succ 0⟩,e.label _⟩
 ·rintro ⟨x,h⟩
  exact ⟨⟨fun _=>x,fun {_ _} _=>Subsingleton.elim (α:=Fin 1) _ _,
       fun _=>h,fun _ _=>(T.idem x).symm⟩⟩
lemma fitsOne {T:RT q} (size:T.n≤1):∃c:Fin q,∀U:RT q,
  Nonempty (EmbT T U)↔∃x,U.col1 x=c:=by
 let r:Fin T.n:=⟨0,T.nonempty⟩
 have eq (x y:Fin T.n):x=y:=by apply Fin.ext;have:=x.isLt;have:=y.isLt;omega
 refine ⟨T.col1 r,fun U=>⟨fun ⟨e⟩=>⟨e.f r,e.label r⟩,?_⟩⟩
 rintro ⟨u,hu⟩
 exact ⟨⟨fun _=>u,fun {_ _} _=>eq _ _,fun x=>hu.trans (congrArg T.col1 (eq r x)),
      fun _ _=>(U.idem u).symm⟩⟩
lemma opening {T:RT q} (fit:T.n≤1):
  ∃c:Fin q,∀xs,TL 1 (T::xs)↔
    (∀U∈xs,∀x,U.col1 x≠c)∧TL 2 xs:=by
 obtain ⟨c,exactHit⟩:=fitsOne fit
 refine ⟨c,fun xs=>⟨fun h=>⟨fun U hu x eq=>h.2.1 U hu ((exactHit _).mpr ⟨x,eq⟩),h.2.2⟩,?_⟩⟩
 rintro ⟨avoids,tail⟩
 exact ⟨fit,fun U hu e=>let ⟨x,h⟩:=(exactHit U).mp e;avoids U hu x h,tail⟩
end CO
end

namespace DI -- DeleteIndex
def skip (r:Fin n) (i:Fin (n-1)):Fin n:=
 ⟨if i.val<r.val then i.val else i.val+1,by split<;>have:=i.isLt<;>omega⟩
lemma miss (r:Fin n) (i:Fin (n-1)):skip r i≠r:=by
 intro eq;have v:=congrArg Fin.val eq
 simp only [skip] at v
 split at v<;>omega
lemma skipInj (r:Fin n) {i j:Fin (n-1)} (eq:skip r i=skip r j):i=j:=by
 apply Fin.ext;have v:=congrArg Fin.val eq
 simp only [skip] at v
 split at v<;>split at v<;>omega
def undo (r x:Fin n) (ne:x≠r):Fin (n-1):=
 ⟨if x.val<r.val then x.val else x.val-1,by
  have:=x.isLt;have:=r.isLt
  have nv:x.val≠r.val:=fun h=>ne (Fin.ext h)
  split<;>omega⟩
lemma back (r x:Fin n) (ne:x≠r):skip r (undo r x ne)=x:=by
 apply Fin.ext
 have nv:x.val≠r.val:=fun h=>ne (Fin.ext h)
 simp only [skip,undo]
 split<;>(repeat' split)<;>omega
end DI
section

namespace MP1 -- MarkedPruning
open TR1 ST1 GE1 DI
def Contains (c:Fin q) (T:RT q):=∃x,T.col1 x=c
private lemma cutVertex (T:RT q) (keep:V T→Prop)
  (stable:∀x y,keep x→ keep y→ keep (T.meet x y))
  (other:∃x,¬keep x):
  ∃r:V T,¬keep r∧∀x y:V T,x≠r→ y≠r→T.meet x y≠r:=by
 obtain ⟨v,vm⟩:=other
 obtain ⟨_,⟨r,rm,rfl⟩,maxDepth⟩:=MB.minimum
  (P:=fun d=>∃x:V T,¬keep x∧T.n-depth T x=d) ⟨_,v,vm,rfl⟩
 refine ⟨r,rm,?_⟩
 intro x y xr yr eq
 have only (z:V T) (below:Anc T r z) (zr:z≠r):keep z:=by
  apply Classical.byContradiction;intro zm
  have:=maxDepth _ ⟨z,zm,rfl⟩
  have:=depS below (Ne.symm zr)
  have:=depthBound z
  omega
 exact rm (eq▸stable x y (only x (eq▸left x y) xr) (only y (eq▸right x y) yr))
private lemma removal {T:RT q} (r:V T) (big:1<T.n)
  (closed:∀x y:V T,x≠r→ y≠r→T.meet x y≠r):
  ∃U:RT q,U.n+1=T.n∧∃e:EmbT U T,∀x,x≠r→∃i,e.f i=x:=by
 let f:=skip r
 let inf (a b:Fin (T.n-1)):=undo r (T.meet (f a) (f b)) (closed _ _ (miss r _) (miss r _))
 have law (a b):f (inf a b)=T.meet (f a) (f b):=back ..
 let U:RT q:={
  n:=T.n-1,nonempty:=by omega
  col1:=T.col1 ∘ f,meet:=inf
  idem:=fun a=>skipInj r ((law a a).trans (T.idem _))
  comm:=fun a b=>skipInj r ((law a b).trans ((T.comm _ _).trans (law b a).symm))
  assoc:=by intro a b c;apply skipInj r;change f _=f _;simp only [law,T.assoc]
  ancestorsLinear:=by
   intro a b c ac bc
   have h:=T.ancestorsLinear (f a) (f b) (f c)
    ((law a c).symm.trans (congrArg f ac)) ((law b c).symm.trans (congrArg f bc))
   exact h.elim (fun e=>Or.inl (skipInj r ((law a b).trans e)))
    (fun e=>Or.inr (skipInj r ((law b a).trans e))) }
 exact ⟨U,by change T.n-1+1=T.n;omega,⟨f,skipInj r,fun _=>rfl,law⟩,
  fun x ne=>⟨undo r x ne,back ..⟩⟩
private lemma finiteInj {n m:Nat} (f:Fin n→Fin m) (inj:∀{x y},f x=f y→ x=y):n≤ m:=by
 apply Nat.le_of_not_gt;intro small
 let v (k:Nat):=if h:k<n then (f ⟨k,h⟩).val else 0
 obtain ⟨i,j,lt,bound,eq⟩:=MB.pigeon m v (fun k hk=>by
  have h:k<n:=by omega
  simpa only [v,dif_pos h] using (f ⟨k,h⟩).isLt)
 have ib:i<n:=by omega
 have jb:j<n:=by omega
 simp only [v,dif_pos ib,dif_pos jb] at eq
 exact Nat.ne_of_lt lt (congrArg Fin.val (inj (Fin.ext eq)))
lemma factorStep {P T:RT q} (e:EmbT P T) (sma:P.n<T.n):
  ∃U:RT q,U.n+1=T.n∧∃f:EmbT P U,∃g:EmbT U T,
   ∀x,g.f (f.f x)=e.f x:=by
 classical
 let keep (y:V T):=∃x,e.f x=y
 have other:∃y,¬keep y:=by
  apply Classical.byContradiction;intro no
  have onto (y:V T):keep y:=Classical.byContradiction (fun h=>no ⟨y,h⟩)
  let inv (y:V T):=(onto y).choose
  have section_ (y):e.f (inv y)=y:=(onto y).choose_spec
  have:=finiteInj inv (fun {x y} h=>(section_ x).symm.trans ((congrArg e.f h).trans (section_ y)))
  omega
 obtain ⟨r,out,closed⟩:=cutVertex T keep (by
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨_,e.infimum x y⟩) other
 have big:=P.nonempty
 obtain ⟨U,size,g,cover⟩:=removal r (by omega) closed
 have find (x:V P):=cover (e.f x) (fun h=>out ⟨x,h⟩)
 let h (x:V P):=(find x).choose
 have sec (x):g.f (h x)=e.f x:=(find x).choose_spec
 refine ⟨U,size,⟨h,fun {x y} eq=>e.inj ((sec x).symm.trans ((congrArg g.f eq).trans (sec y))),?_,?_⟩,g,sec⟩
 ·intro x;rw [←g.label,sec,e.label]
 ·intro x y;apply g.inj;rw [sec,g.infimum,sec,sec,e.infimum]
private def self (T:RT q):EmbT T T:=⟨id,fun h=>h,fun _=>rfl,fun _ _=>rfl⟩
private lemma sizeMono {S T:RT q} (e:EmbT S T):S.n≤T.n:=finiteInj e.f e.inj
lemma interpolate {P T:RT q} (e:EmbT P T) {k:Nat} (lo:P.n≤k) (hi:k≤T.n):
  ∃U:RT q,U.n=k∧∃f:EmbT P U,∃g:EmbT U T,
   ∀x,g.f (f.f x)=e.f x:=by
 suffices go:∀d (S:RT q) (h:EmbT P S),S.n=d→ k≤d→
   ∃U:RT q,U.n=k∧∃f:EmbT P U,∃g:EmbT U S,
    ∀x,g.f (f.f x)=h.f x from go T.n T e rfl hi
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih=>
  intro S h sd fits
  by_cases eq:k=S.n
  ·exact ⟨S,eq.symm,h,self S,fun _=>rfl⟩
  obtain ⟨V,size,f,g,sec⟩:=factorStep h (by omega)
  obtain ⟨U,len,a,b,ab⟩:=ih V.n (by omega) V f rfl (by omega)
  exact ⟨U,len,a,g.comp b,fun x=>(congrArg g.f (ab x)).trans (sec x)⟩
lemma reserve {P T:RT q} (e:EmbT P T) (j:Nat) (lo:P.n≤j) (hi:j≤T.n):
  ∃xs:List (RT q),TL j xs∧xs.length+P.n=j+1∧
   ∀x∈xs,x.n≤j∧Nonempty (EmbT P x)∧Nonempty (EmbT x T):=by
 induction j generalizing T with
 | zero=>have:=P.nonempty;omega
 | succ j ih=>
  obtain ⟨U,size,f,g,_⟩:=interpolate e lo hi
  by_cases eq:P.n=j+1
  ·exact ⟨[U],⟨Nat.le_of_eq size,by simp,trivial⟩,by simp;omega,by
    intro x hx;obtain rfl:=List.mem_singleton.mp hx
    exact ⟨Nat.le_of_eq size,⟨f⟩,⟨g⟩⟩⟩
  obtain ⟨ys,play,len,all⟩:=ih f (by omega) (by omega)
  refine ⟨U::ys,⟨Nat.le_of_eq size,?_,relax play (by omega)⟩,by simp;omega,?_⟩
  ·intro x hx ⟨map⟩
   have:=sizeMono map;have:=(all x hx).1;omega
  ·intro x hx
   rcases List.mem_cons.mp hx with rfl|inside
   ·exact ⟨Nat.le_of_eq size,⟨f⟩,⟨g⟩⟩
   ·obtain ⟨bound,cm,⟨a⟩⟩:=all x inside
    exact ⟨by omega,cm,⟨g.comp a⟩⟩
lemma descending {T:RT q} {c:Fin q} (mark:Contains c T) (j:Nat) (fit:j≤T.n):
  ∃xs:List (RT q),TL j xs∧xs.length=j∧
   ∀x∈xs,x.n≤j∧Contains c x∧Nonempty (EmbT x T):=by
 cases j with
 | zero=>exact ⟨[],trivial,rfl,by simp⟩
 | succ j=>
  obtain ⟨e⟩:=(CO.hit _ _).mpr mark
  obtain ⟨xs,play,len,all⟩:=reserve e (j+1) (by change 1≤j+1;omega) fit
  change xs.length+1=j+1+1 at len
  refine ⟨xs,play,by omega,?_⟩
  intro x hx
  obtain ⟨bound,h,sub⟩:=all x hx
  exact ⟨bound,(CO.hit _ _).mp h,sub⟩
end MP1
end

namespace FO -- FundingOpening
open FS1 NB
def side (x z:Nat):Bi:=stem C x (fork C (leaf B) (stem C z (leaf C)))
def initial:List Bi:=
 [unary B (leaf B),fork C (leaf B) (leaf B),side 1 0,side 0 2,side 0 1,side 0 0]
noncomputable def pref:List (TR1.RT 2):=initial.map real
private lemma ancI {S T:Bi} (e:MapAt S T [] []) {u v:Adr}
  (hu:u∈S.nodes) (hv:v∈S.nodes):
  meet (e.f u) (e.f v)=e.f u↔meet u v=u:=by
 have hm:meet u v∈S.nodes:=meetAt (T:=S) (p:=[]) v hu
 rw [←e.infimum hu hv]
 exact ⟨fun h=>e.injective hm hu h,congrArg e.f⟩
private def consistent (u v:Adr) (p:Adr × Adr):Bool:=
 decide ((meet u p.1=u↔meet v p.2=v)∧(meet p.1 u=p.1↔meet p.2 v=p.2))
private def search (S T:Bi) (paired:List (Adr × Adr)):List Adr→Bool
 | []=>true
 | u::us=>T.nodes.any fun v=>
  decide (T.col1 v=S.col1 u) && paired.all (consistent u v) && search S T ((u,v)::paired) us
private lemma sound (S T:Bi) (e:MapAt S T [] []) (ps:List (Adr × Adr))
  (used:∀p∈ps,p.1∈S.nodes∧p.2=e.f p.1) (us:List Adr)
  (valid:∀u∈us,u∈S.nodes):search S T ps us=true:=by
 induction us generalizing ps with
 | nil=>rfl
 | cons u us ih=>
  have hu:=valid u (by simp)
  have lab:T.col1 (e.f u)=S.col1 u:=e.label hu
  apply List.any_eq_true.mpr
  refine ⟨e.f u,e.valid hu,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨lab,?_⟩,ih ((u,e.f u)::ps) ?_ (fun z hz=>valid z (List.mem_cons_of_mem _ hz))⟩
  ·intro p hp;obtain ⟨hy,eq⟩:=used p hp
   simp only [consistent,decide_eq_true_eq,eq]
   exact ⟨(ancI e hu hy).symm,(ancI e hy hu).symm⟩
  ·intro p hp
   rcases List.mem_cons.mp hp with rfl|mem
   ·exact ⟨hu,rfl⟩
   ·exact used p mem
private def checkList:Nat→List Bi→Bool
 | _,[]=>true
 | n,s::ss=>decide (s.nodes.length≤n) &&
  ss.all (fun t=>!(search s t [] s.nodes)) && checkList (n+1) ss
private lemma reflectPlay {xs:List Bi} (h:checkList n xs=true):
  TR1.TL n (xs.map real):=by
 induction xs generalizing n with
 | nil=>trivial
 | cons s ss ih=>
  obtain ⟨⟨fit,rows⟩,tail⟩:(s.nodes.length≤n∧
    ∀t∈ss,(!(search s t [] s.nodes))=true)∧checkList (n+1) ss=true:=by
   simpa only [checkList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using h
  refine ⟨fit,?_,ih tail⟩
  intro t ht emb;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ht
  obtain ⟨e⟩:=(NB.exact s z).mpr emb
  have yes:=sound s z e [] (by simp) s.nodes (fun _ h=>h)
  have no:=rows z hz
  rw [yes] at no;contradiction
lemma legal:TR1.TL 2 pref:=reflectPlay (xs:=initial) (by decide +kernel)
lemma length:pref.length=6:=by simp [pref,initial]
private def hasB (s:Bi):=s.nodes.any (fun v=>decide (s.col1 v=B))
lemma containsB {T:TR1.RT 2} (h:T∈pref):MP1.Contains B T:=by
 obtain ⟨s,hs,rfl⟩:=List.mem_map.mp h
 have all:initial.all hasB=true:=by decide +kernel
 obtain ⟨v,hv,lab⟩:=List.any_eq_true.mp (List.all_eq_true.mp all s hs)
 refine ⟨number s v hv,?_⟩
 change s.col1 (adr s (number s v hv))=B
 rw [numS];exact of_decide_eq_true lab
private def badPath (s:Bi):Bool:=s.nodes.any fun u=>s.nodes.any fun v=>
 decide ((u≠v∧s.col1 u=B∧s.col1 v=B)∨(meet u v≠u∧meet u v≠v))
lemma avoidsLinear {S:TR1.RT 2} (mem:S∈pref) (t:Bi)
  (one:∀u v,u∈t.nodes→ v∈t.nodes→ t.col1 u=B→ t.col1 v=B→ u=v)
  (lin:∀u v,u∈t.nodes→ v∈t.nodes→ meet u v=u∨meet u v=v):
  ¬Nonempty (TR1.EmbT S (real t)):=by
 obtain ⟨s,hs,rfl⟩:=List.mem_map.mp mem
 have all:initial.all badPath=true:=by decide +kernel
 obtain ⟨u,hu,h⟩:=List.any_eq_true.mp (List.all_eq_true.mp all s hs)
 obtain ⟨v,hv,ob⟩:=List.any_eq_true.mp h
 intro emb;obtain ⟨e⟩:=(NB.exact s t).mpr emb
 rcases of_decide_eq_true ob with ⟨ne,ub,vb⟩|⟨nu,nv⟩
 ·exact ne (e.injective hu hv (one _ _ (e.valid hu) (e.valid hv)
   ((e.label hu).trans ub) ((e.label hv).trans vb)))
 ·rcases lin _ _ (e.valid hu) (e.valid hv) with left|right
  ·exact nu ((ancI e hu hv).mp left)
  ·rw [meetComm] at right
   exact nv ((meetComm u v).trans ((ancI e hv hu).mp right))
private lemma wrapBroot (t:NB.RT 1) {v:Adr} (h:v∈(wrap t).nodes)
  (lab:(wrap t).col1 v=B):v=[]:=by
 cases v with
 | nil=>rfl
 | cons i u=>
  simp [wrap,unary,gft,kAdr,List.finRange,List.ofFn_succ] at h
  rcases h with ⟨_,rfl⟩
  change C=B at lab
  exact False.elim ((by decide:C≠B) lab)
private def hasProperB (s:Bi):=s.nodes.any (fun u=>decide (u≠[]∧s.col1 u=B))
lemma avoidsWrap {S:TR1.RT 2} (mem:S∈pref) (t:NB.RT 1):
  ¬Nonempty (TR1.EmbT S (real (wrap t))):=by
 obtain ⟨s,hs,rfl⟩:=List.mem_map.mp mem
 have all:initial.all hasProperB=true:=by decide +kernel
 obtain ⟨u,hu,prop⟩:=List.any_eq_true.mp (List.all_eq_true.mp all s hs)
 obtain ⟨ne,lab⟩:=of_decide_eq_true prop
 intro emb;obtain ⟨e⟩:=(NB.exact s _).mpr emb
 have atRoot:e.f u=[]:=wrapBroot t (e.valid hu) ((e.label hu).trans lab)
 have anc:=(ancI e s.root hu).mpr (nil_meet u)
 rw [atRoot,meet_nil] at anc
 exact ne (e.injective hu s.root (atRoot.trans anc))
lemma avoidsMarked {S:TR1.RT 2} (mem:S∈pref) (a b:Nat):
  ¬Nonempty (TR1.EmbT S (real (marked a b))):=
 avoidsLinear mem _ (FP1.markedUniqueB a b) (FP1.markedLinear a b)
end FO
section

namespace CR1 -- CombReplay
open CF
def tall:List Nat→Nat
 | []=>0
 | x::xs=>(if 2≤x then 1 else 0)+tall xs
lemma countBound {u v:List Nat} (h:greedy u v=true):tall u ≤ tall v:=by
 induction v generalizing u with
 | nil=>cases u<;>simp_all [greedy,tall]
 | cons b v ih=>
  cases u with
  | nil=>simp [tall]
  | cons a u=>
   simp only [greedy] at h
   split at h
   ·have t:=ih h
    simp only [tall]
    split<;>split<;>omega
   ·have t:=ih h
    simp only [tall] at t ⊢
    omega
def ones (n:Nat) (tail:List Nat):=List.replicate n 1 ++ tail
def suffix:List Nat→List Nat
 | []=>[]
 | a::xs=>2::ones a (suffix xs)
def word (a:Nat) (xs:List Nat):=ones a (suffix xs)
lemma oneS (a:Nat) (s:List Nat):ones (a+1) s=1::ones a s:=by
 simp [ones,List.replicate_succ]
lemma tallOnes (a:Nat) (s:List Nat):tall (ones a s)=tall s:=by
 induction a with
 | zero=>rfl
 | succ a ih=>rw [oneS];simpa [tall] using ih
lemma talS (s:List Nat):tall (suffix s)=s.length:=by
 induction s with
 | nil=>rfl
 | cons a s ih=>simp [suffix,tall,tallOnes,ih,Nat.add_comm]
lemma first {a b:Nat} {xs ys:List Nat} (len:xs.length=ys.length)
  (h:greedy (word a xs) (word b ys)=true):a≤b:=by
 induction b generalizing a with
 | zero=>
  cases a with
  | zero=>omega
  | succ a=>
   cases ys with
   | nil=>
    simp [word,oneS,ones,suffix,greedy] at h
   | cons t ts=>
    change greedy (ones (a+1) (suffix xs)) (2::ones t (suffix ts))=true at h
    rw [oneS] at h
    simp only [greedy,Nat.reduceLeDiff,if_true] at h
    have bound:=countBound h
    simp only [tallOnes,talS,List.length_cons] at bound len
    omega
 | succ b ih=>
  cases a with
  | zero=>omega
  | succ a=>
   unfold word at h
   rw [oneS,oneS] at h
   have h':greedy (word a xs) (word b ys)=true:=h
   exact Nat.succ_le_succ (ih h')
lemma eatOnes (b:Nat) (u v:List Nat):greedy (2::u) (ones b (2::v))=greedy u v:=by
 induction b with
 | zero=>simp [ones,greedy]
 | succ b ih=>rw [oneS];simpa [greedy] using ih
lemma strip {a b:Nat} (ab:a≤b) (u v:List Nat):
  greedy (ones a (2::u)) (ones b (2::v))=greedy u v:=by
 induction a generalizing b with
 | zero=>exact eatOnes b u v
 | succ a ih=>
  cases b with
  | zero=>omega
  | succ b=>
   rw [oneS,oneS]
   exact ih (by omega)
def fits:List Nat→List Nat→Prop
 | [],[]=>True
 | x::xs,y::ys=>x≤y∧fits xs ys
 | _,_=>False
lemma runR {a b:Nat} {xs ys:List Nat} (len:xs.length=ys.length)
  (h:greedy (word a xs) (word b ys)=true):a≤b∧fits xs ys:=by
 have ab:=first len h
 refine ⟨ab,?_⟩
 induction xs generalizing a b ys with
 | nil=>
  cases ys<;>simp_all [fits]
 | cons x xs ih=>
  cases ys with
  | nil=>simp at len
  | cons y ys=>
   change greedy (ones a (2::word x xs)) (ones b (2::word y ys))=true at h
   rw [strip ab] at h
   have l:xs.length=ys.length:=by simpa using len
   have xy:=first l h
   exact ⟨xy,ih l h xy⟩
lemma chartReflection {i j K:Nat} {xs ys:List Nat}
  (hi:i<K) (hj:j<K) (len:xs.length=ys.length)
  (emb:native (word i ((K-1-i)::xs)) (word j ((K-1-j)::ys))=true):
  i=j∧fits xs ys:=by
 rw [←gree] at emb
 obtain ⟨small,tag,rest⟩:=runR (by simp [len]) emb
 exact ⟨by omega,rest⟩
lemma onesAlone {a b:Nat} (h:a≤b):greedy (ones a []) (ones b [])=true:=by
 induction a generalizing b with
 | zero=>simpa [ones,gree] using empty (ones b [])
 | succ a ih=>
  cases b with
  | zero=>omega
  | succ b=>
   rw [oneS,oneS]
   exact ih (by omega)
lemma runsGraft {a b:Nat} {xs ys:List Nat} (ab:a≤b) (fit:fits xs ys):
  greedy (word a xs) (word b ys)=true:=by
 induction xs generalizing a b ys with
 | nil=>
  cases ys with
  | nil=>exact onesAlone ab
  | cons _ _=>contradiction
 | cons x xs ih=>
  cases ys with
  | nil=>contradiction
  | cons y ys=>
   change greedy (ones a (2::word x xs)) (ones b (2::word y ys))=true
   rw [strip ab]
   exact ih fit.1 fit.2
def cost (w:List Nat):=1+w.sum
lemma onesSum (n:Nat) (s:List Nat):(ones n s).sum=n+s.sum:=by
 induction n with
 | zero=>simp [ones]
 | succ n ih=>
  rw [oneS,List.sum_cons,ih]
  omega
lemma wordCost (a:Nat) (xs:List Nat):
  cost (word a xs)=1+a+xs.sum+2*xs.length:=by
 have t (ys:List Nat):(suffix ys).sum=ys.sum+2*ys.length:=by
  induction ys with
  | nil=>rfl
  | cons x ys ih=>simp only [suffix,List.sum_cons,onesSum,ih,List.length_cons];omega
 simp only [cost,word,onesSum,t]
 omega
lemma chartCost {i K:Nat} (hi:i<K) (xs:List Nat):
  cost (word i ((K-1-i)::xs))=xs.sum+K+2*xs.length+2:=by
 rw [wordCost,List.sum_cons,List.length_cons]
 omega
def tower:Nat→Nat
 | 0=>2
 | n+1=>2^(tower n)
lemma powerFour (k:Nat):∃a,2^(k+2)=4*a:=by
 exact ⟨2^k,by rw [Nat.pow_succ,Nat.pow_succ];omega⟩
lemma towerBig (k:Nat):2≤tower k:=by
 induction k with
 | zero=>decide
 | succ k ih=>
  exact Nat.pow_le_pow_right (by decide:0<2) (by omega:1≤tower k)
lemma towerMultiple (k:Nat):∃a,0<a∧tower (k+1)=4*a:=by
 obtain ⟨a,eq⟩:=powerFour (tower k-2)
 have h:=towerBig k
 rw [show tower k-2+2=tower k by omega] at eq
 exact ⟨a,by have:=Nat.two_pow_pos (tower k);omega,eq⟩
end CR1
end

namespace CC1 -- ChartCore
open NC2 (tree arity)
open NB (real)
open TR1
def spine (initial:Nat) (runs:List Nat):List Bool:=
 List.replicate initial false ++ runs.flatMap (fun n=>true::List.replicate n false)
lemma spW (a:Nat) (xs:List Nat):(spine a xs).map arity=CR1.word a xs:=by
 have tail (ys:List Nat):((ys.flatMap (fun n=>true::List.replicate n false)).map arity)=CR1.suffix ys:=by
  induction ys with
  | nil=>rfl
  | cons n ns ih=>simp [CR1.suffix,List.flatMap_cons,ih,CR1.ones,arity]
 simp [spine,CR1.word,CR1.ones,tail,arity]
noncomputable def code (label K:Nat) (xs:List Nat):=real (tree (spine label ((K-1-label)::xs)))
lemma nativeChart {i j K:Nat} {xs ys:List Nat} (hi:i<K) (hj:j<K) (width:xs.length=ys.length)
  (e:Nonempty (EmbT (code i K xs) (code j K ys))):i=j∧CR1.fits xs ys:=by
 have h:=(NC2.natW ..).mp e
 rw [spW,spW] at h
 exact CR1.chartReflection hi hj width h
lemma codeSize (xs:List Nat) (hi:i<K):(code i K xs).n=xs.sum+K+2*xs.length+2:=by
 rw [code]
 change (tree _).nodes.length=_
 rw [NC2.sizeTree,spW];exact CR1.chartCost hi xs
lemma replay {xs:List (RT 1)} (labels:RT 1→Nat) (xyz:RT 1→List Nat)
  (K D t:Nat) (good:TL t xs) (inR:∀x∈xs,labels x<K)
  (width:∀x∈xs,(xyz x).length=D) (cost:∀x∈xs,(xyz x).sum≤x.n)
  (chart:∀x∈xs,∀y∈xs,labels x=labels y→ CR1.fits (xyz x) (xyz y)→
   Nonempty (EmbT x y)):
  TL (t+(K+2*D+2)) (xs.map (fun x=>code (labels x) K (xyz x))):=by
 induction xs generalizing t with
 | nil=>trivial
 | cons x xs ih=>
  have h:=inR x (by simp)
  refine ⟨?_,?_,?_⟩
  ·rw [codeSize _ h,width x (by simp)]
   have:=cost x (by simp);have:=good.1;omega
  ·intro y hy emb
   obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
   have mem:=List.mem_cons_of_mem x hz
   obtain ⟨same,fit⟩:=nativeChart h (inR _ mem)
    ((width x (by simp)).trans (width z mem).symm) emb
   exact good.2.1 z hz (chart x (by simp) z mem same fit)
  ·have tail:=ih (t:=t+1) good.2.2 (fun z hz=>inR z (List.mem_cons_of_mem x hz))
    (fun z hz=>width z (List.mem_cons_of_mem x hz)) (fun z hz=>cost z (List.mem_cons_of_mem x hz))
    (fun a ha b hb=>chart a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
   simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using! tail
end CC1
section

namespace CT -- ControlledTriple
open TR1
open CR1 (tower)
abbrev Tr:=Nat × OQ.Cell
def degree (x:Tr):=x.1+x.2.1+x.2.2
def below (x y:Tr):=x.1≤y.1∧OQ.below x.2 y.2
abbrev Play (c:Nat):=Legal below (fun x=>c+degree x)
private lemma layer {e:Nat} {xs:List OQ.Cell}
  (h:OQ.Play (e+1) xs) (c k:Nat):
  Play c (c+k+e) (xs.map (Prod.mk k)):=by
 induction xs generalizing e with
 | nil=>trivial
 | cons x xs ih=>
  obtain ⟨fit,bad,tail⟩:=h
  refine ⟨by dsimp [degree,OQ.weight] at *;omega,?_,?_⟩
  ·intro y hy cmp
   obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
   exact bad z hz cmp.2
  ·exact ih tail
private lemma levels (k n c e:Nat) (phase:e+2=tower n):
  ∃xs,Play c (c+k+e) xs∧(∀x∈xs,x.1≤k)∧c+k+e+xs.length+3=c+tower (n+k+1):=by
 induction k generalizing n e with
 | zero=>
  obtain ⟨⟨ys,h,clock⟩,_⟩:=OQ.exaC (e+1)
  have next:2^(e+1+1)=tower (n+1):=by change 2^(e+2)=2^(tower n);rw [phase]
  refine ⟨ys.map (Prod.mk 0),layer h c 0,?_,?_⟩
  ·rintro x hx;obtain ⟨z,_,rfl⟩:=List.mem_map.mp hx;simp
  ·rw [List.length_map,Nat.add_zero n];rw [next] at clock;omega
 | succ k ih=>
  obtain ⟨⟨ys,h,clock⟩,_⟩:=OQ.exaC (e+1)
  have next:2^(e+1+1)=tower (n+1):=by change 2^(e+2)=2^(tower n);rw [phase]
  let e':=e+1+ys.length
  have phase':e'+2=tower (n+1):=clock.trans next
  obtain ⟨zs,hz,small,last⟩:=ih (n+1) e' phase'
  let front:=ys.map (Prod.mk (k+1))
  have len:front.length=ys.length:=List.length_map ..
  have size (x:Tr) (hx:x∈front):x.1=k+1:=by
   obtain ⟨_,_,rfl⟩:=List.mem_map.mp hx;rfl
  refine ⟨front++zs,DE.join (layer h c (k+1)) ?_ ?_,?_,?_⟩
  ·change Play c (c+(k+1)+e+front.length) zs
   simpa [len,e',Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz
  ·intro x hx z hmem cmp
   have:=size x hx;have:=small z hmem;have:=cmp.1;omega
  ·intro x hx
   rcases List.mem_append.mp hx with hf|hs
   ·exact Nat.le_of_eq (size x hf)
   ·have:=small x hs;omega
  ·rw [List.length_append,len,show n+(k+1)+1=(n+1)+k+1 by omega]
   dsimp [e'] at last;omega
lemma can (c d:Nat):
  ∃xs,Play c (c+d) xs∧c+d+xs.length+3=c+tower (d+1):=by
 obtain ⟨xs,h,_,clock⟩:=levels d 0 c 0 rfl
 exact ⟨xs,h,by simpa using clock⟩
abbrev Quad:=Tr × Nat
def sum (x:Quad):=degree x.1+x.2
def le4 (x y:Quad):=below x.1 y.1∧x.2≤y.2
def lift:Nat→List Tr→List Quad
 | _,[]=>[]
 | d,x::xs=>(x,d-degree x)::lift (d+1) xs
lemma lengthLift (d:Nat) (xs:List Tr):(lift d xs).length=xs.length:=by
 induction xs generalizing d with
 | nil=>rfl
 | cons x xs ih=>simp [lift,ih]
private lemma member {d:Nat} {xs:List Tr} {y:Quad} (h:y∈lift d xs):
  y.1∈xs∧d≤ sum y:=by
 induction xs generalizing d with
 | nil=>contradiction
 | cons x xs ih=>
  rcases List.mem_cons.mp h with rfl|rest
  ·exact ⟨by simp,by dsimp [sum];omega⟩
  ·obtain ⟨mem,small⟩:=ih rest
   exact ⟨List.mem_cons_of_mem _ mem,by omega⟩
def Graded:Nat→List Quad→Prop
 | _,[]=>True
 | d,x::xs=>sum x=d∧Graded (d+1) xs
lemma liftAntichain {c d:Nat} {xs:List Tr} (h:Play c (c+d) xs):
  Graded d (lift d xs)∧(lift d xs).Pairwise (fun x y=>¬le4 x y∧¬le4 y x):=by
 induction xs generalizing d with
 | nil=>exact ⟨trivial,.nil⟩
 | cons x xs ih=>
  have size:c+degree x≤c+d:=h.1
  have eq:sum (x,d-degree x)=d:=by dsimp [sum];omega
  obtain ⟨gr,pw⟩:=ih (d:=d+1) h.2.2
  refine ⟨⟨eq,gr⟩,List.pairwise_cons.mpr ⟨?_,pw⟩⟩
  intro y mem
  obtain ⟨orig,big⟩:=member mem
  refine ⟨fun le=>h.2.1 _ orig le.1,?_⟩
  rintro ⟨⟨a,bb,cc⟩,extra⟩
  dsimp [sum,degree] at big eq extra
  dsimp at a bb cc
  omega
def antiB:=∀d (ys:List Quad),0<d→Graded d ys→
 ys.Pairwise (fun x y=>¬le4 x y∧¬le4 y x)→ d+ys.length+3≤tower (d+1)
lemma exactGivenAntichains (sharp:antiB) (c d:Nat):
  (∃xs,Play c (c+d) xs∧c+d+xs.length+3=c+tower (d+1))∧
  (∀xs,Play c (c+d) xs→ c+d+xs.length+3≤c+tower (d+1)):=by
 refine ⟨can _ _,?_⟩
 intro xs h
 cases d with
 | zero=>
  have small:xs.length≤1:=by
   cases xs with
   | nil=>simp
   | cons x xs=>
    have size:c+degree x≤c+0:=h.1
    have zero:x=(0,0,0):=by
     obtain ⟨i,j,k⟩:=x
     dsimp [degree] at size
     congr 1<;>first | omega | (congr 1<;>omega)
    cases xs with
    | nil=>simp
    | cons y ys=>
     obtain rfl:=zero
     exact False.elim (h.2.1 _ (by simp) (show below (0,0,0) y from
      ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩))
  have base:tower (0+1)=4:=rfl
  omega
 | succ d=>
  obtain ⟨gr,ac⟩:=liftAntichain h
  have bound:=sharp _ _ (by omega:0<d+1) gr ac
  rw [lengthLift] at bound
  omega
end CT
end

namespace OF -- OneFork
open TR1
inductive Shape where
 | path (a:Nat)
 | fork (x y:Nat)
 deriving DecidableEq
def weight:Shape→Nat
 | .path a=>1+a
 | .fork x y=>3+x+y
def rel:Shape→Shape→Prop
 | .path a,.path b=>a≤b
 | .path a,.fork i j=>a≤ i+j+1
 | .fork _ _,.path _=>False
 | .fork x y,.fork i j=>x≤ i∧y≤j
abbrev Play:=Legal rel weight
def word:Shape→List Nat
 | .path a=>CR1.word a []
 | .fork x y=>CR1.word x [y]
lemma allOnes {a:Nat} {xs:List Nat} (good:∀i ∈ xs,1≤ i):
  CF.greedy (CR1.ones a []) xs=true↔a≤xs.length:=by
 induction xs generalizing a with
 | nil=>cases a<;>simp [CF.greedy,CR1.ones,List.replicate_succ]
 | cons x xs ih=>
  cases a with
  | zero=>simp [CR1.ones,CF.greedy]
  | succ a=>
   have one:=good x (List.mem_cons_self ..)
   rw [CR1.oneS]
   simp only [CF.greedy,one,if_true,List.length_cons,Nat.succ_le_succ_iff]
   exact ih (fun i hi=>good i (List.mem_cons_of_mem _ hi))
lemma nativeEq (a b:Shape):
  CF.native (word a) (word b)=true↔rel a b:=by
 rw [←CF.gree]
 cases a with
 | path a=>
  cases b with
  | path b=>
   change CF.greedy (CR1.ones a []) (CR1.ones b [])=true↔a≤b
   rw [allOnes]
   ·simp [CR1.ones]
   ·intro i hi
    simp [CR1.ones,List.mem_replicate] at hi
    omega
  | fork i j=>
   rw [show word (.path a)=CR1.ones a [] by rfl,allOnes]
   ·simp [word,CR1.word,CR1.suffix,CR1.ones,rel];omega
   ·intro v hv
    simp [word,CR1.word,CR1.suffix,CR1.ones,List.mem_replicate] at hv
    omega
 | fork x y=>
  cases b with
  | path b=>
   change _↔False
   rw [iff_false]
   intro h
   have count:=CR1.countBound h
   simp [word,CR1.word,CR1.tallOnes,CR1.talS] at count
  | fork i j=>
   constructor
   ·intro h
    obtain ⟨a,b,_⟩:=CR1.runR (xs:=[y]) (ys:=[j]) rfl h
    exact ⟨a,b⟩
   ·intro h
    exact CR1.runsGraft h.1 ⟨h.2,trivial⟩
def forL:List Shape→List OQ.Cell
 | []=>[]
 | .path _::xs=>forL xs
 | .fork x y::xs=>(x,y)::forL xs
def paths:List Shape→List Nat
 | []=>[]
 | .path a::xs=>a::paths xs
 | .fork _ _::xs=>paths xs
lemma counts (xs:List Shape):(forL xs).length+(paths xs).length=xs.length:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>cases x<;>simp [forL,paths]<;>omega
lemma forkMem {xs:List Shape} {z:OQ.Cell} (h:z∈forL xs):
  Shape.fork z.1 z.2 ∈ xs:=by
 induction xs with
 | nil=>contradiction
 | cons v xs ih=>
  cases v with
  | path _=>exact List.mem_cons_of_mem _ (ih h)
  | fork a b=>
   rcases List.mem_cons.mp h with rfl | h
   ·simp
   ·exact List.mem_cons_of_mem _ (ih h)
lemma pathMem {xs:List Shape} {a:Nat} (h:a∈paths xs):
  Shape.path a ∈ xs:=by
 induction xs with
 | nil=>contradiction
 | cons x xs ih=>
  cases x with
  | fork _ _=>exact List.mem_cons_of_mem _ (ih h)
  | path a=>
   rcases List.mem_cons.mp h with rfl | h
   ·simp
   ·exact List.mem_cons_of_mem _ (ih h)
lemma cheapForks {xs:List Shape} {j w:Nat} (good:Play j xs)
  (cheap:∀z ∈ forL xs,OQ.weight z≤w):
  OQ.Play w (forL xs):=by
 induction xs generalizing j w with
 | nil=>trivial
 | cons v xs ih=>
  cases v with
  | path _=>exact ih good.2.2 cheap
  | fork a b=>
   refine ⟨cheap _ (List.mem_cons_self ..),?_,?_⟩
   ·intro z hz
    exact good.2.1 _ (forkMem hz)
   ·exact ih good.2.2 (fun z hz=>Nat.le_trans (cheap z (List.mem_cons_of_mem _ hz)) (by omega))
lemma extract {xs:List Shape} {w:Nat} (good:Play (w+2) xs):
  OQ.Play w (forL xs):=by
 induction xs generalizing w with
 | nil=>trivial
 | cons v xs ih=>
  cases v with
  | path a=>
   apply cheapForks good.2.2
   intro z hz
   have no:=good.2.1 _ (forkMem hz)
   have fit:=good.1
   simp [rel] at no
   simp [weight] at fit
   simp [OQ.weight]
   omega
  | fork a b=>
   have fit:=good.1
   refine ⟨by simp [weight] at fit;dsimp [OQ.weight];omega,?_,?_⟩
   ·intro z hz
    exact good.2.1 _ (forkMem hz)
   ·exact ih (w:=w+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using good.2.2)
lemma boundedDescending {m:Nat} {xs:List Nat}
  (pair:xs.Pairwise (fun a b=>b<a)) (bound:∀a∈xs,a< m):xs.length≤ m:=by
 induction xs generalizing m with
 | nil=>simp
 | cons a xs ih=>
  have small:=bound a (List.mem_cons_self ..)
  obtain ⟨head,tail⟩:=List.pairwise_cons.mp pair
  have b:=ih tail head
  simp only [List.length_cons]
  omega
lemma decreasing {xs:List Shape} {j:Nat} (h:Play j xs):
  (paths xs).Pairwise (fun a b=>b<a):=by
 induction xs generalizing j with
 | nil=>exact List.Pairwise.nil
 | cons v xs ih=>
  cases v with
  | fork _ _=>exact ih h.2.2
  | path a=>
   apply List.pairwise_cons.mpr
   refine ⟨?_,ih h.2.2⟩
   intro b hb
   have no:=h.2.1 _ (pathMem hb)
   exact Nat.lt_of_not_ge no
lemma pathCount {xs:List Shape} {j:Nat} (h:Play j xs):
  (paths xs).length ≤ j+(forL xs).length:=by
 induction xs generalizing j with
 | nil=>simp [paths,forL]
 | cons v xs ih=>
  cases v with
  | fork a b=>
   have t:=ih h.2.2
   simpa [paths,forL,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t
  | path a=>
   have fit:=h.1
   have cut:=h.2.1
   have tail:=boundedDescending (m:=a) (decreasing h.2.2)
    (fun b hb=>Nat.lt_of_not_ge (cut _ (pathMem hb)))
   simp only [paths,List.length_cons]
   dsimp [weight] at fit
   omega
lemma upper {xs:List Shape} {s:Nat} (good:Play (s+2) xs):
  s+2+xs.length ≤ 2^(s+2):=by
 have forks:=OQ.allUpper (extract good)
 have ray:=pathCount good
 have total:=counts xs
 rw [Nat.pow_succ]
 omega
def makeFork (z:OQ.Cell):=Shape.fork z.1 z.2
lemma lift {xs:List OQ.Cell} {j:Nat} (h:OQ.Play j xs):
  Play (j+2) (xs.map makeFork):=by
 induction xs generalizing j with
 | nil=>trivial
 | cons x xs ih=>
  have f:=h.1
  refine ⟨by dsimp [weight,makeFork];dsimp [OQ.weight] at f;omega,?_,?_⟩
  ·intro z hz e
   obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
   exact h.2.1 _ ha e
  ·exact ih h.2.2
def ray:Nat→List Shape
 | 0=>[]
 | n+1=>.path n::ray n
lemma rayMember {x:Shape} {n:Nat} (h:x∈ray n):∃a<n,x=.path a:=by
 induction n with
 | zero=>contradiction
 | succ n ih=>
  rcases List.mem_cons.mp h with rfl | h
  ·exact ⟨_,Nat.lt_succ_self _,rfl⟩
  ·obtain ⟨a,lt,rfl⟩:=ih h
   exact ⟨a,by omega,rfl⟩
lemma rayLength (n:Nat):(ray n).length=n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [ray,ih]
lemma rayLegal {n j:Nat} (h:n≤j):Play j (ray n):=by
 induction n generalizing j with
 | zero=>trivial
 | succ n ih=>
  refine ⟨by dsimp [weight];omega,?_,ih (by omega)⟩
  intro x hx
  obtain ⟨a,lt,rfl⟩:=rayMember hx
  exact Nat.not_le_of_lt lt
lemma exaC (s:Nat):
  (∃xs,Play (s+2) xs∧s+2+xs.length=2^(s+2))∧
  (∀xs,Play (s+2) xs→ s+2+xs.length≤2^(s+2)):=by
 obtain ⟨⟨xs,h,eq⟩,_⟩:=OQ.exaC s
 let fs:=xs.map makeFork
 let w:=s+2+fs.length
 have len:fs.length=xs.length:=by simp [fs]
 have play:=DE.join (lift h) (rayLegal (n:=w) (Nat.le_refl _))
 have all:Play (s+2) (fs++ray w):=by
  apply play
  intro a ha b hb
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩:=rayMember hb
  exact id
 refine ⟨⟨_,all,?_⟩,fun _=>upper⟩
 rw [List.length_append,rayLength,Nat.pow_succ]
 dsimp [w]
 omega
end OF
section

namespace NE -- NativeEndgame
open TR1
open NB (real)
open NC2 (tree)
open OF (Shape)
def let1:Shape→List Bool
 | .path n=>List.replicate n false
 | .fork i j=>List.replicate i false ++ true::List.replicate j false
noncomputable def rea1 (x:Shape):=real (tree (let1 x))
lemma word (x:Shape):(let1 x).map NC2.arity=OF.word x:=by
 cases x<;>simp [let1,OF.word,CR1.word,CR1.ones,CR1.suffix,NC2.arity]
private lemma sumA (x y:List Nat):(x++y).sum=x.sum+y.sum:=by
 induction x with
 | nil=>simp
 | cons a x ih=>simp [ih,Nat.add_assoc]
lemma cost (x:Shape):(rea1 x).n=OF.weight x:=by
 change (tree (let1 x)).nodes.length=_
 rw [NC2.sizeTree,word]
 cases x<;>simp [OF.weight,OF.word,CR1.word,CR1.ones,CR1.suffix,
  sumA]<;>omega
lemma order (a b:Shape):Nonempty (EmbT (rea1 a) (rea1 b))↔OF.rel a b:=by
 rw [rea1,rea1,NC2.natW,word,word,OF.nativeEq]
def RepT (x:RT 1) (a:Shape):=x.n=(rea1 a).n∧
 Nonempty (EmbT x (rea1 a))∧Nonempty (EmbT (rea1 a) x)
def member (x:RT 1):=∃a,RepT x a
def idEmb (t:RT q):EmbT t t where
 f:=id
 inj h:=h
 label _:=rfl
 infimum _ _:=rfl
private lemma reflect {x y:RT 1} {a b:Shape} (u:RepT x a) (v:RepT y b)
  (ab:OF.rel a b):Nonempty (EmbT x y):=by
 obtain ⟨f⟩:=(order _ _).mpr ab
 obtain ⟨g⟩:=u.2.1;obtain ⟨h⟩:=v.2.2
 exact ⟨h.comp (f.comp g)⟩
private lemma classify {xs:List (RT 1)} {s:Nat} (legal:TL s xs)
  (covered:∀x∈xs,member x):
  ∃ys,OF.Play s ys∧ys.length=xs.length∧
   ∀b∈ys,∃x∈xs,RepT x b:=by
 induction xs generalizing s with
 | nil=>exact ⟨[],trivial,rfl,by simp⟩
 | cons x xs ih=>
  obtain ⟨a,ha⟩:=covered x (by simp)
  obtain ⟨ys,play,len,orig⟩:=ih legal.2.2 (fun z hz=>covered z (List.mem_cons_of_mem _ hz))
  refine ⟨a::ys,⟨by rw [←cost,←ha.1];exact legal.1,?_,play⟩,by simp [len],?_⟩
  ·intro b hb cmp
   obtain ⟨y,hy,rep⟩:=orig b hb
   exact legal.2.1 y hy (reflect ha rep cmp)
  ·intro b hb
   rcases List.mem_cons.mp hb with rfl|mem
   ·exact ⟨x,by simp,ha⟩
   ·obtain ⟨y,hy,rep⟩:=orig b mem
    exact ⟨y,List.mem_cons_of_mem _ hy,rep⟩
lemma exactEndgame (u:Nat):
  (∃xs:List (RT 1),TL (u+2) xs∧
   (∀t∈xs,member t)∧u+2+xs.length=2^(u+2))∧
  (∀xs:List (RT 1),TL (u+2) xs→(∀t∈xs,member t)→
   u+2+xs.length≤2^(u+2)):=by
 obtain ⟨⟨ys,h,len⟩,cap⟩:=OF.exaC u
 constructor
 ·refine ⟨ys.map rea1,TR1.tra rea1 (fun emb=>(order _ _).mp emb)
   (fun a=>Nat.le_of_eq (cost a)) h,?_,by simpa using len⟩
  intro t ht
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp ht
  exact ⟨a,rfl,⟨idEmb _⟩,⟨idEmb _⟩⟩
 ·intro xs legal allowed
  obtain ⟨ys,ok,eq,_⟩:=classify legal allowed
  rw [←eq];exact cap _ ok
end NE
end

namespace TR -- TowerResidues
open CR1 (tower)
lemma grow (n:Nat):n+2≤tower n:=by
 have powLarge (i:Nat):i+1≤2^i:=by
  induction i with
  | zero=>decide
  | succ i ih=>rw [Nat.pow_succ];omega
 induction n with
 | zero=>decide
 | succ n ih=>change n+1+2≤2^(tower n);have:=powLarge (tower n);omega
def last (n:Nat):=4*tower n-1
lemma factors (n:Nat):∃u v,1<u∧1<v∧u*v=last (n+2):=by
 obtain ⟨k,hk,e⟩:=CR1.towerMultiple n
 let z:=2^(2*k+1)
 have square:z*z=4*tower (n+2):=by
  change 2^(2*k+1)*2^(2*k+1)=4*2^(tower (n+1))
  rw [←Nat.pow_add,e,show (2*k+1)+(2*k+1)=2+4*k by omega,Nat.pow_add]
 have size:2<z:=by
  have b:=Nat.pow_le_pow_right (by decide:0<2) (by omega:2≤2*k+1)
  dsimp [z];omega
 refine ⟨z-1,z+1,by omega,by omega,?_⟩
 unfold last
 rw [←square,Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
 have zz:=Nat.mul_le_mul_left z (by omega:1≤z)
 simp only [Nat.mul_one] at zz
 omega
end TR
section
end
section

namespace TA -- TerminalAssembly
open TR1 GE1
open CT (Tr degree below antiB)
open CR1 (tower)
noncomputable def two (x:Tr):RT 1:=
 NB.real (NC2.tree (CC1.spine x.1 [x.2.1,x.2.2]))
lemma cost (x:Tr):(two x).n=5+degree x:=by
 change (NC2.tree _).nodes.length=_
 rw [NC2.sizeTree,CC1.spW]
 have h:=CR1.wordCost x.1 [x.2.1,x.2.2]
 simp [CT.degree,CR1.cost] at h ⊢;omega
lemma order (x y:Tr):Nonempty (EmbT (two x) (two y))↔below x y:=by
 rw [two,two,NC2.natW,CC1.spW,CC1.spW,←CF.gree]
 constructor
 ·intro h
  obtain ⟨a,b,c,_⟩:=CR1.runR (by simp) h
  exact ⟨a,b,c⟩
 ·rintro ⟨a,b,c⟩
  exact CR1.runsGraft a ⟨b,c,trivial⟩
def RepT (T:RT 1) (x:Tr):=T.n=(two x).n∧
 Nonempty (EmbT T (two x))∧Nonempty (EmbT (two x) T)
def TFrks (T:RT 1):=∃x,RepT T x
def AM2 (T:RT 1):=TFrks T∨NE.member T
private lemma model (x:Tr):TFrks (two x):=
 ⟨x,rfl,⟨NE.idEmb _⟩,⟨NE.idEmb _⟩⟩
private noncomputable def xyz (T:RT 1):Tr:=by
 classical exact if h:TFrks T then h.choose else (0,0,0)
private lemma coordinate (h:TFrks T):RepT T (xyz T):=by
 classical simpa only [xyz,dif_pos h] using h.choose_spec
private lemma readHistory {xs:List (RT 1)} {t:Nat} (h:TL t xs)
  (all:ST1.Permit TFrks xs):CT.Play 5 t (xs.map xyz):=by
 induction xs generalizing t with
 | nil=>trivial
 | cons T xs ih=>
  have a:=coordinate (all T (by simp))
  refine ⟨by change 5+degree (xyz T)≤t;rw [←cost,←a.1];exact h.1,?_,ih h.2.2 (fun _ ht=>all _ (List.mem_cons_of_mem _ ht))⟩
  intro y hy cmp
  obtain ⟨U,hu,rfl⟩:=List.mem_map.mp hy
  have b:=coordinate (all U (List.mem_cons_of_mem _ hu))
  obtain ⟨f⟩:=a.2.1
  obtain ⟨g⟩:=(order _ _).mpr cmp
  obtain ⟨k⟩:=b.2.2
  exact h.2.1 U hu ⟨k.comp (g.comp f)⟩
lemma attainable (d:Nat):∃xs:List (RT 1),TL (5+d) xs∧
  ST1.Permit TFrks xs∧5+d+xs.length=2+tower (d+1):=by
 obtain ⟨ys,legal,len⟩:=CT.can 5 d
 refine ⟨ys.map two,TR1.tra two (fun e=>(order _ _).mp e)
  (fun x=>Nat.le_of_eq (cost x)) legal,?_,by simp;omega⟩
 intro U hu;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hu;exact model x
lemma nextTwo (sharp:antiB) (d:Nat):
  5+d+peak (5+d) TFrks=2+tower (d+1):=by
 obtain ⟨⟨xs,good,all,len⟩,upper⟩:=peakS (5+d) TFrks
 have limit:=(CT.exactGivenAntichains sharp 5 d).2 _ (readHistory good all)
 obtain ⟨ys,ok,allowed,clock⟩:=attainable d
 have other:=upper _ ok allowed
 simp only [List.length_map,len] at limit
 omega
lemma nextOne {z:Nat} (large:2≤z):z+peak z NE.member=2^z:=by
 obtain ⟨k,rfl⟩:∃k,z=k+2:=⟨z-2,by omega⟩
 obtain ⟨⟨xs,good,all,clock⟩,bound⟩:=NE.exactEndgame k
 obtain ⟨⟨ys,ok,allowed,len⟩,upper⟩:=peakS (k+2) NE.member
 have u:=upper xs good all;have v:=bound ys ok allowed
 omega
def FinE (w:Nat):=
 peak w AM2=peak w TFrks+peak (w+peak w TFrks) NE.member
lemma terminal (sharp:antiB) {w:Nat} (large:5≤w) (exchange:FinE w):
  w+peak w AM2=4*tower (w-3):=by
 obtain ⟨d,rfl⟩:∃d,w=5+d:=⟨w-5,by omega⟩
 have twoClock:=nextTwo sharp d
 have oneClock:=nextOne (z:=5+d+peak (5+d) TFrks) (by omega)
 rw [twoClock] at oneClock
 unfold FinE at exchange
 rw [exchange,←Nat.add_assoc,twoClock,oneClock,Nat.pow_add]
 have height:5+d-3=(d+1)+1:=by omega
 rw [height];rfl
end TA
end

namespace OE -- OpeningEquivalence
open TR1 ST1 GE1
def labels (T:RT q) (f:V T→Fin k):RT k where
 n:=T.n
 nonempty:=T.nonempty
 col1:=f
 meet:=T.meet
 idem:=T.idem
 comm:=T.comm
 assoc:=T.assoc
 ancestorsLinear:=T.ancestorsLinear
def inclT (c:Fin (q+1)) (T:RT q):RT (q+1):=
 labels T (fun x=>DI.skip c (T.col1 x))
lemma includeOrder (c:Fin (q+1)) (S T:RT q):
  Nonempty (EmbT (inclT c S) (inclT c T))↔Nonempty (EmbT S T):=by
 constructor
 ·rintro ⟨e⟩
  exact ⟨⟨e.f,e.inj,fun x=>DI.skipInj c (e.label x),e.infimum⟩⟩
 ·rintro ⟨e⟩
  exact ⟨⟨e.f,e.inj,fun x=>congrArg (DI.skip c) (e.label x),e.infimum⟩⟩
lemma image (c:Fin (q+1)) (T:RT (q+1)) (absent:∀x,T.col1 x≠c):
  ∃S,inclT c S=T:=by
 let S:RT q:=labels T (fun x=>DI.undo c (T.col1 x) (absent x))
 refine ⟨S,?_⟩
 cases T with
 | mk n pos col1 meet idem comm assoc anc=>
  have same:(fun x:Fin n=>DI.skip c (DI.undo c (col1 x) (absent x)))=col1:=
   funext (fun _=>DI.back ..)
  change RT.mk n pos _ meet idem comm assoc anc=_
  exact congrArg (fun lab=>RT.mk n pos lab meet idem comm assoc anc) same
lemma history (c:Fin (q+1)) (xs:List (RT (q+1))) (t:Nat):
  (TL t xs∧∀T∈xs,∀x,T.col1 x≠c)↔
  ∃ys:List (RT q),TL t ys∧ys.map (inclT c)=xs:=by
 constructor
 ·rintro ⟨play,absent⟩
  induction xs generalizing t with
  | nil=>exact ⟨[],trivial,rfl⟩
  | cons T xs ih=>
   obtain ⟨S,rfl⟩:=image c T (absent T (by simp))
   obtain ⟨ys,good,eq⟩:=ih (t+1) play.2.2 (fun U h=>absent U (List.mem_cons_of_mem _ h))
   refine ⟨S::ys,⟨play.1,?_,good⟩,by simp [eq]⟩
   intro U hu cmp
   apply play.2.1 (inclT c U) _ ((includeOrder c _ _).mpr cmp)
   rw [←eq];exact List.mem_map_of_mem hu
 ·rintro ⟨ys,play,rfl⟩
  refine ⟨TR1.tra (inclT c) (fun cmp=>(includeOrder c _ _).mp cmp)
   (fun _=>Nat.le_refl _) play,?_⟩
  intro T h x
  obtain ⟨S,_,rfl⟩:=List.mem_map.mp h
  exact DI.miss c (S.col1 x)
lemma firstColour (c:Fin (q+1)) (xs:List (RT (q+1))):
  TL 1 (CO.single c::xs)↔
  ∃ys:List (RT q),TL 2 ys∧ys.map (inclT c)=xs:=by
 rw [←history]
 constructor
 ·intro h
  exact ⟨h.2.2,fun T hT x eq=>h.2.1 T hT ((CO.hit _ _).mpr ⟨x,eq⟩)⟩
 ·rintro ⟨play,absent⟩
  refine ⟨Nat.le_refl 1,?_,play⟩
  intro T ht cmp;obtain ⟨x,h⟩:=(CO.hit _ _).mp cmp
  exact absent T ht x h
lemma exactOpening (q:Nat):TREE (q+1)=1+peak 2 (fun _:RT q=>True):=by
 obtain ⟨⟨xs,play,eq⟩,upper⟩:=spe (q+1)
 obtain ⟨⟨ys,good,_,len⟩,cap⟩:=peakS 2 (fun _:RT q=>True)
 apply Nat.le_antisymm
 ·cases xs with
  | nil=>simp at eq;omega
  | cons T xs=>
   obtain ⟨c,el⟩:=CO.opening play.1
   obtain ⟨absent,tail⟩:=(el xs).mp play
   obtain ⟨zs,legal,size⟩:=(history c xs 2).mp ⟨tail,absent⟩
   have ub:=cap zs legal (fun _ _=>trivial)
   have equal:=congrArg List.length size
   simp only [List.length_cons,List.length_map] at eq equal;omega
 ·let c:Fin (q+1):=⟨q,Nat.lt_succ_self q⟩
  have h:=upper _ ((firstColour c _).mpr ⟨ys,good,rfl⟩)
  simp only [List.length_cons,List.length_map,len] at h;omega
end OE
section

namespace FT1 -- FundingTail
open NB FS1 TR1 GE1
lemma pureOrder (s t:NB.RT 1):
  Ent (pureC s) (pureC t)↔Ent s t:=by
 constructor<;>rintro ⟨e⟩
 ·exact ⟨⟨e.f,e.valid,e.injective,fun _=>Subsingleton.elim _ _,e.infimum⟩⟩
 ·exact ⟨⟨e.f,e.valid,e.injective,fun _=>rfl,e.infimum⟩⟩
lemma noDive (s t:NB.RT 1):¬Ent (wrap s) (pureC t):=by
 rintro ⟨e⟩
 have lab:=e.label (u:=[]) (show At (wrap s) [] [] from (wrap s).root)
 have:C=B:=lab
 contradiction
lemma wrapOrder (s t:NB.RT 1):
  Ent (wrap s) (wrap t)↔Ent s t:=by
 change Ent (gft B (fun _:Fin 1=>pureC s)) (gft B (fun _:Fin 1=>pureC t))↔_
 rw [ctorLaw]
 constructor
 ·rintro (⟨_,f,_,sub⟩|⟨_,dive⟩)
  ·exact (pureOrder s t).mp (sub 0)
  ·exact (noDive s t dive).elim
 ·intro e
  exact Or.inl ⟨rfl,id,fun _ _ eq=>eq,fun _=>(pureOrder s t).mpr e⟩
def hasB (T:TR1.RT 2):=∃i,T.col1 i=B
lemma markedRoot (t:NB.RT 1):hasB (real (wrap t)):=by
 let k:=number (wrap t) [] (wrap t).root
 exact ⟨k,by change (wrap t).col1 (adr (wrap t) k)=B;rw [numS];rfl⟩
def source (x:CT.Tr):=NC2.tree (CC1.spine x.1 [x.2.1,x.2.2])
noncomputable def item (x:CT.Tr):=real (wrap (source x))
lemma mass (x:CT.Tr):(item x).n=1+(5+CT.degree x):=by
 have mono:=TA.cost x
 change (source x).nodes.length=5+CT.degree x at mono
 change (wrap (source x)).nodes.length=_
 simp [wrap,unary,gft,kAdr,List.finRange,List.ofFn_succ,pureC,mono,Nat.add_comm]
lemma reflects {x y:CT.Tr} (h:Nonempty (EmbT (item x) (item y))):
  CT.below x y:=
 (TA.order _ _).mp ((exact ..).mp ((wrapOrder ..).mp ((exact ..).mpr h)))
private lemma shiftWrap {t:Nat} {xs:List CT.Tr}
  (ok:CT.Play 5 t xs):TL (t+1) (xs.map item):=by
 induction xs generalizing t with
 | nil=>trivial
 | cons x xs ih=>
  have fits:5+CT.degree x≤t:=ok.1
  refine ⟨by rw [mass];omega,?_,ih ok.2.2⟩
  intro T ht e
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ht
  exact ok.2.1 y hy (reflects e)
lemma history:∃xs:List (TR1.RT 2),TL 255 xs∧
  255+xs.length=3+CR1.tower 250∧∀T∈xs,∃x,T=item x:=by
 obtain ⟨ys,ok,clock⟩:=CT.can 5 249
 rw [show 249+1=250 by decide] at clock
 refine ⟨ys.map item,shiftWrap ok,by simp;omega,?_⟩
 intro T ht;obtain ⟨x,_,rfl⟩:=List.mem_map.mp ht;exact ⟨x,rfl⟩
end FT1
end

namespace Fun1 -- Funding
open FS1 FT1 GE1 TR1
lemma witness:∃xs:List (TR1.RT 2),TL 2 xs∧
  ST1.Permit hasB xs∧2+xs.length=3+CR1.tower 250:=by
 obtain ⟨paths,okPaths,nPaths,fromPaths⟩:=FP1.sch
 obtain ⟨tail,okTail,nTail,fromTail⟩:=FT1.history
 have six:=FO.length
 have afterPrefix:TL (2+FO.pref.length) paths:=by simpa [six] using okPaths
 have prefixPaths:=DE.join FO.legal afterPrefix (by
  intro T ht P hp
  obtain ⟨a,b,rfl⟩:=fromPaths P hp
  exact FO.avoidsMarked ht a b)
 let head:=FO.pref++paths
 have lengthHead:head.length=253:=by simp [head,six,nPaths]
 have fits:TL (2+head.length) tail:=by simpa [lengthHead] using okTail
 have whole:=DE.join prefixPaths fits (by
  intro T ht U hu
  obtain ⟨x,rfl⟩:=fromTail U hu
  rcases List.mem_append.mp ht with h|h
  ·exact FO.avoidsWrap h (source x)
  ·obtain ⟨a,b,rfl⟩:=fromPaths T h
   exact FP1.markedVsWrap a b (source x))
 refine ⟨head++tail,whole,?_,by simp only [List.length_append,lengthHead];omega⟩
 intro T ht
 rcases List.mem_append.mp ht with h|h
 ·rcases List.mem_append.mp h with pre|path
  ·exact FO.containsB pre
  ·obtain ⟨a,b,rfl⟩:=fromPaths T path
   exact FP1.markedContains a b
 ·obtain ⟨x,rfl⟩:=fromTail T h;exact markedRoot _
end Fun1
section

namespace NC1 -- NativeChildren
open ST1 TR1
lemma finInj {m n:Nat} (f:Fin m→Fin n) (inj:∀i j,f i=f j→ i=j):m≤n:=by
 apply Nat.le_of_not_gt;intro bad
 let v (i:Nat):=if ok:i< m then (f ⟨i,ok⟩).val else 0
 obtain ⟨i,j,lt,b,eq⟩:=MB.pigeon n v (fun i h=>by
  have le:i< m:=by omega
  simpa only [v,dif_pos le] using (f ⟨i,le⟩).isLt)
 have hi:i< m:=by omega
 have hj:j< m:=by omega
 simp only [v,dif_pos hi,dif_pos hj] at eq
 exact Nat.ne_of_lt lt (congrArg Fin.val (inj _ _ (Fin.ext eq)))
lemma getInj {xs:List α} (nd:xs.Nodup) {i j:Fin xs.length} (eq:xs.get i=xs.get j):i=j:=by
 apply Fin.ext
 apply (List.getElem?_inj i.isLt nd).mp
 rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
 exact congrArg some eq
lemma count {xs ys:List α} (unique:xs.Nodup) (into:∀x∈xs,x∈ys):xs.length≤ys.length:=by
 classical
 have seek (i:Fin xs.length):=List.get_of_mem (into _ (xs.get_mem i))
 let f (i:Fin xs.length):=(seek i).choose
 have val (i):ys.get (f i)=xs.get i:=(seek i).choose_spec
 exact finInj f (fun i j eq=>getInj unique ((val i).symm.trans ((congrArg ys.get eq).trans (val j))))
lemma brND (p:Pt q):(brs p).Nodup:=
 List.Pairwise.of_map (pt1 p) (fun _ _ h e=>h (congrArg (pt1 p) e)) (dis1 p)
noncomputable def index (p:Pt q) (i:Br p):=(List.get_of_mem (inBr p i)).choose
lemma getI (p:Pt q) (i:Br p):(brs p).get (index p i)=i:=
 (List.get_of_mem (inBr p i)).choose_spec
noncomputable def ver (p:Pt q):List (V p.tree):=by
 classical exact (List.finRange p.tree.n).filter (fun x=>decide (Anc p.tree p.root x))
noncomputable def mass (p:Pt q):=(ver p).length
lemma sits (p:Pt q) (x:V p.tree):x∈ver p↔Anc p.tree p.root x:=by
 classical simp [ver,memAll]
lemma finNodup (n:Nat):(List.finRange n).Nodup:=by
 apply List.pairwise_iff_getElem.mpr;intro i j hi hj lt eq
 simp [List.finRange] at eq;omega
lemma verN (p:Pt q):(ver p).Nodup:=
 List.Pairwise.filter _ (finNodup _)
lemma positive (p:Pt q):0< mass p:=List.length_pos_of_mem ((sits p _).mpr (refl _))
lemma split (p:Pt q):mass p=1+((brs p).map (fun i=>mass (pt1 p i))).sum:=by
 let sub (i:Br p):List (V p.tree):=ver (pt1 p i)
 let all:=p.root::(brs p).flatMap sub
 have allMem (x:V p.tree):x∈all↔x∈ver p:=by
  rw [sits]
  constructor
  ·rintro h
   rcases List.mem_cons.mp h with rfl|m
   ·exact refl _
   ·obtain ⟨i,_,under⟩:=List.mem_flatMap.mp m
    exact trans i.property.1 ((sits (pt1 p i) x).mp under)
  ·intro hx
   by_cases eq:x=p.root
   ·exact List.mem_cons.mpr (Or.inl eq)
   ·obtain ⟨v,c,ix⟩:=brEx hx (Ne.symm eq)
    let i:Br p:=⟨v,c⟩
    exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
     ⟨i,inBr p i,(sits (pt1 p i) x).mpr ix⟩))
 have unique:all.Nodup:=by
  apply List.nodup_cons.mpr
  constructor
  ·intro h
   obtain ⟨i,_,ix⟩:=List.mem_flatMap.mp h
   exact i.property.2.1 (anti i.property.1 ((sits (pt1 p i) p.root).mp ix))
  ·apply List.pairwise_flatMap.mpr
   refine ⟨fun i _=>verN (pt1 p i),(brND p).imp ?_⟩
   intro i j ne x hx y hy eq
   subst y
   exact ne (Subtype.ext (uniqBr i.property j.property ((sits (pt1 p i) x).mp hx)
    ((sits (pt1 p j) x).mp hy)))
 have length:=Nat.le_antisymm (count (verN p) (fun x hx=>(allMem x).mpr hx))
  (count unique (fun x hx=>(allMem x).mp hx))
 simpa only [all,List.length_cons,List.length_flatMap,Nat.add_comm _ 1] using! length
lemma memB {k:Nat} {xs:List Nat} (h:k∈xs):k≤xs.sum:=by
 induction xs with
 | nil=>contradiction
 | cons a xs ih=>
  rcases List.mem_cons.mp h with rfl|mem
  ·simp
  ·have:=ih mem;simp;omega
lemma sma (p:Pt q) (i:Br p):mass (pt1 p i)< mass p:=by
 rw [split p]
 have h:=memB (List.mem_map.mpr ⟨i,inBr p i,rfl⟩:
  mass (pt1 p i)∈(brs p).map (fun k=>mass (pt1 p k)))
 omega
lemma full (T:RT q):mass ⟨T,NA.root T⟩=T.n:=by
 classical
 have h:ver ⟨T,NA.root T⟩=List.finRange T.n:=by
  apply List.filter_eq_self.mpr
  intro x _;exact decide_eq_true (NA.above T x)
 simp [mass,h]
lemma atMost (p:Pt q):(brs p).length< mass p:=by
 rw [split]
 have lower (xs:List (Br p)):xs.length≤(xs.map (fun i=>mass (pt1 p i))).sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>have h:=positive (pt1 p x);simp only [List.length_cons,List.map_cons,List.sum_cons];omega
 have:=lower (brs p);omega
end NC1
end

namespace FC3 -- FiniteCut
variable {q:Nat}
open TR1 ST1 GE1
def Pure (c:Fin q) (T:RT q):=∀i,T.col1 i=c
noncomputable def W (c:Fin q):=2+peak 2 (fun T:RT q=>¬Pure c T)
lemma pureUnique {T:RT q} {c d:Fin q} (a:Pure c T) (b:Pure d T):c=d:=by
 let i:Fin T.n:=⟨0,T.nonempty⟩
 exact (a i).symm.trans (b i)
lemma closed (c:Fin q) (T U:RT q) (e:Nonempty (EmbT T U)) (h:Pure c U):Pure c T:=by
 obtain ⟨f⟩:=e;exact fun i=>(f.label i).symm.trans (h (f.f i))
def Covers (xs:List (RT q)):=∀c:Fin q,∃T∈xs,Pure c T
lemma count {xs:List (RT q)} (all:Covers xs):q≤xs.length:=by
 classical
 have pick (c:Fin q):∃i:Fin xs.length,Pure c (xs.get i):=by
  obtain ⟨T,ht,h⟩:=all c
  obtain ⟨i,eq⟩:=List.get_of_mem ht
  exact ⟨i,eq▸h⟩
 let index (c:Fin q):=(pick c).choose
 apply NC1.finInj index
 intro c d same
 have hc:Pure c (xs.get (index c)):=(pick c).choose_spec
 have hd:Pure d (xs.get (index d)):=(pick d).choose_spec
 rw [same] at hc;exact pureUnique hc hd
lemma lastCut (pos:0<q) (xs:List (RT q)) (all:Covers xs):
  ∃c pre cut rest,xs=pre++cut::rest∧Pure c cut∧
   (∀T∈pre,¬Pure c T)∧(∀d,d≠c→∃T∈pre,Pure d T)∧q≤pre.length+1:=by
 classical
 generalize eq:xs.reverse=ys
 have hx:xs=ys.reverse:=by rw [←eq,List.reverse_reverse]
 subst xs
 clear eq
 induction ys with
 | nil=>
  obtain ⟨T,h,_⟩:=all ⟨0,pos⟩;contradiction
 | cons last ys ih=>
  simp only [List.reverse_cons] at all ⊢
  let xs:=ys.reverse
  change Covers (xs++[last]) at all
  by_cases old:Covers xs
  ·obtain ⟨c,pre,cut,rest,eq,h,free,found,cap⟩:=ih old
   exact ⟨c,pre,cut,rest++[last],by simp [eq],h,free,found,cap⟩
  ·have mis:∃c:Fin q,¬∃T∈xs,Pure c T:=Classical.not_forall.mp old
   obtain ⟨c,miss⟩:=mis
   obtain ⟨y,mem,py⟩:=all c
   have ey:y=last:=by
    rcases List.mem_append.mp mem with h|h
    ·exact False.elim (miss ⟨y,h,py⟩)
    ·exact List.mem_singleton.mp h
   subst y
   refine ⟨c,xs,last,[],rfl,py,fun x hx h=>miss ⟨x,hx,h⟩,?_,by simpa using count all⟩
   intro d ne
   obtain ⟨T,ht,pd⟩:=all d
   rcases List.mem_append.mp ht with h|h
   ·exact ⟨T,h,pd⟩
   ·obtain rfl:=List.mem_singleton.mp h;exact (ne (pureUnique pd py)).elim
lemma maximumCovers {t:Nat} (start:0<t) {xs:List (RT q)}
  (legal:TL t xs) (longest:xs.length=peak t (fun _:RT q=>True)):Covers xs:=by
 classical
 intro c
 apply Classical.byContradiction
 intro mis
 let one:=CO.single c
 have pureOne:Pure c one:=fun _=>rfl
 have sizeOne:one.n=1:=rfl
 have singleton:TL (t+xs.length) [one]:=
  ⟨by omega,by simp,trivial⟩
 have extended:=DE.join legal singleton (by
  intro S hS T hT e
  obtain rfl:=List.mem_singleton.mp hT
  exact mis ⟨S,hS,closed c S one e pureOne⟩)
 have cost:=(peakS t (fun _:RT q=>True)).2 _ extended (fun _ _=>trivial)
 simp only [List.length_append,List.length_cons,List.length_nil] at cost
 omega
lemma maximumOrientation (pos:0<q) {xs:List (RT q)} (legal:TL 2 xs)
  (longest:xs.length=peak 2 (fun _:RT q=>True)):
  ∃c pre cut rest,xs=pre++cut::rest∧Pure c cut∧
   (∀T∈pre,¬Pure c T)∧(∀d,d≠c→∃T∈pre,Pure d T)∧q≤pre.length+1:=
 lastCut pos xs (maximumCovers (by decide) legal longest)
end FC3
section

namespace CM -- CompilerMarkers
open NB NC2
def paiK (a b:MT) (i:Fin 2):=if i.val=0 then a else b
def pair (a b:MT):=gft 0 (paiK a b)
def mrk (d:Nat):Nat→MT
 | 0=>leaf
 | h+1=>gft 0 (fun _:Fin d=>mrk d h)
lemma entC (s:MT) {c:Fin 1} (kids:Fin n→MT) (i:Fin n)
  (e:Ent s (kids i)):Ent s (gft c kids):=by
 apply (rootsOrDive (S:=s) (T:=gft c kids) (p:=[]) (r:=[]) s.root (gft c kids).root).mpr
 exact Or.inr ⟨branchOf c kids i,tra1 (identical _ _) (flip (armView c kids i)) e⟩
lemma smaC (kids:Fin n→MT) (hn:n<d) (h:Nat):
  Ent (mrk d (h+1)) (gft 0 kids)↔∃j,Ent (mrk d (h+1)) (kids j):=
 ⟨fDive _ _ _ _ hn,fun ⟨j,e⟩=>entC _ kids j e⟩
lemma eSz {s t:MT} (e:Ent s t):s.nodes.length≤t.nodes.length:=by
 obtain ⟨f⟩:=(NB.exact ..).mp e
 apply Nat.le_of_not_gt
 intro less
 let v (i:Nat):=if h:i< s.nodes.length then (f.f ⟨i,h⟩).val else 0
 obtain ⟨i,j,ij,lim,eq⟩:=MB.pigeon t.nodes.length v (fun i hi=>by
  have h:i< s.nodes.length:=by omega
  simp [v,h];exact (f.f ⟨i,h⟩).isLt)
 have ib:i< s.nodes.length:=by omega
 have jb:j< s.nodes.length:=by omega
 simp only [v,dif_pos ib,dif_pos jb] at eq
 have neq:=congrArg Fin.val (f.inj (Fin.ext eq))
 exact (Nat.ne_of_lt ij) neq
lemma sizePair (s t:MT):(pair s t).nodes.length=1+s.nodes.length+t.nodes.length:=by
 simp [pair,gft,kAdr,paiK,List.finRange,List.ofFn_succ];omega
lemma pairLaw (a b c d:MT):Ent (pair a b) (pair c d)↔
  (Ent a c∧Ent b d)∨(Ent a d∧Ent b c)∨
  Ent (pair a b) c∨Ent (pair a b) d:=by
 rw [pair,pair,ctorLaw]
 have cases2 (i:Fin 2):i=0∨i=1:=by
  have bound:=i.isLt
  by_cases e:i.val=0
  ·exact Or.inl (Fin.ext e)
  ·exact Or.inr (Fin.ext (by change i.val=1;omega))
 constructor
 ·rintro (⟨_,f,inj,ok⟩|⟨j,sub⟩)
  ·have ne:f 0≠f 1:=fun h=>(by decide:(0:Fin 2)≠1) (inj 0 1 h)
   have a0:=ok 0;have a1:=ok 1
   rcases cases2 (f 0) with e|e<;>rcases cases2 (f 1) with h|h<;>
    simp_all [paiK]
  ·rcases cases2 j with rfl|rfl
   ·exact Or.inr (Or.inr (Or.inl sub))
   ·exact Or.inr (Or.inr (Or.inr sub))
 ·rintro (⟨ac,bd⟩|⟨ad,bc⟩|cok|dok)
  ·exact Or.inl ⟨rfl,id,fun _ _ e=>e,fun i=>(cases2 i).elim
    (fun h=>h▸ac) (fun h=>h▸bd)⟩
  ·let rev (i:Fin 2):Fin 2:=if i=0 then 1 else 0
   have twice (i:Fin 2):rev (rev i)=i:=by rcases cases2 i with rfl|rfl<;>decide
   refine Or.inl ⟨rfl,rev,fun i j e=>(twice i).symm.trans ((congrArg rev e).trans (twice j)),?_⟩
   intro i;rcases cases2 i with rfl|rfl
   ·exact ad
   ·exact bc
  ·exact Or.inr ⟨0,cok⟩
  ·exact Or.inr ⟨1,dok⟩
def lisC (bar:MT):List MT→MT
 | []=>bar
 | x::xs=>pair x (lisC bar xs)
lemma conB (bar:MT) (xs:List MT):Ent bar (lisC bar xs):=by
 induction xs with
 | nil=>exact ident _
 | cons x xs ih=>exact entC bar (paiK x (lisC bar xs)) 1 ih
lemma listReflect (bar:MT) (xs ys:List MT) (safe:∀y∈ys,¬Ent bar y):
  Ent (lisC bar xs) (lisC bar ys)→NWQO.Sub Ent xs ys:=by
 induction ys generalizing xs with
 | nil=>
  intro e
  cases xs with
  | nil=>exact .nil
  | cons x xs=>
   have bound:=eSz e
   have sub:=eSz (conB bar xs)
   change (pair x (lisC bar xs)).nodes.length≤bar.nodes.length at bound
   rw [sizePair] at bound
   omega
 | cons y ys ih=>
  intro e
  cases xs with
  | nil=>exact NWQO.nilSub _
  | cons x xs=>
   have tailSafe:=fun z (hz:z∈ys)=>safe z (List.mem_cons_of_mem y hz)
   rcases (pairLaw ..).mp e with ⟨xy,tt⟩|⟨_,bad⟩|bad|skip
   ·exact .take xy (ih xs tailSafe tt)
   ·exact False.elim (safe y (by simp) (compose (conB bar xs) bad))
   ·exact False.elim (safe y (by simp) (compose (conB bar (x::xs)) bad))
   ·exact .skip (ih (x::xs) tailSafe skip)
end CM
end

namespace MR1 -- MarkerRank
open NB NC2 CM
lemma sizG (kids:Fin n→MT):
  (gft 0 kids).nodes.length=1+((List.finRange n).map (fun i=>(kids i).nodes.length)).sum:=by
 simp [gft,kAdr,List.length_flatMap,List.map_map,Nat.add_comm,Function.comp_def]
lemma sizeZero (d:Nat):(mrk d 0).nodes.length=1:=rfl
lemma sizeSucc (d h:Nat):
  (mrk d (h+1)).nodes.length=1+d*(mrk d h).nodes.length:=by
 rw [mrk,sizG,List.map_const']
 simp [List.sum_replicate_nat]
lemma sizeUpper {d:Nat} (arity:2≤d) (h:Nat):
  (mrk d h).nodes.length+1≤2*d^h:=by
 induction h with
 | zero=>simp [sizeZero]
 | succ h ih=>
  have bound:=Nat.mul_le_mul_left d ih
  rw [Nat.mul_add,Nat.mul_one] at bound
  rw [sizeSucc,Nat.pow_succ]
  rw [Nat.mul_left_comm d 2,Nat.mul_comm d (d^h)] at bound
  omega
lemma heightStrict {d:Nat} (arity:0<d) (h:Nat):
  (mrk d h).nodes.length < (mrk d (h+1)).nodes.length:=by
 rw [sizeSucc]
 have le:1*(mrk d h).nodes.length≤d*(mrk d h).nodes.length:=
  Nat.mul_le_mul_right _ arity
 simp only [Nat.one_mul] at le;omega
lemma nest {d:Nat} (arity:0<d) {i j:Nat} (le:i≤j):
  Ent (mrk d i) (mrk d j):=by
 induction j with
 | zero=>
  obtain rfl:=Nat.eq_zero_of_le_zero le;exact ident _
 | succ j ih=>
  by_cases eq:i=j+1
  ·subst i;exact ident _
  ·exact entC _ (fun _:Fin d=>mrk d j) ⟨0,arity⟩ (ih (by omega))
lemma zeroMarker (i j:Nat):Ent (mrk 0 i) (mrk 0 j):=by
 cases i<;>cases j<;>apply (ctorLaw ..).mpr<;>
  exact Or.inl ⟨rfl,Fin.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
lemma marO (d i j:Nat):Ent (mrk d i) (mrk d j)↔d=0∨i≤j:=by
 by_cases z:d=0
 ·subst d;exact ⟨fun _=>Or.inl rfl,fun _=>zeroMarker i j⟩
 have ar:0<d:=by omega
 constructor
 ·intro e;right;apply Nat.le_of_not_gt;intro bad
  have sub:=eSz (nest ar (by omega:j+1≤ i))
  have cap:=eSz e
  have lt:=heightStrict ar j;omega
 ·rintro (bad|le)
  ·contradiction
  ·exact nest ar le
lemma avoU {d i j:Nat} (dpos:0<d) (le:i≤j) {S:MT}
  (small:¬Ent (mrk d i) S):¬Ent (mrk d j) S:=
 fun e=>small (compose (nest dpos le) e)
def unary (S:MT):=gft 0 (fun _:Fin 1=>S)
def stem:Nat→MT→MT
 | 0,s=>s
 | n+1,s=>unary (stem n s)
lemma steS (n:Nat) (S:MT):(stem n S).nodes.length=n+S.nodes.length:=by
 induction n with
 | zero=>simp [stem]
 | succ n ih=>simp [stem,unary,sizG,List.finRange,List.ofFn_succ,ih];omega
lemma intS (n:Nat) (S:MT):Ent S (stem n S):=by
 induction n with
 | zero=>exact ident _
 | succ n ih=>exact entC _ (fun _:Fin 1=>stem n S) 0 ih
lemma throughStem {d:Nat} (ar:2≤d) (h n:Nat) (S:MT):
  Ent (mrk d (h+1)) (stem n S)↔Ent (mrk d (h+1)) S:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw [stem,unary,smaC (hn:=by omega)]
  exact ⟨fun ⟨_,e⟩=>ih.mp e,fun e=>⟨0,ih.mpr e⟩⟩
lemma binaryRule (h:Nat) (A B:MT):
  Ent (mrk 2 (h+1)) (pair A B)↔
   (Ent (mrk 2 h) A∧Ent (mrk 2 h) B)∨
   Ent (mrk 2 (h+1)) A∨Ent (mrk 2 (h+1)) B:=by
 let m:=mrk 2 h
 have eq:mrk 2 (h+1)=pair m m:=by
  change gft 0 _=gft 0 _
  apply congrArg (gft 0)
  funext i;simp [paiK,m]
 rw [eq,pairLaw]
 constructor
 ·rintro (a|⟨b,a⟩|c);exact Or.inl a;exact Or.inl ⟨a,b⟩;exact Or.inr c
 ·rintro (ab|c);exact Or.inl ab;exact Or.inr (Or.inr c)
lemma binL1 (h:Nat) (xs:List MT) (heads:∀x∈xs,¬Ent (mrk 2 h) x):
  Ent (mrk 2 h) (lisC (mrk 2 h) xs)∧
  ¬Ent (mrk 2 (h+1)) (lisC (mrk 2 h) xs):=by
 refine ⟨conB _ _,?_⟩
 induction xs with
 | nil=>intro e;have:=(marO 2 (h+1) h).mp e;omega
 | cons x xs ih=>
  intro e
  have n:=heads x (by simp)
  rcases (binaryRule ..).mp e with ⟨bad,_⟩|bad|bad
  ·exact n bad
  ·exact avoU (by decide:0<2) (by omega:h≤h+1) n bad
  ·exact ih (fun a h=>heads a (List.mem_cons_of_mem x h)) bad
end MR1
section

namespace PT -- PairTags
open NB NC2 CM MR1
def arm (d h n:Nat):=MR1.stem n (mrk d h)
lemma armS (d h n:Nat):(arm d h n).nodes.length=n+(mrk d h).nodes.length:=
 steS ..
lemma armRef {d h i j:Nat} (e:Ent (arm d h i) (arm d h j)):i≤j:=by
 have bound:=eSz e;rw [armS,armS] at bound;omega
lemma armC (d h n:Nat):Ent (mrk d h) (arm d h n):=intS ..
lemma armAvoid {d:Nat} (large:2≤d) (h n:Nat):¬Ent (mrk d (h+1)) (arm d h n):=by
 intro e;have bad:=(marO d (h+1) h).mp ((throughStem large h n _).mp e);omega
def triKids (a b c:MT) (i:Fin 3):=if i.val=0 then a else if i.val=1 then b else c
def tri (a b c:MT):=gft 0 (triKids a b c)
lemma triSize (a b c:MT):(tri a b c).nodes.length=1+a.nodes.length+b.nodes.length+c.nodes.length:=by
 simp [tri,triKids,sizG,List.finRange,List.ofFn_succ];omega
lemma cases3 (i:Fin 3):i=0∨i=1∨i=2:=by
 have lt:=i.isLt
 by_cases z:i.val=0
 ·exact Or.inl (Fin.ext z)
 by_cases o:i.val=1
 ·exact Or.inr (Or.inl (Fin.ext o))
 ·exact Or.inr (Or.inr (Fin.ext (by change i.val=2;omega)))
lemma triChild₁ {s a b c:MT} (e:Ent s b):Ent s (tri a b c):=
 entC _ (triKids a b c) 1 e
lemma triChild₂ {s a b c:MT} (e:Ent s c):Ent s (tri a b c):=
 entC _ (triKids a b c) 2 e
def item (d h K i:Nat) (P:MT):=tri P (arm d h i) (arm d h (2*K-i))
lemma itemSize {K i:Nat} (hi:i<K) (d h:Nat) (p:MT):
  (item d h K i p).nodes.length=1+p.nodes.length+2*(mrk d h).nodes.length+2*K:=by
 rw [item,triSize,armS,armS];omega
lemma itemContains (d h K i:Nat) (p:MT):Ent (mrk d h) (item d h K i p):=
 triChild₁ (armC ..)
lemma iteA {d:Nat} (large:3<d) (K h i:Nat) {p:MT} (safe:¬Ent (mrk d h) p):
  ¬Ent (mrk d (h+1)) (item d h K i p):=by
 intro e
 obtain ⟨j,cmp⟩:=fDive _ _ _ _ large e
 rcases cases3 j with rfl|rfl|rfl
 ·exact avoU (by omega:0<d) (by omega:h≤h+1) safe cmp
 ·exact armAvoid (by omega) h i cmp
 ·exact armAvoid (by omega) h _ cmp
lemma slots {f:Fin 3→Fin 3} (inj:∀i j,f i=f j→ i=j) (a:f 1≠0) (b:f 2≠0):
  f 0=0∧((f 1=1∧f 2=2)∨(f 1=2∧f 2=1)):=by
 have ne {i j:Fin 3} (diff:i≠j):f i≠f j:=fun h=>diff (inj i j h)
 have n01:=ne (by decide:(0:Fin 3)≠1)
 have n02:=ne (by decide:(0:Fin 3)≠2)
 have n12:=ne (by decide:(1:Fin 3)≠2)
 rcases cases3 (f 0) with z|z|z<;>rcases (cases3 (f 1)).resolve_left a with o|o<;>
  rcases (cases3 (f 2)).resolve_left b with t|t<;>simp_all
lemma typR {K i j:Nat} (hi:i<K) (hj:j<K)
  (cmp:(i≤j∧2*K-i≤2*K-j)∨(i≤2*K-j∧2*K-i≤j)):i=j:=by omega
lemma iteR {d h K i j:Nat} {p q:MT} (hi:i<K) (hj:j<K)
  (safe:¬Ent (mrk d h) q)
  (e:Ent (item d h K i p) (item d h K j q)):
  i=j∧Ent p q:=by
 let a:=arm d h i;let b:=arm d h (2*K-i)
 let c:=arm d h j;let z:=arm d h (2*K-j)
 rcases (ctorLaw 0 0 (triKids p a b) (triKids q c z)).mp e with ⟨_,f,inj,kidsT⟩|⟨v,dive⟩
 ·have no₁:f 1≠0:=by
   intro bad;have cmp:=kidsT 1;rw [bad] at cmp
   exact safe (compose (armC ..) cmp)
  have no₂:f 2≠0:=by
   intro bad;have cmp:=kidsT 2;rw [bad] at cmp
   exact safe (compose (armC ..) cmp)
  obtain ⟨zero,perm⟩:=slots inj no₁ no₂
  have payload:=kidsT 0;rw [zero] at payload
  refine ⟨typR hi hj ?_,payload⟩
  have one:=kidsT 1;have two:=kidsT 2
  rcases perm with ⟨o,t⟩|⟨o,t⟩<;>rw [o] at one<;>rw [t] at two
  ·exact Or.inl ⟨armRef one,armRef two⟩
  ·exact Or.inr ⟨armRef one,armRef two⟩
 ·rcases cases3 v with rfl|rfl|rfl
  ·exact False.elim (safe (compose (itemContains d h K i p) dive))
  ·have cap:=eSz dive
   change (item d h K i p).nodes.length≤(arm d h j).nodes.length at cap
   rw [itemSize hi,armS] at cap;omega
  ·have cap:=eSz dive
   change (item d h K i p).nodes.length≤(arm d h (2*K-j)).nodes.length at cap
   rw [itemSize hi,armS] at cap;omega
end PT
end

namespace PC1 -- PairContainers
open NB NC2 CM PT MR1
def items (bar:MT):List MT→MT
 | []=>bar
 | x::xs=>tri x (items bar xs) bar
lemma withBar (bar:MT) (xs:List MT):Ent bar (items bar xs):=by
 cases xs with
 | nil=>exact ident _
 | cons x xs=>exact triChild₂ (ident _)
lemma tooLarge (bar x:MT) (xs:List MT):¬Ent (items bar (x::xs)) bar:=by
 intro cmp;have h:=eSz cmp
 change (tri _ _ _).nodes.length≤_ at h
 rw [triSize] at h;omega
lemma safeList {d:Nat} (large:3<d) (h:Nat) (xs:List MT)
  (heads:∀x∈xs,¬ Ent (mrk d h) x):¬Ent (mrk d (h+1)) (items (mrk d h) xs):=by
 have nb:¬Ent (mrk d (h+1)) (mrk d h):=by rw [marO];omega
 induction xs with
 | nil=>exact nb
 | cons x xs ih=>
  intro e
  obtain ⟨i,hit⟩:=fDive _ _ _ _ large e
  rcases cases3 i with rfl|rfl|rfl
  ·exact avoU (by omega) (Nat.le_succ h) (heads x (by simp)) hit
  ·exact ih (fun z hz=>heads z (List.mem_cons_of_mem x hz)) hit
  ·exact nb hit
lemma itemsReflect (bar:MT) (xs ys:List MT) (heads:∀y∈ys,¬Ent bar y)
  (e:Ent (items bar xs) (items bar ys)):NWQO.Sub Ent xs ys:=by
 induction ys generalizing xs with
 | nil=>
  cases xs with
  | nil=>exact .nil
  | cons x xs=>exact (tooLarge bar x xs e).elim
 | cons y ys ih=>
  cases xs with
  | nil=>exact NWQO.nilSub _
  | cons x xs=>
   let below:=fun z (mem:z∈ys)=>heads z (List.mem_cons_of_mem y mem)
   have blocked:=heads y (by simp)
   rcases (ctorLaw ..).mp e with ⟨_,f,inj,hit⟩|⟨i,hit⟩
   ·have a:f 1≠0:=by
     intro eq;have w:=hit 1;rw [eq] at w
     exact blocked (compose (withBar bar xs) w)
    have b:f 2≠0:=by
     intro eq;have w:=hit 2;rw [eq] at w;exact blocked w
    obtain ⟨hd,ord|rev⟩:=PT.slots inj a b
    ·have w:=hit 0;rw [hd] at w
     have tail:=hit 1;rw [ord.1] at tail
     exact .take w (ih xs below tail)
    ·have w:=hit 0;rw [hd] at w
     have tail:=hit 1;rw [rev.1] at tail
     cases xs with
     | nil=>exact .take w (NWQO.nilSub _)
     | cons z zs=>exact (tooLarge bar z zs tail).elim
   ·rcases cases3 i with rfl|rfl|rfl
    ·exact (blocked (compose (withBar bar (x::xs)) hit)).elim
    ·exact .skip (ih (x::xs) below hit)
    ·exact (tooLarge bar x xs hit).elim
def fields (head:MT) (side:Fin r→MT):Fin (r+1)→MT:=Fin.cases head side
def shell (head:MT) (side:Fin r→MT):=gft 0 (fields head side)
lemma hasSlot {mark:MT} {r:Nat} {head:MT} {side:Fin r→MT}
  (i:Fin r) (h:Ent mark (side i)):Ent mark (shell head side):=
 entC _ (fields head side) i.succ h
lemma onto {f:Fin n→Fin n} (inject:∀i j,f i=f j→ i=j) (k:Fin n):∃i,f i=k:=by
 classical
 apply Classical.byContradiction;intro no
 let g (i:Fin n):=DI.undo k (f i) (fun eq=>no ⟨i,eq⟩)
 have sec (i):DI.skip k (g i)=f i:=DI.back ..
 have:=NC1.finInj g (fun i j eq=>inject i j
  ((sec i).symm.trans ((congrArg (DI.skip k) eq).trans (sec j))))
 have:=k.isLt;omega
lemma slotReflect {r:Nat} (pos:0<r) {bar head tail:MT} {left right:Fin r→MT}
  (marked:∀i,Ent bar (left i)) (safe:¬Ent bar tail)
  (e:Ent (shell head left) (shell tail right)):
  (Ent head tail∧∃f:Fin r→Fin r,(∀i j,f i=f j→ i=j)∧
    ∀i,Ent (left i) (right (f i)))∨∃j,Ent (shell head left) (right j):=by
 rcases (ctorLaw ..).mp e with ⟨_,f,inj,hit⟩|⟨j,dive⟩
 ·left
  have nz (i:Fin r):f i.succ≠0:=by
   intro eq;have h:=hit i.succ;rw [eq] at h;exact safe (compose (marked i) h)
  obtain ⟨k,k0⟩:=onto inj 0
  have head0:f 0=0:=by cases k using Fin.cases with
               | zero=>exact k0
               | succ i=>exact (nz i k0).elim
  have hcmp:=hit 0;rw [head0] at hcmp
  let g (i:Fin r):=(f i.succ).pred (nz i)
  have sec (i:Fin r):(g i).succ=f i.succ:=Fin.succ_pred ..
  refine ⟨hcmp,g,?_,?_⟩
  ·intro i j eq
   have:=inj i.succ j.succ ((sec i).symm.trans ((congrArg Fin.succ eq).trans (sec j)))
   exact Fin.succ_inj.mp this
  ·intro i;have h:=hit i.succ;rw [←sec] at h;exact h
 ·cases j using Fin.cases with
  | zero=>exact (safe (compose (hasSlot ⟨0,pos⟩ (marked _)) dive)).elim
  | succ j=>exact Or.inr ⟨j,dive⟩
lemma shellAvoid {d h r:Nat} (arity:r+1<d) (head:MT) (side:Fin r→MT)
  (safeHead:¬Ent (mrk d (h+1)) head) (safeSide:∀i,¬Ent (mrk d (h+1)) (side i)):
  ¬Ent (mrk d (h+1)) (shell head side):=by
 intro e
 obtain ⟨i,hit⟩:=fDive _ _ _ _ arity e
 cases i using Fin.cases with
 | zero=>exact safeHead hit
 | succ i=>exact safeSide i hit
end PC1
section

namespace CC4 -- CompilerCore
open TR1 ST1
def Uni (s t:Pt q) (j:Br t):=
 ∀i:Br s,Below (pt1 s i) (pt1 t j)
lemma noUA {s t:Pt q} (no:¬Below s t)
  (lab:s.tree.col1 s.root=t.tree.col1 t.root)
  (g:Br s→Br t) (u:∀i,Uni s t (g i)):
  ¬ (∀i j,g i=g j→ i=j):=
 fun inject=>no (glue lab g inject (fun i=>u i i))
lemma classifiedOrUniversal (s t:Pt q) (j:Br t):
  Uni s t j∨∃i:Br s,¬Below (pt1 s i) (pt1 t j):=by
 classical
 by_cases ok:Uni s t j
 ·exact Or.inl ok
 ·exact Or.inr (Classical.not_forall.mp ok)
lemma blockReplay {α β:Type} {R:α→α→Prop} {S:β→β→Prop}
  {cost:α→Nat} {mass:β→Nat} (q:Nat) (block:α→List β)
  (width:∀x,(block x).length=q)
  (fits:∀x i,cost x≤ i→Legal S mass (q*(i+1)) (block x))
  (reflects:∀x y,∀a∈block x,∀b∈block y,S a b→R x y)
  {xs:List α} {t:Nat} (valid:Legal R cost t xs):
  Legal S mass (q*(t+1)) (xs.flatMap block)∧(xs.flatMap block).length=q*xs.length:=by
 induction xs generalizing t with
 | nil=>simp [List.flatMap,Legal]
 | cons x xs ih=>
  obtain ⟨fit,bad,tail⟩:=valid
  obtain ⟨play,len⟩:=ih tail
  simp only [List.flatMap_cons,List.length_append,width,len,List.length_cons]
  refine ⟨DE.join (fits x t fit) ?_ ?_,by rw [Nat.mul_succ,Nat.add_comm]⟩
  ·simpa [width,Nat.mul_succ] using play
  ·intro a ha b hb cmp
   obtain ⟨y,hy,member⟩:=List.mem_flatMap.mp hb
   exact bad y hy (reflects _ _ _ ha _ member cmp)
end CC4
end
section

namespace PC -- PairCode
open NB NC2 CM PT PC1 NC1 ST1
def ar (J:Nat):=J+3
end PC
end

namespace BS2 -- BinarySpine
open ST1 NWQO
abbrev TP:=Pt 1
abbrev Next:=(p:TP)→Option (Br p)
def Side (n:Next) (p:TP):={i:Br p // n p≠some i}
def Fr (n:Next) (s t:TP):=
 ∃g:Side n s→Side n t,(∀i j,g i=g j→ i=j)∧
  ∀i,Below (pt1 s i.val) (pt1 t (g i).val)
private noncomputable def room (p:TP):=p.tree.n-depth p.tree p.root
private lemma short (p:TP) (i:Br p):room (pt1 p i)<room p:=by
 have lt:=depS i.property.1 i.property.2.1
 have ub:=depthBound i.val
 dsimp [pt1,room];omega
noncomputable def spine (n:Next) (p:TP):List TP:=
 p::match n p with
  | none=>[]
  | some i=>spine n (pt1 p i)
termination_by room p
decreasing_by exact short ..
noncomputable def rest (n:Next) (p:TP):=
 match n p with | none=>[] | some i=>spine n (pt1 p i)
lemma unSp (n:Next) (p:TP):spine n p=p::rest n p:=by
 rw [spine];rfl
private lemma align (n:Next) (s t:TP) (hit:Fr n s t)
  (continuation:∀i:Br s,n s=some i→
   ∃j:Br t,n t=some j∧Below (pt1 s i) (pt1 t j)):Below s t:=by
 classical
 obtain ⟨f,inject,side⟩:=hit
 let g (i:Br s):=if h:n s=some i then (continuation i h).choose else (f ⟨i,h⟩).val
 have on (i:Br s) (h:n s=some i):n t=some (g i):=by
  dsimp [g];rw [dif_pos h];exact (continuation i h).choose_spec.1
 have off (i:Br s) (h:n s≠some i):n t≠some (g i):=by
  dsimp [g];rw [dif_neg h];exact (f ⟨i,h⟩).property
 apply glue (Subsingleton.elim _ _) g
 ·intro i j eq
  by_cases a:n s=some i<;>by_cases b:n s=some j
  ·exact Option.some.inj (a.symm.trans b)
  ·exact ((off j b) ((on i a).trans (congrArg some eq))).elim
  ·exact ((off i a) ((on j b).trans (congrArg some eq.symm))).elim
  ·simp only [g,dif_neg a,dif_neg b] at eq
   exact congrArg Subtype.val (inject _ _ (Subtype.ext eq))
 ·intro i;by_cases h:n s=some i
  ·dsimp [g];rw [dif_pos h];exact (continuation i h).choose_spec.2
  ·dsimp [g];rw [dif_neg h];exact side ⟨i,h⟩
private lemma invert {R:α→α→Prop} {x y:α} {xs ys:List α}:
  Sub R (x::xs) (y::ys)→Sub R (x::xs) ys∨R x y∧Sub R xs ys:=by
 intro h;cases h with
 | skip sub=>exact Or.inl sub
 | take h sub=>exact Or.inr ⟨h,sub⟩
lemma recover (n:Next) (s t:TP)
  (e:Sub (Fr n) (spine n s) (spine n t)):Below s t:=by
 rw [unSp n s,unSp n t] at e
 rcases invert e with skip|⟨hit,sub⟩
 ·cases ht:n t with
  | none=>simp [rest,ht] at skip;cases skip
  | some j=>
   apply (matchDive ..).mpr;right;refine ⟨j,recover n s (pt1 t j) ?_⟩
   rw [←unSp n s] at skip
   simpa only [rest,ht] using skip
 ·apply align n s t hit
  intro i hi
  cases ht:n t with
  | none=>
   simp only [rest,hi,ht,unSp n (pt1 s i)] at sub;cases sub
  | some j=>
   refine ⟨j,rfl,recover n (pt1 s i) (pt1 t j) ?_⟩
   simpa only [rest,hi,ht] using sub
termination_by room t
decreasing_by all_goals exact short ..
end BS2
section

namespace BC1 -- BinaryClassification
open ST1 NC1 CC4 BS2
def IsB (p:TP):=∀(x:V p.tree),Anc p.tree p.root x→
 (brs (⟨p.tree,x⟩:TP)).length≤2
lemma atRoot (p:TP) (bin:IsB p):(brs p).length≤2:=
 bin p.root (refl _)
lemma binaryChild {p:TP} (bin:IsB p) (i:Br p):IsB (pt1 p i):=
 fun x h=>bin x (trans i.property.1 h)
lemma indexInj (p:Pt q) {i j:Br p} (eq:(index p i).val=(index p j).val):i=j:=
 (getI p i).symm.trans ((congrArg (brs p).get (Fin.ext eq)).trans (getI p j))
lemma universalUnique {p t:TP} (bin:IsB p) (no:¬Below p t)
  {j k:Br t} (hj:Uni p t j) (hk:Uni p t k):j=k:=by
 classical
 apply Classical.byContradiction;intro ne
 let g (i:Br p):=if (index p i).val=0 then j else k
 apply noUA no (Subsingleton.elim _ _) g (by
  intro i;dsimp [g];split<;>assumption)
 intro i l eq
 apply indexInj p
 have bound:=atRoot p bin
 have ib:=(index p i).isLt;have lb:=(index p l).isLt
 by_cases iz:(index p i).val=0<;>by_cases lz:(index p l).val=0
 ·omega
 ·exact (ne (by simpa [g,iz,lz] using eq)).elim
 ·exact (ne (by simpa [g,iz,lz] using eq.symm)).elim
 ·omega
noncomputable def next (p:TP):Next:=fun t=>by
 classical exact if h:∃j,Uni p t j then some h.choose else none
lemma offSpine {p t:TP} (bin:IsB p) (no:¬Below p t)
  (i:Br t) (side:next p t≠some i):∃r:Br p,¬Below (pt1 p r) (pt1 t i):=by
 classical
 rcases classifiedOrUniversal p t i with u|mis
 ·have yes:∃j,Uni p t j:=⟨i,u⟩
  have:yes.choose=i:=universalUnique bin no yes.choose_spec u
  exact False.elim (side (by simp [next,yes,this]))
 ·exact mis
lemma avoidChild {p t:TP} (no:¬Below p t) (i:Br t):¬Below p (pt1 t i):=
 fun e=>no ((matchDive ..).mpr (Or.inr ⟨i,e⟩))
lemma spiA (n:Next) (p t:TP) (no:¬Below p t):
  ∀s∈spine n t,¬Below p s:=by
 intro s h;rw [unSp] at h
 rcases List.mem_cons.mp h with rfl|mem
 ·exact no
 ·cases ht:n t with
  | none=>simp [rest,ht] at mem
  | some j=>exact spiA n p (pt1 t j) (avoidChild no j) s (by simpa [rest,ht] using mem)
termination_by mass t
decreasing_by exact sma ..
noncomputable def sides (p t:TP):List (Br t):=by
 classical exact (brs t).filter (fun i=>decide (next p t≠some i))
lemma memSides {p t:TP} (i:Br t):i∈sides p t↔next p t≠some i:=by
 classical simp [sides,inBr]
lemma sidesNodup (p t:TP):(sides p t).Nodup:=by
 classical exact (brND t).filter _
lemma subPos {R:α→α→Prop} {xs ys:List α} (sub:NWQO.Sub R xs ys):
  ∃f:Fin xs.length→Fin ys.length,(∀i j,f i=f j→ i=j)∧∀i,R (xs.get i) (ys.get (f i)):=by
 induction sub with
 | nil=>exact ⟨Fin.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
 | @skip xs ys y h ih=>
  obtain ⟨f,inj,good⟩:=ih
  exact ⟨fun i=>(f i).succ,fun i j e=>inj i j (Fin.succ_inj.mp e),good⟩
 | @take x y xs ys xy h ih=>
  obtain ⟨f,inj,good⟩:=ih
  let g:Fin (xs.length+1)→Fin (ys.length+1):=Fin.cases 0 (fun i=>(f i).succ)
  refine ⟨g,?_,?_⟩
  ·intro i j;refine Fin.cases ?_ (fun i=>?_) i<;>refine Fin.cases ?_ (fun j=>?_) j
   ·exact fun _=>rfl
   ·exact fun eq=>False.elim (Fin.succ_ne_zero _ eq.symm)
   ·exact fun eq=>False.elim (Fin.succ_ne_zero _ eq)
   ·exact fun eq=>congrArg Fin.succ (inj _ _ (Fin.succ_inj.mp eq))
  ·intro i;refine Fin.cases xy (fun j=>good j) i
lemma pullSub {α β:Type} {R:β→β→Prop} (f:α→β) {xs ys:List α}
  (h:NWQO.Sub R (xs.map f) (ys.map f)):
  NWQO.Sub (fun x y=>R (f x) (f y)) xs ys:=by
 induction ys generalizing xs with
 | nil=>
  cases xs with
  | nil=>exact .nil
  | cons x xs=>cases h
 | cons y ys ih=>
  cases xs with
  | nil=>exact NWQO.nilSub _
  | cons x xs=>
   cases h with
   | skip s=>exact .skip (ih s)
   | take hit s=>exact .take hit (ih s)
lemma strengthen {α:Type} {R S:α→α→Prop} {xs ys:List α} (sub:NWQO.Sub R xs ys)
  (change:∀x∈xs,∀y∈ys,R x y→S x y):NWQO.Sub S xs ys:=by
 induction sub with
 | nil=>exact .nil
 | @skip xs ys y h ih=>exact .skip (ih (fun x hx z hz=>change x hx z (List.mem_cons_of_mem y hz)))
 | @take x y xs ys xy h ih=>
  exact .take (change x (by simp) y (by simp) xy) (ih (fun a ha b hb=>change a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem y hb)))
end BC1
end

namespace PA -- PairAssignments
open NB NC2 CM PT PC1 PC NC1 ST1
abbrev Mem (xs:List α):={v // v∈xs}
noncomputable def pos (xs:List α) (v:Mem xs):=(List.get_of_mem v.property).choose
lemma val (xs:List α) (v:Mem xs):xs.get (pos xs v)=v.val:=(List.get_of_mem v.property).choose_spec
lemma posInj (xs:List α) {a b:Mem xs} (h:pos xs a=pos xs b):a=b:=
 Subtype.ext ((val _ a).symm.trans ((congrArg xs.get h).trans (val _ b)))
structure Assign (xs:List α) (ys:List β) (R:α→β→Prop) where
 f:Mem xs→Mem ys
 inj:∀i j,f i=f j→ i=j
 compare:∀i,R i.val (f i).val
lemma mapSub {R:γ→γ→Prop} {f:α→γ} {g:β→γ}
  {xs:List α} {ys:List β} (nd:ys.Nodup) (s:NWQO.Sub R (xs.map f) (ys.map g)):
  Nonempty (Assign xs ys (fun i j=>R (f i) (g j))):=by
 obtain ⟨sel,inj,rel⟩:=BC1.subPos s
 let i0 (a:Mem xs):Fin (xs.map f).length:=⟨(pos xs a).val,by simp [Fin.isLt]⟩
 let target (a:Mem xs):Fin ys.length:=⟨(sel (i0 a)).val,by simpa using (sel (i0 a)).isLt⟩
 let out (a:Mem xs):Mem ys:=⟨ys.get (target a),ys.get_mem _⟩
 refine ⟨⟨out,?_,?_⟩⟩
 ·intro a b eq
  have idx:=getInj nd (congrArg Subtype.val eq)
  have sEq:sel (i0 a)=sel (i0 b):=Fin.ext (congrArg (fun k:Fin ys.length=>k.val) idx)
  exact posInj xs (Fin.ext (congrArg (fun k:Fin (xs.map f).length=>k.val) (inj _ _ sEq)))
 ·intro a
  have h:=rel (i0 a)
  change R (f a.val) (g (ys.get (target a)))
  rw [←val xs a]
  simpa only [i0,target,List.get_eq_getElem,List.getElem_map] using h
lemma findHead {R:α→α→Prop} {h:α} {xs ys:List α} (s:NWQO.Sub R (h::xs) ys):
  ∃y∈ys,R h y:=by
 obtain ⟨f,_,ok⟩:=BC1.subPos s
 let zero:Fin (h::xs).length:=⟨0,by simp⟩
 exact ⟨ys.get (f zero),ys.get_mem _,ok zero⟩
lemma header {R:α→α→Prop} {h k:α} {xs ys:List α}
  (s:NWQO.Sub R (h::xs) (k::ys)) (only:∀v∈ys,¬R h v):R h k∧NWQO.Sub R xs ys:=by
 cases s with
 | take hit rest=>exact ⟨hit,rest⟩
 | skip rest=>
  obtain ⟨v,hv,e⟩:=findHead rest;exact (only v hv e).elim
lemma padAssign {J:Nat} {xs:List α} {ys:List β} (fit:xs.length≤J) (nd:ys.Nodup)
  (F:α→MT) (G:β→MT) (bar:MT)
  (miss:∀x∈xs,¬Ent (F x) bar)
  (map:Fin J→Fin J) (inject:∀i j,map i=map j→ i=j)
  (cmp:∀i,Ent (if h:i.val<xs.length then F (xs.get ⟨i.val,h⟩) else bar)
   (if h:(map i).val<ys.length then G (ys.get ⟨(map i).val,h⟩) else bar)):
  Nonempty (Assign xs ys (fun x y=>Ent (F x) (G y))):=by
 let ix (x:Mem xs):Fin J:=⟨(pos xs x).val,Nat.lt_of_lt_of_le (pos xs x).isLt fit⟩
 have good (x:Mem xs):=cmp (ix x)
 have lhs (x:Mem xs):(ix x).val<xs.length:=(pos xs x).isLt
 have mapsTo (x:Mem xs):Ent (F x.val)
   (if h:(map (ix x)).val<ys.length then G (ys.get ⟨(map (ix x)).val,h⟩) else bar):=by
  have h:=good x;rw [dif_pos (lhs x)] at h
  rw [←val xs x];exact h
 have inside (x:Mem xs):(map (ix x)).val<ys.length:=by
  apply Classical.byContradiction;intro no
  have h:=mapsTo x;rw [dif_neg no] at h;exact miss x x.property h
 let iy (x:Mem xs):Fin ys.length:=⟨(map (ix x)).val,inside x⟩
 let out (x:Mem xs):Mem ys:=⟨ys.get (iy x),ys.get_mem _⟩
 refine ⟨⟨out,?_,?_⟩⟩
 ·intro x y h
  have posEq:=getInj nd (congrArg Subtype.val h)
  have mapEq:map (ix x)=map (ix y):=Fin.ext (congrArg (fun k:Fin ys.length=>k.val) posEq)
  exact posInj xs (Fin.ext (congrArg (fun k:Fin J=>k.val) (inject _ _ mapEq)))
 ·intro x;have h:=mapsTo x;rw [dif_pos (inside x)] at h;exact h
end PA
section
end
section

namespace BT -- BinaryTags
open NB NC2 CM MR1
open PT (arm armS armC armRef armAvoid typR)
def tag (h K i:Nat):=pair (arm 2 h i) (arm 2 h (2*K-i))
def item (h K i:Nat) (s:MT):=pair (tag h K i) s
lemma tagSize {K i:Nat} (hi:i<K) (h:Nat):
  (tag h K i).nodes.length=1+2*(mrk 2 h).nodes.length+2*K:=by
 rw [tag,sizePair,armS,armS];omega
lemma itemSize {K i:Nat} (hi:i<K) (h:Nat) (s:MT):
  (item h K i s).nodes.length=2+2*(mrk 2 h).nodes.length+2*K+s.nodes.length:=by
 rw [item,sizePair,tagSize hi];omega
lemma tagContains (h K i:Nat):Ent (mrk 2 (h+1)) (tag h K i):=
 (binaryRule ..).mpr (Or.inl ⟨armC ..,armC ..⟩)
lemma tagAvoid (h K i:Nat):¬Ent (mrk 2 (h+2)) (tag h K i):=by
 intro e
 have ab:=armAvoid (by decide:2≤2) h i
 have bb:=armAvoid (by decide:2≤2) h (2*K-i)
 have later {T:MT} (p:¬Ent (mrk 2 (h+1)) T):=
  avoU (by decide:0<2) (by omega:h+1≤h+2) p
 rcases (binaryRule ..).mp e with ⟨a,_⟩|a|b
 ·exact ab a
 ·exact later ab a
 ·exact later bb b
lemma tagReflect {h K i j:Nat} (hi:i<K) (hj:j<K) (e:Ent (tag h K i) (tag h K j)):i=j:=by
 rcases (pairLaw ..).mp e with ⟨a,b⟩|⟨a,b⟩|dive|dive
 ·exact typR hi hj (Or.inl ⟨armRef a,armRef b⟩)
 ·exact typR hi hj (Or.inr ⟨armRef a,armRef b⟩)
 ·have cap:=eSz dive
  change (tag h K i).nodes.length≤(arm 2 h j).nodes.length at cap
  rw [tagSize hi,armS] at cap;omega
 ·have cap:=eSz dive
  change (tag h K i).nodes.length≤(arm 2 h (2*K-j)).nodes.length at cap
  rw [tagSize hi,armS] at cap;omega
lemma itemContains (h K i:Nat) (s:MT):Ent (mrk 2 (h+1)) (item h K i s):=
 entC _ (paiK (tag h K i) s) 0 (tagContains ..)
lemma iteA {h K i:Nat} {s:MT} (small:¬Ent (mrk 2 h) s):
  ¬Ent (mrk 2 (h+2)) (item h K i s):=by
 have p1:=avoU (by decide:0<2) (by omega:h≤h+1) small
 have p2:=avoU (by decide:0<2) (by omega:h≤h+2) small
 intro e
 rcases (binaryRule ..).mp e with ⟨_,a⟩|a|a
 ·exact p1 a
 ·exact tagAvoid h K i a
 ·exact p2 a
lemma iteR {h K i j:Nat} {s t:MT} (hi:i<K) (hj:j<K)
  (small:¬Ent (mrk 2 h) t) (e:Ent (item h K i s) (item h K j t)):
  i=j∧Ent s t:=by
 have no:=avoU (by decide:0<2) (by omega:h≤h+1) small
 rcases (pairLaw ..).mp e with ⟨tg,p⟩|⟨bad,_⟩|dive|dive
 ·exact ⟨tagReflect hi hj tg,p⟩
 ·exact False.elim (no (compose (tagContains ..) bad))
 ·have cap:=eSz dive
  change (item h K i s).nodes.length≤(tag h K j).nodes.length at cap
  rw [itemSize hi,tagSize hj] at cap;omega
 ·exact False.elim (no (compose (itemContains ..) dive))
def label (h:Nat) (xs:List MT):=lisC (mrk 2 (h+2)) xs
def outer (h:Nat) (xs:List MT):=lisC (mrk 2 (h+3)) xs
lemma labelAvoid {h:Nat} {xs:List MT} (safe:∀x∈xs,¬Ent (mrk 2 (h+2)) x):
  ¬Ent (mrk 2 (h+3)) (label h xs):=(binL1 (h+2) xs safe).2
lemma outerAvoid {h:Nat} {xs:List MT} (safe:∀x∈xs,¬Ent (mrk 2 (h+3)) x):
  ¬Ent (mrk 2 (h+4)) (outer h xs):=(binL1 (h+3) xs safe).2
end BT
end

namespace BB -- BinaryBudget
open ST1 NC1 NB NC2 CM BS2 BC1
noncomputable def level (p:TP):=6*mass p-5
def bar (H:Nat):=2*2^(6*H+1)
def edge (H:Nat):=8+2*bar H
def unit (H:Nat):=1+2*bar H+edge H
lemma childLevel (p:TP) (i:Br p):level (pt1 p i)+4≤level p:=by
 have:=sma p i;have:=NC1.positive (pt1 p i);unfold level;omega
lemma bouM {H k:Nat} {p:TP} (limit:mass p≤H) (le:k≤level p+4):
  (mrk 2 k).nodes.length≤bar H:=by
 have pos:=NC1.positive p
 have kh:k≤6*H+1:=by unfold level at le;omega
 have v:=MR1.sizeUpper (by decide:2≤2) k
 have pow:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide:0<2) kh)
 unfold bar;omega
lemma unitBound (H:Nat) (large:64≤H):unit H≤(H+2)^(8*H):=by
 have height:6*H+5≤8*H:=by omega
 calc unit H ≤ 2^(6*H+1+4):=by
        unfold unit edge bar;rw [Nat.pow_add 2 (6*H+1) 4,show 2^4=16 from rfl]
        have big:2≤2^(6*H+1):=Nat.pow_le_pow_right (by decide:0<2) (by omega:1≤6*H+1)
        omega
  _ ≤ 2^(8*H):=Nat.pow_le_pow_right (by decide) height
  _ ≤ (H+2)^(8*H):=Nat.pow_le_pow_left (by omega) _
private lemma countFilter (l:List α) (j:α) (w:α→Nat) [DecidableEq α]
  (nd:l.Nodup) (h:j∈l):
  ((l.filter (fun i=>decide (i≠j))).map w).sum+w j=(l.map w).sum:=by
 induction l with
 | nil=>contradiction
 | cons x xs ih=>
  obtain ⟨nx,uniq⟩:=List.nodup_cons.mp nd
  by_cases eq:x=j
  ·subst x
   have keep:xs.filter (fun i=>decide (i≠j))=xs:=List.filter_eq_self.mpr
    (fun i hi=>decide_eq_true (fun e=>nx (e▸hi)))
   simp only [List.filter_cons,ne_self_iff_false,decide_false,Bool.false_eq_true,if_false,keep,List.map_cons,List.sum_cons,Nat.add_comm]
  ·have mem:=(List.mem_cons.mp h).resolve_left (Ne.symm eq)
   have bound:=ih uniq mem
   simp only [List.filter_cons,decide_eq_true eq,if_true,List.map_cons,List.sum_cons];omega
lemma sideSplit {p t:TP} (n:=next p t) (eq:n=next p t:=by rfl):
  mass t=1+((sides p t).map (fun i=>mass (pt1 t i))).sum+
   n.elim 0 (fun i=>mass (pt1 t i)):=by
 classical
 rw [eq]
 cases ht:next p t with
 | none=>
  have e:sides p t=brs t:=by
   unfold sides;apply List.filter_eq_self.mpr;intro i hi;simp [ht]
  simpa only [e,Option.elim_none,Nat.add_zero] using split t
 | some j=>
  have h:=countFilter (brs t) j (fun i=>mass (pt1 t i)) (brND t) (inBr t j)
  have eqf:sides p t=(brs t).filter (fun i=>decide (i≠j)):=by
   unfold sides;apply List.filter_congr;intro i _
   simp [ht,ne_comm]
  rw [eqf]
  simp only [Option.elim_some]
  dsimp at h;dsimp
  have sp:=split t;omega
lemma listCharge {xs:List α} (barrier:MT) (f:α→MT) (w:α→Nat) (Q:Nat)
  (paid:∀a∈xs,1+(f a).nodes.length≤Q*w a):
  (lisC barrier (xs.map f)).nodes.length≤barrier.nodes.length+Q*(xs.map w).sum:=by
 induction xs with
 | nil=>simp [lisC]
 | cons a as ih=>
  have first:=paid a (by simp)
  have rem:=ih (fun b hb=>paid b (List.mem_cons_of_mem _ hb))
  rw [List.map_cons,lisC,sizePair,List.map_cons,List.sum_cons,Nat.mul_add]
  omega
def BC3 (s:MT):=¬Ent (mrk 3 1) s
lemma binG {n:Nat} (sm:n≤2) (kids:Fin n→MT)
  (good:∀i,BC3 (kids i)):BC3 (gft 0 kids):=by
 intro e;obtain ⟨i,h⟩:=fDive _ _ _ _ (by omega:n<3) e
 exact good i h
lemma binL:BC3 leaf:=binG (by decide:0≤2) _ (fun i=>i.elim0)
lemma binM (h:Nat):BC3 (mrk 2 h):=by
 induction h with
 | zero=>exact binL
 | succ h ih=>exact binG (by decide:2≤2) _ (fun _=>ih)
lemma binS (n:Nat) {s:MT} (b:BC3 s):BC3 (MR1.stem n s):=by
 induction n with
 | zero=>exact b
 | succ n ih=>exact binG (by decide:1≤2) _ (fun _=>ih)
lemma binaryPair {s t:MT} (a:BC3 s) (b:BC3 t):BC3 (pair s t):=by
 apply binG (by decide:2≤2)
 intro i;unfold paiK;split<;>assumption
lemma binaryItem (h K i:Nat) {s:MT} (b:BC3 s):BC3 (BT.item h K i s):=
 binaryPair (binaryPair (binS _ (binM _)) (binS _ (binM _))) b
lemma binL1 {bar:MT} (b:BC3 bar) (xs:List MT) (good:∀x∈xs,BC3 x):
  BC3 (lisC bar xs):=by
 induction xs with
 | nil=>exact b
 | cons x xs ih=>exact binaryPair (good x (by simp)) (ih (fun y hy=>good y (List.mem_cons_of_mem _ hy)))
end BB
section

namespace BC2 -- BinaryCompiler
open ST1 NC1 NB NC2 CM
open BS2 BC1 BB
structure Compilation (H:Nat) (p:TP) where
 code:TP→MT
 brn:∀t,∃x y,code t=pair x y
 binary:∀t,¬Below p t→BC3 (code t)
 rank:∀t,¬Below p t→¬Ent (mrk 2 (level p+4)) (code t)
 reflects:∀s t,¬Below p s→¬Below p t→Ent (code s) (code t)→Below s t
 size:∀t,¬Below p t→(code t).nodes.length+edge H≤unit H*mass t
abbrev Chi (H:Nat) (p:TP):=(i:Br p)→ Compilation H (pt1 p i)
def Missing (p t:TP) (i:Br t):=∃r:Br p,¬Below (pt1 p r) (pt1 t i)
noncomputable def token {p:TP} (rec:Chi H p) (t:TP) (i:Br t):MT:=by
 classical exact if h:Missing p t i then BT.item (level p) 2 (index p h.choose).val ((rec h.choose).code (pt1 t i))
  else leaf
noncomputable def fraC {p:TP} (rec:Chi H p) (t:TP):MT:=
 BT.label (level p) ((sides p t).map (token rec t))
noncomputable def ass {p:TP} (rec:Chi H p) (t:TP):MT:=
 BT.outer (level p) ((spine (next p) t).map (fraC rec))
private lemma tokenRank {p t:TP} (rec:Chi H p) {i:Br t} (h:Missing p t i):
  ¬Ent (mrk 2 (level p+2)) (token rec t i):=by
 classical
 simp only [token,dif_pos h]
 exact BT.iteA (MR1.avoU (by decide:0<2) (childLevel p h.choose)
  ((rec h.choose).rank _ h.choose_spec))
private lemma tokenBinary {p t:TP} (rec:Chi H p) {i:Br t} (h:Missing p t i):
  BC3 (token rec t i):=by
 classical simp only [token,dif_pos h];exact binaryItem _ _ _ ((rec h.choose).binary _ h.choose_spec)
private lemma tagLt {p:TP} (b:IsB p) (r:Br p):(index p r).val<2:=
 Nat.lt_of_lt_of_le (index p r).isLt (BC1.atRoot p b)
private lemma tokenReflect {p s t:TP} (rec:Chi H p) (bin:IsB p)
  {i:Br s} {j:Br t} (a:Missing p s i) (b:Missing p t j)
  (emb:Ent (token rec s i) (token rec t j)):Below (pt1 s i) (pt1 t j):=by
 classical
 simp only [token,dif_pos a,dif_pos b] at emb
 have safe:=MR1.avoU (by decide:0<2) (childLevel p b.choose) ((rec b.choose).rank _ b.choose_spec)
 obtain ⟨label,cmp⟩:=BT.iteR (tagLt bin _) (tagLt bin _) safe emb
 have eq:=indexInj p label
 exact (rec a.choose).reflects _ _ a.choose_spec (by rw [eq];exact b.choose_spec) (by
  rw [eq];rw [eq] at cmp;exact cmp)
private lemma mappedPositions {α β γ:Type} {R:γ→γ→Prop} (f:α→γ) (g:β→γ)
  (xs:List α) (ys:List β) (sub:NWQO.Sub R (xs.map f) (ys.map g)):
  ∃v:Fin xs.length→Fin ys.length,(∀i j,v i=v j→ i=j)∧
   ∀i,R (f (xs.get i)) (g (ys.get (v i))):=by
 obtain ⟨u,inj,rel⟩:=subPos sub
 let source (i:Fin xs.length):Fin (xs.map f).length:=⟨i.val,by simp [i.isLt]⟩
 let v (i:Fin xs.length):Fin ys.length:=⟨(u (source i)).val,by simpa using (u (source i)).isLt⟩
 refine ⟨v,?_,?_⟩
 ·intro i j eq
  have eqv:(v i).val=(v j).val:=congrArg Fin.val eq
  have same:u (source i)=u (source j):=Fin.ext eqv
  exact Fin.ext (congrArg (fun z:Fin (xs.map f).length=>z.val) (inj _ _ same))
 intro i
 simpa only [List.get_eq_getElem,List.getElem_map] using rel (source i)
private lemma misS {p t:TP} (b:IsB p) (avoid:¬Below p t) (i:Br t)
  (mem:i∈sides p t):Missing p t i:=offSpine b avoid i ((memSides i).mp mem)
private lemma frameReflect {p s t:TP} (rec:Chi H p) (b:IsB p)
  (a:¬Below p s) (c:¬Below p t) (e:Ent (fraC rec s) (fraC rec t)):
  Fr (next p) s t:=by
 have sub:=listReflect (mrk 2 (level p+2)) _ _ (by
  intro y hy;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hy
  exact tokenRank rec (misS b c i hi)) e
 let xs:=sides p s
 let ys:=sides p t
 obtain ⟨g,inj,comp⟩:=mappedPositions (token rec s) (token rec t) xs ys sub
 have seek (i:Side (next p) s):=List.get_of_mem ((memSides i.val).mpr i.property)
 let ix (i:Side (next p) s):Fin xs.length:=(seek i).choose
 have src (i):xs.get (ix i)=i.val:=(seek i).choose_spec
 let dst (i:Side (next p) s):Side (next p) t:=
  ⟨ys.get (g (ix i)),(memSides _).mp (ys.get_mem _)⟩
 refine ⟨dst,?_,?_⟩
 ·intro i j eq
  have same:g (ix i)=g (ix j):=getInj (sidesNodup p t) (congrArg Subtype.val eq)
  exact Subtype.ext ((src i).symm.trans ((congrArg xs.get (inj _ _ same)).trans (src j)))
 ·intro i
  have cmp:=comp (ix i);rw [src] at cmp
  exact tokenReflect rec b (offSpine b a _ i.property) (offSpine b c _ (dst i).property) cmp
private lemma frameRank {p t:TP} (rec:Chi H p) (b:IsB p) (no:¬Below p t):
  ¬Ent (mrk 2 (level p+3)) (fraC rec t):=by
 apply BT.labelAvoid;intro x hx
 obtain ⟨i,mem,rfl⟩:=List.mem_map.mp hx
 exact tokenRank rec (misS b no i mem)
private lemma reflection {p s t:TP} (rec:Chi H p) (b:IsB p)
  (a:¬Below p s) (c:¬Below p t) (emb:Ent (ass rec s) (ass rec t)):Below s t:=by
 apply recover (next p)
 have matching:=listReflect (mrk 2 (level p+3)) _ _ (by
  intro z hz;obtain ⟨x,mem,rfl⟩:=List.mem_map.mp hz
  exact frameRank rec b (spiA _ _ _ c x mem)) emb
 exact strengthen (pullSub _ matching) (fun x hx y hy e=>
  frameReflect rec b (spiA _ _ _ a _ hx) (spiA _ _ _ c _ hy) e)
private lemma rank {p t:TP} (rec:Chi H p) (b:IsB p) (no:¬Below p t):
  ¬Ent (mrk 2 (level p+4)) (ass rec t):=by
 apply BT.outerAvoid;intro x hx
 obtain ⟨y,mem,rfl⟩:=List.mem_map.mp hx
 exact frameRank rec b (spiA _ _ _ no y mem)
private lemma binary {p t:TP} (rec:Chi H p) (b:IsB p) (no:¬Below p t):
  BC3 (ass rec t):=by
 apply BB.binL1 (binM _);intro x hx
 obtain ⟨z,mem,rfl⟩:=List.mem_map.mp hx
 apply BB.binL1 (binM _);intro y hy
 obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hy
 exact tokenBinary rec (misS b (spiA _ _ _ no z mem) i hi)
private lemma tokenCost {p t:TP} (rec:Chi H p) (b:IsB p)
  (limit:mass p≤H) {i:Br t} (h:Missing p t i):
  1+(token rec t i).nodes.length≤unit H*mass (pt1 t i):=by
 classical simp only [token,dif_pos h]
 rw [BT.itemSize (tagLt b _)]
 have budget:=(rec h.choose).size _ h.choose_spec
 have mark:=bouM limit (by omega:level p≤level p+4)
 unfold edge at budget;omega
private lemma frameCost {p t:TP} (rec:Chi H p) (b:IsB p)
  (limit:mass p≤H) (no:¬Below p t):(fraC rec t).nodes.length≤
   bar H+unit H*((sides p t).map (fun i=>mass (pt1 t i))).sum:=by
 have localBudget:=listCharge (xs:=sides p t) (mrk 2 (level p+2)) (token rec t)
  (fun i=>mass (pt1 t i)) (unit H) (fun i m=>tokenCost rec b limit (misS b no i m))
 exact Nat.le_trans localBudget (Nat.add_le_add_right (bouM limit (by omega)) _)
private lemma estimate {p:TP} (rec:Chi H p) (b:IsB p)
  (limit:mass p≤H) (t:TP) (no:¬Below p t):
  (ass rec t).nodes.length+edge H≤unit H*mass t:=by
 have fc:=frameCost rec b limit no
 have sizes:=sideSplit (p:=p) (t:=t)
 have out:=bouM limit (by omega:level p+3≤level p+4)
 change (lisC _ ((spine _ t).map _)).nodes.length+_≤_
 rw [unSp,List.map_cons,lisC,sizePair]
 cases ht:next p t with
 | none=>
  simp only [rest,ht,List.map_nil,lisC]
  simp only [ht,Option.elim_none,Nat.add_zero] at sizes
  rw [sizes,Nat.mul_add,Nat.mul_one]
  have enough:1+bar H+bar H+edge H≤unit H:=by unfold unit;omega
  omega
 | some j=>
  simp only [rest,ht]
  change 1+(fraC rec t).nodes.length+(ass rec (pt1 t j)).nodes.length+edge H≤_
  have child:=estimate rec b limit (pt1 t j) (avoidChild no j)
  simp only [ht,Option.elim_some] at sizes
  rw [sizes,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have enough:1+bar H≤unit H:=by unfold unit;omega
  omega
termination_by mass t
decreasing_by exact sma ..
private noncomputable def assemble {p:TP} (rec:Chi H p) (b:IsB p)
  (limit:mass p≤H):Compilation H p where
 code:=ass rec
 brn t:=by
  unfold ass BT.outer;rw [unSp,List.map_cons,lisC];exact ⟨_,_,rfl⟩
 binary _:=binary rec b
 rank _:=rank rec b
 reflects _ _:=reflection rec b
 size t:=estimate rec b limit t
noncomputable def compile (H:Nat) (p:TP) (b:IsB p) (limit:mass p≤H):
  Compilation H p:=
 assemble (fun i=>compile H (pt1 p i) (binaryChild b i) (Nat.le_trans (Nat.le_of_lt (sma p i)) limit)) b limit
termination_by mass p
decreasing_by exact sma ..
end BC2
end

namespace BN -- BinaryNative
open ST1 TR1 NC1
open NB (real adr adrI addM)
open CM (mrk pair)
open BS2 (TP)
open BC1 (IsB)
noncomputable def star:RT 1:=real (mrk 3 1)
local instance:NeZero star.n:=⟨by decide +kernel⟩
noncomputable abbrev top (t:RT q):Pt q:=⟨t,NA.root t⟩
lemma whole {s t:RT q}:Below (top s) (top t)↔Nonempty (EmbT s t):=by
 constructor
 ·rintro ⟨e⟩
  exact ⟨⟨e.f,fun {_ _} h=>e.inj (NA.above ..) (NA.above ..) h,
   fun _=>e.col1 (NA.above ..),fun _ _=>e.inf (NA.above ..) (NA.above ..)⟩⟩
 ·rintro ⟨e⟩
  exact ⟨⟨e.f,fun _=>NA.above ..,fun _ _ h=>e.inj h,
   fun _=>e.label _,fun _ _=>e.infimum _ _⟩⟩
private lemma ind1 (i:V star):i=0∨i=1∨i=2∨i=3:=by
 have h:i.val<4:=i.isLt
 by_cases a:i.val=0;exact Or.inl (Fin.ext a)
 by_cases b:i.val=1;exact Or.inr (Or.inl (Fin.ext b))
 by_cases c:i.val=2;exact Or.inr (Or.inr (Or.inl (Fin.ext c)))
 exact Or.inr (Or.inr (Or.inr (Fin.ext (by change i.val=3;omega))))
private lemma starMeet (i j:V star):star.meet i j=if i=j then i else (0:Fin 4):=by
 apply adrI (mrk 3 1);erw [show star.meet i j=(real (mrk 3 1)).meet i j from rfl,addM]
 rcases ind1 i with rfl|rfl|rfl|rfl<;>rcases ind1 j with rfl|rfl|rfl|rfl<;>rfl
private lemma starFrom (t:TP) (r:V t.tree) (under:Anc t.tree t.root r)
  (kids:Fin 3→Br (⟨t.tree,r⟩:TP)) (inj:∀i j,kids i=kids j→ i=j):
  Below (top star) t:=by
 let f:V star→V t.tree:=Fin.cases r (fun i=>(kids i).val)
 have anc (i:Fin 3):Anc t.tree r (f i.succ):=(kids i).property.1
 have strict (i:Fin 3):f 0≠f i.succ:=(kids i).property.2.1
 refine ⟨⟨f,?_,?_,fun _=>Subsingleton.elim _ _,?_⟩⟩
 ·intro x _;exact Fin.cases under (fun i=>trans under (anc i)) x
 ·intro x y _ _;refine Fin.cases ?_ (fun i=>?_) x<;>refine Fin.cases ?_ (fun j=>?_) y
  ·exact fun _=>rfl
  ·exact fun e=>((strict _ e).elim)
  ·exact fun e=>((strict _ e.symm).elim)
  ·exact fun e=>congrArg Fin.succ (inj _ _ (Subtype.ext e))
 ·intro x y _ _
  rw [starMeet]
  refine Fin.cases ?_ (fun i=>?_) x<;>refine Fin.cases ?_ (fun j=>?_) y
  ·exact (t.tree.idem _).symm
  ·exact (anc _).symm
  ·erw [if_neg (Fin.succ_ne_zero i),t.tree.comm];exact (anc i).symm
  ·by_cases eq:i=j
   ·subst j;erw [if_pos rfl,t.tree.idem]
   ·erw [if_neg (fun h=>eq (Fin.succ_inj.mp h))]
    exact (splitMeet (kids i).property (kids j).property (refl _) (refl _)
     (fun h=>eq (inj _ _ (Subtype.ext h)))).symm
private lemma starForces (t:TP) (e:MapBelow (top star) t):¬IsB t:=by
 intro bin
 let z:Fin 4:=0
 let at_:TP:=⟨t.tree,e.f z⟩
 have all (x:V star):Anc star (top star).root x:=NA.above star x
 have src (i:Fin 3):Anc star z i.succ:=by
  change star.meet z i.succ=z;erw [starMeet];rfl
 have reach (i:Fin 3):∃b:Br at_,Anc t.tree b.val (e.f i.succ):=by
  have le:=mapsAnc e (all z) (src i)
  have ne:e.f z≠e.f i.succ:=fun eq=>Fin.succ_ne_zero i ((e.inj (all _) (all _) eq).symm)
  obtain ⟨k,child,below⟩:=brEx le ne;exact ⟨⟨k,child⟩,below⟩
 let b (i:Fin 3):=(reach i).choose
 have good (i):Anc t.tree (b i).val (e.f i.succ):=(reach i).choose_spec
 have dis1 (i j:Fin 3) (eq:b i=b j):i=j:=by
  apply Classical.byContradiction;intro diff
  have under:=glb (good i) (show Anc t.tree (b i).val (e.f j.succ) by rw [eq];exact good j)
  have inf:=e.inf (all i.succ) (all j.succ)
  erw [starMeet,if_neg (fun h=>diff (Fin.succ_inj.mp h))] at inf
  rw [←inf] at under
  exact (b i).property.2.1 (anti (b i).property.1 under)
 have count:=finInj (fun i=>index at_ (b i)) (fun i j eq=>dis1 i j (indexInj' eq))
 have cap:(brs at_).length≤2:=bin _ (e.region (all z))
 omega
where indexInj' {q:Nat} {p:Pt q} {i j:Br p} (e:index p i=index p j):i=j:=
 (getI p i).symm.trans ((congrArg (brs p).get e).trans (getI p j))
lemma binI (t:TP):IsB t↔¬Below (top star) t:=by
 constructor
 ·rintro bin ⟨e⟩;exact starForces t e bin
 ·intro none r under
  apply Nat.le_of_not_gt;intro big
  let at_:TP:=⟨t.tree,r⟩
  let ix (i:Fin 3):Fin (brs at_).length:=⟨i.val,by change _ < (brs (⟨t.tree,r⟩:TP)).length;have:=i.isLt;omega⟩
  let kids (i:Fin 3):=(brs at_).get (ix i)
  exact none (starFrom t r under kids (fun i j eq=>Fin.ext
   (congrArg (fun k:Fin (brs at_).length=>k.val) (getInj (brND _) eq))))
end BN
section

namespace PN -- PairNative
open NB NC2 CM PT PC1 PC NC1 ST1
def Degree (d:Nat) (s:MT):=¬Ent (mrk (d+1) 1) s
lemma gftDeg (kids:Fin n→MT) (small:n≤d) (valid:∀i,Degree d (kids i)):
  Degree d (gft 0 kids):=by
 intro e;obtain ⟨i,hit⟩:=fDive _ _ _ _ (show n<d+1 by omega) e;exact valid i hit
lemma leaD (d:Nat):Degree d leaf:=gftDeg _ (Nat.zero_le _) (fun i=>i.elim0)
lemma marD (d h:Nat):Degree d (mrk d h):=by
 induction h with
 | zero=>exact leaD _
 | succ h ih=>exact gftDeg _ (Nat.le_refl d) (fun _=>ih)
lemma stemDegree {d:Nat} (pos:1≤d) (h:Nat) {s:MT} (ok:Degree d s):
  Degree d (MR1.stem h s):=by
 induction h with
 | zero=>exact ok
 | succ h ih=>exact gftDeg _ pos (fun _=>ih)
lemma triDegree {d:Nat} (large:3≤d) {a b c:MT} (aa:Degree d a) (bb:Degree d b)
  (cc:Degree d c):Degree d (tri a b c):=by
 apply gftDeg _ large
 intro i;rcases cases3 i with rfl|rfl|rfl<;>assumption
lemma itemDegree {d:Nat} (large:3≤d) (h K i:Nat) {p:MT} (dp:Degree d p):
  Degree d (item d h K i p):=
 triDegree large dp (stemDegree (by omega) _ (marD d h)) (stemDegree (by omega) _ (marD d h))
lemma listDegree {d:Nat} (large:3≤d) (bar:MT) (b:Degree d bar) (xs:List MT)
  (ok:∀x∈xs,Degree d x):Degree d (items bar xs):=by
 induction xs with
 | nil=>exact b
 | cons x xs ih=>exact triDegree large (ok x (by simp)) (ih (fun v hv=>ok v (List.mem_cons_of_mem _ hv))) b
end PN
end

namespace CR -- ColourReserve
open TR1
open NB NC2 CM
def arm (v:OQ.Cell):=tree (CC1.spine v.1 [v.2])
def arms (d:Nat) (v:OQ.Cell):=
 PC1.fields (arm v) (fun _:Fin d=>leaf)
def fan (d:Nat) (v:OQ.Cell):=gft 0 (arms d v)
def raised (n d:Nat) (v:OQ.Cell):=MR1.stem n (fan d v)
lemma armCost (v:OQ.Cell):(arm v).nodes.length=3+v.1+v.2:=by
 unfold arm;rw [sizeTree,CC1.spW]
 have eq:=CR1.wordCost v.1 [v.2];simp [CR1.cost] at eq;omega
lemma fanCost (d:Nat) (v:OQ.Cell):(fan d v).nodes.length=d+4+v.1+v.2:=by
 rw [fan,MR1.sizG,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
 have h (j:Fin d):((arms d v) j.succ).nodes.length=1:=rfl
 change 1+((arm v).nodes.length+_)=_
 simp only [Function.comp_def,h,List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_one,armCost];omega
lemma armOrder {v w:OQ.Cell} (e:Ent (arm v) (arm w)):OQ.below v w:=by
 have h:=(exactWords ..).mp e;rw [CC1.spW,CC1.spW,←CF.gree] at h
 obtain ⟨a,b,_⟩:=CR1.runR (by simp) h
 exact ⟨a,b⟩
lemma binaryWord (w:List Bool):PN.Degree 2 (tree w):=by
 induction w with
 | nil=>exact PN.leaD 2
 | cons x xs ih=>
  apply PN.gftDeg (NC2.arms x (tree xs)) (by cases x<;>decide)
  intro i;unfold NC2.arms;split
  ·exact ih
  ·exact PN.leaD 2
lemma noHighArm {d:Nat} (large:2≤d) (v:OQ.Cell):
  ¬Ent (mrk (d+1) 1) (arm v):=by
 have star:Ent (mrk 3 1) (mrk (d+1) 1):=by
  apply (ctorLaw ..).mpr
  exact Or.inl ⟨rfl,fun (i:Fin 3)=>⟨i.val,by have:=i.isLt;omega⟩,
   fun i j h=>Fin.ext (congrArg (fun k:Fin (d+1)=>k.val) h),fun _=>ident _⟩
 exact fun e=>binaryWord _ (compose star e)
lemma marIF (d:Nat) (v:OQ.Cell):Ent (mrk (d+1) 1) (fan d v):=by
 apply (ctorLaw ..).mpr
 exact Or.inl ⟨rfl,id,fun _ _ h=>h,fun i=>leafAt _⟩
lemma tiny {d:Nat} (large:2≤d) (v:OQ.Cell) (j:Fin (d+1)):
  ¬Ent (mrk (d+1) 1) (arms d v j):=by
 cases j using Fin.cases with
 | zero=>exact noHighArm large _
 | succ j=>exact PN.leaD d
lemma fanOrder {d:Nat} (large:2≤d) {v w:OQ.Cell}
  (e:Ent (fan d v) (fan d w)):OQ.below v w:=by
 rcases (ctorLaw ..).mp e with ⟨_,f,_,hit⟩|⟨j,dive⟩
 ·have h:=hit (0:Fin (d+1))
  cases k:f 0 using Fin.cases with
  | zero=>rw [k] at h;exact armOrder h
  | succ i=>
   rw [k] at h
   have bound:=eSz h
   change (arm v).nodes.length≤1 at bound
   rw [armCost] at bound;omega
 ·exact (tiny large w j (compose (marIF d v) dive)).elim
lemma separate {d:Nat} (large:2≤d) (v w:OQ.Cell):
  ¬Ent (raised 1 d v) (fan d w):=by
 intro e
 rcases (ctorLaw ..).mp e with ⟨_,f,_,hit⟩|⟨j,dive⟩
 ·exact tiny large w (f 0) (compose (marIF d v) (hit 0))
 ·exact tiny large w j (compose (compose (marIF d v) (MR1.intS 1 (fan d v))) dive)
lemma raisedOrder {d:Nat} (large:2≤d) {v w:OQ.Cell} (n:Nat)
  (e:Ent (raised n d v) (raised n d w)):OQ.below v w:=by
 have sub:=compose (MR1.intS n (fan d v)) e
 suffices peel:∀k,Ent (fan d v) (raised k d w)→Ent (fan d v) (fan d w) from fanOrder large (peel n sub)
 intro k;induction k with
 | zero=>exact id
 | succ k ih=>
  intro h;obtain ⟨_,dive⟩:=fDive _ _ _ _ (by omega:1<d+1) h
  exact ih dive
lemma phase (n d e:Nat) (large:2≤d):∃xs:List (TR1.RT 1),
  TL (n+d+4+e) xs∧(n+d+4+e)+xs.length+3=n+d+4+2^(e+2)∧
  ∀S∈xs,∃v,S=real (raised n d v):=by
 obtain ⟨⟨ys,good,len⟩,_⟩:=OQ.exaC (e+1)
 have shift (t:Nat) (zs:List OQ.Cell) (ok:OQ.Play (t+1) zs):
   TL (n+d+4+t) (zs.map (fun z=>real (raised n d z))):=by
  induction zs generalizing t with
  | nil=>trivial
  | cons v zs ih=>
   have fit:1+v.1+v.2≤t+1:=ok.1
   refine ⟨?_,?_,by simpa only [Nat.add_assoc] using! ih (t+1) ok.2.2⟩
   ·change (MR1.stem n (fan d v)).nodes.length≤_
    rw [MR1.steS,fanCost];omega
   ·intro S hs emb
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hs
    exact ok.2.1 w hw (raisedOrder large n ((NB.exact ..).mpr emb))
 rw [show e+1+1=e+2 by omega] at len
 refine ⟨_,shift e ys good,by rw [List.length_map];omega,?_⟩
 intro S hs;obtain ⟨v,_,rfl⟩:=List.mem_map.mp hs;exact ⟨v,rfl⟩
end CR
section

namespace SS -- SortedSupply
open TR1 CT
def c:Nat:=65536
def block:Nat:=8*c
def scale:Nat:=256*c*c
def sorted (x:Tr):=1≤x.1∧x.1≤x.2.1∧x.2.1≤x.2.2
def cost (x:Tr):=c*(1+degree x)
abbrev Play:=Legal below cost
private lemma row (x y top n t:Nat) (pos:1≤x) (xy:x≤y) (yt:y≤top)
  (fits:∀j<n,cost (x,y,top+j)≤t):∃xs:List Tr,
  Play t xs∧xs.length=n∧∀a∈xs,sorted a∧a.1=x∧a.2.1=y∧a.2.2<top+n:=by
 induction n with
 | zero=>exact ⟨[],trivial,rfl,by simp⟩
 | succ n ih=>
  obtain ⟨xs,h,len,all⟩:=ih (fun j hj=>fits j (by omega))
  refine ⟨(x,y,top+n)::xs,⟨fits n (by omega),?_,relax h (by omega)⟩,by simp [len],?_⟩
  ·intro p hp cmp
   have lt:=(all p hp).2.2.2
   have le:top+n≤p.2.2:=cmp.2.2
   omega
  ·intro p hp;rcases List.mem_cons.mp hp with rfl|m
   ·exact ⟨⟨pos,xy,by dsimp;omega⟩,rfl,rfl,by dsimp;omega⟩
   ·obtain ⟨s,ex,ey,lt⟩:=all p m
    exact ⟨s,ex,ey,by omega⟩
private lemma rows (x low top n width t:Nat) (pos:1≤x) (xl:x≤low)
  (end_:low+n≤top) (fits:∀y,low≤y→ y<low+n→∀j<width,cost (x,y,top+j)≤t):
  ∃xs:List Tr,Play t xs∧xs.length=n*width∧
   ∀p∈xs,sorted p∧p.1=x∧low≤p.2.1∧p.2.1<low+n:=by
 induction n with
 | zero=>exact ⟨[],trivial,by simp,by simp⟩
 | succ n ih=>
  obtain ⟨head,lh,sz,ah⟩:=row x (low+n) top width t pos (by omega) (by omega)
   (fits _ (by omega) (by omega))
  obtain ⟨tail,lt,len,at_⟩:=ih (by omega) (fun y l u=>fits y l (by omega))
  refine ⟨head++tail,DE.join lh (relax lt (by omega)) ?_,?_,?_⟩
  ·intro p hp q hq cmp
   have a:=(ah p hp).2.2.1;have b:=(at_ q hq).2.2.2;have le:=cmp.2.1;omega
  ·rw [List.length_append,sz,len,Nat.succ_mul];omega
  ·intro p hp;rcases List.mem_append.mp hp with a|b
   ·obtain ⟨s,ex,ey,_⟩:=ah p a;exact ⟨s,ex,by omega,by omega⟩
   ·obtain ⟨s,ex,l,u⟩:=at_ p b;exact ⟨s,ex,l,by omega⟩
private lemma fitsRow {w t x n y j:Nat} (big:2^999≤w) (wt:w≤t)
  (small:x≤32) (count:n≤w/scale) (limit:y≤x+block*n)
  (width:j<t/block+1):cost (x,y,x+block*n+j)≤t:=by
 have enough:100000000≤w:=Nat.le_trans (by decide +kernel:100000000≤2^999) big
 dsimp [cost,c,degree,block,scale] at *
 omega
private lemma blocks (x w t n:Nat) (big:2^999≤w) (start:w≤t) (pos:1≤x)
  (small:x≤32) (count:n≤w/scale):
  ∃xs:List Tr,Play t xs∧t*2^n≤t+xs.length∧
   ∀p∈xs,sorted p∧p.1=x∧p.2.1<x+block*n:=by
 induction n generalizing t with
 | zero=>exact ⟨[],trivial,by simp,by simp⟩
 | succ n ih=>
  let low:=x+block*n
  let top:=x+block*(n+1)
  let width:=t/block+1
  obtain ⟨head,legal,len,where_⟩:=rows x low top block width t pos (by dsimp [low];omega)
   (by dsimp [low,top];rw [Nat.mul_succ];omega) (by
    intro y ly uy j tiny
    apply fitsRow big start small count _ tiny
    dsimp [low] at uy;rw [Nat.mul_succ];omega)
  have double:2*t≤t+head.length:=by rw [len];dsimp [width,block,c];omega
  obtain ⟨tail,after,clock,zone⟩:=ih (t+head.length) (by omega) (by omega)
  refine ⟨head++tail,DE.join legal after ?_,?_,?_⟩
  ·intro p hp q hq cmp
   have hl:=(where_ p hp).2.2.1;have hu:=(zone q hq).2.2;have le:=cmp.2.1
   dsimp [low] at hl;omega
  ·have twice:=Nat.mul_le_mul_right (2^n) double
   rw [List.length_append,Nat.pow_succ]
   rw [Nat.mul_comm 2 t,Nat.mul_assoc t 2,Nat.mul_comm 2 (2^n)] at twice
   omega
  ·intro p hp
   rcases List.mem_append.mp hp with l|r
   ·obtain ⟨s,eq,_,hi⟩:=where_ p l
    exact ⟨s,eq,by dsimp [low] at hi;rw [Nat.mul_succ];omega⟩
   ·obtain ⟨s,eq,hi⟩:=zone p r;exact ⟨s,eq,by rw [Nat.mul_succ];omega⟩
lemma layer (x w:Nat) (pos:1≤x) (small:x≤32) (big:2^999≤w):
  ∃xs:List Tr,Play w xs∧2^(w/scale)≤w+xs.length∧
   ∀p∈xs,sorted p∧p.1=x:=by
 obtain ⟨xs,h,b,at_⟩:=blocks x w w (w/scale) big (Nat.le_refl _) pos small (Nat.le_refl _)
 have more:=Nat.mul_le_mul_right (2^(w/scale)) (by omega:1≤w)
 simp only [Nat.one_mul] at more
 exact ⟨xs,h,by omega,fun p hp=>⟨(at_ _ hp).1,(at_ _ hp).2.1⟩⟩
private lemma expDominates (m:Nat) (big:256≤ m):scale*scale*(m+1)≤2^m:=by
 obtain ⟨d,rfl⟩:∃d,m=256+d:=⟨m-256,by omega⟩
 induction d with
 | zero=>decide +kernel
 | succ d ih=>
  rw [show 256+(d+1)=(256+d)+1 by omega,Nat.pow_succ]
  dsimp [scale,c] at *;omega
lemma funding (w:Nat) (large:2^999≤w):scale*(w+1)≤2^(w/scale):=by
 have low:scale*256≤w:=Nat.le_trans (by decide +kernel:scale*256≤2^999) large
 have x:256≤w/scale:=by dsimp [scale,c] at *;omega
 have b:=expDominates _ x
 dsimp [scale,c] at *;omega
def E:Nat→Nat→Nat
 | 0,w=>w
 | n+1,w=>E n (2^w)
lemma monoE {u v:Nat} (le:u≤v) (n:Nat):E n u≤E n v:=by
 induction n generalizing u v with
 | zero=>exact le
 | succ n ih=>exact ih (Nat.pow_le_pow_right (by decide) le)
private lemma pairs (k w:Nat) (take:2*k≤32) (big:2^999≤w):
  ∃xs:List Tr,Play w xs∧E k w≤w+xs.length∧∀p∈xs,sorted p∧p.1≤2*k:=by
 induction k generalizing w with
 | zero=>exact ⟨[],trivial,by simp [E],by simp⟩
 | succ k ih=>
  obtain ⟨a,pa,ca,za⟩:=layer (2*k+2) w (by omega) (by omega) big
  obtain ⟨b,pb,cb,zb⟩:=layer (2*k+1) (w+a.length) (by omega) (by omega) (by omega)
  have inc:2^w≤w+a.length+b.length:=by
   have f:=funding w big
   have height:w≤(w+a.length)/scale:=by dsimp [scale,c] at *;omega
   exact Nat.le_trans (Nat.pow_le_pow_right (by decide) height) cb
  obtain ⟨tail,pt,ct,zt⟩:=ih (w+a.length+b.length) (by omega) (by omega)
  let first:=a++b
  have both:Play w first:=DE.join pa pb (by
   intro p hp q hq cmp
   have ex:=(za p hp).2;have ey:=(zb q hq).2;have le:=cmp.1;omega)
  have pz (p:Tr) (m:p∈first):sorted p∧2*k<p.1∧p.1≤2*(k+1):=by
   rcases List.mem_append.mp m with ha|hb
   ·obtain ⟨s,e⟩:=za p ha;exact ⟨s,by omega,by omega⟩
   ·obtain ⟨s,e⟩:=zb p hb;exact ⟨s,by omega,by omega⟩
  have zlen:first.length=a.length+b.length:=List.length_append ..
  refine ⟨first++tail,DE.join both (by simpa [zlen,Nat.add_assoc] using pt) ?_,?_,?_⟩
  ·intro p hp q hq cmp
   have a:=(pz p hp).2.1;have b:=(zt q hq).2;have le:=cmp.1;omega
  ·have exp:=monoE inc k
   change E k (2^w)≤_
   simp only [List.length_append,zlen];omega
  ·intro p hp;rcases List.mem_append.mp hp with ha|hb
   ·exact ⟨(pz p ha).1,(pz p ha).2.2⟩
   ·obtain ⟨s,le⟩:=zt p hb;exact ⟨s,by omega⟩
lemma expStep (k w:Nat):E (k+1) w=2^(E k w):=by
 induction k generalizing w with
 | zero=>rfl
 | succ k ih=>exact ih (2^w)
lemma sch (w:Nat) (big:2^999≤w):
  ∃xs:List Tr,Play w xs∧E 12 w<w+xs.length∧∀p∈xs,sorted p:=by
 obtain ⟨xs,h,clock,rows⟩:=pairs 13 w (by decide) big
 have grow (n:Nat):n<2^n:=by
  induction n with
  | zero=>decide
  | succ n ih=>rw [Nat.pow_succ];omega
 have z:=grow (E 12 w)
 rw [show 13=12+1 from rfl,expStep] at clock
 exact ⟨xs,h,by omega,fun p hp=>(rows p hp).1⟩
end SS
end

namespace SF -- SortedFans
open NB NC2 CM NC1 CT BB
def edgeT:=MR1.unary leaf
def cherry:=pair leaf leaf
def path3:=MR1.unary edgeT
lemma edgeSize:edgeT.nodes.length=2:=rfl
lemma cherrySize:cherry.nodes.length=3:=rfl
lemma path3Size:path3.nodes.length=3:=rfl
lemma binaryCherry:BC3 cherry:=binaryPair binL binL
lemma binaryPath:BC3 path3:=binS 2 binL
lemma edgeCherry:Ent edgeT cherry:=by
 apply (ctorLaw ..).mpr;left
 exact ⟨rfl,fun _=>0,fun i j _=>Subsingleton.elim _ _,fun _=>ident _⟩
lemma edgePath:Ent edgeT path3:=
 entC _ (fun _:Fin 1=>edgeT) 0 (ident _)
def arms (Q:MT) (t:Tr) (i:Fin (3+t.2.2)):=
 if i.val<3+t.1 then Q else if i.val<3+t.2.1 then edgeT else leaf
def member (Q:MT) (t:Tr):=gft 0 (arms Q t)
def uniform (Q:MT) (n:Nat):=gft 0 (fun _:Fin n=>Q)
def Ideal (Q:MT) (S:TR1.RT 1):=∃n,Nonempty (TR1.EmbT S (real (uniform Q n)))
lemma inside (Q:MT) (edge:Ent edgeT Q) (t:Tr):Ideal Q (real (member Q t)):=by
 refine ⟨3+t.2.2,(NB.exact ..).mp ((ctorLaw ..).mpr (Or.inl ⟨rfl,id,fun _ _ h=>h,?_⟩))⟩
 intro i;unfold arms
 split;exact ident _
 split;exact edge;exact leafAt _
lemma dow {X Y:TR1.RT 1} (emb:TR1.EmbT X Y) {Q:MT}:
  Ideal Q Y→Ideal Q X:=fun ⟨n,⟨f⟩⟩=>⟨n,⟨f.comp emb⟩⟩
lemma containsStar (Q:MT) (t:Tr):Ent (mrk 3 1) (member Q t):=by
 apply (ctorLaw ..).mpr;left
 exact ⟨rfl,fun i=>⟨i.val,by have:=i.isLt;omega⟩,
  fun i j eq=>Fin.ext (congrArg (fun z:Fin (3+t.2.2)=>z.val) eq),fun _=>leafAt _⟩
lemma nonbinary (Q:MT) (t:Tr):¬BC1.IsB (BN.top (real (member Q t))):=
 fun b=>(BN.binI _).mp b (BN.whole.mpr ((NB.exact ..).mp (containsStar ..)))
private lemma noDive {Q:MT} (bin:BC3 Q) (t u:Tr) (j:Fin (3+u.2.2)):
  ¬Ent (member Q t) (arms Q u j):=by
 intro d;have a:=compose (containsStar ..) d
 unfold arms at a
 split at a;exact bin a
 split at a;exact binS 1 binL a;exact binL a
lemma order {Q:MT} (sz:Q.nodes.length=3) (b:BC3 Q) {t u:Tr}
  (st:SS.sorted t) (su:SS.sorted u)
  (emb:Nonempty (TR1.EmbT (real (member Q t)) (real (member Q u)))):below t u:=by
 obtain ⟨tx,ty,tk⟩:=st
 obtain ⟨ux,uy,uk⟩:=su
 rcases (ctorLaw ..).mp ((NB.exact ..).mpr emb) with ⟨_,f,inj,cmp⟩|⟨j,d⟩
 ·have total:=finInj f inj
  have first (i:Fin (3+t.1)):i.val<3+t.2.2:=by have:=i.isLt;omega
  have second (i:Fin (3+t.2.1)):i.val<3+t.2.2:=by have:=i.isLt;omega
  have lands3 (i:Fin (3+t.1)):(f ⟨i.val,first i⟩).val<3+u.1:=by
   have ar:=eSz (cmp ⟨i.val,first i⟩)
   simp only [arms,i.isLt,if_pos] at ar
   apply Classical.byContradiction;intro falsehood
   rw [if_neg falsehood] at ar
   split at ar<;>simp only [edgeSize,show leaf.nodes.length=1 from rfl,sz] at ar<;>omega
  have lands2 (i:Fin (3+t.2.1)):(f ⟨i.val,second i⟩).val<3+u.2.1:=by
   have ar:=eSz (cmp ⟨i.val,second i⟩)
   simp only [arms,i.isLt,if_pos] at ar
   apply Classical.byContradiction;intro falsehood
   have no3:¬(f ⟨i.val,second i⟩).val<3+u.1:=by omega
   rw [if_neg no3,if_neg falsehood] at ar
   split at ar<;>simp only [edgeSize,show leaf.nodes.length=1 from rfl,sz] at ar<;>omega
  have c3:=finInj (fun i=>(⟨(f ⟨i.val,first i⟩).val,lands3 i⟩:Fin (3+u.1))) (by
   intro i j eq;apply Fin.ext
   have hval:=congrArg Fin.val eq
   have e:=inj _ _ (Fin.ext hval)
   exact congrArg (fun z:Fin (3+t.2.2)=>z.val) e)
  have c2:=finInj (fun i=>(⟨(f ⟨i.val,second i⟩).val,lands2 i⟩:Fin (3+u.2.1))) (by
   intro i j eq;apply Fin.ext
   have hval:=congrArg Fin.val eq
   have e:=inj _ _ (Fin.ext hval)
   exact congrArg (fun z:Fin (3+t.2.2)=>z.val) e)
  exact ⟨by omega,by omega,by omega⟩
 ·exact False.elim (noDive b t u j d)
lemma fits {Q:MT} (sz:Q.nodes.length=3) (t:Tr):
  (real (member Q t)).n≤SS.cost t:=by
 have unit (i:Fin (3+t.2.2)):(arms Q t i).nodes.length≤3:=by
  unfold arms;split;omega;split;decide;decide
 have count (l:List (Fin (3+t.2.2))):
   (l.map (fun i=>(arms Q t i).nodes.length)).sum≤3*l.length:=by
  induction l with
  | nil=>simp
  | cons i l ih=>simp only [List.map_cons,List.sum_cons,List.length_cons];have:=unit i;omega
 have cap:=count (List.finRange (3+t.2.2))
 simp only [List.length_finRange] at cap
 change (gft 0 (arms Q t)).nodes.length≤_
 rw [MR1.sizG]
 dsimp [SS.cost,SS.c,degree];omega
private lemma transferSorted {α:Type} {t:Nat} {xs:List Tr} {R:α→α→Prop} {w:α→Nat}
  (f:Tr→α) (cost:∀x,SS.sorted x→ w (f x)≤SS.cost x)
  (inverse:∀x y,SS.sorted x→SS.sorted y→R (f x) (f y)→ below x y)
  (h:SS.Play t xs) (ordered:∀x∈xs,SS.sorted x):
  TR1.Legal R w t (xs.map f):=by
 induction xs generalizing t with
 | nil=>trivial
 | cons x xs ih=>
  have valid:=ordered x (by simp)
  refine ⟨Nat.le_trans (cost x valid) h.1,?_,ih h.2.2 (fun y hy=>ordered y (List.mem_cons_of_mem _ hy))⟩
  rintro y hy cmp;obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hy
  exact h.2.1 _ hk (inverse _ _ valid (ordered _ (List.mem_cons_of_mem x hk)) cmp)
lemma funded {Q:MT} (sz:Q.nodes.length=3) (bin:BC3 Q) (edge:Ent edgeT Q)
  (t:Nat) (big:2^999≤t):
  ∃xs:List (TR1.RT 1),TR1.TL t xs∧SS.E 12 t<t+xs.length∧
   ∀x∈xs,Ideal Q x∧¬BC1.IsB (BN.top x):=by
 obtain ⟨ys,play,clock,all⟩:=SS.sch t big
 refine ⟨ys.map (fun x=>real (member Q x)),transferSorted _ (fun x _=>fits sz x)
  (fun _ _=>order sz bin) play all,by simpa using clock,?_⟩
 intro y hy;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hy
 exact ⟨inside Q edge x,nonbinary Q x⟩
end SF
section

namespace BF -- BinaryFunding
open TR1 ST1 GE1
open NB (real Ent)
open NC2 (MT compose)
open CM (pair)
open BC1 (IsB)
open BN (top)
def binary (T:RT 1):=IsB (top T)
def q (h:Nat):=(h+2)^(8*h)
lemma closed {S T:RT 1} (cmp:Nonempty (EmbT S T)) (b:binary T):binary S:=by
 apply (BN.binI _).mpr
 rintro forbidden;obtain ⟨u⟩:=BN.whole.mp forbidden
 obtain ⟨v⟩:=cmp
 exact (BN.binI _).mp b (BN.whole.mpr ⟨v.comp u⟩)
lemma peel (n:Nat) (A B C:MT) (e:Ent (pair A B) (MR1.stem n C)):Ent (pair A B) C:=by
 induction n with
 | zero=>exact e
 | succ n ih=>
  obtain ⟨_,lower⟩:=NB.fDive _ _ _ _ (by decide:1<2) e
  exact ih lower
noncomputable def var (A:MT):Nat→List (RT 1)
 | 0=>[]
 | n+1=>real (MR1.stem n A)::var A n
lemma members {A:MT} {U:RT 1} {n:Nat} (h:U∈var A n):
  ∃k<n,U=real (MR1.stem k A):=by
 induction n with
 | zero=>contradiction
 | succ n ih=>
  rcases List.mem_cons.mp h with rfl|inside
  ·exact ⟨n,by omega,rfl⟩
  ·obtain ⟨k,u,rfl⟩:=ih inside;exact ⟨k,by omega,rfl⟩
lemma width (A:MT) (n:Nat):(var A n).length=n:=by
 induction n with | zero=>rfl | succ n ih=>simp [var,ih]
lemma legal (A:MT) (n t:Nat) (fits:A.nodes.length+n≤t):TL t (var A n):=by
 induction n generalizing t with
 | zero=>trivial
 | succ n ih=>
  refine ⟨?_,?_,ih (t+1) (by omega)⟩
  ·change (MR1.stem n A).nodes.length≤t
   rw [MR1.steS];omega
  ·intro U u cmp
   obtain ⟨k,lt,rfl⟩:=members u
   have cap:=CM.eSz ((NB.exact ..).mpr cmp)
   rw [MR1.steS,MR1.steS] at cap;omega
lemma convert {α:Type} {R:α→α→Prop} {cost:α→Nat} {P:α→Prop} {t:Nat}
  {xs:List α} (h:Legal R cost t xs) (s:∀x∈xs,P x):
  ∃ys:List {x // P x},ys.map Subtype.val=xs∧
   Legal (fun x y=>R x.val y.val) (fun x=>cost x.val) t ys:=by
 induction xs generalizing t with
 | nil=>exact ⟨[],rfl,trivial⟩
 | cons x xs ih=>
  obtain ⟨ys,map,good⟩:=ih h.2.2 (fun y hy=>s y (List.mem_cons_of_mem _ hy))
  refine ⟨⟨x,s x (by simp)⟩::ys,by simp [map],h.1,?_,good⟩
  intro z hz;exact h.2.1 z.val (map▸List.mem_map_of_mem hz)
lemma replay {P:RT 1} {h:Nat} (big:64≤h) (bin:binary P) (small:P.n≤h)
  {rest:List (RT 1)} (play:TL (h+1) rest) (avoids:∀x∈rest,¬Nonempty (EmbT P x)):
  ∃ys:List (RT 1),TL (q h*(h+2)) ys∧ys.length=q h*rest.length∧
   ∀y∈ys,binary y:=by
 let c:=BC2.compile h (top P) bin (by rw [NC1.full];exact small)
 let Allowed:={x:RT 1 // ¬Nonempty (EmbT P x)}
 let code (x:Allowed):=c.code (top x.val)
 let block (x:Allowed):=var (code x) (q h)
 have no (x:Allowed):¬Below (top P) (top x.val):=fun e=>x.property (BN.whole.mp e)
 obtain ⟨rs,map,rsok⟩:=convert play avoids
 have whole:=CC4.blockReplay (R:=fun x y:Allowed=>Nonempty (EmbT x.val y.val))
   (S:=fun x y:RT 1=>Nonempty (EmbT x y)) (cost:=fun x=>x.val.n) (mass:=RT.n)
   (q h) block (fun x=>width ..) (by
    intro x i at_;change x.val.n≤ i at at_;apply legal
    have cap:=c.size _ (no x)
    rw [NC1.full] at cap
    have bound:=Nat.mul_le_mul_right x.val.n (BB.unitBound h big)
    have increase:=Nat.mul_le_mul_left (q h) at_
    change (code x).nodes.length+q h≤_
    change BB.unit h*x.val.n≤q h*x.val.n at bound
    rw [Nat.mul_succ];dsimp [code];omega) (by
    intro x y A inA B inB cmp
    obtain ⟨u,_,rfl⟩:=members inA
    obtain ⟨v,_,rfl⟩:=members inB
    have dive:=compose (MR1.intS u (code x)) ((NB.exact ..).mpr cmp)
    obtain ⟨a,b,eq⟩:=c.brn (top x.val)
    change Ent (c.code (top x.val)) _ at dive
    rw [eq] at dive
    have reflected:=peel v a b (code y) dive
    exact BN.whole.mp (c.reflects _ _ (no x) (no y) (eq▸reflected))) rsok
 have count:=congrArg List.length map
 simp only [List.length_map] at count
 refine ⟨rs.flatMap block,whole.1,by rw [whole.2,count],?_⟩
 intro U hu
 obtain ⟨x,_,b⟩:=List.mem_flatMap.mp hu
 obtain ⟨k,_,rfl⟩:=members b
 apply (BN.binI _).mpr
 exact fun e=>BB.binS k (c.binary _ (no x)) ((NB.exact ..).mpr (BN.whole.mp e))
private lemma num1 (h:Nat) (large:64≤h):q h*(h+2)≤2^(2^h):=by
 have linear (n:Nat) (n0:16≤n):16*n+9≤2^n:=by
  obtain ⟨k,rfl⟩:∃k,n=16+k:=⟨n-16,by omega⟩
  induction k with
  | zero=>decide
  | succ k ih=>rw [show 16+(k+1)=16+k+1 by omega,Nat.pow_succ];omega
 have a:=linear (h/2) (by omega)
 have upper:8*h+1≤2^(h/2):=by omega
 have upper':h≤2^(h/2):=by omega
 have prod:=Nat.mul_le_mul upper' upper
 rw [←Nat.pow_add] at prod
 have cap:=Nat.pow_le_pow_right (by decide:0<2) (by omega:h/2+h/2≤h)
 have base:h+2≤2^h:=by
  have inc:=Nat.pow_le_pow_right (by decide:0<2) (by omega:h/2≤h)
  omega
 calc q h*(h+2)=(h+2)^(8*h+1):=(Nat.pow_succ ..).symm
  _ ≤ (2^h)^(8*h+1):=Nat.pow_le_pow_left base _
  _=2^(h*(8*h+1)):=(Nat.pow_mul ..).symm
  _ ≤ 2^(2^h):=Nat.pow_le_pow_right (by decide) (Nat.le_trans prod cap)
lemma supplyPays {h:Nat} (large:64≤h):q h*(h+2)≤SS.E 12 h:=by
 have growth (k x:Nat):x≤SS.E k x:=by
  induction k generalizing x with
  | zero=>exact Nat.le_refl _
  | succ k ih=>
   have power:x≤2^x:=by induction x with | zero=>decide | succ x step=>rw [Nat.pow_succ];have:=Nat.pow_pos (n:=x) (by decide:0<2);omega
   exact Nat.le_trans power (ih _)
 exact Nat.le_trans (num1 h large) (growth 10 (2^(2^h)))
lemma excludes {s:Nat} {pre tail:List (RT 1)} {P:RT 1}
  (play:TL s (pre++P::tail)) (longest:(pre++P::tail).length=peak s (fun _:RT 1=>True))
  (first:∀T∈pre,¬binary T) (bin:binary P) (large:64≤ s+pre.length)
  {warm:List (RT 1)} (com:TL s (pre++warm)) (out1:∀T∈warm,¬binary T):
  s+pre.length+warm.length<q (s+pre.length)*(s+pre.length+2):=by
 let h:=s+pre.length
 have after:=(splitL (xs:=pre) (ys:=P::tail) play).2.1
 obtain ⟨ys,legal,len,all⟩:=replay large bin after.1 after.2.2 after.2.1
 apply Nat.lt_of_not_ge;intro pays
 have ysfit:TL (s+(pre++warm).length) ys:=relax legal (by simp only [List.length_append];omega)
 have better:=DE.join com ysfit (by
  intro U hu V hv emb;have b:=closed emb (all _ hv)
  exact (List.mem_append.mp hu).elim (fun z=>first U z b) (fun z=>out1 U z b))
 have cap:=(peakS s (fun _:RT 1=>True)).2 _ better (fun _ _=>trivial)
 have qpos:1≤q (s+pre.length):=by unfold q;exact Nat.pow_pos (by omega)
 have funded:=Nat.mul_le_mul_right (s+pre.length+2) qpos
 have enough:=Nat.mul_le_mul_right tail.length qpos
 simp only [Nat.one_mul] at funded enough
 simp only [List.length_append,List.length_cons,len] at longest cap
 omega
lemma hit {s:Nat} {pre tail:List (RT 1)} {P:RT 1}
  (play:TL s (pre++P::tail)) (longest:(pre++P::tail).length=peak s (fun _:RT 1=>True))
  (first:∀T∈pre,¬binary T) (bin:binary P) (large:2^999≤ s+pre.length)
  {Q:MT} (sz:Q.nodes.length=3) (b:BB.BC3 Q) (edge:Ent SF.edgeT Q):
  ∃cut∈pre,SF.Ideal Q cut:=by
 apply Classical.byContradiction;intro no
 obtain ⟨warm,legal,clock,all⟩:=SF.funded sz b edge _ large
 have prior:=(splitL (xs:=pre) (ys:=P::tail) play).1
 have extend:=DE.join prior legal (by
  intro X hx Y hy;rintro ⟨emb⟩
  exact no ⟨X,hx,SF.dow emb (all Y hy).1⟩)
 have base:64≤ s+pre.length:=by omega
 have limit:=excludes play longest first bin base extend (fun X hx=>(all X hx).2)
 have pay:=supplyPays base
 omega
lemma bothHits {s:Nat} {pre tail:List (RT 1)} {P:RT 1}
  (play:TL s (pre++P::tail)) (longest:(pre++P::tail).length=peak s (fun _:RT 1=>True))
  (first:∀T∈pre,¬binary T) (bin:binary P) (large:2^999≤ s+pre.length):
  (∃cut∈pre,SF.Ideal SF.cherry cut)∧(∃cut∈pre,SF.Ideal SF.path3 cut):=
 ⟨hit play longest first bin large SF.cherrySize SF.binaryCherry SF.edgeCherry,
  hit play longest first bin large SF.path3Size SF.binaryPath SF.edgePath⟩
end BF
end

namespace CW -- ColourWarmup
open TR1 NB NC2 CM CR
lemma baseExp (J:Nat) (large:3≤J):J+3≤2^J:=by
 obtain ⟨n,rfl⟩:∃n,J=3+n:=⟨J-3,by omega⟩
 induction n with
 | zero=>decide
 | succ n ih=>
  rw [show 3+(n+1)=(3+n)+1 by omega,Nat.pow_succ];omega
lemma peel {J:Nat} (pos:1≤J) (cs:Fin (J+1)→MT) (s:MT) (n:Nat)
  (e:Ent (gft 0 cs) (MR1.stem n s)):Ent (gft 0 cs) s:=by
 induction n with
 | zero=>exact e
 | succ n ih=>
  obtain ⟨_,h⟩:=fDive _ _ _ _ (by omega:1<J+1) e
  exact ih h
end CW
section

namespace CO1 -- ColourOrder
open TR1 ST1 FS1 FT1 GE1
lemma eitherColour (i:Fin 2):i=B∨i=C:=by
 rcases i with ⟨v,h⟩
 rcases (show v=0∨v=1 by omega) with rfl|rfl
 ·exact Or.inl rfl
 ·exact Or.inr rfl
end CO1
end

namespace FF -- FiniteFunding
variable {a b q:Nat}
open TR1 ST1 GE1 FC3
def recolour (f:Fin a→Fin b) (T:RT a):RT b:=
 OE.labels T (fun i=>f (T.col1 i))
lemma mapLegal (f:Fin a→Fin b) (inj:∀{i j},f i=f j→ i=j)
  {t:Nat} {xs:List (RT a)} (h:TL t xs):TL t (xs.map (recolour f)):=
 tra (recolour f) (fun ⟨e⟩=>⟨⟨e.f,e.inj,fun i=>inj (e.label i),e.infimum⟩⟩)
  (fun _=>Nat.le_refl _) h
def paint (c:Fin q) (T:RT 1):=recolour (fun _=>c) T
def erase (T:RT q):=recolour (fun _=>(0:Fin 1)) T
lemma paintLegal (c:Fin q) {t} {xs:List (RT 1)} (ok:TL t xs):
  TL t (xs.map (paint c)):=mapLegal (fun _:Fin 1=>c) (fun {_ _} _=>Subsingleton.elim _ _) ok
lemma eraseOrder {c:Fin q} {T U:RT q} (a:Pure c T) (b:Pure c U)
  (e:Nonempty (EmbT (erase T) (erase U))):Nonempty (EmbT T U):=by
 obtain ⟨f⟩:=e;exact ⟨⟨f.f,f.inj,fun x=>(b _).trans (a x).symm,f.infimum⟩⟩
lemma eraseLegal {c:Fin q} {xs:List (RT q)} {t} (good:TL t xs)
  (all:Permit (Pure c) xs):TL t (xs.map erase):=by
 induction xs generalizing t with
 | nil=>trivial
 | cons x xs ih=>
  refine ⟨good.1,?_,ih good.2.2 (fun T hT=>all _ (List.mem_cons_of_mem _ hT))⟩
  intro U hU e;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hU
  exact good.2.1 y hy (eraseOrder (all _ (by simp)) (all _ (List.mem_cons_of_mem _ hy)) e)
lemma purePeak (c:Fin q) (t:Nat):peak t (Pure c)=peak t (fun _:RT 1=>True):=by
 apply Nat.le_antisymm
 ·obtain ⟨xs,good,all,len⟩:=(peakS t (Pure c)).1
  have h:=(peakS t (fun _:RT 1=>True)).2 _ (eraseLegal good all) (by simp [Permit])
  simpa only [List.length_map,len] using h
 ·obtain ⟨xs,good,_,len⟩:=(peakS t (fun _:RT 1=>True)).1
  have h:=(peakS t (Pure c)).2 _ (paintLegal c good) (by
   intro U hU;obtain ⟨T,_,rfl⟩:=List.mem_map.mp hU;exact fun _=>rfl)
  simpa only [List.length_map,len] using h
lemma second (c:Fin q) (hq:2≤q):∃d:Fin q,d≠c:=by
 by_cases z:c.val=0
 ·exact ⟨⟨1,by omega⟩,fun eq=>by have:=congrArg Fin.val eq;dsimp at this;omega⟩
 ·exact ⟨⟨0,by omega⟩,fun eq=>z (congrArg Fin.val eq.symm)⟩
lemma funded (c:Fin q) (hq:2≤q):CR1.tower 250+3≤W c:=by
 obtain ⟨d,dc⟩:=second c hq
 let f (i:Fin 2):=if i=FS1.B then d else c
 have inject:∀{i j},f i=f j→ i=j:=by
  intro i j eq;dsimp [f] at eq
  rcases CO1.eitherColour i with rfl|rfl<;>rcases CO1.eitherColour j with rfl|rfl<;>
   simp_all [FS1.B,FS1.C]
 obtain ⟨xs,good,marked,len⟩:=Fun1.witness
 have h:=(peakS 2 (fun t=>¬Pure c t)).2 _ (mapLegal f inject good) (by
  intro U hU mono
  obtain ⟨T,hT,rfl⟩:=List.mem_map.mp hU
  obtain ⟨i,at_⟩:=marked _ hT
  have eq:=mono i
  change f (T.col1 i)=c at eq
  exact dc (by simpa [f,at_] using eq))
 simp only [List.length_map] at h;unfold W;omega
lemma doubled {c:Fin q} {pre:List (RT q)} {S:RT q}
  (valid:TL 2 pre) (out:∀T∈pre,¬Pure c T)
  (live:∀T∈pre,¬Nonempty (EmbT T S))
  (out1:¬Pure c S) (big:2+pre.length≤S.n):2*(2+pre.length)≤W c:=by
 classical
 obtain ⟨i,ne⟩:=Classical.not_forall.mp out1
 let j:=2+pre.length
 obtain ⟨xs,play,len,items⟩:=MP1.descending (c:=S.col1 i) (T:=S) ⟨i,rfl⟩ j big
 have ok:=DE.join valid play (by
  intro T ht U hu ⟨g⟩;obtain ⟨h⟩:=(items U hu).2.2
  exact live T ht ⟨h.comp g⟩)
 have paid:=(peakS 2 (fun T=>¬Pure c T)).2 _ ok (by
  intro T ht
  rcases List.mem_append.mp ht with a|a
  ·exact out _ a
  ·obtain ⟨x,hx⟩:=(items T a).2.1
   exact fun h=>ne (hx.symm.trans (h x)))
 simp only [List.length_append,len] at paid;unfold W;dsimp [j] at paid;omega
lemma out1 (c:Fin q):Out (fun _:RT q=>True) (Pure c)=(fun T=>¬Pure c T):=by
 funext T;apply propext
 exact ⟨And.right,fun h=>⟨trivial,h⟩⟩
lemma inside (c:Fin q):Inside (fun _:RT q=>True) (Pure c)=Pure c:=by
 funext T;apply propext
 exact ⟨And.right,fun h=>⟨trivial,h⟩⟩
lemma cheap {c:Fin q} {pre rest:List (RT q)} {y:RT q}
  (valid:TL 2 (pre++y::rest)) (allowed:∀T∈pre,¬Pure c T) (pureY:Pure c y)
  (fit:∀S∈rest,¬Pure c S→S.n≤2+pre.length):
  2+(pre++y::rest).length≤W c+peak (W c) (fun _:RT 1=>True):=by
 have h:=affH (fun _:RT q=>True) (Pure c) (closed c) pre (y::rest)
  valid (fun _ _=>trivial) allowed (by
   intro T ht notpure;rcases List.mem_cons.mp ht with rfl|tail
   ·exact (notpure pureY).elim
   ·exact fit _ tail notpure)
 rw [out1,inside,purePeak] at h
 unfold W;omega
lemma protect (c:Fin q):
  W c+peak (W c) (fun _:RT 1=>True)≤2+peak 2 (fun _:RT q=>True):=by
 obtain ⟨xs,good,out,len⟩:=(peakS 2 (fun T=>¬Pure c T)).1
 obtain ⟨ys,legal,covered,width⟩:=(peakS (W c) (Pure c)).1
 have start:2+xs.length=W c:=by unfold W;rw [len]
 have both:=DE.join good (start.symm▸legal) (by
  intro S hS T hT e;exact out _ hS (closed c S T e (covered _ hT)))
 have bound:=(peakS 2 (fun _:RT q=>True)).2 _ both (fun _ _=>trivial)
 rw [List.length_append,len,width,purePeak] at bound
 unfold W at *;omega
end FF
section

namespace FC -- FamilyClassify
variable {q J:Nat}
open ST1 NC1
abbrev Pats (q:Nat):=Fin q→Pt q
def col1 (p:Pt q):=p.tree.col1 p.root
noncomputable def pairMass (P:Pats q):=((List.finRange q).map (fun i=>mass (P i))).sum
noncomputable def level (P:Pats q):=6+3*pairMass P
def Pure (P:Pats q):=∀k x,Anc (P k).tree (P k).root x→(P k).tree.col1 x=k
def Fits (J:Nat) (P:Pats q):=∀k,mass (P k)≤J
def Avoid (P:Pats q) (t:Pt q):=∀k,¬Below (P k) t
abbrev Source (P:Pats q) (t:Pt q):=P (col1 t)
def replace (P:Pats q) (k:Fin q) (i:Br (P k)) (l:Fin q):Pt q:=
 if l=k then pt1 (P k) i else P l
lemma replacePure {P:Pats q} (pureP:Pure P) (k:Fin q) (i:Br (P k)):
  Pure (replace P k i):=by
 intro l
 by_cases eq:l=k
 ·subst l;rw [show replace P k i k=pt1 (P k) i by simp [replace]]
  intro x hx;exact pureP k x (trans i.property.1 hx)
 ·rw [show replace P k i l=P l by simp [replace,eq]];exact pureP l
lemma replaceFits {P:Pats q} (size:Fits J P) (k:Fin q) (i:Br (P k)):
  Fits J (replace P k i):=by
 intro l
 by_cases eq:l=k
 ·subst l;simpa [replace] using Nat.le_trans (Nat.le_of_lt (sma _ i)) (size k)
 ·simpa [replace,eq] using size l
lemma replaceDrop (P:Pats q) (k:Fin q) (i:Br (P k)):
  level (replace P k i)+3≤level P:=by
 let f (j:Fin q):=mass ((replace P k i) j)
 let g (j:Fin q):=mass (P j)
 have le (a:Fin q):f a≤g a:=by
  by_cases h:a=k
  ·subst a;simpa [f,g,replace] using Nat.le_of_lt (sma _ i)
  ·simp [f,g,replace,h]
 have lt:f k<g k:=by simpa [f,g,replace] using sma _ i
 have sum (xs:List (Fin q)):(xs.map f).sum≤(xs.map g).sum∧
   (k∈xs→(xs.map f).sum<(xs.map g).sum):=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
   have comp:=le a
   simp only [List.map_cons,List.sum_cons]
   refine ⟨by omega,?_⟩
   intro mem;rcases List.mem_cons.mp mem with eq|tail
   ·subst a;omega
   ·have:=ih.2 tail;omega
 have drop:=(sum (List.finRange q)).2 (memAll k)
 change pairMass (replace P k i)<pairMass P at drop
 unfold level;omega
lemma floor (P:Pats q):6≤level P:=by unfold level;omega
lemma totalBound (P:Pats q) (fit:Fits J P):pairMass P≤q*J:=by
 have cap (xs:List (Fin q)):(xs.map (fun i=>mass (P i))).sum≤xs.length*J:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
   have:=fit a;simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega
 simpa [pairMass] using cap (List.finRange q)
noncomputable def miss (P:Pats q) (t:Pt q) (j:Br t):Option (Br (Source P t)):=by
 classical exact if h:∃i:Br (Source P t),¬Below (pt1 (Source P t) i) (pt1 t j)
  then some h.choose else none
lemma genuineIsUniversal {P:Pats q} {t:Pt q} {j:Br t}
  (ok:miss P t j=none):CC4.Uni (Source P t) t j:=by
 classical
 unfold miss at ok
 split at ok
 ·contradiction
 ·rename_i no;intro i;apply Classical.byContradiction;intro ni;exact no ⟨i,ni⟩
lemma mis {P:Pats q} {t:Pt q} {j:Br t} {i:Br (Source P t)}
  (ok:miss P t j=some i):¬Below (pt1 (Source P t) i) (pt1 t j):=by
 classical
 unfold miss at ok;split at ok
 ·rename_i yes;have eq:=Option.some.inj ok;exact eq▸yes.choose_spec
 ·contradiction
lemma dow {P:Pats q} {t:Pt q} (avoids:Avoid P t) (j:Br t):
  Avoid P (pt1 t j):=by
 intro k e
 exact avoids k ((matchDive _ _).mpr (Or.inr ⟨j,e⟩))
def atC (P:Pats q) (t:Pt q) (i:Option (Br (Source P t))):Pats q:=
 match i with
 | none=>P
 | some i=>replace P (col1 t) i
lemma childAvoid {P:Pats q} {t:Pt q} (avoid:Avoid P t) (j:Br t):
  Avoid (atC P t (miss P t j)) (pt1 t j):=by
 cases eq:miss P t j with
 | none=>exact dow avoid j
 | some i=>
  intro k
  by_cases col:k=col1 t
  ·subst k;simpa [atC,replace] using mis eq
  ·simpa [atC,replace,col] using dow avoid j k
noncomputable def regular (P:Pats q) (t:Pt q):=
 (brs t).filter (fun j=>(miss P t j).isNone)
noncomputable def cla (P:Pats q) (t:Pt q):=
 (brs t).filter (fun j=>(miss P t j).isSome)
lemma inR1 (P:Pats q) (t:Pt q) (j:Br t):
  j∈regular P t↔miss P t j=none:=by simp [regular,inBr]
lemma inC (P:Pats q) (t:Pt q) (j:Br t):
  j∈cla P t↔(miss P t j).isSome:=by simp [cla,inBr]
lemma regularLimit {P:Pats q} {t:Pt q} (p:Pure P) (avoid:Avoid P t):
  (regular P t).length<(brs (Source P t)).length:=by
 apply Nat.lt_of_not_ge;intro ge
 let s:=Source P t
 let l:=regular P t
 let pos (i:Br s):Fin l.length:=⟨(index s i).val,Nat.lt_of_lt_of_le (index s i).isLt ge⟩
 let g (i:Br s):=l.get (pos i)
 have inj:∀i j,g i=g j→ i=j:=by
  intro i j h
  have eq:=getInj (List.Pairwise.filter _ (brND t)) h
  have e:index s i=index s j:=Fin.ext (congrArg (fun z:Fin l.length=>z.val) eq)
  exact (getI s i).symm.trans ((congrArg (brs s).get e).trans (getI s j))
 have col:s.tree.col1 s.root=t.tree.col1 t.root:=p (col1 t) _ (refl _)
 apply CC4.noUA (avoid (col1 t)) col g _ inj
 intro i
 exact genuineIsUniversal ((inR1 _ _ _).mp (l.get_mem (pos i)))
lemma slotLimit {P:Pats q} {t:Pt q} (pureP:Pure P) (ok:Fits J P) (avoid:Avoid P t):
  (regular P t).length<J:=by
 have h:=regularLimit pureP avoid
 have n:=atMost (Source P t);have v:=ok (col1 t)
 change mass (Source P t)≤J at v;omega
def typeID (J:Nat) (k:Fin q) (i:Nat):=q+k.val*J+i
lemma idRange {i J:Nat} (k:Fin q) (h:i<J):typeID J k i<q+q*J:=by
 have step:=Nat.mul_le_mul_right J (show k.val+1≤q from k.isLt)
 rw [Nat.succ_mul] at step;unfold typeID;omega
end FC
end

namespace FC1 -- FamilyCode
variable {q J:Nat}
open NB NC2 CM PT PC1 FC NC1 ST1
def ar (J:Nat):=J+3
def types (q J:Nat):=q+q*J
noncomputable def tag (J:Nat) (P:Pats q) (t:Pt q) (j:Br t):=
 match miss P t j with
 | none=>0
 | some i=>typeID J (col1 t) (index (Source P t) i).val
noncomputable def fixed (J:Nat) (P:Pats q) (t:Pt q):=
 item (ar J) (level P-2) (types q J) (col1 t).val leaf
noncomputable def entry (J:Nat) (P:Pats q) (t:Pt q) (z:Br t→MT) (j:Br t):=
 item (ar J) (level P-2) (types q J) (tag J P t j) (z j)
noncomputable def labels (J:Nat) (P:Pats q) (t:Pt q) (z:Br t→MT):=
 fixed J P t::(cla P t).map (entry J P t z)
noncomputable def top (J:Nat) (P:Pats q) (t:Pt q) (z:Br t→MT):=
 items (mrk (ar J) (level P-1)) (labels J P t z)
noncomputable def side (J:Nat) (P:Pats q) (t:Pt q) (z:Br t→MT) (i:Fin J):=
 if h:i.val<(regular P t).length then z ((regular P t).get ⟨i.val,h⟩) else mrk (ar J) (level P)
noncomputable def build (J:Nat) (P:Pats q) (t:Pt q) (z:Br t→MT):=
 shell (top J P t z) (side J P t z)
noncomputable def enc (J:Nat) (P:Pats q) (t:Pt q):MT:=
 build J P t (fun j=>enc J (atC P t (miss P t j)) (pt1 t j))
termination_by mass t
decreasing_by exact sma t _
noncomputable def recC (J:Nat) (P:Pats q) (t:Pt q) (j:Br t):=
 enc J (atC P t (miss P t j)) (pt1 t j)
lemma unfC (J:Nat) (P:Pats q) (t:Pt q):enc J P t=build J P t (recC J P t):=by
 rw [enc];rfl
lemma lowerLevel (P:Pats q):level P-2+1=level P-1∧level P-1+1=level P:=by
 have:=floor P;omega
lemma leafSmall (J h:Nat) (pos:0<h):¬Ent (mrk (ar J) h) leaf:=by
 have:leaf=mrk (ar J) 0:=rfl
 rw [this,MR1.marO];unfold ar;omega
lemma tagRange (P:Pats q) (t:Pt q) (ok:Fits J P) (j:Br t):
  tag J P t j<types q J:=by
 unfold tag
 split
 ·have:=(col1 t).isLt;unfold types;omega
 ·rename_i i _
  apply idRange
  have h:=(index (Source P t) i).isLt
  have small:=atMost (Source P t)
  have lim:=ok (col1 t)
  change mass (Source P t)≤J at lim;omega
lemma childPure {P:Pats q} (pureP:Pure P) (t:Pt q) (j:Br t):
  Pure (atC P t (miss P t j)):=by
 cases miss P t j with
 | none=>exact pureP
 | some i=>exact replacePure pureP _ i
lemma childFits {P:Pats q} (fit:Fits J P) (t:Pt q) (j:Br t):
  Fits J (atC P t (miss P t j)):=by
 cases miss P t j with
 | none=>exact fit
 | some i=>exact replaceFits fit _ i
def Ranks (d h:Nat) (t:MT):=Ent (mrk d h) t∧¬Ent (mrk d (h+1)) t
lemma sideRank {J:Nat} {P:Pats q} {t:Pt q} {z:Br t→MT}
  (kidsT:∀j,Ranks (ar J) (level (atC P t (miss P t j))) (z j)) (i:Fin J):
  Ranks (ar J) (level P) (side J P t z i):=by
 unfold side
 split
 ·rename_i h
  let j:=(regular P t).get ⟨i.val,h⟩
  have none:=(inR1 P t j).mp ((regular P t).get_mem _)
  change Ranks (ar J) (level P) (z j)
  have child:=kidsT j
  rw [none] at child
  exact child
 ·refine ⟨ident _,?_⟩
  rw [MR1.marO];unfold ar;omega
lemma claS {P:Pats q} {t:Pt q} {j:Br t} {z:Br t→MT}
  (kidsT:∀j,Ranks (ar J) (level (atC P t (miss P t j))) (z j))
  (cls:j∈cla P t):¬Ent (mrk (ar J) (level P-2)) (z j):=by
 have h:=(inC P t j).mp cls
 cases eq:miss P t j with
 | none=>simp [eq] at h
 | some i=>
  have drop:=replaceDrop P (col1 t) i
  have small:=(kidsT j).2
  simp only [eq,atC] at small
  exact MR1.avoU (by simp [ar]) (by omega) small
lemma topSafe {J:Nat} (large:1≤J) {P:Pats q} {t:Pt q} {z:Br t→MT}
  (kidsT:∀j,Ranks (ar J) (level (atC P t (miss P t j))) (z j)):
  ¬Ent (mrk (ar J) (level P)) (top J P t z):=by
 have levels:=lowerLevel P
 have lo:=floor P
 unfold top
 rw [←levels.2]
 apply safeList (by dsimp [ar];omega)
 intro x hx
 rcases List.mem_cons.mp hx with rfl|mem
 ·rw [←levels.1]
  exact iteA (by dsimp [ar];omega) _ _ _ (leafSmall _ _ (by omega))
 ·obtain ⟨j,clas,rfl⟩:=List.mem_map.mp mem
  rw [←levels.1]
  exact iteA (by dsimp [ar];omega) _ _ _ (claS kidsT clas)
lemma ranks {J:Nat} (large:1≤J) (P:Pats q) (t:Pt q):
  Ranks (ar J) (level P) (enc J P t):=by
 have kidsT (j:Br t):=ranks large (atC P t (miss P t j)) (pt1 t j)
 rw [unfC]
 let z:=recC J P t
 have h (j:Br t):Ranks (ar J) (level (atC P t (miss P t j))) (z j):=kidsT j
 have slots:=sideRank h
 refine ⟨hasSlot ⟨0,by omega⟩ (slots _).1,shellAvoid (by dsimp [ar];omega) _ _ ?_ (fun i=>(slots i).2)⟩
 exact MR1.avoU (by simp [ar]) (Nat.le_succ _) (topSafe large h)
termination_by mass t
decreasing_by exact sma t _
lemma markerSmaller {J:Nat} (large:1≤J) (P:Pats q) (t:Pt q):
  (mrk (ar J) (level P)).nodes.length<(enc J P t).nodes.length:=by
 rw [unfC]
 let z:=recC J P t
 let f:=fields (top J P t z) (side J P t z)
 let i:Fin J:=⟨0,by omega⟩
 have child (j:Br t):Ranks (ar J) (level (atC P t (miss P t j))) (z j):=ranks large _ _
 have below:=eSz ((sideRank child i).1)
 have sub:=memB (List.mem_map.mpr ⟨i.succ,memAll _,rfl⟩:
  (f i.succ).nodes.length∈(List.finRange (J+1)).map (fun j=>(f j).nodes.length))
 change (side J P t z i).nodes.length≤_ at sub
 change _< (gft 0 f).nodes.length
 rw [MR1.sizG]
 change _≤(side J P t z i).nodes.length at below
 omega
end FC1
section

namespace FA -- FamilyAssignments
variable {q:Nat}
open NB NC2 CM PT FC PC1 FC1 NC1 ST1
open PA (Assign header mapSub)
lemma relatedHeader {J:Nat} {P:Pats q} {s t:Pt q} (large:1≤J) (fit:Fits J P)
  (topCmp:Ent (top J P s (recC J P s)) (top J P t (recC J P t))):
  col1 s=col1 t∧Nonempty (Assign (cla P s) (cla P t)
   (fun i j=>Ent (entry J P s (recC J P s) i) (entry J P t (recC J P t) j))):=by
 let z:=recC J P t
 have rank (j:Br t):Ranks (ar J) (level (atC P t (miss P t j))) (z j):=ranks large _ _
 have lo:=floor P
 have safeHeader:=leafSmall J (level P-2) (by omega)
 have limit (u:Pt q):(col1 u).val<types q J:=by
  have:=(col1 u).isLt;unfold types;omega
 have heads:∀x∈labels J P t z,¬Ent (mrk (ar J) (level P-1)) x:=by
  intro x hx
  rw [←(lowerLevel P).1]
  rcases List.mem_cons.mp hx with rfl|hit
  ·exact iteA (by unfold ar;omega) _ _ _ safeHeader
  ·obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hit
   exact iteA (by unfold ar;omega) _ _ _ (claS rank hj)
 have sub:=itemsReflect _ _ _ heads topCmp
 obtain ⟨lab,lst⟩:=header sub (by
  intro v hv e
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
  have eq:=(iteR (limit s) (tagRange P t fit j) (claS rank hj) e).1
  have sel:=(inC P t j).mp hj
  cases c:miss P t j with
  | none=>simp [c] at sel
  | some i=>
   simp only [tag,c,typeID] at eq
   have bound:q≤q+(col1 t).val*J+(index (Source P t) i).val:=Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
   rw [←eq] at bound
   exact (Nat.not_le_of_lt (col1 s).isLt) bound)
 exact ⟨Fin.ext (iteR (limit s) (limit t) safeHeader lab).1,
  mapSub ((brND t).filter _) lst⟩
end FA
end

namespace FR -- FamilyReflection
variable {q:Nat}
open PA (Assign Mem padAssign)
open NB NC2 CM PT FC PC1 FC1 FA NC1 ST1
private lemma replacementEq {J:Nat} (P:Pats q) {a b:Fin q}
  (i:ST1.Br (P a)) (j:ST1.Br (P b)) (col:a=b)
  (tagEq:typeID J a (index _ i).val=typeID J b (index _ j).val):
  replace P a i=replace P b j:=by
 subst b
 have eq:=BC1.indexInj _ (Nat.add_left_cancel tagEq)
 rw [eq]
lemma classCompare {J:Nat} (large:1≤J) {P:Pats q} (fit:Fits J P)
  {s t:Pt q} (col:col1 s=col1 t) {i:ST1.Br s} {j:ST1.Br t}
  (hi:i∈cla P s) (hj:j∈cla P t)
  (e:Ent (entry J P s (recC J P s) i) (entry J P t (recC J P t) j)):
  atC P s (miss P s i)=atC P t (miss P t j)∧
  Ent (recC J P s i) (recC J P t j):=by
 have h (k:ST1.Br t):Ranks (ar J) (level (atC P t (miss P t k))) (recC J P t k):=
  ranks large _ _
 obtain ⟨types,payload⟩:=iteR (tagRange P s fit i) (tagRange P t fit j) (claS h hj) e
 refine ⟨?_,payload⟩
 have markedI:=(inC P s i).mp hi
 have markedJ:=(inC P t j).mp hj
 cases a:miss P s i with
 | none=>simp [a] at markedI
 | some ri=>
  cases b:miss P t j with
  | none=>simp [b] at markedJ
  | some rj=>
   apply replacementEq P ri rj col (J:=J)
   simpa only [tag,a,b] using types
private lemma fuse {P:Pats q} {s t:Pt q} {R:ST1.Br s→ST1.Br t→Prop}
  (A:Assign (cla P s) (cla P t) R) (B:Assign (regular P s) (regular P t) R):
  ∃g:ST1.Br s→ST1.Br t,(∀i j,g i=g j→ i=j)∧∀i,R i (g i):=by
 classical
 have other (i:ST1.Br s) (ni:i∉cla P s):i∈regular P s:=by
  rw [inC] at ni;rw [inR1];cases h:miss P s i<;>simp_all
 let g (i:ST1.Br s):=if h:i∈cla P s then (A.f ⟨i,h⟩).val else (B.f ⟨i,other i h⟩).val
 have dis (i:Mem (cla P t)) (j:Mem (regular P t)):i.val≠j.val:=by
  intro eq;have a:=(inC P t _).mp i.property
  rw [eq,(inR1 P t _).mp j.property] at a;contradiction
 refine ⟨g,?_,?_⟩
 ·intro i j eq
  unfold g at eq
  split at eq<;>split at eq
  ·exact congrArg Subtype.val (A.inj _ _ (Subtype.ext eq))
  ·exact (dis _ _ eq).elim
  ·exact (dis _ _ eq.symm).elim
  ·exact congrArg Subtype.val (B.inj _ _ (Subtype.ext eq))
 ·intro i;unfold g;split
  ·rename_i yes;exact A.compare ⟨i,yes⟩
  ·rename_i no;exact B.compare ⟨i,other i no⟩
private lemma regularSub {J:Nat} {P:Pats q} {s:Pt q} {i:ST1.Br s}
  (h:i∈regular P s):recC J P s i=enc J P (pt1 s i):=by
 simp only [recC,(inR1 _ _ _).mp h,atC]
lemma reflects {J:Nat} (large:1≤J) (P:Pats q) (pureP:Pure P) (fit:Fits J P)
  (s t:Pt q) (hs:Avoid P s) (ht:Avoid P t) (cmp:Ent (enc J P s) (enc J P t)):Below s t:=by
 let z:=recC J P s
 let v:=recC J P t
 have src (i:ST1.Br s):Ranks (ar J) (level (atC P s (miss P s i))) (z i):=ranks large _ _
 have dst (j:ST1.Br t):Ranks (ar J) (level (atC P t (miss P t j))) (v j):=ranks large _ _
 rw [unfC J P s,unfC J P t] at cmp
 rcases slotReflect (r:=J) (bar:=mrk (ar J) (level P)) (by omega) (fun i=>(sideRank src i).1)
  (topSafe large dst) cmp with ⟨topCmp,g,inj,slots⟩|⟨j,dive⟩
 ·obtain ⟨col,⟨mapClass⟩⟩:=relatedHeader large fit topCmp
  obtain ⟨mapReg⟩:=padAssign (Nat.le_of_lt (slotLimit pureP fit hs)) ((brND t).filter _)
   z v (mrk (ar J) (level P)) (by
    intro i hi e
    have limit:=eSz e
    change (recC J P s i).nodes.length≤_ at limit
    rw [regularSub hi] at limit;exact Nat.not_lt_of_ge limit (markerSmaller large P (pt1 s i)))
   g inj slots
  let R (i:ST1.Br s) (j:ST1.Br t):=Below (pt1 s i) (pt1 t j)
  have ca:Assign (cla P s) (cla P t) R:={
   f:=mapClass.f,inj:=mapClass.inj
   compare:=by
    intro i
    let j:=mapClass.f i
    obtain ⟨ps,payload⟩:=classCompare large fit col i.property j.property (mapClass.compare i)
    have avoidJ:=childAvoid ht j.val
    rw [←ps] at avoidJ
    change Ent (enc J _ _) (enc J _ _) at payload
    rw [←ps] at payload
    exact reflects large _ (childPure pureP s i) (childFits fit s i) _ _ (childAvoid hs i) avoidJ payload }
  have ra:Assign (regular P s) (regular P t) R:={
   f:=mapReg.f,inj:=mapReg.inj
   compare:=by
    intro i;let j:=mapReg.f i
    have payload:=mapReg.compare i
    change Ent (recC J P s i) (recC J P t j) at payload
    rw [regularSub i.property,regularSub j.property] at payload
    exact reflects large P pureP fit _ _ (dow hs _) (dow ht _) payload }
  obtain ⟨f,inject,sub⟩:=fuse ca ra
  exact glue col f inject sub
 ·change Ent (build J P s z) (side J P t v j) at dive
  rw [←unfC] at dive
  unfold side at dive;split at dive
  ·rename_i h
   let k:=(regular P t).get ⟨j.val,h⟩
   change Ent (enc J P s) (recC J P t k) at dive
   rw [regularSub ((regular P t).get_mem _)] at dive
   exact (matchDive ..).mpr (Or.inr ⟨k,reflects large P pureP fit s (pt1 t k) hs (dow ht _) dive⟩)
  ·exact (Nat.not_lt_of_ge (eSz dive) (markerSmaller large P s)).elim
termination_by mass t
decreasing_by all_goals exact sma t _
end FR
section

namespace FB -- FamilyBudget
universe u
variable {q J:Nat} {α:Type u}
open NB NC2 CM PT FC PC1 FC1 NC1 ST1
def M (q J:Nat):=2*(ar J)^(6+3*(q*J))
def edge (q J:Nat):=2+3*M q J+2*types q J
def unit (q J:Nat):=4+(J+1)*M q J+2*edge q J
lemma markerCap {P:Pats q} (fit:Fits J P) (k:Nat) (small:k≤level P):
  (mrk (ar J) k).nodes.length≤M q J:=by
 have cap:=totalBound P fit
 have lim:level P≤6+3*(q*J):=by unfold FC.level;omega
 exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (MR1.sizeUpper (d:=ar J) (by unfold ar;omega) k)) (Nat.mul_le_mul_left 2
  (Nat.pow_le_pow_right (by unfold ar;omega) (Nat.le_trans small lim)))
def budget (xs:List α) (i:Nat) (f:α→Nat) (b:Nat):=if h:i<xs.length then f (xs.get ⟨i,h⟩) else b
private lemma listCap (xs:List α) (f:α→Nat) (b n:Nat):
  ((List.finRange n).map (fun i=>budget xs i.val f b)).sum≤(xs.map f).sum+n*b:=by
 induction n generalizing xs with
 | zero=>simp [List.finRange]
 | succ n ih=>
  rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
  cases xs with
  | nil=>simp [budget,List.map_const',Function.comp_def,Nat.succ_mul,Nat.add_comm]
  | cons x xs=>
   have step (i:Fin n):budget (x::xs) i.succ.val f b=budget xs i.val f b:=by
    by_cases h:i.val<xs.length<;>simp [budget,h,Fin.val_succ,Nat.succ_lt_succ_iff]
   simp only [Function.comp_def,step,List.map_cons,List.sum_cons,Nat.succ_mul]
   have ze:budget (x::xs) 0 f b=f x:=by simp [budget]
   rw [show ((0:Fin (n+1)).val)=0 from rfl,ze]
   have e:=ih xs;omega
private lemma sumBound (xs:List α) (f g:α→Nat) (h:∀x∈xs,f x≤g x):
  (xs.map f).sum≤(xs.map g).sum:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
  exact Nat.add_le_add (h x (by simp)) (ih (fun y hy=>h y (List.mem_cons_of_mem x hy)))
private lemma sidesCost (J:Nat) (P:Pats q) (t:Pt q) (z:ST1.Br t→MT)
  (fit:Fits J P):
  ((List.finRange J).map (fun i=>(side J P t z i).nodes.length)).sum≤
   ((regular P t).map (fun i=>(z i).nodes.length)).sum+J*M q J:=by
 have eq (i:Fin J):(side J P t z i).nodes.length =
   budget (regular P t) i.val (fun j=>(z j).nodes.length) (mrk (ar J) (level P)).nodes.length:=by
  unfold side budget;split<;>rfl
 simp only [eq];exact Nat.le_trans (listCap ..) (Nat.add_le_add_left (Nat.mul_le_mul_left J (markerCap fit _ (Nat.le_refl _))) _)
private lemma listCost (bar:MT) (xs:List α) (f:α→MT) (g:α→Nat)
  (h:∀x∈xs,1+(f x).nodes.length+bar.nodes.length≤g x):
  (items bar (xs.map f)).nodes.length≤bar.nodes.length+(xs.map g).sum:=by
 induction xs with
 | nil=>simp [items]
 | cons x xs ih=>
  have a:=h x (by simp)
  have b:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
  simp only [List.map_cons,items,triSize,List.sum_cons];omega
private lemma headsCost (J:Nat) (P:Pats q) (t:Pt q) (z:ST1.Br t→MT)
  (fit:Fits J P):
  (top J P t z).nodes.length≤1+M q J+edge q J+
   ((cla P t).map (fun i=>(z i).nodes.length+edge q J)).sum:=by
 have cap:=markerCap fit (level P-2) (Nat.sub_le ..)
 have bar:=markerCap fit (level P-1) (Nat.sub_le ..)
 have small:(col1 t).val<types q J:=by have:=(col1 t).isLt;unfold types;omega
 have one:leaf.nodes.length=1:=rfl
 have tail:=listCost (mrk (ar J) (level P-1)) (cla P t) (entry J P t z)
  (fun i=>(z i).nodes.length+edge q J) (by
   intro x _
   rw [entry,itemSize (tagRange _ _ fit _)]
   unfold edge;omega)
 unfold top labels
 rw [items,triSize,fixed,itemSize small,one]
 unfold edge at *;omega
private lemma partition (P:Pats q) (t:Pt q) (f:ST1.Br t→Nat):
  ((regular P t).map f).sum+((cla P t).map f).sum=((brs t).map f).sum:=by
 suffices a:∀xs:List (ST1.Br t),
   ((xs.filter (fun j=>(miss P t j).isNone)).map f).sum+
   ((xs.filter (fun j=>(miss P t j).isSome)).map f).sum=(xs.map f).sum from a _
 intro xs;induction xs with
 | nil=>simp
 | cons x xs ih=>cases eq:miss P t x<;>simp [eq]<;>omega
lemma size {J:Nat} (P:Pats q) (t:Pt q) (fit:Fits J P):
  (enc J P t).nodes.length+edge q J≤unit q J*mass t:=by
 let z:=recC J P t
 let weight (i:ST1.Br t):=(z i).nodes.length+edge q J
 have child (i:ST1.Br t):weight i≤unit q J*mass (pt1 t i):=
  size _ (pt1 t i) (childFits fit t i)
 have out:=sidesCost J P t z fit
 have hd:=headsCost J P t z fit
 have less:=sumBound (regular P t) (fun j=>(z j).nodes.length) weight (fun _ _=>Nat.le_add_right ..)
 have both:=partition P t weight
 have all:=sumBound (brs t) weight (fun j=>unit q J*mass (pt1 t j)) (fun j _=>child j)
 have dist (xs:List (ST1.Br t)):
   (xs.map (fun j=>unit q J*mass (pt1 t j))).sum=unit q J*(xs.map (fun j=>mass (pt1 t j))).sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]
 rw [dist] at all
 rw [unfC,build,shell,MR1.sizG,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
 change 1+((top J P t z).nodes.length+((List.finRange J).map (fun i=>(side J P t z i).nodes.length)).sum)+edge q J≤_
 rw [split t,Nat.mul_add,Nat.mul_one]
 change (top J P t z).nodes.length≤1+M q J+edge q J+((cla P t).map weight).sum at hd
 have cost:unit q J=4+(J*M q J+M q J)+2*edge q J:=by unfold unit;rw [Nat.succ_mul]
 omega
termination_by mass t
decreasing_by exact sma t _
lemma unitCap {q:Nat} (J:Nat) (big:64≤J) (palette:q≤J):unit q J≤(ar J)^(8*J^2):=by
 let d:=ar J
 let h:=6+3*(q*J)
 have large:4≤d:=by dsimp [d,ar];omega
 have mpos:1≤M q J:=by
  have pos:0<(ar J)^h:=Nat.pow_pos (by unfold ar;omega)
  change 1≤2*((ar J)^h);omega
 have sq:4*d≤d^2:=by rw [Nat.pow_two];exact Nat.mul_le_mul_right d large
 have high:d^2≤d^h:=Nat.pow_le_pow_right (by omega) (by dsimp [h];omega)
 have tags:2*types q J≤M q J:=by
  have base:q*(J+1)≤d*d:=Nat.mul_le_mul (Nat.le_trans palette (by dsimp [d,ar];omega)) (by dsimp [d,ar];omega)
  rw [Nat.mul_succ,←Nat.pow_two] at base
  change 2*(q+q*J)≤2*d^h
  omega
 have cover:edge q J≤6*M q J:=by unfold edge;omega
 have unitLe:unit q J≤(J+17)*M q J:=by
  unfold unit;rw [Nat.add_mul,Nat.add_mul];omega
 have coeff:(J+17)*2≤d^2:=by
  have small:(J+17)*2≤4*d:=by dsimp [d,ar];omega
  exact Nat.le_trans small sq
 have qj:q*J≤J^2:=by simpa [Nat.pow_two] using Nat.mul_le_mul_right J palette
 have jpos:64^2≤J^2:=Nat.pow_le_pow_left big 2
 calc unit q J ≤ (J+17)*M q J:=unitLe
      _=((J+17)*2)*d^h:=by unfold M;rw [Nat.mul_assoc]
      _ ≤ d^2*d^h:=Nat.mul_le_mul_right _ coeff
      _=d^(2+h):=(Nat.pow_add ..).symm
      _ ≤ d^(8*J^2):=Nat.pow_le_pow_right (by omega) (by dsimp [h];omega)
end FB
end

namespace FN -- FamilyNative
variable {q:Nat}
open NB NC2 CM PT FC PC1 FC1 NC1 ST1
open PN (Degree gftDeg leaD marD listDegree itemDegree)
lemma degree (J:Nat) (P:Pats q) (t:Pt q):Degree (ar J) (enc J P t):=by
 let z:=recC J P t
 have child (j:ST1.Br t):Degree (ar J) (z j):=degree J _ (pt1 t j)
 have large:3≤ar J:=by dsimp [ar];omega
 rw [unfC]
 apply gftDeg _ (show J+1≤ar J by dsimp [ar];omega)
 intro i;cases i using Fin.cases with
 | zero=>
  apply listDegree large _ (marD (ar J) (level P-1))
  intro x hx
  rcases List.mem_cons.mp hx with rfl|mem
  ·exact itemDegree large _ _ _ (leaD _)
  ·obtain ⟨j,_,rfl⟩:=List.mem_map.mp mem
   exact itemDegree large _ _ _ (child j)
 | succ i=>
  change Degree (ar J) (side J P t z i)
  unfold side;split
  ·exact child _
  ·exact marD (ar J) (level P)
termination_by mass t
decreasing_by exact sma t _
noncomputable def nativePatterns (p:Fin q→TR1.RT q) (k:Fin q):=BN.top (p k)
noncomputable def code (J:Nat) (p:Fin q→TR1.RT q) (T:TR1.RT q):=
 enc J (nativePatterns p) (BN.top T)
lemma compiler {J:Nat} (big:64≤J) (palette:q≤J) (p:Fin q→TR1.RT q)
  (pureP:∀k v,(p k).col1 v=k) (size:∀k,(p k).n≤J):
  (∀T,∃ks:Fin (J+1)→MT,code J p T=gft 0 ks)∧
  (∀T,Degree (ar J) (code J p T)∧(real (code J p T)).n≤(ar J)^(8*J^2)*T.n)∧
  ∀S T,(∀k,¬Nonempty (TR1.EmbT (p k) S))→
   (∀k,¬Nonempty (TR1.EmbT (p k) T))→
   Nonempty (TR1.EmbT (real (code J p S)) (real (code J p T)))→
   Nonempty (TR1.EmbT S T):=by
 let P:=nativePatterns p
 have fits:Fits J P:=by intro k;rw [show mass (P k)=(p k).n from full _];exact size k
 have pure:Pure P:=fun k v _=>pureP k v
 refine ⟨?_,?_,?_⟩
 ·intro T;unfold code;rw [unfC];exact ⟨_,rfl⟩
 ·intro T
  have h:=FB.size P (BN.top T) fits
  rw [full] at h
  have lim:=Nat.mul_le_mul_right T.n (FB.unitCap J big palette)
  exact ⟨degree J P (BN.top T),Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) h) lim⟩
 ·intro S T s t emb
  apply BN.whole.mp
  exact FR.reflects (by omega) P pure fits (BN.top S) (BN.top T)
   (fun k h=>s k (BN.whole.mp h)) (fun k h=>t k (BN.whole.mp h))
   ((NB.exact ..).mpr emb)
end FN
section

namespace FW -- FiniteWarmup
variable {q:Nat}
open TR1 NB NC2 CM CR
def mult1 (J:Nat):=(J+3)^(8*J^2)
private lemma linearQuarter (J:Nat) (big:64≤J):J≤2^(J/4):=by
 have h (k:Nat):4*(k+5)+4≤2^(k+5):=by
  induction k with
  | zero=>decide
  | succ k ih=>
   rw [show k+1+5=(k+5)+1 by omega,Nat.pow_succ];omega
 have a:=h (J/4-5)
 rw [show J/4-5+5=J/4 by omega] at a
 omega
lemma polyExp (J:Nat) (large:64≤J):J*(8*J^2+1)≤2^(J-8):=by
 have positive:0<J^2:=Nat.pow_pos (by omega)
 calc J*(8*J^2+1) ≤ J*(16*J^2):=Nat.mul_le_mul_left _ (by omega)
      _=16*J^3:=by rw [Nat.pow_succ J 2];ac_rfl
      _ ≤ 16*(2^(J/4))^3:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (linearQuarter _ large) _)
      _=2^(4+J/4*3):=by rw [Nat.pow_add,Nat.pow_mul]
      _ ≤ 2^(J-8):=Nat.pow_le_pow_right (by decide) (by omega)
lemma pays {J j e:Nat} (large:64≤J) (upper:j≤J) (excess:J-8≤e):
  mult1 J*(j+2)≤2^(2^(e+2)):=by
 let d:=PC.ar J
 have limit:d≤2^J:=CW.baseExp J (by omega)
 have fac:j+2≤d:=by dsimp [d,PC.ar];omega
 have prod:=Nat.mul_le_mul_left (d^(8*J^2)) fac
 change d^(8*J^2)*(j+2)≤_
 calc _ ≤ d^(8*J^2+1):=by simpa only [Nat.pow_succ] using prod
      _ ≤ (2^J)^(8*J^2+1):=Nat.pow_le_pow_left limit _
      _=2^(J*(8*J^2+1)):=(Nat.pow_mul ..).symm
      _ ≤ 2^(2^(e+2)):=Nat.pow_le_pow_right (by decide) (Nat.le_trans (polyExp J large)
      (Nat.pow_le_pow_right (by decide) (by omega)))
lemma warmup {J j W:Nat} (large:64≤J) (upper:j≤J) (fund:2*J≤W):
  ∃xs:List (TR1.RT 1),TL W xs∧mult1 J*(j+2)≤W+xs.length∧
   ∀T∈xs,Nonempty (EmbT (real (mrk (PC.ar J+1) 1)) T):=by
 let d:=PC.ar J
 let e:=W-(1+d+4)
 have big:2≤d:=by dsimp [d,PC.ar];omega
 have start:1+d+4+e=W:=by dsimp [e,d,PC.ar];omega
 have excess:J-8≤e:=by dsimp [e,d,PC.ar];omega
 obtain ⟨xs,good,clock,rep⟩:=phase 1 d e big
 rw [start] at good clock
 let e':=W+xs.length-(d+4)
 have power:2≤2^(e+2):=Nat.pow_le_pow_right (by decide:0<2) (by omega:1≤e+2)
 have next:0+d+4+e'=W+xs.length:=by dsimp [e'];omega
 have eq:e'+2=2^(e+2):=by dsimp [e'];omega
 obtain ⟨ys,ok,last,one⟩:=phase 0 d e' big
 rw [next,eq] at last;rw [next] at ok
 refine ⟨xs++ys,DE.join good ok ?_,?_,?_⟩
 ·intro T ht U hu cmp
  obtain ⟨v,rfl⟩:=rep T ht
  obtain ⟨w,rfl⟩:=one U hu
  exact separate big v w ((NB.exact ..).mpr cmp)
 ·have cost:=pays (j:=j) large upper excess
  simp only [List.length_append];omega
 ·intro T ht
  rcases List.mem_append.mp ht with a|b
  ·obtain ⟨v,rfl⟩:=rep T a
   exact (NB.exact ..).mp (compose (marIF d v) (MR1.intS 1 (fan d v)))
  ·obtain ⟨v,rfl⟩:=one T b
   exact (NB.exact ..).mp (marIF d v)
lemma replay {J j:Nat} (large:64≤J) (palette:q≤J) (p:Fin q→TR1.RT q)
  (pureP:∀k v,(p k).col1 v=k) (size:∀k,(p k).n≤J)
  (xs:List (TR1.RT q)) (valid:TL (j+1) xs)
  (avoids:∀x∈xs,∀k,¬Nonempty (EmbT (p k) x)):
  ∃ys:List (TR1.RT 1),TL (mult1 J*(j+2)) ys∧
   ys.length=mult1 J*xs.length∧
   ∀U∈ys,¬Nonempty (EmbT (real (mrk (PC.ar J+1) 1)) U):=by
 let Allowed:={x:TR1.RT q // ∀k,¬Nonempty (EmbT (p k) x)}
 let code (x:Allowed):=FN.code J p x.val
 let block (x:Allowed):=BF.var (code x) (mult1 J)
 obtain ⟨root,cap,reflect⟩:=FN.compiler large palette p pureP size
 obtain ⟨rs,map,good⟩:=BF.convert valid avoids
 have h:=CC4.blockReplay (R:=fun x y:Allowed=>Nonempty (EmbT x.val y.val))
  (S:=fun x y:TR1.RT 1=>Nonempty (EmbT x y)) (cost:=fun x=>x.val.n)
  (mass:=TR1.RT.n) (mult1 J) block (fun x=>BF.width ..) (by
   intro x i fits
   apply BF.legal
   have bound:(code x).nodes.length≤ mult1 J*x.val.n:=(cap x.val).2
   change x.val.n≤ i at fits
   have more:=Nat.mul_le_mul_left (mult1 J) fits
   rw [Nat.mul_succ];omega) (by
   intro x y A aa B bb cmp
   obtain ⟨u,_,rfl⟩:=BF.members aa
   obtain ⟨v,_,rfl⟩:=BF.members bb
   have dive:=compose (MR1.intS u (code x)) ((NB.exact ..).mpr cmp)
   obtain ⟨cs,eq⟩:=root x.val
   change Ent (FN.code J p x.val) (MR1.stem v (code y)) at dive
   rw [eq] at dive
   have low:=CW.peel (by omega:1≤J) cs _ v dive
   rw [←eq] at low
   exact reflect x.val y.val x.property y.property ((NB.exact ..).mp low)) good
 have count:=congrArg List.length map;simp only [List.length_map] at count
 refine ⟨rs.flatMap block,h.1,by rw [h.2,count],?_⟩
 intro U hu
 obtain ⟨x,_,hx⟩:=List.mem_flatMap.mp hu
 obtain ⟨n,_,rfl⟩:=BF.members hx
 exact fun e=>PN.stemDegree (d:=FC1.ar J) (by dsimp [FC1.ar];omega) n (cap x.val).1 ((NB.exact ..).mpr e)
end FW
end

namespace SB -- SheetBudget
open CR1
lemma twicePow (n:Nat):2*n≤2^n:=by
 induction n with
 | zero=>decide
 | succ n ih=>
  cases n with
  | zero=>decide
  | succ n=>
   have p:2^1 ≤ 2^(n+1):=Nat.pow_le_pow_right (by decide) (by omega)
   rw [Nat.pow_succ]
   omega
lemma seed (k:Nat):8*(k+128)*(k+128+1)≤2^(k+128):=by
 induction k with
 | zero=>decide
 | succ k ih=>
  let d:=k+128
  change 8*d*(d+1)≤2^d at ih
  change 8*(d+1)*(d+1+1)≤2^(d+1)
  have low:3≤d:=by dsimp [d];omega
  have:8*(d+1)*(d+1+1)≤2*(8*d*(d+1)):=by
   calc
    _ ≤ (8*(d+1))*(2*d):=Nat.mul_le_mul_left _ (by omega)
    _=_:=by ac_rfl
  rw [Nat.pow_succ]
  exact Nat.le_trans this (by rw [Nat.mul_comm (2^d)];exact Nat.mul_le_mul_left 2 ih)
lemma step (A x:Nat):
  A*2^(A*x)+A ≤ 2^(A*x+A):=by
 have h:=Nat.mul_le_mul_left (2^(A*x)) (twicePow A)
 have pos:=Nat.two_pow_pos (A*x)
 have a:=Nat.mul_le_mul_left A (show 1≤2^(A*x) by omega)
 rw [Nat.mul_one] at a
 rw [Nat.pow_add]
 rw [show 2*A=A+A by omega,Nat.mul_add,Nat.mul_comm (2^(A*x)) A] at h
 omega
def iterI (A:Nat):Nat→Nat→Nat
 | 0,t=>t
 | n+1,t=>iterI A n (2^(A*t))
lemma iterBound {A h i:Nat} (initial:A*h+A≤tower i) (n:Nat):
  A*iterI A n h+A ≤ tower (i+n):=by
 induction n generalizing h i with
 | zero=>exact initial
 | succ n ih=>
  have compare:=Nat.pow_le_pow_right (by decide:0<2) initial
  have next:A*2^(A*h)+A ≤ tower (i+1):=Nat.le_trans (step A h) compare
  have result:=ih next
  simpa [iterI,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using result
lemma charging {B h i:Nat} (big:128≤B) (clock:h≤B) (resource:B≤tower i) (k:Nat):
  iterI (8*B) (k+1) h ≤ tower (i+k+2):=by
 have start:=seed (B-128)
 rw [show B-128+128=B by omega] at start
 have upper:=Nat.mul_le_mul_left (8*B) (Nat.succ_le_succ clock)
 change (8*B)*(h+1) ≤ (8*B)*(B+1) at upper
 simp only [Nat.mul_add,Nat.mul_one] at upper start
 have p:=Nat.pow_le_pow_right (by decide:0<2) resource
 have a:8*B*h+8*B ≤ tower (i+1):=by exact Nat.le_trans upper (Nat.le_trans start p)
 have bound:=iterBound a (k+1)
 have d:=Nat.mul_le_mul_right (iterI (8*B) (k+1) h) (by omega:1≤8*B)
 rw [Nat.one_mul] at d
 rw [show (i+1)+(k+1)=i+k+2 by omega] at bound
 omega
end SB
section

namespace NS -- NativeSheets
open TR1
inductive Tag where
 | line (id rank:Nat)
 | sheet (id row col:Nat)
 deriving DecidableEq
def below:Tag→Tag→Prop
 | .line i r,.line j s=>i=j∧r≤ s
 | .sheet i r c,.sheet j s d=>i=j∧r≤ s∧c≤d
 | _,_=>False
def weight:Tag→Nat
 | .line _ r=>r
 | .sheet _ r c=>max r c
def Within (k l:Nat):Tag→Prop
 | .line i _=>i<l
 | .sheet i _ _=>i<k
abbrev Play:=Legal below weight
private lemma filteredLengths (f:α→Bool) (xs:List α):
  (xs.filter f).length+(xs.filter (fun x=>!(f x))).length=xs.length:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>cases h:f x<;>simp [List.filter_cons,h]<;>omega
private lemma pairwiseBad {t:Nat} {xs:List Tag} (h:Play t xs):
  xs.Pairwise (fun a b=>¬below a b):=by
 induction xs generalizing t with
 | nil=>exact .nil
 | cons x xs ih=>exact List.pairwise_cons.mpr ⟨h.2.1,ih h.2.2⟩
private def onLine (i:Nat):Tag→Bool
 | .line j _=>decide (i=j)
 | _=>false
private lemma countLine {i n:Nat} {xs:List Tag} (bad:xs.Pairwise (fun a b=>¬below a b))
  (all:∀x∈xs,∃r,x=Tag.line i r∧r<n):xs.length≤n:=by
 induction xs generalizing n with
 | nil=>simp
 | cons x xs ih=>
  obtain ⟨r,rfl,small⟩:=all x (by simp)
  obtain ⟨first,tail⟩:=List.pairwise_cons.mp bad
  have short:=ih tail (n:=r) (by
   intro z hz
   obtain ⟨s,rfl,_⟩:=all z (List.mem_cons_of_mem _ hz)
   have:=first _ hz
   simp [below] at this
   exact ⟨s,rfl,this⟩)
  simp;omega
private def skipId (used i:Nat):=if i<used then i else i-1
private lemma skipInj {used i j:Nat} (a:i≠used) (b:j≠used) (e:skipId used i=skipId used j):
  i=j:=by unfold skipId at e;split at e<;>split at e<;>omega
private def shrinkLine (used:Nat):Tag→Tag
 | .line i r=>.line (skipId used i) r
 | s=>s
private lemma transferOn {α β:Type} {R:α→α→Prop} {S:β→β→Prop}
  {a:α→Nat} {b:β→Nat} {t:Nat} {xs:List α} (f:α→β) (h:Legal R a t xs)
  (ref:∀x∈xs,∀y∈xs,S (f x) (f y)→R x y) (fit:∀x∈xs,b (f x)≤a x):
  Legal S b t (xs.map f):=by
 induction xs generalizing t with
 | nil=>trivial
 | cons x xs ih=>
  refine ⟨Nat.le_trans (fit _ (by simp)) h.1,?_,ih h.2.2 ?_ ?_⟩
  ·intro z hz cmp;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hz
   exact h.2.1 y hy (ref x (by simp) y (List.mem_cons_of_mem _ hy) cmp)
  ·intro a ha b hb;exact ref _ (List.mem_cons_of_mem x ha) _ (List.mem_cons_of_mem x hb)
  ·intro a ha;exact fit _ (List.mem_cons_of_mem x ha)
lemma lineBound (l t:Nat) (xs:List Tag) (play:Play t xs)
  (cover:∀x∈xs,Within 0 l x):t+xs.length+1≤(t+1)*2^l:=by
 induction l generalizing t xs with
 | zero=>
  cases xs with
  | nil=>simp
  | cons x xs=>have h:=cover x (by simp);cases x<;>simp [Within] at h
 | succ l ih=>
  cases xs with
  | nil=>
   simp only [List.length_nil,Nat.add_zero]
   exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  | cons x xs=>
   have head:=cover x (by simp)
   cases x with
   | sheet=>contradiction
   | line i r=>
    change i<l+1 at head
    let keep (a:Tag):=!(onLine i a)
    let ys:=xs.filter keep
    let zs:=xs.filter (fun x=>!(keep x))
    have prop (x:Tag) (h:x∈ys):∃j s,x=.line j s∧j≠i∧j<l+1:=by
     obtain ⟨hz,take⟩:=List.mem_filter.mp h
     have good:=cover x (List.mem_cons_of_mem _ hz)
     cases x with
     | sheet=>contradiction
     | line j s=>
      exact ⟨j,s,rfl,fun eq=>by simp [keep,onLine,eq] at take,good⟩
    have num:zs.length≤r:=countLine (i:=i)
     (List.Pairwise.filter _ (pairwiseBad play.2.2)) (by
      intro x hx
      obtain ⟨mem,use⟩:=List.mem_filter.mp hx
      have cut:=play.2.1 x mem
      cases x with
      | sheet=>simp [keep,onLine] at use
      | line j s=>
       have eq:i=j:=by simpa [keep,onLine] using use
       subst j;exact ⟨_,rfl,by simpa [below] using cut⟩)
    let w:=t+1+zs.length
    have part:Play w ys:=DE.insidePlay _ _ keep play.2.2
    have go:=transferOn (S:=below) (b:=weight) (shrinkLine i) part (by
     intro x hx y hy
     obtain ⟨j,s,rfl,ji,_⟩:=prop x hx
     obtain ⟨k,z,rfl,ki,_⟩:=prop y hy
     rintro ⟨eq,le⟩;exact ⟨skipInj ji ki eq,le⟩) (by intro x _;cases x<;>exact Nat.le_refl _)
    have lower:=ih w (ys.map (shrinkLine i)) go (by
     intro x hx;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
     obtain ⟨j,s,rfl,ji,lim⟩:=prop a ha
     change skipId i j<l
     unfold skipId;split<;>omega)
    have len:ys.length+zs.length=xs.length:=filteredLengths keep xs
    have cost:r≤t:=play.1
    have tt:w+1≤(t+1)*2:=by dsimp [w];omega
    have bound:=Nat.mul_le_mul_right (2^l) tt
    simp only [List.length_map] at lower
    rw [Nat.pow_succ,←Nat.mul_assoc,show (t+1)*2^l*2=(t+1)*2*2^l by ac_rfl]
    dsimp [w] at lower bound
    simp only [List.length_cons];omega
private def cut (l used a:Nat):Tag→Tag
 | .line i r=>.line i r
 | .sheet i r c=>
  if i=used then
   if r<a then .line (l+r) c else .line (l+a+c) r
  else .sheet (skipId used i) r c
private lemma cutCost (l used a:Nat) (x:Tag):weight (cut l used a x)≤weight x:=by
 cases x with
 | line=>exact Nat.le_refl _
 | sheet j r c=>
  simp only [cut];split
  ·split
   ·exact Nat.le_max_right ..
   ·exact Nat.le_max_left ..
  ·exact Nat.le_refl _
private lemma cutSpace {k l used a b:Nat} (idOk:used<k+1) (x:Tag)
  (space:Within (k+1) l x) (survives:¬below (.sheet used a b) x):
  Within k (l+a+b) (cut l used a x):=by
 cases x with
 | line j r=>change j<l at space;change j<l+a+b;omega
 | sheet j r c=>
  change j<k+1 at space
  by_cases e:j=used
  ·subst j;simp [below] at survives
   by_cases ra:r<a
   ·simp [cut,ra,Within];omega
   ·have:=survives (by omega);simp [cut,ra,Within];omega
  ·simp only [cut,if_neg e,Within,skipId];split<;>omega
private lemma cutReflect {k l used a:Nat} (x y:Tag)
  (sx:Within (k+1) l x) (sy:Within (k+1) l y)
  (cmp:below (cut l used a x) (cut l used a y)):below x y:=by
 cases x with
 | line i r=>
  cases y with
  | line=>exact cmp
  | sheet j s d=>
   change i<l at sx
   by_cases e:j=used<;>by_cases sa:s<a<;>
    simp [cut,below,e,sa] at cmp ⊢<;>omega
 | sheet i r c=>
  cases y with
  | line j s=>
   change j<l at sy
   by_cases e:i=used<;>by_cases ra:r<a<;>
    simp [cut,below,e,ra] at cmp ⊢<;>omega
  | sheet j s d=>
   by_cases ie:i=used<;>by_cases je:j=used
   ·subst i;subst j
    by_cases ra:r<a<;>by_cases sa:s<a<;>
     simp [cut,below,ra,sa] at cmp ⊢<;>omega
   ·by_cases ra:r<a<;>simp [cut,below,ie,je,ra] at cmp
   ·by_cases sa:s<a<;>simp [cut,below,ie,je,sa] at cmp
   ·simp only [cut,if_neg ie,if_neg je,below] at cmp
    exact ⟨skipInj ie je cmp.1,cmp.2⟩
private lemma interval {B t l:Nat} (pos:1≤t) (big:128≤B)
  (slots:l≤2*B+2*B*(t+1)):(t+1)*2^l ≤ 2^(8*B*t):=by
 have pow (i:Nat):i+1≤2^i:=by
  induction i with
  | zero=>decide
  | succ i ih=>rw [Nat.pow_succ];omega
 have bt:=Nat.mul_le_mul_left B pos
 have tb:=Nat.mul_le_mul_right t (by omega:1≤B)
 simp only [Nat.one_mul,Nat.mul_one] at bt tb
 have log:t+l≤8*B*t:=by
  simp only [Nat.mul_succ,Nat.mul_assoc] at slots ⊢
  omega
 calc (t+1)*2^l ≤ 2^t*2^l:=Nat.mul_le_mul_right _ (pow t)
      _=2^(t+l):=(Nat.pow_add ..).symm
      _ ≤ 2^(8*B*t):=Nat.pow_le_pow_right (by decide) log
private def firstSheet (xs:List Tag):
  ∃pre tail,xs=pre++tail∧(∀x∈pre,∃i r,x=.line i r)∧
  (tail=[]∨∃i r c rest,tail=.sheet i r c::rest):=by
 induction xs with
 | nil=>exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
 | cons x xs ih=>
  cases x with
  | sheet i r c=>exact ⟨[],_,rfl,by simp,Or.inr ⟨i,r,c,xs,rfl⟩⟩
  | line i r=>
   obtain ⟨pre,tail,rfl,h,kind⟩:=ih
   exact ⟨.line i r::pre,tail,rfl,by
    intro x hx;rcases List.mem_cons.mp hx with rfl|mem
    ·exact ⟨i,r,rfl⟩
    ·exact h x mem,kind⟩
private lemma monoIter (A n:Nat) {x y:Nat} (le:x≤y):
  SB.iterI A n x≤SB.iterI A n y:=by
 induction n generalizing x y with
 | zero=>exact le
 | succ n ih=>exact ih (Nat.pow_le_pow_right (by decide:0<2) (Nat.mul_le_mul_left A le))
lemma sheetBudget (k:Nat) {B t l used:Nat} {xs:List Tag}
  (big:128≤B) (pos:1≤t) (count:k+used≤B) (slots:l≤2*B+2*used*(t+1))
  (play:Play t xs) (cover:∀x∈xs,Within k l x):
  t+xs.length≤SB.iterI (8*B) (k+1) t:=by
 have sBound:l≤2*B+2*B*(t+1):=by
  have:=Nat.mul_le_mul_right (t+1) (Nat.mul_le_mul_left 2 (by omega:used≤B));omega
 induction k generalizing t l used xs with
 | zero=>
  have h:=lineBound l t xs play cover
  have hi:=interval pos big sBound
  change t+xs.length≤2^(8*B*t)
  omega
 | succ k ih=>
  obtain ⟨pre,tail,rfl,lines,kind⟩:=firstSheet xs
  obtain ⟨start,after,_⟩:=GE1.splitL play
  let v:=t+pre.length
  have lin:=lineBound l t pre start (by
   intro x hx
   obtain ⟨i,r,rfl⟩:=lines x hx
   exact cover _ (List.mem_append_left _ hx))
  have before:v+1≤2^(8*B*t):=Nat.le_trans lin (interval pos big sBound)
  have compare:∀z≤2^(8*B*t),SB.iterI (8*B) (k+1) z≤
    SB.iterI (8*B) (k+2) t:=fun _ h=>monoIter _ _ h
  rcases kind with rfl|⟨id,a,b,rest,rfl⟩
  ·have fixed (n z:Nat):z≤SB.iterI (8*B) n z:=by
    induction n generalizing z with
    | zero=>exact Nat.le_refl _
    | succ n sub=>
     apply Nat.le_trans _ (sub _)
     have power (j:Nat):j≤2^j:=by
      induction j with
      | zero=>decide
      | succ j hj=>rw [Nat.pow_succ];have:=Nat.two_pow_pos j;omega
     apply Nat.le_trans _ (power _)
     have:=Nat.mul_le_mul_right z (by omega:1≤8*B)
     simpa using this
   simpa [v] using Nat.le_trans (fixed (k+1) v) (compare v (by omega))
  ·have idBound:id<k+1:=cover (.sheet id a b) (List.mem_append_right _ (by simp))
   have fee:max a b≤v:=after.1
   let mapped:=rest.map (cut l id a)
   have room (z:Tag) (hz:z∈rest):=cover z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
   have use:Play (v+1) mapped:=transferOn _ after.2.2
    (fun x hx y hy=>cutReflect x y (room x hx) (room y hy))
    (fun z _=>cutCost ..)
   have near:∀z∈mapped,Within k (l+a+b) z:=by
    intro z hz;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
    exact cutSpace idBound j (room j hj) (after.2.1 j hj)
   have newSlots:l+a+b≤2*B+2*(used+1)*((v+1)+1):=by
    have old:=Nat.mul_le_mul_left (2*used) (show t+1≤v+1+1 by dsimp [v];omega)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    omega
   have bound:=ih (used:=used+1) (t:=v+1) (l:=l+a+b) (xs:=mapped)
       (by omega) (by omega) newSlots use near (by
        have d:=Nat.mul_le_mul_right (v+1+1) (Nat.mul_le_mul_left 2 (by omega:used+1≤B))
        omega)
   have endb:=Nat.le_trans bound (compare _ before)
   simpa [mapped,v,List.length_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using endb
lemma nativeHistory {q B k l j a:Nat} {xs:List (RT q)} (tag:RT q→Tag)
  (h:TL (j+1) xs) (big:128≤B) (clock:j+1≤B) (sheets:k≤B)
  (groups:l≤2*B) (tower:B≤CR1.tower a)
  (cover:∀x∈xs,Within k l (tag x))
  (rank:∀x∈xs,weight (tag x)≤x.n)
  (order:∀x∈xs,∀y∈xs,below (tag x) (tag y)→Nonempty (EmbT x y)):
  j+1+xs.length≤CR1.tower (a+k+2):=by
 have hp:=transferOn tag h order rank
 have y:=sheetBudget k (used:=0) big (by omega) (by omega) (by simpa using groups) hp
  (by intro _ hx;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hx;exact cover _ hs)
 simpa using Nat.le_trans y (SB.charging big clock tower k)
end NS
end

namespace FL -- FinalLines
open TR1
open CT (Tr)
open OF (Shape)
open TA (two)
abbrev E (s t:RT 1):=Nonempty (EmbT s t)
lemma comp {s t u:RT 1} (st:E s t) (tu:E t u):E s u:=by
 obtain ⟨f⟩:=st;obtain ⟨g⟩:=tu;exact ⟨g.comp f⟩
def pad:Shape→Nat × Nat
 | .path a=>(a,0)
 | .fork a b=>(a,b)
lemma padded (s:Shape):E (NE.rea1 s) (NE.rea1 (.fork (pad s).1 (pad s).2)):=by
 apply (NE.order ..).mpr
 cases s<;>simp [OF.rel,pad]
lemma padWeight (s:Shape):(pad s).1+(pad s).2≤OF.weight s:=by
 cases s<;>simp [pad,OF.weight]<;>omega
private lemma subNative {u v:List Nat} (h:u.Sublist v):CF.native u v=true:=by
 induction h with
 | slnil=>rfl
 | @cons u v b _ ih=>
  cases u with
  | nil=>rfl
  | cons a u=>simp [CF.native,ih]
 | cons_cons b _ ih=>simp [CF.native,ih]
private abbrev ones (n:Nat):=List.replicate n 1
private lemma pairEnter {a b i j k:Nat} (h:
  (a≤ i∧b≤j)∨(a≤ i∧b≤k)∨(a≤j∧b≤k)):
  E (NE.rea1 (.fork a b)) (two (i,j,k)):=by
 unfold E
 rw [NE.rea1,two,NC2.natW,NE.word,CC1.spW]
 apply subNative
 change List.Sublist (ones a ++ 2::(ones b ++ [])) (ones i ++ 2::(ones j ++ 2::(ones k ++ [])))
 simp only [List.append_nil]
 have sub {a b:Nat} (h:a≤b):(ones a).Sublist (ones b):=(List.replicate_sublist_replicate _).mpr h
 rcases h with ⟨hi,hj⟩|⟨hi,hk⟩|⟨hj,hk⟩
 ·exact (sub hi).append ((List.sublist_append_of_sublist_left (sub hj)).cons₂ 2)
 ·exact (sub hi).append ((List.sublist_append_of_sublist_right ((sub hk).cons 2)).cons₂ 2)
 ·apply List.sublist_append_of_sublist_right
  exact ((sub hj).append ((sub hk).cons₂ 2)).cons 2
lemma twoCannotEnterOne (t:Tr) (s:Shape):¬E (two t) (NE.rea1 s):=by
 unfold E
 rw [two,NE.rea1,NC2.natW,CC1.spW,NE.word,←CF.gree]
 intro h;have bound:=CR1.countBound h
 cases s<;>simp [OF.word,CR1.word,CR1.tallOnes,CR1.talS] at bound
lemma oneLarge {cut T:RT 1} {s:Shape} {t:Tr} {j:Nat}
  (a:NE.RepT cut s) (b:TA.RepT T t)
  (size:cut.n≤j) (avoids:¬E cut T):
  (t.1≤j∨t.2.1≤j)∧(t.1≤j∨t.2.2≤j)∧(t.2.1≤j∨t.2.2≤j):=by
 have cap:=padWeight s
 rw [←NE.cost,←a.1] at cap
 have stops:¬((pad s).1≤t.1∧(pad s).2≤t.2.1∨
   (pad s).1≤t.1∧(pad s).2≤t.2.2∨(pad s).1≤t.2.1∧(pad s).2≤t.2.2):=
  fun h=>avoids (comp a.2.1 (comp (padded s) (comp (pairEnter h) b.2.2)))
 omega
lemma dis {T U:RT 1} (ht:TA.TFrks T) (hu:NE.member U):¬E T U:=by
 obtain ⟨t,a⟩:=ht;obtain ⟨s,b⟩:=hu
 exact fun e=>twoCannotEnterOne t s (comp a.2.2 (comp e b.2.1))
def inTag (s v:Shape):NS.Tag:=
 match v with
 | .path a=>.line 0 a
 | .fork a b=>if a<(pad s).1 then .line (1+a) b else .line (1+(pad s).1+b) a
lemma inCost (s v:Shape):NS.weight (inTag s v)≤OF.weight v:=by
 cases v with
 | path a=>change a≤1+a;omega
 | fork a b=>
  simp only [inTag];split
  ·change b≤3+a+b;omega
  ·change a≤3+a+b;omega
lemma inOrder (s v u:Shape) (le:NS.below (inTag s v) (inTag s u)):OF.rel v u:=by
 cases v<;>cases u<;>simp only [inTag,OF.rel] at *
 all_goals (repeat' split at le)<;>simp [NS.below] at le<;>omega
lemma inR {s v:Shape} {j:Nat} (cap:OF.weight s≤j)
  (avoid:¬E (NE.rea1 s) (NE.rea1 v)):
  NS.Within 0 (j+1) (inTag s v):=by
 have lim:=padWeight s
 cases v with
 | path=>simp [inTag,NS.Within]
 | fork a b=>
  have no:¬ ((pad s).1≤a∧(pad s).2≤b):=
   fun h=>avoid (comp (padded s) ((NE.order _ _).mpr h))
  simp only [inTag];split<;>change _<j+1<;>omega
inductive Axis | first | middle | last deriving DecidableEq
structure Line where
 axis:Axis
 a:Nat
 b:Nat
 deriving DecidableEq
def Line.point (l:Line) (v:Nat):Tr:=match l.axis with
 | .first=>(v,l.a,l.b)
 | .middle=>(l.a,v,l.b)
 | .last=>(l.a,l.b,v)
lemma along (l:Line) {v u:Nat} (h:v≤u):CT.below (l.point v) (l.point u):=by
 rcases l with ⟨ax,_,_⟩;cases ax<;>simp [Line.point,CT.below,OQ.below,h]
inductive Location | point (t:Tr) | line (l:Line) (r:Nat) deriving DecidableEq
def locate (j:Nat) (t:Tr):Location:=
 if j<t.1 then .line ⟨.first,t.2.1,t.2.2⟩ t.1
 else if j<t.2.1 then .line ⟨.middle,t.1,t.2.2⟩ t.2.1
 else if j<t.2.2 then .line ⟨.last,t.1,t.2.1⟩ t.2.2
 else .point t
def Thin (j:Nat) (t:Tr):=
 (t.1≤j∨t.2.1≤j)∧(t.1≤j∨t.2.2≤j)∧(t.2.1≤j∨t.2.2≤j)
lemma lineSpec {j t l v} (e:locate j t=.line l v) (thin:Thin j t):
  l.point v=t∧l.a≤j∧l.b≤j∧j<v:=by
 unfold Thin at thin;unfold locate at e
 (repeat' split at e)<;>cases e<;>simp [Line.point]<;>omega
lemma pointSpec {j t u} (e:locate j t=.point u):
  u=t∧t.1≤j∧t.2.1≤j∧t.2.2≤j:=by
 unfold locate at e
 (repeat' split at e)<;>cases e<;>simp<;>omega
end FL
section

namespace FC2 -- FinalCover
open TR1 FL TA
open CT (Tr)
open OF (Shape)
inductive Kind | inside (s:Shape) | out1 (t:Tr) deriving DecidableEq
noncomputable def canon:Kind→RT 1
 | .inside s=>NE.rea1 s
 | .out1 t=>two t
def mass:Kind→Nat
 | .inside s=>OF.weight s
 | .out1 t=>5+CT.degree t
noncomputable def kind (T:RT 1):Kind:=by
 classical exact if hi:NE.member T then .inside hi.choose
  else if ho:TFrks T then .out1 ho.choose else .inside (.path 0)
lemma rep1 (h:AM2 T):T.n=mass (kind T)∧E T (canon (kind T))∧E (canon (kind T)) T:=by
 classical
 by_cases hi:NE.member T
 ·simp only [kind,dif_pos hi]
  obtain ⟨size,a,b⟩:=hi.choose_spec
  exact ⟨size.trans (NE.cost _),a,b⟩
 ·obtain ho:=h.resolve_right hi
  simp only [kind,dif_neg hi,dif_pos ho]
  obtain ⟨size,a,b⟩:=ho.choose_spec
  exact ⟨size.trans (TA.cost _),a,b⟩
lemma mapLegal {R:α→α→Prop} {S:β→β→Prop} {w:α→Nat} {v:β→Nat}
  {t:Nat} {xs:List α} (f:α→β) (h:Legal R w t xs)
  (ref:∀x∈xs,∀y∈xs,S (f x) (f y)→R x y) (fit:∀x∈xs,v (f x)≤w x):
  Legal S v t (xs.map f):=by
 induction xs generalizing t with
 | nil=>trivial
 | cons x xs ih=>
  refine ⟨Nat.le_trans (fit _ (by simp)) h.1,?_,ih h.2.2 ?_ ?_⟩
  ·intro z hz cmp;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hz
   exact h.2.1 y hy (ref x (by simp) y (List.mem_cons_of_mem _ hy) cmp)
  ·intro a ha b hb;exact ref _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb)
  ·intro a ha;exact fit _ (List.mem_cons_of_mem _ ha)
abbrev Play:=Legal (fun x y=>E (canon x) (canon y)) mass
lemma nativePlay {xs:List (RT 1)} {t:Nat} (play:TL t xs) (allowed:ST1.Permit AM2 xs):
  Play t (xs.map kind):=mapLegal kind play (fun x hx y hy h=>
   comp (rep1 (allowed x hx)).2.1 (comp h (rep1 (allowed y hy)).2.2))
  (fun x hx=>Nat.le_of_eq (rep1 (allowed x hx)).1.symm)
inductive Token | point (p:Tr) | inside (id r:Nat) | out1 (l:Line) (r:Nat)
 deriving DecidableEq
def rel:Token→Token→Prop
 | .point t,.point u=>t=u
 | .inside i r,.inside k s=>i=k∧r≤ s
 | .out1 l r,.out1 k s=>l=k∧r≤ s
 | _,_=>False
def rank:Token→Nat
 | .point _=>0
 | .inside _ r | .out1 _ r=>r
def token (s:Shape) (j:Nat):Kind→Token
 | .inside z=>
  match inTag s z with
  | .line i r=>.inside i r
  | .sheet ..=>.inside 0 0
 | .out1 t=>
  match locate j t with
  | .point u=>.point u
  | .line l r=>.out1 l r
private lemma inLine (s v:Shape):∃i r,inTag s v=.line i r:=by
 cases v with
 | path a=>exact ⟨_,_,rfl⟩
 | fork a b=>simp only [inTag];split<;>exact ⟨_,_,rfl⟩
def Ava (s:Shape) (x:Kind):=¬ E (canon (.inside s)) (canon x)
lemma narrow {s j t} (size:OF.weight s≤j) (survives:Ava s (.out1 t)):Thin j t:=
 oneLarge ⟨rfl,⟨NE.idEmb _⟩,⟨NE.idEmb _⟩⟩
  ⟨rfl,⟨NE.idEmb _⟩,⟨NE.idEmb _⟩⟩ (by rw [NE.cost];exact size) survives
lemma tokenCost {s j x} (size:OF.weight s≤j) (h:Ava s x):rank (token s j x)≤ mass x:=by
 cases x with
 | inside v=>
  obtain ⟨i,r,eq⟩:=inLine s v
  have b:=inCost s v
  simpa only [token,eq,rank,mass,NS.weight] using (eq▸b:NS.weight (.line i r)≤_)
 | out1 t=>
  simp only [token];split
  ·exact Nat.zero_le _
  ·rename_i l r eq;obtain ⟨tr,_,_,_⟩:=lineSpec eq (narrow size h)
   rw [←tr];rcases l with ⟨ax,a,b⟩;cases ax<;>dsimp [rank,mass,CT.degree,Line.point]<;>omega
lemma tokenOrder {s j x y} (size:OF.weight s≤j) (hx:Ava s x) (hy:Ava s y)
  (cmp:rel (token s j x) (token s j y)):E (canon x) (canon y):=by
 cases x with
 | inside a=>
  obtain ⟨i,r,eq⟩:=inLine s a
  cases y with
  | inside b=>
   obtain ⟨k,v,oq⟩:=inLine s b
   apply (NE.order ..).mpr
   apply inOrder s
   simpa only [eq,oq,NS.below,token,rel] using cmp
  | out1 t=>
   simp only [token,eq] at cmp;split at cmp<;>contradiction
 | out1 t=>
  cases y with
  | inside b=>
   obtain ⟨k,v,oq⟩:=inLine s b
   simp only [token,oq] at cmp;split at cmp<;>contradiction
  | out1 u=>
   apply (TA.order ..).mpr
   simp only [token] at cmp
   cases ea:locate j t with
   | point a=>
    cases eb:locate j u with
    | point b=>
     simp only [ea,eb,rel] at cmp
     obtain ⟨ta,_⟩:=pointSpec ea;obtain ⟨ub,_⟩:=pointSpec eb
     rw [ta.symm.trans (cmp.trans ub)];exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    | line=>simp only [ea,eb,rel] at cmp
   | line l r=>
    cases eb:locate j u with
    | point=>simp only [ea,eb,rel] at cmp
    | line k v=>
     simp only [ea,eb,rel] at cmp
     obtain ⟨tr,_⟩:=lineSpec ea (narrow size hx)
     obtain ⟨ur,_⟩:=lineSpec eb (narrow size hy)
     obtain ⟨lm,rv⟩:=cmp;subst k;rw [←tr,←ur];exact along l rv
def pointBox (b:Nat):List Tr:=
 (List.range b).flatMap fun x=>(List.range b).flatMap fun y=>(List.range b).map fun z=>(x,y,z)
lemma pointBoxCount (b:Nat):(pointBox b).length=b^3:=by
 have len {α β:Type} (xs:List α) (f:α→List β) (n:Nat) (h:∀x,(f x).length=n):
   (xs.flatMap f).length=xs.length*n:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,h,Nat.succ_mul,Nat.add_comm]
 unfold pointBox
 rw [len _ _ (b*b) (by intro _;rw [len _ _ b (by simp),List.length_range]),List.length_range]
 simp [Nat.pow_succ,Nat.mul_assoc]
lemma inUniverse {b:Nat} {t:Tr} (a:t.1<b) (c:t.2.1<b) (d:t.2.2<b):t∈pointBox b:=
 List.mem_flatMap.mpr ⟨_,List.mem_range.mpr a,List.mem_flatMap.mpr
  ⟨_,List.mem_range.mpr c,List.mem_map.mpr ⟨_,List.mem_range.mpr d,rfl⟩⟩⟩
def used:List Token→List Line
 | []=>[]
 | .out1 l _::ts=>if l∈used ts then used ts else l::used ts
 | _::ts=>used ts
lemma usedSpec {ts:List Token} {l:Line}:l∈used ts↔∃r,Token.out1 l r∈ts:=by
 induction ts with
 | nil=>simp [used]
 | cons x ts ih=>
  cases x with
  | out1 k v=>
   simp only [used];by_cases mem:k∈used ts
   ·rw [if_pos mem,ih];constructor
    ·rintro ⟨r,hr⟩;exact ⟨r,List.mem_cons_of_mem _ hr⟩
    ·rintro ⟨r,hr⟩;rcases List.mem_cons.mp hr with eq|tail
     ·cases eq;exact ih.mp mem
     ·exact ⟨r,tail⟩
   ·rw [if_neg mem,List.mem_cons,ih];constructor
    ·rintro (rfl|⟨r,hr⟩)
     ·exact ⟨v,by simp⟩
     ·exact ⟨r,List.mem_cons_of_mem _ hr⟩
    ·rintro ⟨r,hr⟩;rcases List.mem_cons.mp hr with eq|tail
     ·exact Or.inl (by cases eq;rfl)
     ·exact Or.inr ⟨r,tail⟩
  | inside=>simp [used,ih]
  | point=>simp [used,ih]
lemma usedNodup (ts:List Token):(used ts).Nodup:=by
 induction ts with
 | nil=>exact .nil
 | cons x xs ih=>
  cases x with
  | inside=>exact ih
  | point=>exact ih
  | out1 l r=>simp only [used];split<;>simp_all
lemma injIdx {α:Type} [DecidableEq α] {ls:List α} {x y:α} (hx:x∈ls) (hy:y∈ls)
  (h:ls.idxOf x=ls.idxOf y):x=y:=by
 induction ls with
 | nil=>contradiction
 | cons z ls ih=>
  simp only [List.idxOf_cons,cond_eq_if,beq_iff_eq] at h
  by_cases a:z=x<;>by_cases b:z=y
  ·exact a.symm.trans b
  ·rw [if_pos a,if_neg b] at h;omega
  ·rw [if_neg a,if_pos b] at h;omega
  ·apply ih ((List.mem_cons.mp hx).resolve_left (Ne.symm a)) ((List.mem_cons.mp hy).resolve_left (Ne.symm b))
   rw [if_neg a,if_neg b] at h;omega
def namedLine (j:Nat) (ls:List Line):Token→NS.Tag
 | .point _=>.line 0 0
 | .inside i r=>.line i r
 | .out1 l r=>.line (j+1+ls.idxOf l) r
def isLine:Token→Bool
 | .point _=>false
 | _=>true
def room (j:Nat) (ls:List Line):Token→Prop
 | .point t=>t∈pointBox (j+1)
 | .inside i _=>i<j+1
 | .out1 l _=>l∈ls
lemma tagRoom {s j v} {xs:List Token} (size:OF.weight s≤j) (avoid:Ava s v)
  (mem:token s j v∈xs):room j (used xs) (token s j v):=by
 cases v with
 | inside z=>
  obtain ⟨i,r,eq⟩:=inLine s z
  have h:=inR size avoid
  simpa only [token,eq,room] using! (eq▸h:NS.Within 0 (j+1) (.line i r))
 | out1 t=>
  simp only [token] at *;split at mem<;>rename_i eq
  ·obtain ⟨rfl,a,b,c⟩:=pointSpec eq
   exact inUniverse (by omega) (by omega) (by omega)
  ·exact usedSpec.mpr ⟨_,mem⟩
private lemma pointsBound {t:Nat} {xs:List Token} (ps:List Tr)
  (play:Legal rel rank t xs) (cover:∀p,Token.point p∈xs→ p∈ps):
  (xs.filter (fun x=>!(isLine x))).length≤ps.length:=by
 induction xs generalizing t ps with
 | nil=>simp
 | cons x xs ih=>
  cases x with
  | point p=>
   have tail:=ih (ps.erase p) play.2.2 (by
    intro a ha
    have diff:a≠p:=by rintro rfl;exact play.2.1 (.point a) ha rfl
    exact (List.mem_erase_of_ne diff).mpr (cover a (List.mem_cons_of_mem _ ha)))
   have present:=cover p (by simp)
   have pos:=List.length_pos_of_mem present
   rw [List.length_erase_of_mem present] at tail
   change (xs.filter (fun x=>!(isLine x))).length+1≤ps.length;omega
  | inside _ _=>exact ih ps play.2.2 (fun a ha=>cover a (List.mem_cons_of_mem _ ha))
  | out1 _ _=>exact ih ps play.2.2 (fun a ha=>cover a (List.mem_cons_of_mem _ ha))
lemma coverBound {t j:Nat} {xs:List Token} (play:Legal rel rank t xs)
  (space:∀x∈xs,room j (used xs) x):
  t+xs.length+1≤(t+1+(j+1)^3)*2^(j+1+(used xs).length):=by
 let ls:=used xs
 let ys:=xs.filter isLine
 let ps:=xs.filter (fun x=>!(isLine x))
 have pointCount:=pointsBound (pointBox (j+1)) play (fun p hp=>space _ hp)
 rw [pointBoxCount] at pointCount
 have len:=(List.filter_append_perm isLine xs).length_eq
 rw [List.length_append] at len
 change ys.length+ps.length=xs.length at len
 have partly:Legal rel rank (t+ps.length) ys:=DE.insidePlay rel rank isLine play
 have member {x} (h:x∈ys):=List.mem_filter.mp h
 have covered {x} (h:x∈ys):=space x (member h).1
 have named:=mapLegal (namedLine j ls) partly (S:=NS.below) (v:=NS.weight) (by
  intro x hx y hy cmp
  have cx:=covered hx;have cy:=covered hy
  have ix:=(member hx).2;have iy:=(member hy).2
  cases x<;>cases y<;>simp only [isLine,Bool.false_eq_true] at ix iy<;>try contradiction
  all_goals simp only [namedLine,NS.below] at cmp
  all_goals simp only [room] at cx cy
  ·exact cmp
  ·obtain ⟨e,_⟩:=cmp;omega
  ·obtain ⟨e,_⟩:=cmp;omega
  ·exact ⟨injIdx (ls:=ls) cx cy (Nat.add_left_cancel cmp.1),cmp.2⟩) (by intro x _;cases x<;>exact Nat.le_refl _)
 have endTime:=NS.lineBound (j+1+ls.length) _ _ named (by
  intro z mem;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp mem
  have cx:=covered hx;have ix:=(member hx).2
  cases x with
  | point=>contradiction
  | inside i r=>change i<j+1+ls.length;change i<j+1 at cx;omega
  | out1 l r=>change j+1+ls.idxOf l<j+1+ls.length;have b:=List.idxOf_lt_length_of_mem (l:=ls) cx;omega)
 simp only [List.length_map] at endTime
 have grow:=Nat.mul_le_mul_right (2^(j+1+ls.length)) (show t+ps.length+1≤t+1+(j+1)^3 by
  change ps.length≤_ at pointCount;omega)
 change t+xs.length+1≤(t+1+(j+1)^3)*2^(j+1+ls.length)
 omega
lemma nativeCover {cut:RT 1} {s:Shape} {xs:List (RT 1)} {j:Nat}
  (cutRep:NE.RepT cut s) (play:TL j (cut::xs))
  (allowed:ST1.Permit AM2 xs):
  let ts:=(xs.map kind).map (token s j)
  j+1+xs.length+1≤(j+2+(j+1)^3)*2^(j+1+(used ts).length):=by
 let ys:=xs.map kind
 have size:OF.weight s≤j:=by rw [←NE.cost,←cutRep.1];exact play.1
 have avail:∀x∈ys,Ava s x:=by
  intro k h;obtain ⟨T,hT,rfl⟩:=List.mem_map.mp h
  exact fun e=>play.2.1 T hT (comp cutRep.2.1 (comp e (rep1 (allowed T hT)).2.2))
 have tokens:=mapLegal (token s j) (nativePlay play.2.2 allowed)
  (fun x hx y hy h=>tokenOrder size (avail x hx) (avail y hy) h)
  (fun x hx=>tokenCost size (avail x hx))
 have bound:=coverBound tokens (by
  intro x hx;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
  exact tagRoom size (avail v hv) (List.mem_map_of_mem hv))
 simpa [ys] using bound
end FC2
end

namespace FR1 -- FinalReserve
open TR1 FL FC2 TA GE1
open CT (Tr degree below)
open OF (Shape)
def Alive (pre:List (RT 1)) (T:RT 1):=∀p∈pre,¬ E p T
def Pool (pre:List (RT 1)) (T:RT 1):=TFrks T∧Alive pre T
lemma smA {pre:List (RT 1)} {T U:RT 1} (a:Alive pre U) (e:E T U):Alive pre T:=
 fun p hp q=>a p hp (comp q e)
lemma genuine (t:Tr):TFrks (two t):=
 ⟨t,rfl,⟨NE.idEmb _⟩,⟨NE.idEmb _⟩⟩
private lemma eqDegree {a b:Tr} (up:below a b) (down:degree b≤degree a):a=b:=by
 obtain ⟨h,i,j⟩:=up
 rcases a with ⟨x,y,z⟩;rcases b with ⟨p,q,r⟩
 dsimp [degree] at *
 have:x=p:=by omega
 have:y=q:=by omega
 have:z=r:=by omega
 simp_all
private lemma fromSorted {j:Nat} {xs:List Tr}
  (fit:∀x∈xs,5+degree x≤j) (nd:xs.Nodup) (desc:xs.Pairwise (fun x y=>degree y≤degree x)):
  CT.Play 5 j xs:=by
 induction xs generalizing j with
 | nil=>trivial
 | cons x xs ih=>
  obtain ⟨bad,nod⟩:=List.pairwise_cons.mp nd
  obtain ⟨le,des⟩:=List.pairwise_cons.mp desc
  refine ⟨fit x (by simp),fun y hy cmp=>bad y hy (eqDegree cmp (le y hy)),
   ih (fun y hy=>Nat.le_trans (fit y (List.mem_cons_of_mem _ hy)) (by omega)) nod des⟩
lemma countReserve (pre:List (RT 1)) (j:Nat) (xs:List Tr) (nd:xs.Nodup)
  (fit:∀x∈xs,5+degree x≤j) (ok:∀x∈xs,Alive pre (two x)):
  xs.length≤peak j (Pool pre):=by
 let less (x y:Tr):=decide (degree y≤degree x)
 let ys:=xs.mergeSort less
 have perm:ys.Perm xs:=List.mergeSort_perm ..
 have sorted:=List.pairwise_mergeSort (le:=less) (fun _ _ _ u v=>by simpa [less] using Nat.le_trans (of_decide_eq_true v) (of_decide_eq_true u))
  (fun x y=>by simp [less];omega) xs
 have seq:=fromSorted (j:=j) (xs:=ys) (fun x h=>fit _ (perm.mem_iff.mp h)) (perm.nodup_iff.mpr nd)
  (List.Pairwise.imp (fun h=>of_decide_eq_true h) sorted)
 have native:TL j (ys.map two):=TR1.tra two (fun e=>(TA.order _ _).mp e)
  (fun x=>Nat.le_of_eq (TA.cost x)) seq
 have length:=(peakS j (Pool pre)).2 (ys.map two) native (by
  intro T h;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
  exact ⟨genuine _,ok _ (perm.mem_iff.mp hx)⟩)
 simpa [List.length_map,perm.length_eq] using length
def compress (j:Nat) (l:Line) (i:Nat):=
 let slot:=j/3+16*(4*(l.a%4)+l.b%4)+i
 (⟨l.axis,l.a/4,l.b/4⟩:Line).point slot
private lemma compressedCost {j:Nat} (big:4096≤j) (l:Line) (a:l.a≤j) (b:l.b≤j)
  {i:Nat} (k:i<16):5+degree (compress j l i)≤j:=by
 rcases l with ⟨ax,a,b⟩;cases ax<;>dsimp [compress,Line.point,degree] at *<;>omega
private lemma compressedBelow {j:Nat} (big:4096≤j) (l:Line) {v i:Nat}
  (tall:j<v) (k:i<16):below (compress j l i) (l.point v):=by
 rcases l with ⟨ax,a,b⟩;cases ax<;>dsimp [compress,Line.point,below,OQ.below] at *<;>omega
lemma compressInj {j:Nat} (big:4096≤j) {l m:Line} {i k:Nat}
  (la:l.a≤j) (lb:l.b≤j) (ma:m.a≤j) (mb:m.b≤j) (it:i<16) (kt:k<16)
  (e:compress j l i=compress j m k):l=m∧i=k:=by
 rcases l with ⟨ax,a,b⟩;rcases m with ⟨bx,c,d⟩
 cases ax<;>cases bx<;>simp [compress,Line.point] at e ⊢<;>dsimp at la lb ma mb<;>omega
def batch (j:Nat) (l:Line):=(List.range 16).map (compress j l)
def eligible (j:Nat) (ls:List Line):=ls.flatMap (batch j)
lemma batchMem {j l x}:x∈batch j l↔∃i<16,compress j l i=x:=by simp [batch]
lemma eligibleCount (j:Nat) (ls:List Line):(eligible j ls).length=16*ls.length:=by
 induction ls with
 | nil=>rfl
 | cons l ls ih=>
  change (batch j l++eligible j ls).length=_
  rw [List.length_append,ih]
  simp [batch,Nat.mul_succ,Nat.add_comm]
lemma eligibleNodup {j:Nat} (big:4096≤j) (ls:List Line) (nd:ls.Nodup)
  (bou:∀l∈ls,l.a≤j∧l.b≤j):(eligible j ls).Nodup:=by
 induction ls with
 | nil=>exact .nil
 | cons l ls ih=>
  obtain ⟨diff,nod⟩:=List.pairwise_cons.mp nd
  obtain ⟨la,lb⟩:=bou l (by simp)
  have rest:=fun m (hm:m∈ls)=>bou m (List.mem_cons_of_mem _ hm)
  apply List.pairwise_append.mpr
  refine ⟨?_,ih nod rest,?_⟩
  ·apply List.pairwise_iff_getElem.mpr
   intro a b ha hb lt e
   change ((List.range 16).map _)[a]=((List.range 16).map _)[b] at e
   have ib:a<16:=by simpa [batch] using ha
   have kb:b<16:=by simpa [batch] using hb
   erw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range] at e
   exact Nat.ne_of_lt lt (compressInj big la lb la lb ib kb e).2
  ·intro x hx y hy eq
   obtain ⟨i,it,xi⟩:=batchMem.mp hx
   obtain ⟨m,hm,hy⟩:=List.mem_flatMap.mp hy
   obtain ⟨k,kt,yk⟩:=batchMem.mp hy
   exact diff m hm (compressInj big la lb (rest m hm).1 (rest m hm).2 it kt (xi.trans (eq.trans yk.symm))).1
noncomputable def hisL (s:Shape) (j:Nat) (xs:List (RT 1)):=used ((xs.map kind).map (token s j))
lemma recover {s j xs l} (inUse:l∈hisL s j xs):
  ∃T∈xs,∃t v,kind T=.out1 t∧locate j t=.line l v:=by
 obtain ⟨v,h⟩:=usedSpec.mp inUse
 obtain ⟨k,hk,eq⟩:=List.mem_map.mp h
 obtain ⟨T,hT,hkind⟩:=List.mem_map.mp hk
 cases k with
 | inside z=>
  simp only [token] at eq;split at eq<;>contradiction
 | out1 t=>
  simp only [token] at eq
  split at eq<;>cases eq
  rename_i found
  exact ⟨T,hT,t,v,hkind,found⟩
lemma linesFund {pre xs:List (RT 1)} {cut:RT 1} {s:Shape} {j:Nat}
  (big:4096≤j) (rep:NE.RepT cut s) (play:TL j (cut::xs))
  (allowed:ST1.Permit AM2 xs) (live:∀T∈xs,Alive pre T):
  16*(hisL s j xs).length≤peak j (Pool pre):=by
 let ls:=hisL s j xs
 have cutSize:OF.weight s≤j:=by rw [←NE.cost,←rep.1];exact play.1
 have witness (l:Line) (hl:l∈ls):
   l.a≤j∧l.b≤j∧∃v,j<v∧Alive pre (two (l.point v)):=by
  obtain ⟨T,hT,t,v,cl,loc⟩:=recover hl
  obtain ⟨_,f,g⟩:=rep1 (allowed T hT)
  rw [cl] at f g
  have av:Ava s (.out1 t):=fun e=>play.2.1 T hT (comp rep.2.1 (comp e g))
  obtain ⟨eq,la,lb,high⟩:=lineSpec loc (narrow cutSize av)
  exact ⟨la,lb,v,high,eq▸smA (live T hT) g⟩
 have both:=fun l (hl:l∈ls)=>And.intro (witness l hl).1 (witness l hl).2.1
 rw [←eligibleCount]
 apply countReserve _ _ _ (eligibleNodup big ls (usedNodup _) both)
 ·intro x hx;obtain ⟨l,hl,hb⟩:=List.mem_flatMap.mp hx
  obtain ⟨i,it,rfl⟩:=batchMem.mp hb
  exact compressedCost big l (both _ hl).1 (both _ hl).2 it
 ·intro x hx;obtain ⟨l,hl,hb⟩:=List.mem_flatMap.mp hx
  obtain ⟨i,it,rfl⟩:=batchMem.mp hb
  obtain ⟨v,tall,legal⟩:=(witness l hl).2.2
  exact smA legal ((TA.order _ _).mpr (compressedBelow big l tall it))
def clip (x:Tr) (k:Nat):Tr:=(min k x.1,min (k-x.1) x.2.1,k-x.1-x.2.1)
lemma clipSize (x:Tr) (k:Nat):degree (clip x k)=k:=by
 dsimp [clip,degree];omega
lemma clipBelow {x:Tr} {k:Nat} (size:k≤degree x):below (clip x k) x:=by
 dsimp [clip,degree,below,OQ.below] at *;omega
lemma sizeFund {pre:List (RT 1)} {T:RT 1} {j:Nat} (big:5≤j)
  (type:TFrks T) (later:j<T.n) (live:Alive pre T):
  j-4≤peak j (Pool pre):=by
 obtain ⟨t,rep⟩:=type
 let zs:=(List.range (j-4)).map (clip t)
 have nd:zs.Nodup:=by
  apply List.pairwise_iff_getElem.mpr
  intro i k hi hk lt eq
  change ((List.range (j-4)).map (clip t))[i]=((List.range (j-4)).map (clip t))[k] at eq
  have same:=congrArg degree eq
  simp [clipSize] at same;omega
 have n:=countReserve pre j zs nd (by
  intro x hx;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
  have:=List.mem_range.mp hi;rw [clipSize];omega) (by
  intro x hx;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
  have:=List.mem_range.mp hi
  have size:=rep.1.trans (TA.cost t)
  exact smA live (comp ((TA.order _ _).mpr (clipBelow (by omega))) rep.2.2))
 simpa [zs] using n
end FR1
section

namespace VFE -- VerifiedFinalExchange
open TR1 FL FC2 FR1 TA GE1
private lemma smallLog (j:Nat) (big:4096≤j):j+2≤2^(j/8):=by
 have aux (k:Nat):8*((k+8)+1)+2≤2^(k+8):=by
  induction k with
  | zero=>decide
  | succ k ih=>
   rw [show k+1+8=(k+8)+1 by omega,Nat.pow_succ];omega
 have h:=aux (j/8-8)
 have e:j/8-8+8=j/8:=by omega
 rw [e] at h
 omega
private lemma strictClock {j g l:Nat} (big:4096≤j) (large:j-4≤g) (many:16*l≤g):
  (j+2+(j+1)^3)*2^(j+1+l)<2^(j+g):=by
 have e:=smallLog j big
 have linear:j+2≤(j+2)^3:=calc
  j+2=(j+2)^1:=by simp
  _ ≤ (j+2)^3:=Nat.pow_le_pow_right (by omega) (by decide)
 have cubes:=Nat.pow_le_pow_left (by omega:j+1≤j+2) 3
 have bound:=Nat.pow_le_pow_left e 3
 rw [←Nat.pow_mul] at bound
 have est:j+2+(j+1)^3≤2^((j/8)*3+1):=by
  rw [Nat.pow_succ 2];omega
 have hi:=Nat.mul_le_mul_right (2^(j+1+l)) est
 rw [←Nat.pow_add] at hi
 exact Nat.lt_of_le_of_lt hi (Nat.pow_lt_pow_of_lt (by decide:1<2) (by omega))
def Ideal (T:RT 1):=∃U,NE.member U∧E T U
lemma lowerIdeal (x y:RT 1) (e:E x y) (hy:Ideal y):Ideal x:=by
 obtain ⟨U,m,f⟩:=hy
 exact ⟨U,m,comp e f⟩
lemma inIdeal (h:NE.member T):Ideal T:=⟨T,h,⟨NE.idEmb _⟩⟩
lemma outIdeal (h:TFrks T):¬Ideal T:=fun ⟨_,m,e⟩=>dis h m e
lemma identify {T:RT 1} (h:AM2 T) (hi:Ideal T):NE.member T:=
 h.resolve_left (fun ho=>outIdeal ho hi)
lemma OutsideEq:Out AM2 Ideal=TFrks:=by
 funext T;apply propext
 exact ⟨fun h=>h.1.resolve_right (fun m=>h.2 (inIdeal m)),fun h=>⟨Or.inl h,outIdeal h⟩⟩
lemma InsideEq:Inside AM2 Ideal=NE.member:=by
 funext T;apply propext
 exact ⟨fun h=>identify h.1 h.2,fun h=>⟨Or.inr h,inIdeal h⟩⟩
private lemma com {pre:List (RT 1)} {w j:Nat} (clock:j=w+pre.length)
  (preOk:TL w pre) (preOut:ST1.Permit TFrks pre) (big:2≤j):
  2^(j+peak j (Pool pre))≤w+peak w AM2:=by
 let g:=peak j (Pool pre)
 obtain ⟨tail,play,inside,len⟩:=(peakS j (Pool pre)).1
 have full:TL w (pre++tail):=
  DE.join preOk (clock▸play) (fun p hp z hz=>(inside z hz).2 p hp)
 have types:ST1.Permit TFrks (pre++tail):=by
  intro T h;exact (List.mem_append.mp h).elim (preOut T) (fun hx=>(inside T hx).1)
 have endClock:w+(pre++tail).length=j+g:=by simp [List.length_append,clock,g,len,Nat.add_assoc]
 obtain ⟨pristine,legal,permit,optimal⟩:=(peakS (j+g) NE.member).1
 have clockOne:=nextOne (z:=j+g) (by omega)
 have best:=(peakS w AM2).2 ((pre++tail)++pristine)
  (DE.join full (endClock▸legal) (fun x hx y hy=>dis (types x hx) (permit y hy)))
  (fun x hx=>(List.mem_append.mp hx).elim (fun h=>Or.inl (types x h)) (fun h=>Or.inr (permit x h)))
 rw [List.length_append,optimal] at best
 change 2^(j+g)≤_
 omega
lemma aff1 (w:Nat) (big:4096≤w):Aff w AM2 Ideal:=by
 intro pre cut rest valid perm optimal out1 first late inRest other
 let j:=w+pre.length
 have jbig:4096≤j:=by dsimp [j];omega
 obtain ⟨preOk,phase,cross⟩:=splitL valid
 have permitPre (x) (hx:x∈pre):=perm x (List.mem_append_left _ hx)
 have permitCut:=perm cut (List.mem_append_right _ (by simp))
 have permitRest:ST1.Permit AM2 rest:=fun x hx=>
  perm x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
 have intact:∀x∈rest,Alive pre x:=fun x hx p hp=>cross p hp x (List.mem_cons_of_mem _ hx)
 have nativeCut:=identify permitCut first
 obtain ⟨s,rep⟩:=nativeCut
 let ls:=hisL s j rest
 let g:=peak j (Pool pre)
 have nativeBound:=nativeCover rep phase permitRest
 change j+1+rest.length+1≤(j+2+(j+1)^3)*2^(j+1+ls.length) at nativeBound
 have cost:=linesFund jbig rep phase permitRest intact
 change 16*ls.length≤g at cost
 apply Nat.le_of_not_gt;intro huge
 have type:=(permitRest late inRest).resolve_right (fun m=>other (inIdeal m))
 have funds:=sizeFund (by omega:5≤j) type huge (intact late inRest)
 change j-4≤g at funds
 have strict:=strictClock jbig funds cost
 have rival:=com (pre:=pre) (j:=j) rfl preOk (fun T h=>
  (permitPre T h).resolve_right (fun m=>out1 T h (inIdeal m))) (by omega)
 change 2^(j+g)≤w+peak w AM2 at rival
 simp only [List.length_append,List.length_cons] at optimal
 have endEq:w+peak w AM2=j+1+rest.length:=by dsimp [j];omega
 omega
lemma finalExchange (w:Nat) (big:4096≤w):TA.FinE w:=by
 have h:=factor AM2 Ideal lowerIdeal (aff1 w big)
 rw [OutsideEq,InsideEq] at h
 exact h
end VFE
end

namespace DR -- DecimalReduction
open GE1 TA
lemma magnitude:4096≤CR1.tower 250:=by
 have lower:=TR.grow 249
 have exp:12≤CR1.tower 249:=by omega
 have step (n:Nat) (h:12≤CR1.tower n):4096≤CR1.tower (n+1):=by
  change 2^12≤2^(CR1.tower n)
  exact Nat.pow_le_pow_right (by decide:0<2) h
 rw [show 250=249+1 by decide]
 exact step 249 exp
end DR
section

namespace FA1 -- FiniteAbsorption
open TR1 ST1 GE1 FC3
private lemma memberSize {t q} {xs:List (RT q)} (valid:TL t xs):
  ∀x∈xs,x.n≤t+xs.length:=by
 induction xs generalizing t with
 | nil=>simp
 | cons x xs ih=>
  intro y hy
  rcases List.mem_cons.mp hy with rfl | mem
  ·have:=valid.1;simp;omega
  ·have:=ih valid.2.2 _ mem;simp;omega
lemma oversized {q:Nat} (hq:2≤q) {c:Fin q} {pre rest:List (RT q)} {y S:RT q}
  (valid:TL 2 (pre++y::rest)) (allowed:∀T∈pre,¬Pure c T)
  (cut:Pure c y) (earlier:∀k,k≠c→∃T∈pre,Pure k T)
  (palette:q≤pre.length+1) (late:S∈rest) (out:¬Pure c S) (big:2+pre.length<S.n):
  2+(pre++y::rest).length≤W c+peak (W c) (fun _:RT 1=>True):=by
 classical
 let j:=2+pre.length
 let J:=max 64 j
 have large:64≤J:=Nat.le_max_left ..
 have upper:j≤J:=Nat.le_max_right ..
 obtain ⟨prior,post,cross⟩:=splitL valid
 have dbl:=FF.doubled prior allowed
  (fun T ht=>cross T ht S (List.mem_cons_of_mem _ late)) out (Nat.le_of_lt big)
 have fund:=FF.funded c hq
 have mag:=DR.magnitude
 have pay:2*J≤W c:=by dsimp [J,j];omega
 have witnesses (k:Fin q):∃P,(P∈pre∨P=y)∧Pure k P:=by
  by_cases eq:k=c
  ·subst k;exact ⟨y,Or.inr rfl,cut⟩
  ·obtain ⟨P,hp,col⟩:=earlier k eq
   exact ⟨P,Or.inl hp,col⟩
 let p (k:Fin q):=(witnesses k).choose
 have cert (k:Fin q):=(witnesses k).choose_spec
 have pure:∀k v,(p k).col1 v=k:=fun k=>(cert k).2
 have dims:∀k,(p k).n≤J:=by
  intro k
  rcases (cert k).1 with hp|he
  ·exact Nat.le_trans (memberSize prior _ hp) upper
  ·change (p k).n≤J
   change p k=y at he
   rw [he];exact Nat.le_trans post.1 upper
 have avoids:∀T∈rest,∀k,¬Nonempty (EmbT (p k) T):=by
  intro T ht k
  rcases (cert k).1 with hp|he
  ·exact cross (p k) hp T (List.mem_cons_of_mem _ ht)
  ·change p k=y at he;rw [he];exact post.2.1 T ht
 have colors:q≤J:=Nat.le_trans (by dsimp [j];omega:q≤j) upper
 obtain ⟨warm,warmLegal,clock,star⟩:=FW.warmup large upper pay
 obtain ⟨ys,legal,count,omits⟩:=FW.replay large colors p pure dims rest post.2.2 avoids
 have combined:=DE.join warmLegal (relax legal clock) (by
  intro a ha b hb cmp
  obtain ⟨f⟩:=star a ha
  obtain ⟨g⟩:=cmp
  exact omits b hb ⟨g.comp f⟩)
 have cap:=(peakS (W c) (fun _:RT 1=>True)).2 _ combined (fun _ _=>trivial)
 have pos:1≤FW.mult1 J:=Nat.pow_pos (show 0<J+3 by omega)
 have hj:=Nat.mul_le_mul_right (j+2) pos
 have hr:=Nat.mul_le_mul_right rest.length pos
 simp only [Nat.one_mul] at hj hr
 simp only [List.length_append,List.length_cons] at cap ⊢
 dsimp [j] at hj;omega
lemma global (q:Nat) (hq:2≤q):
  ∃c:Fin q,TREE (q+1)+1=W c+peak (W c) (fun _:RT 1=>True):=by
 classical
 obtain ⟨xs,valid,_,count⟩:=(peakS 2 (fun _:RT q=>True)).1
 suffices bound:∃c:Fin q,2+xs.length≤W c+peak (W c) (fun _:RT 1=>True) by
  obtain ⟨c,hi⟩:=bound
  refine ⟨c,?_⟩
  rw [OE.exactOpening]
  have lo:=FF.protect c
  omega
 obtain ⟨c,pre,y,rest,rfl,cut,allowed,prior,width⟩:=
  FC3.maximumOrientation (by omega:0<q) valid count
 refine ⟨c,?_⟩
 by_cases fits:∀T∈rest,¬Pure c T→T.n≤2+pre.length
 ·exact FF.cheap valid allowed cut fits
 ·obtain ⟨T,h⟩:=Classical.not_forall.mp fits
  obtain ⟨here,h⟩:=Classical.not_imp.mp h
  obtain ⟨out1,tooBig⟩:=Classical.not_imp.mp h
  exact oversized hq valid allowed cut prior width here out1 (by omega)
end FA1
end

namespace NG -- NativeGraft
open ST1
open NB (Adr adr adrMem addM adrI number numS real gft atArm)
open BN (top)
abbrev RT:=NB.RT
lemma identity (p:Pt q):Below p p:=⟨⟨id,fun h=>h,fun _ _ h=>h,fun _=>rfl,fun _ _=>rfl⟩⟩
lemma comp {p r s:Pt q} (a:Below p r) (b:Below r s):Below p s:=by
 obtain ⟨f⟩:=a;obtain ⟨g⟩:=b
 exact ⟨⟨g.f ∘ f.f,fun h=>g.region (f.region h),fun hx hy eq=>f.inj hx hy (g.inj (f.region hx) (f.region hy) eq),
  fun h=>(g.col1 (f.region h)).trans (f.col1 h),
  fun hx hy=>(congrArg g.f (f.inf hx hy)).trans (g.inf (f.region hx) (f.region hy))⟩⟩
lemma anc {T:RT q} {a b:Fin T.nodes.length}:
  Anc (real T) a b↔adr T a <+:adr T b:=by
 change (real T).meet a b=a↔_
 rw [←NB.meetPrefix]
 exact ⟨fun e=>(addM T a b).symm.trans (congrArg (adr T) e),
  fun e=>adrI T ((addM T a b).trans e)⟩
lemma rooA (T:RT q):adr T (top (real T)).root=[]:=by
 let named:=number T [] T.root
 have h:=anc.mp (NA.above (real T) named)
 change adr T (top (real T)).root <+:adr T named at h
 rw [show adr T named=[] from numS ..] at h
 simpa using h
private lemma shortPrefix {s:Adr} {x:Nat} (h:s <+:[x]):s=[]∨s=[x]:=by
 rcases h with ⟨u,eq⟩
 cases s with
 | nil=>exact Or.inl rfl
 | cons a as=>
  have head:=(List.cons.inj eq).1;have tail:=(List.cons.inj eq).2
  have empty:=List.append_eq_nil_iff.mp tail
  subst a;exact Or.inr (congrArg (x::·) empty.1)
noncomputable def child (c:Fin q) (kids:Fin n→RT q) (i:Fin n):Br (top (real (gft c kids))):=by
 let G:=gft c kids
 have mem:[i.val]∈G.nodes:=(atArm c kids i []).mpr (kids i).root
 let x:=number G [i.val] mem
 have name:adr G x=[i.val]:=numS ..
 refine ⟨x,NA.above _ _,?_,?_⟩
 ·intro eq;have:=congrArg (adr G) eq;rw [rooA,name] at this;contradiction
 ·intro j _ jx
  obtain sub:=anc.mp jx;rw [name] at sub
  rcases shortPrefix sub with nil|one
  ·exact Or.inl (adrI G ((rooA G).trans nil.symm))
  ·exact Or.inr (adrI G (one.trans name.symm))
lemma chiA (c:Fin q) (kids:Fin n→RT q) (i:Fin n):
  adr (gft c kids) (child c kids i).val=[i.val]:=numS _ _ ((atArm c kids i []).mpr (kids i).root)
lemma childInj (c:Fin q) (ks:Fin n→RT q) {i j:Fin n} (e:child c ks i=child c ks j):i=j:=by
 have v:=congrArg (fun b:Br (top (real (gft c ks)))=>adr (gft c ks) b.val) e
 simp only [chiA] at v
 exact Fin.ext (List.cons.inj v).1
lemma childOnto (c:Fin q) (ks:Fin n→RT q) (b:Br (top (real (gft c ks)))):
  ∃i,child c ks i=b:=by
 let G:=gft c ks
 cases a:adr G b.val with
 | nil=>exact (b.property.2.1 (adrI G ((rooA G).trans a.symm))).elim
 | cons k u=>
  have mem:NB.At G [] (k::u):=a▸adrMem G b.val
  let v:NB.Br G []:=⟨k,NB.first mem⟩
  let i:Fin n:=NB.indexOf v
  have ha:Anc (real G) (child c ks i).val b.val:=by
   apply anc.mpr;rw [chiA,a];exact ⟨u,rfl⟩
  exact ⟨i,Subtype.ext (uniqBr (child c ks i).property b.property ha (refl _))⟩
noncomputable def unc {c:Fin q} {ks:Fin n→RT q}
  (b:Br (top (real (gft c ks)))):Fin n:=(childOnto c ks b).choose
lemma kidUnkid {c:Fin q} {ks:Fin n→RT q} (b:Br (top (real (gft c ks)))):
  child c ks (unc b)=b:=(childOnto c ks b).choose_spec
private noncomputable def insert (c:Fin q) (ks:Fin n→RT q) (i:Fin n):
  TR1.EmbT (real (ks i)) (real (gft c ks)):=by
 let T:=ks i;let G:=gft c ks
 let f (x:Fin T.nodes.length):=number G (i.val::adr T x) ((atArm c ks i _).mpr (adrMem _ x))
 have name (x):adr G (f x)=i.val::adr T x:=numS ..
 refine ⟨f,fun {x y} eq=>adrI T (List.cons.inj ((name x).symm.trans ((congrArg (adr G) eq).trans (name y)))).2,?_,?_⟩
 ·intro x;change G.col1 (adr G (f x))=T.col1 (adr T x)
  erw [name];exact NB.labelArm c ks i _
 ·intro x y;apply adrI G;erw [name,addM,addM,name,name,NB.same]
private lemma insertAddress (c:Fin q) (ks:Fin n→RT q) (i:Fin n) (x:Fin (ks i).nodes.length):
  adr (gft c ks) ((insert c ks i).f x)=i.val::adr (ks i) x:=numS _ _ ((atArm c ks i _).mpr (adrMem _ x))
lemma chiM (c:Fin q) (ks:Fin n→RT q) (i:Fin n):
  let dst:=pt1 (top (real (gft c ks))) (child c ks i)
  Below (top (real (ks i))) dst∧Below dst (top (real (ks i))):=by
 classical
 let T:=ks i;let G:=gft c ks;let dst:=pt1 (top (real G)) (child c ks i)
 let f:=insert c ks i
 have range (x:Fin G.nodes.length) (hx:Anc (real G) dst.root x):∃y,f.f y=x:=by
  obtain ⟨tail,eq⟩:=anc.mp hx
  change adr G (child c ks i).val++tail=adr G x at eq;rw [chiA] at eq
  have mem:NB.At G [i.val] tail:=by change [i.val]++tail∈G.nodes;rw [eq];exact adrMem G x
  have good:tail∈T.nodes:=(atArm c ks i tail).mp mem
  refine ⟨number T tail good,adrI G ?_⟩
  rw [insertAddress,numS];exact eq
 let g (x:Fin G.nodes.length):=
  if h:Anc (real G) dst.root x then (range x h).choose else (top (real T)).root
 have section_ {x} (hx:Anc (real G) dst.root x):f.f (g x)=x:=by
  dsimp [g];rw [dif_pos hx];exact (range _ hx).choose_spec
 constructor
 ·exact ⟨⟨f.f,fun {x} _=>anc.mpr (by
   change adr (gft c ks) (child c ks i).val <+:adr (gft c ks) ((insert c ks i).f x)
   erw [chiA,insertAddress];exact ⟨adr T x,rfl⟩),fun _ _ eq=>f.inj eq,
   fun _=>f.label _,fun _ _=>f.infimum _ _⟩⟩
 ·refine ⟨⟨g,fun _=>NA.above ..,fun hx hy eq=>(section_ hx).symm.trans
   ((congrArg f.f eq).trans (section_ hy)),?_,?_⟩⟩
  ·intro x hx;exact (f.label (g x)).symm.trans (congrArg (real G).col1 (section_ hx))
  ·intro x y hx hy;apply f.inj
   exact (section_ (glb hx hy)).trans ((f.infimum (g x) (g y)).trans (by rw [section_ hx,section_ hy])).symm
lemma assign {c:Fin q} {ks:Fin n→RT q} {t:Pt q} (lab:c=t.tree.col1 t.root)
  (g:Fin n→Br t) (inj:∀i j,g i=g j→ i=j)
  (below:∀i,Below (top (real (ks i))) (pt1 t (g i))):Below (top (real (gft c ks))) t:=by
 apply glue (g:=fun b=>g (unc b))
 ·change (gft c ks).col1 (adr (gft c ks) (top (real (gft c ks))).root)=_;rw [rooA];exact lab
 ·intro i j eq;have s:=inj _ _ eq
  exact (kidUnkid i).symm.trans ((congrArg (child c ks) s).trans (kidUnkid j))
 ·intro b;have src:=(chiM c ks (unc b)).2;rw [kidUnkid] at src
  exact comp src (below _)
end NG
section

namespace NC -- NativeCharts
open NB NC2 CM
inductive Form where
 | node (run leaves edges:Nat) (kids:List Form)
def arms (leaves edges:Nat) (kids:List MT):=
 List.replicate leaves leaf ++ List.replicate edges SF.edgeT ++ kids
def base (leaves edges:Nat) (kids:List MT):=gft 0 (arms leaves edges kids).get
def build:Form→MT
 | .node k l e kids=>MR1.stem k (base l e (kids.map build))
def WFm:Form→Prop
 | .node _ l e kids=>l+e+kids.length≠1∧∀f∈kids,WFm f
def size:Form→Nat
 | .node _ _ _ kids=>1+(kids.map size).sum
def height:Form→Nat
 | .node _ _ _ kids=>1+(kids.map height).foldl max 0
def xyz:Form→List Nat
 | .node k l e kids=>[k,l,e]++kids.flatMap xyz
def raise:Form→Form
 | .node k l e kids=>.node (k+1) l e kids
lemma buildRaise (f:Form):build (raise f)=MR1.unary (build f):=by cases f<;>simp only [raise,build,MR1.stem]
lemma wfRaise (f:Form):WFm (raise f)↔WFm f:=by cases f<;>simp only [raise,WFm]
lemma heightRaise (f:Form):height (raise f)=height f:=by cases f<;>simp only [raise,height]
end NC
end

namespace CB -- ChartBranches
open ST1 NC1 BS2
open NG (comp)
open NB (real Ent)
open NC2 (MT leaf)
open BN (top)
open SF (uniform Ideal edgeT cherry path3)
lemma region (p:Pt q) (x:V p.tree) (under:Anc p.tree p.root x):
  Below (⟨p.tree,x⟩:Pt q) p:=
 ⟨⟨id,fun h=>trans under h,fun _ _ eq=>eq,fun _=>rfl,fun _ _=>rfl⟩⟩
lemma leafIn (p:TP):Below (top (real leaf)) p:=by
 apply NG.assign (n:=0) (ks:=Fin.elim0) (Subsingleton.elim _ _) Fin.elim0
 ·intro i;exact i.elim0
 ·intro i;exact i.elim0
lemma leafOut (p:TP) (empty:(brs p).length=0):Below p (top (real leaf)):=by
 have impossible (i:Br p):False:=by have:=(index p i).isLt;omega
 apply glue (Subsingleton.elim _ _) (fun i=>(impossible i).elim)
 ·intro i;exact (impossible i).elim
 ·intro i;exact (impossible i).elim
lemma edgesIn (p:TP) (nonempty:0<(brs p).length):Below (top (real edgeT)) p:=by
 let j:=(brs p).get ⟨0,nonempty⟩
 apply NG.assign (n:=1) (ks:=fun _=>leaf) (Subsingleton.elim _ _) (fun _=>j)
 ·exact fun i k _=>Subsingleton.elim _ _
 ·exact fun _=>leafIn _
def multi (p:TP):=2≤(brs p).length
lemma cherryIn (p:TP) (many:multi p):Below (top (real cherry)) p:=by
 let ix (i:Fin 2):Fin (brs p).length:=⟨i.val,Nat.lt_of_lt_of_le i.isLt many⟩
 apply NG.assign (ks:=CM.paiK leaf leaf) (Subsingleton.elim _ _)
  (fun i=>(brs p).get (ix i))
 ·intro i j eq
  exact Fin.ext (congrArg (fun z:Fin (brs p).length=>z.val) (getInj (brND p) eq))
 ·intro i;unfold CM.paiK;split<;>exact leafIn _
lemma pathIn {p:TP} (j:Br p) (next:0<(brs (pt1 p j)).length):
  Below (top (real path3)) p:=by
 apply NG.assign (n:=1) (ks:=fun _=>edgeT) (Subsingleton.elim _ _) (fun _=>j)
 ·exact fun i k _=>Subsingleton.elim _ _
 ·exact fun _=>edgesIn _ next
lemma bigObstruction (p:TP) (big:3≤ mass p):
  Below (top (real cherry)) p∨Below (top (real path3)) p:=by
 have split:=NC1.split p
 cases l:brs p with
 | nil=>simp [l] at split;omega
 | cons j rest=>
  cases rest with
  | nil=>
   right;apply pathIn j
   apply Nat.lt_of_not_ge;intro z
   have eq:brs (pt1 p j)=[]:=List.length_eq_zero_iff.mp (by omega)
   have inner:=NC1.split (pt1 p j)
   simp [eq] at inner
   simp [l,inner] at split;omega
  | cons k more=>left;apply cherryIn;simp [multi,l]
noncomputable def rich (Q:MT) (p:TP):=by
 classical exact (brs p).filter (fun i=>decide (Below (top (real Q)) (pt1 p i)))
lemma richMem (Q:MT) (p:TP) (i:Br p):
  i∈rich Q p↔Below (top (real Q)) (pt1 p i):=by classical simp [rich,inBr]
lemma richBound {cut:TR1.RT 1} {Q:MT} (inIdeal:Ideal Q cut) {v:Nat}
  (fits:cut.n≤v) (p:TP) (survives:¬Below (top cut) p):(rich Q p).length<v:=by
 classical
 apply Nat.lt_of_not_ge;intro enough
 obtain ⟨n,emb⟩:=inIdeal
 have orig:=BN.whole.mpr emb
 let ls:=rich Q p
 have nd:ls.Nodup:=(brND p).filter _
 have srcSize:(brs (top cut)).length≤v:=by
  have a:=atMost (top cut);rw [NC1.full] at a;omega
 let at_ (i:Fin ls.length):=ls.get i
 have carries (i:Fin ls.length):Below (top (real Q)) (pt1 p (at_ i)):=
  (richMem _ _ _).mp (ls.get_mem i)
 let armBack (j:Br (top (real (uniform Q n)))):
   Below (pt1 (top (real (uniform Q n))) j) (top (real Q)):=by
  have map:=(NG.chiM 0 (fun _:Fin n=>Q) (NG.unc j)).2
  erw [NG.kidUnkid] at map;exact map
 apply survives
 rcases (matchDive ..).mp orig with ⟨_,g,_,sub⟩|⟨j,d⟩
 ·let ix (i:Br (top cut)):Fin ls.length:=
   ⟨(index (top cut) i).val,Nat.lt_of_lt_of_le (index _ i).isLt (Nat.le_trans srcSize enough)⟩
  apply glue (Subsingleton.elim _ _) (fun i=>at_ (ix i))
  ·intro i k eq
   exact BC1.indexInj _ (congrArg (fun u:Fin ls.length=>u.val) (getInj nd eq))
  ·exact fun i=>comp (comp (sub i) (armBack (g i))) (carries (ix i))
 ·have exists_:0<ls.length:=Nat.lt_of_lt_of_le cut.nonempty (Nat.le_trans fits enough)
  let k:Fin ls.length:=⟨0,exists_⟩
  apply (matchDive ..).mpr;right
  exact ⟨at_ k,comp (comp d (armBack j)) (carries k)⟩
noncomputable def exc (p:TP):=(brs p).filter (fun i=>decide (3≤ mass (pt1 p i)))
lemma excM (p:TP) (i:Br p):i∈exc p↔3≤ mass (pt1 p i):=by
 simp [exc,inBr]
lemma exceptionalBound (p:TP) {v:Nat} (c r:TR1.RT 1)
  (cf:c.n≤v) (rf:r.n≤v) (ci:Ideal cherry c) (ri:Ideal path3 r)
  (ca:¬Below (top c) p) (ra:¬Below (top r) p):(exc p).length<2*v:=by
 have bound:=count (ys:=rich cherry p++rich path3 p) ((brND p).filter _:
  (exc p).Nodup) (by
   intro i hi
   rcases bigObstruction (pt1 p i) ((excM _ _).mp hi) with a|b
   ·exact List.mem_append_left _ ((richMem _ _ _).mpr a)
   ·exact List.mem_append_right _ ((richMem _ _ _).mpr b))
 have a:=richBound ci cf p ca;have b:=richBound ri rf p ra
 change (exc p).length≤(rich cherry p++rich path3 p).length at bound
 rw [List.length_append] at bound;omega
end CB
section

namespace NCE -- NativeChartExtraction
open ST1 NC1 BS2 NC CB
open NG (comp identity)
open NB (real gft)
open NC2 (MT leaf)
open BN (top)
open SF (edgeT)
lemma massMono {s t:Pt q} (h:Below s t):mass s≤ mass t:=by
 classical
 obtain ⟨f⟩:=h
 let source (i:Fin (mass s)):=(ver s).get i
 have below (i):Anc s.tree s.root (source i):=(sits _ _).mp ((ver s).get_mem i)
 have exists_ (i):=List.get_of_mem ((sits t _).mpr (f.region (below i)))
 let target (i:Fin (mass s)):=(exists_ i).choose
 have get (i):(ver t).get (target i)=f.f (source i):=(exists_ i).choose_spec
 exact finInj target (fun i j e=>getInj (verN _) (f.inj (below i) (below j)
  ((get i).symm.trans ((congrArg (ver t).get e).trans (get j)))))
def Iso (p t:TP):=Below p t∧Below t p
lemma isoMass {p t:TP} (h:Iso p t):mass p=mass t:=Nat.le_antisymm (massMono h.1) (massMono h.2)
def lisG (ks:List MT):=gft 0 ks.get
lemma graftIso (p:TP) (ds:List (Br p)) (ks:List MT)
  (same:ks.length=ds.length) (nd:ds.Nodup) (all:∀i,i∈ds)
  (each:∀i:Fin ks.length,Iso (pt1 p (ds.get (i.cast same))) (top (real (ks.get i)))):
  Iso p (top (real (lisG ks))):=by
 let ix (i:Br p):Fin ks.length:=(List.get_of_mem (all i)).choose.cast same.symm
 have sect (i:Br p):ds.get ((ix i).cast same)=i:=(List.get_of_mem (all i)).choose_spec
 constructor
 ·apply glue (Subsingleton.elim _ _) (fun i=>NG.child 0 ks.get (ix i))
  ·intro i j eq;have u:=NG.childInj 0 ks.get eq
   exact (sect i).symm.trans ((congrArg (fun k:Fin ks.length=>ds.get (k.cast same)) u).trans (sect j))
  ·intro i;have a:=(each (ix i)).1;rw [sect] at a
   exact comp a (NG.chiM 0 ks.get (ix i)).1
 ·apply NG.assign (Subsingleton.elim _ _) (fun i=>ds.get (i.cast same))
  ·intro i j eq;exact Fin.ext (congrArg (fun k:Fin ds.length=>k.val) (getInj nd eq))
  ·exact fun i=>(each i).2
lemma unaryList (a:MT):lisG [a]=MR1.unary a:=by
 unfold lisG MR1.unary
 congr 1
 funext i
 change Fin 1 at i
 have h:i=(0:Fin 1):=Subsingleton.elim _ _
 subst i;rfl
lemma unaryIso (p:TP) {j:Br p} (only:brs p=[j]) {a:MT}
  (ch:Iso (pt1 p j) (top (real a))):Iso p (top (real (MR1.unary a))):=by
 rw [←unaryList]
 apply graftIso p [j] [a] rfl (by simp) (fun i=>only▸inBr p i)
 intro i;change Fin 1 at i;have e:i=(0:Fin 1):=Subsingleton.elim _ _
 subst i;exact ch
lemma leafIso (p:TP) (size:mass p=1):Iso p (top (real leaf)):=by
 have a:=atMost p;exact ⟨leafOut p (by omega),leafIn p⟩
lemma edgeIso (p:TP) (size:mass p=2):Iso p (top (real edgeT)):=by
 have b:=atMost p;have s:=NC1.split p
 cases h:brs p with
 | nil=>simp [h] at s;omega
 | cons j r=>
  have emp:r=[]:=by apply List.length_eq_zero_iff.mp;simp [h] at b;omega
  subst r
  apply unaryIso p h
  apply leafIso
  simp [h] at s;omega
noncomputable def small (p:TP) (n:Nat):=
 (brs p).filter (fun i=>decide (mass (pt1 p i)=n))
lemma smallMem (p:TP) (n:Nat) (i:Br p):i∈small p n↔mass (pt1 p i)=n:=by
 simp [small,inBr]
noncomputable def ordered (p:TP):=small p 1 ++ small p 2 ++ exc p
lemma orderAll (p:TP) (i:Br p):i∈ordered p:=by
 have h:=positive (pt1 p i)
 simp [ordered,smallMem,excM];omega
lemma orderNodup (p:TP):(ordered p).Nodup:=by
 unfold ordered List.Nodup
 rw [List.pairwise_append,List.pairwise_append]
 have n1:(small p 1).Nodup:=(brND p).filter _
 have n2:(small p 2).Nodup:=(brND p).filter _
 have n3:(exc p).Nodup:=(brND p).filter _
 refine ⟨⟨n1,n2,?_⟩,n3,?_⟩
 ·intro i hi j hj eq;subst j
  have a:=(smallMem _ _ _).mp hi;have b:=(smallMem _ _ _).mp hj;omega
 ·intro i hi j hj eq;subst j
  have c:=(excM _ _).mp hj
  rcases List.mem_append.mp hi with a|b
  ·have:=(smallMem _ _ _).mp a;omega
  ·have:=(smallMem _ _ _).mp b;omega
lemma orderLen (p:TP):(small p 1).length+(small p 2).length+(exc p).length=(brs p).length:=by
 have a:=count (orderNodup p) (fun i _=>inBr p i)
 have b:=count (brND p) (fun i _=>orderAll p i)
 simpa [ordered,Nat.add_assoc] using Nat.le_antisymm a b
noncomputable def des1 (p:TP):Form:=
 match brs p with
 | [j]=>raise (des1 (pt1 p j))
 | _=>.node 0 (small p 1).length (small p 2).length ((exc p).map (fun i=>des1 (pt1 p i)))
termination_by mass p
decreasing_by all_goals apply sma
private lemma repeatMap {xs:List α} {f:α→β} {z:β} (h:∀x∈xs,f x=z):
  xs.map f=List.replicate xs.length z:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
  rw [List.map_cons,h x (by simp),ih (fun _ m=>h _ (List.mem_cons_of_mem _ m))]
  rfl
private noncomputable def repr (p:TP) (i:Br p):MT:=
 if mass (pt1 p i)=1 then leaf else if mass (pt1 p i)=2 then edgeT else build (des1 (pt1 p i))
private lemma mapOrder (p:TP):(ordered p).map (repr p)=
  arms (small p 1).length (small p 2).length ((exc p).map (fun i=>build (des1 (pt1 p i)))):=by
 unfold ordered arms
 simp only [List.map_append]
 have a:(small p 1).map (repr p)=List.replicate (small p 1).length leaf:=by
  apply repeatMap;intro i hi;simp [repr,(smallMem _ _ _).mp hi]
 have b:(small p 2).map (repr p)=List.replicate (small p 2).length edgeT:=by
  apply repeatMap;intro i hi;simp [repr,(smallMem _ _ _).mp hi]
 rw [a,b]
 apply congrArg (fun xs=>List.replicate (small p 1).length leaf ++ List.replicate (small p 2).length edgeT ++ xs)
 apply List.map_congr_left;intro i hi;have h:=(excM _ _).mp hi
 simp [repr,show mass (pt1 p i)≠1 by omega,show mass (pt1 p i)≠2 by omega]
lemma des2 (p:TP):Iso p (top (real (build (des1 p))))∧WFm (des1 p):=by
 rw [des1]
 split
 ·rename_i j h
  have ih:=des2 (pt1 p j)
  exact ⟨buildRaise _▸unaryIso p h ih.1,(wfRaise _).mpr ih.2⟩
 ·rename_i h
  have actual:Iso p (top (real (lisG ((ordered p).map (repr p))))):=by
   apply graftIso _ _ _ (List.length_map _) (orderNodup p) (orderAll p)
   intro i
   simp only [List.get_eq_getElem,List.getElem_map]
   let j:=(ordered p)[i.val]'(by simpa using i.isLt)
   change Iso (pt1 p j) (top (real (repr p j)))
   unfold repr
   split
   ·exact leafIso _ ‹_›
   ·split
    ·exact edgeIso _ ‹_›
    ·exact (des2 (pt1 p j)).1
  rw [mapOrder] at actual
  constructor
  ·rw [build]
   change Iso p (top (real (lisG (arms (small p 1).length (small p 2).length (((exc p).map (fun i=>des1 (pt1 p i))).map build)))))
   have e:((exc p).map (fun i=>des1 (pt1 p i))).map build =
     (exc p).map (fun i=>build (des1 (pt1 p i))):=List.map_map
   rw [e];exact actual
  ·rw [WFm];constructor
   ·rw [List.length_map,orderLen];intro eq
    obtain ⟨j,hj⟩:=List.length_eq_one_iff.mp eq
    exact h j hj
   ·intro f hf;rcases List.mem_map.mp hf with ⟨j,_,rfl⟩
    exact (des2 (pt1 p j)).2
termination_by mass p
decreasing_by all_goals apply sma
lemma nodeCount (p:TP):(build (des1 p)).nodes.length=mass p:=by
 have h:=(isoMass (des2 p).1).symm
 change mass (top (real (build (des1 p))))=_ at h
 exact (NC1.full _).symm.trans h
end NCE
end

namespace CL1 -- CombLevels
open TR1 FL TA
open CT (Tr)
open OF (Shape)
structure Word where
 initial:Nat
 runs:List Nat
 deriving DecidableEq
def xyz (s:Word):=s.initial::s.runs
def forks (s:Word):=s.runs.length
def weight (s:Word):=1+s.initial+s.runs.sum+2*forks s
def let1 (s:Word):=CC1.spine s.initial s.runs
def num1 (s:Word):=CR1.word s.initial s.runs
noncomputable def tree (s:Word):=NB.real (NC2.tree (let1 s))
lemma native (s t:Word):
  E (tree s) (tree t)↔CF.native (num1 s) (num1 t)=true:=by
 unfold E tree let1 num1;rw [NC2.natW,CC1.spW,CC1.spW]
lemma cost (s:Word):(tree s).n=weight s:=by
 change (NC2.tree _).nodes.length=_
 rw [NC2.sizeTree,let1,CC1.spW]
 exact CR1.wordCost _ _
lemma forkMono {s t:Word} (e:E (tree s) (tree t)):forks s≤forks t:=by
 have h:=(native s t).mp e;rw [←CF.gree] at h
 simpa [num1,CR1.word,CR1.tallOnes,CR1.talS,forks] using CR1.countBound h
lemma cooO {s t:Word} (h:forks s=forks t):
  E (tree s) (tree t)↔CR1.fits (xyz s) (xyz t):=by
 rw [native,←CF.gree]
 exact ⟨CR1.runR h,fun cmp=>CR1.runsGraft cmp.1 cmp.2⟩
def RepT (T:RT 1) (s:Word):=T.n=weight s∧E T (tree s)∧E (tree s) T
def Full (T:RT 1):=∃s,RepT T s
def TM (T:RT 1):=∃s,RepT T s∧3≤forks s
lemma can1 (s:Word):RepT (tree s) s:=
 ⟨cost s,⟨NE.idEmb _⟩,⟨NE.idEmb _⟩⟩
def read:List Bool→Word
 | []=>⟨0,[]⟩
 | false::xs=>⟨(read xs).initial+1,(read xs).runs⟩
 | true::xs=>⟨0,xyz (read xs)⟩
lemma reconstruct (xs:List Bool):let1 (read xs)=xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
  cases x<;>simp [read,let1,xyz,CC1.spine,List.replicate_succ,List.flatMap_cons] at ih ⊢<;>exact ih
lemma allWords (T:RT 1):Full T↔∃xs:List Bool,
  let U:=NB.real (NC2.tree xs)
  T.n=U.n∧E T U∧E U T:=by
 constructor
 ·rintro ⟨s,size,a,b⟩;exact ⟨let1 s,size.trans (cost s).symm,a,b⟩
 ·rintro ⟨xs,size,a,b⟩;refine ⟨read xs,?_,?_,?_⟩
  ·rw [←cost];simpa only [tree,reconstruct] using size
  ·simpa only [tree,reconstruct] using a
  ·simpa only [tree,reconstruct] using b
def single:Shape→Word
 | .path a=>⟨a,[]⟩
 | .fork a b=>⟨a,[b]⟩
def double (t:Tr):Word:=⟨t.1,[t.2.1,t.2.2]⟩
lemma oneN (s:Shape):tree (single s)=NE.rea1 s:=by
 unfold tree NE.rea1
 cases s<;>simp [let1,single,CC1.spine,NE.let1]
lemma doubleNative (t:Tr):tree (double t)=two t:=rfl
lemma smaF {T:RT 1} (h:AM2 T):∃s,RepT T s∧forks s≤2:=by
 rcases h with ⟨t,size,a,b⟩|⟨z,size,a,b⟩
 ·exact ⟨double t,⟨size.trans (cost (double t)),a,b⟩,by simp [forks,double]⟩
 ·refine ⟨single z,?_,by cases z<;>simp [forks,single]⟩
  exact ⟨size.trans ((congrArg RT.n (oneN z)).symm.trans (cost _)),
   oneN z▸a,oneN z▸b⟩
lemma smallMember {T:RT 1} {s:Word} (rep:RepT T s) (h:forks s≤2):AM2 T:=by
 rcases s with ⟨a,rs⟩
 cases rs with
 | nil=>
  apply Or.inr;refine ⟨.path a,?_,?_,?_⟩
  all_goals rw [←oneN]
  exact rep.1.trans (cost _).symm
  exact rep.2.1
  exact rep.2.2
 | cons b bs=>
  cases bs with
  | nil=>
   apply Or.inr;refine ⟨.fork a b,?_,?_,?_⟩
   all_goals rw [←oneN]
   exact rep.1.trans (cost _).symm
   exact rep.2.1
   exact rep.2.2
  | cons c cs=>
   cases cs with
   | cons=>simp [forks] at h
   | nil=>
    exact Or.inl ⟨(a,b,c),rep.1.trans (cost _).symm,rep.2.1,rep.2.2⟩
lemma dis {T U:RT 1} (big:TM T) (small:AM2 U):¬E T U:=by
 obtain ⟨s,rep,hs⟩:=big;obtain ⟨t,repr,ht⟩:=smaF small
 intro e;have:=forkMono (comp rep.2.2 (comp e repr.2.1));omega
private lemma sparse {xs ys:List Nat}
  (cap:∀n∈xs,n≤2) (len:xs.length≤CR1.tall ys):
  CF.native xs ys=true:=by
 induction ys generalizing xs with
 | nil=>cases xs with
      | nil=>rfl
      | cons=>simp [CR1.tall] at len
 | cons b ys ih=>
  cases xs with
  | nil=>rfl
  | cons a xs=>
   simp only [CF.native,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
   by_cases pos:2≤b
   ·left;refine ⟨Nat.le_trans (cap _ (by simp)) pos,ih (fun n hn=>cap n (List.mem_cons_of_mem _ hn)) ?_⟩
    simpa [CR1.tall,pos,Nat.add_comm] using len
   ·right;exact ih cap (by simpa [CR1.tall,pos] using len)
lemma firstCut {T U:RT 1} {s t:Word} {u:Nat} (a:RepT T s) (b:RepT U t)
  (fits:T.n≤u) (avoid:¬E T U):forks t<u:=by
 apply Nat.lt_of_not_ge;intro large
 apply avoid (comp a.2.1 (comp ((native _ _).mpr ?_) b.2.2))
 apply sparse
 ·have eq:num1 s=(let1 s).map NC2.arity:=(CC1.spW ..).symm
  rw [eq];intro n hn;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hn;cases v<;>decide
 ·have len:(num1 s).length≤weight s:=by
   have eq:num1 s=(let1 s).map NC2.arity:=(CC1.spW ..).symm
   have bound (xs:List Bool):xs.length≤(xs.map NC2.arity).sum:=by
    induction xs with
    | nil=>simp
    | cons b xs ih=>cases b<;>simp [NC2.arity]<;>omega
   rw [←cost];change _≤(NC2.tree _).nodes.length
   rw [NC2.sizeTree,eq,List.length_map];have:=bound (let1 s);omega
  have lim:=Nat.le_trans len (Nat.le_trans (a.1▸fits) large)
  simpa [num1,CR1.word,CR1.tallOnes,CR1.talS,forks] using lim
private lemma subNative {u v:List Nat} (h:u.Sublist v):CF.native u v=true:=by
 induction h with
 | slnil=>rfl
 | @cons u v b _ ih=>cases u with
  | nil=>rfl
  | cons a u=>simp [CF.native,ih]
 | cons_cons _ _ ih=>simp [CF.native,ih]
lemma subRuns {s t:Word} (h:NWQO.Sub (·≤·) (xyz s) (xyz t)):E (tree s) (tree t):=by
 have mono {x y:List Nat} (m:NWQO.Sub (·≤·) x y):(CR1.suffix x).Sublist (CR1.suffix y):=by
  induction m with
  | nil=>exact .slnil
  | skip h ih=>
   apply List.Sublist.cons
   exact List.sublist_append_of_sublist_right ih
  | take le h ih=>
   apply List.Sublist.cons₂
   exact ((List.replicate_sublist_replicate 1).mpr le).append ih
 apply (native ..).mpr
 have k:=subNative (mono h)
 change CF.native ([2]++num1 s) ([2]++num1 t)=true at k
 simpa only [CF.cancel] using k
def high (j:Nat) (xs:List Nat):=xs.filter (j<·)
private lemma allSum {n:Nat} {xs:List Nat} (h:n∈xs):n≤xs.sum:=by
 induction xs with
 | nil=>contradiction
 | cons x xs ih=>
  cases List.mem_cons.mp h with
  | inl e=>simp [e]
  | inr hz=>have:=ih hz;simp;omega
lemma atMostTwoHigh {cut T:RT 1} {x t:Word} {j:Nat} (a:RepT cut x)
  (b:RepT T t) (forkCap:forks x≤2) (fits:cut.n≤j) (avoid:¬E cut T):
  (high j (xyz t)).length≤2:=by
 apply Nat.le_of_not_gt;intro many
 have thin {us vs:List Nat} (bound:∀n∈us,n≤j) (w:us.length≤(high j vs).length):
   NWQO.Sub (·≤·) us vs:=by
  induction vs generalizing us with
  | nil=>cases us with
       | nil=>exact .nil
       | cons=>simp [high] at w
  | cons v vs ih=>
   cases us with
   | nil=>exact NWQO.nilSub _
   | cons u us=>
    by_cases active:j<v
    ·apply NWQO.Sub.take (Nat.le_trans (bound _ (by simp)) (Nat.le_of_lt active))
     apply ih (fun n hn=>bound n (List.mem_cons_of_mem _ hn))
     simpa [high,active] using w
    ·exact .skip (ih bound (by simpa [high,active] using w))
 have cap:(xyz x).length≤(high j (xyz t)).length:=by
  change x.runs.length≤2 at forkCap
  change x.runs.length+1≤(high j (xyz t)).length;omega
 apply avoid (comp a.2.1 (comp (subRuns (thin (vs:=xyz t) (us:=xyz x) ?_ cap)) b.2.2))
 intro n hn;have:=allSum hn;have:=a.1;simp [xyz,weight] at *;omega
end CL1
section

namespace NCB -- NativeChartBounds
open ST1 NC1 BS2 NC CB NCE
open BN (top)
open NB (real Ent)
open NC2 (MT leaf)
open SF (Ideal cherry path3)
def dense (d:Nat):=NC2.tree (List.replicate d true)
lemma fullBelow {T:TR1.RT 1} (comb:CL1.Full T) {v:Nat} (fits:T.n≤v):
  Below (top T) (top (real (dense v))):=by
 obtain ⟨let1,sz,into,_⟩:=(CL1.allWords _).mp comb
 have length (w:List Bool):w.length≤(w.map NC2.arity).sum:=by
  induction w with
  | nil=>simp
  | cons a w ih=>
   cases a<;>simp [NC2.arity]<;>omega
 have len:let1.length≤v:=by
  have l:=length let1
  change T.n=(NC2.tree let1).nodes.length at sz
  rw [NC2.sizeTree] at sz;omega
 have pad (j:Nat) (xs:List Bool) (room:xs.length≤j):Ent (NC2.tree xs) (dense j):=by
  induction j generalizing xs with
  | zero=>have:xs=[]:=List.length_eq_zero_iff.mp (by omega);subst xs;exact NC2.ident _
  | succ j ih=>
   cases xs with
   | nil=>exact NC2.leafAt _
   | cons a xs=>
    rw [dense,List.replicate_succ]
    apply (NC2.step ..).mpr;left
    exact ⟨by cases a<;>decide,ih xs (by simp at room;omega)⟩
 exact NG.comp (BN.whole.mpr into) (BN.whole.mpr ((NB.exact ..).mp (pad v let1 len)))
lemma forkAt (p:TP) (i j:Br p) (ne:i≠j) {T:MT}
  (main:Below (top (real T)) (pt1 p i)):Below (top (real (NC2.push true T))) p:=by
 let choose (k:Fin 2):=if k.val=0 then i else j
 apply NG.assign (ks:=NC2.arms true T) (Subsingleton.elim _ _) choose
 ·intro a b eq;apply Fin.ext
  have ax:a.val<2:=a.isLt;have bx:b.val<2:=b.isLt
  change (if a.val=0 then i else j)=(if b.val=0 then i else j) at eq;split at eq<;>split at eq<;>first | omega | exact (ne eq).elim | exact (ne eq.symm).elim
 ·intro k;unfold NC2.arms;by_cases z:k.val=0
  ·simp only [choose,if_pos z];exact main
  ·simp only [choose,if_neg z];exact leafIn (pt1 p j)
lemma another (p:TP) (i:Br p) (multi:2≤(brs p).length):∃j:Br p,i≠j:=by
 let a:Fin (brs p).length:=⟨0,by omega⟩
 let b:Fin (brs p).length:=⟨1,by omega⟩
 have ab:((brs p).get a)≠(brs p).get b:=
  fun eq=>(by decide:(0:Nat)≠1) (congrArg Fin.val (getInj (brND p) eq))
 by_cases eq:i=(brs p).get a
 ·exact ⟨_,eq▸ab⟩
 ·exact ⟨_,eq⟩
private lemma findLarge {d a:Nat} (xs:List Nat) (small:a≤d) (large:d<xs.foldl max a):
  ∃x∈xs,d<x:=by
 induction xs generalizing a with
 | nil=>simp at large;omega
 | cons x xs ih=>
  by_cases le:x≤d
  ·obtain ⟨y,hy,lt⟩:=ih (Nat.max_le.mpr ⟨small,le⟩) large
   exact ⟨y,List.mem_cons_of_mem _ hy,lt⟩
  ·exact ⟨x,by simp,by omega⟩
lemma denseIn (p:TP) (d:Nat) (lt:d<height (des1 p)):Below (top (real (dense d))) p:=by
 rw [des1] at lt
 split at lt
 ·rename_i i eq
  rw [heightRaise] at lt
  exact NG.comp (denseIn (pt1 p i) d lt) (region p _ i.property.1)
 ·rename_i nonun
  cases d with
  | zero=>exact leafIn _
  | succ d=>
   rw [height] at lt
   obtain ⟨n,hn,large⟩:=findLarge _ (Nat.zero_le d) (by omega:
    d<(((exc p).map (fun j=>des1 (pt1 p j))).map height).foldl max 0)
   obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hn
   obtain ⟨i,_,rfl⟩:=List.mem_map.mp hf
   have positive:=List.length_pos_of_mem (inBr p i)
   have many:2≤(brs p).length:=by
    apply Nat.le_of_not_gt;intro bad
    obtain ⟨j,hj⟩:=List.length_eq_one_iff.mp (show (brs p).length=1 by omega)
    exact nonun j hj
   obtain ⟨j,ne⟩:=another p i many
   rw [dense,List.replicate_succ]
   exact forkAt p i j ne (denseIn (pt1 p i) d large)
termination_by mass p
decreasing_by all_goals apply sma
lemma heightBound {cut:TR1.RT 1} (comb:CL1.Full cut) {v:Nat} (fee:cut.n≤v)
  (p:TP) (survives:¬Below (top cut) p):height (des1 p)≤v:=
 Nat.le_of_not_gt (fun ht=>survives (NG.comp (fullBelow comb fee) (denseIn p v ht)))
def Degree (b:Nat):Form→Prop
 | .node _ _ _ kids=>kids.length≤b∧∀f∈kids,Degree b f
lemma degreeNative (p:TP) {v:Nat} {c r:TR1.RT 1}
  (cf:c.n≤v) (rf:r.n≤v) (ci:Ideal cherry c) (ri:Ideal path3 r)
  (ca:¬Below (top c) p) (ra:¬Below (top r) p):Degree (2*v) (des1 p):=by
 have step (i:Br p):Degree (2*v) (des1 (pt1 p i)):=
  degreeNative (pt1 p i) cf rf ci ri (fun e=>ca (NG.comp e (region p _ i.property.1)))
   (fun e=>ra (NG.comp e (region p _ i.property.1)))
 rw [des1];split
 ·rename_i i _
  have eq (f:Form):Degree (2*v) (raise f)↔Degree (2*v) f:=by cases f<;>simp only [Degree,raise]
  exact (eq _).mpr (step i)
 ·rw [Degree]
  refine ⟨by rw [List.length_map];exact Nat.le_of_lt (exceptionalBound p c r cf rf ci ri ca ra),?_⟩
  intro f h;obtain ⟨i,_,rfl⟩:=List.mem_map.mp h;exact step _
termination_by mass p
decreasing_by apply sma
private lemma foldLower (xs:List Nat) (a:Nat):a≤xs.foldl max a∧∀x∈xs,x≤xs.foldl max a:=by
 induction xs generalizing a with
 | nil=>simp
 | cons x xs ih=>
  have k:=ih (max a x)
  exact ⟨Nat.le_trans (Nat.le_max_left ..) k.1,fun y hy=>by
   rcases List.mem_cons.mp hy with rfl|mem
   ·exact Nat.le_trans (Nat.le_max_right ..) k.1
   ·exact k.2 y mem⟩
lemma capacity (f:Form) {b h:Nat} (arity:Degree b f) (depth:height f≤h):size f≤(b+1)^h:=by
 cases f with
 | node k l e kids=>
  rw [height] at depth;rw [size];rw [Degree] at arity
  cases h with
  | zero=>omega
  | succ h=>
   have each (g) (mem:g∈kids):size g≤(b+1)^h:=by
    apply capacity _ (arity.2 _ mem)
    have m:=(foldLower (kids.map height) 0).2 _ (List.mem_map.mpr ⟨_,mem,rfl⟩);omega
   have sum (xs:List Form) (all:∀g∈xs,size g≤(b+1)^h):
     (xs.map size).sum≤xs.length*(b+1)^h:=by
    induction xs with
    | nil=>simp
    | cons x xs ih=>
     have head:=all x (by simp)
     have tail:=ih (fun y hy=>all y (List.mem_cons_of_mem _ hy))
     simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega
   have count:=Nat.le_trans (sum kids each) (Nat.mul_le_mul_right _ arity.1)
   have one:0<(b+1)^h:=Nat.pow_pos (by omega)
   rw [Nat.pow_succ,Nat.mul_comm _ (b+1),Nat.succ_mul];omega
termination_by h
end NCB
end

namespace NCL -- NativeChartLabels
open NC NC2 NB
inductive Shape where
 | empty
 | join (kids siblings:Shape)
 deriving DecidableEq
def forest (kids:List Shape):=kids.foldr Shape.join .empty
def shape:Form→Shape
 | .node _ _ _ kids=>forest (kids.map shape)
def joints:Shape→Nat
 | .empty=>0
 | .join a b=>1+joints a+joints b
lemma forestEq {xs ys:List Shape} (e:forest xs=forest ys):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with
  | nil=>rfl
  | cons=>contradiction
 | cons x xs ih=>cases ys with
  | nil=>contradiction
  | cons y ys=>exact List.cons.injEq .. |>.mpr ⟨(Shape.join.inj e).1,ih (Shape.join.inj e).2⟩
lemma forC (xs:List Shape):joints (forest xs)=(xs.map (fun s=>joints s+1)).sum:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>change 1+joints x+joints (forest xs)=_;rw [ih];simp [Nat.add_comm]
lemma shapeCount (f:Form):joints (shape f)+1=size f:=by
 cases f with
 | node k l e kids=>
  rw [shape,size,forC,List.map_map]
  have eq:kids.map ((fun s=>joints s+1) ∘ shape)=kids.map size:=by
   apply List.map_congr_left;intro x mem;exact shapeCount x
  rw [eq];omega
termination_by sizeOf f
decreasing_by have:=List.sizeOf_lt_of_mem (by assumption);simp_all;omega
def bits:Shape→List Bool
 | .empty=>[false]
 | .join a b=>bits a ++ bits b ++ [true]
def shift (stack:List Shape):Bool→List Shape
 | false=>.empty::stack
 | true=>match stack with
  | y::x::s=>.join x y::s
  | _=>[]
lemma decode (s:Shape) (stack:List Shape):(bits s).foldl shift stack=s::stack:=by
 induction s generalizing stack with
 | empty=>rfl
 | join a b ha hb=>simp [bits,List.foldl_append,ha,hb,shift]
lemma bitsInj {a b:Shape} (e:bits a=bits b):a=b:=
 (List.cons.inj ((decode a []).symm.trans ((congrArg (fun l:List Bool=>l.foldl shift []) e).trans (decode b [])))).1
lemma bitsLength (s:Shape):(bits s).length=2*joints s+1:=by
 induction s with
 | empty=>rfl
 | join a b ha hb=>simp [bits,joints,ha,hb];omega
def number:List Bool→Nat
 | []=>1
 | false::xs=>2*number xs
 | true::xs=>2*number xs+1
lemma numberPos (xs:List Bool):0<number xs:=by
 induction xs with
 | nil=>decide
 | cons x xs ih=>cases x<;>simp [number]<;>omega
lemma numberInj {xs ys:List Bool} (eq:number xs=number ys):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with
  | nil=>rfl
  | cons y ys=>have h:=numberPos ys;cases y<;>simp [number] at eq<;>omega
 | cons x xs ih=>cases ys with
  | nil=>have h:=numberPos xs;cases x<;>simp [number] at eq<;>omega
  | cons y ys=>
   cases x<;>cases y<;>simp only [number] at eq
   all_goals first | exact congrArg (_::·) (ih (by omega)) | omega
lemma numberBound (xs:List Bool):number xs<2^(xs.length+1):=by
 induction xs with
 | nil=>decide
 | cons x xs ih=>
  cases x<;>simp only [number,List.length_cons,Nat.pow_succ _ (xs.length+1)]<;>omega
def tag (f:Form):=number (bits (shape f))
lemma tagEq {f g:Form} (eq:tag f=tag g):shape f=shape g:=bitsInj (numberInj eq)
lemma tagBound (f:Form) {z:Nat} (small:size f≤z):tag f<4^(z+1):=by
 have b:=numberBound (bits (shape f))
 rw [bitsLength] at b
 have c:=shapeCount f
 have e:4^(z+1)=2^(2*(z+1)):=(Nat.pow_mul 2 2 (z+1)).symm
 rw [e]
 exact Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega))
lemma flattenLength {α:Type} (g:α→List Nat) (xs:List α):
  (xs.flatMap g).length=(xs.map (fun a=>(g a).length)).sum:=by simp [List.length_flatMap]
lemma timesSum {α:Type} (g:α→Nat) (m:Nat) (xs:List α):
  (xs.map (fun a=>m*g a)).sum=m*(xs.map g).sum:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>simp [Nat.mul_add,ih]
lemma width (f:Form):(xyz f).length=3*size f:=by
 cases f with
 | node k l e kids=>
  rw [xyz,size,List.length_append,flattenLength]
  have eq:kids.map (fun a=>(xyz a).length)=kids.map (fun a=>3*size a):=by
   apply List.map_congr_left;intro a mem;exact width a
  rw [eq,timesSum,Nat.mul_add];simp
termination_by sizeOf f
decreasing_by have:=List.sizeOf_lt_of_mem (by assumption);simp_all;omega
end NCL
section

namespace NCO -- NativeChartOrder
open NC NCL NC2 NB
open NWQO (Sub)
open CR1 (fits)
private lemma sumA (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>simp [ih,Nat.add_assoc]
lemma graftWeight (xs:List MT):
  (NCE.lisG xs).nodes.length=1+(xs.map (fun s=>s.nodes.length)).sum:=by
 unfold NCE.lisG;rw [MR1.sizG]
 have eq:(List.finRange xs.length).map (fun i=>(xs.get i).nodes.length)=xs.map (fun s=>s.nodes.length):=by
  apply List.ext_getElem
  ·simp
  ·intro i hi hj;simp
 rw [eq]
lemma weight (f:Form):(xyz f).sum≤(build f).nodes.length:=by
 cases f with
 | node k l e kids=>
  have a (xs:List Form) (each:∀x∈xs,(xyz x).sum≤(build x).nodes.length):
    (xs.flatMap xyz).sum≤((xs.map build).map (fun s=>s.nodes.length)).sum:=by
   induction xs with
   | nil=>simp
   | cons x xs ih=>
    have head:=each x (by simp)
    have tail:=ih (fun y hy=>each y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons,sumA,List.map_cons,List.sum_cons];omega
  have b:=a kids (fun x _=>weight x)
  rw [xyz,build,MR1.steS]
  change _≤k+(NCE.lisG (arms l e (kids.map build))).nodes.length
  rw [graftWeight]
  simp only [NC.arms,List.map_append,List.map_replicate,sumA,List.sum_replicate_nat,
   SF.edgeSize,show leaf.nodes.length=1 from rfl,List.sum_cons,List.sum_nil,Nat.mul_one]
  omega
termination_by sizeOf f
decreasing_by have:=List.sizeOf_lt_of_mem (by assumption);simp_all;omega
lemma splitFits {xs ys tail rest:List Nat} (len:xs.length=ys.length)
  (cmp:fits (xs++tail) (ys++rest)):fits xs ys∧fits tail rest:=by
 induction xs generalizing ys with
 | nil=>cases ys with
  | nil=>exact ⟨True.intro,cmp⟩
  | cons=>simp at len
 | cons x xs ih=>
  cases ys with
  | nil=>simp at len
  | cons y ys=>
   have inner:=ih (Nat.succ.inj len) cmp.2
   exact ⟨⟨cmp.1,inner.1⟩,inner.2⟩
lemma steO {k l:Nat} {s t:MT} (kle:k≤l) (sub:Ent s t):
  Ent (MR1.stem k s) (MR1.stem l t):=by
 induction k generalizing l with
 | zero=>exact compose sub (MR1.intS l t)
 | succ k ih=>
  cases l with
  | zero=>omega
  | succ l=>
   apply (ctorLaw ..).mpr
   exact Or.inl ⟨rfl,id,fun _ _ e=>e,fun _=>ih (by omega:k≤l)⟩
lemma appS {R:α→α→Prop} {a b c d:List α} (ab:Sub R a b) (cd:Sub R c d):
  Sub R (a++c) (b++d):=by
 induction ab with
 | nil=>exact cd
 | skip _ ih=>exact .skip ih
 | take hit _ ih=>exact .take hit ih
lemma repS (s:MT) {a b:Nat} (le:a≤b):Sub Ent (List.replicate a s) (List.replicate b s):=by
 induction b generalizing a with
 | zero=>
  have az:a=0:=by omega
  subst a;exact .nil
 | succ b ih=>
  cases a with
  | zero=>exact NWQO.nilSub _
  | succ a=>
   simp only [List.replicate_succ]
   exact .take (ident _) (ih (by omega))
lemma baseOrder {l e m n:Nat} {xs ys:List MT} (le:l≤ m) (en:e≤n) (kids:Sub Ent xs ys):
  Ent (base l e xs) (base m n ys):=by
 have match_:=appS (appS (repS leaf le) (repS SF.edgeT en)) kids
 obtain ⟨f,inj,rel⟩:=BC1.subPos match_
 exact (ctorLaw ..).mpr (Or.inl ⟨rfl,f,inj,rel⟩)
private lemma alignedKids (xs ys:List Form) (same:xs.map shape=ys.map shape)
  (cmp:fits (xs.flatMap xyz) (ys.flatMap xyz))
  (step:∀x∈xs,∀y,shape x=shape y→ fits (xyz x) (xyz y)→Ent (build x) (build y)):
  Sub Ent (xs.map build) (ys.map build):=by
 induction xs generalizing ys with
 | nil=>cases ys with
  | nil=>exact .nil
  | cons=>contradiction
 | cons x xs ih=>cases ys with
  | nil=>contradiction
  | cons y ys=>
   have pair:=List.cons.inj same
   have len:(xyz x).length=(xyz y).length:=by
    rw [width,width,←shapeCount,←shapeCount,pair.1]
   have parts:=splitFits len cmp
   exact .take (step x (by simp) y pair.1 parts.1)
    (ih ys pair.2 parts.2 (fun z hz=>step z (List.mem_cons_of_mem _ hz)))
lemma chartOrder (f g:Form) (same:shape f=shape g) (cmp:fits (xyz f) (xyz g)):
  Ent (build f) (build g):=by
 cases f with
 | node k l e kids=>
  cases g with
  | node j m n sub=>
   rw [shape,shape] at same
   rw [xyz,xyz] at cmp;rw [build,build]
   apply steO cmp.1
   exact baseOrder cmp.2.1 cmp.2.2.1
    (alignedKids _ _ (forestEq same) cmp.2.2.2 (fun x hx y eq fit=>chartOrder x y eq fit))
termination_by sizeOf f
decreasing_by have:=List.sizeOf_lt_of_mem (by assumption);simp_all;omega
end NCO
end

namespace CC2 -- CombChart
open TR1 FL CL1
open TA (AM2)
def pack (B:Nat):List Nat→Nat
 | []=>0
 | a::as=>a+1+B*pack B as
lemma packInj {B:Nat} (xs ys:List Nat) (xb:∀d∈xs,d+1<B) (yb:∀d∈ys,d+1<B)
  (eq:pack B xs=pack B ys):xs=ys:=by
 induction xs generalizing ys with
 | nil=>
  cases ys with
  | nil=>rfl
  | cons=>simp [pack] at eq;omega
 | cons a xs ih=>
  cases ys with
  | nil=>simp [pack] at eq
  | cons b ys=>
   have pos:0<B:=by have:=xb a (by simp);omega
   have rem:=congrArg (·%B) eq
   have quo:=congrArg (·/B) eq
   simp only [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (xb a (by simp)),
    Nat.mod_eq_of_lt (yb b (by simp))] at rem
   simp [pack,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (xb a (by simp)),Nat.div_eq_of_lt (yb b (by simp))] at quo
   exact List.cons.injEq .. |>.mpr ⟨by omega,ih ys (fun _ h=>xb _ (List.mem_cons_of_mem _ h))
    (fun _ h=>yb _ (List.mem_cons_of_mem _ h)) quo⟩
lemma packSmall {B:Nat} (xs:List Nat) (bou:∀x∈xs,x+1<B):pack B xs<B^xs.length:=by
 induction xs with
 | nil=>simp [pack]
 | cons x xs ih=>
  have head:=bou x (by simp)
  have lt:=ih (fun y hy=>bou y (List.mem_cons_of_mem _ hy))
  have h:=Nat.mul_le_mul_left B (show pack B xs+1≤B^xs.length from lt)
  simp only [List.length_cons,pack,Nat.pow_succ]
  rw [Nat.mul_succ] at h;rw [Nat.mul_comm (B^xs.length) B];omega
def mask (j:Nat) (xs:List Nat):=xs.map (fun x=>if j<x then 0 else x+1)
lemma masS {j:Nat} {xs:List Nat} {d:Nat} (h:d∈mask j xs):d≤j+1:=by
 obtain ⟨a,_,rfl⟩:=List.mem_map.mp h;split<;>omega
def Q (u j:Nat):=(j+3)^u
def label (j:Nat) (s:Word):=pack (j+3) (mask j (xyz s))
lemma labelBound {u j:Nat} {s:Word} (h:forks s<u):label j s<Q u j:=by
 have lim:=packSmall (B:=j+3) (mask j (xyz s)) (fun _ hz=>by have:=masS hz;omega)
 have len:(mask j (xyz s)).length≤u:=by simpa [mask,xyz,forks] using h
 exact Nat.lt_of_lt_of_le lim (Nat.pow_le_pow_right (by omega) len)
lemma labelInj {s t:Word} {j:Nat} (eq:label j s=label j t):mask j (xyz s)=mask j (xyz t):=
 packInj _ _ (fun _ h=>by have:=masS h;omega) (fun _ h=>by have:=masS h;omega) eq
lemma maskReconstruct {j:Nat} {xs ys:List Nat}
  (same:mask j xs=mask j ys) (inc:CR1.fits (high j xs) (high j ys)):CR1.fits xs ys:=by
 induction xs generalizing ys with
 | nil=>cases ys<;>simp_all [mask,CR1.fits]
 | cons a xs ih=>
  cases ys with
  | nil=>simp [mask] at same
  | cons b ys=>
   simp only [mask,List.map_cons,List.cons.injEq] at same
   by_cases ax:j<a<;>by_cases by_:j<b
   ·have h:a≤b∧CR1.fits (high j xs) (high j ys):=by simpa [high,ax,by_,CR1.fits] using inc
    exact ⟨h.1,ih same.2 h.2⟩
   ·simp [ax,by_] at same
   ·simp [ax,by_] at same
   ·have h:CR1.fits (high j xs) (high j ys):=by simpa [high,ax,by_] using inc
    simp [ax,by_] at same
    exact ⟨by omega,ih same.2 h⟩
def tag (j:Nat) (s:Word):NS.Tag:=
 match high j (xyz s) with
 | a::b::_=>.sheet (label j s) a b
 | [a]=>.line (label j s) a
 | []=>.line (label j s) 0
private lemma highShape {j:Nat} {xs ys:List Nat} (e:mask j xs=mask j ys):
  (high j xs).length=(high j ys).length:=by
 have eqn (vs:List Nat):(high j vs).length=((mask j vs).filter (·==0)).length:=by
  induction vs with
  | nil=>simp [high,mask]
  | cons a bs ih=>
   by_cases h:j<a<;>simp [high,mask,h] at ih ⊢<;>omega
 rw [eqn,eqn,e]
lemma tagOrder {j:Nat} {s t:Word} (thin:(high j (xyz s)).length≤2)
  (thin':(high j (xyz t)).length≤2) (cmp:NS.below (tag j s) (tag j t)):E (tree s) (tree t):=by
 have ls:label j s=label j t:=by
  unfold tag at cmp;split at cmp<;>split at cmp<;>first | exact cmp.1 | contradiction
 have masks:=labelInj ls
 have len:=congrArg List.length masks
 simp [mask,xyz] at len
 apply (cooO len).mpr (maskReconstruct masks ?_)
 have shape:=highShape masks
 cases x:high j (xyz s) with
 | nil=>
  have:high j (xyz t)=[]:=List.length_eq_zero_iff.mp (by simpa [x] using shape.symm)
  simp [x,this,CR1.fits]
 | cons a as_=>
  cases y:high j (xyz t) with
  | nil=>simp [x,y] at shape
  | cons c cs=>
   cases as_ with
   | nil=>
    have z:cs=[]:=by apply List.length_eq_zero_iff.mp;simpa [x,y] using shape.symm
    subst cs;simp only [tag,x,y,NS.below] at cmp
    simpa [x,y,CR1.fits] using cmp.2
   | cons b bs=>
    cases cs with
    | nil=>simp [x,y] at shape
    | cons d ds=>
     have bz:bs=[]:=by apply List.length_eq_zero_iff.mp;simpa [x] using thin
     have dz:ds=[]:=by apply List.length_eq_zero_iff.mp;simpa [y] using thin'
     subst bs;subst ds
     simp only [tag,x,y,NS.below] at cmp
     simpa [CR1.fits] using cmp.2
lemma coordCost (s:Word) (x:Nat) (hx:x∈xyz s):x≤weight s:=by
 have bound {n:Nat} {xs:List Nat} (h:n∈xs):n≤xs.sum:=by
  induction xs with
  | nil=>contradiction
  | cons a xs ih=>
   rcases List.mem_cons.mp h with rfl|gone
   ·simp
   ·have:=ih gone;simp;omega
 have h:=bound hx;simp [xyz,weight] at *;omega
lemma tagCost (j:Nat) (s:Word):NS.weight (tag j s)≤weight s:=by
 have bound {x:Nat} (h:x∈high j (xyz s)):x≤weight s:=coordCost s x (List.mem_filter.mp h).1
 unfold tag;split
 ·rename_i a b tail eq
  exact Nat.max_le.mpr ⟨bound (by rw [eq];simp),bound (by rw [eq];simp)⟩
 ·rename_i a eq;exact bound (x:=a) (by rw [eq];simp)
 ·exact Nat.zero_le _
lemma tagRoom {u j:Nat} {s:Word} (h:forks s<u):NS.Within (Q u j) (Q u j) (tag j s):=by
 unfold tag;split<;>exact labelBound h
noncomputable def view (T:RT 1):Word:=by
 classical exact if h:Full T then h.choose else ⟨0,[]⟩
lemma vieR (h:Full T):RepT T (view T):=by
 classical simpa [view,h] using h.choose_spec
lemma nativeEarly {u j:Nat} {xs:List (RT 1)} {cut first:RT 1}
  (big:4096≤u) (clock:u≤j) (h:TL j (cut::xs))
  (small:AM2 cut) (start:Full first) (fee:first.n≤u)
  (allowed:ST1.Permit Full xs) (unhit:∀x∈xs,¬E first x):
  j+1+xs.length≤CR1.tower (Q u j+Q u j+2):=by
 obtain ⟨s,cs,short⟩:=smaF small
 have width (T) (ht:T∈xs):=firstCut (vieR start) (vieR (allowed T ht)) fee (unhit T ht)
 have thin (T) (ht:T∈xs):=atMostTwoHigh cs (vieR (allowed T ht)) short h.1 (h.2.1 T ht)
 have room:j+3≤Q u j:=by
  change j+3≤(j+3)^u
  have ov:=Nat.pow_le_pow_right (by omega:0<j+3) (by omega:1≤u);simpa using ov
 have bound:=NS.nativeHistory (fun T=>tag j (view T)) h.2.2 (B:=Q u j) (a:=Q u j)
  (by omega) (by omega) (Nat.le_refl _) (l:=Q u j) (by omega)
  (by have:=TR.grow (Q u j);omega)
  (fun _ ht=>tagRoom (width _ ht)) (fun _ ht=>by
   rw [(vieR (allowed _ ht)).1];exact tagCost ..)
  (fun x hx y hy cmp=>comp (vieR (allowed x hx)).2.1
   (comp (tagOrder (thin x hx) (thin y hy) cmp) (vieR (allowed y hy)).2.2))
 exact bound
end CC2
section

namespace CB1 -- CombBudget
open CR1 (tower)
open CC2 (Q)
set_option maxRecDepth 8192 in
lemma linear (n:Nat) (big:4096≤n):16*n+32≤2^(n/16):=by
 have g (k:Nat):16*(16*(k+16+1))+32≤2^(k+16):=by
  induction k with
  | zero=>decide
  | succ k ih=>
   rw [show k+1+16=(k+16)+1 by omega,Nat.pow_succ 2];omega
 have h:=g (n/16-16)
 rw [show n/16-16+16=n/16 by omega] at h;omega
lemma towerStep (k:Nat):tower k<tower (k+1):=by
 have go (z:Nat):z<2^z:=by
  induction z with
  | zero=>decide
  | succ z ih=>rw [Nat.pow_succ 2];omega
 exact go _
lemma mono {k j:Nat} (le:k≤j):tower k≤tower j:=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le
 clear le
 induction d with
 | zero=>exact Nat.le_refl _
 | succ d ih=>exact Nat.le_trans ih (Nat.le_of_lt (towerStep _))
lemma doubleExp (n:Nat):2^(2^(n+1))≤tower (n+1):=by
 apply Nat.pow_le_pow_right (by decide)
 cases n with
 | zero=>decide
 | succ n=>exact Nat.pow_le_pow_right (by decide) (TR.grow n)
lemma baseQ {u j:Nat} (bu:1≤u):j+3≤Q u j:=by
 simpa [Q] using Nat.pow_le_pow_right (by omega:0<j+3) bu
lemma beforeCut {u j:Nat} (big:4096≤u) (early:j≤2^(u*u)):
  Q u j+Q u j+3≤tower (u-7):=by
 let A:=u*u
 have uA:u≤A:=Nat.le_mul_of_pos_right _ (by omega)
 have lo:=Nat.pow_le_pow_right (by decide:0<2) (show 2≤A by omega)
 have base:j+3≤2^(A+1):=by rw [Nat.pow_succ];change j≤2^A at early;omega
 have pw:=Nat.pow_le_pow_left base u
 rw [←Nat.pow_mul] at pw
 have pos:=Nat.two_pow_pos ((A+1)*u)
 have qlarge:=baseQ (j:=j) (by omega:1≤u)
 have qcap:Q u j+Q u j+3≤2^((A+1)*u+2):=by
  change Q u j≤_ at pw
  rw [Nat.pow_add];simp;omega
 have ucap:=linear u big
 have cube:=Nat.pow_le_pow_left (by omega:u+2≤2^(u/16)) 3
 rw [←Nat.pow_mul] at cube
 have term:(A+1)*u+2≤(u+2)^3:=by
  simp [A,Nat.pow_succ,Nat.mul_add,Nat.add_mul];omega
 have expon:=Nat.le_trans (Nat.le_trans term cube) (Nat.pow_le_pow_right (by decide:0<2) (by omega:u/16*3≤u-8+1))
 have h:=doubleExp (u-8)
 rw [show u-8+1=u-7 by omega] at h expon
 exact Nat.le_trans qcap (Nat.le_trans (Nat.pow_le_pow_right (by decide) expon) h)
lemma lateBudget {u j:Nat} (big:4096≤u) (late:u≤j):4*Q u j≤tower (j/4):=by
 have lin:=linear j (by omega)
 have a:=Nat.pow_le_pow_left (by omega:j+3≤2^(j/16)) u
 rw [←Nat.pow_mul] at a
 change Q u j≤_ at a
 have q:=Nat.mul_le_mul_left 4 a
 have e:4*2^(j/16*u)=2^(j/16*u+2):=by rw [Nat.pow_add];simp [Nat.mul_comm]
 rw [e] at q
 have prod:=Nat.mul_le_mul (by omega:j/16≤j) late
 have sq:=Nat.pow_le_pow_left (by omega:j+2≤2^(j/16)) 2
 rw [←Nat.pow_mul] at sq
 have easy:j*j+2≤(j+2)^2:=by simp [Nat.pow_succ,Nat.add_mul,Nat.mul_add];omega
 have end_:=Nat.le_trans (Nat.le_trans easy sq) (Nat.pow_le_pow_right (by decide:0<2) (by omega:j/16*2≤j/4-1+1))
 have h:=doubleExp (j/4-1)
 rw [show j/4-1+1=j/4 by omega] at h end_
 exact Nat.le_trans q (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega:j/16*u+2≤2^(j/4))) h)
lemma cmpRm {u j:Nat} (big:4096≤u) (late:2^(u*u)<j):
  1024*(8*u+2)^u≤j∧16*u+32≤j:=by
 have lin:=linear u big
 have cap:=Nat.pow_le_pow_left (by omega:8*u+2≤2^(u/16)) u
 rw [←Nat.pow_mul] at cap
 have mult:=Nat.mul_le_mul_left 1024 cap
 have eq:1024*2^(u/16*u)=2^(u/16*u+10):=by rw [Nat.pow_add];simp [Nat.mul_comm]
 rw [eq] at mult
 have gap:=Nat.mul_le_mul_right u (by omega:u/16+1≤u)
 rw [Nat.add_mul,Nat.one_mul] at gap
 have next:=Nat.pow_le_pow_right (by decide:0<2) (by omega:u/16*u+10≤u*u)
 have u2:u≤u*u:=Nat.le_mul_of_pos_right _ (by omega)
 have next':=Nat.pow_le_pow_right (by decide:0<2) (show u/16≤u*u by omega)
 omega
end CB1
end

namespace ORB -- OuterReserveBudget
open SS (E)
open CR1 (tower)
lemma expLinear {x:Nat} (big:4096≤x):16*x+32≤2^x:=
 Nat.le_trans (CB1.linear x big) (Nat.pow_le_pow_right (by decide) (by omega))
lemma baseLE (n v:Nat):v≤E n v:=by
 induction n with
 | zero=>exact Nat.le_refl _
 | succ n ih=>
  rw [SS.expStep]
  exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)
lemma levels {v n:Nat} (start:v≤tower n) (k:Nat):E k v≤tower (n+k):=by
 induction k with
 | zero=>exact start
 | succ k ih=>
  rw [SS.expStep]
  exact Nat.pow_le_pow_right (by decide) ih
lemma square {x:Nat} (big:4096≤x):(x+2)^2≤2^x:=by
 have lin:=CB1.linear x big
 have sq:=Nat.pow_le_pow_left (by omega:x+2≤2^(x/16)) 2
 rw [←Nat.pow_mul] at sq
 exact Nat.le_trans sq (Nat.pow_le_pow_right (by decide) (by omega))
lemma charts {v:Nat} (big:4096≤v):
  let V:=(v+1)^(v+1)
  let Z:=(2*v+1)^(v+1)
  let M:=4^(V+1)
  (M+1)*Z≤E 4 v∧16^(Z+1)≤E 4 v:=by
 intro V Z M
 let U:=E 2 v
 have vu:=baseLE 2 v
 have ub:4096≤U:=by dsimp [U];omega
 have z:Z≤U:=by
  have lin:=expLinear big
  have first:=Nat.pow_le_pow_left (by omega:2*v+1≤2^v) (v+1)
  rw [←Nat.pow_mul] at first
  have q:=square big
  have lo:v*(v+1)≤(v+2)^2:=by simp [Nat.pow_succ,Nat.mul_add,Nat.add_mul];omega
  exact Nat.le_trans first (Nat.pow_le_pow_right (by decide) (Nat.le_trans lo q))
 have small:V≤U:=Nat.le_trans (Nat.pow_le_pow_left (by omega:v+1≤2*v+1) _) z
 have bound:=expLinear ub
 have m:M=2^(2*(V+1)):=(Nat.pow_mul 2 2 (V+1)).symm
 have positive:=Nat.two_pow_pos (2*(V+1))
 have zexp:Z≤2^U:=by omega
 have mexp:M+1≤2^(2*(V+1)+1):=by rw [m,Nat.pow_succ];omega
 have product:=Nat.mul_le_mul mexp zexp
 rw [←Nat.pow_add] at product
 constructor
 ·exact Nat.le_trans product (Nat.pow_le_pow_right (by decide) (by omega:2*(V+1)+1+U≤2^U))
 ·change (2^4)^(Z+1)≤2^(2^U)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
lemma refined {v K0 D0:Nat} (big:4096≤v) (hk:K0≤E 4 v) (hd:D0≤E 4 v):
  K0*(4*v+258)^D0≤E 6 v:=by
 let U:=E 4 v
 have vu:v≤U:=baseLE _ _
 have ub:4096≤U:=by omega
 have lin:=expLinear ub
 change K0≤U at hk;change D0≤U at hd
 have k:K0≤2^U:=by omega
 have base:4*v+258≤2^U:=by omega
 have pw:=Nat.pow_le_pow_left base D0
 rw [←Nat.pow_mul] at pw
 have cap:=Nat.mul_le_mul k pw
 rw [←Nat.pow_add] at cap
 have q:=square ub
 have t:=Nat.mul_le_mul_left U hd
 have sq:U+U*U≤(U+2)^2:=by simp [Nat.pow_succ,Nat.mul_add,Nat.add_mul];omega
 exact Nat.le_trans cap (Nat.pow_le_pow_right (by decide) (by omega:U+U*D0≤2^U))
lemma clock {v g d K:Nat} (big:4096≤v) (out1:v-4≤g)
  (width:2*d+1≤v) (labels:K≤E 7 v):
  v+2+K+2*d+2≤(2*d+5)+tower (v+g-(2*d+5)+1)-3:=by
 let U:=E 7 v
 have vu:v≤U:=baseLE _ _
 have ub:4096≤U:=by omega
 have lin:=expLinear ub
 change K≤U at labels
 have cap:v+2+K+2*d+2≤E 8 v:=by
  rw [show 8=7+1 by decide,SS.expStep];change _≤2^U;omega
 have index:=TR.grow (v-18)
 have growth:=CB1.linear v big
 have more:=Nat.pow_le_pow_right (by decide:0<2)
  (show v/16≤tower (v-18) by omega)
 have hbase:v≤tower (v-17):=by
  rw [show v-17=(v-18)+1 by omega];change v≤2^(tower (v-18));omega
 have it:=levels hbase 8
 have rem:=CB1.mono (by omega:v-17+8≤v+g-(2*d+5)+1)
 omega
end ORB
section

namespace OR -- OuterReserve
open TR1 CL1 FL
open CT (Tr degree below)
open SS (E)
def word (d:Nat) (x:Tr):Word:=
 ⟨x.1,x.2.1::x.2.2::List.replicate d 0⟩
lemma width (d:Nat) (x:Tr):forks (word d x)=d+2:=by
 simp [forks,word]
lemma size (d:Nat) (x:Tr):weight (word d x)=2*d+5+degree x:=by
 simp [weight,word,forks,degree,List.sum_replicate_nat];omega
lemma reflect (d:Nat) {x y:Tr} (emb:FL.E (tree (word d x)) (tree (word d y))):
  below x y:=by
 have h:=(cooO ((width d x).trans (width d y).symm)).mp emb
 exact ⟨h.1,h.2.1,h.2.2.1⟩
def codeWord (i K:Nat) (xs:List Nat):Word:=⟨i,(K-1-i)::xs⟩
lemma reserve_disjoint (x:Tr) (i K:Nat) (xs:List Nat) (w:xs.length=d):
  ¬FL.E (tree (word d x)) (CC1.code i K xs):=by
 intro emb
 have bad:=forkMono (s:=word d x) (t:=codeWord i K xs) emb
 rw [width] at bad;simp [codeWord,forks,w] at bad
lemma code_full (i K:Nat) (xs:List Nat):Full (CC1.code i K xs):=
 ⟨codeWord i K xs,can1 (codeWord i K xs)⟩
lemma sch {v g d K:Nat} (big:4096≤v) (out1:v-4≤g)
  (w:2*d+1≤v) (labels:K≤SS.E 7 v):
  ∃xs:List (RT 1),TL (v+g) xs∧v+2+K+2*d+2≤v+g+xs.length∧
   ∀T∈xs,Full T∧∀i K' ys,ys.length=d→¬FL.E T (CC1.code i K' ys):=by
 let c:=2*d+5
 let u:=v+g-c
 have start:c+u=v+g:=by dsimp [c,u];omega
 obtain ⟨ws,legal,len⟩:=CT.can c u
 let xs:=ws.map (fun x=>tree (word d x))
 have play:TL (c+u) xs:=TR1.tra (fun x:Tr=>tree (word d x)) (fun h=>reflect d h)
  (fun x=>Nat.le_of_eq ((cost _).trans (size d x))) legal
 rw [start] at play len
 have clock:=ORB.clock big out1 w labels
 refine ⟨xs,play,?_,?_⟩
 ·simp only [xs,List.length_map];dsimp [c,u] at len;omega
 ·intro T ht
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp ht
  exact ⟨⟨_,can1 _⟩,reserve_disjoint x⟩
lemma replay {v g d K:Nat} {ys:List (RT 1)}
  (big:4096≤v) (out1:v-4≤g) (w:2*d+1≤v) (labels:K≤SS.E 7 v)
  (play:TL (v+1) ys) (tag:RT 1→Nat) (xyz:RT 1→List Nat)
  (tags:∀T∈ys,tag T<K) (dim_:∀T∈ys,(xyz T).length=d)
  (size_:∀T∈ys,(xyz T).sum≤T.n)
  (sound:∀S∈ys,∀T∈ys,tag S=tag T→ CR1.fits (xyz S) (xyz T)→FL.E S T):
  ∃after:List (RT 1),TL (v+g) after∧(∀T∈after,Full T)∧
   v+1+ys.length<v+g+after.length:=by
 obtain ⟨xs,legal,paid,good⟩:=sch big out1 w labels
 let codes:=ys.map (fun T=>CC1.code (tag T) K (xyz T))
 have later:TL (v+g+xs.length) codes:=relax
  (CC1.replay tag xyz K d _ play tags dim_ size_ sound) (by omega)
 refine ⟨xs++codes,DE.join legal later ?_,?_,?_⟩
 ·intro T ht U hu
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hu
  exact (good _ ht).2 _ _ _ (dim_ _ ha)
 ·intro T ht
  rcases List.mem_append.mp ht with h|h
  ·exact (good _ h).1
  ·obtain ⟨a,_,rfl⟩:=List.mem_map.mp h;exact code_full ..
 ·simp [codes];omega
end OR
end

namespace OC -- OuterCharts
open TR1 FL CL1 CC2
structure Chart (xs:List (RT 1)) (k d:Nat) where
 tag:RT 1→Nat
 slots:RT 1→List Nat
 tags:∀T∈xs,tag T<k
 width:∀T∈xs,(slots T).length≤d
 cost:∀T∈xs,(slots T).sum≤T.n
 sound:∀S∈xs,∀T∈xs,tag S=tag T→ CR1.fits (slots S) (slots T)→E S T
def pad (n:Nat) (xs:List Nat):=xs++List.replicate (n-xs.length) 0
lemma padWidth {n} (xs:List Nat) (h:xs.length≤n):(pad n xs).length=n:=by simp [pad];omega
lemma padSum (n:Nat) (xs:List Nat):(pad n xs).sum=xs.sum:=by
 have aux (vs:List Nat) (m:Nat):(vs++List.replicate m 0).sum=vs.sum:=by
  induction vs with
  | nil=>simp [List.sum_replicate_nat]
  | cons a as ih=>simp only [List.cons_append,List.sum_cons,ih]
 exact aux ..
lemma unpad {xs ys:List Nat} {as bs:List Nat} (length:xs.length=ys.length)
  (h:CR1.fits (xs++as) (ys++bs)):CR1.fits xs ys:=by
 induction xs generalizing ys with
 | nil=>cases ys<;>simp_all [CR1.fits]
 | cons x xs ih=>
  cases ys with
  | nil=>simp at length
  | cons y ys=>exact ⟨h.1,ih (by simpa using length) h.2⟩
lemma highCard {L:Nat} {xs ys:List Nat} (eq:mask L xs=mask L ys):
  (high L xs).length=(high L ys).length:=by
 have count (vs:List Nat):(high L vs).length=((mask L vs).filter (·==0)).length:=by
  induction vs with
  | nil=>rfl
  | cons a bs ih=>by_cases h:L<a<;>simp [high,mask,h] at ih ⊢<;>omega
 rw [count,count,eq]
lemma highSum (L:Nat) (xs:List Nat):(high L xs).sum≤xs.sum:=by
 induction xs with
 | nil=>simp [high]
 | cons a as ih=>by_cases h:L<a<;>simp [high,h] at ih ⊢<;>omega
def radix (L D:Nat):=(L+3)^D
def record (L:Nat) (xs:List Nat):=pack (L+3) (mask L xs)
lemma recordBound {L D:Nat} (xs:List Nat) (w:xs.length≤D):record L xs<radix L D:=by
 apply Nat.lt_of_lt_of_le (packSmall _ (fun _ h=>by have:=masS h;omega))
 apply Nat.pow_le_pow_right (by omega)
 simpa [mask] using w
lemma unpack {L:Nat} {xs ys:List Nat} (eq:record L xs=record L ys):mask L xs=mask L ys:=
 packInj _ _ (fun _ h=>by have:=masS h;omega) (fun _ h=>by have:=masS h;omega) eq
def label {xs k D} (c:Chart xs k D) (L:Nat) (T:RT 1):=
 record L (c.slots T)+radix L D*c.tag T
lemma labelSmall {xs k D} (c:Chart xs k D) (L:Nat) {T:RT 1} (h:T∈xs):
  label c L T<k*radix L D:=by
 have digits:=recordBound (L:=L) _ (c.width T h)
 have bound:=Nat.mul_le_mul_left (radix L D) (show c.tag T+1≤k from c.tags T h)
 rw [Nat.mul_succ,Nat.mul_comm (radix L D) k] at bound
 unfold label;omega
lemma refined {xs k D} (c:Chart xs k D) (L d:Nat)
  (thin:∀T∈xs,(high L (c.slots T)).length≤d):
  ∃C:Chart xs (k*radix L D) d,∀T∈xs,(C.slots T).length=d:=by
 let vec (T:RT 1):=pad d (high L (c.slots T))
 have width (T:RT 1) (h:T∈xs):(vec T).length=d:=padWidth _ (thin T h)
 refine ⟨⟨label c L,vec,fun _ h=>labelSmall c L h,fun T h=>Nat.le_of_eq (width T h),
  fun T h=>?_,?_⟩,width⟩
 ·change (pad d _).sum≤_;rw [padSum];exact Nat.le_trans (highSum ..) (c.cost T h)
 ·intro S hs T ht tag fit
  have a:=recordBound (L:=L) _ (c.width S hs)
  have b:=recordBound (L:=L) _ (c.width T ht)
  have q:=congrArg (·/radix L D) tag
  have r:=congrArg (·%radix L D) tag
  simp only [label,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at r
  simp only [label,Nat.add_mul_div_left _ _ (by omega:0<radix L D),Nat.div_eq_of_lt a,
   Nat.div_eq_of_lt b,Nat.zero_add] at q
  have maskEq:=unpack r
  exact c.sound S hs T ht q (maskReconstruct maskEq (unpad (highCard maskEq) fit))
lemma labelBudget {v K D:Nat} (big:4096≤v) (hk:K≤SS.E 4 v) (hd:D≤SS.E 4 v):
  K*radix (4*v+256) D≤SS.E 7 v:=by
 have le:=SS.monoE (Nat.le_succ v) 4
 have cap:=ORB.refined (v:=v+1) (by omega) (Nat.le_trans hk le) (Nat.le_trans hd le)
 have p:radix (4*v+256) D≤(4*(v+1)+258)^D:=Nat.pow_le_pow_left (by omega) _
 have exp:v+1≤2^v:=Nat.lt_two_pow_self
 exact Nat.le_trans (Nat.mul_le_mul_left K p) (Nat.le_trans cap (SS.monoE exp 6))
end OC
section
end

namespace ORO -- OuterReserveObstruction
open NC2 NB CM
open SF (edgeT)
open ST1 BS2 NC1
open BN (top star)
open NG (comp)
open CB
def doubleEdge:=pair edgeT edgeT
noncomputable def forkEdges:=real doubleEdge
lemma avoidsStar (w:List Bool):¬Ent (mrk 3 1) (NC2.tree w):=by
 induction w with
 | nil=>intro e;have n:=eSz e;exact (by decide:¬4≤1) n
 | cons b w ih=>
  intro e
  have low:arity b<3:=by cases b<;>decide
  obtain ⟨i,hit⟩:=(smaC (arms b (NC2.tree w)) low 0).mp e
  unfold arms at hit;split at hit
  ·exact ih hit
  ·exact (by decide:¬4≤1) (eSz hit)
lemma avoidsFork (w:List Bool):¬Ent doubleEdge (NC2.tree w):=by
 have tiny:¬Ent doubleEdge leaf:=fun e=>(by decide:¬5≤1) (eSz e)
 have single:¬Ent edgeT leaf:=fun e=>(by decide:¬2≤1) (eSz e)
 induction w with
 | nil=>exact tiny
 | cons b w ih=>
  intro e
  cases b with
  | false=>
   obtain ⟨i,down⟩:=fDive 0 0 (paiK edgeT edgeT)
    (arms false (NC2.tree w)) (by decide) e
   unfold arms at down;split at down
   ·exact ih down
   ·exact tiny down
  | true=>
   change Ent (pair edgeT edgeT) (pair (NC2.tree w) leaf) at e
   rcases (pairLaw ..).mp e with a|a|a|a
   ·exact single a.2
   ·exact single a.1
   ·exact ih a
   ·exact tiny a
def Clean (p:TP):=¬Below (top star) p∧¬Below (top forkEdges) p
lemma childClean {p:TP} (clean:Clean p) (i:ST1.Br p):
  Clean (pt1 p i):=
 ⟨fun inner=>clean.1 (comp inner (region p i.val i.property.1)),
  fun inner=>clean.2 (comp inner (region p i.val i.property.1))⟩
lemma thin {p:TP} (clean:Clean p) (i j:ST1.Br p) (ne:i≠j):
  (brs (pt1 p i)).length=0∨(brs (pt1 p j)).length=0:=by
 classical
 apply Classical.byContradiction;intro both
 have positiveI:0<(brs (pt1 p i)).length:=Nat.pos_of_ne_zero (fun eq=>both (Or.inl eq))
 have positiveJ:0<(brs (pt1 p j)).length:=Nat.pos_of_ne_zero (fun eq=>both (Or.inr eq))
 apply clean.2
 let choose (k:Fin 2):=if k.val=0 then i else j
 apply NG.assign (ks:=paiK edgeT edgeT) (Subsingleton.elim _ _) choose
 ·intro a b eq
  dsimp [choose] at eq
  have la:=a.isLt;have lb:=b.isLt;apply Fin.ext
  split at eq<;>split at eq<;>first | omega | exact (ne eq).elim | exact (ne eq.symm).elim
 ·intro a;dsimp [choose,paiK]
  split
  ·exact edgesIn _ positiveI
  ·exact edgesIn _ positiveJ
lemma fullClean {T:TR1.RT 1} (h:CL1.Full T):Clean (top T):=by
 obtain ⟨w,_,⟨sub⟩,_⟩:=h
 refine ⟨?_,?_⟩
 ·intro e
  obtain ⟨a⟩:=BN.whole.mp e
  exact avoidsStar (CL1.let1 w) ((NB.exact ..).mpr ⟨sub.comp a⟩)
 ·intro e
  obtain ⟨a⟩:=BN.whole.mp e
  exact avoidsFork (CL1.let1 w) ((NB.exact ..).mpr ⟨sub.comp a⟩)
end ORO
section

namespace ORI -- OuterReserveIdeal
open ORO
open ST1 NC1 BS2
open NC2 (MT leaf)
open NB (real)
open BN (top star)
open CB
open NCE
open TR1
open CL1 (Full)
open FL (E)
open GE1 (peak peakS)
lemma unary (a:MT):NC2.push false a=MR1.unary a:=by
 unfold NC2.push MR1.unary
 congr 1;funext i;change Fin 1 at i
 have h:i=(0:Fin 1):=Subsingleton.elim _ _;subst i;rfl
lemma forL (a:MT):lisG [a,leaf]=NC2.push true a:=by
 unfold lisG NC2.push;congr 1;funext i;change Fin 2 at i
 have b:=i.isLt
 rcases (show i=0∨i=1 from by
  by_cases h:i.val=0
  ·exact Or.inl (Fin.ext h)
  ·exact Or.inr (Fin.ext (by change i.val=1;omega))) with rfl|rfl<;>rfl
lemma binaryCase {p:TP} {i j:Br p}
  (ne:i≠j) (cover:∀k:Br p,k=i∨k=j)
  {a:MT} (active:Iso (pt1 p i) (top (real a)))
  (end_:(brs (pt1 p j)).length=0):
  Iso p (top (real (NC2.push true a))):=by
 rw [←forL]
 apply graftIso p [i,j] [a,leaf] rfl (by simp [ne]) (fun k=>by simpa using cover k)
 intro ix;change Fin 2 at ix
 have b:=ix.isLt
 rcases (show ix=0∨ix=1 from by
  by_cases h:ix.val=0
  ·exact Or.inl (Fin.ext h)
  ·exact Or.inr (Fin.ext (by change ix.val=1;omega))) with rfl|rfl
 ·exact active
 ·exact ⟨leafOut _ end_,leafIn _⟩
lemma word (p:TP) (ok:Clean p):
  ∃w:List Bool,Iso p (top (real (NC2.tree w))):=by
 have branchCap:=BC1.atRoot p ((BN.binI p).mpr ok.1)
 cases bs:brs p with
 | nil=>exact ⟨[],leafOut _ (by simp [bs]),leafIn p⟩
 | cons i r=>
  cases r with
  | nil=>
   obtain ⟨w,I⟩:=word (pt1 p i) (childClean ok i)
   refine ⟨false::w,?_⟩
   change Iso p (top (real (NC2.push false (NC2.tree w))))
   rw [unary];exact unaryIso _ bs I
  | cons j rest=>
   have emp:rest=[]:=by
    apply List.length_eq_zero_iff.mp
    rw [bs] at branchCap;simp only [List.length_cons] at branchCap;omega
   subst rest
   have nd:=brND p
   have ne:i≠j:=by simpa [bs] using nd
   have covers (k:Br p):k=i∨k=j:=by simpa [bs] using inBr p k
   rcases thin ok i j ne with first | second
   ·obtain ⟨w,I⟩:=word (pt1 p j) (childClean ok j)
    exact ⟨true::w,binaryCase ne.symm (fun k=>(covers k).symm) I first⟩
   ·obtain ⟨w,I⟩:=word (pt1 p i) (childClean ok i)
    exact ⟨true::w,binaryCase ne covers I second⟩
termination_by mass p
decreasing_by all_goals exact sma ..
lemma fullIff (T:RT 1):Full T↔Clean (top T):=by
 refine ⟨fullClean,?_⟩
 intro h
 obtain ⟨w,iso⟩:=word (top T) h
 obtain ⟨a,b⟩:=iso
 apply (CL1.allWords T).mpr
 exact ⟨w,by simpa only [NC1.full] using isoMass ⟨a,b⟩,BN.whole.mp a,BN.whole.mp b⟩
lemma dow (T U:RT 1) (emb:E T U) (in_:Full U):Full T:=by
 have clean:=fullClean in_
 have sub:=BN.whole.mpr emb
 exact (fullIff T).mpr ⟨fun a=>clean.1 (NG.comp a sub),fun b=>clean.2 (NG.comp b sub)⟩
lemma smallObstruction {T:RT 1} (away:¬Full T):
  ∃P:RT 1,P.n≤5∧¬Full P∧E P T:=by
 classical
 have h:=fun clean=>away ((fullIff T).mpr clean)
 by_cases s:Below (top star) (top T)
 ·exact ⟨star,by decide +kernel,fun f=>(fullClean f).1 (NG.identity _),BN.whole.mp s⟩
 ·have fork:Below (top forkEdges) (top T):=Classical.byContradiction fun hn=>h ⟨s,hn⟩
  exact ⟨forkEdges,by decide +kernel,fun f=>(fullClean f).2 (NG.identity _),BN.whole.mp fork⟩
def Pool (pre:List (RT 1)) (T:RT 1):=¬Full T∧∀S∈pre,¬E S T
lemma oversize {pre:List (RT 1)} {v:Nat} {T:RT 1} (fits:5≤v)
  (huge:v<T.n) (out:¬Full T) (live:∀S∈pre,¬E S T):
  v-4≤peak v (Pool pre):=by
 obtain ⟨P,small,away,⟨sub⟩⟩:=smallObstruction out
 obtain ⟨xs,ok,len,allow⟩:=MP1.reserve sub v (by omega) (by omega)
 have bound:=(peakS v (Pool pre)).2 xs ok (by
  intro x hx
  obtain ⟨_,a,⟨b⟩⟩:=allow x hx
  exact ⟨fun h=>away (dow _ _ a h),fun S hs ⟨e⟩=>live _ hs ⟨b.comp e⟩⟩)
 omega
end ORI
end

namespace OH -- OuterHistory
open TR1 ST1 GE1 CL1 OC FL
lemma fullBinary {T:RT 1} (h:Full T):BF.binary T:=by
 obtain ⟨s,_,emb,_⟩:=h
 apply BF.closed emb
 apply (BN.binI _).mpr
 intro no
 have tree (xs:List Bool):BB.BC3 (NC2.tree xs):=by
  induction xs with
  | nil=>exact BB.binL
  | cons x xs ih=>
   apply BB.binG (show NC2.arity x≤2 by cases x<;>decide)
   intro i;unfold NC2.arms;split
   ·exact ih
   ·exact BB.binL
 exact tree _ ((NB.exact ..).mpr (BN.whole.mp no))
lemma fanCuts {s:Nat} {pre rest:List (RT 1)} {cut:RT 1}
  (play:TL s (pre++cut::rest)) (optimal:(pre++cut::rest).length=peak s (fun _:RT 1=>True))
  (large:2^999≤ s) (comb:Full cut):
  (∃T∈pre,SF.Ideal SF.cherry T)∧(∃T∈pre,SF.Ideal SF.path3 T):=by
 obtain ⟨a,b,eq,first,case_⟩:=splitAt BF.binary pre
 rcases case_ with rfl|⟨P,tail,rfl,bin⟩
 ·rw [List.append_nil] at eq
  subst pre
  exact BF.bothHits play optimal first (fullBinary comb) (by omega)
 ·subst pre
  rw [List.append_assoc,List.cons_append] at play optimal
  obtain ⟨⟨X,hx,px⟩,⟨Y,hy,py⟩⟩:=BF.bothHits play optimal first bin (by omega)
  exact ⟨⟨X,List.mem_append_left _ hx,px⟩,⟨Y,List.mem_append_left _ hy,py⟩⟩
lemma startBig {s:Nat} (h:2^999≤ s):4096≤ s:=by
 exact Nat.le_trans (Nat.pow_le_pow_right (by decide:0<2) (by decide:12≤999)) h
lemma coarseBudget {v k D:Nat} (big:4096≤v) (tags:k≤SS.E 7 v)
  (width:D≤SS.E 4 v):v+2+k+2*D+2≤SS.E 12 v:=by
 have h4:=ORB.baseLE 4 v
 have h47:SS.E 4 v≤SS.E 7 v:=ORB.baseLE 3 _
 have h7:=ORB.baseLE 7 v
 have bd:=ORB.expLinear (x:=SS.E 7 v) (by omega)
 have h8:v+2+k+2*D+2≤SS.E 8 v:=by
  rw [show 8=7+1 by decide,SS.expStep];omega
 exact Nat.le_trans h8 (ORB.baseLE 4 _)
lemma excludesSupply {s k D:Nat} {pre rest:List (RT 1)} {cut:RT 1}
  (v:=s+pre.length) (clock:v=s+pre.length:=by rfl)
  (play:TL s (pre++cut::rest)) (optimal:(pre++cut::rest).length=peak s (fun _:RT 1=>True))
  (large:2^999≤v) (first:∀T∈pre,¬Full T)
  (c:Chart rest k D) (tags:k≤SS.E 4 v) (width:D≤SS.E 4 v)
  (f:CT.Tr→RT 1)
  (cost:∀z,SS.sorted z→(f z).n≤SS.cost z)
  (order:∀x y,SS.sorted x→SS.sorted y→E (f x) (f y)→ CT.below x y)
  (out1:∀z,SS.sorted z→¬Full (f z)):
  ∃T∈pre,∃z,SS.sorted z∧E T (f z):=by
 classical
 apply Classical.byContradiction;intro unhit
 obtain ⟨ts,good,clock',allowed⟩:=SS.sch v large
 obtain ⟨vs,map,typed⟩:=BF.convert good allowed
 let lift (z:{z // SS.sorted z}):=f z.val
 have h:=TR1.tra (le':=FL.E) (w':=RT.n) lift
  (fun {x y} cmp=>order x.val y.val x.property y.property cmp)
  (fun x=>cost x.val x.property) typed
 let warm:=vs.map lift
 have warmLength:warm.length=ts.length:=by have:=congrArg List.length map;simpa [warm] using this
 have rep (U) (hu:U∈warm):∃z,SS.sorted z∧U=f z:=by
  obtain ⟨z,_,rfl⟩:=List.mem_map.mp hu
  exact ⟨z.val,z.property,rfl⟩
 obtain ⟨before,after,_⟩:=splitL play
 have prefix_:=DE.join before (show TL (s+pre.length) warm by simpa [←clock] using! h) (by
  intro T ht U hu cmp
  obtain ⟨z,m,rfl⟩:=rep U hu;exact unhit ⟨T,ht,z,m,cmp⟩)
 have big:=startBig large
 let L:=4*v+256
 obtain ⟨C,len⟩:=refined c L D (fun T h=>Nat.le_trans (List.length_filter_le ..) (c.width T h))
 have cap:=coarseBudget big (labelBudget big tags width) width
 change v+2+k*radix L D+2*D+2≤SS.E 12 v at cap
 have money:v+1+(k*radix L D+2*D+2)≤ s+(pre++warm).length:=by
  simp only [List.length_append];omega
 have afterOk:TL (v+1) rest:=by simpa [clock] using! after.2.2
 have codes:=CC1.replay C.tag C.slots _ D _ afterOk C.tags len C.cost C.sound
 have total:=DE.join prefix_ (relax codes money) (by
  intro X hx Y hy cmp
  obtain ⟨T,_,rfl⟩:=List.mem_map.mp hy
  have is:=ORI.dow _ _ cmp (OR.code_full ..)
  rcases List.mem_append.mp hx with a|b
  ·exact first X a is
  ·obtain ⟨z,m,rfl⟩:=rep X b;exact out1 z m is)
 have lim:=(peakS s (fun _:RT 1=>True)).2 _ total (fun _ _=>trivial)
 simp only [List.length_append,List.length_map,List.length_cons] at lim optimal
 omega
end OH
section

namespace NCT -- NativeChartTheorem
open TR1 ST1 GE1 CL1 FL NC NCE
open BN (top)
open NCB (degreeNative heightBound capacity)
def Z (v:Nat):=(2*v+1)^(v+1)
noncomputable def form (T:RT 1):=des1 (top T)
noncomputable def tag (T:RT 1):=NCL.tag (form T)
noncomputable def slots (T:RT 1):=xyz (form T)
lemma slotCosts (T:RT 1):(slots T).sum≤T.n:=by
 have bound:=NCO.weight (form T)
 unfold form at bound
 rw [nodeCount,NC1.full] at bound
 exact bound
lemma compare (S T:RT 1) (eq:tag S=tag T) (fit:CR1.fits (slots S) (slots T)):E S T:=by
 have cmp:=NCO.chartOrder (form S) (form T) (NCL.tagEq eq) fit
 exact BN.whole.mp (NG.comp (des2 (top S)).1.1
  (NG.comp (BN.whole.mpr ((NB.exact ..).mp cmp)) (des2 (top T)).1.2))
private lemma paid {s:Nat} {pre:List (RT 1)} (h:TL s pre):∀T∈pre,T.n≤ s+pre.length:=by
 induction pre generalizing s with
 | nil=>simp
 | cons X xs ih=>
  intro T mem
  rcases List.mem_cons.mp mem with rfl|inside
  ·have a:=h.1;simp only [List.length_cons];omega
  ·have a:=ih h.2.2 _ inside;simp only [List.length_cons];omega
lemma formBound {s:Nat} {pre rest:List (RT 1)} {cut:RT 1}
  (play:TL s (pre++cut::rest)) (optimal:(pre++cut::rest).length=peak s (fun _:RT 1=>True))
  (large:2^999≤ s) (comb:Full cut) (T:RT 1) (hT:T∈rest):size (form T)≤Z (s+pre.length):=by
 obtain ⟨⟨C,hC,ci⟩,⟨R,hR,ri⟩⟩:=OH.fanCuts play optimal large comb
 obtain ⟨prior,post,cross⟩:=splitL play
 have ca:¬Below (top C) (top T):=fun e=>cross C hC T (List.mem_cons_of_mem _ hT) (BN.whole.mp e)
 have ra:¬Below (top R) (top T):=fun e=>cross R hR T (List.mem_cons_of_mem _ hT) (BN.whole.mp e)
 have oa:¬Below (top cut) (top T):=fun e=>post.2.1 T hT (BN.whole.mp e)
 exact capacity (form T) (degreeNative (top T) (paid prior _ hC) (paid prior _ hR) ci ri ca ra)
  (Nat.le_trans (heightBound comb post.1 (top T) oa) (Nat.le_succ _))
noncomputable def charts {s:Nat} {pre rest:List (RT 1)} {cut:RT 1}
  (play:TL s (pre++cut::rest)) (optimal:(pre++cut::rest).length=peak s (fun _:RT 1=>True))
  (large:2^999≤ s) (comb:Full cut):
  OC.Chart rest (4^(Z (s+pre.length)+1)) (3*Z (s+pre.length)) where
 tag:=tag
 slots:=slots
 tags T h:=NCL.tagBound (form T) (formBound play optimal large comb T h)
 width T h:=by
  change (xyz (form T)).length≤_
  rw [NCL.width]
  exact Nat.mul_le_mul_left 3 (formBound play optimal large comb T h)
 cost T _:=slotCosts T
 sound S _ T _:=compare S T
lemma budget {v:Nat} (big:4096≤v):
  4^(Z v+1)≤SS.E 4 v∧3*Z v≤SS.E 4 v:=by
 have b:=ORB.charts big
 have low:3≤4^((v+1)^(v+1)+1)+1:=by
  have:=Nat.pow_le_pow_right (by decide:0<4) (show 1≤(v+1)^(v+1)+1 by omega)
  omega
 exact ⟨Nat.le_trans (Nat.pow_le_pow_left (by decide:4≤16) _) b.2,
  Nat.le_trans (Nat.mul_le_mul_right (Z v) low) b.1⟩
end NCT
end

namespace CE -- CombEarly
open TR1 CL1 FL
open GE1 (peak peakS)
open CT (Tr degree below)
open CR1 (tower)
def trW (a:Nat) (x:Tr):Word:=⟨a,[x.1,x.2.1,x.2.2]⟩
lemma layerWeight (a:Nat) (x:Tr):weight (trW a x)=(7+a)+degree x:=by
 simp [trW,weight,forks,degree];omega
lemma layerOrder (a b:Nat) (x y:Tr):
  E (tree (trW a x)) (tree (trW b y))↔a≤b∧below x y:=by
 rw [cooO (s:=trW a x) (t:=trW b y) rfl]
 simp [xyz,trW,CR1.fits,below,OQ.below,Nat.add_assoc]
lemma plane (a d:Nat):
  ∃xs:List (RT 1),TL (7+a+d) xs∧7+a+d+xs.length+3=7+a+tower (d+1)∧
  ∀T∈xs,∃x,T=tree (trW a x):=by
 obtain ⟨ys,h,len⟩:=CT.can (7+a) d
 refine ⟨ys.map (fun x=>tree (trW a x)),TR1.tra _ (fun e=>((layerOrder ..).mp e).2)
  (fun x=>Nat.le_of_eq ((cost _).trans (layerWeight _ _))) h,by simpa using len,?_⟩
 intro T hT;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hT;exact ⟨x,rfl⟩
lemma lower {u:Nat} (big:4096≤u):4+tower (tower (u-7)-1)≤u+peak u Full:=by
 obtain ⟨first,hf,firstEnd,forms⟩:=plane 1 (u-8)
 have eq:7+1+(u-8)=u:=by omega
 rw [eq] at hf firstEnd;rw [show u-8+1=u-7 by omega] at firstEnd
 let v:=u+first.length
 have vbig:7≤v:=by dsimp [v];omega
 obtain ⟨second,hs,secondEnd,shape⟩:=plane 0 (v-7)
 rw [show 7+0+(v-7)=v by omega] at hs secondEnd
 have both:=DE.join hf hs (by
  intro x hx y hy
  obtain ⟨a,rfl⟩:=forms x hx;obtain ⟨b,rfl⟩:=shape y hy
  exact fun e=>(by decide:¬1≤0) ((layerOrder ..).mp e).1)
 have cap:=(peakS u Full).2 _ both (by
  intro T hT
  rcases List.mem_append.mp hT with h|h
  ·obtain ⟨a,rfl⟩:=forms T h;exact ⟨_,can1 _⟩
  ·obtain ⟨a,rfl⟩:=shape T h;exact ⟨_,can1 _⟩)
 have base:v-7+1=tower (u-7)-1:=by dsimp [v];omega
 rw [base] at secondEnd
 dsimp [v] at secondEnd;simp only [List.length_append] at cap;omega
lemma first {pre xs:List (RT 1)} {u:Nat} {cut:RT 1}
  (valid:TL u (pre++cut::xs)) (perm:ST1.Permit Full (pre++cut::xs)):
  ∃T,Full T∧T.n≤u∧∀x∈xs,¬E T x:=by
 cases pre with
 | nil=>exact ⟨cut,perm _ (by simp),valid.1,valid.2.1⟩
 | cons x pre=>
  exact ⟨x,perm _ (by simp),valid.1,fun T ht=>valid.2.1 T (List.mem_append_right _ (List.mem_cons_of_mem _ ht))⟩
lemma firstC2Bound {pre xs:List (RT 1)} {cut:RT 1} {u j:Nat}
  (big:4096≤u) (clock:j=u+pre.length) (valid:TL u (pre++cut::xs))
  (perm:ST1.Permit Full (pre++cut::xs)) (optimal:(pre++cut::xs).length=peak u Full)
  (hit:TA.AM2 cut):2^(u*u)<j:=by
 apply Nat.lt_of_not_ge;intro early
 obtain ⟨first,full,firstSize,unhit⟩:=first valid perm
 obtain ⟨_,phase,_⟩:=GE1.splitL valid
 rw [←clock] at phase
 have cover:=CC2.nativeEarly big (by omega:u≤j) phase hit full firstSize
  (fun T ht=>perm T (List.mem_append_right _ (List.mem_cons_of_mem _ ht))) unhit
 have idx:=CB1.beforeCut big early
 have large:=CB1.mono (show CC2.Q u j+CC2.Q u j+2≤tower (u-7)-1 by omega)
 have rival:=lower big
 simp only [List.length_append,List.length_cons] at optimal
 omega
end CE
section

namespace CL -- CombLate
open TR1 FL CL1
open CC2 (label Q view vieR)
open CT (Tr below degree)
open NS (Tag)
def padded (s:Word):Tr:=(s.initial,s.runs[0]?.getD 0,s.runs[1]?.getD 0)
lemma padCut {s:Word} (low:forks s≤2):E (tree s) (tree (double (padded s)))∧degree (padded s)≤weight s:=by
 rcases s with ⟨a,rs⟩
 cases rs with
 | nil=>
  constructor
  ·apply subRuns;apply NWQO.Sub.take (Nat.le_refl _);exact NWQO.nilSub _
  ·simp [degree,padded,weight,forks]<;>omega
 | cons b bs=>
  cases bs with
  | nil=>
   constructor
   ·apply subRuns;apply NWQO.Sub.take (Nat.le_refl _);apply NWQO.Sub.take (Nat.le_refl _)
    exact NWQO.nilSub _
   ·simp [degree,padded,weight,forks];omega
  | cons c cs=>
   cases cs with
   | cons=>simp [forks] at low
   | nil=>
    constructor
    ·exact ⟨NE.idEmb _⟩
    ·simp [degree,padded,weight,forks];omega
def strips (p t:Tr):Tag:=
 if t.1<p.1 then .sheet t.1 t.2.1 t.2.2
 else if t.2.1<p.2.1 then .sheet (p.1+t.2.1) t.1 t.2.2
 else .sheet (p.1+p.2.1+t.2.2) t.1 t.2.1
lemma stripSpec {p t:Tr} (avoid:¬below p t):
  ∃i x y,strips p t=.sheet i x y∧i<degree p∧max x y≤degree t:=by
 dsimp [below,OQ.below] at avoid
 unfold strips;(repeat' split)<;>
  refine ⟨_,_,_,rfl,?_,?_⟩<;>simp [degree]<;>omega
lemma stripsOrder {p t v:Tr} (cmp:NS.below (strips p t) (strips p v)):below t v:=by
 simp only [strips] at cmp
 (repeat' split at cmp)<;>simp only [NS.below] at cmp<;>dsimp [below,OQ.below]<;>omega
inductive Zone | path (r:Nat) | fork (a b:Nat) | two (t:Tr) | big
def zone (s:Word):Zone:=
 match s.runs with
 | []=>.path s.initial
 | [b]=>.fork s.initial b
 | [b,c]=>.two (s.initial,b,c)
 | _=>.big
lemma zones (s:Word):
  match zone s with
  | .path a=>s=single (.path a)
  | .fork a b=>s=single (.fork a b)
  | .two t=>s=double t
  | .big=>3≤forks s:=by
 rcases s with ⟨a,rs⟩
 cases rs with
 | nil=>rfl
 | cons b bs=>
  cases bs with
  | nil=>rfl
  | cons c cs=>cases cs with
   | nil=>rfl
   | cons=>simp [zone,forks]
def sel1 (j:Nat) (s:Word):Option Nat:=
 match zone s,CC2.tag j s with
 | .big,.sheet i _ _=>some i
 | _,_=>none
def col2 [DecidableEq α] (f:β→Option α):List β→List α
 | []=>[]
 | x::xs=>
  let ls:=col2 f xs
  match f x with
  | none=>ls
  | some a=>if a∈ls then ls else a::ls
lemma collection [DecidableEq α] {f:β→Option α} {xs:List β} {i:α}:
  i∈col2 f xs↔∃x∈xs,f x=some i:=by
 induction xs with
 | nil=>simp [col2]
 | cons x xs ih=>
  cases head:f x with
  | none=>
   rw [col2,head];change i∈col2 f xs↔_;rw [ih];constructor
   ·rintro ⟨y,hy,e⟩;exact ⟨y,List.mem_cons_of_mem _ hy,e⟩
   ·rintro ⟨y,hy,e⟩;rcases List.mem_cons.mp hy with rfl|tail
    ·rw [head] at e;contradiction
    ·exact ⟨y,tail,e⟩
  | some a=>
   simp only [col2,head]
   by_cases contains:a∈col2 f xs
   ·rw [if_pos contains,ih];constructor
    ·rintro ⟨y,h,eq⟩;exact ⟨y,List.mem_cons_of_mem _ h,eq⟩
    ·rintro ⟨y,hy,eq⟩;rcases List.mem_cons.mp hy with rfl|inT
     ·rw [head] at eq;cases eq;exact ih.mp contains
     ·exact ⟨y,inT,eq⟩
   ·rw [if_neg contains,List.mem_cons,ih];constructor
    ·rintro (rfl|⟨y,m,eq⟩)
     ·exact ⟨x,by simp,head⟩
     ·exact ⟨y,List.mem_cons_of_mem _ m,eq⟩
    ·rintro ⟨y,hy,eq⟩;rcases List.mem_cons.mp hy with rfl|inT
     ·rw [head] at eq;exact Or.inl (Option.some.inj eq).symm
     ·exact Or.inr ⟨y,inT,eq⟩
lemma dis1 [DecidableEq α] (f:β→Option α) (xs:List β):(col2 f xs).Nodup:=by
 induction xs with
 | nil=>exact .nil
 | cons x xs ih=>
  simp only [col2];split
  ·exact ih
  ·split<;>simp_all
lemma lengthCover [DecidableEq α] {ls:List α} (h:ls.Nodup) (all:List α) (inc:∀x∈ls,x∈all):ls.length≤all.length:=by
 induction ls generalizing all with
 | nil=>simp
 | cons x xs ih=>
  obtain ⟨dis1,tail⟩:=List.pairwise_cons.mp h
  have yes:=inc x (by simp)
  have a:=ih tail (all.erase x) (fun a ha=>(List.mem_erase_of_ne (Ne.symm (dis1 a ha))).mpr (inc a (List.mem_cons_of_mem _ ha)))
  rw [List.length_erase_of_mem yes] at a
  have:=List.length_pos_of_mem yes;simp;omega
noncomputable def used (j:Nat) (xs:List (RT 1)):=col2 (fun T=>sel1 j (view T)) xs
def latT (j:Nat) (p:Tr) (ids:List Nat) (s:Word):Tag:=
 match zone s with
 | .path a=>.line 0 a
 | .fork a b=>.sheet j a b
 | .two t=>strips p t
 | .big=>
  match CC2.tag j s with
  | .sheet i a b=>.sheet (j+1+ids.idxOf i) a b
  | .line i r=>.line (1+i) r
structure Site (cut:Word) (j:Nat) (s:Word):Prop where
 small:forks cut≤2
 cap:weight cut≤j
 survives:¬E (tree cut) (tree s)
private lemma strI {s t:Word} {j:Nat} (h:Site s j t) {v:Tr} (eq:zone t=.two v):
  ∃i x y,strips (padded s) v=.sheet i x y∧i<j∧max x y≤degree v:=by
 have rep:=zones t;rw [eq] at rep
 obtain ⟨pad,lim⟩:=padCut h.small
 have bad:¬below (padded s) v:=by
  intro e;apply h.survives;rw [rep];exact comp pad ((TA.order ..).mpr e)
 obtain ⟨i,x,y,e,idb,rk⟩:=stripSpec bad
 exact ⟨i,x,y,e,by have:=h.cap;omega,rk⟩
lemma occInfo {s:Word} {j i} (e:sel1 j s=some i):
  3≤forks s∧i=label j s∧∃a b vs,high j (xyz s)=a::b::vs:=by
 cases z:zone s<;>simp only [sel1,z] at e
 all_goals try {cases e}
 have hz:=zones s;rw [z] at hz
 cases v:high j (xyz s) with
 | nil=>simp [CC2.tag,v] at e
 | cons a as_=>
  cases as_ with
  | nil=>simp [CC2.tag,v] at e
  | cons b bs=>
   simp [CC2.tag,v] at e
   exact ⟨hz,e.symm,_,_,_,rfl⟩
lemma tagRoom {cut s:Word} {u j:Nat} (ids:List Nat) (site:Site cut j s) (width:forks s<u)
  (mem:∀i,sel1 j s=some i→ i∈ids):
  NS.Within (j+1+ids.length) (1+Q u j) (latT j (padded cut) ids s):=by
 unfold latT
 cases zz:zone s with
 | path=>change 0<1+_;omega
 | fork=>change j<j+1+_;omega
 | two t=>
  obtain ⟨i,_,_,eq,small,_⟩:=strI site zz
  change NS.Within _ _ (strips _ _)
  rw [eq];change i<_;omega
 | big=>
  cases eq:CC2.tag j s with
  | sheet i a b=>
   have present:=mem i (by simp [sel1,zz,eq])
   have:=List.idxOf_lt_length_of_mem present
   change j+1+ids.idxOf i<j+1+ids.length;omega
  | line i r=>
   have b:=CC2.tagRoom (j:=j) width;rw [eq] at b
   change i<Q u j at b;change 1+i<1+Q u j;omega
lemma tagCost {cut s:Word} {j:Nat} (ids:List Nat) (h:Site cut j s):
  NS.weight (latT j (padded cut) ids s)≤weight s:=by
 have form:=zones s
 cases z:zone s with
 | path a=>rw [latT,z];rw [z] at form;rw [form];change a≤1+a+0+2*0;omega
 | fork a b=>
  rw [latT,z];rw [z] at form;rw [form]
  simp [weight,single,forks,NS.weight];omega
 | two t=>
  obtain ⟨i,a,b,eq,_,maxi⟩:=strI h z
  simp only [latT,z,eq];rw [z] at form;rw [form]
  dsimp [weight,forks,double,CT.degree,NS.weight] at *;omega
 | big=>
  rw [latT,z];have prev:=CC2.tagCost j s
  cases tt:CC2.tag j s<;>simpa [tt,NS.weight] using prev
lemma tagOrder {cut s t:Word} {j:Nat} (ids:List Nat) (hs:Site cut j s) (ht:Site cut j t)
  (as_:(high j (xyz s)).length≤2) (at_:(high j (xyz t)).length≤2)
  (sMem:∀i,sel1 j s=some i→ i∈ids) (tMem:∀i,sel1 j t=some i→ i∈ids)
  (le:NS.below (latT j (padded cut) ids s) (latT j (padded cut) ids t)):E (tree s) (tree t):=by
 have formS:=zones s;have formT:=zones t
 simp only [latT] at le
 cases a:zone s<;>cases b:zone t<;>simp only [a,b] at formS formT le
 all_goals try contradiction
 case path.path x y=>
  rw [formS,formT,oneN,oneN];exact (NE.order ..).mpr le.2
 case fork.fork x y v z=>
  rw [formS,formT,oneN,oneN];exact (NE.order ..).mpr le.2
 case two.two v z=>
  rw [formS,formT,doubleNative,doubleNative];exact (TA.order ..).mpr (stripsOrder le)
 case big.big=>
  apply CC2.tagOrder as_ at_
  cases x:CC2.tag j s<;>cases y:CC2.tag j t<;>simp only [x,y,NS.below] at le ⊢
  all_goals try contradiction
  ·exact ⟨Nat.add_left_cancel le.1,le.2⟩
  ·exact ⟨FC2.injIdx (sMem _ (by simp [sel1,a,x])) (tMem _ (by simp [sel1,b,y])) (Nat.add_left_cancel le.1),le.2⟩
 case path.two=>obtain ⟨_,_,_,e,_,_⟩:=strI ht b;simp only [e,NS.below] at le
 case two.path=>obtain ⟨_,_,_,e,_,_⟩:=strI hs a;simp only [e,NS.below] at le
 case fork.two=>obtain ⟨_,_,_,e,sm,_⟩:=strI ht b;simp only [e,NS.below] at le;have:=le.1;omega
 case two.fork=>obtain ⟨_,_,_,e,sm,_⟩:=strI hs a;simp only [e,NS.below] at le;have:=le.1;omega
 case path.big=>cases e:CC2.tag j t<;>simp [e,NS.below] at le<;>(have:=le.1;omega)
 case big.path=>cases e:CC2.tag j s<;>simp [e,NS.below] at le
 case fork.big=>cases e:CC2.tag j t<;>simp only [e,NS.below] at le<;>first | contradiction | (have:=le.1;omega)
 case big.fork=>cases e:CC2.tag j s<;>simp only [e,NS.below] at le<;>first | contradiction | (have:=le.1;omega)
 case two.big=>
  obtain ⟨_,_,_,e,sm,_⟩:=strI hs a
  cases z:CC2.tag j t<;>simp only [z,e,NS.below] at le<;>first | contradiction | (have:=le.1;omega)
 case big.two=>
  obtain ⟨_,_,_,e,sm,_⟩:=strI ht b
  cases z:CC2.tag j s<;>simp only [z,e,NS.below] at le<;>first | contradiction | (have:=le.1;omega)
lemma nativeLate {u j:Nat} {xs:List (RT 1)} {cut first:RT 1}
  (big:4096≤u) (clock:u≤j) (h:TL j (cut::xs))
  (small:TA.AM2 cut) (start:Full first) (fee:first.n≤u)
  (allowed:ST1.Permit Full xs) (unhit:∀x∈xs,¬E first x):
  j+1+xs.length≤CR1.tower (j/4+(j+1+(used j xs).length)+2):=by
 obtain ⟨s,cs,low⟩:=smaF small
 have width (T) (ht:T∈xs):=firstCut (vieR start) (vieR (allowed T ht)) fee (unhit T ht)
 have scene (T) (ht:T∈xs):Site s j (view T):=⟨low,cs.1▸h.1,
  fun e=>h.2.1 T ht (comp cs.2.1 (comp e (vieR (allowed T ht)).2.2))⟩
 have thin (T) (ht:T∈xs):=atMostTwoHigh cs (vieR (allowed T ht)) low h.1 (h.2.1 T ht)
 have chosen (T) (ht:T∈xs) (i) (e:sel1 j (view T)=some i):i∈used j xs:=
  collection.mpr ⟨T,ht,e⟩
 have qty:(used j xs).length≤Q u j:=by
  have cap:=lengthCover (dis1 (fun T=>sel1 j (view T)) xs) (List.range (Q u j)) (by
   intro i hi;obtain ⟨T,ht,e⟩:=collection.mp hi
   exact List.mem_range.mpr ((occInfo e).2.1▸CC2.labelBound (width T ht)))
  simpa [used] using cap
 have room:=CB1.baseQ (j:=j) (show 1≤u by omega)
 exact NS.nativeHistory (fun T=>latT j (padded s) (used j xs) (view T)) h.2.2
  (B:=4*Q u j) (by omega) (by omega) (k:=j+1+(used j xs).length) (by omega) (l:=1+Q u j) (by omega)
  (CB1.lateBudget big clock)
  (fun T ht=>tagRoom _ (scene T ht) (width T ht) (chosen T ht))
  (fun T ht=>by rw [(vieR (allowed T ht)).1];exact tagCost _ (scene T ht))
  (fun x hx y hy cmp=>comp (vieR (allowed x hx)).2.1 (comp
   (tagOrder _ (scene x hx) (scene y hy) (thin x hx) (thin y hy) (chosen x hx) (chosen y hy) cmp)
   (vieR (allowed y hy)).2.2))
end CL
end

namespace CR2 -- CombReserve
open TR1 CL1 FL
open GE1 (peak peakS)
open FR1 (Alive smA)
def Pool (pre:List (RT 1)) (T:RT 1):=TM T∧Alive pre T
private lemma sumLe {xs ys:List Nat} (h:CR1.fits xs ys):xs.sum≤ys.sum:=by
 induction xs generalizing ys with
 | nil=>exact Nat.zero_le _
 | cons x xs ih=>
  cases ys with
  | nil=>contradiction
  | cons y ys=>exact Nat.add_le_add h.1 (ih h.2)
private lemma sumsEq {xs ys:List Nat} (h:CR1.fits xs ys) (e:ys.sum≤xs.sum):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys<;>simp_all [CR1.fits]
 | cons x xs ih=>
  cases ys with
  | nil=>contradiction
  | cons y ys=>
   have xy:=h.1;have tails:=sumLe h.2
   simp only [List.sum_cons] at e
   exact List.cons.injEq .. |>.mpr ⟨by omega,ih h.2 (by omega)⟩
lemma coordsInj {x y:Word} (eq:xyz x=xyz y):x=y:=by
 cases x;cases y;simp_all [xyz]
def ge (x y:Word):=decide (forks y<forks x∨forks y=forks x∧weight y≤weight x)
private lemma ordered {x y:Word} (ord:ge x y=true) (e:E (tree x) (tree y)):x=y:=by
 have f:=forkMono e
 have desc:=of_decide_eq_true ord
 have same:forks x=forks y:=by omega
 have wb:weight y≤weight x:=by omega
 apply coordsInj (sumsEq ((cooO same).mp e) ?_)
 dsimp [xyz,weight] at *;omega
lemma count (pre:List (RT 1)) (j:Nat) (us:List Word) (uniq:us.Nodup)
  (fit:∀s∈us,weight s≤j) (allow:∀s∈us,3≤forks s∧Alive pre (tree s)):
  us.length≤peak j (Pool pre):=by
 let vs:=us.mergeSort ge
 have perm:vs.Perm us:=List.mergeSort_perm ..
 have sorted:=List.pairwise_mergeSort (le:=ge)
  (fun a b c x y=>by simp [ge] at *;omega) (fun a b=>by simp [ge];omega) us
 have build {ts:List Word} (nd:ts.Nodup) (ord:ts.Pairwise (fun a b=>ge a b=true))
   (small:∀x∈ts,weight x≤j):TL j (ts.map tree):=by
  clear fit
  induction ts generalizing j with
  | nil=>trivial
  | cons s ts ih=>
   obtain ⟨d,nd⟩:=List.pairwise_cons.mp nd
   obtain ⟨o,so⟩:=List.pairwise_cons.mp ord
   refine ⟨by rw [cost];exact small s (by simp),?_,ih (j+1) nd so (fun z hz=>
    Nat.le_trans (small z (List.mem_cons_of_mem _ hz)) (by omega))⟩
   intro T ht e;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ht
   exact d z hz (ordered (o z hz) e)
 have legal:=build (perm.nodup_iff.mpr uniq) sorted (fun z hz=>fit z (perm.mem_iff.mp hz))
 have bound:=(peakS j (Pool pre)).2 _ legal (by
  intro T ht;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ht
  have p:=allow z (perm.mem_iff.mp hz);exact ⟨⟨z,can1 z,p.1⟩,p.2⟩)
 simpa only [List.length_map,perm.length_eq] using bound
def trunc:Nat→List Nat→List Nat
 | _,[]=>[]
 | k,a::xs=>min a k::trunc (k-a) xs
lemma truncLen (k:Nat) (xs:List Nat):(trunc k xs).length=xs.length:=by
 induction xs generalizing k<;>simp_all [trunc]
lemma truncSum {k:Nat} (xs:List Nat) (ok:k≤xs.sum):(trunc k xs).sum=k:=by
 induction xs generalizing k with
 | nil=>simp at ok;simp [trunc,ok]
 | cons a xs ih=>
  simp only [List.sum_cons] at ok
  simp only [trunc,List.sum_cons,ih (by omega:k-a≤xs.sum)]
  omega
lemma truncFits (k:Nat) (xs:List Nat):CR1.fits (trunc k xs) xs:=by
 induction xs generalizing k with
 | nil=>trivial
 | cons a xs ih=>exact ⟨Nat.min_le_left ..,ih _⟩
def clip (s:Word) (k:Nat):Word:=⟨min s.initial k,trunc (k-s.initial) s.runs⟩
lemma clipForks (s:Word) (k:Nat):forks (clip s k)=forks s:=truncLen ..
lemma clipSize {s:Word} {k:Nat} (fit:k≤(xyz s).sum):
  weight (clip s k)=1+k+2*forks s:=by
 have h:=truncSum (xyz s) fit
 dsimp [xyz,trunc] at h
 change 1+min s.initial k+(trunc (k-s.initial) s.runs).sum+2*forks (clip s k)=_
 rw [clipForks];omega
lemma clipEmb (s:Word) (k:Nat):E (tree (clip s k)) (tree s):=
 (cooO (clipForks s k)).mpr (truncFits k (xyz s))
lemma sizeFund {pre:List (RT 1)} {s:Word} {u j:Nat} (width:forks s<u) (out:3≤forks s)
  (live:Alive pre (tree s)) (huge:j<weight s):j-2*u≤peak j (Pool pre):=by
 let n:=j-2*u
 have fits (i:Nat) (hi:i<n):i≤(xyz s).sum:=by
  dsimp [n] at hi;dsimp [xyz,weight] at *;omega
 let zs:=(List.range n).map (clip s)
 have nod:zs.Nodup:=by
  apply List.pairwise_iff_getElem.mpr
  intro i k hi hk lt eq
  have lim:i<n:=by simpa [zs] using hi
  have lim':k<n:=by simpa [zs] using hk
  change ((List.range n).map _)[i]=((List.range n).map _)[k] at eq
  simp only [List.getElem_map,List.getElem_range] at eq
  have h:=congrArg weight eq;rw [clipSize (fits i lim),clipSize (fits k lim')] at h;omega
 have q:=count pre j zs nod (by
  intro x hx;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
  have lim:=List.mem_range.mp hi
  rw [clipSize (fits i lim)];dsimp [n] at lim;omega) (by
  intro x hx;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
  exact ⟨clipForks s i▸out,smA live (clipEmb s i)⟩)
 simpa [zs,n] using q
end CR2
section

namespace CC3 -- CombCompress
open TR1 CL1 FL CC2 CL
def diffDigit (j D x:Nat):=if j<x then 0 else x%D
def rems (j D:Nat) (s:Word):=(xyz s).map (diffDigit j D)
def series (u j:Nat) (s:Word):=pack (8*u+2) (rems j (8*u) s)
def slot (u j:Nat) (s:Word) (i:Nat):=j/4+32*series u j s+i
def put (j D p x:Nat):=if j<x then p else x/D
def wordMap (f:Nat→Nat) (s:Word):Word:=⟨f s.initial,s.runs.map f⟩
def code (u j:Nat) (s:Word) (i:Nat):=wordMap (put j (8*u) (slot u j s i)) s
lemma coordMap (f:Nat→Nat) (s:Word):xyz (wordMap f s)=(xyz s).map f:=rfl
lemma codeForks (u j:Nat) (s:Word) (i:Nat):forks (code u j s i)=forks s:=by simp [code,wordMap,forks]
private lemma remBound {u j:Nat} (big:4096≤u) (s:Word) {a:Nat} (h:a∈rems j (8*u) s):a+1<8*u+2:=by
 obtain ⟨x,_,rfl⟩:=List.mem_map.mp h
 unfold diffDigit;split
 ·omega
 ·have:=Nat.mod_lt x (by omega:0<8*u);omega
lemma slotBound {u j:Nat} (big:4096≤u) (late:2^(u*u)<j) (s:Word) (width:forks s<u)
  {i:Nat} (ii:i<32):j/4≤ slot u j s i∧slot u j s i≤j/3:=by
 have b:=packSmall (rems j (8*u) s) (fun _ h=>remBound big s h)
 have len:(rems j (8*u) s).length≤u:=by simpa [rems,xyz,forks] using width
 have exp:=Nat.pow_le_pow_right (by omega:0<8*u+2) len
 have room:=(CB1.cmpRm big late).1
 dsimp [slot,series];omega
private lemma fitsMap (f:Nat→Nat) (h:∀n,f n≤n) (xs:List Nat):CR1.fits (xs.map f) xs:=by
 induction xs with
 | nil=>trivial
 | cons x xs ih=>exact ⟨h _,ih⟩
lemma codeEmb {u j:Nat} (big:4096≤u) (late:2^(u*u)<j) {s:Word} (width:forks s<u)
  {i:Nat} (ii:i<32):E (tree (code u j s i)) (tree s):=by
 apply (cooO (s:=code u j s i) (t:=s) (codeForks ..)).mpr
 change CR1.fits ((xyz s).map (put j (8*u) (slot u j s i))) (xyz s)
 apply fitsMap
 intro x;unfold put;split
 ·have:=(slotBound big late s width ii).2;omega
 ·exact Nat.div_le_self ..
private lemma digitRange {u j:Nat} (big:4096≤u) (late:2^(u*u)<j) {x:Nat} (hx:x≤j):
  x/(8*u)<j/4:=by
 have wide:=(CB1.cmpRm big late).2
 have h:=Nat.mul_le_mul_left (x/(8*u)) (show 8≤8*u by omega)
 have prod:=Nat.div_mul_le_self x (8*u)
 omega
private lemma sumPut {j D p:Nat} (xs:List Nat):
  (xs.map (put j D p)).sum≤xs.length*(j/D)+(high j xs).length*p:=by
 induction xs with
 | nil=>simp [high]
 | cons x xs ih=>
  by_cases h:j<x
  ·have lift:=Nat.add_le_add_right ih p
   have enlarge:=Nat.le_add_right (xs.length*(j/D)+(high j xs).length*p+p) (j/D)
   have out:=Nat.le_trans lift enlarge
   simpa [put,high,h,Nat.succ_mul,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using out
  ·have le:x/D≤j/D:=by
    cases D with
    | zero=>simp
    | succ D=>exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) (by omega))
   simp [put,high,h,Nat.succ_mul] at ih ⊢;omega
lemma codeSize {u j:Nat} (big:4096≤u) (late:2^(u*u)<j) {s:Word} (width:forks s<u)
  (thin:(high j (xyz s)).length≤2) {i:Nat} (ii:i<32):weight (code u j s i)≤j:=by
 let p:=slot u j s i
 have s1:=sumPut (j:=j) (D:=8*u) (p:=p) (xyz s)
 have len:(xyz s).length≤u:=width
 have n1:=Nat.mul_le_mul_right (j/(8*u)) len
 have n2:=Nat.mul_le_mul_right p thin
 have n3:=Nat.div_mul_le_self j (8*u)
 rw [show j/(8*u)*(8*u)=8*(u*(j/(8*u))) by ac_rfl] at n3
 have clock:=(CB1.cmpRm big late).2
 have sl:=(slotBound big late s width ii).2
 change p≤j/3 at sl
 have rule (v:Word):weight v=1+(xyz v).sum+2*forks v:=by simp [weight,xyz,Nat.add_assoc]
 rw [rule,codeForks,code,coordMap]
 change 1+(List.map (put j (8*u) p) (xyz s)).sum+2*forks s≤j
 omega
private lemma decode {u j p:Nat} (big:4096≤u) (late:2^(u*u)<j) (pb:j/4≤p)
  (xs:List Nat) (ys:List Nat) (eq:xs.map (put j (8*u) p)=ys.map (put j (8*u) p))
  (digits:xs.map (diffDigit j (8*u))=ys.map (diffDigit j (8*u))):mask j xs=mask j ys:=by
 induction xs generalizing ys with
 | nil=>cases ys<;>simp_all [mask]
 | cons x xs ih=>
  cases ys with
  | nil=>simp at eq
  | cons y ys=>
   simp only [List.map_cons,List.cons.injEq] at eq digits;simp only [mask,List.map_cons,List.cons.injEq]
   refine ⟨?_,ih ys eq.2 digits.2⟩
   have e:=eq.1;have r:=digits.1
   by_cases xh:j<x<;>by_cases yh:j<y
   ·simp [xh,yh]
   ·simp [put,xh,yh] at e;have:=digitRange big late (by omega:y≤j);omega
   ·simp [put,xh,yh] at e;have:=digitRange big late (by omega:x≤j);omega
   ·simp [put,xh,yh] at e;simp [diffDigit,xh,yh] at r
    have xx:=Nat.mod_add_div x (8*u);have yy:=Nat.mod_add_div y (8*u)
    rw [e,r] at xx;simp [xh,yh];omega
lemma distinguish {u j:Nat} (big:4096≤u) (late:2^(u*u)<j) {s t:Word}
  (ws:forks s<u) (active:∃x∈xyz s,j<x)
  {i k:Nat} (is_:i<32) (it_:k<32) (eq:code u j s i=code u j t k):
  label j s=label j t∧i=k:=by
 obtain ⟨x,hx,highX⟩:=active
 let p:=slot u j s i
 let q:=slot u j t k
 have ps:=(slotBound big late s ws is_).1
 change j/4≤p at ps
 have raw:=congrArg xyz eq
 change (xyz s).map (put j (8*u) p)=(xyz t).map (put j (8*u) q) at raw
 have mem:p∈(xyz s).map (put j (8*u) p):=List.mem_map.mpr ⟨x,hx,by simp [put,highX]⟩
 rw [raw] at mem;obtain ⟨y,hy,r⟩:=List.mem_map.mp mem
 have equal:q=p:=by
  by_cases large:j<y
  ·simpa [put,large] using r
  ·simp [put,large] at r;have:=digitRange big late (by omega:y≤j);omega
 rw [equal] at raw
 have value:j/4+32*series u j t+k=j/4+32*series u j s+i:=equal
 have keys:series u j t=series u j s:=by omega
 have remEq:=packInj _ _ (fun _ h=>remBound big t h) (fun _ h=>remBound big s h) keys
 exact ⟨congrArg (pack (j+3)) (decode big late ps _ _ raw remEq.symm),by omega⟩
lemma fund {u j:Nat} (big:4096≤u) (late:2^(u*u)<j) {cut:RT 1}
  {pre xs:List (RT 1)} (h:TL j (cut::xs)) (small:TA.AM2 cut)
  (allowed:ST1.Permit Full xs) (width:∀T∈xs,forks (view T)<u)
  (live:∀T∈xs,FR1.Alive pre T):32*(used j xs).length≤GE1.peak j (CR2.Pool pre):=by
 classical
 let ids:=used j xs
 obtain ⟨s,cs,low⟩:=smaF small
 have pick (a:Nat) (ha:a∈ids):∃t:Word,3≤forks t∧forks t<u∧a=label j t∧
   (∃x∈xyz t,j<x)∧(high j (xyz t)).length≤2∧FR1.Alive pre (tree t):=by
  obtain ⟨T,ht,e⟩:=collection.mp ha
  obtain ⟨forks,eq,x,y,vs,large⟩:=occInfo e
  have m:x∈high j (xyz (view T)):=by rw [large];simp
  have large':=List.mem_filter.mp m
  have rep:=vieR (allowed T ht)
  exact ⟨_,forks,width _ ht,eq,⟨x,large'.1,of_decide_eq_true large'.2⟩,
   atMostTwoHigh cs rep low h.1 (h.2.1 T ht),FR1.smA (live T ht) rep.2.2⟩
 let f (a:Nat):=if h:a∈ids then (pick a h).choose else ⟨0,[]⟩
 have form {a:Nat} (h:a∈ids):3≤forks (f a)∧forks (f a)<u∧a=label j (f a)∧
   (∃x∈xyz (f a),j<x)∧(high j (xyz (f a))).length≤2∧FR1.Alive pre (tree (f a)):=by
  simpa [f,h] using (pick a h).choose_spec
 let batch (a:Nat):=(List.range 32).map (code u j (f a))
 have ident {a b i k} (ha:a∈ids) (hb:b∈ids) (ia:i<32) (ib:k<32)
   (e:code u j (f a) i=code u j (f b) k):a=b∧i=k:=by
  obtain ⟨af,aw,al,ac,_,_⟩:=form ha;obtain ⟨bf,bw,bl,_,_,_⟩:=form hb
  obtain ⟨k,h⟩:=distinguish big late aw ac ia ib e;exact ⟨al.trans (k.trans bl.symm),h⟩
 have len (ls:List Nat):(ls.flatMap batch).length=32*ls.length:=by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>simp [List.flatMap_cons,batch] at ih ⊢;rw [ih,Nat.mul_succ,Nat.add_comm]
 have nod (ls:List Nat) (dis1:ls.Nodup) (inc:∀a∈ls,a∈ids):(ls.flatMap batch).Nodup:=by
  induction ls with
  | nil=>exact .nil
  | cons a ls ih=>
   obtain ⟨apart,nd⟩:=List.pairwise_cons.mp dis1
   have ha:=inc a (by simp)
   apply List.pairwise_append.mpr
   refine ⟨?_,ih nd (fun z hz=>inc z (List.mem_cons_of_mem _ hz)),?_⟩
   ·apply List.pairwise_iff_getElem.mpr
    intro i k hi hk lt e
    change ((List.range 32).map _)[i]=((List.range 32).map _)[k] at e
    have ib:i<32:=by simpa [batch] using hi
    have kb:k<32:=by simpa [batch] using hk
    simp only [List.getElem_map,List.getElem_range] at e
    exact Nat.ne_of_lt lt (ident ha ha ib kb e).2
   ·intro v hv z hz eq
    obtain ⟨i,ib,hv⟩:=List.mem_map.mp hv
    obtain ⟨b,bh,bz⟩:=List.mem_flatMap.mp hz
    obtain ⟨k,kb,hz⟩:=List.mem_map.mp bz
    exact apart b bh (ident ha (inc b (List.mem_cons_of_mem _ bh))
     (List.mem_range.mp ib) (List.mem_range.mp kb) (hv.trans (eq.trans hz.symm))).1
 rw [←len ids]
 apply CR2.count _ _ _ (nod ids (dis1 _ _) (fun _ h=>h))
 ·intro z hz;obtain ⟨a,ha,hb⟩:=List.mem_flatMap.mp hz;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
  obtain ⟨_,w,_,_,thin,_⟩:=form ha;exact codeSize big late w thin (List.mem_range.mp hi)
 ·intro z hz;obtain ⟨a,ha,hb⟩:=List.mem_flatMap.mp hz;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
  obtain ⟨out,w,_,_,_,alive⟩:=form ha
  exact ⟨by rw [codeForks];exact out,FR1.smA alive (codeEmb big late w (List.mem_range.mp hi))⟩
end CC3
end

namespace VCE -- VerifiedCombExchange
open TR1 FL CL1
open TA (AM2)
open GE1 (peak peakS splitL)
open CC2 (view vieR)
def Ideal (T:RT 1):=∃U,AM2 U∧E T U
lemma down (T U:RT 1) (e:E T U) (h:Ideal U):Ideal T:=by
 obtain ⟨V,hv,u⟩:=h;exact ⟨V,hv,comp e u⟩
lemma included (h:AM2 T):Ideal T:=⟨T,h,⟨NE.idEmb _⟩⟩
lemma excluded (h:TM T):¬Ideal T:=fun ⟨_,small,cmp⟩=>CL1.dis h small cmp
lemma isLarge (h:Full T) (out:¬Ideal T):TM T:=by
 obtain ⟨s,rep⟩:=h
 by_cases low:forks s≤2
 ·exact False.elim (out (included (smallMember rep low)))
 ·exact ⟨s,rep,by omega⟩
lemma isSmall (h:Full T) (in_:Ideal T):AM2 T:=by
 obtain ⟨s,rep⟩:=h
 by_cases low:forks s≤2
 ·exact smallMember rep low
 ·exact False.elim (excluded ⟨s,rep,by omega⟩ in_)
private lemma outsideEq:GE1.Out Full Ideal=TM:=by
 funext T;exact propext ⟨fun h=>isLarge h.1 h.2,
  fun h=>⟨let ⟨s,rep,_⟩:=h;⟨s,rep⟩,excluded h⟩⟩
private lemma insideEq:GE1.Inside Full Ideal=AM2:=by
 funext T;exact propext ⟨fun h=>isSmall h.1 h.2,
  fun h=>⟨let ⟨s,rep,_⟩:=smaF h;⟨s,rep⟩,included h⟩⟩
private lemma com {pre:List (RT 1)} {u j:Nat} (clock:j=u+pre.length)
  (preOk:TL u pre) (large:ST1.Permit TM pre) (big:5≤j):
  2+CR1.tower (j+peak j (CR2.Pool pre)-4)≤u+peak u Full:=by
 let g:=peak j (CR2.Pool pre)
 obtain ⟨extra,h,allow,len⟩:=(peakS j (CR2.Pool pre)).1
 have combined:=DE.join preOk (clock▸h) (fun p hp T ht=>(allow T ht).2 p hp)
 have all:ST1.Permit TM (pre++extra):=fun T ht=>
  (List.mem_append.mp ht).elim (large T) (fun ht=>(allow T ht).1)
 let d:=j+g-5
 have next:u+(pre++extra).length=j+g:=by simp [List.length_append,clock,g,len,Nat.add_assoc]
 have off:5+d=j+g:=by dsimp [d];omega
 have height:d+1=j+g-4:=by dsimp [d];omega
 obtain ⟨ts,native,mem,extent⟩:=TA.attainable d
 rw [off,height] at extent;rw [off] at native
 have ok:=DE.join combined (next▸native)
  (fun x hx y hy=>CL1.dis (all x hx) (Or.inl (mem y hy)))
 have result:=(peakS u Full).2 _ ok (by
  intro T ht;rcases List.mem_append.mp ht with hx|hx
  ·obtain ⟨s,rep,_⟩:=all T hx;exact ⟨s,rep⟩
  ·obtain ⟨s,rep,_⟩:=smaF (Or.inl (mem T hx));exact ⟨s,rep⟩)
 rw [List.length_append] at result
 change 2+CR1.tower (j+g-4)≤_;omega
lemma aff1 (u:Nat) (big:4096≤u):GE1.Aff u Full Ideal:=by
 intro pre cut rest valid perm optimal out1 first later hl out
 let j:=u+pre.length
 have jbig:u≤j:=by simp [j]
 have phase:=(splitL valid).2.1
 have preOk:=(splitL valid).1
 have cross:=(splitL valid).2.2
 have pType (x) (h:x∈pre):=isLarge (perm x (List.mem_append_left _ h)) (out1 x h)
 have cType:=isSmall (perm cut (List.mem_append_right _ (by simp))) first
 have allow (x) (h:x∈rest):=perm x (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have live (x) (h:x∈rest):FR1.Alive pre x:=fun p hp=>cross p hp x (List.mem_cons_of_mem _ h)
 have late:=CE.firstC2Bound big (j:=j) rfl valid perm optimal cType
 obtain ⟨start,init,startWt,avoids⟩:=CE.first valid perm
 have cap (T) (ht:T∈rest):=firstCut (vieR init) (vieR (allow T ht)) startWt (avoids T ht)
 let count:=(CL.used j rest).length
 let g:=peak j (CR2.Pool pre)
 have limit:=CL.nativeLate big jbig phase cType init startWt allow avoids
 change j+1+rest.length≤CR1.tower (j/4+(j+1+count)+2) at limit
 have funded:=CC3.fund big late phase cType allow cap live
 change 32*count≤g at funded
 apply Nat.le_of_not_gt;intro oversize
 have rep:=vieR (allow later hl)
 have outsideRuns:3≤forks (view later):=by
  apply Nat.le_of_not_gt;intro neg;exact out (included (smallMember rep (by omega)))
 have chain:=CR2.sizeFund (cap later hl) outsideRuns (FR1.smA (live later hl) rep.2.2)
  (rep.1▸oversize:j<weight (view later))
 change j-2*u≤g at chain
 have room:=(CB1.cmpRm big late).2
 have compare:=CB1.mono (show j/4+(j+1+count)+2≤j+g-4 by omega)
 have reachable:=com (j:=j) rfl preOk pType (by omega)
 change 2+CR1.tower (j+g-4)≤u+peak u Full at reachable
 have endEq:u+peak u Full=j+1+rest.length:=by
  simp only [List.length_append,List.length_cons] at optimal;dsimp [j];omega
 omega
lemma finalC2 (u:Nat) (big:4096≤u):
  peak u Full=peak u TM+peak (u+peak u TM) AM2:=by
 have eq:=GE1.factor Full Ideal down (aff1 u big)
 rw [outsideEq,insideEq] at eq;exact eq
end VCE
section

namespace OA -- OuterAbsorption
open TR1 ST1 GE1 CL1 FL OC
def Non (T:RT 1):=¬Full T
noncomputable def cutWidth (T:RT 1):=max 2 (forks (CC2.view T))
lemma fitsCut {v:Nat} {T:RT 1} (large:5≤v) (comb:Full T) (fee:T.n≤v):
  2*cutWidth T+1≤v:=by
 have rep:=(CC2.vieR comb).1
 unfold weight at rep
 unfold cutWidth;omega
lemma affordableAt {s k D:Nat} {pre rest:List (RT 1)} {cut:RT 1}
  {v:Nat} (clock:v=s+pre.length)
  (play:TL s (pre++cut::rest))
  (optimal:(pre++cut::rest).length=peak s (fun _:RT 1=>True))
  (first:∀T∈pre,Non T) (comb:Full cut) (big:4096≤v)
  (c:Chart rest k D) (tags:k≤SS.E 4 v) (width:D≤SS.E 4 v)
  (thin:∀T∈rest,(high (4*v+256) (c.slots T)).length≤cutWidth cut):
  ∀T∈rest,Non T→T.n≤v:=by
 intro T ht non
 apply Nat.le_of_not_gt;intro huge
 obtain ⟨prior,post,cross⟩:=splitL play
 let g:=peak v (ORI.Pool pre)
 obtain ⟨⟨ex,good,has,len⟩,_⟩:=peakS v (ORI.Pool pre)
 have money:v-4≤g:=ORI.oversize (by omega) huge non (fun X hx=>
  cross X hx T (List.mem_cons_of_mem _ ht))
 have cost:cut.n≤v:=clock▸post.1
 have f:=fitsCut (by omega:5≤v) comb cost
 obtain ⟨C,dim_⟩:=refined c (4*v+256) _ thin
 have budget:=labelBudget big tags width
 have after:TL (v+1) rest:=clock▸post.2.2
 obtain ⟨ys,legal,all,better⟩:=OR.replay big money f budget after C.tag C.slots C.tags dim_ C.cost C.sound
 have ext:=DE.join prior (clock▸good) (fun X hx U hu=>(has U hu).2 X hx)
 have time:s+(pre++ex).length=v+g:=by simp only [List.length_append,len];dsimp [g];omega
 have both:=DE.join ext (time▸legal) (by
  intro X hx U hu cmp
  have is:=ORI.dow _ _ cmp (all U hu)
  rcases List.mem_append.mp hx with a|b
  ·exact first X a is
  ·exact (has X b).1 is)
 have bound:=(peakS s (fun _:RT 1=>True)).2 _ both (fun _ _=>trivial)
 change ex.length=g at len
 simp only [List.length_append,List.length_cons] at optimal bound
 omega
lemma globalAt (s:Nat) (aff:Aff s (fun _:RT 1=>True) Full):
  peak s (fun _:RT 1=>True)=peak s Non+peak (s+peak s Non) Full:=by
 have fact:=factor (fun _:RT 1=>True) Full ORI.dow aff
 have out1:Out (fun _:RT 1=>True) Full=Non:=by
  funext T;apply propext;exact ⟨And.right,fun h=>⟨trivial,h⟩⟩
 have inside:Inside (fun _:RT 1=>True) Full=Full:=by
  funext T;apply propext;exact ⟨And.right,fun h=>⟨trivial,h⟩⟩
 simpa only [out1,inside] using fact
end OA
end

namespace MS2 -- MarkedSpines
open NC (Form build base WFm)
open NB (Ent gft ctorLaw)
open NC2 (MT leaf ident compose leafAt push)
open CM (entC)
open MR1 (unary stem)
open CL1 (Word forks weight let1)
inductive RunC (v:Nat):Nat→Form→Prop
 | last {k l e kids} (large:v≤k):RunC v 1 (.node k l e kids)
 | skip {k l e kids n s} (child:s∈kids) (rest:RunC v n s):
   RunC v n (.node k l e kids)
 | take {k l e kids n s} (large:v≤k) (child:s∈kids) (rest:RunC v n s):
   RunC v (n+1) (.node k l e kids)
lemma stemMap {a b:Nat} {s t:MT} (le:a≤b) (h:Ent s t):
  Ent (stem a s) (stem b t):=by
 induction a generalizing b with
 | zero=>exact compose h (MR1.intS b t)
 | succ a ih=>
  cases b with
  | zero=>omega
  | succ b=>
   exact (ctorLaw ..).mpr (Or.inl ⟨rfl,id,fun _ _ e=>e,fun _=>ih (by omega)⟩)
lemma childBase {s:MT} {kids:List MT} (h:s∈kids) (l e:Nat):
  Ent s (base l e kids):=by
 have mem:s∈NC.arms l e kids:=by simp [NC.arms,h]
 obtain ⟨i,eq⟩:=List.mem_iff_get.mp mem
 exact entC _ _ i (eq▸ident _)
lemma forkBase {s t:MT} {kids:List MT} (mem:t∈kids) (h:Ent s t)
  {l e:Nat} (branch:2≤l+e+kids.length):Ent (push true s) (base l e kids):=by
 let arms:=NC.arms l e kids
 have enough:2≤arms.length:=by simpa [arms,NC.arms,Nat.add_assoc] using branch
 have ht:t∈arms:=by simp [arms,NC.arms,mem]
 obtain ⟨i,eq⟩:=List.mem_iff_get.mp ht
 let j:Fin arms.length:=if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
 have ne:i≠j:=by intro z;have:=congrArg Fin.val z;dsimp [j] at this;split at this<;>simp only [Fin.val_mk] at this<;>omega
 let f (d:Fin (NC2.arity true)):=if d.val=0 then i else j
 apply (ctorLaw ..).mpr
 apply Or.inl
 refine ⟨rfl,f,?_,?_⟩
 ·intro a b ab;apply Fin.ext
  have ha:a.val<2:=a.isLt
  have hb:b.val<2:=b.isLt
  by_cases az:a.val=0<;>by_cases bz:b.val=0
  ·omega
  ·exact (ne (by simpa [f,az,bz] using ab)).elim
  ·exact (ne (by simpa [f,az,bz] using ab.symm)).elim
  ·omega
 ·intro a
  by_cases az:a.val=0
  ·simpa [NC2.arms,f,az,←eq] using h
  ·simpa [NC2.arms,f,az] using leafAt (arms.get j)
private lemma unaryPush (s:MT):push false s=unary s:=by
 apply congrArg (gft 0);funext i
 have h:i.val=0:=by have:=i.isLt;change i.val<1 at this;omega
 simp [NC2.arms,h]
private lemma prepend (a:Nat) (rest:List Bool):
  NC2.tree (List.replicate a false++rest)=stem a (NC2.tree rest):=by
 induction a with
 | zero=>rfl
 | succ a ih=>simp only [List.replicate_succ,List.cons_append,NC2.tree,stem,unaryPush,ih]
private lemma lastWord (a:Nat):NC2.tree (let1 ⟨a,[]⟩)=stem a leaf:=by
 simpa [let1,CC1.spine] using! prepend a []
private lemma moreWord (a b:Nat) (bs:List Nat):
  NC2.tree (let1 ⟨a,b::bs⟩)=stem a (push true (NC2.tree (let1 ⟨b,bs⟩))):=by
 simpa [let1,CC1.spine,List.flatMap_cons,NC2.tree] using
  prepend a (true::let1 ⟨b,bs⟩)
lemma assemble {v n:Nat} {F:Form} (h:RunC v n F) (wf:WFm F)
  (s:Word) (budget:weight s≤v) (count:forks s<n):
  Ent (NC2.tree (let1 s)) (build F):=by
 induction h generalizing s with
 | last large=>
  rw [build]
  obtain ⟨a,rs⟩:=s
  cases rs with
  | nil=>
   rw [lastWord];apply stemMap _ (leafAt _)
   simp [weight,forks] at budget;omega
  | cons=>simp [forks] at count
 | @skip k l e kids n child mem rest ih=>
  rw [WFm] at wf;rw [build]
  have target:=childBase (List.mem_map_of_mem (f:=build) mem) l e
  exact compose (ih (wf.2 child mem) s budget count) (compose target (MR1.intS k _))
 | @take k l e kids n child large mem rest ih=>
  rw [WFm] at wf;rw [build]
  obtain ⟨a,rs⟩:=s
  cases rs with
  | nil=>
   rw [lastWord];apply stemMap _ (leafAt _)
   simp [weight,forks] at budget;omega
  | cons b bs=>
   rw [moreWord]
   have enough:2≤l+e+kids.length:=by
    have pos:=List.length_pos_of_mem mem
    have:=wf.1;omega
   have cost:weight ⟨b,bs⟩≤v:=by
    simp [weight,forks] at budget ⊢;omega
   have cnt:forks ⟨b,bs⟩<n:=by
    simp [forks] at count ⊢;omega
   apply stemMap _ (forkBase (List.mem_map_of_mem (f:=build) mem)
    (ih (wf.2 child mem) _ cost cnt) (by simpa using enough))
   simp [weight,forks] at budget;omega
lemma cap {v n:Nat} {F:Form} {s:Word} (h:RunC v n F) (wf:WFm F)
  (budget:weight s≤v)
  (survives:¬Nonempty (TR1.EmbT (CL1.tree s) (NB.real (build F)))):
  n≤forks s:=by
 apply Nat.le_of_not_gt
 intro bad;exact survives ((NB.exact ..).mp (assemble h wf s budget bad))
end MS2
section

namespace ML -- MarkedLocations
open NC (Form xyz WFm)
abbrev Site:=List Nat × Fin 3
def atNode (L k l e:Nat):List Site:=
 (if L<k then [([],0)] else [])++
 (if L<l then [([],1)] else [])++
 (if L<e then [([],2)] else [])
def under (i:Nat) (s:Site):Site:=(i::s.1,s.2)
lemma underInj {i:Nat} {x y:Site} (eq:under i x=under i y):x=y:=by
 have a:=congrArg (fun s:Site=>s.1) eq
 have b:=congrArg (fun s:Site=>s.2) eq
 exact Prod.ext (List.cons.inj a).2 b
def forest (i:Nat):List (List Site)→List Site
 | []=>[]
 | a::as=>a.map (under i)++forest (i+1) as
def hot (L:Nat):Form→List Site
 | .node k l e kids=>atNode L k l e++forest 0 (kids.map (hot L))
def Com (p q:Site):=p.2=0∧q.2=0∧(p.1 <+:q.1∨q.1 <+:p.1)
def Conflict (p q:Site):=¬Com p q
lemma inRoot {L k l e} {p:Site}:p∈atNode L k l e↔
  (p=([],0)∧L<k)∨(p=([],1)∧L<l)∨(p=([],2)∧L<e):=by
 by_cases a:L<k<;>by_cases b:L<l<;>by_cases c:L<e<;>
  simp [atNode,a,b,c,or_assoc]
lemma rootCount (L k l e:Nat):
  (atNode L k l e).length=(CL1.high L [k,l,e]).length:=by
 by_cases a:L<k<;>by_cases b:L<l<;>by_cases c:L<e<;>
  simp [atNode,CL1.high,a,b,c]
lemma rootNodup (L k l e:Nat):(atNode L k l e).Nodup:=by
 by_cases a:L<k<;>by_cases b:L<l<;>by_cases c:L<e<;>
  simp [atNode,a,b,c]<;>decide
lemma forC (i:Nat) (ss:List (List Site)):
  (forest i ss).length=(ss.map List.length).sum:=by
 induction ss generalizing i with
 | nil=>rfl
 | cons a as ih=>simp [forest,ih]
lemma highAppend (L:Nat) (xs ys:List Nat):CL1.high L (xs++ys)=CL1.high L xs++CL1.high L ys:=by
 simp [CL1.high,List.filter_append]
lemma count (L:Nat) (f:Form):(hot L f).length=(CL1.high L (xyz f)).length:=by
 cases f with
 | node k l e kids=>
  have h (cs:List Form) (sub:∀g∈cs,(hot L g).length=(CL1.high L (xyz g)).length):
    ((cs.map (hot L)).map List.length).sum=(CL1.high L (cs.flatMap xyz)).length:=by
   induction cs with
   | nil=>rfl
   | cons a as ih=>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,highAppend,List.length_append]
    rw [sub a (by simp),ih (fun x hx=>sub x (List.mem_cons_of_mem _ hx))]
  simp only [hot,xyz,List.length_append,forC,rootCount,highAppend]
  rw [h kids (fun g _=>count L g)]
termination_by sizeOf f
decreasing_by have:=List.sizeOf_lt_of_mem (by assumption);simp_wf;omega
lemma forestMem {i} {ss:List (List Site)} {p:Site}:
  p∈forest i ss↔∃j:Fin ss.length,∃q∈ss.get j,p=under (i+j.val) q:=by
 induction ss generalizing i p with
 | nil=>exact ⟨fun h=>False.elim (by simp [forest] at h),fun ⟨j,_⟩=>j.elim0⟩
 | cons a as ih=>
  constructor
  ·intro h
   rcases List.mem_append.mp h with m|n
   ·obtain ⟨q,hq,rfl⟩:=List.mem_map.mp m
    exact ⟨⟨0,by simp⟩,q,hq,by simp⟩
   ·obtain ⟨j,q,hq,rfl⟩:=ih.mp n
    exact ⟨j.succ,q,hq,by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩
  ·rintro ⟨j,q,hq,rfl⟩
   refine Fin.cases ?_ (fun ix=>?_) j hq
   ·intro q0;exact List.mem_append_left _ (by simpa using (List.mem_map_of_mem (f:=under i) q0))
   ·intro qj;apply List.mem_append_right;apply ih.mpr
    exact ⟨ix,q,qj,by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩
lemma forestNodup (i:Nat) (ss:List (List Site)) (all:∀a∈ss,a.Nodup):(forest i ss).Nodup:=by
 induction ss generalizing i with
 | nil=>exact List.Pairwise.nil
 | cons a as ih=>
  apply List.pairwise_append.mpr
  refine ⟨List.Pairwise.map (under i) (by
   intro x y diff eq
   exact diff (underInj eq)) (all a (by simp)),
   ih _ (fun x hx=>all x (List.mem_cons_of_mem _ hx)),?_⟩
  intro p hp q hq eq
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp hp
  obtain ⟨j,y,_,rfl⟩:=forestMem.mp hq
  have:=(List.cons.inj (congrArg Prod.fst eq)).1
  omega
lemma nodup (L:Nat) (f:Form):(hot L f).Nodup:=by
 cases f with
 | node k l e kids=>
  rw [hot]
  apply List.pairwise_append.mpr
  refine ⟨rootNodup ..,forestNodup _ _ ?_,?_⟩
  ·intro a ha;obtain ⟨g,hg,rfl⟩:=List.mem_map.mp ha;exact nodup L g
  ·intro x hx y hy eq
   have nil_:x.1=[]:=by rcases inRoot.mp hx with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩<;>rfl
   obtain ⟨_,_,_,rfl⟩:=forestMem.mp hy
   rw [eq] at nil_;contradiction
termination_by sizeOf f
decreasing_by decreasing_tactic
end ML
end

namespace MC1 -- MarkedConflict
open ML NC MS2
def Aligned (xs:List Site):=∀p∈xs,∀q∈xs,Com p q
lemma unwrap {i j:Nat} {p q:Site} (h:Com (under i p) (under j q)):
  i=j∧Com p q:=by
 obtain ⟨a,b,h⟩:=h
 rcases h with h|h
 ·obtain ⟨eq,sub⟩:=List.cons_prefix_cons.mp h
  exact ⟨eq,a,b,Or.inl sub⟩
 ·obtain ⟨eq,sub⟩:=List.cons_prefix_cons.mp h
  exact ⟨eq.symm,a,b,Or.inr sub⟩
lemma oneChild (i:Nat) (ss:List (List Site)) (live:0<(forest i ss).length)
  (align:Aligned (forest i ss)):∃a∈ss,0<a.length∧
   a.length=(forest i ss).length∧Aligned a:=by
 induction ss generalizing i with
 | nil=>contradiction
 | cons a as ih=>
  cases a with
  | nil=>
   have eq:forest i ([]::as)=forest (i+1) as:=rfl
   rw [eq] at live align ⊢
   obtain ⟨u,hu,r⟩:=ih _ live align
   exact ⟨u,List.mem_cons_of_mem _ hu,r⟩
  | cons p ps=>
   let xs:=p::ps
   have mem {u:Site} (h:u∈xs):under i u∈forest i (xs::as):=
    List.mem_append_left _ (List.mem_map_of_mem h)
   have later:forest (i+1) as=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have cmp:=align (under i p) (mem List.mem_cons_self) u (List.mem_append_right _ hu)
    obtain ⟨j,z,_,rfl⟩:=forestMem.mp hu
    have:=(unwrap cmp).1;omega
   exact ⟨xs,List.mem_cons_self,by simp [xs],by simp [forest,later,xs],
    fun x hx y hy=>(unwrap (align _ (mem hx) _ (mem hy))).2⟩
lemma toChain {v L:Nat} (thr:v≤L) (f:Form)
  (live:0<(hot L f).length) (align:Aligned (hot L f)):RunC v (hot L f).length f:=by
 cases f with
 | node k l e kids=>
  rw [hot] at live align ⊢
  have lead:(atNode L k l e)=if L<k then [([],0)] else []:=by
   have lowL:¬L<l:=by
    intro high
    have yes:=List.mem_append_left (forest 0 (kids.map (hot L))) (inRoot.mpr (Or.inr (Or.inl ⟨rfl,high⟩)):
     (([],1):Site)∈atNode L k l e)
    exact (by decide:(1:Fin 3)≠0) (align _ yes _ yes).1
   have lowE:¬L<e:=by
    intro high
    have yes:=List.mem_append_left (forest 0 (kids.map (hot L))) (inRoot.mpr (Or.inr (Or.inr ⟨rfl,high⟩)):
     (([],2):Site)∈atNode L k l e)
    exact (by decide:(2:Fin 3)≠0) (align _ yes _ yes).1
   simp [atNode,lowL,lowE]
  by_cases has:0<(forest 0 (kids.map (hot L))).length
  ·obtain ⟨a,mem,yes,size,aligned⟩:=oneChild _ _ has
    (fun p hp q hq=>align _ (List.mem_append_right _ hp) _ (List.mem_append_right _ hq))
   obtain ⟨g,hg,rfl⟩:=List.mem_map.mp mem
   have rest:=toChain thr g yes aligned
   rw [List.length_append,←size,lead]
   by_cases root:L<k
   ·simp only [root,if_pos,List.length_cons,List.length_nil]
    rw [Nat.add_comm];exact RunC.take (by omega) hg rest
   ·simpa [root] using RunC.skip (k:=k) (l:=l) (e:=e) hg rest
  ·have empty:=List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos has)
   rw [empty,List.append_nil,lead] at live ⊢
   by_cases root:L<k
   ·simp only [root,if_pos,List.length_cons,List.length_nil]
    exact RunC.last (by omega)
   ·simp [root] at live
termination_by sizeOf f
decreasing_by decreasing_tactic
lemma third {xs:List Site} (dist:xs.Nodup) (many:2<xs.length) (p q:Site):
  ∃z∈xs,z≠p∧z≠q:=by
 classical
 apply Classical.byContradiction;intro no
 have into:∀x∈xs,x∈[p,q]:=by
  intro x hx
  by_cases a:x=p;simp [a]
  by_cases b:x=q;simp [b]
  exact (no ⟨x,hx,a,b⟩).elim
 have:=NC1.count dist into
 simp at this;omega
lemma triple {L v:Nat} (thresh:v≤L) (f:Form) (wf:WFm f) (s:CL1.Word)
  (fee:CL1.weight s≤v)
  (survives:¬FL.E (CL1.tree s) (NB.real (build f)))
  (many:max 2 (CL1.forks s)<(hot L f).length):
  ∃p∈hot L f,∃q∈hot L f,∃z∈hot L f,
   p≠q∧p≠z∧q≠z∧Conflict p q:=by
 classical
 let xs:=hot L f
 have more:2<xs.length:=by dsimp [xs];omega
 have nd:=nodup L f
 have pair:∃p∈xs,∃q∈xs,p≠q∧Conflict p q:=by
  apply Classical.byContradiction;intro no
  have align:Aligned xs:=by
   intro p hp q hq
   by_cases eq:p=q
   ·subst q
    obtain ⟨z,hz,diff,_⟩:=third nd more p p
    have both:Com p z:=Classical.byContradiction (fun nc=>no ⟨p,hp,z,hz,Ne.symm diff,nc⟩)
    exact ⟨both.1,both.1,Or.inl (List.prefix_refl _)⟩
   ·exact Classical.byContradiction (fun nc=>no ⟨p,hp,q,hq,eq,nc⟩)
  have chain:=toChain thresh f (by dsimp [xs] at more;omega) align
  have limit:=cap chain wf fee survives;omega
 obtain ⟨p,hp,q,hq,ne,bad⟩:=pair
 obtain ⟨z,hz,a,b⟩:=third nd more p q
 exact ⟨p,hp,q,hq,z,hz,ne,Ne.symm a,Ne.symm b,bad⟩
end MC1
section

namespace MF -- MarkedFrame
abbrev Values:=Fin 3→Nat
inductive Fan where
 | none
 | single (total:Fin 3)
 | double (edges total:Fin 3)
 deriving DecidableEq
inductive Fr where
 | node (run:Option (Fin 3)) (fan:Fan) (kids:List Fr)
def gap1:=1024
def runS (p:Values):Option (Fin 3)→Nat
 | none=>0
 | some i=>gap1 * p i
def Fan.leaves (p:Values):Fan→Nat
 | .none=>0
 | .single i=>gap1*p i
 | .double a b=>gap1*(p b-p a)
def Fan.edges (p:Values):Fan→Nat
 | .double a _=>gap1*p a
 | _=>0
def expand (p:Values):Fr→NC.Form
 | .node run fan kids=>
  .node (runS p run) (fan.leaves p) (fan.edges p) (kids.map (expand p))
def Fr.fixed:Fr→Nat
 | .node _ _ kids=>1+(kids.map Fr.fixed).sum
def Fr.Normal:Fr→Prop
 | .node _ fan kids=>
  kids.length≠1∧(fan≠.none→3≤kids.length)∧∀c∈kids,c.Normal
def Fan.marks:Fan→List (Fin 3)
 | .none=>[]
 | .single i=>[i]
 | .double a b=>[a,b]
def Fr.marks:Fr→List (Fin 3)
 | .node run fan kids=>run.toList ++ fan.marks ++ kids.flatMap Fr.marks
def Fan.Ordered (p:Values):Fan→Prop
 | .double a b=>p a≤p b
 | _=>True
def Fr.Ordered (p:Values):Fr→Prop
 | .node _ fan kids=>fan.Ordered p∧∀c∈kids,c.Ordered p
def model (p:Values) (F:Fr):=NC.build (expand p F)
lemma modN (p:Values) (r:Option (Fin 3)) (fan:Fan) (kids:List Fr):
  model p (.node r fan kids)=MR1.stem (runS p r)
   (NC.base (fan.leaves p) (fan.edges p) (kids.map (model p))):=by
 simp only [model,expand,NC.build,List.map_map,Function.comp_def];rfl
lemma fixedPositive (F:Fr):0<F.fixed:=by cases F<;>simp only [Fr.fixed]<;>omega
lemma kidsBound (kids:List Fr):kids.length≤(kids.map Fr.fixed).sum:=by
 induction kids with
 | nil=>simp
 | cons c kids ih=>
  have:=fixedPositive c
  simp only [List.map_cons,List.sum_cons,List.length_cons];omega
end MF
end

namespace MS -- MarkedSelection
open NC (Form)
inductive Pick where
 | node (k l e:Nat) (run leaves edges:Option (Fin 3)) (kids:List Pick)
def erase:Pick→Form
 | .node k l e _ _ _ kids=>.node k l e (kids.map erase)
def labels:Pick→List (Fin 3)
 | .node _ _ _ r l e kids=>r.toList ++ l.toList ++ e.toList ++ kids.flatMap labels
def Valid (L:Nat):Pick→Prop
 | .node k l e r a b kids=>
  (r.isSome=true→L<k)∧(a.isSome=true→L<l)∧(b.isSome=true→L<e)∧∀c∈kids,Valid L c
def busy (p:Pick):=!(labels p).isEmpty
def Linear:Pick→Prop
 | .node _ _ _ _ a b kids=>
  a=none∧b=none∧(kids.filter busy).length≤1∧∀c∈kids,Linear c
end MS
section

namespace MA -- MarkedAnnotation
open ML MS
open NC (Form)
abbrev Ink:=Site→Option (Fin 3)
def key (s:Fin 3):Site:=([],s)
def paint (L n:Nat) (f:Ink) (j:Fin 3):=if L<n then f (key j) else none
mutual
 def select (L:Nat) (f:Ink) (t:Form):Pick:=
  match t with
  | .node k l e kids=>.node k l e (paint L k f 0) (paint L l f 1) (paint L e f 2) (kidsT L f 0 kids)
 termination_by sizeOf t
 def kidsT (L:Nat) (f:Ink) (i:Nat) (ks:List Form):List Pick:=
  match ks with
  | []=>[]
  | a::as=>select L (f ∘ under i) a::kidsT L f (i+1) as
 termination_by sizeOf ks
end
def here (r a b:Option (Fin 3)):List Site:=
 r.toList.map (fun _=>key 0) ++ a.toList.map (fun _=>key 1) ++ b.toList.map (fun _=>key 2)
def occ:Pick→List Site
 | .node _ _ _ r a b ks=>here r a b++forest 0 (ks.map occ)
def active (f:Ink) (p:Site):=(f p).isSome
lemma rootLabels (L k l e:Nat) (f:Ink):
  (paint L k f 0).toList++(paint L l f 1).toList++(paint L e f 2).toList=(atNode L k l e).filterMap f:=by
 by_cases a:L<k<;>by_cases b:L<l<;>by_cases c:L<e<;>
  simp [paint,atNode,a,b,c,key,List.filterMap_cons]<;>
  cases f ([],0)<;>cases f ([],1)<;>cases f ([],2)<;>rfl
set_option maxHeartbeats 1000000 in
lemma rootSites (L k l e:Nat) (f:Ink):
  here (paint L k f 0) (paint L l f 1) (paint L e f 2)=(atNode L k l e).filter (active f):=by
 cases h0:f ([],0)<;>cases h1:f ([],1)<;>cases h2:f ([],2)<;>
  by_cases a:L<k<;>by_cases b:L<l<;>by_cases c:L<e<;>
  simp [here,paint,atNode,a,b,c,key,active,List.filter_cons,h0,h1,h2]
mutual
 lemma correct (t:Form) (L:Nat) (f:Ink):
   erase (select L f t)=t∧Valid L (select L f t)∧
   labels (select L f t)=(hot L t).filterMap f∧occ (select L f t)=(hot L t).filter (active f):=by
  cases t with
  | node k l e ks=>
   obtain ⟨back,ok,lab,site⟩:=correctChildren ks L f 0
   rw [select,erase,back]
   simp only [Valid,labels,occ,hot,List.filterMap_append,List.filter_append]
   refine ⟨trivial,⟨?_,?_,?_,ok⟩,?_,?_⟩
   ·by_cases h:L<k<;>simp [paint,h]
   ·by_cases h:L<l<;>simp [paint,h]
   ·by_cases h:L<e<;>simp [paint,h]
   ·rw [rootLabels,lab]
   ·rw [rootSites,site]
 termination_by sizeOf t
 lemma correctChildren (ks:List Form) (L:Nat) (f:Ink) (i:Nat):
   (kidsT L f i ks).map erase=ks∧(∀c∈kidsT L f i ks,Valid L c)∧
   (kidsT L f i ks).flatMap labels=(forest i (ks.map (hot L))).filterMap f∧
   forest i ((kidsT L f i ks).map occ)=(forest i (ks.map (hot L))).filter (active f):=by
  cases ks with
  | nil=>simp [kidsT,forest]
  | cons a as=>
   obtain ⟨ea,va,la,sa⟩:=correct a L (f ∘ under i)
   obtain ⟨eb,vb,lb,sb⟩:=correctChildren as L f (i+1)
   simp only [kidsT,List.map_cons,List.flatMap_cons,forest,List.filterMap_append,List.filter_append,
    List.filterMap_map,List.filter_map,ea,eb,List.mem_cons]
   exact ⟨trivial,fun x hx=>hx.elim (fun e=>e▸va) (vb _),
    by rw [la,lb],by rw [sa,sb];rfl⟩
 termination_by sizeOf ks
end
lemma commonLength (p:Pick):(occ p).length=(labels p).length:=by
 cases p with
 | node k l e r a b ks=>
  have aux (xs:List Pick) (eq:∀x∈xs,(occ x).length=(labels x).length):
    ((xs.map occ).map List.length).sum=(xs.flatMap labels).length:=by
   induction xs with
   | nil=>rfl
   | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    rw [eq x List.mem_cons_self,ih (fun y hy=>eq y (List.mem_cons_of_mem _ hy))]
  simp only [occ,labels,here,List.length_append,List.length_map,forC]
  rw [aux ks (fun x _=>commonLength x)]
termination_by sizeOf p
decreasing_by decreasing_tactic
end MA
end

namespace MP -- MarkedPicking
open ML MS MA MC1
open NC (Form)
lemma silent {a:Pick} (off:busy a=false):occ a=[]:=by
 have e:labels a=[]:=by simpa [busy] using off
 apply List.length_eq_zero_iff.mp;rw [commonLength,e];rfl
lemma quietKids (i:Nat) (ks:List Pick) (all:∀g∈ks,busy g=false):
  forest i (ks.map occ)=[]:=by
 induction ks generalizing i with
 | nil=>rfl
 | cons a as ih=>
  simp only [List.map_cons,forest,silent (all a List.mem_cons_self),List.map_nil,List.nil_append]
  exact ih _ (fun g hg=>all g (List.mem_cons_of_mem _ hg))
lemma wrap {i} {p q:Site} (h:Com p q):Com (under i p) (under i q):=by
 exact ⟨h.1,h.2.1,h.2.2.elim (fun u=>Or.inl (List.cons_prefix_cons.mpr ⟨rfl,u⟩))
  (fun u=>Or.inr (List.cons_prefix_cons.mpr ⟨rfl,u⟩))⟩
lemma siblings (i:Nat) (ks:List Pick) (one:(ks.filter busy).length≤1)
  (all:∀p∈ks,Aligned (occ p)):Aligned (forest i (ks.map occ)):=by
 induction ks generalizing i with
 | nil=>intro p hp;contradiction
 | cons a as ih=>
  cases mark:busy a with
  | false=>
   simp only [List.map_cons,forest,silent mark,List.map_nil,List.nil_append]
   exact ih _ (by simpa [mark] using one) (fun p hp=>all p (List.mem_cons_of_mem _ hp))
  | true=>
   have none:as.filter busy=[]:=by simpa [mark] using one
   have vacant:=quietKids (i+1) as (fun g hg=>by
    have:=List.filter_eq_nil_iff.mp none g hg
    cases eq:busy g<;>simp_all)
   simp only [List.map_cons,forest,vacant,List.append_nil]
   intro p hp q hq
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hp;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hq
   exact wrap (all a List.mem_cons_self _ hx _ hy)
lemma linear (p:Pick) (h:Linear p):Aligned (occ p):=by
 cases p with
 | node k l e r a b ks=>
  rw [Linear] at h
  obtain ⟨rfl,rfl,num,rest⟩:=h
  have al:=siblings 0 ks num (fun u hu=>linear u (rest _ hu))
  cases r with
  | none=>simpa [occ,here] using al
  | some j=>
   simp only [occ,here,Option.toList_some,Option.toList_none,List.map_nil,List.map_cons,
    List.append_nil,List.cons_append,List.nil_append]
   intro s hs t ht
   rcases List.mem_cons.mp hs with rfl|m<;>rcases List.mem_cons.mp ht with rfl|n
   ·exact ⟨rfl,rfl,Or.inl (List.prefix_refl _)⟩
   ·exact ⟨rfl,(al t n t n).1,Or.inl List.nil_prefix⟩
   ·exact ⟨(al s m s m).1,rfl,Or.inr List.nil_prefix⟩
   ·exact al _ m _ n
termination_by sizeOf p
decreasing_by decreasing_tactic
def three (p q z x:Site):Option (Fin 3):=
 if x=p then some 0 else if x=q then some 1 else if x=z then some 2 else none
lemma threeTags {p q z:Site} (pq:p≠q) (pz:p≠z) (qz:q≠z):
  three p q z p=some 0∧three p q z q=some 1∧three p q z z=some 2:=by
 simp [three,Ne.symm pq,Ne.symm pz,Ne.symm qz]
lemma threeInj {p q z x y:Site} {i:Fin 3} (a:three p q z x=some i) (b:three p q z y=some i):
  x=y:=by
 unfold three at a b
 repeat' split at a
 all_goals repeat' split at b
 all_goals simp_all<;>subst i<;>contradiction
lemma occursOnce {α:Type} [DecidableEq α] (xs:List α) (nd:xs.Nodup) (v:α) (h:v∈xs):
  xs.count v=1:=by
 induction xs with
 | nil=>contradiction
 | cons a as ih=>
  obtain ⟨absent,tail⟩:=List.nodup_cons.mp nd
  by_cases eq:a=v
  ·subst a;simp [List.count_eq_zero_of_not_mem absent]
  ·exact (List.count_cons_of_ne eq).trans (ih tail ((List.mem_cons.mp h).resolve_left (Ne.symm eq)))
lemma permThree {p q z:Site} (xs:List Site) (nd:xs.Nodup) (hp:p∈xs) (hq:q∈xs) (hz:z∈xs)
  (pq:p≠q) (pz:p≠z) (qz:q≠z):(xs.filterMap (three p q z)).Perm [0,1,2]:=by
 have tags:=threeTags pq pz qz
 have nodup:(xs.filterMap (three p q z)).Nodup:=by
  apply List.pairwise_filterMap.mpr (nd.imp ?_)
  intro a b ne i hi j hj eq
  subst j;exact ne (threeInj hi hj)
 apply List.perm_iff_count.mpr
 intro i
 have each:i=0∨i=1∨i=2:=by
  have bound:=i.isLt
  rcases (show i.val=0∨i.val=1∨i.val=2 by omega) with a|b|c
  ·exact Or.inl (Fin.ext a)
  ·exact Or.inr (Or.inl (Fin.ext b))
  ·exact Or.inr (Or.inr (Fin.ext c))
 have in_:i∈xs.filterMap (three p q z):=by
  apply List.mem_filterMap.mpr
  rcases each with rfl|rfl|rfl
  ·exact ⟨p,hp,tags.1⟩
  ·exact ⟨q,hq,tags.2.1⟩
  ·exact ⟨z,hz,tags.2.2⟩
 rw [occursOnce _ nodup _ in_]
 rcases each with rfl|rfl|rfl<;>decide
lemma selectThree {L:Nat} {t:Form} {p q z:Site} (hp:p∈hot L t) (hq:q∈hot L t) (hz:z∈hot L t)
  (pq:p≠q) (pz:p≠z) (qz:q≠z) (bad:Conflict p q):
  ∃X:Pick,erase X=t∧Valid L X∧(labels X).Perm [0,1,2]∧¬Linear X:=by
 let f:=three p q z
 obtain ⟨base,valid,lab,loc⟩:=correct t L f
 have tags:=threeTags pq pz qz
 refine ⟨select L f t,base,valid,lab▸permThree _ (nodup L t) hp hq hz pq pz qz,?_⟩
 intro h
 apply bad
 have al:=linear _ h
 rw [loc] at al
 exact al p (List.mem_filter.mpr ⟨hp,by simp [active,f,tags.1]⟩)
  q (List.mem_filter.mpr ⟨hq,by simp [active,f,tags.2.1]⟩)
end MP
section

namespace FP -- FramePrune
open MF MS
def stub:Fr:=.node none .none []
def fan:Option (Fin 3)→Option (Fin 3)→Fan
 | none,none=>.none
 | some i,none | none,some i=>.single i
 | some i,some j=>if i≤j then .double i j else .double j i
def noFan (r:Option (Fin 3)):List Fr→Fr
 | []=>.node r .none []
 | [c]=>if r.isSome then .node r .none [c,stub] else c
 | a::b::rest=>.node r .none (a::b::rest)
def join (r:Option (Fin 3)) (f:Fan) (kids:List Fr):=
 if f=.none then noFan r kids else .node r f (stub::stub::stub::kids)
def prune:Pick→Fr
 | .node _ _ _ r a b kids=>join r (fan a b) ((kids.filter busy).map prune)
termination_by p=>sizeOf p
decreasing_by
 have h:=List.sizeOf_lt_of_mem (by assumption)
 simp_wf;omega
lemma fanLabels (a b:Option (Fin 3)):(fan a b).marks.Perm (a.toList++b.toList):=by
 cases a with
 | none=>cases b<;>exact .rfl
 | some i=>cases b with
  | none=>exact .rfl
  | some j=>by_cases h:i≤j
            ·simp [fan,h,Fan.marks]
            ·simp only [fan,if_neg h,Fan.marks,Option.toList,List.cons_append,List.nil_append]
             exact .swap _ _ _
lemma fanOrdered (p:Values) (inc:∀i j,i≤j→ p i≤p j) (a b:Option (Fin 3)):(fan a b).Ordered p:=by
 cases a with
 | none=>cases b<;>trivial
 | some i=>cases b with
  | none=>trivial
  | some j=>by_cases h:i≤j
            ·simpa [fan,h,Fan.Ordered] using inc i j h
            ·simpa [fan,h,Fan.Ordered] using inc j i (by omega)
private lemma stubNm:stub.Normal:=by simp [stub,Fr.Normal]
private lemma stubOrd (p:Values):stub.Ordered p:=by simp [stub,Fr.Ordered,Fan.Ordered]
lemma joinNormal (r:Option (Fin 3)) (f:Fan) (kids:List Fr) (good:∀c∈kids,c.Normal):
  (join r f kids).Normal:=by
 by_cases h:f=.none
 ·subst f;rw [join,if_pos rfl]
  cases kids with
  | nil=>simp [noFan,Fr.Normal]
  | cons a kids=>cases kids with
   | nil=>cases r<;>simp [noFan,Fr.Normal,stubNm,good] at *
   | cons b tail=>rw [noFan,Fr.Normal];exact ⟨by simp,fun h=>(h rfl).elim,good⟩
 ·simpa [join,h,Fr.Normal,stubNm] using good
lemma joinOrdered (p:Values) (r:Option (Fin 3)) (f:Fan) (kids:List Fr)
  (ordered:f.Ordered p) (good:∀c∈kids,c.Ordered p):(join r f kids).Ordered p:=by
 by_cases h:f=.none
 ·subst f;rw [join,if_pos rfl]
  cases kids with
  | nil=>simp [noFan,Fr.Ordered,Fan.Ordered]
  | cons a kids=>cases kids with
   | nil=>cases r<;>simp [noFan,Fr.Ordered,Fan.Ordered,stubOrd,good] at *
   | cons b tail=>rw [noFan,Fr.Ordered];exact ⟨trivial,good⟩
 ·simpa [join,h,Fr.Ordered,ordered,stubOrd] using good
lemma joinMarks (r:Option (Fin 3)) (f:Fan) (kids:List Fr):
  (join r f kids).marks=r.toList++f.marks++kids.flatMap Fr.marks:=by
 by_cases h:f=.none
 ·subst f;rw [join,if_pos rfl]
  cases kids with
  | nil=>simp [noFan,Fr.marks,Fan.marks]
  | cons a kids=>cases kids with
   | nil=>cases r<;>simp [noFan,Fr.marks,Fan.marks,stub]
   | cons b tail=>simp only [noFan,Fr.marks]
 ·simp [join,h,Fr.marks,stub,Fan.marks]
lemma joinCharge (r:Option (Fin 3)) (f:Fan) (kids:List Fr)
  (sel1:0<r.toList.length+f.marks.length+kids.length):
  (join r f kids).fixed+1≤6*(r.toList.length+f.marks.length)+(kids.map Fr.fixed).sum+kids.length:=by
 by_cases h:f=.none
 ·subst f;rw [join,if_pos rfl]
  cases kids with
  | nil=>cases r<;>simp [noFan,Fr.fixed,Fan.marks] at *
  | cons x xs=>cases xs with
   | nil=>cases r<;>simp [noFan,Fr.fixed,Fan.marks,stub]<;>omega
   | cons y ys=>cases r<;>simp [noFan,Fr.fixed,Fan.marks]<;>omega
 ·cases f<;>simp_all [join,Fr.fixed,Fan.marks,stub]<;>omega
lemma unbusy {p:Pick} (h:busy p=false):labels p=[]:=by
 cases e:labels p with
 | nil=>rfl
 | cons x xs=>simp [busy,e] at h
lemma isBusy {p:Pick}:busy p=true↔0<(labels p).length:=by
 cases eq:labels p<;>simp [busy,eq]
lemma activeLabels (xs:List Pick):(xs.filter busy).flatMap labels=xs.flatMap labels:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
  by_cases b:busy x=true
  ·simp [List.filter_cons,b,ih]
  ·simp [List.filter_cons,b,ih,unbusy (show busy x=false by cases e:busy x<;>simp_all)]
lemma doNormal (p:Pick):(prune p).Normal:=by
 cases p with
 | node k l e r a b kids=>
  rw [prune];apply joinNormal
  intro x hx;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hx;exact doNormal c
termination_by sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem ((List.mem_filter.mp hc).1)) (by simp_wf<;>omega)
lemma doOrdered (p:Pick) (u:Values) (inc:∀i j,i≤j→ u i≤u j):(prune p).Ordered u:=by
 cases p with
 | node k l e r a b kids=>
  rw [prune];apply joinOrdered _ _ _ _ (fanOrdered _ inc _ _)
  intro x hx;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hx;exact doOrdered c u inc
termination_by sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem ((List.mem_filter.mp hc).1)) (by simp_wf<;>omega)
lemma doMarks (p:Pick):(prune p).marks.Perm (labels p):=by
 cases p with
 | node k l e r a b kids=>
  rw [prune,joinMarks,labels]
  have per (cs:List Pick) (good:∀c∈cs,(prune c).marks.Perm (labels c)):
    ((cs.map prune).flatMap Fr.marks).Perm (cs.flatMap labels):=by
   induction cs with
   | nil=>exact .rfl
   | cons c cs ih=>
    exact (good c (by simp)).append (ih (fun y hy=>good y (List.mem_cons_of_mem _ hy)))
  have targets:=per (kids.filter busy) (fun c _=>doMarks c)
  rw [activeLabels] at targets
  simpa only [List.append_assoc] using (List.Perm.append_left r.toList (fanLabels a b)).append targets
termination_by sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem ((List.mem_filter.mp (by assumption)).1)) (by simp_wf<;>omega)
lemma charge (p:Pick) (has:0<(labels p).length):(prune p).fixed+1≤6*(labels p).length:=by
 cases p with
 | node k l e r a b kids=>
  have sum (cs:List Pick) (good:∀c∈cs,(prune c).fixed+1≤6*(labels c).length):
    ((cs.map prune).map Fr.fixed).sum+cs.length≤6*(cs.flatMap labels).length:=by
   induction cs with
   | nil=>simp
   | cons c cs ih=>
    have a:=good c (by simp)
    have b:=ih (fun y hy=>good y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append];omega
  let cs:=kids.filter busy
  have forestCost:=sum cs (fun c m=>charge c (isBusy.mp (List.mem_filter.mp m).2))
  have fs:cs.flatMap labels=kids.flatMap labels:=activeLabels _
  rw [fs] at forestCost
  have counts:=(fanLabels a b).length_eq
  rw [List.length_append] at counts
  rw [labels] at has ⊢
  simp only [List.length_append] at has ⊢
  rw [prune]
  have sel1:0<r.toList.length+(fan a b).marks.length+(cs.map prune).length:=by
   simp only [List.length_map]
   by_cases zero:cs.length=0
   ·have empty:=List.length_eq_zero_iff.mp zero
    have allEmpty:kids.flatMap labels=[]:=fs.symm.trans (by rw [empty];rfl)
    rw [allEmpty] at has;simp only [List.length_nil] at has;omega
   ·omega
  have root:=joinCharge r (fan a b) (cs.map prune) sel1
  simp only [List.length_map] at root
  change (join r (fan a b) (cs.map prune)).fixed+1≤_
  omega
termination_by sizeOf p
decreasing_by
 subst p
 exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.mem_filter.mp (by assumption)).1) (by simp_wf<;>omega)
end FP
end

namespace ORS -- OuterReserveSaturation
open ST1 NC1 BS2
open NC (Form)
open NC2 (MT leaf)
open NB (gft real)
open NG (comp)
open BN (top)
def Dom (v:Nat) (A B:MT):=
 ∀p:TP,mass p≤v→Below p (top (real A))→Below p (top (real B))
lemma graC (p:TP) (ks:Fin n→MT):
  Below p (top (real (gft 0 ks)))↔
  (∃g:Br p→Fin n,(∀i j,g i=g j→ i=j)∧
   ∀i,Below (pt1 p i) (top (real (ks (g i)))))∨
  ∃i,Below p (top (real (ks i))):=by
 rw [matchDive]
 constructor
 ·rintro (⟨_,g,inj,each⟩|⟨j,sub⟩)
  ·refine Or.inl ⟨fun i=>NG.unc (g i),?_,?_⟩
   ·intro i j eq;apply inj
    exact (NG.kidUnkid _).symm.trans ((congrArg (NG.child 0 ks) eq).trans (NG.kidUnkid _))
   ·intro i
    have move:=(NG.chiM 0 ks (NG.unc (g i))).2
    rw [NG.kidUnkid] at move;exact comp (each i) move
  ·refine Or.inr ⟨NG.unc j,?_⟩
   have move:=(NG.chiM 0 ks (NG.unc j)).2
   rw [NG.kidUnkid] at move;exact comp sub move
 ·rintro (⟨g,inj,each⟩|⟨i,sub⟩)
  ·exact Or.inl ⟨Subsingleton.elim _ _,fun k=>NG.child 0 ks (g k),
    fun _ _ eq=>inj _ _ (NG.childInj _ _ eq),
    fun k=>comp (each k) (NG.chiM 0 ks (g k)).1⟩
  ·exact Or.inr ⟨NG.child 0 ks i,comp sub (NG.chiM 0 ks i).1⟩
lemma sameStem {A B:MT} (dom:Dom v A B) (k:Nat):Dom v (MR1.stem k A) (MR1.stem k B):=by
 induction k with
 | zero=>exact dom
 | succ k ih=>
  intro p small hit
  apply (graC p (fun _:Fin 1=>MR1.stem k B)).mpr
  rcases (graC p (fun _:Fin 1=>MR1.stem k A)).mp hit with ⟨g,inj,each⟩|⟨j,h⟩
  ·exact Or.inl ⟨g,inj,fun i=>ih _ (Nat.le_trans (Nat.le_of_lt (sma p i)) small) (each i)⟩
  ·exact Or.inr ⟨j,ih p small h⟩
lemma trimStem (n v:Nat) (A:MT):Dom v (MR1.stem n A) (MR1.stem (min n v) A):=by
 induction n generalizing v with
 | zero=>simp only [Nat.zero_min];exact fun _ _ h=>h
 | succ n ih=>
  by_cases room:n+1≤v
  ·rw [Nat.min_eq_left room];exact fun _ _ h=>h
  rw [Nat.min_eq_right (by omega)]
  intro p small hit
  cases v with
  | zero=>have:=positive p;omega
  | succ v=>
   rcases (graC p (fun _:Fin 1=>MR1.stem n A)).mp hit with ⟨g,inj,each⟩|⟨_,h⟩
   ·apply (graC p (fun _:Fin 1=>MR1.stem v A)).mpr
    refine Or.inl ⟨g,inj,?_⟩
    intro i
    have sh:=ih v (pt1 p i) (by have:=sma p i;omega) (each i)
    rwa [Nat.min_eq_right (by omega:v≤n)] at sh
   ·have sh:=ih (v+1) p small h
    rwa [Nat.min_eq_right (by omega:v+1≤n)] at sh
def clamp (v m localIdx src:Nat):=if m≤v then localIdx else src
def remap (v l e old src:Nat):=
 if old<l then clamp v l old src
 else if old<l+e then min l v + clamp v e (old-l) src
 else min l v + min e v + (old-l-e)
lemma clampBound {v m k s:Nat} (ok:k< m) (small:s<v):clamp v m k s< min m v:=by
 unfold clamp;split<;>omega
lemma remapBound {v l e k a n:Nat} (ok:k<l+e+n) (small:a<v):
  remap v l e k a< min l v+min e v+n:=by
 unfold remap;split
 ·have:=clampBound (by assumption:k<l) small;omega
 split
 ·have:=clampBound (by omega:k-l<e) small;omega
 ·omega
lemma remapInj {v l e k j a b:Nat} (sa:a<v) (sb:b<v)
  (old:k=j→ a=b) (eq:remap v l e k a=remap v l e j b):a=b:=by
 unfold remap clamp at eq
 repeat' split at eq
 all_goals first | omega | apply old;omega
lemma getArm (l e:Nat) (kids:List MT) {i:Nat} (hi:i<(NC.arms l e kids).length):
  (NC.arms l e kids)[i] =
   if i<l then leaf else if h':i<l+e then SF.edgeT else
     kids[i-l-e]'(by simp [NC.arms] at hi;omega):=by
 unfold NC.arms at hi ⊢
 split
 ·rw [List.getElem_append_left (by simp;omega),List.getElem_append_left (by simp;omega)]
  simp
 ·split
  ·rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (by simp;omega)]
   simp
  ·rw [List.getElem_append_right (by simp;omega)]
   simp [Nat.sub_sub]
def indexInto {ks ts:List MT} (same:ks.length=ts.length)
  (l e v:Nat) (a:Fin (NC.arms l e ks).length) (b:Fin v):
  Fin (NC.arms (min l v) (min e v) ts).length:=
 ⟨remap v l e a b,by
  have pa:=a.isLt;simp only [NC.arms,List.length_append,List.length_replicate] at pa ⊢
  exact remapBound (by omega) b.isLt⟩
lemma armDom {ks ts:List MT} (same:ks.length=ts.length)
  (each:∀i:Fin ks.length,Dom v (ks.get i) (ts.get (i.cast same)))
  (l e:Nat) (a:Fin (NC.arms l e ks).length) (b:Fin v):
  Dom v ((NC.arms l e ks).get a)
   ((NC.arms (min l v) (min e v) ts).get (indexInto same l e v a b)):=by
 rw [List.get_eq_getElem,List.get_eq_getElem,getArm,getArm]
 simp only [indexInto,Fin.val_mk]
 by_cases leaf_:a.val<l
 ·have bound:=clampBound leaf_ b.isLt
  have rm:remap v l e a b=clamp v l a b:=by simp [remap,leaf_]
  simp only [if_pos leaf_,rm,if_pos bound];exact fun _ _ hit=>hit
 by_cases edge:a.val<l+e
 ·have bound:=clampBound (by omega:a.val-l<e) b.isLt
  have rm:remap v l e a b=min l v+clamp v e (a.val-l) b:=by simp [remap,leaf_,edge]
  have lo:¬remap v l e a b< min l v:=by omega
  have hi:remap v l e a b< min l v+min e v:=by omega
  erw [if_neg leaf_,dif_pos edge,if_neg lo,dif_pos hi];exact fun _ _ hit=>hit
 ·have ok:=a.isLt;simp [NC.arms] at ok
  let i:Fin ks.length:=⟨a.val-l-e,by omega⟩
  have rm:remap v l e a b=min l v+min e v+(a.val-l-e):=by simp [remap,leaf_,edge]
  have lo:¬remap v l e a b< min l v:=by omega
  have hi:¬remap v l e a b< min l v+min e v:=by omega
  erw [if_neg leaf_,dif_neg edge,if_neg lo,dif_neg hi]
  have cancel:remap v l e a b-min l v-min e v=a.val-l-e:=by omega
  simpa [i,List.get_eq_getElem,cancel] using! each i
lemma baseDom {ks ts:List MT} (same:ks.length=ts.length)
  (each:∀i:Fin ks.length,Dom v (ks.get i) (ts.get (i.cast same))) (l e:Nat):
  Dom v (NC.base l e ks) (NC.base (min l v) (min e v) ts):=by
 intro p size hit
 have pos:=positive p
 have small:=atMost p
 let rank (i:Br p):Fin v:=⟨(index p i).val,by have:=(index p i).isLt;omega⟩
 apply (graC p (NC.arms (min l v) (min e v) ts).get).mpr
 rcases (graC p (NC.arms l e ks).get).mp hit with ⟨f,inj,below⟩|⟨t,below⟩
 ·refine Or.inl ⟨fun i=>indexInto same l e v (f i) (rank i),?_,?_⟩
  ·intro i j eq
   have solve {i j:Br p} (eq:(index p i).val=(index p j).val):i=j:=
    (getI p i).symm.trans ((congrArg (brs p).get (Fin.ext eq)).trans (getI p j))
   apply solve
   apply remapInj (a:=(rank i).val) (b:=(rank j).val) (rank i).isLt (rank j).isLt _ (congrArg Fin.val eq)
   exact fun hx=>congrArg (fun z:Br p=>(rank z).val) (inj _ _ (Fin.ext hx))
  ·intro i;apply armDom same each l e _ _ _ _ (below i);have:=sma p i;omega
 ·let zero:Fin v:=⟨0,by omega⟩
  exact Or.inr ⟨indexInto same l e v t zero,armDom same each l e _ _ _ size below⟩
def cap (v:Nat):Form→Form
 | .node k l e kids=>.node (min k v) (min l v) (min e v) (kids.map (cap v))
lemma saturation (v:Nat) (f:Form):Dom v (NC.build f) (NC.build (cap v f)):=by
 match f with
 | .node k l e kids=>
  intro p small hit
  let original:=kids.map NC.build
  let cli:=(kids.map (cap v)).map NC.build
  have same:original.length=cli.length:=by simp [original,cli]
  have inside (i:Fin original.length):Dom v (original.get i) (cli.get (i.cast same)):=by
   let j:Fin kids.length:=⟨i.val,by simpa [original] using i.isLt⟩
   simpa [original,cli,j,List.get_eq_getElem] using saturation v (kids.get j)
  simp only [NC.build] at hit
  simp only [cap,NC.build]
  have a:=trimStem k v (NC.base l e original) p small hit
  exact sameStem (baseDom same inside l e) (min k v) p small a
termination_by sizeOf f
decreasing_by
 have h:=List.sizeOf_lt_of_mem (List.get_mem kids j)
 change sizeOf kids[j.val] < _ at h
 simp_wf;dsimp [j] at h;omega
lemma native {P:TR1.RT 1} {f:Form} {v:Nat} (small:P.n≤v)
  (enters:Nonempty (TR1.EmbT P (real (NC.build f)))):
  Nonempty (TR1.EmbT P (real (NC.build (cap v f)))):=
 BN.whole.mp (saturation v f (top P) (by rw [NC1.full];exact small) (BN.whole.mpr enters))
end ORS
section
end

namespace DMW -- DoubleMarksWitness
open MF NB NC2 CM
open ORO
open SF (edgeT)
inductive HasRun:Fr→Prop
 | here:HasRun (.node (some i) fan kids)
 | under:c∈kids→HasRun c→HasRun (.node run fan kids)
inductive HasFan:Fr→Prop
 | here:fan≠.none→HasFan (.node run fan kids)
 | under:c∈kids→HasFan c→HasFan (.node run fan kids)
inductive SplitRuns:Fr→Prop
 | here (i j:Fin kids.length):i≠j→HasRun (kids.get i)→HasRun (kids.get j)→
   SplitRuns (.node run fan kids)
 | under:c∈kids→SplitRuns c→SplitRuns (.node run fan kids)
def Mixed (F:Fr):=HasFan F∨SplitRuns F
lemma descend {p:Values} {run fan kids c} {S:MT} (hc:c∈kids) (e:Ent S (model p c)):
  Ent S (model p (.node run fan kids)):=by
 rw [modN]
 have under:=MS2.childBase (s:=model p c) (List.mem_map.mpr ⟨c,hc,rfl⟩) (fan.leaves p) (fan.edges p)
 exact compose e (compose under (MR1.intS ..))
lemma runEdge {p:Values} (positive:∀i,0<p i) {F:Fr} (h:HasRun F):
  Ent edgeT (model p F):=by
 induction h with
 | @here i fan kids=>
  rw [modN];apply MS2.stemMap (a:=1)
  ·have:=positive i;dsimp [runS,gap1];omega
  ·exact leafAt _
 | under hc _ ih=>exact descend hc ih
lemma fanStar {p:Values} {F:Fr} (norm:F.Normal) (h:HasFan F):
  Ent (mrk 3 1) (model p F):=by
 induction h with
 | @here fan run kids marked=>
  rw [Fr.Normal] at norm
  rw [modN]
  apply fun emb=>compose emb (MR1.intS ..)
  let arms:=NC.arms (fan.leaves p) (fan.edges p) (kids.map (model p))
  have enough:3≤arms.length:=by
   have base:=norm.2.1 marked;simp [arms,NC.arms];omega
  apply (ctorLaw 0 0 (fun _:Fin 3=>leaf) arms.get).mpr
  exact Or.inl ⟨rfl,fun i=>⟨i.val,Nat.lt_of_lt_of_le i.isLt enough⟩,
   fun _ _ eq=>Fin.ext (congrArg (fun i:Fin arms.length=>i.val) eq),fun _=>leafAt _⟩
 | under hc _ ih=>rw [Fr.Normal] at norm;exact descend hc (ih (norm.2.2 _ hc))
def fixI (l e:Nat) (xs:List MT) (i:Fin xs.length):
  Fin (NC.arms l e xs).length:=⟨l+e+i.val,by simp [NC.arms];omega⟩
lemma fixedGet (l e:Nat) (xs:List MT) (i:Fin xs.length):
  (NC.arms l e xs).get (fixI l e xs i)=xs.get i:=by
 rw [List.get_eq_getElem,ORS.getArm]
 have far:¬(fixI l e xs i).val<l+e:=by dsimp [fixI];omega
 rw [if_neg (by dsimp [fixI];omega),dif_neg far]
 simp [fixI,Nat.sub_sub,Nat.add_comm]
lemma splitFork {p:Values} (positive:∀i,0<p i) {F:Fr} (h:SplitRuns F):
  Ent doubleEdge (model p F):=by
 induction h with
 | @here run fan kids i j ne hi hj=>
  rw [modN];apply fun emb=>compose emb (MR1.intS ..)
  let xs:=kids.map (model p)
  let pick (a:Fin kids.length):Fin xs.length:=⟨a.val,by simp [xs]⟩
  let index (a:Fin kids.length):=fixI (fan.leaves p) (fan.edges p) xs (pick a)
  let f (k:Fin 2):=index (if k.val=0 then i else j)
  apply (ctorLaw 0 0 (paiK edgeT edgeT) (NC.arms _ _ xs).get).mpr
  refine Or.inl ⟨rfl,f,?_,?_⟩
  ·intro a b eq
   have bind:(if a.val=0 then i else j)=(if b.val=0 then i else j):=by
    have:=congrArg Fin.val eq;dsimp [f,index,fixI,pick] at this
    apply Fin.ext;omega
   have aa:=a.isLt;have bb:=b.isLt;apply Fin.ext
   split at bind<;>split at bind<;>first | omega | exact (ne bind).elim | exact (ne bind.symm).elim
  ·intro a
   have ex:=fixedGet (fan.leaves p) (fan.edges p) xs (pick (if a.val=0 then i else j))
   change Ent _ ((NC.arms _ _ xs).get (fixI _ _ xs (pick (if a.val=0 then i else j))))
   rw [ex]
   simp only [paiK,ite_self]
   split
   ·simpa [pick,xs,List.get_eq_getElem] using runEdge positive hi
   ·simpa [pick,xs,List.get_eq_getElem] using runEdge positive hj
 | under hc _ ih=>exact descend hc ih
lemma noncomb {p:Values} (positive:∀i,0<p i) {F:Fr} (normal:F.Normal) (mixed:Mixed F):
  ¬CL1.Full (real (model p F)):=by
 intro valid
 have clean:=fullClean valid
 rcases mixed with fan|split
 ·exact clean.1 (BN.whole.mpr ((NB.exact ..).mp (fanStar normal fan)))
 ·exact clean.2 (BN.whole.mpr ((NB.exact ..).mp (splitFork positive split)))
end DMW
section

namespace FPM -- FramePruneMixed
open MF MS FP DMW
lemma marked (F:Fr) (pos:0<F.marks.length):HasRun F∨HasFan F:=by
 classical
 cases F with
 | node r f kids=>
  cases r with
  | some i=>exact Or.inl .here
  | none=>
   by_cases fan:f=.none
   ·subst f
    simp only [Fr.marks,Option.toList,Fan.marks,List.nil_append] at pos
    obtain ⟨i,hi⟩:=List.exists_mem_of_length_pos pos
    obtain ⟨x,hx,inside⟩:=List.mem_flatMap.mp hi
    rcases marked x (List.length_pos_of_mem inside) with a|b
    ·exact Or.inl (.under hx a)
    ·exact Or.inr (.under hx b)
   ·exact Or.inr (.here fan)
termination_by sizeOf F
decreasing_by subst F;exact Nat.lt_trans (List.sizeOf_lt_of_mem hx) (by simp_wf<;>omega)
lemma under {r f kids c} (mem:c∈kids) (m:Mixed c):Mixed (.node r f kids):=by
 rcases m with a|b
 ·exact Or.inl (.under mem a)
 ·exact Or.inr (.under mem b)
lemma noneUnder {r cs c} (mem:c∈cs) (m:Mixed c):Mixed (noFan r cs):=by
 cases cs with
 | nil=>contradiction
 | cons a tail=>cases tail with
  | nil=>
   have:c=a:=by simpa using mem
   subst c;cases r with
   | none=>exact m
   | some i=>simp only [noFan,Option.isSome_some,if_true];exact under (by simp) m
  | cons b xs=>rw [noFan];exact under mem m
lemma quietLinear (p:Pick) (empty:labels p=[]):Linear p:=by
 cases p with
 | node k l e r a b kids=>
  rw [labels] at empty
  obtain ⟨local_,others⟩:=List.append_eq_nil_iff.mp empty
  obtain ⟨ra,bz⟩:=List.append_eq_nil_iff.mp local_
  obtain ⟨_,az⟩:=List.append_eq_nil_iff.mp ra
  have emptyChild (c) (hc:c∈kids):labels c=[]:=by
   cases eq:labels c with
   | nil=>rfl
   | cons x rest=>
    have h:=List.mem_flatMap.mpr ⟨c,hc,eq▸List.mem_cons_self⟩
    rw [others] at h;contradiction
  rw [Linear]
  refine ⟨by cases a<;>simp_all,by cases b<;>simp_all,?_,fun c hc=>quietLinear c (emptyChild c hc)⟩
  have filtered:kids.filter busy=[]:=List.filter_eq_nil_iff.mpr (fun c hc=>by simp [busy,emptyChild c hc])
  simp [filtered]
termination_by sizeOf p
decreasing_by subst p;exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp_wf<;>omega)
lemma forked {r:Option (Fin 3)} {x y:Fr} {tail:List Fr}
  (mx:HasRun x∨HasFan x) (my:HasRun y∨HasFan y):Mixed (noFan r (x::y::tail)):=by
 rw [noFan]
 rcases mx with xx|xx
 ·rcases my with yy|yy
  ·exact Or.inr (.here ⟨0,by simp⟩ ⟨1,by simp⟩ (by intro h;have:=congrArg Fin.val h;contradiction) xx yy)
  ·exact Or.inl (.under (by simp) yy)
 ·exact Or.inl (.under (by simp) xx)
lemma linear (p:Pick) (safe:¬Mixed (prune p)):Linear p:=by
 classical
 cases p with
 | node k l e r a b kids=>
  rw [prune] at safe
  have fanFree:fan a b=.none:=by
   apply Classical.byContradiction;intro bad
   apply safe;rw [join,if_neg bad];exact Or.inl (.here bad)
  have zero:a=none∧b=none:=by
   cases a<;>cases b<;>simp_all [fan]<;>split at fanFree<;>contradiction
  rw [join,if_pos fanFree] at safe
  rw [Linear]
  refine ⟨zero.1,zero.2,?_,?_⟩
  ·cases e:kids.filter busy with
   | nil=>simp
   | cons x xs=>cases xs with
    | nil=>simp
    | cons y tail=>
     have markedChild (c:Pick) (m:c∈kids.filter busy):HasRun (prune c)∨HasFan (prune c):=by
      apply marked
      rw [(doMarks c).length_eq]
      exact isBusy.mp (List.mem_filter.mp m).2
     have xh:=markedChild x (by rw [e];simp)
     have yh:=markedChild y (by rw [e];simp)
     exact False.elim (safe (by rw [e,List.map_cons,List.map_cons];exact forked xh yh))
  ·intro c hc
   by_cases bc:busy c=true
   ·have incl:prune c∈(kids.filter busy).map prune:=List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,bc⟩,rfl⟩
    exact linear c (fun m=>safe (noneUnder incl m))
   ·exact quietLinear c (unbusy (by cases e:busy c<;>simp_all))
termination_by sizeOf p
decreasing_by subst p;exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp_wf<;>omega)
lemma mixed {p:Pick} (conflict:¬Linear p):Mixed (prune p):=
 Classical.byContradiction (fun safe=>conflict (linear p safe))
end FPM
end

namespace MW -- MarkedWeights
private lemma sumCat (a b:List Nat):(a++b).sum=a.sum+b.sum:=by
 induction a with
 | nil=>simp
 | cons x a ih=>simp [ih,Nat.add_assoc]
lemma eraseSum [DecidableEq α] (w:α→Nat) {x:α} {xs:List α} (hx:x∈xs):
  ((xs.erase x).map w).sum+w x=(xs.map w).sum:=by
 obtain ⟨a,b,_,xsEq,er⟩:=List.exists_erase_eq hx
 rw [er,xsEq];simp only [List.map_append,List.map_cons,sumCat,List.sum_cons];omega
lemma subsetSum [DecidableEq α] (w:α→Nat) {xs ys:List α}
  (nd:xs.Nodup) (sub:∀x∈xs,x∈ys):(xs.map w).sum≤(ys.map w).sum:=by
 induction xs generalizing ys with
 | nil=>simp
 | cons x xs ih=>
  obtain ⟨fresh,nd⟩:=List.nodup_cons.mp nd
  have split:=eraseSum w (sub x (by simp))
  have tails:=ih (ys:=ys.erase x) nd (by
   intro y hy;have neq:y≠x:=fun eq=>fresh (eq▸hy)
   apply (List.mem_erase_of_ne neq).mpr
   exact sub _ (List.mem_cons_of_mem x hy))
  simp only [List.map_cons,List.sum_cons];omega
lemma sumMap {xs:List α} {a b:α→Nat} (h:∀x∈xs,a x≤b x):
  (xs.map a).sum≤(xs.map b).sum:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
  have rest:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
  have head:=h x (by simp)
  simp only [List.map_cons,List.sum_cons];omega
lemma sumMapStrict {xs:List α} {a b:α→Nat} (h:∀x∈xs,a x≤b x)
  {i:α} (hi:i∈xs) (lt:a i<b i):(xs.map a).sum<(xs.map b).sum:=by
 induction xs with
 | nil=>contradiction
 | cons x xs ih=>
  have rest:=sumMap (xs:=xs) (fun y hy=>h y (List.mem_cons_of_mem x hy))
  have head:=h x (by simp)
  simp only [List.map_cons,List.sum_cons]
  rcases List.mem_cons.mp hi with rfl|hin
  ·omega
  ·have strict:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy)) hin
   omega
abbrev total (f:Fin n→Nat):=((List.finRange n).map f).sum
lemma inR (i:Fin n):i∈List.finRange n:=by
 rw [List.finRange,List.mem_ofFn];exact ⟨i,rfl⟩
lemma mapBound {a:Fin n→Nat} {b:Fin m→Nat} {f:Fin n→Fin m}
  (inj:∀i j,f i=f j→ i=j) (le:∀i,a i≤b (f i)):total a≤total b:=by
 have nd:((List.finRange n).map f).Nodup:=
  List.Pairwise.map f (fun i j ne eq=>ne (inj i j eq)) (NC1.finNodup n)
 have sub:=subsetSum (ys:=List.finRange m) b nd (fun i _=>inR i)
 have first:=sumMap (xs:=List.finRange n) (fun i _=>le i)
 rw [List.map_map] at sub
 exact Nat.le_trans first sub
lemma tight {a:Fin n→Nat} {b:Fin m→Nat} {f:Fin n→Fin m}
  (inj:∀i j,f i=f j→ i=j) (le:∀i,a i≤b (f i)) (eq:total a=total b) (i:Fin n):
  a i=b (f i):=by
 apply Nat.le_antisymm (le i);apply Nat.le_of_not_gt;intro lt
 have strict:=sumMapStrict (xs:=List.finRange n) (fun i _=>le i) (inR i) lt
 have nd:((List.finRange n).map f).Nodup:=
  List.Pairwise.map f (fun i j ne eq=>ne (inj i j eq)) (NC1.finNodup n)
 have sub:=subsetSum (ys:=List.finRange m) b nd (fun j _=>inR j)
 rw [List.map_map] at sub
 exact Nat.not_lt_of_ge (Nat.le_of_eq eq.symm) (Nat.lt_of_lt_of_le strict sub)
lemma totG (a:List α) (w:α→Nat):total (fun i=>w (a.get i))=(a.map w).sum:=by
 apply congrArg List.sum;apply List.ext_getElem
 ·simp
 ·intro i hi hj;simp
end MW
section

namespace MS1 -- MarkedShape
open MW
open NB (gft Ent ctorLaw)
open NC2 (MT)
inductive Rose where
 | node (kids:List Rose)
def rea:Rose→MT
 | .node xs=>gft 0 (fun i:Fin xs.length=>rea (xs.get i))
termination_by t=>sizeOf t
decreasing_by have h:=List.sizeOf_lt_of_mem (xs.get_mem i);simp only [List.get_eq_getElem] at *;simp_wf;omega
def flag (P:Prop) [Decidable P]:=if P then 1 else 0
lemma flaM {P Q:Prop} [Decidable P] [Decidable Q] (h:P→Q):flag P≤flag Q:=by
 unfold flag;split<;>split<;>simp_all
def brn:Rose→Nat
 | .node xs=>flag (2≤xs.length)+(xs.map brn).sum
lemma childBranch (xs:List Rose) (i:Fin xs.length):brn (xs.get i)≤brn (.node xs):=by
 rw [brn]
 have:=NC1.memB (List.mem_map_of_mem (f:=brn) (xs.get_mem i));omega
lemma branchMono (s t:Rose) (h:Ent (rea s) (rea t)):brn s≤brn t:=by
 cases t with
 | node ys=>
  cases s with
  | node xs=>
   rw [rea,rea] at h
   rcases (ctorLaw ..).mp h with ⟨_,f,inj,maps⟩|⟨j,dive⟩
   ·have head:=flaM (P:=2≤xs.length) (Q:=2≤ys.length)
     (fun a=>Nat.le_trans a (NC1.finInj f inj))
    have sub:=mapBound (a:=fun i=>brn (xs.get i)) (b:=fun i=>brn (ys.get i))
     inj (fun i=>branchMono (xs.get i) (ys.get (f i)) (maps i))
    rw [totG,totG] at sub
    simp only [brn];omega
   ·exact Nat.le_trans (branchMono (.node xs) (ys.get j) (by rwa [rea])) (childBranch ys j)
termination_by sizeOf t
decreasing_by
 all_goals subst t;simp_wf
 ·have h:=List.sizeOf_lt_of_mem (ys.get_mem (f i));simp only [List.get_eq_getElem] at h;omega
 ·have h:=List.sizeOf_lt_of_mem (ys.get_mem j);simp only [List.get_eq_getElem] at h;omega
def inflate:Nat→Rose→Rose
 | 0,x=>x
 | n+1,x=>.node [inflate n x]
lemma inflateSize (a:Nat) (s:Rose):brn (inflate a s)=brn s:=by
 induction a with
 | zero=>rfl
 | succ a ih=>simp [inflate,brn,flag,ih]
lemma realiseInflate (a:Nat) (s:Rose):
  rea (inflate a s)=MR1.stem a (rea s):=by
 induction a with
 | zero=>rfl
 | succ a ih=>
  rw [inflate,rea,MR1.stem,MR1.unary]
  apply congrArg (gft 0);funext i
  change Fin 1 at i
  have e:i=0:=Subsingleton.elim _ _
  subst i;exact ih
inductive Plan where
 | node (run:Nat) (kids:List Plan)
def raw:Plan→Rose
 | .node r cs=>inflate r (.node (cs.map raw))
def tree (c:Plan):=rea (raw c)
def mass (c:Plan):=brn (raw c)
lemma massNode (n:Nat) (cs:List Plan):mass (.node n cs)=flag (2≤cs.length)+(cs.map mass).sum:=by
 simp only [mass,raw,inflateSize,brn,List.length_map,List.map_map,Function.comp_def];rfl
lemma graftCast {n m:Nat} (eq:n=m) (f:Fin n→MT) (g:Fin m→MT)
  (same:∀i,f i=g (i.cast eq)):gft 0 f=gft 0 g:=by
 subst m;exact congrArg (gft 0) (funext same)
lemma treeNode (n:Nat) (cs:List Plan):tree (.node n cs)=MR1.stem n
  (gft 0 (fun i:Fin cs.length=>tree (cs.get i))):=by
 rw [tree,raw,realiseInflate,rea]
 apply congrArg (MR1.stem n)
 apply graftCast (List.length_map _)
 intro i
 simp only [List.get_eq_getElem,List.getElem_map,Fin.coe_cast,tree]
def Reg:Plan→Prop
 | .node _ cs=>cs.length≠1∧∀c∈cs,Reg c
end MS1
end

namespace MC -- MarkedComparison
open MS1 MW
open NB (Ent gft ctorLaw fDive)
open NC2 (MT compose ident)
open MR1 (stem)
open CM (eSz)
def core (xs:List Plan):=gft 0 (fun i:Fin xs.length=>tree (xs.get i))
def Match (xs ys:List Plan):=∃f:Fin xs.length→Fin ys.length,
 (∀i j,f i=f j→ i=j)∧∀i,Ent (tree (xs.get i)) (tree (ys.get (f i)))
lemma coreEq (xs:List Plan):core xs=tree (.node 0 xs):=(treeNode 0 xs).symm
lemma anchor {xs ys:List Plan} (size:2≤xs.length)
  (guard:∀j,¬Ent (core xs) (tree (ys.get j))) (a b:Nat)
  (h:Ent (stem a (core xs)) (stem b (core ys))):a≤b∧Match xs ys:=by
 induction b generalizing a with
 | zero=>
  cases a with
  | zero=>
   rcases (ctorLaw ..).mp h with ⟨_,f,inj,kidsT⟩|⟨j,dive⟩
   ·exact ⟨Nat.le_refl _,f,inj,kidsT⟩
   ·exact (guard j dive).elim
  | succ a=>
   rcases (ctorLaw ..).mp h with ⟨_,f,_,kidsT⟩|⟨j,dive⟩
   ·exact (guard (f 0) (compose (MR1.intS a _) (kidsT 0))).elim
   ·exact (guard j (compose (MR1.intS (a+1) _) dive)).elim
 | succ b ih=>
  cases a with
  | zero=>
   obtain ⟨_,dive⟩:=fDive 0 0 _ (fun _:Fin 1=>stem b (core ys)) (by omega) h
   exact ⟨Nat.zero_le _,(ih 0 dive).2⟩
  | succ a=>
   rcases (ctorLaw ..).mp h with ⟨_,_,_,kidsT⟩|⟨_,dive⟩
   ·obtain ⟨le,match_⟩:=ih a (kidsT 0)
    exact ⟨by omega,match_⟩
   ·obtain ⟨le,match_⟩:=ih (a+1) dive
    exact ⟨by omega,match_⟩
def non1 (c:Plan):=flag (2≤(tree c).nodes.length)
def score (K:Nat):Plan→Nat
 | .node r cs=>flag (K≤r) + flag (K≤cs.length) + flag (K≤(cs.map non1).sum) +
   (cs.map (score K)).sum
lemma monotone {s t:Plan} (e:Ent (tree s) (tree t)):mass s≤ mass t:=
 branchMono _ _ e
private lemma lengthMono {xs ys:List Plan} {f:Fin xs.length→Fin ys.length}
  (inj:∀i j,f i=f j→ i=j) (kidsT:∀i,Ent (tree (xs.get i)) (tree (ys.get (f i)))):
  (xs.map non1).sum≤(ys.map non1).sum:=by
 have bound:=mapBound (a:=fun i=>non1 (xs.get i)) (b:=fun i=>non1 (ys.get i)) inj
  (fun i=>flaM (fun h=>Nat.le_trans h (eSz (kidsT i))))
 rwa [totG,totG] at bound
lemma scoreMono (K:Nat) (s t:Plan) (rs:Reg s) (rt:Reg t)
  (same:mass s=mass t) (e:Ent (tree s) (tree t)):score K s≤ score K t:=by
 cases s with
 | node a xs=>
  cases t with
  | node b ys=>
   rw [Reg] at rs rt
   have original:=same
   rw [massNode,massNode] at same
   rw [treeNode,treeNode] at e
   by_cases empty:xs=[]
   ·subst xs
    have ey:ys=[]:=by
     by_cases z:ys.length=0
     ·exact List.length_eq_zero_iff.mp z
     ·have pos:2≤ys.length:=by have:=rt.1;omega
      simp [flag,pos] at same;omega
    subst ys
    have cap:=eSz e
    rw [MR1.steS,MR1.steS] at cap
    have ab:a≤b:=by omega
    simp only [score,List.length_nil,List.map_nil,List.sum_nil]
    have:=flaM (P:=K≤a) (Q:=K≤b) (fun z=>Nat.le_trans z ab);omega
   ·have many:2≤xs.length:=by have:=rs.1;have ne:=List.length_pos_iff.mpr empty;omega
    have target:2≤ys.length:=by
     by_cases ey:ys=[]
     ·subst ys;simp [flag,many] at same
     ·have:=rt.1;have ne:=List.length_pos_iff.mpr ey;omega
    have balanced:(xs.map mass).sum=(ys.map mass).sum:=by simpa [flag,many,target] using same
    have guard (j:Fin ys.length):¬Ent (core xs) (tree (ys.get j)):=by
     intro sub;rw [coreEq] at sub
     have m:=monotone sub;rw [massNode] at m
     have h:=NC1.memB (List.mem_map_of_mem (f:=mass) (ys.get_mem j))
     simp only [List.get_eq_getElem] at m h;simp [flag,many] at m;omega
    obtain ⟨run,f,inj,maps⟩:=anchor many guard a b e
    have norm:∀i,mass (xs.get i)≤ mass (ys.get (f i)):=fun i=>monotone (maps i)
    have sums:total (fun i=>mass (xs.get i))=total (fun j=>mass (ys.get j)):=by
     rwa [totG,totG]
    have eq:=tight inj norm sums
    have sumScore:=mapBound (a:=fun i=>score K (xs.get i)) (b:=fun j=>score K (ys.get j))
     inj (fun i=>scoreMono K _ _ (rs.2 _ (xs.get_mem i)) (rt.2 _ (ys.get_mem (f i))) (eq i) (maps i))
    rw [totG,totG] at sumScore
    have ur:=flaM (P:=K≤a) (Q:=K≤b) (fun k=>Nat.le_trans k run)
    have de:=flaM (P:=K≤xs.length) (Q:=K≤ys.length)
     (fun k=>Nat.le_trans k (NC1.finInj f inj))
    have ed:=flaM (P:=K≤(xs.map non1).sum) (Q:=K≤(ys.map non1).sum)
     (fun k=>Nat.le_trans k (lengthMono inj maps))
    simp only [score];omega
termination_by sizeOf t
decreasing_by
 subst t
 have h:=List.sizeOf_lt_of_mem (ys.get_mem (f i))
 simp only [List.get_eq_getElem] at h
 simp_wf;omega
end MC
section

namespace MR -- MarkedReflection
open MF MS1 MC MW
open NC2 (MT leaf)
open NB (Ent gft)
abbrev tip:=Plan.node 0 []
abbrev twig:=Plan.node 1 []
def arms (l e:Nat) (cs:List Plan):=List.replicate l tip ++ List.replicate e twig ++ cs
def render (p:Values):Fr→Plan
 | .node r fan cs=>
  .node (runS p r) (arms (fan.leaves p) (fan.edges p) (cs.map (render p)))
lemma tipTree:tree tip=leaf:=by
 rw [treeNode];apply congrArg (gft 0);funext i;exact i.elim0
lemma twigTree:tree twig=SF.edgeT:=by
 rw [treeNode];apply congrArg MR1.unary;exact (treeNode 0 []).symm.trans tipTree
lemma graftList (cs:List Plan):gft 0 (fun i:Fin cs.length=>tree (cs.get i))=
  gft 0 (cs.map tree).get:=by
 apply graftCast (List.length_map _).symm
 intro i;simp [List.get_eq_getElem]
lemma native (p:Values) (F:Fr):tree (render p F)=model p F:=by
 cases F with
 | node r f cs=>
  rw [render,treeNode,modN,graftList];congr 1
  change gft 0 ((arms _ _ _).map tree).get=gft 0 (NC.arms _ _ _).get
  have eq:((cs.map (render p)).map tree)=cs.map (model p):=by
   rw [List.map_map];apply List.map_congr_left
   intro c hc;exact native p c
  have listEq:(arms (f.leaves p) (f.edges p) (cs.map (render p))).map tree =
    NC.arms (f.leaves p) (f.edges p) (cs.map (model p)):=by
   simp only [arms,NC.arms,List.map_append,List.map_replicate,tipTree,twigTree,eq]
  rw [listEq]
termination_by sizeOf F
decreasing_by subst F;have:=List.sizeOf_lt_of_mem hc;simp_wf;omega
lemma childCount {f:Fan} {cs:List Fr} (nf:f≠.none→3≤cs.length) (p:Values):
  2≤(arms (f.leaves p) (f.edges p) (cs.map (render p))).length↔2≤cs.length:=by
 have h:f=.none∨f≠.none:=Classical.em _
 rcases h with rfl|nz
 ·simp [arms,Fan.leaves,Fan.edges]
 ·have:=nf nz
  simp [arms];omega
lemma regular (p:Values) (F:Fr) (n:F.Normal):Reg (render p F):=by
 cases F with
 | node r f cs=>
  rw [Fr.Normal] at n;rw [render,Reg]
  constructor
  ·by_cases z:f=.none
   ·subst f;simpa [arms,Fan.leaves,Fan.edges] using n.1
   ·have h:=n.2.1 z;simp [arms];omega
  ·intro c hc
   simp only [arms,List.mem_append,List.mem_map] at hc
   rcases hc with (ha|ha)|⟨x,hx,rfl⟩
   ·rw [List.eq_of_mem_replicate ha];simp [tip,Reg]
   ·rw [List.eq_of_mem_replicate ha];simp [twig,Reg]
   ·exact regular p x (n.2.2 x hx)
termination_by sizeOf F
decreasing_by subst F;have:=List.sizeOf_lt_of_mem hx;simp_wf;omega
lemma sumCat (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>simp [ih,Nat.add_assoc]
def frameMass:Fr→Nat
 | .node _ _ cs=>flag (2≤cs.length)+(cs.map frameMass).sum
lemma massEq (p:Values) (F:Fr) (n:F.Normal):mass (render p F)=frameMass F:=by
 cases F with
 | node r f cs=>
  rw [Fr.Normal] at n;rw [render,massNode,frameMass]
  have count:=childCount n.2.1 p
  have inner:((cs.map (render p)).map mass)=cs.map frameMass:=by
   rw [List.map_map];apply List.map_congr_left
   intro z hz;exact massEq p z (n.2.2 z hz)
  have small (k:Nat):mass (.node k [])=0:=by simp [massNode,flag]
  rw [Nat.le_antisymm (flaM count.mp) (flaM count.mpr)]
  simp only [arms,List.map_append,List.map_replicate,tip,twig,small,inner,sumCat,List.sum_replicate_nat,Nat.mul_zero,Nat.zero_add]
termination_by sizeOf F
decreasing_by subst F;have:=List.sizeOf_lt_of_mem hz;simp_wf;omega
def hits (p:Values) (k:Nat) (xs:List (Fin 3)):=(xs.filter (fun i=>decide (k≤p i))).length
lemma hitsCat (p:Values) (k:Nat) (xs ys:List (Fin 3)):
  hits p k (xs++ys)=hits p k xs+hits p k ys:=by simp [hits,List.filter_append]
lemma oneHit (p:Values) (k:Nat) (i:Fin 3):hits p k [i]=flag (k≤p i):=by
 by_cases h:k≤p i<;>simp [hits,flag,h]
lemma runHits (p:Values) (k:Nat) (hk:0<k) (r:Option (Fin 3)):
  flag (gap1*k≤runS p r)=hits p k r.toList:=by
 cases r with
 | none=>simp [runS,hits,flag,gap1];omega
 | some i=>rw [Option.toList_some,oneHit];apply Nat.le_antisymm<;>apply flaM<;>simp only [runS,gap1]<;>omega
lemma nonleafTip:non1 tip=0:=by rw [non1,tipTree];rfl
lemma nonleafTwig:non1 twig=1:=by rw [non1,twigTree];rfl
lemma fixedNonleaf (ys:List Plan):(ys.map non1).sum≤ys.length:=by
 induction ys with
 | nil=>simp
 | cons x ys ih=>
  have h:non1 x≤1:=by unfold non1 flag;split<;>decide
  simp only [List.map_cons,List.sum_cons,List.length_cons];omega
lemma fanHits (p:Values) (k:Nat) (hk:0<k) (f:Fan) (order:f.Ordered p) (cs:List Plan) (small:cs.length≤32):
  flag (gap1*k≤(arms (f.leaves p) (f.edges p) cs).length) +
   flag (gap1*k≤((arms (f.leaves p) (f.edges p) cs).map non1).sum)=hits p k f.marks:=by
 have short:=fixedNonleaf cs
 simp only [arms,List.length_append,List.length_replicate,List.map_append,List.map_replicate,
  nonleafTip,nonleafTwig,sumCat,List.sum_replicate_nat,Nat.mul_zero,Nat.mul_one,Nat.zero_add]
 have calcFlag (u z:Nat) (sz:z≤32):flag (gap1*k≤ gap1*u+z)=flag (k≤u):=by
  have eq:(gap1*k≤ gap1*u+z)↔k≤u:=by unfold gap1;omega
  exact Nat.le_antisymm (flaM eq.mp) (flaM eq.mpr)
 have zero (z:Nat) (sz:z≤32):flag (gap1*k≤z)=0:=by
  unfold flag gap1;split<;>omega
 cases f with
 | none=>simp [Fan.leaves,Fan.edges,Fan.marks,hits,zero _ small,zero _ (Nat.le_trans short small)]
 | single i=>simp [Fan.leaves,Fan.edges,Fan.marks,oneHit,calcFlag _ _ small,zero _ (Nat.le_trans short small)]
 | double i j=>
  change p i≤p j at order
  have ar:gap1*(p j-p i)+gap1*p i=gap1*p j:=by unfold gap1;omega
  have eq:hits p k [i,j]=flag (k≤p i)+flag (k≤p j):=by
   change hits p k ([i]++[j])=_;rw [hitsCat,oneHit,oneHit]
  simp only [Fan.edges,Fan.leaves,Fan.marks,ar,eq]
  erw [calcFlag (p j) _ small,calcFlag (p i) _ (Nat.le_trans short small)]
  omega
lemma exactScore (p:Values) (k:Nat) (hk:0<k) (F:Fr) (bou:F.fixed≤32)
  (order:F.Ordered p):score (gap1*k) (render p F)=hits p k F.marks:=by
 cases F with
 | node r f cs=>
  rw [Fr.fixed] at bou;rw [Fr.Ordered] at order
  have small:(cs.map (render p)).length≤32:=by rw [List.length_map];have:=kidsBound cs;omega
  have tiny (a:Nat) (sz:a≤1):score (gap1*k) (.node a [])=0:=by
   simp [score,flag,gap1];omega
  have inner (xs:List Fr) (all:∀x∈xs,x∈cs):
    ((xs.map (render p)).map (score (gap1*k))).sum=hits p k (xs.flatMap Fr.marks):=by
   induction xs with
   | nil=>simp [hits]
   | cons x xs ih=>
    have mem:=all x (by simp)
    have bound:x.fixed≤32:=by have:=NC1.memB (List.mem_map_of_mem (f:=Fr.fixed) mem);omega
    have g:=exactScore p k hk x bound (order.2 x mem)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.flatMap_cons,hitsCat,g,
     ih (fun y hy=>all y (List.mem_cons_of_mem x hy))]
  have inside:=inner cs (fun _ h=>h)
  have site:=fanHits p k hk f order.1 (cs.map (render p)) small
  have sum:((arms (f.leaves p) (f.edges p) (cs.map (render p))).map (score (gap1*k))).sum=hits p k (cs.flatMap Fr.marks):=by
   simp only [arms,List.map_append,List.map_replicate,tip,twig,tiny 0 (by decide),tiny 1 (by decide),
    sumCat,List.sum_replicate_nat,Nat.mul_zero,Nat.zero_add,inside]
  rw [render,score,Fr.marks,hitsCat,hitsCat,runHits p k hk r,sum]
  omega
termination_by sizeOf F
decreasing_by subst F;have:=List.sizeOf_lt_of_mem mem;simp_wf;omega
lemma thresholds {p q:Values} {F:Fr} (normal:F.Normal) (bou:F.fixed≤32)
  (src:F.Ordered p) (dst:F.Ordered q) (e:Ent (model p F) (model q F)) (k:Nat) (hk:0<k):
  hits p k F.marks≤hits q k F.marks:=by
 rw [←native,←native] at e
 have count:=scoreMono (gap1*k) _ _ (regular p F normal) (regular q F normal)
  ((massEq p F normal).trans (massEq q F normal).symm) e
 rwa [exactScore p k hk F bou src,exactScore q k hk F bou dst] at count
end MR
end

namespace DMP -- DoubleMarksParameters
open MF
open CT (Tr degree below)
open NC2 (MT leaf)
open NB (real)
open SF (edgeT)
def values (x:Tr) (i:Fin 3):=
 if i.val=0 then x.1 else if i.val=1 then x.2.1 else x.2.2
lemma positive {x:Tr} (s:SS.sorted x) (i:Fin 3):0<values x i:=by
 dsimp [values];dsimp [SS.sorted] at s;split<;>(repeat' split)<;>omega
def thr (ks:List (Fin 3)) (p:Values) (n:Nat):=(ks.filter (fun i=>decide (n≤p i))).length
lemma sortedReflection {ks:List (Fin 3)} (perm:ks.Perm [0,1,2]) {x y:Tr}
  (sx:SS.sorted x) (sy:SS.sorted y)
  (cap:∀k,0<k→ thr ks (values x) k ≤ thr ks (values y) k):below x y:=by
 have bound (k:Nat):thr [0,1,2] (values x) (k+1)≤thr [0,1,2] (values y) (k+1):=by
  have b:=cap (k+1) (by omega)
  unfold thr at *
  rwa [(perm.filter _).length_eq,(perm.filter _).length_eq] at b
 have h0:=bound y.1
 have h1:=bound y.2.1
 have h2:=bound y.2.2
 dsimp [SS.sorted] at sx sy
 have discrete {k a b c:Nat}:
   thr [0,1,2] (values (a,b,c)) k =
   (if k≤a then 1 else 0)+(if k≤b then 1 else 0)+(if k≤c then 1 else 0):=by
  by_cases x:k≤a<;>by_cases y:k≤b<;>by_cases z:k≤c<;>simp [thr,values,x,y,z]
 rcases x with ⟨a,b,c⟩;rcases y with ⟨u,v,w⟩
 simp only [discrete] at h0 h1 h2
 dsimp only at sx sy h0 h1 h2
 change a≤u∧b≤v∧c≤w
 refine ⟨?_,?_,?_⟩
 ·clear h1 h2;(repeat' split at h0)<;>omega
 ·clear h0 h2;(repeat' split at h1)<;>omega
 ·clear h0 h1;(repeat' split at h2)<;>omega
lemma sumA (xs ys:List Nat):(xs++ys).sum=xs.sum+ys.sum:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>simp [ih,Nat.add_assoc]
lemma permSum {xs ys:List Nat} (p:xs.Perm ys):xs.sum=ys.sum:=by
 induction p with
 | nil=>rfl
 | cons a _ ih=>simp [ih]
 | swap a b l=>simp [Nat.add_left_comm]
 | trans _ _ h j=>exact h.trans j
lemma baseSize (l e:Nat) (ks:List MT):(NC.base l e ks).nodes.length=
  1+l+2*e+(ks.map (fun s=>s.nodes.length)).sum:=by
 rw [NC.base,MR1.sizG]
 have all:=MW.totG (NC.arms l e ks) (fun s=>s.nodes.length)
 rw [show ((List.finRange (NC.arms l e ks).length).map
  (fun i=>((NC.arms l e ks).get i).nodes.length)).sum=_ from all]
 simp [NC.arms,sumA,List.map_replicate,List.sum_replicate_nat,SF.edgeSize,
  show leaf.nodes.length=1 from rfl,Nat.mul_comm,Nat.add_assoc]
lemma localRuns (p:Values) (r:Option (Fin 3)):runS p r=gap1*(r.toList.map p).sum:=by
 cases r<;>simp [runS]
lemma localFans (p:Values) (f:Fan) (ord:f.Ordered p):
  f.leaves p+2*f.edges p=gap1*(f.marks.map p).sum:=by
 cases f<;>simp [Fan.leaves,Fan.edges,Fan.marks,Fan.Ordered,gap1] at *<;>omega
lemma costEq (p:Values) (F:Fr) (ordered:F.Ordered p):
  (model p F).nodes.length=F.fixed+gap1*(F.marks.map p).sum:=by
 cases F with
 | node run fan kids=>
  rw [Fr.Ordered] at ordered
  rw [modN,MR1.steS,baseSize,Fr.fixed,Fr.marks]
  have child (c:Fr) (hc:c∈kids):=costEq p c (ordered.2 _ hc)
  have forest {ls:List Fr} (h:∀c∈ls,(model p c).nodes.length=c.fixed+gap1*(c.marks.map p).sum):
    (ls.map (fun c=>(model p c).nodes.length)).sum=
    (ls.map Fr.fixed).sum+gap1*((ls.flatMap Fr.marks).map p).sum:=by
   induction ls with
   | nil=>simp
   | cons c ls ih=>
    have tail:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    have first:=h c (by simp)
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,sumA,Nat.mul_add]
    omega
  have total:=forest child
  have runs:=localRuns p run
  have fans:=localFans p fan ordered.1
  simp only [List.map_map,Function.comp_def,List.map_append,sumA,Nat.mul_add]
  omega
termination_by sizeOf F
decreasing_by have:=List.sizeOf_lt_of_mem (by assumption);simp_all;omega
lemma fits {x:Tr} {F:Fr} (small:F.fixed≤32) (perm:F.marks.Perm [0,1,2])
  (ordered:F.Ordered (values x)):(real (model (values x) F)).n≤SS.cost x:=by
 change (model _ _).nodes.length≤_
 rw [costEq _ _ ordered,permSum (perm.map (values x))]
 simp [values,SS.cost,SS.c,degree,gap1]
 omega
end DMP
section

namespace GD -- GlobalDimension
open TR1 ST1 GE1 FL NC MS MF
open CL1 (Full high)
open NB (real Ent)
open BN (top)
open DMP (values)
lemma increasing {z:CT.Tr} (hz:SS.sorted z):
  ∀i j,i≤j→ values z i≤values z j:=by
 intro i j ij
 dsimp [values,SS.sorted] at *
 split<;>split<;>(repeat' split)<;>omega
lemma prunedHit {s:Nat} {pre rest:List (RT 1)} {cut:RT 1}
  (play:TL s (pre++cut::rest)) (optimal:(pre++cut::rest).length=peak s (fun _:RT 1=>True))
  (large:2^999≤ s) (comb:Full cut) (first:∀T∈pre,¬Full T) (X:Pick)
  (perm:(labels X).Perm [0,1,2]) (bad:¬Linear X):
  ∃T∈pre,∃z,SS.sorted z∧E T (real (model (values z) (FP.prune X))):=by
 let v:=s+pre.length
 let F:=FP.prune X
 have room:2^999≤v:=by dsimp [v];omega
 have budgets:=NCT.budget (OH.startBig room)
 have plen:(labels X).length=3:=perm.length_eq
 have marks:=(FP.doMarks X).trans perm
 have tiny:F.fixed≤32:=by have:=FP.charge X (by omega);dsimp [F];omega
 have normal:=FP.doNormal X
 have ordered (z) (sz:SS.sorted z):F.Ordered (values z):=FP.doOrdered X _ (increasing sz)
 apply OH.excludesSupply (v:=v) (clock:=rfl) play optimal room first
  (NCT.charts play optimal large comb) budgets.1 budgets.2
  (fun z=>real (model (values z) F))
 ·exact fun z sz=>DMP.fits tiny marks (ordered z sz)
 ·intro x y hx hy cmp
  apply DMP.sortedReflection marks hx hy
  exact MR.thresholds normal tiny (ordered x hx) (ordered y hy) ((NB.exact ..).mpr cmp)
 ·intro z sz
  exact DMW.noncomb (DMP.positive sz) normal (FPM.mixed bad)
lemma paid {s q} {pre:List (RT q)} (h:TL s pre):∀T∈pre,T.n≤ s+pre.length:=by
 induction pre generalizing s with
 | nil=>simp
 | cons X xs ih=>
  intro T mem
  rcases List.mem_cons.mp mem with rfl|inside
  ·have a:=h.1;simp only [List.length_cons];omega
  ·have a:=ih h.2.2 _ inside;simp only [List.length_cons];omega
lemma conflictInHistory {s:Nat} {pre rest:List (RT 1)} {cut T:RT 1}
  (play:TL s (pre++cut::rest)) (optimal:(pre++cut::rest).length=peak s (fun _:RT 1=>True))
  (large:2^999≤ s) (comb:Full cut) (first:∀Z∈pre,¬Full Z) (ht:T∈rest)
  (many:OA.cutWidth cut<(high (4*(s+pre.length)+256) (NCT.slots T)).length):
  ∃X:Pick,erase X=NCT.form T∧Valid (4*(s+pre.length)+256) X∧
   ∃Z∈pre,∃z,SS.sorted z∧
    E Z (real (build (ORS.cap (s+pre.length) (expand (values z) (FP.prune X))))):=by
 let v:=s+pre.length
 let L:=4*v+256
 let F:=NCT.form T
 obtain ⟨before,post,cross⟩:=splitL play
 obtain ⟨iso,wf⟩:=NCE.des2 (top T)
 have cutRep:=CC2.vieR comb
 have fee:CL1.weight (CC2.view cut)≤v:=cutRep.1▸post.1
 have avoid:¬E (CL1.tree (CC2.view cut)) (real (build F)):=fun cmp=>
  post.2.1 T ht (comp cutRep.2.1 (comp cmp (BN.whole.mp iso.2)))
 have n:max 2 (CL1.forks (CC2.view cut))<(ML.hot L F).length:=by
  rw [ML.count];exact many
 obtain ⟨p,hp,q,hq,z,hz,pq,pz,qz,bad⟩:=MC1.triple (by dsimp [L];omega:v≤L) F wf _ fee avoid n
 obtain ⟨X,eq,ok,perm,mixed⟩:=MP.selectThree hp hq hz pq pz qz bad
 obtain ⟨Z,hZ,z,sz,hit⟩:=prunedHit play optimal large comb first X perm mixed
 exact ⟨X,eq,ok,Z,hZ,z,sz,ORS.native (paid before Z hZ) hit⟩
end GD
end

namespace FPN -- FramePruneNative
open MS MF FP
open NC (Form build base)
open NB (Ent gft ctorLaw real)
open NC2 (MT leaf ident compose leafAt)
open NCO (appS repS steO baseOrder)
open NWQO (Sub)
open ORS (cap)
open SF (edgeT)
def cli (v:Nat) (p:Values) (F:Fr):=build (cap v (expand p F))
lemma cliN (v:Nat) (p:Values) (r:Option (Fin 3)) (f:Fan) (kids:List Fr):
  cli v p (.node r f kids)=MR1.stem (min (runS p r) v)
   (base (min (f.leaves p) v) (min (f.edges p) v) (kids.map (cli v p))):=by
 simp only [cli,expand,cap,build,List.map_map,Function.comp_def];rfl
lemma noArms:base 0 0 []=leaf:=by
 unfold base leaf
 apply congrArg (gft 0);funext i;exact i.elim0
lemma clippedStub (v:Nat) (p:Values):cli v p stub=leaf:=by
 rw [stub,cliN];simp [runS,Fan.leaves,Fan.edges,MR1.stem,noArms]
lemma forkArms (s:MT):base 0 0 [s,leaf]=NC2.push true s:=by
 unfold base NC2.push
 apply congrArg (gft 0)
 funext i
 have lt:i.val<2:=i.isLt
 by_cases z:i.val=0
 ·have eq:i=(⟨0,by decide⟩:Fin 2):=Fin.ext z
  subst i;rfl
 ·have eq:i=(⟨1,by decide⟩:Fin 2):=Fin.ext (show i.val=1 by omega)
  subst i;rfl
lemma repeatInto {s t:MT} (hit:Ent s t) {a b:Nat} (le:a≤b):
  Sub Ent (List.replicate a s) (List.replicate b t):=by
 induction b generalizing a with
 | zero=>
  have az:a=0:=by omega
  subst a;exact .nil
 | succ b ih=>cases a with
  | zero=>exact NWQO.nilSub _
  | succ a=>simp only [List.replicate_succ];exact .take hit (ih (by omega))
private lemma rootMatch {xs ys:List MT} (hit:Sub Ent xs ys):
  Ent (gft 0 xs.get) (gft 0 ys.get):=by
 obtain ⟨f,inj,each⟩:=BC1.subPos hit
 exact (ctorLaw ..).mpr (Or.inl ⟨rfl,f,inj,each⟩)
lemma withFan {s t l e:Nat} {xs ys:List MT} (sub:Sub Ent xs ys)
  (space:(t=0∧s+3≤l)∨(s≤l∧t+3≤e)∨(t=0∧s+3≤e)):
  Ent (base s t (leaf::leaf::leaf::xs)) (base l e ys):=by
 apply rootMatch
 change Sub Ent (List.replicate s leaf ++ List.replicate t edgeT ++ (List.replicate 3 leaf ++ xs))
  (List.replicate l leaf ++ List.replicate e edgeT ++ ys)
 rcases space with ⟨rfl,lo⟩|⟨lo,hi⟩|⟨rfl,hi⟩
 ·have h:=appS (appS (repS leaf lo) (NWQO.nilSub (R:=Ent) (List.replicate e edgeT))) sub
  simpa only [List.replicate_zero,List.append_nil,←List.append_assoc,List.replicate_append_replicate] using h
 ·have mid:=appS (repS edgeT (Nat.le_refl t)) (repeatInto (leafAt edgeT) (show 3≤e-t by omega))
  rw [List.replicate_append_replicate,show t+(e-t)=e by omega] at mid
  have h:=appS (appS (repS leaf lo) mid) sub
  simpa only [←List.append_assoc] using h
 ·have h:=appS (appS (NWQO.nilSub (R:=Ent) (List.replicate l leaf))
   (repeatInto (leafAt edgeT) hi)) sub
  simpa only [List.replicate_zero,List.append_nil,List.nil_append,←List.append_assoc,List.replicate_append_replicate] using h
lemma singletonChild {x:MT} {ts:List MT} (sub:Sub Ent [x] ts):∃t∈ts,Ent x t:=by
 obtain ⟨f,_,h⟩:=BC1.subPos sub
 let z:Fin [x].length:=⟨0,by simp⟩
 exact ⟨ts.get (f z),ts.get_mem _,h z⟩
lemma noFanMap {v k l e:Nat} {r:Option (Fin 3)} {p:Values} (xs:List Fr) (ys:List MT)
  (run:min (runS p r) v≤k) (center:l+e+ys.length≠1)
  (sub:Sub Ent (xs.map (cli v p)) ys):
  Ent (cli v p (noFan r xs)) (MR1.stem k (base l e ys)):=by
 cases xs with
 | nil=>
  rw [noFan,cliN]
  apply steO run
  simp only [Fan.leaves,Fan.edges,Nat.zero_min,List.map_nil]
  rw [noArms];exact leafAt _
 | cons x tail=>cases tail with
  | nil=>
   obtain ⟨y,mem,hit⟩:=singletonChild sub
   cases r with
   | none=>
    change Ent (cli v p x) _
    exact compose hit (compose (MS2.childBase mem l e) (MR1.intS ..))
   | some i=>
    rw [noFan];simp only [Option.isSome_some,if_true,cliN,List.map_cons,List.map_nil,clippedStub]
    apply steO run
    simp only [Fan.leaves,Fan.edges,Nat.zero_min]
    rw [forkArms];apply MS2.forkBase mem hit
    have:=List.length_pos_of_mem mem;omega
  | cons y tail=>
   rw [noFan,cliN]
   apply steO run
   simpa only [Fan.leaves,Fan.edges,Nat.zero_min] using baseOrder (Nat.zero_le l) (Nat.zero_le e) sub
lemma nodeMap {v k l e:Nat} {r a b:Option (Fin 3)} (p:Values)
  (xs:List Fr) (ys:List MT)
  (rr:r.isSome=true→4*v+256<k) (ll:a.isSome=true→4*v+256<l) (ee:b.isSome=true→4*v+256<e)
  (center:l+e+ys.length≠1) (sub:Sub Ent (xs.map (cli v p)) ys):
  Ent (cli v p (join r (fan a b) xs)) (MR1.stem k (base l e ys)):=by
 have run:min (runS p r) v≤k:=by cases r<;>simp [runS] at *<;>omega
 by_cases free:fan a b=.none
 ·rw [join,if_pos free];exact noFanMap _ _ run center sub
 rw [join,if_neg free,cliN]
 simp only [List.map_cons,clippedStub]
 apply steO run
 apply withFan sub
 cases a with
 | none=>cases b with
  | none=>exact (free rfl).elim
  | some j=>
   apply Or.inr;apply Or.inr;have:=ee rfl
   simp [fan,Fan.edges,Fan.leaves];omega
 | some i=>cases b with
  | none=>
   apply Or.inl;have:=ll rfl
   simp [fan,Fan.edges,Fan.leaves];omega
  | some j=>
   apply Or.inr;apply Or.inl;have:=ll rfl;have:=ee rfl
   by_cases h:i≤j<;>simp [fan,h,Fan.leaves,Fan.edges]<;>omega
lemma extraction (v:Nat) (p:Values) (P:Pick) (ok:Valid (4*v+256) P)
  (well:NC.WFm (erase P)):Ent (cli v p (prune P)) (build (erase P)):=by
 cases P with
 | node k l e r a b kids=>
  rw [Valid] at ok
  rw [erase,NC.WFm] at well
  rw [prune,erase,build]
  apply nodeMap p _ _ ok.1 ok.2.1 ok.2.2.1 (by simpa using well.1)
  have mapped (cs:List Pick) (step:∀c∈cs,Ent (cli v p (prune c)) (build (erase c))):
    Sub Ent (((cs.filter busy).map prune).map (cli v p)) ((cs.map erase).map build):=by
   induction cs with
   | nil=>exact .nil
   | cons c cs ih=>
    have subs:=ih (fun d m=>step d (List.mem_cons_of_mem _ m))
    by_cases h:busy c=true
    ·simp only [List.filter_cons,h,if_true,List.map_cons]
     exact .take (step c (by simp)) subs
    ·simp only [List.filter_cons,h,if_false,List.map_cons]
     exact .skip subs
  exact mapped kids (fun c hc=>extraction v p c (ok.2.2.2 c hc) (well.2 _ (List.mem_map.mpr ⟨c,hc,rfl⟩)))
termination_by sizeOf P
decreasing_by subst P;exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp_wf<;>omega)
end FPN
section

namespace GC -- GlobalComb
open TR1 ST1 GE1 FL CL1
lemma dimension {s:Nat} {pre rest:List (RT 1)} {cut T:RT 1}
  (play:TL s (pre++cut::rest)) (optimal:(pre++cut::rest).length=peak s (fun _:RT 1=>True))
  (large:2^999≤ s) (comb:Full cut) (first:∀Z∈pre,¬Full Z) (ht:T∈rest):
  (high (4*(s+pre.length)+256) (NCT.slots T)).length≤OA.cutWidth cut:=by
 apply Nat.le_of_not_gt
 intro many
 obtain ⟨X,eq,valid,Z,hZ,z,_,hit⟩:=GD.conflictInHistory play optimal large comb first ht many
 obtain ⟨iso,wf⟩:=NCE.des2 (BN.top T)
 have wfX:NC.WFm (MS.erase X):=eq▸wf
 have sub:=FPN.extraction (s+pre.length) (DMP.values z) X valid wfX
 rw [eq] at sub
 have meets:=comp hit (comp ((NB.exact ..).mp sub) (BN.whole.mp iso.2))
 exact (splitL play).2.2 Z hZ T (List.mem_cons_of_mem _ ht) meets
lemma aff1 (s:Nat) (large:2^999≤ s):Aff s (fun _:RT 1=>True) Full:=by
 intro pre cut rest play _ optimal first comb
 have big:4096≤ s+pre.length:=Nat.le_trans (OH.startBig large) (Nat.le_add_right ..)
 obtain ⟨kcap,dcap⟩:=NCT.budget big
 exact OA.affordableAt rfl play optimal first comb big (NCT.charts play optimal large comb)
  kcap dcap (fun T ht=>dimension play optimal large comb first ht)
lemma exchange (s:Nat) (large:2^999≤ s):peak s (fun _:RT 1=>True)=
  peak s OA.Non+peak (s+peak s OA.Non) Full:=
 OA.globalAt s (aff1 s large)
end GC
end

namespace MS3 -- MonomialShadow
open Finset
abbrev Exps (k:ℕ):=Fin k→ℕ
abbrev Family (k:ℕ):=Finset (Exps k)
def bump (x:Exps k) (j:Fin k):Exps k:=fun i=>x i + if i=j then 1 else 0
def move (x:Exps k) (j i:Fin k):Exps k:=
 fun v=>(x v - if v=j then 1 else 0) + if v=i then 1 else 0
def Stable (F:Family k):Prop:=
 ∀x∈F,∀i j,i<j→0<x j→ move x j i ∈ F
noncomputable def upper (F:Family k):Family k:=by
 classical exact F.biUnion (fun x=>univ.image (bump x))
noncomputable def ends (x:Exps k):Finset (Fin k):=by
 classical exact univ.filter (fun i=>∀j,i<j→ x j=0)
lemma mem_upper {F:Family k} {y}:y∈upper F↔∃x∈F,∃i,bump x i=y:=by
 classical simp [upper]
lemma mem_ends {x:Exps k} {i:Fin k}:i∈ends x↔∀j,i<j→ x j=0:=by
 classical simp [ends]
lemma bump_move (x:Exps k) {i j:Fin k} (lt:i<j) (pos:0<x j):
  bump (move x j i) j=bump x i:=by
 funext v
 by_cases vj:v=j
 ·subst v
  simp [move,bump,lt.ne.symm];omega
 ·simp [move,bump,vj]
lemma unique_parent {x z:Exps k} {i j:Fin k} (e:bump x i=bump z j)
  (a:i∈ends x) (b:j∈ends z):i=j∧x=z:=by
 have both {x z:Exps k} {i j:Fin k} (e:bump x i=bump z j) (s:i∈ends x):¬i<j:=by
  intro lt;have eq:=congrFun e j
  simp [bump,lt.ne.symm,mem_ends.mp s j lt] at eq
 have ij:i=j:=le_antisymm (le_of_not_gt (both e.symm b)) (le_of_not_gt (both e a))
 subst j
 refine ⟨rfl,?_⟩
 funext v;exact Nat.add_right_cancel (congrFun e v)
lemma last_parent {F:Family k} (h:Stable F) {y:Exps k} (hy:y∈upper F):
  ∃x∈F,∃i∈ends x,bump x i=y:=by
 classical
 obtain ⟨z,hz,j,rfl⟩:=mem_upper.mp hy
 let y:=bump z j
 let ind1:=univ.filter (fun i:Fin k=>∃x∈F,bump x i=y)
 have mem (i):i∈ind1↔∃x∈F,bump x i=y:=by simp [ind1]
 have nonempty:ind1.Nonempty:=⟨j,(mem j).mpr ⟨z,hz,rfl⟩⟩
 let i:=ind1.max' nonempty
 obtain ⟨x,hx,eq⟩:=(mem i).mp (max'_mem _ nonempty)
 refine ⟨x,hx,i,mem_ends.mpr ?_,eq⟩
 intro l lt
 by_contra ne
 have positive:=Nat.pos_of_ne_zero ne
 have better:=h x hx i l lt positive
 have inside:l∈ind1:=(mem l).mpr ⟨_,better,(bump_move _ lt positive).trans eq⟩
 exact (not_le_of_gt lt) (le_max' _ _ inside)
lemma upper_card (F:Family k) (h:Stable F):(upper F).card=∑ x∈F,(ends x).card:=by
 classical
 rw [←card_sigma];symm
 apply card_bij (fun p _=>bump p.1 p.2)
 ·rintro ⟨x,i⟩ hp
  exact mem_upper.mpr ⟨x,(mem_sigma.mp hp).1,i,rfl⟩
 ·rintro ⟨x,i⟩ hp ⟨y,j⟩ hq eq
  obtain ⟨ij,xy⟩:=unique_parent eq (mem_sigma.mp hp).2 (mem_sigma.mp hq).2
  change i=j at ij;change x=y at xy
  subst j;subst y;rfl
 ·intro y hy
  obtain ⟨x,hx,i,hi,eq⟩:=last_parent h hy
  exact ⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,hi⟩,eq⟩
end MS3
section

namespace LD -- LexDegree
open Finset MS3
abbrev degree (x:Exps 4):=x 0+x 1+x 2+x 3
def leLex (x y:Exps 4):=x 0<y 0∨x 0=y 0∧(x 1<y 1∨x 1=y 1∧x 2≤y 2)
def Homog (d:ℕ) (F:Family 4):=∀x∈F,degree x=d
def Top (d:ℕ) (L:Family 4):=Homog d L∧
 ∀x∈L,∀y,degree y=d→ leLex x y→ y∈L
def dropLast (x:Exps 4):Exps 4:=
 if 0<x 3 then fun i=>if i=3 then x i-1 else x i
 else if 0<x 2 then fun i=>if i=2 then x i-1 else x i
 else if 0<x 1 then fun i=>if i=1 then x i-1 else x i
 else fun i=>if i=0 then x i-1 else x i
lemma fin4 (i:Fin 4):i=0∨i=1∨i=2∨i=3:=by
 have:=i.isLt
 omega
lemma bump_degree (x:Exps 4) (i:Fin 4):degree (bump x i)=degree x+1:=by
 rcases fin4 i with rfl|rfl|rfl|rfl<;>simp [bump,degree]<;>omega
lemma le_refl (x:Exps 4):leLex x x:=Or.inr ⟨rfl,Or.inr ⟨rfl,le_rfl⟩⟩
lemma le_trans {x y z:Exps 4} (ab:leLex x y) (bc:leLex y z):leLex x z:=by
 simp only [leLex] at *;omega
lemma max_parent {x y:Exps 4} {v:Fin 4} (xy:bump x v=y):leLex x (dropLast y):=by
 subst y
 rcases fin4 v with rfl|rfl|rfl|rfl<;>unfold dropLast<;>(repeat' split)<;>simp_all [leLex,bump]
lemma drop_degree {x:Exps 4} {d:ℕ} (pos:degree x=d+1):degree (dropLast x)=d:=by
 unfold dropLast;(repeat' split)<;>simp_all [degree]<;>omega
lemma recover {x:Exps 4} {d:ℕ} (h:degree x=d+1):∃i,bump (dropLast x) i=x:=by
 by_cases n3:0<x 3
 ·refine ⟨3,?_⟩;funext v;rcases fin4 v with rfl|rfl|rfl|rfl<;>simp [dropLast,bump,n3];omega
 by_cases n2:0<x 2
 ·refine ⟨2,?_⟩;funext v;rcases fin4 v with rfl|rfl|rfl|rfl<;>simp [dropLast,bump,n3,n2];omega
 by_cases n1:0<x 1
 ·refine ⟨1,?_⟩;funext v;rcases fin4 v with rfl|rfl|rfl|rfl<;>simp [dropLast,bump,n3,n2,n1];omega
 refine ⟨0,?_⟩;funext v;rcases fin4 v with rfl|rfl|rfl|rfl<;>simp [dropLast,bump,n3,n2,n1]
 unfold degree at h;omega
lemma dropMonotone {x y:Exps 4} (eq:degree x=degree y) (le:leLex x y):
  leLex (dropLast x) (dropLast y):=by
 unfold degree at eq
 unfold leLex at le ⊢
 unfold dropLast
 split<;>(repeat' split)<;>simp at *<;>omega
lemma top_upper {L:Family 4} {d:ℕ} (h:Top d L):Top (d+1) (upper L):=by
 constructor
 ·intro y hy;obtain ⟨x,hx,i,rfl⟩:=mem_upper.mp hy
  rw [bump_degree,h.1 _ hx]
 ·intro x hx y dy le
  obtain ⟨z,hz,i,rfl⟩:=mem_upper.mp hx
  have ex:=h.1 z hz
  obtain ⟨j,eq⟩:=recover dy
  refine mem_upper.mpr ⟨dropLast y,h.2 z hz _ (drop_degree dy) ?_,j,eq⟩
  exact le_trans (max_parent rfl) (dropMonotone (by rw [bump_degree,ex,dy]) le)
end LD
end

namespace FS -- FourShadow
open Finset
open scoped FinsetFamily
abbrev Family (n:ℕ):=Finset (Finset (Fin n))
def Shifted (F:Family n):Prop:=
 ∀s∈F,∀j∈s,∀i:Fin n,i<j→ i∉s→ insert i (s.erase j) ∈ F
noncomputable def ini (s:Finset (Fin n)):Finset (Fin n):=by
 classical exact s.filter (fun i=>∀j:Fin n,j< i→ j∈s)
lemma memi {s:Finset (Fin n)} {i:Fin n}:
  i∈ini s↔i∈s∧∀j:Fin n,j< i→ j∈s:=by
 classical exact mem_filter
lemma eraii {s t:Finset (Fin n)} {i j:Fin n}
  (hi:i∈ini s) (hj:j∈ini t) (e:s.erase i=t.erase j):
  i=j∧s=t:=by
 classical
 obtain ⟨is,all⟩:=memi.mp hi
 obtain ⟨jt,all'⟩:=memi.mp hj
 have notLt:¬i<j:=by
  intro lt
  have h:i∈t.erase j:=mem_erase.mpr ⟨lt.ne,all' i lt⟩
  rw [←e] at h;exact notMem_erase _ _ h
 have notGt:¬j< i:=by
  intro lt
  have h:j∈s.erase i:=mem_erase.mpr ⟨lt.ne,all j lt⟩
  rw [e] at h;exact notMem_erase _ _ h
 have ij:=le_antisymm (le_of_not_gt notGt) (le_of_not_gt notLt)
 subst j
 exact ⟨rfl,(insert_erase is).symm.trans ((congrArg (insert i) e).trans (insert_erase jt))⟩
lemma erais {F:Family n} (shift:Shifted F) {u:Finset (Fin n)}
  (hu:u∈∂ F):∃s∈F,∃i∈ini s,s.erase i=u:=by
 classical
 obtain ⟨t,ht,j,jt,rfl⟩:=mem_shadow_iff.mp hu
 let u:=t.erase j
 have mis:(univ \ u).Nonempty:=⟨j,mem_sdiff.mpr ⟨mem_univ _,notMem_erase _ _⟩⟩
 let i:=(univ \ u).min' mis
 have im:i∉u:=(mem_sdiff.mp (min'_mem _ mis)).2
 have low {a} (h:a∉u):i≤a:=min'_le _ _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
 have ij:i≤j:=low (notMem_erase _ _)
 have S:insert i u ∈ F:=by
  rcases ij.eq_or_lt with eq|lt
  ·simpa [eq,u,insert_erase jt] using ht
  ·apply shift t ht j jt i lt
   intro h;exact im (mem_erase.mpr ⟨lt.ne,h⟩)
 refine ⟨insert i u,S,i,memi.mpr ⟨mem_insert_self ..,?_⟩,erase_insert im⟩
 intro a lt
 apply mem_insert_of_mem
 by_contra bad;exact (not_le_of_gt lt) (low bad)
lemma shadow_card (F:Family n) (shift:Shifted F):
  (∂ F).card=∑ s∈F,(ini s).card:=by
 classical
 rw [←card_sigma]
 symm
 apply card_bij (fun p _=>p.1.erase p.2)
 ·intro p hp
  obtain ⟨s,i⟩:=p
  obtain ⟨sF,iS⟩:=mem_sigma.mp hp
  exact mem_shadow_iff.mpr ⟨s,sF,i,(memi.mp iS).1,rfl⟩
 ·rintro ⟨s,i⟩ hp ⟨t,j⟩ hq eq
  obtain ⟨ij,st⟩:=eraii (mem_sigma.mp hp).2 (mem_sigma.mp hq).2 eq
  change i=j at ij;change s=t at st
  subst t;subst j;rfl
 ·intro u hu
  obtain ⟨s,sF,i,iS,eq⟩:=erais shift hu
  exact ⟨⟨s,i⟩,mem_sigma.mpr ⟨sF,iS⟩,eq⟩
lemma minimal_initials {F L:Family n} {k:ℕ}
  (shiftF:Shifted F) (shiftL:Shifted L) (rank:(F:Set (Finset (Fin n))).Sized k)
  (size:L.card ≤ F.card) (colex:Colex.IsInitSeg L k):
  (∑ s∈L,(ini s).card) ≤ ∑ s∈F,(ini s).card:=by
 rw [←shadow_card _ shiftL,←shadow_card _ shiftF]
 exact Finset.kruskal_katona (𝒜:=F) (𝒞:=L) rank size colex
end FS
section

namespace BC -- BarCoordinates
open Finset MS3 LD
structure Bars (d:ℕ) where
 a:Fin (d+3)
 b:Fin (d+3)
 c:Fin (d+3)
 ab:a<b
 bc:b<c
lemma Bars.ext {s t:Bars d} (ha:s.a=t.a) (hb:s.b=t.b) (hc:s.c=t.c):s=t:=by
 cases s;cases t;simp_all
def Bars.set (s:Bars d):Finset (Fin (d+3)):={s.a,s.b,s.c}
lemma mem_set {s:Bars d} {i:Fin (d+3)}:
  i∈s.set↔i=s.a∨i=s.b∨i=s.c:=by simp [Bars.set]
lemma set_card (s:Bars d):s.set.card=3:=by
 simp [Bars.set,s.ab.ne,s.bc.ne,(s.ab.trans s.bc).ne]
noncomputable def ofSet (s:Finset (Fin (d+3))) (h:s.card=3):Bars d where
 a:=s.orderEmbOfFin h 0
 b:=s.orderEmbOfFin h 1
 c:=s.orderEmbOfFin h 2
 ab:=(s.orderEmbOfFin h).strictMono (by decide)
 bc:=(s.orderEmbOfFin h).strictMono (by decide)
lemma ofSet_set (s:Finset (Fin (d+3))) (h:s.card=3):(ofSet s h).set=s:=by
 apply eq_of_subset_of_card_le _ (by rw [set_card,h])
 intro i hi
 rcases mem_set.mp hi with rfl|rfl|rfl<;>exact s.orderEmbOfFin_mem h _
def encode (x:Exps 4) (h:degree x=d):Bars d where
 a:=⟨x 3,by unfold degree at h;omega⟩
 b:=⟨x 3+1+x 2,by unfold degree at h;omega⟩
 c:=⟨x 3+1+x 2+1+x 1,by unfold degree at h;omega⟩
 ab:=by change x 3<x 3+1+x 2;omega
 bc:=by change x 3+1+x 2<x 3+1+x 2+1+x 1;omega
def decode (s:Bars d):Exps 4:=
 fun i=>if i=0 then d+2-s.c.val else if i=1 then s.c.val-s.b.val-1
  else if i=2 then s.b.val-s.a.val-1 else s.a.val
@[simp] lemma decode0 (s:Bars d):decode s 0=d+2-s.c.val:=rfl
@[simp] lemma decode1 (s:Bars d):decode s 1=s.c.val-s.b.val-1:=rfl
@[simp] lemma decode2 (s:Bars d):decode s 2=s.b.val-s.a.val-1:=rfl
@[simp] lemma decode3 (s:Bars d):decode s 3=s.a.val:=rfl
lemma degree_decode (s:Bars d):degree (decode s)=d:=by
 have ab:=s.ab;have bc:=s.bc;have hc:=s.c.isLt
 simp [degree];omega
lemma dece (x:Exps 4) (h:degree x=d):decode (encode x h)=x:=by
 funext i;rcases fin4 i with rfl|rfl|rfl|rfl<;>simp [encode]<;>unfold degree at h<;>omega
lemma encode_decode (s:Bars d):encode (decode s) (degree_decode s)=s:=by
 have ab:=s.ab;have bc:=s.bc;have hc:=s.c.isLt
 apply Bars.ext<;>apply Fin.ext<;>simp [encode]<;>omega
lemma decode_colex {s t:Bars d} (h:toColex s.set≤toColex t.set):
  leLex (decode t) (decode s):=by
 classical
 have sab:=s.ab;have sbc:=s.bc;have tab:=t.ab;have tbc:=t.bc
 have sc:=s.c.isLt;have tc:=t.c.isLt
 have pre {k} (ks:k∈s.set) (kt:k∉t.set):
   ∃z,(z=t.a∨z=t.b∨z=t.c)∧¬(z=s.a∨z=s.b∨z=s.c)∧k≤z:=by
  obtain ⟨z,zt,zs,cmp⟩:=h ks kt
  exact ⟨z,mem_set.mp zt,fun sz=>zs (mem_set.mpr sz),cmp⟩
 have cc:s.c≤t.c:=by
  by_contra! lt
  have kt:s.c∉t.set:=by rw [mem_set];omega
  obtain ⟨z,hz,_,le⟩:=pre (mem_set.mpr (Or.inr (Or.inr rfl))) kt
  omega
 have bb (eq:s.c=t.c):s.b≤t.b:=by
  by_contra! lt
  have kt:s.b∉t.set:=by rw [mem_set];omega
  obtain ⟨z,hz,ns,le⟩:=pre (mem_set.mpr (Or.inr (Or.inl rfl))) kt
  omega
 have aa (eq:s.c=t.c) (eb:s.b=t.b):s.a≤t.a:=by
  by_contra! lt
  have kt:s.a∉t.set:=by rw [mem_set];omega
  obtain ⟨z,hz,ns,le⟩:=pre (mem_set.mpr (Or.inl rfl)) kt
  omega
 simp [leLex]
 rcases cc.lt_or_eq with less|eq
 ·omega
 rcases (bb eq).lt_or_eq with less|eb
 ·omega
 have:=aa eq eb;omega
noncomputable def family (F:Family 4) (hom:Homog d F):FS.Family (d+3):=
 F.attach.image (fun x=>(encode x.val (hom _ x.property)).set)
lemma famm {F:Family 4} (hom:Homog d F) {s}:
  s∈family F hom↔∃x,∃h:x∈F,(encode x (hom x h)).set=s:=by
 classical
 simp only [family,mem_image,mem_attach,true_and]
 exact ⟨fun ⟨x,e⟩=>⟨x,x.property,e⟩,fun ⟨x,h,e⟩=>⟨⟨x,h⟩,e⟩⟩
lemma set_inj {s t:Bars d} (h:s.set=t.set):s=t:=by
 have sa:=s.ab;have sb:=s.bc;have ta:=t.ab;have tb:=t.bc
 have eq {x}:(x=s.a∨x=s.b∨x=s.c)↔(x=t.a∨x=t.b∨x=t.c):=by
  rw [←mem_set,←mem_set,h]
 have ha:=eq.mp (Or.inl (rfl:s.a=s.a))
 have hc:=eq.mp (Or.inr (Or.inr (rfl:s.c=s.c)))
 have hb:=eq.mp (Or.inr (Or.inl (rfl:s.b=s.b)))
 apply Bars.ext<;>omega
lemma family_card (F:Family 4) (hom:Homog d F):(family F hom).card=F.card:=by
 classical
 rw [family,card_image_of_injOn,card_attach]
 intro x hx y hy e
 exact Subtype.ext ((dece _ (hom _ x.property)).symm.trans
  ((congrArg decode (set_inj e)).trans (dece _ (hom _ y.property))))
lemma family_rank (F:Family 4) (hom:Homog d F):
  (family F hom:Set (Finset (Fin (d+3)))).Sized 3:=by
 intro s hs;obtain ⟨x,hx,rfl⟩:=(famm hom).mp hs;exact set_card _
lemma family_colex (L:Family 4) (top:Top d L):Colex.IsInitSeg (family L top.1) 3:=by
 refine ⟨family_rank L top.1,?_⟩
 intro s t hs h
 obtain ⟨x,hx,rfl⟩:=(famm top.1).mp hs
 let b:=ofSet t h.2
 have sb:b.set=t:=ofSet_set _ _
 have cmp:=decode_colex (s:=b) (t:=encode x (top.1 x hx)) (by rw [sb];exact h.1.le)
 rw [dece] at cmp
 have good:=top.2 x hx (decode b) (degree_decode b) cmp
 exact (famm top.1).mpr ⟨decode b,good,(congrArg Bars.set (encode_decode b)).trans sb⟩
end BC
end

namespace BS -- BarShadow
open Finset MS3 LD BC FS
private lemma firstPrefix (s:Bars d):(∀j:Fin (d+3),j< s.a→ j∈s.set)↔s.a.val=0:=by
 have ab:=s.ab;have bc:=s.bc
 constructor
 ·intro h;by_contra! ne
  let z:Fin (d+3):=⟨0,by omega⟩
  have zv:z.val=0:=rfl
  have:=mem_set.mp (h z (by omega))
  omega
 ·intro eq j lt;omega
private lemma secondPrefix (s:Bars d):(∀j:Fin (d+3),j< s.b→ j∈s.set)↔s.b.val=1:=by
 have ab:=s.ab;have bc:=s.bc
 constructor
 ·intro h;by_contra! ne
  let z:Fin (d+3):=⟨0,by omega⟩
  let o:Fin (d+3):=⟨1,by omega⟩
  have zv:z.val=0:=rfl;have ov:o.val=1:=rfl
  have m0:=mem_set.mp (h z (by omega))
  have m1:=mem_set.mp (h o (by omega))
  omega
 ·intro eq j lt
  exact mem_set.mpr (Or.inl (Fin.ext (by omega)))
private lemma thirdPrefix (s:Bars d):(∀j:Fin (d+3),j< s.c→ j∈s.set)↔s.c.val=2:=by
 have ab:=s.ab;have bc:=s.bc
 constructor
 ·intro h;by_contra! ne
  let z:Fin (d+3):=⟨0,by omega⟩
  let o:Fin (d+3):=⟨1,by omega⟩
  let two:Fin (d+3):=⟨2,by omega⟩
  have zv:z.val=0:=rfl;have ov:o.val=1:=rfl;have tv:two.val=2:=rfl
  have m0:=mem_set.mp (h z (by omega))
  have m1:=mem_set.mp (h o (by omega))
  have m2:=mem_set.mp (h two (by omega))
  omega
 ·intro eq j lt;rw [mem_set];omega
lemma initial_count (s:Bars d):(ini s.set).card=
  (if s.a.val=0 then 1 else 0)+(if s.b.val=1 then 1 else 0)+(if s.c.val=2 then 1 else 0):=by
 classical
 have sub:ini s.set⊆s.set:=fun _ hz=>(memi.mp hz).1
 have count:(ini s.set).card=∑ a∈s.set,if a∈ini s.set then 1 else 0:=by
  simp [Finset.sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
 rw [count]
 have pa:s.a∈ini s.set↔s.a.val=0:=by rw [memi,firstPrefix];simp [mem_set]
 have pb:s.b∈ini s.set↔s.b.val=1:=by rw [memi,secondPrefix];simp [mem_set]
 have pc:s.c∈ini s.set↔s.c.val=2:=by rw [memi,thirdPrefix];simp [mem_set]
 change (∑ i∈{s.a,s.b,s.c},if i∈ini s.set then 1 else 0)=_
 rw [sum_insert (by simp [s.ab.ne,(s.ab.trans s.bc).ne]),sum_insert (by simp [s.bc.ne]),sum_singleton]
 simp only [pa,pb,pc,Nat.add_assoc]
private lemma fin4All (P:Fin 4→Prop):(∀i,P i)↔P 0∧P 1∧P 2∧P 3:=by
 constructor
 ·intro h;exact ⟨h _,h _,h _,h _⟩
 ·rintro ⟨a,b,c,d⟩ i;rcases fin4 i with rfl|rfl|rfl|rfl<;>assumption
lemma ends_count (x:Exps 4):(ends x).card=1+
  (if x 3=0 then 1 else 0)+(if x 3=0∧x 2=0 then 1 else 0)+
  (if x 3=0∧x 2=0∧x 1=0 then 1 else 0):=by
 classical
 have univ4:(univ:Finset (Fin 4))={0,1,2,3}:=by
  ext i;simp only [mem_univ,mem_insert,mem_singleton,true_iff];exact fin4 i
 have e (i:Fin 4):i∈ends x↔((i<0→ x 0=0)∧(i<1→ x 1=0)∧
   (i<2→ x 2=0)∧(i<3→ x 3=0)):=mem_ends.trans (fin4All _)
 have count:(ends x).card=∑ i:Fin 4,if i∈ends x then 1 else 0:=by simp
 rw [count,univ4,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
 by_cases c3:x 3=0<;>by_cases c2:x 2=0<;>by_cases c1:x 1=0<;>
  simp [e,c1,c2,c3]
lemma encoding_count (x:Exps 4) (h:degree x=d):
  (ends x).card=1+(ini (encode x h).set).card:=by
 have b : x 3+1+x 2=1 ↔ x 3=0 ∧ x 2=0 := by omega
 have c : x 3+1+x 2+1+x 1=2 ↔ x 3=0 ∧ x 2=0 ∧ x 1=0 := by omega
 rw [ends_count,initial_count]
 simp only [encode,b,c]
 simp only [Nat.add_assoc]
 by_cases e3 : x 3=0 <;> by_cases e2 : x 2=0 <;> by_cases e1 : x 1=0 <;> simp [e3,e2,e1]
end BS
section

namespace AS -- AdjacentShift
open Finset FS
def Neighbor (F:Family n):=
 ∀s∈F,∀j∈s,∀i:Fin n,i.val+1=j.val→ i∉s→ insert i (s.erase j)∈F
lemma complete {F:Family n} (single:Neighbor F):Shifted F:=by
 classical
 suffices go:∀d (s:Finset (Fin n)),s∈F→∀j∈s,∀i:Fin n,
   i<j→ i∉s→ j.val-i.val=d→ insert i (s.erase j)∈F by
  intro s hs j hj i lt ni;exact go _ s hs j hj i lt ni rfl
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih=>
  intro s hs j hj i lt ni D
  by_cases close:i.val+1=j.val
  ·exact single s hs j hj i close ni
  let m:Fin n:=⟨j.val-1,by have:=j.isLt;omega⟩
  have im:i< m:=by change i.val<j.val-1;omega
  have mj:m<j:=by change j.val-1<j.val;omega
  have next:m.val+1=j.val:=by change j.val-1+1=j.val;omega
  by_cases hm:m∈s
  ·let t:=insert i (s.erase m)
   have ht:t∈F:=ih (m.val-i.val) (by omega) s hs m hm i im ni rfl
   have jj:j∈t:=mem_insert_of_mem (mem_erase.mpr ⟨mj.ne.symm,hj⟩)
   have mm:m∉t:=by simp [t,im.ne.symm]
   have res:=single t ht j jj m next mm
   have eq:insert m (t.erase j)=insert i (s.erase j):=by
    ext z
    by_cases zm:z=m<;>by_cases zi:z=i<;>by_cases zj:z=j<;>
     simp_all [t]
   exact eq▸res
  ·let t:=insert m (s.erase j)
   have ht:t∈F:=single s hs j hj m next hm
   have mm:m∈t:=mem_insert_self ..
   have ii:i∉t:=by simp [t,im.ne,ni]
   have res:=ih (m.val-i.val) (by omega) t ht m mm i im ii rfl
   have eq:insert i (t.erase m)=insert i (s.erase j):=by
    unfold t;rw [erase_insert (by simp [hm])]
   exact eq▸res
end AS
end

namespace CC5 -- CoordinateCompression
open Finset MS3
def key (i j:Fin k) (x:Exps k):Exps k:=
 fun v=>if v=i then x i+x j else if v=j then 0 else x v
def put (i j:Fin k) (x:Exps k) (t:ℕ):Exps k:=
 fun v=>if v=i then x i+x j-t else if v=j then t else x v
variable {i j:Fin k}
lemma key_put (h:i≠j) (x:Exps k) {t} (le:t≤x i+x j):
  key i j (put i j x t)=key i j x:=by
 funext v;by_cases vi:v=i<;>by_cases vj:v=j<;>
  simp [key,put,vi,vj,h,h.symm]<;>omega
lemma key_ext {x y:Exps k} (same:key i j x=key i j y) (slot:x j=y j):
  x=y:=by
 funext v
 by_cases vi:v=i
 ·subst v;have eq:=congrFun same i;simp [key,slot] at eq;exact eq
 by_cases vj:v=j
 ·subst v;exact slot
 ·simpa [key,vi,vj] using congrFun same v
noncomputable def slots (i j:Fin k) (F:Family k) (x:Exps k):Finset ℕ:=by
 classical exact (F.filter (fun z=>key i j z=key i j x)).image (fun z=>z j)
lemma mems {F:Family k} {x:Exps k} {t:ℕ}:
  t∈slots i j F x↔∃z∈F,key i j z=key i j x∧z j=t:=by
 classical
 simp only [slots,mem_image,mem_filter]
 constructor
 ·rintro ⟨z,⟨hz,eq⟩,r⟩;exact ⟨z,hz,eq,r⟩
 ·rintro ⟨z,hz,eq,r⟩;exact ⟨z,⟨hz,eq⟩,r⟩
lemma sloc (F:Family k) {x y:Exps k} (same:key i j x=key i j y):
  slots i j F x=slots i j F y:=by simp only [slots,same]
def rank (S:Finset ℕ) (t:ℕ):=(S.filter (·<t)).card
lemma rank_le (S:Finset ℕ) (t:ℕ):rank S t≤t:=by
 simpa using! card_le_card (show S.filter (·<t) ⊆ range t from
  fun _ h=>mem_range.mpr (mem_filter.mp h).2)
lemma rank_strict {S:Finset ℕ} {a b:ℕ} (inS:a∈S) (lt:a<b):rank S a<rank S b:=by
 apply card_lt_card
 refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v h=>mem_filter.mpr ⟨(mem_filter.mp h).1,
  (mem_filter.mp h).2.trans lt⟩,?_⟩
 intro eq
 have good:a∈S.filter (·<b):=mem_filter.mpr ⟨inS,lt⟩
 rw [←eq] at good;exact (Nat.lt_irrefl _) (mem_filter.mp good).2
private lemma rank_inj {S:Finset ℕ}:Set.InjOn (rank S) S:=by
 intro a ha b hb eq
 rcases lt_trichotomy a b with ab|rfl|ba
 ·exact False.elim ((rank_strict ha ab).ne eq)
 ·rfl
 ·exact False.elim ((rank_strict hb ba).ne eq.symm)
lemma rank_lt {S:Finset ℕ} {a:ℕ} (ha:a∈S):rank S a<S.card:=by
 apply card_lt_card
 refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
 intro eq;rw [←eq] at ha;exact (Nat.lt_irrefl _) (mem_filter.mp ha).2
private lemma ranks (S:Finset ℕ):S.image (rank S)=range S.card:=by
 apply eq_of_subset_of_card_le
 ·rintro _ h;obtain ⟨a,ha,rfl⟩:=mem_image.mp h;exact mem_range.mpr (rank_lt ha)
 ·rw [card_range,card_image_of_injOn rank_inj]
noncomputable def compAt (i j:Fin k) (F:Family k) (x:Exps k):=
 put i j x (rank (slots i j F x) (x j))
noncomputable def compress (i j:Fin k) (F:Family k):=F.image (compAt i j F)
lemma afterKey (h:i≠j) (F:Family k) (x:Exps k):
  key i j (compAt i j F x)=key i j x:=
 key_put h _ (Nat.le_trans (rank_le ..) (by omega))
lemma afterSlot (h:i≠j) (F:Family k) (x:Exps k):
  compAt i j F x j=rank (slots i j F x) (x j):=by
 simp [compAt,put,h.symm]
lemma carc (h:i≠j) (F:Family k):(compress i j F).card=F.card:=by
 apply card_image_of_injOn
 intro x hx y hy same
 have eq:=(afterKey h F x).symm.trans ((congrArg (key i j) same).trans (afterKey h F y))
 apply key_ext eq
 have sx:x j∈slots i j F x:=mems.mpr ⟨x,hx,rfl,rfl⟩
 have sy:y j∈slots i j F y:=mems.mpr ⟨y,hy,rfl,rfl⟩
 have q:=congrFun same j
 rw [afterSlot h,afterSlot h,sloc F eq] at q
 rw [sloc F eq] at sx
 exact rank_inj sx sy q
lemma inc1 (h:i≠j) {F:Family k} {x:Exps k}:
  x∈compress i j F↔x j<(slots i j F x).card:=by
 classical
 constructor
 ·intro mem;obtain ⟨z,hz,rfl⟩:=mem_image.mp mem
  rw [afterSlot h,sloc F (afterKey h F z)]
  exact rank_lt (mems.mpr ⟨z,hz,rfl,rfl⟩)
 ·intro lt
  let S:=slots i j F x
  have rk:x j∈S.image (rank S):=by rw [ranks];exact mem_range.mpr lt
  obtain ⟨a,ha,eq⟩:=mem_image.mp rk
  obtain ⟨z,hz,align,atj⟩:=mems.mp ha
  refine mem_image.mpr ⟨z,hz,key_ext ((afterKey h F z).trans align) ?_⟩
  rw [afterSlot h,sloc F align,atj];exact eq
private lemma bump_keys {x z:Exps k} (eq:key i j x=key i j z) (v:Fin k):
  key i j (bump x v)=key i j (bump z v):=by
 funext l
 by_cases li:l=i
 ·subst l;have tot:=congrFun eq i;simp [key] at tot
  simp [key,bump];omega
 by_cases lj:l=j
 ·subst l;simp [key,li]
 ·have orig:=congrFun eq l;simp [key,li,lj] at orig
  simp [key,li,lj,bump,orig]
private lemma same_successor_key (h:i≠j) (x:Exps k):
  key i j (bump x i)=key i j (bump x j):=by
 funext l;by_cases li:l=i<;>by_cases lj:l=j<;>simp [key,bump,li,lj,h,h.symm]<;>omega
private lemma old_fibre {F:Family k} (x:Exps k) (v:Fin k) (ne:j≠v):
  slots i j F x ⊆ slots i j (upper F) (bump x v):=by
 intro a ha
 obtain ⟨z,hz,eq,atj⟩:=mems.mp ha
 exact mems.mpr ⟨bump z v,mem_upper.mpr ⟨z,hz,v,rfl⟩,bump_keys eq v,
  by simp [bump,ne,atj]⟩
private lemma grow_fibre (h:i≠j) {F:Family k} (x:Exps k)
  (nonempty:(slots i j F x).Nonempty):
  (slots i j F x).card < (slots i j (upper F) (bump x j)).card:=by
 let S:=slots i j F x
 let m:=S.max' nonempty
 have mm:m∈S:=max'_mem _ nonempty
 obtain ⟨z,hz,eq,atj⟩:=mems.mp mm
 apply card_lt_card
 refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
 ·rw [←sloc (upper F) (same_successor_key h x)]
  exact old_fibre _ _ h.symm
 ·intro same
  have out1:m+1∈slots i j (upper F) (bump x j):=
   mems.mpr ⟨bump z j,mem_upper.mpr ⟨z,hz,j,rfl⟩,bump_keys eq j,by simp [bump,atj]⟩
  rw [←same] at out1
  have cap:m+1≤ m:=le_max' _ _ out1
  omega
lemma upper_sub (h:i≠j) (F:Family k):
  upper (compress i j F) ⊆ compress i j (upper F):=by
 intro y hy
 obtain ⟨x,hx,v,rfl⟩:=mem_upper.mp hy
 have bound:=(inc1 h).mp hx
 apply (inc1 h).mpr
 by_cases eq:v=j
 ·subst v
  have more:=grow_fibre h x (Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) bound))
  simp [bump];omega
 ·have count:=card_le_card (old_fibre (i:=i) x v (Ne.symm eq) (F:=F))
  simp [bump,Ne.symm eq];omega
lemma upper_le (h:i≠j) (F:Family k):(upper (compress i j F)).card≤(upper F).card:=by
 simpa only [carc h] using card_le_card (upper_sub h F)
end CC5
section

namespace SC -- StableCompression
open Finset MS3 CC5
def mass (w:Fin k→ℕ) (x:Exps k):=∑ v,w v*x v
def energy (F:Family k):=∑ x∈F,mass Fin.val x
private lemma add_mass (w:Fin k→ℕ) (x:Exps k) (i:Fin k) (t:ℕ):
  mass w (fun v=>x v + if v=i then t else 0)=mass w x+w i*t:=by
 classical
 simp [mass,Nat.mul_add,Finset.sum_add_distrib,mul_ite]
private noncomputable def lost (i j:Fin k) (F:Family k) (x:Exps k):=x j-rank (slots i j F x) (x j)
private lemma conservation {i j:Fin k} (h:i<j) (F:Family k) (x:Exps k):
  (fun v=>compAt i j F x v + if v=j then lost i j F x else 0) =
  (fun v=>x v + if v=i then lost i j F x else 0):=by
 funext v
 have le:=rank_le (slots i j F x) (x j)
 by_cases vi:v=i<;>by_cases vj:v=j<;>
  simp [compAt,put,lost,vi,vj,h.ne,h.ne.symm]<;>omega
private lemma mass_balance {i j:Fin k} (h:i<j) (F:Family k) (x:Exps k)
  (w:Fin k→ℕ):
  mass w (compAt i j F x)+w j*lost i j F x=mass w x+w i*lost i j F x:=by
 have eq:=congrArg (mass w) (conservation h F x)
 simpa only [add_mass] using eq
lemma degree_same {i j:Fin k} (h:i<j) (F:Family k) (x:Exps k):
  mass (fun _=>1) (compAt i j F x)=mass (fun _=>1) x:=
 Nat.add_right_cancel (mass_balance h F x (fun _=>1))
private lemma lower_energy {i j:Fin k} (h:i<j) (F:Family k)
  (change_:compress i j F≠F):energy (compress i j F)<energy F:=by
 classical
 have changeSome:∃x∈F,compAt i j F x≠x:=by
  by_contra bad
  simp only [not_exists,not_and,not_not] at bad
  apply change_
  ext z
  constructor
  ·intro hz;obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
   simpa [bad x hx] using hx
  ·intro hz;exact mem_image.mpr ⟨z,hz,bad z hz⟩
 have inj:=card_image_iff.mp (carc h.ne F)
 unfold energy compress
 rw [sum_image (by intro a ha b hb eq;exact inj ha hb eq)]
 apply sum_lt_sum
 ·intro x _
  have bal:=mass_balance h F x Fin.val
  have le:=Nat.mul_le_mul_right (lost i j F x) (Nat.le_of_lt h)
  omega
 ·obtain ⟨x,hx,neq⟩:=changeSome
  refine ⟨x,hx,?_⟩
  have gap:0<lost i j F x:=by
   by_contra bad
   have z:lost i j F x=0:=by omega
   apply neq;apply key_ext (afterKey h.ne F x)
   rw [afterSlot h.ne];unfold lost at z;have:=rank_le (slots i j F x) (x j);omega
  have bal:=mass_balance h F x Fin.val
  have strict:=Nat.mul_lt_mul_of_pos_right (show i.val<j.val from h) gap
  omega
private lemma key_move {i j:Fin k} (h:i<j) (x:Exps k) (pos:0<x j):
  key i j (move x j i)=key i j x:=by
 funext v
 by_cases vi:v=i<;>by_cases vj:v=j<;>simp [key,move,vi,vj,h.ne,h.ne.symm]<;>omega
lemma closed_pair {i j:Fin k} (h:i<j) (F:Family k) {x:Exps k}
  (hx:x∈compress i j F) (pos:0<x j):move x j i∈compress i j F:=by
 have bound:=(inc1 h.ne).mp hx
 apply (inc1 h.ne).mpr
 rw [sloc F (key_move h x pos)]
 simp [move,h.ne.symm];omega
lemma existence (d:ℕ) (F:Family k) (degree:∀x∈F,mass (fun _=>1) x=d):
  ∃G:Family k,Stable G∧(∀x∈G,mass (fun _=>1) x=d)∧
   G.card=F.card∧(upper G).card≤(upper F).card:=by
 classical
 induction e:energy F using Nat.strongRecOn generalizing F with
 | ind e ih=>
  by_cases ready:Stable F
  ·exact ⟨F,ready,degree,rfl,le_rfl⟩
  unfold Stable at ready
  push Not at ready
  obtain ⟨x,hx,i,j,lt,pos,bad⟩:=ready
  let C:=compress i j F
  have ne:C≠F:=by
   intro eq;apply bad
   rw [←eq] at hx ⊢;exact closed_pair lt F hx pos
  have hom (y) (hy:y∈C):mass (fun _=>1) y=d:=by
   obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
   exact (degree_same lt F z).trans (degree z hz)
  obtain ⟨G,sg,hg,size,shadow⟩:=ih (energy C) (e▸lower_energy lt F ne) C hom rfl
  exact ⟨G,sg,hg,size.trans (carc lt.ne F),shadow.trans (upper_le lt.ne F)⟩
end SC
end

namespace BS1 -- BarShifting
open Finset MS3 LD BC
lemma shifted {F:Family 4} (h:Homog d F) (stable:Stable F):
  FS.Shifted (family F h):=by
 classical
 apply AS.complete
 intro s hs j hj i next vacant
 obtain ⟨x,hx,rfl⟩:=(famm h).mp hs
 let b:=encode x (h x hx)
 change j∈b.set at hj;change i∉b.set at vacant
 have no:=mt mem_set.mpr vacant
 have vals:b.a.val=x 3∧b.b.val=x 3+1+x 2∧b.c.val=x 3+1+x 2+1+x 1:=⟨rfl,rfl,rfl⟩
 have ab:=b.ab;have bc:=b.bc
 rcases mem_set.mp hj with aj|bj|cj
 ·subst j
  have xp:0<x 3:=by omega
  let y:=move x 3 2
  have hy:y∈F:=stable x hx 2 3 (by decide) xp
  let t:=encode y (h y hy)
  have ta:t.a=i:=by apply Fin.ext;change y 3=_;simp [y,move];omega
  have tb:t.b=b.b:=by apply Fin.ext;change y 3+1+y 2=_;simp [y,move];omega
  have tc:t.c=b.c:=by apply Fin.ext;change y 3+1+y 2+1+y 1=_;simp [y,move];omega
  refine (famm h).mpr ⟨y,hy,?_⟩
  change t.set=insert i (b.set.erase b.a)
  ext z;simp only [mem_set,mem_insert,mem_erase,ta,tb,tc];omega
 ·subst j
  have xp:0<x 2:=by omega
  let y:=move x 2 1
  have hy:y∈F:=stable x hx 1 2 (by decide) xp
  let t:=encode y (h y hy)
  have ta:t.a=b.a:=by apply Fin.ext;change y 3=_;simp [y,move];omega
  have tb:t.b=i:=by apply Fin.ext;change y 3+1+y 2=_;simp [y,move];omega
  have tc:t.c=b.c:=by apply Fin.ext;change y 3+1+y 2+1+y 1=_;simp [y,move];omega
  refine (famm h).mpr ⟨y,hy,?_⟩
  change t.set=insert i (b.set.erase b.b)
  ext z;simp only [mem_set,mem_insert,mem_erase,ta,tb,tc];omega
 ·subst j
  have xp:0<x 1:=by omega
  let y:=move x 1 0
  have hy:y∈F:=stable x hx 0 1 (by decide) xp
  let t:=encode y (h y hy)
  have ta:t.a=b.a:=by apply Fin.ext;change y 3=_;simp [y,move];omega
  have tb:t.b=b.b:=by apply Fin.ext;change y 3+1+y 2=_;simp [y,move];omega
  have tc:t.c=i:=by apply Fin.ext;change y 3+1+y 2+1+y 1=_;simp [y,move];omega
  refine (famm h).mpr ⟨y,hy,?_⟩
  change t.set=insert i (b.set.erase b.c)
  ext z;simp only [mem_set,mem_insert,mem_erase,ta,tb,tc];omega
lemma stable_top {L:Family 4} (h:Top d L):Stable L:=by
 intro x hx i j ij pos
 have deg:=h.1 x hx
 apply h.2 x hx
 ·rcases fin4 i with rfl|rfl|rfl|rfl<;>rcases fin4 j with rfl|rfl|rfl|rfl<;>
   simp_all [degree,move]<;>omega
 ·rcases fin4 i with rfl|rfl|rfl|rfl<;>rcases fin4 j with rfl|rfl|rfl|rfl<;>
   simp_all [leLex,move]
end BS1
section

namespace FL1 -- FourLex
open Finset MS3 LD BC
lemma mass_degree (x:Exps 4):SC.mass (fun _=>1) x=degree x:=by
 classical
 have univ4:(univ:Finset (Fin 4))={0,1,2,3}:=by
  ext i;simp only [mem_univ,mem_insert,mem_singleton,true_iff];exact fin4 i
 simp [SC.mass,univ4,degree,Nat.add_assoc]
lemma stable_shadow (F:Family 4) (hom:Homog d F) (stable:Stable F):
  (upper F).card=F.card+∑ s∈family F hom,(FS.ini s).card:=by
 classical
 have inj:Set.InjOn (fun x:{x // x∈F}=>(encode x.val (hom _ x.property)).set) F.attach:=
  card_image_iff.mp ((family_card F hom).trans (card_attach (s:=F)).symm)
 rw [upper_card _ stable,family,sum_image (fun _ ha _ hb eq=>inj ha hb eq)]
 calc (∑ x∈F,(ends x).card)=∑ z∈F.attach,(ends z.val).card:=(sum_attach ..).symm
      _=∑ z∈F.attach,(1+(FS.ini (encode z.val (hom _ z.property)).set).card):=by
        apply sum_congr rfl;intro z _;exact BS.encoding_count _ _
      _=_:=by rw [sum_add_distrib];simp
lemma upper_min {d:ℕ} (F L:Family 4) (hf:Homog d F) (hl:Top d L)
  (size:L.card≤F.card):(upper L).card≤(upper F).card:=by
 classical
 obtain ⟨G,sg,dg,cg,ug⟩:=SC.existence d F (fun x h=>(mass_degree x).trans (hf x h))
 have hg:Homog d G:=fun x h=>(mass_degree x).symm.trans (dg x h)
 have sl:=BS1.stable_top hl
 have compare:=FS.minimal_initials (BS1.shifted hg sg) (BS1.shifted hl.1 sl)
  (family_rank G hg) (by rw [family_card,family_card,cg];exact size) (family_colex L hl)
 apply le_trans _ ug
 rw [stable_shadow L hl.1 sl,stable_shadow G hg sg,cg]
 exact Nat.add_le_add size compare
end FL1
end

namespace GC1 -- GreedyClock
open CT (Tr)
open CR1 (tower)
def step (n:Nat):Tr→Option Tr
 | (a,b,c+1)=>some (a,b,c)
 | (a,b+1,0)=>some (a,b,n+1-a-b)
 | (a+1,0,0)=>some (a,n+1-a,0)
 | (0,0,0)=>none
inductive Run:Nat→Tr→List Tr→Prop
 | stop (n):Run n (0,0,0) [(0,0,0)]
 | more {n x y xs}:step n x=some y→Run (n+1) y xs→Run n x (x::xs)
def finish (n:Nat) (a b c:Nat):Nat:=
 match a,b,c with
 | a,b,c+1=>finish (n+1) a b c
 | a,b+1,0=>finish (n+1) a b (n+1-a-b)
 | a+1,0,0=>finish (n+1) a (n+1-a) 0
 | 0,0,0=>n+1
termination_by (a,b,c)
lemma existsRun (n a b c:Nat):
  ∃xs,Run n (a,b,c) xs∧n+xs.length=finish n a b c:=by
 cases c with
 | succ c=>
  obtain ⟨xs,run,clock⟩:=existsRun (n+1) a b c
  exact ⟨(a,b,c+1)::xs,.more (by cases a<;>cases b<;>rfl) run,by rw [finish,List.length_cons];omega⟩
 | zero=>
  cases b with
  | succ b=>
   obtain ⟨xs,run,clock⟩:=existsRun (n+1) a b (n+1-a-b)
   exact ⟨(a,b+1,0)::xs,.more (by cases a<;>rfl) run,by rw [finish,List.length_cons];omega⟩
  | zero=>
   cases a with
   | succ a=>
    obtain ⟨xs,run,clock⟩:=existsRun (n+1) a (n+1-a) 0
    exact ⟨(a+1,0,0)::xs,.more rfl run,by rw [finish,List.length_cons];omega⟩
   | zero=>exact ⟨_,.stop n,by rw [finish];rfl⟩
termination_by (a,b,c)
lemma spendLast (n a b c:Nat):finish n a b c=finish (n+c) a b 0:=by
 induction c generalizing n with
 | zero=>rfl
 | succ c ih=>
  rw [finish,ih];congr 1;omega
lemma spendRows (a b s:Nat):
  finish (a+b+s) a b 0=finish (a+(2^b*(s+4)-4)) a 0 0:=by
 induction b generalizing s with
 | zero=>simp
 | succ b ih=>
  rw [finish,spendLast]
  have go:=ih (2*s+4)
  have left:a+(b+1)+s+1+(a+(b+1)+s+1-a-b)=a+b+(2*s+4):=by omega
  rw [left,go]
  congr 2
  rw [Nat.pow_succ,Nat.mul_assoc]
  have:2*s+4+4=2*(s+4):=by omega
  rw [this]
lemma spendLayer (a s:Nat):
  finish (a+1+s) (a+1) 0 0=finish (a+(2^(s+4)-4)) a 0 0:=by
 rw [finish]
 have arg:a+1+s+1-a=s+2:=by omega
 rw [arg]
 have clock:a+1+s+1=a+(s+2)+0:=by omega
 rw [clock,spendRows];simp only [Nat.zero_add]
 have scale:2^(s+2)*4=2^(s+4):=(Nat.pow_add 2 (s+2) 2).symm
 rw [scale]
lemma allLayers (a i s:Nat) (phase:s+4=tower (i+1)):
  finish (a+s) a 0 0+3=tower (i+a+1):=by
 induction a generalizing i s with
 | zero=>rw [finish];simpa using phase
 | succ a ih=>
  rw [spendLayer]
  have large:4≤2^(s+4):=
   Nat.le_trans (by decide:4≤2^4) (Nat.pow_le_pow_right (by decide) (by omega))
  have next:2^(s+4)-4+4=tower ((i+1)+1):=by
   change 2^(s+4)-4+4=2^(tower (i+1));rw [←phase];omega
  simpa only [show i+(a+1)+1=(i+1)+a+1 by omega] using ih (i+1) _ next
lemma exactRun (d:Nat):
  ∃xs:List Tr,Run d (d,0,0) xs∧d+xs.length+3=tower (d+1):=by
 obtain ⟨xs,h,clock⟩:=existsRun d d 0 0
 refine ⟨xs,h,?_⟩
 have result:=allLayers d 0 0 (by decide)
 simpa [clock] using result
end GC1
section

namespace DL -- DynamicLex
open Finset MS3 LD
open CT (Tr Quad)
def ofQuad (x:Quad):Exps 4:=fun i=>
 if i=0 then x.1.1 else if i=1 then x.1.2.1 else if i=2 then x.1.2.2 else x.2
def pivot (n:ℕ) (s:Tr):Exps 4:=ofQuad (s,n-CT.degree s)
lemma degree_quad (x:Quad):degree (ofQuad x)=CT.sum x:=by
 simp [degree,ofQuad,CT.sum,CT.degree]
lemma pivot_degree {n:ℕ} {s:Tr} (hs:CT.degree s≤n):
  degree (pivot n s)=n:=by
 rw [pivot,degree_quad];unfold CT.sum;dsimp;omega
noncomputable def shell (n:ℕ):Family 4:=by
 classical exact (Fintype.piFinset (fun _:Fin 4=>range (n+1))).filter (degree ·=n)
lemma mem_shell {n:ℕ} {x:Exps 4}:x∈shell n↔degree x=n:=by
 classical
 simp only [shell,mem_filter,Fintype.mem_piFinset,mem_range]
 refine ⟨And.right,fun h=>⟨?_,h⟩⟩
 intro i;rcases fin4 i with rfl|rfl|rfl|rfl<;>unfold degree at h<;>omega
noncomputable def seg (n:ℕ) (s:Tr):Family 4:=by
 classical exact (shell n).filter (leLex (pivot n s))
noncomputable def before (n:ℕ) (s:Tr):Family 4:=by
 classical exact (seg n s).erase (pivot n s)
lemma mem_segment {n:ℕ} {s:Tr} {x:Exps 4}:
  x∈seg n s↔degree x=n∧leLex (pivot n s) x:=by
 classical simp only [seg,mem_filter,mem_shell]
lemma segment_top (n:ℕ) (s:Tr):Top n (seg n s):=
 ⟨fun _ hx=>(mem_segment.mp hx).1,
  fun _ hx _ dy h=>mem_segment.mpr ⟨dy,le_trans (mem_segment.mp hx).2 h⟩⟩
lemma mem_pivot {n:ℕ} {s:Tr} (hs:CT.degree s≤n):
  pivot n s∈seg n s:=mem_segment.mpr ⟨pivot_degree hs,le_refl _⟩
lemma card_segment {n:ℕ} {s:Tr} (hs:CT.degree s≤n):
  (seg n s).card=(before n s).card+1:=by
 classical exact (card_erase_add_one (mem_pivot hs)).symm
lemma cooc {x y:Exps 4} (hne:x≠y)
  (eq:degree x=degree y):x 0≠y 0∨x 1≠y 1∨x 2≠y 2:=by
 by_contra! h
 apply hne;funext i
 rcases fin4 i with rfl|rfl|rfl|rfl
 ·exact h.1
 ·exact h.2.1
 ·exact h.2.2
 ·unfold degree at eq;omega
lemma preceding {n:ℕ} {s t:Tr} (feas:CT.degree s≤n)
  (step:GC1.step n s=some t):
  CT.degree t≤n+1∧∀z∈before (n+1) t,leLex (pivot n s) z:=by
 classical
 rcases s with ⟨a,b,c⟩
 cases c<;>cases b<;>cases a<;>simp [GC1.step] at step<;>subst t
 all_goals
  constructor
  ·simp [CT.degree] at *;omega
  ·intro z hz
   obtain ⟨hn,hm⟩:=mem_erase.mp hz
   obtain ⟨dz,lex⟩:=mem_segment.mp hm
   have neq:=cooc hn (dz.trans (pivot_degree
    (by dsimp [CT.degree] at feas ⊢;omega)).symm)
   simp [leLex,pivot,ofQuad,degree,CT.degree] at neq lex dz feas ⊢;omega
lemma shadow_segment {n:ℕ} {s:Tr} (hs:CT.degree s≤n)
  {z:Exps 4} (dz:degree z=n+1) (lex:leLex (pivot n s) z):
  z∈upper (seg n s):=by
 have mem:bump (pivot n s) 3 ∈ upper (seg n s):=
  mem_upper.mpr ⟨_,mem_pivot hs,3,rfl⟩
 apply (top_upper (segment_top n s)).2 _ mem _ dz
 simpa [leLex,bump] using lex
def Avoids (F:Family 4) (ys:List Quad):=
 ∀f∈F,∀y∈ys,¬(∀i,f i≤ofQuad y i)
lemma quad_le {x y:Quad} (h:∀i,ofQuad x i≤ofQuad y i):
  CT.le4 x y:=by
 exact ⟨⟨by simpa [ofQuad] using h 0,by simpa [ofQuad] using h 1,
  by simpa [ofQuad] using h 2⟩,by simpa [ofQuad] using h 3⟩
lemma consume {n:ℕ} {s:Tr} {F:Family 4} {y:Quad} {ys:List Quad}
  (hs:CT.degree s≤n) (hom:Homog n F)
  (enough:(before n s).card≤F.card) (avoid:Avoids F (y::ys))
  (dy:CT.sum y=n)
  (bad:∀z∈ys,¬CT.le4 y z∧¬CT.le4 z y):
  let G:=insert (ofQuad y) F
  Homog (n+1) (upper G)∧(upper (seg n s)).card≤(upper G).card∧
  Avoids (upper G) ys:=by
 classical
 intro G
 have fresh:ofQuad y∉F:=fun h=>avoid _ h _ (by simp) (fun _=>le_rfl)
 have hG:Homog n G:=by
  intro x hx;rcases mem_insert.mp hx with rfl | hx
  ·exact (degree_quad y).trans dy
  ·exact hom x hx
 refine ⟨?_,FL1.upper_min G _ hG (segment_top n s) ?_,?_⟩
 ·intro x hx;obtain ⟨z,hz,i,rfl⟩:=mem_upper.mp hx;rw [bump_degree,hG _ hz]
 ·rw [card_segment hs];dsimp [G];rw [card_insert_of_notMem fresh];omega
 ·intro f hf z hz le
  obtain ⟨x,hx,i,rfl⟩:=mem_upper.mp hf
  have divides:∀j,x j≤ofQuad z j:=by
   intro j;exact (Nat.le_add_right _ _).trans (le j)
  rcases mem_insert.mp hx with rfl | hx
  ·exact (bad z hz).1 (quad_le divides)
  ·exact avoid _ hx z (List.mem_cons_of_mem _ hz) divides
lemma end_shadow (n:ℕ):upper (seg n (0,0,0))=shell (n+1):=by
 classical
 ext z;rw [mem_shell]
 constructor
 ·exact (top_upper (segment_top n (0,0,0))).1 z
 ·intro dz;apply shadow_segment (s:=(0,0,0)) (by simp [CT.degree]) dz
  simp [leLex,pivot,ofQuad];omega
lemma start_before (d:ℕ):before d (d,0,0)=∅:=by
 classical
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro z hz
 obtain ⟨hn,hm⟩:=mem_erase.mp hz
 obtain ⟨dz,lex⟩:=mem_segment.mp hm
 have neq:=cooc hn (dz.trans (pivot_degree
  (by simp [CT.degree])).symm)
 simp [pivot,ofQuad,leLex,degree] at neq dz lex;omega
lemma dominates {n:ℕ} {s:Tr} {xs:List Tr}
  (run:GC1.Run n s xs):
  ∀(ys:List Quad) (F:Family 4),CT.degree s≤n→
  Homog n F→(before n s).card≤F.card→Avoids F ys→
  CT.Graded n ys→
  ys.Pairwise (fun x y=>¬CT.le4 x y∧¬CT.le4 y x)→
  ys.length≤xs.length:=by
 classical
 induction run with
 | stop n=>
  intro ys F hs hom enough avoid graded pair
  cases ys with
  | nil=>simp
  | cons y ys=>
   obtain ⟨dy,rest⟩:=graded
   obtain ⟨hG,cmp,free⟩:=consume hs hom enough avoid dy (List.pairwise_cons.mp pair).1
   cases ys with
   | nil=>simp
   | cons z zs=>
    have eq:upper (insert (ofQuad y) F)=shell (n+1):=by
     apply eq_of_subset_of_card_le (fun x hx=>mem_shell.mpr (hG x hx))
     rwa [← end_shadow]
    have hz:ofQuad z∈upper (insert (ofQuad y) F):=by
     rw [eq,mem_shell,degree_quad];exact rest.1
    exact False.elim (free _ hz _ (by simp) (fun _=>le_rfl))
 | @more n s t xs step run ih=>
  intro ys F hs hom enough avoid graded pair
  cases ys with
  | nil=>simp
  | cons y ys=>
   obtain ⟨dy,rest⟩:=graded
   obtain ⟨bad,pw⟩:=List.pairwise_cons.mp pair
   obtain ⟨hG,cmp,free⟩:=consume hs hom enough avoid dy bad
   obtain ⟨ht,pred⟩:=preceding hs step
   have sub:before (n+1) t⊆upper (seg n s):=by
    intro x hx
    exact shadow_segment hs (mem_segment.mp (mem_erase.mp hx).2).1 (pred x hx)
   have tail:=ih ys _ ht hG ((card_le_card sub).trans cmp) free rest pw
   simpa using tail
lemma antichainBound:CT.antiB:=by
 classical
 intro d ys _ graded pw
 obtain ⟨xs,run,count⟩:=GC1.exactRun d
 have bound:=dominates run ys ∅ (by simp [CT.degree])
  (by simp [Homog]) (by rw [start_before])
  (by simp [Avoids]) graded pw
 omega
end DL
end
section

namespace FT -- FiniteTerminal
open TR1 ST1 GE1 CL1 CR1
lemma towerStart:2^999 ≤ tower 250:=by
 have g:=TR.grow 248
 have step (n k:Nat) (h:k≤tower n):2^k≤tower (n+1):=
  Nat.pow_le_pow_right (by decide:0<2) h
 exact step 249 999 (Nat.le_trans (by decide:999≤2^10) (step 248 10 (by omega)))
lemma finish (s:Nat) (fund:tower 250≤ s):
  ∃w,s≤w∧s+peak s (fun _:RT 1=>True)=4*tower (w-3):=by
 let u:=s+peak s OA.Non
 let w:=u+peak u TM
 have hs:2^999≤ s:=Nat.le_trans towerStart fund
 have hsu:s≤u:=Nat.le_add_right ..
 have huw:u≤w:=Nat.le_add_right ..
 have hu:4096≤u:=Nat.le_trans DR.magnitude (Nat.le_trans fund hsu)
 have hw:=Nat.le_trans hu huw
 have c1:=GC.exchange s hs
 have c2:=VCE.finalC2 u hu
 change peak u Full=peak u TM+peak w TA.AM2 at c2
 have c3:=TA.terminal DL.antichainBound (by omega:5≤w)
  (VFE.finalExchange w hw)
 refine ⟨w,Nat.le_trans hsu huw,?_⟩
 rw [c1]
 change s+(peak s OA.Non+peak u Full)=_
 rw [c2]
 dsimp [w,u] at c3 ⊢;omega
end FT
end
section

namespace AllTreeArithmetic
open ST1 CR1 TR
lemma identity (n:Nat) (hn:3≤n):
  ∃w:Nat,tower 250≤w∧TREE n=4*tower (w-3)-1:=by
 obtain ⟨q,rfl⟩:∃q,n=q+1:=⟨n-1,by omega⟩
 have hq:2≤q:=by omega
 obtain ⟨c,front⟩:=FA1.global q hq
 have fund:=FF.funded c hq
 obtain ⟨w,hw,tail⟩:=FT.finish (FC3.W c) (by omega)
 exact ⟨w,by omega,by omega⟩
lemma composite (n:Nat) (hn:3≤n):
  ∃a b:Nat,1<a∧1<b∧a*b=TREE n:=by
 obtain ⟨w,hw,eq⟩:=identity n hn
 have g:=grow 250
 rw [eq]
 change ∃a b:Nat,1<a∧1<b∧a*b=last (w-3)
 rw [show w-3=(w-5)+2 by omega]
 exact factors _
end AllTreeArithmetic
end

namespace FinitePrimality
open ST1 (TREE)
lemma notPrimeOfFactors {m a b:Nat} (ha:1<a) (hb:1<b) (prod:a*b=m):¬Nat.Prime m:=by
 intro p
 have sma:a< m:=by
  rw [←prod]
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hb (by omega:0<a)
 have equals:=(Nat.prime_def_lt.mp p).2 a sma ⟨b,prod.symm⟩
 omega
lemma treeNotPrime (n:Nat) (hn:2<n):¬Nat.Prime (TREE n):=by
 obtain ⟨a,b,ha,hb,prod⟩:=AllTreeArithmetic.composite n (by omega)
 exact notPrimeOfFactors ha hb prod
end FinitePrimality

namespace Connect510733
-- Compare the registered child-list encoding with the meet-table definition.
open OMA.S_mo_510733
open ST1
open FOB (Indexed indexedIff)
open scoped BigOperators
variable {q:ℕ}
lemma sizeList (xs:List (CTree q)):
  CTree.sizeList xs=∑ i:Fin xs.length,(xs.get i).size:=by
 induction xs with
 | nil=>simp [CTree.sizeList]
 | cons a l ih=>
  simp only [CTree.sizeList,List.length_cons,Fin.sum_univ_succ]
  simpa using congrArg (a.size + ·) ih
lemma nodeSize (c:Fin q) (xs:List (CTree q)):
  (CTree.node c xs).size=1 + ∑ i:Fin xs.length,(xs.get i).size:=by
 rw [CTree.size,sizeList]
lemma childLt (c:Fin q) (xs:List (CTree q)) (i:Fin xs.length):
  (xs.get i).size < (CTree.node c xs).size:=by
 rw [nodeSize,add_comm]
 exact Nat.lt_succ_of_le (Finset.single_le_sum (f:=fun j:Fin xs.length=>(xs.get j).size)
  (fun _ _=>Nat.zero_le _) (Finset.mem_univ i))
noncomputable def code (t:CTree q):NB.RT q:=
 match t with
 | .node c xs=>NB.gft c fun i:Fin xs.length=>code (xs.get i)
termination_by t.size
decreasing_by exact childLt _ _ _
open NB (gft Ent ctorLaw real)
lemma weight (t:CTree q):(code t).nodes.length=t.size:=by
 cases t with
 | node c xs=>
  rw [code,nodeSize]
  simp only [gft,NB.kAdr,List.length_cons,
   List.length_flatMap,List.length_map]
  rw [← List.ofFn_eq_map,List.sum_ofFn,add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _=>weight (xs.get i)
termination_by t.size
decreasing_by exact childLt _ _ _
lemma reflects (s t:CTree q) (h:Ent (code s) (code t)):Emb s t:=by
 cases s with
 | node c xs=>
  cases ht:t with
  | node d ys=>
   rw [ht,code,code,ctorLaw] at h
   rcases h with ⟨rfl,f,hf,sub⟩ | ⟨j,sub⟩
   ·exact Emb.root f (fun {i j}=>hf i j) fun i=>reflects _ _ (sub i)
   ·have ee:code (.node c xs)=gft c (fun i:Fin xs.length=>code (xs.get i)):=by rw [code]
    rw [← ee] at sub
    exact Emb.child (ys.get_mem j) (reflects _ _ sub)
termination_by t.size
decreasing_by all_goals rw [ht];exact childLt _ _ _
lemma upper {m:ℕ} (f:Fin m→ CTree q) (hf:Admissible f):m ≤ ST1.TREE q:=by
 let g:=fun i=>real (code (f i))
 have h:Indexed TR1.RT.n (fun a b=>Nonempty (TR1.EmbT a b)) 1 g:=by
  constructor
  ·intro i
   change (code (f i)).nodes.length ≤ _
   rw [weight,add_comm]
   exact hf.1 i
  ·intro i j hij e
   exact hf.2 i j hij (reflects _ _ ((NB.exact _ _).mpr e))
 have hh:=(spe q).2 (List.ofFn g) ((indexedIff _ _ _ g).mp h)
 simpa using hh
inductive Rep:Pt q→ CTree q→Prop
 | make (p:Pt q) (xs:List (CTree q))
   {c:Fin q} (lab:p.tree.col1 p.root=c) (e:Fin xs.length ≃ Br p)
   (sub:∀i,Rep (pt1 p (e i)) (xs.get i)):
   Rep p (.node c xs)
abbrev Desc (p:Pt q):={x:V p.tree // Anc p.tree p.root x}
lemma capacity (p:Pt q) (n:ℕ) (e:Fin n ≃ Br p):
  1 + ∑ i:Fin n,Nat.card (Desc (pt1 p (e i))) ≤ Nat.card (Desc p):=by
 classical
 let F:=fun i=>Desc (pt1 p (e i))
 let f:Unit ⊕ (Σ i:Fin n,F i)→Desc p
  | .inl _=>⟨p.root,ST1.refl _⟩
  | .inr ⟨i,x⟩=>⟨x.val,ST1.trans (e i).property.1 x.property⟩
 have neq (i:Fin n) (x:F i):p.root ≠ x.val:=by
  intro eq
  apply (e i).property.2.1
  apply ST1.anti (e i).property.1
  exact (congrArg (fun w:V p.tree=>Anc p.tree (e i).val w) eq).mpr x.property
 have inj:Function.Injective f:=by
  rintro (u|⟨i,x⟩) (v|⟨j,y⟩) h
  ·cases u;cases v;rfl
  ·exact (neq j y (congrArg Subtype.val h)).elim
  ·exact (neq i x (congrArg Subtype.val h.symm)).elim
  ·have eq:(x.val:V p.tree)=y.val:=congrArg Subtype.val h
   have yi:Anc p.tree (e j).val x.val:=by rw [eq];exact y.property
   have ij:i=j:=e.injective (Subtype.ext (uniqBr (e i).property (e j).property x.property yi))
   subst j
   have:x=y:=Subtype.ext eq
   rw [this]
 let:∀i,Fintype (F i):=fun i=>Fintype.ofFinite _
 have le:=Nat.card_le_card_of_injective f inj
 rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Unit),Fintype.card_unit,
   Nat.card_eq_fintype_card (α:=Σ i:Fin n,F i),Fintype.card_sigma] at le
 simpa only [F,Nat.card_eq_fintype_card] using le
lemma decode (p:Pt q):∃t,Rep p t∧t.size ≤ Nat.card (Desc p):=by
 classical
 let:Fintype (Br p):=Fintype.ofFinite _
 let n:=Fintype.card (Br p)
 let e:Fin n ≃ Br p:=(Fintype.equivFin _).symm
 have cap:=capacity p n e
 have kids (i:Fin n):∃t,Rep (pt1 p (e i)) t∧
   t.size ≤ Nat.card (Desc (pt1 p (e i))):=by
  have hi:=Finset.single_le_sum (f:=fun j:Fin n=>Nat.card (Desc (pt1 p (e j))))
   (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have sm:Nat.card (Desc (pt1 p (e i))) < Nat.card (Desc p):=by omega
  exact decode (pt1 p (e i))
 choose t ht hs using kids
 let xs:=List.ofFn t
 let a:Fin xs.length ≃ Fin n:=finCongr (List.length_ofFn)
 have val (i:Fin xs.length):xs.get i=t (a i):=by simp [xs,a,finCongr];rfl
 refine ⟨.node (p.tree.col1 p.root) xs,.make p xs rfl (a.trans e) ?_,?_⟩
 ·intro i;rw [val];exact ht _
 ·rw [nodeSize]
  apply le_trans _ cap
  apply Nat.add_le_add_left
  simp_rw [val]
  rw [Equiv.sum_comp a (fun i=>(t i).size)]
  exact Finset.sum_le_sum fun i _=>hs i
termination_by Nat.card (Desc p)
decreasing_by assumption
lemma preserves {x y:CTree q} (h:Emb x y):
  ∀{p r:Pt q},Rep p x→Rep r y→Below p r:=by
 induction h with
 | child mem _ ih=>
  intro p r hp hr
  cases hr with
  | make _ ys _ e sub=>
   obtain ⟨i,rfl⟩:=List.get_of_mem mem
   exact (matchDive p r).mpr (.inr ⟨e i,ih hp (sub i)⟩)
 | root f inj _ ih=>
  intro p r hp hr
  cases hp with
  | make _ xs hc a lefts=>
   cases hr with
   | make _ ys hd b rights=>
    refine glue (hc.trans hd.symm) (fun i=>b (f (a.symm i))) (fun i j h=>a.symm.injective (inj (b.injective h))) ?_
    intro i
    obtain ⟨j,rfl⟩:=a.surjective i
    rw [Equiv.symm_apply_apply]
    exact ih j (lefts j) (rights _)
noncomputable def topPoint (s:TR1.RT q):Pt q:=
 ⟨s,(rooE s).choose⟩
lemma atTop (s:TR1.RT q) (x:V s):
  Anc s (topPoint s).root x:=(rooE s).choose_spec x
lemma entire {s t:TR1.RT q}
  (h:Below (topPoint s) (topPoint t)):Nonempty (TR1.EmbT s t):=by
 obtain ⟨f⟩:=h
 exact ⟨⟨f.f,fun {x y}=>f.inj (atTop s x) (atTop s y),
  fun x=>f.col1 (atTop s x),fun x y=>f.inf (atTop s x) (atTop s y)⟩⟩
lemma peak (q:ℕ):
  ∃f:Fin (ST1.TREE q)→ CTree q,Admissible f:=by
 obtain ⟨xs,h,len⟩:=(spe q).1
 rw [← len]
 have h1:Indexed TR1.RT.n (fun a b=>Nonempty (TR1.EmbT a b))
   1 xs.get:=by
  apply (indexedIff _ _ _ _).mpr
  rw [List.ofFn_get]
  exact h
 choose f lab sz using fun i=>decode (topPoint (xs.get i))
 refine ⟨f,fun i=>?_,fun i j lt he=>?_⟩
 ·have le:Nat.card (Desc (topPoint (xs.get i))) ≤ (xs.get i).n:=by
   have sub:=Nat.card_le_card_of_injective
    (fun d:Desc (topPoint (xs.get i))=>(d.val:Fin (xs.get i).n)) Subtype.val_injective
   simpa using! sub
  exact (sz i).trans (le.trans (by rw [add_comm];exact h1.1 i))
 ·exact h1.2 i j lt (entire (preserves he (lab i) (lab j)))
theorem tree_eq (q:ℕ):OMA.S_mo_510733.TREE q=ST1.TREE q:=by
 let S:={m:ℕ | ∃f:Fin m→ CTree q,Admissible f}
 have ub:∀m ∈ S,m ≤ ST1.TREE q:=fun _ ⟨f,h⟩=>upper f h
 have top:ST1.TREE q ∈ S:=peak q
 exact le_antisymm (csSup_le (Set.nonempty_of_mem top) ub)
  (le_csSup (show BddAbove S from ⟨_,fun {m} hm=>ub m hm⟩) top)
end Connect510733

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510733.main) := by
  rintro ⟨n,hn,hp⟩
  rw [Connect510733.tree_eq n] at hp
  exact FinitePrimality.treeNotPrime n hn hp
