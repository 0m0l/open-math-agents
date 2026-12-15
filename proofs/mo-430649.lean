import OMAStatements.S_mo_430649
import Mathlib
open Turing StateTransition OMA.S_mo_430649
namespace OMA_Helpers
noncomputable section

section
open Nat.Partrec Denumerable Encodable
def univPartial (n : ℕ) := Code.eval (ofNat Code n) 0

lemma not_computable_univDom : ¬ ComputablePred (fun n => (univPartial n).Dom) := by
  rintro ⟨de,he⟩
  apply ComputablePred.halting_problem 0
  exact ComputablePred.of_eq (p := fun c : Code => (univPartial (encode c)).Dom)
    ⟨fun c => de (encode c), he.comp Computable.encode⟩ (by intro c; simp [univPartial])

def lg (n : ℕ) := Nat.findGreatest (fun i => 2^i ≤ n) n

open Primrec in
lemma lg_comp : Computable lg := by
  have hp : Primrec (fun i : ℕ => 2^i) := by
    refine (nat_iterate (h := fun _ a => a * 2) Primrec.id (const 1)
      (nat_mul.comp snd (const 2))).of_eq ?_
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp only [id_eq] at ih ⊢; rw [Function.iterate_succ_apply', ih, pow_succ]
  exact (nat_findGreatest (p := fun n i => 2^i ≤ n) Primrec.id
    (nat_le.comp (hp.comp snd) fst)).to_comp

lemma lg_pow (n : ℕ) : lg (2^n) = n := by
  apply le_antisymm
  · have h := Nat.findGreatest_spec (P := fun i => 2^i ≤ 2^n)
      (Nat.lt_two_pow_self (n := n)).le (le_refl (2^n))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  · exact Nat.le_findGreatest (Nat.lt_two_pow_self (n := n)).le (le_refl _)

open PartrecToTM2
lemma list_univ : ∃ c : ToPartrec.Code, ∀ n : ℕ,
    (c.eval [2^n]).Dom ↔ (univPartial n).Dom := by
  have hp : Partrec (fun n => univPartial (lg n)) :=
    Code.eval_part.comp ((Computable.ofNat Code).comp lg_comp) (Computable.const 0)
  obtain ⟨c,hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hp)
  refine ⟨c,fun n => ?_⟩
  have h := hc ⟨[2^n],rfl⟩
  change c.eval [2^n] = _ <$> univPartial (lg (2^n)) at h
  rw [h,lg_pow]
  rfl

lemma bits (n : ℕ) : trNat (2^n) = List.replicate n Γ'.bit0 ++ [Γ'.bit1] := by
  suffices ∃ p : PosNum, (↑(2^n : ℕ) : Num) = Num.pos p ∧
      trPosNum p = List.replicate n Γ'.bit0 ++ [Γ'.bit1] by
    obtain ⟨p,h,e⟩ := this
    rw [trNat,h]
    exact e
  induction n with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,h,e⟩ := ih
    refine ⟨p.bit0,?_,by rw [List.replicate_succ,List.cons_append,← e]; rfl⟩
    rw [pow_succ, Nat.cast_mul, h]
    rfl

end
open PartrecToTM2

lemma shrink {Q : Type} [Inhabited Q] (M : TM0.Machine Bool Q)
    {S : Finset Q} (hs : TM0.Supports M S) :
    ∃ (R : Type) (_ : Fintype R) (_ : Inhabited R) (N : TM0.Machine Bool R),
      ∀ l, (TM0.eval N l).Dom ↔ (TM0.eval M l).Dom := by
  classical
  let _ : Inhabited S := ⟨⟨default,hs.1⟩⟩
  let f : PointedMap Bool Bool := ⟨id,rfl⟩
  let g : PointedMap Q S := ⟨fun q => if h : q ∈ S then ⟨q,h⟩ else default, by
    simp [show default ∈ S from hs.1]; rfl⟩
  refine ⟨S,inferInstance,inferInstance,M.map f f g Subtype.val,fun l => ?_⟩
  have hh := TM0.Machine.map_respects M f f g Subtype.val hs (fun _ => rfl)
    (by intro q h; simp [g,show q ∈ S from h])
  exact tr_eval_dom hh (a₁ := TM0.init l) (a₂ := TM0.init l)
    ⟨hs.1,by rw [TM0.map_init]; simp [f]⟩

lemma binary {G L V : Type} [Inhabited G] [Fintype G] [Inhabited L]
    [Inhabited V] [Fintype V] (M : L → TM1.Stmt G L V)
    {S : Finset L} (hs : TM1.Supports M S) :
    ∃ (R : Type) (_ : Fintype R) (_ : Inhabited R) (N : TM0.Machine Bool R)
      (e : G → List Bool), ∀ l, (TM0.eval N (l.flatMap e)).Dom ↔ (TM1.eval M l).Dom := by
  obtain ⟨n,e,d,he,hd⟩ := TM1to1.exists_enc_dec (Γ := G)
  let A := TM1to1.tr e d M
  obtain ⟨R,f,i,N,hN⟩ := shrink (TM1to0.tr A)
    (TM1to0.tr_supports A (TM1to1.tr_supports e d M hs))
  refine ⟨R,f,i,N,fun a => (e a).toList,fun l => ?_⟩
  rw [hN,TM1to0.tr_eval]
  apply tr_eval_dom (TM1to1.tr_respects (enc0 := he) d M hd)
    (a₁ := TM1.init l) (a₂ := TM1.init _)
  simp only [TM1.init,TM1to1.trCfg,Tape.mk₁,Tape.mk₂,TM1to1.trTape_mk']
  rfl

lemma flatRep {α : Type} (e : α → List Bool) (x y z : α) (n : ℕ) :
    ((x::y::List.replicate n z).flatMap e) =
      e x ++ e y ++ (List.replicate n (e z)).flatten := by
  simp [List.flatMap_def,List.map_replicate]

set_option maxHeartbeats 1500000 in
lemma fixed : ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Bool Q)
    (p b : List Bool), ∀ n : ℕ,
    (TM0.eval M (p ++ (List.replicate n b).flatten)).Dom ↔ (univPartial n).Dom := by
  obtain ⟨c,hc⟩ := list_univ
  let _ : Inhabited Λ' := ⟨trNormal c .halt⟩
  let _ : Fintype K' := ⟨{.main,.rev,.aux,.stack},by intro k; cases k <;> simp⟩
  let G := fun _ : K' => Γ'
  let a := K'.main
  have hs := TM2to1.tr_supports tr (tr_supports c .halt)
  obtain ⟨Q,f,i,M,e,h⟩ := binary _ hs
  let u := fun x : Γ' => Function.update (fun _ : K' => (none : Option Γ')) a (some x)
  refine ⟨Q,f,i,M,e (true,u .cons) ++ e (false,u .bit1),e (false,u .bit0),fun n => ?_⟩
  have E : TM2.init (Γ := G) (Λ := Λ') (σ := Option Γ') a (trList [2^n]) = init c [2^n] := by
    unfold TM2.init init
    congr 1
    funext k
    cases k <;> rfl
  have H := h (TM2to1.trInit (Γ := G) a (trList [2^n]))
  have H' := H.trans (TM2to1.tr_eval_dom tr a (trList [2^n]))
  have hh : (TM2.eval tr a (trList [2^n])).Dom ↔ (univPartial n).Dom := by
    unfold TM2.eval
    change (eval (TM2.step tr) (TM2.init (Γ := G) (Λ := Λ') (σ := Option Γ') a (trList [2^n]))).Dom ↔ _
    rw [E,PartrecToTM2.tr_eval]
    exact hc n
  rw [← hh,← H']
  have H0 : TM2to1.trInit (Γ := G) a (trList [2^n]) =
      (true,u .cons) :: (false,u .bit1) :: List.replicate n (false,u .bit0) := by
    unfold TM2to1.trInit
    simp only [trList,bits,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.reverse_replicate,List.cons_append,List.nil_append]
    change (true,u .cons) :: (false,u .bit1) ::
      (List.replicate n Γ'.bit0).map (fun x => (false,u x)) = _
    rw [List.map_replicate]
  rw [H0]
  exact iff_of_eq (congrArg (fun w => (TM0.eval M w).Dom) (flatRep e _ _ _ n).symm)

variable {Q : Type} [Inhabited Q]
abbrev Rep (Q : Type) := Option Q × Bool × List Bool × List Bool

def action (M : TM0.Machine Bool Q) (p : Option Q × Bool) : Option Q × Bool × Bool × Bool :=
  match p.1.bind (fun q => M q p.2) with
  | none => (none,false,false,false)
  | some (r,.move .left) => (some r,true,false,false)
  | some (r,.move .right) => (some r,false,true,false)
  | some (r,.write b) => (some r,false,false,b)

def tick (M : TM0.Machine Bool Q) (x : Rep Q) : Rep Q :=
  let a := action M (x.1,x.2.1)
  let l := x.2.2.1
  let r := x.2.2.2
  (a.1,cond a.2.1 (l.headI,l.tail,x.2.1::r)
    (cond a.2.2.1 (r.headI,x.2.1::l,r.tail) (a.2.2.2,l,r)))

open Primrec in
lemma tick_prim [Fintype Q] [Primcodable Q] (M : TM0.Machine Bool Q) :
    Primrec (tick M) := by
  have a : Primrec (fun x : Rep Q => action M (x.1,x.2.1)) :=
    (dom_finite _).comp (fst.pair (fst.comp snd))
  have l : Primrec (fun x : Rep Q => x.2.2.1) := fst.comp (snd.comp snd)
  have r : Primrec (fun x : Rep Q => x.2.2.2) := snd.comp (snd.comp snd)
  exact (fst.comp a).pair (Primrec.cond (fst.comp (snd.comp a))
    ((list_headI.comp l).pair ((list_tail.comp l).pair (list_cons.comp (fst.comp snd) r)))
    (Primrec.cond (fst.comp (snd.comp (snd.comp a)))
      ((list_headI.comp r).pair ((list_cons.comp (fst.comp snd) l).pair (list_tail.comp r)))
      ((snd.comp (snd.comp (snd.comp a))).pair (l.pair r))))

def decodeRep (x : Rep Q) : Option (TM0.Cfg Bool Q) :=
  x.1.map fun q => ⟨q,⟨x.2.1,ListBlank.mk x.2.2.1,ListBlank.mk x.2.2.2⟩⟩

omit [Inhabited Q] in
lemma decode_none (x : Rep Q) : decodeRep x = none ↔ x.1 = none := by simp [decodeRep]

lemma decode_tick (M : TM0.Machine Bool Q) (x : Rep Q) :
    decodeRep (tick M x) = (decodeRep x).bind (TM0.step M) := by
  rcases x with ⟨_|q,b,l,r⟩
  · rfl
  cases h : M q b with
  | none => simp [decodeRep,tick,action,TM0.step,h]
  | some z =>
    rcases z with ⟨v,(_|_)|w⟩ <;>
      simp [decodeRep,tick,action,TM0.step,h,Tape.move,Tape.write,ListBlank.head_mk,
        ListBlank.tail_mk,ListBlank.cons_mk]

def beginRun (Q : Type) [Inhabited Q] (w : List Bool) : Rep Q :=
  (some default,w.headI,[],w.tail)

lemma decode_start (w : List Bool) :
    decodeRep (beginRun Q w) = some (TM0.init w) := by
  simp [decodeRep,beginRun,TM0.init,Tape.mk₁,Tape.mk₂,Tape.mk',
    ListBlank.head_mk,ListBlank.tail_mk]

lemma sim_dom (M : TM0.Machine Bool Q) (w : List Bool) :
    (TM0.eval M w).Dom ↔ ∃ n, ((tick M)^[n] (beginRun Q w)).1 = none := by
  constructor
  · intro h
    change (eval (TM0.step M) (TM0.init w)).Dom at h
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp h
    obtain ⟨hr,he⟩ := mem_eval.mp hz
    have aux : ∃ n, decodeRep ((tick M)^[n] (beginRun Q w)) = some z := by
      clear he hz
      induction hr with
      | refl => exact ⟨0,decode_start w⟩
      | tail _ hs ih =>
        obtain ⟨n,hn⟩ := ih
        refine ⟨n+1,?_⟩
        rw [Function.iterate_succ_apply',decode_tick,hn]
        exact hs
    obtain ⟨n,hn⟩ := aux
    refine ⟨n+1,(decode_none _).mp ?_⟩
    rw [Function.iterate_succ_apply',decode_tick,hn]
    exact he
  · rintro ⟨t,ht⟩
    change (eval (TM0.step M) (TM0.init w)).Dom
    apply Part.dom_iff_mem.mpr
    have aux (k : ℕ) : (∃ d, Reaches (TM0.step M) (TM0.init w) d ∧
        decodeRep ((tick M)^[k] (beginRun Q w)) = some d) ∨
        ∃ d, d ∈ eval (TM0.step M) (TM0.init w) := by
      induction k with
      | zero => exact .inl ⟨_,Relation.ReflTransGen.refl,decode_start w⟩
      | succ k ih =>
        rcases ih with ⟨d,hd,he⟩|h
        · cases hs : TM0.step M d with
          | none => exact .inr ⟨_,mem_eval.mpr ⟨hd,hs⟩⟩
          | some z =>
            refine .inl ⟨z,Relation.ReflTransGen.tail hd (Option.mem_def.mpr hs),?_⟩
            rw [Function.iterate_succ_apply',decode_tick,he]
            exact hs
        · exact .inr h
    rcases aux t with ⟨d,_,he⟩|h
    · rw [(decode_none _).mpr ht] at he
      contradiction
    · exact h

open Primrec in
lemma no_time [Fintype Q] (M : TM0.Machine Bool Q) (p b : List Bool)
    (hu : ∀ n : ℕ, (TM0.eval M (p ++ (List.replicate n b).flatten)).Dom ↔ (univPartial n).Dom)
    (f : ℕ → ℕ) (hf : Computable f)
    (hb : ∀ n, (univPartial n).Dom →
      ((tick M)^[f n] (beginRun Q (p ++ (List.replicate n b).flatten))).1 = none) : False := by
  classical
  let _ : Primcodable Q := Primcodable.ofEquiv _ (Fintype.equivFin Q)
  have hr : Primrec (fun n : ℕ => List.replicate n b) := by
    refine (nat_iterate (h := fun _ l => b :: l) Primrec.id (const [])
      (list_cons.comp (const b) snd)).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [id_eq] at ih ⊢; rw [Function.iterate_succ_apply', ih, List.replicate_succ]
  have hw := list_append.comp (const p) (list_flatten.comp hr)
  have hi : Primrec (fun n => beginRun Q (p ++ (List.replicate n b).flatten)) :=
    (const _).pair ((list_headI.comp hw).pair ((const _).pair (list_tail.comp hw)))
  have ht : Primrec (fun a : ℕ × Rep Q => (tick M)^[a.1] a.2) :=
    nat_iterate (h := fun _ => tick M) fst snd ((tick_prim M).comp snd)
  have hc := (fst.comp ht).to_comp.comp (hf.pair hi.to_comp)
  apply not_computable_univDom
  refine ComputablePred.of_eq (p := fun n =>
    ((tick M)^[f n] (beginRun Q (p ++ (List.replicate n b).flatten))).1 = none) ?_ ?_
  · exact ⟨inferInstance,(dom_finite (fun q : Option Q => decide (q = none))).to_comp.comp hc⟩
  · intro n
    exact ⟨fun h => (hu n).mp ((sim_dom M _).mpr ⟨_,h⟩),hb n⟩

variable {m : ℕ}

def core (M : TM0.Machine Bool Q) (e : Q → Bool → Fin m)
    (q : Q) (r a : Bool) : Instruction m :=
  if r then ⟨a,.left,some (e q false)⟩ else
  match M q a with
  | none => ⟨false,.right,none⟩
  | some (q',.move d) => ⟨a,d,some (e q' false)⟩
  | some (q',.write b) => ⟨b,.right,some (e q' true)⟩

def pack (e : Q → Bool → Fin m) (q : Q) (t : Tape Bool) : Config m :=
  (some (e q false),t)

lemma advance (M : TM0.Machine Bool Q) (e : Q → Bool → Fin m)
    (A : Machine m) (ha : ∀ q r a, A (e q r,a) = core M e q r a)
    (q : Q) (t : Tape Bool) :
    ∃ k : ℕ, 0 < k ∧
      match TM0.step M ⟨q,t⟩ with
      | none => ((step A)^[k] (pack e q t)).1 = none
      | some z => (step A)^[k] (pack e q t) = pack e z.q z.Tape := by
  cases h : M q t.head with
  | none => exact ⟨1,by decide,by simp [TM0.step,h,pack,step,ha,core]⟩
  | some z =>
    rcases z with ⟨u,d|b⟩
    · exact ⟨1,by decide,by simp [TM0.step,h,pack,step,ha,core]⟩
    · refine ⟨2,by decide,?_⟩
      simp [TM0.step,h,pack,Function.iterate_succ_apply,step,ha,core,Tape.write]
      exact Tape.move_right_left (t.write b)

def blank : Tape Bool := ⟨false,ListBlank.mk [],ListBlank.mk []⟩

def Loaded (M : TM0.Machine Bool Q) (w : List Bool) (A : Machine m) (s : Fin m) :=
  ∃ e : Q → Bool → Fin m, (∀ q r a, A (e q r,a) = core M e q r a) ∧
    ∃ i : ℕ, (step A)^[i] (some s,blank) = pack e default (Tape.mk₁ w)

lemma stopped (A : Machine m) (c : Config m) {i j : ℕ} (h : i ≤ j)
    (hh : ((step A)^[i] c).1 = none) : ((step A)^[j] c).1 = none := by
  induction j,h using Nat.le_induction with
  | base => exact hh
  | succ k _ ih =>
    rw [Function.iterate_succ_apply']
    cases he : (step A)^[k] c with
    | mk q t =>
      rw [he] at ih
      change q = none at ih
      subst q
      rfl

lemma time_transfer (M : TM0.Machine Bool Q) (w : List Bool) (A : Machine m) (s : Fin m)
    (hl : Loaded M w A s) (h : (TM0.eval M w).Dom)
    (b : ℕ) (hb : ∀ t, haltsAfter A s t → t ≤ b) :
    ((tick M)^[b] (beginRun Q w)).1 = none := by
  classical
  obtain ⟨e,he,i,hi⟩ := hl
  let c : Config m := (some s,blank)
  let x (n : ℕ) := (tick M)^[n] (beginRun Q w)
  have aux : ∀ n, ∃ j ≥ n,
      match decodeRep (x n) with
      | none => ((step A)^[j] c).1 = none
      | some z => (step A)^[j] c = pack e z.q z.Tape := by
    intro n
    induction n with
    | zero =>
      refine ⟨i,Nat.zero_le _,?_⟩
      simp only [x, Function.iterate_zero_apply, decode_start]
      exact hi
    | succ n ih =>
      obtain ⟨j,hj,hj'⟩ := ih
      rw [show x (n+1) = tick M (x n) from Function.iterate_succ_apply' _ _ _,decode_tick]
      cases hv : decodeRep (x n) with
      | none =>
        rw [hv] at hj'
        exact ⟨j+1,by omega,stopped A c (Nat.le_succ j) hj'⟩
      | some z =>
        obtain ⟨q,v⟩ := z
        rw [hv] at hj'
        change (step A)^[j] c = pack e q v at hj'
        obtain ⟨k,hk,hk'⟩ := advance M e A he q v
        refine ⟨k+j,by omega,?_⟩
        rw [Function.iterate_add_apply,hj']
        exact hk'
  obtain ⟨t,ht⟩ := (sim_dom M w).mp h
  obtain ⟨j,_,hj⟩ := aux t
  rw [(decode_none _).mpr ht] at hj
  have stop : ∃ a : ℕ, ((step A)^[a] c).1 = none := ⟨j,hj⟩
  have hstop := hb (Nat.find stop) ⟨Nat.find_spec stop,fun _ h' => Nat.find_min stop h'⟩
  obtain ⟨r,hr,hr'⟩ := aux b
  apply (decode_none (x b)).mp
  cases hz : decodeRep (x b) with
  | none => rfl
  | some z =>
    rw [hz] at hr'
    have hf := stopped A c (hstop.trans hr) (Nat.find_spec stop)
    rw [hr'] at hf
    contradiction

def back (l r : List Bool) : Tape Bool := ⟨l.headI,ListBlank.mk l.tail,ListBlank.mk r⟩
def zeros (n : ℕ) := List.replicate n false

lemma zcons (n : ℕ) : zeros (n+1) = false :: zeros n := List.replicate_succ
lemma zadd (n k : ℕ) : zeros (n+k) = zeros n ++ zeros k := List.replicate_add ..

lemma bleft (a b : Bool) (l r : List Bool) :
    Tape.move .left ((back (a::l) r).write b) = back l (b::r) := by
  simp [Tape.move,Tape.write,back,ListBlank.head_mk,ListBlank.tail_mk,ListBlank.cons_mk]

lemma zblank : ListBlank.mk [false] = ListBlank.mk ([] : List Bool) := by
  apply ListBlank.ext
  intro i
  cases i <;> rfl

lemma bright (a : Bool) (r : List Bool) :
    Tape.move .right ((back [a] r).write false) = Tape.mk₁ r := by
  simp [Tape.move,Tape.write,back,Tape.mk₁,Tape.mk₂,Tape.mk',
    ListBlank.head_mk,ListBlank.tail_mk,ListBlank.cons_mk,zblank]

def put (w : List Bool) (f : ℕ → Fin m) (endq : Fin m) : ℕ → Instruction m
  | 0 => ⟨false,.right,some endq⟩
  | i+1 => ⟨w[i]?.getD false,.left,some (f i)⟩

def Go (A : Machine m) (c d : Config m) := ∃ i : ℕ, (step A)^[i] c = d
lemma Go.trans {A : Machine m} {c d e : Config m} (h : Go A c d) (k : Go A d e) :
    Go A c e := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨j+i,Function.iterate_add_apply ..⟩

lemma Go.one {A : Machine m} {c d : Config m} (h : step A c = d) : Go A c d := ⟨1,h⟩

lemma goPut (A : Machine m) (w : List Bool) (f : ℕ → Fin m) (endq : Fin m)
    (h : ∀ i < w.length, A (f (i+1),false) = put w f endq (i+1))
    (i : ℕ) (hi : i ≤ w.length) (l r : List Bool) :
    Go A (some (f i),back (zeros i ++ l) r) (some (f 0),back l (w.take i ++ r)) := by
  induction i generalizing r with
  | zero => simp [zeros]; exact ⟨0,rfl⟩
  | succ i ih =>
    rw [zcons,List.cons_append,List.take_succ_eq_append_getElem hi, List.append_assoc,
      List.singleton_append]
    apply Go.trans _ (ih (by omega) _)
    apply Go.one
    rw [step,show (back (false :: (zeros i ++ l)) r).head = false from rfl,h i hi,put]
    simp only [List.getElem?_eq_getElem hi,Option.getD_some]
    exact Prod.ext rfl (bleft ..)

def scan (i : ℕ) : Tape Bool := ⟨false,ListBlank.mk (zeros i ++ [true]),ListBlank.mk []⟩

def walk (f : ℕ → Fin m) (q : Fin m) : ℕ → Instruction m
  | 0 => ⟨false,.left,some q⟩
  | i+1 => ⟨false,.right,some (f i)⟩

lemma goWalk (A : Machine m) (f : ℕ → Fin m) (q : Fin m) (d : ℕ)
    (h : ∀ i ≤ d, A (f i,false) = walk f q i)
    (i j : ℕ) (hi : i+j = d) :
    Go A (some (f i),scan j) (some q,back (zeros d ++ [true]) []) := by
  induction i generalizing j with
  | zero =>
    simp only [zero_add] at hi
    subst j
    apply Go.one
    simp [step,scan,h,walk,Tape.move,back,ListBlank.head_mk,ListBlank.tail_mk,
      ListBlank.cons_mk,zblank]
  | succ i ih =>
    apply Go.trans _ (ih (j+1) (by omega))
    apply Go.one
    simp [step,scan,h (i+1) (by omega),walk,Tape.move,zcons,ListBlank.head_mk,
      ListBlank.tail_mk,ListBlank.cons_mk]

lemma goBlocks (A : Machine m) (b : List Bool) (f : ℕ → Fin m) (q : Fin m)
    (h : ∀ i < b.length, A (f (i+1),false) = put b f q (i+1))
    (hf : f b.length = f 0) (n : ℕ) (r : List Bool) :
    Go A (some (f 0),back (zeros (n*b.length) ++ [true]) r)
      (some (f 0),back [true] ((List.replicate n b).flatten ++ r)) := by
  induction n generalizing r with
  | zero => simp [zeros]; exact ⟨0,rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul,add_comm,zadd,List.append_assoc,List.replicate_succ',
        List.flatten_append,List.flatten_singleton,List.append_assoc]
    have H := goPut A b f q h b.length le_rfl (zeros (n*b.length) ++ [true]) r
    rw [hf,List.take_length] at H
    exact H.trans (ih _)

lemma zm (n : ℕ) : ListBlank.mk (zeros n) = ListBlank.mk [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zcons,← ListBlank.cons_mk,ih,ListBlank.cons_mk]
    exact zblank

lemma goPrefix (A : Machine m) (p : List Bool) (f : ℕ → Fin m) (q s : Fin m)
    (h : ∀ i ≤ p.length, A (f i,false) = put p f q i)
    (hs : A (s,true) = put p f q p.length) (r : List Bool) :
    Go A (some s,back [true] r) (some q,Tape.mk₁ (p ++ r)) := by
  have H := goPut A p f q (fun i hi => h _ hi) p.length le_rfl [false] r
  rw [List.take_length,show zeros p.length ++ [false] = zeros (p.length+1) from
    (List.replicate_succ' ..).symm,zcons] at H
  have J : step A (some s,back [true] r) =
      step A (some (f p.length),back (false::zeros p.length) r) := by
    simp [step,back,h,hs,zm]
  obtain ⟨i,hi⟩ := H
  refine ⟨i+1,?_⟩
  rw [Function.iterate_succ_apply,J,← Function.iterate_succ_apply,Function.iterate_succ_apply',hi]
  rw [step,show (back [false] (p ++ r)).head = false from rfl,h _ (Nat.zero_le _),put]
  exact Prod.ext rfl (bright ..)

abbrev Base (Q : Type) (p b : List Bool) :=
  (Q × Bool) ⊕ Fin (p.length+1) ⊕ Fin (b.length+1) ⊕ Unit

def idx (k i : ℕ) : Fin (k+1) := ⟨min i k,by omega⟩

def sizeM (Q : Type) [Fintype Q] (p b : List Bool) (n : ℕ) :=
  Fintype.card (Base Q p b ⊕ Fin (n*b.length+1))

open Sum in
set_option maxHeartbeats 1500000 in
lemma loader [Fintype Q] (M : TM0.Machine Bool Q) (p b : List Bool) (n : ℕ) :
    ∃ (A : Machine (sizeM Q p b n)) (s : Fin (sizeM Q p b n)),
      writeOnes A ≤ Fintype.card (Base Q p b × Bool) ∧
        Loaded M (p ++ (List.replicate n b).flatten) A s := by
  classical
  let d := n*b.length
  let E := Fintype.equivFin (Base Q p b ⊕ Fin (d+1))
  let e (q : Q) (a : Bool) := E (inl (inl (q,a)))
  let P (i : ℕ) := E (inl (inr (inl (idx p.length i))))
  let B (i : ℕ) := E (inl (inr (inr (inl (idx b.length (if i=0 then b.length else i))))))
  let W (i : ℕ) := E (inr (idx d i))
  let s := E (inl (inr (inr (inr ()))))
  let q := e default false
  let A : Machine (sizeM Q p b n) := fun x =>
    match E.symm x.1 with
    | inl (inl (u,r)) => core M e u r x.2
    | inl (inr (inl i)) => put p P q i
    | inl (inr (inr (inl i))) => if x.2 then put p P q p.length else put b B q i
    | inl (inr (inr (inr _))) => ⟨true,.right,some (W d)⟩
    | inr i => walk W (B 0) i
  refine ⟨A,s,?_,e,?_,?_⟩
  · let U := (Finset.univ : Finset (Base Q p b × Bool)).image
      (fun z => (E (inl z.1),z.2))
    have hU : writeOnes A ≤ U.card := by
      apply Finset.card_le_card
      rintro ⟨x,a⟩ hx
      have ha := (Finset.mem_filter.mp hx).2
      cases h : E.symm x with
      | inl y => exact Finset.mem_image.mpr ⟨(y,a),Finset.mem_univ _,Prod.ext
          ((congrArg E h.symm).trans (E.apply_symm_apply x)) rfl⟩
      | inr i =>
        simp only [A,h] at ha
        cases hi : i.val <;> simp [hi,walk] at ha
    exact hU.trans (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
  · intro u r a
    simp [A,e]
  · have hW : ∀ i ≤ d, A (W i,false) = walk W (B 0) i := by
      intro i hi
      simp [A,W,idx,min_eq_left hi]; rfl
    have hB : ∀ i < b.length, A (B (i+1),false) = put b B q (i+1) := by
      intro i hi
      simp [A,B,idx,min_eq_left (show i+1 ≤ b.length from hi)]; rfl
    have hb : B b.length = B 0 := by simp [B]
    have hP : ∀ i ≤ p.length, A (P i,false) = put p P q i := by
      intro i hi
      simp [A,P,idx,min_eq_left hi]; rfl
    have hs : A (B 0,true) = put p P q p.length := by simp [A,B]; rfl
    have H := goBlocks A b B q hB hb n []
    rw [List.append_nil] at H
    have Hs : Go A (some s,blank) (some (W d),scan 0) := by
      apply Go.one
      simp [step,blank,A,s,scan,Tape.move,zeros,ListBlank.head_mk,ListBlank.tail_mk,
        ListBlank.cons_mk]
    exact ((Hs.trans (goWalk A W (B 0) d hW d 0 rfl)).trans H).trans
      (goPrefix A p P q (B 0) hP hs _)

open Primrec in
lemma upper_cut : ∃ k, ¬ hasComputableBound k := by
  obtain ⟨Q,f,i,M,p,b,hu⟩ := fixed
  refine ⟨Fintype.card (Base Q p b × Bool),?_⟩
  rintro ⟨F,hF,hb⟩
  have hg : Computable (sizeM Q p b) := by
    refine ((nat_add.comp (const (Fintype.card (Base Q p b))) (nat_add.comp
      (nat_mul.comp Primrec.id (const b.length)) (const 1))).to_comp).of_eq ?_
    intro n
    simp [sizeM]
  apply no_time M p b hu (F ∘ sizeM Q p b) (hF.comp hg)
  intro n hn
  obtain ⟨A,s,ha,hs⟩ := loader M p b n
  exact time_transfer M _ A s hs ((hu n).mpr hn) _ (hb _ A ha s)

def sign (u : Dir) (j : ℤ) := match u with
  | .left => -j
  | .right => j

def off (v : Dir) : ℤ := match v with | .left => -1 | .right => 1
def inc (u v : Dir) : ℤ := sign u (match v with | .left => -1 | .right => 1)
def Clean (u : Dir) (d : ℕ) (t : Tape Bool) :=
  ∀ j : ℤ, 0 < sign u j + d → t.nth j = false
def Mark (u : Dir) (d : ℕ) (t : Tape Bool) :=
  ∀ j : ℤ, t.nth j = true ↔ sign u j + d = 0

lemma clip (u v : Dir) (d : ℕ) (hd : 0 < d) :
    ∃ k : ℕ, (k : ℤ) = d + inc u v ∧ k ≤ d+1 := by
  refine ⟨(d + inc u v).toNat,?_⟩
  cases u <;> cases v <;> simp [inc,sign] <;> omega

lemma shift (t : Tape Bool) (a : Bool) (v : Dir) (j : ℤ) :
    (Tape.move v (t.write a)).nth j =
      let i := j + off v
      if i = 0 then a else t.nth i := by
  cases v <;> simp [off,Tape.move_left_nth,Tape.move_right_nth,Tape.write_nth,sub_eq_add_neg] <;> rfl

lemma clean_step {u : Dir} {d : ℕ} {t : Tape Bool} (h : Clean u d t) (v : Dir)
    {k : ℕ} (hk : (k : ℤ) = d + inc u v) :
    Clean u k (Tape.move v (t.write false)) := by
  intro j hj
  rw [shift]
  dsimp only
  split
  · rfl
  · apply h
    cases u <;> cases v <;> simp [inc,sign,off] at * <;> omega

lemma mark_step {u : Dir} {d : ℕ} {t : Tape Bool} (h : Mark u d t) (hd : 0 < d)
    (v : Dir) {k : ℕ} (hk : (k : ℤ) = d + inc u v) :
    Mark u k (Tape.move v (t.write false)) := by
  intro j
  rw [shift]
  dsimp only
  split
  · cases u <;> cases v <;> simp [inc,sign,off] at * <;> omega
  · rw [h]
    cases u <;> cases v <;> simp [inc,sign,off] at * <;> omega

lemma new_mark (v : Dir) : Mark v 1 (Tape.move v (blank.write true)) := by
  have hb (j : ℤ) : blank.nth j = false := by
    cases j with
    | ofNat i => cases i <;> rfl
    | negSucc i => rfl
  intro j
  rw [shift]
  cases v <;> simp [hb,sign,off]
  omega

lemma rewrite_mark {u : Dir} {d : ℕ} {t : Tape Bool} (h : Clean u d t) (hd : 0 < d) :
    Clean u 1 (Tape.move u (t.write true)) := by
  intro j hj
  rw [shift]
  dsimp only
  split
  · cases u <;> simp [sign,off] at * <;> omega
  · apply h
    cases u <;> simp [sign,off] at * <;> omega

lemma tape_ext {t s : Tape Bool} (h : ∀ j : ℤ, t.nth j = s.nth j) : t = s := by
  cases t with
  | mk a l r =>
    cases s with
    | mk b p q =>
      congr 1
      · exact h 0
      · exact ListBlank.ext fun i => h (.negSucc i)
      · exact ListBlank.ext fun i => h (.ofNat (i+1))

lemma erase {u : Dir} {t : Tape Bool} (h : Mark u 0 t) (v : Dir) :
    Tape.move v (t.write false) = blank := by
  have hb (j : ℤ) : blank.nth j = false := by
    cases j with
    | ofNat i => cases i <;> rfl
    | negSucc i => rfl
  apply tape_ext
  intro j
  rw [shift,hb]
  dsimp only
  split
  · rfl
  · apply Bool.eq_false_iff.mpr
    rw [ne_eq,h]
    cases u <;> simp [sign,off] at * <;> omega

def Times (A : Machine m) (u : Dir) (d : ℕ) (q : Option (Fin m)) : Set ℕ :=
  {k | ∃ t, Clean u d t ∧ ((step A)^[k] (q,t)).1 = none}

def rank (A : Machine m) (u : Dir) (d : ℕ) (q : Option (Fin m)) :=
  sInf (Times A u d q)

lemma rank_mono {A : Machine m} {u : Dir} {d i : ℕ} {q : Option (Fin m)}
    (h : (Times A u d q).Nonempty) (hi : i ≤ d) :
    rank A u i q ≤ rank A u d q := by
  apply Nat.sInf_le
  obtain ⟨t,ht,he⟩ := Nat.sInf_mem h
  exact ⟨t,fun j hj => ht j (by omega),he⟩

lemma Clean.head {u : Dir} {d : ℕ} {t : Tape Bool} (h : Clean u d t) (hd : 0 < d) :
    t.head = false := h 0 (by cases u <;> simp [sign,hd])

lemma Mark.clean {u : Dir} {d : ℕ} {t : Tape Bool} (h : Mark u d t) :
    Clean u d t := by
  intro j hj
  exact Bool.eq_false_iff.mpr (fun he => (ne_of_gt hj) ((h j).mp he))

lemma rank_lt {A : Machine m} {u : Dir} {d : ℕ} {q : Fin m}
    (h : (Times A u d (some q)).Nonempty) (hd : 0 < d)
    (k : ℕ) (hc : ∀ t, Clean u d t →
      Clean u k (Tape.move (A (q,false)).move (t.write (A (q,false)).write))) :
    rank A u k (A (q,false)).next < rank A u d (some q) := by
  obtain ⟨t,ht,he⟩ : rank A u d (some q) ∈ Times A u d (some q) := Nat.sInf_mem h
  cases hh : rank A u d (some q) with
  | zero => rw [hh] at he; contradiction
  | succ n =>
    rw [hh,Function.iterate_succ_apply,step,ht.head hd] at he
    exact Nat.lt_succ_of_le (Nat.sInf_le (show n ∈ Times A u k (A (q,false)).next from
      ⟨_,hc t ht,he⟩))

def History (A : Machine m) (u : Dir) (d : ℕ) (q : Option (Fin m)) :=
  ∀ i < d, ∃ S : Finset (Option (Fin m)), S.card = i ∧
    ∀ x ∈ S, ∃ j ≤ i, rank A u d q < rank A u j x

lemma History.bound {A : Machine m} {u : Dir} {d : ℕ} {q : Option (Fin m)}
    (h : History A u d q) : d ≤ m+2 := by
  by_cases hd : d = 0
  · omega
  obtain ⟨S,hs,_⟩ := h (d-1) (by omega)
  have he := Finset.card_le_univ S
  simp only [Fintype.card_option,Fintype.card_fin] at he
  omega

lemma History.push {A : Machine m} {u : Dir} {d k : ℕ} {q r : Option (Fin m)}
    (h : History A u d q) (ht : (Times A u d q).Nonempty)
    (hk : k ≤ d+1) (hd : 0 < d) (hr : rank A u k r < rank A u d q) :
    History A u k r := by
  intro i hi
  by_cases hid : i < d
  · obtain ⟨S,hs,hS⟩ := h i hid
    refine ⟨S,hs,fun x hx => ?_⟩
    obtain ⟨j,hj,hj'⟩ := hS x hx
    exact ⟨j,hj,hr.trans hj'⟩
  have E : i = d := by omega
  subst i
  obtain ⟨S,hs,hS⟩ := h (d-1) (by omega)
  have hq : q ∉ S := by
    intro he
    obtain ⟨j,hj,hj'⟩ := hS q he
    exact (rank_mono ht (show j ≤ d by omega)).not_gt hj'
  refine ⟨insert q S,by rw [Finset.card_insert_of_notMem hq,hs]; omega,?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ⟨d,le_rfl,hr⟩
  obtain ⟨j,hj,hj'⟩ := hS x hx
  exact ⟨j,by omega,hr.trans hj'⟩

def Good (A : Machine m) (q : Option (Fin m)) (t : Tape Bool) :=
  t = blank ∨ ∃ (p : Fin m) (d : ℕ), (A (p,false)).write = true ∧
    let u := (A (p,false)).move
    Mark u d t ∧ History A u d q ∧ rank A u d q ≤ rank A u 1 (A (p,false)).next

lemma blank_move (d : Dir) : Tape.move d blank = blank := by
  cases d <;> simp [blank,Tape.move,ListBlank.head_mk,ListBlank.tail_mk,
    ListBlank.cons_mk] <;> apply ListBlank.ext <;> intro i <;> cases i <;> rfl

lemma good_step {A : Machine m} (hw : writeOnes A ≤ 1) (q : Fin m) (t : Tape Bool)
    (hg : Good A (some q) t) (ht : ∃ k : ℕ, ((step A)^[k] (some q,t)).1 = none) :
    Good A (step A (some q,t)).1 (step A (some q,t)).2 := by
  have uniq (p r : Fin m × Bool) (hp : (A p).write = true) (hr : (A r).write = true) :
      p = r := Finset.card_le_one.mp hw p (by simp [hp]) r (by simp [hr])
  rw [step]
  change Good A (A (q,t.head)).next (Tape.move (A (q,t.head)).move
    (t.write (A (q,t.head)).write))
  rcases hg with rfl|⟨p,d,hp,hm,hh,hr⟩
  · change Good A (A (q,false)).next (Tape.move (A (q,false)).move
      (blank.write (A (q,false)).write))
    cases hq : (A (q,false)).write with
    | false => exact Or.inl (blank_move _)
    | true =>
      refine Or.inr ⟨q,1,hq,new_mark _,?_,le_rfl⟩
      intro i hi
      exact ⟨∅,by simp; omega,by simp⟩
  · by_cases hd : d = 0
    · subst d
      have hh' : t.head = true := (hm 0).mpr (by cases hu : (A (p,false)).move <;> simp [sign])
      have hw' : (A (q,true)).write = false := Bool.eq_false_iff.mpr fun h =>
        by have := uniq _ _ hp h; simp at this
      rw [hh',hw']
      exact Or.inl (erase hm _)
    have hd' : 0 < d := by omega
    rw [hm.clean.head hd']
    obtain ⟨a,ha⟩ := ht
    have hv : (Times A (A (p,false)).move d (some q)).Nonempty :=
      ⟨a,t,hm.clean,ha⟩
    cases hw' : (A (q,false)).write with
    | true =>
      obtain rfl : p = q := congrArg Prod.fst (uniq _ _ hp hw')
      have hl := rank_lt hv hd' 1 (by
        intro s hs
        rw [hw']
        exact rewrite_mark hs hd')
      exact (hr.not_gt hl).elim
    | false =>
      obtain ⟨k,hk,hk'⟩ := clip (A (p,false)).move (A (q,false)).move d hd'
      have hl := rank_lt hv hd' k (by
        intro s hs
        rw [hw']
        exact clean_step hs _ hk)
      exact Or.inr ⟨p,k,hp,mark_step hm hd' _ hk,hh.push hv hk' hd' hl,hl.le.trans hr⟩

abbrev Key (m : ℕ) := Option (Fin m × Fin (m+3))

def Describes (A : Machine m) (t : Tape Bool) : Key m → Prop
  | none => t = blank
  | some (p,d) => Mark (A (p,false)).move d.val t

lemma same_tape {A : Machine m} {t v : Tape Bool} {a : Key m}
    (ht : Describes A t a) (hv : Describes A v a) : t = v := by
  cases a with
  | none => exact Eq.trans ht (Eq.symm hv)
  | some z =>
    rcases z with ⟨p,d⟩
    simp only [Describes] at ht hv
    apply tape_ext
    intro j
    exact Bool.eq_iff_iff.mpr ((ht j).trans (hv j).symm)

lemma one_bound : hasComputableBound 1 := by
  refine ⟨fun n => (n+1)*(n*(n+3)+1),?_,?_⟩
  · open Primrec in
      exact (nat_mul.comp (nat_add.comp Primrec.id (const 1))
        (nat_add.comp (nat_mul.comp Primrec.id (nat_add.comp Primrec.id (const 3)))
          (const 1))).to_comp
  intro n A hw s t h
  let c (i : ℕ) := (step A)^[i] (some s,blank)
  have last : (c t).1 = none := h.1
  have good (i : ℕ) (hi : i ≤ t) : Good A (c i).1 (c i).2 := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      have hg := ih (by omega)
      have hh : ((step A)^[t-i] (c i)).1 = none := by
        unfold c
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ t)]
        exact last
      have ne : (c i).1 ≠ none := h.2 i hi
      rw [show c (i+1) = step A (c i) from Function.iterate_succ_apply' ..]
      cases he : c i with
      | mk q v =>
        rw [he] at hg hh ne
        cases q with
        | none => exact (ne rfl).elim
        | some q => exact good_step hw q v hg ⟨_,hh⟩
  have enc (i : Fin t) : ∃ a : Key n, Describes A (c i).2 a := by
    rcases good i i.isLt.le with h0|⟨p,d,_,hm,hh,_⟩
    · exact ⟨none,h0⟩
    · exact ⟨some (p,⟨d,Nat.lt_succ_of_le hh.bound⟩),hm⟩
  choose a ha using enc
  let f (i : Fin t) := ((c i).1,a i)
  have diff (i j : ℕ) (hij : i < j) (hj : j ≤ t) (he : c i = c j) : False := by
    apply h.2 (t-j+i) (by omega)
    change (c (t-j+i)).1 = none
    unfold c at *
    rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,Nat.sub_add_cancel hj]
    exact last
  have inj : Function.Injective f := by
    intro i j he
    change ((c i).1,a i) = ((c j).1,a j) at he
    obtain ⟨e',e⟩ := Prod.mk.inj he
    have E : c i = c j := Prod.ext e' (same_tape (e ▸ ha i) (ha j))
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact (diff i j hl j.isLt.le E).elim
    · exact Fin.ext hl
    · exact (diff j i hl i.isLt.le E.symm).elim
  simpa [Key,Fintype.card_option] using Fintype.card_le_of_injective f inj

lemma down {i j : ℕ} (h : i ≤ j) (hj : hasComputableBound j) : hasComputableBound i := by
  obtain ⟨f,hf,hb⟩ := hj
  exact ⟨f,hf,fun n M he => hb n M (he.trans h)⟩

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_430649.main := by
  classical
  let m := Nat.find upper_cut
  have hm : ¬ hasComputableBound m := Nat.find_spec upper_cut
  have hp : 1 < m := lt_of_not_ge fun h => hm (down h one_bound)
  exact ⟨m-1, by omega, fun k => ⟨fun hk => by
    by_contra! h
    exact hm (down (by omega) hk),fun h => by
      by_contra hn
      have : m ≤ k := Nat.find_min' upper_cut hn
      omega⟩⟩
