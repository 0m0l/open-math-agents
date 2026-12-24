import OMAReductions.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1
import Mathlib
-- Problem: Macintyre–Wilkie (the theory of the real exponential field is decidable if real Schanuel holds), step R1.H2
-- Credit: @gearashi
-- Source: https://github.com/evnsnclr/solved-conjectures/tree/80bc7944881029891ecb1768b5fa4dbacabb12dc/results/tarski-exponential
-- Source: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
/-!
# Real Schanuel gives a recursive axiomatization of the real exponential field

This is a port, in one file, of the public Lean proof by Evan Sinclair Smith (made with OpenAI Codex, Apache License
2.0, first source above). Its modules `Ax*`, `LiftSupport`, `LiftJacobian` and parts of `RegularReal` and
`RankDifferentials` adapt OpenAI's Schanuel development (Apache License 2.0, second source above). The comment before
each section names the module it comes from.

Changes: the modules are joined, unused lemmas and most blanks are removed to fit the size limit, and the first section
is new. It replaces the original's formula coding, substitution lemmas and padding trick by a direct proof that the
axioms form a recursive set: an axiom is recognized by a bounded search for the code of the formula inside it, and a
small counter reads that formula off uniquely.

The axioms are finitely many laws of ordered fields with an exponential, and definable completeness: every nonempty
definable set that is bounded above has a supremum. The rest of the file shows that, under real Schanuel, every model
of them is elementarily equivalent to `ℝ`.

Mathematics: Macintyre and Wilkie, On the decidability of the real exponential field (1996); Berarducci and Gallinaro,
arXiv 2603.08365; Wilkie, J. Amer. Math. Soc. 9 (1996); Ax, Ann. of Math. 93 (1971).
-/
-- The axioms and why they are recursive (new here)
section
open FirstOrder FirstOrder.Language Encodable
namespace OMA.TarskiH3
abbrev L:Language := Language.orderedExpField
abbrev fAdd:L.Functions 2 := Sum.inl Ring.addFunc
abbrev fMul:L.Functions 2 := Sum.inl Ring.mulFunc
abbrev fNeg:L.Functions 1 := Sum.inl Ring.negFunc
abbrev fZero:L.Functions 0 := Sum.inl Ring.zeroFunc
abbrev fOne:L.Functions 0 := Sum.inl Ring.oneFunc
abbrev fExp:L.Functions 1 := Sum.inr (Sum.inl expFunc.exp)
abbrev rLe:L.Relations 2 := Sum.inr (Sum.inr leSymb)
end OMA.TarskiH3
open OMA.TarskiH3
namespace TarskiDC
theorem bf_ind {α:Type*} {P:∀{k},L.BoundedFormula α k→Prop}
    (bot:∀k,P (.falsum:L.BoundedFormula α k)) (eq:∀k t u,P (.equal t u:L.BoundedFormula α k))
    (le:∀k ts,P (.rel rLe ts:L.BoundedFormula α k)) (imp:∀k (a b:L.BoundedFormula α k),P a→P b→P (.imp a b))
    (all:∀k (a:L.BoundedFormula α (k+1)),P a→P (.all a)) {k:ℕ} (φ:L.BoundedFormula α k):P φ := by
  induction φ with
  | falsum=>exact bot _
  | equal t u=>exact eq _ t u
  | rel r ts=>
    rcases r with r | (r | r)
    · exact r.elim
    · exact r.elim
    · cases r;exact le _ ts
  | imp a b h k=>exact imp _ a b h k
  | all a h=>exact all _ a h
def enc {k:ℕ} (φ:L.BoundedFormula Empty k):List ℕ := φ.listEncode.map encode
def tc {k:ℕ} (t:L.Term (Empty⊕Fin k)):List ℕ := t.listEncode.map encode
def tm {k:ℕ} (t:L.Term (Empty⊕Fin k)):ℕ := 2*Nat.pair k (encode (tc t))
theorem enc_list {β:Type*} [Encodable β] (l:List β):encode (l.map encode)=encode l := by
  induction l<;>simp [encode_list_cons, *]
theorem enc_code {k:ℕ} (φ:L.BoundedFormula Empty k):encode (enc φ)=encode φ := enc_list _
theorem enc_inj {k:ℕ} {φ ψ:L.BoundedFormula Empty k} (h:enc φ=enc ψ):φ=ψ :=
  encode_injective (by rw [←enc_code,h,enc_code])
section
variable {k:ℕ} (t u:L.Term (Empty⊕Fin k)) (ts:Fin 2→L.Term (Empty⊕Fin k))
  (a b:L.BoundedFormula Empty k) (c:L.BoundedFormula Empty (k+1))
theorem enc_bot:enc (.falsum:L.BoundedFormula Empty k)=[4*k+11] := by
  simp [enc,BoundedFormula.listEncode];omega
theorem tm_eq:encode (Sum.inl ⟨k,t⟩:(Σ k,L.Term (Empty⊕Fin k))⊕((Σ n,L.Relations n)⊕ℕ))=tm t := by
  rw [tm,tc,enc_list];rfl
theorem enc_eq:enc (.equal t u)=[tm t,tm u] := by
  simp only [enc,BoundedFormula.listEncode,←tm_eq];rfl
theorem enc_le:enc (.rel rLe ts)=[13,4*k+3,tm (ts 0),tm (ts 1)] := by
  rw [←tm_eq,←tm_eq]
  refine congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ rfl)
  simp;omega
theorem enc_imp:enc (.imp a b)=3 :: (enc a ++ enc b) := by simp [enc,BoundedFormula.listEncode]
theorem enc_all:enc (.all c)=7 :: enc c := by simp [enc,BoundedFormula.listEncode]
end
def st (s x:ℕ):ℕ :=
  if s<2 then 0 else if x % 2=0 then s-1 else if x=3∨x=13 then s+2
  else if x=7 then s else s-2
theorem st_tm {k:ℕ} (t:L.Term (Empty⊕Fin k)) (n:ℕ):st (n+2) (tm t)=n+1 := by simp [st,tm]
theorem st_enc {k:ℕ} (φ:L.BoundedFormula Empty k):2≤k→∀n,(enc φ).foldl st (n+3)=n+1 := by
  induction φ using bf_ind with
  | bot k=>intro hk n;simp only [enc_bot,List.foldl,st];split_ifs<;>omega
  | eq k t u=>intro hk n;simp [enc_eq,st_tm]
  | le k ts=>
    intro hk n
    have h:st (n+5) (4*k+3)=n+3 := by unfold st;split_ifs<;>omega
    simp [enc_le,st_tm,h,show st (n+3) 13=n+5 by simp [st] ]
  | imp k a b h1 h2=>
    intro hk n
    simp [enc_imp,show st (n+3) 3=n+2+3 by simp [st],h1 hk,h2 hk]
  | all k a h=>intro hk n;simp [enc_all,show st (n+3) 7=n+3 by simp [st],h (by omega)]
theorem st_nil {l:List ℕ} (h:l.foldl st 1=1):l=[] := by
  have h0 (l:List ℕ):l.foldl st 0=0 := by induction l<;>simp_all [st]
  cases l with
  | nil=>rfl
  | cons a l=>rw [List.foldl_cons,show st 1 a=0 by simp [st],h0] at h;omega
theorem st_unique {w w' r r':List ℕ} (h:w ++ r=w' ++ r') (hw:w.foldl st 3=1)
    (hw':w'.foldl st 3=1):w=w' := by
  obtain ⟨c,rfl, -⟩ | ⟨c,rfl, -⟩ := List.append_eq_append_iff.mp h
  · rw [List.foldl_append,hw] at hw';simp [st_nil hw']
  · rw [List.foldl_append,hw'] at hw;simp [st_nil hw]
def Starts (k:ℕ) (l:List ℕ):Prop := ∃(φ:L.BoundedFormula Empty k) (r:List ℕ),enc φ ++ r=l
theorem Starts.next {k c:ℕ} {l:List ℕ} (h:Starts k (c :: l)):
    (c=3→Starts k l)∧(c=7→Starts (k+1) l) := by
  obtain ⟨φ,r,h⟩ := h
  induction φ using bf_ind with
  | bot k=>simp [enc_bot] at h;omega
  | eq k t u=>simp [enc_eq,tm] at h;omega
  | le k t=>simp [enc_le] at h;omega
  | imp k a b=>simp [enc_imp] at h;exact ⟨fun _=>⟨a,enc b ++ r,h.2⟩,by omega⟩
  | all k a=>simp [enc_all] at h;exact ⟨by omega,fun _=>⟨a,r,h.2⟩⟩
theorem Starts.alls {k d:ℕ} {l:List ℕ} (h:Starts k (List.replicate d 7 ++ l)):Starts (k+d) l := by
  induction d generalizing k with
  | zero=>exact h
  | succ d ih=>rw [show k+(d+1)=k+1+d by omega];exact ih (h.next.2 rfl)
def Ok (d x:ℕ):Prop :=
  x % 2=0→∀c∈Denumerable.ofNat (List ℕ) (x/2).unpair.2,c≠4*d+2∧c≠4*d+6
theorem ok_tm {d k:ℕ} (t:L.Term (Empty⊕Fin k)):
    Ok d (tm t)↔∀c∈tc t,c≠4*d+2∧c≠4*d+6 := by simp [Ok,tm]
theorem ok_odd (d x:ℕ):Ok d (2*x+1) := fun h=>by omega
theorem tc_var {k:ℕ} (i:Fin k):tc (.var (.inr i))=[4*i.1+2] := by
  change [2*(2*i.1+1)]=_
  rw [show 2*(2*i.1+1)=4*i.1+2 by omega]
section
variable {M:Type*} [L.Structure M]
theorem ok_term {d k:ℕ} (t:L.Term (Empty⊕Fin k)) (h:Ok d (tm t)) (e:Empty→M) {x y:Fin k→M}
    (hxy:∀i:Fin k,i.1≠d→i.1≠d+1→x i=y i):
    t.realize (Sum.elim e x)=t.realize (Sum.elim e y) := by
  rw [ok_tm] at h
  induction t with
  | var i=>
    rcases i with i | i
    · exact i.elim
    · have := h _ (by rw [tc_var];exact List.mem_singleton_self _)
      exact hxy i (by omega) (by omega)
  | func f ts ih=>
    rw [Term.realize_func,Term.realize_func]
    exact congrArg _ (funext fun i=>ih i fun c hc=>h c (by
      simp only [tc,Term.listEncode,List.map_cons,List.mem_cons,List.map_flatMap,List.mem_flatMap]
      exact .inr ⟨i,List.mem_finRange i,hc⟩))
theorem ok_realize {d k:ℕ} (φ:L.BoundedFormula Empty k) (e:Empty→M):(∀x∈enc φ,Ok d x)→
    ∀{x y:Fin k→M},(∀i:Fin k,i.1≠d→i.1≠d+1→x i=y i)→(φ.Realize e x↔φ.Realize e y) := by
  induction φ using bf_ind with
  | bot k=>exact fun _ _ _ _=> .rfl
  | eq k t u=>
    intro h x y hxy
    simp only [enc_eq,List.forall_mem_cons] at h
    simp only [BoundedFormula.Realize,ok_term t h.1 e hxy,ok_term u h.2.1 e hxy]
  | le k ts=>
    intro h x y hxy
    simp only [enc_le,List.forall_mem_cons] at h
    have h (i:Fin 2):Ok d (tm (ts i)) := by fin_cases i;exacts [h.2.2.1,h.2.2.2.1]
    simp only [BoundedFormula.Realize,fun i=>ok_term (ts i) (h i) e hxy]
  | imp k a b ha hb=>
    intro h x y hxy
    simp only [enc_imp,List.forall_mem_cons,List.forall_mem_append] at h
    exact imp_congr (ha h.2.1 hxy) (hb h.2.2 hxy)
  | all k a ih=>
    intro h x y hxy
    simp only [enc_all,List.forall_mem_cons] at h
    refine forall_congr' fun z=>ih h.2 fun i=>Fin.lastCases ?_ (fun j=>?_) i
    · simp
    · simpa using hxy j
end
def lE {k:ℕ} (i j:Fin k):L.BoundedFormula Empty k := .rel rLe ![.var (.inr i),.var (.inr j)]
def yv (d:ℕ):Fin (d+3) := (Fin.last d).castSucc.castSucc
def zv (d:ℕ):Fin (d+3) := (Fin.last (d+1)).castSucc
def ub {d:ℕ} (a:L.BoundedFormula Empty (d+3)) (j:Fin (d+3)):L.BoundedFormula Empty (d+2) :=
  .all (.imp a (lE (Fin.last _) j))
def ax (d:ℕ) (a:L.BoundedFormula Empty (d+3)):L.Sentence :=
  BoundedFormula.alls (.imp
    (.all (.imp (.all (ub a (yv d))) (.imp (.all (.imp (ub a (zv d)) (.all (lE (yv d) (zv d))))) .falsum)))
    (.all (.all (.imp (ub a (yv d)) (.all (.imp a .falsum))))))
def tmpl:List ℕ := [3,7,3,7,7,3,0,13,15,32,30,3,7,3,7,3,0,13,15,32,31,7,13,15,30,31,15,7,7,3,7,3,0,13,15,32,
  30,7,3,0,23]
def sb (d:ℕ) (w:List ℕ) (i:ℕ):List ℕ :=
  if i=0 then w else if i<14 then [i] else if i<30 then [4*d+i]
  else [2*Nat.pair (d+3) (encode [4*(d+(i-30))+2])]
def pat (d:ℕ) (w:List ℕ):List ℕ := List.replicate d 7 ++ tmpl.flatMap (sb d w)
theorem enc_alls {d:ℕ} (φ:L.BoundedFormula Empty d):
    enc (k := 0) φ.alls=List.replicate d 7 ++ enc φ := by
  induction d with
  | zero=>rfl
  | succ d ih=>rw [BoundedFormula.alls,ih,enc_all,List.replicate_succ'];simp
theorem enc_lE {k:ℕ} (i j:Fin k):enc (lE i j)=
    [13,4*k+3,2*Nat.pair k (encode [4*i.1+2]),2*Nat.pair k (encode [4*j.1+2])] := by
  rw [lE,enc_le];simp [tm,tc_var]
theorem enc_ax (d:ℕ) (a:L.BoundedFormula Empty (d+3)):enc (k := 0) (ax d a)=pat d (enc a) := by
  rw [ax,enc_alls,pat]
  congr 1
  simp only [enc_imp,enc_all,ub,enc_lE,enc_bot,tmpl,List.flatMap_cons,List.flatMap_nil,sb,yv,zv]
  simp
  omega
section
variable {M:Type*} [L.Structure M]
def leR (a b:M):Prop := Structure.RelMap (L := L) rLe ![a,b]
def zeroR (M:Type*) [L.Structure M]:M := Structure.funMap (L := L) fZero Fin.elim0
theorem realize_lE {k:ℕ} (i j:Fin k) (e:Empty→M) (x:Fin k→M):
    (lE i j).Realize e x↔leR (x i) (x j) :=
  iff_of_eq (congrArg (Structure.RelMap (L := L) rLe) (funext fun i=>by fin_cases i<;>rfl))
def holds {d:ℕ} (a:L.BoundedFormula Empty (d+3)) (v:Fin d→M) (x:M):Prop :=
  a.Realize default (Fin.snoc (Fin.snoc (Fin.snoc v (zeroR M):Fin (d+1)→M) (zeroR M):Fin (d+2)→M) x)
theorem realize_ax {d:ℕ} (a:L.BoundedFormula Empty (d+3)) (h:∀x∈enc a,Ok d x):
    M⊨ax d a↔∀v:Fin d→M,
      (∀y,(∀x,holds a v x→leR x y)→(∀z,(∀x,holds a v x→leR x z)→leR y z)→False)→
      ∀y,(∀x,holds a v x→leR x y)→∀x,¬holds a v x := by
  have hM:Nonempty M := ⟨zeroR M⟩
  refine BoundedFormula.realize_alls.trans (forall_congr' fun v=>?_)
  obtain ⟨P,hP⟩:∃P:M→Prop,∀y z x,a.Realize default
      (Fin.snoc (Fin.snoc (Fin.snoc v y:Fin (d+1)→M) z:Fin (d+2)→M) x)=P x :=
    ⟨holds a v,fun y z x=>propext (ok_realize a _ h fun i=>Fin.lastCases (by simp)
      (fun i=>Fin.lastCases (by simp) (fun i=>Fin.lastCases (by simp) (by simp) i) i) i)⟩
  simp only [ub,BoundedFormula.Realize,realize_lE,yv,zv,holds,Fin.snoc_last,Fin.snoc_castSucc,hP,
    forall_const,Not]
end
def scheme:L.Theory := {φ | ∃d a,(∀x∈enc a,Ok d x)∧ax d a=φ}
def DC (M:Type*) [L.Structure M]:Prop :=
  ∀s:Set M,(Set.univ:Set M).Definable₁ L s→s.Nonempty→(∃b,∀x∈s,leR x b)→
    ∃y,(∀x∈s,leR x y)∧∀z,(∀x∈s,leR x z)→leR y z
theorem scheme_real:ℝ⊨scheme := by
  refine (Theory.model_iff _).mpr ?_
  rintro _ ⟨d,a,h,rfl⟩
  refine (realize_ax a h).mpr fun v n y hy x hx=>n (sSup {x | holds a v x})
    (fun x hx=>le_csSup ⟨y,hy⟩ hx) fun z hz=>csSup_le ⟨x,hx⟩ hz
theorem ok_relabel {α:Type*} {d k:ℕ} (f:α→Fin (d+3)) (hf:∀i,(f i).1≠d∧(f i).1≠d+1)
    (φ:L.BoundedFormula α k):
    ∀x∈enc (φ.relabel (Sum.inr∘f:α→Empty⊕Fin (d+3))),Ok d x := by
  have ht {k:ℕ} (t:L.Term (α⊕Fin k)):
      Ok d (tm (t.relabel (BoundedFormula.relabelAux (Sum.inr∘f:α→Empty⊕Fin (d+3)) k))) := by
    rw [ok_tm]
    induction t with
    | var i=>
      rcases i with i | i
      · change ∀c∈tc (.var (.inr (Fin.castAdd k (f i)))),_
        have := hf i
        simp [tc_var];omega
      · change ∀c∈tc (.var (.inr (Fin.natAdd (d+3) i))),_
        simp [tc_var];omega
    | func f ts ih=>
      intro c hc
      simp only [tc,Term.relabel,Term.listEncode,List.map_cons,List.mem_cons,List.map_flatMap,List.mem_flatMap] at hc
      rcases hc with rfl | ⟨i, -,hc⟩
      · simp only [encode_inr];omega
      · exact ih i c hc
  have hodd (x:ℕ) (h:x % 2=1):Ok d x := fun h'=>by omega
  induction φ using bf_ind with
  | bot k=>rw [BoundedFormula.relabel_falsum,enc_bot];simp;exact hodd _ (by omega)
  | eq k t u=>
    change ∀x∈enc (.equal _ _),_
    rw [enc_eq];simp [ht]
  | le k ts=>
    change ∀x∈enc (.rel rLe _),_
    rw [enc_le];simp [ht];exact ⟨hodd _ (by omega),hodd _ (by omega)⟩
  | imp k a b ha hb=>rw [BoundedFormula.relabel_imp,enc_imp];simp only [List.forall_mem_cons,List.forall_mem_append];exact ⟨hodd _ (by omega),ha,hb⟩
  | all k a h=>
    rw [BoundedFormula.relabel_all]
    change ∀x∈enc (k := d+3+k) (.all _),_
    rw [enc_all];exact List.forall_mem_cons.mpr ⟨hodd _ (by omega),h⟩
section
variable {M:Type*} [L.Structure M]
theorem definable_fiber {s:Set M} (hs:(Set.univ:Set M).Definable₁ L s):
    ∃(d:ℕ) (a:L.BoundedFormula Empty (d+3)) (v:Fin d→M),(∀x∈enc a,Ok d x)∧
      ∀x,holds a v x↔x∈s := by
  classical
  obtain ⟨A,_,hA⟩ := Set.definable_iff_finitely_definable.mp hs
  obtain ⟨ψ,hψ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  let e := Fintype.equivFin A
  let f: ↥(A:Set M)⊕Fin 1→Fin (Fintype.card A+3) :=
    Sum.elim (fun a=>(e a).castSucc.castSucc.castSucc) (fun _=>Fin.last _)
  refine ⟨_,BoundedFormula.relabel (n := Fintype.card A+3) (k := 0) (Sum.inr∘f) ψ,fun i=>(e.symm i).val,ok_relabel f ?_ ψ,fun x=>?_⟩
  · rintro (i | i)
    · have := (e i).isLt
      change (e i).1≠_∧(e i).1≠_;omega
    · simp [f]
  · refine BoundedFormula.realize_relabel.trans (Iff.trans ?_ (Set.ext_iff.mp hψ (fun _=>x)).symm)
    refine iff_of_eq (congrArg₂ _ (funext fun i=>?_) (Subsingleton.elim _ _))
    rcases i with i | i<;>simp [f]
theorem dc_of_scheme (hM:M⊨scheme):DC M := by
  rintro s hs ⟨x,hx⟩ ⟨b,hb⟩
  obtain ⟨d,a,v,h,e⟩ := definable_fiber hs
  have := (realize_ax a h).mp ((Theory.model_iff _).mp hM _ ⟨d,a,h,rfl⟩) v
  simp only [e] at this
  by_contra hn
  exact this (fun y h1 h2=>hn ⟨y,h1,h2⟩) b hb x hx
end
def Found (j n:ℕ):Prop :=
  let l := Denumerable.ofNat (List ℕ) n
  let d := l.idxOf 3
  let w := (l.drop (d+6)).take j
  w.foldl st 3=1∧(∀x∈w,Ok d x)∧l=pat d w
theorem pat_eq (d:ℕ) (w:List ℕ):
    ∃r,pat d w=List.replicate d 7 ++ 3 :: 7 :: 3 :: 7 :: 7 :: 3 :: (w ++ r) :=
  ⟨(tmpl.drop 7).flatMap (sb d w),rfl⟩
theorem found_iff (ψ:L.Sentence):(∃j<encode ψ+1,Found j (encode ψ))↔ψ∈scheme := by
  have hl:Denumerable.ofNat (List ℕ) (encode ψ)=enc ψ := by rw [←enc_code,Denumerable.ofNat_encode]
  simp only [Found,hl]
  constructor
  · rintro ⟨j, -,h1,h2,h3⟩
    generalize (enc ψ).idxOf 3=d at*
    generalize ((enc ψ).drop (d+6)).take j=w at*
    obtain ⟨r,hr⟩ := pat_eq d w
    have hs:Starts 0 (List.replicate d 7 ++ 3 :: 7 :: 3 :: 7 :: 7 :: 3 :: (w ++ r)) :=
      ⟨ψ,[],by rw [←hr,←h3,List.append_nil]⟩
    have hs := ((((((hs.alls.next.1 rfl).next.2 rfl).next.1 rfl).next.2 rfl).next.2 rfl).next.1 rfl)
    rw [Nat.zero_add] at hs
    obtain ⟨a,r',ha⟩ := hs
    obtain rfl := st_unique ha (st_enc a (by omega) 0) h1
    exact ⟨d,a,h2,enc_inj ((enc_ax d a).trans h3.symm)⟩
  · rintro ⟨d,a,h,rfl⟩
    obtain ⟨r,hr⟩ := pat_eq d (enc a)
    have hd:(pat d (enc a)).idxOf 3=d := by
      rw [hr,List.idxOf_append_of_notMem (by simp)];simp
    refine ⟨(enc a).length,?_,?_⟩
    · rw [←enc_code,enc_ax]
      refine Nat.lt_succ_of_le (le_trans ?_ (length_le_encode _))
      rw [hr];simp;omega
    · rw [enc_ax,hd]
      have hw:((pat d (enc a)).drop (d+6)).take (enc a).length=enc a := by
        rw [hr,←List.drop_drop];simp
      rw [hw]
      exact ⟨st_enc a (by omega) 0,h,rfl⟩
open Primrec in
theorem found_prim:PrimrecRel Found := by
  have hof:Primrec (Denumerable.ofNat (List ℕ)) := .ofNat _
  have h2 {α:Type} [Primcodable α] {f:α→ℕ} (hf:Primrec f) (n:ℕ):PrimrecPred fun a=>f a=n :=
    Primrec.eq.comp hf (.const n)
  have hst:Primrec₂ st :=
    Primrec.ite (nat_lt.comp .fst (.const 2)) (.const 0)<|
      .ite (h2 (nat_mod.comp .snd (.const 2)) 0) (nat_sub.comp .fst (.const 1))<|
      .ite ((h2 .snd 3).or (h2 .snd 13)) (nat_add.comp .fst (.const 2))<|
      .ite (h2 .snd 7) .fst (nat_sub.comp .fst (.const 2))
  have hlin {α:Type} [Primcodable α] {f:α→ℕ} (hf:Primrec f) (n:ℕ):Primrec fun a=>4*f a+n :=
    nat_add.comp (nat_mul.comp (.const 4) hf) (.const n)
  have hok:PrimrecRel fun x d=>Ok d x := by
    have:PrimrecRel fun c d=>c≠4*d+2∧c≠4*d+6 :=
      (Primrec.eq.comp .fst (hlin .snd 2)).not.and (Primrec.eq.comp .fst (hlin .snd 6)).not
    refine ((h2 (nat_mod.comp .fst (.const 2)) 0).not.or (this.forall_mem_list.comp
      (hof.comp (snd.comp (Primrec.unpair.comp (nat_div.comp .fst (.const 2))))) .snd)).of_eq fun p=>?_
    simp only [Ok];tauto
  have hsub:Primrec₂ fun (p:ℕ×List ℕ) i=>sb p.1 p.2 i := by
    have hd:Primrec fun q:(ℕ×List ℕ)×ℕ=>q.1.1 := fst.comp .fst
    have h1 {f:(ℕ×List ℕ)×ℕ→ℕ} (hf:Primrec f):Primrec fun a=>[f a] := list_cons.comp hf (.const [])
    exact .ite (h2 .snd 0) (snd.comp .fst)<| .ite (nat_lt.comp .snd (.const 14)) (h1 .snd)<|
      .ite (nat_lt.comp .snd (.const 30)) (h1 (nat_add.comp (nat_mul.comp (.const 4) hd) .snd))<|
      h1 (nat_mul.comp (.const 2) (Primrec₂.natPair.comp (nat_add.comp hd (.const 3))
        (Primrec.encode.comp (h1 (hlin (nat_add.comp hd (nat_sub.comp .snd (.const 30))) 2)))))
  have hpat:Primrec₂ pat := list_append.comp
    ((list_map (list_range.comp .fst) (Primrec₂.const 7)).of_eq fun _=>by simp)
    (list_flatMap (.const tmpl) hsub)
  have hl:Primrec fun p:ℕ×ℕ=>Denumerable.ofNat (List ℕ) p.2 := hof.comp .snd
  have hd:Primrec fun p:ℕ×ℕ=>(Denumerable.ofNat (List ℕ) p.2).idxOf 3 := list_idxOf.comp (.const 3) hl
  have hw := list_take.comp .fst (list_drop.comp (nat_add.comp hd (.const 6)) hl)
  exact (h2 (list_foldl hw (.const 3) (hst.comp (fst.comp .snd) (snd.comp .snd)).to₂) 1).and
    ((hok.forall_mem_list.comp hw hd).and (Primrec.eq.comp hl (hpat.comp hd hw)))
theorem recursive {B:L.Theory} (hB:B.Finite):(B∪scheme:L.Theory).IsRecursive := by
  classical
  have h:PrimrecPred fun n=>(∃a∈hB.toFinset.toList.map encode,a=n)∨∃j<n+1,Found j n :=
    (Primrec.eq.exists_mem_list.comp (.const _) .id).or (found_prim.exists_lt.comp .succ .id)
  refine ⟨_,h.decide.to_comp,fun ψ=>?_⟩
  rw [decide_eq_true_eq,found_iff]
  simp
def incl:Language.ring →ᴸ L := LHom.sumInl
section
variable {M:Type*} [L.Structure M]
def plus (x y:M):M := Structure.funMap (L := L) fAdd ![x,y]
def times (x y:M):M := Structure.funMap (L := L) fMul ![x,y]
def oneR (M:Type*) [L.Structure M]:M := Structure.funMap (L := L) fOne Fin.elim0
def E (x:M):M := Structure.funMap (L := L) fExp ![x]
def ltR (x y:M) := ¬leR y x
def Laws (M:Type*) [L.Structure M]:Prop :=
  ∀x y z:M,
    leR x x∧
    (leR x y→leR y x→x=y)∧
    (leR x y→leR y z→leR x z)∧
    (ltR y x→leR y x)∧
    (leR x y→leR (plus z x) (plus z y))∧
    leR (zeroR M) (oneR M)∧
    (leR (zeroR M) x→leR (zeroR M) y→leR (zeroR M) (times x y))∧
    E (zeroR M)=oneR M∧
    E (plus x y)=times (E x) (E y)∧
    ltR (zeroR M) (E x)∧
    (ltR x y→ltR (E x) (E y))∧
    (ltR (zeroR M) x→∃y,E y=x)∧
    leR (plus (oneR M) x) (E x)
open Term in
def core:L.Sentence :=
  let v {n:ℕ} (i:Fin n):L.Term (Empty⊕Fin n) := var (.inr i)
  let x := v (n := 3) 0
  let y := v (n := 3) 1
  let z := v (n := 3) 2
  let o:L.Term (Empty⊕Fin 3) := func fZero Fin.elim0
  let i:L.Term (Empty⊕Fin 3) := func fOne Fin.elim0
  let e {n:ℕ} (s:L.Term (Empty⊕Fin n)) := func fExp ![s]
  let p (s t:L.Term (Empty⊕Fin 3)) := func fAdd ![s,t]
  let m (s t:L.Term (Empty⊕Fin 3)) := func fMul ![s,t]
  let le (s t:L.Term (Empty⊕Fin 3)):L.BoundedFormula Empty 3 := .rel rLe ![s,t]
  let lt (s t:L.Term (Empty⊕Fin 3)) := (le t s).not
  .all (.all (.all (le x x⊓((le x y).imp ((le y x).imp (.equal x y))⊓((le x y).imp ((le y z).imp (le x z))⊓
    ((lt y x).imp (le y x)⊓((le x y).imp (le (p z x) (p z y))⊓(le o i⊓
    ((le o x).imp ((le o y).imp (le o (m x y)))⊓(.equal (e o) i⊓(.equal (e (p x y)) (m (e x) (e y))⊓
    (lt o (e x)⊓((lt x y).imp (lt (e x) (e y))⊓((lt o x).imp (.ex (.equal (e (v 3)) (v 0)))⊓
    le (p i x) (e x)))))))))))))))
theorem core_iff (M:Type*) [L.Structure M]:M⊨core↔Laws M := by
  have h2 {n:ℕ} (e:Empty→M) (x:Fin n→M) (f:L.Functions 2) (s t:L.Term (Empty⊕Fin n)):
      (Term.func f ![s,t]).realize (Sum.elim e x)=Structure.funMap f ![s.realize (Sum.elim e x),t.realize (Sum.elim e x)] :=
    congrArg _ (funext fun i=>by fin_cases i<;>rfl)
  have h1 {n:ℕ} (e:Empty→M) (x:Fin n→M) (s:L.Term (Empty⊕Fin n)):
      (Term.func fExp ![s]).realize (Sum.elim e x)=E (s.realize (Sum.elim e x)) :=
    congrArg _ (funext fun i=>by fin_cases i;rfl)
  have h0 {n:ℕ} (e:Empty→M) (x:Fin n→M) (f:L.Functions 0):
      (Term.func f Fin.elim0).realize (Sum.elim e x)=Structure.funMap f Fin.elim0 :=
    congrArg (Structure.funMap f) (Subsingleton.elim _ _)
  have hr {n:ℕ} (e:Empty→M) (x:Fin n→M) (s t:L.Term (Empty⊕Fin n)):
      (BoundedFormula.rel rLe ![s,t]).Realize e x↔leR (s.realize (Sum.elim e x)) (t.realize (Sum.elim e x)) :=
    iff_of_eq (congrArg (Structure.RelMap (L := L) rLe) (funext fun i=>by fin_cases i<;>rfl))
  have hq {n:ℕ} (e:Empty→M) (x:Fin n→M) (s t:L.Term (Empty⊕Fin n)):
      (BoundedFormula.equal s t).Realize e x↔s.realize (Sum.elim e x)=t.realize (Sum.elim e x) := Iff.rfl
  refine forall_congr' fun x=>forall_congr' fun y=>forall_congr' fun z=>?_
  simp only [BoundedFormula.realize_inf,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    BoundedFormula.realize_ex,hr,hq,h2,h1,h0]
  exact Iff.rfl
theorem laws_real:Laws ℝ := by
  intro x y z
  change x≤x∧(x≤y→y≤x→x=y)∧(x≤y→y≤z→x≤z)∧
    (¬x≤y→y≤x)∧(x≤y→z+x≤z+y)∧(0:ℝ)≤1∧
    (0≤x→0≤y→0≤x*y)∧Real.exp 0=1∧
    Real.exp (x+y)=Real.exp x*Real.exp y∧¬Real.exp x≤0∧
    (¬y≤x→¬Real.exp y≤Real.exp x)∧
    (¬x≤0→∃y,Real.exp y=x)∧1+x≤Real.exp x
  exact ⟨le_rfl,le_antisymm,le_trans,fun h=>le_of_not_ge h,
    fun h=>add_le_add_right h z,zero_le_one,fun hx hy=>mul_nonneg hx hy,
    Real.exp_zero,Real.exp_add x y,not_le.mpr (Real.exp_pos x),
    fun h=>not_le.mpr (Real.exp_lt_exp.mpr (not_le.mp h)),
    fun h=>⟨Real.log x,Real.exp_log (not_le.mp h)⟩,
    by rw [add_comm];exact Real.add_one_le_exp x⟩
def base:L.Theory := insert core (incl.onTheory Theory.field)
theorem base_finite:base.Finite := by
  have:Finite FirstOrder.Field.FieldAxiom :=
    Finite.of_surjective (![.addAssoc,.zeroAdd,.negAddCancel,.mulAssoc,.mulComm,.oneMul,
      .existsInv,.leftDistrib,.existsPairNE]:Fin 9→_) fun a=>by
        cases a
        exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨4,rfl⟩,⟨5,rfl⟩,⟨6,rfl⟩,⟨7,rfl⟩,⟨8,rfl⟩]
  exact ((Set.finite_range FirstOrder.Field.FieldAxiom.toSentence).image incl.onSentence).insert _
theorem base_iff (M:Type*) [L.Structure M]:
    M⊨base↔Laws M∧M⊨incl.onTheory Theory.field := by
  simp only [base,Theory.model_iff,Set.mem_insert_iff,or_imp,forall_and,forall_eq,core_iff]
def dcTheory:L.Theory := base∪scheme
theorem dc_model {M:Type*} [L.Structure M] (h:M⊨dcTheory):(Laws M∧M⊨incl.onTheory Theory.field)∧DC M :=
  have h := Theory.model_union_iff.mp h
  ⟨(base_iff M).mp h.1,dc_of_scheme h.2⟩
theorem dc_model_real:ℝ⊨dcTheory :=
  ((base_iff ℝ).mpr ⟨laws_real,by unfold incl;rw [LHom.onTheory_model];infer_instance⟩).union scheme_real
open TarskiExponentialFunctionProblem in
def SemanticStep:Prop := RealSchanuelConjecture→dcTheory.IsComplete
theorem h2_of_semantic (h:SemanticStep):
    OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1.H2 := by
  intro sc
  refine ⟨dcTheory,recursive base_finite,fun φ=>?_⟩
  have:ℝ⊨dcTheory := dc_model_real
  rw [Language.mem_completeTheory]
  exact ((h sc).realize_sentence_iff φ ℝ).symm
end
end TarskiDC
end
-- Module Residue
section
noncomputable section
open ArchimedeanClass Filter
namespace TarskiDC
variable {K:Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
structure ExpLaws (F:K→K):Prop where
  zero:F 0=1
  add:∀x y,F (x+y)=F x*F y
  pos:∀x,0<F x
  inc:StrictMono F
  onto:∀x,0<x→∃y,F y=x
  tangent:∀x,1+x≤F x
namespace ExpLaws
variable {F:K→K}
omit [IsOrderedRing K] in
theorem inverse (h:ExpLaws F) (x:K):F (-x)=(F x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←h.add,neg_add_cancel,h.zero]
theorem mult (h:ExpLaws F) (n:ℕ) (x:K):F (n*x)=F x^n := by
  induction n with
  | zero=>simp [h.zero]
  | succ n ih=>rw [Nat.cast_succ,add_mul,one_mul,h.add,ih,pow_succ]
theorem at_one (h:ExpLaws F):F 1≤4 := by
  have h1:1+ -(1/2:K)≤(F (1/2))⁻¹ := by rw [←h.inverse];exact h.tangent _
  have h2:F (1/2)≤2 := by
    have h3 := (le_div_iff₀ (h.pos (1/2))).mp (by simpa [one_div] using h1:
      1+ -(1/2:K)≤1/F (1/2))
    linarith
  calc
    F 1=F (1/2)*F (1/2) := by rw [←h.add];congr 1;ring
    _≤2*2 := mul_le_mul h2 h2 (h.pos _).le (by norm_num)
    _=4 := by norm_num
theorem finite (h:ExpLaws F) {x:K} (hx:0≤ArchimedeanClass.mk x):0≤ArchimedeanClass.mk (F x) := by
  obtain ⟨n,hn⟩ := exists_nat_ge_of_mk_nonneg hx
  have hu:F x≤(4:K)^n := calc
    F x≤F (n*(1:K)) := h.inc.monotone (by simpa)
    _=F 1^n := h.mult _ _
    _≤_ := pow_le_pow_left₀ (h.pos _).le h.at_one _
  exact (le_min (show 0≤ArchimedeanClass.mk (0:K) by simp)
    (show 0≤ArchimedeanClass.mk ((4:K)^n) by rw [mk_pow];simp)).trans
    (min_le_mk_of_le_of_le (h.pos _).le hu)
theorem st_pow {x:K} (hx:0≤ArchimedeanClass.mk x) (n:ℕ):stdPart (x^n)=stdPart x^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,stdPart_mul (by rw [mk_pow];exact nsmul_nonneg hx _) hx,ih,pow_succ]
theorem lower (h:ExpLaws F) {x:K} (hx:0≤ArchimedeanClass.mk x):
    Real.exp (stdPart x)≤ stdPart (F x) := by
  obtain ⟨m,hm⟩ := exists_nat_ge_of_mk_nonneg (x := -x) (by rwa [mk_neg])
  apply le_of_tendsto (Real.tendsto_one_add_div_pow_exp (stdPart x))
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with n hn hn0
  have hnK:(0:K)<n := Nat.cast_pos.mpr hn0
  have hnn:0≤ -ArchimedeanClass.mk (n:K) := by rw [mk_natCast hn0.ne',neg_zero]
  have hf:0≤ArchimedeanClass.mk (x/n) := by rw [div_eq_mul_inv,mk_mul,mk_inv];exact add_nonneg hx hnn
  have hbase:0≤ArchimedeanClass.mk (1+x/n) :=
    (le_min (by simp) hf).trans (min_le_mk_add _ _)
  have hpos:0≤1+x/n := by
    have hn': -x≤(n:K) := hm.trans (Nat.cast_le.mpr hn)
    have hdiv:(-1:K)≤x/n := (le_div_iff₀ hnK).mpr (by linarith)
    linarith
  have hle:(1+x/n)^n≤F x := calc
    _≤F (x/n)^n := pow_le_pow_left₀ hpos (h.tangent _) _
    _=F x := by rw [←h.mult,mul_div_cancel₀ _ hnK.ne']
  have hs := stdPart_monotoneOn
    (show 0≤ArchimedeanClass.mk ((1+x/n)^n) by rw [mk_pow];exact nsmul_nonneg hbase n) (h.finite hx) hle
  rwa [st_pow hbase,stdPart_add (by simp) hf,stdPart_one,stdPart_div hx hnn,stdPart_natCast] at hs
theorem standard (h:ExpLaws F) {x:K} (hx:0≤ArchimedeanClass.mk x):
    stdPart (F x)=Real.exp (stdPart x) := by
  have hn := h.lower (x := -x) (by rwa [mk_neg])
  rw [stdPart_neg,Real.exp_neg,h.inverse,stdPart_inv] at hn
  exact le_antisymm ((inv_le_inv₀ (Real.exp_pos _) ((Real.exp_pos _).trans_le (h.lower hx))).mp hn)
    (h.lower hx)
end ExpLaws
end TarskiDC
end
end
-- Module Fields
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3
namespace TarskiDC
variable {M:Type*} [L.Structure M]
structure Agrees (M:Type*) [L.Structure M] [Field M] [LinearOrder M]:Prop where
  zero:zeroR M=0
  one:oneR M=1
  add:∀a b:M,plus a b=a+b
  neg:∀a:M,Structure.funMap (L := L) fNeg ![a]= -a
  mul:∀a b:M,times a b=a*b
  le:∀a b:M,leR a b↔a≤b
theorem exp_laws [Field M] [LinearOrder M] (ha:Agrees M) (h:Laws M):ExpLaws (E:M→M) := by
  simp only [Laws,ltR,ha.le,ha.zero,ha.one,ha.add,ha.mul,not_le] at h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,h0,_⟩ := h 0 0 0
    exact h0
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,ha,_⟩ := h x y 0
    exact ha
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := h x 0 0
    exact hp
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hi,_⟩ := h x y 0
    exact hi
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ho,_⟩ := h x 0 0
    exact ho
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := h x 0 0
    exact ht
abbrev orderOfLaws (h:Laws M):LinearOrder M where
  le := leR
  le_refl x := (h x x x).1
  le_trans x y z := (h x y z).2.2.1
  le_antisymm x y := (h x y x).2.1
  le_total x y := or_iff_not_imp_left.mpr (h x y x).2.2.2.1
  toDecidableLE := fun _ _=>Classical.propDecidable _
theorem field_exists (hm:M⊨base):
    ∃(_:Field M) (_:LinearOrder M) (_:IsOrderedRing M),Agrees M∧ExpLaws (E:M→M) := by
  obtain ⟨h,hf⟩ := (base_iff M).mp hm
  let:Language.ring.Structure M := incl.reduct M
  have:M⊨Theory.field := (incl.onTheory_model (M := M) Theory.field).mp hf
  let:Field M := FirstOrder.Field.fieldOfModelField M
  let:LinearOrder M := orderOfLaws h
  have ha:Agrees M := ⟨rfl,rfl,fun _ _=>rfl,fun _=>rfl,fun _ _=>rfl,fun _ _=>Iff.rfl⟩
  have hz:ZeroLEOneClass M := ⟨(h 0 0 0).2.2.2.2.2.1⟩
  have had:IsOrderedAddMonoid M := by
    constructor
    · intro x y hxy z
      rw [add_comm x z,add_comm y z]
      exact (h x y z).2.2.2.2.1 hxy
    · intro x y hxy z
      exact (h x y z).2.2.2.2.1 hxy
  have hor := IsOrderedRing.of_mul_nonneg (R := M) fun x y=>(h x y 0).2.2.2.2.2.2.1
  exact ⟨inferInstance,inferInstance,hor,ha,exp_laws ha h⟩
end TarskiDC
end
end
-- Module LiftSupport, adapted from OpenAI, openai/math@0a7d702, lean/OAI/AlgebraicGeometry/Foundations/Scheme (TranscendenceEtale, DifferentialTranscendenceDegree, StrictTranscendenceDrop) and Algebra/FiniteTensor/JacobianAlgebraicity.lean, Apache License 2.0
section
noncomputable section
namespace TarskiLift.Support
namespace TranscendenceEtale
universe u
abbrev polynomialEvaluationAlgebra (k:Type*) {K ι:Type*}
    [CommSemiring k] [CommSemiring K] [Algebra k K] (v:ι→K):
    Algebra (MvPolynomial ι k) K :=
  (MvPolynomial.aeval v).toRingHom.toAlgebra
theorem polynomialEvaluation_isScalarTower (k:Type*) {K ι:Type*}
    [CommSemiring k] [CommSemiring K] [Algebra k K] (v:ι→K):
    letI := polynomialEvaluationAlgebra k v
    IsScalarTower k (MvPolynomial ι k) K := by
  let := polynomialEvaluationAlgebra k v
  apply IsScalarTower.of_algebraMap_eq
  intro c
  exact ((MvPolynomial.aeval v).commutes c).symm
theorem formallyEtale_ringEquiv {R S:Type*} [CommRing R] [CommRing S]
    (e:R ≃+* S):e.toRingHom.FormallyEtale := by
  let:Algebra R S := e.toRingHom.toAlgebra
  change Algebra.FormallyEtale R S
  let e':R ≃ₐ[R] S := {e with commutes' := fun _=>rfl}
  exact Algebra.FormallyEtale.of_equiv e'
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem formallyEtale_polynomialEvaluation
    {k K ι:Type u} [Field k] [Field K] [Algebra k K]
    {v:ι→K} (hv:AlgebraicIndependent k v)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range v)) K]:
    letI := polynomialEvaluationAlgebra k v
    Algebra.FormallyEtale (MvPolynomial ι k) K := by
  change (MvPolynomial.aeval (R := k) v).toRingHom.FormallyEtale
  let A := Algebra.adjoin k (Set.range v)
  let F := IntermediateField.adjoin k (Set.range v)
  have hPA:hv.aevalEquiv.toRingHom.FormallyEtale :=
    formallyEtale_ringEquiv hv.aevalEquiv.toRingEquiv
  have hAF:(algebraMap A F).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A))
  have hFK:(algebraMap F K).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isSeparable F K)
  have hc := (hPA.comp hAF).comp hFK
  have hcomp:(algebraMap F K).comp
      ((algebraMap A F).comp hv.aevalEquiv.toRingHom)=
        (MvPolynomial.aeval v).toRingHom := by
    apply RingHom.ext
    intro p
    change algebraMap F K (algebraMap A F (hv.aevalEquiv p))=MvPolynomial.aeval v p
    rw [←IsScalarTower.algebraMap_apply A F K]
    exact hv.algebraMap_aevalEquiv p
  simpa only [hcomp] using hc
end TranscendenceEtale
namespace DifferentialDimension
open _root_.Module
open scoped TensorProduct
universe u
section EtalePolynomial
variable (k K ι:Type u) [Field k] [Field K] [Algebra k K]
variable [Algebra (MvPolynomial ι k) K] [IsScalarTower k (MvPolynomial ι k) K]
variable [Algebra.FormallyEtale (MvPolynomial ι k) K]
def kaehlerPolynomialEtaleBasis:Basis ι K Ω[K⁄k] :=
  ((KaehlerDifferential.mvPolynomialBasis k ι).baseChange K).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) K)
end EtalePolynomial
section FinitelyGeneratedFields
variable (k K:Type u) [Field k] [Field K] [Algebra k K]
variable [PerfectField k] [Algebra.EssFiniteType k K]
theorem exists_transcendenceBasis_kaehlerBasis:
    ∃s:Finset K,IsTranscendenceBasis k ((↑):s→K)∧
      Nonempty (Basis s K Ω[K⁄k]) := by
  obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hset:Set.range ((↑):s→K)=(s:Set K) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  let:Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑):s→K))) K := by
    rw [hset]
    exact hsep
  let:Algebra (MvPolynomial s k) K := TranscendenceEtale.polynomialEvaluationAlgebra k ((↑):s→K)
  let:IsScalarTower k (MvPolynomial s k) K :=
    TranscendenceEtale.polynomialEvaluation_isScalarTower k ((↑):s→K)
  let:Algebra.FormallyEtale (MvPolynomial s k) K :=
    TranscendenceEtale.formallyEtale_polynomialEvaluation hs.1
  exact ⟨s,hs,⟨kaehlerPolynomialEtaleBasis k K s⟩⟩
theorem kaehler_rank_eq_trdeg:Module.rank K Ω[K⁄k]=Algebra.trdeg k K := by
  obtain ⟨s,hs,⟨b⟩⟩ := exists_transcendenceBasis_kaehlerBasis k K
  exact b.mk_eq_rank''.symm.trans hs.cardinalMk_eq_trdeg
end FinitelyGeneratedFields
end DifferentialDimension
namespace TranscendenceDrop
open Function _root_.Algebra Cardinal
universe u v w
variable {k:Type v} [Field k]
variable {A B:Type u} [CommRing A] [IsDomain A] [CommRing B]
variable [Algebra k A] [Algebra k B]
theorem injective_of_transcendenceBasis_image_independent
    {ι:Type w} {x:ι→A} (f:A →ₐ[k] B)
    (hx:IsTranscendenceBasis k x)
    (hfx:AlgebraicIndependent k (f∘x)):Function.Injective f := by
  let S := Algebra.adjoin k (Set.range x)
  let:Algebra A B := f.toRingHom.toAlgebra
  let:Algebra.IsAlgebraic S A := hx.isAlgebraic
  have heval:MvPolynomial.aeval (f∘x)=f.comp (MvPolynomial.aeval x) := by
    ext i
    simp
  have hinj:Function.Injective (algebraMap S B) := by
    intro a b hab
    obtain ⟨p,rfl⟩ := hx.1.aevalEquiv.surjective a
    obtain ⟨q,rfl⟩ := hx.1.aevalEquiv.surjective b
    have hpq:p=q := by
      apply hfx
      rw [heval]
      change f (MvPolynomial.aeval x p)=f (MvPolynomial.aeval x q)
      exact hab
    exact congrArg hx.1.aevalEquiv hpq
  change Function.Injective (algebraMap A B)
  exact Algebra.IsAlgebraic.injective_tower_top (R := S) A hinj
variable [IsDomain B]
theorem trdeg_lt_of_surjective_not_injective
    (f:A →ₐ[k] B) (hf:Function.Surjective f) (hni:¬Function.Injective f)
    (hfin:Algebra.trdeg k A<ℵ₀):Algebra.trdeg k B<Algebra.trdeg k A := by
  apply lt_of_not_ge
  intro hge
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k B
  choose x hx using (fun b:s=>hf b.val)
  have hcomp:f∘x=(Subtype.val:s→B) := funext hx
  have hfx:AlgebraicIndependent k (f∘x) := by
    rw [hcomp]
    exact hs.1
  have hxind:AlgebraicIndependent k x := hfx.of_comp f
  have hxbasis:IsTranscendenceBasis k x :=
    hxind.isTranscendenceBasis_of_trdeg_le hfin
      (hge.trans_eq hs.cardinalMk_eq_trdeg.symm)
  exact hni (injective_of_transcendenceBasis_image_independent f hxbasis hfx)
end TranscendenceDrop
section Jacobian
open MvPolynomial
variable {K L σ:Type*} [Field K] [Field L] [Algebra K L]
variable [Fintype σ] [DecidableEq σ]
theorem derivation_mv_aeval {M:Type*} [AddCommGroup M] [Module L M]
    [Module K M] [IsScalarTower K L M] (D:Derivation K L M)
    (a:σ→L) (p:MvPolynomial σ K):
    D (aeval a p)=∑i:σ,aeval a (pderiv i p)•D (a i) := by
  induction p using MvPolynomial.induction_on with
  | C r=>simp
  | add p q hp hq=>simp only [map_add,hp,hq,add_smul,Finset.sum_add_distrib]
  | mul_X p k hp=>
    simp only [map_mul,aeval_X,D.leibniz,hp,pderiv_mul,map_add,add_smul,
      Finset.sum_add_distrib]
    rw [Finset.smul_sum]
    apply Eq.trans _ (add_comm _ _)
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i hi hik
        simp [pderiv_X,Ne.symm hik]
      · simp
    · apply Finset.sum_congr rfl
      intro i hi
      rw [mul_smul,smul_comm]
theorem matrix_module_kernel_zero {M:Type*} [AddCommGroup M] [Module L M]
    (J:Matrix σ σ L) (hJ:J.det≠0) (v:σ→M)
    (hv:∀k,∑i:σ,J k i•v i=0):∀i,v i=0 := by
  intro i
  have h:J.det•v i=0 := by
    calc
      J.det•v i=∑j:σ,(J.adjugate*J) i j•v j := by
        rw [Matrix.adjugate_mul]
        simp [Matrix.smul_apply,Matrix.one_apply]
      _=∑k:σ,J.adjugate i k•(∑j:σ,J k j•v j) := by
        simp only [Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
        rw [Finset.sum_comm]
      _=0 := by simp only [hv,smul_zero,Finset.sum_const_zero]
  exact (smul_eq_zero.mp h).resolve_left hJ
end Jacobian
end TarskiLift.Support
end
end
-- Module LiftJacobian
section
noncomputable section
namespace TarskiLift
open MvPolynomial
variable {n l:ℕ}
abbrev Coordinates (n l:ℕ) := Fin n⊕Fin l
abbrev Equations (n l:ℕ) := Fin n→MvPolynomial (Coordinates n l) ℚ
def expJac {A:Type} [CommRing A] [Algebra ℚ A] (g:Fin l→Fin n)
    (P:Equations n l) (z:Coordinates n l→A):Matrix (Fin n) (Fin n) A :=
  Matrix.of fun k j↦aeval z (pderiv (.inl j) (P k))+
    ∑i,if g i=j then aeval z (pderiv (.inr i) (P k))*z (.inr i) else 0
theorem map_expJac_det {A B:Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f:A →ₐ[ℚ] B)
    (g:Fin l→Fin n) (P:Equations n l) (z:Coordinates n l→A):
    f (expJac g P z).det=(expJac g P (f∘z)).det := by
  rw [f.map_det]
  congr 1
  ext
  simp [expJac,map_sum,apply_ite f,comp_aeval_apply,Function.comp_def]
section Field
variable {E:Type} [Field E] [CharZero E]
theorem kernel_expJac {V:Type} [AddCommGroup V] [Module E V]
    (g:Fin l→Fin n) (P:Equations n l) (z:Coordinates n l→E)
    (hreg:(expJac g P z).det≠0) (v:Coordinates n l→V)
    (he:∀i,v (.inr i)=z (.inr i)•v (.inl (g i)))
    (hP:∀k,(∑j,aeval z (pderiv j (P k))•v j)=0):
    ∀j,v j=0 := by
  have h:∀j,v (.inl j)=0 := by
    apply Support.matrix_module_kernel_zero (expJac g P z) hreg (fun j↦v (.inl j))
    intro k
    have hk := hP k
    rw [Fintype.sum_sum_type] at hk
    simp only [expJac,Matrix.of_apply,add_smul,Finset.sum_add_distrib,Finset.sum_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp [ite_smul,mul_smul,←he,hk]
  rintro (j|i)
  · exact h j
  · rw [he,h,smul_zero]
theorem span_defects (g:Fin l→Fin n) (P:Equations n l)
    (z:Coordinates n l→E)
    (hz:∀k,aeval z (P k)=0) (hreg:(expJac g P z).det≠0)
    (hgen:IntermediateField.adjoin ℚ (Set.range z)= ⊤):
    let D := KaehlerDifferential.D ℚ E
    Submodule.span E (Set.range fun i:Fin l↦
      D (z (.inr i))-z (.inr i)•D (z (.inl (g i))))= ⊤ := by
  intro D
  let S := Submodule.span E (Set.range fun i:Fin l↦
    D (z (.inr i))-z (.inr i)•D (z (.inl (g i))))
  have hd:∀j,S.mkQ (D (z j))=0 := by
    apply kernel_expJac g P z hreg (fun j↦S.mkQ (D (z j)))
    · intro i
      rw [←sub_eq_zero,←map_smul,←map_sub,Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (Set.mem_range_self i)
    · intro k
      rw [show (∑j,aeval z (pderiv j (P k))•S.mkQ (D (z j)))=
          S.mkQ (∑j,aeval z (pderiv j (P k))•D (z j)) by simp only [map_sum,map_smul],
        ←Support.derivation_mv_aeval,hz,map_zero,map_zero]
  have hD:∀x:E,D x∈S := by
    intro x
    have hx:x∈IntermediateField.adjoin ℚ (Set.range z) := by simp [hgen]
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx=>
      obtain ⟨i,rfl⟩ := hx
      exact (Submodule.Quotient.mk_eq_zero S).mp (hd i)
    | algebraMap r=>rw [D.map_algebraMap];exact S.zero_mem
    | add x y _ _ ihx ihy=>rw [map_add];exact S.add_mem ihx ihy
    | inv x _ ih=>rw [Derivation.leibniz_inv];exact S.smul_mem _ ih
    | mul x y _ _ ihx ihy=>
      rw [D.leibniz]
      exact S.add_mem (S.smul_mem _ ihy) (S.smul_mem _ ihx)
  apply top_unique
  rw [←KaehlerDifferential.span_range_derivation,Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  exact hD x
end Field
end TarskiLift
end
end
-- Module RegularReal
section
noncomputable section
namespace TarskiLift
open MvPolynomial Filter
open scoped Topology
variable {n l:ℕ}
def graph {K:Type} (e:K→K) (g:Fin l→Fin n) (x:Fin n→K):
    Coordinates n l→K := Sum.elim x (e∘x∘g)
def system {K:Type} [Field K] [CharZero K] (e:K→K) (g:Fin l→Fin n)
    (P:Equations n l) (x:Fin n→K):Fin n→K :=
  fun k↦aeval (graph e g x) (P k)
theorem hasStrictFDerivAt_aeval {ι:Type} [Fintype ι]
    (x:Fin n→ℝ) (z:(Fin n→ℝ)→ι→ℝ)
    (d:ι→(Fin n→ℝ) →L[ℝ] ℝ)
    (hd:∀i,HasStrictFDerivAt (fun y↦z y i) (d i) x) (p:MvPolynomial ι ℚ):
    HasStrictFDerivAt (fun y↦aeval (z y) p) (∑i,aeval (z x) (pderiv i p)•d i) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r=>
    simp only [aeval_C,pderiv_C,map_zero,zero_smul,Finset.sum_const_zero]
    exact hasStrictFDerivAt_const _ _
  | add p q hp hq=>
    simp only [map_add,add_smul,Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp=>
    simp only [map_mul,aeval_X,pderiv_mul,map_add,add_smul,Finset.sum_add_distrib]
    convert! hp.mul (hd k) using 1
    rw [Finset.smul_sum,add_comm]
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [pderiv_X,Ne.symm hik]
      · simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul,smul_comm]
end TarskiLift
end
end
-- Module DefTerms
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift
namespace TarskiDC
namespace Defs
variable {K:Type} [L.Structure K] {α β:Type} {n l:ℕ}
abbrev Td (f:(α→K)→K) := (Set.univ:Set K).TermDefinable L f
abbrev D (p:(α→K)→Prop) := (Set.univ:Set K).Definable L {x | p x}
theorem const (c:K):Td fun _:α→K=>c :=
  ⟨(L.con (⟨c,Set.mem_univ c⟩:(Set.univ:Set K))).term,
    rfl⟩
theorem var (i:α):Td fun v:α→K=>v i := ⟨.var i,rfl⟩
theorem conj {p q:(α→K)→Prop} (hp:D p) (hq:D q):D fun v=>p v∧q v :=
  hp.inter hq
theorem impl {p q:(α→K)→Prop} (hp:D p) (hq:D q):D fun v=>p v→q v := by
  have h := hp.compl.union hq
  convert h using 1
  ext x
  simp [or_iff_not_imp_left]
theorem allIdx [Finite β] {p:(α→K)→β→Prop} (h:∀i,D fun v=>p v i):
    D fun v=>∀i,p v i := by
  simp only [D,Set.ofPred_forall]
  exact Set.definable_iInter_of_finite h
theorem allVec [Finite β] (p:(α→K)→(β→K)→Prop)
    (h:D fun v:α⊕β→K=>p (v∘Sum.inl) (v∘Sum.inr)):
    D fun v=>∀x,p v x := by
  simpa only [D,Set.mem_ofPred_eq,Sum.elim_comp_inl,Sum.elim_comp_inr] using h.forall_of_finite
theorem someVec [Finite β] (p:(α→K)→(β→K)→Prop)
    (h:D fun v:α⊕β→K=>p (v∘Sum.inl) (v∘Sum.inr)):
    D fun v=>∃x,p v x := by
  simpa only [D,Set.mem_ofPred_eq,Sum.elim_comp_inl,Sum.elim_comp_inr] using h.exists_of_finite
variable [Field K] [LinearOrder K] [IsOrderedRing K] (a:Agrees K)
variable {f g:(α→K)→K}
include a in
theorem add (hf:Td f) (hg:Td g):Td fun v=>f v+g v := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := hg
  refine ⟨Functions.apply₂ (L := L[[(Set.univ:Set K)]]) (Sum.inl fAdd) s t,funext fun v=>?_⟩
  erw [Term.realize_functions_apply₂]
  exact (a.add _ _).symm
include a in
theorem mul (hf:Td f) (hg:Td g):Td fun v=>f v*g v := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := hg
  refine ⟨Functions.apply₂ (L := L[[(Set.univ:Set K)]]) (Sum.inl fMul) s t,funext fun v=>?_⟩
  erw [Term.realize_functions_apply₂]
  exact (a.mul _ _).symm
include a in
theorem neg (hf:Td f):Td fun v=> -f v := by
  obtain ⟨s,rfl⟩ := hf
  refine ⟨Functions.apply₁ (L := L[[(Set.univ:Set K)]]) (Sum.inl fNeg) s,funext fun v=>?_⟩
  erw [Term.realize_functions_apply₁]
  exact (a.neg _).symm
include a in
theorem sub (hf:Td f) (hg:Td g):Td fun v=>f v-g v := by
  simpa only [sub_eq_add_neg] using add a hf (neg a hg)
omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem exp (hf:Td f):Td fun v=>E (f v) := by
  obtain ⟨s,rfl⟩ := hf
  refine ⟨Functions.apply₁ (L := L[[(Set.univ:Set K)]]) (Sum.inl fExp) s,funext fun v=>?_⟩
  erw [Term.realize_functions_apply₁]
  rfl
include a in
theorem le (hf:Td f) (hg:Td g):D fun v=>f v≤g v := by
  obtain ⟨s,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := hg
  refine ⟨Relations.formula₂ (L := L[[(Set.univ:Set K)]]) (Sum.inl rLe) s t,?_⟩
  ext v
  erw [Set.mem_ofPred_eq,Set.mem_ofPred,Formula.realize_rel₂]
  exact (a.le _ _).symm
include a in
theorem absle (hf:Td f) (hg:Td g):D fun v=> |f v| ≤g v := by
  simp only [abs_le]
  exact conj (le a (neg a hg) hf) (le a hf hg)
include a in
theorem sum {u:(α→K)→β→K} (s:Finset β) (hu:∀i,Td fun v=>u v i):
    Td fun v=>∑i∈s,u v i := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (const (α := α) (0:K))
  | @insert i s hi ih=>simp only [Finset.sum_insert hi];exact add a (hu i) ih
include a in
theorem poly {z:(α→K)→β→K} (hz:∀i,Td fun v=>z v i)
    (p:MvPolynomial β ℚ):Td fun v=>aeval (z v) p := by
  induction p using MvPolynomial.induction_on with
  | C q=>simp only [aeval_C];exact const _
  | add p q hp hq=>simp only [map_add];exact add a hp hq
  | mul_X p i hp=>simp only [map_mul,aeval_X];exact mul a hp (hz i)
include a in
theorem newtonTerm (g:Fin l→Fin n) (P:Equations n l)
    (B:Matrix (Fin n) (Fin n) K) (u:Fin n→α) (i:Fin n):
    Td fun v:α→K=>(v∘u) i-B.mulVec (system E g P (v∘u)) i := by
  apply sub a (var (u i))
  refine sum a (u := fun v j=>B i j*system E g P (v∘u) j) Finset.univ ?_
  intro j
  apply mul a (const (B i j))
  refine poly a (z := fun v=>graph E g (v∘u)) ?_ (P j)
  rintro (k|k)
  · exact var (u k)
  · exact exp (var (u (g k)))
end Defs
end TarskiDC
end
end
-- Module Contraction
section
namespace TarskiContract
variable {n:ℕ} {K:Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
def cube (c:Fin n→K) (r:K):Set (Fin n→K) :=
  {x | ∀i,|x i-c i| ≤r}
def approx (T:(Fin n→K)→Fin n→K) (c:Fin n→K) (r t:K):
    Set (Fin n→K) :=
  {x | x∈cube c r∧∀i,|T x i-x i| ≤t}
def errors (T:(Fin n→K)→Fin n→K) (c:Fin n→K) (r:K):Set K :=
  {t | 0≤t∧(approx T c r t).Nonempty}
def cut (T:(Fin n→K)→Fin n→K) (c:Fin n→K) (r:K) (i:Fin n):Set K :=
  {b | ∃t:K,0<t∧∀x∈approx T c r t,b≤x i}
variable {T:(Fin n→K)→Fin n→K} {c:Fin n→K} {r:K}
omit [IsOrderedRing K] in
theorem approx_mono {s t:K} (h:s≤t):approx T c r s⊆approx T c r t :=
  fun _ hx=>⟨hx.1,fun i=>(hx.2 i).trans h⟩
theorem approx_nonempty
    (hr:0≤r)
    (hmap:∀x∈cube c r,T x∈cube c r)
    (hcon:∀x∈cube c r,∀y∈cube c r,∀d:K,0≤d→
      (∀i,|x i-y i| ≤d)→∀i,|T x i-T y i| ≤d/2)
    (hinf:(errors T c r).Nonempty→BddBelow (errors T c r)→
      ∃a,IsGLB (errors T c r) a):
    ∀t:K,0<t→(approx T c r t).Nonempty := by
  have hc:c∈cube c r := by
    intro i
    simpa using hr
  have her:r∈errors T c r := ⟨hr,c,hc,hmap c hc⟩
  obtain ⟨a,ha⟩ := hinf ⟨r,her⟩ ⟨0,fun _ hs=>hs.1⟩
  have hdouble:a+a≤a := by
    apply ha.2
    intro s hs
    obtain ⟨hs,x,hx,hx'⟩ := hs
    have hm := hmap x hx
    have hh:s/2∈errors T c r :=
      ⟨div_nonneg hs (by norm_num),T x,hm,hcon (T x) hm x hx s hs hx'⟩
    linarith only [ha.1 hh]
  intro t ht
  by_contra hempty
  have hta:t≤a := by
    apply ha.2
    intro s hs
    obtain ⟨_,x,hx⟩ := hs
    exact le_of_not_gt fun hst=>hempty ⟨x,approx_mono hst.le hx⟩
  linarith only [hta,ht,hdouble]
theorem diameter
    (hcon:∀x∈cube c r,∀y∈cube c r,∀d:K,0≤d→
      (∀i,|x i-y i| ≤d)→∀i,|T x i-T y i| ≤d/2)
    {t:K} {x y:Fin n→K} (hx:x∈approx T c r t) (hy:y∈approx T c r t)
    (i:Fin n): |x i-y i| ≤4*t := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k=> |x k-y k|)
    ⟨i,Finset.mem_univ i⟩
  refine (hj i (Finset.mem_univ i)).trans ?_
  have hc := hcon x hx.1 y hy.1 |x j-y j| (abs_nonneg _) (fun k=>hj k (Finset.mem_univ k)) j
  have h₁ := abs_sub_le (x j) (T x j) (y j)
  rw [abs_sub_comm (x j) (T x j)] at h₁
  have h₂ := abs_sub_le (T x j) (T y j) (y j)
  linarith only [h₁,h₂,hx.2 j,hy.2 j,hc]
theorem fixed_point
    (hr:0≤r)
    (hmap:∀x∈cube c r,T x∈cube c r)
    (hcon:∀x∈cube c r,∀y∈cube c r,∀d:K,0≤d→
      (∀i,|x i-y i| ≤d)→∀i,|T x i-T y i| ≤d/2)
    (hinf:(errors T c r).Nonempty→BddBelow (errors T c r)→
      ∃a,IsGLB (errors T c r) a)
    (hsup:∀i,(cut T c r i).Nonempty→BddAbove (cut T c r i)→
      ∃b,IsLUB (cut T c r i) b):
    ∃x∈cube c r,T x=x := by
  have near := approx_nonempty hr hmap hcon hinf
  have lo (i:Fin n):c i-r∈cut T c r i := by
    refine ⟨1,one_pos,fun x hx=>?_⟩
    linarith only [(abs_le.mp (hx.1 i)).1]
  have hi (i:Fin n):c i+r∈upperBounds (cut T c r i) := by
    intro b hb
    obtain ⟨t,ht,hb⟩ := hb
    obtain ⟨x,hx⟩ := near t ht
    linarith only [hb x hx,(abs_le.mp (hx.1 i)).2]
  choose z hz using fun i=>hsup i ⟨_,lo i⟩ ⟨_,hi i⟩
  have hzc:z∈cube c r := by
    intro i
    apply abs_le.mpr
    constructor<;>linarith only [(hz i).1 (lo i),(hz i).2 (hi i)]
  have close (t:K) (ht:0<t) (x:Fin n→K) (hx:x∈approx T c r t)
      (i:Fin n): |z i-x i| ≤4*t := by
    have hl:x i-4*t∈cut T c r i := by
      refine ⟨t,ht,fun y hy=>?_⟩
      linarith only [(abs_le.mp (diameter hcon hx hy i)).2]
    have hu:x i+4*t∈upperBounds (cut T c r i) := by
      intro b hb
      obtain ⟨s,hs,hb⟩ := hb
      obtain ⟨y,hy⟩ := near (min s t) (lt_min hs ht)
      have hys := approx_mono (min_le_left s t) hy
      have hyt := approx_mono (min_le_right s t) hy
      linarith only [hb y hys,(abs_le.mp (diameter hcon hyt hx i)).2]
    apply abs_le.mpr
    constructor<;>linarith only [(hz i).1 hl,(hz i).2 hu]
  refine ⟨z,hzc,?_⟩
  funext i
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  let t := |T z i-z i| /8
  have ht:0<t := by unfold t;positivity
  obtain ⟨x,hx⟩ := near t ht
  have hc := hcon z hzc x hx.1 (4*t) (by positivity) (close t ht x hx) i
  have h₁ := abs_sub_le (T z i) (T x i) (z i)
  have h₂ := abs_sub_le (T x i) (x i) (z i)
  rw [abs_sub_comm (x i) (z i)] at h₂
  have hsmall: |T z i-z i| ≤7*t := by
    linarith only [h₁,h₂,hx.2 i,close t ht x hx i,hc]
  unfold t at hsmall
  linarith only [hp,hsmall]
end TarskiContract
end
-- Module Cuts
section
open FirstOrder FirstOrder.Language OMA.TarskiH3
namespace TarskiDC
theorem definable_lub {K:Type} [L.Structure K] [Field K] [LinearOrder K]
    [IsOrderedRing K] (ha:Agrees K) (dc:DC K) {s:Set K}
    (hs:(Set.univ:Set K).Definable₁ L s) (hn:s.Nonempty) (hb:BddAbove s):
    ∃x,IsLUB s x := by
  simp only [DC,ha.le] at dc
  exact dc s hs hn hb
end TarskiDC
end
-- Module DefFixed
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiContract TarskiLift
namespace TarskiDC
namespace Defs
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n l:ℕ} {α:Type} (a:Agrees K) {T:(Fin n→K)→Fin n→K}
def CoordinatesDef (T:(Fin n→K)→Fin n→K):Prop :=
  ∀(α:Type) (u:Fin n→α) (i:Fin n),Td fun v:α→K=>T (v∘u) i
include a in
theorem approxDef (ht:CoordinatesDef T) (c:Fin n→K) (r:K)
    (t:α) (u:Fin n→α):D fun v:α→K=>v∘u∈approx T c r (v t) := by
  apply conj
  · apply allIdx
    intro i
    exact absle a (sub a (var (u i)) (const (c i))) (const r)
  · apply allIdx
    intro i
    exact absle a (sub a (ht α u i) (var (u i))) (var t)
include a in
theorem lowerDef (ht:CoordinatesDef T) (c:Fin n→K) (r:K):
    (Set.univ:Set K).Definable₁ L (lowerBounds (errors T c r)) := by
  let p (v t:Fin 1→K) := t 0∈errors T c r→v 0≤t 0
  have h:D fun v:Fin 1→K=>∀t,p v t := by
    apply allVec p
    apply impl
    · apply conj
      · exact le a (const 0) (var (Sum.inr 0:Fin 1⊕Fin 1))
      exact someVec (fun (v:Fin 1⊕Fin 1→K) x=>x∈approx T c r (v (.inr 0)))
        (approxDef (α := (Fin 1⊕Fin 1)⊕Fin n) a ht c r (.inl (.inr 0)) Sum.inr)
    · exact le a (var (Sum.inl 0:Fin 1⊕Fin 1)) (var (Sum.inr 0:Fin 1⊕Fin 1))
  unfold Set.Definable₁
  unfold D at h
  convert h using 1
  ext v
  exact ⟨fun hb t ht'=>hb ht',fun hh b hb=>hh (fun _=>b) hb⟩
include a in
theorem cutDef (ht:CoordinatesDef T) (c:Fin n→K) (r:K) (i:Fin n):
    (Set.univ:Set K).Definable₁ L (cut T c r i) := by
  let p (v t:Fin 1→K) := 0<t 0∧∀x∈approx T c r (t 0),v 0≤x i
  have h:D fun v:Fin 1→K=>∃t,p v t := by
    apply someVec p
    apply conj
    · simpa only [D,Set.compl_ofPred,not_le,Function.comp_apply] using
        (le a (var (Sum.inr (0:Fin 1):Fin 1⊕Fin 1)) (const 0)).compl
    · apply allVec (fun (v:(Fin 1⊕Fin 1)→K) x=>x∈approx T c r (v (.inr 0))→
        v (.inl 0)≤x i)
      exact impl (approxDef (α := (Fin 1⊕Fin 1)⊕Fin n) a ht c r (.inl (.inr 0)) Sum.inr)
        (le a (var (Sum.inl (Sum.inl 0):(Fin 1⊕Fin 1)⊕Fin n)) (var (Sum.inr i:(Fin 1⊕Fin 1)⊕Fin n)))
  unfold Set.Definable₁
  unfold D at h
  convert h using 1
  ext v
  exact ⟨fun ⟨t,ht'⟩=>⟨fun _=>t,ht'⟩,fun ⟨t,ht'⟩=>⟨t 0,ht'⟩⟩
theorem definable_fixed (a:Agrees K) (dc:DC K) (ht:CoordinatesDef T)
    {c:Fin n→K} {r:K} (hr:0≤r)
    (hmap:∀x∈cube c r,T x∈cube c r)
    (hcon:∀x∈cube c r,∀y∈cube c r,∀d:K,0≤d→
      (∀i,|x i-y i| ≤d)→∀i,|T x i-T y i| ≤d/2):
    ∃x∈cube c r,T x=x := by
  apply fixed_point hr hmap hcon
  · intro hne hb
    obtain ⟨b,hb'⟩ := definable_lub a dc (lowerDef a ht c r) hb hne.bddAbove_lowerBounds
    exact ⟨b,isLUB_lowerBounds.mp hb'⟩
  · intro i
    exact definable_lub a dc (cutDef a ht c r i)
end Defs
end TarskiDC
end
end
-- Module IndependentLift
section
noncomputable section
namespace TarskiLift
open MvPolynomial TarskiExponentialFunctionProblem
variable {n l:ℕ}
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_adjoin_eq {E:Type} [Field E] [Algebra ℚ E] (s:Set E):
    Algebra.trdeg ℚ (Algebra.adjoin ℚ s)=Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) := by
  let:FaithfulSMul ℚ ↥(Algebra.adjoin ℚ s) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (RingHom.injective _)
  have h := trdeg_add_eq (A := ↥(IntermediateField.adjoin ℚ s)) ℚ ↥(Algebra.adjoin ℚ s)
  rwa [trdeg_eq_zero (R := ↥(Algebra.adjoin ℚ s)) (A := ↥(IntermediateField.adjoin ℚ s)),
    add_zero] at h
section Specialization
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
end Specialization
end TarskiLift
end
end
-- Module StandardLift
section
noncomputable section
namespace TarskiLift
open MvPolynomial TarskiExponentialFunctionProblem ArchimedeanClass
variable {n l:ℕ} {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K]
def boundedAlgebra (K:Type) [Field K] [LinearOrder K] [IsOrderedRing K]:
    Subalgebra ℚ K where
  carrier := {x | 0≤ mk x}
  add_mem' {x y} (hx:0≤ mk x) (hy:0≤ mk y) := (le_min hx hy).trans (min_le_mk_add x y)
  mul_mem' {x y} (hx:0≤ mk x) (hy:0≤ mk y) := add_nonneg hx hy
  algebraMap_mem' q := mk_ratCast_nonneg q
def residue (K:Type) [Field K] [LinearOrder K] [IsOrderedRing K]:
    boundedAlgebra K →ₐ[ℚ] ℝ where
  toFun x := stdPart x.val
  map_one' := stdPart_one
  map_mul' x y := stdPart_mul x.property y.property
  map_zero' := stdPart_zero
  map_add' x y := stdPart_add x.property y.property
  commutes' q := stdPart_ratCast q
def BoundedField {ι:Type} (z:ι→K):Prop :=
  ∀x∈IntermediateField.adjoin ℚ (Set.range z),0≤ mk x
theorem BoundedField.coord {ι:Type} {z:ι→K} (h:BoundedField z) (i:ι):
    0≤ mk (z i) :=
  h _ (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
theorem stdPart_aeval {ι:Type} (z:ι→K) (hf:∀i,0≤ mk (z i))
    (q:MvPolynomial ι ℚ):
    stdPart (aeval z q)=aeval (stdPart∘z) q := by
  let w:ι→boundedAlgebra K := fun i↦⟨z i,hf i⟩
  have he:(aeval z q)=(boundedAlgebra K).val (aeval w q) :=
    (comp_aeval_apply w (boundedAlgebra K).val q).symm
  rw [he]
  exact comp_aeval_apply w (residue K) q
theorem boundedField_iff {ι:Type} (z:ι→K) (hf:∀i,0≤ mk (z i)):
    BoundedField z↔∀q:MvPolynomial ι ℚ,aeval (stdPart∘z) q=0→aeval z q=0 := by
  constructor
  · intro h q hq
    rw [←stdPart_aeval z hf q] at hq
    have ha:aeval z q∈Algebra.adjoin ℚ (Set.range z) := by
      rw [←aeval_range]
      exact ⟨q,rfl⟩
    have hb:aeval z q∈IntermediateField.adjoin ℚ (Set.range z) :=
      IntermediateField.algebra_adjoin_le_adjoin _ _ ha
    by_contra hn
    have hm := stdPart_mul (h _ hb) (h _ (inv_mem hb))
    rw [mul_inv_cancel₀ hn,stdPart_one,hq,zero_mul] at hm
    exact one_ne_zero hm
  · intro h x hx
    have halg:Algebra.adjoin ℚ (Set.range z)≤boundedAlgebra K := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact hf i
    obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
    by_cases hzero:b=0
    · simp [hzero]
    have hstd:stdPart b≠0 := by
      intro hh
      rw [←aeval_range] at hb
      obtain ⟨q,rfl⟩ := hb
      change stdPart (aeval z q)=0 at hh
      rw [stdPart_aeval z hf] at hh
      exact hzero (h q hh)
    have hmk:mk b=0 := not_not.mp (stdPart_eq_zero.not.mp hstd)
    rw [div_eq_mul_inv,mk_mul,mk_inv,hmk,neg_zero,add_zero]
    exact halg ha
end TarskiLift
end
end
-- Module Difference
section
noncomputable section
open ArchimedeanClass MvPolynomial
namespace TarskiLift
variable {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K]
  {ι:Type} [Fintype ι] {F:K→K} {n l:ℕ}
theorem fd_poly (z w:ι→K) (d:K) (hz:∀i,0≤ mk (z i))
    (hw:∀i,0≤ mk (w i)) (he:stdPart∘w=stdPart∘z)
    (hd:∀i,0≤ mk ((z i-w i)/d)) (p:MvPolynomial ι ℚ):
    0≤ mk ((aeval z p-aeval w p)/d)∧
    stdPart ((aeval z p-aeval w p)/d)=
      ∑i,aeval (stdPart∘z) (pderiv i p)*stdPart ((z i-w i)/d) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C q=>simp
  | add p q hp hq=>
    rw [map_add,map_add,add_sub_add_comm,add_div]
    refine ⟨(le_min hp.1 hq.1).trans (min_le_mk_add _ _),?_⟩
    simp only [stdPart_add hp.1 hq.1,hp.2,hq.2,map_add,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp=>
    have hf:0≤ mk (aeval w p) := by
      let v:ι→boundedAlgebra K := fun i↦⟨w i,hw i⟩
      rw [←show (boundedAlgebra K).val (aeval v p)=aeval w p from
        comp_aeval_apply v (boundedAlgebra K).val p]
      exact (aeval v p).property
    rw [map_mul,map_mul,aeval_X,aeval_X,show
        (aeval z p*z j-aeval w p*w j)/d=
        (aeval z p-aeval w p)/d*z j+aeval w p*((z j-w j)/d) by ring]
    have h₁:0≤ mk ((aeval z p-aeval w p)/d*z j) := add_nonneg hp.1 (hz j)
    have h₂:0≤ mk (aeval w p*((z j-w j)/d)) := add_nonneg hf (hd j)
    refine ⟨(le_min h₁ h₂).trans (min_le_mk_add _ _),?_⟩
    rw [stdPart_add h₁ h₂,stdPart_mul hp.1 (hz j),stdPart_mul hf (hd j),hp.2,
      stdPart_aeval w hw,he]
    simp only [pderiv_mul,map_add,map_mul,add_mul,Finset.sum_add_distrib,aeval_X,
      Function.comp_apply,Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [pderiv_X_of_ne (Ne.symm hi)]
      · simp
theorem exp_lower (h:TarskiDC.ExpLaws F) (x y:K):
    F y*(x-y)≤F x-F y := by
  have hx := mul_le_mul_of_nonneg_left (h.tangent (x-y)) (h.pos y).le
  rw [←h.add,add_sub_cancel] at hx
  linarith
theorem fd_exp (h:TarskiDC.ExpLaws F) {x y d:K} (hd:0<d)
    (hx:0≤ mk (F x)) (hy:0≤ mk (F y)) (he:stdPart (F y)=stdPart (F x))
    (hxy:0≤ mk ((x-y)/d)) (hF:0≤ mk ((F x-F y)/d)):
    stdPart ((F x-F y)/d)=stdPart (F x)*stdPart ((x-y)/d) := by
  have h₁:F y*((x-y)/d)≤(F x-F y)/d := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (exp_lower h _ _) hd.le
  have h₂:(F x-F y)/d≤F x*((x-y)/d) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [exp_lower h y x]) hd.le
  have hl := stdPart_monotoneOn (show 0≤ mk (F y*((x-y)/d)) from add_nonneg hy hxy) hF h₁
  have hu := stdPart_monotoneOn hF (show 0≤ mk (F x*((x-y)/d)) from add_nonneg hx hxy) h₂
  rw [stdPart_mul hy hxy,he] at hl
  rw [stdPart_mul hx hxy] at hu
  exact le_antisymm hu hl
theorem unique_regular (h:TarskiDC.ExpLaws F) (g:Fin l→Fin n) (P:Equations n l)
    (z w:Coordinates n l→K) (hz:∀i,0≤ mk (z i)) (hw:∀i,0≤ mk (w i))
    (he:stdPart∘w=stdPart∘z)
    (ez:∀i,z (.inr i)=F (z (.inl (g i))))
    (ew:∀i,w (.inr i)=F (w (.inl (g i))))
    (pz:∀i,aeval z (P i)=0) (pw:∀i,aeval w (P i)=0)
    (hr:(expJac g P (stdPart∘z)).det≠0):z=w := by
  classical
  by_contra hne
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i↦ |z i-w i|)
    ⟨k,Finset.mem_univ _⟩
  let d := |z j-w j|
  have hd:0<d := (abs_pos.mpr (sub_ne_zero.mpr hk)).trans_le (hj k (Finset.mem_univ _))
  have hf (i):0≤ mk ((z i-w i)/d) := by
    have hb: |(z i-w i)/d| ≤1 := by
      rw [abs_div,abs_of_pos hd,div_le_one hd]
      exact hj i (Finset.mem_univ _)
    exact (le_min (show 0≤ mk (-1:K) by simp) (show 0≤ mk (1:K) by simp)).trans
      (min_le_mk_of_le_of_le (abs_le.mp hb).1 (abs_le.mp hb).2)
  let v := fun i↦stdPart ((z i-w i)/d)
  have hv:∀i,v i=0 := by
    apply kernel_expJac g P (stdPart∘z) hr
    · intro i
      have hs := congrFun he (.inr i)
      have hl := hz (.inr i)
      have ht := hw (.inr i)
      have hm := hf (.inr i)
      simp only [v,smul_eq_mul,Function.comp_apply,ez,ew] at hs hl ht hm ⊢
      exact fd_exp h hd hl ht hs (hf _) hm
    · intro i
      have hh := (fd_poly z w d hz hw he hf (P i)).2
      rw [pz,pw,sub_zero,zero_div,stdPart_zero] at hh
      exact hh.symm
  have hvj := hv j
  have hn:z j-w j≠0 := abs_pos.mp hd
  rcases lt_or_gt_of_ne hn with hs | hs
  · unfold v d at hvj
    rw [abs_of_neg hs,div_neg_eq_neg_div,div_self hn,stdPart_neg,stdPart_one] at hvj
    exact (by norm_num:(-1:ℝ)≠0) hvj
  · simp [v,d,abs_of_pos hs,div_self hn] at hvj
end TarskiLift
end
end
-- Module GeneralJac
section
noncomputable section
namespace TarskiDC.Reg
open TarskiLift MvPolynomial
abbrev Poly (M:Type) [Field M] (n:ℕ) := MvPolynomial (Coordinates n n) M
variable {M N:Type} [Field M] [Field N] {n:ℕ}
def Deriv [LinearOrder N] (g:N→N) (x b:N):Prop :=
  ∀ε:N,0<ε→∃δ:N,0<δ∧
    ∀y:N,|y-x| <δ→ |g y-g x-b*(y-x)| ≤ε* |y-x|
def gradPoly (p:Poly M n) (j:Fin n):Poly M n :=
  pderiv (.inl j) p+pderiv (.inr j) p*X (.inr j)
def detPoly (P:Fin n→Poly M n):Poly M n :=
  (Matrix.of fun i=>gradPoly (P i)).det
def D (P:Fin n→Poly M n) (k:Fin n) (p:Poly M n):Poly M n :=
  detPoly (Function.update P k p)
variable (f:M →+* N) (d:N→N)
def ev (p:Poly M n) (x:Fin n→N):N := eval₂ f (graph d id x) p
def grad (p:Poly M n) (x:Fin n→N) (j:Fin n):N :=
  ev f d (pderiv (.inl j) p) x+ev f d (pderiv (.inr j) p) x*d (x j)
def jac (P:Fin n→Poly M n) (x:Fin n→N):Matrix (Fin n) (Fin n) N :=
  Matrix.of fun i=>grad f d (P i) x
@[simp] theorem ev_coord (i:Fin n) (x:Fin n→N):
    ev f d (X (.inl i)) x=x i := by simp [ev,graph]
@[simp] theorem ev_exp (i:Fin n) (x:Fin n→N):
    ev f d (X (.inr i)) x=d (x i) := by simp [ev,graph]
theorem ev_detPoly (P:Fin n→Poly M n) (x:Fin n→N):
    ev f d (detPoly P) x=(jac f d P x).det := by
  change eval₂Hom f (graph d id x) _=_
  unfold detPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [jac,gradPoly,grad,ev,graph]
theorem jac_replace (P:Fin n→Poly M n) (x:Fin n→N) (k:Fin n) (p:Poly M n):
    jac f d (Function.update P k p) x=(jac f d P x).updateRow k (grad f d p x) := by
  ext i j
  by_cases hi:i=k
  · subst i
    simp [jac]
  · simp [jac,Function.update_of_ne hi,Matrix.updateRow_ne hi]
theorem grad_coord (x:Fin n→N) (i:Fin n):
    grad f d (X (.inl i)) x=Pi.single i 1 := by
  funext j
  by_cases h:i=j<;>simp [grad,ev,Pi.single_apply,eq_comm,h]
theorem jac_coord (x:Fin n→N):
    jac f d (fun i=>X (.inl i)) x=1 := by
  ext i j
  simp [jac,grad_coord,Pi.single_apply,Matrix.one_apply,eq_comm]
theorem ev_D (P:Fin n→Poly M n) (k:Fin n) (p:Poly M n) (x:Fin n→N):
    ev f d (D P k p) x=∑j,grad f d p x j*(jac f d P x).adjugate j k := by
  unfold D
  rw [ev_detPoly,jac_replace,←Matrix.cramer_transpose_apply,
    Matrix.cramer_eq_adjugate_mulVec,←Matrix.adjugate_transpose]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
theorem ev_D_div (P:Fin n→Poly M n) (k:Fin n) (p:Poly M n) (x:Fin n→N):
    ev f d (D P k p) x/(jac f d P x).det=
      ∑j,grad f d p x j*((jac f d P x).adjugate j k/(jac f d P x).det) := by
  simp only [ev_D,Finset.sum_div,mul_div_assoc]
end TarskiDC.Reg
end
end
-- Module Secant
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology
namespace TarskiDC.Reg
variable {M K:Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {n:ℕ} {e:K→K}
theorem exp_cont (h:ExpLaws e):Continuous e := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_monotoneOn_of_image_mem_nhds (s := Set.univ)
    (h.inc.monotone.monotoneOn _) Filter.univ_mem
  apply Filter.mem_of_superset (Ioi_mem_nhds (h.pos x))
  exact fun y hy=>by obtain ⟨z,hz⟩ := h.onto y hy;exact ⟨z,trivial,hz⟩
def slope (e:K→K) (z:K×K) :=
  if z.1=z.2 then e z.1 else (e z.1-e z.2)/(z.1-z.2)
omit [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem slope_diff (e:K→K) (x y:K):
    slope e (x,y)*(x-y)=e x-e y := by
  by_cases h:x=y
  · simp [h]
  · simp [slope,h,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
theorem slope_cont (h:ExpLaws e):Continuous (slope e) := by
  have he := exp_cont h
  have hb (x y:K) (hxy:y<x):
      e y≤(e x-e y)/(x-y)∧(e x-e y)/(x-y)≤e x := by
    refine ⟨(le_div_iff₀ (sub_pos.mpr hxy)).mpr (exp_lower h x y),?_⟩
    apply (div_le_iff₀ (sub_pos.mpr hxy)).mpr
    linarith only [exp_lower h y x]
  have bound (z:K×K):
      min (e z.1) (e z.2)≤ slope e z∧slope e z≤ max (e z.1) (e z.2) := by
    rcases lt_trichotomy z.1 z.2 with a|a|a
    · rw [slope,if_neg a.ne,min_eq_left (h.inc a).le,max_eq_right (h.inc a).le,
        ←neg_div_neg_eq,neg_sub,neg_sub]
      exact hb _ _ a
    · simp [slope,a]
    · rw [slope,if_neg a.ne',min_eq_right (h.inc a).le,max_eq_left (h.inc a).le]
      exact hb _ _ a
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  by_cases hxy:x=y
  · subst y
    have lo := ((he.comp continuous_fst).min (he.comp continuous_snd)).tendsto (x,x)
    have hi := ((he.comp continuous_fst).max (he.comp continuous_snd)).tendsto (x,x)
    simp only [Function.comp_apply,min_self,max_self] at lo hi
    change Tendsto _ _ (𝓝 (slope e (x,x)))
    rw [show slope e (x,x)=e x by simp [slope] ]
    exact lo.squeeze hi (fun z=>(bound z).1) (fun z=>(bound z).2)
  · have ne:(x:K)-y≠0 := sub_ne_zero.mpr hxy
    have hd:ContinuousAt (fun z:K×K=>(e z.1-e z.2)/(z.1-z.2)) (x,y) :=
      ((he.comp continuous_fst).continuousAt.sub (he.comp continuous_snd).continuousAt).div
        (continuous_fst.continuousAt.sub continuous_snd.continuousAt) ne
    apply hd.congr
    filter_upwards [(continuous_fst.sub continuous_snd).continuousAt.eventually_ne ne] with z hz
    simp [slope,sub_ne_zero.mp hz]
variable (f:M →+* K)
theorem cont_eval (h:ExpLaws e) (p:Poly M n):Continuous (fun x=>ev f e p x) := by
  induction p using MvPolynomial.induction_on with
  | C c=>simpa [ev] using (continuous_const (X := Fin n→K) (y := f c))
  | add p q hp hq=>simp only [ev,eval₂_add];exact hp.add hq
  | mul_X p j hp=>
    have hc:Continuous (fun x:Fin n→K=>graph e id x j) := by
      rcases j with i|i
      · exact continuous_apply _
      · exact (exp_cont h).comp (continuous_apply i)
    simp only [ev,eval₂_mul,eval₂_X];exact hp.mul hc
theorem secants (h:ExpLaws e) (p:Poly M n):
    ∃c:(Fin n→K)×(Fin n→K)→Fin n→K,Continuous c∧
      (∀x,c (x,x)=grad f e p x)∧
      ∀x y,ev f e p x-ev f e p y=∑j,c (x,y) j*(x j-y j) := by
  classical
  have coord (i:Coordinates n n):
      ∃c:(Fin n→K)×(Fin n→K)→Fin n→K,Continuous c∧
        (∀x,c (x,x)=grad f e (X i:Poly M n) x)∧
        ∀x y,graph e id x i-graph e id y i=∑j,c (x,y) j*(x j-y j) := by
    rcases i with i|i
    · refine ⟨fun _=>Pi.single i 1,continuous_const,fun x=>(grad_coord _ _ _ _).symm,?_⟩
      intro x y
      simp [Pi.single_apply,ite_mul,graph]
    · refine ⟨fun z=>Pi.single i (slope e (z.1 i,z.2 i)),?_,?_,?_⟩
      · apply continuous_pi
        intro j
        by_cases hji:j=i
        · subst j
          simp only [Pi.single_eq_same]
          exact (slope_cont h).comp (((continuous_apply i).comp continuous_fst).prodMk
            ((continuous_apply i).comp continuous_snd))
        · simp only [Pi.single_eq_of_ne hji]
          exact continuous_const
      · intro x
        funext j
        by_cases hji:j=i
        · subst j;simp [grad,ev,graph,slope]
        · simp [grad,ev,hji,Ne.symm hji]
      · intro x y
        simp [Pi.single_apply,ite_mul,graph,slope_diff]
  induction p using MvPolynomial.induction_on with
  | C c=>
    refine ⟨fun _=>0,continuous_const,fun x=>?_,fun x y=>by simp [ev]⟩
    ext;simp [grad,ev]
  | add p q hp hq=>
    obtain ⟨a,ac,ad,as⟩ := hp
    obtain ⟨b,bc,bd,bs⟩ := hq
    refine ⟨fun z=>a z+b z,ac.add bc,fun x=>?_,fun x y=>?_⟩
    · simp only [ad,bd];ext;simp [grad,ev];ring
    · simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,←as,←bs,ev,eval₂_add]
      ring
  | mul_X p i hp=>
    obtain ⟨a,ac,ad,as⟩ := hp
    obtain ⟨b,bc,bd,bs⟩ := coord i
    have hi:Continuous (fun x:Fin n→K=>graph e id x i) := by
      simpa [ev] using cont_eval f h (X i:Poly M n)
    refine ⟨fun z=>graph e id z.1 i•a z+ev f e p z.2•b z,
      ((hi.comp continuous_fst).smul ac).add (((cont_eval f h p).comp continuous_snd).smul bc),
      fun x=>?_,fun x y=>?_⟩
    · simp only [ad,bd]
      ext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,grad,ev,pderiv_mul,
        eval₂_mul,eval₂_add,eval₂_X]
      ring
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
        ←Finset.mul_sum,←as,←bs,ev,eval₂_mul,eval₂_X]
      ring
theorem secant_matrix (h:ExpLaws e) (P:Fin n→Poly M n):
    ∃A:(Fin n→K)×(Fin n→K)→Matrix (Fin n) (Fin n) K,
      Continuous A∧(∀x,A (x,x)=jac f e P x)∧
      ∀x y,(fun i=>ev f e (P i) x-ev f e (P i) y)=(A (x,y)).mulVec (x-y) := by
  choose c hc hd hs using fun i=>secants f h (P i)
  refine ⟨fun z=>Matrix.of fun i=>c i z,?_,?_,?_⟩
  · exact continuous_matrix fun i j=>(continuous_apply j).comp (hc i)
  · intro x
    ext i j
    exact congrFun (hd i x) j
  · intro x y
    funext i
    exact hs i x y
end TarskiDC.Reg
end
end
-- Module Estimate
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K:Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {n:ℕ} {e:K→K}
theorem interval_small {P:K→Prop} {x:K} (h: ∀ᶠ y in 𝓝 x,P y):
    ∃r:K,0<r∧∀y:K,|y-x| ≤r→P y := by
  obtain ⟨l,u,⟨hl,hu⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  refine ⟨min (x-l) (u-x)/2,half_pos (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)),?_⟩
  intro y hy
  apply he
  have a := min_le_left (x-l) (u-x)
  have b := min_le_right (x-l) (u-x)
  rw [abs_le] at hy
  constructor<;>linarith
theorem cube_small {P:(Fin n→K)×(Fin n→K)→Prop} {x:Fin n→K}
    (h: ∀ᶠ z in 𝓝 (x,x),P z):
    ∃r:K,0<r∧∀z∈cube x r,∀w∈cube x r,P (z,w) := by
  by_contra! hn
  choose! z hz w hw hb using hn
  have tends (g:K→Fin n→K) (hg:∀t,0<t→ g t∈cube x t):
      Tendsto g (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ht:Tendsto (fun t:K=>t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have lo:Tendsto (fun t=>x i-t) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).sub ht
    have hi:Tendsto (fun t=>x i+t) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa using (tendsto_const_nhds (x := x i)).add ht
    apply lo.squeeze' hi
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      linarith only [(abs_le.mp (hg t ht' i)).1]
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      linarith only [(abs_le.mp (hg t ht' i)).2]
  have he: ∀ᶠ t:K in 𝓝[>] 0,0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp⟩ := (he.and (((tends z hz).prodMk_nhds (tends w hw)).eventually h)).exists
  exact hb t ht hp
abbrev Square (K:Type) (n:ℕ) := Matrix (Fin n) (Fin n) K
omit [TopologicalSpace K] [OrderTopology K] in
theorem small_mulVec {H:Square K n} (hn:0<n)
    (hm:∀i j,|H i j| <1/(2*(n:K))) {z:Fin n→K} {d:K}
    (_hd:0≤d) (hz:∀i,|z i| ≤d) (i:Fin n):
    |H.mulVec z i| ≤d/2 := by
  have hn':(0:K)<n := by exact_mod_cast hn
  change |∑j,H i j*z j| ≤d/2
  calc
    _≤∑j,|H i j*z j| := Finset.abs_sum_le_sum_abs _ _
    _≤∑_j:Fin n,(1/(2*(n:K)))*d := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hm i j).le (hz j) (abs_nonneg _) (by positivity)
    _=d/2 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
def systemAt (f:M →+* K) (e:K→K) (P:Fin n→Poly M n) (x:Fin n→K) :=
  fun i=>ev f e (P i) x
def Estimate (F:(Fin n→K)→Fin n→K) (B:Square K n) (x:Fin n→K) (r:K):Prop :=
  ∀z∈cube x r,∀w∈cube x r,∀d:K,0≤d→
    (∀i,|z i-w i| ≤d)→∀i,|(z-w-B.mulVec (F z-F w)) i| ≤d/2
theorem inverse_estimate (f:M →+* K) (he:ExpLaws e) (P:Fin n→Poly M n)
    (x:Fin n→K) (hn:0<n) (hr:(jac f e P x).det≠0):
    ∃r:K,0<r∧Estimate (systemAt f e P) (jac f e P x)⁻¹ x r∧
      ∀z∈cube x r,(jac f e P z).det≠0 := by
  obtain ⟨A,ha,hd,hs⟩ := secant_matrix f he P
  let B := (jac f e P x)⁻¹
  let H := fun p=>(1:Square K n)-B*A p
  have hc:Continuous H := continuous_const.sub (continuous_const.matrix_mul ha)
  have heq:H (x,x)=0 := by
    simp only [H,B,hd,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr),sub_self]
  have hn':(0:K)<n := by exact_mod_cast hn
  have hsmall: ∀ᶠ p in 𝓝 (x,x),(A p).det≠0∧
      ∀i j,|H p i j| <1/(2*(n:K)) := by
    apply Eventually.and
    · exact ha.matrix_det.continuousAt.eventually_ne (by rw [hd];exact hr)
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    apply (tendsto_order.mp ((hc.matrix_elem i j).abs.tendsto (x,x))).2
    rw [heq,Matrix.zero_apply,abs_zero]
    positivity
  obtain ⟨r,rp,h⟩ := cube_small hsmall
  refine ⟨r,rp,?_,fun z hz=>hd z▸(h z hz z hz).1⟩
  intro z hz w hw d hd' hwz i
  have hv := small_mulVec (z := z-w) hn (h z hz w hw).2 hd' hwz i
  rw [show systemAt f e P z-systemAt f e P w=_ from hs z w]
  simpa only [H,B,sub_mulVec,one_mulVec,mulVec_mulVec] using hv
end TarskiDC.Reg
end
end
-- Module Nested
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology
namespace TarskiDC.Nested
open TarskiDC.Defs
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    {n:ℕ} {S:K→Set (Fin n→K)} {lo hi:Fin n→K}
abbrev Family (S:K→Set (Fin n→K)) :=
  (Set.univ:Set K).Definable L
    {v:Fin 1⊕Fin n→K | v∘Sum.inr∈S (v (.inl 0))}
def narrow (S:K→Set (Fin n→K)) (s:Finset (Fin n)) (a:Fin n→K)
    (t:K):Set (Fin n→K) :=
  {x | x∈S t∧∀i: ↥s,|x i-a i| ≤t}
def cut (S:K→Set (Fin n→K)) (i:Fin n):Set K :=
  {b | ∃t:K,0<t∧∀x∈S t,b≤x i}
theorem narrow_def (ha:Agrees K) (hs:Family S)
    (s:Finset (Fin n)) (a:Fin n→K):Family (narrow S s a) := by
  apply conj hs
  apply allIdx
  intro i
  exact absle ha (sub ha (var (Sum.inr i.val)) (const (a i))) (var (Sum.inl 0))
theorem cut_def (ha:Agrees K) (hs:Family S) (i:Fin n):
    (Set.univ:Set K).Definable₁ L (cut S i) := by
  let p (v t:Fin 1→K) := 0<t 0∧∀x∈S (t 0),v 0≤x i
  have hp:D fun v:Fin 1→K=>∃t,p v t := by
    apply someVec p
    apply conj
    · simpa only [D,Set.compl_ofPred,not_le,Function.comp_apply] using
        (le ha (var (Sum.inr (0:Fin 1):Fin 1⊕Fin 1)) (const 0)).compl
    · apply allVec (fun (v:(Fin 1⊕Fin 1)→K) x=>x∈S (v (.inr 0))→
        v (.inl 0)≤x i)
      apply impl
      · exact hs.preimage_comp
          (Sum.map (Sum.inr:Fin 1→Fin 1⊕Fin 1) (id:Fin n→Fin n))
      · exact le ha (var (Sum.inl (Sum.inl 0):(Fin 1⊕Fin 1)⊕Fin n))
          (var (Sum.inr i:(Fin 1⊕Fin 1)⊕Fin n))
  unfold Set.Definable₁
  unfold D at hp
  convert hp using 1
  ext v
  exact ⟨fun ⟨t,ht⟩=>⟨fun _=>t,ht⟩,fun ⟨t,ht⟩=>⟨t 0,ht⟩⟩
variable (ha:Agrees K) (dc:DC K) (hs:Family S)
    (hne:∀t:K,0<t→(S t).Nonempty)
    (hmono:∀u t:K,0<u→u≤t→S u⊆S t)
    (hbox:∀t:K,0<t→∀x∈S t,∀i,lo i≤x i∧x i≤hi i)
include ha dc hs hne hmono hbox
theorem tighten (s:Finset (Fin n)):
    ∃a:Fin n→K,∀t:K,0<t→(narrow S s a t).Nonempty := by
  induction s using Finset.induction_on with
  | empty=>
    refine ⟨0,fun t ht=>?_⟩
    obtain ⟨x,hx⟩ := hne t ht
    exact ⟨x,hx,fun i=>False.elim (Finset.notMem_empty i.val i.property)⟩
  | @insert i s his ih=>
    obtain ⟨a,hnear⟩ := ih
    have hlow:lo i∈cut (narrow S s a) i :=
      ⟨1,one_pos,fun x hx=>(hbox 1 one_pos x hx.1 i).1⟩
    have hhigh:hi i∈upperBounds (cut (narrow S s a) i) := by
      rintro b ⟨t,ht,hb⟩
      obtain ⟨x,hx⟩ := hnear t ht
      exact (hb x hx).trans (hbox t ht x hx.1 i).2
    obtain ⟨b,hb⟩ := definable_lub ha dc (cut_def ha (narrow_def ha hs s a) i)
      ⟨_,hlow⟩ ⟨_,hhigh⟩
    refine ⟨Function.update a i b,fun t ht=>?_⟩
    have hlt:∃c∈cut (narrow S s a) i,b-t<c := by
      by_contra! h
      exact (sub_lt_self b ht).not_ge (hb.2 h)
    obtain ⟨c,⟨r,hr,hc⟩,hbc⟩ := hlt
    let u := min r t
    have hu:0<u := lt_min hr ht
    have hur:u≤r := min_le_left _ _
    have hut:u≤t := min_le_right _ _
    have hsmall:∃x∈narrow S s a u,x i<b+t := by
      by_contra! h
      exact (lt_add_of_pos_right b ht).not_ge (hb.1 ⟨u,hu,h⟩)
    obtain ⟨x,hx,hxi⟩ := hsmall
    have hcx := hc x ⟨hmono u r hu hur hx.1,fun j=>(hx.2 j).trans hur⟩
    refine ⟨x,hmono u t hu hut hx.1,?_⟩
    rintro ⟨j,hj⟩
    change |x j-Function.update a i b j| ≤t
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [Function.update_self,abs_le]
      constructor<;>linarith only [hbc,hcx,hxi]
    · rw [Function.update_of_ne (show j≠i from fun he=>his (he▸h))]
      exact (hx.2 ⟨j,h⟩).trans hut
theorem cluster:
    ∃a:Fin n→K,∀t:K,0<t→∃x∈S t,∀i,|x i-a i| ≤t := by
  obtain ⟨a,h⟩ := tighten ha dc hs hne hmono hbox Finset.univ
  refine ⟨a,fun t ht=>?_⟩
  obtain ⟨x,hx⟩ := h t ht
  exact ⟨x,hx.1,fun i=>hx.2 ⟨i,Finset.mem_univ i⟩⟩
theorem intersection [TopologicalSpace K] [OrderTopology K]
    (hclosed:∀t:K,0<t→IsClosed (S t)):
    ∃a:Fin n→K,∀t:K,0<t→a∈S t := by
  obtain ⟨a,h⟩ := cluster ha dc hs hne hmono hbox
  choose! x hx hxa using h
  have hlim:Tendsto x (𝓝[>] (0:K)) (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with t ht
      linarith only [ht.2,(abs_le.mp (hxa t ht.1 i)).1]
    · intro b hb
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with t ht
      linarith only [ht.2,(abs_le.mp (hxa t ht.1 i)).2]
  refine ⟨a,fun t ht=>(hclosed t ht).mem_of_tendsto hlim ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht] with u hu
  exact hmono u t hu.1 hu.2.le (hx u hu.1)
end TarskiDC.Nested
end
end
-- Module Extreme
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3
namespace TarskiDC.Extreme
open TarskiDC.Defs TarskiDC.Nested
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    {n:ℕ} {S:Set (Fin n→K)} {lo hi:Fin n→K} {f:(Fin n→K)→K}
def level (S:Set (Fin n→K)) (f:(Fin n→K)→K) (r:K):
    Set (Fin n→K) := {x | x∈S∧f x≤r}
theorem level_def (ha:Agrees K) (hs:(Set.univ:Set K).Definable L S)
    (hf:(Set.univ:Set K).DefinableFun L f):Family (level S f) := by
  apply conj (hs.preimage_comp (Sum.inr:Fin n→Fin 1⊕Fin n))
  let F (v:Fin 1⊕Fin n→K):Fin 2→K := ![f (v∘Sum.inr),v (.inl 0)]
  have hF:(Set.univ:Set K).DefinableMap L F := by
    intro i
    fin_cases i
    · exact hf.comp (g := fun v:Fin 1⊕Fin n→K=>v∘Sum.inr)
        (fun i=>Set.DefinableFun.proj L (i := Sum.inr i))
    · exact Set.DefinableFun.proj L (i := Sum.inl 0)
  exact (le ha (var (0:Fin 2)) (var (1:Fin 2))).preimage_map hF
theorem lower_def (ha:Agrees K) (hd:Family (level S f)):
    (Set.univ:Set K).Definable₁ L (lowerBounds (f '' S)) := by
  let p (b:Fin 1→K) (v:Fin 1⊕Fin n→K) :=
    v∘Sum.inr∈level S f (v (.inl 0))→b 0≤v (.inl 0)
  have h:D fun b=>∀v,p b v := by
    apply allVec p
    apply impl
    · exact hd.preimage_comp (Sum.inr:Fin 1⊕Fin n→Fin 1⊕(Fin 1⊕Fin n))
    · exact le ha (var (Sum.inl 0:Fin 1⊕(Fin 1⊕Fin n)))
        (var (Sum.inr (Sum.inl 0)))
  unfold Set.Definable₁
  unfold D at h
  convert h using 1
  ext b
  constructor
  · intro hb v hv
    exact (hb (Set.mem_image_of_mem f hv.1)).trans hv.2
  · rintro h _ ⟨x,hx,rfl⟩
    exact h (Sum.elim (fun _=>f x) x) ⟨hx,le_rfl⟩
def below (S:Set (Fin n→K)) (f:(Fin n→K)→K) (t:K):
    Set (Fin n→K) := {x | ∃r:Fin 1→K,r 0*t≤ -1∧x∈level S f (r 0)}
theorem below_def (ha:Agrees K) (hd:Family (level S f)):Family (below S f) := by
  apply someVec (fun (v:Fin 1⊕Fin n→K) (r:Fin 1→K)=>
    r 0*v (.inl 0)≤ -1∧v∘Sum.inr∈level S f (r 0))
  apply conj
  · exact le ha (mul ha (var (Sum.inr 0:(Fin 1⊕Fin n)⊕Fin 1))
      (var (Sum.inl (Sum.inl 0)))) (const (-1))
  · exact hd.preimage_comp (Sum.elim (Sum.inr:Fin 1→(Fin 1⊕Fin n)⊕Fin 1)
      (fun i=>Sum.inl (Sum.inr i)))
omit [L.Structure K] in
theorem below_eq {t:K} (ht:0<t):below S f t=level S f (-1/t) := by
  ext x
  constructor
  · rintro ⟨r,hr,hx,h⟩
    exact ⟨hx,h.trans ((le_div_iff₀ ht).mpr hr)⟩
  · intro hx
    exact ⟨fun _=> -1/t,(le_div_iff₀ ht).mp le_rfl,hx⟩
theorem shift_def (ha:Agrees K) (hd:Family (level S f)) (b:K):
    Family (fun t=>level S f (b+t)) := by
  let F (v:Fin 1⊕Fin n→K):Fin 1⊕Fin n→K :=
    Sum.elim (fun _=>b+v (.inl 0)) (v∘Sum.inr)
  have hF:(Set.univ:Set K).DefinableMap L F := by
    rintro (i|i)
    · exact Set.TermDefinable.definable_tupleGraph _ _
        (add ha (const b) (var (Sum.inl 0:Fin 1⊕Fin n)))
    · exact Set.DefinableFun.proj L (i := Sum.inr i)
  exact hd.preimage_map hF
theorem neg_def (ha:Agrees K) (hf:(Set.univ:Set K).DefinableFun L f):
    (Set.univ:Set K).DefinableFun L (fun x=> -f x) := by
  have hneg:(Set.univ:Set K).DefinableFun L (fun v:Fin 1→K=> -v 0) :=
    Set.TermDefinable.definable_tupleGraph _ _ (neg ha (var 0))
  exact hneg.comp (g := fun x (_:Fin 1)=>f x) (fun _=>hf)
variable [TopologicalSpace K] [OrderTopology K] (ha:Agrees K) (dc:DC K)
    (hbox:∀x∈S,∀i,lo i≤x i∧x i≤hi i)
include ha dc hbox in
theorem bounded_below (hd:Family (level S f)) (hc:∀r,IsClosed (level S f r)):
    BddBelow (f '' S) := by
  by_contra h
  have hne (t:K) (ht:0<t):(below S f t).Nonempty := by
    rw [below_eq ht]
    obtain ⟨_,⟨x,hx,rfl⟩,hlt⟩ := not_bddBelow_iff.mp h (-1/t)
    exact ⟨x,hx,hlt.le⟩
  have hm (u t:K) (hu:0<u) (hut:u≤t):below S f u⊆below S f t := by
    have ht := hu.trans_le hut
    rw [below_eq hu,below_eq ht]
    have hle: -1/u≤ -1/t := by
      simpa only [neg_div,one_div] using neg_le_neg ((inv_le_inv₀ ht hu).mpr hut)
    exact fun _ hx=>⟨hx.1,hx.2.trans hle⟩
  obtain ⟨x,hx⟩ := intersection ha dc (below_def ha hd) hne hm
    (fun t ht y hy=>hbox y ((below_eq ht)▸hy:y∈level S f (-1/t)).1)
    (fun t ht=>by rw [below_eq ht];exact hc _)
  have hp:0< |f x| +1 := by positivity
  have hp' := inv_pos.mpr hp
  have hz := hx _ hp'
  rw [below_eq hp'] at hz
  have bad := hz.2
  rw [div_inv_eq_mul,neg_one_mul] at bad
  linarith only [bad,neg_le_abs (f x)]
include ha dc hbox in
theorem minimum_sublevels (hne:S.Nonempty) (hd:Family (level S f))
    (hc:∀r,IsClosed (level S f r)):
    ∃a∈S,∀x∈S,f a≤f x := by
  obtain ⟨b,hb⟩ := definable_lub ha dc (lower_def ha hd)
    (bounded_below ha dc hbox hd hc) (hne.image f).bddAbove_lowerBounds
  have hg := isLUB_lowerBounds.mp hb
  have hex (t:K) (ht:0<t):(level S f (b+t)).Nonempty := by
    obtain ⟨_,⟨x,hx,rfl⟩,_,hlt⟩ := hg.exists_between (lt_add_of_pos_right b ht)
    exact ⟨x,hx,hlt.le⟩
  obtain ⟨a,h⟩ := intersection ha dc (shift_def ha hd b) hex
    (fun _ _ _ hut _ hx=>⟨hx.1,hx.2.trans (add_le_add_right hut b)⟩)
    (fun _ _ y hy=>hbox y hy.1) (fun _ _=>hc _)
  refine ⟨a,(h 1 one_pos).1,fun x hx=>le_trans ?_ (hg.1 (Set.mem_image_of_mem f hx))⟩
  by_contra! hlt
  obtain ⟨c,hbc,hca⟩ := exists_between hlt
  linarith only [(h _ (sub_pos.mpr hbc)).2,hca]
include ha dc hbox in
theorem minimum (hne:S.Nonempty) (hs:(Set.univ:Set K).Definable L S)
    (hclosed:IsClosed S) (hf:(Set.univ:Set K).DefinableFun L f)
    (hcont:ContinuousOn f S):
    ∃a∈S,∀x∈S,f a≤f x :=
  minimum_sublevels ha dc hbox hne (level_def ha hs hf)
    (fun _=>hcont.preimage_isClosed_of_isClosed hclosed isClosed_Iic)
include ha dc hbox in
theorem maximum (hne:S.Nonempty) (hs:(Set.univ:Set K).Definable L S)
    (hclosed:IsClosed S) (hf:(Set.univ:Set K).DefinableFun L f)
    (hcont:ContinuousOn f S):
    ∃a∈S,∀x∈S,f x≤f a := by
  obtain ⟨a,hx,h⟩ := minimum ha dc hbox hne hs hclosed (neg_def ha hf) hcont.neg
  exact ⟨a,hx,fun y hy=>neg_le_neg_iff.mp (h y hy)⟩
end TarskiDC.Extreme
end
end
-- Module GeneralLinear
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {N:Type} [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N]
abbrev Unary (g:N→N) :=
  (Set.univ:Set N).DefinableFun L (fun v:Fin 1→N=>g (v 0))
structure ScalarRules (N:Type) [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N]:Prop where
  cont:∀{g:N→N} {x b:N},Deriv g x b→ ContinuousAt g x
  min:∀{g:N→N} {x b:N},Deriv g x b→IsLocalMin g x→b=0
  mean:∀{g dg:N→N} {a c:N},Unary g→a<c→
    (∀x∈Set.Icc a c,Deriv g x (dg x))→
      ∃x∈Set.Ioo a c,g c-g a=dg x*(c-a)
omit [L.Structure N] in
theorem symm_interval {p:N→Prop} (h: ∀ᶠ t in 𝓝 (0:N),p t):
    ∃r:N,0<r∧∀t∈Set.Icc (-r) r,p t := by
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨r,hr,hu⟩ := exists_between (lt_min (neg_pos.mpr ha) hb)
  refine ⟨r,hr,fun t ht=>hab ?_⟩
  constructor
  · linarith only [ht.1,(lt_min_iff.mp hu).1]
  · exact ht.2.trans_lt (lt_min_iff.mp hu).2
theorem abs_max (ha:Agrees N) (dc:DC N) {g:N→N} (hg:Unary g) {r:N}
    (hr:0<r) (hc:∀t∈Set.Icc (-r) r,ContinuousAt g t):
    ∃t∈Set.Icc (-r) r,∀y∈Set.Icc (-r) r,|g y| ≤ |g t| := by
  let S:Set (Fin 1→N) := {x | |x 0| ≤r}
  have hs:(Set.univ:Set N).Definable L S := Defs.absle ha (Defs.var 0) (Defs.const r)
  have hbox:∀x∈S,∀i:Fin 1, -r≤x i∧x i≤r := by
    intro x hx i
    rw [Subsingleton.elim i 0]
    exact abs_le.mp hx
  have hne:S.Nonempty := ⟨0,by simpa [S] using hr.le⟩
  have hcl:IsClosed S := isClosed_le (continuous_apply 0).abs continuous_const
  have hcont:ContinuousOn (fun x:Fin 1→N=>g (x 0)) S :=
    fun x hx=>((hc (x 0) (hbox x hx 0)).comp (f := fun v:Fin 1→N=>v 0) (continuous_apply 0).continuousAt).continuousWithinAt
  obtain ⟨a,ha',hmin⟩ := Extreme.minimum ha dc hbox hne hs hcl hg hcont
  obtain ⟨b,hb',hmax⟩ := Extreme.maximum ha dc hbox hne hs hcl hg hcont
  have bound (y:N) (hy:y∈Set.Icc (-r) r):
      |g y| ≤ max |g (a 0)| |g (b 0)| := by
    have h:(fun _:Fin 1=>y)∈S := abs_le.mpr hy
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans (hmin _ h)),(hmax _ h).trans ((le_abs_self _).trans
        (le_max_right _ _))⟩
  rcases le_total |g (a 0)| |g (b 0)| with he|he
  · exact ⟨b 0,hbox b hb' 0,fun y hy=>(bound y hy).trans (max_le he le_rfl)⟩
  · exact ⟨a 0,hbox a ha' 0,fun y hy=>(bound y hy).trans (max_le le_rfl he)⟩
theorem mean_zero (R:ScalarRules N) {g dg:N→N} (hg:Unary g) (hg0:g 0=0)
    {r:N} (hr:0<r) (hd:∀t∈Set.Icc (-r) r,Deriv g t (dg t))
    (t:N) (ht:t∈Set.Icc (-r) r):
    ∃z∈Set.Icc (-r) r,g t=dg z*t := by
  have hz:0∈Set.Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  rcases lt_trichotomy t 0 with h|h|h
  · obtain ⟨z,htz,e⟩ := R.mean (dg := dg) hg h (fun x hx=>hd x
      ⟨ht.1.trans hx.1,hx.2.trans hz.2⟩)
    refine ⟨z,⟨ht.1.trans htz.1.le,htz.2.le.trans hz.2⟩,?_⟩
    rw [hg0,zero_sub,zero_sub,mul_neg] at e
    exact neg_inj.mp e
  · exact ⟨0,hz,by simp [h,hg0]⟩
  · obtain ⟨z,htz,e⟩ := R.mean (dg := dg) hg h (fun x hx=>hd x
      ⟨hz.1.trans hx.1,hx.2.trans ht.2⟩)
    exact ⟨z,⟨hz.1.trans htz.1.le,htz.2.le.trans ht.2⟩,by simpa [hg0] using e⟩
variable {m:ℕ}
theorem linear_zero (ha:Agrees N) (dc:DC N) (R:ScalarRules N)
    (u:Fin m→N→N) (B:Fin m→Fin m→N→N)
    (hud:∀i,Unary (u i)) (hu0:∀i,u i 0=0)
    (hc:∀i j,ContinuousAt (B i j) 0)
    (hd: ∀ᶠ t in 𝓝 (0:N),∀i,Deriv (u i) t (∑j,B i j t*u j t)):
    ∀ᶠ t in 𝓝 (0:N),∀i,u i t=0 := by
  let C:N := (∑i,∑j,|B i j 0|)+1
  have hC:0<C := by unfold C;positivity
  have hclose: ∀ᶠ t in 𝓝 (0:N),∀i j,|B i j t| <C := by
    refine eventually_all.mpr fun i=>eventually_all.mpr fun j=>?_
    have h1: |B i j 0| ≤∑k,|B i k 0| :=
      Finset.single_le_sum (f := fun k=> |B i k 0|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)
    have h2:(∑k,|B i k 0|)≤∑l,∑k,|B l k 0| :=
      Finset.single_le_sum (f := fun l=>∑k,|B l k 0|) (fun _ _=>by positivity)
        (Finset.mem_univ i)
    exact (hc i j).abs.eventually (gt_mem_nhds ((h1.trans h2).trans_lt
      (lt_add_of_pos_right _ one_pos)))
  have hs: ∀ᶠ t in 𝓝 (0:N),t*((m:N)*C)<1 :=
    (continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (by simp:(0:N)*((m:N)*C)<1))
  obtain ⟨r,hr,tall⟩ := symm_interval (hd.and (hclose.and hs))
  have hsmall := (tall r ⟨(neg_nonpos.mpr hr.le).trans hr.le,le_rfl⟩).2.2
  choose τ hτ hmax using fun i=>abs_max ha dc (hud i) hr
    (fun t ht=>R.cont ((tall t ht).1 i))
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
  intro j
  by_contra hj
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun k=> |u k (τ k)|)
    ⟨j,Finset.mem_univ j⟩
  let A := |u i (τ i)|
  have hA:0<A :=
    (abs_pos.mpr hj).trans_le ((hmax j t ht).trans (hi j (Finset.mem_univ j)))
  obtain ⟨z,hz,he⟩ := mean_zero R (dg := fun s=>∑k,B i k s*u k s) (hud i) (hu0 i)
    hr (fun s h=>(tall s h).1 i) (τ i) (hτ i)
  have he':A≤r*((m:N)*C)*A := by
    calc
      A= |∑k,B i k z*u k z| * |τ i| := by unfold A;rw [he,abs_mul]
      _≤(∑_:Fin m,C*A)*r := by
        apply mul_le_mul _ (abs_le.mpr (hτ i)) (abs_nonneg _) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro k _
        rw [abs_mul]
        exact mul_le_mul ((tall z hz).2.1 i k).le
          ((hmax k z hz).trans (hi k (Finset.mem_univ k))) (abs_nonneg _) hC.le
      _=_ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  exact (mul_lt_of_lt_one_left hA hsmall).not_ge he'
end TarskiDC.Reg
end
end
-- Module GeneralMinimum
section
noncomputable section
namespace TarskiDC.Reg
open TarskiLift MvPolynomial FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M N:Type} [Field M] [Field N] {n:ℕ}
    (f:M →+* N) (d:N→N) (S:Finset (Poly M n)) (P:Fin n→Poly M n)
def good (x:Fin n→N):Prop :=
  (∀p∈S,ev f d p x=0)∧(jac f d P x).det≠0
def denPoly (P:Fin n→Poly M n) := detPoly P^2
def numPoly (P:Fin n→Poly M n) :=
  1+(∑i:Fin n,(X (.inl i):Poly M n)^2)*denPoly P
def weight (x:Fin n→N):N := ev f d (numPoly P) x/ev f d (denPoly P) x
theorem ev_den (x:Fin n→N):ev f d (denPoly P) x=(jac f d P x).det^2 := by
  rw [←ev_detPoly]
  exact eval₂_pow _ _
theorem ev_num (x:Fin n→N):ev f d (numPoly P) x=
    1+(∑i:Fin n,x i^2)*(jac f d P x).det^2 := by
  rw [←ev_den]
  simp [ev,numPoly,graph]
variable [LinearOrder N] [IsOrderedRing N]
def cap (b:N):Set (Fin n→N) :=
  {x | (∀p∈S,ev f d p x=0)∧ev f d (numPoly P) x≤b*ev f d (denPoly P) x}
theorem cap_iff (b:N) (x:Fin n→N):
    x∈cap f d S P b↔good f d S P x∧weight f d P x≤b := by
  by_cases hx:(jac f d P x).det=0
  · simp [cap,ev_num,ev_den,hx,good,zero_lt_one.not_ge]
  have hp:0<ev f d (denPoly P) x := by rw [ev_den];exact sq_pos_of_ne_zero hx
  simp only [cap,Set.mem_ofPred_eq,good,weight,div_le_iff₀ hp,hx,ne_eq,
    not_false_eq_true,and_true]
theorem cap_box (b:N) (x:Fin n→N) (hx:x∈cap f d S P b) (i:Fin n):
    -(b+1)≤x i∧x i≤b+1 := by
  have hp := sq_pos_of_ne_zero ((cap_iff f d S P b x).mp hx).1.2
  have h := hx.2
  rw [ev_num,ev_den] at h
  have hs:∑j:Fin n,x j^2≤b := by
    apply le_of_mul_le_mul_right _ hp
    exact (le_add_of_nonneg_left zero_le_one).trans h
  have hi:x i^2≤b :=
    (Finset.single_le_sum (f := fun j=>x j^2) (fun _ _=>sq_nonneg _)
      (Finset.mem_univ i)).trans hs
  constructor
  · nlinarith only [hi,sq_nonneg (x i+1),sq_nonneg (x i)]
  · nlinarith only [hi,sq_nonneg (x i-1),sq_nonneg (x i)]
variable [L.Structure N] {α:Type}
theorem ev_term (ha:Agrees N) (p:Poly M n) (u:Fin n→α):
    Defs.Td fun v:α→N=>ev f E p (v∘u) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C r=>simp only [eval₂_C];exact Defs.const _
  | add p q hp hq=>simp only [eval₂_add];exact Defs.add ha hp hq
  | mul_X p i hp=>
    simp only [eval₂_mul,eval₂_X]
    apply Defs.mul ha hp
    cases i with
    | inl i=>exact Defs.var (u i)
    | inr i=>exact Defs.exp (Defs.var (u i))
theorem cap_def (ha:Agrees N) (u:Fin n→α) {b:(α→N)→N} (hb:Defs.Td b):
    Defs.D fun v=>v∘u∈cap f E S P (b v) := by
  apply Defs.conj
  · have hq:Defs.D fun v:α→N=>∀p: ↥S,ev f E p.val (v∘u)=0 := by
      apply Defs.allIdx
      intro p
      simp only [le_antisymm_iff]
      exact Defs.conj (Defs.le ha (ev_term f ha p.val u) (Defs.const 0))
        (Defs.le ha (Defs.const 0) (ev_term f ha p.val u))
    simpa only [Finset.forall_coe] using hq
  · exact Defs.le ha (ev_term f ha (numPoly P) u)
      (Defs.mul ha hb (ev_term f ha (denPoly P) u))
variable [TopologicalSpace N] [OrderTopology N]
omit [L.Structure N] in
theorem ev_cont (hd:Continuous d) (p:Poly M n):Continuous (ev f d p) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C r=>simp only [eval₂_C];exact continuous_const
  | add p q hp hq=>simp only [eval₂_add];exact hp.add hq
  | mul_X p i hp=>
    simp only [eval₂_mul,eval₂_X]
    apply hp.mul
    cases i with
    | inl i=>exact continuous_apply i
    | inr i=>exact hd.comp (continuous_apply i)
omit [L.Structure N] in
theorem cap_closed (hd:Continuous d) (b:N):IsClosed (cap f d S P b) := by
  apply IsClosed.inter (s₁ := {x | ∀p∈S,ev f d p x=0})
    (s₂ := {x | ev f d (numPoly P) x≤b*ev f d (denPoly P) x})
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p=>isClosed_iInter fun _=>
      isClosed_eq (ev_cont f d hd p) continuous_const
  · exact isClosed_le (ev_cont f d hd _) (continuous_const.mul (ev_cont f d hd _))
theorem best (ha:Agrees N) (dc:DC N) (hd:Continuous (E:N→N))
    (k:Fin n) (x:Fin n→N) (hx:good f E S P x):
    ∃a,good f E S P a∧
      (∀y,good f E S P y→weight f E P a≤weight f E P y)∧
      (∀y,good f E S P y→weight f E P y=weight f E P a→a k≤y k) := by
  let b := weight f E P x
  have hne:(cap f E S P b).Nonempty := ⟨x,(cap_iff ..).mpr ⟨hx,le_rfl⟩⟩
  have aux:Extreme.level (cap f E S P b) (weight f E P)=
      fun c=>cap f E S P b∩cap f E S P c := by
    ext c y
    simp only [Extreme.level,Set.mem_ofPred_eq,Set.mem_inter_iff,cap_iff]
    tauto
  have hdef:Nested.Family (Extreme.level (cap f E S P b) (weight f E P)) := by
    rw [aux]
    exact Defs.conj (cap_def f S P ha Sum.inr (Defs.const b))
      (cap_def f S P ha Sum.inr (Defs.var (Sum.inl 0)))
  have hcl:∀r,IsClosed (Extreme.level (cap f E S P b) (weight f E P) r) := by
    rw [aux]
    exact fun r=>(cap_closed f E S P hd b).inter (cap_closed f E S P hd r)
  obtain ⟨z,hz,hmin⟩ := Extreme.minimum_sublevels ha dc (cap_box f E S P b) hne hdef hcl
  obtain ⟨hgz,hzb⟩ := (cap_iff ..).mp hz
  let c := weight f E P z
  have hzmin (y) (hy:good f E S P y):c≤weight f E P y := by
    by_cases h:weight f E P y≤b
    · exact hmin y ((cap_iff ..).mpr ⟨hy,h⟩)
    · exact hzb.trans (le_of_not_ge h)
  have hne':(cap f E S P c).Nonempty := ⟨z,(cap_iff ..).mpr ⟨hgz,le_rfl⟩⟩
  have hd':(Set.univ:Set N).Definable L (cap f E S P c) :=
    cap_def f S P ha id (Defs.const c)
  obtain ⟨a,ha',ham⟩ := Extreme.minimum (f := fun y=>y k) ha dc
    (cap_box f E S P c) hne' hd' (cap_closed f E S P hd c)
    (Set.DefinableFun.proj L) (continuous_apply k).continuousOn
  obtain ⟨hga,hac⟩ := (cap_iff ..).mp ha'
  refine ⟨a,hga,fun y hy=>hac.trans (hzmin y hy),fun y hy h=>?_⟩
  exact ham y ((cap_iff ..).mpr ⟨hy,h.trans_le hac⟩)
end TarskiDC.Reg
end
end
-- Module GeneralMask
section
noncomputable section
namespace TarskiDC.Reg
open TarskiLift MvPolynomial
variable {M N:Type} [Field M] [Field N] {n:ℕ} (s:Fin n→Bool)
def prune:Poly M n →+* Poly M n :=
  eval₂Hom C (Sum.elim (fun i=>X (.inl i)) (fun i=>if s i then X (.inr i) else 0))
def Clean (p:Poly M n):Prop := prune s p=p
@[simp] theorem prune_X (i:Fin n):
    prune (M := M) s (X (.inl i))=X (.inl i) := by simp [prune]
@[simp] theorem prune_Y (i:Fin n):
    prune (M := M) s (X (.inr i))=if s i then X (.inr i) else 0 := by simp [prune]
@[simp] theorem prune_C (a:M):prune s (C a)=C a := by simp [prune]
@[simp] theorem prune_prune (p:Poly M n):prune s (prune s p)=prune s p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i hp=>
    cases i with
    | inl i=>simp [hp]
    | inr i=>cases h:s i<;>simp [h,hp]
theorem clean_all (p:Poly M n):Clean (fun _=>true) p := by
  unfold Clean
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i hp=>cases i<;>simp [hp]
theorem gradPoly_mul (p q:Poly M n) (j:Fin n):
    gradPoly (p*q) j=gradPoly p j*q+p*gradPoly q j := by
  simp only [gradPoly,pderiv_mul]
  ring
theorem gradPoly_add (p q:Poly M n) (j:Fin n):
    gradPoly (p+q) j=gradPoly p j+gradPoly q j := by
  simp only [gradPoly,map_add]
  ring
theorem prune_grad (p:Poly M n) (j:Fin n):
    prune s (gradPoly p j)=gradPoly (prune s p) j := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [gradPoly]
  | add p q hp hq=>simp only [map_add,gradPoly_add,hp,hq]
  | mul_X p i hp=>
    rw [gradPoly_mul,map_add,map_mul,map_mul,hp,map_mul,gradPoly_mul]
    cases i with
    | inl i=>
      by_cases h:i=j<;>simp [gradPoly,h]
    | inr i=>
      by_cases h:i=j
      · subst i
        cases h:s j<;>simp [gradPoly,h]
      · cases he:s i<;>simp [gradPoly,h,he]
theorem clean_det {P:Fin n→Poly M n} (h:∀i,Clean s (P i)):
    Clean s (detPoly P) := by
  unfold Clean detPoly
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change prune s (gradPoly (P i) j)=gradPoly (P i) j
  rw [prune_grad,show prune s (P i)=P i from h i]
theorem clean_update {P:Fin n→Poly M n} {p:Poly M n}
    (h:∀i,Clean s (P i)) (k:Fin n) (hp:Clean s p):
    ∀i,Clean s (Function.update P k p i) := by
  intro i
  by_cases h':i=k
  · simpa [h'] using hp
  · rw [Function.update_of_ne h']
    exact h i
theorem clean_D {P:Fin n→Poly M n} {p:Poly M n} (h:∀i,Clean s (P i))
    (k:Fin n) (hp:Clean s p):Clean s (D P k p) :=
  clean_det s (clean_update s h k hp)
theorem masked_ideal (f:M →+* N) (d:N→N) (P:Fin n→Poly M n)
    (k:Fin n) (a:Fin n→N) (hP:∀i,Clean s (P i))
    (htan:∀p,Clean s p→ev f d p a=0→ev f d (D P k p) a=0):
    ∃(m:ℕ) (q:Fin m→Poly M n) (c:Fin m→Fin m→Poly M n),
      (∀i,ev f d (q i) a=0)∧
      (∀i x,ev f d (D P k (q i)) x=∑j,ev f d (c i j) x*ev f d (q j) x)∧
      ∀x,(∀i,ev f d (q i) x=0)→∀p,Clean s p→ev f d p a=0→ev f d p x=0 := by
  let I:Ideal (Poly M n) := RingHom.ker ((eval₂Hom f (graph d id a)).comp (prune s))
  have hI (p:Poly M n):p∈I↔ev f d (prune s p) a=0 := Iff.rfl
  obtain ⟨m,q,hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let Q := fun i=>prune s (q i)
  have qzero (i):ev f d (Q i) a=0 := by
    rw [show Q i=prune s (q i) from rfl,←hI,←hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have qclean (i):Clean s (Q i) := prune_prune s (q i)
  have repr (p:Poly M n) (hc:Clean s p) (hp:ev f d p a=0):
      ∃c:Fin m→Poly M n,∀x,ev f d p x=∑j,ev f d (c j) x*ev f d (Q j) x := by
    have hp':p∈I := (hI p).mpr (by rw [show prune s p=p from hc];exact hp)
    rw [←hq] at hp'
    obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp'
    refine ⟨fun i=>prune s (c i),fun x=>?_⟩
    conv_lhs=>rw [←show prune s p=p from hc,←he]
    simp only [ev,Q,smul_eq_mul,map_sum,map_mul,eval₂_sum,eval₂_mul]
  choose c hc using fun i=>repr (D P k (Q i)) (clean_D s hP k (qclean i))
    (htan _ (qclean i) (qzero i))
  refine ⟨m,Q,c,qzero,hc,?_⟩
  intro x hx p hpc hp
  obtain ⟨r,hr⟩ := repr p hpc hp
  rw [hr]
  simp [hx]
end TarskiDC.Reg
end
end
-- Module GeneralPath
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial Filter
open scoped Topology
variable {M N:Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N]
    (f:M →+* N) {n:ℕ}
def ImplicitLaw (d:N→N):Prop :=
  ∀(n:ℕ) (P:Fin n→Poly M n) (k:Fin n) (a:Fin n→N),
    P k=X (.inl k)→(jac f d P a).det≠0→
    ∃γ:N→Fin n→N,γ 0=a∧ContinuousAt γ 0∧
      (∀i,Unary (fun t=>γ t i))∧ ∀ᶠ t in 𝓝 (0:N),γ t k=a k+t∧
        ∀p,Deriv (fun s=>ev f d p (γ s)) t (ev f d (D P k p) (γ t)/(jac f d P (γ t)).det)
theorem ev_path_def (ha:Agrees N) (γ:N→Fin n→N)
    (hγ:∀i,Unary (fun t=>γ t i)) (p:Poly M n):
    Unary (fun t=>ev f E p (γ t)) := by
  have hp:(Set.univ:Set N).DefinableFun L (ev f E p) :=
    Set.TermDefinable.definable_tupleGraph _ _ (ev_term f ha p id)
  exact hp.comp (g := fun v:Fin 1→N=>γ (v 0)) hγ
omit [L.Structure N] in
theorem jac_cont {d:N→N} (hd:Continuous d) (P:Fin n→Poly M n):
    Continuous fun x=>(jac f d P x).det := by
  simp_rw [←ev_detPoly]
  exact ev_cont f d hd _
theorem preserve_path (ha:Agrees N) (dc:DC N) (hd:Continuous (E:N→N))
    (R:ScalarRules N) (s:Fin n→Bool) (P:Fin n→Poly M n) (k:Fin n)
    (a:Fin n→N) (hP:∀i,Clean s (P i)) (hreg:(jac f E P a).det≠0)
    (htan:∀p,Clean s p→ev f E p a=0→ev f E (D P k p) a=0)
    (γ:N→Fin n→N) (h0:γ 0=a) (hc:ContinuousAt γ 0)
    (hg:∀i,Unary (fun t=>γ t i))
    (hder: ∀ᶠ t in 𝓝 (0:N),∀p,Deriv (fun u=>ev f E p (γ u)) t
      (ev f E (D P k p) (γ t)/(jac f E P (γ t)).det)):
    ∀ᶠ t in 𝓝 (0:N),∀p,Clean s p→ev f E p a=0→ev f E p (γ t)=0 := by
  obtain ⟨m,q,c,hq,he,hrep⟩ := masked_ideal s f E P k a hP htan
  let u (i:Fin m) (t:N) := ev f E (q i) (γ t)
  let B (i j:Fin m) (t:N) := ev f E (c i j) (γ t)/(jac f E P (γ t)).det
  have hud:∀i,Unary (u i) := fun i=>ev_path_def f ha γ hg (q i)
  have hu0 (i):u i 0=0 := by rw [show u i 0=ev f E (q i) (γ 0) from rfl,h0,hq]
  have hB (i j):ContinuousAt (B i j) 0 :=
    ((ev_cont f E hd (c i j)).continuousAt.comp hc).div
      ((jac_cont f hd P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hu: ∀ᶠ t in 𝓝 (0:N),∀i,Deriv (u i) t (∑j,B i j t*u j t) := by
    filter_upwards [hder] with t ht
    intro i
    have h := ht (q i)
    rw [he,Finset.sum_div] at h
    have e:(∑j,B i j t*u j t)=
        ∑j,(ev f E (c i j) (γ t)*ev f E (q j) (γ t))/(jac f E P (γ t)).det := by
      apply Finset.sum_congr rfl
      intro j _
      unfold B u
      ring
    rw [e]
    exact h
  exact (linear_zero ha dc R u B hud hu0 hB hu).mono fun t ht=>hrep (γ t) ht
end TarskiDC.Reg
end
end
-- Module Solve
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K:Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n:ℕ} {F:(Fin n→K)→Fin n→K} {B:Square K n} {x:Fin n→K}
  {r:K}
theorem Estimate.close (h:Estimate F B x r)
    {z w:Fin n→K} (hz:z∈cube x r) (hw:w∈cube x r) {ε:K}
    (he:∀i,|B.mulVec (F z-F w) i| ≤ε) (i:Fin n):
    |z i-w i| ≤2*ε := by
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun l=> |z l-w l|)
    ⟨i,Finset.mem_univ _⟩
  have hle (l) := hmax l (Finset.mem_univ l)
  have hj := h z hz w hw _ (abs_nonneg _) hle j
  change |z j-w j-B.mulVec (F z-F w) j| ≤ |z j-w j| /2 at hj
  have ht := abs_add_le (z j-w j-B.mulVec (F z-F w) j) (B.mulVec (F z-F w) j)
  rw [sub_add_cancel] at ht
  exact (hle i).trans (by linarith only [hj,ht,he j])
theorem Estimate.inj (h:Estimate F B x r)
    {z w:Fin n→K} (hz:z∈cube x r) (hw:w∈cube x r) (he:F z=F w):
    z=w := by
  funext i
  have hi := h.close hz hw (ε := 0) (by intro l;rw [he];simp) i
  simpa [sub_eq_zero] using hi
variable [L.Structure K]
theorem solve_near (f:M →+* K) (a:Agrees K) (dc:DC K) (P:Fin n→Poly M n)
    (hr:(jac f E P x).det≠0) (hp:0<r)
    (h:Estimate (systemAt f E P) (jac f E P x)⁻¹ x r)
    (y:Fin n→K)
    (hy:∀i,|((jac f E P x)⁻¹).mulVec (y-systemAt f E P x) i| ≤r/2):
    ∃z∈cube x r,systemAt f E P z=y := by
  let J := jac f E P x
  let B := J⁻¹
  let F := systemAt f E P
  let T := fun z=>z-B.mulVec (F z-y)
  have htd:Defs.CoordinatesDef T := by
    intro α u i
    apply Defs.sub a (Defs.var (u i))
    refine Defs.sum a (u := fun v j=>B i j*(F (v∘u) j-y j)) Finset.univ ?_
    intro j
    exact Defs.mul a (Defs.const _) (Defs.sub a (ev_term f a (P j) u) (Defs.const _))
  have hc:∀z∈cube x r,∀w∈cube x r,∀d:K,0≤d→
      (∀i,|z i-w i| ≤d)→∀i,|T z i-T w i| ≤d/2 := by
    intro z hz w hw d hd hd' i
    have heq:T z-T w=z-w-B.mulVec (F z-F w) := by
      simp only [T,mulVec_sub]
      abel
    change |(T z-T w) i| ≤d/2
    rw [heq]
    exact h z hz w hw d hd hd' i
  have hx:x∈cube x r := fun i=>by simp [hp.le]
  have htx:T x-x=B.mulVec (y-F x) := by
    simp only [T,mulVec_sub]
    abel
  have hm (z) (hz:z∈cube x r):T z∈cube x r := by
    intro i
    have h1 := hc z hz x hx r hp.le hz i
    have h2: |T x i-x i| ≤r/2 := by
      change |(T x-x) i| ≤r/2
      rw [htx]
      exact hy i
    have ht := abs_add_le (T z i-T x i) (T x i-x i)
    rw [sub_add_sub_cancel] at ht
    linarith
  obtain ⟨z,hz,he⟩ := Defs.definable_fixed a dc htd hp.le hm hc
  have hz':B.mulVec (F z-y)=0 := sub_eq_self.mp he
  have hz'' := congrArg (J.mulVec) hz'
  rw [mulVec_mulVec,show J*B=1 from J.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hr),
    one_mulVec,mulVec_zero] at hz''
  exact ⟨z,hz,sub_eq_zero.mp hz''⟩
end TarskiDC.Reg
end
end
-- Module PathInverse
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K:Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n:ℕ} {F:(Fin n→K)→Fin n→K} {B:Square K n}
  {x:Fin n→K} {r:K}
omit [LinearOrder K] [IsOrderedRing K] in
theorem single_apply_mul (B:Square K n) (k i:Fin n) (t:K):
    B.mulVec (Pi.single k t) i=B i k*t := by
  rw [Matrix.mulVec_single]
  rfl
omit [LinearOrder K] [IsOrderedRing K] in
theorem shift_sub (x:Fin n→K) (k:Fin n) (u t:K):
    x+Pi.single k u-(x+Pi.single k t)=Pi.single k (u-t) := by
  funext i
  by_cases h:i=k
  · simp [h]
  · simp [h]
variable [L.Structure K]
theorem defeq_term {α:Type} {p q:(α→K)→K} (a:Agrees K)
    (hp:Defs.Td p) (hq:Defs.Td q):Defs.D fun v=>p v=q v := by
  simp only [le_antisymm_iff]
  exact Defs.conj (Defs.le a hp hq) (Defs.le a hq hp)
theorem path_def (f:M →+* K) (a:Agrees K) (P:Fin n→Poly M n)
    (h:Estimate (systemAt f E P) B x r) (k:Fin n) (s:K) (γ:K→Fin n→K)
    (hg:∀t,|t| ≤ s→γ t∈cube x r∧
      systemAt f E P (γ t)=systemAt f E P x+Pi.single k t)
    (ho:∀t,¬ |t| ≤ s→γ t=x) (i:Fin n):Unary (fun t=>γ t i) := by
  let p (v:Option (Fin 1)→K) := |v (some 0)| ≤ s
  let q (v:Option (Fin 1)→K) (z:Fin n→K) :=
    z∈cube x r∧(∀j,ev f E (P j) z=ev f E (P j) x+(Pi.single k (v (some 0)):Fin n→K) j)∧
      z i=v none
  have hp:Defs.D p := Defs.absle a (Defs.var (some 0)) (Defs.const s)
  have hq:Defs.D (fun v=>∃z,q v z) := by
    apply Defs.someVec q
    apply Defs.conj
    · apply Defs.allIdx
      intro j
      exact Defs.absle a (Defs.sub a (Defs.var (Sum.inr j)) (Defs.const (x j))) (Defs.const r)
    apply Defs.conj
    · apply Defs.allIdx
      intro j
      refine defeq_term a (ev_term f a (P j) Sum.inr) (Defs.add a (Defs.const _) ?_)
      by_cases hj:j=k
      · subst j
        simp only [Pi.single_eq_same]
        exact Defs.var (Sum.inl (some 0))
      · simp only [Pi.single_eq_of_ne hj]
        exact Defs.const 0
    · exact defeq_term a (Defs.var (Sum.inr i)) (Defs.var (Sum.inl none))
  have hxo:Defs.D (fun v:Option (Fin 1)→K=>x i=v none) :=
    defeq_term a (Defs.const _) (Defs.var none)
  unfold Unary Set.DefinableFun
  convert (hp.inter hq).union (hp.compl.inter hxo) using 1
  ext v
  change γ (v (some 0)) i=v none↔
    (p v∧∃z,q v z)∨¬p v∧x i=v none
  by_cases hv:p v
  · simp only [hv,true_and,not_true_eq_false,false_and,or_false]
    obtain ⟨hm,he⟩ := hg _ hv
    constructor
    · exact fun hi=>⟨_,hm,fun j=>congrFun he j,hi⟩
    · rintro ⟨z,hz,heq,hi⟩
      rwa [h.inj hm hz (he.trans (funext heq).symm)]
  · simp only [hv,false_and,not_false_eq_true,true_and,false_or,ho _ hv]
variable [TopologicalSpace K] [OrderTopology K]
omit [L.Structure K] in
theorem shift_small (B:Square K n) (k:Fin n) (t:K) {ε:K} (hε:0<ε):
    ∀ᶠ u in 𝓝 t,∀i,|B.mulVec (Pi.single k (u-t)) i| ≤ε := by
  apply eventually_all.mpr
  intro i
  simp only [single_apply_mul]
  have h:Continuous (fun u=> |B i k*(u-t)|) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).abs
  exact ((tendsto_order.mp (h.tendsto t)).2 ε (by simpa using hε)).mono fun _ hl=>hl.le
omit [L.Structure K] in
theorem Estimate.path_continuous (h:Estimate F B x r) (k:Fin n) (γ:K→Fin n→K)
    (t:K) (hg: ∀ᶠ u in 𝓝 t,γ u∈cube x r∧F (γ u)=F x+Pi.single k u):
    ContinuousAt γ t := by
  obtain ⟨ht,he⟩ := hg.self_of_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  have hb (ε:K) (hε:0<ε): ∀ᶠ u in 𝓝 t,|γ u i-γ t i| <ε := by
    filter_upwards [hg,shift_small B k t (ε := ε/4) (by positivity)] with u hu hs
    have hw := h.close hu.1 ht (ε := ε/4) (by rw [hu.2,he,shift_sub];exact hs) i
    linarith only [hw,hε]
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [hb _ (sub_pos.mpr hl)] with u hu
    linarith only [(abs_lt.mp hu).1]
  · intro l hl
    filter_upwards [hb _ (sub_pos.mpr hl)] with u hu
    linarith only [(abs_lt.mp hu).2]
theorem inverse_path (f:M →+* K) (a:Agrees K) (dc:DC K) (he:ExpLaws (E:K→K))
    (P:Fin n→Poly M n) (k:Fin n) (x:Fin n→K) (hr:(jac f E P x).det≠0):
    ∃γ:K→Fin n→K,γ 0=x∧(∀i,Unary (fun t=>γ t i))∧
      ∀ᶠ t in 𝓝 (0:K),ContinuousAt γ t∧(jac f E P (γ t)).det≠0∧
        systemAt f E P (γ t)=systemAt f E P x+Pi.single k t := by
  obtain ⟨r,rp,h,hr'⟩ := inverse_estimate f he P x (Fin.pos k) hr
  let F := systemAt f E P
  let B := (jac f E P x)⁻¹
  obtain ⟨s,sp,hs⟩ := interval_small (shift_small B k 0 (half_pos rp))
  simp only [sub_zero] at hs
  have hf (t:K):∃z,(|t| ≤ s→z∈cube x r∧F z=F x+Pi.single k t)∧
      (¬|t| ≤ s→z=x) := by
    by_cases ht: |t| ≤ s
    · obtain ⟨z,hz,hfz⟩ := solve_near f a dc P hr rp h (F x+Pi.single k t)
        (by change ∀i,|B.mulVec (F x+Pi.single k t-F x) i| ≤r/2
            rw [add_sub_cancel_left]
            exact hs t ht)
      exact ⟨z,fun _=>⟨hz,hfz⟩,fun h'=>(h' ht).elim⟩
    · exact ⟨x,fun h'=>(ht h').elim,fun _=>rfl⟩
  choose γ hg ho using hf
  have hn: ∀ᶠ t in 𝓝 (0:K),γ t∈cube x r∧F (γ t)=F x+Pi.single k t := by
    filter_upwards [eventually_abs_sub_lt 0 sp] with t ht
    exact hg t (by simpa using ht.le)
  refine ⟨γ,?_,path_def f a P h k s γ hg ho,?_⟩
  · obtain ⟨hz,hf'⟩ := hn.self_of_nhds
    exact h.inj hz (fun i=>by simp [rp.le]) (by simpa using hf')
  · filter_upwards [hn,hn.eventually_nhds] with t ht hn'
    exact ⟨h.path_continuous k γ t hn',hr' _ ht.1,ht.2⟩
end TarskiDC.Reg
end
end
-- Module Implicit
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K:Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n:ℕ} {e:K→K}
omit [LinearOrder K] [IsOrderedRing K] in
theorem solve_column (A:Square K n) (v:Fin n→K) (k:Fin n) (u:K)
    (ha:A.det≠0) (h:A.mulVec v=Pi.single k u) (i:Fin n):
    v i=(A.adjugate i k/A.det)*u := by
  have he := congrArg (A.adjugate.mulVec) h
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at he
  have hi := congrFun he i
  rw [Pi.smul_apply,smul_eq_mul,single_apply_mul] at hi
  rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm]
  exact hi
variable [TopologicalSpace K] [OrderTopology K]
theorem deriv_of_secant {F G:K→K} {t:K} (hc:ContinuousAt G t)
    (hf: ∀ᶠ u in 𝓝 t,F u-F t=G u*(u-t)):Deriv F t (G t) := by
  intro ε hε
  have he: ∀ᶠ u in 𝓝 t,|G u-G t| <ε :=
    hc.tendsto.eventually (eventually_abs_sub_lt (G t) hε)
  obtain ⟨r,rp,h⟩ := interval_small (hf.and he)
  refine ⟨r,rp,fun u hu=>?_⟩
  obtain ⟨heq,hlt⟩ := h u hu.le
  rw [heq,←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
theorem path_deriv (f:M →+* K) (he:ExpLaws e) (P:Fin n→Poly M n)
    (k:Fin n) (γ:K→Fin n→K) (x:Fin n→K) (t:K) (hc:ContinuousAt γ t)
    (hr:(jac f e P (γ t)).det≠0)
    (hg: ∀ᶠ u in 𝓝 t,systemAt f e P (γ u)=systemAt f e P x+Pi.single k u)
    (p:Poly M n):
    Deriv (fun s=>ev f e p (γ s)) t (ev f e (D P k p) (γ t)/(jac f e P (γ t)).det) := by
  obtain ⟨A,ha,hd,hs⟩ := secant_matrix f he P
  obtain ⟨c,hc',hcd,hcs⟩ := secants f he p
  let g := fun u=>(γ u,γ t)
  let G := fun u=>∑j,c (g u) j*((A (g u)).adjugate j k/(A (g u)).det)
  have hgc:ContinuousAt g t := hc.prodMk continuousAt_const
  have hdt:(A (g t)).det≠0 := by rw [show g t=(γ t,γ t) from rfl,hd];exact hr
  have hg':ContinuousAt (fun u=>(A (g u)).det) t := ha.matrix_det.continuousAt.comp hgc
  have hG:ContinuousAt G t := by
    unfold ContinuousAt G
    refine tendsto_finsetSum _ fun j _=>?_
    have hj:ContinuousAt (fun u=>c (g u) j) t :=
      ((continuous_apply j).comp hc').continuousAt.comp hgc
    have hk:ContinuousAt (fun u=>(A (g u)).adjugate j k) t :=
      (ha.matrix_adjugate.matrix_elem j k).continuousAt.comp hgc
    exact hj.mul (hk.div hg' hdt)
  have hval:ev f e (D P k p) (γ t)/(jac f e P (γ t)).det=G t := by
    simp only [ev_D_div,G,g,hcd,hd]
  rw [hval]
  apply deriv_of_secant hG
  filter_upwards [hg,hg'.eventually_ne hdt] with u hu hd'
  have hua:(A (g u)).mulVec (γ u-γ t)=Pi.single k (u-t) := by
    rw [show (A (g u)).mulVec (γ u-γ t)=
      systemAt f e P (γ u)-systemAt f e P (γ t) from (hs _ _).symm,
      hu,hg.self_of_nhds,shift_sub]
  rw [hcs]
  unfold G
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [mul_assoc]
  exact congrArg (c (g u) j* ·) (solve_column _ _ k _ hd' hua j)
theorem implicit_curve [L.Structure K] (f:M →+* K) (a:Agrees K) (dc:DC K)
    (he:ExpLaws (E:K→K)):ImplicitLaw f E := by
  intro n P k x hk hr
  obtain ⟨γ,h0,hg,h⟩ := inverse_path f a dc he P k x hr
  refine ⟨γ,h0,h.self_of_nhds.1,hg,?_⟩
  filter_upwards [h,h.eventually_nhds] with t ht hn
  refine ⟨?_,path_deriv f he P k γ x t ht.1 ht.2.1 (hn.mono fun _ hu=>hu.2.2)⟩
  simpa [systemAt,hk,ev,graph] using congrFun ht.2.2 k
end TarskiDC.Reg
end
end
-- Module GeneralCritical
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {N:Type} [Field N] [LinearOrder N] [IsOrderedRing N]
  {g h:N→N} {x a b:N}
theorem Deriv.sub_mul (hg:Deriv g x a) (hh:Deriv h x b) (c:N):
    Deriv (fun y=>g y-c*h y) x (a-c*b) := by
  intro ε hε
  have he:0<ε/2 := half_pos hε
  have hp:0< |c| +1 := by positivity
  obtain ⟨δ,hδ,hg⟩ := hg _ he
  obtain ⟨η,hη,hh⟩ := hh _ (div_pos he hp)
  refine ⟨min δ η,lt_min hδ hη,fun y hy=>?_⟩
  have h1 := hg y (lt_min_iff.mp hy).1
  have h2 := hh y (lt_min_iff.mp hy).2
  calc
    _= |(g y-g x-a*(y-x))-c*(h y-h x-b*(y-x))| := by congr 1;ring
    _≤ |g y-g x-a*(y-x)| + |c*(h y-h x-b*(y-x))| := abs_sub _ _
    _≤ε/2* |y-x| +(|c|+1)*(ε/2/(|c|+1)* |y-x|) := by
      rw [abs_mul]
      exact add_le_add h1 (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2
        (abs_nonneg _) hp.le)
    _=ε* |y-x| := by field_simp;ring
variable [TopologicalSpace N] [OrderTopology N] [L.Structure N]
theorem unary_sub_mul (ha:Agrees N) (hg:Unary g) (hh:Unary h) (c:N):
    Unary (fun t=>g t-c*h t) := by
  let F (v:Fin 1→N):Fin 2→N := ![g (v 0),h (v 0)]
  have hF:(Set.univ:Set N).DefinableMap L F := by
    intro i
    fin_cases i
    · exact hg
    · exact hh
  have hd:(Set.univ:Set N).DefinableFun L (fun v:Fin 2→N=>v 0-c*v 1) :=
    Set.TermDefinable.definable_tupleGraph _ _
      (Defs.sub ha (Defs.var 0) (Defs.mul ha (Defs.const c) (Defs.var 1)))
  exact hd.comp hF
theorem ratio_critical (R:ScalarRules N) (hg:Deriv g 0 a) (hh:Deriv h 0 b)
    (hp:0<h 0) (hm: ∀ᶠ t in 𝓝 (0:N),g 0/h 0≤g t/h t):
    a*h 0-g 0*b=0 := by
  let c := g 0/h 0
  have hc:c*h 0=g 0 := div_mul_cancel₀ _ hp.ne'
  have hmin:IsLocalMin (fun t=>g t-c*h t) 0 := by
    filter_upwards [hm,(R.cont hh).eventually (lt_mem_nhds hp)] with t ht ht'
    change g 0-c*h 0≤g t-c*h t
    rw [hc,sub_self]
    exact sub_nonneg.mpr ((le_div_iff₀ ht').mp ht)
  have he := R.min (hg.sub_mul hh c) hmin
  rw [sub_eq_zero.mp he,←hc]
  ring
theorem ratio_flat (ha:Agrees N) (dc:DC N) (R:ScalarRules N)
    (hg:Unary g) (hh:Unary h) (a b:N→N)
    (hp:0<h 0) (hb:ContinuousAt b 0)
    (hd: ∀ᶠ t in 𝓝 (0:N),Deriv g t (a t)∧Deriv h t (b t))
    (hw: ∀ᶠ t in 𝓝 (0:N),a t*h t-g t*b t=0):
    ∀ᶠ t in 𝓝 (0:N),g t/h t=g 0/h 0 := by
  let c := g 0/h 0
  have hc:c*h 0=g 0 := div_mul_cancel₀ _ hp.ne'
  have hk:ContinuousAt h 0 := R.cont hd.self_of_nhds.2
  have hpos: ∀ᶠ t in 𝓝 (0:N),0<h t := hk.eventually (lt_mem_nhds hp)
  let u := fun (_:Fin 1) t=>g t-c*h t
  let B := fun (_ _:Fin 1) t=>b t/h t
  have hu: ∀ᶠ t in 𝓝 (0:N),∀i,Deriv (u i) t (∑j,B i j t*u j t) := by
    filter_upwards [hd,hw,hpos] with t ht ht' ht''
    intro i
    have he:(∑j,B i j t*u j t)=a t-c*b t := by
      simp only [Fin.sum_univ_one,B,u]
      field_simp
      linear_combination -ht'
    rw [he]
    exact ht.1.sub_mul ht.2 c
  have hsol := linear_zero ha dc R u B (fun _=>unary_sub_mul ha hg hh c)
    (fun _=>sub_eq_zero.mpr hc.symm) (fun _ _=>hb.div hk hp.ne') hu
  filter_upwards [hsol,hpos] with t ht ht'
  exact (div_eq_iff ht'.ne').mpr (sub_eq_zero.mp (ht 0))
end TarskiDC.Reg
end
end
-- Module GeneralRegular
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial Filter
open scoped Topology
variable {M N:Type} [Field M] [Field N] {n:ℕ}
def critical (P:Fin n→Poly M n) (k:Fin n) :=
  D P k (numPoly P)*denPoly P-numPoly P*D P k (denPoly P)
theorem clean_critical {s:Fin n→Bool} {P:Fin n→Poly M n}
    (hP:∀i,Clean s (P i)) (k:Fin n):Clean s (critical P k) := by
  have hden:Clean s (denPoly P) := by
    unfold Clean denPoly
    rw [map_pow,show prune s (detPoly P)=detPoly P from clean_det s hP]
  have hnum:Clean s (numPoly P) := by
    unfold Clean numPoly
    simp only [map_add,map_one,map_mul,map_sum,map_pow,prune_X,
      show prune s (denPoly P)=denPoly P from hden]
  have hv := clean_D s hP k hden
  have hu := clean_D s hP k hnum
  unfold Clean at hnum hden hv hu ⊢
  rw [critical,map_sub,map_mul,map_mul,hu,hden,hnum,hv]
theorem ev_critical (f:M →+* N) (d:N→N) (P:Fin n→Poly M n)
    (k:Fin n) (x:Fin n→N):
    ev f d (critical P k) x/(jac f d P x).det=
      ev f d (D P k (numPoly P)) x/(jac f d P x).det*ev f d (denPoly P) x -
      ev f d (numPoly P) x*(ev f d (D P k (denPoly P)) x/(jac f d P x).det) := by
  simp only [critical,ev,eval₂_sub,eval₂_mul]
  ring
variable [LinearOrder N] [IsOrderedRing N] [TopologicalSpace N] [OrderTopology N]
    [L.Structure N] (f:M →+* N) (ha:Agrees N) (dc:DC N)
    (hd:Continuous (E:N→N)) (R:ScalarRules N)
include ha dc hd R in
theorem weight_constant (s:Fin n→Bool) (P:Fin n→Poly M n) (k:Fin n)
    (a:Fin n→N) (hP:∀i,Clean s (P i)) (hreg:(jac f E P a).det≠0)
    (γ:N→Fin n→N) (h0:γ 0=a) (hc:ContinuousAt γ 0)
    (hg:∀i,Unary (fun t=>γ t i))
    (hder: ∀ᶠ t in 𝓝 (0:N),∀p,Deriv (fun u=>ev f E p (γ u)) t
      (ev f E (D P k p) (γ t)/(jac f E P (γ t)).det))
    (hkeep: ∀ᶠ t in 𝓝 (0:N),∀p,Clean s p→ev f E p a=0→ev f E p (γ t)=0)
    (hmin: ∀ᶠ t in 𝓝 (0:N),weight f E P a≤weight f E P (γ t)):
    ∀ᶠ t in 𝓝 (0:N),weight f E P (γ t)=weight f E P a := by
  let g := fun t=>ev f E (numPoly P) (γ t)
  let h := fun t=>ev f E (denPoly P) (γ t)
  let dg := fun t=>ev f E (D P k (numPoly P)) (γ t)/(jac f E P (γ t)).det
  let dh := fun t=>ev f E (D P k (denPoly P)) (γ t)/(jac f E P (γ t)).det
  have hp:0<h 0 := by unfold h;rw [h0,ev_den];exact sq_pos_of_ne_zero hreg
  have hdv: ∀ᶠ t in 𝓝 (0:N),Deriv g t (dg t)∧Deriv h t (dh t) :=
    hder.mono fun _ ht=>⟨ht _,ht _⟩
  have hm: ∀ᶠ t in 𝓝 (0:N),g 0/h 0≤g t/h t := by
    simpa only [g,h,h0,weight] using hmin
  have hw := ratio_critical R hdv.self_of_nhds.1 hdv.self_of_nhds.2 hp hm
  have he:ev f E (critical P k) a=0 := by
    have hz:ev f E (critical P k) a/(jac f E P a).det=0 := by
      rw [ev_critical]
      simpa only [g,h,dg,dh,h0] using hw
    exact (div_eq_zero_iff.mp hz).resolve_right hreg
  have hwe: ∀ᶠ t in 𝓝 (0:N),dg t*h t-g t*dh t=0 := by
    filter_upwards [hkeep] with t ht
    unfold dg dh g h
    rw [←ev_critical,ht _ (clean_critical hP k) he,zero_div]
  have hdcont:ContinuousAt dh 0 :=
    ((ev_cont f E hd _).continuousAt.comp hc).div
      ((jac_cont f hd P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hflat := ratio_flat ha dc R (ev_path_def f ha γ hg (numPoly P))
    (ev_path_def f ha γ hg (denPoly P)) dg dh hp hdcont hdv hwe
  simpa only [g,h,h0,weight] using hflat
variable (implG:ImplicitLaw f E)
include ha dc hd R implG in
theorem next_row (s:Fin n→Bool) (S:Finset (Poly M n)) (P:Fin n→Poly M n)
    (k:Fin n) (x:Fin n→N) (hS:∀p∈S,Clean s p)
    (hP:∀i,Clean s (P i)) (hk:P k=X (.inl k)) (hx:good f E S P x):
    ∃a,good f E S P a∧∃p,Clean s p∧ev f E p a=0∧
      (jac f E (Function.update P k p) a).det≠0 := by
  obtain ⟨a,hga,hmin,htie⟩ := best f S P ha dc hd k x hx
  refine ⟨a,hga,?_⟩
  by_contra! hn
  have ht:∀p,Clean s p→ev f E p a=0→ev f E (D P k p) a=0 := by
    intro p hp he
    rw [D,ev_detPoly]
    exact hn p hp he
  obtain ⟨γ,h0,hc,hg,hder⟩ := implG n P k a hk hga.2
  have hD := hder.mono fun _ ht'=>ht'.2
  have hkeep := preserve_path f ha dc hd R s P k a hP hga.2 ht γ h0 hc hg hD
  have hreg: ∀ᶠ t in 𝓝 (0:N),(jac f E P (γ t)).det≠0 :=
    ((jac_cont f hd P).continuousAt.comp hc).eventually
      (eventually_ne_nhds (by simpa [h0] using hga.2))
  have hgood: ∀ᶠ t in 𝓝 (0:N),good f E S P (γ t) := by
    filter_upwards [hkeep,hreg] with t ht' hr
    exact ⟨fun p hp=>ht' _ (hS p hp) (hga.1 p hp),hr⟩
  have hconst := weight_constant f ha dc hd R s P k a hP hga.2 γ h0 hc hg hD hkeep
    (hgood.mono fun _ hy=>hmin _ hy)
  have hle: ∀ᶠ t in 𝓝 (0:N),0≤t := by
    filter_upwards [hconst,hgood,hder] with t hw hy hd'
    have h := htie _ hy hw
    rw [hd'.1] at h
    linarith only [h]
  have hle': ∀ᶠ t in 𝓝[<] (0:N),0≤t := hle.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht',hlt⟩ := (hle'.and self_mem_nhdsWithin).exists
  exact (not_lt_of_ge ht') hlt
end TarskiDC.Reg
end
end
-- Module GeneralWitness
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift
variable {M N:Type} [Field M] [Field N] {n:ℕ} (f:M →+* N)
theorem finite_relations (d:N→N) (s:Fin n→Bool) (x:Fin n→N):
    ∃S:Finset (Poly M n),(∀p∈S,Clean s p)∧(∀p∈S,ev f d p x=0)∧
      ∀y,(∀p∈S,ev f d p y=0)→∀p,Clean s p→ev f d p x=0→ev f d p y=0 := by
  classical
  let I:Ideal (Poly M n) := RingHom.ker ((eval₂Hom f (graph d id x)).comp (prune s))
  have hI (p:Poly M n):p∈I↔ev f d (prune s p) x=0 := Iff.rfl
  obtain ⟨m,q,hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let S := Finset.univ.image fun i=>prune s (q i)
  refine ⟨S,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact prune_prune s _
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    rw [←hI,←hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro y hy p hc hp
    let J:Ideal (Poly M n) := RingHom.ker ((eval₂Hom f (graph d id y)).comp (prune s))
    have hJ (p:Poly M n):p∈J↔ev f d (prune s p) y=0 := Iff.rfl
    have hIJ:I≤J := by
      rw [←hq,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact (hJ _).mpr (hy _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
    unfold Clean at hc
    rw [←hc] at hp ⊢
    exact (hJ p).mp (hIJ ((hI p).mpr hp))
variable [LinearOrder N] [IsOrderedRing N] [TopologicalSpace N] [OrderTopology N]
    [L.Structure N] (ha:Agrees N) (dc:DC N) (hd:Continuous (E:N→N))
    (R:ScalarRules N) (implG:ImplicitLaw f E)
include ha dc hd R implG
theorem masked_witness (s:Fin n→Bool) (x:Fin n→N):
    ∃(a:Fin n→N) (P:Fin n→Poly M n),
      (∀i,Clean s (P i))∧(∀i,ev f E (P i) a=0)∧(jac f E P a).det≠0∧
      ∀p,Clean s p→ev f E p x=0→ev f E p a=0 := by
  have aux (T:Finset (Fin n)):
      ∃(a:Fin n→N) (P:Fin n→Poly M n),
        (∀i,Clean s (P i))∧(∀i∈T,ev f E (P i) a=0)∧
        (∀i∉T,P i=X (.inl i))∧(jac f E P a).det≠0∧
        ∀p,Clean s p→ev f E p x=0→ev f E p a=0 := by
    induction T using Finset.induction_on with
    | empty=>
      refine ⟨x,fun i=>X (.inl i),fun i=>prune_X s i,by simp,fun _ _=>rfl,?_,
        fun _ _ h=>h⟩
      rw [jac_coord,Matrix.det_one]
      exact one_ne_zero
    | @insert k T hk ih=>
      obtain ⟨y,P,hP,hT,hX,hreg,hkeep⟩ := ih
      obtain ⟨S,hS,hy,hrep⟩ := finite_relations f E s y
      obtain ⟨a,hga,p,hcl,hp,hreg'⟩ := next_row f ha dc hd R implG s S P k y hS hP
        (hX k hk) ⟨hy,hreg⟩
      have he := hrep a hga.1
      refine ⟨a,Function.update P k p,clean_update s hP k hcl,?_,?_,hreg',
        fun q hq h=>he q hq (hkeep q hq h)⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|h
        · rw [Function.update_self]
          exact hp
        · rw [Function.update_of_ne (show i≠k from fun e=>hk (e▸h))]
          exact he _ (hP i) (hT i h)
      · intro i hi
        have h := not_or.mp (mt Finset.mem_insert.mpr hi)
        rw [Function.update_of_ne h.1,hX i h.2]
  obtain ⟨a,P,hP,hT,_,hreg,hkeep⟩ := aux Finset.univ
  exact ⟨a,P,hP,fun i=>hT i (Finset.mem_univ i),hreg,hkeep⟩
theorem full_witness (x:Fin n→N):
    ∃(a:Fin n→N) (P:Fin n→Poly M n),
      (∀i,ev f E (P i) a=0)∧(jac f E P a).det≠0∧
      ∀p,ev f E p x=0→ev f E p a=0 := by
  obtain ⟨a,P,_,hP,hreg,hkeep⟩ := masked_witness f ha dc hd R implG (fun _=>true) x
  exact ⟨a,P,hP,hreg,fun p=>hkeep p (clean_all p)⟩
end TarskiDC.Reg
end
end
-- Module ScalarMVT
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology
namespace TarskiDC.Reg
variable {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K]
    {g dg:K→K} {x b a c:K}
private theorem deriv_neg (h:Deriv g x b):Deriv (fun t=> -g t) x (-b) := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := h ε hε
  refine ⟨δ,hδ,fun y hy=>?_⟩
  dsimp only
  rw [show -g y- -g x- -b*(y-x)= -(g y-g x-b*(y-x)) by ring,abs_neg]
  exact he y hy
private theorem deriv_shift (h:Deriv g x b) (u:K):
    Deriv (fun t=>g t-u*t) x (b-u) := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := h ε hε
  refine ⟨δ,hδ,fun y hy=>?_⟩
  dsimp only
  rw [show g y-u*y-(g x-u*x)-(b-u)*(y-x)=
      g y-g x-b*(y-x) by ring]
  exact he y hy
variable [TopologicalSpace K] [OrderTopology K]
theorem Deriv.continuousAt (h:Deriv g x b):ContinuousAt g x := by
  obtain ⟨δ,hδ,he⟩ := h 1 one_pos
  have hc:ContinuousAt (fun y:K=> |y-x|) x :=
    (continuousAt_id.sub continuousAt_const).abs
  have hd: ∀ᶠ y in 𝓝 x,|y-x| <δ :=
    hc.eventually (gt_mem_nhds (show |x-x| <δ by simpa using hδ))
  have bound (ε:K) (hε:0<ε): ∀ᶠ y in 𝓝 x,|g y-g x| <ε := by
    have hc':ContinuousAt (fun y:K=>(1+|b|)* |y-x|) x :=
      continuousAt_const.mul hc
    have hz:(1+|b|)* |x-x| <ε := by simpa using hε
    filter_upwards [hd,hc'.eventually (gt_mem_nhds hz)] with y hy hsmall
    refine lt_of_le_of_lt ?_ hsmall
    calc
      |g y-g x| = |(g y-g x-b*(y-x))+b*(y-x)| := by rw [sub_add_cancel]
      _≤ |g y-g x-b*(y-x)| + |b*(y-x)| := abs_add_le _ _
      _≤1* |y-x| + |b*(y-x)| := add_le_add_left (he y hy) _
      _=(1+|b|)* |y-x| := by rw [abs_mul,add_mul]
  apply tendsto_order.mpr
  constructor
  · intro u hu
    filter_upwards [bound _ (sub_pos.mpr hu)] with y hy
    linarith only [(abs_lt.mp hy).1]
  · intro u hu
    filter_upwards [bound _ (sub_pos.mpr hu)] with y hy
    linarith only [(abs_lt.mp hy).2]
theorem Deriv.zero_of_min (h:Deriv g x b) (hm:IsLocalMin g x):b=0 := by
  obtain ⟨l,r,⟨hl,hr⟩,hmin⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {y | g x≤g y}∈𝓝 x from hm)
  rcases lt_trichotomy b 0 with hb | hb | hb
  · obtain ⟨δ,hδ,he⟩ := h (-b/2) (half_pos (neg_pos.mpr hb))
    obtain ⟨y,hy,hu⟩ := exists_between (lt_min hr (lt_add_of_pos_right x hδ))
    have hpos := sub_pos.mpr hy
    have hgt:g x≤g y := hmin ⟨hl.trans hy,(lt_min_iff.mp hu).1⟩
    have hsmall: |y-x| <δ := by
      rw [abs_of_pos hpos]
      linarith only [(lt_min_iff.mp hu).2]
    have hle := (abs_le.mp (he y hsmall)).2
    rw [abs_of_pos hpos] at hle
    linarith only [hle,hgt,mul_pos (neg_pos.mpr hb) hpos]
  · exact hb
  · obtain ⟨δ,hδ,he⟩ := h (b/2) (half_pos hb)
    obtain ⟨y,hu,hy⟩ := exists_between (max_lt hl (sub_lt_self x hδ))
    have hneg := sub_neg.mpr hy
    have hgt:g x≤g y := hmin ⟨(max_lt_iff.mp hu).1,hy.trans hr⟩
    have hsmall: |y-x| <δ := by
      rw [abs_of_neg hneg]
      linarith only [(max_lt_iff.mp hu).2]
    have hle := (abs_le.mp (he y hsmall)).2
    rw [abs_of_neg hneg] at hle
    linarith only [hle,hgt,mul_neg_of_pos_of_neg hb hneg]
theorem Deriv.zero_of_max (h:Deriv g x b) (hm:IsLocalMax g x):b=0 :=
  neg_eq_zero.mp ((deriv_neg h).zero_of_min hm.neg)
variable [L.Structure K]
private theorem rolle_dc (ha:Agrees K) (dc:DC K)
    (hf:(Set.univ:Set K).DefinableFun L (fun v:Fin 1→K=>g (v 0)))
    (hac:a<c) (he:g a=g c)
    (hd:∀x∈Set.Icc a c,Deriv g x (dg x)):
    ∃x∈Set.Ioo a c,dg x=0 := by
  let S:Set (Fin 1→K) := {v | v 0∈Set.Icc a c}
  have hs:(Set.univ:Set K).Definable L S :=
    Defs.conj (Defs.le ha (Defs.const a) (Defs.var 0))
      (Defs.le ha (Defs.var 0) (Defs.const c))
  have hbox:∀v∈S,∀i:Fin 1,a≤v i∧v i≤c := by
    intro v hv i
    rw [Subsingleton.elim i 0]
    exact hv
  have hne:S.Nonempty := ⟨fun _=>a,le_rfl,hac.le⟩
  have hcl:IsClosed S := isClosed_Icc.preimage (continuous_apply 0)
  have hcont:ContinuousOn (fun v:Fin 1→K=>g (v 0)) S :=
    fun v hv=>((hd (v 0) hv).continuousAt.comp (f := fun w:Fin 1→K=>w 0)
      (continuous_apply 0).continuousAt).continuousWithinAt
  obtain ⟨l,hl,hmin⟩ := Extreme.minimum ha dc hbox hne hs hcl hf hcont
  obtain ⟨r,hr,hmax⟩ := Extreme.maximum ha dc hbox hne hs hcl hf hcont
  have low (y:K) (hy:y∈Set.Icc a c):g (l 0)≤g y := hmin (fun _=>y) hy
  have high (y:K) (hy:y∈Set.Icc a c):g y≤g (r 0) := hmax (fun _=>y) hy
  have endpoint (t:K) (ht:t∈Set.Icc a c) (hn:t∉Set.Ioo a c):
      g t=g a := by
    rcases ht.1.eq_or_lt with e|h
    · exact congrArg g e.symm
    rcases ht.2.eq_or_lt with e|k
    · exact (congrArg g e).trans he.symm
    exact (hn ⟨h,k⟩).elim
  by_cases hi:l 0∈Set.Ioo a c
  · refine ⟨l 0,hi,(hd _ hl).zero_of_min ?_⟩
    exact mem_of_superset (Icc_mem_nhds hi.1 hi.2) (fun y hy=>low y hy)
  by_cases hj:r 0∈Set.Ioo a c
  · refine ⟨r 0,hj,(hd _ hr).zero_of_max ?_⟩
    exact mem_of_superset (Icc_mem_nhds hj.1 hj.2) (fun y hy=>high y hy)
  obtain ⟨z,haz,hzc⟩ := exists_between hac
  have hz:z∈Set.Icc a c := ⟨haz.le,hzc.le⟩
  have eq:g (r 0)=g (l 0) := (endpoint _ hr hj).trans (endpoint _ hl hi).symm
  refine ⟨z,⟨haz,hzc⟩,(hd z hz).zero_of_min ?_⟩
  exact mem_of_superset (Icc_mem_nhds haz hzc) (fun y hy=>
    (high z hz).trans (eq.le.trans (low y hy)))
theorem mvt (ha:Agrees K) (dc:DC K)
    (hf:(Set.univ:Set K).DefinableFun L (fun v:Fin 1→K=>g (v 0)))
    (hac:a<c) (hd:∀x∈Set.Icc a c,Deriv g x (dg x)):
    ∃x∈Set.Ioo a c,g c-g a=dg x*(c-a) := by
  let u := (g c-g a)/(c-a)
  have he:u*(c-a)=g c-g a := div_mul_cancel₀ _ (sub_pos.mpr hac).ne'
  let q (t:K) := g t-u*t
  have hq:(Set.univ:Set K).DefinableFun L (fun v:Fin 1→K=>q (v 0)) := by
    have hsub:(Set.univ:Set K).DefinableFun L
        (fun v:Fin 2→K=>v 0-u*v 1) :=
      Set.TermDefinable.definable_tupleGraph _ _
        (Defs.sub ha (Defs.var 0) (Defs.mul ha (Defs.const u) (Defs.var 1)))
    let F (v:Fin 1→K):Fin 2→K := ![g (v 0),v 0]
    have hF:(Set.univ:Set K).DefinableMap L F := by
      intro i
      fin_cases i
      · exact hf
      · exact Set.DefinableFun.proj L (i := 0)
    exact hsub.comp (g := F) hF
  have heq:q a=q c := by unfold q;linarith only [he]
  obtain ⟨z,hz,hez⟩ := rolle_dc ha dc (g := q) (dg := fun x=>dg x-u) hq hac heq
    (fun x hx=>deriv_shift (hd x hx) u)
  exact ⟨z,hz,by rw [sub_eq_zero.mp hez,he]⟩
end TarskiDC.Reg
end
end
-- Module GeneralWitnessDC
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M N:Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N] {n:ℕ}
theorem ScalarRules.ofDC (ha:Agrees N) (dc:DC N):ScalarRules N where
  cont := fun h=>h.continuousAt
  min := fun h=>h.zero_of_min
  mean := fun h=>mvt ha dc h
def Regular (f:M →+* N) (d:N→N) (x:Fin n→N):Prop :=
  ∃P:Fin n→Poly M n,(∀i,ev f d (P i) x=0)∧(jac f d P x).det≠0
variable (f:M →+* N) (ha:Agrees N) (dc:DC N)
    (he:ExpLaws (E:N→N)) (implG:ImplicitLaw f E)
include ha dc he implG
theorem regular_dc (x:Fin n→N):
    ∃a,Regular f E a∧∀p,ev f E p x=0→ev f E p a=0 := by
  obtain ⟨a,P,hP,hr,h⟩ := full_witness f ha dc (exp_cont he) (ScalarRules.ofDC ha dc) implG x
  exact ⟨a,⟨P,hP,hr⟩,h⟩
end TarskiDC.Reg
end
end
-- Module NewtonLinear
section
noncomputable section
namespace TarskiLift
open MvPolynomial ArchimedeanClass
variable {n l:ℕ} {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K]
def FinVal (x:K) (a:ℝ):Prop := 0≤ mk x∧stdPart x=a
namespace FinVal
variable {x y:K} {a b:ℝ}
theorem add (hx:FinVal x a) (hy:FinVal y b):FinVal (x+y) (a+b) :=
  ⟨(le_min hx.1 hy.1).trans (min_le_mk_add _ _),by rw [stdPart_add hx.1 hy.1,hx.2,hy.2]⟩
theorem sub (hx:FinVal x a) (hy:FinVal y b):FinVal (x-y) (a-b) :=
  ⟨(le_min hx.1 hy.1).trans (min_le_mk_sub _ _),by rw [stdPart_sub hx.1 hy.1,hx.2,hy.2]⟩
theorem mul (hx:FinVal x a) (hy:FinVal y b):FinVal (x*y) (a*b) :=
  ⟨add_nonneg hx.1 hy.1,by rw [stdPart_mul hx.1 hy.1,hx.2,hy.2]⟩
theorem absolute (hx:FinVal x a):FinVal |x| |a| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (hx.2▸stdPart_nonneg h)]
    exact hx
  · rw [abs_of_nonpos h,abs_of_nonpos (hx.2▸stdPart_nonpos h)]
    exact ⟨by rw [mk_neg];exact hx.1,by rw [stdPart_neg,hx.2]⟩
theorem sum {ι:Type} (s:Finset ι) {x:ι→K} {a:ι→ℝ}
    (hx:∀i,FinVal (x i) (a i)):FinVal (∑i∈s,x i) (∑i∈s,a i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [FinVal]
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hx i).add ih
theorem exp {e:K→K} (hx:FinVal x a) (hE:TarskiDC.ExpLaws e):
    FinVal (e x) (Real.exp a) := ⟨hE.finite hx.1,by rw [hE.standard hx.1,hx.2]⟩
theorem half_bound (hx:FinVal x 0): |x| ≤1/2 := by
  by_contra! h
  have hh:FinVal (1/2:K) (1/2) := by
    simp [FinVal]
  have hle := stdPart_monotoneOn hh.1 hx.absolute.1 h.le
  rw [hh.2,hx.absolute.2,abs_zero] at hle
  norm_num at hle
theorem squeeze {r:K} (hr:FinVal r 0) (h: |x| ≤r):FinVal x 0 := by
  have hx:0≤ mk x :=
    (le_min (show 0≤ mk (-r) by rw [mk_neg];exact hr.1) hr.1).trans
      (min_le_mk_of_le_of_le (abs_le.mp h).1 (abs_le.mp h).2)
  have hx':FinVal x (stdPart x) := ⟨hx,rfl⟩
  have hs := stdPart_monotoneOn hx'.absolute.1 hr.1 h
  rw [hx'.absolute.2,hr.2] at hs
  exact ⟨hx,abs_nonpos_iff.mp hs⟩
theorem eval {ι:Type} {z:ι→K} {a:ι→ℝ} (hz:∀i,FinVal (z i) (a i))
    (p:MvPolynomial ι ℚ):FinVal (aeval z p) (aeval a p) := by
  let w:ι→boundedAlgebra K := fun i↦⟨z i,(hz i).1⟩
  have he:(boundedAlgebra K).val (aeval w p)=aeval z p :=
    comp_aeval_apply w (boundedAlgebra K).val p
  exact ⟨by rw [←he];exact (aeval w p).property,by
    rw [stdPart_aeval z (fun i↦(hz i).1),show stdPart∘z=a from funext fun i↦(hz i).2]⟩
end FinVal
namespace Newton
variable {e:K→K} {g:Fin l→Fin n} {a:Coordinates n l→ℝ}
theorem graph_val (hE:TarskiDC.ExpLaws e)
    (hexp:∀i,a (.inr i)=Real.exp (a (.inl (g i)))) {x:Fin n→K}
    (hx:∀j,FinVal (x j) (a (.inl j))):∀i,FinVal (graph e g x i) (a i) := by
  rintro (j|i)
  · exact hx j
  · rw [hexp]
    exact (hx (g i)).exp hE
theorem graph_change (hE:TarskiDC.ExpLaws e)
    {x y:Fin n→K} {d:K} (hd:0<d) (hxy:∀j,|x j-y j| ≤d)
    (hx:∀i,FinVal (graph e g x i) (a i))
    (hy:∀i,FinVal (graph e g y i) (a i)):
    ∀i,0≤ mk ((graph e g x i-graph e g y i)/d) := by
  have hf (j):0≤ mk ((x j-y j)/d) := by
    have hb: |(x j-y j)/d| ≤1 := by
      rw [abs_div,abs_of_pos hd,div_le_one hd]
      exact hxy j
    exact (le_min (show 0≤ mk (-1:K) by simp) (show 0≤ mk (1:K) by simp)).trans
      (min_le_mk_of_le_of_le (abs_le.mp hb).1 (abs_le.mp hb).2)
  rintro (j|i)
  · exact hf j
  · let u := x (g i)
    let v := y (g i)
    have h₁:e v*((u-v)/d)≤(e u-e v)/d := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (exp_lower hE _ _) hd.le
    have h₂:(e u-e v)/d≤e u*((u-v)/d) := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [exp_lower hE v u]) hd.le
    have hl:0≤ mk (e v*((u-v)/d)) := add_nonneg (hy (.inr i)).1 (hf (g i))
    have hu:0≤ mk (e u*((u-v)/d)) := add_nonneg (hx (.inr i)).1 (hf (g i))
    exact (le_min hl hu).trans (min_le_mk_of_le_of_le h₁ h₂)
theorem system_change (hE:TarskiDC.ExpLaws e)
    (P:Equations n l) (hexp:∀i,a (.inr i)=Real.exp (a (.inl (g i))))
    {x y:Fin n→K} {d:K} (hd:0<d) (hxy:∀j,|x j-y j| ≤d)
    (hx:∀j,FinVal (x j) (a (.inl j))) (hy:∀j,FinVal (y j) (a (.inl j)))
    (k:Fin n):
    FinVal ((system e g P x k-system e g P y k)/d)
      ((expJac g P a).mulVec (fun j↦stdPart ((x j-y j)/d)) k) := by
  let z := graph e g x
  let w := graph e g y
  have hz := graph_val hE hexp hx
  have hw := graph_val hE hexp hy
  have hst:stdPart∘z=a := funext fun i↦(hz i).2
  have he:stdPart∘w=stdPart∘z := (funext fun i↦(hw i).2).trans hst.symm
  have hf := graph_change hE hd hxy hz hw
  have hh := fd_poly z w d (fun i↦(hz i).1) (fun i↦(hw i).1) he hf (P k)
  refine ⟨hh.1,hh.2.trans ?_⟩
  have he' (i:Fin l):stdPart ((z (.inr i)-w (.inr i))/d)=
      a (.inr i)*stdPart ((x (g i)-y (g i))/d) := by
    rw [←(hz (.inr i)).2]
    exact fd_exp hE hd (hz (.inr i)).1 (hw (.inr i)).1 (congrFun he (.inr i))
      (hf (.inl (g i))) (hf (.inr i))
  rw [hst,Fintype.sum_sum_type]
  simp only [he',Matrix.mulVec,dotProduct,expJac,Matrix.of_apply,
    add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [z,w,graph,ite_mul,mul_assoc]
end Newton
end TarskiLift
end
end
-- Module Ultra
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter ArchimedeanClass
open scoped Topology
noncomputable section
namespace TarskiDC
def FullResidue (M:Type*) [Field M] [LinearOrder M] [IsOrderedRing M]:Prop :=
  ∀r:ℝ,∃x:M,0≤ mk x∧stdPart x=r
abbrev U := Filter.hyperfilter ℕ
abbrev Up (M:Type*) := U.toFilter.Product fun _:ℕ=>M
def rep {M:Type*} (f:ℕ→M):Up M := (f:Up M)
variable {M:Type*} [L.Structure M]
theorem up_sent (M:Type*) [L.Structure M] (φ:L.Sentence):
    Up M⊨φ↔M⊨φ := by
  have:Nonempty M := ⟨zeroR M⟩
  rw [Ultraproduct.sentence_realize]
  exact Filter.eventually_const
theorem up_le (f g:ℕ→M):
    leR (rep f) (rep g)↔ ∀ᶠ i in U.toFilter,leR (f i) (g i) := by
  have h := relMap_quotient_mk' (L := L) (U.toFilter.productSetoid (fun _:ℕ=>M))
    rLe (![f,g]:Fin 2→ℕ→M)
  have hl:(fun j=>rep ((![f,g]:Fin 2→ℕ→M) j))=![rep f,rep g] := by
    funext j;fin_cases j<;>rfl
  have hr (i:ℕ):(fun j=>(![f,g]:Fin 2→ℕ→M) j i)=![f i,g i] := by
    funext j;fin_cases j<;>rfl
  unfold leR
  rw [←hl]
  refine h.trans ?_
  exact eventually_congr (Eventually.of_forall fun i=>by rw [hr])
def constMap (x:M):Up M := rep (fun _=>x)
theorem map_f {n:ℕ} (s:L.Functions n) (v:Fin n→M):
    Structure.funMap (L := L) s (fun i=>constMap (v i))=
    constMap (Structure.funMap (L := L) s v) :=
  Ultraproduct.funMap_cast (M := fun _:ℕ=>M) (u := U) s (fun i _=>v i)
section
variable [Field M] [LinearOrder M] [Field (Up M)] [LinearOrder (Up M)]
def diagonal (a:Agrees M) (b:Agrees (Up M)):M →+* Up M where
  toFun := constMap
  map_zero' := by
    rw [←a.zero,←b.zero]
    unfold zeroR
    rw [←map_f]
    exact congrArg _ (Subsingleton.elim _ _)
  map_one' := by
    rw [←a.one,←b.one]
    unfold oneR
    rw [←map_f]
    exact congrArg _ (Subsingleton.elim _ _)
  map_add' x y := by
    rw [←a.add,←b.add]
    unfold plus
    rw [←map_f]
    congr 1
    funext i;fin_cases i<;>rfl
  map_mul' x y := by
    rw [←a.mul,←b.mul]
    unfold times
    rw [←map_f]
    congr 1
    funext i;fin_cases i<;>rfl
variable [IsOrderedRing M] [IsOrderedRing (Up M)]
theorem up_full (a:Agrees M) (b:Agrees (Up M)):FullResidue (Up M) := by
  intro r
  obtain ⟨q,_,_,hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_seq_strictMono_tendsto
    Rat.cast_mono r
  let f := fun i=>(q i:M)
  let x := rep f
  have diag (t:ℚ):rep (fun _=>(t:M))=(t:Up M) := map_ratCast (diagonal a b) t
  have hl (s:ℚ) (hs:(s:ℝ)<r):(s:Up M)≤x := by
    rw [←diag,←b.le]
    apply (up_le _ _).mpr
    apply Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hq.eventually (lt_mem_nhds hs)] with i hi
    exact (a.le _ _).mpr (Rat.cast_le.mpr (Rat.cast_lt (K := ℝ) |>.mp hi).le)
  have hu (t:ℚ) (ht:r<(t:ℝ)):x≤(t:Up M) := by
    rw [←diag,←b.le]
    apply (up_le _ _).mpr
    apply Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hq.eventually (show ∀ᶠ z:ℝ in 𝓝 r,z<(t:ℝ) from Iio_mem_nhds ht)] with i hi
    exact (a.le _ _).mpr (Rat.cast_le.mpr (Rat.cast_lt (K := ℝ) |>.mp hi).le)
  obtain ⟨l,hlo⟩ := exists_rat_lt r
  obtain ⟨u,hup⟩ := exists_rat_gt r
  have hx:0≤ mk x := (le_min (mk_ratCast_nonneg l) (mk_ratCast_nonneg u)).trans
    (min_le_mk_of_le_of_le (hl l hlo) (hu u hup))
  refine ⟨x,hx,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn h
    exact hs'.not_ge (by simpa only [stdPart_ratCast] using stdPart_monotoneOn hx (mk_ratCast_nonneg s) (hu s hs))
  · by_contra! h
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn h
    exact hs.not_ge (by simpa only [stdPart_ratCast] using stdPart_monotoneOn (mk_ratCast_nonneg s) hx (hl s hs'))
end
end TarskiDC
namespace TarskiDC
end TarskiDC
end
end
-- Module NewtonLift
section
noncomputable section
namespace TarskiLift
open MvPolynomial ArchimedeanClass TarskiContract
variable {n l:ℕ} {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K]
def newtonMap (e:K→K) (g:Fin l→Fin n) (P:Equations n l)
    (B:Matrix (Fin n) (Fin n) K) (x:Fin n→K):Fin n→K :=
  x-B.mulVec (system e g P x)
def NewtonFixedPoint (e:K→K) (g:Fin l→Fin n) (P:Equations n l):Prop :=
  ∀(B:Matrix (Fin n) (Fin n) K) (c:Fin n→K) (r:K),
    let T := newtonMap e g P B
    0≤r→
    (∀x∈cube c r,T x∈cube c r)→
    (∀x∈cube c r,∀y∈cube c r,∀d:K,0≤d→
      (∀i,|x i-y i| ≤d)→∀i,|T x i-T y i| ≤d/2)→
    ∃x∈cube c r,T x=x
namespace Newton
variable {e:K→K} {g:Fin l→Fin n} {a:Coordinates n l→ℝ}
theorem inverse_lift (full:TarskiDC.FullResidue K) (J:Matrix (Fin n) (Fin n) ℝ)
    (hJ:J.det≠0):
    ∃B:Matrix (Fin n) (Fin n) K,(∀i j,FinVal (B i j) (J⁻¹ i j))∧B.det≠0 := by
  choose b hb hst using fun i j↦full (J⁻¹ i j)
  let B := Matrix.of b
  let W:Matrix (Fin n) (Fin n) (boundedAlgebra K) :=
    Matrix.of fun i j↦⟨b i j,hb i j⟩
  refine ⟨B,fun i j↦⟨hb i j,hst i j⟩,?_⟩
  have hW:(residue K).mapMatrix W=J⁻¹ := by
    ext i j
    exact hst i j
  have hv:(boundedAlgebra K).val.mapMatrix W=B := rfl
  intro h
  have hw:W.det=0 := by
    apply (show Function.Injective (boundedAlgebra K).val from Subtype.val_injective)
    rw [AlgHom.map_det,hv,h,map_zero]
  have h₀ := (residue K).map_det W
  rw [hw,map_zero,hW] at h₀
  have h₁ := J.det_nonsing_inv_mul_det (isUnit_iff_ne_zero.mpr hJ)
  rw [←h₀,zero_mul] at h₁
  exact zero_ne_one h₁
theorem mulVec_val {B:Matrix (Fin n) (Fin n) K} {M:Matrix (Fin n) (Fin n) ℝ}
    (hB:∀i j,FinVal (B i j) (M i j)) {u:Fin n→K} {v:Fin n→ℝ}
    (hv:∀j,FinVal (u j) (v j)) (i:Fin n):
    FinVal (B.mulVec u i) (M.mulVec v i) :=
  FinVal.sum Finset.univ (fun j↦(hB i j).mul (hv j))
theorem mulVec_change {B:Matrix (Fin n) (Fin n) K} {M:Matrix (Fin n) (Fin n) ℝ}
    (hB:∀i j,FinVal (B i j) (M i j)) {u v:Fin n→K} {d:K} {w:Fin n→ℝ}
    (hw:∀j,FinVal ((u j-v j)/d) (w j)) (i:Fin n):
    FinVal ((B.mulVec u i-B.mulVec v i)/d) (M.mulVec w i) := by
  have heq:(B.mulVec u i-B.mulVec v i)/d=
      B.mulVec (fun j↦(u j-v j)/d) i := by
    simp only [Matrix.mulVec,dotProduct,←Finset.sum_sub_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _↦by ring)
  rw [heq]
  exact mulVec_val hB hw i
theorem half (hE:TarskiDC.ExpLaws e) (P:Equations n l)
    (hreg:(expJac g P a).det≠0)
    (hexp:∀i,a (.inr i)=Real.exp (a (.inl (g i))))
    {B:Matrix (Fin n) (Fin n) K} (hB:∀i j,FinVal (B i j) ((expJac g P a)⁻¹ i j))
    {x y:Fin n→K} (hx:∀j,FinVal (x j) (a (.inl j)))
    (hy:∀j,FinVal (y j) (a (.inl j)))
    {d:K} (hd:0≤d) (hxy:∀j,|x j-y j| ≤d) (i:Fin n):
    |newtonMap e g P B x i-newtonMap e g P B y i| ≤d/2 := by
  rcases hd.eq_or_lt with h|hd
  · subst d
    have he:x=y := funext fun j↦sub_eq_zero.mp (abs_nonpos_iff.mp (hxy j))
    simp [he]
  let J := expJac g P a
  let v := fun j↦stdPart ((x j-y j)/d)
  have hi:J⁻¹.mulVec (J.mulVec v)=v := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hreg),
      Matrix.one_mulVec]
  have hs := mulVec_change hB (system_change hE P hexp hd hxy hx hy) i
  rw [hi] at hs
  have hfin := graph_change hE hd hxy (graph_val hE hexp hx) (graph_val hE hexp hy)
  have hv:FinVal ((x i-y i)/d) (v i) := ⟨hfin (.inl i),rfl⟩
  have hstep:FinVal ((newtonMap e g P B x i-newtonMap e g P B y i)/d) 0 := by
    simp only [newtonMap,Pi.sub_apply]
    rw [sub_sub_sub_comm (x i) _ (y i),sub_div]
    simpa only [sub_self] using hv.sub hs
  have hb := hstep.half_bound
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd] at hb
  linarith
theorem radius {u:Fin n→K} (hu:∀i,FinVal (u i) 0):
    ∃r:K,0≤r∧FinVal r 0∧∀i,|u i| ≤r/2 := by
  let s := ∑i,|u i|
  have hs:0≤ s := Finset.sum_nonneg (fun _ _↦abs_nonneg _)
  have hfs:FinVal s 0 := by
    simpa only [abs_zero,Finset.sum_const_zero] using
      FinVal.sum Finset.univ (fun i↦(hu i).absolute)
  refine ⟨s+s,add_nonneg hs hs,by simpa using hfs.add hfs,?_⟩
  intro i
  rw [add_self_div_two]
  exact Finset.single_le_sum (f := fun i↦ |u i|) (fun _ _↦abs_nonneg _) (Finset.mem_univ i)
theorem fixed_implies_zero (e:K→K) (g:Fin l→Fin n) (P:Equations n l)
    {B:Matrix (Fin n) (Fin n) K} (hdet:B.det≠0) {x:Fin n→K}
    (hx:newtonMap e g P B x=x):system e g P x=0 := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [Matrix.mulVec_zero]
  exact sub_eq_self.mp hx
end Newton
theorem newton (e:K→K) (g:Fin l→Fin n) (P:Equations n l) (a:Coordinates n l→ℝ)
    (hE:TarskiDC.ExpLaws e) (full:TarskiDC.FullResidue K) (hfix:NewtonFixedPoint e g P)
    (ha:∀k,aeval a (P k)=0) (hreg:(expJac g P a).det≠0)
    (hexp:∀i,a (.inr i)=Real.exp (a (.inl (g i)))):
    ∃z:Coordinates n l→K,(∀i,z (.inr i)=e (z (.inl (g i))))∧
      stdPart∘z=a∧(∀i,0≤ mk (z i))∧∀k,aeval z (P k)=0 := by
  choose c hfc hsc using fun i:Fin n↦full (a (.inl i))
  have hc:∀j,FinVal (c j) (a (.inl j)) := fun j↦⟨hfc j,hsc j⟩
  obtain ⟨B,hB,hdet⟩ := Newton.inverse_lift full (expJac g P a) hreg
  have hzero (k):FinVal (system e g P c k) 0 := by
    have h := FinVal.eval (Newton.graph_val hE hexp hc) (P k)
    rw [ha] at h
    exact h
  have hu (i):FinVal (B.mulVec (system e g P c) i) 0 := by
    simpa using Newton.mulVec_val hB (v := 0) hzero i
  obtain ⟨r,hr,hfr,hrb⟩ := Newton.radius hu
  have hbox (x) (hx:x∈cube c r) (i):FinVal (x i) (a (.inl i)) := by
    simpa only [sub_add_cancel,zero_add] using (hfr.squeeze (hx i)).add (hc i)
  have hmap:∀x∈cube c r,newtonMap e g P B x∈cube c r := by
    intro x hx i
    have hstep := Newton.half hE P hreg hexp hB (hbox x hx) hc hr hx i
    have hcenter: |newtonMap e g P B c i-c i| ≤r/2 := by
      simpa [newtonMap] using hrb i
    exact (abs_sub_le _ (newtonMap e g P B c i) _).trans (by linarith)
  obtain ⟨x,hx,hfixed⟩ := hfix B c r hr hmap (fun x hx y hy _ hd hxy↦
    Newton.half hE P hreg hexp hB (hbox x hx) (hbox y hy) hd hxy)
  have hz := Newton.graph_val hE hexp (hbox x hx)
  have heq := Newton.fixed_implies_zero e g P hdet hfixed
  exact ⟨graph e g x,fun _↦rfl,funext (fun i↦(hz i).2),
    fun i↦(hz i).1,fun i↦congrFun heq i⟩
end TarskiLift
end
end
-- Module DependentRank
section
noncomputable section
namespace TarskiLift
open MvPolynomial
variable {n l:ℕ} {E:Type} [Field E] [CharZero E]
def ExpRelations (g:Fin l→Fin n) (z:Coordinates n l→E):Prop :=
  (∀i,z (.inr i)≠0)∧∀(ι:Type) [Fintype ι] (b:ι→Fin l) (c:ι→ℤ),
    (∑i,c i•z (.inl (g (b i))))=0→(∏i,z (.inr (b i))^c i)=1
omit [CharZero E] in
theorem expRelations_of_addChar (e:AddChar E E)
    (g:Fin l→Fin n) (z:Coordinates n l→E)
    (he:∀i,z (.inr i)=e (z (.inl (g i)))):ExpRelations g z := by
  classical
  refine ⟨fun i↦(he i).symm▸(e.val_isUnit _).ne_zero,?_⟩
  intro ι _ b c h
  have hprod (s:Finset ι):(∏i∈s,z (.inr (b i))^c i)=
      e (∑i∈s,c i•z (.inl (g (b i)))) := by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert a s ha ih=>
      rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,e.map_add_eq_mul,
        e.map_zsmul_eq_zpow,he]
  rw [hprod,h,e.map_zero_eq_one]
section Dlog
variable {ι:Type} {V:Type} [AddCommGroup V] [Module E V] [Module ℚ V]
  (D:Derivation ℚ E V)
theorem dlog_prod (s:Finset ι) (y:ι→E) (hy:∀i,y i≠0):
    (∏i∈s,y i)⁻¹ •D (∏i∈s,y i)=∑i∈s,(y i)⁻¹ •D (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    have hu:(∏i∈s,y i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _↦hy i)
    rw [Finset.prod_insert ha,Finset.sum_insert ha,←ih,D.leibniz,smul_add,
      smul_smul,smul_smul,show (y a*∏i∈s,y i)⁻¹ *y a=(∏i∈s,y i)⁻¹ by
        field_simp [hy a],
      show (y a*∏i∈s,y i)⁻¹ *(∏i∈s,y i)=(y a)⁻¹ by
        field_simp [hy a],add_comm]
theorem dlog_zpow (y:E) (hy:y≠0) (c:ℤ):
    (y^c)⁻¹ •D (y^c)=c•(y⁻¹ •D y) := by
  rw [D.leibniz_zpow,smul_comm,smul_smul,zpow_sub₀ hy,zpow_one,
    div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ hy),one_mul]
theorem integer_relation_of_independent_defects [Fintype ι] (x y:ι→E)
    (hy:∀i,y i≠0) (hv:LinearIndependent E (fun i↦D (y i)-y i•D (x i)))
    (c:ι→ℤ) (hx:∑i,c i•x i=0) (hprod:∏i,y i^c i=1):
    ∀i,c i=0 := by
  have hs := dlog_prod D Finset.univ (fun i↦y i^c i) (fun i↦zpow_ne_zero _ (hy i))
  simp only [hprod,Derivation.map_one_eq_zero,smul_zero,dlog_zpow D _ (hy _)] at hs
  have ht := congrArg D hx
  simp only [map_sum,map_zsmul,map_zero] at ht
  have hh := Fintype.linearIndependent_iff.mp hv (fun i↦(c i:E)*(y i)⁻¹)
  have hh':∀i,(c i:E)*(y i)⁻¹ =0 := by
    apply hh
    simp only [mul_smul,smul_sub,inv_smul_smul₀ (hy _),Int.cast_smul_eq_zsmul,
      Finset.sum_sub_distrib,ht,←hs,sub_zero]
  intro i
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hh' i)).resolve_right (inv_ne_zero (hy i)))
end Dlog
theorem trdeg_le_of_regular_span (g:Fin l→Fin n) (P:Equations n l)
    (z:Coordinates n l→E) (hz:∀k,aeval z (P k)=0)
    (hreg:(expJac g P z).det≠0) (he:ExpRelations g z)
    {κ:Type} [Fintype κ] (u:κ→E)
    (hspan:∀i,z (.inl (g i))∈Submodule.span ℚ (Set.range u)):
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z))≤Fintype.card κ := by
  classical
  let F := IntermediateField.adjoin ℚ (Set.range z)
  let w:Coordinates n l→F := fun i↦⟨z i,IntermediateField.subset_adjoin ℚ _
    (Set.mem_range_self i)⟩
  have hw (k:Fin n):aeval w (P k)=0 := by
    apply F.val.injective
    change F.val (aeval w (P k))=F.val 0
    exact (comp_aeval_apply w F.val (P k)).trans ((hz k).trans (map_zero F.val).symm)
  have hwreg:(expJac g P w).det≠0 := by
    intro h
    apply hreg
    change (expJac g P (F.val∘w)).det=0
    exact (map_expJac_det F.val g P w).symm.trans
      ((congrArg F.val h).trans (map_zero F.val))
  have hwgen:IntermediateField.adjoin ℚ (Set.range w)= ⊤ := by
    apply top_unique
    rintro ⟨x,hx⟩ hmem
    clear hmem
    change x∈IntermediateField.adjoin ℚ (Set.range z) at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx=>
      obtain ⟨i,rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    | algebraMap r=>exact IntermediateField.algebraMap_mem _ r
    | add x y _ _ ihx ihy=>exact add_mem ihx ihy
    | mul x y _ _ ihx ihy=>exact mul_mem ihx ihy
    | inv x _ ih=>exact inv_mem ih
  let:Algebra.EssFiniteType ℚ F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range z))
  let D := KaehlerDifferential.D ℚ F
  let v (i:Fin l) := D (w (.inr i))-w (.inr i)•D (w (.inl (g i)))
  obtain ⟨ι,b,hb,hsp,hli⟩ := exists_linearIndependent' F v
  let:Finite ι := Finite.of_injective b hb
  let := Fintype.ofFinite ι
  let x (i:ι) := w (.inl (g (b i)))
  let y (i:ι) := w (.inr (b i))
  have hi:LinearIndependent ℚ (fun i↦z (.inl (g (b i)))) := by
    rw [←LinearIndependent.iff_fractionRing ℤ ℚ,Fintype.linearIndependent_iff]
    intro c hc
    have hy (i):y i≠0 := by
      intro h
      exact he.1 (b i) ((congrArg F.val h).trans (map_zero F.val))
    apply integer_relation_of_independent_defects D x y hy hli c
    · apply F.val.injective
      rw [map_sum,map_zero]
      simp only [map_zsmul]
      exact hc
    · apply F.val.injective
      rw [map_prod,map_one]
      simp only [map_zpow₀]
      exact he.2 ι b c hc
  have hc := linearIndependent_le_span' _ hi (Set.range u)
    (by rintro _ ⟨i,rfl⟩;exact hspan (b i))
  rw [←Cardinal.mk_fintype] at hc
  rw [←Support.DifferentialDimension.kaehler_rank_eq_trdeg ℚ F,←rank_top F Ω[F⁄ℚ],
    ←span_defects g P w hw hwreg hwgen,←hsp]
  exact (rank_span_le _).trans (Cardinal.mk_range_le.trans
    (hc.trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fintype κ))))
end TarskiLift
end
end
-- Module LinearConstraints
section
noncomputable section
namespace TarskiLift
open MvPolynomial
variable {n l:ℕ}
def row (g:Fin l→Fin n) (a:Coordinates n l→ℝ)
    (q:MvPolynomial (Coordinates n l) ℚ):Fin n→ℝ :=
  fun j↦aeval a (pderiv (.inl j) q)+
    ∑i,if g i=j then aeval a (pderiv (.inr i) q)*a (.inr i) else 0
theorem complete_rows (g:Fin l→Fin n) (P:Equations n l) (a:Coordinates n l→ℝ)
    (ha:∀k,aeval a (P k)=0) (hreg:(expJac g P a).det≠0)
    {ι:Type} [Finite ι] (R:ι→MvPolynomial (Coordinates n l) ℚ)
    (hR:∀i,aeval a (R i)=0) (hL:LinearIndependent ℝ (row g a∘R)):
    ∃Q:Equations n l,(∀k,aeval a (Q k)=0)∧(expJac g Q a).det≠0∧
      Set.range R⊆Set.range Q := by
  classical
  have hsi:LinearIndepOn ℝ (row g a) (Set.range R) :=
    (linearIndepOn_range_iff hL.injective.of_comp (row g a)).mpr hL
  let t := Set.range R∪Set.range P
  have hst:Set.range R⊆t := Set.subset_union_left
  let s := hsi.extend hst
  have hs:s⊆t := hsi.extend_subset hst
  have hsli:LinearIndependent ℝ (row g a∘(Subtype.val:s→_)) :=
    hsi.linearIndepOn_extend hst
  have hsp:Submodule.span ℝ (Set.range (row g a∘(Subtype.val:s→_)))= ⊤ := by
    have hP:LinearIndependent ℝ (row g a∘P) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hreg
    rw [Set.range_comp,Subtype.range_coe,hsi.span_image_extend_eq_span_image hst]
    apply top_unique
    rw [←hP.span_eq_top_of_card_eq_finrank' (by simp)]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨P i,Or.inr (Set.mem_range_self i),rfl⟩
  have hsfin:s.Finite := ((Set.finite_range R).union (Set.finite_range P)).subset hs
  let := hsfin.fintype
  have hcard:Fintype.card s=n := by
    rw [←Module.finrank_eq_card_basis (Module.Basis.mk hsli hsp.ge)]
    simp
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let Q:Equations n l := fun i↦(e i).val
  refine ⟨Q,?_,?_,?_⟩
  · intro i
    rcases hs (e i).property with ⟨j,hj⟩|⟨j,hj⟩
    · exact (congrArg (aeval a) hj.symm).trans (hR j)
    · exact (congrArg (aeval a) hj.symm).trans (ha j)
  · have h:LinearIndependent ℝ (expJac g Q a).row := hsli.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
  · intro q hq
    obtain ⟨i,hi⟩ := e.surjective ⟨q,hsi.subset_extend hst hq⟩
    exact ⟨i,congrArg Subtype.val hi⟩
theorem constrain_arguments (g:Fin l→Fin n) (hg:Function.Injective g)
    (P:Equations n l) (a:Coordinates n l→ℝ)
    (ha:∀k,aeval a (P k)=0) (hreg:(expJac g P a).det≠0)
    {κ:Type} [Fintype κ] (b:κ→Fin l)
    (hspan:∀i,a (.inl (g i))∈Submodule.span ℚ
      (Set.range fun j↦a (.inl (g (b j))))):
    ∃Q:Equations n l,(∀k,aeval a (Q k)=0)∧(expJac g Q a).det≠0∧
      ∀(K:Type) [Field K] [CharZero K] (z:Coordinates n l→K),
        (∀k,aeval z (Q k)=0)→
        ∀i,z (.inl (g i))∈Submodule.span ℚ (Set.range fun j↦z (.inl (g (b j)))) := by
  classical
  let I := {i:Fin l // i∉Set.range b}
  choose c hc using fun i:I↦(Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
  let R:I→MvPolynomial (Coordinates n l) ℚ := fun i↦
    X (.inl (g i))-∑j,C (c i j)*X (.inl (g (b j)))
  have ev {K:Type} [Field K] [CharZero K] (z:Coordinates n l→K) (i:I):
      aeval z (R i)=0↔(∑j,c i j•z (.inl (g (b j))))=z (.inl (g i)) := by
    unfold R
    rw [map_sub,sub_eq_zero,eq_comm]
    simp [map_sum,Rat.smul_def]
  have hR:∀i,aeval a (R i)=0 := fun i↦(ev a i).mpr (hc i)
  have hrow (i k:I):row g a (R i) (g k)=if i=k then 1 else 0 := by
    have hne (j:κ):b j≠k := fun hj↦k.property ⟨j,hj⟩
    simp [row,R,map_sum,Pi.single_apply,hg.eq_iff,hne,
      Subtype.val_inj]
  have hli:LinearIndependent ℝ (row g a∘R) := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    have h := congrFun hd (g i)
    simp only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,hrow,Pi.zero_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hji
      simp [hji]
    · simp
  obtain ⟨Q,hQ,hr,hs⟩ := complete_rows g P a ha hreg R hR hli
  refine ⟨Q,hQ,hr,?_⟩
  intro K _ _ z hz i
  by_cases hi:i∈Set.range b
  · obtain ⟨j,rfl⟩ := hi
    exact Submodule.subset_span (Set.mem_range_self j)
  · let k:I := ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hs (Set.mem_range_self k)
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c k,(ev z k).mp ?_⟩
    rw [←hj,hz]
end TarskiLift
end
end
-- Module DependentLift
section
noncomputable section
namespace TarskiLift
open MvPolynomial TarskiExponentialFunctionProblem ArchimedeanClass
variable {n l:ℕ} {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K]
theorem schanuel_subfamily (sc:RealSchanuelConjecture)
    (g:Fin l→Fin n) (z:Coordinates n l→ℝ)
    (hexp:∀i,z (.inr i)=Real.exp (z (.inl (g i))))
    {κ:Type} [Fintype κ] (b:κ→Fin l)
    (hli:LinearIndependent ℚ (fun j↦z (.inl (g (b j))))):
    (Fintype.card κ:Cardinal)≤Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range z)) := by
  let e := (Fintype.equivFin κ).symm
  let x:Fin (Fintype.card κ)→ℝ := fun i↦z (.inl (g (b (e i))))
  have hsub:Set.range x∪Set.range (Real.exp∘x)⊆Set.range z := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl (g (b (e i))),rfl⟩
    · exact ⟨.inr (b (e i)),hexp _⟩
  have h := IntermediateField.adjoin.mono ℚ _ _ hsub
  rw [trdeg_adjoin_eq]
  exact (sc _ x (hli.comp e e.injective)).trans (trdeg_le_of_injective
    (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h))
theorem boundedField_of_same_rank (sc:RealSchanuelConjecture)
    (g:Fin l→Fin n) (P:Equations n l) (z:Coordinates n l→K)
    (hf:∀i,0≤ mk (z i)) (hz:∀k,aeval z (P k)=0)
    (hreg:(expJac g P (stdPart∘z)).det≠0)
    (hexp:∀i,stdPart (z (.inr i))=Real.exp (stdPart (z (.inl (g i)))))
    (he:ExpRelations g z) {κ:Type} [Fintype κ] (b:κ→Fin l)
    (hli:LinearIndependent ℚ (fun j↦stdPart (z (.inl (g (b j))))))
    (hspan:∀i,z (.inl (g i))∈Submodule.span ℚ
      (Set.range fun j↦z (.inl (g (b j))))):
    BoundedField z := by
  let w:Coordinates n l→boundedAlgebra K := fun i↦⟨z i,hf i⟩
  let S := Algebra.adjoin ℚ (Set.range w)
  let f := (residue K).comp S.val
  have hupper:Algebra.trdeg ℚ S≤Fintype.card κ := by
    have hrw:(expJac g P w).det≠0 := by
      intro h
      exact hreg ((map_expJac_det (residue K) g P w).symm.trans
        ((congrArg (residue K) h).trans (map_zero _)))
    let j := (boundedAlgebra K).val
    have hr:(expJac g P z).det≠0 := by
      intro h
      exact hrw (Subtype.ext ((map_expJac_det j g P w).trans h))
    have hinj:Function.Injective (j.comp S.val).rangeRestrict := by
      intro a b h
      have hk:Function.Injective (j.comp S.val) :=
        (show Function.Injective j from Subtype.val_injective).comp Subtype.val_injective
      have hv := congrArg (fun x:(j.comp S.val).range↦x.val) h
      exact hk hv
    apply (trdeg_le_of_injective _ hinj).trans
    rw [AlgHom.range_comp,Subalgebra.range_val,show S=Algebra.adjoin ℚ (Set.range w) from rfl,
      ←Algebra.adjoin_image,←Set.range_comp,trdeg_adjoin_eq]
    exact trdeg_le_of_regular_span g P z hz hr he (fun i↦z (.inl (g (b i)))) hspan
  have hlower:(Fintype.card κ:Cardinal)≤Algebra.trdeg ℚ f.range := by
    unfold f S
    rw [AlgHom.range_comp,Subalgebra.range_val,←Algebra.adjoin_image,←Set.range_comp]
    exact schanuel_subfamily sc g (stdPart∘z) hexp b hli
  have hinj:Function.Injective f := by
    by_contra h
    have hni:¬Function.Injective f.rangeRestrict :=
      fun hi↦h (fun _ _ heq↦hi (Subtype.ext heq))
    exact (not_lt_of_ge (hupper.trans hlower))
      (Support.TranscendenceDrop.trdeg_lt_of_surjective_not_injective
        f.rangeRestrict f.rangeRestrict_surjective hni
          (hupper.trans_lt Cardinal.natCast_lt_aleph0))
  rw [boundedField_iff z hf]
  intro q hq
  have hw:aeval w q∈S := by
    unfold S
    rw [←aeval_range]
    exact ⟨q,rfl⟩
  have hh:f ⟨aeval w q,hw⟩=f 0 :=
    (comp_aeval_apply w (residue K) q).trans (hq.trans (map_zero f).symm)
  exact (comp_aeval_apply w (boundedAlgebra K).val q).symm.trans
    (congrArg (fun x:S↦(x.val:K)) (hinj hh))
theorem existsUnique_lift (sc:RealSchanuelConjecture)
    (g:Fin l→Fin n) (hg:Function.Injective g)
    (P:Equations n l) (a:Coordinates n l→ℝ) (G:(Coordinates n l→K)→Prop)
    (ha:∀k,aeval a (P k)=0) (hreg:(expJac g P a).det≠0)
    (hexp:∀i,a (.inr i)=Real.exp (a (.inl (g i))))
    (he:∀z,G z→ExpRelations g z)
    (hlift:∀Q:Equations n l,(∀k,aeval a (Q k)=0)→(expJac g Q a).det≠0→
      ∃! z,G z∧stdPart∘z=a∧(∀i,0≤ mk (z i))∧∀k,aeval z (Q k)=0):
    ∃! z,G z∧stdPart∘z=a∧BoundedField z := by
  let x (i:Fin l) := a (.inl (g i))
  obtain ⟨κ,b,hb,hsp,hli⟩ := exists_linearIndependent' ℚ x
  let:Finite κ := Finite.of_injective b hb
  let := Fintype.ofFinite κ
  have hspan (i):x i∈Submodule.span ℚ (Set.range (x∘b)) := by
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨Q,hQ,hr,hS⟩ := constrain_arguments g hg P a ha hreg b hspan
  obtain ⟨z,⟨hG,hst,hf,hz⟩,hu⟩ := hlift Q hQ hr
  subst a
  refine ⟨z,⟨hG,rfl,boundedField_of_same_rank sc g Q z hf hz hr hexp (he z hG) b hli
    (hS K z hz)⟩,?_⟩
  rintro y ⟨hy,hres,hb⟩
  refine hu y ⟨hy,hres,hb.coord,fun k↦?_⟩
  apply (boundedField_iff y hb.coord).mp hb
  rw [hres,hQ]
end TarskiLift
end
end
-- Module LocalLift
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
open ArchimedeanClass MvPolynomial
namespace TarskiDC
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n l:ℕ} (hA:Agrees K) (hE:ExpLaws (E:K→K)) (hD:DC K) (hR:FullResidue K)
include hA hD in
theorem newton_fixed (g:Fin l→Fin n) (P:Equations n l):
    NewtonFixedPoint (E:K→K) g P := by
  intro B c r T hr hm hc
  exact Defs.definable_fixed hA hD (T := T)
    (fun _ u i=>Defs.newtonTerm hA g P B u i) hr hm hc
include hA hE hD hR in
theorem fixed_lift (g:Fin l→Fin n) (P:Equations n l) (a:Coordinates n l→ℝ)
    (ha:∀k,aeval a (P k)=0) (hr:(expJac g P a).det≠0)
    (he:∀i,a (.inr i)=Real.exp (a (.inl (g i)))):
    ∃! z:Coordinates n l→K,(∀i,z (.inr i)=E (z (.inl (g i))))∧
      stdPart∘z=a∧(∀i,0≤ mk (z i))∧∀k,aeval z (P k)=0 := by
  obtain ⟨z,hz,hst,hf,hp⟩ := newton E g P a hE hR (newton_fixed hA hD g P) ha hr he
  refine ⟨z,⟨hz,hst,hf,hp⟩,?_⟩
  rintro w ⟨hw,hst',hf',hp'⟩
  exact unique_regular hE g P w z hf' hf (hst.trans hst'.symm) hw hz hp' hp (hst'.symm▸hr)
include hA hE hD hR in
theorem lift_regular (sc:RealSchanuelConjecture) (g:Fin l→Fin n)
    (hg:Function.Injective g) (P:Equations n l) (a:Coordinates n l→ℝ)
    (ha:∀k,aeval a (P k)=0) (hr:(expJac g P a).det≠0)
    (he:∀i,a (.inr i)=Real.exp (a (.inl (g i)))):
    ∃! z:Coordinates n l→K,(∀i,z (.inr i)=E (z (.inl (g i))))∧
      stdPart∘z=a∧BoundedField z := by
  let e:AddChar K K := ⟨E,hE.zero,hE.add⟩
  exact existsUnique_lift sc g hg P a (fun z=>∀i,z (.inr i)=E (z (.inl (g i))))
    ha hr he (fun z hz=>expRelations_of_addChar e g z hz)
    (fun Q hQ hrQ=>fixed_lift hA hE hD hR g Q a hQ hrQ he)
end TarskiDC
end
end
-- Module Concat
section
noncomputable section
namespace TarskiLift
open MvPolynomial
def RegularTuple {n:ℕ} (x:Fin n→ℝ):Prop :=
  ∃P:Equations n n,(∀k,aeval (graph Real.exp id x) (P k)=0)∧
    (expJac id P (graph Real.exp id x)).det≠0
namespace RegularTuple
variable {n r:ℕ}
end RegularTuple
end TarskiLift
end
end
-- Module Approx
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
open ArchimedeanClass MvPolynomial Filter
open scoped Topology
namespace TarskiDC
def RegularDensity:Prop :=
  ∀{n:ℕ} (a:Fin n→ℝ) {s:Set (Fin n→ℝ)},s∈𝓝 a→
    ∃x∈s,RegularTuple x∧∀p:MvPolynomial (Coordinates n n) ℚ,
      aeval (graph Real.exp id a) p=0→aeval (graph Real.exp id x) p=0
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n:ℕ} (hA:Agrees K) (hE:ExpLaws (E:K→K)) (hD:DC K) (hR:FullResidue K)
include hA hE hD hR in
theorem tuple_in_field (sc:RealSchanuelConjecture) (den:RegularDensity) (a:Fin n→ℝ):
    ∃v:Fin n→K,(∀i j,a i≤a j↔v i≤v j)∧
      ∀p:MvPolynomial (Coordinates n n) ℚ,
        aeval (graph Real.exp id a) p=0→aeval (graph E id v) p=0 := by
  let s := {x:Fin n→ℝ | ∀i j,a i<a j→x i<x j}
  have hs:s∈𝓝 a := by
    change ∀ᶠ x in 𝓝 a,∀i j,a i<a j→x i<x j
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h:a i<a j
    · have hop:IsOpen {x:Fin n→ℝ | x i<x j} :=
        isOpen_lt (continuous_apply i) (continuous_apply j)
      filter_upwards [hop.mem_nhds (show a∈{x:Fin n→ℝ | x i<x j} from h)]
      exact fun _ hx _=>hx
    · exact Eventually.of_forall fun _ h'=>(h h').elim
  obtain ⟨x,hx,⟨P,hp,hr⟩,hpres⟩ := den a hs
  obtain ⟨z,⟨hz,hsz,hb⟩,_⟩ := lift_regular hA hE hD hR sc id Function.injective_id P
    (graph Real.exp id x) hp hr (fun _=>rfl)
  let v (i:Fin n) := z (.inl i)
  have hgraph:graph E id v=z := by
    funext i
    cases i with
    | inl j=>rfl
    | inr j=>exact (hz j).symm
  have hzero (p:MvPolynomial (Coordinates n n) ℚ) (h:aeval (graph Real.exp id a) p=0):
      aeval (graph E id v) p=0 := by
    rw [hgraph]
    apply (boundedField_iff z hb.coord).mp hb
    rw [hsz]
    exact hpres p h
  have hl {i j} (h:a i<a j):v i<v j := by
    by_contra! hn
    have hst := stdPart_monotoneOn (hb.coord (.inl j)) (hb.coord (.inl i)) hn
    have h1:stdPart (z (.inl j))=x j := congrFun hsz (.inl j)
    have h2:stdPart (z (.inl i))=x i := congrFun hsz (.inl i)
    rw [h1,h2] at hst
    exact (hx i j h).not_ge hst
  refine ⟨v,fun i j=>⟨fun h=>?_,fun h=>le_of_not_gt (fun hh=>(hl hh).not_ge h)⟩,hzero⟩
  rcases h.eq_or_lt with h | h
  · have hsub := hzero (X (.inl i)-X (.inl j)) (by simp [graph,h])
    exact le_of_eq (sub_eq_zero.mp (by simpa [graph] using hsub))
  · exact (hl h).le
end TarskiDC
end
end
-- Module Diagram
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
noncomputable section
namespace TarskiDC
def Partial (K:Type) [Field K] [LinearOrder K] (e:K→K) (s:Set ℝ) (f:ℝ→K):Prop :=
  (∀z∈s,z=0→f z=0)∧
  (∀z∈s,z=1→f z=1)∧
  (∀x∈s,∀y∈s,∀z∈s,z=x+y→f z=f x+f y)∧
  (∀x∈s,∀z∈s,z= -x→f z= -f x)∧
  (∀x∈s,∀y∈s,∀z∈s,z=x*y→f z=f x*f y)∧
  (∀x∈s,∀y∈s,x≤y↔f x≤f y)∧
  (∀x∈s,∀z∈s,z=Real.exp x→f z=e (f x))
namespace FiniteDiagram
abbrev Idx := Finset ℝ
abbrev V := Ultrafilter.of (atTop:Filter Idx)
abbrev DProd (K:Type) := V.toFilter.Product fun _:Idx=>K
def cl {K:Type} (f:Idx→K):DProd K := (f:DProd K)
theorem large (x:ℝ): ∀ᶠ s:Idx in V.toFilter,x∈s :=
  (Filter.eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)
theorem eq_cl {K:Type} {f g:Idx→K} (h: ∀ᶠ i in V.toFilter,f i=g i):
    cl f=cl g := Quotient.sound h
theorem sent (K:Type) [L.Structure K] (φ:L.Sentence):DProd K⊨φ↔K⊨φ := by
  have:Nonempty K := ⟨zeroR K⟩
  rw [Ultraproduct.sentence_realize]
  exact Filter.eventually_const
variable {K:Type} [L.Structure K]
theorem d_le (f g:Idx→K):
    leR (cl f) (cl g)↔ ∀ᶠ i in V.toFilter,leR (f i) (g i) := by
  have h := relMap_quotient_mk' (L := L) (V.toFilter.productSetoid (fun _:Idx=>K))
    rLe (![f,g]:Fin 2→Idx→K)
  have hl:(fun j=>cl ((![f,g]:Fin 2→Idx→K) j))=![cl f,cl g] := by
    funext j;fin_cases j<;>rfl
  have hr (i:Idx):(fun j=>(![f,g]:Fin 2→Idx→K) j i)=![f i,g i] := by
    funext j;fin_cases j<;>rfl
  unfold leR
  rw [←hl]
  refine h.trans ?_
  exact eventually_congr (Eventually.of_forall fun i=>by rw [hr])
theorem d_fun {n:ℕ} (p:L.Functions n) (x:Fin n→Idx→K):
    Structure.funMap (L := L) p (fun i=>cl (x i))=
    cl (fun s=>Structure.funMap (L := L) p (fun i=>x i s)) :=
  Ultraproduct.funMap_cast (M := fun _:Idx=>K) (u := V) p x
theorem d_fun0 (p:L.Functions 0):
    Structure.funMap (L := L) p (Fin.elim0:Fin 0→DProd K)=
    cl (fun _=>Structure.funMap (L := L) p (Fin.elim0:Fin 0→K)) := by
  let x:Fin 0→Idx→K := Fin.elim0
  have hl:(fun i=>cl (x i))=Fin.elim0 := Subsingleton.elim _ _
  have hr (s:Idx):(fun i=>x i s)=Fin.elim0 := Subsingleton.elim _ _
  simpa only [hl,hr] using d_fun p x
theorem d_fun1 (p:L.Functions 1) (f:Idx→K):
    Structure.funMap (L := L) p ![cl f]=cl (fun s=>Structure.funMap (L := L) p ![f s]) := by
  let x:Fin 1→Idx→K := ![f]
  have hl:(fun i=>cl (x i))=![cl f] := by funext j;fin_cases j;rfl
  have hr (s:Idx):(fun i=>x i s)=![f s] := by funext j;fin_cases j;rfl
  simpa only [hl,hr] using d_fun p x
theorem d_fun2 (p:L.Functions 2) (f g:Idx→K):
    Structure.funMap (L := L) p ![cl f,cl g]=
    cl (fun s=>Structure.funMap (L := L) p ![f s,g s]) := by
  let x:Fin 2→Idx→K := ![f,g]
  have hl:(fun i=>cl (x i))=![cl f,cl g] := by funext j;fin_cases j<;>rfl
  have hr (s:Idx):(fun i=>x i s)=![f s,g s] := by funext j;fin_cases j<;>rfl
  simpa only [hl,hr] using d_fun p x
end FiniteDiagram
open FiniteDiagram in
theorem diagram {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (a:Agrees K) (h:K⊨dcTheory)
    (part:∀s:Finset ℝ,∃f:ℝ→K,Partial K E ↑s f):
    ∃(N:Type) (_:L.Structure N) (_:Field N) (_:LinearOrder N) (_:IsOrderedRing N),
      Agrees N∧ExpLaws (E:N→N)∧DC N∧(K≅[L] N)∧∃f:ℝ→N,Partial N E Set.univ f := by
  choose F hF using part
  have hu:DProd K⊨dcTheory := Theory.model_iff _ |>.mpr fun φ hφ=>
    (sent K φ).mpr ((Theory.model_iff _).mp h φ hφ)
  obtain ⟨g,p,j,b,hE⟩ := field_exists (Theory.model_union_iff.mp hu).1
  have heq:K≅[L] DProd K := elementarilyEquivalent_iff.mpr fun φ=>(sent K φ).symm
  let f:ℝ→Idx→K := fun x s=>F s x
  refine ⟨DProd K,inferInstance,g,p,j,b,hE,(dc_model hu).2,heq,
    (fun x=>cl (f x)),?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro z _ hz
    rw [←b.zero]
    unfold zeroR
    rw [d_fun0]
    apply eq_cl
    filter_upwards [large z] with s hs
    exact ((hF s).1 z hs hz).trans a.zero.symm
  · intro z _ hz
    rw [←b.one]
    unfold oneR
    rw [d_fun0]
    apply eq_cl
    filter_upwards [large z] with s hs
    exact ((hF s).2.1 z hs hz).trans a.one.symm
  · intro x _ y _ z _ hz
    rw [←b.add]
    unfold plus
    rw [d_fun2]
    apply eq_cl
    filter_upwards [large x,large y,large z] with s hx hy hz'
    exact ((hF s).2.2.1 x hx y hy z hz' hz).trans (a.add _ _).symm
  · intro x _ z _ hz
    rw [←b.neg,d_fun1]
    apply eq_cl
    filter_upwards [large x,large z] with s hx hz'
    exact ((hF s).2.2.2.1 x hx z hz' hz).trans (a.neg _).symm
  · intro x _ y _ z _ hz
    rw [←b.mul]
    unfold times
    rw [d_fun2]
    apply eq_cl
    filter_upwards [large x,large y,large z] with s hx hy hz'
    exact ((hF s).2.2.2.2.1 x hx y hy z hz' hz).trans (a.mul _ _).symm
  · intro x _ y _
    rw [←b.le,d_le]
    have hc:(∀ᶠ _s in V.toFilter,x≤y)↔x≤y := Filter.eventually_const
    refine hc.symm.trans (eventually_congr ?_)
    filter_upwards [large x,large y] with s hx hy
    exact ((hF s).2.2.2.2.2.1 x hx y hy).trans (a.le _ _).symm
  · intro x _ z _ hz
    unfold E
    rw [d_fun1]
    apply eq_cl
    filter_upwards [large x,large z] with s hx hz'
    exact (hF s).2.2.2.2.2.2 x hx z hz' hz
end TarskiDC
end
end
-- Module Restricted
section
open FirstOrder FirstOrder.Language OMA.TarskiH3
noncomputable section
namespace TarskiDC
abbrev restricted (K:Type) [Field K] [LinearOrder K] (e:K→K):L.Structure K :=
  letI:Ring.CompatibleRing K := Ring.compatibleRingOfRing K
  letI:Language.order.Structure K := orderStructure K
  letI:Language.exp.Structure K := {
    funMap {n} f := match n,f with
      | _,.exp=>fun x=>if -1<x 0∧x 0<1 then e (x 0) else 0}
  inferInstance
def restrictedSub (S:L.Substructure ℝ):
    letI:L.Structure ℝ := restricted ℝ Real.exp
    L.Substructure ℝ := by
  refine @Substructure.mk L ℝ (restricted ℝ Real.exp) S.carrier ?_
  intro n a x hx
  rcases a with a | (a | a)
  · exact S.fun_mem (Sum.inl a) x hx
  · cases a
    change (if -1<x 0∧x 0<1 then Real.exp (x 0) else 0)∈S.carrier
    split
    · exact S.fun_mem fExp x hx
    · exact S.fun_mem fZero Fin.elim0 (fun j=>Fin.elim0 j)
  · exact Empty.elim a
theorem restrict_embed {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K] {e:K→K}
    (S:L.Substructure ℝ) (f:S→K) (hinj:Function.Injective f)
    (h0:∀z:S,z.val=0→f z=0)
    (h1:∀z:S,z.val=1→f z=1)
    (hadd:∀x y z:S,z.val=x.val+y.val→f z=f x+f y)
    (hneg:∀x z:S,z.val= -x.val→f z= -f x)
    (hmul:∀x y z:S,z.val=x.val*y.val→f z=f x*f y)
    (hle:∀x y:S,x.val≤y.val↔f x≤f y)
    (hexp:∀x z:S,z.val=Real.exp x.val→f z=e (f x)):
    letI:L.Structure K := restricted K e
    letI:L.Structure ℝ := restricted ℝ Real.exp
    ∃g:(restrictedSub S) ↪[L] K,∀x:restrictedSub S,g x=f x := by
  let u:S := ⟨1,S.fun_mem fOne Fin.elim0 (fun i=>Fin.elim0 i)⟩
  let v:S := ⟨-1,S.fun_mem fNeg (fun _=>1) (fun _=>u.property)⟩
  have hu:f u=1 := h1 u rfl
  have hv:f v= -1 := (hneg u v rfl).trans (congrArg Neg.neg hu)
  have window (x:S):(-1<x.val∧x.val<1)↔(-1<f x∧f x<1) := by
    change (v.val<x.val∧x.val<u.val)↔_
    rw [←hv,←hu]
    simp only [←not_le,hle]
  have hclip (x z:S)
      (hz:z.val=if -1<x.val∧x.val<1 then Real.exp x.val else 0):
      f z=if -1<f x∧f x<1 then e (f x) else 0 := by
    by_cases hx: -1<x.val∧x.val<1
    · rw [if_pos hx] at hz
      rw [if_pos ((window x).mp hx)]
      exact hexp x z hz
    · rw [if_neg hx] at hz
      rw [if_neg (mt (window x).mpr hx)]
      exact h0 z hz
  let:L.Structure K := restricted K e
  let:L.Structure ℝ := restricted ℝ Real.exp
  refine ⟨{toFun := f,inj' := hinj,map_fun' := ?_,map_rel' := ?_},fun _=>rfl⟩
  · intro n a x
    rcases a with a | (a | a)
    · cases a
      · exact hadd (x 0) (x 1) _ rfl
      · exact hmul (x 0) (x 1) _ rfl
      · exact hneg (x 0) _ rfl
      · exact h0 _ rfl
      · exact h1 _ rfl
    · cases a
      exact hclip (x 0) _ rfl
    · exact Empty.elim a
  · intro n a x
    rcases a with a | (a | a)
    · exact Empty.elim a
    · exact Empty.elim a
    · cases a
      exact (hle (x 0) (x 1)).symm
end TarskiDC
end
end
-- Module Finite
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
open MvPolynomial
namespace TarskiDC
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  (hA:Agrees K) (hE:ExpLaws (E:K→K)) (hD:DC K) (hR:FullResidue K)
include hA hE hD hR in
theorem finite_part (sc:RealSchanuelConjecture) (den:RegularDensity) (s:Finset ℝ):
    ∃f:ℝ→K,Partial K E ↑s f := by
  classical
  let n := Fintype.card s
  let e:s ≃ Fin n := Fintype.equivFin s
  let a (i:Fin n):ℝ := (e.symm i).val
  obtain ⟨v,ho,hp⟩ := tuple_in_field hA hE hD hR sc den a
  let t (i:Fin n):MvPolynomial (Coordinates n n) ℚ := X (.inl i)
  let w (i:Fin n):MvPolynomial (Coordinates n n) ℚ := X (.inr i)
  let f (x:ℝ):K := if h:x∈s then v (e ⟨x,h⟩) else 0
  have index (x) (hx:x∈(↑s:Set ℝ)):∃i,a i=x∧v i=f x :=
    ⟨e ⟨x,hx⟩,by simp [a],by simp [f,show x∈s from hx]⟩
  refine ⟨f,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz he
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [←hk']
    simpa [graph,t] using hp (t k) (by simp [graph,t,hk,he])
  · intro z hz he
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [←hk']
    simpa [graph,t,sub_eq_zero] using hp (t k-1) (by simp [graph,t,hk,he])
  · intro x hx y hy z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨j,hj,hj'⟩ := index y hy
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [←hk',←hj',←hi']
    simpa [graph,t,sub_eq_zero] using hp (t k-(t i+t j)) (by simp [graph,t,hi,hj,hk,he])
  · intro x hx z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [←hk',←hi']
    apply eq_neg_of_add_eq_zero_left
    simpa [graph,t] using hp (t k+t i) (by simp [graph,t,hi,hk,he])
  · intro x hx y hy z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨j,hj,hj'⟩ := index y hy
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [←hk',←hj',←hi']
    simpa [graph,t,sub_eq_zero] using hp (t k-t i*t j) (by simp [graph,t,hi,hj,hk,he])
  · intro x hx y hy
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨j,hj,hj'⟩ := index y hy
    simpa only [hi,hj,hi',hj'] using ho i j
  · intro x hx z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [←hk',←hi']
    simpa [graph,t,w,sub_eq_zero] using hp (t k-w i) (by simp [graph,t,w,hi,hk,he])
def ReductEmb (K:Type) [Field K] [LinearOrder K] (e:K→K):Prop :=
  letI:L.Structure K := restricted K e
  letI:L.Structure ℝ := restricted ℝ Real.exp
  Nonempty (ℝ ↪[L] K)
omit [L.Structure K] in
theorem restrict_total {e:K→K} {f:ℝ→K} (h:Partial K e Set.univ f):
    ReductEmb K e := by
  obtain ⟨h0,h1,ha,hn,hm,ho,he⟩ := h
  have hinj:Function.Injective f := fun x y hxy=>
    le_antisymm ((ho x trivial y trivial).mpr hxy.le) ((ho y trivial x trivial).mpr hxy.ge)
  let S:L.Substructure ℝ := ⊤
  have hh := restrict_embed (e := e) S (fun x=>f x.val) (hinj.comp Subtype.val_injective)
    (fun z=>h0 _ trivial) (fun z=>h1 _ trivial)
    (fun x y z=>ha _ trivial _ trivial _ trivial)
    (fun x z=>hn _ trivial _ trivial) (fun x y z=>hm _ trivial _ trivial _ trivial)
    (fun x y=>ho _ trivial _ trivial) (fun x z=>he _ trivial _ trivial)
  let:L.Structure K := restricted K e
  let:L.Structure ℝ := restricted ℝ Real.exp
  obtain ⟨g,_⟩ := hh
  have htop:restrictedSub S=(⊤ :L.Substructure ℝ) := by ext;rfl
  rw [htop] at g
  exact ⟨g.comp (Substructure.topEquiv.symm.toEmbedding)⟩
end TarskiDC
end
end
-- Module WitnessFlow
section
noncomputable section
namespace TarskiLift.Witness
open MvPolynomial Filter
open scoped Topology
variable {n:ℕ}
abbrev Poly (n:ℕ) := MvPolynomial (Coordinates n n) ℚ
def ev (p:Poly n) (x:Fin n→ℝ):ℝ := aeval (graph Real.exp id x) p
theorem smooth (p:Poly n):ContDiff ℝ 1 (ev p) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C r=>
    simp only [aeval_C]
    exact contDiff_const
  | add p q hp hq=>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp=>
    simp only [map_mul,aeval_X]
    apply hp.mul
    cases i<;>simp only [graph,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,id_eq]<;>
      fun_prop
theorem path_unique {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g:ℝ→E} {H:E→E} (hH:ContDiff ℝ 1 H)
    (hf: ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt f (H (f t)) t)
    (hg: ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt g (H (g t)) t) (he:f 0=g 0):
    f =ᶠ[𝓝 (0:ℝ)] g := by
  obtain ⟨k,U,hU,hl⟩ := (hH.contDiffAt (x := f 0)).exists_lipschitzOnWith
  have hfU: ∀ᶠ t in 𝓝 (0:ℝ),f t∈U :=
    hf.self_of_nhds.continuousAt.eventually hU
  have hgU: ∀ᶠ t in 𝓝 (0:ℝ),g t∈U :=
    hg.self_of_nhds.continuousAt.eventually (he▸hU)
  exact ODE_solution_unique_of_eventually (v := fun _↦H) (s := fun _↦U)
    (Eventually.of_forall fun _↦hl) (hf.and hfU) (hg.and hgU) he
theorem preserving_curve (x:Fin n→ℝ) (F:(Fin n→ℝ)→Fin n→ℝ)
    (hF:ContDiff ℝ 1 F) (D:Poly n→Poly n)
    (hd:∀(p:Poly n) (γ:ℝ→Fin n→ℝ) (t:ℝ),HasDerivAt γ (F (γ t)) t→
      HasDerivAt (fun s↦ev p (γ s)) (ev (D p) (γ t)) t)
    (htan:∀p:Poly n,ev p x=0→ev (D p) x=0):
    ∃γ:ℝ→Fin n→ℝ,γ 0=x∧ ∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt γ (F (γ t)) t∧∀p:Poly n,ev p x=0→ev p (γ t)=0 := by
  let I:Ideal (Poly n) := RingHom.ker (aeval (graph Real.exp id x)).toRingHom
  have hI (p:Poly n):p∈I↔ev p x=0 := Iff.rfl
  obtain ⟨m,q,hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  have qzero (i):ev (q i) x=0 := by
    rw [←hI,←hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have repr (p:Poly n) (hp:ev p x=0):∃c:Fin m→Poly n,∑j,c j*q j=p := by
    rw [←hI,←hq] at hp
    exact (Submodule.mem_span_range_iff_exists_fun _).mp hp
  choose c hc using fun i↦repr (D (q i)) (htan _ (qzero i))
  obtain ⟨γ,h0,ε,hε,hflow⟩ :=
    (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hγ: ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt γ (F (γ t)) t :=
    mem_of_superset (Ioo_mem_nhds (by linarith:(0:ℝ)-ε<0)
      (by linarith:(0:ℝ)<0+ε)) hflow
  let H:(Fin n→ℝ)×(Fin m→ℝ)→(Fin n→ℝ)×(Fin m→ℝ) :=
    fun z↦(F z.1,fun i↦∑j,ev (c i j) z.1*z.2 j)
  have hH:ContDiff ℝ 1 H := by
    have hsm := fun i j↦smooth (c i j)
    unfold H
    fun_prop
  let u := fun t i↦ev (q i) (γ t)
  let f := fun t↦(γ t,u t)
  let g := fun t↦(γ t,(0:Fin m→ℝ))
  have hf: ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt f (H (f t)) t := by
    filter_upwards [hγ] with t ht
    apply ht.prodMk
    apply hasDerivAt_pi.mpr
    intro i
    have h := hd (q i) γ t ht
    rw [←hc i] at h
    simp only [ev,map_sum,map_mul] at h
    exact h
  have hg: ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt g (H (g t)) t := by
    filter_upwards [hγ] with t ht
    apply ht.prodMk
    apply hasDerivAt_pi.mpr
    intro i
    simp only [g,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  have he:f 0=g 0 := by
    refine Prod.ext rfl ?_
    funext i
    change ev (q i) (γ 0)=0
    rw [h0,qzero]
  refine ⟨γ,h0,?_⟩
  filter_upwards [hγ,path_unique hH hf hg he] with t ht het
  refine ⟨ht,fun p hp↦?_⟩
  have hu (i):ev (q i) (γ t)=0 := congrFun (congrArg Prod.snd het) i
  obtain ⟨d,hd'⟩ := repr p hp
  rw [←hd']
  unfold ev at hu ⊢
  simp [map_sum,hu]
end TarskiLift.Witness
end
end
-- Module WitnessJacobian
section
noncomputable section
namespace TarskiLift.Witness
open MvPolynomial
variable {n:ℕ}
abbrev jac (P:Equations n n) (x:Fin n→ℝ) :=
  expJac id P (graph Real.exp id x)
def detPoly (P:Equations n n):Poly n :=
  (expJac id P (X:Coordinates n n→Poly n)).det
theorem ev_detPoly (P:Equations n n) (x:Fin n→ℝ):
    ev (detPoly P) x=(jac P x).det := by
  unfold ev detPoly
  rw [map_expJac_det]
  simp [Function.comp_def,jac]
def grad (p:Poly n) (x:Fin n→ℝ) (j:Fin n):ℝ :=
  ev (pderiv (.inl j) p) x+ev (pderiv (.inr j) p) x*Real.exp (x j)
theorem jac_row (P:Equations n n) (x:Fin n→ℝ) (k:Fin n):
    jac P x k=grad (P k) x := by
  funext j
  simp [jac,expJac,grad,ev,graph]
theorem jac_replace (P:Equations n n) (x:Fin n→ℝ) (k:Fin n) (p:Poly n):
    jac (Function.update P k p) x=(jac P x).updateRow k (grad p x) := by
  ext i j
  by_cases hi:i=k
  · subst i
    rw [jac_row,Function.update_self,Matrix.updateRow_self]
  · rw [jac_row,Function.update_of_ne hi,Matrix.updateRow_ne hi,jac_row]
theorem grad_coord (x:Fin n→ℝ) (i:Fin n):
    grad (X (.inl i)) x=Pi.single i 1 := by
  funext j
  simp [grad,ev,Pi.single_apply,eq_comm]
def D (P:Equations n n) (k:Fin n) (p:Poly n):Poly n :=
  detPoly (Function.update P k p)
def field (P:Equations n n) (k:Fin n) (x:Fin n→ℝ):Fin n→ℝ :=
  fun i↦ev (D P k (X (.inl i))) x
theorem field_cofactor (P:Equations n n) (k:Fin n) (x:Fin n→ℝ) (i:Fin n):
    field P k x i=(jac P x).adjugate i k := by
  unfold field D
  rw [ev_detPoly,jac_replace,grad_coord,Matrix.adjugate_apply]
theorem ev_D (P:Equations n n) (k:Fin n) (p:Poly n) (x:Fin n→ℝ):
    ev (D P k p) x=∑j,grad p x j*field P k x j := by
  unfold D
  rw [ev_detPoly,jac_replace,←Matrix.cramer_transpose_apply,
    Matrix.cramer_eq_adjugate_mulVec,←Matrix.adjugate_transpose]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,field_cofactor]
  exact Finset.sum_congr rfl (fun _ _↦mul_comm _ _)
theorem deriv_along_field (P:Equations n n) (k:Fin n) (p:Poly n) (γ:ℝ→Fin n→ℝ)
    (t:ℝ) (hγ:HasDerivAt γ (field P k (γ t)) t):
    HasDerivAt (fun s↦ev p (γ s)) (ev (D P k p) (γ t)) t := by
  let z := graph Real.exp (id:Fin n→Fin n)
  let d:Coordinates n n→(Fin n→ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun j↦ContinuousLinearMap.proj j)
      (fun i↦Real.exp (γ t i)•ContinuousLinearMap.proj i)
  have hd:∀i,HasStrictFDerivAt (fun y↦z y i) (d i) (γ t) := by
    rintro (j|i)
    · exact hasStrictFDerivAt_apply j (γ t)
    · exact (hasStrictFDerivAt_apply i (γ t)).exp
  have h := (hasStrictFDerivAt_aeval (γ t) z d hd p).hasFDerivAt.comp_hasDerivAt t hγ
  apply h.congr_deriv
  rw [ev_D,Fintype.sum_sum_type]
  simp [sum_apply,smul_apply,d,z,grad,ev,add_mul,Finset.sum_add_distrib,mul_assoc]
end TarskiLift.Witness
end
end
-- Module RegularWitness
section
noncomputable section
namespace TarskiLift
open MvPolynomial Filter
open scoped Topology
variable {n:ℕ}
namespace Witness
theorem move_to_rational (x:Fin n→ℝ) (P:Equations n n) (k:Fin n)
    (hreg:(jac P x).det≠0) (htan:∀p:Poly n,ev p x=0→ev (D P k p) x=0)
    {s:Set (Fin n→ℝ)} (hs:s∈𝓝 x):
    ∃y∈s,(jac P y).det≠0∧(∀p,ev p x=0→ev p y=0)∧
      ∃q:ℚ,ev (P k) y=(q:ℝ) := by
  have hF:ContDiff ℝ 1 (field P k) :=
    contDiff_pi.mpr fun i↦smooth (D P k (X (.inl i)))
  obtain ⟨γ,h0,hγ⟩ :=
    preserving_curve x (field P k) hF (D P k) (deriv_along_field P k) htan
  have hcont := hγ.self_of_nhds.1.continuousAt
  let f := fun t↦ev (P k) (γ t)
  let f' := fun t↦ev (D P k (P k)) (γ t)
  have hf: ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt f (f' t) t :=
    hγ.mono fun t ht↦deriv_along_field P k (P k) γ t ht.1
  have hc:ContinuousAt f' 0 :=
    (smooth (D P k (P k))).continuous.continuousAt.comp hcont
  have hd := hasStrictDerivAt_of_hasDerivAt_of_continuousAt hf hc
  have hn:f' 0≠0 := by
    unfold f' D
    rw [h0,Function.update_eq_self,ev_detPoly]
    exact hreg
  let U := {t | γ t∈s∧(jac P (γ t)).det≠0∧
    ∀p:Poly n,ev p x=0→ev p (γ t)=0}
  have hU:U∈𝓝 (0:ℝ) := by
    have h₁ := hcont.eventually (show ∀ᶠ y in 𝓝 (γ 0),y∈s from by rw [h0];exact hs)
    have h₂: ∀ᶠ t in 𝓝 (0:ℝ),ev (detPoly P) (γ t)≠0 :=
      ((smooth (detPoly P)).continuous.continuousAt.comp hcont).eventually
        (eventually_ne_nhds (by rw [Function.comp_apply,h0,ev_detPoly];exact hreg))
    filter_upwards [h₁,h₂,hγ] with t ht1 ht2 ht
    exact ⟨ht1,by rwa [ev_detPoly] at ht2,ht.2⟩
  have him:f '' U∈𝓝 (f 0) := by
    rw [←hd.map_nhds_eq hn]
    exact image_mem_map hU
  obtain ⟨q,t,ht,he⟩ := Rat.denseRange_cast.mem_nhds him
  exact ⟨γ t,ht.1,ht.2.1,ht.2.2,q,he⟩
theorem extend_one (x:Fin n→ℝ) (P:Equations n n) (k:Fin n)
    (hreg:(jac P x).det≠0) {s:Set (Fin n→ℝ)} (hs:s∈𝓝 x):
    ∃y∈s,(∀p,ev p x=0→ev p y=0)∧∃p:Poly n,ev p y=0∧
      (jac (Function.update P k p) y).det≠0 := by
  by_cases ht:∀p:Poly n,ev p x=0→ev (D P k p) x=0
  · obtain ⟨y,hy,hr,hrel,q,hq⟩ := move_to_rational x P k hreg ht hs
    refine ⟨y,hy,hrel,P k-C q,?_,?_⟩
    · unfold ev at hq ⊢
      simp [hq]
    · have hg:grad (P k-C q) y=jac P y k := by
        rw [jac_row]
        funext j
        simp [grad,ev]
      rw [jac_replace,hg,Matrix.updateRow_eq_self]
      exact hr
  · push Not at ht
    obtain ⟨p,hp,hp'⟩ := ht
    refine ⟨x,mem_of_mem_nhds hs,fun _ h↦h,p,hp,?_⟩
    rwa [D,ev_detPoly] at hp'
end Witness
open Witness
theorem exists_regular_near (a:Fin n→ℝ) {s:Set (Fin n→ℝ)} (hs:s∈𝓝 a):
    ∃x∈s,RegularTuple x∧∀p:MvPolynomial (Coordinates n n) ℚ,
      aeval (graph Real.exp id a) p=0→aeval (graph Real.exp id x) p=0 := by
  have aux (S:Finset (Fin n)):
      ∃x∈interior s,(∀p,ev p a=0→ev p x=0)∧
        ∃P:Equations n n,(jac P x).det≠0∧∀i∈S,ev (P i) x=0 := by
    induction S using Finset.induction_on with
    | empty=>
      let P:Equations n n := fun i↦X (.inl i)
      have hJ:jac P a=1 := by
        ext i j
        rw [jac_row]
        simp [P,grad_coord,Pi.single_apply,Matrix.one_apply,eq_comm]
      exact ⟨a,mem_interior_iff_mem_nhds.mpr hs,fun _ h↦h,P,by simp [hJ],by simp⟩
    | @insert k S hk ih=>
      obtain ⟨x,hx,hx',P,hreg,hP⟩ := ih
      obtain ⟨y,hy,hrel,p,hp,hp'⟩ :=
        extend_one x P k hreg (isOpen_interior.mem_nhds hx)
      refine ⟨y,hy,fun p h↦hrel _ (hx' p h),Function.update P k p,hp',?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [Function.update_self]
        exact hp
      · rw [Function.update_of_ne (show i≠k from fun he↦hk (he▸hi))]
        exact hrel _ (hP i hi)
  obtain ⟨x,hx,hrel,P,hreg,hP⟩ := aux Finset.univ
  exact ⟨x,interior_subset hx,⟨P,fun i↦hP i (Finset.mem_univ i),hreg⟩,hrel⟩
end TarskiLift
end
end
-- Module RestrictedDC
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3
namespace TarskiDC
namespace Restrict
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K]
variable {α:Type} {n:ℕ}
private abbrev Fn (f:(α→K)→K) := (Set.univ:Set K).DefinableFun L f
private abbrev MapD (f:(α→K)→Fin n→K) := (Set.univ:Set K).DefinableMap L f
private def symbol (g:L.Functions n) (x:Fin n→K):K :=
  let e:K→K := E
  letI:L.Structure K := restricted K e
  Structure.funMap g x
private def term (t:L.Term α) (v:α→K):K :=
  let e:K→K := E
  letI:L.Structure K := restricted K e
  t.realize v
def realize (φ:L.BoundedFormula Empty n) (v:Fin n→K):Prop :=
  let e:K→K := E
  letI:L.Structure K := restricted K e
  φ.Realize Empty.elim v
omit [Field K] [LinearOrder K] in
private theorem td_fn {f:(α→K)→K} (h:Defs.Td f):Fn f :=
  h.definable_tupleGraph
omit [Field K] [LinearOrder K] in
private theorem map_snoc {g:(α→K)→Fin n→K} {y:(α→K)→K}
    (hg:MapD g) (hy:Fn y):
    MapD (fun v=>(Fin.snoc (g v) (y v):Fin (n+1)→K)) := by
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [Fin.snoc_last]
    exact hy
  · simp only [Fin.snoc_castSucc]
    exact hg j
variable [IsOrderedRing K] (ha:Agrees K)
include ha
private theorem symbol_def (g:L.Functions n):Fn (symbol g:(Fin n→K)→K) := by
  rcases g with g | (g | g)
  · cases g
    · exact td_fn (Defs.add ha (Defs.var 0) (Defs.var 1))
    · exact td_fn (Defs.mul ha (Defs.var 0) (Defs.var 1))
    · exact td_fn (Defs.neg ha (Defs.var 0))
    · exact td_fn (Defs.const 0)
    · exact td_fn (Defs.const 1)
  · cases g
    have hp:Defs.D (fun v:Fin 1→K=> -1<v 0∧v 0<1) := by
      simp only [←not_le]
      exact Defs.conj (Defs.le ha (Defs.var 0) (Defs.const (-1:K))).compl
        (Defs.le ha (Defs.const (1:K)) (Defs.var 0)).compl
    exact Set.DefinableFun.ite (p := fun v:Fin 1→K=> -1<v 0∧v 0<1)
      (f := fun v=>E (v 0)) (g := fun _=>(0:K))
      hp (td_fn (Defs.exp (Defs.var 0))) (td_fn (Defs.const 0))
  · exact Empty.elim g
private theorem term_def (t:L.Term α):Fn (term t:(α→K)→K) := by
  induction t with
  | var i=>exact td_fn (Defs.var i)
  | func g ts ih=>
    exact Set.DefinableFun.comp (g := fun v:α→K=>fun i=>term (ts i) v)
      ih (symbol_def ha g)
private theorem atom_term (t:L.Term (Empty⊕Fin n)):
    Fn (fun v:Fin n→K=>term t (Sum.elim Empty.elim v)) := by
  refine Set.DefinableFun.comp (g := fun v:Fin n→K=>Sum.elim Empty.elim v)
    ?_ (term_def ha t)
  rintro (i|i)
  · exact Empty.elim i
  · exact td_fn (Defs.var i)
theorem formula_def (φ:L.BoundedFormula Empty n):
    Defs.D (realize φ:(Fin n→K)→Prop) := by
  induction φ with
  | falsum=>exact Set.definable_empty
  | equal t u=>exact Set.DefinableFun.ofPred_eq (atom_term ha t) (atom_term ha u)
  | rel r ts=>
    rcases r with r | (r | r)
    · exact Empty.elim r
    · exact Empty.elim r
    · cases r
      exact Set.Definable.preimage_map
        (F := fun v=>fun i=>term (ts i) (Sum.elim Empty.elim v))
        (fun i=>atom_term ha (ts i))
        (Defs.le ha (Defs.var (0:Fin 2)) (Defs.var 1))
  | imp p q hp hq=>exact Defs.impl hp hq
  | @all m φ ih=>
    have h:Defs.D (fun v:Fin m→K=>
        ∀w:Fin 1→K,realize φ (Fin.snoc v (w 0))) := by
      refine Defs.allVec (fun (v:Fin m→K) (w:Fin 1→K)=>
        realize φ (Fin.snoc v (w 0))) ?_
      exact Set.Definable.preimage_map
        (map_snoc (g := fun a:Fin m⊕Fin 1→K=>a∘Sum.inl)
          (y := fun a=>a (Sum.inr 0))
          (fun i=>td_fn (Defs.var (Sum.inl i))) (td_fn (Defs.var (Sum.inr 0)))) ih
    convert h using 1
    ext v
    change (∀x:K,realize φ (Fin.snoc v x))↔
      (∀w:Fin 1→K,realize φ (Fin.snoc v (w 0)))
    exact ⟨fun hv w=>hv (w 0),fun hw x=>hw (fun _=>x)⟩
theorem fiber_def (φ:L.BoundedFormula Empty (n+1)) (v:Fin n→K):
    (Set.univ:Set K).Definable₁ L {x | realize φ (Fin.snoc v x)} :=
  Set.Definable.preimage_map
    (map_snoc (g := fun _:Fin 1→K=>v) (y := fun a=>a 0)
      (fun i=>td_fn (Defs.const (v i))) (td_fn (Defs.var 0))) (formula_def ha φ)
end Restrict
theorem restricted_dc {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (ha:Agrees K) (hd:DC K):
    let e:K→K := E
    letI:L.Structure K := restricted K e
    DC K := by
  change @DC K (restricted K E)
  rintro s hs hn ⟨b,hb⟩
  obtain ⟨d,a,v, -,h⟩ := @definable_fiber K (restricted K E) s hs
  have e:s={x | Restrict.realize a (Fin.snoc _ x)} := Set.ext fun x=>(h x).symm.trans
    (iff_of_eq (congrArg (@BoundedFormula.Realize L K (restricted K E) Empty (d+3) a · _) (Subsingleton.elim _ _)))
  obtain ⟨y,hy⟩ := definable_lub ha hd (e▸Restrict.fiber_def ha a _) hn ⟨b,fun x hx=>hb x hx⟩
  exact ⟨y,fun _ hx=>hy.1 hx,fun z hz=>hy.2 fun x hx=>hz x hx⟩
end TarskiDC
end
end
-- Module Embedding
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
namespace TarskiDC
theorem density:RegularDensity :=
  @exists_regular_near
theorem full_embedding {K:Type} [L.Structure K] [Field K] [LinearOrder K]
    (a:Agrees K) {f:ℝ→K} (h:Partial K E Set.univ f):
    Nonempty (ℝ ↪[L] K) := by
  obtain ⟨h0,h1,ha,hn,hm,ho,he⟩ := h
  have hinj:Function.Injective f := fun x y hxy=>
    le_antisymm ((ho x trivial y trivial).mpr hxy.le) ((ho y trivial x trivial).mpr hxy.ge)
  have p0 (v:Fin 0→ℝ):(f∘v)=(Fin.elim0:Fin 0→K) := Subsingleton.elim _ _
  have p1 (v:Fin 1→ℝ):(f∘v)=![f (v 0)] := by funext i;fin_cases i;rfl
  have p2 (v:Fin 2→ℝ):(f∘v)=![f (v 0),f (v 1)] := by funext i;fin_cases i<;>rfl
  refine ⟨{toFun := f,inj' := hinj,map_fun' := ?_,map_rel' := ?_}⟩
  · intro n b x
    rcases b with b | (b | b)
    · cases b
      · rw [p2]
        exact (ha (x 0) trivial (x 1) trivial _ trivial rfl).trans (a.add _ _).symm
      · rw [p2]
        exact (hm (x 0) trivial (x 1) trivial _ trivial rfl).trans (a.mul _ _).symm
      · rw [p1]
        exact (hn (x 0) trivial _ trivial rfl).trans (a.neg _).symm
      · rw [p0]
        exact (h0 _ trivial rfl).trans a.zero.symm
      · rw [p0]
        exact (h1 _ trivial rfl).trans a.one.symm
    · cases b
      rw [p1]
      exact he (x 0) trivial _ trivial rfl
    · exact Empty.elim b
  · intro n b x
    rcases b with b | (b | b)
    · exact Empty.elim b
    · exact Empty.elim b
    · cases b
      rw [p2]
      exact (a.le _ _).trans (ho (x 0) trivial (x 1) trivial).symm
def ContainsReal (N:Type) [L.Structure N]:Prop :=
  Nonempty (ℝ ↪[L] N)
theorem embedded (sc:RealSchanuelConjecture) (M:Type) [L.Structure M] (hm:M⊨dcTheory):
    ∃(N:Type) (_:L.Structure N) (_:Field N) (_:LinearOrder N) (_:IsOrderedRing N),
      (M≅[L] N)∧Agrees N∧ExpLaws (E:N→N)∧DC N∧ContainsReal N∧
      ReductEmb N E∧@DC N (restricted N E) := by
  have hu:Up M⊨dcTheory := Theory.model_iff _ |>.mpr fun φ hφ=>
    (up_sent M φ).mpr ((Theory.model_iff _).mp hm φ hφ)
  obtain ⟨_,_,_,a,_⟩ := field_exists (Theory.model_union_iff.mp hm).1
  obtain ⟨_,_,_,b,hE⟩ := field_exists (Theory.model_union_iff.mp hu).1
  have hp := finite_part b hE (dc_model hu).2 (up_full a b) sc density
  obtain ⟨N,s,g,o,r,c,hF,hD,hMN,f,hf⟩ := diagram b hu hp
  have heq:M≅[L] Up M := elementarilyEquivalent_iff.mpr fun φ=>(up_sent M φ).symm
  exact ⟨N,s,g,o,r,heq.trans hMN,c,hF,hD,full_embedding c hf,restrict_total hf,restricted_dc c hD⟩
end TarskiDC
end
end
-- Module Robinson
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Classical
noncomputable section
namespace TarskiDC
abbrev RU (N:Type) := Ultrafilter.of (atTop:Filter (Finset N))
abbrev RUp (M N:Type) := (RU N).toFilter.Product fun _:Finset N=>M
def RClosed (C:∀(M:Type) [L.Structure M],Prop):Prop :=
  ∀(M N:Type) [L.Structure M],C M→C (RUp M N)
def Copies {M N:Type} [L.Structure M] [L.Structure N] (f:M ↪[L] N):Prop :=
  ∀s:Finset N,∃g:N→M,
      (∀x,f x∈s→ g (f x)=x)∧
      (∀x∈s,∀y∈s,g x=g y→x=y)∧
      (∀(n:ℕ) (a:L.Functions n) (v:Fin n→N),(∀i,v i∈s)→
        Structure.funMap a v∈s→ g (Structure.funMap a v)=Structure.funMap a (g∘v))∧
      (∀(n:ℕ) (a:L.Relations n) (v:Fin n→N),(∀i,v i∈s)→
        (Structure.RelMap a (g∘v)↔Structure.RelMap a v))
def Reflects (C:∀(M:Type) [L.Structure M],Prop):Prop :=
  ∀(M N:Type) [L.Structure M] [L.Structure N],C M→C N→∀f:M ↪[L] N,Copies f
theorem rup_sent (M N:Type) [L.Structure M] (φ:L.Sentence):RUp M N⊨φ↔M⊨φ := by
  have:Nonempty M := ⟨zeroR M⟩
  rw [Ultraproduct.sentence_realize]
  exact Filter.eventually_const
def rdiag (M N:Type) [L.Structure M]:M ↪ₑ[L] RUp M N where
  toFun x := ((fun _:Finset N=>x):RUp M N)
  map_formula' := by
    have:Nonempty M := ⟨zeroR M⟩
    intro n φ x
    exact (Ultraproduct.realize_formula_cast (M := fun _:Finset N=>M)
      (u := RU N) φ (fun i _=>x i)).trans Filter.eventually_const
variable {C:∀(M:Type) [L.Structure M],Prop}
variable {M N:Type} [L.Structure M] [L.Structure N]
private theorem ru_mem {A:Type} (x:A): ∀ᶠ s in (RU A).toFilter,x∈s :=
  (Filter.eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)
private theorem ru_tuple {A:Type} {n:ℕ} (v:Fin n→A):
    ∀ᶠ s in (RU A).toFilter,∀i,v i∈s :=
  Filter.eventually_all.mpr fun i=>ru_mem (v i)
theorem Copies.back {f:M ↪[L] N} (hf:Copies f):
    ∃k:N ↪[L] RUp M N,k∘f=(rdiag M N:M→RUp M N) := by
  unfold Copies at hf
  choose g hg using hf
  let e:N→RUp M N := fun x=>((fun s:Finset N=>g s x):RUp M N)
  have hinj:Function.Injective e := by
    intro x y he
    have heq: ∀ᶠ s in (RU N).toFilter,g s x=g s y := Quotient.exact he
    apply (Filter.eventually_const (f := (RU N).toFilter)).mp
    filter_upwards [ru_mem x,ru_mem y,heq] with s hx hy he'
    exact (hg s).2.1 x hx y hy he'
  have hfun {n} (a:L.Functions n) (v:Fin n→N):
      e (Structure.funMap a v)=Structure.funMap a (e∘v) := by
    refine Eq.trans ?_ (Ultraproduct.funMap_cast (M := fun _:Finset N=>M)
      (u := RU N) a (fun i s=>g s (v i))).symm
    apply Quotient.sound
    filter_upwards [ru_tuple v,ru_mem (Structure.funMap a v)] with s hv hval
    exact (hg s).2.2.1 n a v hv hval
  have hrel {n} (a:L.Relations n) (v:Fin n→N):
      Structure.RelMap a (e∘v)↔Structure.RelMap a v := by
    have hu := relMap_quotient_mk' (L := L)
      ((RU N).toFilter.productSetoid (fun _:Finset N=>M)) a (fun i s=>g s (v i))
    refine hu.trans ((eventually_congr ?_).trans Filter.eventually_const)
    filter_upwards [ru_tuple v] with s hv
    exact (hg s).2.2.2 n a v hv
  refine ⟨⟨⟨e,hinj⟩,hfun,hrel⟩,?_⟩
  funext x
  apply Quotient.sound
  filter_upwards [ru_mem (f x)] with s hs
  exact (hg s).1 x hs
theorem Reflects.back (hr:Reflects C) (hm:C M) (hn:C N) (f:M ↪[L] N):
    ∃k:N ↪[L] RUp M N,k∘f=(rdiag M N:M→RUp M N) :=
  (hr M N hm hn f).back
theorem Reflects.realize (hr:Reflects C) (hc:RClosed C) {α:Type*} {n:ℕ}
    (φ:L.BoundedFormula α n):
    ∀{A B:Type} [L.Structure A] [L.Structure B],C A→C B→
      ∀(f:A ↪[L] B) (v:α→A) (xs:Fin n→A),
        φ.Realize (f∘v) (f∘xs)↔φ.Realize v xs := by
  induction φ with
  | falsum=>intros;rfl
  | equal=>
    intro A B _ _ _ _ f v xs
    simp only [BoundedFormula.Realize,←Sum.comp_elim,HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq f]
  | rel=>
    intro A B _ _ _ _ f v xs
    simp only [BoundedFormula.Realize,←Sum.comp_elim,HomClass.realize_term]
    exact f.map_rel _ _
  | imp _ _ ih ih'=>
    intro A B _ _ ha hb f v xs
    rw [BoundedFormula.realize_imp,BoundedFormula.realize_imp,ih ha hb f,ih' ha hb f]
  | all φ ih=>
    intro A B _ _ ha hb f v xs
    rw [BoundedFormula.realize_all,BoundedFormula.realize_all]
    constructor
    · intro h x
      rw [←ih ha hb f,Fin.comp_snoc]
      exact h (f x)
    · intro h y
      obtain ⟨k,hk⟩ := hr.back ha hb f
      have hh := ((rdiag A B).map_boundedFormula φ.all v xs).mpr h
      rw [BoundedFormula.realize_all] at hh
      refine (ih hb (hc A B ha) k (f∘v) (Fin.snoc (f∘xs) y)).mp ?_
      rw [Fin.comp_snoc,←Function.comp_assoc,hk,←Function.comp_assoc,hk]
      exact hh (k y)
def Reflects.elementary (hr:Reflects C) (hc:RClosed C)
    (hm:C M) (hn:C N) (f:M ↪[L] N):M ↪ₑ[L] N where
  toFun := f
  map_formula' := by
    intro n φ x
    have h := hr.realize hc φ hm hn f x default
    rw [Unique.eq_default (f∘default)] at h
    exact h
theorem Reflects.equiv (hr:Reflects C) (hc:RClosed C)
    (hm:C M) (hn:C N) (f:M ↪[L] N):M≅[L] N :=
  (hr.elementary hc hm hn f).elementarilyEquivalent
end TarskiDC
end
end
-- Module RestrictedTheory
section
open FirstOrder FirstOrder.Language OMA.TarskiH3
noncomputable section
namespace TarskiDC
variable {M:Type*} [L.Structure M]
section Algebra
variable {K:Type*} [Field K] [LinearOrder K]
end Algebra
end TarskiDC
end
end
-- Module Growth
section
namespace TarskiDC
variable {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K]
def Growth (F:K→K):Prop :=
  ∀n:ℕ,∀x:K,4*(n:K)^2<x→x^n<F x
theorem ExpLaws.growth {F:K→K} (h:ExpLaws F):Growth F := by
  intro n x hx
  have xp:0<x := lt_of_le_of_lt (by positivity) hx
  by_cases hn:n=0
  · rw [hn,pow_zero]
    exact (lt_add_of_pos_right _ xp).trans_le (h.tangent x)
  have hp:0<n := Nat.pos_of_ne_zero hn
  have hn':0<(n:K) := Nat.cast_pos.mpr hp
  let t := x/(n*2:K)
  have hxt:x<t^2 := by
    unfold t
    rw [div_pow,lt_div_iff₀ (by positivity)]
    convert mul_lt_mul_of_pos_left hx xp using 1<;>ring
  have ht:0<t := by unfold t;positivity
  have he:t<F t := (lt_add_of_pos_left _ one_pos).trans_le (h.tangent t)
  calc
    x^n<(F t^2)^n :=
      pow_lt_pow_left₀ (hxt.trans_le (pow_le_pow_left₀ ht.le he.le _)) xp.le hn
    _=F x := by
      rw [←pow_mul,Nat.mul_comm,←h.mult,Nat.cast_mul,Nat.cast_ofNat]
      exact congrArg F (mul_div_cancel₀ _ (by positivity:(n:K)*2≠0))
end TarskiDC
end
-- Module Transfer
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
namespace TarskiDC
def ModelsOf (T:L.Theory) (M:Type) [L.Structure M]:Prop := M⊨T
theorem closed_models (T:L.Theory):RClosed (ModelsOf T) := by
  intro M N s hm
  exact (Theory.model_iff _).mpr fun φ hφ=>
    (rup_sent M N φ).mpr ((Theory.model_iff _).mp hm φ hφ)
end TarskiDC
end
end
-- Module FieldMaps
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3
namespace TarskiDC
variable {M N:Type}
private theorem comp0 (f:M→N) (v:Fin 0→M):
    f∘v=(Fin.elim0:Fin 0→N) := Subsingleton.elim _ _
private theorem comp1 (f:M→N) (v:Fin 1→M):f∘v=![f (v 0)] := by
  funext i;fin_cases i;rfl
private theorem comp2 (f:M→N) (v:Fin 2→M):f∘v=![f (v 0),f (v 1)] := by
  funext i;fin_cases i<;>rfl
variable [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [Field N] [LinearOrder N]
theorem to_ring (a:Agrees M) (b:Agrees N) (f:M ↪[L] N):
    ∃g:M →+* N,(∀x,g x=f x)∧StrictMono g∧∀x,g (E x)=E (g x) := by
  let g:M →+* N := {
    toFun := f
    map_zero' := by
      rw [←a.zero,zeroR,f.map_fun,comp0]
      exact b.zero
    map_one' := by
      rw [←a.one,oneR,f.map_fun,comp0]
      exact b.one
    map_add' := fun x y=>by
      rw [←a.add,plus,f.map_fun,comp2]
      exact b.add _ _
    map_mul' := fun x y=>by
      rw [←a.mul,times,f.map_fun,comp2]
      exact b.mul _ _}
  refine ⟨g,fun x=>rfl,?_,?_⟩
  · intro x y h
    have hf := f.map_rel rLe ![y,x]
    rw [comp2] at hf
    have he:f y≤f x↔y≤x := (b.le _ _).symm.trans (hf.trans (a.le _ _))
    exact lt_of_not_ge fun hn=>h.not_ge (he.mp hn)
  · intro x
    change f (E x)=E (f x)
    rw [E,f.map_fun,comp1]
    rfl
theorem from_partial (a:Agrees M) (b:Agrees N) (s:Finset N) (g:N→M)
    (h0:∀z∈s,z=0→ g z=0)
    (h1:∀z∈s,z=1→ g z=1)
    (ha:∀x∈s,∀y∈s,∀z∈s,z=x+y→ g z=g x+g y)
    (hn:∀x∈s,∀z∈s,z= -x→ g z= -g x)
    (hm:∀x∈s,∀y∈s,∀z∈s,z=x*y→ g z=g x*g y)
    (ho:∀x∈s,∀y∈s,x≤y↔g x≤g y)
    (he:∀x∈s,∀z∈s,z=E x→ g z=E (g x)):
    (∀x∈s,∀y∈s,g x=g y→x=y)∧
    (∀(n:ℕ) (u:L.Functions n) (v:Fin n→N),(∀i,v i∈s)→
      Structure.funMap u v∈s→ g (Structure.funMap u v)=Structure.funMap u (g∘v))∧
    (∀(n:ℕ) (u:L.Relations n) (v:Fin n→N),(∀i,v i∈s)→
      (Structure.RelMap u (g∘v)↔Structure.RelMap u v)) := by
  have h0v (v:Fin 0→N):v=Fin.elim0 := Subsingleton.elim _ _
  have h1v (v:Fin 1→N):v=![v 0] := comp1 id v
  have h2v (v:Fin 2→N):v=![v 0,v 1] := comp2 id v
  refine ⟨fun x hx y hy h=>le_antisymm ((ho x hx y hy).mpr h.le) ((ho y hy x hx).mpr h.ge),?_,?_⟩
  · intro n u v hv hs
    rcases u with u | (u | u)
    · cases u
      · rw [comp2]
        exact (ha _ (hv 0) _ (hv 1) _ hs ((congrArg (Structure.funMap fAdd) (h2v v)).trans
          (b.add _ _))).trans (a.add _ _).symm
      · rw [comp2]
        exact (hm _ (hv 0) _ (hv 1) _ hs ((congrArg (Structure.funMap fMul) (h2v v)).trans
          (b.mul _ _))).trans (a.mul _ _).symm
      · rw [comp1]
        exact (hn _ (hv 0) _ hs ((congrArg (Structure.funMap fNeg) (h1v v)).trans
          (b.neg _))).trans (a.neg _).symm
      · rw [comp0]
        exact (h0 _ hs ((congrArg (Structure.funMap fZero) (h0v v)).trans b.zero)).trans a.zero.symm
      · rw [comp0]
        exact (h1 _ hs ((congrArg (Structure.funMap fOne) (h0v v)).trans b.one)).trans a.one.symm
    · cases u
      rw [comp1]
      exact he _ (hv 0) _ hs (congrArg (Structure.funMap fExp) (h1v v))
    · exact Empty.elim u
  · intro n u v hv
    rcases u with u | (u | u)
    · exact Empty.elim u
    · exact Empty.elim u
    · cases u
      rw [comp2]
      exact (a.le _ _).trans ((ho _ (hv 0) _ (hv 1)).symm.trans ((b.le _ _).symm.trans
        (iff_of_eq (congrArg (Structure.RelMap rLe) (h2v v).symm))))
end TarskiDC
end
end
-- Module PolynomialDiagram
section
open TarskiLift MvPolynomial
noncomputable section
namespace TarskiDC
def PolynomialBack {M N:Type} [Field M] [Field N] (e:M→M) (d:N→N)
    (f:M →+* N):Prop :=
  ∀(n:ℕ) (p:MvPolynomial (Coordinates n n) M),
    (∃x:Fin n→N,eval₂ f (graph d id x) p=0)→
      ∃y:Fin n→M,eval (graph e id y) p=0
variable {M N:Type} [Field M] [LinearOrder M] [IsOrderedRing M] [Field N]
  {e:M→M} {d:N→N} {f:M →+* N}
theorem PolynomialBack.simultaneous (hp:PolynomialBack e d f) {n:ℕ}
    (v:Fin n→N) (T:Finset (MvPolynomial (Coordinates n n) M)):
    ∃w:Fin n→M,∀p∈T,eval₂ f (graph d id v) p=0→eval (graph e id w) p=0 := by
  classical
  let t := T.filter fun p=>eval₂ f (graph d id v) p=0
  have h:eval₂ f (graph d id v) (∑p∈t,p*p)=0 := by
    rw [eval₂_sum]
    refine Finset.sum_eq_zero fun p hpt=>?_
    rw [eval₂_mul,(Finset.mem_filter.mp hpt).2,zero_mul]
  obtain ⟨w,hw⟩ := hp n _ ⟨v,h⟩
  simp only [map_sum,map_mul] at hw
  exact ⟨w,fun p hpt hpv=>(Finset.sum_mul_self_eq_zero_iff t
    (eval (graph e id w))).mp hw p (Finset.mem_filter.mpr ⟨hpt,hpv⟩)⟩
variable [LinearOrder N] [IsOrderedRing N]
theorem PolynomialBack.part (hp:PolynomialBack e d f) (hf:StrictMono f)
    (hsq:∀x:N,0<x→∃y:N,y^2=x) (s:Finset N):
    ∃g:N→M,
      (∀x,f x∈s→ g (f x)=x)∧
      (∀z∈s,z=0→ g z=0)∧
      (∀z∈s,z=1→ g z=1)∧
      (∀x∈s,∀y∈s,∀z∈s,z=x+y→ g z=g x+g y)∧
      (∀x∈s,∀z∈s,z= -x→ g z= -g x)∧
      (∀x∈s,∀y∈s,∀z∈s,z=x*y→ g z=g x*g y)∧
      (∀x∈s,∀y∈s,x≤y↔g x≤g y)∧
      (∀x∈s,∀z∈s,z=d x→ g z=e (g x)) := by
  classical
  let I := ↥s⊕(↥s× ↥s)
  let n := Fintype.card I
  let ι:I ≃ Fin n := Fintype.equivFin I
  let u (x y: ↥s):N := if h:x.val<y.val then
    (hsq _ (inv_pos.mpr (sub_pos.mpr h))).choose else 0
  have hu (x y: ↥s) (h:x.val<y.val):u x y^2*(y.val-x.val)=1 := by
    rw [show u x y=_ from dif_pos h,(hsq _ (inv_pos.mpr (sub_pos.mpr h))).choose_spec,
      inv_mul_cancel₀ (sub_pos.mpr h).ne']
  let v:Fin n→N := Sum.elim (fun x: ↥s=>x.val) (fun p: ↥s× ↥s=>u p.1 p.2)∘ι.symm
  let A (x: ↥s):MvPolynomial (Coordinates n n) M := X (.inl (ι (.inl x)))
  let D (x: ↥s):MvPolynomial (Coordinates n n) M := X (.inr (ι (.inl x)))
  let W (x y: ↥s):MvPolynomial (Coordinates n n) M := X (.inl (ι (.inr (x,y))))
  let B (x y z: ↥s):Finset (MvPolynomial (Coordinates n n) M) :=
    { A x-C (Function.invFun f x.val),A z-(A x+A y),A z-(-A x),
      A z-A x*A y,W x y^2*(A y-A x)-1,A z-D x}
  let T := Finset.univ.biUnion (fun t: ↥s× ↥s× ↥s=>B t.1 t.2.1 t.2.2)
  obtain ⟨w,hw⟩ := hp.simultaneous v T
  have test (x y z: ↥s) (p) (h:p∈B x y z):
      eval₂ f (graph d id v) p=0→eval (graph e id w) p=0 :=
    hw p (Finset.mem_biUnion.mpr ⟨(x,y,z),Finset.mem_univ _,h⟩)
  let g (x:N):M := if hx:x∈s then w (ι (.inl ⟨x,hx⟩)) else 0
  have va (x: ↥s):eval₂ f (graph d id v) (A x)=x.val := by
    simp [A,graph,v]
  have vd (x: ↥s):eval₂ f (graph d id v) (D x)=d x.val := by
    simp [D,graph,v]
  have vw (x y: ↥s):eval₂ f (graph d id v) (W x y)=u x y := by
    simp [W,graph,v]
  have wa (x: ↥s):eval (graph e id w) (A x)=g x.val := by
    simp [A,graph,g,x.property]
  have wd (x: ↥s):eval (graph e id w) (D x)=e (g x.val) := by
    simp [D,graph,g,x.property]
  have fix (x:M) (hx:f x∈s):g (f x)=x := by
    let i: ↥s := ⟨f x,hx⟩
    have hi:Function.invFun f i.val=x := Function.leftInverse_invFun hf.injective x
    have h := test i i i (A i-C (Function.invFun f i.val)) (by simp [B])
    rw [eval₂_sub,va,eval₂_C,hi,sub_eq_zero,map_sub,wa,eval_C,sub_eq_zero] at h
    exact h rfl
  have lt (x y: ↥s) (hxy:x.val<y.val):g x.val<g y.val := by
    have h := test x y x (W x y^2*(A y-A x)-1) (by simp [B])
    simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_one,vw,va,sub_eq_zero,
      map_sub,map_mul,map_pow,map_one,wa] at h
    have hpos:0<eval (graph e id w) (W x y)^2*(g y.val-g x.val) := by
      rw [h (hu x y hxy)]
      exact zero_lt_one
    exact sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))
  refine ⟨g,fix,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ hz rfl
    simpa using fix 0 (by simpa using hz)
  · rintro _ hz rfl
    simpa using fix 1 (by simpa using hz)
  · intro x hx y hy z hz
    let i: ↥s := ⟨x,hx⟩
    let j: ↥s := ⟨y,hy⟩
    let k: ↥s := ⟨z,hz⟩
    have h := test i j k (A k-(A i+A j)) (by simp [B])
    simpa only [eval₂_sub,eval₂_add,va,map_sub,map_add,wa,sub_eq_zero] using h
  · intro x hx z hz
    let i: ↥s := ⟨x,hx⟩
    let k: ↥s := ⟨z,hz⟩
    have h := test i i k (A k-(-A i)) (by simp [B])
    simpa only [eval₂_sub,eval₂_neg,va,map_sub,map_neg,wa,sub_eq_zero] using h
  · intro x hx y hy z hz
    let i: ↥s := ⟨x,hx⟩
    let j: ↥s := ⟨y,hy⟩
    let k: ↥s := ⟨z,hz⟩
    have h := test i j k (A k-A i*A j) (by simp [B])
    simpa only [eval₂_sub,eval₂_mul,va,map_sub,map_mul,wa,sub_eq_zero] using h
  · intro x hx y hy
    constructor
    · intro h
      rcases h.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (lt ⟨x,hx⟩ ⟨y,hy⟩ hlt).le
    · exact fun h=>le_of_not_gt fun hlt=>(lt ⟨y,hy⟩ ⟨x,hx⟩ hlt).not_ge h
  · intro x hx z hz
    let i: ↥s := ⟨x,hx⟩
    let k: ↥s := ⟨z,hz⟩
    have h := test i i k (A k-D i) (by simp [B])
    simpa only [eval₂_sub,va,vd,map_sub,wa,wd,sub_eq_zero] using h
end TarskiDC
end
end
-- Module Square
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
namespace TarskiDC
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
theorem positive_square (a:Agrees K) (dc:DC K) (x:K) (h:0<x):
    ∃y:K,y^2=x := by
  let:TopologicalSpace K := Preorder.topology K
  let:OrderTopology K := ⟨rfl⟩
  let s := {y:K | y*y≤x}
  have ds:(Set.univ:Set K).Definable₁ L s :=
    Defs.le a (Defs.mul a (Defs.var (0:Fin 1)) (Defs.var (0:Fin 1))) (Defs.const x)
  have h0:(0:K)∈s := by simpa [s] using h.le
  have hb:BddAbove s := by
    refine ⟨x+1,?_⟩
    intro y hy
    change y*y≤x at hy
    nlinarith [sq_nonneg (y-1/2)]
  obtain ⟨b,hs⟩ := definable_lub a dc ds ⟨0,h0⟩ hb
  have hbn:0≤b := hs.1 h0
  have hc:Continuous (fun t:K=>t*t) := continuous_id.mul continuous_id
  refine ⟨b,?_⟩
  rw [sq]
  apply le_antisymm
  · by_contra! hx
    have hbp:0<b := hbn.lt_of_ne (by intro he;rw [←he,zero_mul] at hx;exact h.not_gt hx)
    have ho:IsOpen {t:K | 0<t∧x<t*t} :=
      isOpen_Ioi.inter (isOpen_lt continuous_const hc)
    have ha: ∀ᶠ y in 𝓝[<] b,0<y∧x<y*y :=
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨hbp,hx⟩)
    obtain ⟨y,⟨hy,hy'⟩,hyb⟩ := (ha.and self_mem_nhdsWithin).exists
    apply (not_le_of_gt (show y<b from hyb))
    apply hs.2
    intro z hz
    exact le_of_not_gt fun e=>hy'.not_ge ((mul_self_le_mul_self hy.le e.le).trans hz)
  · by_contra! hx
    have ho:IsOpen {t:K | t*t<x} := isOpen_lt hc continuous_const
    have ha: ∀ᶠ y in 𝓝[>] b,y*y<x :=
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)
    obtain ⟨y,hy,hyb⟩ := (ha.and self_mem_nhdsWithin).exists
    exact (not_le_of_gt (show b<y from hyb)) (hs.1 hy.le)
end TarskiDC
end
-- Module Equations
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
namespace TarskiDC
def OrderedDC (T:L.Theory):Prop :=
  ∀(M:Type) [L.Structure M],(M⊨T)→
    ∃(_:Field M) (_:LinearOrder M) (_:IsOrderedRing M),Agrees M∧DC M
theorem copies_of_polynomial {M N:Type} [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N]
    (a:Agrees M) (b:Agrees N) (hD:DC N)
    (h:∀u:M →+* N,StrictMono u→(∀x,u (E x)=E (u x))→PolynomialBack E E u)
    (f:M ↪[L] N):Copies f := by
  intro s
  obtain ⟨u,hu,hs,he⟩ := to_ring a b f
  obtain ⟨g,hg,h0,h1,ha,hneg,hmul,ho,hexp⟩ :=
    (h u hs he).part hs (positive_square b hD) s
  refine ⟨g,?_,from_partial a b s g h0 h1 ha hneg hmul ho hexp⟩
  intro x hx
  rw [←hu] at hx ⊢
  exact hg x hx
theorem full_ordered:OrderedDC dcTheory := by
  intro M m h
  obtain ⟨f,o,i,a,_⟩ := field_exists (Theory.model_union_iff.mp h).1
  exact ⟨f,o,i,a,(dc_model h).2⟩
end TarskiDC
end
-- Module BoundedBack
section
noncomputable section
open TarskiLift MvPolynomial ArchimedeanClass
namespace TarskiDC
def BoundedRoots {N:Type} [Field N] [LinearOrder N] [IsOrderedRing N]
    (d:N→N) (f:ℝ →+* N):Prop :=
  ∀(n:ℕ) (p:MvPolynomial (Coordinates n n) ℝ),
    (∃x:Fin n→N,eval₂ f (graph d id x) p=0)→
    ∃x:Fin n→N,eval₂ f (graph d id x) p=0∧∀i,0≤ mk (x i)
variable {N:Type} [Field N] [LinearOrder N] [IsOrderedRing N]
  {d:N→N} {f:ℝ →+* N}
theorem stdPart_real_eval₂ {ι:Type} (hf:StrictMono f) (v:ι→N)
    (hv:∀i,0≤ mk (v i)) (p:MvPolynomial ι ℝ):
    0≤ mk (eval₂ f v p)∧stdPart (eval₂ f v p)=eval (stdPart∘v) p := by
  let F:ℝ →+*o N := {f with monotone' := hf.monotone}
  induction p using MvPolynomial.induction_on with
  | C r=>
    rw [eval₂_C,eval_C]
    exact ⟨mk_map_nonneg_of_archimedean F r,stdPart_map_real F r⟩
  | add p q hp hq=>
    rw [eval₂_add,map_add,stdPart_add hp.1 hq.1,hp.2,hq.2]
    exact ⟨(le_min hp.1 hq.1).trans (min_le_mk_add _ _),rfl⟩
  | mul_X p i hp=>
    rw [eval₂_mul,eval₂_X,map_mul,eval_X,stdPart_mul hp.1 (hv i),hp.2]
    exact ⟨add_nonneg hp.1 (hv i),rfl⟩
theorem boundedBack_iff (hd:ExpLaws d) (hf:StrictMono f)
    (he:∀x,f (Real.exp x)=d (f x)):
    PolynomialBack Real.exp d f↔BoundedRoots d f := by
  constructor
  · intro h n p hx
    obtain ⟨y,hy⟩ := h n p hx
    let F:ℝ →+*o N := {f with monotone' := hf.monotone}
    refine ⟨f∘y,?_,fun i=>mk_map_nonneg_of_archimedean F (y i)⟩
    have hg:graph d id (f∘y)=f∘graph Real.exp id y := by
      funext i
      cases i with
      | inl j=>rfl
      | inr j=>exact (he (y j)).symm
    rw [hg,←eval₂_comp,hy,map_zero]
  · intro h n p hx
    obtain ⟨x,hzero,hb⟩ := h n p hx
    have hv:∀i,0≤ mk (graph d id x i) := by
      rintro (i|i)
      · exact hb i
      · exact hd.finite (hb i)
    have hg:stdPart∘graph d id x=graph Real.exp id (stdPart∘x) := by
      funext i
      cases i with
      | inl j=>rfl
      | inr j=>exact hd.standard (hb j)
    refine ⟨stdPart∘x,?_⟩
    rw [←hg,←(stdPart_real_eval₂ hf _ hv p).2,hzero,stdPart_zero]
end TarskiDC
end
end
-- Module Passage
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
namespace TarskiDC
theorem Copies.cancel {A B C:Type} [L.Structure A] [L.Structure B] [L.Structure C]
    {f:A ↪[L] B} {k:B ↪[L] C} (h:Copies (k.comp f)):Copies f := by
  classical
  intro s
  have hi (x) (hx:x∈s) := Finset.mem_image_of_mem k hx
  obtain ⟨g,hg,hinj,hfun,hrel⟩ := h (s.image k)
  refine ⟨g∘k,fun x hx=>hg x (hi _ hx),
    fun x hx y hy hxy=>k.injective (hinj _ (hi _ hx) _ (hi _ hy) hxy),?_,?_⟩
  · intro n a v hv hval
    have hv':Structure.funMap a (k∘v)∈s.image k := by
      rw [←k.map_fun]
      exact hi _ hval
    have hf := hfun n a (k∘v) (fun i=>hi _ (hv i)) hv'
    rw [←k.map_fun] at hf
    exact hf
  · intro n a v hv
    exact (hrel n a (k∘v) (fun i=>hi _ (hv i))).trans (k.map_rel a v)
def Above (T:L.Theory) (R:Type) [L.Structure R] (M:Type) [L.Structure M]:Prop :=
  (M⊨T)∧Nonempty (R ↪[L] M)
theorem above_closed (T:L.Theory) (R:Type) [L.Structure R]:
    RClosed (Above T R) := by
  rintro M N m ⟨hm,⟨f⟩⟩
  exact ⟨closed_models T M N hm,⟨(rdiag M N).toEmbedding.comp f⟩⟩
def FromReal (T:L.Theory) (R:Type) [L.Structure R]:Prop :=
  ∀(N:Type) [L.Structure N],(N⊨T)→∀f:R ↪[L] N,Copies f
def IntoReal (T:L.Theory) (R:Type) [L.Structure R]:Prop :=
  ∀(M N:Type) [L.Structure M] [L.Structure N],Above T R M→(N≅[L] R)→
    ∀f:M ↪[L] N,Copies f
theorem two_pass {T:L.Theory} {R:Type} [L.Structure R]
    (out:FromReal T R) (ret:IntoReal T R):Reflects (Above T R) := by
  rintro M N _ _ hm ⟨hn,⟨i⟩⟩ f
  obtain ⟨k,_⟩ := (out N hn i).back
  have hr:RUp R N≅[L] R := elementarilyEquivalent_iff.mpr (rup_sent R N)
  exact (ret M (RUp R N) hm hr (k.comp f)).cancel
theorem above_equiv {T:L.Theory} {R:Type} [L.Structure R] (hR:R⊨T)
    (out:FromReal T R) (ret:IntoReal T R)
    {M:Type} [L.Structure M] (hM:M⊨T) (f:R ↪[L] M):M≅[L] R := by
  have h:Above T R R := ⟨hR,⟨Embedding.refl L R⟩⟩
  exact ((two_pass out ret).equiv (above_closed T R) h ⟨hM,⟨f⟩⟩ f).symm
def NoEscape:Prop :=
  ∀(N:Type) [L.Structure N] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees N→(N⊨dcTheory)→∀f:ℝ →+* N,StrictMono f→
    (∀x,f (Real.exp x)=E (f x))→BoundedRoots E f
theorem from_real (h:NoEscape):FromReal dcTheory ℝ := by
  intro N n hn f
  obtain ⟨_,_,_,b,he⟩ := field_exists (Theory.model_union_iff.mp hn).1
  have a:Agrees ℝ := ⟨rfl,rfl,fun _ _=>rfl,fun _=>rfl,fun _ _=>rfl,fun _ _=>Iff.rfl⟩
  exact copies_of_polynomial a b (dc_model hn).2
    (fun u hu he'=>(boundedBack_iff he hu he').mpr (h N b hn u hu he')) f
def TrueBack (T:L.Theory) (R:Type) [L.Structure R]:Prop :=
  ∀(M N:Type) [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees M→Agrees N→Above T R M→(N≅[L] R)→
    ∀f:M →+* N,StrictMono f→(∀x,f (E x)=E (f x))→PolynomialBack E E f
theorem into_real {T:L.Theory} {R:Type} [L.Structure R] (hR:R⊨T)
    (d:OrderedDC T) (h:TrueBack T R):IntoReal T R := by
  intro M N m n hm hn f
  have ht:N⊨T := (Theory.model_iff _).mpr fun φ hφ=>
    (hn.realize_sentence φ).mpr ((Theory.model_iff _).mp hR φ hφ)
  obtain ⟨_,_,_,a,_⟩ := d M hm.1
  obtain ⟨_,_,_,b,hd⟩ := d N ht
  exact copies_of_polynomial a b hd (h M N a b hm hn) f
end TarskiDC
end
-- Module RegularTransfer
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift ArchimedeanClass
open TarskiExponentialFunctionProblem
def AllImplicit:Prop :=
  ∀(M N:Type) [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N] (f:M →+* N),
    Agrees N→DC N→ExpLaws (E:N→N)→ImplicitLaw f E
def RegularFinite:Prop :=
  ∀(N:Type) [L.Structure N] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees N→(N⊨dcTheory)→∀f:ℝ →+* N,StrictMono f→
    (∀x,f (Real.exp x)=E (f x))→
    ∀(n:ℕ) (x:Fin n→N),Regular f E x→∀i,0≤ mk (x i)
def RegularRange:Prop :=
  ∀(M N:Type) [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees M→Agrees N→Above dcTheory ℝ M→(N≅[L] ℝ)→
    ∀f:M →+* N,StrictMono f→(∀x,f (E x)=E (f x))→
      ∀(n:ℕ) (x:Fin n→N),Regular f E x→∃y,f∘y=x
theorem from_dc (G:AllImplicit) {M N:Type} [Field M] [Field N] [LinearOrder N]
    [IsOrderedRing N] [L.Structure N] (a:Agrees N) (hn:N⊨dcTheory) (f:M →+* N)
    {n:ℕ} (x:Fin n→N):
    ∃y,Regular f E y∧∀p,ev f E p x=0→ev f E p y=0 := by
  let:TopologicalSpace N := Preorder.topology N
  let:OrderTopology N := ⟨rfl⟩
  have he := exp_laws a (dc_model hn).1.1
  have hd := (dc_model hn).2
  exact regular_dc f a hd he (G M N f a hd he) x
theorem noEscape_of_regular (G:AllImplicit) (h:RegularFinite):NoEscape := by
  intro N _ _ _ _ a hn f hf he n p hx
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,hkeep⟩ := from_dc G a hn f x
  exact ⟨y,hkeep p hx,h N a hn f hf he n y hy⟩
theorem trueBack_of_regular (G:AllImplicit) (h:RegularRange):TrueBack dcTheory ℝ := by
  intro M N _ _ _ _ _ _ _ _ a b hm hn f hf he n p hx
  obtain ⟨x,hx⟩ := hx
  have hn':N⊨dcTheory := (Theory.model_iff _).mpr fun φ hφ=>
    (hn.realize_sentence φ).mpr ((Theory.model_iff _).mp dc_model_real φ hφ)
  obtain ⟨z,hz,hkeep⟩ := from_dc G b hn' f x
  obtain ⟨y,rfl⟩ := h M N a b hm hn f hf he n z hz
  have hg:graph E id (f∘y)=f∘graph E id y := by
    funext i
    cases i with
    | inl i=>rfl
    | inr i=>exact (he (y i)).symm
  have hzero := hkeep p hx
  rw [ev,hg,←eval₂_comp] at hzero
  exact ⟨y,f.injective (hzero.trans (map_zero f).symm)⟩
end TarskiDC.Reg
end
end
-- Module RegularPassage
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
theorem implicitDC:AllImplicit := by
  intro M N _ _ _ _ _ _ _ f a dc he
  exact implicit_curve f a dc he
variable {M N:Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [L.Structure N] {n:ℕ}
theorem regular_no_escape (h:RegularFinite):NoEscape :=
  noEscape_of_regular implicitDC h
theorem regular_true_back (h:RegularRange):TrueBack dcTheory ℝ :=
  trueBack_of_regular implicitDC h
end TarskiDC.Reg
end
end
-- Module OrderedPoly
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology Polynomial
namespace TarskiDC.Reg
variable {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K]
theorem polynomial_deriv (p:K[X]) (x:K):
    Deriv (fun y=>p.eval y) x (p.derivative.eval x) := by
  have hd:X-C x∣p-C (p.eval x) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨q,hq⟩ := hd
  have he := congrArg (fun r:K[X]=>(derivative r).eval x) hq
  simp [derivative_mul] at he
  rw [he]
  apply deriv_of_secant q.continuousAt
  filter_upwards with y
  simpa [mul_comm] using congrArg (fun r:K[X]=>r.eval y) hq
variable [L.Structure K]
omit [TopologicalSpace K] [OrderTopology K] in
theorem polynomial_term {α:Type} (a:Agrees K) (p:K[X]) (i:α):
    Defs.Td fun v:α→K=>p.eval (v i) := by
  induction p using Polynomial.induction_on with
  | C c=>simp only [eval_C];exact Defs.const _
  | add p q hp hq=>simp only [eval_add];exact Defs.add a hp hq
  | monomial n c ih=>
    rw [pow_succ,←mul_assoc]
    simp only [eval_mul,eval_X] at ih ⊢
    exact Defs.mul a ih (Defs.var i)
theorem polynomial_cross (a:Agrees K) (dc:DC K) (p:K[X]) {l r:K}
    (h:l<r) (hl:p.eval l≤0) (hr:0<p.eval r):
    ∃z:K,p.eval z=0 := by
  let S:Set (Fin 1→K) := {v | v 0∈Set.Icc l r∧p.eval (v 0)≤0}
  have hs:(Set.univ:Set K).Definable L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const l) (Defs.var 0))
      (Defs.le a (Defs.var 0) (Defs.const r))) (Defs.le a (polynomial_term a p 0) (Defs.const 0))
  have hcl:IsClosed S := (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_le (p.continuous.comp (continuous_apply 0)) continuous_const)
  have hb:∀v∈S,∀i:Fin 1,l≤v i∧v i≤r := by
    intro v hv i
    rw [Subsingleton.elim i 0]
    exact hv.1
  have hn:S.Nonempty := ⟨fun _=>l,⟨le_rfl,h.le⟩,hl⟩
  obtain ⟨z,hz,hm⟩ := Extreme.maximum a dc hb hn hs hcl
    (Set.DefinableFun.proj L (i := 0)) (continuous_apply 0).continuousOn
  refine ⟨z 0,hz.2.eq_or_lt.resolve_right fun hneg=>?_⟩
  have hz':z 0<r := hz.1.2.lt_of_ne (fun e=>hr.not_ge (e▸hz.2))
  have hp: ∀ᶠ y in 𝓝[>] (z 0),p.eval y<0 :=
    mem_nhdsWithin_of_mem_nhds (p.continuousAt.preimage_mem_nhds (gt_mem_nhds hneg))
  obtain ⟨y,hy,hzy,hyr⟩ := (hp.and (show ∀ᶠ y in 𝓝[>] (z 0),z 0<y∧y<r from
    Ioo_mem_nhdsGT hz')).exists
  exact hzy.not_ge (hm (fun _=>y) ⟨⟨hz.1.1.trans hzy.le,hyr.le⟩,hy.le⟩)
theorem polynomial_positive (a:Agrees K) (dc:DC K) (p:K[X]) (hp:0<p.eval 0)
    (hn:∀z,p.eval z≠0) (y:K):0<p.eval y := by
  by_contra! hy
  have hy':p.eval y<0 := hy.lt_of_ne (hn y)
  rcases lt_trichotomy y 0 with h|h|h
  · obtain ⟨z,hz⟩ := polynomial_cross a dc p h hy hp
    exact hn z hz
  · subst y;exact hp.not_ge hy
  · obtain ⟨z,hz⟩ := polynomial_cross a dc (-p) h (by simpa using hp.le)
      (by simpa using hy')
    exact hn z (by simpa using hz)
theorem polynomial_critical (a:Agrees K) (dc:DC K) (p:K[X]) {l r x:K}
    (hl:0<p.eval l) (hr:0<p.eval r) (hx:x∈Set.Icc l r) (hz:p.eval x=0):
    ∃z,p.eval z≤0∧p.derivative.eval z=0 := by
  let S:Set (Fin 1→K) := {v | v 0∈Set.Icc l r}
  have hs:(Set.univ:Set K).Definable L S :=
    Defs.conj (Defs.le a (Defs.const l) (Defs.var 0))
      (Defs.le a (Defs.var 0) (Defs.const r))
  have hcl:IsClosed S := isClosed_Icc.preimage (continuous_apply 0)
  have hb:∀v∈S,∀i:Fin 1,l≤v i∧v i≤r := by
    intro v hv i
    rw [Subsingleton.elim i 0]
    exact hv
  have hn:S.Nonempty := ⟨fun _=>x,hx⟩
  have hd:(Set.univ:Set K).DefinableFun L (fun v:Fin 1→K=>p.eval (v 0)) :=
    Set.TermDefinable.definable_tupleGraph _ _ (polynomial_term a p 0)
  obtain ⟨z,hz',hm⟩ := Extreme.minimum a dc hb hn hs hcl hd
    (p.continuous.comp (continuous_apply 0)).continuousOn
  have he:p.eval (z 0)≤0 := (hm (fun _=>x) hx).trans_eq hz
  have h1:l<z 0 := hz'.1.lt_of_ne fun e=>hl.not_ge (e.symm▸he)
  have h2:z 0<r := hz'.2.lt_of_ne fun e=>hr.not_ge (e▸he)
  exact ⟨z 0,he,(polynomial_deriv p _).zero_of_min
    (mem_of_superset (Icc_mem_nhds h1 h2) (fun y hy=>hm (fun _=>y) hy))⟩
end TarskiDC.Reg
end
end
-- Module RankBound
section
noncomputable section
namespace TarskiDC.Rank
def Hull (M:Type) [Field M] {N:Type} [Field N] [LinearOrder N] [Algebra M N]
    (x:N):Prop := ∃a:M,|x| ≤algebraMap M N a
def Tiny (M:Type) [Field M] [LinearOrder M] {N:Type} [Field N] [LinearOrder N]
    [Algebra M N] (x:N):Prop := ∀a:M,0<a→ |x| <algebraMap M N a
def LowerBound (M N:Type) [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field N] [LinearOrder N] [IsOrderedRing N] [Algebra M N] (e:N→N):Prop :=
  ExpLaws e→StrictMono (algebraMap M N)→
  ∀(K:IntermediateField M N) [Algebra.EssFiniteType M K]
    (ι κ:Type) [Fintype ι] [Fintype κ] (a:ι→N) (t:κ→N),
    (∀i,a i∈K)→(∀i,e (a i)∈K)→(∀i,Tiny M (a i))→
    (∀c:ι→ℤ,(∑i,c i•a i)=0→∀i,c i=0)→
    (∀j,t j∈K)→(∀j,t j≠0)→
    (∀c:κ→ℤ,Hull M (∏j,t j^c j)→
      Hull M (∏j,t j^c j)⁻¹ →∀j,c j=0)→
    (↑(Fintype.card ι+Fintype.card κ:ℕ):Cardinal)≤Algebra.trdeg M K
end TarskiDC.Rank
end
end
-- Module RankCoeffs
section
noncomputable section
namespace TarskiDC.Rank
open Module
variable {M N ι:Type} [Field M] [Field N] [Algebra M N] [Fintype ι]
abbrev lin (x:ι→N) := Fintype.linearCombination ℤ x
theorem lin_mem (K:IntermediateField M N) {x:ι→N} (hx:∀i,x i∈K)
    (c:ι→ℤ):lin x c∈K :=
  K.sum_mem fun i _=>zsmul_mem (hx i) (c i)
variable [LinearOrder N] [IsOrderedRing N] {e:N→N}
omit [IsOrderedRing N] in
theorem exp_lin (he:ExpLaws e) (x:ι→N) (c:ι→ℤ):
    e (lin x c)=∏i,e (x i)^c i := by
  classical
  let E:AddChar N N := ⟨e,he.zero,he.add⟩
  have aux (s:Finset ι):E (∑i∈s,c i•x i)=∏i∈s,E (x i)^c i := by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert a s ha ih=>
      rw [Finset.prod_insert ha,Finset.sum_insert ha,E.map_add_eq_mul,ih,E.map_zsmul_eq_zpow]
  exact aux Finset.univ
omit [IsOrderedRing N] in
theorem exp_lin_mem (he:ExpLaws e) (K:IntermediateField M N)
    {x:ι→N} (hx:∀i,e (x i)∈K)
    (c:ι→ℤ):e (lin x c)∈K := by
  rw [exp_lin he]
  exact K.prod_mem fun i _=>zpow_mem (hx i) (c i)
def hullModule (M N:Type) [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N]:Submodule ℤ N :=
  AddSubgroup.toIntSubmodule {
    carrier := {x:N | Hull M x}
    zero_mem' := ⟨0,by simp⟩
    neg_mem' := by
      rintro x ⟨a,ha⟩
      exact ⟨a,by simpa using ha⟩
    add_mem' := by
      rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by rw [map_add];exact (abs_add_le x y).trans (add_le_add ha hb)⟩
  }
theorem split_inputs (M:Type) [Field M] [Algebra M N] (x:ι→N):
    ∃(d m:ℕ) (v:Fin d→ι→ℤ) (u:Fin m→ι→ℤ),
      d+m=Fintype.card ι∧
      (∀c:Fin d→ℤ,Hull M (lin (fun j=>lin x (v j)) c)→∀j,c j=0)∧
      (∀i,Hull M (lin x (u i)))∧LinearIndependent ℤ u := by
  let S:Submodule ℤ (ι→ℤ) := (hullModule M N).comap (lin x)
  let d := finrank ℤ ((ι→ℤ)⧸S)
  let m := finrank ℤ S
  obtain ⟨w,hw⟩ := exists_linearIndependent_of_le_finrank
    (show d≤finrank ℤ ((ι→ℤ)⧸S) from le_rfl)
  choose v hv using fun i=>S.mkQ_surjective (w i)
  obtain ⟨u,hu⟩ := exists_linearIndependent_of_le_finrank
    (show m≤finrank ℤ S from le_rfl)
  refine ⟨d,m,v,fun i=>(u i).val,?_,?_,fun i=>(u i).property,?_⟩
  · exact S.finrank_quotient_add_finrank.trans (Module.finrank_pi ℤ)
  · intro c hc
    have hs:(∑i,c i•v i)∈S := by
      change lin x (∑i,c i•v i)∈hullModule M N
      rw [map_sum]
      simp only [map_zsmul]
      exact hc
    have hq:S.mkQ (∑i,c i•v i)=0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr hs
    simp only [map_sum,map_zsmul,hv] at hq
    exact Fintype.linearIndependent_iff.mp hw c hq
  · exact hu.map' S.subtype (LinearMap.ker_eq_bot.mpr S.injective_subtype)
omit [LinearOrder N] [IsOrderedRing N] in
theorem independent_shifts (x:ι→N)
    (hind:∀(c:ι→ℤ) (r:M),lin x c=algebraMap M N r→∀i,c i=0)
    {κ:Type} [Fintype κ] (u:κ→ι→ℤ) (hu:LinearIndependent ℤ u)
    (r:κ→M):
    ∀c:κ→ℤ,(∑j,c j•(lin x (u j)-algebraMap M N (r j)))=0→
      ∀j,c j=0 := by
  intro c hc
  apply Fintype.linearIndependent_iff.mp hu
  apply funext
  apply hind _ (∑j,c j•r j)
  simp only [map_sum,map_zsmul]
  simp only [smul_sub,Finset.sum_sub_distrib,sub_eq_zero] at hc
  exact hc
end TarskiDC.Rank
end
end
-- Module RankData
section
noncomputable section
namespace TarskiDC.Level
open Cardinal Module
variable {K M Γ ι A T:Type} [Field K] [Field M] [Algebra M K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype ι]
    [AddCommGroup A] [AddCommGroup T]
def Taylor (v:Valuation K Γ) (x y:K):Prop :=
  v y=1∧∀n:ℕ,
    v (y-∑k∈Finset.range (n+1),x^k/(k.factorial:K))≤v x^(n+1)
structure Inputs (v:Valuation K Γ) (A:Type) [AddCommGroup A] where
  x:A →ₗ[ℤ] K
  inj:Function.Injective x
  small:∀a,v (x a)<1
  exp:∀a,∃y,Taylor v (x a) y
structure Values (v:Valuation K Γ) (T:Type) [AddCommGroup T] where
  t:AddChar T K
  sep:∀a,v (t a)=1→a=0
def Base (M:Type) [Field M] [Algebra M K] (v:Valuation K Γ):Prop :=
  ∀x:M,x≠0→v (algebraMap M K x)=1
def Coeff (M:Type) [Field M] [Algebra M K] (v:Valuation K Γ):Prop :=
  Base M v∧∀z,v z≤1→∃c:M,v (z-algebraMap M K c)<1
def TopLevel (v:Valuation K Γ):Prop :=
  ∀z w:K,1<v z→∃n:ℕ,v w<v z^n
def RankOneBound:Prop :=
  ∀{ι τ C K Γ:Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
    [Field C] [CharZero C] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]
    [IsAlgClosed K] (v:Valuation K Γ),Function.Surjective v→
    Coeff C v→TopLevel v→∀(x y:ι→K) (t:τ→K),
    (∀i,v (x i)<1)→(∀i,Taylor v (x i) (y i))→
    (∀m:ι→ℤ,(∑i,m i•x i)=0→m=0)→
    (∀i,t i≠0)→(∀m:τ→ℤ,(∏j,v (t j)^m j)=1→m=0)→
    (↑(Fintype.card ι+Fintype.card τ):Cardinal)≤Algebra.trdeg C K
theorem char_ne_zero (t:AddChar T K) (a:T):t a≠0 := by
  intro h
  have hc := t.map_add_eq_mul a (-a)
  simp [h] at hc
def valueMap (v:Valuation K Γ) (t:AddChar T K):T →ₗ[ℤ] Additive Γˣ :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun i=>Additive.ofMul (Units.mk0 (v (t i)) (by
      rw [v.ne_zero_iff];exact char_ne_zero _ _))
    map_zero' := by
      apply Additive.toMul.injective
      apply Units.ext
      change v (t 0)=1
      simp
    map_add' := by
      intro a b
      apply Additive.toMul.injective
      apply Units.ext
      change v (t (a+b))=v (t a)*v (t b)
      rw [t.map_add_eq_mul,map_mul]}
@[simp] theorem valueMap_eq_zero (v:Valuation K Γ) (t:AddChar T K) (a:T):
    valueMap v t a=0↔v (t a)=1 := by
  constructor
  · intro h
    exact congrArg (fun w:Additive Γˣ=>(w.toMul:Γ)) h
  · intro h
    apply Additive.toMul.injective
    apply Units.ext
    exact h
theorem char_sum (t:AddChar T K) (z:ι→T) (m:ι→ℤ):
    t (∑i,m i•z i)=∏i,t (z i)^m i := by
  classical
  suffices ∀s:Finset ι,t (∑i∈s,m i•z i)=∏i∈s,t (z i)^m i from this _
  intro s
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,t.map_add_eq_mul,t.map_zsmul_eq_zpow,ih]
theorem independent_coeff {z:ι→A} (hz:LinearIndependent ℤ z)
    (m:ι→ℤ) (h:∑i,m i•z i=0):m=0 :=
  funext (Fintype.linearIndependent_iff.mp hz m h)
theorem rank_top [CharZero K] [IsAlgClosed K] [CharZero M] (hb:RankOneBound)
    {v:Valuation K Γ} (hs:Function.Surjective v)
    (hc:Coeff M v) (ht:TopLevel v) (u:Inputs v A) (t:AddChar T K)
    [Module.Finite ℤ A] [Module.Finite ℤ T]:
    Module.rank ℤ A+Module.rank ℤ (LinearMap.range (valueMap v t))≤
      Algebra.trdeg M K := by
  classical
  obtain ⟨s,hsr,hsi⟩ := exists_set_linearIndependent ℤ A
  obtain ⟨q,hqr,hqi⟩ := exists_set_linearIndependent ℤ (LinearMap.range (valueMap v t))
  let:Fintype s := @Fintype.ofFinite s
    (by exact hsi.finite)
  let:Fintype q := @Fintype.ofFinite q
    (by exact hqi.finite)
  choose y hy using fun i:s=>u.exp i
  have images (j:q):∃z,valueMap v t z=j.val.val := j.val.property
  choose z hz using images
  rw [←hsr,←hqr,Cardinal.mk_fintype,Cardinal.mk_fintype,←Nat.cast_add]
  apply hb v hs hc ht (fun i:s=>u.x i) y (fun j=>t (z j)) (fun i=>u.small i) hy
  · intro m hm
    apply independent_coeff hsi m
    apply u.inj
    rw [map_sum,map_zero];simp only [map_zsmul];exact hm
  · exact fun j=>char_ne_zero t (z j)
  · intro m hm
    apply independent_coeff hqi m
    apply Subtype.ext
    change (↑(∑j:q,m j•(j.val:LinearMap.range (valueMap v t))):Additive Γˣ)=0
    have h := (valueMap_eq_zero v t (∑j:q,m j•z j)).mpr (by
      rw [char_sum,map_prod]
      simpa only [map_zpow₀] using hm)
    simp only [map_sum,map_zsmul,hz] at h
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using h
end TarskiDC.Level
end
end
-- Module FiniteLevel
section
noncomputable section
namespace TarskiDC.Level
open Cardinal
def FiniteBound:Prop :=
  ∀{M K:Type} [Field M] [Field K] [CharZero M] [CharZero K] [Algebra M K]
    (V:ValuationSubring K),Base M V.valuation→Algebra.trdeg M K<ℵ₀→
    ∀{ι κ:Type} [Fintype ι] [Fintype κ] (a:ι→K) (t:κ→K),
    (∀m:ι→ℤ,(∑i,m i•a i)=0→∀i,m i=0)→
    (∀m:ι→ℤ,V.valuation (∑i,m i•a i)<1∧
      ∃y,Taylor V.valuation (∑i,m i•a i) y)→
    (∀j,t j≠0)→
    (∀m:κ→ℤ,V.valuation (∏j,t j^m j)=1→∀j,m j=0)→
    (↑(Fintype.card ι+Fintype.card κ):Cardinal)≤Algebra.trdeg M K
end TarskiDC.Level
end
end
-- Module RankValuation
section
noncomputable section
namespace TarskiDC.Rank
variable {M N:Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N]
theorem hull_mul {x y:N} (hx:Hull M x) (hy:Hull M y):Hull M (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b,?_⟩
  rw [map_mul,abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
def ring (K:IntermediateField M N):ValuationSubring K where
  carrier := {x:K | Hull M (K.val x)}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨1,by simp⟩
  add_mem' := by
    intro a b ha hb
    change Hull M (K.val (a+b))
    rw [map_add]
    exact (hullModule M N).add_mem ha hb
  mul_mem' := by
    intro a b ha hb
    change Hull M (K.val (a*b))
    rw [map_mul]
    exact hull_mul ha hb
  neg_mem' := by
    intro a ha
    change Hull M (K.val (-a))
    rw [map_neg]
    exact (hullModule M N).neg_mem ha
  mem_or_inv_mem' := by
    intro x
    change Hull M (K.val x)∨Hull M (K.val x⁻¹)
    rcases le_total |K.val x| 1 with h|h
    · exact Or.inl ⟨1,by rw [map_one];exact h⟩
    · refine Or.inr ⟨1,?_⟩
      rw [map_inv₀,abs_inv,map_one]
      exact inv_le_one_of_one_le₀ h
variable (K:IntermediateField M N)
theorem valuation_le_one (x:K):(ring K).valuation x≤1↔Hull M (K.val x) :=
  (ring K).valuation_le_one_iff x
theorem valuation_eq_one {x:K} (hx:x≠0) (h:Hull M (K.val x))
    (h':Hull M (K.val x)⁻¹):(ring K).valuation x=1 := by
  apply le_antisymm ((valuation_le_one K _).mpr h)
  rw [←(ring K).valuation.map_one]
  apply ((ring K).valuation_le_iff _ _).mpr
  refine ⟨⟨x⁻¹,?_⟩,inv_mul_cancel₀ hx⟩
  change Hull M (K.val x⁻¹)
  rw [map_inv₀]
  exact h'
theorem valuation_inverse_bound {x:K} (hx:(ring K).valuation x=1):
    Hull M (K.val x)⁻¹ := by
  rw [←map_inv₀,←valuation_le_one K,map_inv₀,hx,inv_one]
theorem valuation_le_of_scale {x y:K} (h: |K.val x| ≤4* |K.val y|):
    (ring K).valuation x≤(ring K).valuation y := by
  by_cases hy:y=0
  · rw [hy,map_zero,abs_zero,mul_zero] at h
    have hx:x=0 := K.val.injective ((abs_nonpos_iff.mp h).trans (map_zero K.val).symm)
    rw [hx,hy]
  have hyp:0< |K.val y| := abs_pos.mpr ((map_ne_zero_iff K.val K.val.injective).mpr hy)
  apply ((ring K).valuation_le_iff _ _).mpr
  refine ⟨⟨x/y,?_⟩,div_mul_cancel₀ _ hy⟩
  change Hull M (K.val (x/y))
  refine ⟨4,?_⟩
  rw [map_div₀,abs_div,map_ofNat]
  exact (div_le_iff₀ hyp).mpr h
variable [LinearOrder M] [IsOrderedRing M] (hf:StrictMono (algebraMap M N))
include hf in
theorem hull_base (a:M):Hull M (algebraMap M N a) := by
  rcases le_total 0 a with ha|ha
  · have h:0≤algebraMap M N a := by simpa using hf.monotone ha
    exact ⟨a,(abs_of_nonneg h).le⟩
  · have h:algebraMap M N a≤0 := by simpa using hf.monotone ha
    exact ⟨-a,by rw [abs_of_nonpos h,map_neg]⟩
include hf in
theorem valuation_base:Level.Base M (ring K).valuation := by
  intro a ha
  apply valuation_eq_one K ((map_ne_zero_iff _ (algebraMap M K).injective).mpr ha)
  · rw [K.val.commutes]
    exact hull_base hf a
  · rw [K.val.commutes,←map_inv₀]
    exact hull_base hf a⁻¹
include hf in
theorem valuation_tiny {x:K} (hx:Tiny M (K.val x)):(ring K).valuation x<1 := by
  have hle:(ring K).valuation x≤1 :=
    (valuation_le_one K x).mpr ⟨1,(hx _ one_pos).le⟩
  refine hle.lt_of_ne ?_
  intro h
  have hn:x≠0 := by intro e;rw [e,map_zero] at h;exact zero_ne_one h
  have hp:0< |K.val x| := abs_pos.mpr ((map_ne_zero_iff _ K.val.injective).mpr hn)
  obtain ⟨a,ha⟩ := valuation_inverse_bound K h
  rw [abs_inv] at ha
  have ha':0<a := hf.lt_iff_lt.mp (by rw [map_zero];exact (inv_pos.mpr hp).trans_le ha)
  have hlt := hx a⁻¹ (inv_pos.mpr ha')
  rw [map_inv₀] at hlt
  exact hlt.not_ge (by simpa using inv_anti₀ (inv_pos.mpr hp) ha)
def tinyModule (hf:StrictMono (algebraMap M N)):Submodule ℤ N :=
  AddSubgroup.toIntSubmodule {
    carrier := {x:N | Tiny M x}
    zero_mem' := by
      intro a ha
      rw [abs_zero]
      simpa using hf ha
    neg_mem' := by
      intro x hx a ha
      rw [abs_neg]
      exact hx a ha
    add_mem' := by
      intro x y hx hy a ha
      have h := add_lt_add (hx _ (half_pos ha)) (hy _ (half_pos ha))
      rw [←map_add,add_halves] at h
      exact (abs_add_le x y).trans_lt h
  }
include hf in
theorem tiny_lin {ι:Type} [Fintype ι] {x:ι→N} (hx:∀i,Tiny M (x i))
    (c:ι→ℤ):Tiny M (lin x c) :=
  (tinyModule hf).sum_mem fun i _=>(tinyModule hf).smul_mem (c i) (hx i)
end TarskiDC.Rank
end
end
-- Module PolynomialBack
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Polynomial
namespace TarskiDC.Reg
variable {M K:Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field K] [LinearOrder K] [IsOrderedRing K]
theorem algebraic_hull [Algebra M K] (hf:StrictMono (algebraMap M K)) {x:K}
    (hx:IsAlgebraic M x):Rank.Hull M x := by
  let D:IntermediateField M K := ⊤
  let b:D := ⟨x,IntermediateField.mem_top⟩
  have ha:IsAlgebraic M b := (isAlgebraic_algHom_iff D.val D.val.injective).mp hx
  let:(Rank.ring D).valuation.IsTrivialOn M := ⟨Rank.valuation_base D hf⟩
  change Rank.Hull M (D.val b)
  rw [←Rank.valuation_le_one]
  by_contra! hv
  have hb:b≠0 := by rintro e;rw [e] at hv;simp at hv
  exact Valuation.transcendental_of_ne_one (v := (Rank.ring D).valuation) M b hb hv.ne' ha
variable [L.Structure M] [L.Structure K] (a:Agrees M) (dm:DC M) (b:Agrees K)
    (dk:DC K) [Algebra M K] (hf:StrictMono (algebraMap M K))
include a dm b dk hf in
theorem algebraic_range_poly (p:M[X]) (hp:p≠0) (x:K)
    (hx:aeval x p=0):∃c:M,algebraMap M K c=x := by
  let:TopologicalSpace M := Preorder.topology M
  let:OrderTopology M := ⟨rfl⟩
  let:TopologicalSpace K := Preorder.topology K
  let:OrderTopology K := ⟨rfl⟩
  induction p using (measure (fun q:M[X]=>q.natDegree)).wf.induction generalizing x with
  | h p ih=>
    let f := algebraMap M K
    by_cases hr:∃c,p.eval c=0
    · obtain ⟨c,hc⟩ := hr
      obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot c from hc)
      have hne:q≠0 := fun e=>hp (by rw [hq,e,mul_zero])
      have hlt:q.natDegree<p.natDegree := by
        rw [hq,(monic_X_sub_C c).natDegree_mul' hne,natDegree_X_sub_C]
        omega
      rw [hq,map_mul,map_sub,aeval_X,aeval_C,mul_eq_zero,sub_eq_zero] at hx
      exact hx.elim (fun h=>⟨c,h.symm⟩) (ih q hlt hne x)
    push Not at hr
    have hdeg:p.natDegree≠0 := by
      intro he
      have heq := eq_C_of_natDegree_eq_zero he
      apply hp
      rw [heq,aeval_C] at hx
      have:p.coeff 0=0 := (algebraMap M K).injective (hx.trans (map_zero _).symm)
      rw [heq,this,map_zero]
    let q := C (p.eval 0)*p
    have hq (t):0<q.eval t := by
      apply polynomial_positive a dm
      · simpa [q] using mul_self_pos.mpr (hr 0)
      · intro z
        simpa [q] using And.intro (hr 0) (hr z)
    have pos (c):0<(q.map f).eval (f c) := by
      rw [eval_map_apply]
      simpa [f] using hf (hq c)
    obtain ⟨u,hu⟩ := algebraic_hull hf (x := x) ⟨p,hp,hx⟩
    have hu':x∈Set.Icc (f (-u)) (f u) := by
      rw [map_neg]
      exact abs_le.mp hu
    have hqx:(q.map f).eval x=0 := by
      rw [eval_map]
      change aeval x q=0
      simp only [q,map_mul,hx,mul_zero]
    obtain ⟨z,hz,hder⟩ := polynomial_critical b dk _ (pos (-u)) (pos u) hu' hqx
    have hdz:aeval z p.derivative=0 := by
      rw [derivative_map,show q=C (p.eval 0)*p from rfl,derivative_mul,
        derivative_C,zero_mul,zero_add,eval_map,eval₂_mul,eval₂_C] at hder
      exact (mul_eq_zero.mp hder).resolve_left ((map_ne_zero f).mpr (hr 0))
    obtain ⟨c,hc⟩ := ih p.derivative (natDegree_derivative_lt hdeg)
      (derivative_ne_zero.mpr hdeg) z hdz
    exact ((pos c).not_ge (by rwa [show f c=z from hc])).elim
include a dm b dk hf in
theorem algebraic_range {x:K} (hx:IsAlgebraic M x):
    ∃c:M,algebraMap M K c=x := by
  obtain ⟨p,hp,he⟩ := hx
  exact algebraic_range_poly a dm b dk hf p hp x he
end TarskiDC.Reg
end
end
-- Module RankDifferentials
section
noncomputable section
namespace TarskiDC.Rank
open TarskiDC.Reg TarskiLift MvPolynomial
variable {M N:Type} [Field M] [Field N] {n:ℕ}
def masked (s:Fin n→Bool) (e:N→N) (x:Fin n→N):Coordinates n n→N :=
  Sum.elim x (fun i=>if s i then e (x i) else 0)
variable [Algebra M N]
theorem masked_eval (s:Fin n→Bool) (e:N→N) (x:Fin n→N) (p:Poly M n):
    aeval (masked s e x) p=ev (algebraMap M N) e (prune s p) x := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,eval₂_add,hp,hq]
  | mul_X p i hp=>
    rw [map_mul,hp]
    cases i with
    | inl i=>simp [masked,graph]
    | inr i=>cases h:s i<;>simp [masked,graph,h]
theorem span_defects (P:Fin n→Poly M n) (z:Coordinates n n→N)
    (hz:∀i,aeval z (P i)=0) (hreg:aeval z (detPoly P)≠0)
    (hgen:IntermediateField.adjoin M (Set.range z)= ⊤):
    let D := KaehlerDifferential.D M N
    Submodule.span N (Set.range fun i:Fin n=>
      D (z (.inr i))-z (.inr i)•D (z (.inl i)))= ⊤ := by
  intro D
  let S := Submodule.span N (Set.range fun i:Fin n=>
    D (z (.inr i))-z (.inr i)•D (z (.inl i)))
  let J:Matrix (Fin n) (Fin n) N := Matrix.of fun i j=>aeval z (gradPoly (P i) j)
  have hJ:J.det≠0 := by
    unfold detPoly at hreg
    rw [AlgHom.map_det] at hreg
    exact hreg
  have he (i:Fin n):S.mkQ (D (z (.inr i)))=z (.inr i)•S.mkQ (D (z (.inl i))) := by
    rw [←sub_eq_zero,←map_smul,←map_sub,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hx:∀j:Fin n,S.mkQ (D (z (.inl j)))=0 := by
    apply Support.matrix_module_kernel_zero J hJ (fun j=>S.mkQ (D (z (.inl j))))
    intro k
    have hk:(∑j,aeval z (pderiv j (P k))•S.mkQ (D (z j)))=0 := by
      rw [show (∑j,aeval z (pderiv j (P k))•S.mkQ (D (z j)))=
          S.mkQ (∑j,aeval z (pderiv j (P k))•D (z j)) by simp only [map_sum,map_smul],
        ←Support.derivation_mv_aeval,hz,map_zero,map_zero]
    rw [Fintype.sum_sum_type] at hk
    simp only [J,Matrix.of_apply,gradPoly,map_add,map_mul,aeval_X,add_smul,
      Finset.sum_add_distrib,mul_smul,←he]
    exact hk
  have hd:∀j,S.mkQ (D (z j))=0 := by
    rintro (j|j)
    · exact hx j
    · rw [he,hx,smul_zero]
  have hD:∀x:N,D x∈S := by
    intro x
    have hx':x∈IntermediateField.adjoin M (Set.range z) := by simp [hgen]
    induction hx' using IntermediateField.adjoin_induction with
    | mem x hx'=>
      obtain ⟨i,rfl⟩ := hx'
      exact (Submodule.Quotient.mk_eq_zero S).mp (hd i)
    | algebraMap r=>rw [D.map_algebraMap];exact S.zero_mem
    | add x y _ _ ihx ihy=>rw [map_add];exact S.add_mem ihx ihy
    | inv x _ ih=>rw [Derivation.leibniz_inv];exact S.smul_mem _ ih
    | mul x y _ _ ihx ihy=>
      rw [D.leibniz]
      exact S.add_mem (S.smul_mem _ ihy) (S.smul_mem _ ihx)
  apply top_unique
  rw [←KaehlerDifferential.span_range_derivation,Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  exact hD x
section Logarithmic
variable {ι V:Type} [AddCommGroup V] [Module N V] [Module M V]
    (D:Derivation M N V)
private theorem dlog_prod (s:Finset ι) (y:ι→N) (hy:∀i,y i≠0):
    (∏i∈s,y i)⁻¹ •D (∏i∈s,y i)=∑i∈s,(y i)⁻¹ •D (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    have hu:(∏i∈s,y i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>hy i)
    rw [Finset.prod_insert ha,Finset.sum_insert ha,←ih,D.leibniz,smul_add,
      smul_smul,smul_smul,show (y a*∏i∈s,y i)⁻¹ *y a=(∏i∈s,y i)⁻¹ by
        field_simp [hy a],
      show (y a*∏i∈s,y i)⁻¹ *(∏i∈s,y i)=(y a)⁻¹ by
        field_simp [hy a],add_comm]
private theorem dlog_zpow (y:N) (hy:y≠0) (c:ℤ):
    (y^c)⁻¹ •D (y^c)=c•(y⁻¹ •D y) := by
  rw [D.leibniz_zpow,smul_comm,smul_smul,zpow_sub₀ hy,zpow_one,
    div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ hy),one_mul]
theorem independent_mod_base [Fintype ι] [CharZero N] (x y:ι→N)
    (hy:∀i,y i≠0) (hv:LinearIndependent N (fun i=>D (y i)-y i•D (x i)))
    (c:ι→ℤ) (a b:M) (hx:∑i,c i•x i=algebraMap M N a)
    (hprod:∏i,y i^c i=algebraMap M N b):∀i,c i=0 := by
  have hs := dlog_prod D Finset.univ (fun i=>y i^c i) (fun i=>zpow_ne_zero _ (hy i))
  simp only [hprod,D.map_algebraMap,smul_zero,dlog_zpow D _ (hy _)] at hs
  have ht := congrArg D hx
  simp only [map_sum,map_zsmul,D.map_algebraMap] at ht
  have hh := Fintype.linearIndependent_iff.mp hv (fun i=>(c i:N)*(y i)⁻¹)
  have hh':∀i,(c i:N)*(y i)⁻¹ =0 := by
    apply hh
    simp only [mul_smul,smul_sub,inv_smul_smul₀ (hy _),Int.cast_smul_eq_zsmul,
      Finset.sum_sub_distrib,ht,←hs,sub_zero]
  intro i
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hh' i)).resolve_right (inv_ne_zero (hy i)))
end Logarithmic
end TarskiDC.Rank
end
end
-- Module RankSelection
section
noncomputable section
namespace TarskiDC.Rank
open TarskiDC.Reg TarskiLift MvPolynomial
def generated (M:Type) [Field M] {N:Type} [Field N] [Algebra M N] {n:ℕ}
    (s:Fin n→Bool) (e:N→N) (x:Fin n→N):IntermediateField M N :=
  IntermediateField.adjoin M (Set.range (masked s e x))
variable {M N:Type} [Field M] [Field N] [Algebra M N] {n:ℕ}
theorem finite_generated (M:Type) [Field M] [Algebra M N]
    (s:Fin n→Bool) (e:N→N) (x:Fin n→N):
    Algebra.EssFiniteType M (generated M s e x) :=
  IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range (masked s e x)))
theorem mem_generated (M:Type) [Field M] [Algebra M N]
    (s:Fin n→Bool) (e:N→N) (x:Fin n→N) (i:Fin n):
    x i∈generated M s e x :=
  IntermediateField.subset_adjoin M (Set.range (masked s e x))
    (Set.mem_range_self (Sum.inl i:Coordinates n n))
theorem exp_mem_generated (M:Type) [Field M] [Algebra M N]
    (s:Fin n→Bool) (e:N→N) (x:Fin n→N) (i:Fin n) (hi:s i=true):
    e (x i)∈generated M s e x := by
  have h:masked s e x (.inr i)∈generated M s e x :=
    IntermediateField.subset_adjoin M (Set.range (masked s e x))
      (Set.mem_range_self (Sum.inr i:Coordinates n n))
  simpa only [masked,Sum.elim_inr,hi,if_true] using h
variable [CharZero M] [LinearOrder N] [IsOrderedRing N] {e:N→N}
theorem regular_selection (he:ExpLaws e) (e₀:M→M)
    (he₀:∀r,algebraMap M N (e₀ r)=e (algebraMap M N r))
    (s:Fin n→Bool) (P:Fin n→Poly M n) (x:Fin n→N)
    (hc:∀i,Clean s (P i))
    (hz:∀i,ev (algebraMap M N) e (P i) x=0)
    (hreg:(jac (algebraMap M N) e P x).det≠0):
    ∃(ι:Type) (_:Fintype ι) (b:ι→Fin n),
      (∀i,s (b i)=true)∧
      (∀(c:ι→ℤ) (r:M),lin (x∘b) c=algebraMap M N r→∀i,c i=0)∧
      Algebra.trdeg M (generated M s e x)≤Fintype.card ι := by
  classical
  let K := generated M s e x
  let z := masked s e x
  let w:Coordinates n n→K := fun i=>⟨z i,IntermediateField.subset_adjoin M _
    (Set.mem_range_self i)⟩
  have hw (p:Poly M n) (h:Clean s p):
      K.val (aeval w p)=ev (algebraMap M N) e p x := by
    rw [comp_aeval_apply]
    change aeval (masked s e x) p=_
    rw [masked_eval,show prune s p=p from h]
  have hwz (i:Fin n):aeval w (P i)=0 := by
    apply K.val.injective
    change K.val (aeval w (P i))=K.val 0
    rw [hw _ (hc i),hz,map_zero]
  have hwr:aeval w (detPoly P)≠0 := by
    intro h
    apply hreg
    rw [←ev_detPoly,←hw _ (clean_det s hc),h,map_zero]
  have hwgen:IntermediateField.adjoin M (Set.range w)= ⊤ := by
    apply top_unique
    rintro ⟨a,ha⟩ hmem
    clear hmem
    change a∈IntermediateField.adjoin M (Set.range z) at ha
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha=>
      obtain ⟨i,rfl⟩ := ha
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    | algebraMap r=>exact IntermediateField.algebraMap_mem _ r
    | add a b _ _ iha ihb=>exact add_mem iha ihb
    | mul a b _ _ iha ihb=>exact mul_mem iha ihb
    | inv a _ ih=>exact inv_mem ih
  let:Algebra.EssFiniteType M K := finite_generated M s e x
  let D := KaehlerDifferential.D M K
  let v (i:Fin n) := D (w (.inr i))-w (.inr i)•D (w (.inl i))
  obtain ⟨ι,b,hb,hspan,hli⟩ := exists_linearIndependent' K v
  let:Finite ι := Finite.of_injective b hb
  let := Fintype.ofFinite ι
  let a (i:ι) := w (.inl (b i))
  let y (i:ι) := w (.inr (b i))
  have hy (i):y i≠0 := by
    intro h
    apply hli.ne_zero i
    change D (y i)-y i•D (a i)=0
    rw [h,map_zero,zero_smul,sub_zero]
  have hs (i):s (b i)=true := by
    by_contra h
    apply hy i
    apply K.val.injective
    rw [map_zero]
    change masked s e x (.inr (b i))=0
    simp [masked,h]
  have hyval (i):K.val (y i)=e ((x∘b) i) := by
    change masked s e x (.inr (b i))=_
    simp [masked,hs]
  refine ⟨ι,inferInstance,b,hs,?_,?_⟩
  · intro c r hr
    apply independent_mod_base D a y hy hli c r (e₀ r)
    · apply K.val.injective
      change K.val (∑i,c i•a i)=K.val (algebraMap M K r)
      rw [map_sum,K.val.commutes]
      simp only [map_zsmul]
      exact hr
    · apply K.val.injective
      change K.val (∏i,y i^c i)=K.val (algebraMap M K (e₀ r))
      rw [map_prod,K.val.commutes]
      simp only [map_zpow₀,hyval]
      rw [←exp_lin he,hr,he₀]
  · change Algebra.trdeg M K≤_
    rw [←Support.DifferentialDimension.kaehler_rank_eq_trdeg M K,←rank_top K Ω[K⁄M],
      ←span_defects P w hwz hwr hwgen,←hspan]
    exact (rank_span_le _).trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fintype ι))
end TarskiDC.Rank
end
end
-- Module SignedCut
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {M K:Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field K] [LinearOrder K] [IsOrderedRing K]
def CountDef (K:Type) [L.Structure K] (I:K→ℕ):Prop :=
  ∀k:ℕ,(Set.univ:Set K).Definable₁ L {x | k≤I x}
def Wide (f:M →+* K) (q:K):Prop :=
  (∀x,f x<q→∃y,f x<f y∧f y<q)∧
  (∀x,q<f x→∃y,q<f y∧f y<f x)
section topology
variable [TopologicalSpace K] [OrderTopology K]
def LocalDecrease (I:K→ℕ) (q:K):Prop :=
  ∀ᶠ t in 𝓝 q,(t≤q→I q≤I t)∧(q≤t→I t≤I q)
def Jump (I:K→ℕ) (q:K):Prop :=
  (∀ᶠ t in 𝓝[<] q,I q<I t)∨(∀ᶠ t in 𝓝[>] q,I t<I q)
theorem global_decrease [L.Structure K] (a:Agrees K) (dc:DC K)
    {I:K→ℕ} (hd:CountDef K I) {l r:K}
    (hloc:∀q∈Set.Icc l r,LocalDecrease I q):AntitoneOn I (Set.Icc l r) := by
  intro x hx y hy hxy
  by_contra! ht
  let S:Set K := {u | u∈Set.Icc x y∧¬I y≤I u}
  have ds:(Set.univ:Set K).Definable₁ L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const x) (Defs.var (0:Fin 1)))
      (Defs.le a (Defs.var (0:Fin 1)) (Defs.const y))) (hd (I y)).compl
  have hxs:x∈S := ⟨⟨le_rfl,hxy⟩,ht.not_ge⟩
  obtain ⟨s,hs⟩ := definable_lub a dc ds ⟨x,hxs⟩ ⟨y,fun _ h=>h.1.2⟩
  have hxs' := hs.1 hxs
  have hsy:s≤y := hs.2 (fun _ h=>h.1.2)
  obtain ⟨u,v,⟨hu,hv⟩,hdec⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hloc s ⟨hx.1.trans hxs',hsy.trans hy.2⟩)
  by_cases h:I y≤I s
  · apply hu.not_ge
    apply hs.2
    intro z hz
    by_contra! hz'
    have hzs := hs.1 hz
    exact hz.2 (h.trans ((hdec ⟨hz',hzs.trans_lt hv⟩).1 hzs))
  · have hlt:s<y := hsy.lt_of_ne (fun e=>h (by rw [e]))
    obtain ⟨w,hsw,hw⟩ := exists_between (lt_min hlt hv)
    obtain ⟨hwy,hwv⟩ := lt_min_iff.mp hw
    have hi := (hdec ⟨hu.trans hsw,hwv⟩).2 hsw.le
    exact hsw.not_ge (hs.1 ⟨⟨hxs'.trans hsw.le,hwy.le⟩,fun h'=>h (h'.trans hi)⟩)
theorem jump_threshold {I:K→ℕ} {l r q:K} (h:AntitoneOn I (Set.Icc l r))
    (hl:l<q) (hr:q<r) (hj:Jump I q):
    ∃k:ℕ,(∀x∈Set.Icc l r,x<q→k≤I x)∧
      (∀x∈Set.Icc l r,q<x→I x<k) := by
  have hq:q∈Set.Icc l r := ⟨hl.le,hr.le⟩
  rcases hj with hj|hj
  · refine ⟨I q+1,?_,fun x hx hx'=>Nat.lt_succ_of_le (h hq hx hx'.le)⟩
    intro x hx hx'
    obtain ⟨t,ht,hxt⟩ := (hj.and (show ∀ᶠ t in 𝓝[<] q,x<t∧t<q from
      Ioo_mem_nhdsLT hx')).exists
    exact Nat.succ_le_of_lt (ht.trans_le
      (h hx ⟨hx.1.trans hxt.1.le,(hxt.2.trans hr).le⟩ hxt.1.le))
  · refine ⟨I q,fun x hx hx'=>h hx hq hx'.le,?_⟩
    intro x hx hx'
    obtain ⟨t,ht,hxt⟩ := (hj.and (show ∀ᶠ t in 𝓝[>] q,q<t∧t<x from
      Ioo_mem_nhdsGT hx')).exists
    exact (h ⟨(hl.trans hxt.1).le,hxt.2.le.trans hx.2⟩ hx hxt.2.le).trans_lt ht
theorem descend_jump [L.Structure M] [L.Structure K]
    (a:Agrees M) (b:Agrees K) (dm:DC M) (dk:DC K)
    (f:M →+* K) (hf:StrictMono f) {J:M→ℕ} {I:K→ℕ}
    (hdm:CountDef M J) (hdk:CountDef K I) (he:∀x,J x=I (f x))
    {l r:M} {q:K} (hl:f l<q) (hr:q<f r) (hw:Wide f q)
    (hloc:∀z∈Set.Icc (f l) (f r),LocalDecrease I z) (hj:Jump I q):
    ∃x,f x=q := by
  obtain ⟨k,hlo,hhi⟩ := jump_threshold (global_decrease b dk hdk hloc) hl hr hj
  let S:Set M := {x | x∈Set.Icc l r∧k≤J x}
  have ds:(Set.univ:Set M).Definable₁ L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const l) (Defs.var (0:Fin 1)))
      (Defs.le a (Defs.var (0:Fin 1)) (Defs.const r))) (hdm k)
  have hlr := (hl.trans hr).le
  have hlS:l∈S := ⟨⟨le_rfl,hf.le_iff_le.mp hlr⟩,
    by rw [he];exact hlo _ ⟨le_rfl,hlr⟩ hl⟩
  obtain ⟨s,hs⟩ := definable_lub a dm ds ⟨l,hlS⟩ ⟨r,fun _ h=>h.1.2⟩
  refine ⟨s,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨t,ht,hst⟩ := hw.2 _ h
    apply hst.not_ge
    apply hf.monotone
    apply hs.2
    intro x hx
    apply hf.le_iff_le.mp
    by_contra! htx
    have h' := hhi (f x) ⟨hf.monotone hx.1.1,hf.monotone hx.1.2⟩ (ht.trans htx)
    rw [←he] at h'
    exact h'.not_ge hx.2
  · by_contra! h
    obtain ⟨t,hst,ht⟩ := hw.1 _ h
    have hlt := (hf.monotone (hs.1 hlS)).trans hst.le
    have htr := (ht.trans hr).le
    have htS:t∈S := ⟨⟨hf.le_iff_le.mp hlt,hf.le_iff_le.mp htr⟩,
      by rw [he];exact hlo _ ⟨hlt,htr⟩ ht⟩
    exact hst.not_ge (hf.monotone (hs.1 htS))
end topology
end TarskiDC.Reg.Signed
end
end
-- Module SignedCount
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M K:Type} {n:ℕ}
def fiber (C:Set (Fin n→K)) (p:Fin n) (t:K):Set (Fin n→K) :=
  {x | x∈C∧x p=t}
def sites (C:Set (Fin n→K)) (p:Fin n) (W:Bool→Set (Fin n→K)) (t:K):
    Set ((Fin n→K)×Bool) := {z | z.1∈fiber C p t∧z.1∈W z.2}
def count (C:Set (Fin n→K)) (p:Fin n) (W:Bool→Set (Fin n→K)) (t:K) :=
  (sites C p W t).ncard
variable {C:Set (Fin n→K)} {p:Fin n} {W:Bool→Set (Fin n→K)}
theorem sites_finite {t:K} (h:(fiber C p t).Finite):
    (sites C p W t).Finite :=
  (h.prod (Set.finite_univ:(Set.univ:Set Bool).Finite)).subset fun _ hz=>⟨hz.1,trivial⟩
theorem count_eq (f:M→K) (hf:Function.Injective f)
    {D:Set (Fin n→M)} {V:Bool→Set (Fin n→M)}
    (hC:∀x,x∈D↔f∘x∈C) (hW:∀b x,x∈V b↔f∘x∈W b)
    (t:M) (hback:∀x∈fiber C p (f t),∃y,f∘y=x):
    count D p V t=count C p W (f t) := by
  refine Set.ncard_congr (fun z _=>(f∘z.1,z.2)) ?_ ?_ ?_
  · rintro ⟨x,b⟩ ⟨⟨hx,hp⟩,hw⟩
    exact ⟨⟨(hC _).mp hx,congrArg f hp⟩,(hW _ _).mp hw⟩
  · rintro ⟨x,b⟩ ⟨y,c⟩ _ _ h
    obtain ⟨he,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (funext fun i=>hf (congrFun he i)) rfl
  · rintro ⟨x,b⟩ ⟨hx,hw⟩
    obtain ⟨y,rfl⟩ := hback x hx
    exact ⟨(y,b),⟨⟨(hC _).mpr hx.1,hf hx.2⟩,(hW _ _).mpr hw⟩,rfl⟩
theorem count_iff (t:K) (k:ℕ) (h:(fiber C p t).Finite):
    k≤count C p W t↔
      ∃(b:Fin k→Bool) (v:Fin k×Fin n→K),
        (∀i,((fun j=>v (i,j)),b i)∈sites C p W t)∧
        Function.Injective (fun i=>((fun j=>v (i,j)),b i)) := by
  classical
  letI := (sites_finite (W := W) h).fintype
  change k≤(sites C p W t).ncard↔_
  have hcard:k≤(sites C p W t).ncard↔Nonempty (Fin k ↪ ↥(sites C p W t)) := by
    rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_fin,Set.fintypeCard_eq_ncard]
  rw [hcard]
  constructor
  · rintro ⟨e⟩
    exact ⟨fun i=>(e i).val.2,fun z=>(e z.1).val.1 z.2,fun i=>(e i).property,
      fun i j hij=>e.injective (Subtype.ext hij)⟩
  · rintro ⟨b,v,hv,hi⟩
    exact ⟨⟨fun i=>⟨_,hv i⟩,fun i j hij=>hi (congrArg Subtype.val hij)⟩⟩
variable [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    {α β:Type}
omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem const_prop (P:Prop):Defs.D fun _:α→K=>P := by
  by_cases h:P
  · simpa [Defs.D,h] using (Set.definable_univ (A := Set.univ) (L := L) (M := K) (α := α))
  · simpa [Defs.D,h] using (Set.definable_empty (A := Set.univ) (L := L) (M := K) (α := α))
omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem exists_idx [Finite β] {P:(α→K)→β→Prop} (h:∀i,Defs.D fun v=>P v i):
    Defs.D fun v=>∃i,P v i := by
  simp only [Defs.D,Set.ofPred_exists]
  exact Set.definable_iUnion_of_finite h
theorem inj_def (a:Agrees K) {k:ℕ} (b:Fin k→Bool) (u:Fin k×Fin n→α):
    Defs.D fun v:α→K=>Function.Injective (fun i=>((fun j=>v (u (i,j))),b i)) := by
  change Defs.D fun v:α→K=>∀i j,((fun l=>v (u (i,l))),b i)=
    ((fun l=>v (u (j,l))),b j)→i=j
  apply Defs.allIdx
  intro i
  apply Defs.allIdx
  intro j
  apply Defs.impl _ (const_prop (i=j))
  simp only [Prod.mk.injEq,funext_iff]
  apply Defs.conj _ (const_prop (b i=b j))
  exact Defs.allIdx fun l=>defeq_term a (Defs.var _) (Defs.var _)
theorem count_def (a:Agrees K) (hC:(Set.univ:Set K).Definable L C)
    (hW:∀b,(Set.univ:Set K).Definable L (W b)) (hfin:∀t,(fiber C p t).Finite):
    CountDef K (count C p W) := by
  intro k
  unfold Set.Definable₁
  simp only [Set.mem_ofPred_eq,count_iff _ _ (hfin _)]
  apply exists_idx
  intro b
  apply Defs.someVec (fun (v:Fin 1→K) (w:Fin k×Fin n→K)=>
    (∀i,((fun j=>w (i,j)),b i)∈sites C p W (v 0))∧
      Function.Injective (fun i=>((fun j=>w (i,j)),b i)))
  apply Defs.conj _ (inj_def a b Sum.inr)
  apply Defs.allIdx
  intro i
  let u := fun j=>(Sum.inr (i,j):Fin 1⊕Fin k×Fin n)
  exact Defs.conj (Defs.conj (hC.preimage_comp u)
      (defeq_term a (Defs.var (u p)) (Defs.var (Sum.inl 0))))
    ((hW (b i)).preimage_comp u)
end TarskiDC.Reg.Signed
end
end
-- Module SignedCover
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] {n:ℕ}
    {C:Set (Fin n→K)} {p:Fin n} {q:K}
def CompactData (C:Set (Fin n→K)):Prop :=
  (Set.univ:Set K).Definable L C∧IsClosed C∧
    ∃(l u:Fin n→K),∀x∈C,∀i,l i≤x i∧x i≤u i
theorem eventual_subset (a:Agrees K) (dc:DC K) (hc:CompactData C)
    {V:Set (Fin n→K)} (hv:(Set.univ:Set K).Definable L V)
    (ho:IsOpen V) (hcov:fiber C p q⊆V): ∀ᶠ t in 𝓝 q,fiber C p t⊆V := by
  let S := fun u:K=>{x | x∈C∧x∉V∧ |x p-q| ≤u}
  have hs:Nested.Family S := by
    let i := (Sum.inr:Fin n→Fin 1⊕Fin n)
    exact Defs.conj (hc.1.preimage_comp i) (Defs.conj (hv.compl.preimage_comp i)
      (Defs.absle a (Defs.sub a (Defs.var (i p)) (Defs.const q)) (Defs.var (Sum.inl 0))))
  have hcl (u:K):IsClosed (S u) :=
    hc.2.1.inter (ho.isClosed_compl.inter
      (isClosed_le ((continuous_apply p).sub continuous_const).abs continuous_const))
  by_cases h:∀u:K,0<u→(S u).Nonempty
  · obtain ⟨l,b,hbox⟩ := hc.2.2
    obtain ⟨x,hx⟩ := Nested.intersection a dc hs h
      (fun _ _ _ h y hy=>⟨hy.1,hy.2.1,hy.2.2.trans h⟩)
      (fun _ _ y hy=>hbox y hy.1) (fun u _=>hcl u)
    have he:x p=q := by
      by_contra he'
      have hp := abs_pos.mpr (sub_ne_zero.mpr he')
      exact (half_lt_self hp).not_ge (hx _ (half_pos hp)).2.2
    exact ((hx 1 one_pos).2.1 (hcov ⟨(hx 1 one_pos).1,he⟩)).elim
  · obtain ⟨u,hh⟩ := not_forall.mp h
    obtain ⟨hu,he⟩ := _root_.not_imp.mp hh
    filter_upwards [eventually_abs_sub_lt q hu] with t ht
    rintro x ⟨hx,hp⟩
    by_contra h'
    exact he ⟨x,hx,h',by rw [hp];exact ht.le⟩
structure Chart (C:Set (Fin n→K)) (p:Fin n) (q:K) (x:Fin n→K) where
  path:K→Fin n→K
  radius:K
  pos:0<radius
  through:path q=x
  cont:ContinuousAt path q
  local_data: ∀ᶠ t in 𝓝 q,path t∈fiber C p t∧
    ∀y∈fiber C p t,(∀i,|y i-x i| <radius)→path t=y
theorem charts_cover (a:Agrees K) (dc:DC K) (hc:CompactData C)
    (hfin:(fiber C p q).Finite)
    (F:∀z: ↥(fiber C p q),Chart C p q z.val):
    ∀ᶠ t in 𝓝 q,Function.Injective (fun z=>(F z).path t)∧
      (∀z,(F z).path t∈fiber C p t)∧
      (∀x∈fiber C p t,∃z,(F z).path t=x) := by
  classical
  let A := ↥(fiber C p q)
  let:Fintype A := hfin.fintype
  let V := {y:Fin n→K | ∃z:A,∀i,|y i-z.val i| <(F z).radius}
  have hv:(Set.univ:Set K).Definable L V := by
    apply exists_idx
    intro z
    apply Defs.allIdx
    intro i
    simp only [abs_lt]
    have lt_def {u v:(Fin n→K)→K} (hu:Defs.Td u) (hw:Defs.Td v):
        Defs.D fun x=>u x<v x := by
      simpa only [Defs.D,Set.compl_ofPred,not_le] using (Defs.le a hw hu).compl
    have hd := Defs.sub a (Defs.var (α := Fin n) i) (Defs.const (z.val i))
    exact Defs.conj (lt_def (Defs.const _) hd) (lt_def hd (Defs.const _))
  have ho:IsOpen V := by
    simp only [V,Set.ofPred_exists,Set.ofPred_forall]
    exact isOpen_iUnion fun z=>isOpen_iInter_of_finite fun i=>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hcov:fiber C p q⊆V := by
    intro x hx
    exact ⟨⟨x,hx⟩,fun i=>by simpa using (F ⟨x,hx⟩).pos⟩
  have hinj: ∀ᶠ t in 𝓝 q,Function.Injective (fun z=>(F z).path t) := by
    suffices hh: ∀ᶠ t in 𝓝 q,∀(z y:A),(F z).path t=(F y).path t→z=y by
      exact hh.mono fun _ h _ _=>h _ _
    refine eventually_all.mpr fun z=>eventually_all.mpr fun y=>?_
    by_cases he:z=y
    · exact Eventually.of_forall fun _ _=>he
    have hne:(F z).path q≠(F y).path q := by
      rw [(F z).through,(F y).through]
      exact fun h=>he (Subtype.ext h)
    exact (((F z).cont.ne_iff_eventually_ne (F y).cont).mp hne).mono fun _ h hv=>(h hv).elim
  filter_upwards [hinj,eventual_subset a dc hc hv ho hcov,
    eventually_all.mpr (fun z=>(F z).local_data)] with t hi hcov' ht
  refine ⟨hi,fun z=>(ht z).1,fun x hx=>?_⟩
  obtain ⟨z,hz⟩ := hcov' hx
  exact ⟨z,(ht z).2 x hx hz⟩
end TarskiDC.Reg.Signed
end
end
-- Module SignedChange
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] {n:ℕ}
    {C:Set (Fin n→K)} {p:Fin n} {q:K}
def Stable (W:Bool→Set (Fin n→K)) (q:K) (x:Fin n→K) (γ:K→Fin n→K) :=
  ∀ᶠ t in 𝓝 q,(t≤q→∀b,x∈W b→γ t∈W b)∧
    (q≤t→∀b,γ t∈W b→x∈W b)
def Falls (W:Bool→Set (Fin n→K)) (q:K) (x:Fin n→K) (γ:K→Fin n→K) :=
  (∃b,x∉W b∧ ∀ᶠ t in 𝓝[<] q,γ t∈W b)∨
  (∃b,x∈W b∧ ∀ᶠ t in 𝓝[>] q,γ t∉W b)
def labels (F:∀z: ↥(fiber C p q),Chart C p q z.val) (W:Bool→Set (Fin n→K))
    (t:K):Set (↥(fiber C p q)×Bool) := {u | (F u.1).path t∈W u.2}
theorem labels_count (a:Agrees K) (dc:DC K) (hc:CompactData C)
    (hfin:(fiber C p q).Finite) (F:∀z: ↥(fiber C p q),Chart C p q z.val)
    (W:Bool→Set (Fin n→K)):
    ∀ᶠ t in 𝓝 q,(labels F W t).ncard=count C p W t := by
  filter_upwards [charts_cover a dc hc hfin F] with t ht
  obtain ⟨hi,hz,hs⟩ := ht
  refine Set.ncard_congr (fun u _=>((F u.1).path t,u.2)) ?_ ?_ ?_
  · exact fun u hu=>⟨hz u.1,hu⟩
  · rintro ⟨x,b⟩ ⟨y,c⟩ _ _ he
    exact Prod.ext (hi (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · rintro ⟨x,b⟩ ⟨hx,hw⟩
    obtain ⟨z,rfl⟩ := hs x hx
    exact ⟨(z,b),hw,rfl⟩
variable {F:∀z: ↥(fiber C p q),Chart C p q z.val} {W:Bool→Set (Fin n→K)}
omit [L.Structure K] [IsOrderedRing K] [OrderTopology K] in
theorem labels_mono (hfin:(fiber C p q).Finite)
    (h:∀z,Stable W q z.val (F z).path):
    ∀ᶠ t in 𝓝 q,(t≤q→labels F W q⊆labels F W t)∧
      (q≤t→labels F W t⊆labels F W q) := by
  let:Fintype ↥(fiber C p q) := hfin.fintype
  filter_upwards [eventually_all.mpr h] with t ht
  constructor
  · rintro hle ⟨z,b⟩ hz
    change (F z).path q∈W b at hz
    rw [(F z).through] at hz
    exact (ht z).1 hle b hz
  · rintro hle ⟨z,b⟩ hz
    change (F z).path q∈W b
    rw [(F z).through]
    exact (ht z).2 hle b hz
theorem local_decrease (a:Agrees K) (dc:DC K) (hc:CompactData C)
    (hfin:(fiber C p q).Finite) (h:∀z,Stable W q z.val (F z).path):
    LocalDecrease (count C p W) q := by
  let:Fintype ↥(fiber C p q) := hfin.fintype
  have he := labels_count a dc hc hfin F W
  filter_upwards [labels_mono hfin h,he] with t ht hcount
  rw [←he.self_of_nhds,←hcount]
  exact ⟨fun ht'=>Set.ncard_le_ncard (ht.1 ht'),fun ht'=>Set.ncard_le_ncard (ht.2 ht')⟩
theorem local_jump (a:Agrees K) (dc:DC K) (hc:CompactData C)
    (hfin:(fiber C p q).Finite) (h:∀z,Stable W q z.val (F z).path)
    (z: ↥(fiber C p q)) (hz:Falls W q z.val (F z).path):
    Jump (count C p W) q := by
  let:Fintype ↥(fiber C p q) := hfin.fintype
  have he := labels_count a dc hc hfin F W
  have hm := (labels_mono hfin h).and he
  rcases hz with ⟨b,hb,hbb⟩|⟨b,hb,hbb⟩
  · left
    filter_upwards [hbb,hm.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h₁ h₂ h₃
    rw [←he.self_of_nhds,←h₂.2]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨h₂.1.1 (show t<q from h₃).le,fun h'=>hb ?_⟩
    have htag:(F z).path q∈W b := h' (show (z,b)∈labels F W t from h₁)
    rwa [(F z).through] at htag
  · right
    filter_upwards [hbb,hm.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h₁ h₂ h₃
    rw [←he.self_of_nhds,←h₂.2]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨h₂.1.2 (show q<t from h₃).le,fun h'=>h₁ ?_⟩
    have htag:(z,b)∈labels F W q := by
      change (F z).path q∈W b
      rwa [(F z).through]
    exact h' htag
end TarskiDC.Reg.Signed
end
end
-- Module SignedSigns
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {K:Type} [Field K] [LinearOrder K] [IsOrderedRing K] {n:ℕ}
def marker (g J:(Fin n→K)→K):Bool→Set (Fin n→K)
  | false=>{x | 0≤g x∨0<J x}
  | true=>{x | g x<0∧0<J x}
theorem marker_def [L.Structure K] (a:Agrees K)
    {g J:(Fin n→K)→K} (hg:Defs.Td g) (hJ:Defs.Td J)
    (b:Bool):(Set.univ:Set K).Definable L (marker g J b) := by
  have hp:Defs.D fun x=>0<J x := by
    simpa only [Defs.D,Set.compl_ofPred,not_le] using (Defs.le a hJ (Defs.const 0)).compl
  cases b
  · exact (Defs.le a (Defs.const 0) hg).union hp
  · apply Defs.conj _ hp
    simpa only [Defs.D,Set.compl_ofPred,not_le] using (Defs.le a (Defs.const 0) hg).compl
variable [TopologicalSpace K] [OrderTopology K] {q:K}
theorem cross_pos {g:K→K} {b:K} (h:Deriv g q b) (hp:0<b) (hg:g q=0):
    ∀ᶠ t in 𝓝 q,(t<q→ g t<0)∧(q<t→0<g t) := by
  obtain ⟨δ,hδ,hs⟩ := h _ (half_pos hp)
  filter_upwards [eventually_abs_sub_lt q hδ] with t ht
  have he := hs t ht
  rw [hg,sub_zero] at he
  constructor
  · intro hlt
    rw [abs_of_neg (sub_neg.mpr hlt)] at he
    linarith only [(abs_le.mp he).2,mul_neg_of_pos_of_neg hp (sub_neg.mpr hlt)]
  · intro hlt
    rw [abs_of_pos (sub_pos.mpr hlt)] at he
    linarith only [(abs_le.mp he).1,mul_pos hp (sub_pos.mpr hlt)]
theorem cross_neg {g:K→K} {b:K} (h:Deriv g q b) (hp:b<0) (hg:g q=0):
    ∀ᶠ t in 𝓝 q,(t<q→0<g t)∧(q<t→ g t<0) := by
  obtain ⟨δ,hδ,hs⟩ := h _ (half_pos (neg_pos.mpr hp))
  filter_upwards [eventually_abs_sub_lt q hδ] with t ht
  have he := hs t ht
  rw [hg,sub_zero] at he
  constructor
  · intro hlt
    rw [abs_of_neg (sub_neg.mpr hlt)] at he
    linarith only [(abs_le.mp he).1,mul_pos_of_neg_of_neg hp (sub_neg.mpr hlt)]
  · intro hlt
    rw [abs_of_pos (sub_pos.mpr hlt)] at he
    linarith only [(abs_le.mp he).2,mul_neg_of_neg_of_pos hp (sub_pos.mpr hlt)]
theorem pos_same {g:K→K} (hc:ContinuousAt g q) (h:g q≠0):
    ∀ᶠ t in 𝓝 q,(0<g t↔0<g q) := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with t ht
    exact iff_of_false ht.not_gt h.not_gt
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with t ht
    exact iff_of_true ht h
theorem marker_behavior {g J:(Fin n→K)→K} {x:Fin n→K} {γ:K→Fin n→K}
    (hc:Continuous g) (hj:Continuous J) (hx:J x≠0)
    (hγ:γ q=x) (hcont:ContinuousAt γ q)
    (hd:g x=0→∃b:K,0<b∧Deriv (fun t=>g (γ t)) q (b/J x)):
    Stable (marker g J) q x γ∧(g x=0→Falls (marker g J) q x γ) := by
  have hsgn: ∀ᶠ t in 𝓝 q,0<J (γ t)↔0<J x := by
    simpa only [hγ] using pos_same (hj.continuousAt.comp' hcont) (by simpa [hγ] using hx)
  by_cases hzero:g x=0
  · obtain ⟨b,hb,hder⟩ := hd hzero
    have h0:g (γ q)=0 := by rw [hγ,hzero]
    rcases lt_or_gt_of_ne hx with hneg|hpos
    · have hs := (cross_neg hder (div_neg_of_pos_of_neg hb hneg) h0).and hsgn
      constructor
      · filter_upwards [hs] with t ht
        constructor
        · intro hle i hi
          have hy:0≤g (γ t) := hle.eq_or_lt.elim (fun eq=>eq.symm▸h0.ge)
            (fun hl=>(ht.1.1 hl).le)
          cases i
          · exact Or.inl hy
          · exact (hneg.not_gt hi.2).elim
        · intro _ i hi
          cases i
          · exact Or.inl hzero.ge
          · exact (hneg.not_gt (ht.2.mp hi.2)).elim
      · intro _
        right
        refine ⟨false,Or.inl hzero.ge,?_⟩
        filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hgt
        exact fun h=>h.elim (ht.1.2 hgt).not_ge (fun hz=>hneg.not_gt (ht.2.mp hz))
    · have hs := (cross_pos hder (div_pos hb hpos) h0).and hsgn
      constructor
      · filter_upwards [hs] with t ht
        constructor
        · intro _ i hi
          cases i
          · exact Or.inr (ht.2.mpr hpos)
          · exact (hi.1.ne hzero).elim
        · intro hle i hi
          have hy:0≤g (γ t) := hle.eq_or_lt.elim (fun eq=>eq▸h0.ge)
            (fun hl=>(ht.1.2 hl).le)
          cases i
          · exact Or.inr hpos
          · exact (hi.1.not_ge hy).elim
      · intro _
        left
        refine ⟨true,fun h=>h.1.ne hzero,?_⟩
        filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hlt
        exact ⟨ht.1.1 hlt,ht.2.mpr hpos⟩
  · have hgn: ∀ᶠ t in 𝓝 q,g (γ t)<0↔g x<0 := by
      simpa only [Pi.neg_apply,hγ,neg_pos] using pos_same (hc.continuousAt.comp' hcont).neg
        (by simpa [hγ] using hzero)
    refine ⟨?_,fun h=>(hzero h).elim⟩
    filter_upwards [hsgn,hgn] with t ht hu
    have he (b:Bool):γ t∈marker g J b↔x∈marker g J b := by
      cases b
      · exact or_congr (by rw [←not_lt,←not_lt,hu]) ht
      · exact and_congr hu ht
    exact ⟨fun _ i=>(he i).mpr,fun _ i=>(he i).mp⟩
end TarskiDC.Reg.Signed
end
end
-- Module SignedCurve
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift TarskiContract
open scoped Topology
variable {M K:Type} [Field M] [Field K] {n:ℕ}
variable (f:M →+* K) (d:K→K) (P:Fin n→Poly M n) (k:Fin n)
def curve:Set (Fin n→K) := {x | ∀i,i≠k→ev f d (P i) x=0}
def size (x:Fin n→K) := ∑i,x i^2
def sizePoly:Poly M n := ∑i:Fin n,X (.inl i)^2
theorem ev_size (x:Fin n→K):ev f d sizePoly x=size x := by
  simp [ev,graph,sizePoly,size]
theorem clean_size (s:Fin n→Bool):Clean (M := M) s sizePoly := by
  simp [Clean,sizePoly]
theorem projected {x:Fin n→K} (hk:P k=X (.inl k)) (hx:x∈curve f d P k):
    systemAt f d P x=Pi.single k (x k) := by
  funext i
  by_cases h:i=k
  · subst i;simp [systemAt,hk]
  · simp [systemAt,hx _ h,Pi.single_eq_of_ne h]
variable [LinearOrder K] [IsOrderedRing K]
def trunc (b:K):Set (Fin n→K) := {x | x∈curve f d P k∧size x≤b}
theorem size_box {x:Fin n→K} {b:K} (hb:size x≤b) (i:Fin n):
    -(b+1)≤x i∧x i≤b+1 := by
  have hi:x i^2≤b :=
    (Finset.single_le_sum (f := fun i=>x i^2) (fun i _=>sq_nonneg _) (Finset.mem_univ i)).trans hb
  constructor<;>nlinarith [sq_nonneg (x i-1),sq_nonneg (x i+1),sq_nonneg (x i)]
variable [L.Structure K] (a:Agrees K)
theorem curve_def (ha:Agrees K):
    (Set.univ:Set K).Definable L (curve f E P k) := by
  have h:Defs.D fun v:Fin n→K=>∀i:{i // i≠k},ev f E (P i.val) v=0 := by
    apply Defs.allIdx
    intro i
    exact defeq_term ha (ev_term f ha (P i.val) id) (Defs.const 0)
  simpa only [curve,Defs.D,Subtype.forall] using h
theorem size_term (ha:Agrees K):Defs.Td (size:(Fin n→K)→K) := by
  simpa only [Function.comp_id,ev_size] using ev_term (RingHom.id K) ha sizePoly (id:Fin n→Fin n)
theorem trunc_def (ha:Agrees K) (b:K):
    (Set.univ:Set K).Definable L (trunc f E P k b) :=
  (curve_def f P k ha).inter (Defs.le ha (size_term ha) (Defs.const b))
variable [TopologicalSpace K] [OrderTopology K]
omit [L.Structure K] in
theorem size_cont:Continuous (size:(Fin n→K)→K) := by
  unfold size
  fun_prop
omit [L.Structure K] in
theorem curve_closed (hd:Continuous d):IsClosed (curve f d P k) := by
  simp only [curve,Set.ofPred_forall]
  exact isClosed_iInter fun i=>isClosed_iInter fun _=>
    isClosed_eq (ev_cont f d hd _) continuous_const
theorem trunc_data (ha:Agrees K) (he:ExpLaws (E:K→K)) (b:K):
    CompactData (trunc f E P k b) :=
  ⟨trunc_def f P k ha b,(curve_closed f E P k (exp_cont he)).inter
    (isClosed_le size_cont continuous_const),fun _=> -(b+1),fun _=>b+1,
    fun _ hx=>size_box hx.2⟩
theorem deriv_shift {g:K→K} {β:K} (h:Deriv g 0 β) (q:K):
    Deriv (fun t=>g (t-q)) q β := by
  intro ε hp
  obtain ⟨δ,hd,hs⟩ := h ε hp
  refine ⟨δ,hd,fun t ht=>?_⟩
  simpa only [sub_self,sub_zero] using hs (t-q) (by simpa using ht)
theorem chart_at (ha:Agrees K) (dc:DC K) (he:ExpLaws (E:K→K))
    (hk:P k=X (.inl k)) {b q:K} {x:Fin n→K}
    (hx:x∈curve f E P k) (hq:x k=q) (hb:size x<b)
    (hr:(jac f E P x).det≠0):
    ∃F:Chart (trunc f E P k b) k q x,
      ∀p:Poly M n,Deriv (fun t=>ev f E p (F.path t)) q
        (ev f E (D P k p) x/(jac f E P x).det) := by
  subst q
  obtain ⟨r,rp,h,_⟩ := inverse_estimate f he P x (Fin.pos k) hr
  obtain ⟨γ,h0,_,hg⟩ := inverse_path f ha dc he P k x hr
  have h0c := hg.self_of_nhds.1
  let η:K→Fin n→K := fun t=>γ (t-x k)
  have hη:η (x k)=x := by simp [η,h0]
  have hs:Tendsto (fun t=>t-x k) (𝓝 (x k)) (𝓝 (0:K)) := by
    have ht:ContinuousAt (fun t:K=>t-x k) (x k) := by fun_prop
    simpa only [sub_self] using ht.tendsto
  have hc:ContinuousAt η (x k) := by
    unfold ContinuousAt
    rw [hη]
    have ht := h0c.tendsto.comp hs
    rw [h0] at ht
    exact ht
  have hr': ∀ᶠ t in 𝓝 (x k),η t∈cube x r := by
    apply eventually_all.mpr
    intro i
    have hi:Tendsto (fun t=>η t i) (𝓝 (x k)) (𝓝 (x i)) := by
      simpa [hη] using ((continuous_apply i).continuousAt.comp' hc).tendsto
    exact (hi.eventually (eventually_abs_sub_lt (x i) rp)).mono fun _ hu=>hu.le
  have hb': ∀ᶠ t in 𝓝 (x k),size (η t)<b :=
    (size_cont.continuousAt.comp' hc).eventually (gt_mem_nhds (by simpa only [hη] using hb))
  refine ⟨⟨η,r,rp,hη,hc,?_⟩,?_⟩
  · filter_upwards [hs.eventually hg,hr',hb'] with t ht hrt hbt
    have heq:systemAt f E P (η t)=Pi.single k t := by
      rw [show systemAt f E P (η t)=_ from ht.2.2,projected f E P k hk hx]
      funext i
      by_cases h:i=k
      · subst i;simp
      · simp [Pi.single_eq_of_ne h]
    refine ⟨⟨⟨?_,hbt.le⟩,?_⟩,?_⟩
    · intro i hi
      simpa only [systemAt,Pi.single_eq_of_ne hi] using congrFun heq i
    · simpa [systemAt,hk] using congrFun heq k
    · intro y hy hy'
      apply h.inj hrt (show y∈cube x r from fun i=>(hy' i).le)
      rw [heq,projected f E P k hk hy.1.1,hy.2]
  · intro p
    have hder := path_deriv f he P k γ x 0 h0c hg.self_of_nhds.2.1
      (hg.mono fun _ ht=>ht.2.2) p
    rw [h0] at hder
    exact deriv_shift hder _
end TarskiDC.Reg.Signed
end
end
-- Module SignedLevel
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
open scoped Topology
variable {M K:Type} [Field M] [Field K] {n:ℕ}
def RegularOn (f:M →+* K) (d:K→K) (s:Fin n→Bool) (x:Fin n→K):Prop :=
  ∃P:Fin n→Poly M n,(∀i,Clean s (P i))∧(∀i,ev f d (P i) x=0)∧
    (jac f d P x).det≠0
def Descends (f:M →+* K) (d:K→K) (s:Fin n→Bool):Prop :=
  ∀x,RegularOn f d s x→∃y,f∘y=x
variable (f:M →+* K) (d:K→K) (P:Fin n→Poly M n) (k:Fin n)
theorem replace_regular {s:Fin n→Bool} {x:Fin n→K} {g:Poly M n}
    (hP:∀i,Clean s (P i)) (hx:x∈curve f d P k)
    (hg:Clean s g) (he:ev f d g x=0) (hr:ev f d (D P k g) x≠0):
    RegularOn f d s x := by
  refine ⟨_,clean_update s hP k hg,?_,?_⟩
  · intro i
    by_cases h:i=k
    · subst i;simpa using he
    · rw [Function.update_of_ne h]
      exact hx i h
  · rwa [←ev_detPoly]
theorem slice_regular {s:Fin n→Bool} {x:Fin n→K} {t:M}
    (hP:∀i,Clean s (P i)) (hk:P k=X (.inl k))
    (hx:x∈curve f d P k) (ht:x k=f t) (hr:(jac f d P x).det≠0):
    RegularOn f d s x := by
  refine replace_regular f d P k hP hx (g := X (.inl k)-C t) (by simp [Clean]) ?_ ?_
  · simp [ev,graph,ht]
  · have hc:jac f d (Function.update P k (X (.inl k)-C t)) x=jac f d P x := by
      ext i j
      by_cases h:i=k
      · subst i;simp [jac,grad,hk]
      · simp [jac,Function.update_of_ne h]
    rwa [D,ev_detPoly,hc]
variable [L.Structure K] [LinearOrder K] [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K]
theorem max_coord (ha:Agrees K) (dc:DC K) {S:Set (Fin n→K)} (hS:CompactData S)
    (hne:S.Nonempty):∃x∈S,∀y∈S,y k≤x k := by
  obtain ⟨hd,hc,l,u,hb⟩ := hS
  exact Extreme.maximum ha dc hb hne hd hc
    (Set.TermDefinable.definable_tupleGraph _ _ (Defs.var k)) (continuous_apply k).continuousOn
theorem min_coord (ha:Agrees K) (dc:DC K) {S:Set (Fin n→K)} (hS:CompactData S)
    (hne:S.Nonempty):∃x∈S,∀y∈S,x k≤y k := by
  obtain ⟨hd,hc,l,u,hb⟩ := hS
  exact Extreme.minimum ha dc hb hne hd hc
    (Set.TermDefinable.definable_tupleGraph _ _ (Defs.var k)) (continuous_apply k).continuousOn
theorem system_grows (ha:Agrees K) (dc:DC K) (hE:ExpLaws (E:K→K))
    (hk:P k=X (.inl k)) {m:ℕ} (q:Fin m→Poly M n) (c:Fin m→Fin m→Poly M n)
    (he:∀i x,ev f E (D P k (q i)) x=∑j,ev f E (c i j) x*ev f E (q j) x)
    (a:Fin n→K) (hq:∀i,ev f E (q i) a=0) (hreg:(jac f E P a).det≠0):
    ∃y:Fin n→K,(∀i,ev f E (q i) y=0)∧a k<y k := by
  have hd := exp_cont hE
  obtain ⟨γ,h0,hc,hg,hpath⟩ := implicit_curve f ha dc hE n P k a hk hreg
  have hder := hpath.mono fun _ h=>h.2
  let u (i:Fin m) (t:K) := ev f E (q i) (γ t)
  let B (i j:Fin m) (t:K) := ev f E (c i j) (γ t)/(jac f E P (γ t)).det
  have hud:∀i,Unary (u i) := fun i=>ev_path_def f ha γ hg (q i)
  have hu0 (i):u i 0=0 := by rw [show u i 0=ev f E (q i) (γ 0) from rfl,h0,hq]
  have hB (i j):ContinuousAt (B i j) 0 :=
    ((ev_cont f E hd (c i j)).continuousAt.comp hc).div
      ((jac_cont f hd P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hu: ∀ᶠ t in 𝓝 (0:K),∀i,Deriv (u i) t (∑j,B i j t*u j t) := by
    filter_upwards [hder] with t ht
    intro i
    have h := ht (q i)
    rw [he,Finset.sum_div] at h
    have e:(∑j,B i j t*u j t)=
        ∑j,(ev f E (c i j) (γ t)*ev f E (q j) (γ t))/(jac f E P (γ t)).det := by
      apply Finset.sum_congr rfl
      intro j _
      unfold B u
      ring
    rw [e]
    exact h
  have hz := linear_zero ha dc (ScalarRules.ofDC ha dc) u B hud hu0 hB hu
  obtain ⟨r,rp,hr⟩ := symm_interval (hz.and hpath)
  have ht := hr r ⟨by linarith,le_rfl⟩
  exact ⟨γ r,ht.1,by rw [ht.2.1];exact lt_add_of_pos_right _ rp⟩
theorem level_regular (ha:Agrees K) (dc:DC K) (hE:ExpLaws (E:K→K))
    {s:Fin n→Bool} (hP:∀i,Clean s (P i)) (hk:P k=X (.inl k))
    (hr:∀y∈curve f E P k,(jac f E P y).det≠0)
    {x:Fin n→K} (hx:x∈curve f E P k) {b:M} (hb:size x=f b):
    RegularOn f E s x := by
  by_contra hn
  have htan:∀p,Clean s p→ev f E p x=0→ev f E (D P k p) x=0 := by
    intro p hp he
    by_contra hc
    exact hn (replace_regular f E P k hP hx hp he hc)
  obtain ⟨m,q,c,hq,he,hrep⟩ := masked_ideal s f E P k x hP htan
  let S:Set (Fin n→K) := {y | ∀i,ev f E (q i) y=0}
  have hlevel (y:Fin n→K) (hy:y∈S):size y=f b := by
    have hclean:Clean s (sizePoly-C b) := by
      rw [Clean,map_sub,show prune s sizePoly=sizePoly from clean_size (M:=M) s,prune_C]
    have hz:∀z:Fin n→K,ev f E (sizePoly-C b) z=size z-f b := by
      intro z
      rw [←ev_size f E]
      simp [ev]
    exact sub_eq_zero.mp ((hz y).symm.trans (hrep y hy _ hclean (by rw [hz,hb,sub_self])))
  have hd:CompactData S := by
    refine ⟨?_,?_,fun _=> -(f b+1),fun _=>f b+1,fun y hy=>size_box (hlevel y hy).le⟩
    · apply Defs.allIdx
      intro i
      exact defeq_term ha (ev_term f ha (q i) id) (Defs.const 0)
    · simp only [S,Set.ofPred_forall]
      exact isClosed_iInter fun i=>isClosed_eq (ev_cont f E (exp_cont hE) _) continuous_const
  obtain ⟨a,ha',hmax⟩ := max_coord k ha dc hd ⟨x,hq⟩
  have hcur:a∈curve f E P k := fun i hi=>hrep a ha' _ (hP i) (hx i hi)
  obtain ⟨z,hz,hgt⟩ := system_grows f P k ha dc hE hk q c he a ha' (hr a hcur)
  exact hgt.not_ge (hmax z hz)
end TarskiDC.Reg.Signed
end
end
-- Module BoxTransfer
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
open ArchimedeanClass
namespace TarskiDC
theorem real_agrees:Agrees ℝ :=
  ⟨rfl,rfl,fun _ _=>rfl,fun _=>rfl,fun _ _=>rfl,fun _ _=>Iff.rfl⟩
section
variable {K:Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (a:Agrees K) (he:ExpLaws (E:K→K)) {d:ℕ}
end
end TarskiDC
end
end
-- Module SignedPair
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
open scoped Topology
def slots {n:ℕ} (s:Fin n→Bool):ℕ :=
  (Finset.univ.filter fun i=>s i=true).card
variable {M K:Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
structure Pair (f:M →+* K):Prop where
  a:Agrees M
  b:Agrees K
  hm:Above dcTheory ℝ M
  hn:K≅[L] ℝ
  mono:StrictMono f
  exp:∀x,f (E x)=E (f x)
def Below (l:ℕ):Prop :=
  ∀{M K:Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f:M →+* K},Pair f→∀{n:ℕ} (s:Fin n→Bool),slots s<l→Descends f E s
def BoundedAt (l:ℕ):Prop :=
  ∀{M K:Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f:M →+* K},Pair f→∀{n:ℕ} (s:Fin n→Bool) (x:Fin n→K),
      slots s≤l→RegularOn f E s x→∀i,∃b:M,|x i| ≤f b
variable {f:M →+* K}
theorem Pair.model (h:Pair f):K⊨dcTheory :=
  (Theory.model_iff _).mpr fun φ hφ=>
    (h.hn.realize_sentence φ).mpr ((Theory.model_iff _).mp dc_model_real φ hφ)
theorem Pair.above (h:Pair f):Above dcTheory ℝ K := by
  obtain ⟨e⟩ := h.hm.2
  obtain ⟨g,_,hg,hE⟩ := to_ring real_agrees h.a e
  refine ⟨h.model,full_embedding h.b (f := f∘g) ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro z _ rfl;simp
  · rintro z _ rfl;simp
  · rintro x _ y _ z _ rfl;simp
  · rintro x _ z _ rfl;simp
  · rintro x _ y _ z _ rfl;simp
  · exact fun _ _ _ _=>(h.mono.comp hg).le_iff_le.symm
  · rintro x _ z _ rfl
    change f (g (E x))=_
    rw [hE,h.exp];rfl
theorem Pair.dm (h:Pair f):DC M := (dc_model h.hm.1).2
theorem Pair.dk (h:Pair f):DC K := (dc_model h.model).2
theorem Pair.laws (h:Pair f):ExpLaws (E:K→K) :=
  exp_laws h.b (dc_model h.model).1.1
theorem Pair.up (h:Pair f):Up K⊨dcTheory :=
  (Theory.model_iff _).mpr fun φ hφ=>
    (up_sent K φ).mpr ((Theory.model_iff _).mp h.model φ hφ)
variable [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]
theorem rep_exp (u:ℕ→K):E (rep u)=rep (fun i=>E (u i)) := by
  have h := Ultraproduct.funMap_cast (M := fun _:ℕ=>K) (u := U) fExp ![u]
  have hl:(fun j=>rep ((![u]:Fin 1→ℕ→K) j))=![rep u] := by
    funext j;fin_cases j;rfl
  have hr (i:ℕ):(fun j=>(![u]:Fin 1→ℕ→K) j i)=![u i] := by
    funext j;fin_cases j;rfl
  unfold E
  rw [←hl]
  exact h.trans (congrArg rep (funext fun i=>congrArg _ (hr i)))
theorem Pair.diag (h:Pair f) (a:Agrees (Up K)):Pair (diagonal h.b a) := by
  refine ⟨h.b,a,h.above,elementarilyEquivalent_iff.mpr
    (fun φ=>(up_sent K φ).trans (h.hn.realize_sentence φ)),?_,?_⟩
  · intro x y hxy
    have hle:∀x y:K,diagonal h.b a x≤diagonal h.b a y↔x≤y := by
      intro x y
      rw [←a.le,←h.b.le]
      exact (up_le (fun _=>x) (fun _=>y)).trans Filter.eventually_const
    exact lt_of_le_not_ge ((hle _ _).mpr hxy.le) fun hy=>hxy.not_ge ((hle _ _).mp hy)
  · intro x
    exact (rep_exp (fun _=>x)).symm
end TarskiDC.Reg.Signed
end
end
-- Module ZeroSlots
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiDC.Rank
theorem no_slots {n:ℕ} {s:Fin n→Bool} (h:slots s=0) (i:Fin n):
    s i≠true := by
  intro hi
  have hp:0<slots s := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  exact h.not_gt hp
theorem below_one:Below 1 := by
  intro M K _ _ _ _ _ _ _ _ f h n s hs x hx
  let:Algebra M K := f.toAlgebra
  have hem:∀z,algebraMap M K (E z)=E (algebraMap M K z) := h.exp
  obtain ⟨P,hc,hz,hr⟩ := hx
  obtain ⟨ι,_,b,hb,_,ht⟩ := regular_selection h.laws E hem s P x hc hz hr
  have:IsEmpty ι := ⟨fun j=>no_slots (Nat.lt_one_iff.mp hs) (b j) (hb j)⟩
  have htr:Algebra.trdeg M (generated M s E x)=0 := by
    simpa only [Fintype.card_eq_zero,Nat.cast_zero,nonpos_iff_eq_zero] using ht
  have ha := trdeg_eq_zero_iff.mp htr
  have exists_coordinate (i:Fin n):∃y:M,f y=x i := by
    let u:generated M s E x := ⟨x i,mem_generated M s E x i⟩
    have hu := (ha.isAlgebraic u).algHom (generated M s E x).val
    exact algebraic_range h.a h.dm h.b h.dk h.mono hu
  choose y hy using exists_coordinate
  exact ⟨y,funext hy⟩
end TarskiDC.Reg.Signed
end
end
-- Module AxWeight
section
namespace TarskiAx
noncomputable section
variable {C K Γ τ:Type} [Field K] [Field C] [CharZero C] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] [Fintype τ] {v:Valuation K Γ}
structure Scale (C:Type) [Field C] [Algebra C K] (v:Valuation K Γ):Prop where
  unit:∀a:C,a≠0→v (algebraMap C K a)=1
  residue:∀z:K,v z≤1→∃a:C,v (z-algebraMap C K a)<1
  small:∀γ δ:Γ,γ<1→0<δ→∃n:ℕ,γ^n<δ
omit [CharZero C] in
theorem scale_of_surj (hsurj:Function.Surjective v)
    (hunit:∀a:C,a≠0→v (algebraMap C K a)=1)
    (hres:∀z:K,v z≤1→∃a:C,v (z-algebraMap C K a)<1)
    (harch:∀z w:K,1<v z→∃n:ℕ,v w<v z^n):Scale C v := by
  refine ⟨hunit,hres,?_⟩
  intro γ δ hγ hδ
  by_cases h:γ=0
  · exact ⟨1,by simpa [h]⟩
  obtain ⟨z,hz⟩ := hsurj γ⁻¹
  obtain ⟨w,hw⟩ := hsurj δ⁻¹
  obtain ⟨n,hn⟩ := harch z w (by rw [hz];exact one_lt_inv₀ (pos_of_ne_zero h) |>.mpr hγ)
  rw [hw,hz,inv_pow] at hn
  exact ⟨n,(inv_lt_inv₀ hδ (pow_pos (pos_of_ne_zero h) _)).mp hn⟩
structure Weight (v:Valuation K Γ) where
  w:K→K
  mul:∀{a b},a≠0→b≠0→w (a*b)=w a+w b
  same:∀{a b},v a=v b→w a=w b
  unit:∀{a},w a≠0→v (w a)=1
variable (H:Scale C v)
include H
private theorem extendWeight (t:τ→K) (ht:∀j,t j≠0)
    (hind:∀m:τ→ℤ,(∏j,v (t j)^m j)=1→m=0)
    (b:τ→C):∃χ:Weight v,∀j,χ.w (t j)=algebraMap C K (b j) := by
  classical
  let a (x:K) := Additive.ofMul (if h:v x≠0 then Units.mk0 (v x) h else 1)
  have av (x:K) (hx:x≠0): ↑((a x).toMul)=v x := by
    simp [a,hx]
  have hl:LinearIndependent ℤ (a∘t) := by
    apply Fintype.linearIndependent_iff.mpr
    intro m hm i
    have h:(∏j,(a (t j)).toMul^m j)=1 := by
      apply Additive.ofMul.injective
      simpa only [ofMul_prod,ofMul_zpow,Function.comp_apply,
        ofMul_toMul,ofMul_one] using hm
    have h' := congrArg (Units.coeHom Γ) h
    simp only [map_prod,Units.coeHom_apply,Units.val_zpow_eq_zpow_val,av _ (ht _),
      Units.val_one] at h'
    exact congrFun (hind _ h') i
  let B := Module.Basis.span hl
  let:Module.Injective ℤ C := (Module.Baer.of_divisible C).injective
  obtain ⟨f,hf⟩ := Module.Injective.out
    (Submodule.subtype _) (Submodule.injective_subtype _) (B.constr ℤ b)
  refine ⟨⟨fun x=>algebraMap C K (f (a x)),?_,?_,?_⟩,?_⟩
  · intro x y hx hy
    have ha:a (x*y)=a x+a y := by
      apply Additive.toMul.injective
      apply Units.ext
      simp only [toMul_add,Units.val_mul,av _ hx,av _ hy,av _ (mul_ne_zero hx hy),
        map_mul]
    rw [ha,map_add,map_add]
  · intro x y h
    simp only [a,h]
  · intro x hx
    exact H.unit _ (fun h=>hx (by rw [h,map_zero]))
  · intro j
    have h := hf (B j)
    rw [Module.Basis.constr_basis] at h
    simp only [B,Submodule.subtype_apply,Module.Basis.coe_span_apply,Function.comp_apply] at h
    exact congrArg _ h
theorem coordinate_weight (t:τ→K) (ht:∀j,t j≠0)
    (hind:∀m:τ→ℤ,(∏j,v (t j)^m j)=1→m=0)
    (i:τ):∃χ:Weight v,χ.w (t i)=1∧∀j,j≠i→χ.w (t j)=0 := by
  classical
  obtain ⟨χ,h⟩ := extendWeight H t ht hind (fun j=>if j=i then 1 else 0)
  exact ⟨χ,by simp [h],fun j hj=>by simp [h,hj]⟩
theorem detecting_weight (z:K) (hz:z≠0) (hn:v z≠1):
    ∃χ:Weight v,χ.w z=1 := by
  have hi:∀m:Unit→ℤ,(∏j,v z^m j)=1→m=0 := by
    intro m hm
    funext j
    cases j
    simp only [Fintype.prod_unique] at hm
    exact (zpow_eq_one_iff_right₀ zero_le hn).mp hm
  obtain ⟨χ,h,_⟩ := coordinate_weight H (fun _:Unit=>z) (fun _=>hz) hi ()
  exact ⟨χ,h⟩
end
end TarskiAx
end
-- Module AxControl
section
namespace TarskiAx
noncomputable section
variable {C K Γ:Type} [Field C] [Field K] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
lemma vpos {x:K} (v:Valuation K Γ) (hx:x≠0):0<v x :=
  pos_of_ne_zero ((map_ne_zero v).mpr hx)
lemma vne {x:K} (v:Valuation K Γ) (hx:v x≠0):x≠0 :=
  (map_ne_zero v).mp hx
lemma Scale.nat [CharZero C] (H:Scale C v) (n:ℕ) (hn:n≠0):
    v (n:K)=1 := by
  simpa using H.unit (n:C) (Nat.cast_ne_zero.mpr hn)
lemma Scale.int_le (H:Scale C v) (n:ℤ):v (n:K)≤1 := by
  by_cases h:(n:C)=0
  · have ht:(n:K)=0 := by simpa using congrArg (algebraMap C K) h
    rw [ht,map_zero];exact zero_le
  simpa using (H.unit (n:C) h).le
lemma Weight.le (χ:Weight v) (x:K):v (χ.w x)≤1 := by
  rcases eq_or_ne (χ.w x) 0 with h|h
  · rw [h,map_zero];exact zero_le
  exact (χ.unit h).le
lemma Weight.one (χ:Weight v):χ.w 1=0 := by
  simpa using χ.mul one_ne_zero one_ne_zero
lemma Weight.of_unit (χ:Weight v) {x:K} (h:v x=1):χ.w x=0 :=
  (χ.same (h.trans v.map_one.symm)).trans χ.one
lemma Weight.pow (χ:Weight v) {x:K} (hx:x≠0) (n:ℕ):
    χ.w (x^n)=n*χ.w x := by
  induction n with
  | zero=>simp [χ.one]
  | succ n ih=>rw [pow_succ,χ.mul (pow_ne_zero n hx) hx,ih,Nat.cast_succ,add_mul,one_mul]
def Good (χ:Weight v) (d:Derivation C K K) (x:K):Prop :=
  x≠0→v (d x-χ.w x*x)<v x
def Approx (C:Type) [Field C] [Algebra C K] (χ:Weight v):Prop :=
  ∀S:Finset K,∃d:Derivation C K K,∀x∈S,Good χ d x
variable {χ:Weight v} {d:Derivation C K K} {x y:K}
lemma Good.zero:Good χ d 0 := fun h=>(h rfl).elim
lemma Good.one:Good χ d 1 := by
  intro _
  simp [χ.one]
lemma Good.constant (H:Scale C v) (a:C):Good χ d (algebraMap C K a) := by
  intro h
  have hv := H.unit a (fun ha=>h (by rw [ha,map_zero]))
  rw [d.map_algebraMap,χ.of_unit hv,zero_mul,sub_zero,map_zero,hv]
  exact zero_lt_one
lemma Good.bound (h:Good χ d x):v (d x)≤v x := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  have b:v (χ.w x*x)≤v x := by
    rw [map_mul];simpa using mul_le_mul_of_nonneg_right (χ.le x) (show 0≤v x from zero_le)
  rw [←sub_add_cancel (d x) (χ.w x*x)]
  exact v.map_add_le (h hx).le b
lemma Good.err_le (h:Good χ d x) (a:K):v (d x-χ.w a*x)≤v x := by
  apply v.map_sub_le h.bound
  rw [map_mul]
  simpa using mul_le_mul_of_nonneg_right (χ.le a) (show 0≤v x from zero_le)
lemma Good.err_lt (h:Good χ d x) (hy:y≠0) (hxy:v x≤v y):
    v (d x-χ.w y*x)<v y := by
  rcases hxy.eq_or_lt with hxy|hxy
  · rw [←χ.same hxy,←hxy]
    exact h (vne v (hxy.trans_ne (vpos v hy).ne'))
  exact (h.err_le y).trans_lt hxy
lemma Good.add (h:Good χ d x) (h':Good χ d y)
    (hn:v (x+y)=max (v x) (v y)):Good χ d (x+y) := by
  intro hne
  rw [map_add,mul_add,add_sub_add_comm]
  exact v.map_add_lt (h.err_lt hne (by rw [hn];exact le_max_left ..))
    (h'.err_lt hne (by rw [hn];exact le_max_right ..))
lemma Good.mul (h:Good χ d x) (h':Good χ d y):Good χ d (x*y) := by
  intro hne
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hne
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,χ.mul hx hy,map_mul]
  rw [show x*d y+y*d x-(χ.w x+χ.w y)*(x*y)=
    x*(d y-χ.w y*y)+y*(d x-χ.w x*x) by ring]
  apply v.map_add_lt
  · rw [map_mul];exact mul_lt_mul_of_pos_left (h' hy) (vpos v hx)
  · rw [map_mul,mul_comm (v x)];exact mul_lt_mul_of_pos_left (h hx) (vpos v hy)
lemma Good.pow (h:Good χ d x) (n:ℕ):Good χ d (x^n) := by
  induction n with
  | zero=>rw [pow_zero];exact .one
  | succ n ih=>rw [pow_succ];exact ih.mul h
lemma Good.cancel (hxy:Good χ d (x*y)) (h:Good χ d x) (hx:x≠0):
    Good χ d y := by
  intro hy
  have hs := hxy (mul_ne_zero hx hy)
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,χ.mul hx hy,map_mul] at hs
  apply lt_of_mul_lt_mul_left _ (a := v x) zero_le
  rw [←map_mul]
  rw [show x*(d y-χ.w y*y)=
    (x*d y+y*d x-(χ.w x+χ.w y)*(x*y))-y*(d x-χ.w x*x) by ring]
  apply v.map_sub_lt hs
  rw [map_mul,mul_comm (v x)];exact mul_lt_mul_of_pos_left (h hx) (vpos v hy)
lemma Good.inv (h:Good χ d x):Good χ d x⁻¹ := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [inv_zero];exact .zero
  exact Good.cancel (by rw [mul_inv_cancel₀ hx];exact .one) h hx
lemma Good.div (h:Good χ d x) (h':Good χ d y):Good χ d (x/y) := by
  rw [div_eq_mul_inv];exact h.mul h'.inv
end
end TarskiAx
end
-- Module AxRequest
section
namespace TarskiAx
open IntermediateField Polynomial
variable {C K Γ:Type} [Field C] [Field K] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
def Feasible (C:Type) [Field C] [Algebra C K] (χ:Weight v) (S:Set K):Prop :=
  ∀T:Finset K,(T:Set K)⊆S→∃d:Derivation C K K,∀z∈T,Good χ d z
def Request (χ:Weight v) (S:Set K) (P:Derivation C K K→Prop):Prop :=
  ∃T:Finset K,(T:Set K)⊆S∧∀d,(∀z∈T,Good χ d z)→P d
def Gets (C:Type) [Field C] [Algebra C K] (χ:Weight v) (S:Set K) (x:K):Prop :=
  Request χ S (fun d:Derivation C K K=>Good χ d x)
variable {χ:Weight v} {S U:Set K} {P Q:Derivation C K K→Prop} {x y:K}
lemma Request.pure (h:∀d,P d):Request χ S P :=
  ⟨∅,by simp,fun d _=>h d⟩
lemma Request.imp (h:Request χ S P) (h':∀d,P d→Q d):Request χ S Q := by
  obtain ⟨T,hT,hh⟩ := h
  exact ⟨T,hT,fun d hd=>h' d (hh d hd)⟩
lemma Request.and (h:Request χ S P) (h':Request χ S Q):
    Request χ S (fun d=>P d∧Q d) := by
  classical
  obtain ⟨T,hT,hh⟩ := h
  obtain ⟨U,hU,hh'⟩ := h'
  exact ⟨T∪U,by simpa using Set.union_subset hT hU,fun d hd=>
    ⟨hh d (fun _ hz=>hd _ (Finset.mem_union_left _ hz)),
      hh' d (fun _ hz=>hd _ (Finset.mem_union_right _ hz))⟩⟩
lemma Request.all {ι:Type*} (t:Finset ι) (P:ι→Derivation C K K→Prop)
    (h:∀i∈t,Request χ S (P i)):Request χ S (fun d=>∀i∈t,P i d) := by
  classical
  induction t using Finset.induction_on with
  | empty=>exact .pure (by simp)
  | @insert i s hi ih=>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)
lemma Gets.mem (hx:x∈S):Gets C χ S x :=
  ⟨{x},by simpa,fun _ hd=>hd _ (by simp)⟩
lemma Gets.mul (h:Gets C χ S x) (h':Gets C χ S y):Gets C χ S (x*y) :=
  (Request.and h h').imp fun _ hh=>hh.1.mul hh.2
lemma Gets.div (h:Gets C χ S x) (h':Gets C χ S y):Gets C χ S (x/y) :=
  (Request.and h h').imp fun _ hh=>hh.1.div hh.2
lemma Gets.pow (h:Gets C χ S x) (n:ℕ):Gets C χ S (x^n) :=
  Request.imp h fun _ hh=>hh.pow n
lemma Feasible.transfer (h:Feasible C χ S) (g:∀z∈U,Gets C χ S z):
    Feasible C χ U := by
  intro T hT
  obtain ⟨V,hV,hh⟩ := Request.all T (fun z (d:Derivation C K K)=>Good χ d z)
    (fun z hz=>g z (hT hz))
  obtain ⟨d,hd⟩ := h V hV
  exact ⟨d,hh d hd⟩
def SaturatedEuler (χ:Weight v) (A:IntermediateField C K):Prop :=
  Maximal (fun L:IntermediateField C K=>Feasible C χ (L:Set K)) A
theorem exists_saturated (H:Scale C v) (χ:Weight v):
    ∃A:IntermediateField C K,SaturatedEuler χ A := by
  let F := {L:IntermediateField C K | Feasible C χ (L:Set K)}
  have hb: ⊥ ∈F := by
    intro T hT
    refine ⟨0,?_⟩
    intro z hz
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp (hT hz)
    exact Good.constant H _
  suffices ∃A:IntermediateField C K,⊥ ≤A∧Maximal (· ∈F) A by
    exact this.imp fun _ h=>h.2
  apply zorn_le_nonempty₀ F _ ⊥ hb
  intro c hF hC B hB
  let f (L:c) := L.val
  have hdir:Directed (· ≤ ·) f := hC.directedOn.directed_val
  have:Nonempty c := ⟨⟨B,hB⟩⟩
  refine ⟨iSup f,?_,fun A hA=>le_iSup f (⟨A,hA⟩:c)⟩
  intro T hT
  rw [coe_iSup_of_directed hdir] at hT
  have hd:Directed (· ⊆ ·) (fun L=>(f L:Set K)) := hdir
  obtain ⟨L,hL⟩ := hd.exists_mem_subset_of_finset_subset_biUnion hT
  exact hF L.property T hL
variable {A:IntermediateField C K}
lemma SaturatedEuler.base (h:SaturatedEuler χ A):Feasible C χ (A:Set K) := h.1
lemma SaturatedEuler.by_adjoin (h:SaturatedEuler χ A) (hS:Feasible C χ S)
    (hg:∀z∈A⟮x⟯,Gets C χ S z):x∈A := by
  let L := (A⟮x⟯).restrictScalars C
  have hL:Feasible C χ (L:Set K) := hS.transfer hg
  have hAL:A≤L := fun z hz=>(A⟮x⟯).algebraMap_mem (⟨z,hz⟩:A)
  exact h.2 hL hAL (mem_adjoin_simple_self A x)
lemma SaturatedEuler.by_poly (h:SaturatedEuler χ A) (hS:Feasible C χ S)
    (hg:∀p:A[X],Gets C χ S (aeval x p)):x∈A := by
  apply h.by_adjoin hS
  intro z hz
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff A z).mp hz
  exact (hg p).div (hg q)
end TarskiAx
end
-- Module AxValuePoly
section
namespace TarskiAx
open IntermediateField Polynomial
variable {C K Γ:Type} [Field C] [Field K] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
  {χ:Weight v} {S:Set K} {A:IntermediateField C K} {x:K}
private lemma distinct_sum {ι:Type*} {f:ι→K} {s:Finset ι}
    (hs:s.Nonempty) (h:∀i∈s,f i≠0) (hd:Set.InjOn (fun i=>v (f i)) s):
    (∑i∈s,f i)≠0∧∀i∈s,v (f i)≤v (∑i∈s,f i) := by
  classical
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s (fun i=>v (f i)) hs
  have hv:v (∑i∈s,f i)=v (f j) := by
    apply v.map_sum_eq_of_lt hj
    intro i hi
    obtain ⟨hi,hij⟩ := Finset.mem_sdiff.mp hi
    exact (hm i hi).lt_of_ne fun h=>hij (Finset.mem_singleton.mpr (hd hi hj h))
  rw [hv]
  exact ⟨vne v (hv.trans_ne (vpos v (h j hj)).ne'),hm⟩
lemma Gets.sum {ι:Type*} {f:ι→K} {s:Finset ι}
    (g:∀i∈s,Gets C χ S (f i)) (h:∀i∈s,v (f i)≤v (∑i∈s,f i)):
    Gets C χ S (∑i∈s,f i) := by
  have hg := Request.all s (fun i (d:Derivation C K K)=>Good χ d (f i)) g
  refine hg.imp fun d hd hn=>?_
  rw [map_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact v.map_sum_lt' (vpos v hn) fun i hi=>(hd i hi).err_lt hn (h i hi)
private lemma diff_terms {i j:ℕ} (hij:i<j)
    (hn:∀m,0< m→m≤j→∀a:A,v x^m≠v (a:K)) (hx:x≠0)
    {a b:A} (hb:b≠0):
    v ((a:K)*x^i)≠v ((b:K)*x^j) := by
  intro h
  rw [map_mul,map_mul,map_pow,map_pow] at h
  apply hn (j-i) (Nat.sub_pos_of_lt hij) (Nat.sub_le ..) (a/b)
  rw [IntermediateField.coe_div,v.map_div]
  have hb':v (b:K)≠0 := (vpos v (by simpa using hb:(b:K)≠0)).ne'
  apply (eq_div_iff hb').mpr
  apply mul_right_cancel₀ (pow_ne_zero i (vpos v hx).ne')
  rw [h,mul_comm _ (v (b:K)),mul_assoc,←pow_add,Nat.sub_add_cancel hij.le]
lemma new_value_poly (hx:x≠0) {p:A[X]} (hp:p≠0)
    (hn:∀m,0< m→m≤p.natDegree→∀a:A,v x^m≠v (a:K)):
    aeval x p≠0∧((A:Set K)⊆S→Gets C χ S x→Gets C χ S (aeval x p)) := by
  let f (i:ℕ) := (p.coeff i:K)*x^i
  have hs:p.support.Nonempty := ⟨p.natDegree,natDegree_mem_support_of_nonzero hp⟩
  have hm (i) (hi:i∈p.support):f i≠0 :=
    mul_ne_zero (by simpa using mem_support_iff.mp hi:(p.coeff i:K)≠0)
      (pow_ne_zero i hx)
  have hd:Set.InjOn (fun i=>v (f i)) p.support := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact False.elim (diff_terms hl
        (fun m hm hm'=>hn m hm (hm'.trans (le_natDegree_of_mem_supp _ hj)))
        hx (mem_support_iff.mp hj) he)
    · exact hl
    exact False.elim (diff_terms hl
      (fun m hm hm'=>hn m hm (hm'.trans (le_natDegree_of_mem_supp _ hi)))
      hx (mem_support_iff.mp hi) he.symm)
  obtain ⟨hsum,hle⟩ := distinct_sum hs hm hd
  rw [aeval_def,eval₂_eq_sum,sum_def]
  refine ⟨hsum,fun hS hg=>Gets.sum (f := f) ?_ hle⟩
  exact fun i _=>(Gets.mem (hS (p.coeff i).property)).mul (hg.pow i)
lemma SaturatedEuler.torsion (h:SaturatedEuler χ A)
    {n:ℕ} (hn:0<n) (hx:x≠0)
    (ha:x^n∈A) (hg:Gets C χ (A:Set K) x)
    (hmin:∀m,0< m→m<n→∀a:A,v x^m≠v (a:K)):
    x∈A := by
  let a:A := ⟨x^n,ha⟩
  let q:A[X] := X^n-Polynomial.C a
  have hq:q.natDegree=n := natDegree_X_pow_sub_C ..
  have h1:q≠1 := by
    intro e
    rw [e,natDegree_one] at hq
    exact hn.ne hq
  have hr:aeval x q=0 := by
    rw [show q=_ from rfl,map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  apply h.by_poly h.base
  intro p
  rw [←aeval_modByMonic_eq_self_of_root hr]
  have hd := natDegree_modByMonic_lt p (monic_X_pow_sub_C a hn.ne') h1
  rcases eq_or_ne (p %ₘ q) 0 with e|e
  · rw [e,map_zero]
    exact Request.pure (fun _=>Good.zero)
  apply (new_value_poly hx e ?_).2 (Set.Subset.refl _) hg
  intro m hm hm'
  exact hmin _ hm (hm'.trans_lt (hd.trans_eq hq))
end TarskiAx
end
-- Module AxDerivation, adapted from OpenAI, openai/math@0a7d702, lean/OAI/NumberTheory/Transcendence/Shared/FieldDerivation.lean, Apache License 2.0
section
noncomputable section
namespace TarskiAxSupport.FieldDerivation
section
variable {F K E:Type*} [Field F] [Field K] [Field E]
def prolong [Algebra F K] [Algebra K E] (D:Derivation F K K):
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x,algebraMap K E (D x))
  map_one' := by ext<;>simp
  map_zero' := by ext<;>simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x*y))=
        algebraMap K E x*algebraMap K E (D y)+algebraMap K E (D x)*algebraMap K E y
      simp [Derivation.leibniz,smul_eq_mul,mul_comm]
def extract [Algebra F E] (f:E →+* TrivSqZeroExt E E) (fst:∀x,(f x).fst=x)
    (zero:∀a:F,(f (algebraMap F E a)).snd=0):Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def,TrivSqZeroExt.snd_mul,fst,zero]
  map_one_eq_zero' := by change (f 1).snd=0;simp
  leibniz' x y := by
    change (f (x*y)).snd=x•(f y).snd+y•(f x).snd
    simp [TrivSqZeroExt.snd_mul,fst,smul_eq_mul,mul_comm]
end
private theorem smooth (K E:Type*) [Field K] [Field E] [Algebra K E] [CharZero E]:
    Algebra.FormallySmooth K E := by
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1
private theorem section_of_smooth {A E:Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q:A →+* TrivSqZeroExt E E)
    (hq:∀a,(q a).fst=algebraMap A E a):
    ∃f:E →+* TrivSqZeroExt E E,(∀a,(f a).fst=a)∧
      ∀a:A,f (algebraMap A E a)=q a := by
  let:Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π:TrivSqZeroExt E E →ₐ[A] E :=
    {(TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq}
  have ep:Function.Surjective π := fun x=>⟨(x,0),rfl⟩
  have hn:IsNilpotent (RingHom.ker π) := ⟨2,TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom,Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn,f.commutes⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E:Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι:Type*} {x:ι→E} (hx:AlgebraicIndependent K x) (v:ι→E)
    (d:K →+* TrivSqZeroExt E E) (hd:∀a,(d a).fst=algebraMap K E a):
    ∃f:E →+* TrivSqZeroExt E E,(∀a,(f a).fst=a)∧
      (∀a:K,f (algebraMap K E a)=d a)∧∀i,(f (x i)).snd=v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have:Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have:Algebra.FormallySmooth L E := smooth L E
  have:Algebra.FormallySmooth A E := .comp A L E
  let y:ι→TrivSqZeroExt E E := fun i=>(x i,v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r:K):φ (MvPolynomial.C r)=d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i:ι):φ (MvPolynomial.X i)=y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh:π.comp φ=(MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC,π] using hd a
    · intro i
      simp [hX,π,y]
      rfl
  let q:A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p:MvPolynomial ι K):q (hx.aevalEquiv p)=φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p))=_
    rw [AlgEquiv.symm_apply_apply]
  have hq (a:A):(q a).fst=algebraMap A E a := by
    obtain ⟨p,rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval,hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f,hf,hf'⟩ := section_of_smooth q hq
  have hp (p:MvPolynomial ι K):f (MvPolynomial.aeval x p)=φ p := by
    rw [←hx.algebraMap_aevalEquiv,hf',eval]
  refine ⟨f,hf,?_,?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX,y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))
section
variable {F K E:Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι:Type*} {x:ι→E} (h:AlgebraicIndependent K x) (D:Derivation F K K) (v:ι→E):
    ∃D':Derivation F E E,(∀a,D' (algebraMap K E a)=algebraMap K E (D a))∧
      ∀i,D' (x i)=v i := by
  obtain ⟨f,hf,hc,hi⟩ := lift_independent h v (prolong D) (fun _=>rfl)
  have extend (x:K):(f (algebraMap K E x)).snd=algebraMap K E (D x) := by rw [hc];rfl
  have hz (a:F):(f (algebraMap F E a)).snd=0 := by
    rw [IsScalarTower.algebraMap_apply F K E,extend,D.map_algebraMap,map_zero]
  exact ⟨extract f hf hz,extend,hi⟩
theorem derivation_of_independent {ι:Type*} {x:ι→E}
    (hx:AlgebraicIndependent K x) (v:ι→E):
    ∃D:Derivation K E E,∀i,D (x i)=v i := by
  obtain ⟨D,_,h⟩ := extend_derivation hx (0:Derivation K K K) v
  exact ⟨D,h⟩
variable {y:E}
theorem deriv_zero_of_isAlgebraic (D:Derivation K E E) (h:IsAlgebraic K y):
    D y=0 := by
  have:CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval,map_zero,smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))
theorem isAlgebraic_iff_deriv_zero:IsAlgebraic K y↔∀D:Derivation K E E,D y=0 := by
  refine ⟨fun h D=>deriv_zero_of_isAlgebraic D h,fun h=>?_⟩
  by_contra hy
  have hyt:AlgebraicIndependent K (fun _:Unit=>y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D,hD⟩ := derivation_of_independent hyt (fun _=>1)
  exact zero_ne_one ((h D).symm.trans (hD ()))
open IntermediateField
variable {s:Set E} {D D':Derivation K E E}
omit [CharZero E] in
private theorem deriv_zero_adjoin (h:∀x∈s,D x=0) (hy:y∈adjoin K s):
    D y=0 := by
  induction hy using adjoin_induction with
  | mem x hx=>exact h x hx
  | algebraMap x=>exact D.map_algebraMap x
  | add x y _ _ hx hy=>rw [map_add,hx,hy,add_zero]
  | mul x y _ _ hx hy=>rw [D.leibniz,hx,hy,smul_zero,smul_zero,add_zero]
  | inv x _ hx=>rw [D.leibniz_inv,hx,smul_zero]
theorem deriv_zero_of_isAlgebraic_adjoin
    (hy:IsAlgebraic (adjoin K s) y) (h:∀x∈s,D x=0):D y=0 := by
  let d:Derivation (adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val*x)=a.val*D x
      rw [D.leibniz,deriv_zero_adjoin h a.property,smul_zero,add_zero,smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz}
  exact deriv_zero_of_isAlgebraic d hy
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι:Type*} {x:ι→E}:
    AlgebraicIndependent K x↔
      ∀v:ι→E,∃D:Derivation K E E,∀i,D (x i)=v i := by
  refine ⟨derivation_of_independent,fun h=>?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D,hD⟩ := h fun j=>if j∈t then 0 else 1
  have hne:D (x i)≠0 := by rw [hD,if_neg hi];exact one_ne_zero
  let s := x '' t
  have his:IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j,hj,rfl⟩
  rw [hD,if_pos hj]
end
end TarskiAxSupport.FieldDerivation
end
-- Module AxAdjoin
section
namespace TarskiAx
open IntermediateField Polynomial
variable {C K Γ:Type} [Field C] [Field K] [Algebra C K] [CharZero K]
  [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
  {χ:Weight v} {A:IntermediateField C K} {x:K}
theorem prescribe (hx:Transcendental A x) (d:Derivation C K K) (b:K):
    ∃e:Derivation C K K,(∀a∈A,e a=d a)∧e x=b := by
  have ha:AlgebraicIndependent A (fun _:Unit=>x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨δ,hδ⟩ := TarskiAxSupport.FieldDerivation.derivation_of_independent ha
    (fun _=>b-d x)
  refine ⟨d+δ.restrictScalars C,?_,?_⟩
  · intro a ha
    have h:δ a=0 := δ.map_algebraMap (⟨a,ha⟩:A)
    rw [Derivation.add_apply,Derivation.restrictScalars_apply,h,add_zero]
  · have h:δ x=b-d x := hδ ()
    rw [Derivation.add_apply,Derivation.restrictScalars_apply,h,add_sub_cancel]
def Factors (A:IntermediateField C K) (x:K):Set K :=
  {z | z∈A∨x-z∈A}
theorem Feasible.factors (h:Feasible C χ (A:Set K)) (hx:Transcendental A x):
    Feasible C χ (Factors A x) := by
  classical
  intro T hT
  let B := T.filter (fun z=>z∉A)
  have hb (z) (hz:z∈B):x-z∈A :=
    (hT (Finset.mem_filter.mp hz).1).resolve_left (Finset.mem_filter.mp hz).2
  rcases B.eq_empty_or_nonempty with he|he
  · apply h T
    intro z hz
    by_contra hn
    have:z∈B := Finset.mem_filter.mpr ⟨hz,hn⟩
    simp [he] at this
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image B v he
  have hza := hb z hz
  let S := T.filter (· ∈A)∪B.image (fun y=>y-z)
  have hs (y) (hy:y∈B):y-z∈A := by
    simpa only [sub_sub_sub_cancel_left] using A.sub_mem hza (hb y hy)
  have ha:(S:Set K)⊆(A:Set K) := by
    intro y hy
    rcases Finset.mem_union.mp hy with h|h
    · exact (Finset.mem_filter.mp h).2
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact hs u hu
  obtain ⟨d,hd⟩ := h S ha
  obtain ⟨e,he,hex⟩ := prescribe hx d (χ.w z*z+d (x-z))
  have hg (y) (hy:y∈S):Good χ e y := by
    intro hn
    rw [he _ (ha hy)]
    exact hd y hy hn
  have hz':Good χ e z := by
    intro hn
    have hez:e z=χ.w z*z := by
      calc
        _=e x-e (x-z) := by rw [map_sub,sub_sub_cancel]
        _=_ := by rw [he _ hza,hex,add_sub_cancel_right]
    rw [hez,sub_self,map_zero];exact vpos v hn
  refine ⟨e,fun y hy=>?_⟩
  by_cases hy':y∈A
  · exact hg _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,hy'⟩))
  have hym:y∈B := Finset.mem_filter.mpr ⟨hy,hy'⟩
  have hd' := hg (y-z) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hym))
  have hval:v (y-z+z)=max (v (y-z)) (v z) := by
    apply le_antisymm (v.map_add ..)
    rw [sub_add_cancel]
    exact max_le (v.map_sub_le le_rfl (hmin y hym)) (hmin y hym)
  simpa using hd'.add hz' hval
theorem SaturatedEuler.new_value (h:SaturatedEuler χ A)
    (hx:x≠0) (hn:∀m:ℕ,0< m→∀a:A,v x^m≠v (a:K)):
    x∈A := by
  have ht:Transcendental A x := by
    apply transcendental_iff.mpr
    intro p hp
    by_contra hne
    exact (new_value_poly (χ := χ) (S := Factors A x) hx hne (fun m hm _=>hn m hm)).1 hp
  apply h.by_poly (h.base.factors ht)
  intro p
  rcases eq_or_ne p 0 with rfl|hp
  · rw [map_zero];exact Request.pure (fun _=>Good.zero)
  exact (new_value_poly hx hp (fun m hm _=>hn m hm)).2
    (fun _ ha=>Or.inl ha) (Gets.mem (Or.inr (by rw [sub_self];exact A.zero_mem)))
theorem SaturatedEuler.of_closed (h:SaturatedEuler χ A)
    [IsAlgClosed A] (hx:Transcendental A x):x∈A := by
  apply h.by_poly (h.base.factors hx)
  have hprod (s:Multiset A):
      Gets C χ (Factors A x) (aeval x (s.map (fun a=>X-Polynomial.C a)).prod) := by
    induction s using Multiset.induction_on with
    | empty=>
      simp only [Multiset.map_zero,Multiset.prod_zero,map_one]
      exact Request.pure (fun _=>Good.one)
    | @cons a s ih=>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_sub,aeval_X,aeval_C]
      exact Gets.mul (Gets.mem (Or.inr (by rw [sub_sub_cancel];exact a.property))) ih
  intro p
  rw [(IsAlgClosed.splits p).eq_prod_roots,map_mul,aeval_C]
  exact Gets.mul (Gets.mem (Or.inl p.leadingCoeff.property)) (hprod p.roots)
end TarskiAx
end
-- Module AxFull
section
namespace TarskiAx
open IntermediateField
variable {C K Γ:Type} [Field C] [Field K] [Algebra C K] [CharZero C] [CharZero K]
  [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
  {χ:Weight v} {A:IntermediateField C K} {x:K}
omit [CharZero K] in
lemma good_root (H:Scale C v) {d:Derivation C K K}
    {n:ℕ} (hn:0<n) (h:Good χ d (x^n)):Good χ d x := by
  cases n with
  | zero=>exact False.elim (lt_irrefl _ hn)
  | succ n=>
    intro hx
    have he := h (pow_ne_zero (n+1) hx)
    have heq:d (x^(n+1))-χ.w (x^(n+1))*x^(n+1)=
        (↑(n+1):K)*x^n*(d x-χ.w x*x) := by
      rw [χ.pow hx,d.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,
        nsmul_eq_mul,pow_succ]
      ring
    rw [heq,map_mul,map_mul,H.nat _ hn.ne',one_mul,pow_succ,map_mul] at he
    exact lt_of_mul_lt_mul_left he zero_le
def Full (v:Valuation K Γ) (A:IntermediateField C K):Prop :=
  ∀x:K,∃a:A,v x=v (a:K)
theorem SaturatedEuler.full [IsAlgClosed K] (H:Scale C v) (h:SaturatedEuler χ A):
    Full v A := by
  classical
  intro x
  by_cases hx:x=0
  · exact ⟨0,by simp [hx]⟩
  let P (n:ℕ) := 0<n∧∃a:A,v x^n=v (a:K)
  by_cases he:∃n,P n
  · let n := Nat.find he
    obtain ⟨hn,a,ha⟩:P n := Nat.find_spec he
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a:K) hn
    have hv:v z=v x := by
      apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
      rw [←map_pow,hz,ha]
    have hz' := vne v (hv.trans_ne (vpos v hx).ne')
    have hza:z^n∈A := hz.symm▸a.property
    have hg:Gets C χ (A:Set K) z := by
      exact Request.imp (Gets.mem (χ := χ) (C := C) hza) fun _=>good_root H hn
    have hi:z∈A := by
      apply h.torsion hn hz' hza hg
      intro m hm hmn b heq
      exact Nat.find_min he hmn ⟨hm,b,by rw [←hv];exact heq⟩
    exact ⟨⟨z,hi⟩,hv.symm⟩
  have hi:x∈A := h.new_value hx (fun n hn a ha=>he ⟨n,hn,a,ha⟩)
  exact ⟨⟨x,hi⟩,rfl⟩
omit [CharZero C] [CharZero K] in
theorem Full.improve (H:Scale C v) (h:Full v A) (hx:x∉A) (a:A):
    ∃b:A,v (x-b)<v (x-a) := by
  have hx':x-a≠0 := sub_ne_zero.mpr (fun e=>hx (e.symm▸a.property))
  obtain ⟨z,hz⟩ := h (x-a)
  have hp := vpos v hx'
  have hv:v ((x-a)/z)=1 := by rw [v.map_div,←hz,div_self hp.ne']
  obtain ⟨c,hc⟩ := H.residue _ hv.le
  let b := a+z*algebraMap C A c
  have hz' := vne v (hz.symm.trans_ne hp.ne')
  refine ⟨b,?_⟩
  have hq:x-(b:K)=((x-a)/z-algebraMap C K c)*z := by
    simp only [b,IntermediateField.coe_add,IntermediateField.coe_mul,
      show (↑(algebraMap C A c):K)=algebraMap C K c from rfl,sub_mul,div_mul_cancel₀ _ hz']
    ring
  rw [hq,map_mul,hz]
  exact mul_lt_of_lt_one_left (vpos v hz') hc
end TarskiAx
end
-- Module AxGauss
section
namespace TarskiAx
open Polynomial
variable {K Γ:Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v:Valuation K Γ} {x b:K} {p:K[X]}
def Dominates (v:Valuation K Γ) (x:K) (p:K[X]):Prop :=
  ∀i:ℕ,v (p.coeff i*x^i)≤v (p.eval x)
lemma Dominates.const (c:K):Dominates v x (C c) := by
  intro i
  cases i with
  | zero=>simp
  | succ i=>simp only [coeff_C,Nat.succ_ne_zero,if_false,zero_mul,map_zero];exact zero_le
lemma Dominates.step (h:Dominates v x p) (hb:v x<v b):
    Dominates v x (p*(X-C b)) := by
  have aux (i:ℕ) (y:K) (hy:v y≤v b):
      v (p.coeff i*x^i*y)≤v (p.eval x)*v b := by
    rw [map_mul]
    exact mul_le_mul (h i) hy zero_le zero_le
  intro i
  rw [eval_mul,eval_sub,eval_X,eval_C,v.map_mul (p.eval x),v.map_sub_eq_of_lt_right hb,
    mul_sub,coeff_sub,coeff_mul_C,sub_mul,mul_right_comm (p.coeff i) b]
  apply v.map_sub_le _ (aux i b le_rfl)
  cases i with
  | zero=>rw [coeff_mul_X_zero,zero_mul,map_zero];exact zero_le
  | succ i=>
    rw [coeff_mul_X,pow_succ,←mul_assoc]
    exact aux i x hb.le
theorem dominates_of_roots [IsAlgClosed K]
    (h:∀b:K,p.eval b=0→v x<v b):Dominates v x p := by
  have aux (s:Multiset K) (hs:∀b∈s,v x<v b) (c:K):
      Dominates v x (C c*(s.map (X-C ·)).prod) := by
    induction s using Multiset.induction_on with
    | empty=>
      rw [Multiset.map_zero,Multiset.prod_zero,mul_one]
      exact Dominates.const _
    | @cons b s ih=>
      rw [Multiset.map_cons,Multiset.prod_cons,mul_comm (X-C b),←mul_assoc]
      exact (ih (fun a ha=>hs _ (Multiset.mem_cons_of_mem ha))).step
        (hs b (Multiset.mem_cons_self ..))
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact aux p.roots (fun b hb=>h b (isRoot_of_mem_roots hb)) _
variable {B:Type} [Field B] [CharZero B] [Algebra B K]
lemma all_terms (H:Scale B v) (hp:p.eval x=0)
    (hd:Dominates v x p.derivative):
    ∀i:ℕ,v (p.coeff i*x^i)≤v (p.derivative.eval x)*v x := by
  have h (i:ℕ):v (p.coeff (i+1)*x^(i+1))≤v (p.derivative.eval x)*v x := by
    have hi := hd i
    rw [coeff_derivative,mul_right_comm,map_mul,←Nat.cast_succ,
      H.nat _ (Nat.succ_ne_zero _),mul_one] at hi
    rw [pow_succ,←mul_assoc,map_mul]
    exact mul_le_mul_of_nonneg_right hi zero_le
  intro i
  cases i with
  | succ n=>exact h n
  | zero=>
    rw [eval_eq_sum_range,Finset.sum_range_succ'] at hp
    rw [eq_neg_of_add_eq_zero_right hp,v.map_neg]
    exact v.map_sum_le (fun i _=>h i)
end TarskiAx
end
-- Module AxImplicit
section
namespace TarskiAx
open Polynomial
variable {C K Γ:Type} [Field C] [Field K] [Algebra C K] [CharZero C]
  [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
  {χ:Weight v} {A:IntermediateField C K} {x a:K} {p:K[X]}
lemma deriv_bound (H:Scale C v) (hp:p.eval x=0)
    (hd:Dominates v x p.derivative) (hne:p.derivative.eval x≠0)
    (d:Derivation C K K) (hg:∀i,Good χ d (p.coeff i)):v (d x)≤v x := by
  have h := d.apply_eval_eq x p
  rw [hp,map_zero,smul_eq_mul] at h
  have hm := eq_neg_of_add_eq_zero_right h.symm
  apply (mul_le_mul_iff_right₀ (vpos v hne)).mp
  rw [←map_mul,hm,v.map_neg]
  change v (∑i∈(d.mapCoeffs p).coeff.support,x^i•(d.mapCoeffs p).coeff i)≤_
  apply v.map_sum_le
  intro i _
  rw [d.mapCoeffs_apply,smul_eq_mul,mul_comm,map_mul]
  have he := all_terms H hp hd i
  rw [map_mul] at he
  exact le_trans (mul_le_mul_of_nonneg_right (hg i).bound zero_le) he
lemma request_bound [IsAlgClosed K] (H:Scale C v) (hc:∀i,p.coeff i∈A)
    (hp:p.eval x=0) (hne:p.derivative.eval x≠0)
    (h:∀b:K,p.derivative.eval b=0→v x<v b):
    Request χ (A:Set K) (fun d:Derivation C K K=>v (d x)≤v x) := by
  have hr := Request.all p.support (fun i (d:Derivation C K K)=>Good χ d (p.coeff i))
    (fun i _=>Gets.mem (S := (A:Set K)) (hc i))
  refine hr.imp fun d hd=>deriv_bound (χ := χ) H hp (dominates_of_roots h) hne d ?_
  intro i
  rcases eq_or_ne (p.coeff i) 0 with he|he
  · rw [he];exact Good.zero
  exact hd i (mem_support_iff.mpr he)
omit [CharZero C] in
theorem gets_of_approximation (ha:a∈A) (hx:v (x-a)<v x)
    (h:Request χ (A:Set K) (fun d:Derivation C K K=>v (d (x-a))≤v (x-a))):
    Gets C χ (A:Set K) x := by
  have he:v a=v x := v.map_eq_of_sub_lt (by rw [v.map_sub_swap];exact hx)
  have hg:Gets C χ (A:Set K) a := .mem ha
  refine (Request.and h hg).imp fun d hd hn=>?_
  have h₁:v (d (x-a)-χ.w x*(x-a))<v x := by
    refine v.map_sub_lt (hd.1.trans_lt hx) ?_
    rw [map_mul]
    exact lt_of_le_of_lt
      (by simpa using mul_le_mul_of_nonneg_right (χ.le x) (show 0≤v (x-a) from zero_le)) hx
  have h₂ := hd.2.err_lt hn he.le
  convert v.map_add_lt h₁ h₂ using 2
  rw [map_sub]
  ring
end TarskiAx
end
-- Module AxCenters
section
namespace TarskiAx
open Polynomial
variable {C K Γ:Type} [Field C] [Field K] [Algebra C K] [CharZero C]
  [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
  {χ:Weight v} {A:IntermediateField C K} {x:K}
omit [CharZero C] in
lemma choose_center (H:Scale C v) (hf:Full v A) (hx:x∉A)
    (p:A[X]) (hp:p≠0) (hbase:∀z:K,aeval z p=0→z∈A):
    ∃a:A,v (x-a)<v x∧∀z:K,aeval z p=0→v (x-a)<v (z-a) := by
  classical
  let q := p.map (algebraMap A K)
  let s := insert 0 q.roots.toFinset
  have h0:(0:K)∈s := Finset.mem_insert_self ..
  have hm (z:K):aeval z p=0↔z∈q.roots.toFinset := by
    have hq:q≠0 := (Polynomial.map_ne_zero_iff (algebraMap A K).injective).mpr hp
    rw [Multiset.mem_toFinset,mem_roots hq,IsRoot,←eval_map_algebraMap]
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image s (fun z=>v (x-z)) ⟨0,h0⟩
  have hba:b∈A := by
    rcases Finset.mem_insert.mp hb with e|e
    · rw [e];exact A.zero_mem
    exact hbase _ ((hm _).mpr e)
  obtain ⟨a,ha⟩ := hf.improve H hx (⟨b,hba⟩:A)
  have h (z) (hz:z∈s):v (x-a)<v (x-z) := ha.trans_le (hmin z hz)
  refine ⟨a,by simpa using h 0 h0,?_⟩
  intro z hz
  have he := h z (Finset.mem_insert_of_mem ((hm z).mp hz))
  have hq := v.map_sub_eq_of_lt_right he
  rw [sub_sub_sub_cancel_left] at hq
  exact he.trans_eq hq.symm
theorem gets_of_critical_points [IsAlgClosed K] (H:Scale C v) (hf:Full v A)
    (hx:x∉A)
    (p:A[X]) (hp:aeval x p=0) (hne:aeval x p.derivative≠0)
    (hbase:∀z:K,aeval z p.derivative=0→z∈A):
    Gets C χ (A:Set K) x := by
  have he:p.derivative≠0 := fun h=>hne (by rw [h,map_zero])
  obtain ⟨a,ha,hh⟩ := choose_center H hf hx p.derivative he hbase
  let q := (taylor a p).map (algebraMap A K)
  have hc (i:ℕ):q.coeff i∈A := by
    rw [show q=_ from rfl,coeff_map]
    exact ((taylor a p).coeff i).property
  have hq:q.eval (x-a)=0 := by
    dsimp only [q]
    rw [eval_map_algebraMap,taylor_apply,aeval_comp,map_add,aeval_X,aeval_C]
    change aeval (x-(a:K)+a) p=0
    rw [sub_add_cancel,hp]
  have hd (b:K):q.derivative.eval b=aeval (b+(a:K)) p.derivative := by
    dsimp only [q]
    rw [derivative_map,eval_map_algebraMap,taylor_apply,derivative_comp,
      map_add,derivative_X,derivative_C,add_zero,one_mul,aeval_comp,map_add,
      aeval_X,aeval_C]
    rfl
  apply gets_of_approximation a.property ha
  apply request_bound H hc hq
  · rw [hd,sub_add_cancel];exact hne
  · intro b hb
    rw [hd] at hb
    have h := hh _ hb
    rw [add_sub_cancel_right] at h
    exact h
end TarskiAx
end
-- Module AxAlgebraic
section
namespace TarskiAx
open IntermediateField Polynomial
variable {C K Γ:Type} [Field C] [Field K] [Algebra C K] [CharZero C] [CharZero K]
  [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
  {χ:Weight v} {A:IntermediateField C K} {x:K}
omit [CharZero C] [CharZero K] in
lemma simple_degree_bound (hx:IsIntegral A x) {z:K} (hz:z∈A⟮x⟯):
    IsIntegral A z∧(minpoly A z).natDegree≤(minpoly A x).natDegree := by
  have hle:A⟮x⟯ ≤algebraicClosure A K :=
    adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff'.mpr hx)
  have hi:IsIntegral A z := mem_algebraicClosure_iff'.mp (hle hz)
  have:FiniteDimensional A A⟮x⟯ := adjoin.finiteDimensional hx
  refine ⟨hi,?_⟩
  rw [←adjoin.finrank hi,←adjoin.finrank hx]
  exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)
theorem SaturatedEuler.contains_algebraic [IsAlgClosed K] (H:Scale C v)
    (h:SaturatedEuler χ A) (n:ℕ) (x:K) (hx:IsIntegral A x)
    (hxdeg:(minpoly A x).natDegree≤n):x∈A := by
  induction n generalizing x with
  | zero=>exact False.elim ((minpoly.natDegree_pos hx).not_ge hxdeg)
  | succ n ih=>
    apply h.by_adjoin h.base
    intro z hz
    by_cases ha:z∈A
    · exact Gets.mem ha
    obtain ⟨hi,hd⟩ := simple_degree_bound hx hz
    have hsep := (minpoly.irreducible hi).separable
    have hn := hsep.aeval_derivative_ne_zero (minpoly.aeval A z)
    apply gets_of_critical_points H (h.full H) ha _ (minpoly.aeval A z) hn
    intro b hb
    have he:(minpoly A z).derivative≠0 := fun h=>hn (by rw [h,map_zero])
    have hb' := minpoly.dvd A b hb
    have hbi := minpoly.ne_zero_iff.mp (ne_zero_of_dvd_ne_zero he hb')
    apply ih b hbi
    have hlt := natDegree_derivative_lt (minpoly.natDegree_pos hi).ne'
    exact Nat.le_of_lt_succ ((natDegree_le_of_dvd hb' he).trans_lt
      (hlt.trans_le (hd.trans hxdeg)))
theorem SaturatedEuler.eq_top [IsAlgClosed K] (H:Scale C v) (h:SaturatedEuler χ A):
    A= ⊤ := by
  have halg (x:K) (hx:IsIntegral A x):x∈A :=
    h.contains_algebraic H _ x hx le_rfl
  have ha:algebraicClosure A K= ⊥ := by
    apply bot_unique
    intro x hx
    exact mem_bot.mpr ⟨⟨x,halg x (mem_algebraicClosure_iff'.mp hx)⟩,rfl⟩
  have:IsAlgClosed A := (IsAlgClosed.algebraicClosure_eq_bot_iff A K).mp ha
  apply top_unique
  intro x _
  rcases em (IsAlgebraic A x) with hi|hi
  · exact halg x hi.isIntegral
  exact h.of_closed hi
theorem approximate_euler [IsAlgClosed K] (H:Scale C v) (χ:Weight v):Approx C χ := by
  obtain ⟨A,hA⟩ := exists_saturated H χ
  have hf := hA.base
  rw [hA.eq_top H] at hf
  exact fun S=>hf S (by simp)
end TarskiAx
end
-- Module AxDisc, adapted from OpenAI, openai/math@0a7d702, lean/OAI/NumberTheory/Transcendence/Schanuel/Counterexample.lean, lines 9–26, Apache License 2.0
section
noncomputable section
namespace TarskiAxSupport.Schanuel
variable {ι K:Type} [Field K] [CharZero K]
def disc (y z:ι→K):Derivation ℚ K K →ₗ[K] (ι→K) where
  toFun D i := D (z i)-D (y i)/y i
  map_add' D E := by
    funext i
    rw [Pi.add_apply,Derivation.add_apply,Derivation.add_apply,add_div,add_sub_add_comm]
  map_smul' c D := by
    funext i
    rw [Pi.smul_apply,RingHom.id_apply,smul_sub,
      Derivation.smul_apply,Derivation.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      mul_div_assoc]
lemma disc_apply (y z:ι→K) (D:Derivation ℚ K K) (i:ι):
    disc y z D i=D (z i)-D (y i)/y i := rfl
end TarskiAxSupport.Schanuel
end
end
-- Module AxDescent
section
section
open TarskiAxSupport.Schanuel
namespace TarskiAx
variable {ι J K:Type} [Field K] [CharZero K]
def Annihilates [Fintype ι] (L:IntermediateField ℚ K) (x y c:ι→K):Prop :=
  ∀E:Derivation ℚ K K,(∀a∈L,E a=0)→c ⬝ᵥ disc y x E=0
private theorem diff_dot [Fintype ι] (D:Derivation ℚ K K) (c x:ι→K):
    D (c ⬝ᵥ x)=c ⬝ᵥ (D∘x)+(D∘c) ⬝ᵥ x := by
  simp only [dotProduct,map_sum,D.leibniz,smul_eq_mul,Function.comp_apply,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>by rw [mul_comm (x i)]
private theorem closed (y x:ι→K) (D E:Derivation ℚ K K):
    D∘disc y x E=disc y x ⁅D,E⁆ +E∘disc y x D := by
  funext i
  simp only [Function.comp_apply,Pi.add_apply,disc_apply,map_sub,div_eq_mul_inv,
    Derivation.leibniz,Derivation.leibniz_inv,Derivation.commutator_apply,smul_eq_mul]
  ring
variable [Fintype ι] {L:IntermediateField ℚ K} {x y c:ι→K}
theorem Annihilates.smul (h:Annihilates L x y c) (a:K):
    Annihilates L x y (a•c) := by
  intro E hE
  rw [smul_dotProduct,h E hE,smul_zero]
theorem Annihilates.diff (h:Annihilates L x y c) (D:Derivation ℚ K K)
    (hD:∀a∈L,D a=0) (hd:disc y x D=0):
    Annihilates L x y (D∘c) := by
  intro E hE
  have hh:∀a∈L,⁅D,E⁆ a=0 := by
    intro a ha
    rw [Derivation.commutator_apply,hD a ha,hE a ha,map_zero,map_zero,sub_self]
  have ht := diff_dot D c (disc y x E)
  rw [h E hE,map_zero,closed,hd,show E∘(0:ι→K)=0 from funext fun _=>E.map_zero,
    add_zero,h _ hh,zero_add] at ht
  exact ht.symm
theorem descend (D:J→Derivation ℚ K K)
    (hc:∀a,a∈L↔∀j,D j a=0) (hd:∀j,disc y x (D j)=0)
    (h:Annihilates L x y c) (hne:c≠0):
    ∃b:ι→K,b≠0∧(∀i,b i∈L)∧Annihilates L x y b := by
  classical
  let supp (a:ι→K) := Finset.univ.filter (fun i=>a i≠0)
  let P (n:ℕ) := ∃a:ι→K,Annihilates L x y a∧(∃i,a i=1)∧(supp a).card=n
  have normalize (a:ι→K) (ha:Annihilates L x y a) (i:ι) (hi:a i≠0):
      P (supp a).card := by
    refine ⟨(a i)⁻¹ •a,ha.smul _,⟨i,?_⟩,?_⟩
    · exact inv_mul_cancel₀ hi
    · suffices supp ((a i)⁻¹ •a)=supp a by rw [this]
      ext j
      simp [supp,hi]
  have hex:∃n,P n := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨_,normalize c h i hi⟩
  obtain ⟨a,ha,⟨i,hi⟩,hcard⟩ := Nat.find_spec hex
  refine ⟨a,fun hz=>one_ne_zero (hi.symm.trans (congrFun hz i)),?_,ha⟩
  intro k
  refine (hc (a k)).mpr fun j=>?_
  by_contra hk
  have hsub:supp (D j∘a)⊂supp a := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i,by simp [supp,hi],by simp [supp,hi]⟩
    intro u hu
    simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,
      Function.comp_apply] at hu ⊢
    exact fun hz=>hu (hz▸(D j).map_zero)
  have lt:(supp (D j∘a)).card<Nat.find hex := hcard▸Finset.card_lt_card hsub
  exact Nat.find_min hex lt
    (normalize _ (ha.diff (D j) (fun z hz=>(hc z).mp hz j) (hd j)) k hk)
end TarskiAx
end
end
-- Module AxField, adapted from OpenAI, openai/math@0a7d702, lean/OAI/NumberTheory/Transcendence/Fields/Core.lean, Apache License 2.0
section
section
noncomputable section
universe u v w
open Set Function Cardinal
namespace IntermediateField
variable {F:Type*} {E:Type u} [Field F] [Field E] [Algebra F E]
  {K L M N:IntermediateField F E} {x:E} {s t:Set E}
  {E':Type*} [Field E'] [Algebra F E']
section
variable (K s)
end
section
variable {I J:Type*} {a:I→E} {b:J→E}
variable {F' B:Type*} [Field F'] [Field B] [Algebra F' B] (g:E →+* B) (e:F ≃+* F')
end
def acl (K:IntermediateField F E):IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F
theorem mem_acl:x∈K.acl↔IsAlgebraic K x :=
  mem_algebraicClosure_iff
theorem le_acl (K:IntermediateField F E):K≤K.acl :=
  fun x hx=>(algebraicClosure K E).algebraMap_mem ⟨x,hx⟩
theorem acl_mono (h:K≤L):K.acl≤L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E
theorem acl_eq_self (K:IntermediateField F E) [IsAlgClosed K]:K.acl=K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl,eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x,rfl⟩
  exact x.2
theorem isAlgClosed_transfer {A B:Type*} [Field A] [Field B] [IsAlgClosed A] (e:A ≃+* B):
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this
section
variable {ι:Type*} [Nonempty ι] {A:ι→IntermediateField F E} (hA:Directed (· ≤ ·) A)
include hA
end
section
variable {ι:Type*} {a:ι→E}
end
open AlgebraicIndependent
variable {I:Type u} {a:I→E}
theorem matroid_indep:(matroid F E).Indep s↔AlgebraicIndependent F ((↑):s→E) :=
  matroid_indep_iff
theorem matroid_closure:(matroid F E).closure s=((adjoin F s).acl:Set E) := by
  ext
  rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe,mem_acl,isAlgebraic_adjoin_iff]
theorem mk_le_cRk (h:AlgebraicIndependent F a) (hs:∀i,a i∈s):
    #I≤(matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)
theorem trdeg_eq_cRk (K:IntermediateField F E):
    Algebra.trdeg F K=(matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F K
    rw [←hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i=>i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a:s→K := fun x=>⟨x,hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg
theorem trdeg_adjoin_eq_cRk (F:Type*) [Field F] [Algebra F E] (s:Set E):
    Algebra.trdeg F (adjoin F s)=(matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [←Matroid.cRk_closure _ s,matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)
theorem tb_iff {J:Type*} {b:J→E}:
    IsTranscendenceBasis F b↔AlgebraicIndependent F b∧(adjoin F (range b)).acl= ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ←isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _=>?_
  rw [eq_top_iff]
  exact ⟨fun h x _=>mem_acl.mpr (h.1 x),fun h=>⟨fun _=>mem_acl.mp (h trivial)⟩⟩
end IntermediateField
end
end
end
-- Module AxAuto, adapted from OpenAI, openai/math@0a7d702, lean/OAI/NumberTheory/Transcendence/Fields/Automorphism.lean, Apache License 2.0
section
section
noncomputable section
open Function Set IntermediateField Cardinal
universe u v
namespace TarskiAxSupport.Fields
variable {F:Type*} {E:Type u} {D:Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I:Type*} {a:I→E} {b:I→D}
  {K:IntermediateField F E}
theorem exists_adjoin_equiv (ha:AlgebraicIndependent F a)
    (hb:AlgebraicIndependent F b):
    ∃e:adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀i,(e ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩:D)=b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField,fun i=>?_⟩
  let p:MvPolynomial I F := MvPolynomial.X i
  have h:ha.aevalEquivField (algebraMap _ _ p)=
      ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe];exact MvPolynomial.aeval_X ..)
  rw [←h,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..
theorem exists_algHom_tb [IsAlgClosed D] (ha:IsTranscendenceBasis F a)
    (hb:AlgebraicIndependent F b):
    ∃f:E →ₐ[F] D,∀i,f (a i)=b i := by
  obtain ⟨e,he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f,hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f,fun i=>?_⟩
  have h := DFunLike.congr_fun hf ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)
theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha:IsTranscendenceBasis F a)
    (hb:IsTranscendenceBasis F b):
    ∃e:E ≃ₐ[F] D,∀i,e (a i)=b i := by
  obtain ⟨f,hf⟩ := exists_algHom_tb ha hb.1
  have:IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr:adjoin F (range b)≤f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i=>⟨_,hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2,acl_eq_self] at hr
  have hs:Surjective f := fun y=>hr (show y∈(⊤ :IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective,hs⟩,hf⟩
theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h:Cardinal.lift.{v} (Algebra.trdeg F E)=Cardinal.lift.{u} (Algebra.trdeg F D)):
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis F D
  rw [←hs.cardinalMk_eq_trdeg,←ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f,_⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩
private theorem cancel_small {x y z t:Cardinal.{u}} (h₁:x+y=t) (h₂:x+z=t)
    (h:x<ℵ₀∨x<t):y=z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w:Cardinal} (hw:x+w=t):w=t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw'=>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm
variable [IsAlgClosed E]
theorem exists_extend_equiv {B:Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f:K →ₐ[F] B)
    (h:Algebra.trdeg F K<ℵ₀∨Algebra.trdeg F K<Algebra.trdeg F E)
    (he:Algebra.trdeg F E=Algebra.trdeg F B):
    ∃σ:E ≃ₐ[F] B,∀x:K,σ x=f x := by
  let := f.toRingHom.toAlgebra
  have:IsScalarTower F K B := .of_algebraMap_eq (fun x=>(f.commutes x).symm)
  have hd:Algebra.trdeg K E=Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩:Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F,fun x=>e.commutes x⟩
theorem exists_extend (f:K →ₐ[F] E)
    (h:Algebra.trdeg F K<ℵ₀∨Algebra.trdeg F K<Algebra.trdeg F E):
    ∃σ:E ≃ₐ[F] E,∀x:K,σ x=f x :=
  exists_extend_equiv f h rfl
theorem exists_extend_adjoin {s:Set E} (h:s.Finite) (f:adjoin F s →ₐ[F] E):
    ∃σ:E ≃ₐ[F] E,∀x:adjoin F s,σ x=f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)
theorem exists_auto_ai [Finite I] {a':I→E}
    (ha:AlgebraicIndependent F a) (ha':AlgebraicIndependent F a'):
    ∃σ:E ≃ₐ[F] E,∀i,σ (a i)=a' i := by
  obtain ⟨e,he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ,hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ,fun i=>(hσ ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩
theorem exists_auto_transcendental {x y:E} (hx:Transcendental F x)
    (hy:Transcendental F y):
    ∃σ:E ≃ₐ[F] E,σ x=y := by
  obtain ⟨σ,hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ,hσ 0⟩
variable (F)
variable {F}
end TarskiAxSupport.Fields
end
end
end
-- Module AxLaurent, adapted from OpenAI, openai/math@0a7d702, lean/OAI/NumberTheory/Transcendence/MumfordTate/Laurent/Basic.lean, Apache License 2.0
section
section
noncomputable section
namespace LaurentSeries
end LaurentSeries
namespace LaurentSeries
open scoped PowerSeries
open HahnSeries
variable {R S T K:Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]
section Algebra
scoped instance (priority := high) [Algebra S R]:Algebra S R⸨X⸩ := HahnSeries.instAlgebra
open scoped Polynomial RatFunc
scoped instance [CharZero R]:CharZero R⸨X⸩ :=
  charZero_of_injective_ringHom (C_injective (R := R))
end Algebra
def HasOrder (x:R⸨X⸩) (n:ℤ):Prop := (n:WithTop ℤ)≤x.orderTop
variable {x y:R⸨X⸩} {m n:ℤ}
lemma hasOrder_iff:HasOrder x n↔∀i,i<n→x.coeff i=0 := by
  simp only [HasOrder,le_orderTop_iff_forall,WithTop.coe_lt_coe]
lemma HasOrder.coeff_eq_zero (hx:HasOrder x n) {i:ℤ} (h:i<n):
    x.coeff i=0 := hasOrder_iff.mp hx i h
lemma HasOrder.le (hx:HasOrder x n) {i:ℤ} (hi:x.coeff i≠0):
    n≤ i := le_of_not_gt fun h=>hi (hx.coeff_eq_zero h)
lemma hasOrder_iff_of_ne_zero (hx:x≠0):
    HasOrder x n↔n≤x.order := by
  rw [HasOrder,←order_eq_orderTop_of_ne_zero hx,WithTop.coe_le_coe]
lemma hasOrder_order (x:R⸨X⸩):HasOrder x x.order :=
  hasOrder_iff.mpr fun _=>coeff_eq_zero_of_lt_order
@[simp]
lemma hasOrder_zero (n:ℤ):HasOrder (0:R⸨X⸩) n := by
  simp [HasOrder]
lemma HasOrder.coeff_mul (hx:HasOrder x m) (hy:HasOrder y n) (i:ℤ):
    (x*y).coeff i=∑j∈Finset.Icc m (i-n),x.coeff j*y.coeff (i-j) := by
  let e:ℤ ↪ (ℤ×ℤ) := ⟨fun j=>(j,i-j),fun _ _ h=>congrArg Prod.fst h⟩
  rw [HahnSeries.coeff_mul,Finset.sum_subset (s₂ := (Finset.Icc m (i-n)).map e),Finset.sum_map]
  · rfl
  · rintro ⟨j,k⟩ h
    obtain ⟨hj,hk,he⟩ := Finset.mem_antidiagonal.mp h
    have hk' := hy.le hk
    exact Finset.mem_map.mpr ⟨j,Finset.mem_Icc.mpr ⟨hx.le hj,by omega⟩,
      Prod.ext rfl (show i-j=k by omega)⟩
  · intro p hp h
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hp
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn,add_sub_cancel ..⟩)
lemma HasOrder.coeff_mul_add (hx:HasOrder x m) (hy:HasOrder y n):
    (x*y).coeff (m+n)=x.coeff m*y.coeff n := by
  simp [hx.coeff_mul hy]
@[simp]
lemma hasOrder_coe (f:R⟦X⟧):HasOrder (f:R⸨X⸩) 0 :=
  hasOrder_iff.mpr fun i hi=>by rw [PowerSeries.coeff_coe,if_pos hi]
variable (f:R →+* S)
variable {f}
def expand (e:ℕ+):R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  embDomainAlgHom (.mulLeft (e:ℤ))
    (mul_right_injective₀ (by positivity:(e:ℤ)≠0))
    (fun _ _=>mul_le_mul_iff_right₀ (by positivity:0<(e:ℤ)))
variable (e d:ℕ+)
@[simp]
lemma coeff_expand_mul (x:R⸨X⸩) (i:ℤ):
    (expand e x).coeff ((e:ℤ)*i)=x.coeff i := by
  unfold expand;exact embDomain_coeff
lemma coeff_expand_of_not_dvd (x:R⸨X⸩) {i:ℤ} (hi:¬(e:ℤ)∣i):
    (expand e x).coeff i=0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨j,h⟩
  exact hi ⟨j,h.symm⟩
lemma coeff_expand (x:R⸨X⸩) (i:ℤ):
    (expand e x).coeff i=if (e:ℤ)∣i then x.coeff (i/(e:ℤ)) else 0 := by
  split
  · rename_i h;obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul,Int.mul_ediv_cancel_left _ (by positivity)]
  · exact coeff_expand_of_not_dvd e x ‹_›
@[simp]
lemma expand_single (i:ℤ) (r:R):
    expand e (single i r)=single ((e:ℤ)*i) r :=
  embDomain_single
lemma expand_C (r:R):expand e (C r)=C r :=
  (expand e).commutes r
lemma expand_injective:Function.Injective (expand (R := R) e) :=
  embDomain_injective
lemma orderTop_expand (x:R⸨X⸩):
    (expand e x).orderTop=WithTop.map ((e:ℤ)* ·) x.orderTop :=
  orderTop_embDomain
lemma order_expand (x:R⸨X⸩):
    (expand e x).order=(e:ℤ)*x.order := by
  by_cases hx:x=0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hx',orderTop_expand,←order_eq_orderTop_of_ne_zero hx,
      WithTop.map_coe]
lemma hasOrder_expand_iff:
    HasOrder (expand e x) ((e:ℤ)*n)↔HasOrder x n := by
  by_cases hx:x=0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  rw [hasOrder_iff_of_ne_zero hx',hasOrder_iff_of_ne_zero hx,order_expand,
    mul_le_mul_iff_right₀ (by positivity:0<(e:ℤ))]
lemma HasOrder.expand (hx:HasOrder x n):
    HasOrder (expand e x) ((e:ℤ)*n) :=
  (hasOrder_expand_iff _).mpr hx
lemma expand_coe (g:R⟦X⟧):
    expand e (g:R⸨X⸩)=PowerSeries.expand e e.pos.ne' g := by
  ext i
  by_cases hi:i<0
  · rw [PowerSeries.coeff_coe,if_pos hi]
    exact ((hasOrder_coe g).expand e).coeff_eq_zero (by simpa)
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [coeff_expand,←Int.natCast_ediv,coeff_coe_powerSeries,coeff_coe_powerSeries,
      PowerSeries.coeff_expand]
  simp only [Int.natCast_dvd_natCast]
namespace RescaleAux
end RescaleAux
variable (u v:Rˣ)
end LaurentSeries
end
end
end
-- Module AxEuler, adapted from OpenAI, openai/math@0a7d702, lean/OAI/NumberTheory/Transcendence/Curves/Cover/Different.lean, lines 477–517, Apache License 2.0
section
noncomputable section
namespace LaurentSeries
open HahnSeries
variable {R:Type*} [CommRing R]
def euler:R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  LinearMap.mulLeft R (single 1 1) ∘ₗ derivative R
theorem euler_apply (s:R⸨X⸩):euler s=single 1 1*derivative R s := rfl
@[simp] theorem coeff_euler (s:R⸨X⸩) (i:ℤ):
    (euler s).coeff i=(i:R)*s.coeff i := by
  rw [euler_apply,coeff_single_mul]
  simp [derivative_apply,hasseDeriv_coeff,zsmul_eq_mul]
@[simp] theorem euler_single (i:ℤ) (r:R):
    euler (single i r)=single i ((i:R)*r) := by
  ext j
  by_cases h:j=i<;>simp [h]
@[simp] theorem euler_C (r:R):euler (C r)=0 := by simp
theorem HasOrder.euler {s:R⸨X⸩} {i:ℤ} (h:HasOrder s i):HasOrder (euler s) i :=
  hasOrder_iff.mpr fun _ hj=>by simp [h.coeff_eq_zero hj]
theorem euler_mul (s t:R⸨X⸩):euler (s*t)=euler s*t+s*euler t := by
  ext i
  have hs := hasOrder_order s
  have ht := hasOrder_order t
  rw [coeff_euler,coeff_add,hs.coeff_mul ht,hs.euler.coeff_mul ht,hs.coeff_mul ht.euler,
    ←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [coeff_euler,coeff_euler,Int.cast_sub]
  ring
end LaurentSeries
end
end
-- Module AxPuiseux, adapted from OpenAI, openai/math@0a7d702, lean/OAI/NumberTheory/Transcendence/MumfordTate/Laurent/Puiseux.lean, Apache License 2.0
section
section
noncomputable section
namespace TarskiAxSupport.MumfordTate.Puiseux
open PowerSeries Function
open scoped LaurentSeries
private lemma mulAux {S:Type*} [CommRing S] (a x b y s:S):
    (a+s*x)*(b+s*y)=a*b+s*(a*y+x*(b+s*y)) := by ring
theorem exists_expansion {k R:Type*} [CommRing k] [CommRing R] (i:k →+* R)
    (r:R →+* k) (hri:∀a,r (i a)=a)
    {t:R} (ht:IsLeftRegular t) (hr:∀x,r x=0↔t∣x):
    ∃f:R →+* k⟦X⟧,(∀a,f (i a)=C a)∧(∀x,constantCoeff (f x)=r x)∧f t=X := by
  have h (x:R):∃y,x=i (r x)+t*y := by
    obtain ⟨y,hy⟩ := (hr (x-i (r x))).mp (by rw [map_sub,hri,sub_self])
    exact ⟨y,by rw [←hy,add_sub_cancel]⟩
  have decomp (x:R):∃a y,x=i a+t*y := ⟨r x,h x⟩
  choose D hD using h
  let f (x:R) := mk fun n=>r (D^[n] x)
  have cc (x:R):constantCoeff (f x)=r x :=
    by rw [←coeff_zero_eq_constantCoeff,coeff_mk,iterate_zero_apply]
  have step (a:k) (x:R):f (i a+t*x)=C a+X*f x := by
    have rt:r (i a+t*x)=a :=
      by rw [map_add,hri,(hr _).mpr (dvd_mul_right t x),add_zero]
    have d:x=D (i a+t*x) := by
      have := hD (i a+t*x)
      rw [rt] at this
      exact ht (add_left_cancel this)
    ext (_ | n)
    · simp [coeff_zero_eq_constantCoeff,cc,rt]
    · rw [coeff_mk,iterate_succ_apply,←d,map_add,coeff_succ_X_mul,coeff_mk,coeff_C,
          if_neg (Nat.succ_ne_zero n),zero_add]
  have add (x y:R):f (x+y)=f x+f y := by
    ext n;rw [map_add]
    induction n generalizing x y with
    | zero=>rw [coeff_zero_eq_constantCoeff,cc,cc,cc,map_add]
    | succ n ih=>
      obtain ⟨a,x,rfl⟩ := decomp x
      obtain ⟨b,y,rfl⟩ := decomp y
      rw [add_add_add_comm,←map_add,←mul_add,step,step,step]
      simpa only [map_add,coeff_succ_X_mul,coeff_C,if_neg (Nat.succ_ne_zero n),zero_add]
        using ih x y
  have zero:f 0=0 := by simpa using add 0 0
  have const (a:k):f (i a)=C a := by simpa [zero] using step a 0
  have one:f 1=1 := by simpa using const 1
  have mul (x y:R):f (x*y)=f x*f y := by
    ext n
    induction n generalizing x y with
    | zero=>rw [coeff_zero_eq_constantCoeff,map_mul,cc,cc,cc,map_mul]
    | succ n ih=>
      obtain ⟨a,x,rfl⟩ := decomp x
      obtain ⟨b,y,rfl⟩ := decomp y
      rw [step,step,mulAux,mulAux (C a),←map_mul,step,map_mul]
      rw [map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,add,map_add,map_add,
          ih,ih,const,step]
  refine ⟨{ toFun := f,map_zero' := zero,map_one' := one,map_add' := add,
            map_mul' := mul},const,cc,?_⟩
  change f t=X
  simpa [one] using step 0 1
variable {K:Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem exists_root_unit {u:K⟦X⟧} (hu:IsUnit u) {n:ℕ} (hn:0<n):
    ∃v,IsUnit v∧v^n=u := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) hn
  have ha':a≠0 := by
    rintro rfl
    exact (hu.map constantCoeff).ne_zero (ha.symm.trans (zero_pow hn.ne'))
  obtain ⟨v,hv,h'⟩ := HenselianRing.is_henselian (I := Ideal.span {X})
    _ (Polynomial.monic_X_pow_sub_C u hn.ne') (C a)
    (by simp [Ideal.mem_span_singleton,X_dvd_iff,ha])
    (by
      apply IsUnit.map
      rw [isUnit_iff_constantCoeff,map_sub,Polynomial.derivative_X_pow]
      simp [ha',hn.ne'])
  rw [Ideal.mem_span_singleton,X_dvd_iff,map_sub,sub_eq_zero,constantCoeff_C] at h'
  exact ⟨v,by rw [isUnit_iff_constantCoeff,h'];exact ha'.isUnit,
    by simpa [Polynomial.IsRoot,sub_eq_zero] using hv⟩
open IsDiscreteValuationRing IsLocalRing in
theorem exists_expansion_dvr {D:Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    (i:K →+* D) (r:D →+* K) (hri:∀a,r (i a)=a)
    {x:D} (hx0:x≠0) (hx:r x=0):
    ∃(e:ℕ+) (g:D →+* K⟦X⟧),Injective g∧(∀a,g (i a)=C a)∧g x=X^(e:ℕ) := by
  have hk := ker_eq_maximalIdeal r (fun a=>⟨_,hri a⟩)
  obtain ⟨t,ht⟩ := exists_irreducible D
  obtain ⟨f,hf, -,hft⟩ := exists_expansion i r hri (t := t)
    (mul_right_injective₀ ht.ne_zero)
    (fun _=>by rw [←RingHom.mem_ker,hk,ht.maximalIdeal_eq,Ideal.mem_span_singleton])
  obtain ⟨e,u,he⟩ := eq_unit_mul_pow_irreducible hx0 ht
  have he0:0<e := Nat.pos_of_ne_zero (by
    rintro rfl;rw [he,pow_zero,mul_one] at hx
    exact (u.isUnit.map r).ne_zero hx)
  obtain ⟨v,hv,hve⟩ := exists_root_unit (u.isUnit.map f) he0
  obtain ⟨g,hg, -,hgX⟩ := exists_expansion C constantCoeff constantCoeff_C (t := v*X)
    (mul_right_injective₀ (mul_ne_zero hv.ne_zero X_ne_zero))
    (fun _=>by rw [←Ideal.mem_span_singleton,Ideal.span_singleton_mul_left_unit hv,
      Ideal.mem_span_singleton,X_dvd_iff])
  have h:g.comp f x=X^e := by
    rw [he,RingHom.comp_apply,map_mul f,map_pow,hft,←hve,←mul_pow,map_pow,hgX]
  refine ⟨⟨e,he0⟩,g.comp f,?_,fun a=>by rw [RingHom.comp_apply,hf,hg],h⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  have hkm := eq_maximalIdeal (Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) hn)
  rw [←RingHom.mem_ker,hk,←hkm,RingHom.mem_ker,h] at hx
  exact pow_ne_zero e X_ne_zero hx
omit [CharZero K] in
set_option synthInstance.maxHeartbeats 80000 in
theorem extends_point {R:Type*} [CommRing R] (B:Type*) [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] (h:Injective (algebraMap R B)) (f:R →+* K):
    ∃g:B →+* K,∀x,g (algebraMap R B x)=f x := by
  let P := RingHom.ker f
  have:P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -,hQ,hQP⟩ := P.exists_ideal_over_prime_of_isIntegral (⊥ :Ideal B) (by
    change RingHom.ker _≤_
    rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le)
  have:Q.LiesOver P := ⟨hQP.symm⟩
  let:Algebra (R⧸P) K := f.kerLift.toAlgebra
  have:Module.IsTorsionFree (R⧸P) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  let g:(B⧸Q) →ₐ[R⧸P] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q),fun x=>g.commutes (Ideal.Quotient.mk P x)⟩
theorem series_ext {R S:Type*} [CommRing R] [CommRing S] (f g:R⟦X⟧ →+* S⟦X⟧)
    (hC:∀a,f (C a)=g (C a)) (hX:f X=g X) (hg:X∣g X)
    (x:R⟦X⟧):f x=g x := by
  have h (n:ℕ):X^n∣f x-g x := by
    induction n generalizing x with
    | zero=>rw [pow_zero];exact one_dvd _
    | succ n ih=>
      let a := constantCoeff x
      obtain ⟨y,hy⟩:X∣x-C a := X_dvd_iff.mpr (by simp [a])
      rw [pow_succ',sub_eq_iff_eq_add.mp hy,map_add,map_add,hC,add_sub_add_right_eq_sub,
          map_mul,map_mul,hX,←mul_sub]
      exact mul_dvd_mul hg (ih y)
  ext n
  have := X_pow_dvd_iff.mp (h (n+1)) n (Nat.lt_succ_self _)
  rwa [map_sub,sub_eq_zero] at this
theorem exists_expansion_integral (B:Type*) [CommRing B] [IsDedekindDomain B]
    [Algebra K⟦X⟧ B] [Algebra.IsIntegral K⟦X⟧ B] (hi:Injective (algebraMap K⟦X⟧ B)):
    ∃(e:ℕ+) (f:B →+* K⟦X⟧),Injective f∧
      ∀x,f (algebraMap K⟦X⟧ B x)=expand e e.pos.ne' x := by
  let i := algebraMap K⟦X⟧ B
  obtain ⟨r,hr⟩ := extends_point B hi constantCoeff
  let P := RingHom.ker r
  have:P.IsPrime := RingHom.ker_isPrime _
  have hx0:i X≠0 := (map_ne_zero_iff i hi).mpr X_ne_zero
  have hx:r (i X)=0 := (hr X).trans constantCoeff_X
  have hp:P≠ ⊥ := by
    intro h
    have:i X∈P := hx
    rw [h] at this;exact hx0 this
  let D := Localization.AtPrime P
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp D
  let j := algebraMap B D
  have hj:Injective j := IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  let s:D →+* K := IsLocalization.lift (g := r)
    (fun y:P.primeCompl=>isUnit_iff_ne_zero.mpr y.2)
  have hs (y):s (j y)=r y := IsLocalization.lift_eq _ _
  obtain ⟨e,g,hg,hC,hX⟩ := exists_expansion_dvr (j.comp (i.comp C)) s
    (fun a=>(hs _).trans ((hr _).trans (constantCoeff_C a)))
    ((map_ne_zero_iff j hj).mpr hx0) ((hs _).trans hx)
  refine ⟨e,g.comp j,hg.comp hj,series_ext ((g.comp j).comp i)
    (expand e e.pos.ne').toRingHom (fun a=>(hC a).trans (expand_C ..).symm)
    (hX.trans (expand_X ..).symm) ?_⟩
  rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,expand_X]
  exact dvd_pow_self _ e.pos.ne'
theorem exists_expand_lift (K L:Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra K⸨X⸩ L] [FiniteDimensional K⸨X⸩ L]:
    ∃(e:ℕ+) (φ:L →+* K⸨X⸩),φ.comp (algebraMap K⸨X⸩ L)=
      (LaurentSeries.expand e).toRingHom := by
  let i := algebraMap K⟦X⟧ K⸨X⸩
  let j := algebraMap K⸨X⸩ L
  let:Algebra K⟦X⟧ L := (j.comp i).toAlgebra
  have:IsScalarTower K⟦X⟧ K⸨X⸩ L := .of_algebraMap_eq fun _=>rfl
  have hi:Injective i := IsFractionRing.injective ..
  let B := integralClosure K⟦X⟧ L
  have := IsIntegralClosure.isDedekindDomain K⟦X⟧ K⸨X⸩ L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension K⟦X⟧ K⸨X⸩ L B
  have hb:Injective (algebraMap K⟦X⟧ B) :=
    fun _ _ h=>hi (j.injective (congrArg (algebraMap B L) h))
  obtain ⟨e,g,hg,h⟩ := exists_expansion_integral B hb
  have hg':Injective (i.comp g) := hi.comp hg
  refine ⟨e,IsFractionRing.lift hg',IsLocalization.ringHom_ext
    (nonZeroDivisors K⟦X⟧) (RingHom.ext fun x=>?_)⟩
  change (IsFractionRing.lift hg') (algebraMap B L (algebraMap K⟦X⟧ B x))=_
  rw [IsFractionRing.lift_algebraMap,RingHom.comp_apply,h]
  exact (LaurentSeries.expand_coe e x).symm
open Polynomial
open scoped TensorProduct
end TarskiAxSupport.MumfordTate.Puiseux
end
end
-- Module AxResidue, adapted from OpenAI, openai/math@0a7d702, lean/OAI/NumberTheory/Transcendence/Schanuel/Ax/Residue.lean, Apache License 2.0
section
noncomputable section
namespace TarskiAxSupport.Schanuel.Ax
open LaurentSeries
variable {k:Type} [Field k]
section Euler
open HahnSeries
private lemma coeff_dlog (s:k⸨X⸩):(euler s/s).coeff 0=(s.order:k) := by
  by_cases hs:s=0
  · simp [hs]
  have eq:s.order+(s⁻¹).order=0 := by
    rw [←order_mul hs (inv_ne_zero hs),mul_inv_cancel₀ hs,order_one]
  have a := hasOrder_order s
  have b := hasOrder_order (s⁻¹)
  rw [div_eq_mul_inv,←eq,a.euler.coeff_mul_add b,coeff_euler,
      mul_assoc,←a.coeff_mul_add b,mul_inv_cancel₀ hs,eq]
  simp
private def eulerDer:Derivation k k⸨X⸩ k⸨X⸩ :=
  Derivation.mk' euler (by
    intro a b
    rw [smul_eq_mul,smul_eq_mul,euler_mul,mul_comm (euler a),add_comm])
private lemma transc [CharZero k]:Transcendental k (single (1:ℤ) (1:k)) := by
  intro h
  have res := coeff_dlog (single (1:ℤ) (1:k))
  rw [show euler _=0 from FieldDerivation.deriv_zero_of_isAlgebraic eulerDer h,
    order_single one_ne_zero] at res
  simp at res
end Euler
variable {F E L:Type} [Field F] [Field E] [Field L]
private lemma extend [Algebra F E] [Algebra.IsAlgebraic F E] [IsAlgClosed L]
    (φ:F →+* L):
    ∃g:E →+* L,∀a,g (algebraMap F E a)=φ a :=
  letI := φ.toAlgebra
  let g:E →ₐ[F] L := IsAlgClosed.lift
  ⟨g.toRingHom,g.commutes⟩
section Expand
open HahnSeries
variable [CharZero k] [IsAlgClosed k]
  [Algebra k⸨X⸩ E] [Algebra.IsAlgebraic k⸨X⸩ E] [IsAlgClosed E]
private lemma expand_in (s:Set E) (hs:s.Finite):
    ∃(g:E →+* E) (e:ℕ+),
      (∀x,g (algebraMap k⸨X⸩ E x)=algebraMap k⸨X⸩ E (expand e x))∧
      ∀a∈s,∃x,algebraMap k⸨X⸩ E x=g a := by
  let L := IntermediateField.adjoin k⸨X⸩ s
  have := hs.to_subtype
  have:FiniteDimensional k⸨X⸩ L :=
    IntermediateField.finiteDimensional_adjoin fun a _=>Algebra.IsIntegral.isIntegral _
  obtain ⟨e,φ,hφ⟩ := MumfordTate.Puiseux.exists_expand_lift k L
  obtain ⟨g,hg⟩ := extend (E := E) ((algebraMap k⸨X⸩ E).comp φ)
  refine ⟨g,e,fun x=>?_,fun a ha=>?_⟩
  · rw [IsScalarTower.algebraMap_apply k⸨X⸩ L E x,hg,RingHom.comp_apply]
    exact congrArg _ (DFunLike.congr_fun hφ x)
  · exact ⟨_,(hg ⟨a,IntermediateField.subset_adjoin _ _ ha⟩).symm⟩
private lemma move [Algebra L F] (u:F →+* k)
    {x:F} (hx:Transcendental L x) (s:Set F) (hs:s.Finite):
    ∃(f:F →+* E) (e:ℕ+),
      (∀a:L,f (algebraMap L F a)=
        algebraMap k⸨X⸩ E (C (u (algebraMap L F a))))∧
      f x=algebraMap k⸨X⸩ E (single (e:ℤ) 1)∧
      ∀a∈s,∃t,algebraMap k⸨X⸩ E t=f a := by
  let := (u.comp (algebraMap L F)).toAlgebra
  let j := algebraMap k⸨X⸩ E
  let := (j.comp (algebraMap L k⸨X⸩)).toAlgebra
  have:IsScalarTower L k⸨X⸩ E := .of_algebraMap_eq fun _=>rfl
  let ι:F →ₐ[L] E := {j.comp (C.comp u) with commutes' := fun _=>rfl}
  have h1:Transcendental L (ι x) :=
    fun h=>hx ((isAlgebraic_algHom_iff ι ι.injective).mp h)
  have h2:Transcendental L (j (single 1 1)) :=
    fun h=>(transc.restrictScalars (algebraMap L k).injective)
      ((isAlgebraic_algebraMap_iff j.injective).mp h)
  obtain ⟨σ,hσ⟩ := Fields.exists_auto_transcendental h1 h2
  let h := σ.toAlgHom.comp ι
  obtain ⟨g,e,hg,hgs⟩ := expand_in (k := k) (h '' s) (hs.image h)
  refine ⟨g.comp h.toRingHom,e,fun a=>?_,?_,fun a ha=>hgs _ ⟨a,ha,rfl⟩⟩
  · change g (h _)=_
    rw [h.commutes]
    exact (hg (C (u (algebraMap L F a)))).trans (congrArg _ (expand_C _ _))
  · change g (σ (ι x))=_
    rw [hσ,show j=algebraMap _ _ from rfl,hg,expand_single,mul_one]
end Expand
section Projection
variable {ι:Type} [CharZero F] [CharZero E]
section
variable [Algebra F E]
lemma project (y z:ι→F) (D:Derivation ℚ E E) (p:E →ₗ[F] F):
    ∃D':Derivation ℚ F F,
      (∀a,D' a=p (D (algebraMap F E a)))∧
      ∀i,p (disc ((algebraMap F E)∘y) ((algebraMap F E)∘z) D i)=disc y z D' i := by
  let d := p.restrictScalars ℚ ∘ₗ D.toLinearMap ∘ₗ (Algebra.linearMap F E).restrictScalars ℚ
  let D' := Derivation.mk' d (by
    intro a b
    change p (D (algebraMap F E _))=_
    rw [map_mul,Derivation.leibniz,map_add,IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul,map_smul,map_smul]
    rfl)
  refine ⟨D',fun _=>rfl,fun i=>?_⟩
  rw [disc_apply,Function.comp_apply,Function.comp_apply,map_sub,div_eq_inv_mul,
    ←map_inv₀,←Algebra.smul_def,map_smul,smul_eq_mul,←div_eq_inv_mul]
  rfl
end
private lemma project_dot [Fintype ι] (L:IntermediateField ℚ F)
    (y z c:ι→F) (f:F →+* E) (D:Derivation ℚ E E)
    (h:∀d:Derivation ℚ F F,(∀x∈L,d x=0)→c ⬝ᵥ disc y z d=0)
    (hD:∀x∈L,D (f x)=0):
    (f∘c) ⬝ᵥ disc (f∘y) (f∘z) D=0 := by
  let := f.toAlgebra
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro p
  obtain ⟨d,hd,hd'⟩ := project y z D p
  change p (((algebraMap F E)∘c) ⬝ᵥ
    disc ((algebraMap F E)∘y) ((algebraMap F E)∘z) D)=0
  simp_rw [dotProduct,map_sum,Function.comp_apply,←Algebra.smul_def,map_smul,hd']
  apply h d
  intro x hx
  rw [hd,show D (algebraMap F E x)=0 from hD x hx,map_zero]
end Projection
variable [CharZero F] [CharZero E]
lemma prolong (d:Derivation ℚ F F) (f:F →+* E):
    ∃D:Derivation ℚ E E,∀x,D (f x)=f (d x) := by
  let := f.toAlgebra
  obtain ⟨D,h, -⟩ := FieldDerivation.extend_derivation (E := E) algebraicIndependent_empty d 0
  exact ⟨D,h⟩
variable {ι:Type} [Fintype ι]
open HahnSeries
section Residue
variable [CharZero k]
private lemma laurent_relation [Algebra k⸨X⸩ E] (L:IntermediateField ℚ F)
    (y z c:ι→F) (f:F →+* E) (u:F →+* k)
    (hf:∀a∈L,f a=algebraMap k⸨X⸩ E (C (u a)))
    (Y Z:ι→k⸨X⸩)
    (hY:∀i,algebraMap k⸨X⸩ E (Y i)=f (y i))
    (hZ:∀i,algebraMap k⸨X⸩ E (Z i)=f (z i))
    (hc:∀i,c i∈L)
    (hw:∀d:Derivation ℚ F F,(∀a∈L,d a=0)→c ⬝ᵥ disc y z d=0):
    c ⬝ᵥ (fun i=>((Y i).order:F))=0 := by
  obtain ⟨D,hD⟩ := prolong (eulerDer.restrictScalars ℚ) (algebraMap k⸨X⸩ E)
  change ∀t,D _=algebraMap _ _ (euler t) at hD
  have h:∑i,C (u (c i))*(euler (Z i)-euler (Y i)/Y i)=0 := by
    apply (algebraMap k⸨X⸩ E).injective
    have hc' i := (hf _ (hc i)).symm
    simp_rw [map_zero,map_sum,map_mul,hc',map_sub,map_div₀,←hD,hY,hZ]
    exact project_dot L y z c f D hw fun a ha=>by rw [hf a ha,hD,euler_C,map_zero]
  have r := congrArg (fun t=>t.coeff 0) h
  apply u.injective
  simpa [coeff_sum,coeff_dlog,dotProduct] using r
theorem residue
    (L:IntermediateField ℚ F)
    (y z:ι→F) (i:ι) (hi:Transcendental L (y i)):
    ∃m:ι→ℤ,m i≠0∧(∀j,y j=1→m j=0)∧
      ∀c:ι→F,(∀j,c j∈L)→
      (∀d:Derivation ℚ F F,(∀a∈L,d a=0)→c ⬝ᵥ disc y z d=0)→
      c ⬝ᵥ (fun j=>(m j:F))=0 := by
  let k := AlgebraicClosure F
  let u := algebraMap F k
  let E := AlgebraicClosure k⸨X⸩
  obtain ⟨f,e,hf,hi,hm⟩ := move (E := E) u hi _
    ((Set.finite_range y).union (Set.finite_range z))
  choose Y hY using fun j=>hm (y j) (.inl ⟨j,rfl⟩)
  choose Z hZ using fun j=>hm (z j) (.inr ⟨j,rfl⟩)
  have hyi := (algebraMap k⸨X⸩ E).injective ((hY i).trans hi)
  refine ⟨fun j=>(Y j).order,?_,fun j hj=>?_,fun c=>
    laurent_relation L y z c f u (fun a ha=>hf ⟨a,ha⟩) Y Z hY hZ⟩
  all_goals dsimp only
  · rw [hyi,order_single one_ne_zero]
    positivity
  · have h:Y j=1 := (algebraMap k⸨X⸩ E).injective (by rw [hY,hj,map_one,map_one])
    rw [h,order_one]
end Residue
end TarskiAxSupport.Schanuel.Ax
end
end
-- Module AxIntegral
section
section
open TarskiAxSupport.Schanuel
namespace TarskiAx
variable {ι K:Type} [Field K] [CharZero K] [Fintype ι]
theorem integerRow (c:ι→K) (hc:c≠0):
    ∃n:ι→ℤ,n≠0∧
      ∀m:ι→ℤ,c ⬝ᵥ (fun i=>(m i:K))=0→
        (fun i=>(n i:K)) ⬝ᵥ (fun i=>(m i:K))=0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  have hh:¬∀p:Module.Dual ℚ K,p (c i)=0 :=
    fun h=>hi ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp h)
  obtain ⟨p,hp⟩ := not_forall.mp hh
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ)
    (fun j=>p (c j))
  have hq (j):∃n:ℤ,(n:ℚ)=((a:ℤ):ℚ)*p (c j) := by
    obtain ⟨n,hn⟩ := ha j
    refine ⟨n,?_⟩
    change (n:ℚ)=(a:ℤ)•p (c j) at hn
    rwa [zsmul_eq_mul] at hn
  choose n hn using hq
  refine ⟨n,?_,?_⟩
  · have hpos:0<(a:ℤ) := a.2
    intro hzero
    have hne:(n i:ℚ)≠0 := by
      rw [hn]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hpos.ne') hp
    exact hne (by simp [hzero])
  · intro m hm
    have hr:∑j,p (c j)*(m j:ℚ)=0 := by
      have hh := congrArg p hm
      simp only [dotProduct,map_sum,map_zero] at hh
      refine Eq.trans (Finset.sum_congr rfl fun j _=>?_) hh
      rw [mul_comm,←zsmul_eq_mul,mul_comm,←zsmul_eq_mul,map_zsmul]
    have hz:∑j,n j*m j=0 := by
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_sum,Int.cast_mul,hn,mul_assoc,←Finset.mul_sum,hr,mul_zero,
        Int.cast_zero]
    simpa only [dotProduct,Int.cast_sum,Int.cast_mul,Int.cast_zero] using
      congrArg (Int.cast:ℤ→K) hz
omit [Fintype ι] in
theorem log_prod (D:Derivation ℚ K K) (y:ι→K) (hy:∀i,y i≠0)
    (n:ι→ℤ) (s:Finset ι):
    D (∏i∈s,y i^n i)/(∏i∈s,y i^n i)=
      ∑i∈s,(n i:K)*(D (y i)/y i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    have h1:∏j∈s,y j^n j≠0 :=
      Finset.prod_ne_zero_iff.mpr fun j _=>zpow_ne_zero _ (hy j)
    have h2:y i^n i≠0 := zpow_ne_zero _ (hy i)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,←ih,D.leibniz,smul_eq_mul,
      smul_eq_mul,D.leibniz_zpow,zsmul_eq_mul,smul_eq_mul,zpow_sub₀ (hy i),zpow_one]
    have h3 := hy i
    field_simp
    ring
theorem disc_prod (E:Derivation ℚ K K) (x y:ι→K) (hy:∀i,y i≠0)
    (n:ι→ℤ):
    E (∑i,(n i:K)*x i)-E (∏i,y i^n i)/(∏i,y i^n i)=
      (fun i=>(n i:K)) ⬝ᵥ disc y x E := by
  rw [map_sum,log_prod E y hy n]
  simp only [dotProduct,disc_apply,mul_sub,Finset.sum_sub_distrib,E.leibniz,
    E.map_intCast,mul_zero,add_zero,smul_eq_mul]
theorem integralTest (L:IntermediateField ℚ K) (x y:ι→K)
    (hy:∀i,y i≠0) (n:ι→ℤ)
    (hn:Transcendental L (∏i,y i^n i)):
    ∃m:ι→ℤ,(fun i=>(n i:K)) ⬝ᵥ (fun i=>(m i:K))≠0∧
      ∀c:ι→K,(∀i,c i∈L)→Annihilates L x y c→
        c ⬝ᵥ (fun i=>(m i:K))=0 := by
  let Y:Option ι→K := fun a=>a.elim (∏i,y i^n i) y
  let X:Option ι→K := fun a=>a.elim (∑i,(n i:K)*x i) x
  obtain ⟨u,hu,_,h⟩ := Ax.residue L Y X none hn
  refine ⟨fun i=>u (some i),?_,?_⟩
  · let b:Option ι→K := fun a=>a.elim (-1) (fun i=>(n i:K))
    have hv:∀a,b a∈L := by
      rintro (_ | i)
      · exact L.neg_mem L.one_mem
      · exact L.intCast_mem (n i)
    have ht := h b hv (by
      intro E _
      rw [dotProduct,Fintype.sum_option]
      change (-1)*(E (∑i,(n i:K)*x i) -
          E (∏i,y i^n i)/(∏i,y i^n i))+
        ((fun i=>(n i:K)) ⬝ᵥ disc y x E)=0
      rw [disc_prod E x y hy n,neg_one_mul,neg_add_cancel])
    rw [dotProduct,Fintype.sum_option] at ht
    change (-1)*(u none:K)+((fun i=>(n i:K)) ⬝ᵥ
      (fun i=>(u (some i):K)))=0 at ht
    intro hz
    rw [hz,add_zero,neg_one_mul,neg_eq_zero] at ht
    exact hu (Int.cast_eq_zero.mp ht)
  · intro c hc hr
    let b:Option ι→K := fun a=>a.elim 0 c
    have hv:∀a,b a∈L := by
      rintro (_ | i)
      · exact L.zero_mem
      · exact hc i
    have ht := h b hv (by
      intro E hE
      rw [dotProduct,Fintype.sum_option]
      change 0*_+c ⬝ᵥ disc y x E=0
      rw [zero_mul,zero_add,hr E hE])
    rw [dotProduct,Fintype.sum_option] at ht
    change 0*_+c ⬝ᵥ (fun i=>(u (some i):K))=0 at ht
    rwa [zero_mul,zero_add] at ht
end TarskiAx
end
end
-- Module Ax
section
namespace TarskiAx
open TarskiAxSupport TarskiAxSupport.Schanuel
variable {ι J C K:Type} [Fintype ι] [Field K] [CharZero K]
private theorem product_transcendental (L:IntermediateField ℚ K)
    (D:J→Derivation ℚ K K) (hc:∀a,a∈L↔∀j,D j a=0)
    (x y:ι→K) (hy:∀i,y i≠0) (hd:∀j,disc y x (D j)=0)
    (n:ι→ℤ) (hn:(∑i,(n i:K)*x i)∉L):
    Transcendental L (∏i,y i^n i) := by
  intro h
  apply hn
  apply (hc _).mpr
  intro j
  have hz:D j (∏i,y i^n i)=0 :=
    FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
      (s := (L:Set K)) (by rwa [IntermediateField.adjoin_self]) (fun a ha=>(hc a).mp ha j)
  have ht := disc_prod (D j) x y hy n
  rw [hz,zero_div,sub_zero,hd,dotProduct_zero] at ht
  exact ht
private theorem no_relation (L:IntermediateField ℚ K)
    (D:J→Derivation ℚ K K) (hc:∀a,a∈L↔∀j,D j a=0)
    (x y:ι→K) (hy:∀i,y i≠0) (hd:∀j,disc y x (D j)=0)
    (hlin:∀n:ι→ℤ,(∑i,(n i:K)*x i)∈L→n=0)
    (c:ι→K) (h:Annihilates L x y c):c=0 := by
  by_contra hne
  obtain ⟨b,hb,hbL,hr⟩ := descend D hc hd h hne
  obtain ⟨n,hn,hn'⟩ := integerRow b hb
  have ht := product_transcendental L D hc x y hy hd n (fun h=>hn (hlin n h))
  obtain ⟨m,hm,hm'⟩ := integralTest L x y hy n ht
  exact hm (hn' m (hm' b hbL hr))
variable [Field C] [CharZero C] [Algebra C K]
omit [CharZero C] in
private theorem lift_test (E:Derivation ℚ K K) (hE:∀a:C,E (algebraMap C K a)=0):
    ∃E':Derivation C K K,∀z,E' z=E z := by
  let E':Derivation C K K :=
    { toFun := E
      map_add' := map_add E
      map_smul' := by
        intro a z
        simp only [RingHom.id_apply,Algebra.smul_def,E.leibniz,hE,Algebra.algebraMap_self,
          mul_zero,add_zero]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz}
  exact ⟨E',fun _=>rfl⟩
theorem independent (D:J→Derivation C K K)
    (hc:∀a:K,(∀j,D j a=0)→∃c:C,algebraMap C K c=a)
    (x y:ι→K) (hy:∀i,y i≠0)
    (he:∀j i,D j (y i)=y i*D j (x i))
    (hlin:∀m:ι→ℤ,(∃c:C,∑i,(m i:K)*x i=algebraMap C K c)→m=0):
    LinearIndependent K (fun i=>(y i)⁻¹ •KaehlerDifferential.D C K (y i) -
      KaehlerDifferential.D C K (x i)) := by
  let L := (IsScalarTower.toAlgHom ℚ C K).fieldRange
  let δ:J→Derivation ℚ K K := fun j=>(D j).restrictScalars ℚ
  have hl (a:K):a∈L↔∃c:C,algebraMap C K c=a := AlgHom.mem_fieldRange
  have hc' (a:K):a∈L↔∀j,δ j a=0 := by
    rw [hl]
    refine ⟨?_,hc a⟩
    rintro ⟨c,rfl⟩ j
    exact (D j).map_algebraMap c
  have hd (j:J):disc y x (δ j)=0 := by
    funext i
    change D j (x i)-D j (y i)/y i=0
    rw [he,mul_div_cancel_left₀ _ (hy i),sub_self]
  have hlin' (m:ι→ℤ) (h:(∑i,(m i:K)*x i)∈L):m=0 := by
    obtain ⟨c,h'⟩ := (hl _).mp h
    exact hlin m ⟨c,h'.symm⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  suffices c=0 from congrFun this i
  apply no_relation L δ hc' x y hy hd hlin' c
  intro E hE
  obtain ⟨E',hE'⟩ := lift_test E (fun a:C=>hE _ ((hl _).mpr ⟨a,rfl⟩))
  have hp := congrArg E'.liftKaehlerDifferential h
  simp only [map_sum,map_smul,map_sub,Derivation.liftKaehlerDifferential_comp_D,
    hE',smul_eq_mul,map_zero] at hp
  rw [←neg_eq_zero]
  simpa only [dotProduct,disc_apply,←Finset.sum_neg_distrib,←mul_neg,neg_sub,
    div_eq_inv_mul] using hp
end TarskiAx
end
-- Module AxKaehler, adapted from OpenAI, openai/math@0a7d702, lean/OAI/NumberTheory/Transcendence/Fields/Kaehler.lean, Apache License 2.0
section
section
noncomputable section
universe u
namespace TarskiAxSupport.Fields
open IntermediateField Set KaehlerDifferential Module
variable {F:Type*} {E:Type u} [Field F] [Field E] {ι:Type*}
section Dual
variable {V W:Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {x:ι→V}
theorem exists_linearMap (h:LinearIndependent F x) (y:ι→W):
    ∃f:V →ₗ[F] W,∀i,f (x i)=y i := by
  obtain ⟨f,hf⟩ := ((Basis.span h).constr F y).exists_extend
  refine ⟨f,fun i=>?_⟩
  have e := (DFunLike.congr_fun hf (Basis.span h i)).trans ((Basis.span h).constr_basis F y i)
  rw [Basis.span_apply] at e
  exact e
theorem li_iff_dual:
    LinearIndependent F x↔∀y:ι→F,∃f:V →ₗ[F] F,∀i,f (x i)=y i := by
  classical
  refine ⟨exists_linearMap,fun h=>?_⟩
  choose f hf using fun i=>h (fun j=>if i=j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij=>(hf i j).trans (if_neg hij))
    (fun i=>(hf i i).trans (if_pos rfl))
end Dual
variable [Algebra F E]
  {s t:Set E} {x:E} {a:ι→E} {K L M:IntermediateField F E}
def dSpan (F:Type*) [Field F] [Algebra F E] (s:Set E):Submodule E Ω[E⁄F] :=
  Submodule.span E (D F E '' s)
theorem dSpan_le {S:Submodule E Ω[E⁄F]}:dSpan F s≤S↔∀x∈s,D F E x∈S := by
  rw [dSpan,Submodule.span_le,image_subset_iff];rfl
theorem D_mem_dSpan (hx:x∈s):D F E x∈dSpan F s :=
  dSpan_le.mp le_rfl x hx
section
variable (F s t a)
@[simp] theorem dSpan_univ:dSpan F (univ:Set E)= ⊤ := by
  simp [dSpan,span_range_derivation]
theorem dSpan_range:dSpan F (range a)=Submodule.span E (range (D F E∘a)) := by
  rw [dSpan,range_comp]
end
theorem le_ker_lift {V:Type*} [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] {d:Derivation F E V}:
    dSpan F s≤LinearMap.ker d.liftKaehlerDifferential↔∀x∈s,d x=0 := by
  simp only [dSpan_le,LinearMap.mem_ker,Derivation.liftKaehlerDifferential_comp_D]
variable [CharZero E]
open FieldDerivation in
theorem ai_iff_li_differential:
    AlgebraicIndependent F a↔LinearIndependent E (D F E∘a) := by
  rw [algebraicIndependent_iff_deriv,li_iff_dual]
  refine forall_congr' fun y=>⟨fun ⟨d,h⟩=>?_,fun ⟨f,h⟩=>?_⟩
  · exact ⟨d.liftKaehlerDifferential,
      fun i=>(d.liftKaehlerDifferential_comp_D (a i)).trans (h i)⟩
  exact ⟨f.compDer (D F E),h⟩
open FieldDerivation in
theorem mem_dSpan:D F E x∈dSpan F s↔x∈(adjoin F s).acl := by
  rw [mem_acl]
  constructor
  · intro hx
    refine isAlgebraic_iff_deriv_zero.mpr fun d=>?_
    have h:∀y∈s,(d.restrictScalars F) y=0 := fun y hy=>
      d.map_algebraMap ⟨y,subset_adjoin F s hy⟩
    have := le_ker_lift.mpr h hx
    rw [LinearMap.mem_ker,Derivation.liftKaehlerDifferential_comp_D] at this
    exact this
  · intro hx
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf=>?_
    exact deriv_zero_of_isAlgebraic_adjoin (D := f.compDer (D F E)) hx
      (fun _ hy=>(Submodule.mem_dualAnnihilator _).mp hf _ (D_mem_dSpan hy))
theorem dSpan_le_iff:dSpan F s≤dSpan F t↔s⊆(adjoin F t).acl := by
  rw [dSpan_le]
  simp only [mem_dSpan]
  rfl
section
variable (F s K L)
end
theorem dSpan_eq_top:dSpan F s= ⊤ ↔(adjoin F s).acl= ⊤ := by
  rw [eq_top_iff,eq_top_iff,←dSpan_univ,dSpan_le_iff]
  rfl
theorem tb_iff_li_span:
    IsTranscendenceBasis F a↔LinearIndependent E (D F E∘a)∧
      Submodule.span E (range (D F E∘a))= ⊤ := by
  rw [tb_iff,ai_iff_li_differential,←dSpan_range,dSpan_eq_top]
def kaehlerBasis (ha:IsTranscendenceBasis F a):Basis ι E Ω[E⁄F] :=
  Basis.mk (tb_iff_li_span.mp ha).1 (tb_iff_li_span.mp ha).2.ge
variable (F E) in
theorem rank_kaehler:Module.rank E Ω[E⁄F]=Algebra.trdeg F E := by
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis F E
  rw [←ht.cardinalMk_eq_trdeg]
  exact Cardinal.lift_injective (kaehlerBasis ht).mk_eq_rank.symm
end TarskiAxSupport.Fields
end
end
end
-- Module AxRank
section
namespace TarskiAx
open KaehlerDifferential
variable {ι τ C K:Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
  [Field C] [CharZero C] [Algebra C K]
theorem trdeg_of_separate
    (x y:ι→K) (t:τ→K)
    (hy:∀i,y i≠0)
    (hlin:∀m:ι→ℤ,(∃c:C,∑i,(m i:K)*x i=algebraMap C K c)→m=0)
    (hconst:∀(z:K) (c:ι→K),
      (∀d:Derivation C K K,d z=∑i,c i*((y i)⁻¹ *d (y i)-d (x i)))→
      ∃a:C,algebraMap C K a=z)
    (hsep:∀(g:τ→K) (c:ι→K),
      (∀d:Derivation C K K,∑j,g j*d (t j)=
        ∑i,c i*((y i)⁻¹ *d (y i)-d (x i)))→∀j,g j=0):
    (↑(Fintype.card ι+Fintype.card τ):Cardinal)≤Algebra.trdeg C K := by
  let ω := fun i=>(y i)⁻¹ •D C K (y i)-D C K (x i)
  let S := Submodule.span K (Set.range ω)
  let J := {f:Ω[K⁄C] →ₗ[K] K // ∀i,f (ω i)=0}
  let e:J→Derivation C K K := fun f=>linearMapEquivDerivation C K f.val
  have he (f:J) (i:ι):e f (y i)=y i*e f (x i) := by
    change f.val (D C K (y i))=y i*f.val (D C K (x i))
    have h := f.property i
    simp only [ω,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
    rw [←h,mul_inv_cancel_left₀ (hy i)]
  have hc (z:K) (hz:∀f,e f z=0):∃a:C,algebraMap C K a=z := by
    have hm:D C K z∈S := by
      by_contra h
      obtain ⟨f,hne,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
      apply hne
      apply hz (Subtype.mk f ?_)
      intro i
      rw [←Submodule.mem_bot K,←hf]
      exact ⟨ω i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    apply hconst z c
    intro d
    simpa only [ω,map_sum,map_smul,map_sub,smul_eq_mul,
      Derivation.liftKaehlerDifferential_comp_D] using congrArg d.liftKaehlerDifferential h.symm
  have hω:LinearIndependent K ω := independent e hc x y hy he hlin
  have hli:LinearIndependent K (Sum.elim ω (fun j=>D C K (t j))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    rw [Fintype.sum_sum_type] at ha
    simp only [Sum.elim_inl,Sum.elim_inr] at ha
    have ht:∀j,a (.inr j)=0 := by
      apply hsep (fun j=>a (.inr j)) (fun i=> -a (.inl i))
      intro d
      simpa only [ω,map_sum,map_smul,map_sub,smul_eq_mul,
        Derivation.liftKaehlerDifferential_comp_D,map_neg,neg_mul,Finset.sum_neg_distrib]
        using congrArg d.liftKaehlerDifferential (eq_neg_of_add_eq_zero_right ha)
    simp only [ht,zero_smul,Finset.sum_const_zero,add_zero] at ha
    rintro (i|j)
    · exact Fintype.linearIndependent_iff.mp hω (fun i=>a (.inl i)) ha i
    · exact ht j
  rw [←TarskiAxSupport.Fields.rank_kaehler,←Fintype.card_sum,←Cardinal.mk_fintype]
  exact hli.cardinal_le_rank
end TarskiAx
end
-- Module AxTaylor
section
namespace TarskiAx
noncomputable section
variable {ι C K Γ:Type} [Fintype ι] [Field C] [Field K] [CharZero K]
  [Algebra C K] [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
def tay (x:K) (n:ℕ) := ∑k∈Finset.range (n+1),x^k/(k.factorial:K)
lemma tay_deriv (d:Derivation C K K) (x:K) (n:ℕ):
    d (tay x (n+1))=tay x n*d x := by
  unfold tay
  rw [map_sum,Finset.sum_range_succ',Finset.sum_mul]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,d.map_one_eq_zero,add_zero]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [d.leibniz_div_const _ _ (d.map_natCast _),d.leibniz_pow,
    smul_eq_mul,smul_eq_mul,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul]
  have h:(↑(k+1):K)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simp only [Nat.add_sub_cancel]
  field_simp
omit [CharZero K] in
lemma Scale.shrink (H:Scale C v) {γ δ:Γ} (hγ:γ<1) (hδ:0<δ) (b:Γ):
    ∃n:ℕ,b*γ^n<δ := by
  rcases eq_or_ne b 0 with rfl|hb
  · exact ⟨0,by simpa⟩
  obtain ⟨n,hn⟩ := H.small γ (δ/b) hγ (div_pos hδ (pos_of_ne_zero hb))
  exact ⟨n,by rw [mul_comm];exact (lt_div_iff₀ (pos_of_ne_zero hb)).mp hn⟩
lemma tay_bound {χ:Weight v} {d:Derivation C K K}
    {x y:K} (hy:v y=1)
    (ht:∀n,v (y-tay x n)≤v x^(n+1))
    (n:ℕ) (ha:Good χ d x) (hb:Good χ d (y-tay x (n+1))):
    v (y⁻¹ *d y-d x)≤v x^(n+2) := by
  have hne := vne v (hy.trans_ne one_ne_zero)
  have he:y⁻¹ *d y-d x=y⁻¹ *(d (y-tay x (n+1))-(y-tay x n)*d x) := by
    rw [map_sub,tay_deriv]
    field_simp
    ring
  rw [he,map_mul,v.map_inv,hy,inv_one,one_mul]
  apply v.map_sub_le (hb.bound.trans (ht (n+1)))
  rw [map_mul,pow_succ]
  exact mul_le_mul (ht n) ha.bound zero_le zero_le
theorem small_disc (H:Scale C v) {χ:Weight v} (h:Approx C χ)
    (x y:ι→K) (hx:∀i,v (x i)<1) (hy:∀i,v (y i)=1)
    (ht:∀i n,v (y i-tay (x i) n)≤v (x i)^(n+1))
    (c:ι→K) {δ:Γ} (hδ:0<δ) (S:Finset K):
    ∃d:Derivation C K K,(∀z∈S,Good χ d z)∧
      v (∑i,c i*((y i)⁻¹ *d (y i)-d (x i)))<δ := by
  classical
  choose n hn using fun i=>H.shrink (hx i) hδ (v (c i))
  let f i := y i-tay (x i) (n i+1)
  obtain ⟨d,hd⟩ := h (S∪Finset.univ.image x∪Finset.univ.image f)
  refine ⟨d,fun z hz=>hd _ (by simp [hz]),v.map_sum_lt' hδ ?_⟩
  intro i _
  have ha := hd (x i) (by simp)
  have hb := hd (f i) (by simp)
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ zero_le) (hn i)
  exact (tay_bound (hy i) (ht i) (n i) ha hb).trans
    (pow_le_pow_of_le_one zero_le (hx i).le (Nat.le_add_right ..))
end
end TarskiAx
end
-- Module AxApprox
section
namespace TarskiAx
noncomputable section
variable {ι τ C K Γ:Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
  [Field C] [CharZero C] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]
  {v:Valuation K Γ}
omit [CharZero C] [CharZero K] in
theorem no_integral_constant (H:Scale C v) {x:ι→K}
    (hx:∀i,v (x i)<1)
    (hlin:∀m:ι→ℤ,(∑i,m i•x i)=0→m=0)
    (m:ι→ℤ) (hm:∃c:C,∑i,(m i:K)*x i=algebraMap C K c):m=0 := by
  obtain ⟨c,hc⟩ := hm
  apply hlin
  simp only [zsmul_eq_mul,hc]
  suffices c=0 by rw [this,map_zero]
  by_contra hn
  have h:v (∑i,(m i:K)*x i)<1 := by
    apply v.map_sum_lt one_ne_zero
    intro i _
    rw [map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right (H.int_le (m i)) (show 0≤v (x i) from zero_le)) (hx i)
  rw [hc,H.unit _ hn] at h
  exact h.false
omit [CharZero K] in
private theorem detect_columns (H:Scale C v)
    (t:τ→K) (ht:∀j,t j≠0)
    (hind:∀m:τ→ℤ,(∏j,v (t j)^m j)=1→m=0)
    (g:τ→K)
    (h:∀(χ:Weight v) (δ:Γ),0<δ→∃d:Derivation C K K,
      (∀j,Good χ d (t j))∧v (∑j,g j*d (t j))<δ)
    (j:τ):g j=0 := by
  classical
  by_contra hn
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i=>v (g i*t i)) ⟨j,Finset.mem_univ _⟩
  have hp:0<v (g i*t i) :=
    (vpos v (mul_ne_zero hn (ht j))).trans_le (hi j (Finset.mem_univ j))
  obtain ⟨χ,hχ,hχ'⟩ := coordinate_weight H t ht hind i
  obtain ⟨d,hd,hd'⟩ := h χ _ hp
  have he:v (d (t i))=v (t i) := by
    apply v.map_eq_of_sub_lt
    simpa only [hχ,one_mul] using hd i (ht i)
  have hgi:v (g i*d (t i))=v (g i*t i) := by rw [map_mul,he,←map_mul]
  have hsum:v (∑j,g j*d (t j))=v (g i*d (t i)) := by
    apply v.map_sum_eq_of_lt (Finset.mem_univ i)
    intro k hk
    have hki:k≠i := by simpa using hk
    have he':v (d (t k))<v (t k) := by
      simpa only [hχ' k hki,zero_mul,sub_zero] using hd k (ht k)
    rw [hgi]
    rcases eq_or_ne (g k) 0 with hk|hk
    · rw [hk,zero_mul,map_zero];exact hp
    apply lt_of_lt_of_le _ (hi k (Finset.mem_univ k))
    rw [map_mul,map_mul]
    exact mul_lt_mul_of_pos_left he' (vpos v hk)
  exact hd'.ne (hsum.trans hgi)
theorem rank_of_approx (H:Scale C v) (hE:∀χ:Weight v,Approx C χ)
    (x y:ι→K) (t:τ→K)
    (hx:∀i,v (x i)<1)
    (hy:∀i,v (y i)=1)
    (htaylor:∀i (n:ℕ),v (y i-∑k∈Finset.range (n+1),
      x i^k/(k.factorial:K))≤v (x i)^(n+1))
    (hlin:∀m:ι→ℤ,(∑i,m i•x i)=0→m=0)
    (ht:∀j,t j≠0)
    (hind:∀m:τ→ℤ,(∏j,v (t j)^m j)=1→m=0):
    (↑(Fintype.card ι+Fintype.card τ):Cardinal)≤Algebra.trdeg C K := by
  classical
  apply trdeg_of_separate x y t (fun i=>vne v ((hy i).trans_ne one_ne_zero))
    (no_integral_constant H hx hlin)
  · intro z c hz
    have h (a:C) (ha:v (z-algebraMap C K a)≠1):algebraMap C K a=z := by
      let w := z-algebraMap C K a
      by_contra hn
      have hw:w≠0 := sub_ne_zero.mpr (Ne.symm hn)
      obtain ⟨χ,hχ⟩ := detecting_weight H w hw ha
      obtain ⟨d,hd,hb⟩ := small_disc H (hE χ) x y hx hy htaylor c (vpos v hw) {w}
      have he:v (d w)=v w := by
        apply v.map_eq_of_sub_lt
        simpa only [hχ,one_mul] using hd w (by simp) hw
      rw [show d w=d z by simp [w],hz] at he
      exact hb.ne he
    by_cases hu:v z=1
    · obtain ⟨a,ha⟩ := H.residue z hu.le
      exact ⟨a,h a ha.ne⟩
    exact ⟨0,h 0 (by simpa)⟩
  · intro g c hg
    apply detect_columns H t ht hind g
    intro χ δ hδ
    obtain ⟨d,hd,hb⟩ := small_disc H (hE χ) x y hx hy htaylor c hδ (Finset.univ.image t)
    exact ⟨d,fun j=>hd _ (by simp),by rw [hg];exact hb⟩
end
end TarskiAx
end
-- Module AxValued
section
namespace TarskiAx
variable {ι τ C K Γ:Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
  [Field C] [CharZero C] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]
theorem rank_one [IsAlgClosed K] (v:Valuation K Γ) (hsurj:Function.Surjective v)
    (hunit:∀a:C,a≠0→v (algebraMap C K a)=1)
    (hres:∀z:K,v z≤1→∃a:C,v (z-algebraMap C K a)<1)
    (harch:∀z w:K,1<v z→∃n:ℕ,v w<v z^n)
    (x y:ι→K) (t:τ→K)
    (hx:∀i,v (x i)<1)
    (hy:∀i,v (y i)=1)
    (htaylor:∀i (n:ℕ),v (y i-∑k∈Finset.range (n+1),
      x i^k/(k.factorial:K))≤v (x i)^(n+1))
    (hlin:∀m:ι→ℤ,(∑i,m i•x i)=0→m=0)
    (ht:∀j,t j≠0)
    (hind:∀m:τ→ℤ,(∏j,v (t j)^m j)=1→m=0):
    (↑(Fintype.card ι+Fintype.card τ):Cardinal)≤Algebra.trdeg C K := by
  have H := scale_of_surj hsurj hunit hres harch
  exact rank_of_approx H (approximate_euler H) x y t hx hy htaylor hlin ht hind
end TarskiAx
end
-- Module Coefficient
section
noncomputable section
namespace TarskiDC.Level
open Cardinal Polynomial IntermediateField
variable {K C Γ:Type} [Field K] [Field C] [Algebra C K]
    [LinearOrderedCommGroupWithZero Γ] {v:Valuation K Γ}
theorem Base.algebraic (h:Base C v):Base (algebraicClosure C K) v := by
  letI:v.IsTrivialOn C := ⟨h⟩
  intro b hb
  change v (b:K)=1
  by_contra hn
  have ht := Valuation.transcendental_of_ne_one (v := v) C (b:K)
    (show (b:K)≠0 from fun e=>hb (Subtype.ext e)) hn
  exact ht (mem_algebraicClosure_iff.mp b.property)
theorem norm_eval [IsAlgClosed C] (h:Base C v) {z:K}
    (hz:∀c:C,v (z-algebraMap C K c)=1)
    (p:C[X]) (hp:p≠0):v (aeval z p)=1 := by
  have hl (s:Multiset C):
      v (aeval z (s.map (fun c=>X-Polynomial.C c)).prod)=1 := by
    induction s using Multiset.induction_on with
    | empty=>simp
    | @cons c s ih=>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul,ih,mul_one,
        map_sub,aeval_X,aeval_C,hz]
  conv_lhs=>rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [map_mul,map_mul,aeval_C,h p.leadingCoeff (leadingCoeff_ne_zero.mpr hp),one_mul]
  exact hl _
theorem extend_base [IsAlgClosed C] (h:Base C v) {z:K}
    (hz:∀c:C,v (z-algebraMap C K c)=1):
    Base C⟮z⟯ v∧Transcendental C z := by
  constructor
  · intro a ha
    have hne:(a:K)≠0 := fun he=>ha (Subtype.ext he)
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff C (a:K)).mp a.property
    have hp:p≠0 := by rintro rfl;simp at hpq;contradiction
    have hq:q≠0 := by rintro rfl;simp at hpq;contradiction
    change v (a:K)=1
    rw [hpq,map_div₀,norm_eval h hz p hp,norm_eval h hz q hq,div_one]
  · rintro ⟨p,hp,he⟩
    have hv := norm_eval h hz p hp
    rw [he,map_zero] at hv
    exact zero_ne_one hv
theorem trdeg_drop {z:K} (hf:Algebra.trdeg C K<ℵ₀) (hz:Transcendental C z):
    Algebra.trdeg C⟮z⟯ K<Algebra.trdeg C K := by
  have ha:0<Algebra.trdeg C C⟮z⟯ := by
    apply pos_of_ne_zero
    intro h
    have hi := trdeg_eq_zero_iff.mp h
    have hz' := hi.isAlgebraic (⟨z,mem_adjoin_simple_self C z⟩:C⟮z⟯)
    exact hz (hz'.algHom C⟮z⟯.val)
  rw [←trdeg_add_eq C C⟮z⟯] at hf ⊢
  simpa only [zero_add] using
    (add_lt_add_iff_of_right_lt_aleph0 (add_lt_aleph0_iff.mp hf).2).mpr ha
theorem trdeg_sub (C:Type) [Field C] [Algebra C K] (D:IntermediateField C K):
    Algebra.trdeg D K≤Algebra.trdeg C K := by
  rw [←trdeg_add_eq C D]
  exact le_add_self
end TarskiDC.Level
end
end
-- Module TopLevel
section
noncomputable section
namespace TarskiDC.Level
open Cardinal IntermediateField
variable {K M:Type} [Field K] [Field M] [Algebra M K] {V W:ValuationSubring K}
theorem coarsen_le (h:V≤W) {x y:K} (hv:V.valuation x≤V.valuation y):
    W.valuation x≤W.valuation y := by
  obtain ⟨a,ha⟩ := (V.valuation_le_iff _ _).mp hv
  exact (W.valuation_le_iff _ _).mpr ⟨⟨a,h a.property⟩,ha⟩
theorem coarsen_eq (h:V≤W) {x y:K} (hv:V.valuation x=V.valuation y):
    W.valuation x=W.valuation y := le_antisymm (coarsen_le h hv.le) (coarsen_le h hv.ge)
theorem refine_lt (h:V≤W) {x y:K} (hw:W.valuation x<W.valuation y):
    V.valuation x<V.valuation y := lt_of_not_ge fun hv=>hw.not_ge (coarsen_le h hv)
theorem coarsen_one (h:V≤W) {x:K} (hv:V.valuation x=1):W.valuation x=1 := by
  simpa only [map_one] using coarsen_eq (y := 1) (x := x) h (by simpa only [map_one] using hv)
theorem refine_small (h:V≤W) {x:K} (hw:W.valuation x<1):V.valuation x<1 := by
  simpa only [map_one] using refine_lt (y := 1) (x := x) h (by simpa only [map_one] using hw)
theorem Base.coarsen (h:Base M V.valuation) (hw:V≤W):Base M W.valuation :=
  fun x hx=>coarsen_one hw (h x hx)
theorem nontrivial_scale (hv:V≠ ⊤):∃z,1<V.valuation z := by
  by_contra! h
  exact hv (top_unique fun x _=>V.mem_of_valuation_le_one _ (h x))
theorem grow_if_not_top (hv:¬TopLevel V.valuation):
    ∃W:ValuationSubring K,V≤W∧W≠ ⊤ ∧
      ∃z,1<V.valuation z∧W.valuation z=1 := by
  unfold TopLevel at hv
  push Not at hv
  obtain ⟨z,w,hz,hw⟩ := hv
  let P := fun x:K=>∃n:ℕ,V.valuation x≤V.valuation z^n
  have inc (x:K) (hx:x∈V):P x :=
    ⟨0,by simpa only [pow_zero] using (V.valuation_le_one_iff x).mpr hx⟩
  let W:ValuationSubring K := {
    carrier := {x | P x}
    zero_mem' := inc 0 V.zero_mem
    one_mem' := inc 1 V.one_mem
    neg_mem' := by
      rintro x ⟨n,hn⟩
      exact ⟨n,(V.valuation.map_neg _).trans_le hn⟩
    add_mem' := by
      rintro x y ⟨m,hm⟩ ⟨n,hn⟩
      exact ⟨max m n,V.valuation.map_add_le
        (hm.trans (pow_le_pow_right₀ hz.le (le_max_left _ _)))
        (hn.trans (pow_le_pow_right₀ hz.le (le_max_right _ _)))⟩
    mul_mem' := by
      rintro x y ⟨m,hm⟩ ⟨n,hn⟩
      refine ⟨m+n,?_⟩
      rw [map_mul,pow_add]
      exact mul_le_mul hm hn zero_le zero_le
    mem_or_inv_mem' := fun x=>(V.mem_or_inv_mem x).imp (inc x) (inc x⁻¹)}
  have hle:V≤W := fun x=>inc x
  refine ⟨W,hle,?_,z,hz,?_⟩
  · intro he
    have hx:w∈W := he.symm▸ValuationSubring.mem_top w
    obtain ⟨n,hn⟩ := hx
    exact (pow_lt_pow_right₀ hz (Nat.lt_succ_self n)).not_ge ((hw (n+1)).trans hn)
  · have hne:z≠0 := by rintro rfl;simp at hz
    apply le_antisymm
    · exact (W.valuation_le_one_iff z).mpr (show z∈W from ⟨1,by simp⟩)
    · rw [W.valuation.one_le_val_iff hne,W.valuation_le_one_iff]
      exact hle ((V.valuation_le_one_iff _).mp ((V.valuation.one_le_val_iff hne).mp hz.le))
theorem residue_exists_of_min [IsAlgClosed K] [IsAlgClosed M]
    (h:Base M V.valuation) (hf:Algebra.trdeg M K<ℵ₀)
    (hmin:∀(D:IntermediateField M K),IsAlgClosed D→Base D V.valuation→
      Algebra.trdeg M K≤Algebra.trdeg D K):Coeff M V.valuation := by
  refine ⟨h,fun z hz=>?_⟩
  by_contra! hn
  have he (c:M):V.valuation (z-algebraMap M K c)=1 := by
    apply le_antisymm _ (hn c)
    apply V.valuation.map_sub_le hz
    by_cases hc:c=0
    · simp [hc]
    · exact (h c hc).le
  obtain ⟨hb,ht⟩ := extend_base h he
  let D := algebraicClosure M⟮z⟯ K
  have hcl:IsAlgClosed D := IsAlgClosure.isAlgClosed M⟮z⟯
  have hd := hmin (D.restrictScalars M) hcl hb.algebraic
  exact (trdeg_drop hf ht).not_ge (hd.trans (trdeg_sub M⟮z⟯ D))
theorem top_coefficient [IsAlgClosed K] (hv:V≠ ⊤) (h:Base M V.valuation)
    (hf:Algebra.trdeg M K<ℵ₀):
    ∃(W:ValuationSubring K) (C:IntermediateField M K),V≤W∧W≠ ⊤ ∧
      IsAlgClosed C∧Coeff C W.valuation∧TopLevel W.valuation := by
  classical
  let S:Set (ValuationSubring K×IntermediateField M K) :=
    {p | V≤p.1∧p.1≠ ⊤ ∧IsAlgClosed p.2∧Base p.2 p.1.valuation}
  have hs:S.Nonempty :=
    ⟨(V,algebraicClosure M K),le_rfl,hv,IsAlgClosure.isAlgClosed M,h.algebraic⟩
  let d := fun p:ValuationSubring K×IntermediateField M K=>Algebra.trdeg p.2 K
  let p := Function.argminOn d S hs
  let W := p.1
  let C := p.2
  obtain ⟨hw,hw',hcl,hb⟩:V≤W∧W≠ ⊤ ∧IsAlgClosed C∧Base C W.valuation :=
    Function.argminOn_mem d S hs
  have hfc:Algebra.trdeg C K<ℵ₀ := (trdeg_sub M C).trans_lt hf
  have full (U:ValuationSubring K) (hu:W≤U) (hne:U≠ ⊤):Coeff C U.valuation := by
    apply residue_exists_of_min (hb.coarsen hu) hfc
    intro D hD hbase
    exact Function.argminOn_le d S (a := (U,D.restrictScalars M)) ⟨hw.trans hu,hne,hD,hbase⟩
  refine ⟨W,C,hw,hw',hcl,full W le_rfl hw',?_⟩
  by_contra hn
  obtain ⟨U,hu,hne,z,hz,hzu⟩ := grow_if_not_top hn
  obtain ⟨c,hc⟩ := (full U hu hne).2 z hzu.le
  have hl := refine_small hu hc
  have hv':W.valuation (algebraMap C K c)≤1 := by
    by_cases h0:c=0
    · simp [h0]
    · exact (hb c h0).le
  exact hz.not_ge (by
    simpa only [sub_add_cancel] using W.valuation.map_add_le hl.le hv')
end TarskiDC.Level
end
end
-- Module ResidueMap
section
noncomputable section
namespace TarskiDC.Level
variable {K C:Type} [Field K] [Field C] [Algebra C K]
    {V W:ValuationSubring K}
theorem Base.le_one (h:Base C W.valuation) (c:C):
    W.valuation (algebraMap C K c)≤1 := by
  by_cases hc:c=0
  · simp [hc]
  · exact (h c hc).le
theorem Base.eq_of_close (h:Base C W.valuation) {x:K} {a b:C}
    (ha:W.valuation (x-algebraMap C K a)<1)
    (hb:W.valuation (x-algebraMap C K b)<1):a=b := by
  by_contra hn
  have hs := W.valuation.map_sub_lt hb ha
  rw [sub_sub_sub_cancel_left,←map_sub,h _ (sub_ne_zero.mpr hn)] at hs
  exact lt_irrefl _ hs
def project (h:Coeff C W.valuation):W →+* C := by
  choose r hr using fun x:W=>h.2 x (W.valuation_le_one x)
  refine {
    toFun := r
    map_zero' := h.1.eq_of_close (hr 0) (by simp)
    map_one' := h.1.eq_of_close (hr 1) (by simp)
    map_add' := ?_
    map_mul' := ?_
  }
  rotate_left
  · intro a b
    apply h.1.eq_of_close (hr (a+b))
    rw [map_add]
    change W.valuation ((a:K)+(b:K)-_)<1
    rw [add_sub_add_comm]
    exact W.valuation.map_add_lt (hr a) (hr b)
  · intro a b
    apply h.1.eq_of_close (hr (a*b))
    rw [map_mul]
    change W.valuation ((a:K)*(b:K)-_)<1
    rw [show (a:K)*b-algebraMap C K (r a)*algebraMap C K (r b)=
        ((a:K)-algebraMap C K (r a))*b+
          algebraMap C K (r a)*((b:K)-algebraMap C K (r b)) by ring]
    apply W.valuation.map_add_lt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (W.valuation_le_one b)) (hr a)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (h.1.le_one _)) (hr b)
theorem project_close (h:Coeff C W.valuation) (x:W):
    W.valuation ((x:K)-algebraMap C K (project h x))<1 :=
  (h.2 x (W.valuation_le_one x)).choose_spec
theorem project_zero_iff (h:Coeff C W.valuation) (x:W):
    project h x=0↔W.valuation (x:K)<1 := by
  have h' := project_close h x
  constructor
  · intro he
    simpa only [he,map_zero,sub_zero] using h'
  · intro hx
    exact h.1.eq_of_close h' (by simpa only [map_zero,sub_zero] using hx)
theorem project_le (h:Coeff C W.valuation) (hw:V≤W) (x:W):
    V.valuation (algebraMap C K (project h x))≤V.valuation (x:K) := by
  by_cases hx:W.valuation (x:K)<1
  · rw [(project_zero_iff h x).mpr hx,map_zero,map_zero]
    exact zero_le
  · have hle := refine_lt hw ((project_close h x).trans_le (not_lt.mp hx))
    have h' := V.valuation.map_sub_le (le_refl (V.valuation (x:K))) hle.le
    rwa [sub_sub_cancel] at h'
theorem project_one (h:Coeff C W.valuation) (hw:V≤W) (x:W)
    (hx:V.valuation (x:K)=1):
    V.valuation (algebraMap C K (project h x))=1 := by
  have he := refine_small hw (project_close h x)
  have h' := V.valuation.map_sub_eq_of_lt_left (he.trans_eq hx.symm)
  rwa [sub_sub_cancel,hx] at h'
def includeConst (h:Coeff C W.valuation):C →+* W :=
  { toFun := fun c=>⟨algebraMap C K c,W.mem_of_valuation_le_one _ (h.1.le_one c)⟩
    map_zero' := Subtype.ext (map_zero _)
    map_one' := Subtype.ext (map_one _)
    map_add' := fun _ _=>Subtype.ext (map_add _ _ _)
    map_mul' := fun _ _=>Subtype.ext (map_mul _ _ _)}
@[simp] theorem project_const (h:Coeff C W.valuation) (c:C):
    project h (includeConst h c)=c :=
  h.1.eq_of_close (project_close h _) (by
    change W.valuation (algebraMap C K c-algebraMap C K c)<1
    simp)
end TarskiDC.Level
end
end
-- Module TaylorTransfer
section
noncomputable section
namespace TarskiDC.Level
variable {K C:Type} [Field K] [Field C] [Algebra C K]
    {V W:ValuationSubring K}
abbrev lower (V:ValuationSubring K) (C:Type) [Field C] [Algebra C K] :=
  (V.valuation.comap (algebraMap C K)).valuationSubring
theorem lower_equiv:(V.valuation.comap (algebraMap C K)).IsEquiv (lower V C).valuation :=
  Valuation.isEquiv_valuation_valuationSubring _
theorem Taylor.coarsen {x y:K} (h:Taylor V.valuation x y) (hw:V≤W):
    Taylor W.valuation x y := by
  refine ⟨coarsen_one hw h.1,fun n=>?_⟩
  rw [←map_pow]
  apply coarsen_le hw
  rw [map_pow]
  exact h.2 n
def series (h:Coeff C W.valuation) (x:W) (n:ℕ):W :=
  ∑i∈Finset.range (n+1),x^i*includeConst h ((i.factorial:C)⁻¹)
theorem series_up (h:Coeff C W.valuation) (x:W) (n:ℕ):
    algebraMap W K (series h x n)=
      ∑i∈Finset.range (n+1),(x:K)^i/(i.factorial:K) := by
  unfold series
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow]
  change (x:K)^i*algebraMap C K ((i.factorial:C)⁻¹)=_
  rw [map_inv₀,map_natCast,div_eq_mul_inv]
theorem series_down (h:Coeff C W.valuation) (x:W) (n:ℕ):
    project h (series h x n)=
      ∑i∈Finset.range (n+1),(project h x)^i/(i.factorial:C) := by
  simp only [series,map_sum,map_mul,map_pow,project_const,div_eq_mul_inv]
theorem project_mono (h:Coeff C W.valuation) (hw:V≤W) (x y:W)
    (hle:V.valuation (x:K)≤V.valuation (y:K)):
    (lower V C).valuation (project h x)≤(lower V C).valuation (project h y) := by
  obtain ⟨a,ha⟩ := (V.valuation_le_iff _ _).mp hle
  let b:W := ⟨a,hw a.property⟩
  have hb:b*y=x := Subtype.ext ha
  apply (lower_equiv _ _).mp
  rw [←hb,map_mul,map_mul]
  apply mul_le_of_le_one_left zero_le
  exact (project_le h hw b).trans (V.valuation_le_one a)
theorem project_small (h:Coeff C W.valuation) (hw:V≤W) (x:W)
    (hx:V.valuation (x:K)<1):(lower V C).valuation (project h x)<1 := by
  apply lower_equiv.lt_one_iff_lt_one.mp
  exact (project_le h hw x).trans_lt hx
theorem project_unit (h:Coeff C W.valuation) (hw:V≤W) (x:W)
    (hx:V.valuation (x:K)=1):(lower V C).valuation (project h x)=1 := by
  apply lower_equiv.eq_one_iff_eq_one.mp
  exact project_one h hw x hx
theorem Taylor.descend (h:Coeff C W.valuation) (hw:V≤W) {x y:W}
    (ht:Taylor V.valuation (x:K) (y:K)):
    Taylor (lower V C).valuation (project h x) (project h y) := by
  refine ⟨project_unit h hw _ ht.1,fun n=>?_⟩
  have he:V.valuation (algebraMap W K (y-series h x n))≤
      V.valuation (algebraMap W K (x^(n+1))) := by
    rw [map_sub,series_up,map_pow,map_pow]
    exact ht.2 n
  have hl := project_mono h hw (y-series h x n) (x^(n+1)) he
  rwa [map_sub,series_down,map_pow,map_pow] at hl
end TarskiDC.Level
end
end
-- Module RankSplit
section
noncomputable section
namespace TarskiDC.Level
variable {K C A T:Type} [Field K] [Field C] [Algebra C K]
    {V W:ValuationSubring K} [AddCommGroup A] [AddCommGroup T]
def Inputs.bounded (u:Inputs V.valuation A) (hw:V≤W):A →ₗ[ℤ] W where
  toFun a := ⟨u.x a,hw (V.mem_of_valuation_le_one _ (u.small a).le)⟩
  map_add' _ _ := Subtype.ext (u.x.map_add _ _)
  map_smul' _ _ := Subtype.ext (u.x.map_smul _ _)
def Inputs.residue (u:Inputs V.valuation A) (hw:V≤W) (h:Coeff C W.valuation):
    A →ₗ[ℤ] C := (project h).toAddMonoidHom.toIntLinearMap.comp (u.bounded hw)
def Inputs.high (u:Inputs V.valuation A) (hw:V≤W) (h:Coeff C W.valuation):
    Inputs W.valuation (LinearMap.ker (u.residue hw h)) where
  x := u.x.comp (LinearMap.ker (u.residue hw h)).subtype
  inj := fun _ _ he=>Subtype.ext (u.inj he)
  small a := (project_zero_iff h (u.bounded hw a.val)).mp a.property
  exp a := (u.exp a.val).imp fun _ hy=>hy.coarsen hw
def Inputs.low (u:Inputs V.valuation A) (hw:V≤W) (h:Coeff C W.valuation):
    Inputs (lower V C).valuation (LinearMap.range (u.residue hw h)) where
  x := (LinearMap.range (u.residue hw h)).subtype
  inj := Subtype.val_injective
  small a := by
    obtain ⟨b,hb⟩ := a.property
    change (lower V C).valuation a.val<1
    rw [←hb]
    exact project_small h hw (u.bounded hw b) (u.small b)
  exp a := by
    obtain ⟨b,hb⟩ := a.property
    obtain ⟨y,hy⟩ := u.exp b
    let z:W := ⟨y,hw (V.mem_of_valuation_le_one _ hy.1.le)⟩
    refine ⟨project h z,?_⟩
    change Taylor _ a.val _
    rw [←hb]
    exact Taylor.descend h hw (x := u.bounded hw b) (y := z) hy
def Values.toUnits (u:Values V.valuation T) (W:ValuationSubring K):
    AddChar (LinearMap.ker (valueMap W.valuation u.t)) W where
  toFun a := ⟨u.t a,W.mem_of_valuation_le_one _
    ((valueMap_eq_zero W.valuation u.t a).mp a.property).le⟩
  map_zero_eq_one' := Subtype.ext u.t.map_zero_eq_one
  map_add_eq_mul' a b := Subtype.ext (u.t.map_add_eq_mul a b)
def Values.low (u:Values V.valuation T) (hw:V≤W) (h:Coeff C W.valuation):
    Values (lower V C).valuation (LinearMap.ker (valueMap W.valuation u.t)) where
  t := {
    toFun := fun a=>project h (u.toUnits W a)
    map_zero_eq_one' := by rw [AddChar.map_zero_eq_one,map_one]
    map_add_eq_mul' := by intros;rw [AddChar.map_add_eq_mul,map_mul]}
  sep a ha := by
    let z := u.toUnits W a
    have he:V.valuation (algebraMap C K (project h z))=1 :=
      (lower_equiv (V := V) (C := C)).eq_one_iff_eq_one.mpr ha
    have hl := refine_small hw (project_close h z)
    have hv := V.valuation.map_add_eq_of_lt_right (hl.trans_eq he.symm)
    rw [sub_add_cancel,he] at hv
    exact Subtype.ext (u.sep a.val hv)
end TarskiDC.Level
end
end
-- Module RankTower
section
noncomputable section
namespace TarskiDC.Level
open Cardinal
variable {K C M A T:Type} [Field K] [Field M] [Algebra M K]
    {V W:ValuationSubring K} [AddCommGroup A] [AddCommGroup T]
theorem rank_trivial (h:V= ⊤) (u:Inputs V.valuation A) (t:Values V.valuation T):
    Module.rank ℤ A+Module.rank ℤ T=0 := by
  have hu (x:K) (hx:x≠0):V.valuation x=1 := by
    have le (y):V.valuation y≤1 := (V.valuation_le_one_iff y).mpr (h.symm▸
      ValuationSubring.mem_top y)
    exact le_antisymm (le _) ((V.valuation.one_le_val_iff hx).mpr (le _))
  have hzero (a):u.x a=0 := by
    by_contra hne
    exact (u.small a).ne (hu _ hne)
  have ht (b:T):b=0 := t.sep b (hu _ (char_ne_zero _ _))
  have:Subsingleton A := ⟨fun a b=>u.inj ((hzero a).trans (hzero b).symm)⟩
  have:Subsingleton T := ⟨fun a b=>(ht a).trans (ht b).symm⟩
  simp
theorem Base.lower_field (h:Base M V.valuation) (C:IntermediateField M K):
    Base M (lower V C).valuation := by
  intro a ha
  apply (lower_equiv (V := V) (C := C)).eq_one_iff_eq_one.mp
  exact h a ha
theorem smaller_base (C:IntermediateField M K) (h:Base C W.valuation)
    (hw:W≠ ⊤) (hf:Algebra.trdeg M K<ℵ₀):Algebra.trdeg M C<Algebra.trdeg M K := by
  obtain ⟨z,hz⟩ := nontrivial_scale hw
  let:W.valuation.IsTrivialOn C := ⟨h⟩
  have ht := Valuation.transcendental_of_ne_one (v := W.valuation) C z
    (by rintro rfl;simp at hz) hz.ne'
  have ht':0<Algebra.trdeg C K := by
    apply pos_of_ne_zero
    intro he
    exact ht ((trdeg_eq_zero_iff.mp he).isAlgebraic z)
  rw [←trdeg_add_eq (A := K) M C] at hf ⊢
  simpa only [add_zero] using
    (add_lt_add_iff_of_left_lt_aleph0 (add_lt_aleph0_iff.mp hf).1).mpr ht'
theorem rank_tower (hb:RankOneBound) (M:Type) [Field M] [CharZero M]
    (d:Cardinal.{0}) (hf:d<ℵ₀):
    ∀{K:Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra M K],
    Algebra.trdeg M K=d→∀(V:ValuationSubring K),Base M V.valuation→
    ∀{A T:Type} [AddCommGroup A] [AddCommGroup T]
      [Module.Finite ℤ A] [Module.Finite ℤ T],
    Inputs V.valuation A→Values V.valuation T→
    Module.rank ℤ A+Module.rank ℤ T≤Algebra.trdeg M K := by
  induction d using WellFoundedLT.induction with
  | ind d ih=>
    intro K _ _ _ _ he V h A T _ _ _ _ u t
    by_cases htop:V= ⊤
    · rw [rank_trivial htop u t]
      exact zero_le
    have hk := he.trans_lt hf
    obtain ⟨W,C,hw,hne,hc,hres,harch⟩ := top_coefficient htop h hk
    have hlt := smaller_base C hres.1 hne hk
    have high := rank_top hb W.valuation_surjective hres harch (u.high hw hres) t.t
    have low := ih _ (hlt.trans_eq he) (hlt.trans hk) (K := C) rfl (lower V C)
      (h.lower_field C) (u.low hw hres) (t.low hw hres)
    rw [←trdeg_add_eq (A := K) M C,←(u.residue hw hres).rank_range_add_rank_ker,
      ←(valueMap W.valuation t.t).rank_range_add_rank_ker]
    refine le_trans ?_ (add_le_add low high)
    exact le_of_eq (by ac_rfl)
end TarskiDC.Level
end
end
-- Module AxBridge
section
namespace TarskiDC.Level
theorem closed_rank_one:RankOneBound := by
  intro ι τ C K Γ _ _ _ _ _ _ _ _ _ v hs h ht x y t hx hy
  exact TarskiAx.rank_one v hs h.1 h.2 ht x y t hx
    (fun i=>(hy i).1) (fun i=>(hy i).2)
end TarskiDC.Level
end
-- Module ExtendValuation
section
noncomputable section
namespace TarskiDC.Level
variable {K L:Type} [Field K] [Field L]
theorem extend_valuation (V:ValuationSubring K) (i:K →+* L):
    ∃W:ValuationSubring L,V.valuation.IsEquiv (W.valuation.comap i) := by
  let f := i.comp (algebraMap V K)
  obtain ⟨W,h,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  have hw (a:V):i (a:K)∈W := h a
  have hu (a:V) (he:W.valuation (i (a:K))=1):
      V.valuation (a:K)=1 := by
    apply (V.valuation_eq_one_iff a).mp
    apply IsUnit.of_map (f.codRestrict W.toSubring h)
    exact (W.valuation_eq_one_iff ⟨_,hw a⟩).mpr he
  refine ⟨W,Valuation.isEquiv_of_val_le_one ?_⟩
  intro x
  rw [V.valuation_le_one_iff,Valuation.comap_apply,W.valuation_le_one_iff]
  refine ⟨fun hx=>hw ⟨x,hx⟩,fun hx=>?_⟩
  by_contra hn
  have hi := (V.mem_or_inv_mem x).resolve_left hn
  have hv:1<V.valuation x := lt_of_not_ge (fun he=>hn (V.mem_of_valuation_le_one _ he))
  have hx0:x≠0 := by rintro rfl;simp at hv
  apply ((V.valuation.one_lt_val_iff hx0).mp hv).ne
  apply hu ⟨_,hi⟩
  refine le_antisymm ((W.valuation_le_one_iff _).mpr (hw ⟨_,hi⟩)) ?_
  change 1≤W.valuation (i x⁻¹)
  rw [map_inv₀,W.valuation.one_le_val_iff (inv_ne_zero ((map_ne_zero i).mpr hx0)),
    inv_inv,W.valuation_le_one_iff]
  exact hx
theorem Taylor.lift_field {V:ValuationSubring K} {W:ValuationSubring L}
    {i:K →+* L} (he:V.valuation.IsEquiv (W.valuation.comap i))
    {x y:K} (h:Taylor V.valuation x y):Taylor W.valuation (i x) (i y) := by
  refine ⟨he.eq_one_iff_eq_one.mp h.1,fun n=>?_⟩
  have hr := h.2 n
  rw [←map_pow] at hr
  have ht := (he _ _).mp hr
  simpa only [Valuation.comap_apply,map_sub,map_sum,map_div₀,map_pow,map_natCast] using ht
end TarskiDC.Level
end
end
-- Module RankFinite
section
noncomputable section
namespace TarskiDC.Level
open Cardinal
variable {K L ι:Type} [Field K] [Field L] [Fintype ι]
    {V:ValuationSubring K} {W:ValuationSubring L} {i:K →+* L}
def lift_inputs (he:V.valuation.IsEquiv (W.valuation.comap i))
    (a:ι→K) (hlin:∀m:ι→ℤ,(∑j,m j•a j)=0→∀j,m j=0)
    (ht:∀m:ι→ℤ,V.valuation (∑j,m j•a j)<1∧
      ∃y,Taylor V.valuation (∑j,m j•a j) y):
    Inputs W.valuation (ι→ℤ) where
  x := i.toAddMonoidHom.toIntLinearMap.comp (Fintype.linearCombination ℤ a)
  inj := by
    intro b c heq
    have hbc:Fintype.linearCombination ℤ a b=Fintype.linearCombination ℤ a c :=
      i.injective heq
    have hz:Fintype.linearCombination ℤ a (b-c)=0 := by rw [map_sub,hbc,sub_self]
    exact sub_eq_zero.mp (funext (hlin _ hz))
  small m := he.lt_one_iff_lt_one.mp (ht m).1
  exp m := by
    obtain ⟨y,hy⟩ := (ht m).2
    exact ⟨i y,hy.lift_field he⟩
def lift_values (he:V.valuation.IsEquiv (W.valuation.comap i))
    (t:ι→K) (hn:∀j,t j≠0)
    (hi:∀m:ι→ℤ,V.valuation (∏j,t j^m j)=1→∀j,m j=0):
    Values W.valuation (ι→ℤ) where
  t := {
    toFun := fun m=>i (∏j,t j^m j)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro m n
      rw [←map_mul,←Finset.prod_mul_distrib]
      refine congrArg i (Finset.prod_congr rfl fun j _=>?_)
      exact zpow_add₀ (hn j) _ _}
  sep m hm := funext (hi m (he.eq_one_iff_eq_one.mpr hm))
theorem finite_of_one (hb:RankOneBound):FiniteBound := by
  intro M K _ _ _ _ _ V h hf ι κ _ _ a t hlin ht hn hi
  obtain ⟨W,he⟩ := extend_valuation V (algebraMap K (AlgebraicClosure K))
  have hg:Base M W.valuation := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply M K (AlgebraicClosure K)]
    exact he.eq_one_iff_eq_one.mp (h c hc)
  have hd:Algebra.trdeg M (AlgebraicClosure K)=Algebra.trdeg M K := by
    rw [←trdeg_add_eq (A := AlgebraicClosure K) M K,trdeg_eq_zero (R := K)
      (A := AlgebraicClosure K),add_zero]
  have hfull := rank_tower hb M _ hf hd W hg (lift_inputs he a hlin ht)
    (lift_values he t hn hi)
  rwa [rank_fun',rank_fun',←Nat.cast_add,hd] at hfull
end TarskiDC.Level
end
end
-- Module RankMagnitude
section
noncomputable section
namespace TarskiDC.Rank
open ArchimedeanClass
variable {M N ι:Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N] [Fintype ι]
theorem hull_zero (M N:Type) [Field M] [Field N] [LinearOrder N]
    [IsOrderedRing N] [Algebra M N]:Hull M (0:N) :=
  ⟨0,by simp⟩
theorem abs_mem_field (K:IntermediateField M N) {u:N} (h:u∈K): |u| ∈K := by
  rcases le_total 0 u with hu|hu
  · rwa [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu]
    exact neg_mem h
theorem hull_abs {u:N}:Hull M |u| ↔Hull M u := by simp [Hull]
theorem hull_neg {u:N}:Hull M (-u)↔Hull M u := by simp [Hull]
def unboundedClasses (M:Type) [Field M] [Algebra M N] (x:ι→N):
    Set (ArchimedeanClass N) :=
  {r | ∃c:ι→ℤ,mk (lin x c)=r∧¬Hull M (lin x c)}
theorem finite_classes (M:Type) [Field M] [Algebra M N] (x:ι→N):
    (unboundedClasses M x).Finite := by
  classical
  let S := unboundedClasses M x
  choose w hw hu using fun r:S=>r.property
  have h:LinearIndependent ℤ w := by
    apply linearIndependent_iff'.mpr
    intro s c hc r hr
    by_contra hne
    let t := s.filter fun i=>c i≠0
    have ht:t.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,hne⟩⟩
    let a (i:S) := c i•lin x (w i)
    have ha (i) (hi:i∈t):mk (a i)=(i:ArchimedeanClass N) := by
      have hci:c i≠0 := (Finset.mem_filter.mp hi).2
      rw [show a i=(c i:N)*lin x (w i) by simp only [a,zsmul_eq_mul],
        mk_mul,mk_intCast hci,zero_add,hw]
    have hm:StrictMonoOn (mk∘a) (t:Set S) := by
      intro i hi j hj hij
      rw [Function.comp_apply,Function.comp_apply,ha i hi,ha j hj]
      exact hij
    have hz:∑i∈t,a i=0 := by
      rw [Finset.sum_subset (Finset.filter_subset _ s) ?_]
      · have he := congrArg (lin x) hc
        rw [map_sum,map_zero] at he
        simp only [map_zsmul] at he
        exact he
      · intro i hi hn
        have hci:c i=0 := by
          by_contra hci
          exact hn (Finset.mem_filter.mpr ⟨hi,hci⟩)
        simp [a,hci]
    have hh := mk_sum ht hm
    rw [hz,mk_zero,ha _ (Finset.min'_mem _ _)] at hh
    apply hu (t.min' ht)
    rw [←hw (t.min' ht),top_eq_mk_iff] at hh
    rw [hh]
    exact hull_zero M N
  exact Set.finite_coe_iff.mp h.finite
theorem slow_element (K:IntermediateField M N) {z:N} (hz:z∈K)
    (hz':¬Hull M z) {x:ι→N} (hx:∀i,x i∈K):
    ∃u:N,u∈K∧1<u∧¬Hull M u∧
      ∀c:ι→ℤ,¬Hull M (lin x c)→∃k:ℕ,u≤(k:N)* |lin x c| := by
  classical
  have hlarge (a:N) (h:¬Hull M a):1< |a| :=
    lt_of_not_ge fun h'=>h ⟨1,by simpa using h'⟩
  let S := unboundedClasses M x
  by_cases hs:S.Nonempty
  · let := (finite_classes M x).fintype
    let:Nonempty S := hs.to_subtype
    obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ
      (fun r:S=>r.val) Finset.univ_nonempty
    obtain ⟨v,hv,hu⟩ := r.property
    refine ⟨|lin x v|,abs_mem_field K (lin_mem K hx v),hlarge _ hu,
      mt hull_abs.mp hu,?_⟩
    intro c h
    have hle:mk (lin x c)≤ mk (lin x v) := by
      rw [hv]
      exact hr ⟨_,c,rfl,h⟩ (Finset.mem_univ _)
    obtain ⟨k,hk⟩ := mk_le_mk.mp hle
    exact ⟨k,by simpa only [nsmul_eq_mul] using hk⟩
  · exact ⟨|z|,abs_mem_field K hz,hlarge _ hz',mt hull_abs.mp hz',
      fun c h=>(hs ⟨_,c,rfl,h⟩).elim⟩
end TarskiDC.Rank
end
end
-- Module RankValues
section
noncomputable section
namespace TarskiDC.Rank
variable {M N ι:Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N] [Fintype ι] {e:N→N}
theorem large_product (he:ExpLaws e) {u w:N} (hu:1<u)
    (hw:0<w) (hinf:¬Hull M w)
    (hscale:∃k:ℕ,u≤(k:N)*w) (z:ℤ):
    ¬Hull M (u^z*e w) := by
  rintro ⟨a,ha⟩
  obtain ⟨k,hk⟩ := hscale
  have hlarge (b:M):algebraMap M N b<w :=
    lt_of_not_ge fun h=>hinf ⟨b,by rw [abs_of_pos hw];exact h⟩
  have hu0 := zero_lt_one.trans hu
  have hp := mul_pos (zpow_pos hu0 z) (he.pos w)
  rw [abs_of_pos hp] at ha
  have ha0:0≤algebraMap M N a := hp.le.trans ha
  have hgt (l:ℕ):algebraMap M N a*u^l<e w := by
    calc
      _≤algebraMap M N a*((k:N)*w)^l :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hk _) ha0
      _=algebraMap M N (a*(k:M)^l)*w^l := by
        rw [map_mul,map_pow,map_natCast,mul_pow,mul_assoc]
      _<w*w^l := mul_lt_mul_of_pos_right (hlarge _) (pow_pos hw l)
      _=w^(l+1) := (pow_succ' w l).symm
      _<e w := he.growth (l+1) w (by
        have h := hlarge (↑(4*(l+1)^2:ℕ))
        rw [map_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h
        exact h)
  cases z with
  | ofNat l=>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at ha
    have hle:e w≤algebraMap M N a :=
      (le_mul_of_one_le_left (he.pos w).le (one_le_pow₀ hu.le)).trans ha
    exact (show algebraMap M N a<e w by simpa using hgt 0).not_ge hle
  | negSucc l=>
    rw [zpow_negSucc,mul_comm,←div_eq_mul_inv] at ha
    exact (hgt (l+1)).not_ge ((div_le_iff₀ (pow_pos hu0 _)).mp ha)
theorem power_zero {u:N} (hu:1<u) (hinf:¬Hull M u) (z:ℤ)
    (h:Hull M (u^z)) (h':Hull M (u^z)⁻¹):z=0 := by
  have hle (k:ℤ) (hk:Hull M (u^k)):k≤0 := by
    by_contra! hp
    have hlow:u≤u^k := by
      simpa using zpow_le_zpow_right₀ hu.le (show (1:ℤ)≤k by omega)
    obtain ⟨a,ha⟩ := hk
    apply hinf
    refine ⟨a,?_⟩
    rw [abs_of_pos (zero_lt_one.trans hu)]
    exact hlow.trans ((le_abs_self _).trans ha)
  exact le_antisymm (hle _ h) (neg_nonpos.mp (hle (-z) (by rw [zpow_neg];exact h')))
theorem independent_values (he:ExpLaws e) {u:N} (hu:1<u) (hu':¬Hull M u)
    {x:ι→N} (hx:∀c:ι→ℤ,Hull M (lin x c)→∀i,c i=0)
    (hscale:∀c:ι→ℤ,¬Hull M (lin x c)→∃k:ℕ,u≤(k:N)* |lin x c|)
    (c:Option ι→ℤ) (h:Hull M (u^c none*∏i,e (x i)^c (some i)))
    (h':Hull M (u^c none*∏i,e (x i)^c (some i))⁻¹):∀j,c j=0 := by
  let b:ι→ℤ := fun i=>c (some i)
  rw [←exp_lin he x b] at h h'
  have hw:Hull M (lin x b) := by
    by_contra hinf
    obtain ⟨k,hk⟩ := hscale b hinf
    rcases lt_trichotomy 0 (lin x b) with hw|hw|hw
    · rw [abs_of_pos hw] at hk
      exact large_product he hu hw hinf ⟨k,hk⟩ _ h
    · apply hinf
      rw [←hw]
      exact hull_zero M N
    · rw [abs_of_neg hw] at hk
      have hn:¬Hull M (-lin x b) := mt hull_neg.mp hinf
      apply large_product he hu (neg_pos.mpr hw) hn ⟨k,hk⟩ (-c none)
      rwa [he.inverse,zpow_neg,←mul_inv]
  have hb := hx b hw
  have hz:lin x b=0 := by simp [lin,Fintype.linearCombination_apply,hb]
  rw [hz,he.zero,mul_one] at h h'
  rintro (_|i)
  · exact power_zero hu hu' _ h h'
  · exact hb i
theorem extra_value (he:ExpLaws e) (K:IntermediateField M N)
    {z:N} (hz:z∈K) (hz':¬Hull M z)
    {x:ι→N} (hx:∀i,x i∈K) (he':∀i,e (x i)∈K)
    (hind:∀c:ι→ℤ,Hull M (lin x c)→∀i,c i=0):
    ∃t:Option ι→N,(∀j,t j∈K)∧(∀j,t j≠0)∧
      ∀c:Option ι→ℤ,Hull M (∏j,t j^c j)→
        Hull M (∏j,t j^c j)⁻¹ →∀j,c j=0 := by
  obtain ⟨u,hmem,hu,hu',hscale⟩ := slow_element K hz hz' hx
  let t:Option ι→N := fun j=>j.elim u (fun i=>e (x i))
  refine ⟨t,?_,?_,?_⟩
  · rintro (_|i)
    · exact hmem
    · exact he' i
  · rintro (_|i)
    · exact (zero_lt_one.trans hu).ne'
    · exact (he.pos _).ne'
  · intro c
    rw [Fintype.prod_option]
    exact independent_values he hu hu' hind hscale c
end TarskiDC.Rank
end
end
-- Module RankExclusion
section
noncomputable section
namespace TarskiDC.Rank
open TarskiDC.Reg
def StandardForms (M:Type) [Field M] [LinearOrder M]
    {N:Type} [Field N] [LinearOrder N] [Algebra M N] {n:ℕ}
    (s:Fin n→Bool) (x:Fin n→N):Prop :=
  ∀(ι:Type) [Fintype ι] (b:ι→Fin n),(∀i,s (b i)=true)→
    ∀c:ι→ℤ,Hull M (lin (x∘b) c)→
      ∃r:M,Tiny M (lin (x∘b) c-algebraMap M N r)
variable {M N:Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field N] [LinearOrder N] [IsOrderedRing N] [Algebra M N] {n:ℕ} {e:N→N}
theorem escape_data (he:ExpLaws e) (e₀:M→M)
    (he₀:∀r,algebraMap M N (e₀ r)=e (algebraMap M N r))
    (s:Fin n→Bool) (P:Fin n→Poly M n) (x:Fin n→N)
    (hc:∀i,Clean s (P i))
    (hz:∀i,ev (algebraMap M N) e (P i) x=0)
    (hreg:(jac (algebraMap M N) e P x).det≠0)
    (hstd:StandardForms M s x) (hi:∃i,¬Hull M (x i)):
    let K := generated M s e x
    ∃(d m:ℕ) (a:Fin m→N) (t:Option (Fin d)→N),
      Algebra.trdeg M K≤(↑(d+m:ℕ):Cardinal)∧
      (∀i,a i∈K)∧(∀i,e (a i)∈K)∧(∀i,Tiny M (a i))∧
      (∀c:Fin m→ℤ,(∑i,c i•a i)=0→∀i,c i=0)∧
      (∀j,t j∈K)∧(∀j,t j≠0)∧
      (∀c:Option (Fin d)→ℤ,Hull M (∏j,t j^c j)→
        Hull M (∏j,t j^c j)⁻¹ →∀j,c j=0) := by
  intro K
  obtain ⟨j,hj⟩ := hi
  obtain ⟨ι,_,b,hb,hind,hdeg⟩ := regular_selection he e₀ he₀ s P x hc hz hreg
  let y := x∘b
  have hy (i):y i∈K := mem_generated M s e x (b i)
  have hey (i):e (y i)∈K := exp_mem_generated M s e x (b i) (hb i)
  obtain ⟨d,m,v,u,hcard,hv,hu,hu'⟩ := split_inputs M y
  choose r hr using fun i=>hstd ι b hb (u i) (hu i)
  let a (i:Fin m) := lin y (u i)-algebraMap M N (r i)
  have ha (i):a i∈K := sub_mem (lin_mem K hy (u i)) (K.algebraMap_mem _)
  have hea (i):e (a i)∈K := by
    unfold a
    rw [sub_eq_add_neg,he.add,he.inverse,←he₀]
    exact mul_mem (exp_lin_mem he K hey (u i)) (inv_mem (K.algebraMap_mem _))
  obtain ⟨t,ht,ht',hti⟩ := extra_value he K (mem_generated M s e x j) hj
    (x := fun i=>lin y (v i)) (fun i=>lin_mem K hy (v i))
    (fun i=>exp_lin_mem he K hey (v i)) hv
  exact ⟨d,m,a,t,by rw [hcard];exact hdeg,ha,hea,hr,
    independent_shifts y hind u hu' r,ht,ht',hti⟩
theorem regular_bounded (lower:LowerBound M N e) (he:ExpLaws e)
    (hf:StrictMono (algebraMap M N)) (e₀:M→M)
    (he₀:∀r,algebraMap M N (e₀ r)=e (algebraMap M N r))
    (s:Fin n→Bool) (P:Fin n→Poly M n) (x:Fin n→N)
    (hc:∀i,Clean s (P i))
    (hz:∀i,ev (algebraMap M N) e (P i) x=0)
    (hreg:(jac (algebraMap M N) e P x).det≠0)
    (hstd:(∃i,¬Hull M (x i))→StandardForms M s x):
    ∀i,Hull M (x i) := by
  intro i
  by_contra hi
  obtain ⟨d,m,a,t,hdeg,ha,hea,hsmall,hind,ht,ht',hti⟩ :=
    escape_data he e₀ he₀ s P x hc hz hreg (hstd ⟨i,hi⟩) ⟨i,hi⟩
  let:Algebra.EssFiniteType M (generated M s e x) := finite_generated M s e x
  have hlow := lower he hf (generated M s e x) (Fin m) (Option (Fin d))
    a t ha hea hsmall hind ht ht' hti
  have h := Nat.cast_le.mp (hlow.trans hdeg)
  rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin] at h
  omega
end TarskiDC.Rank
end
end
-- Module RankTaylor
section
noncomputable section
namespace TarskiDC.Rank
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology TarskiDC.Reg
variable {N:Type} [Field N] [LinearOrder N] [IsOrderedRing N]
def tail (e:N→N) (n:ℕ) (x:N):N :=
  e x-∑k∈Finset.range n,x^k/(k.factorial:N)
omit [LinearOrder N] [IsOrderedRing N] in
theorem tail_step (e:N→N) (n:ℕ) (x:N):
    tail e (n+1) x=tail e n x-x^n/(n.factorial:N) := by
  rw [tail,tail,Finset.sum_range_succ,sub_add_eq_sub_sub]
omit [IsOrderedRing N] in
theorem tail_zero {e:N→N} (he:ExpLaws e) (n:ℕ):tail e (n+1) 0=0 := by
  induction n with
  | zero=>simp [tail,he.zero]
  | succ n ih=>rw [tail_step,ih];simp
section Derivatives
variable [TopologicalSpace N] [OrderTopology N]
private theorem power_slope (x:N) (n:ℕ):
    ∃h:N→N,ContinuousAt h x∧h x=((n+1:ℕ):N)*x^n∧
      ∀y:N,y^(n+1)-x^(n+1)=h y*(y-x) := by
  induction n with
  | zero=>exact ⟨fun _=>1,continuousAt_const,by simp,by simp⟩
  | succ n ih=>
    obtain ⟨h,hc,hx,hs⟩ := ih
    refine ⟨fun y=>x^(n+1)+y*h y,continuousAt_const.add
      (continuousAt_id.mul hc),?_,?_⟩
    · dsimp only
      simp only [hx,Nat.cast_succ,pow_succ]
      ring
    · intro y
      rw [pow_succ y (n+1),pow_succ x (n+1),add_mul,mul_assoc y,←hs]
      ring
private theorem tail_slope {e:N→N} (he:ExpLaws e) (x:N) (n:ℕ):
    ∃h:N→N,ContinuousAt h x∧h x=tail e n x∧
      ∀y:N,tail e (n+1) y-tail e (n+1) x=h y*(y-x) := by
  induction n with
  | zero=>
    refine ⟨fun y=>Reg.slope e (y,x),?_,?_,?_⟩
    · exact (slope_cont he).continuousAt.comp (f := fun y:N=>(y,x))
        (continuousAt_id.prodMk continuousAt_const)
    · simp [Reg.slope,tail]
    · intro y
      rw [slope_diff]
      simp [tail]
  | succ n ih=>
    obtain ⟨a,ha,hax,has⟩ := ih
    obtain ⟨b,hb,hbx,hbs⟩ := power_slope x n
    refine ⟨fun y=>a y-b y/((n+1).factorial:N),ha.sub (hb.div_const _),?_,?_⟩
    · dsimp only
      rw [hax,hbx,tail_step,Nat.factorial_succ,Nat.cast_mul,
        mul_div_mul_left _ _ (by positivity:((n+1:ℕ):N)≠0)]
    · intro y
      rw [tail_step e (n+1) y,tail_step e (n+1) x,sub_sub_sub_comm,
        has,←sub_div,hbs]
      ring
theorem tail_deriv {e:N→N} (he:ExpLaws e) (x:N) (n:ℕ):
    Deriv (tail e (n+1)) x (tail e n x) := by
  obtain ⟨a,ha,hx,hs⟩ := tail_slope he x n
  rw [←hx]
  exact deriv_of_secant ha (Filter.Eventually.of_forall hs)
end Derivatives
variable [L.Structure N]
theorem tail_def (ha:Agrees N) (n:ℕ):Unary (tail (E:N→N) n) := by
  have hp (k:ℕ):Defs.Td (fun v:Fin 1→N=>(v 0)^k) := by
    induction k with
    | zero=>simpa only [pow_zero] using (Defs.const (α := Fin 1) (1:N))
    | succ k ih=>simp_rw [pow_succ];exact Defs.mul ha ih (Defs.var 0)
  have h:Defs.Td (fun v:Fin 1→N=>tail E n (v 0)) := by
    unfold tail
    apply Defs.sub ha (Defs.exp (Defs.var 0))
    refine Defs.sum ha (u := fun (v:Fin 1→N) k=>(v 0)^k/(k.factorial:N))
      (Finset.range n) ?_
    intro i
    simp only [div_eq_mul_inv]
    exact Defs.mul ha (hp i) (Defs.const _)
  exact Set.TermDefinable.definable_tupleGraph _ _ h
theorem taylor_bound (ha:Agrees N) (dc:DC N) (he:ExpLaws (E:N→N))
    (n:ℕ) (x:N) (hx: |x| ≤1):
    |E x-∑k∈Finset.range (n+1),x^k/(k.factorial:N)| ≤4* |x| ^(n+1) := by
  let:TopologicalSpace N := Preorder.topology N
  let:OrderTopology N := ⟨rfl⟩
  have h (m:ℕ):∀y:N,|y| ≤1→ |tail E m y| ≤4* |y| ^m := by
    induction m with
    | zero=>
      intro y hy
      simp only [tail,Finset.range_zero,Finset.sum_empty,sub_zero,
        abs_of_pos (he.pos y),pow_zero,mul_one]
      exact (he.inc.monotone ((le_abs_self _).trans hy)).trans he.at_one
    | succ m ih=>
      intro y hy
      by_cases hy':y=0
      · subst y
        rw [tail_zero he,abs_zero]
        positivity
      obtain ⟨z,hz,hz'⟩ := mean_zero (ScalarRules.ofDC ha dc)
        (g := tail E (m+1)) (dg := tail E m) (tail_def ha (m+1)) (tail_zero he m)
        (abs_pos.mpr hy') (fun t _=>tail_deriv he t m) y
          ⟨neg_abs_le _,le_abs_self _⟩
      have hzy: |z| ≤ |y| := abs_le.mpr hz
      rw [hz',abs_mul,pow_succ,←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((ih z (hzy.trans hy)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzy m) (by norm_num)))
        (abs_nonneg _)
  exact h (n+1) x hx
end TarskiDC.Rank
end
end
-- Module RankLower
section
noncomputable section
namespace TarskiDC.Rank
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M N:Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field N] [LinearOrder N] [IsOrderedRing N] [Algebra M N] [L.Structure N]
theorem valuation_taylor (K:IntermediateField M N) (ha:Agrees N) (dc:DC N)
    (he:ExpLaws (E:N→N)) {x y:K} (hx:Tiny M (K.val x))
    (hy:K.val y=E (K.val x)):
    Level.Taylor (ring K).valuation x y := by
  have hx': |K.val x| ≤1 := by simpa using (hx 1 one_pos).le
  have bounded (u:N) (hu: |u| ≤1):Hull M (E u) := by
    refine ⟨4,?_⟩
    rw [abs_of_pos (he.pos u),map_ofNat]
    exact (he.inc.monotone ((le_abs_self _).trans hu)).trans he.at_one
  constructor
  · apply valuation_eq_one K
    · intro h
      have hne := (he.pos (K.val x)).ne'
      apply hne
      rw [←hy,h,map_zero]
    · rw [hy]
      exact bounded _ hx'
    · rw [hy,←he.inverse]
      exact bounded _ (by rwa [abs_neg])
  · intro n
    rw [←map_pow]
    apply valuation_le_of_scale K
    rw [map_sub,hy,map_sum,map_pow,abs_pow]
    simp only [map_div₀,map_pow,map_natCast]
    exact taylor_bound ha dc he n (K.val x) hx'
theorem lower_of_finite (bound:Level.FiniteBound) (ha:Agrees N) (dc:DC N):
    LowerBound M N E := by
  intro he hf K _ ι κ _ _ a t haK heaK hsmall hind htK htne hsep
  let A (i:ι):K := ⟨a i,haK i⟩
  let T (j:κ):K := ⟨t j,htK j⟩
  have hA (c:ι→ℤ):K.val (∑i,c i•A i)=lin a c := by
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  have hT (c:κ→ℤ):K.val (∏j,T j^c j)=∏j,t j^c j := by
    rw [map_prod]
    simp only [map_zpow₀]
    rfl
  refine bound (ring K) (valuation_base K hf) (trdeg_lt_aleph0 M K) A T ?_ ?_ ?_ ?_
  · intro c hc
    apply hind c
    change lin a c=0
    rw [←hA,hc,map_zero]
  · intro c
    have hs:Tiny M (K.val (∑i,c i•A i)) := by
      rw [hA]
      exact tiny_lin hf hsmall c
    refine ⟨valuation_tiny K hf hs,⟨E (lin a c),exp_lin_mem he K heaK c⟩,
      valuation_taylor K ha dc he hs ?_⟩
    rw [hA]
    rfl
  · intro j h
    exact htne j ((congrArg K.val h).trans (map_zero K.val))
  · intro c hc
    apply hsep c
    · rw [←hT,←valuation_le_one K]
      exact hc.le
    · rw [←hT]
      exact valuation_inverse_bound K hc
end TarskiDC.Rank
end
end
-- Module RankReal
section
noncomputable section
namespace TarskiDC.Rank
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiDC.Reg ArchimedeanClass
variable {M N:Type} [Field N] [LinearOrder N] [IsOrderedRing N] {n:ℕ}
section Real
variable [Algebra ℝ N] (hf:StrictMono (algebraMap ℝ N))
include hf in
theorem hull_real {u:N} (hu:Hull ℝ u):0≤ mk u := by
  let f:ℝ →+*o N := {algebraMap ℝ N with monotone' := hf.monotone}
  obtain ⟨r,hr⟩ := hu
  have h: |u| ≤ |f r| := hr.trans (le_abs_self _)
  exact (mk_map_nonneg_of_archimedean f r).trans (mk_le_mk_of_abs h)
include hf in
theorem real_standard_forms (s:Fin n→Bool) (x:Fin n→N):StandardForms ℝ s x := by
  let f:ℝ →+*o N := {algebraMap ℝ N with monotone' := hf.monotone}
  intro ι _ b _ c h
  refine ⟨stdPart (lin (x∘b) c),?_⟩
  intro r hr
  exact lt_of_pos_of_archimedean f (by
    rw [mk_abs]
    exact mk_sub_stdPart_pos f (hull_real hf h)) hr
end Real
variable [L.Structure N]
theorem bounded_of_finite [Field M] [LinearOrder M] [IsOrderedRing M] [Algebra M N]
    (bound:Level.FiniteBound) (ha:Agrees N) (hn:N⊨dcTheory)
    (hf:StrictMono (algebraMap M N)) (e₀:M→M)
    (he₀:∀r,algebraMap M N (e₀ r)=E (algebraMap M N r))
    (s:Fin n→Bool) (P:Fin n→Poly M n) (x:Fin n→N)
    (hc:∀i,Clean s (P i))
    (hz:∀i,ev (algebraMap M N) E (P i) x=0)
    (hreg:(jac (algebraMap M N) E P x).det≠0)
    (hstd:(∃i,¬Hull M (x i))→StandardForms M s x):
    ∀i,Hull M (x i) := by
  have he := exp_laws ha (dc_model hn).1.1
  have dc := (dc_model hn).2
  exact regular_bounded (lower_of_finite bound ha dc) he hf e₀ he₀ s P x hc hz hreg hstd
theorem regular_finite (bound:Level.FiniteBound):RegularFinite := by
  intro N _ _ _ _ ha hn f hf he n x hx i
  let:Algebra ℝ N := f.toAlgebra
  have hf':StrictMono (algebraMap ℝ N) := hf
  obtain ⟨P,hz,hreg⟩ := hx
  apply hull_real hf'
  exact bounded_of_finite bound ha hn hf' Real.exp he (fun _=>true) P x
    (fun _=>clean_all _) hz hreg (fun _=>real_standard_forms hf' _ x) i
theorem no_escape (bound:Level.FiniteBound):NoEscape :=
  regular_no_escape (regular_finite bound)
end TarskiDC.Rank
end
end
-- Module RealReflection
section
namespace TarskiDC
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
theorem Level.finite_bound:Level.FiniteBound :=
  Level.finite_of_one Level.closed_rank_one
theorem no_escape:NoEscape := Rank.no_escape Level.finite_bound
end TarskiDC
end
-- Module SlotInduction
section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
def BoundsStep:Prop := ∀{l:ℕ},0<l→Below l→BoundedAt l
def DescentStep:Prop := ∀{l:ℕ},0<l→Below l→BoundedAt l→Below (l+1)
theorem below_all (hb:BoundsStep) (hd:DescentStep) (l:ℕ):Below (l+1) := by
  induction l with
  | zero=>exact below_one
  | succ l ih=>
    have hl:0<l+1 := Nat.succ_pos l
    apply @hd (l+1) hl
    · exact ih
    · apply @hb (l+1) hl
      exact ih
theorem range_of_steps (hb:BoundsStep) (hd:DescentStep):RegularRange := by
  intro M K _ _ _ _ _ _ _ _ a b hm hn f hf he n x hx
  let s:Fin n→Bool := fun _=>true
  apply below_all hb hd (slots s) (f := f) ⟨a,b,hm,hn,hf,he⟩ s (Nat.lt_succ_self _) x
  obtain ⟨P,hz,hr⟩ := hx
  exact ⟨P,fun i=>clean_all (P i),hz,hr⟩
end TarskiDC.Reg.Signed
end
-- Module RadialCore
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
open scoped Topology
variable {M K:Type} [Field M] [Field K] {n:ℕ}
    (f:M →+* K) (P:Fin n→Poly M n) (k:Fin n)
def radial (P:Fin n→Poly M n) (k:Fin n):Poly M n := D P k sizePoly
variable [L.Structure K] [LinearOrder K] [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K]
def PathIn (S:Set (Fin n→K)) (x:Fin n→K):Prop :=
  ∃γ:K→Fin n→K,γ 0=x∧ContinuousAt γ 0∧(∀i,Unary (fun t=>γ t i))∧
    ∀ᶠ t in 𝓝 (0:K),γ t∈S∧γ t k=x k+t∧
      Deriv (fun u=>size (γ u)) t
        (ev f E (radial P k) (γ t)/(jac f E P (γ t)).det)
theorem system_path (ha:Agrees K) (dc:DC K) (hE:ExpLaws (E:K→K))
    (hk:P k=X (.inl k)) {m:ℕ} (q:Fin m→Poly M n) (c:Fin m→Fin m→Poly M n)
    (he:∀i x,ev f E (D P k (q i)) x=∑j,ev f E (c i j) x*ev f E (q j) x)
    (a:Fin n→K) (hq:∀i,ev f E (q i) a=0) (hreg:(jac f E P a).det≠0):
    PathIn f P k {x | ∀i,ev f E (q i) x=0} a := by
  obtain ⟨γ,h0,hc,hg,hpath⟩ := implicit_curve f ha dc hE n P k a hk hreg
  let u (i:Fin m) (t:K) := ev f E (q i) (γ t)
  let B (i j:Fin m) (t:K) := ev f E (c i j) (γ t)/(jac f E P (γ t)).det
  have hud:∀i,Unary (u i) := fun i=>ev_path_def f ha γ hg (q i)
  have hu0 (i):u i 0=0 := by rw [show u i 0=ev f E (q i) (γ 0) from rfl,h0,hq]
  have hB (i j):ContinuousAt (B i j) 0 :=
    ((ev_cont f E (exp_cont hE) _).continuousAt.comp hc).div
      ((jac_cont f (exp_cont hE) P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hu: ∀ᶠ t in 𝓝 (0:K),∀i,Deriv (u i) t (∑j,B i j t*u j t) := by
    filter_upwards [hpath] with t ht
    intro i
    have h := ht.2 (q i)
    rw [he,Finset.sum_div] at h
    have e:(∑j,B i j t*u j t)=
        ∑j,(ev f E (c i j) (γ t)*ev f E (q j) (γ t))/(jac f E P (γ t)).det := by
      apply Finset.sum_congr rfl
      intro j _
      unfold B u
      ring
    rw [e]
    exact h
  refine ⟨γ,h0,hc,hg,?_⟩
  filter_upwards [linear_zero ha dc (ScalarRules.ofDC ha dc) u B hud hu0 hB hu,hpath] with t ht hp
  refine ⟨ht,hp.1,?_⟩
  simpa only [ev_size,radial] using hp.2 (sizePoly:Poly M n)
theorem invariant_locus (ha:Agrees K) (dc:DC K) (hE:ExpLaws (E:K→K))
    {s:Fin n→Bool} (hP:∀i,Clean s (P i)) (hk:P k=X (.inl k))
    (hr:∀y∈curve f E P k,(jac f E P y).det≠0)
    {x:Fin n→K} (hx:x∈curve f E P k) (hn:¬RegularOn f E s x):
    ∃S:Set (Fin n→K),x∈S∧(Set.univ:Set K).Definable L S∧IsClosed S∧
      S⊆curve f E P k∧(∀a∈S,PathIn f P k S a)∧
      ∀a∈S,∀p,Clean s p→ev f E p x=0→ev f E p a=0 := by
  have htan:∀p,Clean s p→ev f E p x=0→ev f E (D P k p) x=0 := by
    intro p hp he
    by_contra hc
    exact hn (replace_regular f E P k hP hx hp he hc)
  obtain ⟨m,q,c,hq,he,hrep⟩ := masked_ideal s f E P k x hP htan
  let S:Set (Fin n→K) := {y | ∀i,ev f E (q i) y=0}
  have hs:S⊆curve f E P k := fun y hy i hi=>hrep y hy _ (hP i) (hx i hi)
  refine ⟨S,hq,?_,?_,hs,?_,hrep⟩
  · apply Defs.allIdx
    intro i
    exact defeq_term ha (ev_term f ha (q i) id) (Defs.const 0)
  · simp only [S,Set.ofPred_forall]
    exact isClosed_iInter fun i=>isClosed_eq (ev_cont f E (exp_cont hE) _) continuous_const
  · intro a h
    exact system_path f P k ha dc hE hk q c he a h (hr a (hs h))
end TarskiDC.Reg.Signed
end
end
-- Module RadialCritical
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
open scoped Topology
variable {M K:Type} [Field M] [Field K] {n:ℕ}
    (f:M →+* K) (P:Fin n→Poly M n) (k:Fin n)
    [L.Structure K] [LinearOrder K] [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K]
    (ha:Agrees K) (dc:DC K) (hE:ExpLaws (E:K→K))
    {s:Fin n→Bool} (hP:∀i,Clean s (P i)) (hk:P k=X (.inl k))
    (hr:∀y∈curve f E P k,(jac f E P y).det≠0)
include ha dc hE hP hk hr
theorem radial_regular {x:Fin n→K} (hx:x∈curve f E P k)
    (hc:ev f E (radial P k) x=0):RegularOn f E s x := by
  by_contra hn
  obtain ⟨S,hxS,hd,hcl,_,hpath,hrel⟩ :=
    invariant_locus f P k ha dc hE hP hk hr hx hn
  have hrad (y) (hy:y∈S):ev f E (radial P k) y=0 :=
    hrel y hy _ (clean_D s hP k (clean_size s)) hc
  let T:Set (Fin n→K) := {y | y∈S∧size y=size x}
  have ht:CompactData T := by
    exact ⟨hd.inter (defeq_term ha (size_term ha) (Defs.const (size x))),
      hcl.inter (isClosed_eq size_cont continuous_const),fun _=> -(size x+1),
      fun _=>size x+1,fun _ hy=>size_box hy.2.le⟩
  obtain ⟨a,haT,hmax⟩ := max_coord k ha dc ht ⟨x,hxS,rfl⟩
  obtain ⟨γ,h0,_,hg,hγ⟩ := hpath a haT.1
  obtain ⟨r,hp,hall⟩ := symm_interval hγ
  have hdef:Unary (fun t=>size (γ t)) := by
    simpa only [ev_size] using ev_path_def f ha γ hg (sizePoly:Poly M n)
  have hflat (t) (ht:t∈Set.Icc 0 r):Deriv (fun u=>size (γ u)) t 0 := by
    obtain ⟨htS,_,htd⟩ := hall t ⟨(neg_nonpos.mpr hp.le).trans ht.1,ht.2⟩
    rwa [hrad _ htS,zero_div] at htd
  obtain ⟨_,_,he⟩ := mvt (g := fun t=>size (γ t)) (dg := fun _=>0)
    ha dc hdef hp hflat
  rw [zero_mul,sub_eq_zero,h0] at he
  obtain ⟨hrS,hk',_⟩ := hall r ⟨(neg_nonpos.mpr hp.le).trans hp.le,le_rfl⟩
  have hle := hmax (γ r) ⟨hrS,he.trans haT.2⟩
  rw [hk'] at hle
  exact (lt_add_of_pos_right _ hp).not_ge hle
theorem regular_off_critical_values {g:Poly M n} (hg:Clean s g)
    (havoid:∀y∈curve f E P k,ev f E g y=0→ev f E (radial P k) y≠0)
    {x:Fin n→K} (hx:x∈curve f E P k) (hz:ev f E g x=0):
    RegularOn f E s x := by
  by_contra hn
  obtain ⟨S,hxS,hd,hcl,hsub,hpath,hrel⟩ :=
    invariant_locus f P k ha dc hE hP hk hr hx hn
  let T:Set (Fin n→K) := {y | y∈S∧size y≤ size x}
  have ht:CompactData T :=
    ⟨hd.inter (Defs.le ha (size_term ha) (Defs.const (size x))),
      hcl.inter (isClosed_le size_cont continuous_const),fun _=> -(size x+1),
      fun _=>size x+1,fun _ hy=>size_box hy.2⟩
  obtain ⟨htd,htc,_,_,htbox⟩ := ht
  obtain ⟨a,haT,hmin⟩ := Extreme.minimum ha dc htbox ⟨x,hxS,le_rfl⟩ htd htc
    (Set.TermDefinable.definable_tupleGraph _ _ (size_term ha)) size_cont.continuousOn
  have low (y) (hy:y∈S):size a≤ size y := by
    rcases le_total (size y) (size x) with h|h
    · exact hmin y ⟨hy,h⟩
    · exact haT.2.trans h
  obtain ⟨γ,h0,_,_,hγ⟩ := hpath a haT.1
  have hm:IsLocalMin (fun t=>size (γ t)) 0 := by
    change ∀ᶠ t in 𝓝 (0:K),size (γ 0)≤ size (γ t)
    rw [h0]
    exact hγ.mono fun _ h=>low _ h.1
  have he := hγ.self_of_nhds.2.2.zero_of_min hm
  rw [h0] at he
  exact havoid _ (hsub haT.1) (hrel a haT.1 g hg hz)
    ((div_eq_zero_iff.mp he).resolve_right (hr _ (hsub haT.1)))
end TarskiDC.Reg.Signed
end
end
-- Module SignedFinite
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
variable {M K:Type} [Field M] [Field K] {n:ℕ}
theorem map_clean (f:M →+* K) (s:Fin n→Bool) {p:Poly M n} (hp:Clean s p):
    Clean s (MvPolynomial.map f p) := by
  have h (q:Poly M n):prune s (MvPolynomial.map f q)=MvPolynomial.map f (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a=>simp
    | add p q hp hq=>simp [hp,hq]
    | mul_X p i hp=>
      cases i with
      | inl i=>simp [hp]
      | inr i=>cases h:s i<;>simp [hp,h]
  rw [Clean,h,show prune s p=p from hp]
theorem ev_map (f:M →+* K) (d:K→K) (p:Poly M n) (x:Fin n→K):
    ev (RingHom.id K) d (MvPolynomial.map f p) x=ev f d p x := by
  simp [ev]
theorem jac_map (f:M →+* K) (d:K→K) (P:Fin n→Poly M n) (x:Fin n→K):
    jac (RingHom.id K) d (fun i=>MvPolynomial.map f (P i)) x=jac f d P x := by
  ext i j
  simp [jac,grad,pderiv_map,ev_map]
variable [L.Structure K] [LinearOrder K] [IsOrderedRing K]
theorem rep_iff (x y:ℕ→K):
    rep x=rep y↔ ∀ᶠ j in U.toFilter,x j=y j := by
  constructor
  · exact fun e=>Quotient.exact e
  · exact fun e=>Quotient.sound e
theorem rep_fun2 (p:L.Functions 2) (x y:ℕ→K):
    Structure.funMap (L := L) p ![rep x,rep y]=
    rep (fun i=>Structure.funMap (L := L) p ![x i,y i]) := by
  let v:Fin 2→ℕ→K := ![x,y]
  have hl:(fun i=>rep (v i))=![rep x,rep y] := by funext j;fin_cases j<;>rfl
  have hr (s:ℕ):(fun i=>v i s)=![x s,y s] := by funext j;fin_cases j<;>rfl
  have h:Structure.funMap (L := L) p (fun i=>rep (v i))=
      rep (fun j=>Structure.funMap (L := L) p (fun i=>v i j)) :=
    Ultraproduct.funMap_cast (M := fun _:ℕ=>K) (u := U) p v
  simpa only [hl,hr] using h
section
variable [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]
theorem rep_add (a:Agrees K) (b:Agrees (Up K)) (x y:ℕ→K):
    rep x+rep y=rep (fun i=>x i+y i) := by
  simp only [←a.add,←b.add,plus,rep_fun2]
theorem rep_mul (a:Agrees K) (b:Agrees (Up K)) (x y:ℕ→K):
    rep x*rep y=rep (fun i=>x i*y i) := by
  simp only [←a.mul,←b.mul,times,rep_fun2]
theorem rep_eval (a:Agrees K) (b:Agrees (Up K)) (x:ℕ→Fin n→K) (p:Poly K n):
    ev (diagonal a b) E p (fun i=>rep (fun j=>x j i))=
      rep (fun j=>ev (RingHom.id K) E p (x j)) := by
  induction p using MvPolynomial.induction_on with
  | C c=>simp only [ev,eval₂_C,RingHom.id_apply];rfl
  | add p q hp hq=>
    unfold ev at*
    simp only [eval₂_add,hp,hq,rep_add a b]
  | mul_X p i hp=>
    unfold ev at*
    simp only [eval₂_mul,eval₂_X,hp]
    cases i<;>simp only [graph,Sum.elim_inl,Sum.elim_inr,id_eq,Function.comp_apply,
      rep_exp,rep_mul a b]
theorem no_fresh (a:Agrees K) (b:Agrees (Up K)) (x:ℕ→Fin n→K)
    (hi:Function.Injective x):¬∃y,diagonal a b∘y=(fun i=>rep (fun j=>x j i)) := by
  rintro ⟨y,h⟩
  have ha: ∀ᶠ j in U.toFilter,∀i,y i=x j i :=
    eventually_all.mpr fun i=>(rep_iff _ _).mp (congrFun h i)
  obtain ⟨j,hj⟩ := ha.exists
  obtain ⟨k,hk,hgt⟩ := (ha.and ((eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact hgt.ne (hi ((funext hj).symm.trans (funext hk)))
def roots (P:Fin n→Poly K n):Set (Fin n→K) :=
  {x | (∀i,ev (RingHom.id K) E (P i) x=0)∧(jac (RingHom.id K) E P x).det≠0}
theorem finite_of_diag (a:Agrees K) (b:Agrees (Up K)) {s:Fin n→Bool}
    (hd:Descends (diagonal a b) E s) (P:Fin n→Poly K n) (hP:∀i,Clean s (P i)):
    (roots P).Finite := by
  by_contra hn
  haveI:Infinite ↥(roots P) := Set.infinite_coe_iff.mpr hn
  let X := Infinite.natEmbedding ↥(roots P)
  let x := fun j=>(X j).val
  have hi:Function.Injective x := fun _ _ h=>X.injective (Subtype.ext h)
  apply no_fresh a b x hi
  apply hd
  refine ⟨P,hP,?_,?_⟩
  · intro i
    rw [rep_eval,←map_zero (diagonal a b)]
    exact (rep_iff _ _).mpr (Eventually.of_forall fun j=>(X j).property.1 i)
  · rw [←ev_detPoly,rep_eval,←map_zero (diagonal a b)]
    intro he
    obtain ⟨j,hj⟩ := ((rep_iff _ _).mp he).exists
    exact (X j).property.2 ((ev_detPoly _ _ _ _).symm.trans hj)
end
variable [L.Structure M] [LinearOrder M] [IsOrderedRing M] {f:M →+* K} {l:ℕ}
theorem finite_roots (h:Pair f) (ih:Below l) {s:Fin n→Bool} (hs:slots s<l)
    (P:Fin n→Poly K n) (hP:∀i,Clean s (P i)):
    (roots P).Finite := by
  obtain ⟨g,p,j,a,_⟩ := field_exists (Theory.model_union_iff.mp h.up).1
  exact finite_of_diag h.b a (ih (h.diag a) s hs) P hP
theorem finite_fiber (h:Pair f) (ih:Below l) {s:Fin n→Bool} (hs:slots s<l)
    {P:Fin n→Poly M n} (hP:∀i,Clean s (P i)) {k:Fin n} (hk:P k=X (.inl k))
    (hr:∀x∈curve f E P k,(jac f E P x).det≠0) (t:K):
    (fiber (curve f E P k) k t).Finite := by
  let Q := fun i=>MvPolynomial.map f (P i)
  have hQ (i):Clean s (Q i) := map_clean f s (hP i)
  let g:Poly K n := X (.inl k)-C t
  have hg:Clean s g := by simp [Clean,g]
  apply (finite_roots h ih hs _ (clean_update s hQ k hg)).subset
  rintro x ⟨hx,ht⟩
  constructor
  · intro i
    by_cases hi:i=k
    · subst i
      simp [g,ev,graph,ht]
    · rw [Function.update_of_ne hi]
      exact (ev_map f E (P i) x).trans (hx i hi)
  · have heq:jac (RingHom.id K) E (Function.update Q k g) x=
        jac (RingHom.id K) E Q x := by
      ext i j
      by_cases hi:i=k
      · subst i;simp [jac,grad,hk,Q,g]
      · simp [jac,Function.update_of_ne hi]
    rw [heq,jac_map]
    exact hr x hx
end TarskiDC.Reg.Signed
end
end
-- Module SignedSections
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
variable {M K:Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f:M →+* K} {n l:ℕ}
def repVec (x:ℕ→Fin n→K):Fin n→Up K := fun i=>rep (fun j=>x j i)
theorem finite_of_up (h:Pair f) (ih:Below l) {s:Fin n→Bool} (hs:slots s<l)
    (S:Set (Fin n→K))
    (hr:∀[Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]
      (a:Agrees (Up K)) (x:ℕ→Fin n→K),(∀j,x j∈S)→
       RegularOn (diagonal h.b a) E s (repVec x)):
    S.Finite := by
  by_contra hn
  have:Infinite ↥S := Set.infinite_coe_iff.mpr hn
  let X := Infinite.natEmbedding ↥S
  let x := fun j=>(X j).val
  have hi:Function.Injective x := fun _ _ h=>X.injective (Subtype.ext h)
  obtain ⟨g,p,j,a,_⟩ := field_exists (Theory.model_union_iff.mp h.up).1
  exact no_fresh h.b a x hi (ih (h.diag a) s hs _ (hr a x (fun j=>(X j).property)))
section
variable [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]
    (h:Pair f) (a:Agrees (Up K))
theorem rep_ev_map (x:ℕ→Fin n→K) (p:Poly M n):
    ev (diagonal h.b a) E (MvPolynomial.map f p) (repVec x)=
      rep (fun j=>ev f E p (x j)) := by
  unfold repVec;rw [rep_eval]
  simp_rw [ev_map]
theorem rep_ev_iff (x:ℕ→Fin n→K) (p:Poly M n):
    ev (diagonal h.b a) E (MvPolynomial.map f p) (repVec x)=0↔
      ∀ᶠ j in U.toFilter,ev f E p (x j)=0 := by
  rw [rep_ev_map h a,←map_zero (diagonal h.b a)]
  exact rep_iff _ _
theorem rep_curve_iff (x:ℕ→Fin n→K) (P:Fin n→Poly M n) (k:Fin n):
    repVec x∈curve (diagonal h.b a) E (fun i=>MvPolynomial.map f (P i)) k↔
      ∀ᶠ j in U.toFilter,x j∈curve f E P k := by
  constructor
  · intro hy
    apply eventually_all.mpr
    intro i
    by_cases hi:i=k
    · exact Eventually.of_forall fun _ hn=>(hn hi).elim
    exact ((rep_ev_iff h a x (P i)).mp (hy i hi)).mono fun _ he _=>he
  · intro hy i hi
    exact (rep_ev_iff h a x (P i)).mpr (hy.mono fun _ hx=>hx i hi)
theorem rep_regular {P:Fin n→Poly M n} {k:Fin n}
    (hr:∀x∈curve f E P k,(jac f E P x).det≠0):
    ∀z∈curve (diagonal h.b a) E (fun i=>MvPolynomial.map f (P i)) k,
      (jac (diagonal h.b a) E (fun i=>MvPolynomial.map f (P i)) z).det≠0 := by
  intro z hz hn
  choose y hy using fun i=>Quotient.exists_rep (z i)
  let x:ℕ→Fin n→K := fun j i=>y i j
  have heq:repVec x=z := funext hy
  rw [←heq] at hz hn
  have hc := (rep_curve_iff h a x P k).mp hz
  unfold repVec at hn;rw [←ev_detPoly,rep_eval,←map_zero (diagonal h.b a)] at hn
  obtain ⟨j,hj,hj'⟩ := (hc.and ((rep_iff _ _).mp hn)).exists
  rw [ev_detPoly,jac_map] at hj'
  exact hr _ hj hj'
end
theorem finite_level (h:Pair f) (ih:Below l) {s:Fin n→Bool} (hs:slots s<l)
    {P:Fin n→Poly M n} (hP:∀i,Clean s (P i)) {k:Fin n} (hk:P k=X (.inl k))
    (hr:∀x∈curve f E P k,(jac f E P x).det≠0) (t:K):
    {x | x∈curve f E P k∧size x=t}.Finite := by
  apply finite_of_up h ih hs
  intro g o i a x hx
  let:TopologicalSpace (Up K) := Preorder.topology _
  let:OrderTopology (Up K) := ⟨rfl⟩
  have hp := h.diag a
  have hx' := (rep_curve_iff h a x P k).mpr (Eventually.of_forall fun j=>(hx j).1)
  have hlev:size (repVec x)=diagonal h.b a t := by
    unfold repVec;rw [←ev_size (diagonal h.b a) E,rep_eval]
    simp_rw [ev_size]
    exact (rep_iff _ _).mpr (Eventually.of_forall fun j=>(hx j).2)
  exact level_regular _ _ _ a hp.dk hp.laws (fun i=>map_clean f s (hP i))
    (by simp [hk]) (rep_regular h a hr) hx' hlev
end TarskiDC.Reg.Signed
end
end
-- Module RadialFinite
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
variable {M K:Type} [Field M] [Field K] {n l:ℕ}
theorem map_radial (f:M →+* K) (P:Fin n→Poly M n) (k:Fin n):
    MvPolynomial.map f (radial P k)=radial (fun i=>MvPolynomial.map f (P i)) k := by
  unfold radial D detPoly
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  have hv:MvPolynomial.map f (Function.update P k sizePoly i)=
      Function.update (fun i=>MvPolynomial.map f (P i)) k sizePoly i := by
    by_cases h:i=k
    · simp [h,sizePoly,map_sum]
    · simp [h]
  change MvPolynomial.map f (gradPoly (Function.update P k sizePoly i) j)=
    gradPoly (Function.update (fun i=>MvPolynomial.map f (P i)) k sizePoly i) j
  simp only [gradPoly,map_add,map_mul,map_X,←pderiv_map,hv]
variable [L.Structure M] [L.Structure K] [LinearOrder M] [IsOrderedRing M]
    [LinearOrder K] [IsOrderedRing K] {f:M →+* K}
theorem bounded_by_lower (h:Pair f) {S:Set (Fin n→K)} (hs:S.Finite)
    (hd:∀y∈S,∃x,f∘x=y):
    ∃b:M,∀y∈S,size y≤f b := by
  obtain ⟨b,hb⟩ := ((hs.image size).preimage h.mono.injective.injOn).bddAbove
  refine ⟨b,fun y hy=>?_⟩
  obtain ⟨x,rfl⟩ := hd y hy
  have he:size (f∘x)=f (size x) := by simp [size,map_sum]
  rw [he]
  exact h.mono.monotone (hb (show size x∈f ⁻¹' (size '' S) from ⟨_,hy,he⟩))
variable (h:Pair f) (ih:Below l) {s:Fin n→Bool} (hs:slots s<l)
    {P:Fin n→Poly M n} (hP:∀i,Clean s (P i)) {k:Fin n} (hk:P k=X (.inl k))
    (hr:∀x∈curve f E P k,(jac f E P x).det≠0)
include h ih hs hP hk hr
theorem finite_radial:
    {x | x∈curve f E P k∧ev f E (radial P k) x=0}.Finite := by
  apply finite_of_up h ih hs
  intro g o i a x hx
  let:TopologicalSpace (Up K) := Preorder.topology _
  let:OrderTopology (Up K) := ⟨rfl⟩
  have hp := h.diag a
  have hx' := (rep_curve_iff h a x P k).mpr (Eventually.of_forall fun j=>(hx j).1)
  have he := (rep_ev_iff h a x (radial P k)).mpr (Eventually.of_forall fun j=>(hx j).2)
  rw [map_radial] at he
  exact radial_regular _ _ _ a hp.dk hp.laws (fun i=>map_clean f s (hP i))
    (by simp [hk]) (rep_regular h a hr) hx' he
theorem finite_off_critical_values {g:Poly M n} (hg:Clean s g)
    (havoid:∀y∈curve f E P k,ev f E g y=0→ev f E (radial P k) y≠0):
    {x | x∈curve f E P k∧ev f E g x=0}.Finite := by
  apply finite_of_up h ih hs
  intro b o i a x hx
  let:TopologicalSpace (Up K) := Preorder.topology _
  let:OrderTopology (Up K) := ⟨rfl⟩
  have hp := h.diag a
  have hx' := (rep_curve_iff h a x P k).mpr (Eventually.of_forall fun j=>(hx j).1)
  have he := (rep_ev_iff h a x g).mpr (Eventually.of_forall fun j=>(hx j).2)
  refine regular_off_critical_values _ _ _ a hp.dk hp.laws (fun i=>map_clean f s (hP i))
    (by simp [hk]) (rep_regular h a hr) (map_clean f s hg) ?_ hx' he
  intro y hy hz hc
  choose v hv using fun i=>Quotient.exists_rep (y i)
  let u:ℕ→Fin n→K := fun j i=>v i j
  have hu:repVec u=y := funext hv
  rw [←hu] at hy hz hc
  rw [←map_radial] at hc
  obtain ⟨j,hj,hz',hc'⟩ := (((rep_curve_iff h a u P k).mp hy).and
    (((rep_ev_iff h a u g).mp hz).and ((rep_ev_iff h a u (radial P k)).mp hc))).exists
  exact havoid _ hj hz' hc'
theorem radial_bounds {g:Poly M n} (hg:Clean s g):
    ∃(A:Set M) (b:M),A.Finite∧
      (∀y∈curve f E P k,ev f E (radial P k) y=0→size y≤f b)∧
      ∀r∉A,∃c:M,∀y∈curve f E P k,ev f E g y=f r→size y≤f c := by
  let:TopologicalSpace K := Preorder.topology _
  let:OrderTopology K := ⟨rfl⟩
  let S := {x | x∈curve f E P k∧ev f E (radial P k) x=0}
  have hS:S.Finite := finite_radial h ih hs hP hk hr
  obtain ⟨b,hb⟩ := bounded_by_lower h hS fun y hy=>
    ih h s hs y (radial_regular f P k h.b h.dk h.laws hP hk hr hy.1 hy.2)
  let A := f ⁻¹' (ev f E g '' S)
  refine ⟨A,b,(hS.image _).preimage h.mono.injective.injOn,
    fun y hy he=>hb y ⟨hy,he⟩,?_⟩
  intro r hr'
  let p := g-C r
  have hp:Clean s p := by rw [Clean,show p=g-C r from rfl,map_sub,prune_C,
    show prune s g=g from hg]
  have he (y):ev f E p y=0↔ev f E g y=f r := by simp [p,ev,sub_eq_zero]
  have havoid:∀y∈curve f E P k,ev f E p y=0→ev f E (radial P k) y≠0 :=
    fun y hy hz hc=>hr' ⟨y,⟨hy,hc⟩,(he y).mp hz⟩
  have hfin := finite_off_critical_values h ih hs hP hk hr hp havoid
  obtain ⟨c,hc⟩ := bounded_by_lower h hfin fun y hy=>
    ih h s hs y (regular_off_critical_values f P k h.b h.dk h.laws hP hk hr hp havoid hy.1 hy.2)
  exact ⟨c,fun y hy hz=>hc y ⟨hy,(he y).mpr hz⟩⟩
end TarskiDC.Reg.Signed
end
end
-- Module RadialShell
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
open scoped Topology
variable {M K:Type} [Field M] [Field K] [L.Structure K]
    [LinearOrder K] [IsOrderedRing K] {n:ℕ}
    (f:M →+* K) (P:Fin n→Poly M n) (k:Fin n)
def shell (g:Poly M n) (a b l r:K):Set (Fin n→K) :=
  {x | x∈curve f E P k∧ev f E g x∈Set.Icc a b∧size x∈Set.Icc l r}
variable [TopologicalSpace K] [OrderTopology K]
    (ha:Agrees K) (dc:DC K) (he:ExpLaws (E:K→K))
    (hk:P k=X (.inl k)) (hr:∀y∈curve f E P k,(jac f E P y).det≠0)
include ha he in
theorem shell_compact (g:Poly M n) (a b l r:K):CompactData (shell f P k g a b l r) := by
  refine ⟨?_,?_,fun _=> -(r+1),fun _=>r+1,fun _ hy=>size_box hy.2.2.2⟩
  · exact Defs.conj (curve_def f P k ha) (Defs.conj
      (Defs.conj (Defs.le ha (Defs.const a) (ev_term f ha g id))
        (Defs.le ha (ev_term f ha g id) (Defs.const b)))
      (Defs.conj (Defs.le ha (Defs.const l) (size_term ha))
        (Defs.le ha (size_term ha) (Defs.const r))))
  · exact (curve_closed f E P k (exp_cont he)).inter
      ((isClosed_Icc.preimage (ev_cont f E (exp_cont he) g)).inter
        (isClosed_Icc.preimage size_cont))
include ha dc he hk hr
theorem radial_extremum {x:Fin n→K} (hx:x∈curve f E P k)
    (hm:(∀ᶠ y in 𝓝 x,y∈curve f E P k→size x≤ size y)∨
      (∀ᶠ y in 𝓝 x,y∈curve f E P k→size y≤ size x)):
    ev f E (radial P k) x=0 := by
  obtain ⟨F,hF⟩ := chart_at f P k ha dc he hk hx (q := x k) rfl
    (lt_add_of_pos_right (size x) one_pos) (hr _ hx)
  have hd:Deriv (fun t=>size (F.path t)) (x k)
      (ev f E (radial P k) x/(jac f E P x).det) := by
    simpa only [radial,ev_size] using hF (sizePoly:Poly M n)
  have hc:Tendsto F.path (𝓝 (x k)) (𝓝 x) := by
    simpa only [F.through] using F.cont.tendsto
  suffices h:ev f E (radial P k) x/(jac f E P x).det=0 from
    (div_eq_zero_iff.mp h).resolve_right (hr _ hx)
  rcases hm with h|h
  · apply hd.zero_of_min
    change ∀ᶠ t in 𝓝 (x k),size (F.path (x k))≤ size (F.path t)
    rw [F.through]
    filter_upwards [hc.eventually h,F.local_data] with t ht hmem
    exact ht hmem.1.1.1
  · apply hd.zero_of_max
    change ∀ᶠ t in 𝓝 (x k),size (F.path t)≤ size (F.path (x k))
    rw [F.through]
    filter_upwards [hc.eventually h,F.local_data] with t ht hmem
    exact ht hmem.1.1.1
theorem reach_both (g:Poly M n) (a b l r:K)
    (hint:∀x∈shell f P k g a b l r,
      ev f E g x∈Set.Ioo a b∧ev f E (radial P k) x≠0)
    (hne:(shell f P k g a b l r).Nonempty):
    (∃x∈curve f E P k,ev f E g x∈Set.Icc a b∧size x=l)∧
    (∃x∈curve f E P k,ev f E g x∈Set.Icc a b∧size x=r) := by
  obtain ⟨hd,hc,_,_,hbox⟩ := shell_compact f P k ha he g a b l r
  have hdef:(Set.univ:Set K).DefinableFun L (size:(Fin n→K)→K) :=
    Set.TermDefinable.definable_tupleGraph _ _ (size_term ha)
  have near (x) (hx:x∈shell f P k g a b l r):
      ∀ᶠ y in 𝓝 x,ev f E g y∈Set.Icc a b :=
    (ev_cont f E (exp_cont he) g).continuousAt.eventually
      (Icc_mem_nhds (hint _ hx).1.1 (hint _ hx).1.2)
  constructor
  · obtain ⟨x,hx,hmin⟩ := Extreme.minimum ha dc hbox hne hd hc hdef size_cont.continuousOn
    refine ⟨x,hx.1,hx.2.1,le_antisymm ?_ hx.2.2.1⟩
    by_contra! h
    apply (hint x hx).2
    apply radial_extremum f P k ha dc he hk hr hx.1
    left
    have hnear: ∀ᶠ y in 𝓝 x,l<size y := size_cont.continuousAt.eventually (lt_mem_nhds h)
    filter_upwards [near x hx,hnear] with y hy hy'
    intro hcy
    rcases le_total (size y) r with hupper|hupper
    · exact hmin y ⟨hcy,hy,hy'.le,hupper⟩
    · exact hx.2.2.2.trans hupper
  · obtain ⟨x,hx,hmax⟩ := Extreme.maximum ha dc hbox hne hd hc hdef size_cont.continuousOn
    refine ⟨x,hx.1,hx.2.1,le_antisymm hx.2.2.2 ?_⟩
    by_contra! h
    apply (hint x hx).2
    apply radial_extremum f P k ha dc he hk hr hx.1
    right
    have hnear: ∀ᶠ y in 𝓝 x,size y<r := size_cont.continuousAt.eventually (gt_mem_nhds h)
    filter_upwards [near x hx,hnear] with y hy hy'
    intro hcy
    rcases le_total l (size y) with hlower|hlower
    · exact hmax y ⟨hcy,hy,hlower,hy'.le⟩
    · exact hlower.trans hx.2.2.1
end TarskiDC.Reg.Signed
end
end
-- Module RadialCut
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M K:Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field K] [LinearOrder K] [IsOrderedRing K] {f:M →+* K} {q:K}
def HasPart (f:M →+* K) (q:K):Prop :=
  ∃a:M,∀d:M,0<d→ |q-f a| <f d
theorem wide_of_no_part (hf:StrictMono f) (hn:¬HasPart f q):
    Wide f q∧∀a,f a≠q := by
  have hdiff (a:M):∃d:M,0<d∧f d≤ |q-f a| := by
    by_contra! h
    exact hn ⟨a,h⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨d,hd,hh⟩ := hdiff a
    refine ⟨a+d/2,hf (lt_add_of_pos_right _ (half_pos hd)),?_⟩
    rw [map_add,add_comm,←lt_sub_iff_add_lt]
    rw [abs_of_pos (sub_pos.mpr ha)] at hh
    exact (hf (half_lt_self hd)).trans_le hh
  · intro a ha
    obtain ⟨d,hd,hh⟩ := hdiff a
    refine ⟨a-d/2,?_,hf (sub_lt_self _ (half_pos hd))⟩
    rw [map_sub]
    rw [abs_of_neg (sub_neg.mpr ha)] at hh
    linarith only [hh,hf (half_lt_self hd)]
  · intro a ha
    refine hn ⟨a,fun d hd=>?_⟩
    rw [ha,sub_self,abs_zero,←map_zero f]
    exact hf hd
private theorem avoiding_interval (hf:StrictMono f) (hw:Wide f q)
    (hne:∀a,f a≠q) (hb:∃b,|q| ≤f b) {A:Set M} {B:Set K}
    (hA:A.Finite) (hB:B.Finite):
    ∃l r:M,f l<q∧q<f r∧
      (∀a∈Set.Icc l r,a∉A)∧
      ∀y∈B,y≤f r→∀a,q<f a→y<f a := by
  obtain ⟨b,hb⟩ := hb
  let G := {a | a∈A∧f a<q}
  have hG:G.Finite := hA.subset fun _ ha=>ha.1
  have low:∃l:M,f l<q∧∀a∈G,a<l := by
    by_cases h:G.Nonempty
    · obtain ⟨a,ha,hm⟩ := Set.exists_max_image G id hG h
      obtain ⟨l,hl,hq⟩ := hw.1 a ha.2
      exact ⟨l,hq,fun z hz=>lt_of_le_of_lt (hm z hz) (hf.lt_iff_lt.mp hl)⟩
    · refine ⟨-b-1,?_,fun z hz=>(h ⟨z,hz⟩).elim⟩
      rw [map_sub,map_neg,map_one]
      linarith only [(abs_le.mp hb).1]
  let D := B∪(f '' A)
  let H := {z | z∈D∧∃a:M,q<f a∧f a≤z}
  have hH:H.Finite := (hB.union (hA.image f)).subset fun _ hz=>hz.1
  have high:∃r:M,q<f r∧∀z∈H,f r<z := by
    by_cases h:H.Nonempty
    · obtain ⟨y,hy,hm⟩ := Set.exists_min_image H id hH h
      obtain ⟨a,ha,hay⟩ := hy.2
      obtain ⟨r,hq,hr⟩ := hw.2 a ha
      exact ⟨r,hq,fun z hz=>lt_of_lt_of_le (hr.trans_le hay) (hm z hz)⟩
    · refine ⟨b+1,?_,fun z hz=>(h ⟨z,hz⟩).elim⟩
      rw [map_add,map_one]
      exact (abs_le.mp hb).2.trans_lt (lt_add_of_pos_right _ one_pos)
  obtain ⟨l,hl,hlo⟩ := low
  obtain ⟨r,hr,hhi⟩ := high
  refine ⟨l,r,hl,hr,?_,?_⟩
  · intro a ha ha'
    rcases lt_or_gt_of_ne (hne a) with h|h
    · exact (hlo a ⟨ha',h⟩).not_ge ha.1
    · have hz:f a∈H := ⟨Or.inr ⟨a,ha',rfl⟩,a,h,le_rfl⟩
      exact (hhi _ hz).not_ge (hf.monotone ha.2)
  · intro y hy hyr a ha
    by_contra! h
    exact (hhi y ⟨Or.inl hy,a,ha,h⟩).not_ge hyr
theorem part_of_interval_test [L.Structure M] (a:Agrees M) (dc:DC M)
    (hf:StrictMono f) (hb:∃b,|q| ≤f b)
    {A:Set M} {B:Set K} (hA:A.Finite) (hB:B.Finite)
    (C:M→M→Prop)
    (hd:∀y,(Set.univ:Set M).Definable₁ L {x | C x y})
    (hin:∀x∉A,∀y∉A,f x<q→q<f y→C x y)
    (hout:∀x∉A,∀y∉A,C x y→∃z∈B,z∈Set.Icc (f x) (f y)):
    HasPart f q := by
  by_contra hn
  obtain ⟨hw,hne⟩ := wide_of_no_part hf hn
  obtain ⟨l,r,hl,hr,hnot,hup⟩ := avoiding_interval hf hw hne hb hA hB
  have hlr := (hf.lt_iff_lt.mp (hl.trans hr)).le
  have hl' := hnot l ⟨le_rfl,hlr⟩
  have hr' := hnot r ⟨hlr,le_rfl⟩
  let S := {x | x∈Set.Icc l r∧C x r}
  have hS:(Set.univ:Set M).Definable₁ L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const l) (Defs.var (0:Fin 1)))
      (Defs.le a (Defs.var (0:Fin 1)) (Defs.const r))) (hd r)
  have hleft:l∈S := ⟨⟨le_rfl,hlr⟩,hin l hl' r hr' hl hr⟩
  obtain ⟨s,hs⟩ := definable_lub a dc hS ⟨l,hleft⟩ ⟨r,fun _ h=>h.1.2⟩
  rcases lt_or_gt_of_ne (hne s) with h|h
  · obtain ⟨m,hm,hq⟩ := hw.1 s h
    have ht:m∈Set.Icc l r :=
      ⟨(hs.1 hleft).trans (hf.lt_iff_lt.mp hm).le,(hf.lt_iff_lt.mp (hq.trans hr)).le⟩
    exact (hf.lt_iff_lt.mp hm).not_ge (hs.1 ⟨ht,hin _ (hnot _ ht) r hr' hq hr⟩)
  · obtain ⟨m,hq,hm⟩ := hw.2 s h
    apply (hf.lt_iff_lt.mp hm).not_ge
    apply hs.2
    intro x hx
    obtain ⟨y,hy,hy'⟩ := hout x (hnot x hx.1) r hr' hx.2
    exact (hf.lt_iff_lt.mp (hy'.1.trans_lt (hup y hy hy'.2 m hq))).le
end TarskiDC.Reg.Signed
end
end
-- Module RadialTest
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift
variable {M K:Type} [L.Structure M] [Field M] [LinearOrder M] [IsOrderedRing M] {n:ℕ}
def passes (P:Fin n→Poly M n) (k:Fin n) (g:Poly M n) (a b:M):Prop :=
  ∀u:M,∃x:Fin n→M,x∈curve (RingHom.id M) E P k∧
    ev (RingHom.id M) E g x∈Set.Icc a b∧u≤ size x
theorem passes_def (ha:Agrees M) (P:Fin n→Poly M n) (k:Fin n)
    (g:Poly M n) (b:M):(Set.univ:Set M).Definable₁ L {a | passes P k g a b} := by
  let p (v w:Fin 1→M) := ∃x:Fin n→M,x∈curve (RingHom.id M) E P k∧
    (v 0≤ev (RingHom.id M) E g x∧ev (RingHom.id M) E g x≤b)∧w 0≤ size x
  have hd:Defs.D fun v=>∀w,p v w := by
    apply Defs.allVec p
    apply Defs.someVec (fun (v:Fin 1⊕Fin 1→M) (x:Fin n→M)=>
      x∈curve (RingHom.id M) E P k∧
        (v (.inl 0)≤ev (RingHom.id M) E g x∧ev (RingHom.id M) E g x≤b)∧
          v (.inr 0)≤ size x)
    let i := (Sum.inr:Fin n→((Fin 1⊕Fin 1)⊕Fin n))
    apply Defs.conj ((curve_def (RingHom.id M) P k ha).preimage_comp i)
    have hg := ev_term (RingHom.id M) ha g i
    have hsize := ev_term (RingHom.id M) ha (sizePoly:Poly M n) i
    simp only [ev_size] at hsize
    exact Defs.conj
      (Defs.conj (Defs.le ha (Defs.var (Sum.inl (.inl 0):(Fin 1⊕Fin 1)⊕Fin n)) hg) (Defs.le ha hg (Defs.const b)))
      (Defs.le ha (Defs.var (Sum.inl (.inr 0):(Fin 1⊕Fin 1)⊕Fin n)) hsize)
  unfold Set.Definable₁
  unfold Defs.D at hd
  convert hd using 1
  ext v
  exact ⟨fun h w=>h (w 0),fun h u=>h (fun _=>u)⟩
variable [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K] {f:M →+* K}
theorem Pair.eval_vector (h:Pair f) (p:Poly M n) (x:Fin n→M):
    ev f E p (f∘x)=f (ev (RingHom.id M) E p x) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C c=>simp
  | add p q hp hq=>simp only [eval₂_add,hp,hq,map_add]
  | mul_X p i hp=>
    rw [eval₂_mul,eval₂_mul,hp,map_mul]
    cases i<;>simp [graph,h.exp]
theorem Pair.curve_vector (h:Pair f) (P:Fin n→Poly M n) (k:Fin n) (x:Fin n→M):
    f∘x∈curve f E P k↔x∈curve (RingHom.id M) E P k := by
  simp only [curve,Set.mem_ofPred_eq,h.eval_vector,map_eq_zero_iff f h.mono.injective]
end TarskiDC.Reg.Signed
end
end
-- Module RadialPart
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial
variable {M K:Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f:M →+* K} {n l:ℕ}
theorem projection_part (h:Pair f) (ih:Below l) {s:Fin n→Bool} (hs:slots s<l)
    {P:Fin n→Poly M n} (hP:∀i,Clean s (P i)) {k:Fin n} (hk:P k=X (.inl k))
    (hr:∀x∈curve f E P k,(jac f E P x).det≠0)
    {g:Poly M n} (hg:Clean s g) {y:Fin n→K} (hy:y∈curve f E P k)
    (hinf:∀b:M,f b<size y) (hb:∃b:M,|ev f E g y| ≤f b):
    HasPart f (ev f E g y) := by
  let:TopologicalSpace K := Preorder.topology _
  let:OrderTopology K := ⟨rfl⟩
  obtain ⟨A,b₀,hA,hcrit,hlevels⟩ := radial_bounds h ih hs hP hk hr hg
  let B := ev f E g '' {z | z∈curve f E P k∧size z=size y}
  have hB:B.Finite := (finite_level h ih hs hP hk hr (size y)).image _
  have safe (a:M) (ha:a∉A) (b:M) (hb:b∉A) (u:M):
      ∃c:M,u≤c∧∀z∈shell f P k g (f a) (f b) (f c) (size y),
        ev f E g z∈Set.Ioo (f a) (f b)∧ev f E (radial P k) z≠0 := by
    obtain ⟨ca,hca⟩ := hlevels a ha
    obtain ⟨cb,hcb⟩ := hlevels b hb
    obtain ⟨c,hc⟩ := exists_gt (max (max u b₀) (max ca cb))
    obtain ⟨⟨hu,h₀⟩,ha',hb'⟩ := (max_lt_iff.trans (and_congr max_lt_iff max_lt_iff)).mp hc
    refine ⟨c,hu.le,fun z hz=>⟨⟨?_,?_⟩,?_⟩⟩
    · exact hz.2.1.1.lt_of_ne fun he=>
        (h.mono ha').not_ge (hz.2.2.1.trans (hca _ hz.1 he.symm))
    · exact hz.2.1.2.lt_of_ne fun he=>
        (h.mono hb').not_ge (hz.2.2.1.trans (hcb _ hz.1 he))
    · exact fun he=>(h.mono h₀).not_ge (hz.2.2.1.trans (hcrit _ hz.1 he))
  apply part_of_interval_test h.a h.dm h.mono hb hA hB (passes P k g) (passes_def h.a P k g)
  · intro a ha b hb ha' hb' u
    obtain ⟨c,huc,hc⟩ := safe a ha b hb u
    have hne:(shell f P k g (f a) (f b) (f c) (size y)).Nonempty :=
      ⟨y,hy,⟨ha'.le,hb'.le⟩,(hinf c).le,le_rfl⟩
    obtain ⟨z,hz,hproj,hsize⟩ :=
      (reach_both f P k h.b h.dk h.laws hk hr g _ _ _ _ hc hne).1
    obtain ⟨x,rfl⟩ := ih h s hs z (level_regular f P k h.b h.dk h.laws hP hk hr hz hsize)
    rw [h.eval_vector] at hproj
    have he:size (f∘x)=f (size x) := by simp [size,map_sum]
    rw [he] at hsize
    exact ⟨x,(h.curve_vector P k x).mp hz,
      ⟨h.mono.le_iff_le.mp hproj.1,h.mono.le_iff_le.mp hproj.2⟩,
      huc.trans (h.mono.injective hsize).ge⟩
  · intro a ha b hb hp
    obtain ⟨c,_,hc⟩ := safe a ha b hb 0
    obtain ⟨x,hx,hproj,hsize⟩ := hp c
    have hne:(shell f P k g (f a) (f b) (f c) (size y)).Nonempty := by
      refine ⟨f∘x,(h.curve_vector P k x).mpr hx,?_,?_⟩
      · rw [h.eval_vector]
        exact ⟨h.mono.monotone hproj.1,h.mono.monotone hproj.2⟩
      · rw [show size (f∘x)=f (size x) by simp [size,map_sum] ]
        exact ⟨h.mono.monotone hsize,(hinf _).le⟩
    obtain ⟨z,hz,hproj,hsize⟩ :=
      (reach_both f P k h.b h.dk h.laws hk hr g _ _ _ _ hc hne).2
    exact ⟨_,⟨z,⟨hz,hsize⟩,rfl⟩,hproj⟩
end TarskiDC.Reg.Signed
end
end
-- Module SignedExtend
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K:Type} [Field M] [Field K] {n:ℕ}
def append {α:Type} (x:Fin n→α) (z:α):Fin (n+1)→α := Fin.snoc x z
@[simp] theorem append_old {α:Type} (x:Fin n→α) (z:α) (i:Fin n):
    append x z i.castSucc=x i := by simp [append]
@[simp] theorem append_last {α:Type} (x:Fin n→α) (z:α):
    append x z (Fin.last n)=z := by simp [append]
def baseVec {α:Type} (y:Fin (n+1)→α):Fin n→α := y∘Fin.castSucc
@[simp] theorem baseVec_append {α:Type} (x:Fin n→α) (z:α):
    baseVec (append x z)=x := funext fun _=>append_old _ _ _
def plusOne (n:ℕ):Fin n⊕Unit ≃ Fin (n+1) :=
  ((Equiv.refl _).sumCongr (Equiv.ofUnique _ _)).trans finSumFinEquiv
@[simp] theorem plusOne_left (i:Fin n):plusOne n (.inl i)=i.castSucc := by
  simp [plusOne];rfl
@[simp] theorem plusOne_right (u:Unit):plusOne n (.inr u)=Fin.last n := by
  cases u;rfl
theorem slots_append (s:Fin n→Bool):slots (append s false)=slots s := by
  unfold slots
  symm
  apply Finset.card_bij (fun i _=>i.castSucc)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.castSucc_injective _ h
  · intro j hj
    have hj := (Finset.mem_filter.mp hj).2
    cases j using Fin.lastCases with
    | last=>simp at hj
    | cast j=>exact ⟨j,by simpa using hj,rfl⟩
def off (s:Fin n→Bool) (j:Fin n) := Function.update s j false
theorem slots_off (s:Fin n→Bool) (j:Fin n) (hj:s j=true):
    slots (off s j)<slots s := by
  unfold slots
  apply Finset.card_lt_card
  constructor
  · intro i hi
    have hi := (Finset.mem_filter.mp hi).2
    by_cases h:i=j
    · subst i;simp [off] at hi
    simpa [off,h] using hi
  · intro he
    have := he (show j∈Finset.univ.filter (fun i=>s i=true) by simp [hj])
    have := (Finset.mem_filter.mp this).2
    simp [off] at this
def raise:Poly M n →+* Poly M (n+1) :=
  eval₂Hom C (Sum.elim (fun i=>X (.inl i.castSucc)) (fun i=>X (.inr i.castSucc)))
@[simp] theorem raise_X (i:Fin n):
    raise (M := M) (X (.inl i))=X (.inl i.castSucc) := by simp [raise]
@[simp] theorem raise_Y (i:Fin n):
    raise (M := M) (X (.inr i))=X (.inr i.castSucc) := by simp [raise]
@[simp] theorem raise_C (a:M):raise (n := n) (C a)=C a := by simp [raise]
theorem clean_raise (s:Fin n→Bool) {p:Poly M n} (hp:Clean s p):
    Clean (append s false) (raise p) := by
  have h (q:Poly M n):prune (append s false) (raise q)=raise (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a=>simp
    | add p q hp hq=>simp [hp,hq]
    | mul_X p i hp=>
      cases i with
      | inl i=>simp [hp]
      | inr i=>cases h:s i<;>simp [hp,h]
  rw [Clean,h,show prune s p=p from hp]
variable (f:M →+* K) (d:K→K)
theorem grad_mul (p q:Poly M n) (x:Fin n→K) (j:Fin n):
    grad f d (p*q) x j=grad f d p x j*ev f d q x+ev f d p x*grad f d q x j := by
  simp [grad,ev,pderiv_mul]
  ring
theorem grad_add (p q:Poly M n) (x:Fin n→K) (j:Fin n):
    grad f d (p+q) x j=grad f d p x j+grad f d q x j := by
  simp [grad,ev]
  ring
theorem grad_sub (p q:Poly M n) (x:Fin n→K) (j:Fin n):
    grad f d (p-q) x j=grad f d p x j-grad f d q x j := by
  simp [grad,ev]
  ring
@[simp] theorem grad_C (a:M) (x:Fin n→K) (j:Fin n):
    grad f d (C a) x j=0 := by simp [grad,ev]
@[simp] theorem grad_X (i:Fin n) (x:Fin n→K) (j:Fin n):
    grad f d (X (.inl i)) x j=if i=j then 1 else 0 := by
  by_cases h:i=j<;>simp [grad,ev,h,Ne.symm,eq_comm]
@[simp] theorem grad_Y (i:Fin n) (x:Fin n→K) (j:Fin n):
    grad f d (X (.inr i)) x j=if i=j then d (x j) else 0 := by
  by_cases h:i=j<;>simp [grad,ev,h,Ne.symm,eq_comm]
theorem ev_raise (p:Poly M n) (y:Fin (n+1)→K):
    ev f d (raise p) y=ev f d p (baseVec y) := by
  induction p using MvPolynomial.induction_on with
  | C c=>simp [ev]
  | add p q hp hq=>simp only [map_add,ev,eval₂_add] at*;rw [hp,hq]
  | mul_X p i hp=>
    cases i<;>simp only [map_mul,raise_X,raise_Y,ev,eval₂_mul] at* <;>
      rw [hp]<;>simp [graph,baseVec]
theorem grad_raise (p:Poly M n) (y:Fin (n+1)→K) (j:Fin n):
    grad f d (raise p) y j.castSucc=grad f d p (baseVec y) j := by
  induction p using MvPolynomial.induction_on with
  | C c=>simp
  | add p q hp hq=>simp only [map_add,grad_add,hp,hq]
  | mul_X p i hp=>
    rw [map_mul,grad_mul,grad_mul,hp,ev_raise,ev_raise]
    cases i<;>simp [baseVec]
theorem grad_raise_last (p:Poly M n) (y:Fin (n+1)→K):
    grad f d (raise p) y (Fin.last n)=0 := by
  induction p using MvPolynomial.induction_on with
  | C c=>simp
  | add p q hp hq=>simp [grad_add,hp,hq]
  | mul_X p i hp=>
    rw [map_mul,grad_mul,hp]
    cases i<;>simp
end TarskiDC.Reg.Signed
end
end
-- Module SignedRecip
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift Matrix
variable {M K:Type} [Field M] [Field K] {n:ℕ}
variable (f:M →+* K) (d:K→K) (P:Fin n→Poly M n) (k:Fin n) (q:Poly M n)
def recipEq:Poly M (n+1) := X (.inl (Fin.last n))*raise q-C 1
def recip:Fin (n+1)→Poly M (n+1) := append (fun i=>raise (P i)) (recipEq q)
def recipVec (x:Fin n→K):Fin (n+1)→K := append x (ev f d q x)⁻¹
@[simp] theorem recip_old (i:Fin n):recip P q i.castSucc=raise (P i) := append_old _ _ _
@[simp] theorem recip_last:recip P q (Fin.last n)=recipEq q := append_last _ _
theorem ev_recipEq (y:Fin (n+1)→K):
    ev f d (recipEq q) y=y (Fin.last n)*ev f d q (baseVec y)-1 := by
  rw [←ev_raise]
  simp [recipEq,ev,graph]
theorem recip_clean {s:Fin n→Bool} (hP:∀i,Clean s (P i)) (hq:Clean s q):
    ∀i,Clean (append s false) (recip P q i) := by
  intro i
  cases i using Fin.lastCases with
  | cast i=>rw [recip_old];exact clean_raise s (hP i)
  | last=>
    rw [recip_last,Clean,recipEq,map_sub,map_mul,prune_X,prune_C,
      show prune (append s false) (raise q)=raise q from clean_raise s hq]
theorem recip_update (p:Poly M n):
    Function.update (recip P q) k.castSucc (raise p)=recip (Function.update P k p) q := by
  funext i
  cases i using Fin.lastCases with
  | last=>simp [(Fin.castSucc_ne_last k).symm]
  | cast i=>
    by_cases h:i=k
    · subst i;simp
    · simp [h]
theorem det_recip (y:Fin (n+1)→K):
    (jac f d (recip P q) y).det=(jac f d P (baseVec y)).det*ev f d q (baseVec y) := by
  let G:Matrix Unit (Fin n) K := Matrix.of fun _ i=>grad f d (recipEq q) y i.castSucc
  let R:Matrix Unit Unit K := Matrix.of fun _ _=>ev f d q (baseVec y)
  have hdet:R.det=ev f d q (baseVec y) := by rw [Matrix.det_unique];rfl
  have h:(jac f d (recip P q) y).submatrix (plusOne n) (plusOne n)=
      Matrix.fromBlocks (jac f d P (baseVec y)) 0 G R := by
    ext i j
    cases i<;>cases j<;>simp [jac,G,R,grad_raise,grad_raise_last]
    simp [recipEq,grad_sub,grad_mul,grad_raise_last,ev_raise]
    simp [grad,ev]
  rw [←Matrix.det_submatrix_equiv_self (plusOne n),h,Matrix.det_fromBlocks_zero₁₂,hdet]
theorem D_recip (p:Poly M n) (y:Fin (n+1)→K):
    ev f d (D (recip P q) k.castSucc (raise p)) y=
      ev f d (D P k p) (baseVec y)*ev f d q (baseVec y) := by
  rw [D,D,recip_update,ev_detPoly,det_recip,ev_detPoly]
theorem recip_zeros {x:Fin n→K} (hp:∀i,ev f d (P i) x=0)
    (hq:ev f d q x≠0):∀i,ev f d (recip P q i) (recipVec f d q x)=0 := by
  intro i
  cases i using Fin.lastCases with
  | cast i=>simp [recipVec,ev_raise,hp]
  | last=>simp [recipVec,ev_recipEq,inv_mul_cancel₀ hq]
theorem recip_curve {x:Fin n→K} (hx:x∈curve f d P k)
    (hq:ev f d q x≠0):recipVec f d q x∈curve f d (recip P q) k.castSucc := by
  intro i hi
  cases i using Fin.lastCases with
  | cast i=>
    have hi':i≠k := fun h=>hi (congrArg Fin.castSucc h)
    simp [recipVec,ev_raise,hx i hi']
  | last=>simp [recipVec,ev_recipEq,inv_mul_cancel₀ hq]
theorem of_recip_curve {y:Fin (n+1)→K} (hy:y∈curve f d (recip P q) k.castSucc):
    baseVec y∈curve f d P k∧ev f d q (baseVec y)≠0 := by
  constructor
  · intro i hi
    have h := hy i.castSucc (by simpa using hi)
    simpa [ev_raise] using h
  · have h := hy (Fin.last n) (Fin.castSucc_ne_last k).symm
    rw [recip_last,ev_recipEq,sub_eq_zero] at h
    exact right_ne_zero_of_mul_eq_one h
theorem recip_regular {s:Fin n→Bool} {x:Fin n→K} (hx:RegularOn f d s x)
    (hclean:Clean s q) (hq:ev f d q x≠0):
    RegularOn f d (append s false) (recipVec f d q x) := by
  obtain ⟨P,hP,hz,hr⟩ := hx
  refine ⟨recip P q,recip_clean _ _ hP hclean,recip_zeros _ _ _ _ hz hq,?_⟩
  rw [det_recip,recipVec,baseVec_append]
  exact mul_ne_zero hr hq
end TarskiDC.Reg.Signed
end
end
-- Module SignedGuards
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K:Type} [Field M] [Field K] {n:ℕ}
    (f:M →+* K) (d:K→K) (P:Fin n→Poly M n) (k:Fin n) (q g:Poly M n)
def guarded:Fin (n+2)→Poly M (n+2) :=
  recip (recip P q) (raise (detPoly P^2))
def guardedVec (x:Fin n→K) :=
  recipVec f d (raise (detPoly P^2)) (recipVec f d q x)
def twice (i:Fin n):Fin (n+2) := i.castSucc.castSucc
theorem guarded_coord (hk:P k=X (.inl k)):
    guarded P q (twice k)=X (.inl (twice k)) := by
  simp [guarded,twice,hk]
theorem guarded_clean {s:Fin n→Bool} (hP:∀i,Clean s (P i)) (hq:Clean s q):
    ∀i,Clean (append (append s false) false) (guarded P q i) := by
  apply recip_clean _ _ (recip_clean _ _ hP hq)
  apply clean_raise
  rw [Clean,map_pow,show prune s (detPoly P)=_ from clean_det s hP]
theorem ev_sq_det (x:Fin n→K):
    ev f d (detPoly P^2) x=(jac f d P x).det^2 := by
  rw [←ev_detPoly]
  simp [ev]
theorem guarded_curve {x:Fin n→K} (hx:x∈curve f d P k)
    (hq:ev f d q x≠0) (hr:(jac f d P x).det≠0):
    guardedVec f d P q x∈curve f d (guarded P q) (twice k) := by
  apply recip_curve _ _ _ _ _ (recip_curve f d P k q hx hq)
  rw [ev_raise,recipVec,baseVec_append,ev_sq_det]
  exact pow_ne_zero 2 hr
theorem guarded_conditions {y:Fin (n+2)→K}
    (hy:y∈curve f d (guarded P q) (twice k)):
    baseVec (baseVec y)∈curve f d P k∧ev f d q (baseVec (baseVec y))≠0∧
      (jac f d P (baseVec (baseVec y))).det≠0 := by
  obtain ⟨hz,hr⟩ := of_recip_curve f d (recip P q) k.castSucc (raise (detPoly P^2)) hy
  obtain ⟨hx,hq⟩ := of_recip_curve f d P k q hz
  rw [ev_raise,ev_sq_det] at hr
  exact ⟨hx,hq,fun h=>hr (by simp [h])⟩
theorem guarded_regular (y:Fin (n+2)→K)
    (hy:y∈curve f d (guarded P q) (twice k)):
    (jac f d (guarded P q) y).det≠0 := by
  obtain ⟨_,hq,hr⟩ := guarded_conditions f d P k q hy
  rw [guarded,det_recip,det_recip,ev_raise,ev_sq_det]
  exact mul_ne_zero (mul_ne_zero hr hq) (pow_ne_zero 2 hr)
theorem guarded_restored [LinearOrder K] [IsOrderedRing K]
    (hm:∀x,ev f d g x=0→ev f d (D P k g) x=ev f d q x)
    (y:Fin (n+2)→K) (hy:y∈curve f d (guarded P q) (twice k))
    (hg:ev f d (raise (raise g)) y=0):
    0<ev f d (D (guarded P q) (twice k) (raise (raise g))) y := by
  obtain ⟨_,hq,hr⟩ := guarded_conditions f d P k q hy
  rw [ev_raise,ev_raise] at hg
  rw [guarded,twice,D_recip,D_recip,ev_raise,ev_sq_det,hm _ hg,←sq]
  exact mul_pos (sq_pos_of_ne_zero hq) (sq_pos_of_ne_zero hr)
@[simp] theorem guardedVec_old (x:Fin n→K) (i:Fin n):
    guardedVec f d P q x (twice i)=x i := by
  simp [guardedVec,recipVec,twice]
theorem ev_guardedVec (x:Fin n→K):
    ev f d (raise (raise g)) (guardedVec f d P q x)=ev f d g x := by
  simp [ev_raise,guardedVec,recipVec]
end TarskiDC.Reg.Signed
end
end
-- Module SignedShear
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K:Type} [Field M] [Field K] {n:ℕ}
    (f:M →+* K) (d:K→K) (j:Fin n) (c:M)
def zPoly:Poly M (n+1) := X (.inl (Fin.last n))+C c*X (.inl j.castSucc)
def restore:Poly M (n+1) := zPoly j c-X (.inr j.castSucc)
def shear:Poly M n →+* Poly M (n+1) :=
  eval₂Hom C (Sum.elim (fun i=>X (.inl i.castSucc))
    (fun i=>if i=j then zPoly j c else X (.inr i.castSucc)))
@[simp] theorem shear_X (i:Fin n):
    shear j c (X (.inl i))=X (.inl i.castSucc) := by simp [shear]
@[simp] theorem shear_Y (i:Fin n):
    shear j c (X (.inr i))=if i=j then zPoly j c else X (.inr i.castSucc) := by simp [shear]
@[simp] theorem shear_C (a:M):shear j c (C a)=C a := by simp [shear]
theorem clean_restore (s:Fin n→Bool) (hj:s j=true):
    Clean (append s false) (restore j c) := by simp [Clean,restore,zPoly,hj]
theorem clean_shear (s:Fin n→Bool) (hj:s j=true) {p:Poly M n} (hp:Clean s p):
    Clean (append (off s j) false) (shear j c p) := by
  have h (q:Poly M n):
      prune (append (off s j) false) (shear j c q)=shear j c (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a=>simp
    | add p q hp hq=>simp [hp,hq]
    | mul_X p i hp=>
      cases i with
      | inl i=>simp [hp]
      | inr i=>
        by_cases h:i=j
        · subst i;simp [hp,hj,zPoly]
        unfold off at hp;cases hi:s i<;>simp [hp,h,off,hi]
  rw [Clean,h,show prune s p=p from hp]
theorem active_shear (s:Fin n→Bool) (hj:s j=true) {p:Poly M n} (hp:Clean s p):
    Clean (append s false) (shear j c p) := by
  have h (q:Poly M n):
      prune (append s false) (shear j c q)=shear j c (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a=>simp
    | add p q hp hq=>simp [hp,hq]
    | mul_X p i hp=>
      cases i with
      | inl i=>simp [hp]
      | inr i=>
        by_cases h:i=j
        · subst i;simp [hp,hj,zPoly]
        cases hi:s i<;>simp [hp,h,hi]
  rw [Clean,h,show prune s p=p from hp]
def shearVec (x:Fin n→K):Fin (n+1)→K := append x (d (x j)-f c*x j)
theorem ev_restore (y:Fin (n+1)→K):
    ev f d (restore j c) y=ev f d (zPoly j c) y-d (y j.castSucc) := by
  simp [restore,ev,graph]
theorem shearVec_zero (x:Fin n→K):ev f d (restore j c) (shearVec f d j c x)=0 := by
  simp [restore,zPoly,ev,graph,shearVec]
variable {y:Fin (n+1)→K}
theorem ev_shear (h:ev f d (restore j c) y=0) (p:Poly M n):
    ev f d (shear j c p) y=ev f d p (baseVec y) := by
  rw [ev_restore,sub_eq_zero] at h
  induction p using MvPolynomial.induction_on with
  | C a=>simp [ev]
  | add p q hp hq=>simp only [map_add,ev,eval₂_add] at*;rw [hp,hq]
  | mul_X p i hp=>
    have he:ev f d (shear j c (X i)) y=ev f d (X i) (baseVec y) := by
      cases i with
      | inl i=>simp [baseVec]
      | inr i=>
        by_cases hi:i=j
        · subst i;simp [baseVec,h]
        simp [hi,baseVec]
    rw [map_mul]
    simp only [ev,eval₂_mul] at*
    rw [hp,he]
def slope (y:Fin (n+1)→K) := f c-d (y j.castSucc)
def dy (p:Poly M n) (x:Fin n→K) := ev f d (pderiv (.inr j) p) x
theorem dy_mul (p q:Poly M n) (x:Fin n→K):
    dy f d j (p*q) x=dy f d j p x*ev f d q x+ev f d p x*dy f d j q x := by
  simp [dy,ev]
  ring
theorem dy_add (p q:Poly M n) (x:Fin n→K):
    dy f d j (p+q) x=dy f d j p x+dy f d j q x := by
  simp [dy,ev]
theorem grad_shear_X (y:Fin (n+1)→K) (i:Coordinates n n) (k:Fin n):
    grad f d (shear j c (X i)) y k.castSucc=grad f d (X i) (baseVec y) k+
      (if k=j then slope f d j c y else 0)*dy f d j (X i) (baseVec y) := by
  cases i with
  | inl i=>simp [dy,ev]
  | inr i=>
    by_cases hi:i=j
    · subst i
      by_cases hk:k=j
      · subst k
        simp [zPoly,grad_add,grad_mul,dy,ev,slope,baseVec,(Fin.castSucc_ne_last j).symm]
      simp [zPoly,grad_add,grad_mul,hk,Ne.symm hk,(Fin.castSucc_ne_last k).symm]
    simp [hi,dy,ev,baseVec,Ne.symm hi]
theorem grad_shear_X_last (y:Fin (n+1)→K) (i:Coordinates n n):
    grad f d (shear j c (X i)) y (Fin.last n)=dy f d j (X i) (baseVec y) := by
  cases i with
  | inl i=>simp [dy,ev]
  | inr i=>
    by_cases hi:i=j
    · subst i;simp [zPoly,grad_add,grad_mul,dy,ev]
    simp [hi,dy,ev,Ne.symm hi]
theorem grad_restore (y:Fin (n+1)→K) (k:Fin n):
    grad f d (restore j c) y k.castSucc=if k=j then slope f d j c y else 0 := by
  by_cases hk:k=j
  · subst k
    simp [restore,zPoly,grad_sub,grad_add,grad_mul,slope,ev,(Fin.castSucc_ne_last j).symm]
  simp [restore,zPoly,grad_sub,grad_add,grad_mul,hk,Ne.symm hk,(Fin.castSucc_ne_last k).symm]
theorem grad_restore_last (y:Fin (n+1)→K):
    grad f d (restore j c) y (Fin.last n)=1 := by
  simp [restore,zPoly,grad_sub,grad_add,grad_mul]
end TarskiDC.Reg.Signed
end
end
-- Module GuardDeterminant
section
noncomputable section
namespace TarskiGuard
open Matrix
variable {ι K:Type*} [Fintype ι] [DecidableEq ι] [Field K]
def restored (A:Matrix ι ι K) (b:ι→K) (j:ι) (w:K):Matrix ι ι K :=
  A.updateCol j ((fun i=>A i j)+w•b)
variable (A:Matrix ι ι K) (b:ι→K) (j:ι) (z y:K) (s:Bool)
theorem det_restored:
    (restored A b j z).det=A.det+z*(A.updateCol j b).det := by
  rw [restored,det_updateCol_add,updateCol_eq_self,det_updateCol_smul]
def withGraph (A:Matrix ι ι K) (b:ι→K) (j:ι) (y:K):
    Matrix (ι⊕Unit) (ι⊕Unit) K :=
  fromBlocks A (Matrix.of fun i _=>b i)
    (Matrix.of fun _ k=>if k=j then -y else 0) 1
theorem det_withGraph:
    (withGraph A b j y).det=(restored A b j y).det := by
  rw [withGraph,det_fromBlocks_one₂₂]
  congr 1
  ext i k
  by_cases hk:k=j
  · simp [hk,Matrix.mul_apply,restored,mul_comm]
  · simp [hk,Matrix.mul_apply,restored]
variable (G:Matrix (Fin 2) (ι⊕Unit) K)
end TarskiGuard
end
end
-- Module SignedShearJac
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift Matrix TarskiGuard
variable {M K:Type} [Field M] [Field K] {n:ℕ}
    (f:M →+* K) (d:K→K) (j:Fin n) (c:M)
    {y:Fin (n+1)→K}
theorem grad_shear (h:ev f d (restore j c) y=0) (p:Poly M n) (k:Fin n):
    grad f d (shear j c p) y k.castSucc=grad f d p (baseVec y) k+
      (if k=j then slope f d j c y else 0)*dy f d j p (baseVec y) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [dy,ev]
  | add p q hp hq=>
    rw [map_add,grad_add,grad_add,dy_add,hp,hq]
    ring
  | mul_X p i hp=>
    rw [map_mul,grad_mul,grad_mul,dy_mul,hp,grad_shear_X,ev_shear _ _ _ _ h,ev_shear _ _ _ _ h]
    ring
theorem grad_shear_last (h:ev f d (restore j c) y=0) (p:Poly M n):
    grad f d (shear j c p) y (Fin.last n)=dy f d j p (baseVec y) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [dy,ev]
  | add p q hp hq=>rw [map_add,grad_add,dy_add,hp,hq]
  | mul_X p i hp=>
    rw [map_mul,grad_mul,dy_mul,hp,grad_shear_X_last,ev_shear _ _ _ _ h,ev_shear _ _ _ _ h]
variable (P:Fin n→Poly M n)
def freed:Fin (n+1)→Poly M (n+1) :=
  append (fun i=>shear j c (P i)) (X (.inl (Fin.last n)))
def extraCol (x:Fin n→K) := fun i=>dy f d j (P i) x
def lowerA (y:Fin (n+1)→K) :=
  restored (jac f d P (baseVec y)) (extraCol f d j P (baseVec y)) j (slope f d j c y)
theorem freed_old (h:ev f d (restore j c) y=0) (i k:Fin n):
    grad f d (shear j c (P i)) y k.castSucc=lowerA f d j c P y i k := by
  rw [grad_shear _ _ _ _ h]
  by_cases hk:k=j
  · subst k;simp [lowerA,restored,jac,extraCol]
  simp [lowerA,restored,hk,jac]
theorem det_freed (h:ev f d (restore j c) y=0):
    (jac f d (freed j c P) y).det=(lowerA f d j c P y).det := by
  have hmat:(jac f d (freed j c P) y).submatrix (plusOne n) (plusOne n)=
      withGraph (lowerA f d j c P y) (extraCol f d j P (baseVec y)) j 0 := by
    ext i k
    cases i with
    | inl i=>
      cases k with
      | inl k=>simp [jac,freed,withGraph,freed_old f d j c P h]
      | inr u=>simp [jac,freed,withGraph,extraCol,grad_shear_last _ _ _ _ h]
    | inr u=>
      cases k with
      | inl k=>simp [jac,freed,withGraph,(Fin.castSucc_ne_last k).symm]
      | inr v=>simp [jac,freed,withGraph,Subsingleton.elim u v]
  rw [←Matrix.det_submatrix_equiv_self (plusOne n),hmat,det_withGraph,det_restored]
  simp
theorem inv_shear (A:Matrix (Fin n) (Fin n) K) (b:Fin n→K) (z:K):
    restored (restored A b j z) b j (-z)=A := by
  ext i k
  by_cases hk:k=j
  · subst k;simp [restored]
  simp [restored,hk]
theorem det_restore (h:ev f d (restore j c) y=0):
    ev f d (D (freed j c P) (Fin.last n) (restore j c)) y=
      ev f d (shear j c (detPoly P)) y := by
  let Q := Function.update (freed j c P) (Fin.last n) (restore j c)
  have hmat:(jac f d Q y).submatrix (plusOne n) (plusOne n)=
      withGraph (lowerA f d j c P y) (extraCol f d j P (baseVec y)) j (-slope f d j c y) := by
    ext i k
    cases i with
    | inl i=>
      cases k with
      | inl k=>simp [jac,Q,freed,withGraph,freed_old f d j c P h]
      | inr u=>simp [jac,Q,freed,withGraph,extraCol,grad_shear_last _ _ _ _ h]
    | inr u=>
      cases k with
      | inl k=>simp [jac,Q,withGraph,grad_restore]
      | inr v=>simp [jac,Q,withGraph,grad_restore_last,Subsingleton.elim u v]
  rw [D,ev_detPoly,←Matrix.det_submatrix_equiv_self (plusOne n),hmat,det_withGraph,
    lowerA,inv_shear,ev_shear _ _ _ _ h,ev_detPoly]
theorem det_initial (x:Fin n→K):
    (jac f d (freed j c P) (shearVec f d j c x)).det=
    (jac f d P x).det+(f c-d (x j))*((jac f d P x).updateCol j (extraCol f d j P x)).det := by
  rw [det_freed f d j c P (shearVec_zero f d j c x),lowerA,det_restored]
  simp [shearVec,slope]
theorem choose_shear {x:Fin n→K} (hr:(jac f d P x).det≠0):
    ∃c:M,(jac f d (freed j c P) (shearVec f d j c x)).det≠0 := by
  by_cases h:(jac f d (freed j 0 P) (shearVec f d j 0 x)).det=0
  · refine ⟨1,?_⟩
    rw [det_initial,map_zero] at h
    rw [det_initial,map_one]
    intro hn
    have hz:((jac f d P x).updateCol j (extraCol f d j P x)).det=0 := by
      linear_combination hn-h
    rw [hz,mul_zero,add_zero] at h
    exact hr h
  exact ⟨0,h⟩
theorem freed_clean {s:Fin n→Bool} (hj:s j=true) (hP:∀i,Clean s (P i)):
    ∀i,Clean (append (off s j) false) (freed j c P i) := by
  intro i
  cases i using Fin.lastCases with
  | last=>simp [freed,Clean]
  | cast i=>rw [freed,append_old];exact clean_shear j c s hj (hP i)
theorem freed_active {s:Fin n→Bool} (hj:s j=true) (hP:∀i,Clean s (P i)):
    ∀i,Clean (append s false) (freed j c P i) := by
  intro i
  cases i using Fin.lastCases with
  | last=>simp [freed,Clean]
  | cast i=>rw [freed,append_old];exact active_shear j c s hj (hP i)
theorem freed_curve {x:Fin n→K} (hx:∀i,ev f d (P i) x=0):
    shearVec f d j c x∈curve f d (freed j c P) (Fin.last n) := by
  intro i hi
  cases i using Fin.lastCases with
  | last=>exact (hi rfl).elim
  | cast i=>
    rw [freed,append_old,ev_shear _ _ _ _ (shearVec_zero f d j c x),shearVec,baseVec_append,hx]
end TarskiDC.Reg.Signed
end
end
-- Module SignedProjection
section
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K:Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K] {n:ℕ}
structure Projection (f:M →+* K) (d:K→K) (s:Fin n→Bool) (x:Fin n→K) where
  t:Fin (n+3)→Bool
  P:Fin (n+3)→Poly M (n+3)
  k:Fin (n+3)
  g:Poly M (n+3)
  y:Fin (n+3)→K
  ι:Fin n→Fin (n+3)
  fewer:slots t<slots s
  clean:∀i,Clean t (P i)
  coord:P k=X (.inl k)
  regular:∀z∈curve f d P k,(jac f d P z).det≠0
  positive:∀z∈curve f d P k,ev f d g z=0→0<ev f d (D P k g) z
  mem:y∈curve f d P k
  zero:ev f d g y=0
  lift:y∘ι=x
  active:∃u,slots u=slots s∧RegularOn f d u y
variable {f:M →+* K} {d:K→K} {s:Fin n→Bool} {x:Fin n→K}
theorem projection_exists (hs:0<slots s) (hx:RegularOn f d s x):
    Nonempty (Projection f d s x) := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hs
  have hj := (Finset.mem_filter.mp hj).2
  obtain ⟨P,hP,hz,hr⟩ := hx
  obtain ⟨c,hc⟩ := choose_shear f d j P hr
  let Q := freed j c P
  let q := shear j c (detPoly P)
  let y := shearVec f d j c x
  let v := guardedVec f d Q q y
  let k := Fin.last n
  let g := restore j c
  have hQ:Q k=X (.inl k) := by simp [Q,k,freed]
  have hq:ev f d q y≠0 := by
    rw [show q=shear j c (detPoly P) from rfl,ev_shear _ _ _ _ (shearVec_zero f d j c x),
      shearVec,baseVec_append,ev_detPoly]
    exact hr
  have hy:y∈curve f d Q k := freed_curve f d j c P hz
  have hv:v∈curve f d (guarded Q q) (twice k) := guarded_curve f d Q k q hy hq hc
  have hg:ev f d (raise (raise g)) v=0 := by
    rw [show v=guardedVec f d Q q y from rfl,ev_guardedVec]
    exact shearVec_zero f d j c x
  have hp:∀z∈curve f d (guarded Q q) (twice k),ev f d (raise (raise g)) z=0→
      0<ev f d (D (guarded Q q) (twice k) (raise (raise g))) z :=
    guarded_restored f d Q k q g (fun _ h=>det_restore f d j c P h)
  let s' := append (off s j) false
  refine ⟨⟨append (append s' false) false,guarded Q q,twice k,raise (raise g),v,
    fun i=>twice i.castSucc,?_,?_,guarded_coord _ _ _ hQ,guarded_regular f d Q k q,hp,
    hv,hg,?_,?_⟩⟩
  · simp only [s',slots_append]
    exact slots_off s j hj
  · exact guarded_clean Q q (freed_clean j c P hj hP) (clean_shear j c s hj (clean_det s hP))
  · funext i
    simp [v,y,shearVec]
  · let u := append s false
    have hQ':∀i,Clean u (Q i) := freed_active j c P hj hP
    have hq':Clean u q := active_shear j c s hj (clean_det s hP)
    have hg':Clean u g := clean_restore j c s hj
    refine ⟨append (append u false) false,by simp [slots_append,u],?_⟩
    exact replace_regular f d _ _ (guarded_clean Q q hQ' hq') hv
      (clean_raise _ (clean_raise _ hg')) hg (hp v hv hg).ne'
theorem projected_curve (hs:0<slots s) (hx:RegularOn f d s x):
    ∃(t:Fin (n+3)→Bool) (P:Fin (n+3)→Poly M (n+3)) (k:Fin (n+3))
      (y:Fin (n+3)→K) (ι:Fin n→Fin (n+3)),
      slots t<slots s∧(∀i,Clean t (P i))∧P k=X (.inl k)∧
      (∀z∈curve f d P k,(jac f d P z).det≠0)∧y∈curve f d P k∧y∘ι=x := by
  obtain ⟨p⟩ := projection_exists hs hx
  exact ⟨p.t,p.P,p.k,p.y,p.ι,p.fewer,p.clean,p.coord,p.regular,p.mem,p.lift⟩
end TarskiDC.Reg.Signed
end
end
-- Module RadialForms
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift TarskiDC.Rank
variable {M K:Type} [Field M] [Field K] {n m l:ℕ}
theorem linear_label (f:M →+* K) (d:K→K) (t:Fin m→Bool) (x:Fin n→K)
    (y:Fin m→K) (p:Fin n→Fin m) (hp:y∘p=x)
    {ι:Type} [Fintype ι] (b:ι→Fin n) (c:ι→ℤ):
    ∃g:Poly M m,Clean t g∧ev f d g y=lin (x∘b) c := by
  subst x
  refine ⟨∑i,c i•X (.inl (p (b i))),?_,?_⟩
  · simp [Clean,map_sum]
  · change eval₂Hom f (graph d id y) _=∑i,c i•y (p (b i))
    simp only [map_sum,map_zsmul]
    simp [graph]
variable [L.Structure M] [L.Structure K] [LinearOrder M] [IsOrderedRing M]
    [LinearOrder K] [IsOrderedRing K] {f:M →+* K}
theorem bounded_at (bound:Level.FiniteBound):∀{l:ℕ},0<l→Below l→BoundedAt l := by
  intro l hl ih M K _ _ _ _ _ _ _ _ f h n s x hs hx
  rcases Nat.eq_zero_or_pos (slots s) with hzero | hpos
  · obtain ⟨y,rfl⟩ := ih h s (hzero.trans_lt hl) x hx
    intro i
    refine ⟨|y i|,abs_le.mpr ⟨?_,h.mono.monotone (le_abs_self _)⟩⟩
    rw [←map_neg]
    exact h.mono.monotone (neg_abs_le _)
  obtain ⟨t,P,k,y,p,ht,hP,hk,hr,hy,hp⟩ := projected_curve hpos hx
  let:Algebra M K := f.toAlgebra
  obtain ⟨Q,hQ,hz,hreg⟩ := hx
  refine Rank.bounded_of_finite bound h.b h.model (show StrictMono (algebraMap M K) from h.mono)
    E h.exp s Q x hQ hz hreg ?_
  rintro ⟨i,hi⟩ ι _ b _ c hc
  have hinf (u:M):f u<size y := by
    by_contra! hle
    apply hi
    refine ⟨u+1,?_⟩
    change |x i| ≤f (u+1)
    rw [map_add,map_one,←hp]
    exact abs_le.mpr (size_box hle (p i))
  obtain ⟨g,hg,he⟩ := linear_label f E t x y p hp b c
  change HasPart f (lin (x∘b) c)
  rw [←he]
  exact projection_part h ih (ht.trans_le hs) hP hk hr hg hy hinf (by rw [he];exact hc)
end TarskiDC.Reg.Signed
end
end
-- Module SignedBoundary
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
variable {M K:Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f:M →+* K} {n:ℕ} {P:Fin n→Poly M n} {k:Fin n} {x:Fin n→K}
theorem choose_size (h:Pair f) (hb:∀i,∃b:M,|x i| ≤f b)
    (hfin:(fiber (curve f E P k) k (x k)).Finite):
    ∃c:M,size x<f c∧∀y∈curve f E P k,size y=f c→y k≠x k := by
  choose b hb using hb
  have hs:size x≤f (size b) := by
    simp only [size,map_sum,map_pow]
    apply Finset.sum_le_sum
    intro i _
    exact sq_le_sq.mpr ((hb i).trans (le_abs_self _))
  have hf:(f ⁻¹' (size '' fiber (curve f E P k) k (x k))).Finite :=
    (hfin.image size).preimage h.mono.injective.injOn
  obtain ⟨b',hb'⟩ := hf.bddAbove
  obtain ⟨c,hc⟩ := exists_gt (max (size b) b')
  refine ⟨c,hs.trans_lt (h.mono (lt_of_le_of_lt (le_max_left _ _) hc)),?_⟩
  intro y hy he hy'
  exact (lt_of_le_of_lt (le_max_right _ _) hc).not_ge
    (hb' (show c∈f ⁻¹' (size '' fiber (curve f E P k) k (x k)) from ⟨y,⟨hy,hy'⟩,he⟩))
variable [TopologicalSpace K] [OrderTopology K]
theorem boundary_interval (h:Pair f) {S:Set (Fin n→K)} (hS:CompactData S)
    {q:K} (hw:Wide f q) (hb:∃b:M,|q| ≤f b)
    (hd:∀y∈S,∃z,f∘z=y) (hn:∀y∈S,y k≠q):
    ∃l r:M,f l<q∧q<f r∧∀y∈S,y k∉Set.Icc (f l) (f r) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨hs,hc,u,v,hbox⟩ := hS
  have hl:∃l:M,f l<q∧∀y∈S,y k≤q→y k<f l := by
    let A := S∩{y | y k≤q}
    by_cases hne:A.Nonempty
    · have hA:CompactData A :=
        ⟨hs.inter (Defs.le h.b (Defs.var k) (Defs.const q)),
          hc.inter (isClosed_le (continuous_apply k) continuous_const),u,v,fun y hy=>hbox y hy.1⟩
      obtain ⟨y,hy,hm⟩ := max_coord k h.b h.dk hA hne
      have hlt:y k<q := lt_of_le_of_ne hy.2 (hn _ hy.1)
      obtain ⟨z,rfl⟩ := hd _ hy.1
      obtain ⟨l,hzl,hlq⟩ := hw.1 (z k) hlt
      exact ⟨l,hlq,fun y hy hle=>(hm y ⟨hy,hle⟩).trans_lt hzl⟩
    · refine ⟨-b-1,?_,fun y hy hle=>(hne ⟨y,hy,hle⟩).elim⟩
      rw [map_sub,map_neg,map_one]
      linarith [(abs_le.mp hb).1]
  have hr:∃r:M,q<f r∧∀y∈S,q≤y k→f r<y k := by
    let A := S∩{y | q≤y k}
    by_cases hne:A.Nonempty
    · have hA:CompactData A :=
        ⟨hs.inter (Defs.le h.b (Defs.const q) (Defs.var k)),
          hc.inter (isClosed_le continuous_const (continuous_apply k)),u,v,fun y hy=>hbox y hy.1⟩
      obtain ⟨y,hy,hm⟩ := min_coord k h.b h.dk hA hne
      have hlt:q<y k := lt_of_le_of_ne hy.2 (hn _ hy.1).symm
      obtain ⟨z,rfl⟩ := hd _ hy.1
      obtain ⟨r,hqr,hrz⟩ := hw.2 (z k) hlt
      exact ⟨r,hqr,fun y hy hle=>hrz.trans_le (hm y ⟨hy,hle⟩)⟩
    · refine ⟨b+1,?_,fun y hy hle=>(hne ⟨y,hy,hle⟩).elim⟩
      rw [map_add,map_one]
      linarith [(abs_le.mp hb).2]
  obtain ⟨l,hl,hl'⟩ := hl
  obtain ⟨r,hr,hr'⟩ := hr
  refine ⟨l,r,hl,hr,fun y hy hi=>?_⟩
  rcases le_total (y k) q with hle|hle
  · exact (hl' y hy hle).not_ge hi.1
  · exact (hr' y hy hle).not_ge hi.2
theorem truncate (h:Pair f) {l:ℕ} (ih:Below l) {s:Fin n→Bool} (hs:slots s<l)
    (hP:∀i,Clean s (P i)) (hk:P k=X (.inl k))
    (hr:∀x∈curve f E P k,(jac f E P x).det≠0)
    (hw:Wide f (x k)) (hb:∀i,∃b:M,|x i| ≤f b):
    ∃c u v:M,size x<f c∧f u<x k∧x k<f v∧
      ∀t∈Set.Icc (f u) (f v),∀y∈fiber (trunc f E P k (f c)) k t,size y<f c := by
  obtain ⟨c,hc,hn⟩ := choose_size h hb (finite_fiber h ih hs hP hk hr (x k))
  let S := {y | y∈curve f E P k∧size y=f c}
  have hS:CompactData S :=
    ⟨(curve_def f P k h.b).inter (defeq_term h.b (size_term h.b) (Defs.const (f c))),
      (curve_closed f E P k (exp_cont h.laws)).inter (isClosed_eq size_cont continuous_const),
      fun _=> -(f c+1),fun _=>f c+1,fun y hy=>size_box hy.2.le⟩
  have hd:∀y∈S,∃z,f∘z=y := fun y hy=>
    ih h s hs y (level_regular f P k h.b h.dk h.laws hP hk hr hy.1 hy.2)
  obtain ⟨u,v,hu,hv,hcut⟩ := boundary_interval h hS hw (hb k) hd (k := k)
    (fun y hy=>hn y hy.1 hy.2)
  refine ⟨c,u,v,hc,hu,hv,?_⟩
  rintro t ht y ⟨⟨hy,hle⟩,rfl⟩
  exact lt_of_le_of_ne hle fun he=>hcut _ ⟨hy,he⟩ ht
end TarskiDC.Reg.Signed
end
end
-- Module SignedBehavior
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
open scoped Topology
variable {M K:Type} [Field M] [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] {n:ℕ}
    (f:M →+* K) (P:Fin n→Poly M n) (k:Fin n) (g:Poly M n)
def marked (b:K) := count (trunc f E P k b) k (marker (ev f E g) (ev f E (detPoly P)))
theorem behavior (ha:Agrees K) (dc:DC K) (he:ExpLaws (E:K→K))
    (hk:P k=X (.inl k)) (hr:∀x∈curve f E P k,(jac f E P x).det≠0)
    (hpos:∀x∈curve f E P k,ev f E g x=0→0<ev f E (D P k g) x)
    {b q:K} (hfin:(fiber (trunc f E P k b) k q).Finite)
    (hint:∀x∈fiber (trunc f E P k b) k q,size x<b):
    LocalDecrease (marked f P k g b) q∧
    (∀x∈fiber (trunc f E P k b) k q,ev f E g x=0→Jump (marked f P k g b) q) := by
  let V := fiber (trunc f E P k b) k q
  choose F dF using fun z: ↥V=>chart_at f P k ha dc he hk z.property.1.1 z.property.2
    (hint _ z.property) (hr _ z.property.1.1)
  let W := marker (ev f E g) (ev f E (detPoly P))
  have h (z: ↥V):Stable W q z.val (F z).path∧(ev f E g z.val=0→Falls W q z.val (F z).path) := by
    apply marker_behavior (ev_cont f E (exp_cont he) _) (ev_cont f E (exp_cont he) _) _
      (F z).through (F z).cont
    · intro hg
      rw [ev_detPoly]
      exact ⟨_,hpos _ z.property.1.1 hg,dF z g⟩
    · rw [ev_detPoly]
      exact hr _ z.property.1.1
  have hs := fun z=>(h z).1
  have ht := trunc_data f P k ha he b
  refine ⟨local_decrease ha dc ht hfin (F := F) hs,?_⟩
  intro x hx hg
  exact local_jump ha dc ht hfin (F := F) hs ⟨x,hx⟩ ((h ⟨x,hx⟩).2 hg)
end TarskiDC.Reg.Signed
end
end
-- Module SignedPass
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
variable {M K:Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f:M →+* K} {n:ℕ} {P:Fin n→Poly M n} {k:Fin n} {x:Fin n→K}
theorem Pair.ev_comp (h:Pair f) (p:Poly M n) (y:Fin n→M):
    ev f E p (f∘y)=f (ev (RingHom.id M) E p y) := by
  have hg:graph E id (f∘y)=f∘graph E id y := by
    funext i
    cases i with
    | inl i=>rfl
    | inr i=>exact (h.exp (y i)).symm
  rw [ev,hg,ev,eval₂_comp_right,MvPolynomial.map_id]
theorem Pair.trunc_iff (h:Pair f) (P:Fin n→Poly M n) (k:Fin n) (c:M) (y:Fin n→M):
    y∈trunc (RingHom.id M) E P k c↔f∘y∈trunc f E P k (f c) := by
  have he:size (f∘y)=f (size y) := by simp [size]
  simp only [trunc,curve,Set.mem_setOf_eq,he,h.ev_comp,h.mono.le_iff_le,
    map_eq_zero_iff f f.injective]
theorem Pair.marker_iff (h:Pair f) (g J:Poly M n) (b:Bool) (y:Fin n→M):
    y∈marker (ev (RingHom.id M) E g) (ev (RingHom.id M) E J) b↔
    f∘y∈marker (ev f E g) (ev f E J) b := by
  have hp (x:M):0<f x↔0<x := by simpa using h.mono.lt_iff_lt (a := 0) (b := x)
  have hn (x:M):f x<0↔x<0 := by simpa using h.mono.lt_iff_lt (a := x) (b := 0)
  have hq (x:M):0≤f x↔0≤x := by simpa using h.mono.le_iff_le (a := 0) (b := x)
  cases b<;>simp only [marker,Set.mem_setOf_eq,h.ev_comp,hp,hn,hq]
theorem marked_def (b:Agrees K) (g:Poly M n) (c:K)
    (hf:∀t,(fiber (trunc f E P k c) k t).Finite):
    CountDef K (marked f P k g c) :=
  count_def b (trunc_def f P k b c)
    (marker_def b (ev_term f b g id) (ev_term f b (detPoly P) id)) hf
theorem Pair.lower_finite (h:Pair f) {c:M}
    (hf:∀t,(fiber (trunc f E P k (f c)) k t).Finite) (u:M):
    (fiber (trunc (RingHom.id M) E P k c) k u).Finite := by
  have hi:Function.Injective (fun y:Fin n→M=>f∘y) :=
    fun _ _ hy=>funext fun i=>f.injective (congrFun hy i)
  apply ((hf (f u)).preimage hi.injOn).subset
  intro y hy
  exact ⟨(h.trunc_iff _ _ _ _).mp hy.1,congrArg f hy.2⟩
theorem descend_transversal (h:Pair f) {l:ℕ} (ih:Below l)
    {s:Fin n→Bool} (hs:slots s<l)
    (hP:∀i,Clean s (P i)) (hk:P k=X (.inl k))
    (hr:∀y∈curve f E P k,(jac f E P y).det≠0)
    {g:Poly M n} (hpos:∀y∈curve f E P k,ev f E g y=0→0<ev f E (D P k g) y)
    (hx:x∈curve f E P k) (hg:ev f E g x=0)
    (hw:Wide f (x k)) (hb:∀i,∃b:M,|x i| ≤f b):
    ∃y,f∘y=x := by
  let:TopologicalSpace K := Preorder.topology K
  let:OrderTopology K := ⟨rfl⟩
  let:TopologicalSpace M := Preorder.topology M
  let:OrderTopology M := ⟨rfl⟩
  obtain ⟨c,u,v,hc,hu,hv,ht⟩ := truncate h ih hs hP hk hr hw hb
  have hd (y:Fin n→K) (hy:y∈curve f E P k) (t:M) (he:y k=f t):
      ∃z,f∘z=y :=
    ih h s hs y (slice_regular f E P k hP hk hy he (hr _ hy))
  have hfin (t:K):(fiber (trunc f E P k (f c)) k t).Finite :=
    (finite_fiber h ih hs hP hk hr t).subset fun _ h=>⟨h.1.1,h.2⟩
  have hm := marked_def h.a g c (h.lower_finite hfin)
  have hn := marked_def h.b g (f c) hfin
  have he (t:M):marked (RingHom.id M) P k g c t=marked f P k g (f c) (f t) :=
    count_eq f f.injective (h.trunc_iff P k c) (h.marker_iff g (detPoly P)) t
      (fun y hy=>hd y hy.1.1 t hy.2)
  have hu' (t:K) (hi:t∈Set.Icc (f u) (f v)) :=
    behavior f P k g h.b h.dk h.laws hk hr hpos (hfin t) (ht t hi)
  have hj := (hu' (x k) ⟨hu.le,hv.le⟩).2 x ⟨⟨hx,hc.le⟩,rfl⟩ hg
  obtain ⟨t,heq⟩ := descend_jump h.a h.b h.dm h.dk f h.mono hm hn he hu hv hw
    (fun t hi=>(hu' t hi).1) hj
  exact hd _ hx _ heq.symm
end TarskiDC.Reg.Signed
end
end
-- Module SignedWide
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift
variable {M K:Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f:M →+* K} {n l:ℕ} {s:Fin n→Bool} {x:Fin n→K}
theorem bounded_gap (h:Pair f) (b:BoundedAt l) (hs:slots s≤l)
    (hx:RegularOn f E s x) (p:Poly M n) (hc:Clean s p)
    (hp:0<ev f E p x):∃y:M,0<f y∧f y<ev f E p x := by
  obtain ⟨z,hz⟩ := b h _ _ ((slots_append s).trans_le hs)
    (recip_regular f E p hx hc hp.ne') (Fin.last n)
  simp only [recipVec,append_last] at hz
  have hlt:(ev f E p x)⁻¹ <f (z+1) := by
    rw [map_add,map_one]
    exact lt_of_le_of_lt ((le_abs_self _).trans hz) (lt_add_one _)
  have hz' := (inv_pos.mpr hp).trans hlt
  refine ⟨(z+1)⁻¹,?_,?_⟩
  · rw [map_inv₀];exact inv_pos.mpr hz'
  · rw [map_inv₀]
    exact (inv_lt_comm₀ hz' hp).mpr hlt
theorem bounded_wide (h:Pair f) (b:BoundedAt l) (hs:slots s≤l)
    (hx:RegularOn f E s x) (k:Fin n):Wide f (x k) := by
  constructor
  · intro a ha
    have e:ev f E (X (.inl k)-C a) x=x k-f a := by simp [ev,graph]
    obtain ⟨y,hp,hy⟩ := bounded_gap h b hs hx (X (.inl k)-C a) (by simp [Clean])
      (by rw [e];exact sub_pos.mpr ha)
    rw [e] at hy
    refine ⟨a+y,?_⟩
    rw [map_add]
    constructor<;>linarith
  · intro a ha
    have e:ev f E (C a-X (.inl k)) x=f a-x k := by simp [ev,graph]
    obtain ⟨y,hp,hy⟩ := bounded_gap h b hs hx (C a-X (.inl k)) (by simp [Clean])
      (by rw [e];exact sub_pos.mpr ha)
    rw [e] at hy
    refine ⟨a-y,?_⟩
    rw [map_sub]
    constructor<;>linarith
end TarskiDC.Reg.Signed
end
end
-- Module SignedStep
section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3
theorem bounded_step {l:ℕ} (hl:0<l) (ih:Below l) (hb:BoundedAt l):
    Below (l+1) := by
  intro M K _ _ _ _ _ _ _ _ f h n s hs x hx
  by_cases hlo:slots s<l
  · exact ih h s hlo x hx
  have hsl:slots s=l := by omega
  obtain ⟨p⟩ := projection_exists (hsl.symm▸hl:0<slots s) hx
  obtain ⟨u,hu,hreg⟩ := p.active
  have hu':slots u≤l := (hu.trans hsl).le
  have hwide := bounded_wide h hb hu' hreg p.k
  have hbnd := hb h u p.y hu' hreg
  obtain ⟨z,hz⟩ := descend_transversal h ih (p.fewer.trans_eq hsl)
    p.clean p.coord p.regular p.positive p.mem p.zero hwide hbnd
  exact ⟨z∘p.ι,(congrArg (fun y=>y∘p.ι) hz).trans p.lift⟩
end TarskiDC.Reg.Signed
end
-- Module TrueReflection
section
namespace TarskiDC
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
open Reg.Signed
theorem bounds_step:BoundsStep := by
  intro l hl ih
  apply @bounded_at Level.finite_bound l hl
  exact ih
theorem descent_step:DescentStep := by
  intro l hl ih hb
  apply @bounded_step l hl
  · exact ih
  · exact hb
theorem regular_range:Reg.RegularRange :=
  range_of_steps bounds_step descent_step
theorem true_back:TrueBack dcTheory ℝ :=
  Reg.regular_true_back regular_range
end TarskiDC
end
-- Module Final
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
open OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1
namespace TarskiDC
theorem semantic_of_two_pass (out:NoEscape) (ret:TrueBack dcTheory ℝ):SemanticStep := by
  intro h
  have:ℝ⊨dcTheory := dc_model_real
  have heq (M:Type) [L.Structure M] (hm:M⊨dcTheory):M≅[L] ℝ := by
    obtain ⟨N,_,_,_,_,hMN,_,_,_,⟨f⟩,_⟩ := embedded h M hm
    have hn:N⊨dcTheory := (Theory.model_iff _).mpr fun φ hφ=>
      (hMN.realize_sentence φ).mp ((Theory.model_iff _).mp hm φ hφ)
    exact hMN.trans (above_equiv dc_model_real (from_real out)
      (into_real dc_model_real full_ordered ret) hn f)
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ,fun M N=>(heq M M.is_model).trans (heq N N.is_model).symm⟩
end TarskiDC
theorem OMA.solution : OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1.H2 :=
  TarskiDC.h2_of_semantic (TarskiDC.semantic_of_two_pass TarskiDC.no_escape TarskiDC.true_back)
end
