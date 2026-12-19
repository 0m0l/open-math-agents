import OMAStatements.S_mo_328165
open scoped BigOperators Classical
namespace Mo328165
open OMA.S_mo_328165
def gammaToNat : Alphabet → ℕ
 | .blank=>0
 | .bit false=>1
 | .bit true=>2
 | .bra=>3
 | .ket=>4
 | .comma=>5
def binBits : ℕ → List Bool
 | 0=>[]
 | 1=>[true]
 | n + 2=>(decide ((n + 2) % 2=1)) :: binBits ((n + 2) / 2)
lemma posNum_cast_pos (p : PosNum) : 0 < (p : ℕ):=by
 induction p with
 | one=>simp
 | bit0 q ih=>rw [PosNum.cast_bit0];omega
 | bit1 q ih=>rw [PosNum.cast_bit1];omega
lemma binBits_two_mul (k : ℕ) (hk : 0 < k) :
  binBits (2 * k)=false :: binBits k:=by
 have hm : 2 * k=(2 * k - 2) + 2:=by omega
 conv_lhs=>rw [hm,binBits]
 have hdiv : ((2 * k - 2) + 2) / 2=k:=by omega
 simp only [hdiv,List.cons.injEq,and_true,decide_eq_false_iff_not]
 omega
lemma binBits_two_mul_add_one (k : ℕ) (hk : 0 < k) :
  binBits (2 * k + 1)=true :: binBits k:=by
 have hm : 2 * k + 1=(2 * k - 1) + 2:=by omega
 conv_lhs=>rw [hm,binBits]
 have hpar : ((2 * k - 1) + 2) % 2=1:=by omega
 have hdiv : ((2 * k - 1) + 2) / 2=k:=by omega
 simp [hpar,hdiv]
lemma encodePosNum_eq_binBits (p : PosNum) :
  Computability.encodePosNum p=binBits (p : ℕ):=by
 induction p with
 | one =>
  have h1 : (PosNum.one : ℕ)=1:=PosNum.cast_one
  rw [h1]
  simp [Computability.encodePosNum,binBits]
 | bit0 q ih =>
  have hq:=posNum_cast_pos q
  change false :: Computability.encodePosNum q=binBits (PosNum.bit0 q : ℕ)
  rw [ih,PosNum.cast_bit0,show (q : ℕ) + (q : ℕ)=2 * (q : ℕ) by omega,
   binBits_two_mul _ hq]
 | bit1 q ih =>
  have hq:=posNum_cast_pos q
  change true :: Computability.encodePosNum q=binBits (PosNum.bit1 q : ℕ)
  rw [ih,PosNum.cast_bit1,show (q : ℕ) + (q : ℕ) + 1=2 * (q : ℕ) + 1 by omega,
   binBits_two_mul_add_one _ hq]
lemma encodeNat_eq_binBits (n : ℕ) : Computability.encodeNat n=binBits n:=by
 unfold Computability.encodeNat
 have hcast : ((n : Num) : ℕ)=n:=by simp
 cases hn : (n : Num) with
 | zero =>
  rw [hn] at hcast
  have h0 : n=0:=by simpa using hcast.symm
  subst h0
  simp [Computability.encodeNum,binBits]
 | pos p =>
  rw [hn] at hcast
  have hp : (p : ℕ)=n:=by simpa using hcast
  rw [← hp]
  exact encodePosNum_eq_binBits p
lemma primrec_computability_encodeNat : Primrec Computability.encodeNat:=by
 let g : Unit → List (List Bool) → Option (List Bool):=fun _ prev =>
  if prev.length=0 then some []
  else if prev.length=1 then some [true]
  else (prev[prev.length / 2]?).map fun l=>(decide (prev.length % 2=1)) :: l
 have hg : Primrec₂ g:=by
  have hlen : Primrec (fun p : Unit × List (List Bool)=>p.2.length) :=
   Primrec.list_length.comp Primrec.snd
  have hdiv : Primrec (fun p : Unit × List (List Bool)=>p.2.length / 2) :=
   Primrec.nat_div.comp hlen (Primrec.const 2)
  have hmod : Primrec (fun p : Unit × List (List Bool)=>p.2.length % 2) :=
   Primrec.nat_mod.comp hlen (Primrec.const 2)
  have hget : Primrec (fun p : Unit × List (List Bool)=>p.2[p.2.length / 2]?) :=
   Primrec.list_getElem?.comp Primrec.snd hdiv
  have hbit : Primrec (fun p : Unit × List (List Bool)=>decide (p.2.length % 2=1)) :=
   Primrec.ite (Primrec.eq.comp hmod (Primrec.const 1)) (Primrec.const true) (Primrec.const false)
  have hstep : Primrec₂ (fun (p : Unit × List (List Bool)) (l : List Bool) =>
    some ((decide (p.2.length % 2=1)) :: l)) :=
   Primrec.option_some.comp (Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd)
  have hmap : Primrec (fun p : Unit × List (List Bool) =>
    (p.2[p.2.length / 2]?).bind fun l=>some ((decide (p.2.length % 2=1)) :: l)) :=
   Primrec.option_bind hget hstep
  have hmap' : Primrec (fun p : Unit × List (List Bool) =>
    (p.2[p.2.length / 2]?).map fun l=>(decide (p.2.length % 2=1)) :: l) :=
   hmap.of_eq fun p=>by cases p.2[p.2.length / 2]? <;> rfl
  exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0))
   (Primrec.const (some []))
   (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1))
    (Primrec.const (some [true]))
    hmap')
 have hrec:=Primrec.nat_strong_rec (fun (_ : Unit) n=>binBits n) hg (by
  intro _ n
  simp only [g,List.length_map,List.length_range]
  cases n with
  | zero=>simp [binBits]
  | succ m =>
   cases m with
   | zero=>simp [binBits]
   | succ k =>
    have h0 : k + 2 ≠ 0:=by omega
    have h1 : k + 2 ≠ 1:=by omega
    have hlt : (k + 2) / 2 < k + 2:=Nat.div_lt_self (by omega) (by omega)
    have hget : (List.map binBits (List.range (k + 2)))[(k + 2) / 2]? =
      some (binBits ((k + 2) / 2)):=by
     rw [List.getElem?_map,List.getElem?_range hlt]
     rfl
    change (if k + 2=0 then some [] else if k + 2=1 then some [true] else
     (List.map binBits (List.range (k + 2)))[(k + 2) / 2]?.map fun l =>
      (decide ((k + 2) % 2=1)) :: l)=some (binBits (k + 2))
    rw [if_neg h0,if_neg h1,hget,Option.map_some]
    conv_rhs=>rw [binBits])
 exact (hrec.comp (Primrec.const ()) Primrec.id).of_eq fun n=>(encodeNat_eq_binBits n).symm
lemma primrec_encodeNat_toNat : Primrec (fun n : ℕ => (encodeNat n).map gammaToNat):=by
 have h1 : Primrec (fun b : Bool=>gammaToNat (.bit b)) :=
  (Primrec.cond Primrec.id (Primrec.const 2) (Primrec.const 1)).of_eq fun b=>by
   cases b <;> rfl
 have h2 : Primrec (fun n : ℕ => (Computability.encodeNat n).map (fun b=>gammaToNat (.bit b))) :=
  Primrec.list_map primrec_computability_encodeNat (h1.comp Primrec.snd)
 have h3 : Primrec (fun n : ℕ =>
   (Computability.encodeNat n).map (fun b=>gammaToNat (.bit b)) ++ [5]) :=
  Primrec.list_append.comp h2 (Primrec.const [5])
 exact h3.of_eq fun n=>by
  simp [encodeNat,List.map_append,List.map_map,Function.comp_def,gammaToNat]
lemma primrec_encodeInt_toNat :
  Primrec (fun p : Bool × ℕ => (encodeInt (if p.1 then -(p.2 : ℤ) else (p.2 : ℤ))).map gammaToNat):=by
 have hneg : Primrec (fun p : Bool × ℕ => decide ((if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)) < 0)):=by
  have hpos : Primrec (fun p : Bool × ℕ =>
    bif p.1 then (if 0 < p.2 then true else false) else false) :=
   Primrec.cond Primrec.fst
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)
     (Primrec.const true) (Primrec.const false))
    (Primrec.const false)
  exact hpos.of_eq fun ⟨b,k⟩=>by
   cases b
   ·simp
   ·cases k with
    | zero=>simp
    | succ m =>
     change true=decide (-((m + 1 : ℕ) : ℤ) < 0)
     symm
     rw [decide_eq_true_eq]
     omega
 have hhead : Primrec (fun p : Bool × ℕ =>
   gammaToNat (.bit (decide ((if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)) < 0)))) :=
  (Primrec.cond hneg (Primrec.const 2) (Primrec.const 1)).of_eq fun p=>by
   cases decide ((if p.1=true then -(p.2 : ℤ) else (p.2 : ℤ)) < 0) <;> rfl
 have htail : Primrec (fun p : Bool × ℕ => (encodeNat p.2).map gammaToNat) :=
  primrec_encodeNat_toNat.comp Primrec.snd
 have hall:=Primrec.list_cons.comp hhead htail
 exact hall.of_eq fun ⟨b,k⟩=>by
  unfold encodeInt
  have habs : (if b then -(k : ℤ) else (k : ℤ)).natAbs=k:=by
   cases b <;> simp
  rw [habs]
  simp
lemma primrec2_of_snd {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
  {f : β → σ} (hf : Primrec f) : Primrec₂ (fun (_ : α) (b : β)=>f b) :=
 hf.comp Primrec.snd
lemma primrec_lookup1 {β : Type*} [Primcodable β] (tbl : List β) (d : β) :
  Primrec (fun i : ℕ => (tbl[i]?).getD d) :=
 (Primrec.option_casesOn (Primrec.list_getElem?.comp (Primrec.const tbl) Primrec.id)
  (Primrec.const d) Primrec₂.right).of_eq fun i=>by
  dsimp only [id]
  cases tbl[i]? <;> rfl
lemma primrec_lookup2 {β : Type*} [Primcodable β] (tbl : List (List β)) (d : β) :
  Primrec₂ (fun i j : ℕ => ((tbl[i]?).getD [] |> fun row=>(row[j]?).getD d)):=by
 have hrow : Primrec (fun p : ℕ × ℕ => (tbl[p.1]?).getD []) :=
  (primrec_lookup1 tbl []).comp Primrec.fst
 exact (Primrec.option_casesOn (Primrec.list_getElem?.comp hrow Primrec.snd)
  (Primrec.const d) Primrec₂.right).of_eq fun ⟨i,j⟩=>by
  dsimp only
  cases ((tbl[i]?).getD [])[j]? <;> rfl
lemma primrec_dispatch {α β : Type*} [Primcodable α] [Primcodable β]
  (fs : List (α → β)) (d : α → β)
  (hfs : ∀ f ∈ fs,Primrec f) (hd : Primrec d) :
  Primrec₂ (fun (i : ℕ) (a : α)=>(fs[i]?).getD d a):=by
 induction fs with
 | nil =>
  exact (hd.comp Primrec.snd).of_eq fun ⟨i,a⟩=>by simp
 | cons f rest ih =>
  have hf : Primrec f:=hfs f (List.mem_cons_self ..)
  have hrest : Primrec₂ (fun (i : ℕ) (a : α)=>(rest[i]?).getD d a) :=
   ih (fun g hg=>hfs g (List.mem_cons_of_mem _ hg))
  have hite : Primrec (fun p : ℕ × α =>
    if p.1=0 then f p.2 else (rest[p.1 - 1]?).getD d p.2) :=
   Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (hf.comp Primrec.snd)
    (hrest.comp (Primrec.pred.comp Primrec.fst) Primrec.snd)
  exact hite.of_eq fun ⟨i,a⟩=>by
   cases i with
   | zero=>simp
   | succ j=>simp
section SimTM2
variable (machine : Turing.TM2ComputableAux Alphabet Bool)
noncomputable def stmtSyms :
  Turing.TM2.Stmt machine.tm.Γ machine.tm.Λ machine.tm.σ →
   (k : machine.tm.K) → List (machine.tm.Γ k)
 | .push k' f q,k =>
   (if h : k'=k then
    (@Finset.univ machine.tm.σ machine.tm.σFin).toList.map fun v=>h ▸ f v
   else []) ++ stmtSyms q k
 | .peek _ _ q,k=>stmtSyms q k
 | .pop _ _ q,k=>stmtSyms q k
 | .load _ q,k=>stmtSyms q k
 | .branch _ q1 q2,k=>stmtSyms q1 k ++ stmtSyms q2 k
 | .goto _,_=>[]
 | .halt,_=>[]
noncomputable def syms (k : machine.tm.K) : List (machine.tm.Γ k) :=
 (if h : k=machine.tm.k₀ then
  (@Finset.univ (machine.tm.Γ machine.tm.k₀) machine.tm.Γk₀Fin).toList.map fun a=>h ▸ a
 else []) ++
 (if h : k=machine.tm.k₁ then
  [h ▸ machine.outputAlphabet.symm false,h ▸ machine.outputAlphabet.symm true]
 else []) ++
 ((@Finset.univ machine.tm.Λ machine.tm.ΛFin).toList.flatMap fun l=>stmtSyms machine (machine.tm.m l) k)
lemma mem_syms_k0 (a : machine.tm.Γ machine.tm.k₀) : a ∈ syms machine machine.tm.k₀ := by
 unfold syms
 rw [List.mem_append,List.mem_append]
 left;left
 simp only [↓reduceDIte,List.mem_map,Finset.mem_toList]
 exact ⟨a,@Finset.mem_univ _ machine.tm.Γk₀Fin a,rfl⟩
lemma mem_syms_of_stmt (l : machine.tm.Λ) (k : machine.tm.K) {a : machine.tm.Γ k}
  (ha : a ∈ stmtSyms machine (machine.tm.m l) k) : a ∈ syms machine k:=by
 unfold syms
 rw [List.mem_append]
 right
 rw [List.mem_flatMap]
 exact ⟨l,Finset.mem_toList.mpr (@Finset.mem_univ _ machine.tm.ΛFin l),ha⟩
abbrev EncCfg:=Option ℕ × ℕ × List (List ℕ)
noncomputable def nK : ℕ := @Fintype.card machine.tm.K machine.tm.kFin
noncomputable def nΛ : ℕ := @Fintype.card machine.tm.Λ machine.tm.ΛFin
noncomputable def nσ : ℕ := @Fintype.card machine.tm.σ machine.tm.σFin
noncomputable def eK : machine.tm.K ≃ Fin (nK machine) :=
 @Fintype.equivFin machine.tm.K machine.tm.kFin
noncomputable def eΛ : machine.tm.Λ ≃ Fin (nΛ machine) :=
 @Fintype.equivFin machine.tm.Λ machine.tm.ΛFin
noncomputable def eσ : machine.tm.σ ≃ Fin (nσ machine) :=
 @Fintype.equivFin machine.tm.σ machine.tm.σFin
noncomputable def symIdx (k : machine.tm.K) (a : machine.tm.Γ k) : ℕ := (syms machine k).idxOf a
lemma getElem?_symIdx {k : machine.tm.K} {a : machine.tm.Γ k} (ha : a ∈ syms machine k) :
  (syms machine k)[symIdx machine k a]? = some a:=by
 unfold symIdx
 have hlt : (syms machine k).idxOf a < (syms machine k).length:=List.idxOf_lt_length_iff.mpr ha
 rw [List.getElem?_eq_getElem hlt,List.getElem_idxOf]
def StkRel (S : (k : machine.tm.K) → List (machine.tm.Γ k)) (stks : List (List ℕ)) : Prop :=
 stks.length=nK machine ∧
 ∀ k : machine.tm.K,∃ l : List ℕ,
  stks[(eK machine k).val]? = some l ∧
  l.map (fun i=>(syms machine k)[i]?)=(S k).map some
def CfgRel (c : machine.tm.Cfg) (e : EncCfg) : Prop :=
 e.1=c.l.map (fun l=>(eΛ machine l).val) ∧
 e.2.1=(eσ machine c.var).val ∧
 StkRel machine c.stk e.2.2
def OptCfgRel : Option machine.tm.Cfg → Option EncCfg → Prop
 | none,none=>True
 | some c,some e=>CfgRel machine c e
 | _,_=>False
noncomputable def evalStmtEnc :
  Turing.TM2.Stmt machine.tm.Γ machine.tm.Λ machine.tm.σ → ℕ × List (List ℕ) → EncCfg
 | .push k f q,(v,stks) =>
   let tbl : List ℕ := List.ofFn fun i : Fin (nσ machine) =>
    symIdx machine k (f ((eσ machine).symm i))
   let sym:=(tbl[v]?).getD 0
   let ki:=(eK machine k).val
   let cur:=(stks[ki]?).getD []
   evalStmtEnc q (v,stks.set ki (sym :: cur))
 | .peek k f q,(v,stks) =>
   let ki:=(eK machine k).val
   let cur:=(stks[ki]?).getD []
   let tbl : List (List ℕ):=List.ofFn fun i : Fin (nσ machine) =>
    (eσ machine (f ((eσ machine).symm i) none)).val ::
    (syms machine k).map fun a=>(eσ machine (f ((eσ machine).symm i) (some a))).val
   let col:=match cur.head? with | none=>0 | some idx=>idx + 1
   let v':=((tbl[v]?).getD [] |> fun row=>(row[col]?).getD 0)
   evalStmtEnc q (v',stks)
 | .pop k f q,(v,stks) =>
   let ki:=(eK machine k).val
   let cur:=(stks[ki]?).getD []
   let tbl : List (List ℕ):=List.ofFn fun i : Fin (nσ machine) =>
    (eσ machine (f ((eσ machine).symm i) none)).val ::
    (syms machine k).map fun a=>(eσ machine (f ((eσ machine).symm i) (some a))).val
   let col:=match cur.head? with | none=>0 | some idx=>idx + 1
   let v':=((tbl[v]?).getD [] |> fun row=>(row[col]?).getD 0)
   evalStmtEnc q (v',stks.set ki cur.tail)
 | .load f q,(v,stks) =>
   let tbl : List ℕ := List.ofFn fun i : Fin (nσ machine) =>
    (eσ machine (f ((eσ machine).symm i))).val
   evalStmtEnc q ((tbl[v]?).getD 0,stks)
 | .branch f q1 q2,(v,stks) =>
   let tbl : List Bool:=List.ofFn fun i : Fin (nσ machine) =>
    f ((eσ machine).symm i)
   bif (tbl[v]?).getD false then evalStmtEnc q1 (v,stks) else evalStmtEnc q2 (v,stks)
 | .goto f,(v,stks) =>
   let tbl : List ℕ := List.ofFn fun i : Fin (nσ machine) =>
    (eΛ machine (f ((eσ machine).symm i))).val
   (some ((tbl[v]?).getD 0),v,stks)
 | .halt,(v,stks) =>
   (none,v,stks)
lemma primrec_getD_list {α : Type*} [Primcodable α] (ki : ℕ) :
  Primrec (fun p : α × List (List ℕ)=>(p.2[ki]?).getD []) :=
 (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.snd (Primrec.const ki))
  (Primrec.const []) Primrec₂.right).of_eq fun p=>by
  dsimp only
  cases p.2[ki]? <;> rfl
lemma primrec_head_col {α : Type*} [Primcodable α] (ki : ℕ) :
  Primrec (fun p : α × List (List ℕ) =>
   match ((p.2[ki]?).getD []).head? with | none=>0 | some idx=>idx + 1):=by
 have hcur : Primrec (fun p : α × List (List ℕ)=>(p.2[ki]?).getD []):=primrec_getD_list ki
 have hsucc : Primrec₂ (fun (_ : α × List (List ℕ)) (idx : ℕ)=>idx + 1) :=
  primrec2_of_snd Primrec.succ
 exact (Primrec.option_casesOn (Primrec.list_head?.comp hcur) (Primrec.const 0) hsucc).of_eq fun p=>by
  dsimp only
  cases ((p.2[ki]?).getD []).head? <;> rfl
lemma primrec_evalStmtEnc (q : Turing.TM2.Stmt machine.tm.Γ machine.tm.Λ machine.tm.σ) :
  Primrec (evalStmtEnc machine q):=by
 induction q with
 | push k f q ih =>
  let tbl : List ℕ := List.ofFn fun i : Fin (nσ machine) =>
   symIdx machine k (f ((eσ machine).symm i))
  let ki:=(eK machine k).val
  have hsym : Primrec (fun p : ℕ × List (List ℕ)=>(tbl[p.1]?).getD 0) :=
   (primrec_lookup1 tbl 0).comp Primrec.fst
  have hcur : Primrec (fun p : ℕ × List (List ℕ)=>(p.2[ki]?).getD []) :=
   primrec_getD_list ki
  have hnew : Primrec (fun p : ℕ × List (List ℕ)=>((tbl[p.1]?).getD 0) :: (p.2[ki]?).getD []) :=
   Primrec.list_cons.comp hsym hcur
  have hset : Primrec (fun p : ℕ × List (List ℕ)=>p.2.set ki (((tbl[p.1]?).getD 0) :: (p.2[ki]?).getD [])) :=
   Primrec.list_set.comp Primrec.snd (Primrec.pair (Primrec.const ki) hnew)
  exact ih.comp (Primrec.pair Primrec.fst hset)
 | peek k f q ih =>
  let ki:=(eK machine k).val
  let tbl : List (List ℕ):=List.ofFn fun i : Fin (nσ machine) =>
   (eσ machine (f ((eσ machine).symm i) none)).val ::
   (syms machine k).map fun a=>(eσ machine (f ((eσ machine).symm i) (some a))).val
  have hcol : Primrec (fun p : ℕ × List (List ℕ) =>
    match ((p.2[ki]?).getD []).head? with | none=>0 | some idx=>idx + 1) :=
   primrec_head_col ki
  have hv' : Primrec (fun p : ℕ × List (List ℕ) =>
    ((tbl[p.1]?).getD [] |> fun row =>
     (row[match ((p.2[ki]?).getD []).head? with | none=>0 | some idx=>idx + 1]?).getD 0)) :=
   (primrec_lookup2 tbl 0).comp Primrec.fst hcol
  exact ih.comp (Primrec.pair hv' Primrec.snd)
 | pop k f q ih =>
  let ki:=(eK machine k).val
  let tbl : List (List ℕ):=List.ofFn fun i : Fin (nσ machine) =>
   (eσ machine (f ((eσ machine).symm i) none)).val ::
   (syms machine k).map fun a=>(eσ machine (f ((eσ machine).symm i) (some a))).val
  have hcur : Primrec (fun p : ℕ × List (List ℕ)=>(p.2[ki]?).getD []) :=
   primrec_getD_list ki
  have hcol : Primrec (fun p : ℕ × List (List ℕ) =>
    match ((p.2[ki]?).getD []).head? with | none=>0 | some idx=>idx + 1) :=
   primrec_head_col ki
  have hv' : Primrec (fun p : ℕ × List (List ℕ) =>
    ((tbl[p.1]?).getD [] |> fun row =>
     (row[match ((p.2[ki]?).getD []).head? with | none=>0 | some idx=>idx + 1]?).getD 0)) :=
   (primrec_lookup2 tbl 0).comp Primrec.fst hcol
  have hset : Primrec (fun p : ℕ × List (List ℕ)=>p.2.set ki ((p.2[ki]?).getD []).tail) :=
   Primrec.list_set.comp Primrec.snd (Primrec.pair (Primrec.const ki) (Primrec.list_tail.comp hcur))
  exact ih.comp (Primrec.pair hv' hset)
 | load f q ih =>
  let tbl : List ℕ := List.ofFn fun i : Fin (nσ machine) =>
   (eσ machine (f ((eσ machine).symm i))).val
  have hv' : Primrec (fun p : ℕ × List (List ℕ)=>(tbl[p.1]?).getD 0) :=
   (primrec_lookup1 tbl 0).comp Primrec.fst
  exact ih.comp (Primrec.pair hv' Primrec.snd)
 | branch f q1 q2 ih1 ih2 =>
  let tbl : List Bool:=List.ofFn fun i : Fin (nσ machine) =>
   f ((eσ machine).symm i)
  have hb : Primrec (fun p : ℕ × List (List ℕ)=>(tbl[p.1]?).getD false) :=
   (primrec_lookup1 tbl false).comp Primrec.fst
  exact Primrec.cond hb ih1 ih2
 | goto f =>
  let tbl : List ℕ := List.ofFn fun i : Fin (nσ machine) =>
   (eΛ machine (f ((eσ machine).symm i))).val
  have hl : Primrec (fun p : ℕ × List (List ℕ)=>some ((tbl[p.1]?).getD 0)) :=
   Primrec.option_some.comp ((primrec_lookup1 tbl 0).comp Primrec.fst)
  exact Primrec.pair hl (Primrec.pair Primrec.fst Primrec.snd)
 | halt =>
  exact Primrec.pair (Primrec.const none) (Primrec.pair Primrec.fst Primrec.snd)
lemma evalStmtEnc_sound (q : Turing.TM2.Stmt machine.tm.Γ machine.tm.Λ machine.tm.σ)
  (hpush : ∀ k a,a ∈ stmtSyms machine q k → a ∈ syms machine k)
  (v : machine.tm.σ) (S : (k : machine.tm.K) → List (machine.tm.Γ k)) (stks : List (List ℕ))
  (hS : StkRel machine S stks) :
  CfgRel machine (@Turing.TM2.stepAux _ _ _ _ machine.tm.kDecidableEq q v S)
   (evalStmtEnc machine q ((eσ machine v).val,stks)):=by
 induction q generalizing v S stks with
 | push k f q ih =>
  simp only [Turing.TM2.stepAux,evalStmtEnc]
  have hfv : f v ∈ syms machine k:=by
   apply hpush k (f v)
   simp only [stmtSyms,↓reduceDIte,List.mem_append,List.mem_map,Finset.mem_toList]
   left
   exact ⟨v,@Finset.mem_univ _ machine.tm.σFin v,rfl⟩
  have htbl : ((List.ofFn fun i : Fin (nσ machine) =>
    symIdx machine k (f ((eσ machine).symm i)))[(eσ machine v).val]?).getD 0 =
    symIdx machine k (f v):=by
   rw [List.getElem?_ofFn]
   simp [(eσ machine v).isLt]
  rw [htbl]
  obtain ⟨hlen,hmap⟩:=hS
  obtain ⟨lk,hlk_get,hlk_map⟩:=hmap k
  have hcur : (stks[(eK machine k).val]?).getD []=lk:=by
   rw [hlk_get];rfl
  rw [hcur]
  apply ih
  ·intro k' a ha
   apply hpush k' a
   simp only [stmtSyms,List.mem_append]
   exact Or.inr ha
  ·refine ⟨by rw [List.length_set,hlen],fun k' => ?_⟩
   by_cases hk : k'=k
   ·subst hk
    refine ⟨symIdx machine k' (f v) :: lk,?_,?_⟩
    ·have hlt : (eK machine k').val < stks.length:=by rw [hlen];exact (eK machine k').isLt
     rw [List.getElem?_set_self hlt]
    ·simp [Function.update_self,getElem?_symIdx machine hfv,hlk_map]
   ·obtain ⟨lk',hlk'_get,hlk'_map⟩:=hmap k'
    refine ⟨lk',?_,?_⟩
    ·have hne : (eK machine k).val ≠ (eK machine k').val:=by
      intro heq
      exact hk ((eK machine).injective (Fin.ext heq)).symm
     rw [List.getElem?_set_ne hne,hlk'_get]
    ·simp [Function.update_of_ne hk,hlk'_map]
 | peek k f q ih =>
  simp only [Turing.TM2.stepAux,evalStmtEnc]
  obtain ⟨hlen,hmap⟩:=hS
  obtain ⟨lk,hlk_get,hlk_map⟩:=hmap k
  have hcur : (stks[(eK machine k).val]?).getD []=lk:=by rw [hlk_get];rfl
  rw [hcur]
  have hrow : ((List.ofFn fun i : Fin (nσ machine) =>
    (eσ machine (f ((eσ machine).symm i) none)).val ::
    (syms machine k).map fun a=>(eσ machine (f ((eσ machine).symm i) (some a))).val)[(eσ machine v).val]?).getD [] =
    (eσ machine (f v none)).val ::
    (syms machine k).map fun a=>(eσ machine (f v (some a))).val:=by
   rw [List.getElem?_ofFn]
   simp [(eσ machine v).isLt]
  rw [hrow]
  have hv' : (((eσ machine (f v none)).val ::
    (syms machine k).map fun a=>(eσ machine (f v (some a))).val)[match lk.head? with
     | none=>0
     | some idx=>idx + 1]?).getD 0 =
    (eσ machine (f v (S k).head?)).val:=by
   cases hlk : lk with
   | nil =>
    have hSk : S k=[]:=by
     have:=congrArg List.length hlk_map
     simp [hlk] at this
     exact List.eq_nil_of_length_eq_zero this.symm
    simp [hSk]
   | cons idx rest =>
    cases hSk : S k with
    | nil =>
     have:=congrArg List.length hlk_map
     simp [hlk,hSk] at this
    | cons a as =>
     simp only [hlk,hSk,List.map_cons,List.cons.injEq] at hlk_map
     simp only [List.head?_cons,List.getElem?_cons_succ,List.getElem?_map,hlk_map.1,
      Option.map_some,Option.getD_some]
  rw [hv']
  exact ih (fun k' a ha=>hpush k' a ha) (f v (S k).head?) S stks ⟨hlen,hmap⟩
 | pop k f q ih =>
  simp only [Turing.TM2.stepAux,evalStmtEnc]
  obtain ⟨hlen,hmap⟩:=hS
  obtain ⟨lk,hlk_get,hlk_map⟩:=hmap k
  have hcur : (stks[(eK machine k).val]?).getD []=lk:=by rw [hlk_get];rfl
  rw [hcur]
  have hrow : ((List.ofFn fun i : Fin (nσ machine) =>
    (eσ machine (f ((eσ machine).symm i) none)).val ::
    (syms machine k).map fun a=>(eσ machine (f ((eσ machine).symm i) (some a))).val)[(eσ machine v).val]?).getD [] =
    (eσ machine (f v none)).val ::
    (syms machine k).map fun a=>(eσ machine (f v (some a))).val:=by
   rw [List.getElem?_ofFn]
   simp [(eσ machine v).isLt]
  rw [hrow]
  have hv' : (((eσ machine (f v none)).val ::
    (syms machine k).map fun a=>(eσ machine (f v (some a))).val)[match lk.head? with
     | none=>0
     | some idx=>idx + 1]?).getD 0 =
    (eσ machine (f v (S k).head?)).val:=by
   cases hlk : lk with
   | nil =>
    have hSk : S k=[]:=by
     have:=congrArg List.length hlk_map
     simp [hlk] at this
     exact List.eq_nil_of_length_eq_zero this.symm
    simp [hSk]
   | cons idx rest =>
    cases hSk : S k with
    | nil =>
     have:=congrArg List.length hlk_map
     simp [hlk,hSk] at this
    | cons a as =>
     simp only [hlk,hSk,List.map_cons,List.cons.injEq] at hlk_map
     simp only [List.head?_cons,List.getElem?_cons_succ,List.getElem?_map,hlk_map.1,
      Option.map_some,Option.getD_some]
  rw [hv']
  apply ih (fun k' a ha=>hpush k' a ha)
  refine ⟨by rw [List.length_set,hlen],fun k' => ?_⟩
  by_cases hk : k'=k
  ·subst hk
   refine ⟨lk.tail,?_,?_⟩
   ·have hlt : (eK machine k').val < stks.length:=by rw [hlen];exact (eK machine k').isLt
    rw [List.getElem?_set_self hlt]
   ·simp only [Function.update_self]
    cases hlk : lk with
    | nil =>
     have hSk : S k'=[]:=by
      have:=congrArg List.length hlk_map
      simp [hlk] at this
      exact List.eq_nil_of_length_eq_zero this.symm
     simp [hSk]
    | cons idx rest =>
     cases hSk : S k' with
     | nil =>
      have:=congrArg List.length hlk_map
      simp [hlk,hSk] at this
     | cons a as =>
      simp only [hlk,hSk,List.map_cons,List.cons.injEq] at hlk_map
      simp [hlk_map.2]
  ·obtain ⟨lk',hlk'_get,hlk'_map⟩:=hmap k'
   refine ⟨lk',?_,?_⟩
   ·have hne : (eK machine k).val ≠ (eK machine k').val:=by
     intro heq
     exact hk ((eK machine).injective (Fin.ext heq)).symm
    rw [List.getElem?_set_ne hne,hlk'_get]
   ·simp [hk,hlk'_map]
 | load f q ih =>
  simp only [Turing.TM2.stepAux,evalStmtEnc]
  have htbl : ((List.ofFn fun i : Fin (nσ machine) =>
    (eσ machine (f ((eσ machine).symm i))).val)[(eσ machine v).val]?).getD 0 =
    (eσ machine (f v)).val:=by
   rw [List.getElem?_ofFn]
   simp [(eσ machine v).isLt]
  rw [htbl]
  exact ih (fun k' a ha=>hpush k' a ha) (f v) S stks hS
 | branch f q1 q2 ih1 ih2 =>
  simp only [Turing.TM2.stepAux,evalStmtEnc]
  have htbl : ((List.ofFn fun i : Fin (nσ machine) =>
    f ((eσ machine).symm i))[(eσ machine v).val]?).getD false=f v:=by
   rw [List.getElem?_ofFn]
   simp [(eσ machine v).isLt]
  rw [htbl]
  cases hfv : f v
  ·simp only [cond_false]
   exact ih2 (fun k' a ha=>hpush k' a (List.mem_append_right _ ha)) v S stks hS
  ·simp only [cond_true]
   exact ih1 (fun k' a ha=>hpush k' a (List.mem_append_left _ ha)) v S stks hS
 | goto f =>
  simp only [Turing.TM2.stepAux,evalStmtEnc]
  have htbl : ((List.ofFn fun i : Fin (nσ machine) =>
    (eΛ machine (f ((eσ machine).symm i))).val)[(eσ machine v).val]?).getD 0 =
    (eΛ machine (f v)).val:=by
   rw [List.getElem?_ofFn]
   simp [(eσ machine v).isLt]
  rw [htbl]
  exact ⟨rfl,rfl,hS⟩
 | halt =>
  exact ⟨rfl,rfl,hS⟩
noncomputable def stepEnc (e : EncCfg) : Option EncCfg :=
 let fs : List (ℕ × List (List ℕ) → EncCfg) :=
  List.ofFn fun i : Fin (nΛ machine) =>
   evalStmtEnc machine (machine.tm.m ((eΛ machine).symm i))
 match e.1 with
 | none=>none
 | some l=>some ((fs[l]?).getD (fun p=>(none,p)) e.2)
lemma primrec_stepEnc : Primrec (stepEnc machine):=by
 let fs : List (ℕ × List (List ℕ) → EncCfg) :=
  List.ofFn fun i : Fin (nΛ machine) =>
   evalStmtEnc machine (machine.tm.m ((eΛ machine).symm i))
 have hfs : ∀ f ∈ fs,Primrec f:=by
  intro f hf
  rw [List.mem_ofFn] at hf
  rcases hf with ⟨i,rfl⟩
  exact primrec_evalStmtEnc machine _
 have hd : Primrec (fun p : ℕ × List (List ℕ)=>((none : Option ℕ),p)) :=
  Primrec.pair (Primrec.const none) Primrec.id
 have hdisp:=primrec_dispatch fs _ hfs hd
 have hsome : Primrec₂ (fun (e : EncCfg) (l : ℕ) =>
   some ((fs[l]?).getD (fun p=>(none,p)) e.2)) :=
  Primrec.option_some.comp (hdisp.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
 exact (Primrec.option_casesOn Primrec.fst (Primrec.const none) hsome).of_eq fun e=>by
  unfold stepEnc
  dsimp only
  cases e.1 <;> rfl
lemma stepEnc_sound {c : machine.tm.Cfg} {e : EncCfg} (h : CfgRel machine c e) :
  OptCfgRel machine (machine.tm.step c) (stepEnc machine e):=by
 rcases h with ⟨hl,hv,hstk⟩
 rcases c with ⟨cl,cv,cstk⟩
 rcases e with ⟨el,ev,estks⟩
 simp only at hl hv hstk
 subst hl;subst hv
 cases cl with
 | none =>
  simp [Turing.FinTM2.step,Turing.TM2.step,stepEnc,OptCfgRel]
 | some l =>
  simp only [Turing.FinTM2.step,Turing.TM2.step,stepEnc,Option.map_some,OptCfgRel]
  have hget : ((List.ofFn fun i : Fin (nΛ machine) =>
    evalStmtEnc machine (machine.tm.m ((eΛ machine).symm i)))[(eΛ machine l).val]?).getD
     (fun p=>(none,p)) ((eσ machine cv).val,estks) =
    evalStmtEnc machine (machine.tm.m l) ((eσ machine cv).val,estks):=by
   rw [List.getElem?_ofFn]
   simp [(eΛ machine l).isLt]
  rw [hget]
  exact evalStmtEnc_sound machine (machine.tm.m l)
   (fun k a ha=>mem_syms_of_stmt machine l k ha) cv cstk estks hstk
lemma iter_stepEnc_sound (t : ℕ) {c : Option machine.tm.Cfg} {e : Option EncCfg}
  (h : OptCfgRel machine c e) :
  OptCfgRel machine ((flip bind machine.tm.step)^[t] c) ((flip bind (stepEnc machine))^[t] e):=by
 induction t generalizing c e with
 | zero=>exact h
 | succ t ih =>
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
  apply ih
  cases c with
  | none =>
   cases e with
   | none=>trivial
   | some _=>exact False.elim h
  | some c' =>
   cases e with
   | none=>exact False.elim h
   | some e'=>exact stepEnc_sound machine h
noncomputable def initEnc (wordNats : List ℕ) : EncCfg :=
 let alphTbl : List ℕ :=
  [symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .blank),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm (.bit false)),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm (.bit true)),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .bra),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .ket),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .comma)]
 let inputIdxs:=wordNats.map fun x=>(alphTbl[x]?).getD 0
 let stks:=(List.replicate (nK machine) ([] : List ℕ)).set (eK machine machine.tm.k₀).val inputIdxs
 (some (eΛ machine machine.tm.main).val,(eσ machine machine.tm.initialState).val,stks)
lemma primrec_initEnc : Primrec (initEnc machine):=by
 let alphTbl : List ℕ :=
  [symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .blank),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm (.bit false)),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm (.bit true)),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .bra),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .ket),
   symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .comma)]
 have hmap : Primrec (fun l : List ℕ => l.map fun x=>(alphTbl[x]?).getD 0) :=
  Primrec.list_map Primrec.id ((primrec_lookup1 alphTbl 0).comp Primrec.snd)
 have hstks : Primrec (fun l : List ℕ =>
   (List.replicate (nK machine) ([] : List ℕ)).set (eK machine machine.tm.k₀).val
    (l.map fun x=>(alphTbl[x]?).getD 0)) :=
  Primrec.list_set.comp (Primrec.const _) (Primrec.pair (Primrec.const _) hmap)
 exact Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _) hstks)
lemma initEnc_sound (word : List Alphabet) :
  CfgRel machine
   (Turing.initList machine.tm (word.map machine.inputAlphabet.symm))
   (initEnc machine (word.map gammaToNat)):=by
 refine ⟨rfl,rfl,?_⟩
 refine ⟨by simp [initEnc],fun k => ?_⟩
 by_cases hk : k=machine.tm.k₀
 ·subst hk
  let alphTbl : List ℕ :=
   [symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .blank),
    symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm (.bit false)),
    symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm (.bit true)),
    symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .bra),
    symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .ket),
    symIdx machine machine.tm.k₀ (machine.inputAlphabet.symm .comma)]
  refine ⟨(word.map gammaToNat).map (fun x=>(alphTbl[x]?).getD 0),?_,?_⟩
  ·simp only [initEnc]
   have hlt : (eK machine machine.tm.k₀).val < (List.replicate (nK machine) ([] : List ℕ)).length:=by
    simp [(eK machine machine.tm.k₀).isLt]
   rw [List.getElem?_set_self hlt]
  ·simp only [Turing.initList,↓reduceDIte]
   change ((word.map gammaToNat).map (fun x=>(alphTbl[x]?).getD 0)).map
     (fun i=>(syms machine machine.tm.k₀)[i]?) =
    (word.map machine.inputAlphabet.symm).map some
   rw [List.map_map,List.map_map,List.map_map]
   apply List.map_congr_left
   intro a _
   simp only [Function.comp_def]
   cases a with
   | blank=>exact getElem?_symIdx machine (mem_syms_k0 machine _)
   | bit b=>cases b <;> exact getElem?_symIdx machine (mem_syms_k0 machine _)
   | bra=>exact getElem?_symIdx machine (mem_syms_k0 machine _)
   | ket=>exact getElem?_symIdx machine (mem_syms_k0 machine _)
   | comma=>exact getElem?_symIdx machine (mem_syms_k0 machine _)
 ·refine ⟨[],?_,?_⟩
  ·simp only [initEnc]
   have hne : (eK machine machine.tm.k₀).val ≠ (eK machine k).val:=by
    intro heq
    exact hk ((eK machine).injective (Fin.ext heq)).symm
   rw [List.getElem?_set_ne hne,List.getElem?_replicate]
   simp [(eK machine k).isLt]
  ·simp [Turing.initList,hk]
lemma tm2_step_none_of_halted {t : ℕ} {c : Option machine.tm.Cfg}
  (h : (flip bind machine.tm.step)^[t] c=none) :
  ∀ s : ℕ,(flip bind machine.tm.step)^[t + s] c=none:=by
 intro s
 induction s with
 | zero=>exact h
 | succ s ih =>
  rw [show t + (s + 1)=(t + s) + 1 by omega,Function.iterate_succ_apply',ih]
  rfl
lemma tm2_not_halted_before {c0 : machine.tm.Cfg} {hout : machine.tm.Cfg} {t : ℕ}
  (heval : (flip bind machine.tm.step)^[t] (some c0)=some hout)
  {s : ℕ} (hs : s < t) :
  ∃ cs : machine.tm.Cfg,(flip bind machine.tm.step)^[s] (some c0)=some cs ∧ cs.l.isSome:=by
 cases hcs : (flip bind machine.tm.step)^[s] (some c0) with
 | none =>
  have hnone:=tm2_step_none_of_halted machine hcs (t - s)
  rw [Nat.add_sub_cancel' (le_of_lt hs)] at hnone
  rw [hnone] at heval
  cases heval
 | some cs =>
  refine ⟨cs,rfl,?_⟩
  cases hcl : cs.l with
  | none =>
   have hstep : (flip bind machine.tm.step)^[s + 1] (some c0)=none:=by
    rw [Function.iterate_succ_apply',hcs]
    change machine.tm.step cs=none
    rcases cs with ⟨cl,cv,cstk⟩
    simp only at hcl
    subst hcl
    rfl
   have hnone:=tm2_step_none_of_halted machine hstep (t - (s + 1))
   rw [Nat.add_sub_cancel' hs] at hnone
   rw [hnone] at heval
   cases heval
  | some _=>rfl
theorem tm2_decider_computable
  (wordFn : ℕ → List Alphabet)
  (hword : Primrec (fun n=>(wordFn n).map gammaToNat))
  (answerFn : ℕ → Bool)
  (hrun : ∀ n : ℕ,∃ time : ℕ,Nonempty
   (Turing.TM2OutputsInTime machine.tm
    ((wordFn n).map machine.inputAlphabet.symm)
    (some ([answerFn n].map machine.outputAlphabet.symm)) time)) :
  Computable answerFn:=by
 let runEnc : ℕ → ℕ → Option EncCfg:=fun n t =>
  (flip bind (stepEnc machine))^[t] (some (initEnc machine ((wordFn n).map gammaToNat)))
 have hrunEnc : Primrec₂ runEnc:=by
  have hstep_opt : Primrec (fun o : Option EncCfg=>o.bind (stepEnc machine)) :=
   Primrec.option_bind Primrec.id ((primrec_stepEnc machine).comp Primrec.snd)
  have hinit : Primrec (fun n : ℕ => some (initEnc machine ((wordFn n).map gammaToNat))) :=
   Primrec.option_some.comp ((primrec_initEnc machine).comp hword)
  exact Primrec.nat_iterate Primrec.snd (hinit.comp Primrec.fst) (hstep_opt.comp Primrec.snd)
 let isHalted : ℕ → ℕ → Bool:=fun n t =>
  match runEnc n t with
  | some (none,_,_)=>true
  | _=>false
 have hisHalted : Primrec₂ isHalted:=by
  have hinner : Primrec₂ (fun (_ : Option EncCfg) (e : EncCfg) =>
    match e.1 with | none=>true | some _=>false) :=
   (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
    (Primrec.const true) (Primrec₂.const false)).of_eq fun p=>by
    dsimp only
    cases p.2.1 <;> rfl
  have hchk : Primrec (fun o : Option EncCfg =>
    match o with | some (none,_,_)=>true | _=>false) :=
   (Primrec.option_casesOn Primrec.id (Primrec.const false) hinner).of_eq fun o=>by
    dsimp only [id]
    cases o with
    | none=>rfl
    | some e =>
     rcases e with ⟨el,ev,estks⟩
     cases el <;> rfl
  exact hchk.comp hrunEnc
 let outTbl : List Bool:=(syms machine machine.tm.k₁).map fun a=>machine.outputAlphabet a
 let readOut : Option EncCfg → Bool:=fun o =>
  match o with
  | some (_,_,stks) =>
    match ((stks[(eK machine machine.tm.k₁).val]?).getD []).head? with
    | some idx=>(outTbl[idx]?).getD false
    | none=>false
  | none=>false
 have hreadOut : Primrec readOut:=by
  have hstk : Primrec (fun e : EncCfg=>(e.2.2[(eK machine machine.tm.k₁).val]?).getD []) :=
   (Primrec.option_casesOn
    (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (eK machine machine.tm.k₁).val))
    (Primrec.const []) Primrec₂.right).of_eq fun e=>by
    dsimp only
    cases e.2.2[(eK machine machine.tm.k₁).val]? <;> rfl
  have hhead : Primrec (fun e : EncCfg=>((e.2.2[(eK machine machine.tm.k₁).val]?).getD []).head?) :=
   Primrec.list_head?.comp hstk
  have hinner : Primrec (fun e : EncCfg =>
    match ((e.2.2[(eK machine machine.tm.k₁).val]?).getD []).head? with
    | some idx=>(outTbl[idx]?).getD false
    | none=>false) :=
   (Primrec.option_casesOn hhead (Primrec.const false)
    (primrec2_of_snd (primrec_lookup1 outTbl false))).of_eq fun e=>by
    dsimp only
    cases ((e.2.2[(eK machine machine.tm.k₁).val]?).getD []).head? <;> rfl
  exact (Primrec.option_casesOn Primrec.id (Primrec.const false)
   (primrec2_of_snd hinner)).of_eq fun o=>by
   dsimp only [id]
   cases o <;> rfl
 let findTime : ℕ →. ℕ := fun n=>Nat.rfind (fun t : ℕ => Part.some (isHalted n t))
 have hfindTime : Partrec findTime :=
  Partrec.rfind hisHalted.to_comp
 have hpart : Partrec (fun n=>(findTime n).map (fun t=>readOut (runEnc n t))) :=
  Partrec.map hfindTime ((hreadOut.comp hrunEnc).to_comp)
 refine hpart.of_eq fun n => ?_
 change Part.map (fun t=>readOut (runEnc n t)) (findTime n)=Part.some (answerFn n)
 rw [Part.eq_some_iff]
 rcases hrun n with ⟨_,⟨⟨⟨steps,heval⟩,_⟩⟩⟩
 have hrel_t : OptCfgRel machine
   ((flip bind machine.tm.step)^[steps] (some (Turing.initList machine.tm ((wordFn n).map machine.inputAlphabet.symm))))
   (runEnc n steps) :=
  iter_stepEnc_sound machine steps (initEnc_sound machine (wordFn n))
 rw [heval] at hrel_t
 simp only [Option.map_some] at hrel_t
 have hsteps_mem : steps ∈ findTime n:=by
  refine Nat.mem_rfind.mpr ⟨?_,?_⟩
  ·rw [Part.mem_some_iff]
   symm
   cases hre : runEnc n steps with
   | none=>rw [hre] at hrel_t;exact False.elim hrel_t
   | some e =>
    rw [hre] at hrel_t
    rcases hrel_t with ⟨hl,_,_⟩
    simp only [Turing.haltList,Option.map_none] at hl
    rcases e with ⟨el,ev,estks⟩
    simp only at hl
    subst hl
    simp [isHalted,hre]
  ·intro s hs
   rw [Part.mem_some_iff]
   symm
   have hrel_s : OptCfgRel machine
     ((flip bind machine.tm.step)^[s] (some (Turing.initList machine.tm ((wordFn n).map machine.inputAlphabet.symm))))
     (runEnc n s) :=
    iter_stepEnc_sound machine s (initEnc_sound machine (wordFn n))
   obtain ⟨cs,hcs_eq,hcs_some⟩:=tm2_not_halted_before machine heval hs
   rw [hcs_eq] at hrel_s
   cases hre : runEnc n s with
   | none=>rw [hre] at hrel_s;exact False.elim hrel_s
   | some e =>
    rw [hre] at hrel_s
    rcases hrel_s with ⟨hl,_,_⟩
    rcases e with ⟨el,ev,estks⟩
    simp only at hl
    cases hcl : cs.l with
    | none=>simp [hcl] at hcs_some
    | some l =>
     rw [hcl] at hl
     simp only [Option.map_some] at hl
     subst hl
     simp [isHalted,hre]
 have hread_eq : readOut (runEnc n steps)=answerFn n:=by
  cases hre : runEnc n steps with
  | none=>rw [hre] at hrel_t;exact False.elim hrel_t
  | some e =>
   rw [hre] at hrel_t
   rcases hrel_t with ⟨_,_,_,hmap⟩
   obtain ⟨lk1,hlk1_get,hlk1_map⟩:=hmap machine.tm.k₁
   rcases e with ⟨el,ev,estks⟩
   simp only [readOut,hlk1_get,Option.getD_some]
   simp only [Turing.haltList,↓reduceDIte] at hlk1_map
   change lk1.map (fun i=>(syms machine machine.tm.k₁)[i]?) =
    [some (machine.outputAlphabet.symm (answerFn n))] at hlk1_map
   cases lk1 with
   | nil=>simp at hlk1_map
   | cons idx rest =>
    simp only [List.map_cons,List.cons.injEq] at hlk1_map
    simp only [List.head?_cons,outTbl,List.getElem?_map,hlk1_map.1,Option.map_some,
     Equiv.apply_symm_apply,Option.getD_some]
 rw [← hread_eq]
 exact Part.mem_map _ hsteps_mem
end SimTM2
inductive RMInstr where
 | inc (r : ℕ) (next : ℕ)
 | dec (r : ℕ) (pos zTarget : ℕ)
abbrev RMProg:=List RMInstr
abbrev Regs := ℕ → ℕ
def rmStep (P : RMProg) (st : ℕ × Regs) : Option (ℕ × Regs) :=
 match P[st.1]? with
 | none=>none
 | some (.inc r next)=>some (next,Function.update st.2 r (st.2 r + 1))
 | some (.dec r pos zTarget) =>
   match st.2 r with
   | 0=>some (zTarget,st.2)
   | k + 1=>some (pos,Function.update st.2 r k)
def RMRuns (P : RMProg) (s₁ s₂ : Regs) : Prop :=
 ∃ t : ℕ,(Option.bind · (rmStep P))^[t] (some (0,s₁))=some (P.length,s₂)
def RMInstr.mapTarget (f : ℕ → ℕ) : RMInstr → RMInstr
 | .inc r next => .inc r (f next)
 | .dec r pos zTarget => .dec r (f pos) (f zTarget)
def RMInstr.reg : RMInstr → ℕ
 | .inc r _=>r
 | .dec r _ _=>r
def RMInstr.wf (M : ℕ) : RMInstr → Prop
 | .inc _ next=>next ≤ M
 | .dec _ pos zTarget=>pos ≤ M ∧ zTarget ≤ M
def RMProg.wf (P : RMProg) : Prop :=
 ∀ ins ∈ P,ins.wf P.length
def RMProg.touchesOnly (P : RMProg) (S : Set ℕ) : Prop :=
 ∀ ins ∈ P,ins.reg ∈ S
lemma rmStep_none_at_exit (P : RMProg) (s : Regs) : rmStep P (P.length,s)=none:=by
 unfold rmStep;simp
lemma rmStep_iter_none (P : RMProg) :
  ∀ t : ℕ,(Option.bind · (rmStep P))^[t] none=none
 | 0=>rfl
 | t + 1=>by rw [Function.iterate_succ_apply];exact rmStep_iter_none P t
lemma rmStep_iter_add (P : RMProg) (t₁ t₂ : ℕ) (x : Option (ℕ × Regs)) :
  (Option.bind · (rmStep P))^[t₁ + t₂] x =
   (Option.bind · (rmStep P))^[t₂] ((Option.bind · (rmStep P))^[t₁] x):=by
 rw [Nat.add_comm,Function.iterate_add_apply]
lemma rmStep_iter_exit_eq {P : RMProg} {st0 : ℕ × Regs} {a b : ℕ} {x y : Regs}
  (ha : (Option.bind · (rmStep P))^[a] (some st0)=some (P.length,x))
  (hb : (Option.bind · (rmStep P))^[b] (some st0)=some (P.length,y)) :
  a=b ∧ x=y:=by
 have hle : ∀ {u v : ℕ} {p q : Regs},
   (Option.bind · (rmStep P))^[u] (some st0)=some (P.length,p) →
   (Option.bind · (rmStep P))^[v] (some st0)=some (P.length,q) →
   u ≤ v → u=v ∧ p=q:=by
  intro u v p q hu hv huv
  rcases Nat.exists_eq_add_of_le huv with ⟨d,rfl⟩
  cases d with
  | zero =>
   rw [Nat.add_zero] at hv
   exact ⟨rfl,(Prod.mk.inj (Option.some.inj (hu.symm.trans hv))).2⟩
  | succ d =>
   rw [show u + (d + 1)=u + 1 + d by omega,rmStep_iter_add,rmStep_iter_add,hu] at hv
   simp only [Function.iterate_one,Option.bind_some,rmStep_none_at_exit,
    rmStep_iter_none] at hv
   cases hv
 rcases le_total a b with h | h
 ·exact hle ha hb h
 ·obtain ⟨h1,h2⟩:=hle hb ha h
  exact ⟨h1.symm,h2.symm⟩
lemma rmRuns_det {P : RMProg} {s₁ s₂ s₃ : Regs}
  (h₁ : RMRuns P s₁ s₂) (h₂ : RMRuns P s₁ s₃) : s₂ = s₃ := by
 rcases h₁ with ⟨t₁,ht₁⟩
 rcases h₂ with ⟨t₂,ht₂⟩
 exact (rmStep_iter_exit_eq ht₁ ht₂).2
lemma rmStep_preserves_untouched {P : RMProg} {S : Set ℕ} (hT : P.touchesOnly S)
  {st st' : ℕ × Regs} (h : rmStep P st=some st') {r : ℕ} (hr : r ∉ S) :
  st'.2 r=st.2 r:=by
 unfold rmStep at h
 cases hi : P[st.1]? with
 | none=>rw [hi] at h;cases h
 | some ins =>
  rw [hi] at h
  have hne : r ≠ ins.reg:=fun heq=>hr (heq ▸ hT ins (List.mem_of_getElem? hi))
  cases ins with
  | inc r' next =>
   simp only [Option.some.injEq] at h;rw [← h];exact Function.update_of_ne hne _ _
  | dec r' pos zTarget =>
   cases hval : st.2 r' with
   | zero=>simp only [hval,Option.some.injEq] at h;rw [← h]
   | succ k=>simp only [hval,Option.some.injEq] at h;rw [← h];exact Function.update_of_ne hne _ _
lemma rmStep_embed {P Q : RMProg} (f : ℕ → ℕ)
  (hemb : ∀ (i : ℕ) (ins : RMInstr),P[i]? = some ins → Q[f i]? = some (ins.mapTarget f))
  {st st' : ℕ × Regs} (h : rmStep P st=some st') :
  rmStep Q (f st.1,st.2)=some (f st'.1,st'.2):=by
 unfold rmStep at h ⊢
 cases hi : P[st.1]? with
 | none=>rw [hi] at h;cases h
 | some ins =>
  rw [hi] at h;rw [hemb st.1 ins hi]
  cases ins with
  | inc r next =>
   simp only [RMInstr.mapTarget,Option.some.injEq] at h ⊢
   rw [← h]
  | dec r pos zTarget =>
   cases hval : st.2 r with
   | zero =>
    simp only [hval,RMInstr.mapTarget,Option.some.injEq] at h ⊢
    rw [← h]
   | succ k =>
    simp only [hval,RMInstr.mapTarget,Option.some.injEq] at h ⊢
    rw [← h]
lemma rmStep_iter_embed {P Q : RMProg} (f : ℕ → ℕ)
  (hemb : ∀ (i : ℕ) (ins : RMInstr),P[i]? = some ins → Q[f i]? = some (ins.mapTarget f))
  (t : ℕ) {p1 p2 : ℕ} {s1 s2 : Regs}
  (h : (Option.bind · (rmStep P))^[t] (some (p1,s1))=some (p2,s2)) :
  (Option.bind · (rmStep Q))^[t] (some (f p1,s1))=some (f p2,s2):=by
 induction t generalizing p2 s2 with
 | zero =>
  simp only [Function.iterate_zero,id_eq,Option.some.injEq,Prod.mk.injEq] at h ⊢
  exact ⟨congrArg f h.1,h.2⟩
 | succ t ih =>
  rw [Function.iterate_succ_apply'] at h ⊢
  cases hprev : (Option.bind · (rmStep P))^[t] (some (p1,s1)) with
  | none=>rw [hprev] at h;cases h
  | some mid =>
   rw [hprev] at h
   rcases mid with ⟨mp,ms⟩
   rw [ih hprev]
   exact rmStep_embed f hemb h
lemma rmStep_embed_back {P Q : RMProg} (f : ℕ → ℕ) (hPwf : P.wf)
  (hemb : ∀ (i : ℕ) (ins : RMInstr),P[i]? = some ins → Q[f i]? = some (ins.mapTarget f))
  {i : ℕ} (hi : i < P.length) (s : Regs) :
  ∃ j ≤ P.length,∃ s' : Regs,
   rmStep P (i,s)=some (j,s') ∧ rmStep Q (f i,s)=some (f j,s'):=by
 have hins : P[i]? = some P[i]:=List.getElem?_eq_getElem hi
 have hwf : P[i].wf P.length:=hPwf P[i] (List.mem_of_getElem? hins)
 have hstep : ∃ j ≤ P.length,∃ s' : Regs,rmStep P (i,s)=some (j,s'):=by
  cases hpi : P[i] with
  | inc r next =>
   rw [hpi] at hwf hins
   exact ⟨next,hwf,Function.update s r (s r + 1),by simp [rmStep,hins]⟩
  | dec r pos zTarget =>
   rw [hpi] at hwf hins
   cases hval : s r with
   | zero=>exact ⟨zTarget,hwf.2,s,by simp [rmStep,hins,hval]⟩
   | succ k=>exact ⟨pos,hwf.1,Function.update s r k,by simp [rmStep,hins,hval]⟩
 rcases hstep with ⟨j,hj,s',hs⟩
 exact ⟨j,hj,s',hs,rmStep_embed f hemb hs⟩
lemma rmStep_split_subprog {P Q : RMProg} (f : ℕ → ℕ) (hPwf : P.wf)
  (hemb : ∀ (i : ℕ) (ins : RMInstr),P[i]? = some ins → Q[f i]? = some (ins.mapTarget f))
  {t : ℕ} {s : Regs} {out : ℕ × Regs}
  (hQ : (Option.bind · (rmStep Q))^[t] (some (f 0,s))=some out)
  (hout : ∀ i < P.length,out.1 ≠ f i) :
  ∃ (t₁ t₂ : ℕ) (mid : Regs),t₁ + t₂ = t ∧
   (Option.bind · (rmStep P))^[t₁] (some (0,s))=some (P.length,mid) ∧
   (Option.bind · (rmStep Q))^[t₂] (some (f P.length,mid))=some out:=by
 suffices ∀ (k : ℕ) (i : ℕ),i ≤ P.length → ∀ (s0 : Regs),
   (Option.bind · (rmStep Q))^[k] (some (f i,s0))=some out →
   ∃ (t₁ t₂ : ℕ) (mid : Regs),t₁ + t₂ = k ∧
    (Option.bind · (rmStep P))^[t₁] (some (i,s0))=some (P.length,mid) ∧
    (Option.bind · (rmStep Q))^[t₂] (some (f P.length,mid))=some out by
  exact this t 0 (Nat.zero_le _) s hQ
 intro k
 induction k with
 | zero =>
  intro i hi s0 h0
  have h0' : (f i,s0)=out:=by
   simpa only [Function.iterate_zero,id_eq,Option.some.injEq] using h0
  have hieq : i=P.length:=by
   by_contra hne
   exact hout i (Nat.lt_of_le_of_ne hi hne) (congrArg Prod.fst h0').symm
  subst hieq
  exact ⟨0,0,s0,rfl,rfl,h0⟩
 | succ k ih =>
  intro i hi s0 hk
  by_cases hieq : i=P.length
  ·subst hieq
   exact ⟨0,k + 1,s0,by omega,rfl,hk⟩
  ·have hilt : i < P.length:=Nat.lt_of_le_of_ne hi hieq
   obtain ⟨j,hj,s1,hP1,hQ1⟩:=rmStep_embed_back f hPwf hemb hilt s0
   rw [Function.iterate_succ_apply] at hk
   simp only [Option.bind_some,hQ1] at hk
   obtain ⟨t₁,t₂,mid,hsum,hP_rest,hQ_rest⟩:=ih j hj s1 hk
   refine ⟨t₁ + 1,t₂,mid,by omega,?_,hQ_rest⟩
   rw [Function.iterate_succ_apply]
   simpa [hP1] using hP_rest
def rmNop : RMProg:=[]
def rmInc (r : ℕ) : RMProg:=[.inc r 1]
def rmClear (r : ℕ) : RMProg:=[.dec r 0 1]
def rmSeq (P Q : RMProg) : RMProg :=
 P ++ Q.map (RMInstr.mapTarget (· + P.length))
def rmWhileDec (r : ℕ) (body : RMProg) : RMProg :=
 .dec r (if body.length=0 then 0 else 1) (body.length + 1) ::
  body.map (RMInstr.mapTarget fun k=>if k=body.length then 0 else k + 1)
def rmIfPos (r : ℕ) (P Q : RMProg) : RMProg :=
 let nP:=P.length
 let nQ:=Q.length
 let exit:=nP + nQ + 2
 [.dec r 1 (nP + 2),.inc r (if nP=0 then exit else 2)] ++
  P.map (RMInstr.mapTarget fun k=>if k=nP then exit else k + 2) ++
  Q.map (RMInstr.mapTarget fun k=>k + (nP + 2))
def rmLoopUntilZero (flag : ℕ) (body : RMProg) : RMProg :=
 let nB:=body.length
 body ++ [.dec flag (nB + 1) (nB + 2),.dec flag (nB + 1) 0]
lemma rmInstr_reg_mapTarget (f : ℕ → ℕ) (ins : RMInstr) :
  (ins.mapTarget f).reg=ins.reg:=by
 cases ins <;> rfl
lemma rmNop_wf : rmNop.wf:=by intro _ h;cases h
lemma rmInc_wf (r : ℕ) : (rmInc r).wf:=by
 intro ins h;simp [rmInc] at h;subst h;simp [RMInstr.wf,rmInc]
lemma rmClear_wf (r : ℕ) : (rmClear r).wf:=by
 intro ins h;simp [rmClear] at h;subst h;simp [RMInstr.wf,rmClear]
lemma rmSeq_wf {P Q : RMProg} (hP : P.wf) (hQ : Q.wf) : (rmSeq P Q).wf:=by
 intro ins h
 simp only [rmSeq,List.mem_append,List.mem_map,List.length_append,List.length_map] at h ⊢
 rcases h with h | ⟨ins',hins',rfl⟩
 ·have:=hP ins h;cases ins <;> simp only [RMInstr.wf] at this ⊢ <;> omega
 ·have:=hQ ins' hins';cases ins' <;> simp only [RMInstr.mapTarget,RMInstr.wf] at this ⊢ <;> omega
lemma rmWhileDec_wf (r : ℕ) {body : RMProg} (hb : body.wf) : (rmWhileDec r body).wf:=by
 intro ins h
 simp only [rmWhileDec,List.mem_cons,List.mem_map,List.length_cons,List.length_map] at h ⊢
 rcases h with rfl | ⟨ins',hins',rfl⟩
 ·simp only [RMInstr.wf]
  refine ⟨?_,le_rfl⟩
  split_ifs <;> omega
 ·have:=hb ins' hins'
  cases ins' with
  | inc r' next=>simp only [RMInstr.mapTarget,RMInstr.wf] at this ⊢;split_ifs <;> omega
  | dec r' pos zTarget =>
   simp only [RMInstr.mapTarget,RMInstr.wf] at this ⊢;constructor <;> split_ifs <;> omega
lemma rmIfPos_wf (r : ℕ) {P Q : RMProg} (hP : P.wf) (hQ : Q.wf) : (rmIfPos r P Q).wf:=by
 intro ins h
 simp only [rmIfPos,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
  List.mem_map,List.length_append,List.length_cons,List.length_nil,List.length_map] at h ⊢
 rcases h with ((rfl | rfl) | ⟨ins',hins',rfl⟩) | ⟨ins',hins',rfl⟩
 ·simp only [RMInstr.wf];omega
 ·simp only [RMInstr.wf];split_ifs <;> omega
 ·have:=hP ins' hins'
  cases ins' with
  | inc r' next=>simp only [RMInstr.mapTarget,RMInstr.wf] at this ⊢;split_ifs <;> omega
  | dec r' pos zTarget =>
   simp only [RMInstr.mapTarget,RMInstr.wf] at this ⊢;constructor <;> split_ifs <;> omega
 ·have:=hQ ins' hins';cases ins' <;> simp only [RMInstr.mapTarget,RMInstr.wf] at this ⊢ <;> omega
lemma rmLoopUntilZero_wf (flag : ℕ) {body : RMProg} (hb : body.wf) :
  (rmLoopUntilZero flag body).wf:=by
 intro ins h
 simp only [rmLoopUntilZero,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
  List.length_append,List.length_cons,List.length_nil] at h ⊢
 rcases h with h | rfl | rfl
 ·have:=hb ins h;cases ins <;> simp only [RMInstr.wf] at this ⊢ <;> omega
 ·simp only [RMInstr.wf];omega
 ·simp only [RMInstr.wf];omega
lemma rmInc_touches {r : ℕ} {S : Set ℕ} (hr : r ∈ S) : (rmInc r).touchesOnly S:=by
 intro ins h;simp [rmInc] at h;subst h;exact hr
lemma rmClear_touches {r : ℕ} {S : Set ℕ} (hr : r ∈ S) : (rmClear r).touchesOnly S:=by
 intro ins h;simp [rmClear] at h;subst h;exact hr
lemma rmSeq_touches {P Q : RMProg} {S : Set ℕ} (hP : P.touchesOnly S) (hQ : Q.touchesOnly S) :
  (rmSeq P Q).touchesOnly S:=by
 intro ins h;simp only [rmSeq,List.mem_append,List.mem_map] at h
 rcases h with h | ⟨ins',hins',rfl⟩
 ·exact hP ins h
 ·rw [rmInstr_reg_mapTarget];exact hQ ins' hins'
lemma rmWhileDec_touches {r : ℕ} {body : RMProg} {S : Set ℕ}
  (hr : r ∈ S) (hb : body.touchesOnly S) : (rmWhileDec r body).touchesOnly S:=by
 intro ins h;simp only [rmWhileDec,List.mem_cons,List.mem_map] at h
 rcases h with rfl | ⟨ins',hins',rfl⟩
 ·exact hr
 ·rw [rmInstr_reg_mapTarget];exact hb ins' hins'
lemma rmIfPos_touches {r : ℕ} {P Q : RMProg} {S : Set ℕ}
  (hr : r ∈ S) (hP : P.touchesOnly S) (hQ : Q.touchesOnly S) : (rmIfPos r P Q).touchesOnly S:=by
 intro ins h
 simp only [rmIfPos,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h
 rcases h with ((rfl | rfl) | ⟨ins',hins',rfl⟩) | ⟨ins',hins',rfl⟩
 ·exact hr
 ·exact hr
 ·rw [rmInstr_reg_mapTarget];exact hP ins' hins'
 ·rw [rmInstr_reg_mapTarget];exact hQ ins' hins'
lemma rmLoopUntilZero_touches {flag : ℕ} {body : RMProg} {S : Set ℕ}
  (hf : flag ∈ S) (hb : body.touchesOnly S) : (rmLoopUntilZero flag body).touchesOnly S:=by
 intro ins h
 simp only [rmLoopUntilZero,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with h | rfl | rfl
 ·exact hb ins h
 ·exact hf
 ·exact hf
lemma rmProg_touchesOnly_mono {P : RMProg} {S T : Set ℕ}
  (h : P.touchesOnly S) (hST : S ⊆ T) : P.touchesOnly T :=
 fun ins hins=>hST (h ins hins)
lemma rmRuns_nop (s : Regs) : RMRuns rmNop s s:=⟨0,rfl⟩
lemma rmRuns_inc (r : ℕ) (s : Regs) : RMRuns (rmInc r) s (Function.update s r (s r + 1)) :=
 ⟨1,by simp [rmInc,rmStep]⟩
lemma rmRuns_clear (r : ℕ) (s : Regs) : RMRuns (rmClear r) s (Function.update s r 0):=by
 suffices ∀ (k : ℕ) (s0 : Regs),s0 r=k → RMRuns (rmClear r) s0 (Function.update s0 r 0) by
  exact this (s r) s rfl
 intro k
 induction k with
 | zero =>
  intro s0 hs0
  have hupd : Function.update s0 r 0=s0:=by
   funext x;by_cases hx : x=r
   ·subst hx;simp [hs0]
   ·simp [hx]
  rw [hupd]
  exact ⟨1,by simp [rmClear,rmStep,hs0]⟩
 | succ k ih =>
  intro s0 hs0
  have h1 : rmStep (rmClear r) (0,s0)=some (0,Function.update s0 r k):=by
   simp [rmClear,rmStep,hs0]
  obtain ⟨t,ht⟩:=ih (Function.update s0 r k) (by simp)
  refine ⟨t + 1,?_⟩
  rw [Function.iterate_succ_apply]
  simp only [Option.bind_some,h1]
  simpa [Function.update_idem] using ht
lemma rmRuns_seq_fwd {P Q : RMProg} {s₁ s₂ s₃ : Regs}
  (h₁ : RMRuns P s₁ s₂) (h₂ : RMRuns Q s₂ s₃) : RMRuns (rmSeq P Q) s₁ s₃ := by
 rcases h₁ with ⟨t₁,ht₁⟩
 rcases h₂ with ⟨t₂,ht₂⟩
 refine ⟨t₁ + t₂,?_⟩
 rw [rmStep_iter_add]
 have h1:=rmStep_iter_embed (P:=P) (Q:=rmSeq P Q) id (fun i ins hins=>by
  have hilt : i < P.length:=by
   by_contra hge;rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hins;cases hins
  dsimp only [id]
  rw [show (rmSeq P Q)[i]? = P[i]? from List.getElem?_append_left hilt,hins]
  cases ins <;> rfl) t₁ ht₁
 dsimp only [id] at h1
 rw [h1]
 have h2:=rmStep_iter_embed (P:=Q) (Q:=rmSeq P Q) (· + P.length) (fun i ins hins=>by
  simp only [rmSeq,List.getElem?_append_right (Nat.le_add_left P.length i),
   Nat.add_sub_cancel,List.getElem?_map,hins,Option.map_some]) t₂ ht₂
 simpa [rmSeq,Nat.add_comm] using h2
lemma rmRuns_seq_iff {P Q : RMProg} (hP : P.wf) (hQ : Q.wf) (s₁ s₃ : Regs) :
  RMRuns (rmSeq P Q) s₁ s₃ ↔ ∃ s₂,RMRuns P s₁ s₂ ∧ RMRuns Q s₂ s₃ := by
 constructor
 ·rintro ⟨t,ht⟩
  have hPemb : ∀ (i : ℕ) (ins : RMInstr),P[i]? = some ins →
    (rmSeq P Q)[i]? = some (ins.mapTarget id):=fun i ins hins=>by
   have hilt : i < P.length:=by
    by_contra hge;rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hins;cases hins
   simp only [rmSeq,List.getElem?_append_left hilt,hins]
   cases ins <;> rfl
  obtain ⟨t₁,t₂,s₂,_,hP1,hQ2⟩:=rmStep_split_subprog id hP hPemb ht (fun i hi=>by
   simp only [rmSeq,List.length_append,List.length_map,id];omega)
  have hQemb : ∀ (i : ℕ) (ins : RMInstr),Q[i]? = some ins →
    (rmSeq P Q)[i + P.length]? = some (ins.mapTarget (· + P.length)):=fun i ins hins=>by
   simp only [rmSeq,List.getElem?_append_right (Nat.le_add_left P.length i),
    Nat.add_sub_cancel,List.getElem?_map,hins,Option.map_some]
  have hQ2' : (Option.bind · (rmStep (rmSeq P Q)))^[t₂] (some (0 + P.length,s₂)) =
    some ((rmSeq P Q).length,s₃):=by simpa using hQ2
  obtain ⟨t₃,t₄,s₃',_,hQ_run,hRest⟩:=rmStep_split_subprog (· + P.length) hQ hQemb hQ2'
   (fun i hi=>by simp only [rmSeq,List.length_append,List.length_map];omega)
  have hs3eq : s₃'=s₃ := by
   have heq : Q.length + P.length=(rmSeq P Q).length:=by
    simp [rmSeq,Nat.add_comm]
   rw [heq] at hRest
   cases t₄ with
   | zero=>exact (Prod.mk.inj (Option.some.inj hRest)).2
   | succ d =>
    rw [Function.iterate_succ_apply] at hRest
    simp only [Option.bind_some,rmStep_none_at_exit,rmStep_iter_none] at hRest
    cases hRest
  subst hs3eq
  exact ⟨s₂,⟨t₁,hP1⟩,⟨t₃,hQ_run⟩⟩
 ·rintro ⟨s₂,h₁,h₂⟩;exact rmRuns_seq_fwd h₁ h₂
lemma rmRuns_ifPos_iff (r : ℕ) {P Q : RMProg} (hP : P.wf) (hQ : Q.wf) (s s' : Regs) :
  RMRuns (rmIfPos r P Q) s s' ↔ (0 < s r ∧ RMRuns P s s') ∨ (s r=0 ∧ RMRuns Q s s'):=by
 set R:=rmIfPos r P Q with hRdef
 have hlen : R.length=P.length + Q.length + 2:=by
  simp [hRdef,rmIfPos]
 have hQemb : ∀ (i : ℕ) (ins : RMInstr),Q[i]? = some ins →
   R[i + (P.length + 2)]? = some (ins.mapTarget (· + (P.length + 2))):=fun i ins hins=>by
  rw [hRdef]
  simp only [rmIfPos]
  rw [List.getElem?_append_right (by simp)]
  simp [hins]
 let fP : ℕ → ℕ := fun i=>if i=P.length then P.length + Q.length + 2 else i + 2
 have hPemb : ∀ (i : ℕ) (ins : RMInstr),P[i]? = some ins →
   R[fP i]? = some (ins.mapTarget fP):=fun i ins hins=>by
  have hilt : i < P.length:=by
   by_contra hge;rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hins;cases hins
  have hfi : fP i=i + 2:=by simp [fP,Nat.ne_of_lt hilt]
  rw [hfi,hRdef]
  simp only [rmIfPos]
  rw [List.getElem?_append_left (by simp;omega)]
  rw [List.getElem?_append_right (by simp)]
  simp [hins,fP]
 have hfP0 : fP 0=(if P.length=0 then P.length + Q.length + 2 else 2):=by
  by_cases h0 : P.length=0
  ·simp [fP,h0]
  ·simp [fP,h0,Ne.symm h0]
 constructor
 ·rintro ⟨t,ht⟩
  cases t with
  | zero =>
   simp only [Function.iterate_zero,id_eq,Option.some.injEq,Prod.mk.injEq] at ht
   have h0:=ht.1
   omega
  | succ t =>
   rw [Function.iterate_succ_apply] at ht
   cases hsr : s r with
   | zero =>
    have hstep : rmStep R (0,s)=some (P.length + 2,s):=by
     rw [hRdef];simp [rmIfPos,rmStep,hsr]
    simp only [Option.bind_some] at ht
    rw [hstep] at ht
    have ht' : (Option.bind · (rmStep R))^[t] (some (0 + (P.length + 2),s))=some (R.length,s'):=by
     simpa using ht
    obtain ⟨t₁,t₂,mid,_,hQrun,hRest⟩:=rmStep_split_subprog (· + (P.length + 2)) hQ hQemb
     ht' (fun i hi=>by omega)
    have hmid : mid=s':=by
     rw [show Q.length + (P.length + 2)=R.length by omega] at hRest
     cases t₂ with
     | zero=>exact (Prod.mk.inj (Option.some.inj hRest)).2
     | succ d =>
      rw [Function.iterate_succ_apply] at hRest
      simp only [Option.bind_some,rmStep_none_at_exit,rmStep_iter_none] at hRest
      cases hRest
    subst hmid
    exact Or.inr ⟨rfl,⟨t₁,hQrun⟩⟩
   | succ k =>
    have hstep1 : rmStep R (0,s)=some (1,Function.update s r k):=by
     rw [hRdef];simp [rmIfPos,rmStep,hsr]
    simp only [Option.bind_some] at ht
    rw [hstep1] at ht
    cases t with
    | zero =>
     simp only [Function.iterate_zero,id_eq,Option.some.injEq,Prod.mk.injEq] at ht
     have h1:=ht.1
     omega
    | succ t =>
     rw [Function.iterate_succ_apply] at ht
     have hrest : Function.update (Function.update s r k) r (k + 1)=s:=by
      funext x;by_cases hx : x=r
      ·subst hx;simp [hsr]
      ·simp [hx]
     have hstep2 : rmStep R (1,Function.update s r k)=some (fP 0,s):=by
      rw [hfP0,hRdef];simp [rmIfPos,rmStep,hrest]
     simp only [Option.bind_some] at ht
     rw [hstep2] at ht
     obtain ⟨t₁,t₂,mid,_,hPrun,hRest⟩:=rmStep_split_subprog fP hP hPemb ht
      (fun i hi=>by simp [fP,Nat.ne_of_lt hi];omega)
     have hmid : mid=s':=by
      have hfe : fP P.length=R.length:=by simp [fP,hlen]
      rw [hfe] at hRest
      cases t₂ with
      | zero=>exact (Prod.mk.inj (Option.some.inj hRest)).2
      | succ d =>
       rw [Function.iterate_succ_apply] at hRest
       simp only [Option.bind_some,rmStep_none_at_exit,rmStep_iter_none] at hRest
       cases hRest
     subst hmid
     exact Or.inl ⟨Nat.zero_lt_succ k,⟨t₁,hPrun⟩⟩
 ·rintro (⟨hpos,⟨t,ht⟩⟩ | ⟨hzero,⟨t,ht⟩⟩)
  ·rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨k,hsr⟩
   have hrest : Function.update (Function.update s r k) r (k + 1)=s:=by
    funext x;by_cases hx : x=r
    ·subst hx;simp [hsr]
    ·simp [hx]
   refine ⟨t + 2,?_⟩
   rw [show t + 2=2 + t by omega,rmStep_iter_add]
   have h2 : (Option.bind · (rmStep R))^[2] (some (0,s))=some (fP 0,s):=by
    change (rmStep R (0,s)).bind (rmStep R)=some (fP 0,s)
    have h1 : rmStep R (0,s)=some (1,Function.update s r k):=by
     rw [hRdef];simp [rmIfPos,rmStep,hsr]
    rw [h1,Option.bind_some,hfP0,hRdef]
    simp [rmIfPos,rmStep,hrest]
   rw [h2]
   have hsim:=rmStep_iter_embed fP hPemb t ht
   simpa [fP,hlen] using hsim
  ·refine ⟨t + 1,?_⟩
   rw [show t + 1=1 + t by omega,rmStep_iter_add]
   have h1 : (Option.bind · (rmStep R))^[1] (some (0,s))=some (0 + (P.length + 2),s):=by
    rw [hRdef];simp [rmIfPos,rmStep,hzero]
   rw [h1]
   have hsim:=rmStep_iter_embed (· + (P.length + 2)) hQemb t ht
   simpa [hlen,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hsim
lemma rmRuns_whileDec_zero_iff (r : ℕ) (body : RMProg) (s s' : Regs) (hs : s r=0) :
  RMRuns (rmWhileDec r body) s s' ↔ s'=s:=by
 constructor
 ·rintro ⟨t,ht⟩
  have h1 : (Option.bind · (rmStep (rmWhileDec r body)))^[1] (some (0,s)) =
    some ((rmWhileDec r body).length,s):=by
   simp [rmWhileDec,rmStep,hs]
  exact (rmStep_iter_exit_eq ht h1).2
 ·rintro rfl
  exact ⟨1,by simp [rmWhileDec,rmStep,hs]⟩
lemma rmRuns_whileDec_succ_iff (r : ℕ) {body : RMProg} (hb : body.wf)
  (s s' : Regs) {k : ℕ} (hs : s r=k + 1) :
  RMRuns (rmWhileDec r body) s s' ↔
   ∃ s₁,RMRuns body (Function.update s r k) s₁ ∧ RMRuns (rmWhileDec r body) s₁ s':=by
 set W:=rmWhileDec r body with hWdef
 have hWlen : W.length=body.length + 1:=by simp [hWdef,rmWhileDec]
 let f : ℕ → ℕ := fun i=>if i=body.length then 0 else i + 1
 have hBemb : ∀ (i : ℕ) (ins : RMInstr),body[i]? = some ins →
   W[f i]? = some (ins.mapTarget f):=fun i ins hins=>by
  have hilt : i < body.length:=by
   by_contra hge;rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hins;cases hins
  have hfi : f i=i + 1:=by simp [f,Nat.ne_of_lt hilt]
  rw [hfi,hWdef]
  simp [rmWhileDec,hins,f]
 have hf0 : f 0=(if body.length=0 then 0 else 1):=by
  by_cases h0 : body.length=0
  ·simp [f,h0]
  ·simp [f,h0,Ne.symm h0]
 have hfend : f body.length=0:=by simp [f]
 have hstep1 : rmStep W (0,s)=some (f 0,Function.update s r k):=by
  rw [hf0,hWdef];simp [rmWhileDec,rmStep,hs]
 constructor
 ·rintro ⟨t,ht⟩
  cases t with
  | zero =>
   simp only [Function.iterate_zero,id_eq,Option.some.injEq,Prod.mk.injEq] at ht
   have h0:=ht.1
   omega
  | succ t =>
   rw [Function.iterate_succ_apply] at ht
   simp only [Option.bind_some] at ht
   rw [hstep1] at ht
   obtain ⟨t₁,t₂,mid,_,hBrun,hRest⟩:=rmStep_split_subprog f hb hBemb ht
    (fun i hi=>by
     have hfi : f i=i + 1:=by simp [f,Nat.ne_of_lt hi]
     rw [hfi,hWlen];omega)
   rw [hfend] at hRest
   exact ⟨mid,⟨t₁,hBrun⟩,⟨t₂,hRest⟩⟩
 ·rintro ⟨s₁,⟨t₁,ht₁⟩,⟨t₂,ht₂⟩⟩
  refine ⟨1 + t₁ + t₂,?_⟩
  rw [rmStep_iter_add,rmStep_iter_add]
  simp only [Function.iterate_one,Option.bind_some]
  rw [hstep1]
  have hsim:=rmStep_iter_embed f hBemb t₁ ht₁
  rw [hfend] at hsim
  rw [hsim]
  exact ht₂
lemma rmRuns_loopUntilZero_iff (flag : ℕ) {body : RMProg} (hb : body.wf) (s s' : Regs) :
  RMRuns (rmLoopUntilZero flag body) s s' ↔
   ∃ s₁,RMRuns body s s₁ ∧
    ((s₁ flag=0 ∧ s'=s₁) ∨
     (0 < s₁ flag ∧ RMRuns (rmLoopUntilZero flag body) (Function.update s₁ flag 0) s')):=by
 set L:=rmLoopUntilZero flag body with hLdef
 have hLlen : L.length=body.length + 2:=by simp [hLdef,rmLoopUntilZero]
 have hBemb : ∀ (i : ℕ) (ins : RMInstr),body[i]? = some ins →
   L[i]? = some (ins.mapTarget id):=fun i ins hins=>by
  have hilt : i < body.length:=by
   by_contra hge;rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hins;cases hins
  rw [hLdef]
  simp only [rmLoopUntilZero,List.getElem?_append_left hilt,hins]
  cases ins <;> rfl
 have hclear_tail : ∀ (k : ℕ) (u : Regs),u flag=k →
   (Option.bind · (rmStep L))^[k + 1] (some (body.length + 1,u)) =
    some (0,Function.update u flag 0):=by
  intro k
  induction k with
  | zero =>
   intro u hu
   have hupd : Function.update u flag 0=u:=by
    funext x;by_cases hx : x=flag
    ·subst hx;simp [hu]
    ·simp [hx]
   rw [hupd]
   simp only [Nat.zero_add,Function.iterate_one,Option.bind_some]
   rw [hLdef];simp [rmLoopUntilZero,rmStep,hu]
  | succ k ih =>
   intro u hu
   have h1 : rmStep L (body.length + 1,u)=some (body.length + 1,Function.update u flag k):=by
    rw [hLdef];simp [rmLoopUntilZero,rmStep,hu]
   rw [show k + 1 + 1=1 + (k + 1) by omega,rmStep_iter_add]
   simp only [Function.iterate_one,Option.bind_some]
   rw [h1]
   simpa [Function.update_idem] using ih (Function.update u flag k) (by simp)
 constructor
 ·rintro ⟨t,ht⟩
  obtain ⟨t₁,t₂,s₁,_,hBrun,hRest⟩:=rmStep_split_subprog id hb hBemb ht
   (fun i hi=>by simp only [id];omega)
  dsimp only [id] at hRest
  refine ⟨s₁,⟨t₁,hBrun⟩,?_⟩
  cases t₂ with
  | zero =>
   simp only [Function.iterate_zero,id_eq,Option.some.injEq,Prod.mk.injEq] at hRest
   have h0:=hRest.1
   omega
  | succ t₂ =>
   rw [Function.iterate_succ_apply] at hRest
   cases hf : s₁ flag with
   | zero =>
    have hstep : rmStep L (body.length,s₁)=some (L.length,s₁):=by
     rw [hLlen,hLdef];simp [rmLoopUntilZero,rmStep,hf]
    simp only [Option.bind_some] at hRest
    rw [hstep] at hRest
    have heq:=rmStep_iter_exit_eq hRest (a:=t₂) (b:=0) rfl
    exact Or.inl ⟨rfl,heq.2⟩
   | succ k =>
    have hstep : rmStep L (body.length,s₁)=some (body.length + 1,Function.update s₁ flag k):=by
     rw [hLdef];simp [rmLoopUntilZero,rmStep,hf]
    simp only [Option.bind_some] at hRest
    rw [hstep] at hRest
    have hge : k + 1 ≤ t₂ := by
     by_contra hlt
     have hlt' : t₂ < k + 1:=Nat.lt_of_not_ge hlt
     have hstay : ∀ j ≤ k,
       (Option.bind · (rmStep L))^[j] (some (body.length + 1,Function.update s₁ flag k)) =
        some (body.length + 1,Function.update s₁ flag (k - j)):=by
      intro j hj
      induction j with
      | zero=>simp
      | succ j ih =>
       rw [Function.iterate_succ_apply',ih (Nat.le_of_succ_le hj)]
       simp only [Option.bind_some]
       have hval : Function.update s₁ flag (k - j) flag=(k - j - 1) + 1:=by
        simp;omega
       have hget : L[body.length + 1]? = some (RMInstr.dec flag (body.length + 1) 0):=by
        rw [hLdef]
        simp only [rmLoopUntilZero]
        rw [List.getElem?_append_right (by omega)]
        simp
       have hs : rmStep L (body.length + 1,Function.update s₁ flag (k - j)) =
         some (body.length + 1,Function.update (Function.update s₁ flag (k - j)) flag (k - j - 1)):=by
        unfold rmStep
        rw [hget]
        simp only [hval]
       rw [hs,Function.update_idem]
       congr 3
     have hst:=hstay t₂ (Nat.lt_succ_iff.mp hlt')
     rw [hst] at hRest
     have hpc:=congrArg Prod.fst (Option.some.inj hRest)
     omega
    rcases Nat.exists_eq_add_of_le hge with ⟨t₃,rfl⟩
    rw [rmStep_iter_add,hclear_tail k (Function.update s₁ flag k) (by simp),
     Function.update_idem] at hRest
    exact Or.inr ⟨Nat.zero_lt_succ k,⟨t₃,hRest⟩⟩
 ·rintro ⟨s₁,⟨t₁,ht₁⟩,(⟨hf,rfl⟩ | ⟨hpos,⟨t₂,ht₂⟩⟩)⟩
  ·refine ⟨t₁ + 1,?_⟩
   rw [rmStep_iter_add]
   have hsim:=rmStep_iter_embed id hBemb t₁ ht₁
   dsimp only [id] at hsim
   rw [hsim]
   rw [hLdef];simp [rmLoopUntilZero,rmStep,hf]
  ·rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨k,hf⟩
   refine ⟨t₁ + (1 + ((k + 1) + t₂)),?_⟩
   have hsim:=rmStep_iter_embed id hBemb t₁ ht₁
   dsimp only [id] at hsim
   have hstep : (Option.bind · (rmStep L))^[1] (some (body.length,s₁)) =
     some (body.length + 1,Function.update s₁ flag k):=by
    rw [hLdef];simp [rmLoopUntilZero,rmStep,hf]
   rw [rmStep_iter_add,hsim,rmStep_iter_add,hstep,rmStep_iter_add,
    hclear_tail k (Function.update s₁ flag k) (by simp),Function.update_idem]
   exact ht₂
def rmMove (src dst : ℕ) : RMProg:=rmWhileDec src (rmInc dst)
def rmCopy (src dst tmp : ℕ) : RMProg :=
 rmSeq (rmWhileDec src (rmSeq (rmInc dst) (rmInc tmp))) (rmMove tmp src)
def rmSubDestr (src dst : ℕ) : RMProg :=
 rmWhileDec src [.dec dst 1 1]
def rmCmpLtLoop (tA tB res : ℕ) : RMProg :=
 [.dec tB 1 5,.dec tA 0 2,.inc res 3,.dec tB 3 4,.dec tA 4 7,
  .dec tA 5 6,.dec tB 6 7]
def rmCmpLt (a b res tA tB tC : ℕ) : RMProg :=
 rmSeq (rmCopy a tA tC) (rmSeq (rmCopy b tB tC) (rmCmpLtLoop tA tB res))
def rmMulAdd (a b dst tA tC : ℕ) : RMProg :=
 rmSeq (rmCopy a tA tC) (rmWhileDec tA (rmCopy b dst tC))
def rmPair (a b out s0 s1 s2 s3 : ℕ) : RMProg :=
 rmSeq (rmCmpLt a b s0 s1 s2 s3)
  (rmSeq
   (rmIfPos s0
    (rmSeq (rmMulAdd b b out s1 s2) (rmCopy a out s1))
    (rmSeq (rmMulAdd a a out s1 s2) (rmSeq (rmCopy a out s1) (rmCopy b out s1))))
   (rmClear s0))
def rmUnpair (n outL outR s0 s1 s2 s3 s4 s5 : ℕ) : RMProg :=
 let loopBody : RMProg :=
  rmSeq (rmCopy s1 s2 s4)
   (rmSeq (rmCopy s1 s2 s4)
    (rmSeq (rmInc s2)
     (rmSeq (rmCmpLt s0 s2 s3 s4 s5 outL)
      (rmIfPos s3
       (rmSeq (rmClear s2) (rmClear s3))
       (rmSeq (rmSubDestr s2 s0) (rmSeq (rmInc s1) (rmInc s3)))))))
 let finish : RMProg :=
  rmSeq (rmCmpLt s0 s1 s3 s4 s5 s2)
   (rmIfPos s3
    (rmSeq (rmMove s0 outL) (rmSeq (rmMove s1 outR) (rmClear s3)))
    (rmSeq (rmMove s1 outL)
     (rmSeq (rmCopy outL s2 s4) (rmSeq (rmSubDestr s2 s0) (rmMove s0 outR)))))
 rmSeq (rmCopy n s0 s4) (rmSeq (rmLoopUntilZero s3 loopBody) finish)
lemma rmMove_wf (src dst : ℕ) : (rmMove src dst).wf:=rmWhileDec_wf src (rmInc_wf dst)
lemma rmMove_touches (src dst : ℕ) : (rmMove src dst).touchesOnly {src,dst} :=
 rmWhileDec_touches (by simp) (rmInc_touches (by simp))
lemma rmRuns_move {src dst : ℕ} (hne : src ≠ dst) (s : Regs) :
  RMRuns (rmMove src dst) s (Function.update (Function.update s src 0) dst (s dst + s src)):=by
 suffices ∀ (k : ℕ) (u : Regs),u src=k →
   RMRuns (rmMove src dst) u (Function.update (Function.update u src 0) dst (u dst + k)) by
  exact this (s src) s rfl
 intro k
 induction k with
 | zero =>
  intro u hu
  unfold rmMove
  rw [rmRuns_whileDec_zero_iff _ _ _ _ hu]
  funext x
  by_cases hx1 : x=dst
  ·subst hx1;simp
  ·by_cases hx2 : x=src
   ·subst hx2;simp [hne,hu]
   ·simp [hx1,hx2]
 | succ k ih =>
  intro u hu
  unfold rmMove
  rw [rmRuns_whileDec_succ_iff _ (rmInc_wf dst) _ _ hu]
  let u1:=Function.update u src k
  let u2:=Function.update u1 dst (u1 dst + 1)
  refine ⟨u2,rmRuns_inc dst u1,?_⟩
  have hu2src : u2 src=k:=by simp [u2,u1,hne]
  have hu2dst : u2 dst=u dst + 1:=by simp [u2,u1,Ne.symm hne]
  have hrun:=ih u2 hu2src
  have hfin : Function.update (Function.update u2 src 0) dst (u2 dst + k) =
    Function.update (Function.update u src 0) dst (u dst + (k + 1)):=by
   funext x
   by_cases hx1 : x=dst
   ·subst hx1;simp [hu2dst];omega
   ·by_cases hx2 : x=src
    ·subst hx2;simp [hx1]
    ·simp [u2,u1,hx1,hx2]
  rw [← hfin]
  exact hrun
lemma rmCopy_wf (src dst tmp : ℕ) : (rmCopy src dst tmp).wf :=
 rmSeq_wf (rmWhileDec_wf src (rmSeq_wf (rmInc_wf dst) (rmInc_wf tmp))) (rmMove_wf tmp src)
lemma rmCopy_touches (src dst tmp : ℕ) : (rmCopy src dst tmp).touchesOnly {src,dst,tmp} :=
 rmSeq_touches
  (rmWhileDec_touches (by simp)
   (rmSeq_touches (rmInc_touches (by simp)) (rmInc_touches (by simp))))
  (rmProg_touchesOnly_mono (rmMove_touches tmp src) (by intro x hx;simp at hx ⊢;tauto))
lemma rmRuns_copy {src dst tmp : ℕ} (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
  (s : Regs) (htmp : s tmp=0) :
  RMRuns (rmCopy src dst tmp) s (Function.update s dst (s dst + s src)):=by
 have hloop : ∀ (k : ℕ) (u : Regs),u src=k →
   RMRuns (rmWhileDec src (rmSeq (rmInc dst) (rmInc tmp))) u
    (Function.update (Function.update (Function.update u src 0) dst (u dst + k)) tmp (u tmp + k)):=by
  intro k
  induction k with
  | zero =>
   intro u hu
   rw [rmRuns_whileDec_zero_iff _ _ _ _ hu]
   funext x
   by_cases hx1 : x=tmp
   ·subst hx1;simp
   ·by_cases hx2 : x=dst
    ·subst hx2;simp [hx1]
    ·by_cases hx3 : x=src
     ·subst hx3;simp [hx1,hx2,hu]
     ·simp [hx1,hx2,hx3]
  | succ k ih =>
   intro u hu
   rw [rmRuns_whileDec_succ_iff _ (rmSeq_wf (rmInc_wf dst) (rmInc_wf tmp)) _ _ hu]
   let u1:=Function.update u src k
   let u2:=Function.update u1 dst (u1 dst + 1)
   let u3:=Function.update u2 tmp (u2 tmp + 1)
   refine ⟨u3,rmRuns_seq_fwd (rmRuns_inc dst u1) (rmRuns_inc tmp u2),?_⟩
   have hu3src : u3 src=k:=by simp [u3,u2,u1,h1,h2]
   have hu3dst : u3 dst=u dst + 1:=by simp [u3,u2,u1,Ne.symm h1,h3]
   have hu3tmp : u3 tmp=u tmp + 1:=by simp [u3,u2,u1,Ne.symm h2,Ne.symm h3]
   have hrun:=ih u3 hu3src
   have hfin : Function.update (Function.update (Function.update u3 src 0) dst (u3 dst + k)) tmp (u3 tmp + k) =
     Function.update (Function.update (Function.update u src 0) dst (u dst + (k + 1))) tmp (u tmp + (k + 1)):=by
    funext x
    by_cases hx1 : x=tmp
    ·subst hx1;simp [hu3tmp];omega
    ·by_cases hx2 : x=dst
     ·subst hx2;simp [hx1,hu3dst];omega
     ·by_cases hx3 : x=src
      ·subst hx3;simp [hx1,hx2]
      ·simp [u3,u2,u1,hx1,hx2,hx3]
   rw [← hfin]
   exact hrun
 let mid:=Function.update (Function.update (Function.update s src 0) dst (s dst + s src)) tmp (s tmp + s src)
 have h1run : RMRuns (rmWhileDec src (rmSeq (rmInc dst) (rmInc tmp))) s mid:=hloop (s src) s rfl
 have h2run:=rmRuns_move (Ne.symm h2) mid
 have hfin : Function.update (Function.update mid tmp 0) src (mid src + mid tmp) =
   Function.update s dst (s dst + s src):=by
  funext x
  by_cases hx1 : x=src
  ·subst hx1;simp [mid,h1,h2,htmp]
  ·by_cases hx2 : x=tmp
   ·subst hx2;simp [hx1,Ne.symm h3,htmp]
   ·by_cases hx3 : x=dst
    ·subst hx3;simp [mid,hx1,hx2]
    ·simp [mid,hx1,hx2,hx3]
 rw [← hfin]
 exact rmRuns_seq_fwd h1run h2run
lemma rmSubDestr_wf (src dst : ℕ) : (rmSubDestr src dst).wf :=
 rmWhileDec_wf src (by intro ins h;simp at h;subst h;simp [RMInstr.wf])
lemma rmSubDestr_touches (src dst : ℕ) : (rmSubDestr src dst).touchesOnly {src,dst} :=
 rmWhileDec_touches (by simp) (by intro ins h;simp at h;subst h;simp [RMInstr.reg])
lemma rmRuns_subDestr {src dst : ℕ} (hne : src ≠ dst) (s : Regs) :
  RMRuns (rmSubDestr src dst) s (Function.update (Function.update s src 0) dst (s dst - s src)):=by
 suffices ∀ (k : ℕ) (u : Regs),u src=k →
   RMRuns (rmSubDestr src dst) u (Function.update (Function.update u src 0) dst (u dst - k)) by
  exact this (s src) s rfl
 intro k
 induction k with
 | zero =>
  intro u hu
  unfold rmSubDestr
  rw [rmRuns_whileDec_zero_iff _ _ _ _ hu]
  funext x
  by_cases hx1 : x=dst
  ·subst hx1;simp
  ·by_cases hx2 : x=src
   ·subst hx2;simp [hne,hu]
   ·simp [hx1,hx2]
 | succ k ih =>
  intro u hu
  have hbwf : RMProg.wf ([RMInstr.dec dst 1 1] : RMProg):=by
   intro ins h;simp at h;subst h;simp [RMInstr.wf]
  unfold rmSubDestr
  rw [rmRuns_whileDec_succ_iff _ hbwf _ _ hu]
  let u1:=Function.update u src k
  let u2:=Function.update u1 dst (u1 dst - 1)
  have hstep : RMRuns [RMInstr.dec dst 1 1] u1 u2:=by
   refine ⟨1,?_⟩
   cases hd : u1 dst with
   | zero =>
    have hupd : u2=u1:=by
     funext x;by_cases hx : x=dst
     ·subst hx;simp [u2,hd]
     ·simp [u2,hx]
    rw [hupd];simp [rmStep,hd]
   | succ m =>
    simp [rmStep,hd,u2]
  refine ⟨u2,hstep,?_⟩
  have hu2src : u2 src=k:=by simp [u2,u1,hne]
  have hu2dst : u2 dst=u dst - 1:=by simp [u2,u1,Ne.symm hne]
  have hrun:=ih u2 hu2src
  have hfin : Function.update (Function.update u2 src 0) dst (u2 dst - k) =
    Function.update (Function.update u src 0) dst (u dst - (k + 1)):=by
   funext x
   by_cases hx1 : x=dst
   ·subst hx1;simp [hu2dst];omega
   ·by_cases hx2 : x=src
    ·subst hx2;simp [hx1]
    ·simp [u2,u1,hx1,hx2]
  rw [← hfin]
  exact hrun
lemma rmCmpLtLoop_wf (tA tB res : ℕ) : (rmCmpLtLoop tA tB res).wf:=by
 intro ins h
 simp only [rmCmpLtLoop,List.mem_cons,List.not_mem_nil,or_false,List.length_cons,List.length_nil] at h ⊢
 rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RMInstr.wf]
lemma rmCmpLtLoop_touches (tA tB res : ℕ) : (rmCmpLtLoop tA tB res).touchesOnly {tA,tB,res} := by
 intro ins h
 simp only [rmCmpLtLoop,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RMInstr.reg]
lemma rmRuns_cmpLtLoop {tA tB res : ℕ} (h1 : tA ≠ tB) (h2 : tA ≠ res) (h3 : tB ≠ res)
  (s : Regs) (hres : s res=0) :
  RMRuns (rmCmpLtLoop tA tB res) s
   (Function.update (Function.update (Function.update s tA 0) tB 0) res
    (if s tA < s tB then 1 else 0)):=by
 let L:=rmCmpLtLoop tA tB res
 have hpc4 : ∀ (a : ℕ) (u : Regs),u tA=a →
   ∃ t,(Option.bind · (rmStep L))^[t] (some (4,u))=some (7,Function.update u tA 0):=by
  intro a
  induction a with
  | zero =>
   intro u hu
   have hupd : Function.update u tA 0=u:=by
    funext x;by_cases hx : x=tA
    ·subst hx;simp [hu]
    ·simp [hx]
   rw [hupd]
   exact ⟨1,by simp [L,rmCmpLtLoop,rmStep,hu]⟩
  | succ a ih =>
   intro u hu
   obtain ⟨t,ht⟩:=ih (Function.update u tA a) (by simp)
   refine ⟨t + 1,?_⟩
   rw [Function.iterate_succ_apply]
   have h1s : rmStep L (4,u)=some (4,Function.update u tA a):=by
    simp [L,rmCmpLtLoop,rmStep,hu]
   simpa [h1s,Function.update_idem] using ht
 have hpc3 : ∀ (b : ℕ) (u : Regs),u tB=b →
   ∃ t,(Option.bind · (rmStep L))^[t] (some (3,u)) =
    some (7,Function.update (Function.update u tB 0) tA 0):=by
  intro b
  induction b with
  | zero =>
   intro u hu
   have hupd : Function.update u tB 0=u:=by
    funext x;by_cases hx : x=tB
    ·subst hx;simp [hu]
    ·simp [hx]
   rw [hupd]
   obtain ⟨t,ht⟩:=hpc4 (u tA) u rfl
   refine ⟨t + 1,?_⟩
   rw [Function.iterate_succ_apply]
   have h1s : rmStep L (3,u)=some (4,u):=by simp [L,rmCmpLtLoop,rmStep,hu]
   simpa [h1s] using ht
  | succ b ih =>
   intro u hu
   obtain ⟨t,ht⟩:=ih (Function.update u tB b) (by simp)
   refine ⟨t + 1,?_⟩
   rw [Function.iterate_succ_apply]
   have h1s : rmStep L (3,u)=some (3,Function.update u tB b):=by
    simp [L,rmCmpLtLoop,rmStep,hu]
   simpa [h1s,Function.update_idem] using ht
 have hpc6 : ∀ (b : ℕ) (u : Regs),u tB=b →
   ∃ t,(Option.bind · (rmStep L))^[t] (some (6,u))=some (7,Function.update u tB 0):=by
  intro b
  induction b with
  | zero =>
   intro u hu
   have hupd : Function.update u tB 0=u:=by
    funext x;by_cases hx : x=tB
    ·subst hx;simp [hu]
    ·simp [hx]
   rw [hupd]
   exact ⟨1,by simp [L,rmCmpLtLoop,rmStep,hu]⟩
  | succ b ih =>
   intro u hu
   obtain ⟨t,ht⟩:=ih (Function.update u tB b) (by simp)
   refine ⟨t + 1,?_⟩
   rw [Function.iterate_succ_apply]
   have h1s : rmStep L (6,u)=some (6,Function.update u tB b):=by
    simp [L,rmCmpLtLoop,rmStep,hu]
   simpa [h1s,Function.update_idem] using ht
 have hpc5 : ∀ (a : ℕ) (u : Regs),u tA=a →
   ∃ t,(Option.bind · (rmStep L))^[t] (some (5,u)) =
    some (7,Function.update (Function.update u tA 0) tB 0):=by
  intro a
  induction a with
  | zero =>
   intro u hu
   have hupd : Function.update u tA 0=u:=by
    funext x;by_cases hx : x=tA
    ·subst hx;simp [hu]
    ·simp [hx]
   rw [hupd]
   obtain ⟨t,ht⟩:=hpc6 (u tB) u rfl
   refine ⟨t + 1,?_⟩
   rw [Function.iterate_succ_apply]
   have h1s : rmStep L (5,u)=some (6,u):=by simp [L,rmCmpLtLoop,rmStep,hu]
   simpa [h1s] using ht
  | succ a ih =>
   intro u hu
   obtain ⟨t,ht⟩:=ih (Function.update u tA a) (by simp)
   refine ⟨t + 1,?_⟩
   rw [Function.iterate_succ_apply]
   have h1s : rmStep L (5,u)=some (5,Function.update u tA a):=by
    simp [L,rmCmpLtLoop,rmStep,hu]
   simpa [h1s,Function.update_idem] using ht
 suffices ∀ (b : ℕ) (u : Regs),u tB=b → u res=0 →
   RMRuns L u (Function.update (Function.update (Function.update u tA 0) tB 0) res
    (if u tA < b then 1 else 0)) by
  exact this (s tB) s rfl hres
 intro b
 induction b with
 | zero =>
  intro u hub hures
  have hnotlt : ¬ u tA < 0:=Nat.not_lt_zero _
  simp only [hnotlt,↓reduceIte]
  obtain ⟨t,ht⟩:=hpc5 (u tA) u rfl
  refine ⟨t + 1,?_⟩
  rw [Function.iterate_succ_apply]
  have h1s : rmStep L (0,u)=some (5,u):=by simp [L,rmCmpLtLoop,rmStep,hub]
  simp only [Option.bind_some,h1s]
  have hfin : Function.update (Function.update u tA 0) tB 0 =
    Function.update (Function.update (Function.update u tA 0) tB 0) res 0:=by
   funext x
   by_cases hx : x=res
   ·subst hx;simp [Ne.symm h2,Ne.symm h3,hures]
   ·simp [hx]
  simpa [L,rmCmpLtLoop,← hfin] using ht
 | succ b ih =>
  intro u hub hures
  cases hua : u tA with
  | zero =>
   have hlt : 0 < b + 1:=Nat.zero_lt_succ b
   simp only [hlt,↓reduceIte]
   let u1:=Function.update u tB b
   let u2:=Function.update u1 res (u1 res + 1)
   have hu1a : u1 tA=0:=by simp [u1,h1,hua]
   have hu2b : u2 tB=b:=by simp [u2,u1,h3]
   obtain ⟨t,ht⟩:=hpc3 b u2 hu2b
   refine ⟨t + 3,?_⟩
   rw [show t + 3=3 + t by omega,rmStep_iter_add]
   have h3s : (Option.bind · (rmStep L))^[3] (some (0,u))=some (3,u2):=by
    change ((rmStep L (0,u)).bind (rmStep L)).bind (rmStep L)=some (3,u2)
    have s1 : rmStep L (0,u)=some (1,u1):=by simp [L,rmCmpLtLoop,rmStep,hub,u1]
    have s2 : rmStep L (1,u1)=some (2,u1):=by simp [L,rmCmpLtLoop,rmStep,hu1a]
    have s3 : rmStep L (2,u1)=some (3,u2):=by simp [L,rmCmpLtLoop,rmStep,u2]
    rw [s1,Option.bind_some,s2,Option.bind_some,s3]
   rw [h3s]
   have hfin : Function.update (Function.update u2 tB 0) tA 0 =
     Function.update (Function.update (Function.update u tA 0) tB 0) res 1:=by
    funext x
    by_cases hx1 : x=res
    ·subst hx1;simp [u2,u1,Ne.symm h2,Ne.symm h3,hures]
    ·by_cases hx2 : x=tA
     ·subst hx2;simp [h1,hx1]
     ·by_cases hx3 : x=tB
      ·subst hx3;simp [hx1,hx2]
      ·simp [u2,u1,hx1,hx2,hx3]
   simpa [L,rmCmpLtLoop,← hfin] using ht
  | succ a =>
   let u1:=Function.update u tB b
   let u2:=Function.update u1 tA a
   have hu1a : u1 tA=a + 1:=by simp [u1,h1,hua]
   have hu2b : u2 tB=b:=by simp [u2,u1,Ne.symm h1]
   have hu2r : u2 res=0:=by simp [u2,u1,Ne.symm h2,Ne.symm h3,hures]
   have hu2a : u2 tA=a:=by simp [u2]
   obtain ⟨t,ht⟩:=ih u2 hu2b hu2r
   refine ⟨2 + t,?_⟩
   rw [rmStep_iter_add]
   have h2s : (Option.bind · (rmStep L))^[2] (some (0,u))=some (0,u2):=by
    change (rmStep L (0,u)).bind (rmStep L)=some (0,u2)
    have s1 : rmStep L (0,u)=some (1,u1):=by simp [L,rmCmpLtLoop,rmStep,hub,u1]
    have s2 : rmStep L (1,u1)=some (0,u2):=by simp [L,rmCmpLtLoop,rmStep,hu1a,u2]
    rw [s1,Option.bind_some,s2]
   rw [h2s]
   have hfin : Function.update (Function.update (Function.update u2 tA 0) tB 0) res
     (if u2 tA < b then 1 else 0) =
     Function.update (Function.update (Function.update u tA 0) tB 0) res
      (if a + 1 < b + 1 then 1 else 0):=by
    have hlt : (u2 tA < b) ↔ (a + 1 < b + 1):=by rw [hu2a];omega
    simp only [hlt]
    funext x
    by_cases hx1 : x=res
    ·subst hx1;simp
    ·by_cases hx2 : x=tB
     ·subst hx2;simp [hx1]
     ·by_cases hx3 : x=tA
      ·subst hx3;simp [hx1,hx2]
      ·simp [u2,u1,hx1,hx2,hx3]
   rw [← hfin]
   exact ht
lemma rmCmpLt_wf (a b res tA tB tC : ℕ) : (rmCmpLt a b res tA tB tC).wf :=
 rmSeq_wf (rmCopy_wf a tA tC) (rmSeq_wf (rmCopy_wf b tB tC) (rmCmpLtLoop_wf tA tB res))
lemma rmCmpLt_touches (a b res tA tB tC : ℕ) :
  (rmCmpLt a b res tA tB tC).touchesOnly {a,b,res,tA,tB,tC} :=
 rmSeq_touches
  (rmProg_touchesOnly_mono (rmCopy_touches a tA tC) (by intro x hx;simp at hx ⊢;tauto))
  (rmSeq_touches
   (rmProg_touchesOnly_mono (rmCopy_touches b tB tC) (by intro x hx;simp at hx ⊢;tauto))
   (rmProg_touchesOnly_mono (rmCmpLtLoop_touches tA tB res) (by intro x hx;simp at hx ⊢;tauto)))
lemma rmRuns_cmpLt {a b res tA tB tC : ℕ}
  (_hab : a ≠ b) (_har : a ≠ res) (hatA : a ≠ tA) (_hatB : a ≠ tB) (hatC : a ≠ tC)
  (_hbr : b ≠ res) (hbtA : b ≠ tA) (hbtB : b ≠ tB) (hbtC : b ≠ tC)
  (hrtA : res ≠ tA) (hrtB : res ≠ tB) (htAtB : tA ≠ tB) (htAtC : tA ≠ tC) (htBtC : tB ≠ tC)
  (s : Regs) (hres : s res=0) (htA : s tA=0) (htB : s tB=0) (htC : s tC=0) :
  RMRuns (rmCmpLt a b res tA tB tC) s (Function.update s res (if s a < s b then 1 else 0)):=by
 let s1:=Function.update s tA (s tA + s a)
 let s2:=Function.update s1 tB (s1 tB + s1 b)
 have h1:=rmRuns_copy hatA hatC htAtC s htC
 have hs1C : s1 tC=0:=by simp [s1,Ne.symm htAtC,htC]
 have h2:=rmRuns_copy hbtB hbtC htBtC s1 hs1C
 have hs2r : s2 res=0:=by simp [s2,s1,hrtB,hrtA,hres]
 have h3:=rmRuns_cmpLtLoop htAtB (Ne.symm hrtA) (Ne.symm hrtB) s2 hs2r
 have hfin : Function.update (Function.update (Function.update s2 tA 0) tB 0) res
   (if s2 tA < s2 tB then 1 else 0) =
   Function.update s res (if s a < s b then 1 else 0):=by
  have hs2A : s2 tA=s a:=by simp [s2,s1,htAtB,htA]
  have hs2B : s2 tB=s b:=by simp [s2,s1,Ne.symm htAtB,hbtA,htB]
  rw [hs2A,hs2B]
  funext x
  by_cases hx1 : x=res
  ·subst hx1;simp
  ·by_cases hx2 : x=tB
   ·subst hx2;simp [hx1,htB]
   ·by_cases hx3 : x=tA
    ·subst hx3;simp [hx1,hx2,htA]
    ·simp [s2,s1,hx1,hx2,hx3]
 rw [← hfin]
 exact rmRuns_seq_fwd h1 (rmRuns_seq_fwd h2 h3)
lemma rmMulAdd_wf (a b dst tA tC : ℕ) : (rmMulAdd a b dst tA tC).wf :=
 rmSeq_wf (rmCopy_wf a tA tC) (rmWhileDec_wf tA (rmCopy_wf b dst tC))
lemma rmMulAdd_touches (a b dst tA tC : ℕ) :
  (rmMulAdd a b dst tA tC).touchesOnly {a,b,dst,tA,tC} :=
 rmSeq_touches
  (rmProg_touchesOnly_mono (rmCopy_touches a tA tC) (by intro x hx;simp at hx ⊢;tauto))
  (rmWhileDec_touches (by simp)
   (rmProg_touchesOnly_mono (rmCopy_touches b dst tC) (by intro x hx;simp at hx ⊢;tauto)))
lemma rmRuns_mulAdd {a b dst tA tC : ℕ}
  (hatA : a ≠ tA) (hatC : a ≠ tC) (hbd : b ≠ dst) (hbtA : b ≠ tA) (hbtC : b ≠ tC)
  (hdtA : dst ≠ tA) (hdtC : dst ≠ tC) (htAtC : tA ≠ tC)
  (s : Regs) (htA : s tA=0) (htC : s tC=0) :
  RMRuns (rmMulAdd a b dst tA tC) s (Function.update s dst (s dst + s a * s b)):=by
 let s1:=Function.update s tA (s tA + s a)
 have h1:=rmRuns_copy hatA hatC htAtC s htC
 have hloop : ∀ (k : ℕ) (u : Regs),u tA=k → u tC=0 →
   RMRuns (rmWhileDec tA (rmCopy b dst tC)) u
    (Function.update (Function.update u tA 0) dst (u dst + k * u b)):=by
  intro k
  induction k with
  | zero =>
   intro u huk _
   rw [rmRuns_whileDec_zero_iff _ _ _ _ huk]
   funext x
   by_cases hx1 : x=dst
   ·subst hx1;simp
   ·by_cases hx2 : x=tA
    ·subst hx2;simp [hx1,huk]
    ·simp [hx1,hx2]
  | succ k ih =>
   intro u huk hutC
   rw [rmRuns_whileDec_succ_iff _ (rmCopy_wf b dst tC) _ _ huk]
   let u1:=Function.update u tA k
   let u2:=Function.update u1 dst (u1 dst + u1 b)
   have hu1C : u1 tC=0:=by simp [u1,Ne.symm htAtC,hutC]
   refine ⟨u2,rmRuns_copy hbd hbtC hdtC u1 hu1C,?_⟩
   have hu2tA : u2 tA=k:=by simp [u2,u1,Ne.symm hdtA]
   have hu2tC : u2 tC=0:=by simp [u2,u1,Ne.symm hdtC,Ne.symm htAtC,hutC]
   have hrun:=ih u2 hu2tA hu2tC
   have hu2b : u2 b=u b:=by simp [u2,u1,hbd,hbtA]
   have hu2dst : u2 dst=u dst + u b:=by simp [u2,u1,hdtA,hbtA]
   have hfin : Function.update (Function.update u2 tA 0) dst (u2 dst + k * u2 b) =
     Function.update (Function.update u tA 0) dst (u dst + (k + 1) * u b):=by
    funext x
    by_cases hx1 : x=dst
    ·subst hx1;simp [hu2dst,hu2b];ring
    ·by_cases hx2 : x=tA
     ·subst hx2;simp [hx1]
     ·simp [u2,u1,hx1,hx2]
   rw [← hfin]
   exact hrun
 have hs1tA : s1 tA=s a:=by simp [s1,htA]
 have hs1tC : s1 tC=0:=by simp [s1,Ne.symm htAtC,htC]
 have h2:=hloop (s a) s1 hs1tA hs1tC
 have hfin : Function.update (Function.update s1 tA 0) dst (s1 dst + s a * s1 b) =
   Function.update s dst (s dst + s a * s b):=by
  have hs1dst : s1 dst=s dst:=by simp [s1,hdtA]
  have hs1b : s1 b=s b:=by simp [s1,hbtA]
  rw [hs1dst,hs1b]
  funext x
  by_cases hx1 : x=dst
  ·subst hx1;simp
  ·by_cases hx2 : x=tA
   ·subst hx2;simp [hx1,htA]
   ·simp [s1,hx1,hx2]
 rw [← hfin]
 exact rmRuns_seq_fwd h1 h2
lemma rmPair_wf (a b out s0 s1 s2 s3 : ℕ) : (rmPair a b out s0 s1 s2 s3).wf :=
 rmSeq_wf (rmCmpLt_wf a b s0 s1 s2 s3)
  (rmSeq_wf
   (rmIfPos_wf s0
    (rmSeq_wf (rmMulAdd_wf b b out s1 s2) (rmCopy_wf a out s1))
    (rmSeq_wf (rmMulAdd_wf a a out s1 s2) (rmSeq_wf (rmCopy_wf a out s1) (rmCopy_wf b out s1))))
   (rmClear_wf s0))
lemma rmRuns_pair {a b out s0 s1 s2 s3 : ℕ}
  (hnd : [a,b,out,s0,s1,s2,s3].Nodup)
  (s : Regs) (hout : s out=0) (hs0 : s s0=0) (hs1 : s s1=0) (hs2 : s s2=0) (hs3 : s s3=0) :
  RMRuns (rmPair a b out s0 s1 s2 s3) s (Function.update s out (Nat.pair (s a) (s b))):=by
 have hne : ∀ i j : Fin 7,i ≠ j → [a,b,out,s0,s1,s2,s3][i.val] ≠ [a,b,out,s0,s1,s2,s3][j.val]:=by
  intro i j hij heq
  exact hij (List.nodup_iff_injective_getElem.mp hnd heq)
 have hab : a ≠ b:=hne 0 1 (by decide)
 have hao : a ≠ out:=hne 0 2 (by decide)
 have has0 : a ≠ s0:=hne 0 3 (by decide)
 have has1 : a ≠ s1:=hne 0 4 (by decide)
 have has2 : a ≠ s2:=hne 0 5 (by decide)
 have has3 : a ≠ s3:=hne 0 6 (by decide)
 have hbo : b ≠ out:=hne 1 2 (by decide)
 have hbs0 : b ≠ s0:=hne 1 3 (by decide)
 have hbs1 : b ≠ s1:=hne 1 4 (by decide)
 have hbs2 : b ≠ s2:=hne 1 5 (by decide)
 have hbs3 : b ≠ s3:=hne 1 6 (by decide)
 have hos0 : out ≠ s0:=hne 2 3 (by decide)
 have hos1 : out ≠ s1:=hne 2 4 (by decide)
 have hos2 : out ≠ s2:=hne 2 5 (by decide)
 have hs01 : s0 ≠ s1:=hne 3 4 (by decide)
 have hs02 : s0 ≠ s2:=hne 3 5 (by decide)
 have hs12 : s1 ≠ s2:=hne 4 5 (by decide)
 have hs13 : s1 ≠ s3:=hne 4 6 (by decide)
 have hs23 : s2 ≠ s3:=hne 5 6 (by decide)
 let u1:=Function.update s s0 (if s a < s b then 1 else 0)
 have hcmp:=rmRuns_cmpLt hab has0 has1 has2 has3 hbs0 hbs1 hbs2 hbs3
  hs01 hs02 hs12 hs13 hs23 s hs0 hs1 hs2 hs3
 have hbranch : RMRuns
   (rmIfPos s0
    (rmSeq (rmMulAdd b b out s1 s2) (rmCopy a out s1))
    (rmSeq (rmMulAdd a a out s1 s2) (rmSeq (rmCopy a out s1) (rmCopy b out s1))))
   u1 (Function.update u1 out (Nat.pair (s a) (s b))):=by
  rw [rmRuns_ifPos_iff s0
   (rmSeq_wf (rmMulAdd_wf b b out s1 s2) (rmCopy_wf a out s1))
   (rmSeq_wf (rmMulAdd_wf a a out s1 s2) (rmSeq_wf (rmCopy_wf a out s1) (rmCopy_wf b out s1)))]
  by_cases hlt : s a < s b
  ·left
   refine ⟨by simp [u1,hlt],?_⟩
   have hu1s1 : u1 s1=0:=by simp [u1,Ne.symm hs01,hs1]
   have hu1s2 : u1 s2=0:=by simp [u1,Ne.symm hs02,hs2]
   have hm:=rmRuns_mulAdd hbs1 hbs2 hbo hbs1 hbs2 hos1 hos2 hs12 u1 hu1s1 hu1s2
   let u2:=Function.update u1 out (u1 out + u1 b * u1 b)
   have hu2s1 : u2 s1=0:=by simp [u2,Ne.symm hos1,hu1s1]
   have hc:=rmRuns_copy hao has1 hos1 u2 hu2s1
   have hfin : Function.update u2 out (u2 out + u2 a)=Function.update u1 out (Nat.pair (s a) (s b)):=by
    have hu1b : u1 b=s b:=by simp [u1,hbs0]
    have hu1a : u1 a=s a:=by simp [u1,has0]
    have hu1o : u1 out=0:=by simp [u1,hos0,hout]
    have hu2a : u2 a=s a:=by simp [u2,hao,hu1a]
    have hu2o : u2 out=s b * s b:=by simp [u2,hu1o,hu1b]
    rw [hu2o,hu2a,Nat.pair,if_pos hlt]
    simp [u2]
   rw [← hfin]
   exact rmRuns_seq_fwd hm hc
  ·right
   refine ⟨by simp [u1,hlt],?_⟩
   have hu1s1 : u1 s1=0:=by simp [u1,Ne.symm hs01,hs1]
   have hu1s2 : u1 s2=0:=by simp [u1,Ne.symm hs02,hs2]
   have hm:=rmRuns_mulAdd has1 has2 hao has1 has2 hos1 hos2 hs12 u1 hu1s1 hu1s2
   let u2:=Function.update u1 out (u1 out + u1 a * u1 a)
   have hu2s1 : u2 s1=0:=by simp [u2,Ne.symm hos1,hu1s1]
   have hc1:=rmRuns_copy hao has1 hos1 u2 hu2s1
   let u3:=Function.update u2 out (u2 out + u2 a)
   have hu3s1 : u3 s1=0:=by simp [u3,Ne.symm hos1,hu2s1]
   have hc2:=rmRuns_copy hbo hbs1 hos1 u3 hu3s1
   have hfin : Function.update u3 out (u3 out + u3 b)=Function.update u1 out (Nat.pair (s a) (s b)):=by
    have hu1b : u1 b=s b:=by simp [u1,hbs0]
    have hu1a : u1 a=s a:=by simp [u1,has0]
    have hu1o : u1 out=0:=by simp [u1,hos0,hout]
    have hu2a : u2 a=s a:=by simp [u2,hao,hu1a]
    have hu2o : u2 out=s a * s a:=by simp [u2,hu1o,hu1a]
    have hu3b : u3 b=s b:=by simp [u3,u2,hbo,hu1b]
    have hu3o : u3 out=s a * s a + s a:=by simp [u3,hu2o,hu2a]
    rw [hu3o,hu3b,Nat.pair,if_neg hlt]
    simp [u3,u2]
   rw [← hfin]
   exact rmRuns_seq_fwd hm (rmRuns_seq_fwd hc1 hc2)
 have hclr:=rmRuns_clear s0 (Function.update u1 out (Nat.pair (s a) (s b)))
 have hfin : Function.update (Function.update u1 out (Nat.pair (s a) (s b))) s0 0 =
   Function.update s out (Nat.pair (s a) (s b)):=by
  funext x
  by_cases hx1 : x=s0
  ·subst hx1;simp [Ne.symm hos0,hs0]
  ·by_cases hx2 : x=out
   ·subst hx2;simp [hx1]
   ·simp [u1,hx1,hx2]
 rw [← hfin]
 exact rmRuns_seq_fwd hcmp (rmRuns_seq_fwd hbranch hclr)
lemma rmUnpair_wf (n outL outR s0 s1 s2 s3 s4 s5 : ℕ) :
  (rmUnpair n outL outR s0 s1 s2 s3 s4 s5).wf:=by
 unfold rmUnpair
 refine rmSeq_wf (rmCopy_wf n s0 s4) (rmSeq_wf (rmLoopUntilZero_wf s3 ?_) ?_)
 ·exact rmSeq_wf (rmCopy_wf s1 s2 s4)
   (rmSeq_wf (rmCopy_wf s1 s2 s4)
    (rmSeq_wf (rmInc_wf s2)
     (rmSeq_wf (rmCmpLt_wf s0 s2 s3 s4 s5 outL)
      (rmIfPos_wf s3
       (rmSeq_wf (rmClear_wf s2) (rmClear_wf s3))
       (rmSeq_wf (rmSubDestr_wf s2 s0) (rmSeq_wf (rmInc_wf s1) (rmInc_wf s3)))))))
 ·exact rmSeq_wf (rmCmpLt_wf s0 s1 s3 s4 s5 s2)
   (rmIfPos_wf s3
    (rmSeq_wf (rmMove_wf s0 outL) (rmSeq_wf (rmMove_wf s1 outR) (rmClear_wf s3)))
    (rmSeq_wf (rmMove_wf s1 outL)
     (rmSeq_wf (rmCopy_wf outL s2 s4) (rmSeq_wf (rmSubDestr_wf s2 s0) (rmMove_wf s0 outR)))))
lemma sqrt_unique_of_rem {N r rem : ℕ} (h1 : r * r + rem=N) (h2 : rem < 2 * r + 1) :
  N.sqrt=r:=by
 have hle : r * r ≤ N:=by omega
 have hlt : N < (r + 1) ^ 2:=by nlinarith
 exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hlt)) (Nat.le_sqrt.mpr hle)
lemma rmRuns_unpair {n outL outR s0 s1 s2 s3 s4 s5 : ℕ}
  (hnd : [n,outL,outR,s0,s1,s2,s3,s4,s5].Nodup)
  (s : Regs)
  (hL : s outL=0) (hR : s outR=0)
  (hs0 : s s0=0) (hs1 : s s1=0) (hs2 : s s2=0)
  (hs3 : s s3=0) (hs4 : s s4=0) (hs5 : s s5=0) :
  RMRuns (rmUnpair n outL outR s0 s1 s2 s3 s4 s5) s
   (Function.update (Function.update s outL (Nat.unpair (s n)).1) outR (Nat.unpair (s n)).2):=by
 have hne : ∀ i j : Fin 9,i ≠ j →
   [n,outL,outR,s0,s1,s2,s3,s4,s5][i.val] ≠ [n,outL,outR,s0,s1,s2,s3,s4,s5][j.val]:=by
  intro i j hij heq
  exact hij (List.nodup_iff_injective_getElem.mp hnd heq)
 have hns0 : n ≠ s0:=hne 0 3 (by decide)
 have hns4 : n ≠ s4:=hne 0 7 (by decide)
 have hLR : outL ≠ outR:=hne 1 2 (by decide)
 have hLs0 : outL ≠ s0:=hne 1 3 (by decide)
 have hLs1 : outL ≠ s1:=hne 1 4 (by decide)
 have hLs2 : outL ≠ s2:=hne 1 5 (by decide)
 have hLs3 : outL ≠ s3:=hne 1 6 (by decide)
 have hLs4 : outL ≠ s4:=hne 1 7 (by decide)
 have hLs5 : outL ≠ s5:=hne 1 8 (by decide)
 have hRs0 : outR ≠ s0:=hne 2 3 (by decide)
 have hRs1 : outR ≠ s1:=hne 2 4 (by decide)
 have hRs2 : outR ≠ s2:=hne 2 5 (by decide)
 have hRs3 : outR ≠ s3:=hne 2 6 (by decide)
 have hs01 : s0 ≠ s1:=hne 3 4 (by decide)
 have hs02 : s0 ≠ s2:=hne 3 5 (by decide)
 have hs03 : s0 ≠ s3:=hne 3 6 (by decide)
 have hs04 : s0 ≠ s4:=hne 3 7 (by decide)
 have hs05 : s0 ≠ s5:=hne 3 8 (by decide)
 have hs12 : s1 ≠ s2:=hne 4 5 (by decide)
 have hs13 : s1 ≠ s3:=hne 4 6 (by decide)
 have hs14 : s1 ≠ s4:=hne 4 7 (by decide)
 have hs15 : s1 ≠ s5:=hne 4 8 (by decide)
 have hs23 : s2 ≠ s3:=hne 5 6 (by decide)
 have hs24 : s2 ≠ s4:=hne 5 7 (by decide)
 have hs25 : s2 ≠ s5:=hne 5 8 (by decide)
 have hs34 : s3 ≠ s4:=hne 6 7 (by decide)
 have hs35 : s3 ≠ s5:=hne 6 8 (by decide)
 have hs45 : s4 ≠ s5:=hne 7 8 (by decide)
 unfold rmUnpair
 let loopBody : RMProg :=
  rmSeq (rmCopy s1 s2 s4)
   (rmSeq (rmCopy s1 s2 s4)
    (rmSeq (rmInc s2)
     (rmSeq (rmCmpLt s0 s2 s3 s4 s5 outL)
      (rmIfPos s3
       (rmSeq (rmClear s2) (rmClear s3))
       (rmSeq (rmSubDestr s2 s0) (rmSeq (rmInc s1) (rmInc s3)))))))
 have hbwf : loopBody.wf :=
  rmSeq_wf (rmCopy_wf s1 s2 s4)
   (rmSeq_wf (rmCopy_wf s1 s2 s4)
    (rmSeq_wf (rmInc_wf s2)
     (rmSeq_wf (rmCmpLt_wf s0 s2 s3 s4 s5 outL)
      (rmIfPos_wf s3
       (rmSeq_wf (rmClear_wf s2) (rmClear_wf s3))
       (rmSeq_wf (rmSubDestr_wf s2 s0) (rmSeq_wf (rmInc_wf s1) (rmInc_wf s3)))))))
 have hbody_lt : ∀ (u : Regs),u s2=0 → u s3=0 → u s4=0 → u s5=0 → u outL=0 →
   u s0 < 2 * u s1 + 1 → RMRuns loopBody u u:=by
  intro u hu2 hu3 hu4 hu5 huL hlt
  let u1:=Function.update u s2 (u s2 + u s1)
  let u2:=Function.update u1 s2 (u1 s2 + u1 s1)
  let u3:=Function.update u2 s2 (u2 s2 + 1)
  let u4:=Function.update u3 s3 (if u3 s0 < u3 s2 then 1 else 0)
  have hr1:=rmRuns_copy hs12 hs14 hs24 u hu4
  have hu1s4 : u1 s4=0:=by simp [u1,Ne.symm hs24,hu4]
  have hr2:=rmRuns_copy hs12 hs14 hs24 u1 hu1s4
  have hr3:=rmRuns_inc s2 u2
  have hu3s3 : u3 s3=0:=by simp [u3,u2,u1,Ne.symm hs23,hu3]
  have hu3s4 : u3 s4=0:=by simp [u3,u2,u1,Ne.symm hs24,hu4]
  have hu3s5 : u3 s5=0:=by simp [u3,u2,u1,Ne.symm hs25,hu5]
  have hu3L : u3 outL=0:=by simp [u3,u2,u1,hLs2,huL]
  have hr4:=rmRuns_cmpLt hs02 hs03 hs04 hs05 (Ne.symm hLs0) hs23 hs24 hs25 (Ne.symm hLs2)
   hs34 hs35 hs45 (Ne.symm hLs4) (Ne.symm hLs5) u3 hu3s3 hu3s4 hu3s5 hu3L
  have hu3s0 : u3 s0=u s0:=by simp [u3,u2,u1,hs02]
  have hu3s2 : u3 s2=2 * u s1 + 1:=by simp [u3,u2,u1,hs12,hu2];omega
  have hu4s3 : u4 s3=1:=by simp [u4,hu3s0,hu3s2,hlt]
  have hr5 : RMRuns (rmIfPos s3 (rmSeq (rmClear s2) (rmClear s3))
    (rmSeq (rmSubDestr s2 s0) (rmSeq (rmInc s1) (rmInc s3)))) u4 u:=by
   rw [rmRuns_ifPos_iff s3
    (rmSeq_wf (rmClear_wf s2) (rmClear_wf s3))
    (rmSeq_wf (rmSubDestr_wf s2 s0) (rmSeq_wf (rmInc_wf s1) (rmInc_wf s3)))]
   left
   refine ⟨by omega,?_⟩
   have hc1:=rmRuns_clear s2 u4
   have hc2:=rmRuns_clear s3 (Function.update u4 s2 0)
   have hfin : Function.update (Function.update u4 s2 0) s3 0=u:=by
    funext x
    by_cases hx1 : x=s3
    ·subst hx1;simp [hu3]
    ·by_cases hx2 : x=s2
     ·subst hx2;simp [hx1,hu2]
     ·simp [u4,u3,u2,u1,hx1,hx2]
   rw [← hfin]
   exact rmRuns_seq_fwd hc1 hc2
  exact rmRuns_seq_fwd hr1 (rmRuns_seq_fwd hr2 (rmRuns_seq_fwd hr3 (rmRuns_seq_fwd hr4 hr5)))
 have hbody_ge : ∀ (u : Regs),u s2=0 → u s3=0 → u s4=0 → u s5=0 → u outL=0 →
   2 * u s1 + 1 ≤ u s0 →
   RMRuns loopBody u
    (Function.update (Function.update (Function.update u s0 (u s0 - (2 * u s1 + 1))) s1 (u s1 + 1)) s3 1):=by
  intro u hu2 hu3 hu4 hu5 huL hge
  let u1:=Function.update u s2 (u s2 + u s1)
  let u2:=Function.update u1 s2 (u1 s2 + u1 s1)
  let u3:=Function.update u2 s2 (u2 s2 + 1)
  let u4:=Function.update u3 s3 (if u3 s0 < u3 s2 then 1 else 0)
  have hr1:=rmRuns_copy hs12 hs14 hs24 u hu4
  have hu1s4 : u1 s4=0:=by simp [u1,Ne.symm hs24,hu4]
  have hr2:=rmRuns_copy hs12 hs14 hs24 u1 hu1s4
  have hr3:=rmRuns_inc s2 u2
  have hu3s3 : u3 s3=0:=by simp [u3,u2,u1,Ne.symm hs23,hu3]
  have hu3s4 : u3 s4=0:=by simp [u3,u2,u1,Ne.symm hs24,hu4]
  have hu3s5 : u3 s5=0:=by simp [u3,u2,u1,Ne.symm hs25,hu5]
  have hu3L : u3 outL=0:=by simp [u3,u2,u1,hLs2,huL]
  have hr4:=rmRuns_cmpLt hs02 hs03 hs04 hs05 (Ne.symm hLs0) hs23 hs24 hs25 (Ne.symm hLs2)
   hs34 hs35 hs45 (Ne.symm hLs4) (Ne.symm hLs5) u3 hu3s3 hu3s4 hu3s5 hu3L
  have hu3s0 : u3 s0=u s0:=by simp [u3,u2,u1,hs02]
  have hu3s2 : u3 s2=2 * u s1 + 1:=by simp [u3,u2,u1,hs12,hu2];omega
  have hnotlt : ¬ u3 s0 < u3 s2:=by omega
  have hu4s3 : u4 s3=0:=by simp [u4,hnotlt]
  have hr5 : RMRuns (rmIfPos s3 (rmSeq (rmClear s2) (rmClear s3))
    (rmSeq (rmSubDestr s2 s0) (rmSeq (rmInc s1) (rmInc s3)))) u4
    (Function.update (Function.update (Function.update u s0 (u s0 - (2 * u s1 + 1))) s1 (u s1 + 1)) s3 1):=by
   rw [rmRuns_ifPos_iff s3
    (rmSeq_wf (rmClear_wf s2) (rmClear_wf s3))
    (rmSeq_wf (rmSubDestr_wf s2 s0) (rmSeq_wf (rmInc_wf s1) (rmInc_wf s3)))]
   right
   refine ⟨hu4s3,?_⟩
   have hsub:=rmRuns_subDestr (Ne.symm hs02) u4
   let u5:=Function.update (Function.update u4 s2 0) s0 (u4 s0 - u4 s2)
   let u6:=Function.update u5 s1 (u5 s1 + 1)
   let u7:=Function.update u6 s3 (u6 s3 + 1)
   have hfin : u7=Function.update (Function.update (Function.update u s0 (u s0 - (2 * u s1 + 1))) s1 (u s1 + 1)) s3 1:=by
    have hu4s0 : u4 s0=u s0:=by simp [u4,hs03,hu3s0]
    have hu4s2 : u4 s2=2 * u s1 + 1:=by simp [u4,hs23,hu3s2]
    have hu5s1 : u5 s1=u s1:=by simp [u5,u4,u3,u2,u1,Ne.symm hs01,hs12,hs13]
    have hu6s3 : u6 s3=0:=by simp [u6,u5,Ne.symm hs13,Ne.symm hs03,Ne.symm hs23,hu4s3]
    funext x
    by_cases hx1 : x=s3
    ·subst hx1;simp [u7,hu6s3]
    ·by_cases hx2 : x=s1
     ·subst hx2;simp [u7,u6,hx1,hu5s1]
     ·by_cases hx3 : x=s0
      ·subst hx3;simp [u7,u6,u5,hx1,hx2,hu4s0,hu4s2]
      ·by_cases hx4 : x=s2
       ·subst hx4;simp [u7,u6,u5,hx1,hx2,hx3,hu2]
       ·simp [u7,u6,u5,u4,u3,u2,u1,hx1,hx2,hx3,hx4]
   rw [← hfin]
   exact rmRuns_seq_fwd hsub (rmRuns_seq_fwd (rmRuns_inc s1 u5) (rmRuns_inc s3 u6))
  exact rmRuns_seq_fwd hr1 (rmRuns_seq_fwd hr2 (rmRuns_seq_fwd hr3 (rmRuns_seq_fwd hr4 hr5)))
 have hloop_run : ∀ (rem : ℕ) (u : Regs),
   u s0=rem → u s2=0 → u s3=0 → u s4=0 → u s5=0 → u outL=0 →
   u s1 * u s1 + rem=s n →
   RMRuns (rmLoopUntilZero s3 loopBody) u
    (Function.update (Function.update u s0 (s n - (s n).sqrt * (s n).sqrt)) s1 (s n).sqrt):=by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
   intro u hu0 hu2 hu3 hu4 hu5 huL hinv
   rw [rmRuns_loopUntilZero_iff s3 hbwf]
   by_cases hlt : rem < 2 * u s1 + 1
   ·refine ⟨u,hbody_lt u hu2 hu3 hu4 hu5 huL (hu0 ▸ hlt),Or.inl ⟨hu3,?_⟩⟩
    have hsq : (s n).sqrt=u s1:=sqrt_unique_of_rem hinv hlt
    rw [hsq]
    funext x
    by_cases hx1 : x=s1
    ·subst hx1;simp
    ·by_cases hx2 : x=s0
     ·subst hx2;simp [hx1];omega
     ·simp [hx1,hx2]
   ·have hge : 2 * u s1 + 1 ≤ rem:=Nat.le_of_not_lt hlt
    let u':=Function.update (Function.update (Function.update u s0 (u s0 - (2 * u s1 + 1))) s1 (u s1 + 1)) s3 1
    refine ⟨u',hbody_ge u hu2 hu3 hu4 hu5 huL (hu0 ▸ hge),Or.inr ⟨by simp [u'],?_⟩⟩
    let u'':=Function.update u' s3 0
    have hrem' : u'' s0=rem - (2 * u s1 + 1):=by simp [u'',u',hs03,hs01,hu0]
    have hlt_rem : rem - (2 * u s1 + 1) < rem:=by omega
    have hinv' : u'' s1 * u'' s1 + (rem - (2 * u s1 + 1))=s n:=by
     have hs1' : u'' s1=u s1 + 1:=by simp [u'',u',hs13]
     rw [hs1']
     have : (u s1 + 1) * (u s1 + 1)=u s1 * u s1 + (2 * u s1 + 1):=by ring
     omega
    have hrec:=ih (rem - (2 * u s1 + 1)) hlt_rem u'' hrem'
     (by simp [u'',u',hs23,Ne.symm hs12,Ne.symm hs02,hu2])
     (by simp [u''])
     (by simp [u'',u',Ne.symm hs34,Ne.symm hs14,Ne.symm hs04,hu4])
     (by simp [u'',u',Ne.symm hs35,Ne.symm hs15,Ne.symm hs05,hu5])
     (by simp [u'',u',hLs3,hLs1,hLs0,huL])
     hinv'
    have hfin : Function.update (Function.update u'' s0 (s n - (s n).sqrt * (s n).sqrt)) s1 (s n).sqrt =
      Function.update (Function.update u s0 (s n - (s n).sqrt * (s n).sqrt)) s1 (s n).sqrt:=by
     funext x
     by_cases hx1 : x=s1
     ·subst hx1;simp
     ·by_cases hx2 : x=s0
      ·subst hx2;simp [hx1]
      ·by_cases hx3 : x=s3
       ·subst hx3;simp [u'',hx1,hx2,hu3]
       ·simp [u'',u',hx1,hx2,hx3]
    rw [← hfin]
    exact hrec
 let v1:=Function.update s s0 (s s0 + s n)
 have hcopy:=rmRuns_copy hns0 hns4 hs04 s hs4
 have hv1s0 : v1 s0=s n:=by simp [v1,hs0]
 have hv1s1 : v1 s1=0:=by simp [v1,Ne.symm hs01,hs1]
 have hv1s2 : v1 s2=0:=by simp [v1,Ne.symm hs02,hs2]
 have hv1s3 : v1 s3=0:=by simp [v1,Ne.symm hs03,hs3]
 have hv1s4 : v1 s4=0:=by simp [v1,Ne.symm hs04,hs4]
 have hv1s5 : v1 s5=0:=by simp [v1,Ne.symm hs05,hs5]
 have hv1L : v1 outL=0:=by simp [v1,hLs0,hL]
 have hlp:=hloop_run (s n) v1 hv1s0 hv1s2 hv1s3 hv1s4 hv1s5 hv1L (by simp [hv1s1])
 let r:=(s n).sqrt
 let rem:=s n - r * r
 let v2:=Function.update (Function.update v1 s0 rem) s1 r
 let v3:=Function.update v2 s3 (if v2 s0 < v2 s1 then 1 else 0)
 have hv2s0 : v2 s0=rem:=by simp [v2,hs01]
 have hv2s1 : v2 s1=r:=by simp [v2]
 have hv2s2 : v2 s2=0:=by simp [v2,Ne.symm hs12,Ne.symm hs02,hv1s2]
 have hv2s3 : v2 s3=0:=by simp [v2,Ne.symm hs13,Ne.symm hs03,hv1s3]
 have hv2s4 : v2 s4=0:=by simp [v2,Ne.symm hs14,Ne.symm hs04,hv1s4]
 have hv2s5 : v2 s5=0:=by simp [v2,Ne.symm hs15,Ne.symm hs05,hv1s5]
 have hv2L : v2 outL=0:=by simp [v2,hLs1,hLs0,hv1L]
 have hv2R : v2 outR=0:=by simp [v2,hRs1,hRs0,v1,hR]
 have hcmp2:=rmRuns_cmpLt hs01 hs03 hs04 hs05 hs02 hs13 hs14 hs15 hs12
  hs34 hs35 hs45 (Ne.symm hs24) (Ne.symm hs25) v2 hv2s3 hv2s4 hv2s5 hv2s2
 have hfin_run : RMRuns
   (rmIfPos s3
    (rmSeq (rmMove s0 outL) (rmSeq (rmMove s1 outR) (rmClear s3)))
    (rmSeq (rmMove s1 outL)
     (rmSeq (rmCopy outL s2 s4) (rmSeq (rmSubDestr s2 s0) (rmMove s0 outR)))))
   v3 (Function.update (Function.update s outL (Nat.unpair (s n)).1) outR (Nat.unpair (s n)).2):=by
  rw [rmRuns_ifPos_iff s3
   (rmSeq_wf (rmMove_wf s0 outL) (rmSeq_wf (rmMove_wf s1 outR) (rmClear_wf s3)))
   (rmSeq_wf (rmMove_wf s1 outL)
    (rmSeq_wf (rmCopy_wf outL s2 s4) (rmSeq_wf (rmSubDestr_wf s2 s0) (rmMove_wf s0 outR))))]
  by_cases hlt : rem < r
  ·left
   refine ⟨by simp [v3,hv2s0,hv2s1,hlt],?_⟩
   have hm1:=rmRuns_move (Ne.symm hLs0) v3
   let w1:=Function.update (Function.update v3 s0 0) outL (v3 outL + v3 s0)
   have hm2:=rmRuns_move (Ne.symm hRs1) w1
   let w2:=Function.update (Function.update w1 s1 0) outR (w1 outR + w1 s1)
   have hclr:=rmRuns_clear s3 w2
   have heq : Function.update w2 s3 0 =
     Function.update (Function.update s outL (Nat.unpair (s n)).1) outR (Nat.unpair (s n)).2:=by
    have hunp : Nat.unpair (s n)=(rem,r):=by
     unfold Nat.unpair;simp only [r,rem,hlt,↓reduceIte]
    rw [hunp]
    funext x
    by_cases hx1 : x=outR
    ·subst hx1
     simp [w2,w1,v3,Ne.symm hLR,hRs0,hRs3,hv2R,Ne.symm hLs1,Ne.symm hs01,hs13,hv2s1]
    ·by_cases hx2 : x=outL
     ·subst hx2;simp [w2,w1,v3,hx1,hLs3,hLs1,hv2L,hv2s0,hs03]
     ·by_cases hx3 : x=s3
      ·subst hx3;simp [hx1,hx2,hs3]
      ·by_cases hx4 : x=s1
       ·subst hx4;simp [w2,hx1,hx2,hx3,hs1]
       ·by_cases hx5 : x=s0
        ·subst hx5;simp [w2,w1,hx1,hx2,hx3,hx4,hs0]
        ·simp [w2,w1,v3,v2,v1,hx1,hx2,hx3,hx4,hx5]
   rw [← heq]
   exact rmRuns_seq_fwd hm1 (rmRuns_seq_fwd hm2 hclr)
  ·right
   refine ⟨by simp [v3,hv2s0,hv2s1,hlt],?_⟩
   have hm1:=rmRuns_move (Ne.symm hLs1) v3
   let w1:=Function.update (Function.update v3 s1 0) outL (v3 outL + v3 s1)
   have hw1s4 : w1 s4=0:=by simp [w1,v3,Ne.symm hLs4,Ne.symm hs14,Ne.symm hs34,hv2s4]
   have hc:=rmRuns_copy hLs2 hLs4 hs24 w1 hw1s4
   let w2:=Function.update w1 s2 (w1 s2 + w1 outL)
   have hsub:=rmRuns_subDestr (Ne.symm hs02) w2
   let w3:=Function.update (Function.update w2 s2 0) s0 (w2 s0 - w2 s2)
   have hm2:=rmRuns_move (Ne.symm hRs0) w3
   let w4:=Function.update (Function.update w3 s0 0) outR (w3 outR + w3 s0)
   have heq : w4 =
     Function.update (Function.update s outL (Nat.unpair (s n)).1) outR (Nat.unpair (s n)).2:=by
    have hunp : Nat.unpair (s n)=(r,rem - r):=by
     unfold Nat.unpair;simp only [r,rem,hlt,↓reduceIte]
    rw [hunp]
    have hw1L : w1 outL=r:=by simp [w1,v3,hLs3,hs13,hv2L,hv2s1]
    have hw2s2 : w2 s2=r:=by
     have hw1s2 : w1 s2=0:=by simp [w1,v3,Ne.symm hLs2,Ne.symm hs12,hs23,hv2s2]
     simp [w2,hw1s2,hw1L]
    have hw2s0 : w2 s0=rem:=by simp [w2,w1,v3,hs02,Ne.symm hLs0,hs01,hs03,hv2s0]
    have hw3s0 : w3 s0=rem - r:=by simp [w3,hw2s0,hw2s2]
    have hw3R : w3 outR=0:=by simp [w3,w2,w1,v3,hRs0,hRs1,hRs2,hRs3,Ne.symm hLR,hv2R]
    funext x
    by_cases hx1 : x=outR
    ·subst hx1;simp [w4,hw3R,hw3s0]
    ·by_cases hx2 : x=outL
     ·subst hx2;simp [w4,w3,w2,hx1,hLs0,hLs2,hw1L]
     ·by_cases hx3 : x=s0
      ·subst hx3;simp [w4,hx1,hx2,hs0]
      ·by_cases hx4 : x=s2
       ·subst hx4;simp [w4,w3,hx1,hx2,hx3,hs2]
       ·by_cases hx5 : x=s1
        ·subst hx5;simp [w4,w3,w2,w1,hx1,hx2,hx3,hx4,hs1]
        ·by_cases hx6 : x=s3
         ·subst hx6;simp [w4,w3,w2,w1,v3,hx1,hx2,hx3,hx4,hx5,hv2s0,hv2s1,hlt,hs3]
         ·simp [w4,w3,w2,w1,v3,v2,v1,hx1,hx2,hx3,hx4,hx5,hx6]
   rw [← heq]
   exact rmRuns_seq_fwd hm1 (rmRuns_seq_fwd hc (rmRuns_seq_fwd hsub hm2))
 exact rmRuns_seq_fwd hcopy (rmRuns_seq_fwd hlp (rmRuns_seq_fwd hcmp2 hfin_run))
def compileCode : Nat.Partrec.Code → ℕ → ℕ → ℕ → RMProg
 | .zero,_,_,_=>rmNop
 | .succ,inReg,outReg,scratch =>
   rmSeq (rmCopy inReg outReg scratch) (rmInc outReg)
 | .left,inReg,outReg,scratch =>
   rmSeq
    (rmUnpair inReg outReg scratch
     (scratch + 1) (scratch + 2) (scratch + 3) (scratch + 4) (scratch + 5) (scratch + 6))
    (rmClear scratch)
 | .right,inReg,outReg,scratch =>
   rmSeq
    (rmUnpair inReg scratch outReg
     (scratch + 1) (scratch + 2) (scratch + 3) (scratch + 4) (scratch + 5) (scratch + 6))
    (rmClear scratch)
 | .pair f g,inReg,outReg,scratch =>
   let s0:=scratch
   let s1:=scratch + 1
   let sub:=scratch + 2
   rmSeq (compileCode f inReg s0 sub)
    (rmSeq (compileCode g inReg s1 sub)
     (rmSeq (rmPair s0 s1 outReg sub (sub + 1) (sub + 2) (sub + 3))
      (rmSeq (rmClear s0) (rmClear s1))))
 | .comp f g,inReg,outReg,scratch =>
   let s0:=scratch
   let sub:=scratch + 1
   rmSeq (compileCode g inReg s0 sub)
    (rmSeq (compileCode f s0 outReg sub) (rmClear s0))
 | .prec f g,inReg,outReg,scratch =>
   let a:=scratch
   let cnt:=scratch + 1
   let acc:=scratch + 2
   let y:=scratch + 3
   let p1:=scratch + 4
   let p2:=scratch + 5
   let nxt:=scratch + 6
   let sub:=scratch + 7
   let stepBody : RMProg :=
    rmSeq (rmPair y acc p1 sub (sub + 1) (sub + 2) (sub + 3))
     (rmSeq (rmPair a p1 p2 sub (sub + 1) (sub + 2) (sub + 3))
      (rmSeq (compileCode g p2 nxt sub)
       (rmSeq (rmClear acc)
        (rmSeq (rmMove nxt acc)
         (rmSeq (rmClear p1) (rmSeq (rmClear p2) (rmInc y)))))))
   rmSeq
    (rmUnpair inReg a cnt
     (scratch + 2) (scratch + 3) (scratch + 4) (scratch + 5) (scratch + 6) (scratch + 7))
    (rmSeq (compileCode f a acc sub)
     (rmSeq (rmWhileDec cnt stepBody)
      (rmSeq (rmMove acc outReg) (rmSeq (rmClear a) (rmClear y)))))
 | .rfind' f,inReg,outReg,scratch =>
   let a:=scratch
   let cur:=scratch + 1
   let arg:=scratch + 2
   let res:=scratch + 3
   let sub:=scratch + 4
   let loopBody : RMProg :=
    rmSeq (rmPair a cur arg sub (sub + 1) (sub + 2) (sub + 3))
     (rmSeq (compileCode f arg res sub)
      (rmSeq (rmClear arg) (rmIfPos res (rmInc cur) rmNop)))
   rmSeq
    (rmUnpair inReg a cur
     (scratch + 2) (scratch + 3) (scratch + 4) (scratch + 5) (scratch + 6) (scratch + 7))
    (rmSeq (rmLoopUntilZero res loopBody)
     (rmSeq (rmMove cur outReg) (rmClear a)))
lemma compileCode_wf (c : Nat.Partrec.Code) :
  ∀ inReg outReg scratch,(compileCode c inReg outReg scratch).wf:=by
 induction c with
 | zero=>intro _ _ _;exact rmNop_wf
 | succ=>intro _ _ _;exact rmSeq_wf (rmCopy_wf _ _ _) (rmInc_wf _)
 | left=>intro _ _ _;exact rmSeq_wf (rmUnpair_wf _ _ _ _ _ _ _ _ _) (rmClear_wf _)
 | right=>intro _ _ _;exact rmSeq_wf (rmUnpair_wf _ _ _ _ _ _ _ _ _) (rmClear_wf _)
 | pair f g ihf ihg =>
  intro i o s
  exact rmSeq_wf (ihf _ _ _)
   (rmSeq_wf (ihg _ _ _)
    (rmSeq_wf (rmPair_wf _ _ _ _ _ _ _) (rmSeq_wf (rmClear_wf _) (rmClear_wf _))))
 | comp f g ihf ihg =>
  intro i o s
  exact rmSeq_wf (ihg _ _ _) (rmSeq_wf (ihf _ _ _) (rmClear_wf _))
 | prec f g ihf ihg =>
  intro i o s
  refine rmSeq_wf (rmUnpair_wf _ _ _ _ _ _ _ _ _)
   (rmSeq_wf (ihf _ _ _)
    (rmSeq_wf (rmWhileDec_wf _ ?_)
     (rmSeq_wf (rmMove_wf _ _) (rmSeq_wf (rmClear_wf _) (rmClear_wf _)))))
  exact rmSeq_wf (rmPair_wf _ _ _ _ _ _ _)
   (rmSeq_wf (rmPair_wf _ _ _ _ _ _ _)
    (rmSeq_wf (ihg _ _ _)
     (rmSeq_wf (rmClear_wf _)
      (rmSeq_wf (rmMove_wf _ _)
       (rmSeq_wf (rmClear_wf _) (rmSeq_wf (rmClear_wf _) (rmInc_wf _)))))))
 | rfind' f ihf =>
  intro i o s
  refine rmSeq_wf (rmUnpair_wf _ _ _ _ _ _ _ _ _)
   (rmSeq_wf (rmLoopUntilZero_wf _ ?_) (rmSeq_wf (rmMove_wf _ _) (rmClear_wf _)))
  exact rmSeq_wf (rmPair_wf _ _ _ _ _ _ _)
   (rmSeq_wf (ihf _ _ _)
    (rmSeq_wf (rmClear_wf _) (rmIfPos_wf _ (rmInc_wf _) rmNop_wf)))
lemma rmRuns_of_det {P : RMProg} {s s' t : Regs} (h : RMRuns P s t) :
  RMRuns P s s' ↔ s'=t :=
 ⟨fun h'=>rmRuns_det h' h,fun heq=>heq ▸ h⟩
lemma mem_pfun_pure_iff {α β : Type*} {b : β} {x : α} {y : β} :
  y ∈ (pure b : α →. β) x ↔ y=b :=
 Part.mem_some_iff
lemma mem_pfun_lift_iff {α β : Type*} {f : α → β} {x : α} {y : β} :
  y ∈ ((f : α →. β) x) ↔ y=f x :=
 Part.mem_some_iff
lemma mem_part_pair_iff {p q : Part ℕ} {y : ℕ} :
  y ∈ (Nat.pair <$> p <*> q) ↔ ∃ a ∈ p,∃ b ∈ q,Nat.pair a b=y:=by
 change y ∈ p.bind (fun a=>q.map (Nat.pair a)) ↔ _
 simp only [Part.mem_bind_iff,Part.mem_map_iff]
lemma mem_part_bind_iff {p : Part ℕ} {f : ℕ →. ℕ} {y : ℕ} :
  y ∈ (p >>= f) ↔ ∃ a ∈ p,y ∈ f a :=
 Part.mem_bind_iff
lemma compileCode_spec (c : Nat.Partrec.Code) :
  ∀ (inReg outReg scratch : ℕ),
   inReg ≠ outReg → inReg < scratch → outReg < scratch →
   ∀ (s s' : Regs),s outReg=0 → (∀ r,scratch ≤ r → s r=0) →
    (RMRuns (compileCode c inReg outReg scratch) s s' ↔
     ∃ y : ℕ,y ∈ c.eval (s inReg) ∧ s'=Function.update s outReg y):=by
 induction c with
 | zero =>
  intro i o sc hio _ _ s s' ho _
  simp only [compileCode,Nat.Partrec.Code.eval,mem_pfun_pure_iff]
  rw [rmRuns_of_det (rmRuns_nop s)]
  constructor
  ·intro hs;refine ⟨0,rfl,?_⟩
   rw [hs];funext x;simp only [Function.update_apply]
   split_ifs with hx
   ·rw [hx,ho]
   ·rfl
  ·rintro ⟨y,rfl,rfl⟩
   funext x;simp only [Function.update_apply]
   split_ifs with hx
   ·rw [hx,ho]
   ·rfl
 | succ =>
  intro i o sc hio his hos s s' ho hsc
  simp only [compileCode,Nat.Partrec.Code.eval,mem_pfun_lift_iff]
  have h1:=rmRuns_copy hio (Nat.ne_of_lt his) (Nat.ne_of_lt hos) s (hsc sc le_rfl)
  have h2:=rmRuns_inc o (Function.update s o (s o + s i))
  have htot : RMRuns (rmSeq (rmCopy i o sc) (rmInc o)) s (Function.update s o (s i + 1)):=by
   have heq : Function.update (Function.update s o (s o + s i)) o
     (Function.update s o (s o + s i) o + 1)=Function.update s o (s i + 1):=by
    simp [ho]
   rw [← heq]
   exact rmRuns_seq_fwd h1 h2
  rw [rmRuns_of_det htot]
  constructor
  ·intro hs;exact ⟨s i + 1,rfl,hs⟩
  ·rintro ⟨y,rfl,rfl⟩;rfl
 | left =>
  intro i o sc hio his hos s s' ho hsc
  simp only [compileCode,Nat.Partrec.Code.eval,mem_pfun_lift_iff]
  have hnd : [i,o,sc,sc + 1,sc + 2,sc + 3,sc + 4,sc + 5,sc + 6].Nodup:=by
   simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true]
   repeat (first | apply And.intro | trivial | omega)
  have hu:=rmRuns_unpair hnd s ho (hsc sc le_rfl) (hsc _ (by omega)) (hsc _ (by omega))
   (hsc _ (by omega)) (hsc _ (by omega)) (hsc _ (by omega)) (hsc _ (by omega))
  have hc:=rmRuns_clear sc (Function.update (Function.update s o (Nat.unpair (s i)).1) sc (Nat.unpair (s i)).2)
  have hfin : Function.update (Function.update (Function.update s o (Nat.unpair (s i)).1) sc (Nat.unpair (s i)).2) sc 0 =
    Function.update s o (Nat.unpair (s i)).1:=by
   funext x
   simp only [Function.update_apply]
   split_ifs with h1 h2
   ·omega
   ·rw [h1];exact (hsc sc le_rfl).symm
   ·rfl
   ·rfl
  have htot:=rmRuns_seq_fwd hu (hfin ▸ hc)
  rw [rmRuns_of_det htot]
  constructor
  ·intro hs;exact ⟨(Nat.unpair (s i)).1,rfl,hs⟩
  ·rintro ⟨y,rfl,rfl⟩;rfl
 | right =>
  intro i o sc hio his hos s s' ho hsc
  simp only [compileCode,Nat.Partrec.Code.eval,mem_pfun_lift_iff]
  have hnd : [i,sc,o,sc + 1,sc + 2,sc + 3,sc + 4,sc + 5,sc + 6].Nodup:=by
   simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true]
   repeat (first | apply And.intro | trivial | omega)
  have hu:=rmRuns_unpair hnd s (hsc sc le_rfl) ho (hsc _ (by omega)) (hsc _ (by omega))
   (hsc _ (by omega)) (hsc _ (by omega)) (hsc _ (by omega)) (hsc _ (by omega))
  have hc:=rmRuns_clear sc (Function.update (Function.update s sc (Nat.unpair (s i)).1) o (Nat.unpair (s i)).2)
  have hfin : Function.update (Function.update (Function.update s sc (Nat.unpair (s i)).1) o (Nat.unpair (s i)).2) sc 0 =
    Function.update s o (Nat.unpair (s i)).2:=by
   funext x
   simp only [Function.update_apply]
   split_ifs with h1 h2
   ·omega
   ·rw [h1];exact (hsc sc le_rfl).symm
   ·rfl
   ·rfl
  have htot:=rmRuns_seq_fwd hu (hfin ▸ hc)
  rw [rmRuns_of_det htot]
  constructor
  ·intro hs;exact ⟨(Nat.unpair (s i)).2,rfl,hs⟩
  ·rintro ⟨y,rfl,rfl⟩;rfl
 | pair f g ihf ihg =>
  intro i o sc hio his hos s s' ho hsc
  unfold compileCode
  dsimp only
  rw [rmRuns_seq_iff (compileCode_wf f _ _ _)
   (rmSeq_wf (compileCode_wf g _ _ _)
    (rmSeq_wf (rmPair_wf _ _ _ _ _ _ _) (rmSeq_wf (rmClear_wf _) (rmClear_wf _))))]
  have hf_iff : ∀ u,RMRuns (compileCode f i sc (sc + 2)) s u ↔
    ∃ a,a ∈ f.eval (s i) ∧ u=Function.update s sc a :=
   fun u=>ihf i sc (sc + 2) (Nat.ne_of_lt his) (by omega) (by omega) s u
    (hsc sc le_rfl) (fun r hr=>hsc r (by omega))
  have hpair_tail : ∀ a b : ℕ,
    let s2:=Function.update (Function.update s sc a) (sc + 1) b
    RMRuns (rmSeq (rmPair sc (sc + 1) o (sc + 2) (sc + 3) (sc + 4) (sc + 5))
      (rmSeq (rmClear sc) (rmClear (sc + 1))))
     s2 (Function.update s o (Nat.pair a b)):=by
   intro a b s2
   have hnd : [sc,sc + 1,o,sc + 2,sc + 3,sc + 4,sc + 5].Nodup:=by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
     List.nodup_nil,and_true]
    repeat (first | apply And.intro | trivial | omega)
   have hs2o : s2 o=0:=by simp [s2,Nat.ne_of_lt hos,show o ≠ sc + 1 by omega,ho]
   have hs2r : ∀ r,sc + 2 ≤ r → s2 r=0:=fun r hr=>by
    simp [s2,show r ≠ sc + 1 by omega,show r ≠ sc by omega,hsc r (by omega)]
   have hp:=rmRuns_pair hnd s2 hs2o (hs2r _ (by omega)) (hs2r _ (by omega))
    (hs2r _ (by omega)) (hs2r _ (by omega))
   have hs2a : s2 sc=a:=by simp [s2]
   have hs2b : s2 (sc + 1)=b:=by simp [s2]
   rw [hs2a,hs2b] at hp
   let s3:=Function.update s2 o (Nat.pair a b)
   have hc1:=rmRuns_clear sc s3
   have hc2:=rmRuns_clear (sc + 1) (Function.update s3 sc 0)
   have hfin : Function.update (Function.update s3 sc 0) (sc + 1) 0 =
     Function.update s o (Nat.pair a b):=by
    funext x
    simp only [s3,s2,Function.update_apply]
    by_cases h1 : x=sc + 1
    ·simp [h1,show sc + 1 ≠ o by omega,hsc (sc + 1) (by omega)]
    ·by_cases h2 : x=sc
     ·simp [h2,show sc ≠ o by omega,hsc sc le_rfl]
     ·simp [h1,h2]
   exact rmRuns_seq_fwd hp (rmRuns_seq_fwd hc1 (hfin ▸ hc2))
  constructor
  ·rintro ⟨s1,h1,hrest⟩
   obtain ⟨a,ha,rfl⟩:=(hf_iff s1).mp h1
   rw [rmRuns_seq_iff (compileCode_wf g _ _ _)
    (rmSeq_wf (rmPair_wf _ _ _ _ _ _ _) (rmSeq_wf (rmClear_wf _) (rmClear_wf _)))] at hrest
   rcases hrest with ⟨s2,h2,h3⟩
   have hg_iff:=ihg i (sc + 1) (sc + 2) (by omega) (by omega) (by omega)
    (Function.update s sc a) s2
    (by simp [hsc (sc + 1) (by omega)])
    (fun r hr=>by simp [show r ≠ sc by omega,hsc r (by omega)])
   obtain ⟨b,hb,rfl⟩:=hg_iff.mp h2
   have hsi : Function.update s sc a i=s i:=by simp [Nat.ne_of_lt his]
   rw [hsi] at hb
   have hs'eq : s'=Function.update s o (Nat.pair a b) :=
    rmRuns_det h3 (hpair_tail a b)
   refine ⟨Nat.pair a b,?_,hs'eq⟩
   simp only [Nat.Partrec.Code.eval,mem_part_pair_iff]
   exact ⟨a,ha,b,hb,rfl⟩
  ·rintro ⟨y,hy,rfl⟩
   simp only [Nat.Partrec.Code.eval,mem_part_pair_iff] at hy
   rcases hy with ⟨a,ha,b,hb,rfl⟩
   refine ⟨Function.update s sc a,(hf_iff _).mpr ⟨a,ha,rfl⟩,?_⟩
   rw [rmRuns_seq_iff (compileCode_wf g _ _ _)
    (rmSeq_wf (rmPair_wf _ _ _ _ _ _ _) (rmSeq_wf (rmClear_wf _) (rmClear_wf _)))]
   have hg_iff:=ihg i (sc + 1) (sc + 2) (by omega) (by omega) (by omega)
    (Function.update s sc a) (Function.update (Function.update s sc a) (sc + 1) b)
    (by simp [hsc (sc + 1) (by omega)])
    (fun r hr=>by simp [show r ≠ sc by omega,hsc r (by omega)])
   have hsi : Function.update s sc a i=s i:=by simp [Nat.ne_of_lt his]
   refine ⟨_,hg_iff.mpr ⟨b,hsi ▸ hb,rfl⟩,hpair_tail a b⟩
 | comp f g ihf ihg =>
  intro i o sc hio his hos s s' ho hsc
  unfold compileCode
  dsimp only
  rw [rmRuns_seq_iff (compileCode_wf g _ _ _)
   (rmSeq_wf (compileCode_wf f _ _ _) (rmClear_wf _))]
  have hg_iff : ∀ u,RMRuns (compileCode g i sc (sc + 1)) s u ↔
    ∃ a,a ∈ g.eval (s i) ∧ u=Function.update s sc a :=
   fun u=>ihg i sc (sc + 1) (Nat.ne_of_lt his) (by omega) (by omega) s u
    (hsc sc le_rfl) (fun r hr=>hsc r (by omega))
  constructor
  ·rintro ⟨s1,h1,hrest⟩
   obtain ⟨a,ha,rfl⟩:=(hg_iff s1).mp h1
   rw [rmRuns_seq_iff (compileCode_wf f _ _ _) (rmClear_wf _)] at hrest
   rcases hrest with ⟨s2,h2,h3⟩
   have hf_iff:=ihf sc o (sc + 1) (Nat.ne_of_gt hos) (by omega) (by omega)
    (Function.update s sc a) s2
    (by simp [Nat.ne_of_lt hos,ho])
    (fun r hr=>by simp [show r ≠ sc by omega,hsc r (by omega)])
   obtain ⟨y,hy,rfl⟩:=hf_iff.mp h2
   simp only [Function.update_self] at hy
   have hs'eq : s'=Function.update (Function.update (Function.update s sc a) o y) sc 0 :=
    rmRuns_det h3 (rmRuns_clear sc _)
   have hfin : Function.update (Function.update (Function.update s sc a) o y) sc 0 =
     Function.update s o y:=by
    funext x
    simp only [Function.update_apply]
    split_ifs with h1 h2
    ·omega
    ·rw [h1];exact (hsc sc le_rfl).symm
    ·rfl
    ·rfl
   refine ⟨y,?_,hs'eq.trans hfin⟩
   simp only [Nat.Partrec.Code.eval,mem_part_bind_iff]
   exact ⟨a,ha,hy⟩
  ·rintro ⟨y,hy,rfl⟩
   simp only [Nat.Partrec.Code.eval,mem_part_bind_iff] at hy
   rcases hy with ⟨a,ha,hfa⟩
   refine ⟨Function.update s sc a,(hg_iff _).mpr ⟨a,ha,rfl⟩,?_⟩
   rw [rmRuns_seq_iff (compileCode_wf f _ _ _) (rmClear_wf _)]
   have hf_iff:=ihf sc o (sc + 1) (Nat.ne_of_gt hos) (by omega) (by omega)
    (Function.update s sc a) (Function.update (Function.update s sc a) o y)
    (by simp [Nat.ne_of_lt hos,ho])
    (fun r hr=>by simp [show r ≠ sc by omega,hsc r (by omega)])
   refine ⟨_,hf_iff.mpr ⟨y,by simpa using hfa,rfl⟩,?_⟩
   have hfin : Function.update (Function.update (Function.update s sc a) o y) sc 0 =
     Function.update s o y:=by
    funext x
    simp only [Function.update_apply]
    split_ifs with h1 h2
    ·omega
    ·rw [h1];exact (hsc sc le_rfl).symm
    ·rfl
    ·rfl
   exact hfin ▸ rmRuns_clear sc _
 | prec f g ihf ihg =>
  intro i o sc hio his hos s s' ho hsc
  unfold compileCode
  dsimp only
  set a:=sc
  set cnt:=sc + 1
  set acc:=sc + 2
  set y:=sc + 3
  set p1:=sc + 4
  set p2:=sc + 5
  set nxt:=sc + 6
  set sub:=sc + 7
  let stepBody : RMProg :=
   rmSeq (rmPair y acc p1 sub (sub + 1) (sub + 2) (sub + 3))
    (rmSeq (rmPair a p1 p2 sub (sub + 1) (sub + 2) (sub + 3))
     (rmSeq (compileCode g p2 nxt sub)
      (rmSeq (rmClear acc)
       (rmSeq (rmMove nxt acc)
        (rmSeq (rmClear p1) (rmSeq (rmClear p2) (rmInc y)))))))
  have hsb_wf : stepBody.wf :=
   rmSeq_wf (rmPair_wf _ _ _ _ _ _ _)
    (rmSeq_wf (rmPair_wf _ _ _ _ _ _ _)
     (rmSeq_wf (compileCode_wf g _ _ _)
      (rmSeq_wf (rmClear_wf _)
       (rmSeq_wf (rmMove_wf _ _)
        (rmSeq_wf (rmClear_wf _) (rmSeq_wf (rmClear_wf _) (rmInc_wf _)))))))
  have hstep_iff : ∀ (u u' : Regs),
    u p1=0 → u p2=0 → u nxt=0 → (∀ r,sub ≤ r → u r=0) →
    (RMRuns stepBody u u' ↔
     ∃ val : ℕ,val ∈ g.eval (Nat.pair (u a) (Nat.pair (u y) (u acc))) ∧
      u'=Function.update (Function.update u acc val) y (u y + 1)):=by
   intro u u' hp1 hp2 hnxt hsub
   have hnd1 : [y,acc,p1,sub,sub + 1,sub + 2,sub + 3].Nodup:=by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
     List.nodup_nil,and_true]
    repeat (first | apply And.intro | trivial | omega)
   have hnd2 : [a,p1,p2,sub,sub + 1,sub + 2,sub + 3].Nodup:=by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
     List.nodup_nil,and_true]
    repeat (first | apply And.intro | trivial | omega)
   have hr1:=rmRuns_pair hnd1 u hp1 (hsub _ (by omega)) (hsub _ (by omega))
    (hsub _ (by omega)) (hsub _ (by omega))
   set u1:=Function.update u p1 (Nat.pair (u y) (u acc))
   have hu1p2 : u1 p2=0:=by simp [u1,show p2 ≠ p1 by omega,hp2]
   have hu1sub : ∀ r,sub ≤ r → u1 r=0:=fun r hr=>by
    simp [u1,show r ≠ p1 by omega,hsub r hr]
   have hr2:=rmRuns_pair hnd2 u1 hu1p2 (hu1sub _ (by omega)) (hu1sub _ (by omega))
    (hu1sub _ (by omega)) (hu1sub _ (by omega))
   set u2:=Function.update u1 p2 (Nat.pair (u1 a) (u1 p1))
   have hu2_arg : u2 p2=Nat.pair (u a) (Nat.pair (u y) (u acc)):=by
    simp [u2,u1,show a ≠ p1 by omega]
   have htail : ∀ val : ℕ,
     let u3:=Function.update u2 nxt val
     RMRuns (rmSeq (rmClear acc) (rmSeq (rmMove nxt acc)
      (rmSeq (rmClear p1) (rmSeq (rmClear p2) (rmInc y)))))
      u3 (Function.update (Function.update u acc val) y (u y + 1)):=by
    intro val u3
    have hc1:=rmRuns_clear acc u3
    let u4:=Function.update u3 acc 0
    have hm:=rmRuns_move (show nxt ≠ acc by omega) u4
    let u5:=Function.update (Function.update u4 nxt 0) acc (u4 acc + u4 nxt)
    have hc2:=rmRuns_clear p1 u5
    let u6:=Function.update u5 p1 0
    have hc3:=rmRuns_clear p2 u6
    let u7:=Function.update u6 p2 0
    have hi:=rmRuns_inc y u7
    have hfin : Function.update u7 y (u7 y + 1) =
      Function.update (Function.update u acc val) y (u y + 1):=by
     have hu4nxt : u4 nxt=val:=by simp [u4,u3,show nxt ≠ acc by omega]
     have hu7y : u7 y=u y:=by
      simp [u7,u6,u5,u4,u3,u2,u1,show y ≠ p2 by omega,show y ≠ p1 by omega,
       show y ≠ acc by omega,show y ≠ nxt by omega]
     funext x
     by_cases hx1 : x=y
     ·rw [hx1];simp [hu7y]
     ·by_cases hx2 : x=acc
      ·rw [hx2];simp [u7,u6,u5,show acc ≠ y by omega,show acc ≠ p2 by omega,
        show acc ≠ p1 by omega,u4,hu4nxt]
      ·by_cases hx3 : x=p2
       ·rw [hx3];simp [u7,show p2 ≠ y by omega,show p2 ≠ acc by omega,hp2]
       ·by_cases hx4 : x=p1
        ·rw [hx4];simp [u7,u6,show p1 ≠ y by omega,show p1 ≠ acc by omega,
          show p1 ≠ p2 by omega,hp1]
        ·by_cases hx5 : x=nxt
         ·rw [hx5];simp [u7,u6,u5,show nxt ≠ y by omega,show nxt ≠ acc by omega,
           show nxt ≠ p2 by omega,show nxt ≠ p1 by omega,hnxt]
         ·simp [u7,u6,u5,u4,u3,u2,u1,hx1,hx2,hx3,hx4,hx5]
    exact rmRuns_seq_fwd hc1 (rmRuns_seq_fwd hm (rmRuns_seq_fwd hc2 (rmRuns_seq_fwd hc3 (hfin ▸ hi))))
   rw [rmRuns_seq_iff (rmPair_wf _ _ _ _ _ _ _)
    (rmSeq_wf (rmPair_wf _ _ _ _ _ _ _)
     (rmSeq_wf (compileCode_wf g _ _ _)
      (rmSeq_wf (rmClear_wf _)
       (rmSeq_wf (rmMove_wf _ _)
        (rmSeq_wf (rmClear_wf _) (rmSeq_wf (rmClear_wf _) (rmInc_wf _)))))))]
   simp only [rmRuns_of_det hr1,exists_eq_left]
   rw [rmRuns_seq_iff (rmPair_wf _ _ _ _ _ _ _)
    (rmSeq_wf (compileCode_wf g _ _ _)
     (rmSeq_wf (rmClear_wf _)
      (rmSeq_wf (rmMove_wf _ _)
       (rmSeq_wf (rmClear_wf _) (rmSeq_wf (rmClear_wf _) (rmInc_wf _))))))]
   simp only [rmRuns_of_det hr2,exists_eq_left]
   rw [rmRuns_seq_iff (compileCode_wf g _ _ _)
    (rmSeq_wf (rmClear_wf _)
     (rmSeq_wf (rmMove_wf _ _)
      (rmSeq_wf (rmClear_wf _) (rmSeq_wf (rmClear_wf _) (rmInc_wf _)))))]
   have hg_iff : ∀ v,RMRuns (compileCode g p2 nxt sub) u2 v ↔
     ∃ val,val ∈ g.eval (u2 p2) ∧ v=Function.update u2 nxt val :=
    fun v=>ihg p2 nxt sub (by omega) (by omega) (by omega) u2 v
     (by simp [u2,u1,show nxt ≠ p2 by omega,show nxt ≠ p1 by omega,hnxt])
     (fun r hr=>by simp [u2,u1,show r ≠ p2 by omega,show r ≠ p1 by omega,hsub r hr])
   constructor
   ·rintro ⟨u3,h3,h4⟩
    obtain ⟨val,hval,rfl⟩:=(hg_iff u3).mp h3
    rw [hu2_arg] at hval
    exact ⟨val,hval,rmRuns_det h4 (htail val)⟩
   ·rintro ⟨val,hval,rfl⟩
    exact ⟨Function.update u2 nxt val,(hg_iff _).mpr ⟨val,hu2_arg ▸ hval,rfl⟩,htail val⟩
  have hloop_iff : ∀ (m : ℕ) (baseY : ℕ) (u u' : Regs),
    u cnt=m → u y=baseY →
    u p1=0 → u p2=0 → u nxt=0 → (∀ r,sub ≤ r → u r=0) →
    (RMRuns (rmWhileDec cnt stepBody) u u' ↔
     ∃ res : ℕ,
      res ∈ Nat.rec (motive:=fun _=>Part ℕ) (Part.some (u acc))
       (fun j IH=>IH.bind fun prev=>g.eval (Nat.pair (u a) (Nat.pair (baseY + j) prev))) m ∧
      u'=Function.update (Function.update (Function.update u cnt 0) acc res) y (baseY + m)):=by
   intro m
   induction m with
   | zero =>
    intro baseY u u' hcnt hy hp1 hp2 hnxt hsub
    rw [rmRuns_whileDec_zero_iff _ _ _ _ hcnt]
    simp only [Nat.add_zero]
    have hrec0 : ∀ res : ℕ,
      res ∈ Nat.rec (motive:=fun _=>Part ℕ) (Part.some (u acc))
       (fun j IH=>IH.bind fun prev=>g.eval (Nat.pair (u a) (Nat.pair (baseY + j) prev))) 0 ↔
      res=u acc:=fun _=>Part.mem_some_iff
    simp only [hrec0]
    constructor
    ·intro heq;refine ⟨u acc,rfl,?_⟩
     rw [heq];funext x
     by_cases hx1 : x=y
     ·subst hx1;simp [hy]
     ·by_cases hx2 : x=acc
      ·subst hx2;simp [hx1]
      ·by_cases hx3 : x=cnt
       ·subst hx3;simp [hx1,hx2,hcnt]
       ·simp [hx1,hx2,hx3]
    ·rintro ⟨res,rfl,rfl⟩
     funext x
     by_cases hx1 : x=y
     ·subst hx1;simp [hy]
     ·by_cases hx2 : x=acc
      ·subst hx2;simp [hx1]
      ·by_cases hx3 : x=cnt
       ·subst hx3;simp [hx1,hx2,hcnt]
       ·simp [hx1,hx2,hx3]
   | succ m ih =>
    intro baseY u u' hcnt hy hp1 hp2 hnxt hsub
    rw [rmRuns_whileDec_succ_iff _ hsb_wf _ _ hcnt]
    let u0:=Function.update u cnt m
    have hstep0:=hstep_iff u0
    have hu0_cond : u0 p1=0 ∧ u0 p2=0 ∧ u0 nxt=0 ∧ (∀ r,sub ≤ r → u0 r=0) :=
     ⟨by simp [u0,show p1 ≠ cnt by omega,hp1],
      by simp [u0,show p2 ≠ cnt by omega,hp2],
      by simp [u0,show nxt ≠ cnt by omega,hnxt],
      fun r hr=>by simp [u0,show r ≠ cnt by omega,hsub r hr]⟩
    have hrec_shift : ∀ (k : ℕ) (bY : ℕ) (initVal : ℕ) (aVal : ℕ),
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some initVal)
       (fun j IH=>IH.bind fun prev=>g.eval (Nat.pair aVal (Nat.pair (bY + j) prev))) (k + 1) =
      (g.eval (Nat.pair aVal (Nat.pair bY initVal))).bind fun v1 =>
       Nat.rec (motive:=fun _=>Part ℕ) (Part.some v1)
        (fun j IH=>IH.bind fun prev=>g.eval (Nat.pair aVal (Nat.pair (bY + 1 + j) prev))) k:=by
     intro k
     induction k with
     | zero =>
      intro bY initVal aVal
      dsimp only
      ext z;simp
     | succ k ihk =>
      intro bY initVal aVal
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some initVal)
       (fun j IH=>IH.bind fun prev=>g.eval (Nat.pair aVal (Nat.pair (bY + j) prev))) (k + 1)).bind
       (fun prev=>g.eval (Nat.pair aVal (Nat.pair (bY + (k + 1)) prev)))=_
      rw [ihk bY initVal aVal,Part.bind_assoc]
      congr 1
      funext v1
      have hadd : bY + (k + 1)=bY + 1 + k:=by omega
      rw [hadd]
    rw [hrec_shift m baseY (u acc) (u a)]
    simp only [Part.mem_bind_iff]
    constructor
    ·rintro ⟨u1,h1,h2⟩
     obtain ⟨v1,hv1,rfl⟩:=(hstep0 u1 hu0_cond.1 hu0_cond.2.1 hu0_cond.2.2.1 hu0_cond.2.2.2).mp h1
     have hu0a : u0 a=u a:=by simp [u0,show a ≠ cnt by omega]
     have hu0y : u0 y=baseY:=by simp [u0,show y ≠ cnt by omega,hy]
     have hu0acc : u0 acc=u acc:=by simp [u0,show acc ≠ cnt by omega]
     rw [hu0a,hu0y,hu0acc] at hv1
     let u1':=Function.update (Function.update u0 acc v1) y (u0 y + 1)
     have hih:=(ih (baseY + 1) u1' u'
      (by simp [u1',u0,show cnt ≠ y by omega,show cnt ≠ acc by omega])
      (by simp [u1',hu0y])
      (by simp [u1',show p1 ≠ y by omega,show p1 ≠ acc by omega,hu0_cond.1])
      (by simp [u1',show p2 ≠ y by omega,show p2 ≠ acc by omega,hu0_cond.2.1])
      (by simp [u1',show nxt ≠ y by omega,show nxt ≠ acc by omega,hu0_cond.2.2.1])
      (fun r hr=>by simp [u1',show r ≠ y by omega,show r ≠ acc by omega,hu0_cond.2.2.2 r hr])).mp h2
     rcases hih with ⟨res,hres,rfl⟩
     have hu1'acc : u1' acc=v1:=by simp [u1',show acc ≠ y by omega]
     have hu1'a : u1' a=u a:=by simp [u1',show a ≠ y by omega,show a ≠ acc by omega,hu0a]
     rw [hu1'acc,hu1'a] at hres
     refine ⟨res,⟨v1,hv1,hres⟩,?_⟩
     funext x
     by_cases hx1 : x=y
     ·subst hx1;simp;omega
     ·by_cases hx2 : x=acc
      ·subst hx2;simp [hx1]
      ·by_cases hx3 : x=cnt
       ·subst hx3;simp [hx1,hx2]
       ·simp [u1',u0,hx1,hx2,hx3]
    ·rintro ⟨res,⟨v1,hv1,hres⟩,rfl⟩
     have hu0a : u0 a=u a:=by simp [u0,show a ≠ cnt by omega]
     have hu0y : u0 y=baseY:=by simp [u0,show y ≠ cnt by omega,hy]
     have hu0acc : u0 acc=u acc:=by simp [u0,show acc ≠ cnt by omega]
     let u1':=Function.update (Function.update u0 acc v1) y (u0 y + 1)
     refine ⟨u1',(hstep0 u1' hu0_cond.1 hu0_cond.2.1 hu0_cond.2.2.1 hu0_cond.2.2.2).mpr
      ⟨v1,by rwa [hu0a,hu0y,hu0acc],rfl⟩,?_⟩
     have hih:=(ih (baseY + 1) u1' (Function.update (Function.update (Function.update u cnt 0) acc res) y (baseY + (m + 1)))
      (by simp [u1',u0,show cnt ≠ y by omega,show cnt ≠ acc by omega])
      (by simp [u1',hu0y])
      (by simp [u1',show p1 ≠ y by omega,show p1 ≠ acc by omega,hu0_cond.1])
      (by simp [u1',show p2 ≠ y by omega,show p2 ≠ acc by omega,hu0_cond.2.1])
      (by simp [u1',show nxt ≠ y by omega,show nxt ≠ acc by omega,hu0_cond.2.2.1])
      (fun r hr=>by simp [u1',show r ≠ y by omega,show r ≠ acc by omega,hu0_cond.2.2.2 r hr])).mpr
     apply hih
     have hu1'acc : u1' acc=v1:=by simp [u1',show acc ≠ y by omega]
     have hu1'a : u1' a=u a:=by simp [u1',show a ≠ y by omega,show a ≠ acc by omega,hu0a]
     refine ⟨res,by rwa [hu1'acc,hu1'a],?_⟩
     funext x
     by_cases hx1 : x=y
     ·subst hx1;simp;omega
     ·by_cases hx2 : x=acc
      ·subst hx2;simp [hx1]
      ·by_cases hx3 : x=cnt
       ·subst hx3;simp [hx1,hx2]
       ·simp [u1',u0,hx1,hx2,hx3]
  have hnd_u : [i,a,cnt,acc,y,p1,p2,nxt,sub].Nodup:=by
   simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true]
   repeat (first | apply And.intro | trivial | omega)
  have hunp:=rmRuns_unpair hnd_u s (hsc a (by omega)) (hsc cnt (by omega))
   (hsc acc (by omega)) (hsc y (by omega)) (hsc p1 (by omega))
   (hsc p2 (by omega)) (hsc nxt (by omega)) (hsc sub (by omega))
  let s1:=Function.update (Function.update s a (Nat.unpair (s i)).1) cnt (Nat.unpair (s i)).2
  have hcleanup : ∀ (res : ℕ),
    let u:=Function.update (Function.update (Function.update (Function.update s1 acc 0) cnt 0) acc res) y (0 + (Nat.unpair (s i)).2)
    RMRuns (rmSeq (rmMove acc o) (rmSeq (rmClear a) (rmClear y))) u (Function.update s o res):=by
   intro res u
   have hm:=rmRuns_move (show acc ≠ o by omega) u
   let u1:=Function.update (Function.update u acc 0) o (u o + u acc)
   have hc1:=rmRuns_clear a u1
   have hc2:=rmRuns_clear y (Function.update u1 a 0)
   have hfin : Function.update (Function.update u1 a 0) y 0=Function.update s o res:=by
    have huo : u o=0:=by
     simp [u,s1,show o ≠ y by omega,show o ≠ acc by omega,show o ≠ cnt by omega,
      show o ≠ a by omega,ho]
    have huacc : u acc=res:=by simp [u,show acc ≠ y by omega]
    funext x
    by_cases hx1 : x=o
    ·rw [hx1];simp [u1,show o ≠ y by omega,show o ≠ a by omega,huo,huacc]
    ·by_cases hx2 : x=y
     ·rw [hx2];simp [show y ≠ o by omega,hsc y (by omega)]
     ·by_cases hx3 : x=a
      ·rw [hx3];simp [show a ≠ o by omega,show a ≠ y by omega,hsc a (by omega)]
      ·by_cases hx4 : x=acc
       ·rw [hx4];simp [u1,show acc ≠ o by omega,show acc ≠ y by omega,
         show acc ≠ a by omega,hsc acc (by omega)]
       ·by_cases hx5 : x=cnt
        ·rw [hx5];simp [u1,u,show cnt ≠ o by omega,show cnt ≠ y by omega,
          show cnt ≠ a by omega,show cnt ≠ acc by omega,hsc cnt (by omega)]
        ·simp [u1,u,s1,hx1,hx2,hx3,hx4,hx5]
   exact rmRuns_seq_fwd hm (rmRuns_seq_fwd hc1 (hfin ▸ hc2))
  rw [rmRuns_seq_iff (rmUnpair_wf _ _ _ _ _ _ _ _ _)
   (rmSeq_wf (compileCode_wf f _ _ _)
    (rmSeq_wf (rmWhileDec_wf _ hsb_wf)
     (rmSeq_wf (rmMove_wf _ _) (rmSeq_wf (rmClear_wf _) (rmClear_wf _)))))]
  simp only [rmRuns_of_det hunp,exists_eq_left]
  rw [rmRuns_seq_iff (compileCode_wf f _ _ _)
   (rmSeq_wf (rmWhileDec_wf _ hsb_wf)
    (rmSeq_wf (rmMove_wf _ _) (rmSeq_wf (rmClear_wf _) (rmClear_wf _))))]
  have hf_iff : ∀ u,RMRuns (compileCode f a acc sub) s1 u ↔
    ∃ b0,b0 ∈ f.eval (s1 a) ∧ u=Function.update s1 acc b0 :=
   fun u=>ihf a acc sub (by omega) (by omega) (by omega) s1 u
    (by simp [s1,show acc ≠ cnt by omega,show acc ≠ a by omega,hsc acc (by omega)])
    (fun r hr=>by simp [s1,show r ≠ cnt by omega,show r ≠ a by omega,hsc r (by omega)])
  have hs1a : s1 a=(Nat.unpair (s i)).1:=by simp [s1,show a ≠ cnt by omega]
  have hrec_bind : ∀ (m : ℕ),
    Nat.rec (motive:=fun _=>Part ℕ) (f.eval (Nat.unpair (s i)).1)
     (fun j IH=>IH.bind fun prev=>g.eval (Nat.pair (Nat.unpair (s i)).1 (Nat.pair j prev))) m =
    (f.eval (Nat.unpair (s i)).1).bind fun b0 =>
     Nat.rec (motive:=fun _=>Part ℕ) (Part.some b0)
      (fun j IH=>IH.bind fun prev=>g.eval (Nat.pair (Nat.unpair (s i)).1 (Nat.pair j prev))) m:=by
   intro m
   induction m with
   | zero=>ext z;simp
   | succ m ihm =>
    change (Nat.rec (motive:=fun _=>Part ℕ) _ _ m).bind _=_
    rw [ihm,Part.bind_assoc]
  change (∃ s₂,RMRuns (compileCode f a acc sub) s1 s₂ ∧ _) ↔
   ∃ res,res ∈ Nat.rec (motive:=fun _=>Part ℕ) (f.eval (Nat.unpair (s i)).1)
    (fun j IH=>IH.bind fun prev=>g.eval (Nat.pair (Nat.unpair (s i)).1 (Nat.pair j prev))) (Nat.unpair (s i)).2 ∧
    s'=Function.update s o res
  rw [hrec_bind]
  simp only [Part.mem_bind_iff]
  constructor
  ·rintro ⟨s2,h2,hrest⟩
   obtain ⟨b0,hb0,rfl⟩:=(hf_iff s2).mp h2
   rw [hs1a] at hb0
   rw [rmRuns_seq_iff (rmWhileDec_wf _ hsb_wf)
    (rmSeq_wf (rmMove_wf _ _) (rmSeq_wf (rmClear_wf _) (rmClear_wf _)))] at hrest
   rcases hrest with ⟨s3,h3,h4⟩
   have hl:=(hloop_iff (Nat.unpair (s i)).2 0 (Function.update s1 acc b0) s3
    (by simp [s1,show cnt ≠ acc by omega])
    (by simp [s1,show y ≠ acc by omega,show y ≠ cnt by omega,show y ≠ a by omega,hsc y (by omega)])
    (by simp [s1,show p1 ≠ acc by omega,show p1 ≠ cnt by omega,show p1 ≠ a by omega,hsc p1 (by omega)])
    (by simp [s1,show p2 ≠ acc by omega,show p2 ≠ cnt by omega,show p2 ≠ a by omega,hsc p2 (by omega)])
    (by simp [s1,show nxt ≠ acc by omega,show nxt ≠ cnt by omega,show nxt ≠ a by omega,hsc nxt (by omega)])
    (fun r hr=>by simp [s1,show r ≠ acc by omega,show r ≠ cnt by omega,show r ≠ a by omega,hsc r (by omega)])).mp h3
   rcases hl with ⟨res,hres,rfl⟩
   have hu_a : Function.update s1 acc b0 a=(Nat.unpair (s i)).1:=by
    simp [show a ≠ acc by omega,hs1a]
   simp only [Function.update_self,hu_a,Nat.zero_add] at hres
   have hsame : Function.update (Function.update (Function.update (Function.update s1 acc b0) cnt 0) acc res) y (0 + (Nat.unpair (s i)).2) =
     Function.update (Function.update (Function.update (Function.update s1 acc 0) cnt 0) acc res) y (0 + (Nat.unpair (s i)).2):=by
    funext x
    simp only [Function.update_apply]
    split_ifs <;> rfl
   rw [hsame] at h4
   exact ⟨res,⟨b0,hb0,hres⟩,rmRuns_det h4 (hcleanup res)⟩
  ·rintro ⟨res,⟨b0,hb0,hres⟩,rfl⟩
   refine ⟨Function.update s1 acc b0,(hf_iff _).mpr ⟨b0,hs1a ▸ hb0,rfl⟩,?_⟩
   rw [rmRuns_seq_iff (rmWhileDec_wf _ hsb_wf)
    (rmSeq_wf (rmMove_wf _ _) (rmSeq_wf (rmClear_wf _) (rmClear_wf _)))]
   let s3:=Function.update (Function.update (Function.update (Function.update s1 acc b0) cnt 0) acc res) y (0 + (Nat.unpair (s i)).2)
   have hl:=(hloop_iff (Nat.unpair (s i)).2 0 (Function.update s1 acc b0) s3
    (by simp [s1,show cnt ≠ acc by omega])
    (by simp [s1,show y ≠ acc by omega,show y ≠ cnt by omega,show y ≠ a by omega,hsc y (by omega)])
    (by simp [s1,show p1 ≠ acc by omega,show p1 ≠ cnt by omega,show p1 ≠ a by omega,hsc p1 (by omega)])
    (by simp [s1,show p2 ≠ acc by omega,show p2 ≠ cnt by omega,show p2 ≠ a by omega,hsc p2 (by omega)])
    (by simp [s1,show nxt ≠ acc by omega,show nxt ≠ cnt by omega,show nxt ≠ a by omega,hsc nxt (by omega)])
    (fun r hr=>by simp [s1,show r ≠ acc by omega,show r ≠ cnt by omega,show r ≠ a by omega,hsc r (by omega)])).mpr
   have hu_a : Function.update s1 acc b0 a=(Nat.unpair (s i)).1:=by
    simp [show a ≠ acc by omega,hs1a]
   refine ⟨s3,hl ⟨res,by simpa [hu_a] using hres,rfl⟩,?_⟩
   have hsame : s3=Function.update (Function.update (Function.update (Function.update s1 acc 0) cnt 0) acc res) y (0 + (Nat.unpair (s i)).2):=by
    funext x
    simp only [s3,Function.update_apply]
    split_ifs <;> rfl
   rw [hsame]
   exact hcleanup res
 | rfind' f ihf =>
  intro i o sc hio his hos s s' ho hsc
  unfold compileCode
  dsimp only
  set a:=sc
  set cur:=sc + 1
  set arg:=sc + 2
  set res:=sc + 3
  set sub:=sc + 4
  let loopBody : RMProg :=
   rmSeq (rmPair a cur arg sub (sub + 1) (sub + 2) (sub + 3))
    (rmSeq (compileCode f arg res sub)
     (rmSeq (rmClear arg) (rmIfPos res (rmInc cur) rmNop)))
  have hlb_wf : loopBody.wf :=
   rmSeq_wf (rmPair_wf _ _ _ _ _ _ _)
    (rmSeq_wf (compileCode_wf f _ _ _)
     (rmSeq_wf (rmClear_wf _) (rmIfPos_wf _ (rmInc_wf _) rmNop_wf)))
  have hbody_iff : ∀ (u u' : Regs),
    u arg=0 → u res=0 → (∀ r,sub ≤ r → u r=0) →
    (RMRuns loopBody u u' ↔
     ∃ val : ℕ,val ∈ f.eval (Nat.pair (u a) (u cur)) ∧
      u'=if val=0 then u else Function.update (Function.update u res val) cur (u cur + 1)):=by
   intro u u' harg hres hsub
   have hnd : [a,cur,arg,sub,sub + 1,sub + 2,sub + 3].Nodup:=by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
     List.nodup_nil,and_true]
    repeat (first | apply And.intro | trivial | omega)
   have hr1:=rmRuns_pair hnd u harg (hsub _ (by omega)) (hsub _ (by omega))
    (hsub _ (by omega)) (hsub _ (by omega))
   set u1:=Function.update u arg (Nat.pair (u a) (u cur))
   rw [rmRuns_seq_iff (rmPair_wf _ _ _ _ _ _ _)
    (rmSeq_wf (compileCode_wf f _ _ _)
     (rmSeq_wf (rmClear_wf _) (rmIfPos_wf _ (rmInc_wf _) rmNop_wf)))]
   simp only [rmRuns_of_det hr1,exists_eq_left]
   rw [rmRuns_seq_iff (compileCode_wf f _ _ _)
    (rmSeq_wf (rmClear_wf _) (rmIfPos_wf _ (rmInc_wf _) rmNop_wf))]
   have hf_iff : ∀ v,RMRuns (compileCode f arg res sub) u1 v ↔
     ∃ val,val ∈ f.eval (u1 arg) ∧ v=Function.update u1 res val :=
    fun v=>ihf arg res sub (by omega) (by omega) (by omega) u1 v
     (by simp [u1,show res ≠ arg by omega,hres])
     (fun r hr=>by simp [u1,show r ≠ arg by omega,hsub r hr])
   have htail : ∀ val : ℕ,
     RMRuns (rmSeq (rmClear arg) (rmIfPos res (rmInc cur) rmNop))
      (Function.update u1 res val)
      (if val=0 then u else Function.update (Function.update u res val) cur (u cur + 1)):=by
    intro val
    have hc:=rmRuns_clear arg (Function.update u1 res val)
    have hu3eq : Function.update (Function.update u1 res val) arg 0=Function.update u res val:=by
     funext x
     simp only [u1,Function.update_apply]
     split_ifs with h1 h2
     ·omega
     ·rw [h1];exact harg.symm
     ·rfl
     ·rfl
    rw [hu3eq] at hc
    refine rmRuns_seq_fwd hc ?_
    rw [rmRuns_ifPos_iff res (rmInc_wf cur) rmNop_wf]
    by_cases hv : val=0
    ·right
     refine ⟨by simp [hv],?_⟩
     have heq : Function.update u res 0=u:=by
      funext x;simp only [Function.update_apply]
      split_ifs with hx
      ·rw [hx,hres]
      ·rfl
     simp only [hv,↓reduceIte,heq]
     exact rmRuns_nop u
    ·left
     refine ⟨by simp [Nat.pos_of_ne_zero hv],?_⟩
     simp only [hv,↓reduceIte]
     have hucur : Function.update u res val cur=u cur:=by simp [show cur ≠ res by omega]
     rw [← hucur]
     exact rmRuns_inc cur _
   constructor
   ·rintro ⟨u2,h2,h3⟩
    obtain ⟨val,hval,rfl⟩:=(hf_iff u2).mp h2
    simp only [u1,Function.update_self] at hval
    exact ⟨val,hval,rmRuns_det h3 (htail val)⟩
   ·rintro ⟨val,hval,rfl⟩
    exact ⟨Function.update u1 res val,(hf_iff _).mpr ⟨val,by simpa [u1] using hval,rfl⟩,
     htail val⟩
  have hloop_fwd : ∀ (t : ℕ) (u u' : Regs),
    u arg=0 → u res=0 → (∀ r,sub ≤ r → u r=0) →
    (Option.bind · (rmStep (rmLoopUntilZero res loopBody)))^[t] (some (0,u)) =
     some ((rmLoopUntilZero res loopBody).length,u') →
    ∃ k : ℕ,k ∈ Nat.rfind (fun m =>
      Part.map (fun val=>decide (val=0)) (f.eval (Nat.pair (u a) (m + u cur)))) ∧
     u'=Function.update u cur (k + u cur):=by
   intro t
   induction t using Nat.strong_induction_on with
   | h t ih =>
    intro u u' harg hres hsub ht
    have hrun : RMRuns (rmLoopUntilZero res loopBody) u u':=⟨t,ht⟩
    set L:=rmLoopUntilZero res loopBody
    have hBemb : ∀ (idx : ℕ) (ins : RMInstr),loopBody[idx]? = some ins →
      L[idx]? = some (ins.mapTarget id):=fun idx ins hins=>by
     have hilt : idx < loopBody.length:=by
      by_contra hge;rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hins;cases hins
     simp only [L,rmLoopUntilZero,List.getElem?_append_left hilt,hins]
     cases ins <;> rfl
    obtain ⟨t₁,t₂,u1,hsum,hBrun,hRest⟩:=rmStep_split_subprog id hlb_wf hBemb ht
     (fun idx hidx=>by simp only [L,rmLoopUntilZero,List.length_append,List.length_cons,
      List.length_nil,id];omega)
    dsimp only [id] at hRest
    obtain ⟨val,hval,hu1eq⟩:=(hbody_iff u u1 harg hres hsub).mp ⟨t₁,hBrun⟩
    by_cases hv : val=0
    ·subst hv
     simp only [↓reduceIte] at hu1eq
     rw [hu1eq] at hBrun hRest
     have hu'eq : u'=u:=by
      have h1 : RMRuns (rmLoopUntilZero res loopBody) u u :=
       (rmRuns_loopUntilZero_iff res hlb_wf u u).mpr ⟨u,⟨t₁,hBrun⟩,Or.inl ⟨hres,rfl⟩⟩
      exact rmRuns_det hrun h1
     refine ⟨0,Nat.mem_rfind.mpr ⟨?_,fun {m} hm=>(Nat.not_lt_zero m hm).elim⟩,?_⟩
     ·rw [Part.mem_map_iff]
      exact ⟨0,by simpa using hval,rfl⟩
     ·rw [hu'eq,Nat.zero_add]
      funext x;simp only [Function.update_apply]
      split_ifs with hx
      ·rw [hx]
      ·rfl
    ·simp only [hv,↓reduceIte] at hu1eq
     subst hu1eq
     cases t₂ with
     | zero =>
      simp only [Function.iterate_zero,id_eq,Option.some.injEq,Prod.mk.injEq] at hRest
      have hlen : L.length=loopBody.length + 2:=by simp [L,rmLoopUntilZero]
      omega
     | succ t₂' =>
      have hpos : 0 < val:=Nat.pos_of_ne_zero hv
      rcases Nat.exists_eq_succ_of_ne_zero hv with ⟨kval,rfl⟩
      have hstep : rmStep L (loopBody.length,Function.update (Function.update u res (kval + 1)) cur (u cur + 1)) =
        some (loopBody.length + 1,Function.update (Function.update (Function.update u res (kval + 1)) cur (u cur + 1)) res kval):=by
       simp [L,rmLoopUntilZero,rmStep,show res ≠ cur by omega]
      rw [Function.iterate_succ_apply] at hRest
      simp only [Option.bind_some] at hRest
      rw [hstep] at hRest
      have hclear : ∀ (q : ℕ) (w : Regs),w res=q →
        (Option.bind · (rmStep L))^[q + 1] (some (loopBody.length + 1,w)) =
         some (0,Function.update w res 0):=by
       intro q
       induction q with
       | zero =>
        intro w hw
        have hupd : Function.update w res 0=w:=by
         funext x;by_cases hx : x=res
         ·subst hx;simp [hw]
         ·simp [hx]
        rw [hupd];simp [L,rmLoopUntilZero,rmStep,hw]
       | succ q ihq =>
        intro w hw
        have hs1 : rmStep L (loopBody.length + 1,w)=some (loopBody.length + 1,Function.update w res q):=by
         simp [L,rmLoopUntilZero,rmStep,hw]
        rw [show q + 1 + 1=1 + (q + 1) by omega,rmStep_iter_add]
        simp only [Function.iterate_one,Option.bind_some]
        rw [hs1]
        simpa [Function.update_idem] using ihq (Function.update w res q) (by simp)
      have hge : kval + 1 ≤ t₂':=by
       by_contra hlt
       have hlt' : t₂' < kval + 1:=Nat.lt_of_not_ge hlt
       let w0:=Function.update (Function.update (Function.update u res (kval + 1)) cur (u cur + 1)) res kval
       have hstay : ∀ j ≤ kval,
         (Option.bind · (rmStep L))^[j] (some (loopBody.length + 1,w0)) =
          some (loopBody.length + 1,Function.update w0 res (kval - j)):=by
        intro j hj
        induction j with
        | zero=>simp [w0]
        | succ j ihj =>
         rw [Function.iterate_succ_apply',ihj (Nat.le_of_succ_le hj)]
         simp only [Option.bind_some]
         have hval' : Function.update w0 res (kval - j) res=(kval - j - 1) + 1:=by
          simp;omega
         have hget : L[loopBody.length + 1]? = some (RMInstr.dec res (loopBody.length + 1) 0):=by
          simp only [L,rmLoopUntilZero]
          rw [List.getElem?_append_right (by omega)]
          simp
         have hs1 : rmStep L (loopBody.length + 1,Function.update w0 res (kval - j)) =
           some (loopBody.length + 1,Function.update (Function.update w0 res (kval - j)) res (kval - j - 1)):=by
          unfold rmStep;rw [hget];simp only [hval']
         rw [hs1,Function.update_idem]
         congr 3
       have hst:=hstay t₂' (Nat.lt_succ_iff.mp hlt')
       rw [hst] at hRest
       have hpc:=congrArg Prod.fst (Option.some.inj hRest)
       have hlen : L.length=loopBody.length + 2:=by simp [L,rmLoopUntilZero]
       omega
      rcases Nat.exists_eq_add_of_le hge with ⟨t₃,rfl⟩
      rw [rmStep_iter_add,hclear kval _ (by simp)] at hRest
      have hunext_eq : Function.update (Function.update (Function.update (Function.update u res (kval + 1)) cur (u cur + 1)) res kval) res 0 =
        Function.update u cur (u cur + 1):=by
       funext x
       simp only [Function.update_apply]
       split_ifs with h1 h2
       ·omega
       ·rw [h1];exact hres.symm
       ·rfl
       ·rfl
      rw [hunext_eq] at hRest
      have ht3_lt : t₃ < t:=by omega
      let u_next:=Function.update u cur (u cur + 1)
      obtain ⟨k',hk',hu'eq⟩:=ih t₃ ht3_lt u_next u'
       (by simp [u_next,show arg ≠ cur by omega,harg])
       (by simp [u_next,show res ≠ cur by omega,hres])
       (fun r hr=>by simp [u_next,show r ≠ cur by omega,hsub r hr])
       hRest
      have hunext_a : u_next a=u a:=by simp [u_next,show a ≠ cur by omega]
      have hunext_cur : u_next cur=u cur + 1:=by simp [u_next]
      rw [hunext_a,hunext_cur] at hk'
      refine ⟨k' + 1,Nat.mem_rfind.mpr ⟨?_,?_⟩,?_⟩
      ·have hspec:=(Nat.mem_rfind.mp hk').1
       have hadd : k' + 1 + u cur=k' + (u cur + 1):=by omega
       rwa [hadd]
      ·intro m hm
       cases m with
       | zero =>
        rw [Part.mem_map_iff]
        exact ⟨kval + 1,by simpa using hval,by simp⟩
       | succ m' =>
        have hm' : m' < k':=Nat.lt_of_succ_lt_succ hm
        have hlt_spec:=(Nat.mem_rfind.mp hk').2 hm'
        have hadd : m' + 1 + u cur=m' + (u cur + 1):=by omega
        rwa [hadd]
      ·rw [hu'eq]
       funext x
       by_cases hx : x=cur
       ·subst hx;simp [u_next];omega
       ·simp [u_next,hx]
  have hloop_bwd : ∀ (k : ℕ) (u : Regs),
    u arg=0 → u res=0 → (∀ r,sub ≤ r → u r=0) →
    k ∈ Nat.rfind (fun m =>
     Part.map (fun val=>decide (val=0)) (f.eval (Nat.pair (u a) (m + u cur)))) →
    RMRuns (rmLoopUntilZero res loopBody) u (Function.update u cur (k + u cur)):=by
   intro k
   induction k with
   | zero =>
    intro u harg hres hsub hk
    have h0:=(Nat.mem_rfind.mp hk).1
    rw [Part.mem_map_iff] at h0
    rcases h0 with ⟨val,hval,hdec⟩
    have hv0 : val=0:=by simpa using hdec
    subst hv0
    rw [Nat.zero_add] at hval ⊢
    rw [rmRuns_loopUntilZero_iff res hlb_wf]
    refine ⟨u,(hbody_iff u u harg hres hsub).mpr ⟨0,hval,rfl⟩,Or.inl ⟨hres,?_⟩⟩
    funext x;by_cases hx : x=cur
    ·subst hx;simp
    ·simp [hx]
   | succ k ih =>
    intro u harg hres hsub hk
    have h0:=(Nat.mem_rfind.mp hk).2 (Nat.zero_lt_succ k)
    rw [Part.mem_map_iff] at h0
    rcases h0 with ⟨val,hval,hdec⟩
    have hvne : val ≠ 0:=by simpa using hdec
    rw [Nat.zero_add] at hval
    rw [rmRuns_loopUntilZero_iff res hlb_wf]
    let u1:=Function.update (Function.update u res val) cur (u cur + 1)
    refine ⟨u1,(hbody_iff u u1 harg hres hsub).mpr ⟨val,hval,by simp [u1,hvne]⟩,Or.inr ⟨?_,?_⟩⟩
    ·simp [u1,show res ≠ cur by omega,Nat.pos_of_ne_zero hvne]
    ·have hu1_clr : Function.update u1 res 0=Function.update u cur (u cur + 1):=by
      funext x
      simp only [u1,Function.update_apply]
      split_ifs with h1 h2
      ·omega
      ·rw [h1];exact hres.symm
      ·rfl
      ·rfl
     rw [hu1_clr]
     let u_next:=Function.update u cur (u cur + 1)
     have hk' : k ∈ Nat.rfind (fun m =>
       Part.map (fun val=>decide (val=0)) (f.eval (Nat.pair (u_next a) (m + u_next cur)))):=by
      have ha_eq : u_next a=u a:=by simp [u_next,show a ≠ cur by omega]
      have hc_eq : u_next cur=u cur + 1:=by simp [u_next]
      rw [ha_eq,hc_eq]
      refine Nat.mem_rfind.mpr ⟨?_,?_⟩
      ·have h1:=(Nat.mem_rfind.mp hk).1
       have hadd : k + (u cur + 1)=k + 1 + u cur:=by omega
       rwa [hadd]
      ·intro m hm
       have h2:=(Nat.mem_rfind.mp hk).2 (Nat.succ_lt_succ hm)
       have hadd : m + (u cur + 1)=m + 1 + u cur:=by omega
       rwa [hadd]
     have hrec:=ih u_next
      (by simp [u_next,show arg ≠ cur by omega,harg])
      (by simp [u_next,show res ≠ cur by omega,hres])
      (fun r hr=>by simp [u_next,show r ≠ cur by omega,hsub r hr])
      hk'
     have hfin : Function.update u_next cur (k + u_next cur) =
       Function.update u cur (k + 1 + u cur):=by
      funext x
      by_cases hx : x=cur
      ·subst hx;simp [u_next];omega
      ·simp [u_next,hx]
     rwa [← hfin]
  have hnd_u : [i,a,cur,arg,res,sub,sc + 5,sc + 6,sc + 7].Nodup:=by
   simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true]
   repeat (first | apply And.intro | trivial | omega)
  have hunp:=rmRuns_unpair hnd_u s (hsc a (by omega)) (hsc cur (by omega))
   (hsc arg (by omega)) (hsc res (by omega)) (hsc sub (by omega))
   (hsc _ (by omega)) (hsc _ (by omega)) (hsc _ (by omega))
  let s1:=Function.update (Function.update s a (Nat.unpair (s i)).1) cur (Nat.unpair (s i)).2
  have hcleanup : ∀ (k : ℕ),
    RMRuns (rmSeq (rmMove cur o) (rmClear a))
     (Function.update s1 cur (k + s1 cur)) (Function.update s o (k + (Nat.unpair (s i)).2)):=by
   intro k
   let u:=Function.update s1 cur (k + s1 cur)
   have hm:=rmRuns_move (show cur ≠ o by omega) u
   let u1:=Function.update (Function.update u cur 0) o (u o + u cur)
   have hc:=rmRuns_clear a u1
   have hfin : Function.update u1 a 0=Function.update s o (k + (Nat.unpair (s i)).2):=by
    have huo : u o=0:=by simp [u,s1,show o ≠ cur by omega,show o ≠ a by omega,ho]
    have hucur : u cur=k + (Nat.unpair (s i)).2:=by simp [u,s1]
    funext x
    by_cases hx1 : x=o
    ·rw [hx1];simp [u1,show o ≠ a by omega,huo,hucur]
    ·by_cases hx2 : x=a
     ·rw [hx2];simp [show a ≠ o by omega,hsc a (by omega)]
     ·by_cases hx3 : x=cur
      ·rw [hx3];simp [u1,show cur ≠ o by omega,show cur ≠ a by omega,hsc cur (by omega)]
      ·simp [u1,u,s1,hx1,hx2,hx3]
   exact rmRuns_seq_fwd hm (hfin ▸ hc)
  rw [rmRuns_seq_iff (rmUnpair_wf _ _ _ _ _ _ _ _ _)
   (rmSeq_wf (rmLoopUntilZero_wf _ hlb_wf) (rmSeq_wf (rmMove_wf _ _) (rmClear_wf _)))]
  change (∃ s_mid,RMRuns (rmUnpair i a cur arg res sub (sc + 5) (sc + 6) (sc + 7)) s s_mid ∧ _) ↔ _
  simp only [rmRuns_of_det hunp,exists_eq_left]
  rw [rmRuns_seq_iff (rmLoopUntilZero_wf _ hlb_wf) (rmSeq_wf (rmMove_wf _ _) (rmClear_wf _))]
  have hs1a : s1 a=(Nat.unpair (s i)).1:=by simp [s1,show a ≠ cur by omega]
  have hs1cur : s1 cur=(Nat.unpair (s i)).2:=by simp [s1]
  have hs1_cond : s1 arg=0 ∧ s1 res=0 ∧ (∀ r,sub ≤ r → s1 r=0) :=
   ⟨by simp [s1,show arg ≠ cur by omega,show arg ≠ a by omega,hsc arg (by omega)],
    by simp [s1,show res ≠ cur by omega,show res ≠ a by omega,hsc res (by omega)],
    fun r hr=>by simp [s1,show r ≠ cur by omega,show r ≠ a by omega,hsc r (by omega)]⟩
  constructor
  ·rintro ⟨s2,⟨t,ht⟩,h3⟩
   obtain ⟨k,hk,rfl⟩:=hloop_fwd t s1 s2 hs1_cond.1 hs1_cond.2.1 hs1_cond.2.2 ht
   rw [hs1a,hs1cur] at hk
   refine ⟨k + (Nat.unpair (s i)).2,?_,rmRuns_det h3 (hcleanup k)⟩
   simp only [Nat.Partrec.Code.eval,Part.mem_map_iff]
   exact ⟨k,hk,rfl⟩
  ·rintro ⟨y,hy,rfl⟩
   simp only [Nat.Partrec.Code.eval,Part.mem_map_iff] at hy
   rcases hy with ⟨k,hk,rfl⟩
   refine ⟨Function.update s1 cur (k + s1 cur),
    hloop_bwd k s1 hs1_cond.1 hs1_cond.2.1 hs1_cond.2.2 (by rwa [hs1a,hs1cur]),
    hcleanup k⟩
lemma exists_undecidable_code :
  ∃ c₀ : Nat.Partrec.Code,¬ ComputablePred (fun n : ℕ => (c₀.eval n).Dom):=by
 let g : ℕ →. ℕ := fun n=>Nat.rfindOpt fun k=>Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode n) 0
 have hg : Nat.Partrec g:=by
  have hof : Primrec Nat.Partrec.Code.ofNatCode:=by
   rw [← Nat.Partrec.Code.ofNatCode_eq]
   exact Primrec.ofNat Nat.Partrec.Code
  have hev : Primrec (fun p : ℕ × ℕ => Nat.Partrec.Code.evaln p.2 (Nat.Partrec.Code.ofNatCode p.1) 0) :=
   Nat.Partrec.Code.primrec_evaln.comp
    (Primrec.pair (Primrec.pair Primrec.snd (hof.comp Primrec.fst)) (Primrec.const 0))
  have hpart : Partrec g:=Partrec.rfindOpt hev.to_comp
  exact Partrec.nat_iff.mp hpart
 obtain ⟨c₀,hc₀⟩:=Nat.Partrec.Code.exists_code.mp hg
 refine ⟨c₀,fun hcomp => ?_⟩
 apply ComputablePred.halting_problem 0
 rcases hcomp with ⟨inst,hcb⟩
 have henc : Primrec (Encodable.encode (α := Nat.Partrec.Code)):=Primrec.encode
 have hcomp_c : Computable (fun c : Nat.Partrec.Code => @decide ((c₀.eval (Encodable.encode c)).Dom) (inst _)) :=
  hcb.comp henc.to_comp
 have heq : ∀ c : Nat.Partrec.Code,(c₀.eval (Encodable.encode c)).Dom ↔ (c.eval 0).Dom:=by
  intro c
  have hval : c₀.eval (Encodable.encode c)=c.eval 0:=by
   rw [hc₀]
   change Nat.rfindOpt (fun k=>Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode (Encodable.encode c)) 0)=_
   rw [← Nat.Partrec.Code.ofNatCode_eq,Denumerable.ofNat_encode,← Nat.Partrec.Code.eval_eq_rfindOpt]
  rw [hval]
 refine ⟨fun c=>decidable_of_iff _ (heq c),hcomp_c.of_eq fun c => ?_⟩
 by_cases h : (c₀.eval (Encodable.encode c)).Dom
 ·have h' : (c.eval 0).Dom:=(heq c).mp h
  simp [h,h']
 ·have h' : ¬ (c.eval 0).Dom:=fun hc=>h ((heq c).mpr hc)
  simp [h,h']
structure ProgRule where
 alpha : ℤ
 p : ℕ
 beta : ℤ
 q : ℕ
 hp : 0 < p
 hq : 0 < q
def ProgStep (rules : List ProgRule) (j j' : ℤ) : Prop :=
 ∃ r ∈ rules,∃ k : ℤ,j=r.alpha + (r.p : ℤ) * k ∧ j'=r.beta + (r.q : ℤ) * k
def ProgEquiv (rules : List ProgRule) : ℤ → ℤ → Prop :=
 Relation.EqvGen (ProgStep rules)
def ProgRulesDisjoint (rules : List ProgRule) : Prop :=
 ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < rules.length) (h₂ : i₂ < rules.length) (k₁ k₂ : ℤ),
  rules[i₁].alpha + (rules[i₁].p : ℤ) * k₁ = rules[i₂].alpha + (rules[i₂].p : ℤ) * k₂ →
   i₁ = i₂
lemma progStep_det {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {j j₁ j₂ : ℤ} (h₁ : ProgStep rules j j₁) (h₂ : ProgStep rules j j₂) : j₁ = j₂ := by
 rcases h₁ with ⟨r₁,hr₁,k₁,hj₁,hj₁'⟩
 rcases h₂ with ⟨r₂,hr₂,k₂,hj₂,hj₂'⟩
 obtain ⟨i₁,hi₁,rfl⟩:=List.mem_iff_getElem.mp hr₁
 obtain ⟨i₂,hi₂,rfl⟩:=List.mem_iff_getElem.mp hr₂
 have hieq : i₁ = i₂ := hdisj i₁ i₂ hi₁ hi₂ k₁ k₂ (hj₁.symm.trans hj₂)
 subst hieq
 have hk : k₁ = k₂ := by
  have hmul : (rules[i₁].p : ℤ) * k₁ = (rules[i₁].p : ℤ) * k₂ := by linarith
  have hpne : (rules[i₁].p : ℤ) ≠ 0:=by exact_mod_cast Nat.ne_of_gt rules[i₁].hp
  exact mul_left_cancel₀ hpne hmul
 rw [hj₁',hj₂',hk]
lemma progEquiv_tau_iff_reaches {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℤ} (hτ : ∀ r ∈ rules,∀ k : ℤ,τ ≠ r.alpha + (r.p : ℤ) * k) (j : ℤ) :
  ProgEquiv rules j τ ↔ Relation.ReflTransGen (ProgStep rules) j τ := by
 constructor
 ·intro heqv
  suffices ∀ a b,ProgEquiv rules a b →
    (Relation.ReflTransGen (ProgStep rules) a τ ↔ Relation.ReflTransGen (ProgStep rules) b τ) by
   exact (this j τ heqv).mpr Relation.ReflTransGen.refl
  intro a b hab
  induction hab with
  | rel x y hxy =>
   constructor
   ·intro hx
    cases hx using Relation.ReflTransGen.head_induction_on with
    | refl =>
     rcases hxy with ⟨r,hr,k,hx_eq,_⟩
     exact (hτ r hr k hx_eq).elim
    | head hxz hzt =>
     have hyz : y=_:=progStep_det hdisj hxy hxz
     exact hyz ▸ hzt
   ·intro hy
    exact Relation.ReflTransGen.head hxy hy
  | refl=>exact Iff.rfl
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
 ·intro hrt
  clear hτ
  induction hrt with
  | refl=>exact Relation.EqvGen.refl _
  | tail _ hstep ih=>exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)
def rmMaxReg (P : RMProg) : ℕ :=
 P.foldl (fun acc ins=>max acc (ins.reg + 1)) 1
lemma rmMaxReg_pos (P : RMProg) : 0 < rmMaxReg P:=by
 unfold rmMaxReg
 suffices ∀ (L : RMProg) (a : ℕ),0 < a → 0 < L.foldl (fun acc ins=>max acc (ins.reg + 1)) a by
  exact this P 1 Nat.zero_lt_one
 intro L
 induction L with
 | nil=>intro a ha;exact ha
 | cons ins rest ih =>
  intro a ha;simp only [List.foldl_cons]
  exact ih _ (lt_of_lt_of_le ha (le_max_left _ _))
lemma reg_lt_rmMaxReg {P : RMProg} {ins : RMInstr} (h : ins ∈ P) : ins.reg < rmMaxReg P:=by
 unfold rmMaxReg
 suffices ∀ (L : RMProg) (a : ℕ),
   (ins ∈ L ∨ ins.reg < a) → ins.reg < L.foldl (fun acc x=>max acc (x.reg + 1)) a by
  exact this P 1 (Or.inl h)
 intro L
 induction L with
 | nil =>
  intro a ha;rcases ha with h | h
  ·cases h
  ·exact h
 | cons x rest ih =>
  intro a ha;simp only [List.foldl_cons]
  apply ih
  rcases ha with hmem | hlt
  ·rw [List.mem_cons] at hmem
   rcases hmem with rfl | hrest
   ·right;exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
   ·left;exact hrest
  ·right;exact lt_of_lt_of_le hlt (le_max_left _ _)
noncomputable def regPrime (r : ℕ) : ℕ := Nat.nth Nat.Prime r
lemma regPrime_prime (r : ℕ) : (regPrime r).Prime :=
 Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r
lemma regPrime_pos (r : ℕ) : 0 < regPrime r:=(regPrime_prime r).pos
lemma regPrime_zero : regPrime 0=2:=Nat.nth_prime_zero_eq_two
lemma regPrime_inj : Function.Injective regPrime :=
 Nat.nth_injective Nat.infinite_setOfPred_prime
def rmStateId (M : ℕ) (pc : ℕ) : ℕ :=
 if pc + 1 < M then pc + 1 else 0
noncomputable def instrRules (M s : ℕ) (hM : 0 < M) : RMInstr → List ProgRule
 | .inc r next =>
   [{ alpha:=(s : ℤ),p:=M,beta:=(rmStateId M next : ℤ),q:=M * regPrime r,hp:=hM,hq:=Nat.mul_pos hM (regPrime_pos r) }]
 | .dec r pos zTarget =>
   let pr:=regPrime r
   let hpr:=regPrime_pos r
   { alpha:=(s : ℤ),p:=M * pr,beta:=(rmStateId M pos : ℤ),q:=M,hp:=Nat.mul_pos hM hpr,hq:=hM } ::
   (List.range (pr - 1)).map fun j =>
    let ell:=j + 1
    { alpha:=((s + M * ell : ℕ) : ℤ),p:=M * pr,beta:=((rmStateId M zTarget + M * ell : ℕ) : ℤ),q:=M * pr,hp:=Nat.mul_pos hM hpr,hq:=Nat.mul_pos hM hpr }
noncomputable def progToRules (P : RMProg) : List ProgRule :=
 let M:=P.length + 1
 (List.range P.length).flatMap fun i =>
  match P[i]? with
  | none=>[]
  | some ins=>instrRules M (i + 1) (Nat.succ_pos _) ins
noncomputable def encodeCfg (P : RMProg) (pc : ℕ) (s : Regs) : ℤ :=
 (rmStateId (P.length + 1) pc : ℤ) +
  ((P.length + 1 : ℕ) : ℤ) * ((∏ r ∈ Finset.range (rmMaxReg P),(regPrime r) ^ (s r) : ℕ) : ℤ)
lemma prime_dvd_prod_pow_iff {R r : ℕ} (hr : r < R) (s : Regs) :
  regPrime r ∣ ∏ j ∈ Finset.range R,(regPrime j) ^ (s j) ↔ 0 < s r:=by
 have hpr : (regPrime r).Prime:=regPrime_prime r
 rw [hpr.prime.dvd_finsetProd_iff]
 constructor
 ·rintro ⟨j,hj,hdvd⟩
  have hdvd' : regPrime r ∣ regPrime j:=hpr.dvd_of_dvd_pow hdvd
  have hjeq : r=j:=regPrime_inj (((regPrime_prime j).dvd_iff_eq hpr.ne_one).mp hdvd').symm
  subst hjeq
  by_contra h0
  have hsr0 : s r=0:=by omega
  rw [hsr0,pow_zero] at hdvd
  exact hpr.not_dvd_one hdvd
 ·intro hpos
  refine ⟨r,Finset.mem_range.mpr hr,?_⟩
  exact dvd_pow_self (regPrime r) (Nat.ne_of_gt hpos)
lemma prod_prime_pow_update_inc {R r : ℕ} (hr : r < R) (s : Regs) :
  ∏ j ∈ Finset.range R,(regPrime j) ^ (Function.update s r (s r + 1) j) =
   regPrime r * ∏ j ∈ Finset.range R,(regPrime j) ^ (s j):=by
 have hmem : r ∈ Finset.range R:=Finset.mem_range.mpr hr
 rw [← Finset.mul_prod_erase _ _ hmem,← Finset.mul_prod_erase _ _ hmem]
 have hrest : ∏ j ∈ (Finset.range R).erase r,(regPrime j) ^ (Function.update s r (s r + 1) j) =
   ∏ j ∈ (Finset.range R).erase r,(regPrime j) ^ (s j):=by
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
 rw [hrest,Function.update_self,pow_succ']
 ring
lemma prod_prime_pow_update_dec {R r k : ℕ} (hr : r < R) (s : Regs) (hs : s r=k + 1) :
  ∏ j ∈ Finset.range R,(regPrime j) ^ (s j) =
   regPrime r * ∏ j ∈ Finset.range R,(regPrime j) ^ (Function.update s r k j):=by
 have hupd : Function.update (Function.update s r k) r (Function.update s r k r + 1)=s:=by
  funext j;by_cases hj : j=r
  ·subst hj;simp [hs]
  ·simp [hj]
 conv_lhs=>rw [← hupd]
 exact prod_prime_pow_update_inc hr (Function.update s r k)
lemma instrRules_mod_M {M s : ℕ} (hM : 0 < M) (ins : RMInstr) {r : ProgRule}
  (hr : r ∈ instrRules M s hM ins) :
  ∃ (c : ℕ),r.p=M * c ∧ 0 < c ∧ r.alpha % (M : ℤ)=(s : ℤ) % (M : ℤ):=by
 cases ins with
 | inc reg next =>
  simp only [instrRules,List.mem_singleton] at hr
  subst hr
  exact ⟨1,by simp,Nat.zero_lt_one,rfl⟩
 | dec reg pos zTarget =>
  simp only [instrRules,List.mem_cons,List.mem_map,List.mem_range] at hr
  rcases hr with rfl | ⟨j,_,rfl⟩
  ·exact ⟨regPrime reg,rfl,regPrime_pos reg,rfl⟩
  ·refine ⟨regPrime reg,rfl,regPrime_pos reg,?_⟩
   push_cast
   rw [Int.add_mul_emod_self_left]
lemma instrRules_disjoint {M s : ℕ} (hM : 0 < M) (ins : RMInstr) :
  ProgRulesDisjoint (instrRules M s hM ins):=by
 intro i₁ i₂ h₁ h₂ k₁ k₂ heq
 cases ins with
 | inc reg next =>
  simp only [instrRules,List.length_singleton] at h₁ h₂
  omega
 | dec reg pos zTarget =>
  set pr:=regPrime reg
  have hpr : 2 ≤ pr:=(regPrime_prime reg).two_le
  have hget : ∀ (i : ℕ) (hi : i < (instrRules M s hM (.dec reg pos zTarget)).length),
    (instrRules M s hM (.dec reg pos zTarget))[i].alpha=(s : ℤ) + (M : ℤ) * (i : ℤ) ∧
    (instrRules M s hM (.dec reg pos zTarget))[i].p=M * pr ∧
    i < pr:=by
   intro i hi
   cases i with
   | zero =>
    simp only [instrRules,List.getElem_cons_zero]
    exact ⟨by simp,rfl,by omega⟩
   | succ j =>
    simp only [instrRules,List.length_cons,List.length_map,List.length_range] at hi
    have hj : j < pr - 1:=by omega
    simp only [instrRules,List.getElem_cons_succ,List.getElem_map,List.getElem_range]
    refine ⟨by push_cast;ring,rfl,by omega⟩
  obtain ⟨ha1,hp1,hi1⟩:=hget i₁ h₁
  obtain ⟨ha2,hp2,hi2⟩:=hget i₂ h₂
  rw [ha1,hp1,ha2,hp2] at heq
  have hdiv : (M : ℤ) * ((i₁ : ℤ) + (pr : ℤ) * k₁)=(M : ℤ) * ((i₂ : ℤ) + (pr : ℤ) * k₂):=by
   push_cast at heq ⊢;linarith
  have hMne : (M : ℤ) ≠ 0:=by exact_mod_cast Nat.ne_of_gt hM
  have hmod:=mul_left_cancel₀ hMne hdiv
  have h1m:=congrArg (· % (pr : ℤ)) hmod
  rw [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left] at h1m
  have h1' : (i₁ : ℤ) % (pr : ℤ)=(i₁ : ℤ):=Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi1)
  have h2' : (i₂ : ℤ) % (pr : ℤ)=(i₂ : ℤ):=Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi2)
  rw [h1',h2'] at h1m
  exact_mod_cast h1m
lemma progToRules_disjoint (P : RMProg) : ProgRulesDisjoint (progToRules P):=by
 set M:=P.length + 1
 have hM : 0 < M:=Nat.succ_pos _
 suffices ∀ (L : List (List ProgRule)),
   (∀ (a : ℕ) (ha : a < L.length),ProgRulesDisjoint L[a]) →
   (∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),a ≠ b →
    ∀ r₁ ∈ L[a],∀ r₂ ∈ L[b],∀ k₁ k₂ : ℤ,
     r₁.alpha + (r₁.p : ℤ) * k₁ ≠ r₂.alpha + (r₂.p : ℤ) * k₂) →
   ProgRulesDisjoint L.flatten by
  have hmap : progToRules P =
    ((List.range P.length).map fun i =>
     match P[i]? with | none=>[] | some ins=>instrRules M (i + 1) hM ins).flatten:=by
   unfold progToRules
   dsimp only
   have hfm : ∀ {α β : Type} (l : List α) (f : α → List β),l.flatMap f=(l.map f).flatten:=by
    intro α β l f;induction l with
    | nil=>rfl
    | cons x xs ih=>simp [List.flatMap_cons,ih]
   exact hfm _ _
  rw [hmap]
  apply this
  ·intro a ha
   simp only [List.length_map,List.length_range] at ha
   simp only [List.getElem_map,List.getElem_range]
   cases hpi : P[a]? with
   | none=>intro i₁ i₂ h₁;simp at h₁
   | some ins=>exact instrRules_disjoint hM ins
  ·intro a b ha hb hab r₁ hr₁ r₂ hr₂ k₁ k₂ heq
   simp only [List.length_map,List.length_range] at ha hb
   simp only [List.getElem_map,List.getElem_range] at hr₁ hr₂
   cases hpa : P[a]? with
   | none=>rw [hpa] at hr₁;cases hr₁
   | some ins1 =>
    rw [hpa] at hr₁
    cases hpb : P[b]? with
    | none=>rw [hpb] at hr₂;cases hr₂
    | some ins2 =>
     rw [hpb] at hr₂
     obtain ⟨c1,hp1,_,hmod1⟩:=instrRules_mod_M hM ins1 hr₁
     obtain ⟨c2,hp2,_,hmod2⟩:=instrRules_mod_M hM ins2 hr₂
     have hm:=congrArg (· % (M : ℤ)) heq
     rw [hp1,hp2] at hm
     push_cast at hm
     rw [show (M : ℤ) * (c1 : ℤ) * k₁ = (M : ℤ) * ((c1 : ℤ) * k₁) by ring,
      show (M : ℤ) * (c2 : ℤ) * k₂ = (M : ℤ) * ((c2 : ℤ) * k₂) by ring,
      Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,hmod1,hmod2] at hm
     have ha' : ((a + 1 : ℕ) : ℤ) % (M : ℤ)=((a + 1 : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show a + 1 < M by omega))
     have hb' : ((b + 1 : ℕ) : ℤ) % (M : ℤ)=((b + 1 : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show b + 1 < M by omega))
     rw [ha',hb'] at hm
     exact hab (by omega)
 intro L
 induction L with
 | nil=>intro _ _ i₁ _ h₁;simp at h₁
 | cons hd tl ih =>
  intro hself hcross i₁ i₂ h₁ h₂ k₁ k₂ heq
  simp only [List.flatten_cons,List.length_append] at h₁ h₂
  have hhd : ProgRulesDisjoint hd:=hself 0 (Nat.zero_lt_succ _)
  have htl : ProgRulesDisjoint tl.flatten:=ih
   (fun a ha=>hself (a + 1) (Nat.succ_lt_succ ha))
   (fun a b ha hb hab=>hcross (a + 1) (b + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb)
    (by omega))
  have hmem_tl : ∀ {x : ProgRule},x ∈ tl.flatten →
    ∃ (b : ℕ) (hb : b < tl.length),x ∈ tl[b]:=by
   intro x hx
   rw [List.mem_flatten] at hx
   rcases hx with ⟨sub,hsub,hx⟩
   obtain ⟨b,hb,rfl⟩:=List.mem_iff_getElem.mp hsub
   exact ⟨b,hb,hx⟩
  by_cases h1lt : i₁ < hd.length
  ·by_cases h2lt : i₂ < hd.length
   ·simp only [List.flatten_cons,List.getElem_append_left h1lt,
     List.getElem_append_left h2lt] at heq
    exact hhd i₁ i₂ h1lt h2lt k₁ k₂ heq
   ·simp only [List.flatten_cons,List.getElem_append_left h1lt,
     List.getElem_append_right (Nat.le_of_not_lt h2lt)] at heq
    have hmem2 : tl.flatten[i₂ - hd.length]'(by omega) ∈ tl.flatten:=List.getElem_mem _
    obtain ⟨b,hb,hmb⟩:=hmem_tl hmem2
    exact (hcross 0 (b + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hb) (by omega)
     _ (List.getElem_mem h1lt) _ hmb k₁ k₂ heq).elim
  ·by_cases h2lt : i₂ < hd.length
   ·simp only [List.flatten_cons,List.getElem_append_right (Nat.le_of_not_lt h1lt),
     List.getElem_append_left h2lt] at heq
    have hmem1 : tl.flatten[i₁ - hd.length]'(by omega) ∈ tl.flatten:=List.getElem_mem _
    obtain ⟨a,ha,hma⟩:=hmem_tl hmem1
    exact (hcross (a + 1) 0 (Nat.succ_lt_succ ha) (Nat.zero_lt_succ _) (by omega)
     _ hma _ (List.getElem_mem h2lt) k₁ k₂ heq).elim
   ·simp only [List.flatten_cons,List.getElem_append_right (Nat.le_of_not_lt h1lt),
     List.getElem_append_right (Nat.le_of_not_lt h2lt)] at heq
    have hsub:=htl (i₁ - hd.length) (i₂ - hd.length) (by omega) (by omega) k₁ k₂ heq
    omega
lemma progToRules_tau_outside (P : RMProg) :
  ∀ r ∈ progToRules P,∀ k : ℤ,((P.length + 1 : ℕ) : ℤ) ≠ r.alpha + (r.p : ℤ) * k:=by
 set M:=P.length + 1
 have hM : 0 < M:=Nat.succ_pos _
 intro r hr k heq
 unfold progToRules at hr
 rw [List.mem_flatMap] at hr
 rcases hr with ⟨i,hi,hr⟩
 rw [List.mem_range] at hi
 cases hpi : P[i]? with
 | none=>rw [hpi] at hr;cases hr
 | some ins =>
  rw [hpi] at hr
  obtain ⟨c,hp,_,hmod⟩:=instrRules_mod_M hM ins hr
  have hm:=congrArg (· % (M : ℤ)) heq
  rw [hp] at hm
  push_cast at hm
  rw [show (M : ℤ) * (c : ℤ) * k=(M : ℤ) * ((c : ℤ) * k) by ring,
   Int.add_mul_emod_self_left,hmod,Int.emod_self] at hm
  have hi' : ((i + 1 : ℕ) : ℤ) % (M : ℤ)=((i + 1 : ℕ) : ℤ) :=
   Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show i + 1 < M by omega))
  rw [hi'] at hm
  omega
lemma progStep_of_rmStep {P : RMProg} (_hP : P.wf) {pc pc' : ℕ} {s s' : Regs}
  (hstep : rmStep P (pc,s)=some (pc',s')) :
  ProgStep (progToRules P) (encodeCfg P pc s) (encodeCfg P pc' s'):=by
 set M:=P.length + 1
 have hM : 0 < M:=Nat.succ_pos _
 unfold rmStep at hstep
 cases hpi : P[pc]? with
 | none=>rw [hpi] at hstep;cases hstep
 | some ins =>
  rw [hpi] at hstep
  have hlt : pc < P.length:=by
   by_contra hge;rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpi;cases hpi
  have hsid : rmStateId M pc=pc + 1:=by unfold rmStateId;simp [M,hlt]
  have hmem_ins : ins ∈ P:=List.mem_of_getElem? hpi
  have hreg : ins.reg < rmMaxReg P:=reg_lt_rmMaxReg hmem_ins
  have hin : ∀ r ∈ instrRules M (pc + 1) hM ins,r ∈ progToRules P:=fun r hr=>by
   unfold progToRules
   rw [List.mem_flatMap]
   exact ⟨pc,List.mem_range.mpr hlt,by rw [hpi];exact hr⟩
  cases ins with
  | inc reg next =>
   dsimp [RMInstr.reg] at hreg
   simp only [Option.some.injEq,Prod.mk.injEq] at hstep
   rcases hstep with ⟨rfl,rfl⟩
   let r : ProgRule :=
    { alpha:=((pc + 1 : ℕ) : ℤ),p:=M,beta:=(rmStateId M next : ℤ),q:=M * regPrime reg,hp:=hM,hq:=Nat.mul_pos hM (regPrime_pos reg) }
   refine ⟨r,hin r (by simp [r,instrRules]),
    ((∏ j ∈ Finset.range (rmMaxReg P),(regPrime j) ^ (s j) : ℕ) : ℤ),?_,?_⟩
   ·simp [r,encodeCfg,M,hsid]
   ·simp only [r,encodeCfg,M,prod_prime_pow_update_inc hreg s]
    push_cast;ring
  | dec reg pos zTarget =>
   dsimp [RMInstr.reg] at hreg
   set pr:=regPrime reg
   cases hval : s reg with
   | zero =>
    simp only [hval,Option.some.injEq,Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl,rfl⟩
    set prod := ∏ j ∈ Finset.range (rmMaxReg P),(regPrime j) ^ (s j)
    have hndvd : ¬ pr ∣ prod:=by
     rw [prime_dvd_prod_pow_iff hreg s,hval];omega
    have hmod_pos : 0 < prod % pr:=Nat.pos_of_ne_zero fun h0=>hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : prod % pr < pr:=Nat.mod_lt prod (regPrime_pos reg)
    set j:=prod % pr - 1
    have hj : j < pr - 1:=by omega
    have hj1 : j + 1=prod % pr:=by omega
    let r : ProgRule :=
     { alpha:=((pc + 1 + M * (j + 1) : ℕ) : ℤ),p:=M * pr,beta:=((rmStateId M zTarget + M * (j + 1) : ℕ) : ℤ),q:=M * pr,hp:=Nat.mul_pos hM (regPrime_pos reg),hq:=Nat.mul_pos hM (regPrime_pos reg) }
    refine ⟨r,
     hin r (by
      simp only [r,instrRules,List.mem_cons,List.mem_map,List.mem_range]
      exact Or.inr ⟨j,hj,rfl⟩),
     ((prod / pr : ℕ) : ℤ),?_,?_⟩
    ·have hdiv_eq : prod=prod % pr + pr * (prod / pr):=by
      have:=Nat.div_add_mod prod pr;omega
     simp only [r,encodeCfg,M,hsid]
     conv_lhs=>rw [show (∏ r ∈ Finset.range (rmMaxReg P),regPrime r ^ s r)=prod from rfl,
      hdiv_eq,← hj1]
     push_cast;ring
    ·have hdiv_eq : prod=prod % pr + pr * (prod / pr):=by
      have:=Nat.div_add_mod prod pr;omega
     simp only [r,encodeCfg,M]
     conv_lhs=>rw [show (∏ r ∈ Finset.range (rmMaxReg P),regPrime r ^ s r)=prod from rfl,
      hdiv_eq,← hj1]
     push_cast;ring
   | succ k =>
    simp only [hval,Option.some.injEq,Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl,rfl⟩
    let r : ProgRule :=
     { alpha:=((pc + 1 : ℕ) : ℤ),p:=M * pr,beta:=(rmStateId M pos : ℤ),q:=M,hp:=Nat.mul_pos hM (regPrime_pos reg),hq:=hM }
    refine ⟨r,hin r (by simp [r,pr,instrRules]),
     ((∏ j ∈ Finset.range (rmMaxReg P),(regPrime j) ^ (Function.update s reg k j) : ℕ) : ℤ),?_,?_⟩
    ·simp only [r,pr,encodeCfg,M,hsid,prod_prime_pow_update_dec hreg s hval]
     push_cast;ring
    ·simp only [r,encodeCfg,M]
lemma progReaches_iff_rmRuns_zero {P : RMProg} (hP : P.wf) (s0 : Regs)
  (hclear : ∀ s',RMRuns P s0 s' → ∀ r < rmMaxReg P,s' r=0) :
  Relation.ReflTransGen (ProgStep (progToRules P))
    (encodeCfg P 0 s0) ((P.length + 1 : ℕ) : ℤ) ↔
   ∃ s',RMRuns P s0 s':=by
 have hdisj:=progToRules_disjoint P
 have hτ := progToRules_tau_outside P
 have hzero_cfg : ∀ s',(∀ r < rmMaxReg P,s' r=0) →
   encodeCfg P P.length s'=((P.length + 1 : ℕ) : ℤ):=by
  intro s' hs'
  have hprod : ∏ r ∈ Finset.range (rmMaxReg P),(regPrime r) ^ (s' r)=1 :=
   Finset.prod_eq_one fun r hr=>by rw [hs' r (Finset.mem_range.mp hr),pow_zero]
  have hsid : rmStateId (P.length + 1) P.length=0:=by unfold rmStateId;simp
  simp [encodeCfg,hsid,hprod]
 constructor
 ·intro hrt
  suffices ∀ (j : ℤ),Relation.ReflTransGen (ProgStep (progToRules P)) j ((P.length + 1 : ℕ) : ℤ) →
    ∀ (pc : ℕ) (s : Regs),pc ≤ P.length → j=encodeCfg P pc s →
     ∃ (t : ℕ) (s' : Regs),
      (Option.bind · (rmStep P))^[t] (some (pc,s))=some (P.length,s') by
   obtain ⟨t,s',ht⟩:=this _ hrt 0 s0 (Nat.zero_le _) rfl
   exact ⟨s',⟨t,ht⟩⟩
  intro j hrt
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl =>
   intro pc s hpc heq
   by_cases hlt : pc < P.length
   ·exfalso
    have hsid : rmStateId (P.length + 1) pc=pc + 1:=by unfold rmStateId;simp [hlt]
    have hm:=congrArg (· % ((P.length + 1 : ℕ) : ℤ)) heq
    simp only [encodeCfg,hsid,Int.emod_self,Int.add_mul_emod_self_left] at hm
    have hlt' : ((pc + 1 : ℕ) : ℤ) % ((P.length + 1 : ℕ) : ℤ)=((pc + 1 : ℕ) : ℤ) :=
     Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show pc + 1 < P.length + 1 by omega))
    rw [hlt'] at hm
    omega
   ·have hpeq : pc=P.length:=by omega
    subst hpeq
    exact ⟨0,s,rfl⟩
  | @head j₁ j₂ hstep hrest ih =>
   intro pc s hpc hj₁
   by_cases hpeq : pc=P.length
   ·subst hpeq
    exact ⟨0,s,rfl⟩
   ·have hilt : pc < P.length:=Nat.lt_of_le_of_ne hpc hpeq
    have hins : P[pc]? = some P[pc]:=List.getElem?_eq_getElem hilt
    have hwf:=hP P[pc] (List.mem_of_getElem? hins)
    have hex_step : ∃ pc' ≤ P.length,∃ s1 : Regs,rmStep P (pc,s)=some (pc',s1):=by
     cases hpi : P[pc] with
     | inc reg next =>
      rw [hpi] at hwf hins
      exact ⟨next,hwf,Function.update s reg (s reg + 1),by simp [rmStep,hins]⟩
     | dec reg pos zTarget =>
      rw [hpi] at hwf hins
      cases hv : s reg with
      | zero=>exact ⟨zTarget,hwf.2,s,by simp [rmStep,hins,hv]⟩
      | succ k=>exact ⟨pos,hwf.1,Function.update s reg k,by simp [rmStep,hins,hv]⟩
    rcases hex_step with ⟨pc',hpc',s1,hrm⟩
    have hps:=progStep_of_rmStep hP hrm
    rw [← hj₁] at hps
    have hj2 : j₂ = encodeCfg P pc' s1:=progStep_det hdisj hstep hps
    obtain ⟨t,s',ht⟩:=ih pc' s1 hpc' hj2
    refine ⟨t + 1,s',?_⟩
    rw [Function.iterate_succ_apply]
    simpa [hrm] using ht
 ·rintro ⟨s',⟨t,ht⟩⟩
  have hreach : ∀ (k : ℕ) (pc : ℕ) (s : Regs),
    (Option.bind · (rmStep P))^[k] (some (pc,s))=some (P.length,s') →
    Relation.ReflTransGen (ProgStep (progToRules P)) (encodeCfg P pc s) (encodeCfg P P.length s'):=by
   intro k
   induction k with
   | zero =>
    intro pc s h0
    simp only [Function.iterate_zero,id_eq,Option.some.injEq,Prod.mk.injEq] at h0
    rcases h0 with ⟨rfl,rfl⟩
    exact Relation.ReflTransGen.refl
   | succ k ih =>
    intro pc s hk
    rw [Function.iterate_succ_apply] at hk
    simp only [Option.bind_some] at hk
    cases hst : rmStep P (pc,s) with
    | none=>rw [hst,rmStep_iter_none] at hk;cases hk
    | some mid =>
     rw [hst] at hk
     rcases mid with ⟨pc1,s1⟩
     exact Relation.ReflTransGen.head (progStep_of_rmStep hP hst) (ih pc1 s1 hk)
  rw [← hzero_cfg s' (hclear s' ⟨t,ht⟩)]
  exact hreach t 0 s0 ht
theorem exists_undecidable_prog_rules :
  ∃ (rules : List ProgRule) (τ : ℕ) (Nnat : ℕ → ℕ),
   ProgRulesDisjoint rules ∧
   (∀ r ∈ rules,∀ k : ℤ,(τ : ℤ) ≠ r.alpha + (r.p : ℤ) * k) ∧
   Primrec Nnat ∧
   (∀ n : ℕ,τ < Nnat n) ∧
   ¬ ComputablePred (fun n : ℕ => ProgEquiv rules (Nnat n : ℤ) (τ : ℤ)):=by
 obtain ⟨c₀,hc₀_undec⟩:=exists_undecidable_code
 let P₀ : RMProg:=rmSeq (compileCode c₀ 0 1 2) (rmSeq (rmClear 0) (rmClear 1))
 have hP₀_wf : P₀.wf :=
  rmSeq_wf (compileCode_wf c₀ 0 1 2) (rmSeq_wf (rmClear_wf 0) (rmClear_wf 1))
 have hP₀_len_pos : 0 < P₀.length:=by
  have h1 : (rmClear 0).length=1:=rfl
  simp only [P₀,rmSeq,List.length_append,List.length_map,h1];omega
 let rules:=progToRules P₀
 let M:=P₀.length + 1
 let Nnat : ℕ → ℕ := fun n=>1 + M * 2 ^ n
 have hN_prim : Primrec Nnat:=by
  have hmul2 : Primrec₂ (fun (_ x : ℕ)=>2 * x) :=
   Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have hpow : Primrec (fun n : ℕ => 2 ^ n) :=
   (Primrec.nat_iterate Primrec.id (Primrec.const 1) hmul2).of_eq fun n=>by
    dsimp only [id]
    induction n with
    | zero=>rfl
    | succ k ih =>
     rw [Function.iterate_succ_apply',ih,pow_succ']
  exact Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const M) hpow)
 have hN_gt : ∀ n : ℕ,M < Nnat n:=fun n=>by
  have h2 : 1 ≤ 2 ^ n:=Nat.one_le_two_pow
  change M < 1 + M * 2 ^ n
  have : M * 1 ≤ M * 2 ^ n:=Nat.mul_le_mul_left M h2
  omega
 refine ⟨rules,M,Nnat,progToRules_disjoint P₀,progToRules_tau_outside P₀,hN_prim,hN_gt,?_⟩
 intro hcomp
 apply hc₀_undec
 have hiff : ∀ n : ℕ,(c₀.eval n).Dom ↔ ProgEquiv rules (Nnat n : ℤ) (M : ℤ):=by
  intro n
  let s0 : Regs:=fun r=>if r=0 then n else 0
  have hN_eq : (Nnat n : ℤ)=encodeCfg P₀ 0 s0:=by
   have hsid : rmStateId M 0=1:=by
    unfold rmStateId;simp [M,hP₀_len_pos]
   have h0in : 0 ∈ Finset.range (rmMaxReg P₀):=Finset.mem_range.mpr (rmMaxReg_pos P₀)
   have hprod : ∏ r ∈ Finset.range (rmMaxReg P₀),(regPrime r) ^ (s0 r)=2 ^ n:=by
    rw [← Finset.mul_prod_erase _ _ h0in]
    have hrest : ∏ r ∈ (Finset.range (rmMaxReg P₀)).erase 0,(regPrime r) ^ (s0 r)=1 :=
     Finset.prod_eq_one fun r hr=>by
      simp [s0,Finset.ne_of_mem_erase hr]
    rw [hrest,mul_one]
    simp [s0,regPrime_zero]
   simp [Nnat,encodeCfg,M,hsid,hprod]
  rw [hN_eq,progEquiv_tau_iff_reaches (progToRules_disjoint P₀) (progToRules_tau_outside P₀)]
  have hP0_spec : ∀ s',RMRuns P₀ s0 s' ↔ (c₀.eval n).Dom ∧ s'=fun _=>0:=by
   intro s'
   unfold P₀
   rw [rmRuns_seq_iff (compileCode_wf c₀ 0 1 2) (rmSeq_wf (rmClear_wf 0) (rmClear_wf 1))]
   constructor
   ·rintro ⟨s1,h1,h2⟩
    obtain ⟨y,hy,rfl⟩:=(compileCode_spec c₀ 0 1 2 (by decide) (by decide) (by decide) s0 s1
     (by simp [s0]) (fun r hr=>by simp [s0];omega)).mp h1
    simp only [s0,↓reduceIte] at hy
    have hclr:=rmRuns_seq_fwd (rmRuns_clear 0 (Function.update s0 1 y))
     (rmRuns_clear 1 (Function.update (Function.update s0 1 y) 0 0))
    have hzero : Function.update (Function.update (Function.update s0 1 y) 0 0) 1 0=fun _=>0:=by
     funext x
     by_cases hx1 : x=1
     ·subst hx1;simp
     ·by_cases hx2 : x=0
      ·subst hx2;simp [hx1]
      ·simp [s0,hx1,hx2]
    exact ⟨Part.dom_iff_mem.mpr ⟨y,hy⟩,rmRuns_det h2 (hzero ▸ hclr)⟩
   ·rintro ⟨hdom,rfl⟩
    obtain ⟨y,hy⟩:=Part.dom_iff_mem.mp hdom
    refine ⟨Function.update s0 1 y,
     (compileCode_spec c₀ 0 1 2 (by decide) (by decide) (by decide) s0 _
      (by simp [s0]) (fun r hr=>by simp [s0];omega)).mpr ⟨y,by simpa [s0] using hy,rfl⟩,?_⟩
    have hclr:=rmRuns_seq_fwd (rmRuns_clear 0 (Function.update s0 1 y))
     (rmRuns_clear 1 (Function.update (Function.update s0 1 y) 0 0))
    have hzero : Function.update (Function.update (Function.update s0 1 y) 0 0) 1 0=fun _=>0:=by
     funext x
     by_cases hx1 : x=1
     ·subst hx1;simp
     ·by_cases hx2 : x=0
      ·subst hx2;simp [hx1]
      ·simp [s0,hx1,hx2]
    exact hzero ▸ hclr
  rw [progReaches_iff_rmRuns_zero hP₀_wf s0 (fun s' hs' r _=>by rw [(hP0_spec s').mp hs' |>.2])]
  constructor
  ·intro hdom;exact ⟨fun _=>0,(hP0_spec _).mpr ⟨hdom,rfl⟩⟩
  ·rintro ⟨s',hs'⟩;exact ((hP0_spec s').mp hs').1
 rcases hcomp with ⟨inst,hcb⟩
 refine ⟨fun n=>decidable_of_iff _ (hiff n).symm,hcb.of_eq fun n => ?_⟩
 by_cases h : ProgEquiv rules (Nnat n : ℤ) (M : ℤ)
 ·have h' : (c₀.eval n).Dom:=(hiff n).mpr h
  simp [h,h']
 ·have h' : ¬ (c₀.eval n).Dom:=fun hd=>h ((hiff n).mp hd)
  simp [h,h']
def artinAdj (x y : Fin 6) : Bool :=
 (x.1 == 0 && y.1 == 1) || (x.1 == 1 && y.1 == 0) ||
 (x.1 == 1 && y.1 == 2) || (x.1 == 2 && y.1 == 1) ||
 (x.1 == 2 && y.1 == 3) || (x.1 == 3 && y.1 == 2) ||
 (x.1 == 3 && y.1 == 4) || (x.1 == 4 && y.1 == 3) ||
 (x.1 == 4 && y.1 == 0) || (x.1 == 0 && y.1 == 4)
lemma artinAdj_symm (x y : Fin 6) : artinAdj x y=artinAdj y x:=by
 fin_cases x <;> fin_cases y <;> rfl
lemma artinAdj_irrefl (x : Fin 6) : artinAdj x x=false:=by
 fin_cases x <;> rfl
def coxPair (i : Fin 12) : Fin 6 :=
 ⟨i.1 / 2,by omega⟩
def coxAdj (i j : Fin 12) : Bool :=
 artinAdj (coxPair i) (coxPair j)
lemma coxAdj_symm (i j : Fin 12) : coxAdj i j=coxAdj j i :=
 artinAdj_symm _ _
lemma coxAdj_irrefl (i : Fin 12) : coxAdj i i=false :=
 artinAdj_irrefl _
def reflMat (i : Fin 12) : Matrix (Fin 12) (Fin 12) ℤ :=
 Matrix.of fun k j =>
  if k=i then
   if j=i then -1
   else if coxAdj i j then 0
   else 2
  else
   if k=j then 1 else 0
lemma reflMat_mulVec (i : Fin 12) (z : Fin 12 → ℤ) (k : Fin 12) :
  (reflMat i).mulVec z k =
   if k=i then
    -z i + 2 * ∑ j ∈ Finset.univ.filter (fun j=>j ≠ i ∧ coxAdj i j=false),z j
   else z k:=by
 simp only [Matrix.mulVec,dotProduct,reflMat,Matrix.of_apply]
 split_ifs with hki
 ·subst hki
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte,neg_mul,one_mul]
  congr 1
  rw [Finset.mul_sum]
  have hsplit : ∑ x ∈ Finset.univ.erase k,
    (if x=k then (-1 : ℤ) else if coxAdj k x=true then 0 else 2) * z x =
   ∑ x ∈ Finset.univ.erase k,if coxAdj k x=false then 2 * z x else 0:=by
   apply Finset.sum_congr rfl
   intro x hx
   have hne : x ≠ k:=Finset.ne_of_mem_erase hx
   simp only [hne,↓reduceIte]
   cases h : coxAdj k x <;> simp
  rw [hsplit,← Finset.sum_filter]
  congr 1
  ext x
  simp [Finset.mem_filter,Finset.mem_erase]
 ·rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hrest : ∑ x ∈ Finset.univ.erase k,(if k=x then (1 : ℤ) else 0) * z x=0:=by
   apply Finset.sum_eq_zero
   intro x hx
   have hne : k ≠ x:=(Finset.ne_of_mem_erase hx).symm
   simp [hne]
  simp
lemma reflMat_mul_self (i : Fin 12) : reflMat i * reflMat i=1:=by
 ext r c
 let e_c : Fin 12 → ℤ := Pi.single c (1 : ℤ)
 have hv : ((reflMat i * reflMat i).mulVec e_c) r=e_c r:=by
  rw [← Matrix.mulVec_mulVec]
  have h1:=reflMat_mulVec i ((reflMat i).mulVec e_c) r
  rw [h1]
  by_cases hri : r=i
  ·subst hri
   simp only [↓reduceIte,reflMat_mulVec]
   have hsum : ∑ j ∈ Finset.univ.filter (fun j=>j ≠ r ∧ coxAdj r j=false),
     (if j=r then -e_c r +
       2 * ∑ j' ∈ Finset.univ.filter (fun j'=>j' ≠ r ∧ coxAdj r j'=false),e_c j'
      else e_c j) =
     ∑ j ∈ Finset.univ.filter (fun j=>j ≠ r ∧ coxAdj r j=false),e_c j:=by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j ≠ r:=(Finset.mem_filter.mp hj).2.1
    simp [hne]
   rw [hsum];ring
  ·simp only [hri,↓reduceIte,reflMat_mulVec]
 simpa [e_c,Matrix.mulVec_single,Matrix.one_apply,Pi.single_apply] using hv
lemma reflMat_comm {i j : Fin 12} (hadj : coxAdj i j=true) :
  reflMat i * reflMat j=reflMat j * reflMat i:=by
 have hij : i ≠ j:=by
  intro h;subst h;rw [coxAdj_irrefl] at hadj;cases hadj
 ext r c
 have hv : ((reflMat i * reflMat j).mulVec (Pi.single c 1)) r =
   ((reflMat j * reflMat i).mulVec (Pi.single c 1)) r:=by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have hcomm_vec : ∀ z : Fin 12 → ℤ,
    (reflMat i).mulVec ((reflMat j).mulVec z) r =
     (reflMat j).mulVec ((reflMat i).mulVec z) r:=by
   intro z
   rw [reflMat_mulVec,reflMat_mulVec]
   by_cases hri : r=i
   ·subst hri
    have hrj : r ≠ j:=hij
    simp only [↓reduceIte,hrj,reflMat_mulVec]
    congr 1
    ·congr 1
     apply Finset.sum_congr rfl
     intro x hx
     have hxj : x ≠ j:=by
      intro h;subst h
      have:=(Finset.mem_filter.mp hx).2.2
      rw [hadj] at this;cases this
     simp [hxj]
   ·by_cases hrj : r=j
    ·subst hrj
     simp only [hri,↓reduceIte,reflMat_mulVec]
     congr 1
     ·congr 1
      apply Finset.sum_congr rfl
      intro x hx
      have hxi : x ≠ i:=by
       intro h;subst h
       have:=(Finset.mem_filter.mp hx).2.2
       rw [coxAdj_symm,hadj] at this;cases this
      simp [hxi]
    ·simp [hri,hrj,reflMat_mulVec]
  exact hcomm_vec (Pi.single c 1)
 simpa [Matrix.mulVec_single] using hv
def reflGL (i : Fin 12) : IntegralGL 12 :=
 ⟨reflMat i,reflMat i,reflMat_mul_self i,reflMat_mul_self i⟩
lemma reflGL_mul_self (i : Fin 12) : reflGL i * reflGL i=1:=by
 apply Units.ext;exact reflMat_mul_self i
lemma reflGL_comm {i j : Fin 12} (hadj : coxAdj i j=true) :
  reflGL i * reflGL j=reflGL j * reflGL i:=by
 apply Units.ext;exact reflMat_comm hadj
def evalCox (w : List (Fin 12)) : IntegralGL 12 :=
 (w.map reflGL).prod
lemma evalCox_nil : evalCox []=1:=rfl
lemma evalCox_cons (i : Fin 12) (w : List (Fin 12)) :
  evalCox (i :: w)=reflGL i * evalCox w:=rfl
lemma evalCox_append (u v : List (Fin 12)) :
  evalCox (u ++ v)=evalCox u * evalCox v:=by
 simp [evalCox]
def CoxLeftDescent (w : List (Fin 12)) (i : Fin 12) : Prop :=
 ∃ pref suff : List (Fin 12),w=pref ++ i :: suff ∧ ∀ x ∈ pref,coxAdj i x=true
def CoxReduced : List (Fin 12) → Prop
 | []=>True
 | i :: rest=>¬ CoxLeftDescent rest i ∧ CoxReduced rest
lemma coxReduced_cone (w' : List (Fin 12)) (m : Fin 12) (hred : CoxReduced (w' ++ [m])) :
  let u:=(evalCox w').val.mulVec (Pi.single m 1)
  (∀ k,0 ≤ u k) ∧ 1 ≤ u m ∧
   (∀ k,¬ CoxLeftDescent (w' ++ [m]) k →
    u k ≤ ∑ j ∈ Finset.univ.filter (fun j=>j ≠ k ∧ coxAdj k j=false),u j):=by
 induction w' with
 | nil =>
  intro u
  have hu : u=Pi.single m (1 : ℤ):=by
   change (1 : Matrix (Fin 12) (Fin 12) ℤ).mulVec (Pi.single m (1 : ℤ))=Pi.single m (1 : ℤ)
   exact Matrix.one_mulVec _
  rw [hu]
  refine ⟨fun k=>by by_cases hkm : k=m <;> simp [hkm],
   by simp,?_⟩
  intro k hk
  have hkm : k ≠ m:=by
   intro heq;subst heq
   exact hk ⟨[],[],rfl,fun _ h=>by cases h⟩
  simp only [Pi.single_apply,hkm,↓reduceIte]
  exact Finset.sum_nonneg fun j _=>by by_cases hjm : j=m <;> simp [hjm]
 | cons i rest ih =>
  intro u
  simp only [List.cons_append,CoxReduced] at hred
  rcases hred with ⟨hndes,hred_rest⟩
  obtain ⟨hnonneg,hm_ge,hcone⟩:=ih hred_rest
  set v:=(evalCox rest).val.mulVec (Pi.single m 1)
  have hu_eq : u=(reflMat i).mulVec v:=by
   change (reflMat i * (evalCox rest).val).mulVec (Pi.single m 1)=_
   rw [← Matrix.mulVec_mulVec]
  set S_i:=∑ j ∈ Finset.univ.filter (fun j=>j ≠ i ∧ coxAdj i j=false),v j
  have hvi_le : v i ≤ S_i:=hcone i hndes
  have hu_i : u i = -v i + 2 * S_i:=by
   rw [hu_eq,reflMat_mulVec];simp [S_i]
  have hu_ne : ∀ k,k ≠ i → u k=v k:=fun k hk=>by
   rw [hu_eq,reflMat_mulVec];simp [hk]
  have hu_ge_v : ∀ k,v k ≤ u k:=by
   intro k
   by_cases hki : k=i
   ·subst hki;omega
   ·rw [hu_ne k hki]
  have hu_nonneg : ∀ k,0 ≤ u k:=fun k=>le_trans (hnonneg k) (hu_ge_v k)
  refine ⟨hu_nonneg,le_trans hm_ge (hu_ge_v m),?_⟩
  intro k hk
  have hki : k ≠ i:=by
   intro heq;subst heq
   exact hk ⟨[],rest ++ [m],rfl,fun _ h=>by cases h⟩
  rw [hu_ne k hki]
  by_cases hadj : coxAdj i k=true
  ·have hk_rest : ¬ CoxLeftDescent (rest ++ [m]) k:=by
    rintro ⟨pref,suff,heq,hcomm⟩
    apply hk
    refine ⟨i :: pref,suff,by simp [heq],?_⟩
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    ·rw [coxAdj_symm];exact hadj
    ·exact hcomm x hx'
   exact le_trans (hcone k hk_rest) (Finset.sum_le_sum fun j _=>hu_ge_v j)
  ·have hadj_f : coxAdj i k=false:=by cases h : coxAdj i k <;> simp_all
   have hadj_kf : coxAdj k i=false:=by rw [coxAdj_symm];exact hadj_f
   have hi_mem : i ∈ Finset.univ.filter (fun j=>j ≠ k ∧ coxAdj k j=false):=by
    simp [hki.symm,hadj_kf]
   have hk_mem : k ∈ Finset.univ.filter (fun j=>j ≠ i ∧ coxAdj i j=false):=by
    simp [hki,hadj_f]
   have h1 : v k ≤ S_i :=
    Finset.single_le_sum (fun j _=>hnonneg j) hk_mem
   have h2 : S_i ≤ u i:=by omega
   have h3 : u i ≤ ∑ j ∈ Finset.univ.filter (fun j=>j ≠ k ∧ coxAdj k j=false),u j :=
    Finset.single_le_sum (fun j _=>hu_nonneg j) hi_mem
   exact le_trans (le_trans h1 h2) h3
theorem evalCox_ne_one_of_coxReduced {w : List (Fin 12)} (hred : CoxReduced w) (hne : w ≠ []) :
  evalCox w ≠ 1:=by
 rcases (List.eq_nil_or_concat w).resolve_left hne with ⟨w',m,hwm⟩
 rw [List.concat_eq_append] at hwm
 subst hwm
 obtain ⟨_,hm_ge,_⟩:=coxReduced_cone w' m hred
 intro heq
 have hv:=congrArg (fun (M : IntegralGL 12)=>M.val.mulVec (Pi.single m (1 : ℤ)) m) heq
 have hrm : (reflMat m).mulVec (Pi.single m (1 : ℤ)) = -Pi.single m (1 : ℤ):=by
  funext k
  rw [reflMat_mulVec]
  by_cases hkm : k=m
  ·subst hkm
   have hsum : ∑ j ∈ Finset.univ.filter (fun j=>j ≠ k ∧ coxAdj k j=false),
     Pi.single k (1 : ℤ) j=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    simp [(Finset.mem_filter.mp hj).2.1]
   simp [hsum]
  ·simp [hkm]
 have hlhs : (evalCox (w' ++ [m])).val.mulVec (Pi.single m (1 : ℤ)) m =
   -((evalCox w').val.mulVec (Pi.single m (1 : ℤ)) m):=by
  rw [evalCox_append]
  change ((evalCox w').val * (reflMat m * 1)).mulVec (Pi.single m (1 : ℤ)) m=_
  rw [mul_one,← Matrix.mulVec_mulVec,hrm,Matrix.mulVec_neg,Pi.neg_apply]
 rw [hlhs] at hv
 simp only [Units.val_one,Matrix.one_mulVec,Pi.single_eq_same] at hv
 omega
abbrev ArtinGen:=Fin 6
abbrev ArtinLit:=ArtinGen × Bool
def genA : ArtinGen:=⟨0,by decide⟩
def genB : ArtinGen:=⟨1,by decide⟩
def genC : ArtinGen:=⟨2,by decide⟩
def genD : ArtinGen:=⟨3,by decide⟩
def genE : ArtinGen:=⟨4,by decide⟩
def genV : ArtinGen:=⟨5,by decide⟩
def litInv (l : ArtinLit) : ArtinLit:=(l.1,!l.2)
@[simp] lemma litInv_inv (l : ArtinLit) : litInv (litInv l)=l:=by
 rcases l with ⟨g,b⟩;simp [litInv]
@[simp] lemma litInv_fst (l : ArtinLit) : (litInv l).1=l.1:=rfl
lemma litInv_ne_self (l : ArtinLit) : litInv l ≠ l:=by
 rcases l with ⟨g,b⟩;cases b <;> simp [litInv]
def wordInv (w : List ArtinLit) : List ArtinLit :=
 (w.map litInv).reverse
lemma wordInv_nil : wordInv []=[]:=rfl
lemma wordInv_cons (l : ArtinLit) (w : List ArtinLit) :
  wordInv (l :: w)=wordInv w ++ [litInv l]:=by
 simp [wordInv]
lemma wordInv_append (u v : List ArtinLit) :
  wordInv (u ++ v)=wordInv v ++ wordInv u:=by
 simp [wordInv]
lemma wordInv_length (w : List ArtinLit) : (wordInv w).length=w.length:=by
 simp [wordInv]
def expandLit (l : ArtinLit) : List (Fin 12) :=
 let s0 : Fin 12:=⟨2 * l.1.1,by omega⟩
 let s1 : Fin 12:=⟨2 * l.1.1 + 1,by omega⟩
 if l.2 then [s0,s1] else [s1,s0]
def expandWord (w : List ArtinLit) : List (Fin 12) :=
 w.flatMap expandLit
def artinGenGL (g : ArtinGen) : IntegralGL 12 :=
 reflGL ⟨2 * g.1,by omega⟩ * reflGL ⟨2 * g.1 + 1,by omega⟩
def evalLit (l : ArtinLit) : IntegralGL 12 :=
 if l.2 then artinGenGL l.1 else (artinGenGL l.1)⁻¹
lemma evalLit_eq_evalCox (l : ArtinLit) : evalLit l=evalCox (expandLit l):=by
 rcases l with ⟨g,b⟩
 cases b
 ·simp only [evalLit,expandLit,Bool.false_eq_true,↓reduceIte,evalCox,List.map_cons,
   List.map_nil,List.prod_cons,List.prod_nil,mul_one,artinGenGL]
  symm
  apply eq_inv_of_mul_eq_one_left
  calc reflGL ⟨2 * g.1 + 1,by omega⟩ * reflGL ⟨2 * g.1,by omega⟩ *
     (reflGL ⟨2 * g.1,by omega⟩ * reflGL ⟨2 * g.1 + 1,by omega⟩)
    = reflGL ⟨2 * g.1 + 1,by omega⟩ *
      (reflGL ⟨2 * g.1,by omega⟩ * reflGL ⟨2 * g.1,by omega⟩) *
      reflGL ⟨2 * g.1 + 1,by omega⟩:=by group
   _ = reflGL ⟨2 * g.1 + 1,by omega⟩ * 1 * reflGL ⟨2 * g.1 + 1,by omega⟩:=by
      rw [reflGL_mul_self]
   _ = reflGL ⟨2 * g.1 + 1,by omega⟩ * reflGL ⟨2 * g.1 + 1,by omega⟩:=by simp
   _ = 1:=reflGL_mul_self _
 ·simp [evalLit,expandLit,evalCox,artinGenGL]
def evalArtin (w : List ArtinLit) : IntegralGL 12 :=
 (w.map evalLit).prod
lemma evalArtin_nil : evalArtin []=1:=rfl
lemma evalArtin_cons (l : ArtinLit) (w : List ArtinLit) :
  evalArtin (l :: w)=evalLit l * evalArtin w:=rfl
lemma evalArtin_append (u v : List ArtinLit) :
  evalArtin (u ++ v)=evalArtin u * evalArtin v:=by
 simp [evalArtin]
lemma evalLit_litInv (l : ArtinLit) : evalLit (litInv l)=(evalLit l)⁻¹ := by
 rcases l with ⟨g,b⟩;cases b <;> simp [evalLit,litInv]
lemma evalArtin_wordInv (w : List ArtinLit) : evalArtin (wordInv w)=(evalArtin w)⁻¹ := by
 induction w with
 | nil=>simp [wordInv,evalArtin]
 | cons l ws ih =>
  rw [wordInv_cons,evalArtin_append,ih]
  conv_rhs=>rw [evalArtin_cons,mul_inv_rev]
  simp [evalArtin,evalLit_litInv]
lemma evalArtin_eq_evalCox (w : List ArtinLit) : evalArtin w=evalCox (expandWord w):=by
 induction w with
 | nil=>rfl
 | cons l ws ih =>
  rw [evalArtin_cons,evalLit_eq_evalCox,ih]
  simp [expandWord,evalCox_append]
lemma evalLit_comm {l₁ l₂ : ArtinLit} (hadj : artinAdj l₁.1 l₂.1=true) :
  evalLit l₁ * evalLit l₂ = evalLit l₂ * evalLit l₁ := by
 have hgen : artinGenGL l₁.1 * artinGenGL l₂.1=artinGenGL l₂.1 * artinGenGL l₁.1:=by
  set a0 : Fin 12:=⟨2 * l₁.1.1,by omega⟩
  set a1 : Fin 12:=⟨2 * l₁.1.1 + 1,by omega⟩
  set b0 : Fin 12:=⟨2 * l₂.1.1,by omega⟩
  set b1 : Fin 12:=⟨2 * l₂.1.1 + 1,by omega⟩
  have h00 : coxAdj a0 b0=true:=by simp [coxAdj,coxPair,a0,b0,hadj]
  have h01 : coxAdj a0 b1=true:=by
   simp [coxAdj,coxPair,a0,b1,show (2 * l₂.1.1 + 1) / 2=l₂.1.1 by omega,hadj]
  have h10 : coxAdj a1 b0=true:=by
   simp [coxAdj,coxPair,a1,b0,show (2 * l₁.1.1 + 1) / 2=l₁.1.1 by omega,hadj]
  have h11 : coxAdj a1 b1=true:=by
   simp [coxAdj,coxPair,a1,b1,show (2 * l₁.1.1 + 1) / 2=l₁.1.1 by omega,
    show (2 * l₂.1.1 + 1) / 2=l₂.1.1 by omega,hadj]
  change (reflGL a0 * reflGL a1) * (reflGL b0 * reflGL b1) =
   (reflGL b0 * reflGL b1) * (reflGL a0 * reflGL a1)
  calc reflGL a0 * reflGL a1 * (reflGL b0 * reflGL b1)
    = reflGL a0 * (reflGL a1 * reflGL b0) * reflGL b1:=by group
   _ = reflGL a0 * (reflGL b0 * reflGL a1) * reflGL b1:=by rw [reflGL_comm h10]
   _ = (reflGL a0 * reflGL b0) * (reflGL a1 * reflGL b1):=by group
   _ = (reflGL b0 * reflGL a0) * (reflGL b1 * reflGL a1):=by
      rw [reflGL_comm h00,reflGL_comm h11]
   _ = reflGL b0 * (reflGL a0 * reflGL b1) * reflGL a1:=by group
   _ = reflGL b0 * (reflGL b1 * reflGL a0) * reflGL a1:=by rw [reflGL_comm h01]
   _ = reflGL b0 * reflGL b1 * (reflGL a0 * reflGL a1):=by group
 rcases l₁ with ⟨g₁,b₁⟩
 rcases l₂ with ⟨g₂,b₂⟩
 have h1 : Commute (artinGenGL g₁) (artinGenGL g₂):=hgen
 cases b₁ <;> cases b₂
 ·simpa [evalLit] using h1.inv_left.inv_right.eq
 ·simpa [evalLit] using h1.inv_left.eq
 ·simpa [evalLit] using h1.inv_right.eq
 ·simpa [evalLit] using h1.eq
def ArtinLeftCancel (w : List ArtinLit) (l : ArtinLit) : Prop :=
 ∃ pref suff : List ArtinLit,w=pref ++ litInv l :: suff ∧ ∀ x ∈ pref,artinAdj l.1 x.1=true
def ArtinReduced : List ArtinLit → Prop
 | []=>True
 | l :: rest=>¬ ArtinLeftCancel rest l ∧ ArtinReduced rest
lemma coxLeftDescent_expandWord {w : List ArtinLit} {g : ArtinGen} {b : Bool}
  (h : CoxLeftDescent (expandWord w)
   (if b then ⟨2 * g.1 + 1,by omega⟩ else ⟨2 * g.1,by omega⟩)) :
  ArtinLeftCancel w (g,b):=by
 induction w with
 | nil =>
  rcases h with ⟨pref,suff,heq,_⟩
  cases pref <;> simp [expandWord] at heq
 | cons x xs ih =>
  set tgt : Fin 12:=if b then ⟨2 * g.1 + 1,by omega⟩ else ⟨2 * g.1,by omega⟩
  have htgt_pair : coxPair tgt=g:=by
   cases b <;> (ext;simp [tgt,coxPair];try omega)
  rcases h with ⟨pref,suff,heq,hcomm⟩
  have hexp : expandWord (x :: xs)=expandLit x ++ expandWord xs:=rfl
  rw [hexp] at heq
  cases pref with
  | nil =>
   simp only [List.nil_append] at heq
   rcases x with ⟨gx,bx⟩
   cases bx <;> cases b <;> simp only [expandLit,Bool.false_eq_true,↓reduceIte,
    List.cons_append,List.nil_append,List.cons.injEq,Fin.mk.injEq,tgt] at heq
   ·omega
   ·have hgx : gx=g:=Fin.ext (by omega)
    subst hgx
    exact ⟨[],xs,rfl,fun _ hm=>by cases hm⟩
   ·have hgx : gx=g:=Fin.ext (by omega)
    subst hgx
    exact ⟨[],xs,rfl,fun _ hm=>by cases hm⟩
   ·omega
  | cons p0 pref1 =>
   cases pref1 with
   | nil =>
    simp only [List.cons_append,List.nil_append] at heq
    rcases x with ⟨gx,bx⟩
    cases bx <;> simp only [expandLit,Bool.false_eq_true,↓reduceIte,
     List.cons_append,List.nil_append,List.cons.injEq] at heq
    ·rcases heq with ⟨hp0,htgt_eq,_⟩
     have hpair : coxPair p0=coxPair tgt:=by
      rw [← hp0,← htgt_eq];ext;simp [coxPair];omega
     have hbad:=hcomm p0 (List.mem_cons_self ..)
     rw [coxAdj,hpair,artinAdj_irrefl] at hbad;cases hbad
    ·rcases heq with ⟨hp0,htgt_eq,_⟩
     have hpair : coxPair p0=coxPair tgt:=by
      rw [← hp0,← htgt_eq];ext;simp [coxPair];omega
     have hbad:=hcomm p0 (List.mem_cons_self ..)
     rw [coxAdj,hpair,artinAdj_irrefl] at hbad;cases hbad
   | cons p1 pref2 =>
    rcases x with ⟨gx,bx⟩
    have hx_adj : artinAdj g gx=true:=by
     have hp0_mem : p0 ∈ p0 :: p1 :: pref2:=List.mem_cons_self ..
     have hc0:=hcomm p0 hp0_mem
     have hp0_pair : coxPair p0=gx:=by
      cases bx <;> simp only [expandLit,Bool.false_eq_true,↓reduceIte,
       List.cons_append,List.nil_append,List.cons.injEq] at heq
      ·rcases heq with ⟨hp0,_,_⟩
       rw [← hp0];ext;simp [coxPair];omega
      ·rcases heq with ⟨hp0,_,_⟩
       rw [← hp0];ext;simp [coxPair]
     simpa [coxAdj,htgt_pair,hp0_pair] using hc0
    have hxs : expandWord xs=pref2 ++ tgt :: suff:=by
     cases bx <;> simp only [expandLit,Bool.false_eq_true,↓reduceIte,
      List.cons_append,List.nil_append,List.cons.injEq] at heq
     ·exact heq.2.2
     ·exact heq.2.2
    have hih:=ih ⟨pref2,suff,hxs,fun z hz =>
     hcomm z (List.mem_cons_of_mem p0 (List.mem_cons_of_mem p1 hz))⟩
    rcases hih with ⟨apref,asuff,haeq,hacomm⟩
    refine ⟨(gx,bx) :: apref,asuff,by rw [List.cons_append,← haeq],?_⟩
    intro z hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz'
    ·exact hx_adj
    ·exact hacomm z hz'
lemma coxReduced_expandWord {w : List ArtinLit} (h : ArtinReduced w) :
  CoxReduced (expandWord w):=by
 induction w with
 | nil=>trivial
 | cons l rest ih =>
  rcases l with ⟨g,b⟩
  rcases h with ⟨hnc,hred⟩
  have ih':=ih hred
  set s0 : Fin 12:=⟨2 * g.1,by omega⟩
  set s1 : Fin 12:=⟨2 * g.1 + 1,by omega⟩
  have hns01 : coxAdj s0 s1=false:=by
   simp [coxAdj,coxPair,s0,s1,show (2 * g.1 + 1) / 2=g.1 by omega,artinAdj_irrefl]
  have hns10 : coxAdj s1 s0=false:=by rw [coxAdj_symm];exact hns01
  have hne01 : s0 ≠ s1:=by intro heq;have:=congrArg Fin.val heq;simp [s0,s1] at this
  cases b
  ·change CoxReduced (s1 :: s0 :: expandWord rest)
   refine ⟨?_,?_,ih'⟩
   ·rintro ⟨pref,suff,heq,hcomm⟩
    cases pref with
    | nil=>simp only [List.nil_append,List.cons.injEq] at heq;exact hne01 heq.1
    | cons p0 pref' =>
     simp only [List.cons_append,List.cons.injEq] at heq
     have hbad:=hcomm p0 (List.mem_cons_self ..)
     rw [← heq.1,hns10] at hbad;cases hbad
   ·intro hdes
    exact hnc (coxLeftDescent_expandWord (b:=false) hdes)
  ·change CoxReduced (s0 :: s1 :: expandWord rest)
   refine ⟨?_,?_,ih'⟩
   ·rintro ⟨pref,suff,heq,hcomm⟩
    cases pref with
    | nil=>simp only [List.nil_append,List.cons.injEq] at heq;exact hne01 heq.1.symm
    | cons p0 pref' =>
     simp only [List.cons_append,List.cons.injEq] at heq
     have hbad:=hcomm p0 (List.mem_cons_self ..)
     rw [← heq.1,hns01] at hbad;cases hbad
   ·intro hdes
    exact hnc (coxLeftDescent_expandWord (b:=true) hdes)
theorem evalArtin_ne_one_of_reduced {w : List ArtinLit} (hred : ArtinReduced w) (hne : w ≠ []) :
  evalArtin w ≠ 1:=by
 rw [evalArtin_eq_evalCox]
 apply evalCox_ne_one_of_coxReduced (coxReduced_expandWord hred)
 cases w with
 | nil=>exact (hne rfl).elim
 | cons l ws =>
  rcases l with ⟨g,b⟩
  cases b <;> simp [expandWord,expandLit]
def tryCancel (l : ArtinLit) : List ArtinLit → Option (List ArtinLit)
 | []=>none
 | x :: xs =>
   if x=litInv l then some xs
   else if artinAdj l.1 x.1 then (tryCancel l xs).map (x :: ·)
   else none
def artinInsert (l : ArtinLit) (w : List ArtinLit) : List ArtinLit :=
 match tryCancel l w with
 | some w'=>w'
 | none=>l :: w
def artinReduce : List ArtinLit → List ArtinLit
 | []=>[]
 | l :: rest=>artinInsert l (artinReduce rest)
lemma tryCancel_some_iff {l : ArtinLit} {w w' : List ArtinLit} :
  tryCancel l w=some w' →
   ∃ pref suff,w=pref ++ litInv l :: suff ∧ w'=pref ++ suff ∧
    ∀ x ∈ pref,artinAdj l.1 x.1=true:=by
 induction w generalizing w' with
 | nil=>intro h;simp [tryCancel] at h
 | cons x xs ih =>
  intro h
  simp only [tryCancel] at h
  split_ifs at h with h1 h2
  ·injection h with hw'
   exact ⟨[],xs,by simp [h1],hw'.symm,fun _ hm=>by cases hm⟩
  ·cases htc : tryCancel l xs with
   | none=>rw [htc] at h;cases h
   | some ys =>
    rw [htc] at h
    simp only [Option.map_some,Option.some.injEq] at h
    obtain ⟨pref,suff,hxs,hys,hcomm⟩:=ih htc
    refine ⟨x :: pref,suff,by simp [hxs],by simp [← h,hys],?_⟩
    intro z hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz'
    ·exact h2
    ·exact hcomm z hz'
lemma tryCancel_none_iff {l : ArtinLit} {w : List ArtinLit} :
  tryCancel l w=none → ¬ ArtinLeftCancel w l:=by
 induction w with
 | nil =>
  intro _ ⟨pref,suff,heq,_⟩
  cases pref <;> simp at heq
 | cons x xs ih =>
  intro h ⟨pref,suff,heq,hcomm⟩
  simp only [tryCancel] at h
  by_cases h1 : x=litInv l
  ·simp [h1] at h
  ·by_cases h2 : artinAdj l.1 x.1=true
   ·simp only [h1,↓reduceIte,h2] at h
    have htc : tryCancel l xs=none:=Option.map_eq_none_iff.mp h
    cases pref with
    | nil =>
     simp only [List.nil_append,List.cons.injEq] at heq
     exact h1 heq.1
    | cons p0 pref' =>
     simp only [List.cons_append,List.cons.injEq] at heq
     exact ih htc ⟨pref',suff,heq.2,fun z hz=>hcomm z (List.mem_cons_of_mem p0 hz)⟩
   ·cases pref with
    | nil =>
     simp only [List.nil_append,List.cons.injEq] at heq
     exact h1 heq.1
    | cons p0 pref' =>
     simp only [List.cons_append,List.cons.injEq] at heq
     have hc:=hcomm p0 (List.mem_cons_self ..)
     rw [← heq.1] at hc
     exact h2 hc
lemma evalArtin_comm_prefix {l : ArtinLit} {pref : List ArtinLit}
  (hcomm : ∀ x ∈ pref,artinAdj l.1 x.1=true) :
  evalLit l * evalArtin pref=evalArtin pref * evalLit l:=by
 induction pref with
 | nil=>simp [evalArtin]
 | cons x xs ih =>
  rw [evalArtin_cons,← mul_assoc,evalLit_comm (hcomm x (List.mem_cons_self ..)),
   mul_assoc,ih (fun z hz=>hcomm z (List.mem_cons_of_mem x hz)),← mul_assoc]
lemma evalArtin_artinInsert (l : ArtinLit) (w : List ArtinLit) :
  evalArtin (artinInsert l w)=evalLit l * evalArtin w:=by
 unfold artinInsert
 cases htc : tryCancel l w with
 | none=>rfl
 | some w' =>
  obtain ⟨pref,suff,hw,hw',hcomm⟩:=tryCancel_some_iff htc
  rw [hw,hw',evalArtin_append,evalArtin_append,evalArtin_cons,← mul_assoc,
   evalArtin_comm_prefix hcomm,mul_assoc,← mul_assoc (evalLit l),evalLit_litInv,
   mul_inv_cancel,one_mul]
lemma evalArtin_artinReduce (w : List ArtinLit) :
  evalArtin (artinReduce w)=evalArtin w:=by
 induction w with
 | nil=>rfl
 | cons l ws ih =>
  simp only [artinReduce,evalArtin_artinInsert,ih,evalArtin_cons]
lemma artinReduced_delete_comm {pref suff : List ArtinLit} {c : ArtinLit}
  (hcomm : ∀ x ∈ pref,artinAdj c.1 x.1=true)
  (hred : ArtinReduced (pref ++ c :: suff)) :
  ArtinReduced (pref ++ suff):=by
 induction pref with
 | nil=>exact hred.2
 | cons x xs ih =>
  simp only [List.cons_append,ArtinReduced] at hred ⊢
  refine ⟨?_,ih (fun z hz=>hcomm z (List.mem_cons_of_mem x hz)) hred.2⟩
  rintro ⟨p,s,heq,hpc⟩
  by_cases hlen : p.length ≤ xs.length
  ·have hp_eq : p=xs.take p.length:=by
    have:=congrArg (List.take p.length) heq
    simpa [List.take_append_of_le_length hlen] using this.symm
   have hdrop : xs.drop p.length ++ suff=litInv x :: s:=by
    have:=congrArg (List.drop p.length) heq
    simpa [List.drop_append_of_le_length hlen] using this
   cases hxs_drop : xs.drop p.length with
   | nil =>
    have hlen_eq : p.length=xs.length:=by
     have:=congrArg List.length hxs_drop;simp at this;omega
    have hp_xs : p=xs:=by rw [hp_eq,hlen_eq,List.take_length]
    rw [hxs_drop,List.nil_append] at hdrop
    have hxc : artinAdj x.1 c.1=true:=by
     rw [artinAdj_symm];exact hcomm x (List.mem_cons_self ..)
    apply hred.1
    refine ⟨xs ++ [c],s,by simp [hdrop],?_⟩
    intro z hz
    rw [List.mem_append,List.mem_singleton] at hz
    rcases hz with hzx | rfl
    ·exact hpc z (hp_xs ▸ hzx)
    ·exact hxc
   | cons y ys =>
    rw [hxs_drop,List.cons_append,List.cons.injEq] at hdrop
    rcases hdrop with ⟨rfl,hs⟩
    apply hred.1
    refine ⟨p,ys ++ c :: suff,?_,hpc⟩
    have hxs_split : xs=p ++ litInv x :: ys:=by
     rw [hp_eq,← hxs_drop,List.take_append_drop]
    rw [hxs_split];simp
  ·have hlt : xs.length < p.length:=Nat.lt_of_not_ge hlen
   have hxs_pre : xs=p.take xs.length:=by
    have:=congrArg (List.take xs.length) heq
    simpa [List.take_append_of_le_length (Nat.le_of_lt hlt)] using this
   have hsuff_eq : suff=p.drop xs.length ++ litInv x :: s:=by
    have:=congrArg (List.drop xs.length) heq
    simpa [List.drop_append_of_le_length (Nat.le_of_lt hlt)] using this
   have hxc : artinAdj x.1 c.1=true:=by
    rw [artinAdj_symm];exact hcomm x (List.mem_cons_self ..)
   apply hred.1
   refine ⟨xs ++ c :: p.drop xs.length,s,?_,?_⟩
   ·rw [hsuff_eq];simp
   ·intro z hz
    simp only [List.mem_append,List.mem_cons] at hz
    rcases hz with hzx | rfl | hzd
    ·rw [hxs_pre] at hzx
     exact hpc z (List.mem_of_mem_take hzx)
    ·exact hxc
    ·exact hpc z (List.mem_of_mem_drop hzd)
lemma artinReduced_artinInsert {l : ArtinLit} {w : List ArtinLit} (hred : ArtinReduced w) :
  ArtinReduced (artinInsert l w):=by
 unfold artinInsert
 cases htc : tryCancel l w with
 | none=>exact ⟨tryCancel_none_iff htc,hred⟩
 | some w' =>
  obtain ⟨pref,suff,hw,hw',hcomm⟩:=tryCancel_some_iff htc
  rw [hw] at hred
  rw [hw']
  exact artinReduced_delete_comm (fun x hx=>by simpa [litInv] using hcomm x hx) hred
lemma artinReduced_artinReduce (w : List ArtinLit) : ArtinReduced (artinReduce w):=by
 induction w with
 | nil=>trivial
 | cons l ws ih=>exact artinReduced_artinInsert ih
lemma artinReduce_of_reduced {w : List ArtinLit} (hred : ArtinReduced w) :
  artinReduce w=w:=by
 induction w with
 | nil=>rfl
 | cons l ws ih =>
  rcases hred with ⟨hnc,hred'⟩
  simp only [artinReduce,ih hred',artinInsert]
  cases htc : tryCancel l ws with
  | none=>rfl
  | some w' =>
   obtain ⟨pref,suff,hws,_,hcomm⟩:=tryCancel_some_iff htc
   exact (hnc ⟨pref,suff,hws,hcomm⟩).elim
lemma artinReduce_eq_nil_iff {w : List ArtinLit} :
  artinReduce w=[] ↔ evalArtin w=1:=by
 constructor
 ·intro h;rw [← evalArtin_artinReduce,h];rfl
 ·intro h
  by_contra hne
  exact evalArtin_ne_one_of_reduced (artinReduced_artinReduce w) hne
   (by rw [evalArtin_artinReduce];exact h)
lemma artinInsert_length_ge (l : ArtinLit) (w : List ArtinLit) :
  w.length ≤ (artinInsert l w).length + 1:=by
 unfold artinInsert
 cases htc : tryCancel l w with
 | none=>simp;omega
 | some w' =>
  obtain ⟨pref,suff,hw,hw',_⟩:=tryCancel_some_iff htc
  rw [hw,hw'];simp;omega
lemma artinReduce_append_length_ge (u v : List ArtinLit) :
  (artinReduce v).length ≤ (artinReduce (u ++ v)).length + u.length:=by
 induction u with
 | nil=>simp
 | cons l us ih =>
  simp only [List.cons_append,artinReduce,List.length_cons]
  have h1:=artinInsert_length_ge l (artinReduce (us ++ v))
  omega
inductive ArtinStep : List ArtinLit → List ArtinLit → Prop
 | swap (u v : List ArtinLit) (x y : ArtinLit) (h : artinAdj x.1 y.1=true) :
   ArtinStep (u ++ x :: y :: v) (u ++ y :: x :: v)
 | cancel (u v : List ArtinLit) (l : ArtinLit) :
   ArtinStep (u ++ l :: litInv l :: v) (u ++ v)
abbrev ArtinReduces:=Relation.ReflTransGen ArtinStep
inductive ArtinSwapStep : List ArtinLit → List ArtinLit → Prop
 | swap (u v : List ArtinLit) (x y : ArtinLit) (h : artinAdj x.1 y.1=true) :
   ArtinSwapStep (u ++ x :: y :: v) (u ++ y :: x :: v)
abbrev ArtinSwapEquiv:=Relation.ReflTransGen ArtinSwapStep
lemma artinSwapEquiv_cons {l : ArtinLit} {u v : List ArtinLit} (h : ArtinSwapEquiv u v) :
  ArtinSwapEquiv (l :: u) (l :: v):=by
 induction h with
 | refl=>exact Relation.ReflTransGen.refl
 | tail _ hst ih =>
  apply Relation.ReflTransGen.tail ih
  cases hst with
  | swap a b x y hadj =>
   exact ArtinSwapStep.swap (l :: a) b x y hadj
lemma artinSwapEquiv_perm {u v : List ArtinLit} (h : ArtinSwapEquiv u v) : u.Perm v:=by
 induction h with
 | refl=>exact List.Perm.refl _
 | tail _ hst ih =>
  apply List.Perm.trans ih
  cases hst with
  | swap a b x y _ =>
   exact List.Perm.append_left a (List.Perm.swap y x b)
lemma artinSwapEquiv_move_left {l : ArtinLit} {pref suff : List ArtinLit}
  (hcomm : ∀ x ∈ pref,artinAdj l.1 x.1=true) :
  ArtinSwapEquiv (pref ++ l :: suff) (l :: pref ++ suff):=by
 induction pref with
 | nil=>exact Relation.ReflTransGen.refl
 | cons x xs ih =>
  have h1 : ArtinSwapEquiv (x :: (xs ++ l :: suff)) (x :: (l :: xs ++ suff)) :=
   artinSwapEquiv_cons (ih (fun z hz=>hcomm z (List.mem_cons_of_mem x hz)))
  have h2 : ArtinSwapStep ([] ++ x :: l :: (xs ++ suff)) ([] ++ l :: x :: (xs ++ suff)) :=
   ArtinSwapStep.swap [] (xs ++ suff) x l (by rw [artinAdj_symm];exact hcomm x (List.mem_cons_self ..))
  exact Relation.ReflTransGen.tail h1 h2
lemma artinReduces_cons {l : ArtinLit} {u v : List ArtinLit} (h : ArtinReduces u v) :
  ArtinReduces (l :: u) (l :: v):=by
 induction h with
 | refl=>exact Relation.ReflTransGen.refl
 | tail _ hst ih =>
  apply Relation.ReflTransGen.tail ih
  cases hst with
  | swap a b x y hadj=>exact ArtinStep.swap (l :: a) b x y hadj
  | cancel a b x=>exact ArtinStep.cancel (l :: a) b x
lemma artinReduces_artinInsert (l : ArtinLit) (w : List ArtinLit) :
  ArtinReduces (l :: w) (artinInsert l w):=by
 unfold artinInsert
 cases htc : tryCancel l w with
 | none=>exact Relation.ReflTransGen.refl
 | some w' =>
  obtain ⟨pref,suff,hw,hw',hcomm⟩:=tryCancel_some_iff htc
  rw [hw,hw']
  have hmove : ArtinReduces (l :: (pref ++ litInv l :: suff)) (pref ++ l :: litInv l :: suff):=by
   clear hw hw' htc
   induction pref with
   | nil=>exact Relation.ReflTransGen.refl
   | cons x xs ih =>
    have hstep : ArtinStep ([] ++ l :: x :: (xs ++ litInv l :: suff))
      ([] ++ x :: l :: (xs ++ litInv l :: suff)) :=
     ArtinStep.swap [] (xs ++ litInv l :: suff) l x (hcomm x (List.mem_cons_self ..))
    exact Relation.ReflTransGen.head hstep
     (artinReduces_cons (ih (fun z hz=>hcomm z (List.mem_cons_of_mem x hz))))
  exact Relation.ReflTransGen.tail hmove (ArtinStep.cancel pref suff l)
lemma artinReduces_artinReduce (w : List ArtinLit) :
  ArtinReduces w (artinReduce w):=by
 induction w with
 | nil=>exact Relation.ReflTransGen.refl
 | cons l ws ih =>
  exact Relation.ReflTransGen.trans (artinReduces_cons ih)
   (artinReduces_artinInsert l (artinReduce ws))
theorem artinSwapEquiv_of_eval_eq {u v : List ArtinLit}
  (hu : ArtinReduced u) (hv : ArtinReduced v) (heq : evalArtin u=evalArtin v) :
  ArtinSwapEquiv u v:=by
 have hlen_eq : ∀ {a b : List ArtinLit},
   ArtinReduced a → ArtinReduced b → evalArtin a=evalArtin b → a.length=b.length:=by
  intro a b ha hb hab
  have h1 : b.length ≤ a.length:=by
   have hzero : artinReduce (wordInv a ++ b)=[]:=by
    rw [artinReduce_eq_nil_iff,evalArtin_append,evalArtin_wordInv,hab,inv_mul_cancel]
   have hge:=artinReduce_append_length_ge (wordInv a) b
   rw [artinReduce_of_reduced hb,hzero,List.length_nil,Nat.zero_add,wordInv_length] at hge
   exact hge
  have h2 : a.length ≤ b.length:=by
   have hzero : artinReduce (wordInv b ++ a)=[]:=by
    rw [artinReduce_eq_nil_iff,evalArtin_append,evalArtin_wordInv,hab,inv_mul_cancel]
   have hge:=artinReduce_append_length_ge (wordInv b) a
   rw [artinReduce_of_reduced ha,hzero,List.length_nil,Nat.zero_add,wordInv_length] at hge
   exact hge
  omega
 induction u generalizing v with
 | nil =>
  have hv_len : v.length=0:=(hlen_eq hu hv heq).symm
  cases v with
  | nil=>exact Relation.ReflTransGen.refl
  | cons _ _=>simp at hv_len
 | cons l u' ih =>
  have hv_len : v.length=u'.length + 1:=(hlen_eq hu hv heq).symm
  rcases hu with ⟨_,hu'⟩
  set v':=artinInsert (litInv l) v
  have hv'_red : ArtinReduced v':=artinReduced_artinInsert hv
  have hv'_eval : evalArtin u'=evalArtin v':=by
   rw [evalArtin_artinInsert,evalLit_litInv,← heq,evalArtin_cons,inv_mul_cancel_left]
  have hv'_len : v'.length=u'.length:=(hlen_eq hu' hv'_red hv'_eval).symm
  cases htc : tryCancel (litInv l) v with
  | none =>
   have : v'=litInv l :: v:=by simp [v',artinInsert,htc]
   rw [this,List.length_cons] at hv'_len
   omega
  | some v'' =>
   have hv'_eq : v'=v'':=by simp [v',artinInsert,htc]
   obtain ⟨pref,suff,hv_split,hv''_split,hcomm⟩:=tryCancel_some_iff htc
   simp only [litInv_inv,litInv_fst] at hv_split hcomm
   have hih : ArtinSwapEquiv u' v'':=ih hu' (hv'_eq ▸ hv'_red) (hv'_eq ▸ hv'_eval)
   have h1 : ArtinSwapEquiv (l :: u') (l :: (pref ++ suff)) :=
    artinSwapEquiv_cons (hv''_split ▸ hih)
   have h2 : ArtinSwapEquiv (l :: (pref ++ suff)) (pref ++ l :: suff):=by
    have hback:=artinSwapEquiv_move_left (l:=l) (pref:=pref) (suff:=suff) hcomm
    have hsymm : ∀ {a b : List ArtinLit},ArtinSwapEquiv a b → ArtinSwapEquiv b a:=by
     intro a b hab
     induction hab with
     | refl=>exact Relation.ReflTransGen.refl
     | tail _ hst ihs =>
      cases hst with
      | swap p q x y hadj =>
       exact Relation.ReflTransGen.head
        (ArtinSwapStep.swap p q y x (by rw [artinAdj_symm];exact hadj)) ihs
    exact hsymm hback
   rw [hv_split]
   exact Relation.ReflTransGen.trans h1 h2
lemma artinSwapEquiv_eq_of_no_adj {u v : List ArtinLit}
  (hno : ∀ x ∈ u,∀ y ∈ u,artinAdj x.1 y.1=false)
  (heq : ArtinSwapEquiv u v) : u=v:=by
 induction heq with
 | refl=>rfl
 | @tail b c h_ub hst ih =>
  subst ih
  cases hst with
  | swap p q x y hadj =>
   have hx : x ∈ p ++ x :: y :: q:=by simp
   have hy : y ∈ p ++ x :: y :: q:=by simp
   rw [hno x hx y hy] at hadj
   cases hadj
theorem artinReduce_eq_of_AD_word {w w_ad : List ArtinLit}
  (hAD : ∀ l ∈ w_ad,l.1=genA ∨ l.1=genD)
  (hred : ArtinReduced w_ad)
  (heq : evalArtin w=evalArtin w_ad) :
  artinReduce w=w_ad:=by
 have hsw:=artinSwapEquiv_of_eval_eq hred (artinReduced_artinReduce w)
  (heq.symm.trans (evalArtin_artinReduce w).symm)
 have hno : ∀ x ∈ w_ad,∀ y ∈ w_ad,artinAdj x.1 y.1=false:=by
  intro x hx y hy
  rcases hAD x hx with hx' | hx' <;> rcases hAD y hy with hy' | hy' <;>
   simp [hx',hy',genA,genD,artinAdj]
 exact (artinSwapEquiv_eq_of_no_adj hno hsw).symm
lemma evalArtin_mem_closure_iff {S : Set ArtinGen} {w : List ArtinLit} (hred : ArtinReduced w) :
  evalArtin w ∈ Subgroup.closure (artinGenGL '' S) ↔ ∀ l ∈ w,l.1 ∈ S:=by
 constructor
 ·intro hmem
  have hex : ∃ wS : List ArtinLit,(∀ l ∈ wS,l.1 ∈ S) ∧ evalArtin wS=evalArtin w:=by
   refine Subgroup.closure_induction (p:=fun x _ =>
    ∃ wS : List ArtinLit,(∀ l ∈ wS,l.1 ∈ S) ∧ evalArtin wS=x) ?_ ?_ ?_ ?_ hmem
   ·rintro _ ⟨g,hg,rfl⟩
    exact ⟨[(g,true)],by simp [hg],by simp [evalArtin,evalLit]⟩
   ·exact ⟨[],by simp,rfl⟩
   ·rintro x y _ _ ⟨wx,hwx,rfl⟩ ⟨wy,hwy,rfl⟩
    exact ⟨wx ++ wy,fun l hl=>(List.mem_append.mp hl).elim (hwx l) (hwy l),
     by rw [evalArtin_append]⟩
   ·rintro x _ ⟨wx,hwx,rfl⟩
    exact ⟨wordInv wx,fun l hl=>by
      simp only [wordInv,List.mem_reverse,List.mem_map] at hl
      rcases hl with ⟨l0,hl0,rfl⟩
      exact hwx l0 hl0,
     evalArtin_wordInv wx⟩
  rcases hex with ⟨wS,hwS,heq⟩
  have hsub : ∀ l ∈ artinReduce wS,l.1 ∈ S:=by
   have hsub_ins : ∀ (a : ArtinLit) (u : List ArtinLit),
     a.1 ∈ S → (∀ l ∈ u,l.1 ∈ S) → ∀ l ∈ artinInsert a u,l.1 ∈ S:=by
    intro a u ha hu l hl
    unfold artinInsert at hl
    cases htc : tryCancel a u with
    | none =>
     rw [htc] at hl
     rcases List.mem_cons.mp hl with rfl | hl'
     ·exact ha
     ·exact hu l hl'
    | some u' =>
     rw [htc] at hl
     obtain ⟨pref,suff,hu_eq,hu'_eq,_⟩:=tryCancel_some_iff htc
     rw [hu'_eq,List.mem_append] at hl
     apply hu l
     rw [hu_eq]
     rcases hl with hp | hs
     ·exact List.mem_append_left _ hp
     ·exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
   clear heq
   induction wS with
   | nil=>intro l hl;cases hl
   | cons a rest ih =>
    exact hsub_ins a (artinReduce rest) (hwS a (List.mem_cons_self ..))
     (ih (fun z hz=>hwS z (List.mem_cons_of_mem a hz)))
  have hsw:=artinSwapEquiv_of_eval_eq hred (artinReduced_artinReduce wS)
   (heq.symm.trans (evalArtin_artinReduce wS).symm)
  have hperm:=artinSwapEquiv_perm hsw
  intro l hl
  exact hsub l (hperm.subset hl)
 ·intro hS
  induction w with
  | nil=>exact one_mem _
  | cons l ws ih =>
   rw [evalArtin_cons]
   have hl : evalLit l ∈ Subgroup.closure (artinGenGL '' S):=by
    have hgen : artinGenGL l.1 ∈ Subgroup.closure (artinGenGL '' S) :=
     Subgroup.subset_closure ⟨l.1,hS l (List.mem_cons_self ..),rfl⟩
    cases hb : l.2
    ·simp only [evalLit,hb,Bool.false_eq_true,↓reduceIte];exact inv_mem hgen
    ·simp only [evalLit,hb,↓reduceIte];exact hgen
   exact mul_mem hl (ih hred.2 fun z hz=>hS z (List.mem_cons_of_mem l hz))
lemma not_artinReduced_iff {w : List ArtinLit} :
  ¬ ArtinReduced w ↔
   ∃ (p q : ℕ) (hp : p < w.length) (hq : q < w.length),
    p < q ∧ w[q]=litInv w[p] ∧
    ∀ (k : ℕ) (hk : k < w.length),p < k → k < q → artinAdj w[p].1 w[k].1=true:=by
 induction w with
 | nil =>
  constructor
  ·intro h;exact (h trivial).elim
  ·rintro ⟨p,_,hp,_⟩;simp at hp
 | cons l ws ih =>
  simp only [ArtinReduced,not_and_or,not_not]
  constructor
  ·rintro (hcan | hnred)
   ·rcases hcan with ⟨pref,suff,hws,hcomm⟩
    have hq : pref.length + 1 < (l :: ws).length:=by
     rw [List.length_cons,hws];simp
    refine ⟨0,pref.length + 1,Nat.zero_lt_succ _,hq,Nat.zero_lt_succ _,?_,?_⟩
    ·simp [hws]
    ·intro k hk h0 hlt
     cases k with
     | zero=>omega
     | succ k' =>
      have hk' : k' < pref.length:=by omega
      have hmem : ws[k']'(by rw [hws];simp;omega) ∈ pref:=by
       have hget : (pref ++ litInv l :: suff)[k']'(by simp;omega)=pref[k'] :=
        List.getElem_append_left hk'
       have : ws[k']'(by rw [hws];simp;omega)=pref[k']:=by
        simpa [hws] using hget
       rw [this]
       exact List.getElem_mem hk'
      exact hcomm _ hmem
   ·obtain ⟨p,q,hp,hq,hpq,hinv,hcomm⟩:=ih.mp hnred
    refine ⟨p + 1,q + 1,Nat.succ_lt_succ hp,Nat.succ_lt_succ hq,Nat.succ_lt_succ hpq,
     by simpa using hinv,?_⟩
    intro k hk h1 h2
    cases k with
    | zero=>omega
    | succ k' =>
     exact hcomm k' (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ h1)
      (Nat.lt_of_succ_lt_succ h2)
  ·rintro ⟨p,q,hp,hq,hpq,hinv,hcomm⟩
   cases p with
   | zero =>
    left
    cases q with
    | zero=>omega
    | succ q' =>
     have hq' : q' < ws.length:=Nat.lt_of_succ_lt_succ hq
     refine ⟨ws.take q',ws.drop (q' + 1),?_,?_⟩
     ·have hqget : ws[q']=litInv l:=by simpa using hinv
      conv_lhs=>rw [← List.take_append_drop q' ws]
      congr 1
      rw [List.drop_eq_getElem_cons hq',hqget]
     ·intro x hx
      obtain ⟨k',hk',rfl⟩:=List.mem_iff_getElem.mp hx
      have hk'_lt : k' < q':=by
       simp only [List.length_take] at hk';omega
      have hget : (ws.take q')[k']=ws[k']'(by omega):=List.getElem_take
      rw [hget]
      exact hcomm (k' + 1) (Nat.succ_lt_succ (by omega)) (Nat.zero_lt_succ _)
       (Nat.succ_lt_succ hk'_lt)
   | succ p' =>
    right
    cases q with
    | zero=>omega
    | succ q' =>
     apply ih.mpr
     refine ⟨p',q',Nat.lt_of_succ_lt_succ hp,Nat.lt_of_succ_lt_succ hq,
      Nat.lt_of_succ_lt_succ hpq,by simpa using hinv,?_⟩
     intro k hk h1 h2
     exact hcomm (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
lemma evalArtin_replicate_flatten (n : ℕ) (w : List ArtinLit) :
  evalArtin (List.replicate n w).flatten=(evalArtin w) ^ n:=by
 induction n with
 | zero=>simp [evalArtin]
 | succ n ih =>
  rw [List.replicate_succ,List.flatten_cons,evalArtin_append,ih,pow_succ']
lemma replicate_flatten_length (n : ℕ) (w : List ArtinLit) :
  (List.replicate n w).flatten.length=n * w.length:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul]
  omega
lemma replicate_flatten_getElem (n : ℕ) (w : List ArtinLit) (hw : 0 < w.length)
  (idx : ℕ) (hidx : idx < (List.replicate n w).flatten.length) :
  (List.replicate n w).flatten[idx]=w[idx % w.length]'(Nat.mod_lt idx hw):=by
 induction n generalizing idx with
 | zero=>simp at hidx
 | succ n ih =>
  simp only [List.replicate_succ,List.flatten_cons] at hidx ⊢
  by_cases hlt : idx < w.length
  ·rw [List.getElem_append_left hlt]
   congr 1;exact (Nat.mod_eq_of_lt hlt).symm
  ·rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
   rw [ih (idx - w.length) (by simp only [List.length_append] at hidx;omega)]
   congr 1
   have hsub : idx=(idx - w.length) + w.length:=by omega
   conv_rhs=>rw [hsub,Nat.add_mod_right]
theorem artin_torsion_free {g : IntegralGL 12}
  (hg : g ∈ Subgroup.closure (Set.range artinGenGL))
  {n : ℕ} (hn : 0 < n) (hpow : g ^ n=1) : g=1:=by
 by_contra hne
 have hex_conj : ∃ m : ℕ,∃ (x : IntegralGL 12) (w : List ArtinLit),
   ArtinReduced w ∧ w.length=m ∧ evalArtin w=x * g * x⁻¹ := by
  have hmem : g ∈ Subgroup.closure (artinGenGL '' Set.univ):=by
   simpa [Set.image_univ] using hg
  have hex0 : ∃ w : List ArtinLit,evalArtin w=g:=by
   refine Subgroup.closure_induction (p:=fun y _=>∃ w,evalArtin w=y) ?_ ?_ ?_ ?_ hmem
   ·rintro _ ⟨gen,_,rfl⟩;exact ⟨[(gen,true)],by simp [evalArtin,evalLit]⟩
   ·exact ⟨[],rfl⟩
   ·rintro a b _ _ ⟨wa,rfl⟩ ⟨wb,rfl⟩;exact ⟨wa ++ wb,evalArtin_append wa wb⟩
   ·rintro a _ ⟨wa,rfl⟩;exact ⟨wordInv wa,evalArtin_wordInv wa⟩
  rcases hex0 with ⟨w,rfl⟩
  exact ⟨(artinReduce w).length,1,artinReduce w,artinReduced_artinReduce w,rfl,
   by simp [evalArtin_artinReduce]⟩
 let m:=Nat.find hex_conj
 obtain ⟨x,w₀,hw₀_red,hw₀_len,hw₀_eq⟩:=Nat.find_spec hex_conj
 have hw₀_ne : w₀ ≠ []:=by
  intro h0;subst h0;simp only [evalArtin_nil] at hw₀_eq
  have : g=1:=by
   have:=congrArg (fun z=>x⁻¹ * z * x) hw₀_eq
   simpa [mul_assoc] using this.symm
  exact hne this
 have hw₀_pos : 0 < w₀.length:=List.length_pos_of_ne_nil hw₀_ne
 have hrep_red : ArtinReduced (List.replicate n w₀).flatten:=by
  by_contra hnred
  obtain ⟨p,q,hp,hq,hpq,hinv,hcomm⟩:=not_artinReduced_iff.mp hnred
  set W:=(List.replicate n w₀).flatten
  have hWlen : W.length=n * w₀.length:=replicate_flatten_length n w₀
  set c₁ := p / w₀.length
  set r₁ := p % w₀.length
  set c₂ := q / w₀.length
  set r₂ := q % w₀.length
  have hr₁ : r₁ < w₀.length:=Nat.mod_lt p hw₀_pos
  have hr₂ : r₂ < w₀.length:=Nat.mod_lt q hw₀_pos
  have hp_eq : p=c₁ * w₀.length + r₁ := by
   have:=Nat.div_add_mod p w₀.length;rw [Nat.mul_comm];exact this.symm
  have hq_eq : q=c₂ * w₀.length + r₂ := by
   have:=Nat.div_add_mod q w₀.length;rw [Nat.mul_comm];exact this.symm
  set l:=w₀[r₁]
  have hWp : W[p]=l:=replicate_flatten_getElem n w₀ hw₀_pos p hp
  have hWq : W[q]=w₀[r₂]:=replicate_flatten_getElem n w₀ hw₀_pos q hq
  have hinv_r : w₀[r₂]=litInv l:=by rw [← hWq,← hWp];exact hinv
  have hc_lt : c₁ < c₂ := by
   by_contra hge
   have hceq : c₁ = c₂ := by
    have hle : c₁ ≤ c₂ := Nat.div_le_div_right (Nat.le_of_lt hpq)
    omega
   have hp_eq' : p=c₂ * w₀.length + r₁ := by rw [← hceq];exact hp_eq
   have hr_lt : r₁ < r₂ := by omega
   apply not_artinReduced_iff.mpr
   ·refine ⟨r₁,r₂,hr₁,hr₂,hr_lt,hinv_r,?_⟩
    intro k hk h1 h2
    have hidx_lt : c₁ * w₀.length + k < W.length:=by
     rw [hceq];omega
    have h1' : p < c₁ * w₀.length + k:=by omega
    have h2' : c₁ * w₀.length + k < q:=by rw [hceq];omega
    have hc:=hcomm (c₁ * w₀.length + k) hidx_lt h1' h2'
    rw [hWp,replicate_flatten_getElem n w₀ hw₀_pos _ hidx_lt] at hc
    have hmod : (c₁ * w₀.length + k) % w₀.length=k:=by
     rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
    simpa [hmod] using hc
   ·exact hw₀_red
  have hstep_mul : c₁ * w₀.length + w₀.length ≤ c₂ * w₀.length:=by
   have : (c₁ + 1) * w₀.length ≤ c₂ * w₀.length:=Nat.mul_le_mul_right _ hc_lt
   simpa [Nat.add_mul] using this
  have hcomm_after : ∀ (k : ℕ) (hk : k < w₀.length),r₁ < k → artinAdj l.1 w₀[k].1=true:=by
   intro k hk hgt
   have hidx_lt : c₁ * w₀.length + k < W.length:=by omega
   have h1' : p < c₁ * w₀.length + k:=by omega
   have h2' : c₁ * w₀.length + k < q:=by omega
   have hc:=hcomm (c₁ * w₀.length + k) hidx_lt h1' h2'
   rw [hWp,replicate_flatten_getElem n w₀ hw₀_pos _ hidx_lt] at hc
   have hmod : (c₁ * w₀.length + k) % w₀.length=k:=by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
   simpa [hmod] using hc
  have hcomm_before : ∀ (k : ℕ) (hk : k < w₀.length),k < r₂ → artinAdj l.1 w₀[k].1=true:=by
   intro k hk hlt
   have hidx_lt : c₂ * w₀.length + k < W.length:=by omega
   have h1' : p < c₂ * w₀.length + k:=by omega
   have h2' : c₂ * w₀.length + k < q:=by omega
   have hc:=hcomm (c₂ * w₀.length + k) hidx_lt h1' h2'
   rw [hWp,replicate_flatten_getElem n w₀ hw₀_pos _ hidx_lt] at hc
   have hmod : (c₂ * w₀.length + k) % w₀.length=k:=by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
   simpa [hmod] using hc
  have hr2_lt_r1 : r₂ < r₁ := by
   by_contra hge
   by_cases heqr : r₁ = r₂
   ·have : w₀[r₂]=l:=by simp [l,heqr]
    rw [this] at hinv_r
    exact litInv_ne_self l hinv_r.symm
   ·have hbad:=hcomm_after r₂ hr₂ (by omega)
    rw [hinv_r,litInv_fst,artinAdj_irrefl] at hbad
    cases hbad
  set C:=w₀.take r₂
  set M:=(w₀.drop (r₂ + 1)).take (r₁ - r₂ - 1)
  set B:=w₀.drop (r₁ + 1)
  have hw₀_split : w₀ = C ++ litInv l :: M ++ l :: B:=by
   have h1 : w₀ = w₀.take r₂ ++ w₀.drop r₂ := (List.take_append_drop r₂ w₀).symm
   have h2 : w₀.drop r₂ = litInv l :: w₀.drop (r₂ + 1):=by
    rw [List.drop_eq_getElem_cons hr₂,hinv_r]
   have h3 : w₀.drop (r₂ + 1)=M ++ (w₀.drop (r₂ + 1)).drop (r₁ - r₂ - 1) :=
    (List.take_append_drop (r₁ - r₂ - 1) _).symm
   have h4 : (w₀.drop (r₂ + 1)).drop (r₁ - r₂ - 1)=w₀.drop r₁ := by
    rw [List.drop_drop];congr 1;omega
   have h5 : w₀.drop r₁ = l :: B:=List.drop_eq_getElem_cons hr₁
   rw [h1,h2,h3,h4,h5]
   simp [C,B,List.append_assoc]
  have hcommC : ∀ z ∈ C,artinAdj l.1 z.1=true:=by
   intro z hz
   obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp hz
   have hk_lt : k < r₂ := by simp only [C,List.length_take] at hk;omega
   have hget : C[k]=w₀[k]'(by omega):=List.getElem_take
   rw [hget]
   exact hcomm_before k (by omega) hk_lt
  have hcommB : ∀ z ∈ B,artinAdj (litInv l).1 z.1=true:=by
   intro z hz
   obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp hz
   have hk_lt : r₁ + 1 + k < w₀.length:=by simp only [B,List.length_drop] at hk;omega
   have hget : B[k]=w₀[r₁ + 1 + k]'hk_lt:=List.getElem_drop
   rw [hget,litInv_fst]
   exact hcomm_after (r₁ + 1 + k) hk_lt (by omega)
  have hconj_eval : evalArtin (C ++ M ++ B) =
    (evalLit l * x) * g * (evalLit l * x)⁻¹ := by
   have hl_inv : (evalLit l * x) * g * (evalLit l * x)⁻¹ =
     evalLit l * evalArtin w₀ * evalLit (litInv l):=by
    rw [hw₀_eq,evalLit_litInv];group
   rw [hl_inv,hw₀_split]
   simp only [evalArtin_append,evalArtin_cons]
   have hC:=evalArtin_comm_prefix hcommC
   have hB:=evalArtin_comm_prefix hcommB
   calc evalArtin C * evalArtin M * evalArtin B
     = evalArtin C * (evalLit l * evalLit (litInv l)) * evalArtin M *
       (evalLit l * evalLit (litInv l)) * evalArtin B:=by simp [evalLit_litInv]
    _ = (evalArtin C * evalLit l) * evalLit (litInv l) * evalArtin M * evalLit l *
       (evalLit (litInv l) * evalArtin B):=by group
    _ = (evalLit l * evalArtin C) * evalLit (litInv l) * evalArtin M * evalLit l *
       (evalArtin B * evalLit (litInv l)):=by rw [← hC,hB]
    _ = evalLit l * (evalArtin C * (evalLit (litInv l) * evalArtin M) *
       (evalLit l * evalArtin B)) * evalLit (litInv l):=by group
  have hlen_lt : (artinReduce (C ++ M ++ B)).length < m:=by
   have hred_le : ∀ z : List ArtinLit,(artinReduce z).length ≤ z.length:=by
    intro z
    induction z with
    | nil=>simp [artinReduce]
    | cons a rest ihr =>
     simp only [artinReduce,List.length_cons]
     unfold artinInsert
     cases htc : tryCancel a (artinReduce rest) with
     | none=>simp;omega
     | some w' =>
      simp only
      obtain ⟨pref,suff,heq,hw',_⟩:=tryCancel_some_iff htc
      have : w'.length < (artinReduce rest).length:=by rw [heq,hw'];simp
      omega
   have hsplit_len : w₀.length=C.length + M.length + B.length + 2:=by
    have:=congrArg List.length hw₀_split
    simp only [List.length_append,List.length_cons] at this
    omega
   have h1:=hred_le (C ++ M ++ B)
   simp only [List.length_append] at h1
   omega
  exact Nat.find_min hex_conj hlen_lt
   ⟨evalLit l * x,artinReduce (C ++ M ++ B),artinReduced_artinReduce _,rfl,
    by rw [evalArtin_artinReduce,hconj_eval]⟩
 have hrep_ne : (List.replicate n w₀).flatten ≠ []:=by
  intro h0
  have:=congrArg List.length h0
  rw [replicate_flatten_length,List.length_nil] at this
  have : 0 < n * w₀.length:=Nat.mul_pos hn hw₀_pos
  omega
 have hrep_one : evalArtin (List.replicate n w₀).flatten=1:=by
  rw [evalArtin_replicate_flatten,hw₀_eq]
  have hconj_pow : ∀ k : ℕ,(x * g * x⁻¹) ^ k=x * g ^ k * x⁻¹ := by
   intro k;induction k with
   | zero=>simp
   | succ k ihk=>rw [pow_succ,ihk,pow_succ];group
  rw [hconj_pow,hpow];simp
 exact evalArtin_ne_one_of_reduced hrep_red hrep_ne hrep_one
def subgroupG : Subgroup (IntegralGL 12) :=
 Subgroup.closure (artinGenGL '' {genA,genB,genC,genD,genE})
def subgroupJ : Subgroup (IntegralGL 12) :=
 Subgroup.closure (artinGenGL '' {genA,genB,genC,genD})
def subgroupL : Subgroup (IntegralGL 12) :=
 Subgroup.closure (artinGenGL '' {genA,genD})
def genA_GL : IntegralGL 12:=artinGenGL genA
def genB_GL : IntegralGL 12:=artinGenGL genB
def genC_GL : IntegralGL 12:=artinGenGL genC
def genD_GL : IntegralGL 12:=artinGenGL genD
def genE_GL : IntegralGL 12:=artinGenGL genE
def genV_GL : IntegralGL 12:=artinGenGL genV
def genT_GL : IntegralGL 12:=genV_GL * genA_GL * genV_GL⁻¹
def genU_GL : IntegralGL 12:=genV_GL * genB_GL * genV_GL⁻¹
def subgroupB : Subgroup (IntegralGL 12) :=
 Subgroup.closure ({genT_GL,genU_GL} : Set (IntegralGL 12))
lemma genT_genU_comm : genT_GL * genU_GL=genU_GL * genT_GL:=by
 have hab : genA_GL * genB_GL=genB_GL * genA_GL:=by
  simpa [genA_GL,genB_GL,evalLit] using
   evalLit_comm (l₁ := (genA,true)) (l₂ := (genB,true)) rfl
 unfold genT_GL genU_GL
 calc genV_GL * genA_GL * genV_GL⁻¹ * (genV_GL * genB_GL * genV_GL⁻¹)
   = genV_GL * (genA_GL * genB_GL) * genV_GL⁻¹ := by group
  _ = genV_GL * (genB_GL * genA_GL) * genV_GL⁻¹ := by rw [hab]
  _ = genV_GL * genB_GL * genV_GL⁻¹ * (genV_GL * genA_GL * genV_GL⁻¹):=by group
def genCount (g : ArtinGen) (w : List ArtinLit) : ℕ :=
 (w.filter (fun l=>decide (l.1=g))).length
def genExpSum (g : ArtinGen) : List ArtinLit → ℤ
 | []=>0
 | l :: rest =>
   (if l.1=g then (if l.2 then 1 else -1) else 0) + genExpSum g rest
lemma genExpSum_append (g : ArtinGen) (u v : List ArtinLit) :
  genExpSum g (u ++ v)=genExpSum g u + genExpSum g v:=by
 induction u with
 | nil=>simp [genExpSum]
 | cons l ws ih=>simp [genExpSum,ih,add_assoc]
lemma genExpSum_artinInsert (g : ArtinGen) (l : ArtinLit) (w : List ArtinLit) :
  genExpSum g (artinInsert l w)=genExpSum g [l] + genExpSum g w:=by
 unfold artinInsert
 cases htc : tryCancel l w with
 | none=>simp [genExpSum]
 | some w' =>
  obtain ⟨pref,suff,hw,hw',_⟩:=tryCancel_some_iff htc
  rw [hw,hw',genExpSum_append,genExpSum_append]
  rcases l with ⟨gl,bl⟩
  cases bl <;> by_cases hgl : gl=g <;> simp [genExpSum,litInv,hgl] <;> omega
lemma genExpSum_artinReduce (g : ArtinGen) (w : List ArtinLit) :
  genExpSum g (artinReduce w)=genExpSum g w:=by
 induction w with
 | nil=>rfl
 | cons l ws ih =>
  rw [artinReduce,genExpSum_artinInsert,ih]
  simp [genExpSum]
lemma genExpSum_eq_of_eval_eq {g : ArtinGen} {u v : List ArtinLit}
  (heq : evalArtin u=evalArtin v) : genExpSum g u=genExpSum g v:=by
 have hsw:=artinSwapEquiv_of_eval_eq (artinReduced_artinReduce u) (artinReduced_artinReduce v)
  (by rw [evalArtin_artinReduce,evalArtin_artinReduce,heq])
 have hperm:=artinSwapEquiv_perm hsw
 have hperm_sum : ∀ {a b : List ArtinLit},a.Perm b → genExpSum g a=genExpSum g b:=by
  intro a b hp
  induction hp with
  | nil=>rfl
  | cons x _ ih=>simp [genExpSum,ih]
  | swap x y _=>simp [genExpSum];omega
  | trans _ _ ih1 ih2=>exact ih1.trans ih2
 rw [← genExpSum_artinReduce g u,← genExpSum_artinReduce g v]
 exact hperm_sum hperm
lemma genCount_eq_of_eval_eq {g : ArtinGen} {u v : List ArtinLit}
  (hu : ArtinReduced u) (hv : ArtinReduced v) (heq : evalArtin u=evalArtin v) :
  genCount g u=genCount g v:=by
 have hperm:=artinSwapEquiv_perm (artinSwapEquiv_of_eval_eq hu hv heq)
 exact (hperm.filter _).length_eq
lemma artinInsert_J_before_E {l : ArtinLit}
  (hl : l.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen))
  {p q : List ArtinLit} {s : Bool}
  (hp : ∀ x ∈ p,x.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen)) :
  ∃ p' q' : List ArtinLit,
   artinInsert l (p ++ (genE,s) :: q)=p' ++ (genE,s) :: q' ∧
   genCount genE (artinInsert l (p ++ (genE,s) :: q))=genCount genE (p ++ (genE,s) :: q) ∧
   (∀ x ∈ p',x.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen)) ∧
   ∃ ℓ ∈ subgroupL,evalArtin p'=evalLit l * evalArtin p * ℓ := by
 have hl_ne_E : l.1 ≠ genE:=by
  rcases hl with h | h | h | h <;> rw [h] <;> decide
 have hp_ne_E : ∀ x ∈ p,x.1 ≠ genE:=by
  intro x hx
  rcases hp x hx with h | h | h | h <;> rw [h] <;> decide
 unfold artinInsert
 cases htc : tryCancel l (p ++ (genE,s) :: q) with
 | none =>
  refine ⟨l :: p,q,rfl,?_,?_,1,one_mem _,by simp [evalArtin_cons]⟩
  ·simp [genCount,hl_ne_E]
  ·intro x hx
   rcases List.mem_cons.mp hx with rfl | hx'
   ·exact hl
   ·exact hp x hx'
 | some w' =>
  obtain ⟨u,v,hw_eq,hw'_eq,hcomm⟩:=tryCancel_some_iff htc
  have hu_ne_len : u.length ≠ p.length:=by
   intro hlen
   have hget:=congrArg (fun z=>z[u.length]?) hw_eq
   rw [List.getElem?_append_right le_rfl,hlen,List.getElem?_append_right le_rfl] at hget
   simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
   exact hl_ne_E (congrArg Prod.fst hget.symm)
  cases Nat.lt_or_gt_of_ne hu_ne_len with
  | inl hlt =>
   have hp_split : p=u ++ litInv l :: p.drop (u.length + 1):=by
    have h1 : p.take u.length=u:=by
     have:=congrArg (List.take u.length) hw_eq
     simpa [List.take_append_of_le_length (Nat.le_of_lt hlt)] using this
    have h2 : p[u.length]'hlt=litInv l:=by
     have hget:=congrArg (fun z=>z[u.length]?) hw_eq
     rw [List.getElem?_append_left hlt,List.getElem?_eq_getElem hlt,
      List.getElem?_append_right le_rfl] at hget
     simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
     exact hget
    conv_lhs=>rw [← List.take_append_drop u.length p,h1,List.drop_eq_getElem_cons hlt,h2]
   have hv_eq : v=p.drop (u.length + 1) ++ (genE,s) :: q:=by
    have:=congrArg (List.drop (u.length + 1)) hw_eq
    rw [List.drop_append_of_le_length hlt] at this
    have hrhs : (u ++ litInv l :: v).drop (u.length + 1)=v:=by
     rw [List.drop_append,List.drop_of_length_le (by omega)]
     simp
    rw [hrhs] at this
    exact this.symm
   set p':=u ++ p.drop (u.length + 1)
   have hw'_split : w'=p' ++ (genE,s) :: q:=by
    rw [hw'_eq,hv_eq];simp [p',List.append_assoc]
   refine ⟨p',q,hw'_split,?_,?_,1,one_mem _,?_⟩
   ·rw [hw'_eq,hw_eq];simp [genCount,List.filter_append,hl_ne_E]
   ·intro x hx
    apply hp x
    rw [hp_split]
    rcases List.mem_append.mp hx with hu' | hd'
    ·exact List.mem_append_left _ hu'
    ·exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')
   ·rw [mul_one]
    conv_rhs=>rw [hp_split,evalArtin_append,evalArtin_cons]
    rw [← mul_assoc,evalArtin_comm_prefix hcomm,mul_assoc,← mul_assoc (evalLit l),
     evalLit_litInv,mul_inv_cancel,one_mul,← evalArtin_append]
  | inr hgt =>
   have he_mem : (genE,s) ∈ u:=by
    have hget:=congrArg (fun z=>z[p.length]?) hw_eq
    rw [List.getElem?_append_right le_rfl,List.getElem?_append_left hgt,
     List.getElem?_eq_getElem hgt] at hget
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
    rw [hget]
    exact List.getElem_mem hgt
   have hladj : artinAdj l.1 genE=true:=hcomm (genE,s) he_mem
   have hl_AD : l.1 ∈ ({genA,genD} : Set ArtinGen):=by
    rcases hl with h | h | h | h <;> rw [h] at hladj ⊢ <;>
     simp [genA,genB,genC,genD,genE,artinAdj] at hladj ⊢
   have hu_split : u=p ++ (genE,s) :: u.drop (p.length + 1):=by
    have h1 : u.take p.length=p:=by
     have:=congrArg (List.take p.length) hw_eq
     simpa [List.take_append_of_le_length (Nat.le_of_lt hgt)] using this.symm
    have h2 : u[p.length]'hgt=(genE,s):=by
     have hget:=congrArg (fun z=>z[p.length]?) hw_eq
     rw [List.getElem?_append_right le_rfl,List.getElem?_append_left hgt,
      List.getElem?_eq_getElem hgt] at hget
     simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
     exact hget.symm
    conv_lhs=>rw [← List.take_append_drop p.length u,h1,List.drop_eq_getElem_cons hgt,h2]
   have hcomm_p : ∀ x ∈ p,artinAdj l.1 x.1=true:=fun x hx =>
    hcomm x (by rw [hu_split];exact List.mem_append_left _ hx)
   have hl_mem_L : (evalLit l)⁻¹ ∈ subgroupL:=by
    have hg : artinGenGL l.1 ∈ subgroupL :=
     Subgroup.subset_closure ⟨l.1,hl_AD,rfl⟩
    cases hb : l.2
    ·simp only [evalLit,hb,Bool.false_eq_true,↓reduceIte,inv_inv];exact hg
    ·simp only [evalLit,hb,↓reduceIte];exact inv_mem hg
   refine ⟨p,u.drop (p.length + 1) ++ v,
    by rw [hw'_eq,hu_split];simp [List.append_assoc],?_,hp,(evalLit l)⁻¹,hl_mem_L,?_⟩
   ·rw [hw'_eq,hw_eq];simp [genCount,List.filter_append,hl_ne_E]
   ·rw [evalArtin_comm_prefix hcomm_p,mul_assoc,mul_inv_cancel,mul_one]
lemma artinReduce_J_before_E (u : List ArtinLit)
  (hu : ∀ x ∈ u,x.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen))
  {R : List ArtinLit} {s : Bool} (hR : ArtinReduced ((genE,s) :: R)) :
  ∃ p q : List ArtinLit,
   artinReduce (u ++ (genE,s) :: R)=p ++ (genE,s) :: q ∧
   genCount genE (artinReduce (u ++ (genE,s) :: R))=1 + genCount genE R ∧
   (∀ x ∈ p,x.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen)) ∧
   ∃ ℓ ∈ subgroupL,evalArtin p=evalArtin u * ℓ := by
 induction u with
 | nil =>
  refine ⟨[],R,?_,?_,(fun _ h=>by cases h),⟨1,one_mem _,by simp [evalArtin]⟩⟩
  ·simp [artinReduce_of_reduced hR]
  ·simp [artinReduce_of_reduced hR,genCount];omega
 | cons l us ih =>
  have hl : l.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen):=hu l (List.mem_cons_self ..)
  have hus : ∀ x ∈ us,x.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen) :=
   fun x hx=>hu x (List.mem_cons_of_mem l hx)
  obtain ⟨p,q,hred,hcnt,hp,ℓ,hℓ,heval⟩:=ih hus
  simp only [List.cons_append,artinReduce]
  rw [hred]
  obtain ⟨p',q',hins,hcnt',hp',ℓ',hℓ',heval'⟩:=artinInsert_J_before_E hl hp
  refine ⟨p',q',hins,?_,hp',ℓ * ℓ',mul_mem hℓ hℓ',?_⟩
  ·rw [hcnt',← hred,hcnt]
  ·rw [heval',heval,evalArtin_cons];group
lemma exists_J_word {g : IntegralGL 12} (hg : g ∈ subgroupJ) :
  ∃ w : List ArtinLit,(∀ x ∈ w,x.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen)) ∧
   evalArtin w=g:=by
 refine Subgroup.closure_induction (p:=fun y _ =>
  ∃ w : List ArtinLit,(∀ x ∈ w,x.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen)) ∧
   evalArtin w=y) ?_ ?_ ?_ ?_ hg
 ·rintro _ ⟨gen,hgen,rfl⟩
  exact ⟨[(gen,true)],by simpa using hgen,by simp [evalArtin,evalLit]⟩
 ·exact ⟨[],by simp,rfl⟩
 ·rintro x y _ _ ⟨wx,hwx,rfl⟩ ⟨wy,hwy,rfl⟩
  exact ⟨wx ++ wy,fun l hl=>(List.mem_append.mp hl).elim (hwx l) (hwy l),
   evalArtin_append wx wy⟩
 ·rintro x _ ⟨wx,hwx,rfl⟩
  exact ⟨wordInv wx,fun l hl=>by
    simp only [wordInv,List.mem_reverse,List.mem_map] at hl
    rcases hl with ⟨l0,hl0,rfl⟩
    exact hwx l0 hl0,
   evalArtin_wordInv wx⟩
def evalHNN (g0 : IntegralGL 12) : List (Bool × IntegralGL 12) → IntegralGL 12
 | []=>g0
 | (ε,g) :: rest=>g0 * evalLit (genE,ε) * evalHNN g rest
def HNNReduced (g0 : IntegralGL 12) (steps : List (Bool × IntegralGL 12)) : Prop :=
 g0 ∈ subgroupJ ∧
 (∀ st ∈ steps,st.2 ∈ subgroupJ) ∧
 ∀ i (hi : i + 1 < steps.length),
  steps[i].1 = !(steps[i + 1].1) → steps[i].2 ∉ subgroupL
theorem britton_normal_form (g0 : IntegralGL 12) (steps : List (Bool × IntegralGL 12))
  (hred : HNNReduced g0 steps) (hne : steps ≠ []) :
  ∃ (w : List ArtinLit) (p q : List ArtinLit),
   ArtinReduced w ∧
   evalArtin w=evalHNN g0 steps ∧
   genCount genE w=steps.length ∧
   w=p ++ (genE,(steps.head hne).1) :: q ∧
   (∀ x ∈ p,x.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen)) ∧
   (evalArtin p ∈ subgroupL ↔ g0 ∈ subgroupL):=by
 induction steps generalizing g0 with
 | nil=>exact (hne rfl).elim
 | cons st rest ih =>
  rcases st with ⟨ε,g1⟩
  rcases hred with ⟨hg0,hstJ,hnopinch⟩
  obtain ⟨u0,hu0,hu0_eval⟩:=exists_J_word hg0
  have hg1J : g1 ∈ subgroupJ:=hstJ (ε,g1) (List.mem_cons_self ..)
  cases rest with
  | nil =>
   obtain ⟨u1,hu1,hu1_eval⟩:=exists_J_word hg1J
   set R1:=artinReduce u1
   have hR1_red : ArtinReduced R1:=artinReduced_artinReduce u1
   have hR1_noE : ∀ x ∈ R1,x.1 ≠ genE:=by
    intro x hx
    have hmem : evalArtin R1 ∈ subgroupJ:=by rw [evalArtin_artinReduce,hu1_eval];exact hg1J
    have hxJ:=(evalArtin_mem_closure_iff hR1_red).mp hmem x hx
    rcases hxJ with h | h | h | h <;> rw [h] <;> decide
   have hER1_red : ArtinReduced ((genE,ε) :: R1):=by
    refine ⟨?_,hR1_red⟩
    rintro ⟨pref,suff,heq,_⟩
    have hmem : litInv (genE,ε) ∈ R1:=by rw [heq];simp
    exact hR1_noE _ hmem rfl
   have hR1_cnt : genCount genE R1=0:=by
    simp only [genCount,List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro x hx;simp [hR1_noE x hx]
   obtain ⟨p,q,hsplit,hcnt,hp,ℓ,hℓ,hp_eval⟩:=artinReduce_J_before_E u0 hu0 hER1_red
   refine ⟨artinReduce (u0 ++ (genE,ε) :: R1),p,q,artinReduced_artinReduce _,?_,?_,hsplit,
    hp,?_⟩
   ·rw [evalArtin_artinReduce,evalArtin_append,hu0_eval,evalArtin_cons,
     evalArtin_artinReduce,hu1_eval]
    simp [evalHNN,mul_assoc]
   ·rw [hcnt,hR1_cnt];rfl
   ·rw [hp_eval,hu0_eval]
    exact ⟨fun h=>by simpa [mul_assoc] using mul_mem h (inv_mem hℓ),
     fun h=>mul_mem h hℓ⟩
  | cons st2 rest2 =>
   have hred_tail : HNNReduced g1 (st2 :: rest2) :=
    ⟨hg1J,fun z hz=>hstJ z (List.mem_cons_of_mem _ hz),
     fun i hi=>hnopinch (i + 1) (Nat.succ_lt_succ hi)⟩
   obtain ⟨w1,p1,q1,hw1_red,hw1_eval,hw1_cnt,hw1_split,hp1,hp1L⟩ :=
    ih g1 hred_tail (List.cons_ne_nil st2 rest2)
   have hER_red : ArtinReduced ((genE,ε) :: w1):=by
    refine ⟨?_,hw1_red⟩
    rintro ⟨pref,suff,heq,hcomm⟩
    have hlen_eq : pref.length=p1.length:=by
     by_contra hne_len
     cases Nat.lt_or_gt_of_ne hne_len with
     | inl hlt =>
      have hget:=congrArg (fun z=>z[pref.length]?) (heq.symm.trans hw1_split)
      rw [List.getElem?_append_right le_rfl,List.getElem?_append_left hlt,
       List.getElem?_eq_getElem hlt] at hget
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
      have hmem:=hp1 _ (List.getElem_mem hlt)
      rw [← hget] at hmem
      rcases hmem with h | h | h | h <;> cases h
     | inr hgt =>
      have hget:=congrArg (fun z=>z[p1.length]?) (heq.symm.trans hw1_split)
      rw [List.getElem?_append_left hgt,List.getElem?_eq_getElem hgt,
       List.getElem?_append_right le_rfl] at hget
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
      have hbad:=hcomm _ (List.getElem_mem hgt)
      rw [hget,artinAdj_irrefl] at hbad;cases hbad
    have hpref_eq : pref=p1:=by
     have ht:=congrArg (List.take pref.length) (heq.symm.trans hw1_split)
     rw [List.take_left,hlen_eq,List.take_left] at ht
     exact ht
    have hsign : (!ε)=st2.1:=by
     have hget:=congrArg (fun z=>z[pref.length]?) (heq.symm.trans hw1_split)
     rw [List.getElem?_append_right le_rfl,hlen_eq,List.getElem?_append_right le_rfl] at hget
     simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
     exact congrArg Prod.snd hget
    have hp1_AD : ∀ x ∈ p1,x.1 ∈ ({genA,genD} : Set ArtinGen):=by
     intro x hx
     have hc:=hcomm x (hpref_eq ▸ hx)
     rcases hp1 x hx with h | h | h | h <;> rw [h] at hc ⊢ <;>
      simp [genA,genB,genC,genD,genE,artinAdj] at hc ⊢
    have hp1_red : ArtinReduced p1:=by
     have hsub : ∀ a b : List ArtinLit,ArtinReduced (a ++ b) → ArtinReduced a:=by
      intro a b hab
      induction a with
      | nil=>trivial
      | cons x xs iha =>
       refine ⟨fun ⟨pr,sf,hxs,hpc⟩=>hab.1 ⟨pr,sf ++ b,by simp [hxs],hpc⟩,
        iha hab.2⟩
     exact hsub p1 _ (hw1_split ▸ hw1_red)
    have hg1L : g1 ∈ subgroupL :=
     hp1L.mp ((evalArtin_mem_closure_iff hp1_red).mpr hp1_AD)
    have hpinch : ε = !st2.1:=by cases ε <;> cases h2 : st2.1 <;> simp [h2] at hsign ⊢
    exact hnopinch 0 (by simp) hpinch hg1L
   obtain ⟨p,q,hsplit,hcnt,hp,ℓ,hℓ,hp_eval⟩:=artinReduce_J_before_E u0 hu0 hER_red
   refine ⟨artinReduce (u0 ++ (genE,ε) :: w1),p,q,artinReduced_artinReduce _,?_,?_,hsplit,
    hp,?_⟩
   ·rw [evalArtin_artinReduce,evalArtin_append,hu0_eval,evalArtin_cons,hw1_eval]
    simp [evalHNN,mul_assoc]
   ·rw [hcnt,hw1_cnt];simp;omega
   ·rw [hp_eval,hu0_eval]
    exact ⟨fun h=>by simpa [mul_assoc] using mul_mem h (inv_mem hℓ),
     fun h=>mul_mem h hℓ⟩
lemma artinReduced_append_v {u w : List ArtinLit} {s : Bool}
  (hu_red : ArtinReduced u) (hu_noV : ∀ x ∈ u,x.1 ≠ genV)
  (hw_red : ArtinReduced w) (hw_not_inv : ∀ rest,w ≠ (genV,!s) :: rest) :
  ArtinReduced (u ++ (genV,s) :: w):=by
 have hno_adj_v : ∀ g : ArtinGen,artinAdj genV g=false:=by
  intro g;fin_cases g <;> rfl
 induction u with
 | nil =>
  refine ⟨?_,hw_red⟩
  rintro ⟨pref,suff,hw_eq,hcomm⟩
  cases pref with
  | nil=>exact hw_not_inv suff hw_eq
  | cons p0 pref' =>
   have hbad:=hcomm p0 (List.mem_cons_self ..)
   rw [hno_adj_v] at hbad;cases hbad
 | cons x xs ih =>
  rcases hu_red with ⟨hx_nc,hxs_red⟩
  have hx_neV : x.1 ≠ genV:=hu_noV x (List.mem_cons_self ..)
  refine ⟨?_,ih hxs_red (fun z hz=>hu_noV z (List.mem_cons_of_mem x hz))⟩
  rintro ⟨pref,suff,heq,hcomm⟩
  change xs ++ (genV,s) :: w=pref ++ litInv x :: suff at heq
  have hlt : pref.length < xs.length:=by
   by_contra hge
   have hle : xs.length ≤ pref.length:=Nat.le_of_not_lt hge
   by_cases heqlen : pref.length=xs.length
   ·have hget:=congrArg (fun z=>z[pref.length]?) heq
    rw [List.getElem?_append_right le_rfl,heqlen,List.getElem?_append_right le_rfl] at hget
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
    exact hx_neV (congrArg Prod.fst hget.symm)
   ·have hgt : xs.length < pref.length:=Nat.lt_of_le_of_ne hle (Ne.symm heqlen)
    have hget:=congrArg (fun z=>z[xs.length]?) heq
    rw [List.getElem?_append_right le_rfl,List.getElem?_append_left hgt,
     List.getElem?_eq_getElem hgt] at hget
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
    have hbad:=hcomm _ (List.getElem_mem hgt)
    rw [← hget,artinAdj_symm,hno_adj_v] at hbad;cases hbad
  have hxs_split : xs=pref ++ litInv x :: xs.drop (pref.length + 1):=by
   have h1 : xs.take pref.length=pref:=by
    have:=congrArg (List.take pref.length) heq
    simpa [List.take_append_of_le_length (Nat.le_of_lt hlt)] using this
   have h2 : xs[pref.length]'hlt=litInv x:=by
    have hget:=congrArg (fun z=>z[pref.length]?) heq
    rw [List.getElem?_append_left hlt,List.getElem?_eq_getElem hlt,
     List.getElem?_append_right le_rfl] at hget
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hget
    exact hget
   conv_lhs=>rw [← List.take_append_drop pref.length xs,h1,List.drop_eq_getElem_cons hlt,h2]
  exact hx_nc ⟨pref,xs.drop (pref.length + 1),hxs_split,hcomm⟩
lemma exists_G_reduced_word {g : IntegralGL 12} (hg : g ∈ subgroupG) :
  ∃ w : List ArtinLit,ArtinReduced w ∧ (∀ x ∈ w,x.1 ≠ genV) ∧ evalArtin w=g:=by
 have hex : ∃ w0 : List ArtinLit,(∀ x ∈ w0,x.1 ∈ ({genA,genB,genC,genD,genE} : Set ArtinGen)) ∧
   evalArtin w0=g:=by
  refine Subgroup.closure_induction (p:=fun y _ =>
   ∃ w0 : List ArtinLit,(∀ x ∈ w0,x.1 ∈ ({genA,genB,genC,genD,genE} : Set ArtinGen)) ∧
    evalArtin w0=y) ?_ ?_ ?_ ?_ hg
  ·rintro _ ⟨gen,hgen,rfl⟩
   exact ⟨[(gen,true)],by simpa using hgen,by simp [evalArtin,evalLit]⟩
  ·exact ⟨[],by simp,rfl⟩
  ·rintro x y _ _ ⟨wx,hwx,rfl⟩ ⟨wy,hwy,rfl⟩
   exact ⟨wx ++ wy,fun l hl=>(List.mem_append.mp hl).elim (hwx l) (hwy l),
    evalArtin_append wx wy⟩
  ·rintro x _ ⟨wx,hwx,rfl⟩
   exact ⟨wordInv wx,fun l hl=>by
     simp only [wordInv,List.mem_reverse,List.mem_map] at hl
     rcases hl with ⟨l0,hl0,rfl⟩
     exact hwx l0 hl0,
    evalArtin_wordInv wx⟩
 rcases hex with ⟨w0,_,rfl⟩
 refine ⟨artinReduce w0,artinReduced_artinReduce w0,?_,evalArtin_artinReduce w0⟩
 intro x hx
 have hmem : evalArtin (artinReduce w0) ∈ subgroupG:=by rw [evalArtin_artinReduce];exact hg
 have hxG:=(evalArtin_mem_closure_iff (artinReduced_artinReduce w0)).mp hmem x hx
 rcases hxG with h | h | h | h | h <;> rw [h] <;> decide
lemma mem_subgroupB_iff {b : IntegralGL 12} :
  b ∈ subgroupB ↔ ∃ p q : ℤ,b=genT_GL ^ p * genU_GL ^ q:=by
 constructor
 ·intro hb
  refine Subgroup.closure_induction (p:=fun y _=>∃ p q : ℤ,y=genT_GL ^ p * genU_GL ^ q)
   ?_ ?_ ?_ ?_ hb
  ·rintro _ (rfl | rfl)
   ·exact ⟨1,0,by simp⟩
   ·exact ⟨0,1,by simp⟩
  ·exact ⟨0,0,by simp⟩
  ·rintro x y _ _ ⟨p1,q1,rfl⟩ ⟨p2,q2,rfl⟩
   refine ⟨p1 + p2,q1 + q2,?_⟩
   have hcomm : Commute genT_GL genU_GL:=genT_genU_comm
   have hqp : genU_GL ^ q1 * genT_GL ^ p2=genT_GL ^ p2 * genU_GL ^ q1 :=
    (hcomm.zpow_left p2).zpow_right q1 |>.symm.eq
   calc genT_GL ^ p1 * genU_GL ^ q1 * (genT_GL ^ p2 * genU_GL ^ q2)
     = genT_GL ^ p1 * (genU_GL ^ q1 * genT_GL ^ p2) * genU_GL ^ q2:=by group
    _ = genT_GL ^ p1 * (genT_GL ^ p2 * genU_GL ^ q1) * genU_GL ^ q2:=by rw [hqp]
    _ = (genT_GL ^ p1 * genT_GL ^ p2) * (genU_GL ^ q1 * genU_GL ^ q2):=by group
    _ = genT_GL ^ (p1 + p2) * genU_GL ^ (q1 + q2):=by rw [zpow_add,zpow_add]
  ·rintro x _ ⟨p,q,rfl⟩
   refine ⟨-p,-q,?_⟩
   have hcomm : Commute genT_GL genU_GL:=genT_genU_comm
   have hqp : genU_GL ^ (-q) * genT_GL ^ (-p)=genT_GL ^ (-p) * genU_GL ^ (-q) :=
    (hcomm.zpow_left (-p)).zpow_right (-q) |>.symm.eq
   rw [mul_inv_rev,← zpow_neg,← zpow_neg,hqp]
 ·rintro ⟨p,q,rfl⟩
  have ht : genT_GL ∈ subgroupB:=Subgroup.subset_closure (by simp)
  have hu : genU_GL ∈ subgroupB:=Subgroup.subset_closure (by simp)
  exact mul_mem (zpow_mem ht p) (zpow_mem hu q)
lemma genT_genU_indep {p q : ℤ} (h : genT_GL ^ p * genU_GL ^ q=1) : p=0 ∧ q=0:=by
 have hconj : ∀ (x : IntegralGL 12) (k : ℤ),(genV_GL * x * genV_GL⁻¹) ^ k =
   genV_GL * x ^ k * genV_GL⁻¹ := by
  intro x k
  have hnat : ∀ n : ℕ,(genV_GL * x * genV_GL⁻¹) ^ n=genV_GL * x ^ n * genV_GL⁻¹ := by
   intro n;induction n with
   | zero=>simp
   | succ n ih=>rw [pow_succ,ih,pow_succ];group
  cases k with
  | ofNat n=>exact hnat n
  | negSucc n =>
   simp only [zpow_negSucc]
   rw [hnat (n + 1)]
   group
 have hab : genA_GL ^ p * genB_GL ^ q=1:=by
  unfold genT_GL genU_GL at h
  rw [hconj genA_GL p,hconj genB_GL q] at h
  have h2 : genV_GL * (genA_GL ^ p * genB_GL ^ q) * genV_GL⁻¹ = 1:=by
   calc genV_GL * (genA_GL ^ p * genB_GL ^ q) * genV_GL⁻¹
     = (genV_GL * genA_GL ^ p * genV_GL⁻¹) * (genV_GL * genB_GL ^ q * genV_GL⁻¹):=by group
    _ = 1:=h
  have:=congrArg (fun z=>genV_GL⁻¹ * z * genV_GL) h2
  simpa [mul_assoc] using this
 let powWord (g : ArtinGen) (k : ℤ) : List ArtinLit :=
  List.replicate k.natAbs (g,decide (0 ≤ k))
 have hpow_eval : ∀ (g : ArtinGen) (k : ℤ),evalArtin (powWord g k)=(artinGenGL g) ^ k:=by
  intro g k
  have hrep : ∀ (l : ArtinLit) (n : ℕ),evalArtin (List.replicate n l)=(evalLit l) ^ n:=by
   intro l n;induction n with
   | zero=>simp [evalArtin]
   | succ n ih=>rw [List.replicate_succ,evalArtin_cons,ih,pow_succ']
  rw [hrep]
  cases k with
  | ofNat n=>simp [evalLit]
  | negSucc n=>simp [evalLit,zpow_negSucc]
 have hred_ab : ArtinReduced (powWord genA p ++ powWord genB q):=by
  have hno_inv : ∀ x ∈ powWord genA p ++ powWord genB q,
    ∀ y ∈ powWord genA p ++ powWord genB q,y ≠ litInv x:=by
   intro x hx y hy hinv
   rcases List.mem_append.mp hx with hxa | hxb <;>
   rcases List.mem_append.mp hy with hya | hyb
   ·rw [List.mem_replicate] at hxa hya
    rw [hxa.2,hya.2] at hinv
    exact litInv_ne_self _ hinv.symm
   ·rw [List.mem_replicate] at hxa hyb
    have:=congrArg Prod.fst hinv
    rw [hxa.2,hyb.2] at this;cases this
   ·rw [List.mem_replicate] at hxb hya
    have:=congrArg Prod.fst hinv
    rw [hxb.2,hya.2] at this;cases this
   ·rw [List.mem_replicate] at hxb hyb
    rw [hxb.2,hyb.2] at hinv
    exact litInv_ne_self _ hinv.symm
  have haux : ∀ w : List ArtinLit,(∀ x ∈ w,∀ y ∈ w,y ≠ litInv x) → ArtinReduced w:=by
   intro w hw
   induction w with
   | nil=>trivial
   | cons x xs ih =>
    refine ⟨fun ⟨pref,suff,hxs,_⟩ =>
      hw x (List.mem_cons_self ..) (litInv x)
       (List.mem_cons_of_mem x (by rw [hxs];simp)) rfl,
     ih fun a ha b hb=>hw a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)⟩
  exact haux _ hno_inv
 have heval1 : evalArtin (powWord genA p ++ powWord genB q)=1:=by
  rw [evalArtin_append,hpow_eval,hpow_eval];exact hab
 have hnil : powWord genA p ++ powWord genB q=[]:=by
  by_contra hne
  exact evalArtin_ne_one_of_reduced hred_ab hne heval1
 have hlen:=congrArg List.length hnil
 simp only [powWord,List.length_append,List.length_replicate,List.length_nil] at hlen
 omega
def evalGB (g0 : IntegralGL 12) : List (IntegralGL 12 × IntegralGL 12) → IntegralGL 12
 | []=>g0
 | (b,g) :: rest=>g0 * b * evalGB g rest
theorem evalGB_ne_one (g0 : IntegralGL 12) (steps : List (IntegralGL 12 × IntegralGL 12))
  (hg0 : g0 ∈ subgroupG) (hne : steps ≠ [])
  (hB : ∀ st ∈ steps,st.1 ∈ subgroupB ∧ st.1 ≠ 1)
  (hG : ∀ st ∈ steps,st.2 ∈ subgroupG)
  (hmid : ∀ i (hi : i + 1 < steps.length),steps[i].2 ≠ 1) :
  evalGB g0 steps ≠ 1:=by
 suffices ∃ w : List ArtinLit,ArtinReduced w ∧ evalArtin w=evalGB g0 steps ∧
   w ≠ [] ∧ (g0 ≠ 1 → ∀ s rest,w ≠ (genV,s) :: rest) by
  rcases this with ⟨w,hred,heval,hne_w,_⟩
  rw [← heval];exact evalArtin_ne_one_of_reduced hred hne_w
 induction steps generalizing g0 with
 | nil=>exact (hne rfl).elim
 | cons st rest ih =>
  rcases st with ⟨b1,g1⟩
  obtain ⟨hb1_mem,hb1_ne⟩:=hB (b1,g1) (List.mem_cons_self ..)
  dsimp only at hb1_mem hb1_ne
  have hg1_mem : g1 ∈ subgroupG:=hG (b1,g1) (List.mem_cons_self ..)
  obtain ⟨u0,hu0_red,hu0_noV,hu0_eval⟩:=exists_G_reduced_word hg0
  obtain ⟨p,q,hb1_eq⟩:=mem_subgroupB_iff.mp hb1_mem
  have hab1_mem : genA_GL ^ p * genB_GL ^ q ∈ subgroupG:=by
   have ha : genA_GL ∈ subgroupG:=Subgroup.subset_closure ⟨genA,by simp,rfl⟩
   have hb : genB_GL ∈ subgroupG:=Subgroup.subset_closure ⟨genB,by simp,rfl⟩
   exact mul_mem (zpow_mem ha p) (zpow_mem hb q)
  have hb1_conj : b1=genV_GL * (genA_GL ^ p * genB_GL ^ q) * genV_GL⁻¹ := by
   have hconj : ∀ (x : IntegralGL 12) (k : ℤ),(genV_GL * x * genV_GL⁻¹) ^ k =
     genV_GL * x ^ k * genV_GL⁻¹ := by
    intro x k
    have hnat : ∀ n : ℕ,(genV_GL * x * genV_GL⁻¹) ^ n=genV_GL * x ^ n * genV_GL⁻¹ := by
     intro n;induction n with
     | zero=>simp
     | succ n ihn=>rw [pow_succ,ihn,pow_succ];group
    cases k with
    | ofNat n=>exact hnat n
    | negSucc n=>simp only [zpow_negSucc];rw [hnat (n + 1)];group
   rw [hb1_eq];unfold genT_GL genU_GL;rw [hconj,hconj];group
  have hab1_ne : genA_GL ^ p * genB_GL ^ q ≠ 1:=by
   intro h1;apply hb1_ne;rw [hb1_conj,h1];simp
  obtain ⟨v1,hv1_red,hv1_noV,hv1_eval⟩:=exists_G_reduced_word hab1_mem
  have hv1_ne : v1 ≠ []:=by intro h0;subst h0;exact hab1_ne hv1_eval.symm
  have hv1_notV : ∀ s r,v1 ≠ (genV,s) :: r:=by
   intro s r heq;exact hv1_noV (genV,s) (by rw [heq];simp) rfl
  cases rest with
  | nil =>
   obtain ⟨u1,hu1_red,hu1_noV,hu1_eval⟩:=exists_G_reduced_word hg1_mem
   have hu1_notV : ∀ s r,u1 ≠ (genV,s) :: r:=by
    intro s r heq;exact hu1_noV (genV,s) (by rw [heq];simp) rfl
   have hstep1 : ArtinReduced (v1 ++ (genV,false) :: u1) :=
    artinReduced_append_v hv1_red hv1_noV hu1_red (fun r=>hu1_notV true r)
   have hv1_notV_app : ∀ r,v1 ++ (genV,false) :: u1 ≠ (genV,false) :: r:=by
    cases v1 with
    | nil=>exact (hv1_ne rfl).elim
    | cons x xs =>
     intro r heq
     injection heq with hx
     exact hv1_noV x (List.mem_cons_self ..) (congrArg Prod.fst hx)
   have hfull : ArtinReduced (u0 ++ (genV,true) :: (v1 ++ (genV,false) :: u1)) :=
    artinReduced_append_v hu0_red hu0_noV hstep1 hv1_notV_app
   refine ⟨u0 ++ (genV,true) :: (v1 ++ (genV,false) :: u1),hfull,?_,?_,?_⟩
   ·simp only [evalArtin_append,evalArtin_cons,hu0_eval,hv1_eval,hu1_eval,evalGB]
    simp only [evalLit,Bool.false_eq_true,↓reduceIte]
    rw [hb1_conj];unfold genV_GL;group
   ·intro h0
    have:=congrArg List.length h0;simp at this
   ·intro hg0_ne s r heq
    have hu0_ne : u0 ≠ []:=by intro h0;subst h0;exact hg0_ne hu0_eval.symm
    cases u0 with
    | nil=>exact hu0_ne rfl
    | cons x xs =>
     injection heq with hx
     exact hu0_noV x (List.mem_cons_self ..) (congrArg Prod.fst hx)
  | cons st2 rest2 =>
   have hg1_ne : g1 ≠ 1:=hmid 0 (by simp)
   obtain ⟨wtail,hwtail_red,hwtail_eval,_,hwtail_notV⟩ :=
    ih g1 hg1_mem (List.cons_ne_nil st2 rest2)
     (fun z hz=>hB z (List.mem_cons_of_mem _ hz))
     (fun z hz=>hG z (List.mem_cons_of_mem _ hz))
     (fun i hi=>hmid (i + 1) (Nat.succ_lt_succ hi))
   have hstep1 : ArtinReduced (v1 ++ (genV,false) :: wtail) :=
    artinReduced_append_v hv1_red hv1_noV hwtail_red (fun r=>hwtail_notV hg1_ne true r)
   have hv1_notV_app : ∀ r,v1 ++ (genV,false) :: wtail ≠ (genV,false) :: r:=by
    cases v1 with
    | nil=>exact (hv1_ne rfl).elim
    | cons x xs =>
     intro r heq
     injection heq with hx
     exact hv1_noV x (List.mem_cons_self ..) (congrArg Prod.fst hx)
   have hfull : ArtinReduced (u0 ++ (genV,true) :: (v1 ++ (genV,false) :: wtail)) :=
    artinReduced_append_v hu0_red hu0_noV hstep1 hv1_notV_app
   refine ⟨u0 ++ (genV,true) :: (v1 ++ (genV,false) :: wtail),hfull,?_,?_,?_⟩
   ·simp only [evalArtin_append,evalArtin_cons,hu0_eval,hv1_eval,hwtail_eval,evalGB]
    simp only [evalLit,Bool.false_eq_true,↓reduceIte]
    rw [hb1_conj];unfold genV_GL;group
   ·intro h0
    have:=congrArg List.length h0;simp at this
   ·intro hg0_ne s r heq
    have hu0_ne : u0 ≠ []:=by intro h0;subst h0;exact hg0_ne hu0_eval.symm
    cases u0 with
    | nil=>exact hu0_ne rfl
    | cons x xs =>
     injection heq with hx
     exact hu0_noV x (List.mem_cons_self ..) (congrArg Prod.fst hx)
lemma freeGroup_reduce_length_le {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
  (FreeGroup.reduce L).length ≤ L.length:=by
 suffices ∀ r,FreeGroup.Red L r → r.length ≤ L.length from this _ FreeGroup.reduce.red
 intro r hred
 induction hred with
 | refl=>exact le_refl _
 | tail _ hstep ih =>
  cases hstep
  simp only [List.length_append,List.length_cons] at ih ⊢
  omega
lemma freeGroup_mk_singleton_mul_inv {α : Type*} (a : α) (b : Bool) :
  FreeGroup.mk [(a,b)] * FreeGroup.mk [(a,!b)]=1:=by
 have hinv : FreeGroup.mk [(a,!b)]=(FreeGroup.mk [(a,b)])⁻¹ := by
  rw [FreeGroup.inv_mk];rfl
 rw [hinv,mul_inv_cancel]
lemma freeGroup_isReduced_append_iff {α : Type*} [DecidableEq α]
  {u v : List (α × Bool)} (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
  FreeGroup.IsReduced (u ++ v) ↔
   ∀ (a : α) (b : Bool) (u' v' : List (α × Bool)),
    u=u' ++ [(a,b)] → v=(a,!b) :: v' → False:=by
 induction u with
 | nil =>
  simp only [List.nil_append,hv,true_iff]
  intro a b u' _ hnil;cases u' <;> simp at hnil
 | cons x xs ih =>
  cases xs with
  | nil =>
   cases v with
   | nil =>
    simp only [List.append_nil,hu,true_iff]
    intro a b _ _ _ hv_nil;cases hv_nil
   | cons y ys =>
    simp only [List.singleton_append,FreeGroup.IsReduced,List.isChain_cons_cons] at hv ⊢
    constructor
    ·rintro ⟨hxy,_⟩ a b u' v' hu_eq hv_eq
     have hu' : u'=[]:=by
      have:=congrArg List.length hu_eq;simp at this
      exact this
     subst hu'
     simp only [List.nil_append,List.cons.injEq] at hu_eq hv_eq
     rcases hu_eq with ⟨rfl,_⟩
     rcases hv_eq with ⟨rfl,_⟩
     have hb:=hxy rfl
     cases b <;> simp at hb
    ·intro h
     refine ⟨fun h1 => ?_,hv⟩
     by_contra hne
     rcases x with ⟨xa,xb⟩
     rcases y with ⟨ya,yb⟩
     dsimp at h1 hne;subst h1
     have hyb : yb = !xb:=by cases xb <;> cases yb <;> simp at hne ⊢
     subst hyb
     exact h xa xb [] ys rfl rfl
  | cons x2 xs' =>
   simp only [FreeGroup.IsReduced,List.cons_append,List.isChain_cons_cons] at hu ⊢
   have hu_cons : FreeGroup.IsReduced (x2 :: xs'):=hu.2
   change (x.1=x2.1 → x.2=x2.2) ∧ FreeGroup.IsReduced ((x2 :: xs') ++ v) ↔ _
   rw [ih hu_cons]
   simp only [eq_true hu.1,true_and]
   constructor
   ·intro h a b u' v' hu_eq hv_eq
    cases u' with
    | nil=>simp at hu_eq
    | cons u0 u'' =>
     simp only [List.cons_append,List.cons.injEq] at hu_eq
     exact h a b u'' v' hu_eq.2 hv_eq
   ·intro h a b u' v' hu_eq hv_eq
    exact h a b (x :: u') v' (by simp [hu_eq]) hv_eq
theorem freeGroup_commute_rel {α : Type*} [DecidableEq α] {x y : FreeGroup α}
  (hcomm : x * y=y * x) :
  ∃ a b : ℤ,(a ≠ 0 ∨ b ≠ 0) ∧ x ^ a * y ^ b=1:=by
 suffices ∀ (n : ℕ) (x y : FreeGroup α),
   x.toWord.length + y.toWord.length=n → x * y=y * x →
   ∃ a b : ℤ,(a ≠ 0 ∨ b ≠ 0) ∧ x ^ a * y ^ b=1 by
  exact this _ x y rfl hcomm
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro x y hlen hcomm
  by_cases hx1 : x=1
  ·exact ⟨1,0,Or.inl one_ne_zero,by simp [hx1]⟩
  by_cases hy1 : y=1
  ·exact ⟨0,1,Or.inr one_ne_zero,by simp [hy1]⟩
  set wx:=x.toWord
  set wy:=y.toWord
  have hwx_red : FreeGroup.IsReduced wx:=FreeGroup.isReduced_toWord
  have hwy_red : FreeGroup.IsReduced wy:=FreeGroup.isReduced_toWord
  have hwx_ne : wx ≠ []:=fun h0=>hx1 (by rw [← FreeGroup.mk_toWord (x:=x)];change FreeGroup.mk wx=1;rw [h0];rfl)
  have hwy_ne : wy ≠ []:=fun h0=>hy1 (by rw [← FreeGroup.mk_toWord (x:=y)];change FreeGroup.mk wy=1;rw [h0];rfl)
  have hreduce_len_lt : ∀ {u v : List (α × Bool)},
    FreeGroup.IsReduced u → FreeGroup.IsReduced v →
    ¬ FreeGroup.IsReduced (u ++ v) →
    (FreeGroup.reduce (u ++ v)).length < u.length + v.length:=by
   intro u v hu hv hnred
   have hex : ∃ a b u' v',u=u' ++ [(a,b)] ∧ v=(a,!b) :: v':=by
    by_contra hnone
    apply hnred
    rw [freeGroup_isReduced_append_iff hu hv]
    intro a b u' v' hu' hv'
    exact hnone ⟨a,b,u',v',hu',hv'⟩
   rcases hex with ⟨a,b,u',v',rfl,rfl⟩
   have hmk_eq : FreeGroup.mk ((u' ++ [(a,b)]) ++ (a,!b) :: v')=FreeGroup.mk (u' ++ v'):=by
    rw [← FreeGroup.mul_mk,← FreeGroup.mul_mk,show (a,!b) :: v'=[(a,!b)] ++ v' from rfl,
     ← FreeGroup.mul_mk,mul_assoc,← mul_assoc (FreeGroup.mk [(a,b)]),
     freeGroup_mk_singleton_mul_inv,one_mul,FreeGroup.mul_mk]
   have hstep : FreeGroup.reduce ((u' ++ [(a,b)]) ++ (a,!b) :: v') =
     FreeGroup.reduce (u' ++ v'):=by
    rw [← FreeGroup.toWord_mk,← FreeGroup.toWord_mk,hmk_eq]
   rw [hstep]
   have hle2:=freeGroup_reduce_length_le (u' ++ v')
   simp only [List.length_append,List.length_cons,List.length_nil] at hle2 ⊢
   omega
  have hhandle_both_reduced : ∀ (x' y' : FreeGroup α),
    x' ≠ 1 → y' ≠ 1 →
    x'.toWord.length + y'.toWord.length=n →
    x' * y'=y' * x' →
    FreeGroup.IsReduced (x'.toWord ++ y'.toWord) →
    FreeGroup.IsReduced (y'.toWord ++ x'.toWord) →
    ∃ a b : ℤ,(a ≠ 0 ∨ b ≠ 0) ∧ x' ^ a * y' ^ b=1:=by
   intro x' y' hx'1 hy'1 hlen' hcomm' hred1 hred2
   have hxy_word : (x' * y').toWord=x'.toWord ++ y'.toWord:=by
    conv_lhs=>rw [← FreeGroup.mk_toWord (x:=x'),← FreeGroup.mk_toWord (x:=y')]
    rw [FreeGroup.mul_mk,FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp hred1]
   have hyx_word : (y' * x').toWord=y'.toWord ++ x'.toWord:=by
    conv_lhs=>rw [← FreeGroup.mk_toWord (x:=x'),← FreeGroup.mk_toWord (x:=y')]
    rw [FreeGroup.mul_mk,FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp hred2]
   have hlist_eq : x'.toWord ++ y'.toWord=y'.toWord ++ x'.toWord:=by
    rw [← hxy_word,← hyx_word,hcomm']
   have hx'_pos : 0 < x'.toWord.length :=
    List.length_pos_of_ne_nil (fun h0=>hx'1 (by rw [← FreeGroup.mk_toWord (x:=x'),h0];rfl))
   have hy'_pos : 0 < y'.toWord.length :=
    List.length_pos_of_ne_nil (fun h0=>hy'1 (by rw [← FreeGroup.mk_toWord (x:=y'),h0];rfl))
   by_cases hle : x'.toWord.length ≤ y'.toWord.length
   ·have hpre : x'.toWord=y'.toWord.take x'.toWord.length:=by
     have ht:=congrArg (List.take x'.toWord.length) hlist_eq
     simpa [List.take_left,List.take_append_of_le_length hle] using ht
    set r:=y'.toWord.drop x'.toWord.length
    have hy'_split : y'.toWord=x'.toWord ++ r:=by
     rw [hpre,List.take_append_drop]
    have hy'_eq : x'⁻¹ * y'=FreeGroup.mk r:=by
     have : y'=x' * FreeGroup.mk r:=by
      rw [← FreeGroup.mk_toWord (x:=y'),hy'_split,← FreeGroup.mul_mk,FreeGroup.mk_toWord]
     rw [this,inv_mul_cancel_left]
    have hr_len : (x'⁻¹ * y').toWord.length ≤ r.length:=by
     rw [hy'_eq,FreeGroup.toWord_mk]
     exact freeGroup_reduce_length_le r
    have hlt_sum : x'.toWord.length + (x'⁻¹ * y').toWord.length < n:=by
     have : y'.toWord.length=x'.toWord.length + r.length:=by
      rw [hy'_split,List.length_append]
     omega
    have hcomm2 : x' * (x'⁻¹ * y')=(x'⁻¹ * y') * x':=by
     calc x' * (x'⁻¹ * y')=y':=by group
      _ = x'⁻¹ * (x' * y'):=by group
      _ = x'⁻¹ * (y' * x'):=by rw [hcomm']
      _ = (x'⁻¹ * y') * x':=by group
    obtain ⟨a,b,hab,hrel⟩:=ih _ hlt_sum x' (x'⁻¹ * y') rfl hcomm2
    refine ⟨a - b,b,?_,?_⟩
    ·by_cases hb0 : b=0
     ·left;subst hb0;simpa using hab
     ·exact Or.inr hb0
    ·have hc : Commute x'⁻¹ y':=by
      change x'⁻¹ * y'=y' * x'⁻¹
      calc x'⁻¹ * y'=x'⁻¹ * (y' * x') * x'⁻¹ := by group
       _ = x'⁻¹ * (x' * y') * x'⁻¹ := by rw [← hcomm']
       _ = y' * x'⁻¹ := by group
     rw [hc.mul_zpow,inv_zpow,← zpow_neg,← mul_assoc,← zpow_add,
      show a + -b=a - b by omega] at hrel
     exact hrel
   ·have hle' : y'.toWord.length ≤ x'.toWord.length:=Nat.le_of_not_ge hle
    have hpre : y'.toWord=x'.toWord.take y'.toWord.length:=by
     have ht:=congrArg (List.take y'.toWord.length) hlist_eq.symm
     simpa [List.take_left,List.take_append_of_le_length hle'] using ht
    set r:=x'.toWord.drop y'.toWord.length
    have hx'_split : x'.toWord=y'.toWord ++ r:=by
     rw [hpre,List.take_append_drop]
    have hx'_eq : y'⁻¹ * x'=FreeGroup.mk r:=by
     have : x'=y' * FreeGroup.mk r:=by
      rw [← FreeGroup.mk_toWord (x:=x'),hx'_split,← FreeGroup.mul_mk,FreeGroup.mk_toWord]
     rw [this,inv_mul_cancel_left]
    have hr_len : (y'⁻¹ * x').toWord.length ≤ r.length:=by
     rw [hx'_eq,FreeGroup.toWord_mk]
     exact freeGroup_reduce_length_le r
    have hlt_sum : (y'⁻¹ * x').toWord.length + y'.toWord.length < n:=by
     have : x'.toWord.length=y'.toWord.length + r.length:=by
      rw [hx'_split,List.length_append]
     omega
    have hcomm2 : (y'⁻¹ * x') * y'=y' * (y'⁻¹ * x'):=by
     calc (y'⁻¹ * x') * y'=y'⁻¹ * (x' * y'):=by group
      _ = y'⁻¹ * (y' * x'):=by rw [hcomm']
      _ = x':=by group
      _ = y' * (y'⁻¹ * x'):=by group
    obtain ⟨a,b,hab,hrel⟩:=ih _ hlt_sum (y'⁻¹ * x') y' rfl hcomm2
    refine ⟨a,b - a,?_,?_⟩
    ·by_cases ha0 : a=0
     ·right;subst ha0;simpa using hab
     ·exact Or.inl ha0
    ·have hc : Commute y'⁻¹ x':=by
      change y'⁻¹ * x'=x' * y'⁻¹
      calc y'⁻¹ * x'=y'⁻¹ * (x' * y') * y'⁻¹ := by group
       _ = y'⁻¹ * (y' * x') * y'⁻¹ := by rw [hcomm']
       _ = x' * y'⁻¹ := by group
     have hcy : Commute (x' ^ a) (y' ^ (-a)) :=
      ((show Commute x' y' from hcomm').zpow_left a).zpow_right (-a)
     rw [hc.mul_zpow,inv_zpow,← zpow_neg,hcy.symm.eq,mul_assoc,← zpow_add,
      show -a + b=b - a by omega] at hrel
     exact hrel
  by_cases hred1 : FreeGroup.IsReduced (wx ++ wy)
  ·have hred2 : FreeGroup.IsReduced (wy ++ wx):=by
    by_contra hnred2
    have h1 : (x * y).toWord.length=wx.length + wy.length:=by
     rw [← FreeGroup.mk_toWord (x:=x),← FreeGroup.mk_toWord (x:=y),
      FreeGroup.mul_mk,FreeGroup.toWord_mk,
      FreeGroup.isReduced_iff_reduce_eq.mp hred1,List.length_append]
    have h2 : (y * x).toWord.length < wy.length + wx.length:=by
     rw [← FreeGroup.mk_toWord (x:=x),← FreeGroup.mk_toWord (x:=y),
      FreeGroup.mul_mk,FreeGroup.toWord_mk]
     exact hreduce_len_lt hwy_red hwx_red hnred2
    rw [hcomm] at h1;omega
   exact hhandle_both_reduced x y hx1 hy1 hlen hcomm hred1 hred2
  ·
   have hnred2 : ¬ FreeGroup.IsReduced (wy ++ wx):=by
    intro hred2
    have h1 : (x * y).toWord.length < wx.length + wy.length:=by
     rw [← FreeGroup.mk_toWord (x:=x),← FreeGroup.mk_toWord (x:=y),
      FreeGroup.mul_mk,FreeGroup.toWord_mk]
     exact hreduce_len_lt hwx_red hwy_red hred1
    have h2 : (y * x).toWord.length=wy.length + wx.length:=by
     rw [← FreeGroup.mk_toWord (x:=x),← FreeGroup.mk_toWord (x:=y),
      FreeGroup.mul_mk,FreeGroup.toWord_mk,
      FreeGroup.isReduced_iff_reduce_eq.mp hred2,List.length_append]
    rw [hcomm] at h1;omega
   have hex1 : ∃ a b u' v',wx=u' ++ [(a,b)] ∧ wy=(a,!b) :: v':=by
    by_contra hnone;apply hred1
    rw [freeGroup_isReduced_append_iff hwx_red hwy_red]
    intro a b u' v' hu' hv';exact hnone ⟨a,b,u',v',hu',hv'⟩
   have hex2 : ∃ c d v'' u'',wy=v'' ++ [(c,d)] ∧ wx=(c,!d) :: u'':=by
    by_contra hnone;apply hnred2
    rw [freeGroup_isReduced_append_iff hwy_red hwx_red]
    intro c d v'' u'' hv'' hu'';exact hnone ⟨c,d,v'',u'',hv'',hu''⟩
   rcases hex1 with ⟨a,b,u',v',hwx_end,hwy_head⟩
   rcases hex2 with ⟨c,d,v'',u'',hwy_end,hwx_head⟩
   by_cases hsame : (a,!b)=(c,!d)
   ·
    injection hsame with hac hbd
    subst hac
    have hbd' : b=d:=by cases b <;> cases d <;> simp at hbd ⊢
    subst hbd'
    have hwx_ge2 : 2 ≤ wx.length:=by
     cases u' with
     | nil =>
      simp only [List.nil_append] at hwx_end
      rw [hwx_end] at hwx_head
      injection hwx_head with hfirst
      have:=congrArg Prod.snd hfirst
      cases b <;> simp at this
     | cons _ _=>rw [hwx_end];simp
    have hwy_ge2 : 2 ≤ wy.length:=by
     cases v' with
     | nil =>
      rw [hwy_head] at hwy_end
      have hlen1:=congrArg List.length hwy_end
      simp only [List.length_cons,List.length_nil,List.length_append] at hlen1
      have hv''0 : v''=[]:=List.eq_nil_of_length_eq_zero (by omega)
      subst hv''0;simp only [List.nil_append,List.cons.injEq] at hwy_end
      have:=congrArg Prod.snd hwy_end.1
      cases b <;> simp at this
     | cons _ _=>rw [hwy_head];simp
    let g : FreeGroup α := FreeGroup.mk [(a,!b)]
    have hginv : g⁻¹ = FreeGroup.mk [(a,b)]:=by
     rw [FreeGroup.inv_mk];simp [FreeGroup.invRev]
    have hx_mid : ∃ mx : List (α × Bool),wx=[(a,!b)] ++ mx ++ [(a,b)]:=by
     cases u' with
     | nil=>rw [hwx_end] at hwx_ge2;simp at hwx_ge2
     | cons x0 mx =>
      rw [hwx_end,List.cons_append] at hwx_head
      injection hwx_head with hx0
      exact ⟨mx,by rw [hwx_end,hx0];simp⟩
    have hy_mid : ∃ my : List (α × Bool),wy=[(a,!b)] ++ my ++ [(a,b)]:=by
     cases v'' with
     | nil=>rw [hwy_end] at hwy_ge2;simp at hwy_ge2
     | cons y0 my =>
      rw [hwy_end,List.cons_append] at hwy_head
      injection hwy_head with hy0
      exact ⟨my,by rw [hwy_end,hy0];simp⟩
    rcases hx_mid with ⟨mx,hmx⟩
    rcases hy_mid with ⟨my,hmy⟩
    have hx'_eq : g⁻¹ * x * g=FreeGroup.mk mx:=by
     have hx_eq : x=g * FreeGroup.mk mx * g⁻¹ := by
      rw [← FreeGroup.mk_toWord (x:=x)]
      change FreeGroup.mk wx=_
      rw [hmx,← FreeGroup.mul_mk,← FreeGroup.mul_mk,← hginv]
     rw [hx_eq];group
    have hy'_eq : g⁻¹ * y * g=FreeGroup.mk my:=by
     have hy_eq : y=g * FreeGroup.mk my * g⁻¹ := by
      rw [← FreeGroup.mk_toWord (x:=y)]
      change FreeGroup.mk wy=_
      rw [hmy,← FreeGroup.mul_mk,← FreeGroup.mul_mk,← hginv]
     rw [hy_eq];group
    have hmx_len : (g⁻¹ * x * g).toWord.length ≤ mx.length:=by
     rw [hx'_eq,FreeGroup.toWord_mk];exact freeGroup_reduce_length_le mx
    have hmy_len : (g⁻¹ * y * g).toWord.length ≤ my.length:=by
     rw [hy'_eq,FreeGroup.toWord_mk];exact freeGroup_reduce_length_le my
    have hlt_conj : (g⁻¹ * x * g).toWord.length + (g⁻¹ * y * g).toWord.length < n:=by
     have h1 : wx.length=mx.length + 2:=by rw [hmx];simp
     have h2 : wy.length=my.length + 2:=by rw [hmy];simp
     omega
    have hcomm_conj : (g⁻¹ * x * g) * (g⁻¹ * y * g)=(g⁻¹ * y * g) * (g⁻¹ * x * g):=by
     calc (g⁻¹ * x * g) * (g⁻¹ * y * g)=g⁻¹ * (x * y) * g:=by group
      _ = g⁻¹ * (y * x) * g:=by rw [hcomm]
      _ = (g⁻¹ * y * g) * (g⁻¹ * x * g):=by group
    obtain ⟨ea,eb,hab,hrel⟩:=ih _ hlt_conj (g⁻¹ * x * g) (g⁻¹ * y * g) rfl hcomm_conj
    refine ⟨ea,eb,hab,?_⟩
    have hconj_zpow : ∀ (z : FreeGroup α) (k : ℤ),(g⁻¹ * z * g) ^ k=g⁻¹ * z ^ k * g:=by
     intro z k
     have hnat : ∀ m : ℕ,(g⁻¹ * z * g) ^ m=g⁻¹ * z ^ m * g:=by
      intro m;induction m with
      | zero=>simp
      | succ m ihm=>rw [pow_succ,ihm,pow_succ];group
     cases k with
     | ofNat m=>exact hnat m
     | negSucc m=>simp only [zpow_negSucc];rw [hnat (m + 1)];group
    rw [hconj_zpow,hconj_zpow] at hrel
    have h2 : g⁻¹ * (x ^ ea * y ^ eb) * g=1:=by
     calc g⁻¹ * (x ^ ea * y ^ eb) * g=(g⁻¹ * x ^ ea * g) * (g⁻¹ * y ^ eb * g):=by group
      _ = 1:=hrel
    have:=congrArg (fun z=>g * z * g⁻¹) h2
    simpa [mul_assoc] using this
   ·
    have hyinv_word : (y⁻¹).toWord=FreeGroup.invRev wy:=by
     rw [FreeGroup.toWord_inv]
    have hyinv_len : (y⁻¹).toWord.length=wy.length:=by
     rw [hyinv_word,FreeGroup.invRev];simp
    have hcomm_inv : x * y⁻¹ = y⁻¹ * x:=by
     calc x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by group
      _ = y⁻¹ * (x * y) * y⁻¹ := by rw [← hcomm]
      _ = y⁻¹ * x:=by group
    have hyinv_head : ∃ r,(y⁻¹).toWord=(c,!d) :: r:=by
     rw [hyinv_word,hwy_end]
     refine ⟨FreeGroup.invRev v'',?_⟩
     simp [FreeGroup.invRev]
    have hyinv_end : ∃ r,(y⁻¹).toWord=r ++ [(a,b)]:=by
     rw [hyinv_word,hwy_head]
     refine ⟨FreeGroup.invRev v',?_⟩
     simp [FreeGroup.invRev]
    have hred_xyinv : FreeGroup.IsReduced (wx ++ (y⁻¹).toWord):=by
     rw [freeGroup_isReduced_append_iff hwx_red FreeGroup.isReduced_toWord]
     intro p q up vp hwx' hyinv'
     have hlast_eq : (p,q)=(a,b):=by
      have:=congrArg (fun l=>l.reverse.head?) (hwx'.symm.trans hwx_end)
      simp at this;exact Prod.ext this.1 this.2
     rcases hyinv_head with ⟨r,hr⟩
     have hhead_eq : (p,!q)=(c,!d):=by
      have:=congrArg List.head? (hyinv'.symm.trans hr)
      simp at this;exact Prod.ext this.1 (by cases q <;> cases d <;> simp_all)
     injection hlast_eq with hpa hqb
     subst hpa;subst hqb
     exact hsame hhead_eq
    have hred_yinvx : FreeGroup.IsReduced ((y⁻¹).toWord ++ wx):=by
     rw [freeGroup_isReduced_append_iff FreeGroup.isReduced_toWord hwx_red]
     intro p q up vp hyinv' hwx'
     rcases hyinv_end with ⟨r,hr⟩
     have hlast_eq : (p,q)=(a,b):=by
      have:=congrArg (fun l=>l.reverse.head?) (hyinv'.symm.trans hr)
      simp at this;exact Prod.ext this.1 this.2
     have hhead_eq : (p,!q)=(c,!d):=by
      have:=congrArg List.head? (hwx'.symm.trans hwx_head)
      simp at this;exact Prod.ext this.1 (by cases q <;> cases d <;> simp_all)
     injection hlast_eq with hpa hqb
     subst hpa;subst hqb
     exact hsame hhead_eq
    have hyinv1 : y⁻¹ ≠ 1:=fun h=>hy1 (inv_eq_one.mp h)
    obtain ⟨ea,eb,hab,hrel⟩ :=
     hhandle_both_reduced x y⁻¹ hx1 hyinv1 (by rw [hyinv_len];exact hlen)
      hcomm_inv hred_xyinv hred_yinvx
    refine ⟨ea,-eb,?_,?_⟩
    ·rcases hab with ha | hb
     ·exact Or.inl ha
     ·exact Or.inr (neg_ne_zero.mpr hb)
    ·simpa [inv_zpow,zpow_neg] using hrel
theorem not_mulEquiv_freeGroup_of_Z2 {G : Type*} [Group G]
  (s₁ s₂ : G) (hcomm : s₁ * s₂ = s₂ * s₁)
  (hindep : ∀ a b : ℤ,s₁ ^ a * s₂ ^ b=1 → a=0 ∧ b=0) :
  IsEmpty (G ≃* FreeGroup (Fin 2)):=by
 refine ⟨fun e => ?_⟩
 have he_comm : e s₁ * e s₂ = e s₂ * e s₁ := by
  rw [← map_mul,hcomm,map_mul]
 obtain ⟨a,b,hab,hrel⟩:=freeGroup_commute_rel he_comm
 have hG : s₁ ^ a * s₂ ^ b=1:=by
  apply e.injective
  rw [map_mul,map_zpow,map_zpow,map_one]
  exact hrel
 obtain ⟨ha,hb⟩:=hindep a b hG
 rcases hab with h | h
 ·exact h ha
 ·exact h hb
def extRule (rules : List ProgRule) (i : Fin (rules.length + 1)) : ProgRule :=
 match h : i.1 with
 | 0 =>
   { alpha:=0,p:=1,beta:=0,q:=1,hp:=Nat.zero_lt_one,hq:=Nat.zero_lt_one }
 | k + 1=>rules[k]'(by omega)
lemma extRule_zero (rules : List ProgRule) :
  extRule rules ⟨0,Nat.zero_lt_succ _⟩ =
   { alpha:=0,p:=1,beta:=0,q:=1,hp:=Nat.zero_lt_one,hq:=Nat.zero_lt_one } := rfl
lemma extRule_succ (rules : List ProgRule) (k : ℕ) (hk : k < rules.length) :
  extRule rules ⟨k + 1,Nat.succ_lt_succ hk⟩=rules[k]'hk:=rfl
inductive YVert (rules : List ProgRule) where
 | A (x y : ℤ)
 | C (i : Fin (rules.length + 1)) (x : ℤ) (y : ℕ) (hy0 : 0 < y) (hyq : y < (extRule rules i).q)
 | D (x y : ℤ) (hnot : x < 0 ∨ (rules.length : ℤ) < x)
 deriving DecidableEq
def embA (rules : List ProgRule) (x y : ℤ) : YVert rules := .A x y
lemma embA_inj {rules : List ProgRule} {x₁ y₁ x₂ y₂ : ℤ}
  (h : embA rules x₁ y₁ = embA rules x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
 injection h with hx hy;exact ⟨hx,hy⟩
def embC (rules : List ProgRule) (i : Fin (rules.length + 1)) (x y : ℤ) : YVert rules :=
 let r:=extRule rules i
 let qz : ℤ := (r.q : ℤ)
 let k : ℤ := y / qz
 let rem : ℕ := (y % qz).toNat
 if h0 : rem=0 then
  .A (x + (r.p : ℤ) * k) (i.1 : ℤ)
 else
  .C i (x + (r.p : ℤ) * k) rem (Nat.pos_of_ne_zero h0) (by
   have hqpos : (0 : ℤ) < (r.q : ℤ):=Nat.cast_pos.mpr r.hq
   have hlt : y % (r.q : ℤ) < (r.q : ℤ):=Int.emod_lt_of_pos y hqpos
   have hnn : 0 ≤ y % (r.q : ℤ):=Int.emod_nonneg y (ne_of_gt hqpos)
   show (y % (r.q : ℤ)).toNat < (extRule rules i).q
   change (y % (r.q : ℤ)).toNat < r.q
   omega)
lemma embC_zero (rules : List ProgRule) (i : Fin (rules.length + 1)) (x : ℤ) :
  embC rules i x 0=embA rules x (i.1 : ℤ):=by
 unfold embC embA
 simp
lemma embC_period (rules : List ProgRule) (i : Fin (rules.length + 1)) (x y : ℤ) :
  embC rules i (x + ((extRule rules i).p : ℤ)) (y - ((extRule rules i).q : ℤ)) =
   embC rules i x y:=by
 have hqne : ((extRule rules i).q : ℤ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt (extRule rules i).hq)
 have hdiv : (y - ((extRule rules i).q : ℤ)) / ((extRule rules i).q : ℤ) =
   y / ((extRule rules i).q : ℤ) - 1:=by
  have h1 : y - ((extRule rules i).q : ℤ)=y + (-1) * ((extRule rules i).q : ℤ):=by ring
  rw [h1,Int.add_mul_ediv_right _ _ hqne];omega
 have hmod : (y - ((extRule rules i).q : ℤ)) % ((extRule rules i).q : ℤ) =
   y % ((extRule rules i).q : ℤ):=by
  have h1 : y - ((extRule rules i).q : ℤ)=y + (-1) * ((extRule rules i).q : ℤ):=by ring
  rw [h1,Int.add_mul_emod_self_right]
 simp only [embC,hdiv,hmod]
 split_ifs with h0
 ·congr 1;ring
 ·congr 1;ring
lemma embC_period_zmul (rules : List ProgRule) (i : Fin (rules.length + 1)) (x y k : ℤ) :
  embC rules i (x + ((extRule rules i).p : ℤ) * k) (y - ((extRule rules i).q : ℤ) * k) =
   embC rules i x y:=by
 have hqne : ((extRule rules i).q : ℤ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt (extRule rules i).hq)
 have hdiv : (y - ((extRule rules i).q : ℤ) * k) / ((extRule rules i).q : ℤ) =
   y / ((extRule rules i).q : ℤ) - k:=by
  have h1 : y - ((extRule rules i).q : ℤ) * k=y + (-k) * ((extRule rules i).q : ℤ):=by ring
  rw [h1,Int.add_mul_ediv_right _ _ hqne];omega
 have hmod : (y - ((extRule rules i).q : ℤ) * k) % ((extRule rules i).q : ℤ) =
   y % ((extRule rules i).q : ℤ):=by
  have h1 : y - ((extRule rules i).q : ℤ) * k=y + (-k) * ((extRule rules i).q : ℤ):=by ring
  rw [h1,Int.add_mul_emod_self_right]
 simp only [embC,hdiv,hmod]
 split_ifs with h0
 ·congr 1;ring
 ·congr 1;ring
lemma embC_eq_iff {rules : List ProgRule} {i₁ i₂ : Fin (rules.length + 1)} {x₁ y₁ x₂ y₂ : ℤ} :
  embC rules i₁ x₁ y₁ = embC rules i₂ x₂ y₂ ↔
   i₁ = i₂ ∧ ∃ k : ℤ,
    x₁ = x₂ + ((extRule rules i₁).p : ℤ) * k ∧
    y₁ = y₂ - ((extRule rules i₁).q : ℤ) * k:=by
 constructor
 ·intro heq
  dsimp only [embC] at heq
  have hq1 : (0 : ℤ) < ((extRule rules i₁).q : ℤ):=Nat.cast_pos.mpr (extRule rules i₁).hq
  have hq2 : (0 : ℤ) < ((extRule rules i₂).q : ℤ):=Nat.cast_pos.mpr (extRule rules i₂).hq
  have hnn1 : 0 ≤ y₁ % ((extRule rules i₁).q : ℤ):=Int.emod_nonneg y₁ (ne_of_gt hq1)
  have hnn2 : 0 ≤ y₂ % ((extRule rules i₂).q : ℤ):=Int.emod_nonneg y₂ (ne_of_gt hq2)
  by_cases h1 : (y₁ % ((extRule rules i₁).q : ℤ)).toNat=0 <;>
  by_cases h2 : (y₂ % ((extRule rules i₂).q : ℤ)).toNat=0
  ·simp only [dif_pos h1,dif_pos h2] at heq
   injection heq with hx hi
   have hi_eq : i₁ = i₂ := Fin.ext (by omega)
   subst hi_eq
   refine ⟨rfl,y₂ / ((extRule rules i₁).q : ℤ) - y₁ / ((extRule rules i₁).q : ℤ),?_,?_⟩
   ·linarith
   ·have hm1 : y₁ % ((extRule rules i₁).q : ℤ)=0:=by omega
    have hm2 : y₂ % ((extRule rules i₁).q : ℤ)=0:=by omega
    have hd1:=Int.mul_ediv_add_emod y₁ ((extRule rules i₁).q : ℤ)
    have hd2:=Int.mul_ediv_add_emod y₂ ((extRule rules i₁).q : ℤ)
    rw [hm1,add_zero] at hd1
    rw [hm2,add_zero] at hd2
    nlinarith
  ·simp only [dif_pos h1,dif_neg h2] at heq;exact absurd heq (by simp)
  ·simp only [dif_neg h1,dif_pos h2] at heq;exact absurd heq (by simp)
  ·simp only [dif_neg h1,dif_neg h2] at heq
   injection heq with hi hx hrem
   subst hi
   refine ⟨rfl,y₂ / ((extRule rules i₁).q : ℤ) - y₁ / ((extRule rules i₁).q : ℤ),?_,?_⟩
   ·linarith
   ·have hmeq : y₁ % ((extRule rules i₁).q : ℤ)=y₂ % ((extRule rules i₁).q : ℤ):=by omega
    have hd1:=Int.mul_ediv_add_emod y₁ ((extRule rules i₁).q : ℤ)
    have hd2:=Int.mul_ediv_add_emod y₂ ((extRule rules i₁).q : ℤ)
    nlinarith
 ·rintro ⟨rfl,k,rfl,rfl⟩
  exact embC_period_zmul rules i₁ x₂ y₂ k
def embD (rules : List ProgRule) (x y : ℤ) : YVert rules :=
 if h : 0 ≤ x ∧ x ≤ (rules.length : ℤ) then
  let i : Fin (rules.length + 1):=⟨x.toNat,by omega⟩
  embC rules i (extRule rules i).alpha (y - (extRule rules i).beta)
 else
  .D x y (by omega)
lemma embD_of_in (rules : List ProgRule) (i : Fin (rules.length + 1)) (y : ℤ) :
  embD rules (i.1 : ℤ) y=embC rules i (extRule rules i).alpha (y - (extRule rules i).beta):=by
 unfold embD
 have h : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (rules.length : ℤ):=⟨by omega,by omega⟩
 rw [dif_pos h]
 simp
lemma embD_zero_eq_embA (rules : List ProgRule) (j : ℤ) :
  embD rules 0 j=embA rules j 0:=by
 have h0:=embD_of_in rules ⟨0,Nat.zero_lt_succ _⟩ j
 simp only [embC,extRule_zero,Int.sub_zero,Nat.cast_one,Int.emod_one,
  Int.ediv_one,one_mul,zero_add,Nat.cast_zero] at h0
 exact h0
lemma embD_inj {rules : List ProgRule} {x₁ y₁ x₂ y₂ : ℤ}
  (h : embD rules x₁ y₁ = embD rules x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
 unfold embD at h
 split_ifs at h with h1 h2
 ·obtain ⟨hi,k,hx,hy⟩:=embC_eq_iff.mp h
  have hx_eq : x₁ = x₂ := by
   have:=congrArg Fin.val hi
   dsimp at this
   omega
  subst hx_eq
  have hp_ne : ((extRule rules ⟨x₁.toNat,by omega⟩).p : ℤ) ≠ 0:=by
   exact_mod_cast Nat.ne_of_gt (extRule rules ⟨x₁.toNat,by omega⟩).hp
  have hk0 : k=0:=by
   have hmul : ((extRule rules ⟨x₁.toNat,by omega⟩).p : ℤ) * k=0:=by linarith
   exact (mul_eq_zero.mp hmul).resolve_left hp_ne
  subst hk0
  exact ⟨rfl,by linarith⟩
 ·dsimp only [embC] at h;split_ifs at h
 ·dsimp only [embC] at h;split_ifs at h
 ·injection h with hx hy;exact ⟨hx,hy⟩
lemma embA_eq_embD_iff {rules : List ProgRule} {n yA xD m : ℤ} :
  embA rules n yA=embD rules xD m ↔
   ∃ (i : Fin (rules.length + 1)) (k : ℤ),
    yA=(i.1 : ℤ) ∧ xD=(i.1 : ℤ) ∧
    n=(extRule rules i).alpha + ((extRule rules i).p : ℤ) * k ∧
    m=(extRule rules i).beta + ((extRule rules i).q : ℤ) * k:=by
 constructor
 ·intro h
  unfold embD at h
  split_ifs at h with hD
  ·set i : Fin (rules.length + 1):=⟨xD.toNat,by omega⟩
   have hxi : xD=(i.1 : ℤ):=by dsimp [i];omega
   have hA_eq : embA rules n yA=embC rules i (extRule rules i).alpha (m - (extRule rules i).beta):=h
   dsimp only [embA,embC] at hA_eq
   split_ifs at hA_eq with hrem
   ·injection hA_eq with hnx hyi
    have hqpos : (0 : ℤ) < ((extRule rules i).q : ℤ):=Nat.cast_pos.mpr (extRule rules i).hq
    have hnn : 0 ≤ (m - (extRule rules i).beta) % ((extRule rules i).q : ℤ) :=
     Int.emod_nonneg _ (ne_of_gt hqpos)
    have hmod0 : (m - (extRule rules i).beta) % ((extRule rules i).q : ℤ)=0:=by omega
    set k:=(m - (extRule rules i).beta) / ((extRule rules i).q : ℤ)
    have hd:=Int.mul_ediv_add_emod (m - (extRule rules i).beta) ((extRule rules i).q : ℤ)
    rw [hmod0,add_zero] at hd
    refine ⟨i,k,hyi,hxi,hnx,by linarith⟩
  all_goals try cases h
 ·rintro ⟨i,k,rfl,rfl,rfl,rfl⟩
  rw [embD_of_in,← embC_zero]
  symm
  have hm : (extRule rules i).beta + ((extRule rules i).q : ℤ) * k - (extRule rules i).beta =
    0 - ((extRule rules i).q : ℤ) * (-k):=by ring
  rw [hm]
  have hx : (extRule rules i).alpha =
    ((extRule rules i).alpha + ((extRule rules i).p : ℤ) * k) + ((extRule rules i).p : ℤ) * (-k):=by ring
  conv_lhs=>rw [hx]
  exact embC_period_zmul rules i _ 0 (-k)
def inD? (rules : List ProgRule) : YVert rules → Option (ℤ × ℤ)
 | .D x y _=>some (x,y)
 | .A x y =>
   if h : 0 ≤ y ∧ y ≤ (rules.length : ℤ) then
    let i : Fin (rules.length + 1):=⟨y.toNat,by omega⟩
    let r:=extRule rules i
    if (x - r.alpha) % (r.p : ℤ)=0 then
     some ((i.1 : ℤ),r.beta + (r.q : ℤ) * ((x - r.alpha) / (r.p : ℤ)))
    else none
   else none
 | .C i x y _ _ =>
   let r:=extRule rules i
   if (x - r.alpha) % (r.p : ℤ)=0 then
    some ((i.1 : ℤ),r.beta + (r.q : ℤ) * ((x - r.alpha) / (r.p : ℤ)) + (y : ℤ))
   else none
lemma inD?_eq_some_iff {rules : List ProgRule} {v : YVert rules} {x y : ℤ} :
  inD? rules v=some (x,y) ↔ v=embD rules x y:=by
 constructor
 ·intro h
  cases v with
  | D xv yv hnot =>
   simp only [inD?,Option.some.injEq,Prod.mk.injEq] at h
   rcases h with ⟨rfl,rfl⟩
   unfold embD;rw [dif_neg (by omega)]
  | A xv yv =>
   simp only [inD?] at h
   split_ifs at h with h1 h2
   ·simp only [Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    set i : Fin (rules.length + 1):=⟨yv.toNat,by omega⟩
    set r:=extRule rules i
    set k:=(xv - r.alpha) / (r.p : ℤ)
    have hdiv:=Int.mul_ediv_add_emod (xv - r.alpha) (r.p : ℤ)
    rw [h2,add_zero] at hdiv
    have hxv : xv=r.alpha + (r.p : ℤ) * k:=by linarith
    have hyv : yv=(i.1 : ℤ):=by dsimp [i];omega
    exact embA_eq_embD_iff.mpr ⟨i,k,hyv,rfl,hxv,rfl⟩
  | C i xv yv hy0 hyq =>
   simp only [inD?] at h
   split_ifs at h with hdiv0
   ·simp only [Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    set r:=extRule rules i
    set k:=(xv - r.alpha) / (r.p : ℤ)
    have hdiv:=Int.mul_ediv_add_emod (xv - r.alpha) (r.p : ℤ)
    rw [hdiv0,add_zero] at hdiv
    have hxv : xv=r.alpha + (r.p : ℤ) * k:=by linarith
    rw [embD_of_in]
    have hsub : r.beta + (r.q : ℤ) * k + (yv : ℤ) - r.beta=(yv : ℤ) + (r.q : ℤ) * k:=by ring
    rw [show extRule rules i=r from rfl,hsub]
    unfold embC
    have hqpos : (0 : ℤ) < (r.q : ℤ):=Nat.cast_pos.mpr r.hq
    have hqne : (r.q : ℤ) ≠ 0:=ne_of_gt hqpos
    have hdk : ((yv : ℤ) + (r.q : ℤ) * k) / (r.q : ℤ)=k:=by
     rw [mul_comm,Int.add_mul_ediv_right _ _ hqne,Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hyq)]
     omega
    have hmk : ((yv : ℤ) + (r.q : ℤ) * k) % (r.q : ℤ)=(yv : ℤ):=by
     rw [mul_comm,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hyq)]
    simp only [show extRule rules i=r from rfl,hdk,hmk,Int.toNat_natCast,
     Nat.ne_of_gt hy0,↓reduceDIte]
    exact congrArg (fun x'=>YVert.C i x' yv hy0 hyq) hxv
 ·rintro rfl
  unfold embD
  split_ifs with hD
  ·set i : Fin (rules.length + 1):=⟨x.toNat,by omega⟩
   have hxi : (i.1 : ℤ)=x:=by dsimp [i];omega
   set r:=extRule rules i
   set k:=(y - r.beta) / (r.q : ℤ)
   set rem:=((y - r.beta) % (r.q : ℤ)).toNat
   have hqpos : (0 : ℤ) < (r.q : ℤ):=Nat.cast_pos.mpr r.hq
   have hnn : 0 ≤ (y - r.beta) % (r.q : ℤ):=Int.emod_nonneg _ (ne_of_gt hqpos)
   have hpne : (r.p : ℤ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.hp)
   have hsub_alpha : r.alpha + (r.p : ℤ) * k - r.alpha=k * (r.p : ℤ):=by ring
   dsimp only [embC]
   split_ifs with h0
   ·simp only [inD?]
    rw [dif_pos (show (0 : ℤ) ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (rules.length : ℤ) from ⟨by omega,by omega⟩)]
    have hi_eq : (⟨((i.1 : ℤ)).toNat,by omega⟩ : Fin (rules.length + 1))=i:=Fin.ext (by simp)
    rw [hi_eq,show extRule rules i=r from rfl,hsub_alpha,Int.mul_emod_left,if_pos rfl,
     Int.mul_ediv_cancel _ hpne]
    congr 1;apply Prod.ext
    ·exact hxi
    ·have hmod0 : (y - r.beta) % (r.q : ℤ)=0:=by
      change ((y - r.beta) % (r.q : ℤ)).toNat=0 at h0
      omega
     have hd:=Int.mul_ediv_add_emod (y - r.beta) (r.q : ℤ)
     rw [hmod0,add_zero] at hd
     linarith
   ·simp only [inD?]
    rw [show extRule rules i=r from rfl,hsub_alpha,Int.mul_emod_left,if_pos rfl,
     Int.mul_ediv_cancel _ hpne]
    congr 1;apply Prod.ext
    ·exact hxi
    ·have hd:=Int.mul_ediv_add_emod (y - r.beta) (r.q : ℤ)
     have hrem_z : (rem : ℤ)=(y - r.beta) % (r.q : ℤ):=by dsimp [rem];omega
     linarith
  ·simp [inD?]
def stepY (rules : List ProgRule) (v : YVert rules) (l : ArtinLit) : Option (YVert rules) :=
 let δ : ℤ := if l.2 then 1 else -1
 match l.1.1 with
 | 0 =>
   match v with
   | .A x y=>some (.A x (y + δ))
   | _=>none
 | 1 =>
   match v with
   | .A x y=>some (.A (x + δ) y)
   | .C i x y hy0 hyq=>some (.C i (x + δ) y hy0 hyq)
   | .D .. => none
 | 2 =>
   match v with
   | .D x y hnot=>some (.D x (y + δ) hnot)
   | .C i x y _ _=>some (embC rules i x ((y : ℤ) + δ))
   | .A x y =>
     if h : 0 ≤ y ∧ y ≤ (rules.length : ℤ) then
      some (embC rules ⟨y.toNat,by omega⟩ x δ)
     else none
 | 3 =>
   (inD? rules v).map fun p=>embD rules (p.1 + δ) p.2
 | _=>none
def runY (rules : List ProgRule) (v : YVert rules) : List ArtinLit → Option (YVert rules)
 | []=>some v
 | l :: ws=>(stepY rules v l).bind fun v'=>runY rules v' ws
lemma runY_append (rules : List ProgRule) (v : YVert rules) (u w : List ArtinLit) :
  runY rules v (u ++ w)=(runY rules v u).bind fun v'=>runY rules v' w:=by
 induction u generalizing v with
 | nil=>rfl
 | cons l us ih =>
  simp only [List.cons_append,runY]
  cases stepY rules v l with
  | none=>rfl
  | some v'=>exact ih v'
lemma stepY_A_embA (rules : List ProgRule) (x y : ℤ) (b : Bool) :
  stepY rules (embA rules x y) (genA,b)=some (embA rules x (y + if b then 1 else -1)):=rfl
lemma stepY_B_embA (rules : List ProgRule) (x y : ℤ) (b : Bool) :
  stepY rules (embA rules x y) (genB,b)=some (embA rules (x + if b then 1 else -1) y):=rfl
lemma stepY_B_embC (rules : List ProgRule) (i : Fin (rules.length + 1)) (x y : ℤ) (b : Bool) :
  stepY rules (embC rules i x y) (genB,b)=some (embC rules i (x + if b then 1 else -1) y):=by
 by_cases h0 : (y % ((extRule rules i).q : ℤ)).toNat=0
 ·simp only [embC,dif_pos h0,stepY,genB,Option.some.injEq]
  exact congrArg (fun z=>YVert.A z (i.1 : ℤ)) (by ring)
 ·simp only [embC,dif_neg h0,stepY,genB,Option.some.injEq]
  congr 1;ring
lemma stepY_C_embC (rules : List ProgRule) (i : Fin (rules.length + 1)) (x y : ℤ) (b : Bool) :
  stepY rules (embC rules i x y) (genC,b)=some (embC rules i x (y + if b then 1 else -1)):=by
 set k : ℤ := y / ((extRule rules i).q : ℤ)
 set δ : ℤ := if b then 1 else -1
 have hqpos : (0 : ℤ) < ((extRule rules i).q : ℤ):=Nat.cast_pos.mpr (extRule rules i).hq
 have hnn : 0 ≤ y % ((extRule rules i).q : ℤ):=Int.emod_nonneg y (ne_of_gt hqpos)
 have hd:=Int.mul_ediv_add_emod y ((extRule rules i).q : ℤ)
 by_cases h0 : (y % ((extRule rules i).q : ℤ)).toNat=0
 ·simp only [embC,dif_pos h0,stepY,genC]
  rw [dif_pos (show 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (rules.length : ℤ) from ⟨by omega,by omega⟩)]
  simp only [Option.some.injEq]
  have hi : (⟨((i.1 : ℤ)).toNat,by simp;omega⟩ : Fin (rules.length + 1))=i:=Fin.ext (by simp)
  rw [hi]
  have hmod0 : y % ((extRule rules i).q : ℤ)=0:=by omega
  have hy_eq : y=((extRule rules i).q : ℤ) * k:=by linarith
  have h1:=embC_period_zmul rules i x (y + δ) k
  have h2 : y + δ - ((extRule rules i).q : ℤ) * k = δ := by linarith
  rw [h2] at h1
  exact h1
 ·simp only [embC,dif_neg h0,stepY,genC,Option.some.injEq]
  have hrem_z : (((y % ((extRule rules i).q : ℤ)).toNat : ℕ) : ℤ)=y % ((extRule rules i).q : ℤ):=by omega
  have h1:=embC_period_zmul rules i x (y + δ) k
  have h2 : y + δ - ((extRule rules i).q : ℤ) * k=(((y % ((extRule rules i).q : ℤ)).toNat : ℕ) : ℤ) + δ := by linarith
  rw [h2] at h1
  exact h1
lemma stepY_C_embD (rules : List ProgRule) (x y : ℤ) (b : Bool) :
  stepY rules (embD rules x y) (genC,b)=some (embD rules x (y + if b then 1 else -1)):=by
 by_cases hD : 0 ≤ x ∧ x ≤ (rules.length : ℤ)
 ·simp only [embD,dif_pos hD,stepY_C_embC,Option.some.injEq]
  have hsub : y - (extRule rules ⟨x.toNat,by omega⟩).beta + (if b then 1 else -1) =
    y + (if b then 1 else -1) - (extRule rules ⟨x.toNat,by omega⟩).beta:=by ring
  rw [hsub]
 ·simp only [embD,dif_neg hD,stepY,genC]
lemma stepY_D_embD (rules : List ProgRule) (x y : ℤ) (b : Bool) :
  stepY rules (embD rules x y) (genD,b)=some (embD rules (x + if b then 1 else -1) y):=by
 simp only [stepY,genD]
 rw [inD?_eq_some_iff.mpr rfl]
 rfl
lemma stepY_inv {rules : List ProgRule} {v w : YVert rules} {l : ArtinLit}
  (h : stepY rules v l=some w) : stepY rules w (litInv l)=some v:=by
 rcases l with ⟨g,b⟩
 fin_cases g
 ·
  cases v with
  | A x y =>
   simp only [stepY,Option.some.injEq] at h
   subst h;cases b <;> simp [stepY,litInv]
  | C _ _ _ _ _=>simp [stepY] at h
  | D _ _ _=>simp [stepY] at h
 ·
  cases v with
  | A x y =>
   simp only [stepY,Option.some.injEq] at h
   subst h;cases b <;> simp [stepY,litInv]
  | C i x y hy0 hyq =>
   simp only [stepY,Option.some.injEq] at h
   subst h;cases b <;> simp [stepY,litInv]
  | D _ _ _=>simp [stepY] at h
 ·
  cases v with
  | D x y hnot =>
   simp only [stepY,Option.some.injEq] at h
   subst h;cases b <;> simp [stepY,litInv]
  | A x y =>
   simp only [stepY] at h
   by_cases hy : 0 ≤ y ∧ y ≤ (rules.length : ℤ)
   ·rw [dif_pos hy,Option.some.injEq] at h
    subst h
    set i : Fin (rules.length + 1):=⟨y.toNat,by omega⟩
    have hiy : (i.1 : ℤ)=y:=by dsimp [i];omega
    have hst:=stepY_C_embC rules i x (if b then 1 else -1) (!b)
    have hcan : (if b then (1 : ℤ) else -1) + (if !b then 1 else -1)=0:=by cases b <;> simp
    rw [hcan,embC_zero,embA,hiy] at hst
    exact hst
   ·rw [dif_neg hy] at h;cases h
  | C i x y hy0 hyq =>
   simp only [stepY,Option.some.injEq] at h
   subst h
   have hst:=stepY_C_embC rules i x ((y : ℤ) + if b then 1 else -1) (!b)
   have hcancel : ((y : ℤ) + if b then 1 else -1) + (if !b then 1 else -1)=(y : ℤ):=by
    cases b <;> simp
   rw [hcancel] at hst
   have hemb : embC rules i x (y : ℤ) = .C i x y hy0 hyq:=by
    unfold embC
    have hd : (y : ℤ) / ((extRule rules i).q : ℤ)=0 :=
     Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hyq)
    have hm : (y : ℤ) % ((extRule rules i).q : ℤ)=(y : ℤ) :=
     Int.emod_eq_of_lt (by omega) (by exact_mod_cast hyq)
    simp [hd,hm,Nat.ne_of_gt hy0]
   rw [hemb] at hst
   exact hst
 ·
  simp only [stepY,Option.map_eq_some_iff] at h
  rcases h with ⟨⟨x,y⟩,hin,rfl⟩
  have hv : v=embD rules x y:=inD?_eq_some_iff.mp hin
  rw [hv]
  change stepY rules (embD rules (x + if b then 1 else -1) y) (genD,!b)=some (embD rules x y)
  rw [stepY_D_embD]
  have hcan : x + (if b then 1 else -1) + (if !b then 1 else -1)=x:=by cases b <;> simp
  rw [hcan]
 ·simp [stepY] at h
 ·simp [stepY] at h
abbrev FG (r : ℕ):=FreeGroup (Fin (2 * r + 1))
def fgZ (r : ℕ) (i : Fin (r + 1)) : FG r :=
 FreeGroup.of ⟨i.1,by omega⟩
def fgW (r : ℕ) (i : Fin r) : FG r :=
 FreeGroup.of ⟨r + 1 + i.1,by omega⟩
def cylPot (rules : List ProgRule) (i : Fin (rules.length + 1)) (y : ℤ) : FG rules.length :=
 (fgZ rules.length i) ^ (-(y / ((extRule rules i).q : ℤ)))
lemma cylPot_zero (rules : List ProgRule) (i : Fin (rules.length + 1)) :
  cylPot rules i 0=1:=by
 simp [cylPot]
def cocycleC_rem (rules : List ProgRule) (i : Fin (rules.length + 1)) (rem : ℕ) (b : Bool) :
  FG rules.length :=
 if b then
  if rem + 1=(extRule rules i).q then (fgZ rules.length i)⁻¹ else 1
 else
  if rem=0 then fgZ rules.length i else 1
lemma cocycleC_rem_eq_pot (rules : List ProgRule) (i : Fin (rules.length + 1)) (y : ℤ) (b : Bool) :
  cocycleC_rem rules i ((y % ((extRule rules i).q : ℤ)).toNat) b =
   (cylPot rules i y)⁻¹ * cylPot rules i (y + if b then 1 else -1):=by
 have hqpos : (0 : ℤ) < ((extRule rules i).q : ℤ):=Nat.cast_pos.mpr (extRule rules i).hq
 have hqne : ((extRule rules i).q : ℤ) ≠ 0:=ne_of_gt hqpos
 have hnn : 0 ≤ y % ((extRule rules i).q : ℤ):=Int.emod_nonneg y hqne
 have hlt : y % ((extRule rules i).q : ℤ) < ((extRule rules i).q : ℤ):=Int.emod_lt_of_pos y hqpos
 have hd:=Int.mul_ediv_add_emod y ((extRule rules i).q : ℤ)
 cases b
 ·
  simp only [cocycleC_rem,Bool.false_eq_true,↓reduceIte,cylPot,← zpow_neg,← zpow_add]
  split_ifs with h0
  ·have hmod0 : y % ((extRule rules i).q : ℤ)=0:=by omega
   have hdiv_sub : (y + -1) / ((extRule rules i).q : ℤ)=y / ((extRule rules i).q : ℤ) - 1:=by
    have h1 : y + -1=(((extRule rules i).q : ℤ) - 1) + (y / ((extRule rules i).q : ℤ) - 1) * ((extRule rules i).q : ℤ):=by linarith
    rw [h1,Int.add_mul_ediv_right _ _ hqne,
     Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
   rw [hdiv_sub];simp
  ·have hmod_pos : 0 < y % ((extRule rules i).q : ℤ):=by omega
   have hdiv_sub : (y + -1) / ((extRule rules i).q : ℤ)=y / ((extRule rules i).q : ℤ):=by
    have h1 : y + -1=(y % ((extRule rules i).q : ℤ) - 1) + (y / ((extRule rules i).q : ℤ)) * ((extRule rules i).q : ℤ):=by linarith
    rw [h1,Int.add_mul_ediv_right _ _ hqne,
     Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
   rw [hdiv_sub];simp
 ·
  simp only [cocycleC_rem,↓reduceIte,cylPot,← zpow_neg,← zpow_add]
  split_ifs with htop
  ·have hmod_top : y % ((extRule rules i).q : ℤ)=((extRule rules i).q : ℤ) - 1:=by omega
   have hdiv_add : (y + 1) / ((extRule rules i).q : ℤ)=y / ((extRule rules i).q : ℤ) + 1:=by
    have h1 : y + 1=0 + (y / ((extRule rules i).q : ℤ) + 1) * ((extRule rules i).q : ℤ):=by linarith
    rw [h1,Int.add_mul_ediv_right _ _ hqne,Int.zero_ediv,zero_add]
   rw [hdiv_add];simp
  ·have hmod_lt : y % ((extRule rules i).q : ℤ) + 1 < ((extRule rules i).q : ℤ):=by omega
   have hdiv_add : (y + 1) / ((extRule rules i).q : ℤ)=y / ((extRule rules i).q : ℤ):=by
    have h1 : y + 1=(y % ((extRule rules i).q : ℤ) + 1) + (y / ((extRule rules i).q : ℤ)) * ((extRule rules i).q : ℤ):=by linarith
    rw [h1,Int.add_mul_ediv_right _ _ hqne,
     Int.ediv_eq_zero_of_lt (by omega) hmod_lt,zero_add]
   rw [hdiv_add];simp
def planeDPot (rules : List ProgRule) (x y : ℤ) : FG rules.length :=
 if h : 0 ≤ x ∧ x ≤ (rules.length : ℤ) then
  let i : Fin (rules.length + 1):=⟨x.toNat,by omega⟩
  (cylPot rules i (-(extRule rules i).beta))⁻¹ * cylPot rules i (y - (extRule rules i).beta)
 else 1
lemma planeDPot_zero (rules : List ProgRule) (x : ℤ) : planeDPot rules x 0=1:=by
 unfold planeDPot
 split_ifs <;> simp
def baseTarget (rules : List ProgRule) (x : ℤ) : FG rules.length :=
 if h : 1 ≤ x ∧ x ≤ (rules.length : ℤ) then
  let idx : Fin rules.length:=⟨(x - 1).toNat,by omega⟩
  let i : Fin (rules.length + 1):=⟨x.toNat,by omega⟩
  (fgW rules.length idx)⁻¹ * cylPot rules i (-(extRule rules i).beta)
 else 1
def baseRowCocycle (rules : List ProgRule) (x : ℤ) : FG rules.length :=
 (baseTarget rules x)⁻¹ * baseTarget rules (x + 1)
def cocycleY (rules : List ProgRule) (v : YVert rules) (l : ArtinLit) : FG rules.length :=
 match l.1.1 with
 | 0=>1
 | 1=>1
 | 2 =>
   match v with
   | .D .. => 1
   | .C i _ y _ _=>cocycleC_rem rules i y l.2
   | .A _ y =>
     if h : 0 ≤ y ∧ y ≤ (rules.length : ℤ) then
      cocycleC_rem rules ⟨y.toNat,by omega⟩ 0 l.2
     else 1
 | 3 =>
   match inD? rules v with
   | none=>1
   | some (x,y) =>
     if l.2 then
      (planeDPot rules x y)⁻¹ * baseRowCocycle rules x * planeDPot rules (x + 1) y
     else
      (planeDPot rules x y)⁻¹ * (baseRowCocycle rules (x - 1))⁻¹ * planeDPot rules (x - 1) y
 | _=>1
def runCocycle (rules : List ProgRule) (v : YVert rules) : List ArtinLit → FG rules.length
 | []=>1
 | l :: ws =>
   match stepY rules v l with
   | none=>1
   | some v'=>cocycleY rules v l * runCocycle rules v' ws
lemma runCocycle_append {rules : List ProgRule} {v v' : YVert rules} {u w : List ArtinLit}
  (hu : runY rules v u=some v') :
  runCocycle rules v (u ++ w)=runCocycle rules v u * runCocycle rules v' w:=by
 induction u generalizing v with
 | nil =>
  simp only [runY,Option.some.injEq] at hu
  subst hu;simp [runCocycle]
 | cons l us ih =>
  simp only [List.cons_append,runY,runCocycle] at hu ⊢
  cases hst : stepY rules v l with
  | none=>rw [hst] at hu;cases hu
  | some v1 =>
   rw [hst] at hu
   simp only [Option.bind_some] at hu
   dsimp only
   rw [ih hu,mul_assoc]
lemma cocycleY_C_embC (rules : List ProgRule) (i : Fin (rules.length + 1)) (x y : ℤ) (b : Bool) :
  cocycleY rules (embC rules i x y) (genC,b) =
   (cylPot rules i y)⁻¹ * cylPot rules i (y + if b then 1 else -1):=by
 rw [← cocycleC_rem_eq_pot]
 by_cases h0 : (y % ((extRule rules i).q : ℤ)).toNat=0
 ·simp only [embC,dif_pos h0,cocycleY,genC]
  rw [dif_pos (show 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (rules.length : ℤ) from ⟨by omega,by omega⟩)]
  have hi : (⟨((i.1 : ℤ)).toNat,by simp;omega⟩ : Fin (rules.length + 1))=i:=Fin.ext (by simp)
  rw [hi,h0]
 ·simp only [embC,dif_neg h0,cocycleY,genC]
lemma cocycleY_C_embD (rules : List ProgRule) (x y : ℤ) (b : Bool) :
  cocycleY rules (embD rules x y) (genC,b) =
   (planeDPot rules x y)⁻¹ * planeDPot rules x (y + if b then 1 else -1):=by
 by_cases hD : 0 ≤ x ∧ x ≤ (rules.length : ℤ)
 ·simp only [embD,planeDPot,dif_pos hD]
  rw [cocycleY_C_embC]
  have hsub : y - (extRule rules ⟨x.toNat,by omega⟩).beta + (if b then 1 else -1) =
    y + (if b then 1 else -1) - (extRule rules ⟨x.toNat,by omega⟩).beta:=by ring
  rw [hsub];group
 ·simp only [embD,planeDPot,dif_neg hD,cocycleY,genC,inv_one,mul_one]
lemma cocycleY_D_embD (rules : List ProgRule) (x y : ℤ) (b : Bool) :
  cocycleY rules (embD rules x y) (genD,b) =
   if b then
    (planeDPot rules x y)⁻¹ * baseRowCocycle rules x * planeDPot rules (x + 1) y
   else
    (planeDPot rules x y)⁻¹ * (baseRowCocycle rules (x - 1))⁻¹ * planeDPot rules (x - 1) y:=by
 simp only [cocycleY,genD]
 rw [inD?_eq_some_iff.mpr rfl]
lemma cocycleY_inv {rules : List ProgRule} {v w : YVert rules} {l : ArtinLit}
  (h : stepY rules v l=some w) :
  cocycleY rules v l * cocycleY rules w (litInv l)=1:=by
 rcases l with ⟨g,b⟩
 fin_cases g
 ·simp [cocycleY,litInv]
 ·simp [cocycleY,litInv]
 ·
  cases v with
  | D x y hnot =>
   simp only [stepY,Option.some.injEq] at h
   subst h;simp [cocycleY,litInv]
  | A x y =>
   simp only [stepY] at h
   by_cases hy : 0 ≤ y ∧ y ≤ (rules.length : ℤ)
   ·rw [dif_pos hy,Option.some.injEq] at h
    subst h
    set i : Fin (rules.length + 1):=⟨y.toNat,by omega⟩
    have hiy : (i.1 : ℤ)=y:=by dsimp [i];omega
    have hv : YVert.A x y=embC rules i x 0:=by rw [embC_zero,embA,hiy]
    change cocycleY rules (YVert.A x y) (genC,b) *
     cocycleY rules (embC rules i x (if b then 1 else -1)) (genC,!b)=1
    rw [hv,cocycleY_C_embC,cocycleY_C_embC]
    have hcan : (if b then (1 : ℤ) else -1) + (if !b then 1 else -1)=0:=by cases b <;> simp
    rw [zero_add,hcan];group
   ·rw [dif_neg hy] at h;cases h
  | C i x y hy0 hyq =>
   simp only [stepY,Option.some.injEq] at h
   subst h
   have hv : YVert.C i x y hy0 hyq=embC rules i x (y : ℤ):=by
    unfold embC
    have hd : (y : ℤ) / ((extRule rules i).q : ℤ)=0 :=
     Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hyq)
    have hm : (y : ℤ) % ((extRule rules i).q : ℤ)=(y : ℤ) :=
     Int.emod_eq_of_lt (by omega) (by exact_mod_cast hyq)
    simp [hd,hm,Nat.ne_of_gt hy0]
   change cocycleY rules (YVert.C i x y hy0 hyq) (genC,b) *
    cocycleY rules (embC rules i x ((y : ℤ) + if b then 1 else -1)) (genC,!b)=1
   rw [hv,cocycleY_C_embC,cocycleY_C_embC]
   have hcan : ((y : ℤ) + if b then 1 else -1) + (if !b then 1 else -1)=(y : ℤ):=by
    cases b <;> simp
   rw [hcan];group
 ·
  simp only [stepY,Option.map_eq_some_iff] at h
  rcases h with ⟨⟨x,y⟩,hin,rfl⟩
  rw [inD?_eq_some_iff.mp hin]
  change cocycleY rules (embD rules x y) (genD,b) *
   cocycleY rules (embD rules (x + if b then 1 else -1) y) (genD,!b)=1
  rw [cocycleY_D_embD,cocycleY_D_embD]
  cases b <;> simp <;> group
 ·simp [stepY] at h
 ·simp [stepY] at h
lemma stepY_swap {rules : List ProgRule} {v v₁ w : YVert rules} {x y : ArtinLit}
  (hadj : artinAdj x.1 y.1=true)
  (h1 : stepY rules v x=some v₁) (h2 : stepY rules v₁ y=some w) :
  ∃ v₂ : YVert rules,stepY rules v y=some v₂ ∧ stepY rules v₂ x=some w ∧
   cocycleY rules v x * cocycleY rules v₁ y=cocycleY rules v y * cocycleY rules v₂ x:=by
 rcases x with ⟨gx,bx⟩
 rcases y with ⟨gy,by_⟩
 fin_cases gx <;> fin_cases gy <;> simp [artinAdj] at hadj
 ·
  cases v with
  | A xv yv =>
   simp only [stepY,Option.some.injEq] at h1;subst h1
   simp only [stepY,Option.some.injEq] at h2;subst h2
   refine ⟨.A (xv + if by_ then 1 else -1) yv,rfl,rfl,by simp [cocycleY]⟩
  | C _ _ _ _ _=>simp [stepY] at h1
  | D _ _ _=>simp [stepY] at h1
 ·
  simp [stepY] at h2
 ·
  cases v with
  | A xv yv =>
   simp only [stepY,Option.some.injEq] at h1;subst h1
   simp only [stepY,Option.some.injEq] at h2;subst h2
   refine ⟨.A xv (yv + if by_ then 1 else -1),rfl,rfl,by simp [cocycleY]⟩
  | C _ _ _ _ _ =>
   simp only [stepY,Option.some.injEq] at h1;subst h1
   simp [stepY] at h2
  | D _ _ _=>simp [stepY] at h1
 ·
  cases v with
  | A xv yv =>
   simp only [stepY,Option.some.injEq] at h1;subst h1
   simp only [stepY] at h2
   by_cases hy : 0 ≤ yv ∧ yv ≤ (rules.length : ℤ)
   ·rw [dif_pos hy,Option.some.injEq] at h2;subst h2
    set i : Fin (rules.length + 1):=⟨yv.toNat,by omega⟩
    have hiy : (i.1 : ℤ)=yv:=by dsimp [i];omega
    have hv : YVert.A xv yv=embC rules i xv 0:=by rw [embC_zero,embA,hiy]
    have hv1 : YVert.A (xv + if bx then 1 else -1) yv =
      embC rules i (xv + if bx then 1 else -1) 0:=by rw [embC_zero,embA,hiy]
    refine ⟨embC rules i xv (if by_ then 1 else -1),?_,?_,?_⟩
    ·change stepY rules (YVert.A xv yv) (genC,by_)=some (embC rules i xv (if by_ then 1 else -1))
     rw [hv];exact stepY_C_embC rules i xv 0 by_ |>.trans (by simp)
    ·exact stepY_B_embC rules i xv (if by_ then 1 else -1) bx
    ·change cocycleY rules (YVert.A xv yv) (genB,bx) *
      cocycleY rules (YVert.A (xv + if bx then 1 else -1) yv) (genC,by_) =
      cocycleY rules (YVert.A xv yv) (genC,by_) *
      cocycleY rules (embC rules i xv (if by_ then 1 else -1)) (genB,bx)
     rw [hv,hv1,cocycleY_C_embC,cocycleY_C_embC];simp [cocycleY,genB]
   ·rw [dif_neg hy] at h2;cases h2
  | C i xv yv hy0 hyq =>
   simp only [stepY,Option.some.injEq] at h1;subst h1
   simp only [stepY,Option.some.injEq] at h2;subst h2
   have hemb : ∀ x' : ℤ,YVert.C i x' yv hy0 hyq=embC rules i x' (yv : ℤ):=fun x'=>by
    unfold embC
    have hd : (yv : ℤ) / ((extRule rules i).q : ℤ)=0 :=
     Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hyq)
    have hm : (yv : ℤ) % ((extRule rules i).q : ℤ)=(yv : ℤ) :=
     Int.emod_eq_of_lt (by omega) (by exact_mod_cast hyq)
    simp [hd,hm,Nat.ne_of_gt hy0]
   refine ⟨embC rules i xv ((yv : ℤ) + if by_ then 1 else -1),?_,?_,?_⟩
   ·change stepY rules (YVert.C i xv yv hy0 hyq) (genC,by_)=_
    rw [hemb xv];exact stepY_C_embC rules i xv (yv : ℤ) by_
   ·exact stepY_B_embC rules i xv ((yv : ℤ) + if by_ then 1 else -1) bx
   ·change cocycleY rules (YVert.C i xv yv hy0 hyq) (genB,bx) *
     cocycleY rules (YVert.C i (xv + if bx then 1 else -1) yv hy0 hyq) (genC,by_) =
     cocycleY rules (YVert.C i xv yv hy0 hyq) (genC,by_) *
     cocycleY rules (embC rules i xv ((yv : ℤ) + if by_ then 1 else -1)) (genB,bx)
    rw [hemb xv,hemb (xv + if bx then 1 else -1),cocycleY_C_embC,cocycleY_C_embC]
    simp [cocycleY,genB]
  | D _ _ _=>simp [stepY] at h1
 ·
  cases v with
  | D _ _ _ =>
   simp only [stepY,Option.some.injEq] at h1;subst h1
   simp [stepY] at h2
  | A xv yv =>
   simp only [stepY] at h1
   by_cases hy : 0 ≤ yv ∧ yv ≤ (rules.length : ℤ)
   ·rw [dif_pos hy,Option.some.injEq] at h1;subst h1
    set i : Fin (rules.length + 1):=⟨yv.toNat,by omega⟩
    have hiy : (i.1 : ℤ)=yv:=by dsimp [i];omega
    have hv : YVert.A xv yv=embC rules i xv 0:=by rw [embC_zero,embA,hiy]
    have hw_eq : w=embC rules i (xv + if by_ then 1 else -1) (if bx then 1 else -1):=by
     change stepY rules (embC rules i xv (if bx then 1 else -1)) (genB,by_)=some w at h2
     rw [stepY_B_embC] at h2;exact (Option.some.inj h2).symm
    subst hw_eq
    refine ⟨embC rules i (xv + if by_ then 1 else -1) 0,?_,?_,?_⟩
    ·change stepY rules (YVert.A xv yv) (genB,by_)=_
     rw [hv];exact stepY_B_embC rules i xv 0 by_
    ·change stepY rules (embC rules i (xv + if by_ then 1 else -1) 0) (genC,bx)=_
     exact stepY_C_embC rules i (xv + if by_ then 1 else -1) 0 bx |>.trans (by simp)
    ·change cocycleY rules (YVert.A xv yv) (genC,bx) *
      cocycleY rules (embC rules i xv (if bx then 1 else -1)) (genB,by_) =
      cocycleY rules (YVert.A xv yv) (genB,by_) *
      cocycleY rules (embC rules i (xv + if by_ then 1 else -1) 0) (genC,bx)
     rw [hv,cocycleY_C_embC,cocycleY_C_embC];simp [cocycleY,genB]
   ·rw [dif_neg hy] at h1;cases h1
  | C i xv yv hy0 hyq =>
   simp only [stepY,Option.some.injEq] at h1;subst h1
   have hemb : ∀ x' : ℤ,YVert.C i x' yv hy0 hyq=embC rules i x' (yv : ℤ):=fun x'=>by
    unfold embC
    have hd : (yv : ℤ) / ((extRule rules i).q : ℤ)=0 :=
     Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hyq)
    have hm : (yv : ℤ) % ((extRule rules i).q : ℤ)=(yv : ℤ) :=
     Int.emod_eq_of_lt (by omega) (by exact_mod_cast hyq)
    simp [hd,hm,Nat.ne_of_gt hy0]
   have hw_eq : w=embC rules i (xv + if by_ then 1 else -1) ((yv : ℤ) + if bx then 1 else -1):=by
    change stepY rules (embC rules i xv ((yv : ℤ) + if bx then 1 else -1)) (genB,by_)=some w at h2
    rw [stepY_B_embC] at h2;exact (Option.some.inj h2).symm
   subst hw_eq
   refine ⟨embC rules i (xv + if by_ then 1 else -1) (yv : ℤ),?_,?_,?_⟩
   ·change stepY rules (YVert.C i xv yv hy0 hyq) (genB,by_)=_
    rw [hemb xv];exact stepY_B_embC rules i xv (yv : ℤ) by_
   ·change stepY rules (embC rules i (xv + if by_ then 1 else -1) (yv : ℤ)) (genC,bx)=_
    exact stepY_C_embC rules i (xv + if by_ then 1 else -1) (yv : ℤ) bx
   ·change cocycleY rules (YVert.C i xv yv hy0 hyq) (genC,bx) *
     cocycleY rules (embC rules i xv ((yv : ℤ) + if bx then 1 else -1)) (genB,by_) =
     cocycleY rules (YVert.C i xv yv hy0 hyq) (genB,by_) *
     cocycleY rules (embC rules i (xv + if by_ then 1 else -1) (yv : ℤ)) (genC,bx)
    rw [hemb xv,cocycleY_C_embC,cocycleY_C_embC];simp [cocycleY,genB]
 ·
  simp only [stepY,Option.map_eq_some_iff] at h2
  rcases h2 with ⟨⟨xd,yd⟩,hin,rfl⟩
  have hv1 : v₁ = embD rules xd yd:=inD?_eq_some_iff.mp hin
  have hinv:=stepY_inv h1
  rw [hv1] at hinv
  have hst_back:=stepY_C_embD rules xd yd (!bx)
  have hv : v=embD rules xd (yd + if !bx then 1 else -1):=by
   change stepY rules (embD rules xd yd) (genC,!bx)=some v at hinv
   rw [hst_back] at hinv;exact (Option.some.inj hinv).symm
  set y0:=yd + if !bx then 1 else -1
  have hyd : y0 + (if bx then 1 else -1)=yd:=by cases bx <;> simp [y0]
  rw [hv,hv1]
  refine ⟨embD rules (xd + if by_ then 1 else -1) y0,?_,?_,?_⟩
  ·exact stepY_D_embD rules xd y0 by_
  ·change stepY rules (embD rules (xd + if by_ then 1 else -1) y0) (genC,bx) =
    some (embD rules (xd + if by_ then 1 else -1) yd)
   rw [stepY_C_embD,hyd]
  ·change cocycleY rules (embD rules xd y0) (genC,bx) *
    cocycleY rules (embD rules xd yd) (genD,by_) =
    cocycleY rules (embD rules xd y0) (genD,by_) *
    cocycleY rules (embD rules (xd + if by_ then 1 else -1) y0) (genC,bx)
   rw [cocycleY_C_embD,cocycleY_D_embD,cocycleY_D_embD,cocycleY_C_embD,hyd]
   cases by_ <;> simp <;> group
 ·
  simp only [stepY,Option.map_eq_some_iff] at h1
  rcases h1 with ⟨⟨xd,yd⟩,hin,rfl⟩
  have hv : v=embD rules xd yd:=inD?_eq_some_iff.mp hin
  have hst_c:=stepY_C_embD rules (xd + if bx then 1 else -1) yd by_
  have hw_eq : w=embD rules (xd + if bx then 1 else -1) (yd + if by_ then 1 else -1):=by
   change stepY rules (embD rules (xd + if bx then 1 else -1) yd) (genC,by_)=some w at h2
   rw [hst_c] at h2;exact (Option.some.inj h2).symm
  subst hw_eq;rw [hv]
  refine ⟨embD rules xd (yd + if by_ then 1 else -1),?_,?_,?_⟩
  ·exact stepY_C_embD rules xd yd by_
  ·exact stepY_D_embD rules xd (yd + if by_ then 1 else -1) bx
  ·change cocycleY rules (embD rules xd yd) (genD,bx) *
    cocycleY rules (embD rules (xd + if bx then 1 else -1) yd) (genC,by_) =
    cocycleY rules (embD rules xd yd) (genC,by_) *
    cocycleY rules (embD rules xd (yd + if by_ then 1 else -1)) (genD,bx)
   rw [cocycleY_D_embD,cocycleY_C_embD,cocycleY_C_embD,cocycleY_D_embD]
   cases bx <;> simp <;> group
 ·simp [stepY] at h2
 ·simp [stepY] at h1
 ·simp [stepY] at h1
lemma runY_and_cocycle_of_artinStep {rules : List ProgRule} {v w : YVert rules}
  {u₁ u₂ : List ArtinLit} (hstep : ArtinStep u₁ u₂) (hrun : runY rules v u₁ = some w) :
  runY rules v u₂ = some w ∧ runCocycle rules v u₁ = runCocycle rules v u₂ := by
 cases hstep with
 | swap p q x y hadj =>
  rw [runY_append] at hrun
  cases hp : runY rules v p with
  | none=>rw [hp] at hrun;cases hrun
  | some vp =>
   rw [hp,Option.bind_some] at hrun
   simp only [runY] at hrun
   cases hx : stepY rules vp x with
   | none=>rw [hx] at hrun;cases hrun
   | some v1 =>
    rw [hx,Option.bind_some] at hrun
    cases hy : stepY rules v1 y with
    | none=>rw [hy] at hrun;cases hrun
    | some v2 =>
     rw [hy,Option.bind_some] at hrun
     obtain ⟨v1',hy',hx',hcoc⟩:=stepY_swap hadj hx hy
     have hrun2 : runY rules v (p ++ y :: x :: q)=some w:=by
      rw [runY_append,hp,Option.bind_some]
      simp only [runY,hy',Option.bind_some,hx',hrun]
     refine ⟨hrun2,?_⟩
     rw [runCocycle_append hp,runCocycle_append hp]
     simp only [runCocycle,hx,hy,hy',hx',← mul_assoc,hcoc]
 | cancel p q l =>
  rw [runY_append] at hrun
  cases hp : runY rules v p with
  | none=>rw [hp] at hrun;cases hrun
  | some vp =>
   rw [hp,Option.bind_some] at hrun
   simp only [runY] at hrun
   cases hl : stepY rules vp l with
   | none=>rw [hl] at hrun;cases hrun
   | some v1 =>
    rw [hl,Option.bind_some] at hrun
    have hlinv:=stepY_inv hl
    rw [hlinv,Option.bind_some] at hrun
    have hrun2 : runY rules v (p ++ q)=some w:=by
     rw [runY_append,hp,Option.bind_some,hrun]
    refine ⟨hrun2,?_⟩
    rw [runCocycle_append hp,runCocycle_append hp]
    simp only [runCocycle,hl,hlinv,← mul_assoc,cocycleY_inv hl,mul_one]
lemma runY_and_cocycle_of_artinReduces {rules : List ProgRule} {v w : YVert rules}
  {u₁ u₂ : List ArtinLit} (hred : ArtinReduces u₁ u₂) (hrun : runY rules v u₁ = some w) :
  runY rules v u₂ = some w ∧ runCocycle rules v u₁ = runCocycle rules v u₂ := by
 induction hred with
 | refl=>exact ⟨hrun,rfl⟩
 | tail _ hstep ih =>
  obtain ⟨hmid,hcoc1⟩:=ih
  obtain ⟨hend,hcoc2⟩:=runY_and_cocycle_of_artinStep hstep hmid
  exact ⟨hend,hcoc1.trans hcoc2⟩
def powLit (g : ArtinGen) (k : ℤ) : List ArtinLit :=
 List.replicate k.natAbs (g,decide (0 ≤ k))
lemma evalArtin_powLit (g : ArtinGen) (k : ℤ) :
  evalArtin (powLit g k)=(artinGenGL g) ^ k:=by
 have hrep : ∀ (l : ArtinLit) (n : ℕ),evalArtin (List.replicate n l)=(evalLit l) ^ n:=by
  intro l n;induction n with
  | zero=>simp [evalArtin]
  | succ n ih=>rw [List.replicate_succ,evalArtin_cons,ih,pow_succ']
 unfold powLit;rw [hrep]
 cases k with
 | ofNat n=>simp [evalLit]
 | negSucc n=>simp [evalLit,zpow_negSucc]
lemma runY_powA (rules : List ProgRule) (x y k : ℤ) :
  runY rules (embA rules x y) (powLit genA k)=some (embA rules x (y + k)) ∧
  runCocycle rules (embA rules x y) (powLit genA k)=1:=by
 have hnat : ∀ (b : Bool) (n : ℕ) (y0 : ℤ),
   runY rules (embA rules x y0) (List.replicate n (genA,b)) =
    some (embA rules x (y0 + (n : ℤ) * if b then 1 else -1)) ∧
   runCocycle rules (embA rules x y0) (List.replicate n (genA,b))=1:=by
  intro b n
  induction n with
  | zero=>intro y0;simp [runY,runCocycle]
  | succ n ih =>
   intro y0
   rw [List.replicate_succ]
   simp only [runY,runCocycle,stepY_A_embA,Option.bind_some]
   obtain ⟨hr,hc⟩:=ih (y0 + if b then 1 else -1)
   have hadd : y0 + (if b then 1 else -1) + (n : ℤ) * (if b then 1 else -1) =
     y0 + ((n + 1 : ℕ) : ℤ) * (if b then 1 else -1):=by push_cast;ring
   exact ⟨by rw [hr,hadd],by rw [hc];simp [cocycleY,genA]⟩
 unfold powLit
 cases k with
 | ofNat n =>
  obtain ⟨hr,hc⟩:=hnat true n y
  simpa using And.intro hr hc
 | negSucc n =>
  obtain ⟨hr,hc⟩:=hnat false (n + 1) y
  simp only [Int.negSucc_not_nonneg,decide_false,Int.natAbs_negSucc]
  have hadd : y + ((n + 1 : ℕ) : ℤ) * (-1)=y + Int.negSucc n:=by
   rw [Int.negSucc_eq];push_cast;ring
  simp only [Bool.false_eq_true,↓reduceIte] at hr
  exact ⟨by rw [hr,hadd],hc⟩
lemma runY_powB_embA (rules : List ProgRule) (x y k : ℤ) :
  runY rules (embA rules x y) (powLit genB k)=some (embA rules (x + k) y) ∧
  runCocycle rules (embA rules x y) (powLit genB k)=1:=by
 have hnat : ∀ (b : Bool) (n : ℕ) (x0 : ℤ),
   runY rules (embA rules x0 y) (List.replicate n (genB,b)) =
    some (embA rules (x0 + (n : ℤ) * if b then 1 else -1) y) ∧
   runCocycle rules (embA rules x0 y) (List.replicate n (genB,b))=1:=by
  intro b n
  induction n with
  | zero=>intro x0;simp [runY,runCocycle]
  | succ n ih =>
   intro x0
   rw [List.replicate_succ]
   simp only [runY,runCocycle,stepY_B_embA,Option.bind_some]
   obtain ⟨hr,hc⟩:=ih (x0 + if b then 1 else -1)
   have hadd : x0 + (if b then 1 else -1) + (n : ℤ) * (if b then 1 else -1) =
     x0 + ((n + 1 : ℕ) : ℤ) * (if b then 1 else -1):=by push_cast;ring
   exact ⟨by rw [hr,hadd],by rw [hc];simp [cocycleY,genB]⟩
 unfold powLit
 cases k with
 | ofNat n =>
  obtain ⟨hr,hc⟩:=hnat true n x
  simpa using And.intro hr hc
 | negSucc n =>
  obtain ⟨hr,hc⟩:=hnat false (n + 1) x
  simp only [Int.negSucc_not_nonneg,decide_false,Int.natAbs_negSucc]
  have hadd : x + ((n + 1 : ℕ) : ℤ) * (-1)=x + Int.negSucc n:=by
   rw [Int.negSucc_eq];push_cast;ring
  simp only [Bool.false_eq_true,↓reduceIte] at hr
  exact ⟨by rw [hr,hadd],hc⟩
lemma runY_powC_embC (rules : List ProgRule) (i : Fin (rules.length + 1)) (x y k : ℤ) :
  runY rules (embC rules i x y) (powLit genC k)=some (embC rules i x (y + k)) ∧
  runCocycle rules (embC rules i x y) (powLit genC k) =
   (cylPot rules i y)⁻¹ * cylPot rules i (y + k):=by
 have hnat : ∀ (b : Bool) (n : ℕ) (y0 : ℤ),
   runY rules (embC rules i x y0) (List.replicate n (genC,b)) =
    some (embC rules i x (y0 + (n : ℤ) * if b then 1 else -1)) ∧
   runCocycle rules (embC rules i x y0) (List.replicate n (genC,b)) =
    (cylPot rules i y0)⁻¹ * cylPot rules i (y0 + (n : ℤ) * if b then 1 else -1):=by
  intro b n
  induction n with
  | zero=>intro y0;simp [runY,runCocycle]
  | succ n ih =>
   intro y0
   rw [List.replicate_succ]
   simp only [runY,runCocycle,stepY_C_embC,Option.bind_some,cocycleY_C_embC]
   obtain ⟨hr,hc⟩:=ih (y0 + if b then 1 else -1)
   have hadd : y0 + (if b then 1 else -1) + (n : ℤ) * (if b then 1 else -1) =
     y0 + ((n + 1 : ℕ) : ℤ) * (if b then 1 else -1):=by push_cast;ring
   refine ⟨by rw [hr,hadd],by rw [hc,hadd];group⟩
 unfold powLit
 cases k with
 | ofNat n =>
  obtain ⟨hr,hc⟩:=hnat true n y
  simpa using And.intro hr hc
 | negSucc n =>
  obtain ⟨hr,hc⟩:=hnat false (n + 1) y
  simp only [Int.negSucc_not_nonneg,decide_false,Int.natAbs_negSucc]
  have hadd : y + ((n + 1 : ℕ) : ℤ) * (-1)=y + Int.negSucc n:=by
   rw [Int.negSucc_eq];push_cast;ring
  simp only [Bool.false_eq_true,↓reduceIte] at hr hc
  exact ⟨by rw [hr,hadd],by rw [hc,hadd]⟩
lemma runY_powD_zero (rules : List ProgRule) (x k : ℤ) :
  runY rules (embD rules x 0) (powLit genD k)=some (embD rules (x + k) 0) ∧
  runCocycle rules (embD rules x 0) (powLit genD k) =
   (baseTarget rules x)⁻¹ * baseTarget rules (x + k):=by
 have hnat : ∀ (b : Bool) (n : ℕ) (x0 : ℤ),
   runY rules (embD rules x0 0) (List.replicate n (genD,b)) =
    some (embD rules (x0 + (n : ℤ) * if b then 1 else -1) 0) ∧
   runCocycle rules (embD rules x0 0) (List.replicate n (genD,b)) =
    (baseTarget rules x0)⁻¹ * baseTarget rules (x0 + (n : ℤ) * if b then 1 else -1):=by
  intro b n
  induction n with
  | zero=>intro x0;simp [runY,runCocycle]
  | succ n ih =>
   intro x0
   rw [List.replicate_succ]
   simp only [runY,runCocycle,stepY_D_embD,Option.bind_some,cocycleY_D_embD,
    planeDPot_zero,inv_one,one_mul,mul_one]
   obtain ⟨hr,hc⟩:=ih (x0 + if b then 1 else -1)
   have hadd : x0 + (if b then 1 else -1) + (n : ℤ) * (if b then 1 else -1) =
     x0 + ((n + 1 : ℕ) : ℤ) * (if b then 1 else -1):=by push_cast;ring
   refine ⟨by rw [hr,hadd],?_⟩
   rw [hc,hadd]
   cases b
   ·simp only [Bool.false_eq_true,↓reduceIte,baseRowCocycle,mul_inv_rev,inv_inv]
    have h1 : x0 - 1 + 1=x0:=by omega
    have h2 : x0 + -1=x0 - 1:=by omega
    rw [h1,h2];group
   ·simp only [↓reduceIte,baseRowCocycle];group
 unfold powLit
 cases k with
 | ofNat n =>
  obtain ⟨hr,hc⟩:=hnat true n x
  simpa using And.intro hr hc
 | negSucc n =>
  obtain ⟨hr,hc⟩:=hnat false (n + 1) x
  simp only [Int.negSucc_not_nonneg,decide_false,Int.natAbs_negSucc]
  have hadd : x + ((n + 1 : ℕ) : ℤ) * (-1)=x + Int.negSucc n:=by
   rw [Int.negSucc_eq];push_cast;ring
  simp only [Bool.false_eq_true,↓reduceIte] at hr hc
  exact ⟨by rw [hr,hadd],by rw [hc,hadd]⟩
def zWord (rules : List ProgRule) (i : Fin (rules.length + 1)) : List ArtinLit :=
 powLit genA (i.1 : ℤ) ++ powLit genB ((extRule rules i).p : ℤ) ++
  powLit genC (-((extRule rules i).q : ℤ)) ++ powLit genA (-(i.1 : ℤ))
def wWord (rules : List ProgRule) (j : Fin rules.length) : List ArtinLit :=
 let i : Fin (rules.length + 1):=⟨j.1 + 1,Nat.succ_lt_succ j.2⟩
 powLit genA (i.1 : ℤ) ++ powLit genB (extRule rules i).alpha ++
  powLit genC (-(extRule rules i).beta) ++ powLit genD (-(i.1 : ℤ))
def uBasisWord (rules : List ProgRule) (k : Fin (2 * rules.length + 1)) : List ArtinLit :=
 if h : k.1 < rules.length + 1 then
  zWord rules ⟨k.1,h⟩
 else
  wWord rules ⟨k.1 - (rules.length + 1),by omega⟩
def uBasisGL (rules : List ProgRule) (k : Fin (2 * rules.length + 1)) : IntegralGL 12 :=
 evalArtin (uBasisWord rules k)
def subgroupU (rules : List ProgRule) : Subgroup (IntegralGL 12) :=
 Subgroup.closure (Set.range (uBasisGL rules))
lemma runY_zWord (rules : List ProgRule) (i : Fin (rules.length + 1)) :
  runY rules (embA rules 0 0) (zWord rules i)=some (embA rules 0 0) ∧
  runCocycle rules (embA rules 0 0) (zWord rules i)=fgZ rules.length i:=by
 unfold zWord
 obtain ⟨hr1,hc1⟩:=runY_powA rules 0 0 (i.1 : ℤ)
 obtain ⟨hr2,hc2⟩:=runY_powB_embA rules 0 (i.1 : ℤ) ((extRule rules i).p : ℤ)
 obtain ⟨hr3,hc3⟩:=runY_powC_embC rules i ((extRule rules i).p : ℤ) 0 (-((extRule rules i).q : ℤ))
 obtain ⟨hr4,hc4⟩:=runY_powA rules 0 (i.1 : ℤ) (-(i.1 : ℤ))
 simp only [zero_add] at hr1 hr2 hr3 hc3
 rw [embC_zero] at hr3 hc3
 have hper : embC rules i ((extRule rules i).p : ℤ) (-((extRule rules i).q : ℤ)) =
   embA rules 0 (i.1 : ℤ):=by
  have h:=embC_period rules i 0 0
  simpa [embC_zero] using h
 rw [hper] at hr3
 have h12 : runY rules (embA rules 0 0) (powLit genA (i.1 : ℤ) ++ powLit genB ((extRule rules i).p : ℤ)) =
   some (embA rules ((extRule rules i).p : ℤ) (i.1 : ℤ)):=by
  rw [runY_append,hr1,Option.bind_some,hr2]
 have h123 : runY rules (embA rules 0 0)
   (powLit genA (i.1 : ℤ) ++ powLit genB ((extRule rules i).p : ℤ) ++
    powLit genC (-((extRule rules i).q : ℤ)))=some (embA rules 0 (i.1 : ℤ)):=by
  rw [runY_append,h12,Option.bind_some,hr3]
 refine ⟨by rw [runY_append,h123,Option.bind_some];simpa using hr4,?_⟩
 rw [runCocycle_append h123,runCocycle_append h12,runCocycle_append hr1,hc1,hc2,hc3,hc4]
 simp only [one_mul,mul_one,cylPot]
 have hqne : ((extRule rules i).q : ℤ) ≠ 0:=by exact_mod_cast Nat.ne_of_gt (extRule rules i).hq
 have hdiv : (-((extRule rules i).q : ℤ)) / ((extRule rules i).q : ℤ) = -1:=by
  rw [Int.neg_ediv_of_dvd (dvd_refl _),Int.ediv_self hqne]
 rw [hdiv];simp
lemma runY_wWord (rules : List ProgRule) (j : Fin rules.length) :
  runY rules (embA rules 0 0) (wWord rules j)=some (embA rules 0 0) ∧
  runCocycle rules (embA rules 0 0) (wWord rules j)=fgW rules.length j:=by
 unfold wWord
 set i : Fin (rules.length + 1):=⟨j.1 + 1,Nat.succ_lt_succ j.2⟩
 obtain ⟨hr1,hc1⟩:=runY_powA rules 0 0 (i.1 : ℤ)
 obtain ⟨hr2,hc2⟩:=runY_powB_embA rules 0 (i.1 : ℤ) (extRule rules i).alpha
 obtain ⟨hr3,hc3⟩:=runY_powC_embC rules i (extRule rules i).alpha 0 (-(extRule rules i).beta)
 obtain ⟨hr4,hc4⟩:=runY_powD_zero rules (i.1 : ℤ) (-(i.1 : ℤ))
 simp only [zero_add] at hr1 hr2 hr3 hc3
 rw [embC_zero] at hr3 hc3
 have hd_eq : embC rules i (extRule rules i).alpha (-(extRule rules i).beta) =
   embD rules (i.1 : ℤ) 0:=by
  rw [embD_of_in];simp
 rw [hd_eq] at hr3
 have h12 : runY rules (embA rules 0 0) (powLit genA (i.1 : ℤ) ++ powLit genB (extRule rules i).alpha) =
   some (embA rules (extRule rules i).alpha (i.1 : ℤ)):=by
  rw [runY_append,hr1,Option.bind_some,hr2]
 have h123 : runY rules (embA rules 0 0)
   (powLit genA (i.1 : ℤ) ++ powLit genB (extRule rules i).alpha ++
    powLit genC (-(extRule rules i).beta))=some (embD rules (i.1 : ℤ) 0):=by
  rw [runY_append,h12,Option.bind_some,hr3]
 have h0_eq : embD rules ((i.1 : ℤ) + -(i.1 : ℤ)) 0=embA rules 0 0:=by
  rw [add_neg_cancel,embD_zero_eq_embA]
 refine ⟨by rw [runY_append,h123,Option.bind_some,hr4,h0_eq],?_⟩
 rw [runCocycle_append h123,runCocycle_append h12,runCocycle_append hr1,hc1,hc2,hc3,hc4]
 simp only [one_mul,cylPot_zero,inv_one,add_neg_cancel]
 have hbt0 : baseTarget rules 0=1:=by unfold baseTarget;rw [dif_neg (by omega)]
 have hbti : baseTarget rules (i.1 : ℤ) =
   (fgW rules.length j)⁻¹ * cylPot rules i (-(extRule rules i).beta):=by
  unfold baseTarget
  have hi_bounds : 1 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ (rules.length : ℤ):=by
   have:=j.2;dsimp [i];omega
  rw [dif_pos hi_bounds]
  have hj : (⟨((i.1 : ℤ) - 1).toNat,by dsimp [i];have:=j.2;omega⟩ : Fin rules.length)=j :=
   Fin.ext (by dsimp [i];omega)
  have hi : (⟨((i.1 : ℤ)).toNat,by dsimp [i];have:=j.2;omega⟩ : Fin (rules.length + 1))=i :=
   Fin.ext (by simp)
  dsimp only;rw [hj,hi]
 rw [hbt0,hbti];group
lemma runY_uBasisWord (rules : List ProgRule) (k : Fin (2 * rules.length + 1)) :
  runY rules (embA rules 0 0) (uBasisWord rules k)=some (embA rules 0 0) ∧
  runCocycle rules (embA rules 0 0) (uBasisWord rules k)=FreeGroup.of k:=by
 unfold uBasisWord
 split_ifs with h
 ·obtain ⟨hr,hc⟩:=runY_zWord rules ⟨k.1,h⟩
  exact ⟨hr,hc⟩
 ·obtain ⟨hr,hc⟩:=runY_wWord rules ⟨k.1 - (rules.length + 1),by omega⟩
  refine ⟨hr,hc.trans ?_⟩
  unfold fgW
  congr 1;ext;dsimp;omega
lemma runY_wordInv {rules : List ProgRule} {v w : YVert rules} {u : List ArtinLit}
  (h : runY rules v u=some w) :
  runY rules w (wordInv u)=some v ∧
  runCocycle rules w (wordInv u)=(runCocycle rules v u)⁻¹ := by
 induction u generalizing v with
 | nil =>
  simp only [runY,Option.some.injEq] at h;subst h
  simp [wordInv,runY,runCocycle]
 | cons l us ih =>
  simp only [runY] at h
  cases hl : stepY rules v l with
  | none=>rw [hl] at h;cases h
  | some v1 =>
   rw [hl,Option.bind_some] at h
   obtain ⟨hback,hcoc⟩:=ih h
   have hlinv:=stepY_inv hl
   rw [wordInv_cons,runY_append,hback,Option.bind_some]
   refine ⟨by simp [runY,hlinv],?_⟩
   rw [runCocycle_append hback,hcoc]
   simp only [runCocycle,hl,hlinv,mul_one,mul_inv_rev]
   have hinv:=cocycleY_inv hl
   have hcl : cocycleY rules v1 (litInv l)=(cocycleY rules v l)⁻¹ :=
    eq_inv_of_mul_eq_one_right hinv
   rw [hcl]
theorem uBasis_free (rules : List ProgRule) :
  Function.Injective (FreeGroup.lift (uBasisGL rules)):=by
 rw [injective_iff_map_eq_one]
 intro x hx
 let expandFG (l : Fin (2 * rules.length + 1) × Bool) : List ArtinLit :=
  if l.2 then uBasisWord rules l.1 else wordInv (uBasisWord rules l.1)
 have hexp_lit : ∀ l : Fin (2 * rules.length + 1) × Bool,
   evalArtin (expandFG l)=FreeGroup.lift (uBasisGL rules) (FreeGroup.mk [l]) ∧
   runY rules (embA rules 0 0) (expandFG l)=some (embA rules 0 0) ∧
   runCocycle rules (embA rules 0 0) (expandFG l)=FreeGroup.mk [l]:=by
  rintro ⟨k,b⟩
  obtain ⟨hr,hc⟩:=runY_uBasisWord rules k
  cases b
  ·obtain ⟨hr',hc'⟩:=runY_wordInv hr
   have hmk : FreeGroup.mk [(k,false)]=(FreeGroup.of k)⁻¹ := by
    rw [FreeGroup.of,FreeGroup.inv_mk];rfl
   refine ⟨?_,hr',?_⟩
   ·simp only [expandFG,Bool.false_eq_true,↓reduceIte,evalArtin_wordInv,hmk,map_inv]
    simp [uBasisGL]
   ·simp only [expandFG,Bool.false_eq_true,↓reduceIte,hc',hc,hmk]
  ·refine ⟨?_,hr,?_⟩
   ·simp only [expandFG,↓reduceIte]
    change uBasisGL rules k=FreeGroup.lift (uBasisGL rules) (FreeGroup.of k)
    simp
   ·simp only [expandFG,↓reduceIte,hc];rfl
 have hexp_word : ∀ ws : List (Fin (2 * rules.length + 1) × Bool),
   evalArtin (ws.flatMap expandFG)=FreeGroup.lift (uBasisGL rules) (FreeGroup.mk ws) ∧
   runY rules (embA rules 0 0) (ws.flatMap expandFG)=some (embA rules 0 0) ∧
   runCocycle rules (embA rules 0 0) (ws.flatMap expandFG)=FreeGroup.mk ws:=by
  intro ws
  induction ws with
  | nil=>simp [evalArtin,runY,runCocycle];rfl
  | cons l rest ih =>
   obtain ⟨he1,hr1,hc1⟩:=hexp_lit l
   obtain ⟨he2,hr2,hc2⟩:=ih
   simp only [List.flatMap_cons,evalArtin_append,runY_append,hr1,Option.bind_some]
   refine ⟨?_,hr2,?_⟩
   ·rw [he1,he2,← map_mul,FreeGroup.mul_mk];rfl
   ·rw [runCocycle_append hr1,hc1,hc2,FreeGroup.mul_mk];rfl
 obtain ⟨heval,hrun,hcoc⟩:=hexp_word x.toWord
 rw [FreeGroup.mk_toWord] at heval hcoc
 have heval1 : evalArtin (x.toWord.flatMap expandFG)=1:=heval.trans hx
 have hred_nil : artinReduce (x.toWord.flatMap expandFG)=[] :=
  artinReduce_eq_nil_iff.mpr heval1
 have hreduces : ArtinReduces (x.toWord.flatMap expandFG) [] :=
  hred_nil ▸ artinReduces_artinReduce _
 obtain ⟨_,hcoc_eq⟩:=runY_and_cocycle_of_artinReduces hreduces hrun
 rw [hcoc] at hcoc_eq
 exact hcoc_eq
lemma exists_loop_of_mem_subgroupU {rules : List ProgRule} {u : IntegralGL 12}
  (hu : u ∈ subgroupU rules) :
  ∃ w : List ArtinLit,evalArtin w=u ∧ runY rules (embA rules 0 0) w=some (embA rules 0 0):=by
 refine Subgroup.closure_induction (p:=fun y _ =>
  ∃ w : List ArtinLit,evalArtin w=y ∧ runY rules (embA rules 0 0) w=some (embA rules 0 0))
  ?_ ?_ ?_ ?_ hu
 ·rintro _ ⟨k,rfl⟩
  exact ⟨uBasisWord rules k,rfl,(runY_uBasisWord rules k).1⟩
 ·exact ⟨[],rfl,rfl⟩
 ·rintro x y _ _ ⟨wx,rfl,hrx⟩ ⟨wy,rfl,hry⟩
  exact ⟨wx ++ wy,evalArtin_append wx wy,by rw [runY_append,hrx,Option.bind_some,hry]⟩
 ·rintro x _ ⟨wx,rfl,hrx⟩
  exact ⟨wordInv wx,evalArtin_wordInv wx,(runY_wordInv hrx).1⟩
lemma subgroupU_le_subgroupJ (rules : List ProgRule) : subgroupU rules ≤ subgroupJ:=by
 rw [subgroupU,Subgroup.closure_le]
 rintro _ ⟨k,rfl⟩
 have hpowJ : ∀ (g : ArtinGen) (hg : g ∈ ({genA,genB,genC,genD} : Set ArtinGen)) (n : ℤ),
   evalArtin (powLit g n) ∈ subgroupJ:=by
  intro g hg n
  rw [evalArtin_powLit]
  exact zpow_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ hg)) n
 unfold uBasisGL uBasisWord
 split_ifs with h
 ·unfold zWord
  simp only [evalArtin_append]
  exact mul_mem (mul_mem (mul_mem (hpowJ genA (by simp) _) (hpowJ genB (by simp) _))
   (hpowJ genC (by simp) _)) (hpowJ genA (by simp) _)
 ·unfold wWord
  simp only [evalArtin_append]
  exact mul_mem (mul_mem (mul_mem (hpowJ genA (by simp) _) (hpowJ genB (by simp) _))
   (hpowJ genC (by simp) _)) (hpowJ genD (by simp) _)
lemma exists_AD_reduced_word {ℓ : IntegralGL 12} (hℓ : ℓ ∈ subgroupL) :
  ∃ w : List ArtinLit,ArtinReduced w ∧ (∀ x ∈ w,x.1=genA ∨ x.1=genD) ∧ evalArtin w = ℓ := by
 have hex : ∃ w0 : List ArtinLit,(∀ x ∈ w0,x.1=genA ∨ x.1=genD) ∧ evalArtin w0 = ℓ := by
  refine Subgroup.closure_induction (p:=fun y _ =>
   ∃ w0 : List ArtinLit,(∀ x ∈ w0,x.1=genA ∨ x.1=genD) ∧ evalArtin w0=y) ?_ ?_ ?_ ?_ hℓ
  ·rintro _ ⟨g,hg,rfl⟩
   exact ⟨[(g,true)],by simpa using hg,by simp [evalArtin,evalLit]⟩
  ·exact ⟨[],by simp,rfl⟩
  ·rintro x y _ _ ⟨wx,hwx,rfl⟩ ⟨wy,hwy,rfl⟩
   exact ⟨wx ++ wy,fun l hl=>(List.mem_append.mp hl).elim (hwx l) (hwy l),
    evalArtin_append wx wy⟩
  ·rintro x _ ⟨wx,hwx,rfl⟩
   exact ⟨wordInv wx,fun l hl=>by
     simp only [wordInv,List.mem_reverse,List.mem_map] at hl
     rcases hl with ⟨l0,hl0,rfl⟩
     exact hwx l0 hl0,
    evalArtin_wordInv wx⟩
 rcases hex with ⟨w0,_,rfl⟩
 refine ⟨artinReduce w0,artinReduced_artinReduce w0,?_,evalArtin_artinReduce w0⟩
 intro x hx
 have hmem : evalArtin (artinReduce w0) ∈ subgroupL:=by rw [evalArtin_artinReduce];exact hℓ
 exact (evalArtin_mem_closure_iff (artinReduced_artinReduce w0)).mp hmem x hx
theorem doubleCoset_iff_progEquiv (rules : List ProgRule) (j j' : ℤ) :
  (∃ u ∈ subgroupU rules,∃ ℓ ∈ subgroupL,u * genB_GL ^ j * ℓ = genB_GL ^ j') ↔
   ProgEquiv rules j j':=by
 constructor
 ·rintro ⟨u,hu,ℓ,hℓ,heq⟩
  obtain ⟨w_u,hw_u_eval,hw_u_run⟩:=exists_loop_of_mem_subgroupU (inv_mem hu)
  obtain ⟨w_ℓ,hw_ℓ_red,hw_ℓ_AD,hw_ℓ_eval⟩:=exists_AD_reduced_word hℓ
  set W:=powLit genB (-j) ++ w_u ++ powLit genB j'
  have hW_eval : evalArtin W=evalArtin w_ℓ := by
   simp only [W,evalArtin_append,evalArtin_powLit,hw_u_eval,hw_ℓ_eval]
   change genB_GL ^ (-j) * u⁻¹ * genB_GL ^ j' = ℓ
   rw [← heq,zpow_neg];group
  have hW_run : runY rules (embA rules j 0) W=some (embA rules j' 0):=by
   have h1:=(runY_powB_embA rules j 0 (-j)).1
   rw [add_neg_cancel] at h1
   have h3:=(runY_powB_embA rules 0 0 j').1
   rw [zero_add] at h3
   simp only [W,runY_append,h1,Option.bind_some,hw_u_run,h3]
  have hred_eq : artinReduce W=w_ℓ := artinReduce_eq_of_AD_word hw_ℓ_AD hw_ℓ_red hW_eval
  have hreduces : ArtinReduces W w_ℓ := hred_eq ▸ artinReduces_artinReduce W
  have hrun_ℓ : runY rules (embA rules j 0) w_ℓ = some (embA rules j' 0) :=
   (runY_and_cocycle_of_artinReduces hreduces hW_run).1
  have hstep_inv_eqv : ∀ {v1 v2 : YVert rules} {l : ArtinLit},
    (l.1=genA ∨ l.1=genD) →
    stepY rules v1 l=some v2 →
    ((∃ x y,v1=embA rules x y ∧ ProgEquiv rules j x) ∨
     (∃ x y,v1=embD rules x y ∧ ProgEquiv rules j y)) →
    ((∃ x y,v2=embA rules x y ∧ ProgEquiv rules j x) ∨
     (∃ x y,v2=embD rules x y ∧ ProgEquiv rules j y)):=by
   intro v1 v2 l hl hst hinv
   have hAD_eqv : ∀ {n yA xD m : ℤ},embA rules n yA=embD rules xD m →
     ProgEquiv rules n m:=by
    intro n yA xD m hmeet
    obtain ⟨i,k,_,_,rfl,rfl⟩:=embA_eq_embD_iff.mp hmeet
    cases hi : i.1 with
    | zero =>
     have hi0 : i=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hi
     subst hi0;simp;exact Relation.EqvGen.refl _
    | succ idx =>
     have hidx : idx < rules.length:=by have:=i.2;omega
     have hi_eq : i=⟨idx + 1,Nat.succ_lt_succ hidx⟩:=Fin.ext hi
     subst hi_eq
     rw [extRule_succ rules idx hidx]
     exact Relation.EqvGen.rel _ _ ⟨rules[idx],List.getElem_mem hidx,k,rfl,rfl⟩
   rcases hl with hlA | hlD
   ·rcases l with ⟨g,b⟩;dsimp at hlA;subst hlA
    cases v1 with
    | A x y =>
     simp only [stepY,genA,Option.some.injEq] at hst;subst hst
     left;refine ⟨x,y + if b then 1 else -1,rfl,?_⟩
     rcases hinv with ⟨x1,y1,heq1,hp1⟩ | ⟨xD,yD,heq1,hp1⟩
     ·obtain ⟨rfl,_⟩:=embA_inj heq1;exact hp1
     ·exact Relation.EqvGen.trans _ _ _ hp1 (Relation.EqvGen.symm _ _ (hAD_eqv heq1))
    | C _ _ _ _ _=>simp [stepY,genA] at hst
    | D _ _ _=>simp [stepY,genA] at hst
   ·rcases l with ⟨g,b⟩;dsimp at hlD;subst hlD
    simp only [stepY,genD,Option.map_eq_some_iff] at hst
    rcases hst with ⟨⟨xD,yD⟩,hin,rfl⟩
    have hv1 : v1=embD rules xD yD:=inD?_eq_some_iff.mp hin
    right;refine ⟨xD + if b then 1 else -1,yD,rfl,?_⟩
    rcases hinv with ⟨xA,yA,heq1,hp1⟩ | ⟨xD',yD',heq1,hp1⟩
    ·have hmeet : embA rules xA yA=embD rules xD yD:=heq1.symm.trans hv1
     exact Relation.EqvGen.trans _ _ _ hp1 (hAD_eqv hmeet)
    ·obtain ⟨_,rfl⟩:=embD_inj (heq1.symm.trans hv1);exact hp1
  have hrun_inv : ∀ (u : List ArtinLit) (v1 v2 : YVert rules),
    (∀ l ∈ u,l.1=genA ∨ l.1=genD) →
    runY rules v1 u=some v2 →
    ((∃ x y,v1=embA rules x y ∧ ProgEquiv rules j x) ∨
     (∃ x y,v1=embD rules x y ∧ ProgEquiv rules j y)) →
    ((∃ x y,v2=embA rules x y ∧ ProgEquiv rules j x) ∨
     (∃ x y,v2=embD rules x y ∧ ProgEquiv rules j y)):=by
   intro u
   induction u with
   | nil =>
    intro v1 v2 _ hr h0;simp only [runY,Option.some.injEq] at hr;subst hr;exact h0
   | cons l us ih =>
    intro v1 v2 hAD hr h0
    simp only [runY] at hr
    cases hst : stepY rules v1 l with
    | none=>rw [hst] at hr;cases hr
    | some vm =>
     rw [hst,Option.bind_some] at hr
     exact ih vm v2 (fun z hz=>hAD z (List.mem_cons_of_mem l hz)) hr
      (hstep_inv_eqv (hAD l (List.mem_cons_self ..)) hst h0)
  have hend:=hrun_inv w_ℓ (embA rules j 0) (embA rules j' 0) hw_ℓ_AD hrun_ℓ
   (Or.inl ⟨j,0,rfl,Relation.EqvGen.refl j⟩)
  rcases hend with ⟨x,y,heq1,hp1⟩ | ⟨xD,yD,heq1,hp1⟩
  ·obtain ⟨rfl,_⟩:=embA_inj heq1;exact hp1
  ·obtain ⟨i,k,hi0,_,hn,hm⟩:=embA_eq_embD_iff.mp heq1
   have hi_zero : i=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext (by dsimp;omega)
   subst hi_zero
   simp only [extRule_zero,zero_add,Nat.cast_one,one_mul] at hn hm
   rw [hn,← hm];exact hp1
 ·intro heqv
  induction heqv with
  | refl=>exact ⟨1,one_mem _,1,one_mem _,by simp⟩
  | symm a b _ ih =>
   rcases ih with ⟨u,hu,ℓ,hℓ,heq⟩
   refine ⟨u⁻¹,inv_mem hu,ℓ⁻¹,inv_mem hℓ,?_⟩
   rw [← heq];group
  | trans a b c _ _ ih1 ih2 =>
   rcases ih1 with ⟨u1,hu1,ℓ1,hℓ1,heq1⟩
   rcases ih2 with ⟨u2,hu2,ℓ2,hℓ2,heq2⟩
   refine ⟨u2 * u1,mul_mem hu2 hu1,ℓ1 * ℓ2,mul_mem hℓ1 hℓ2,?_⟩
   calc u2 * u1 * genB_GL ^ a * (ℓ1 * ℓ2)
     = u2 * (u1 * genB_GL ^ a * ℓ1) * ℓ2:=by group
    _ = u2 * genB_GL ^ b * ℓ2:=by rw [heq1]
    _ = genB_GL ^ c:=heq2
  | rel n m hstep =>
   rcases hstep with ⟨r,hr,k,rfl,rfl⟩
   obtain ⟨idx,hidx,rfl⟩:=List.mem_iff_getElem.mp hr
   set i : Fin (rules.length + 1):=⟨idx + 1,Nat.succ_lt_succ hidx⟩
   set mVal:=rules[idx].beta + (rules[idx].q : ℤ) * k
   set zi:=uBasisGL rules ⟨i.1,by omega⟩
   set wi:=uBasisGL rules ⟨rules.length + 1 + idx,by omega⟩
   set z0:=uBasisGL rules ⟨0,by omega⟩
   have hzi_mem : zi ∈ subgroupU rules:=Subgroup.subset_closure ⟨_,rfl⟩
   have hwi_mem : wi ∈ subgroupU rules:=Subgroup.subset_closure ⟨_,rfl⟩
   have hz0_mem : z0 ∈ subgroupU rules:=Subgroup.subset_closure ⟨_,rfl⟩
   have hu_mem : (zi ^ k * wi * z0 ^ (-mVal))⁻¹ ∈ subgroupU rules :=
    inv_mem (mul_mem (mul_mem (zpow_mem hzi_mem k) hwi_mem) (zpow_mem hz0_mem (-mVal)))
   have hℓ_mem : genA_GL ^ (i.1 : ℤ) * genD_GL ^ (-(i.1 : ℤ)) ∈ subgroupL :=
    mul_mem (zpow_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ (by simp))) _)
     (zpow_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ (by simp))) _)
   have hA_eq : artinGenGL genA=genA_GL:=rfl
   have hB_eq : artinGenGL genB=genB_GL:=rfl
   have hC_eq : artinGenGL genC=genC_GL:=rfl
   have hD_eq : artinGenGL genD=genD_GL:=rfl
   have hab : Commute genA_GL genB_GL:=by
    show artinGenGL genA * artinGenGL genB=artinGenGL genB * artinGenGL genA
    simpa [evalLit] using evalLit_comm (l₁ := (genA,true)) (l₂ := (genB,true)) rfl
   have hbc : Commute genB_GL genC_GL:=by
    show artinGenGL genB * artinGenGL genC=artinGenGL genC * artinGenGL genB
    simpa [evalLit] using evalLit_comm (l₁ := (genB,true)) (l₂ := (genC,true)) rfl
   have hcd : Commute genC_GL genD_GL:=by
    show artinGenGL genC * artinGenGL genD=artinGenGL genD * artinGenGL genC
    simpa [evalLit] using evalLit_comm (l₁ := (genC,true)) (l₂ := (genD,true)) rfl
   have hzi_eq : zi=genA_GL ^ (i.1 : ℤ) * (genB_GL ^ (rules[idx].p : ℤ) *
     genC_GL ^ (-(rules[idx].q : ℤ))) * (genA_GL ^ (i.1 : ℤ))⁻¹ := by
    unfold zi uBasisGL uBasisWord
    rw [dif_pos (by dsimp [i];omega)]
    simp only [zWord,evalArtin_append,evalArtin_powLit,hA_eq,hB_eq,hC_eq,zpow_neg]
    have hi_mk : (⟨i.1,by dsimp [i];omega⟩ : Fin (rules.length + 1))=⟨idx + 1,Nat.succ_lt_succ hidx⟩ :=
     Fin.ext rfl
    rw [hi_mk,extRule_succ rules idx hidx]
    simp only [mul_assoc]
   have hzi_pow : zi ^ k=genA_GL ^ (i.1 : ℤ) *
     (genB_GL ^ ((rules[idx].p : ℤ) * k) * genC_GL ^ (-((rules[idx].q : ℤ) * k))) *
     (genA_GL ^ (i.1 : ℤ))⁻¹ := by
    have hconj_zpow : ∀ (x y : IntegralGL 12) (t : ℤ),(x * y * x⁻¹) ^ t=x * y ^ t * x⁻¹ := by
     intro x y t
     have hnat : ∀ n : ℕ,(x * y * x⁻¹) ^ n=x * y ^ n * x⁻¹ := by
      intro n;induction n with
      | zero=>simp
      | succ n ihn=>rw [pow_succ,ihn,pow_succ];group
     cases t with
     | ofNat n=>exact hnat n
     | negSucc n=>simp only [zpow_negSucc];rw [hnat (n + 1)];group
    rw [hzi_eq,hconj_zpow]
    have hcomm_pq : Commute (genB_GL ^ (rules[idx].p : ℤ)) (genC_GL ^ (-(rules[idx].q : ℤ))) :=
     (hbc.zpow_left _).zpow_right _
    rw [hcomm_pq.mul_zpow,← zpow_mul,← zpow_mul]
    congr 2;congr 1
    rw [neg_mul]
   have hwi_eq : wi=genA_GL ^ (i.1 : ℤ) * genB_GL ^ rules[idx].alpha *
     genC_GL ^ (-rules[idx].beta) * genD_GL ^ (-(i.1 : ℤ)):=by
    unfold wi uBasisGL uBasisWord
    rw [dif_neg (by dsimp;omega)]
    simp only [wWord,evalArtin_append,evalArtin_powLit,hA_eq,hB_eq,hC_eq,hD_eq,
     show rules.length + 1 + idx - (rules.length + 1)=idx by omega,
     extRule_succ rules idx hidx]
    rfl
   have hz0_eq : z0=genB_GL * genC_GL⁻¹ := by
    unfold z0 uBasisGL uBasisWord
    rw [dif_pos (Nat.zero_lt_succ _)]
    simp only [zWord,evalArtin_append,evalArtin_powLit,hA_eq,hB_eq,hC_eq,extRule_zero,
     Nat.cast_zero,neg_zero,zpow_zero,one_mul,mul_one,Nat.cast_one,
     zpow_one,zpow_neg_one]
   have hz0_pow : z0 ^ (-mVal)=genC_GL ^ mVal * genB_GL ^ (-mVal):=by
    rw [hz0_eq]
    have hc : Commute genB_GL genC_GL⁻¹ := hbc.inv_right
    rw [hc.mul_zpow,inv_zpow,← zpow_neg,neg_neg]
    exact ((hbc.zpow_left (-mVal)).zpow_right mVal).eq
   have hmain : zi ^ k * wi * z0 ^ (-mVal) =
     genB_GL ^ (rules[idx].alpha + (rules[idx].p : ℤ) * k) *
      (genA_GL ^ (i.1 : ℤ) * genD_GL ^ (-(i.1 : ℤ))) * genB_GL ^ (-mVal):=by
    rw [hzi_pow,hwi_eq,hz0_pow]
    have h1 : genC_GL ^ (-((rules[idx].q : ℤ) * k)) * genB_GL ^ rules[idx].alpha =
      genB_GL ^ rules[idx].alpha * genC_GL ^ (-((rules[idx].q : ℤ) * k)) :=
     ((hbc.zpow_left _).zpow_right _).symm.eq
    have h2 : genD_GL ^ (-(i.1 : ℤ)) * genC_GL ^ mVal =
      genC_GL ^ mVal * genD_GL ^ (-(i.1 : ℤ)) :=
     ((hcd.zpow_left _).zpow_right _).symm.eq
    have h3 : genA_GL ^ (i.1 : ℤ) * genB_GL ^ (rules[idx].alpha + (rules[idx].p : ℤ) * k) =
      genB_GL ^ (rules[idx].alpha + (rules[idx].p : ℤ) * k) * genA_GL ^ (i.1 : ℤ) :=
     ((hab.zpow_left _).zpow_right _).eq
    calc genA_GL ^ (i.1 : ℤ) * (genB_GL ^ ((rules[idx].p : ℤ) * k) *
       genC_GL ^ (-((rules[idx].q : ℤ) * k))) * (genA_GL ^ (i.1 : ℤ))⁻¹ *
       (genA_GL ^ (i.1 : ℤ) * genB_GL ^ rules[idx].alpha * genC_GL ^ (-rules[idx].beta) *
        genD_GL ^ (-(i.1 : ℤ))) * (genC_GL ^ mVal * genB_GL ^ (-mVal))
      = genA_GL ^ (i.1 : ℤ) * genB_GL ^ ((rules[idx].p : ℤ) * k) *
       (genC_GL ^ (-((rules[idx].q : ℤ) * k)) * genB_GL ^ rules[idx].alpha) *
       genC_GL ^ (-rules[idx].beta) * (genD_GL ^ (-(i.1 : ℤ)) * genC_GL ^ mVal) *
       genB_GL ^ (-mVal):=by group
     _ = genA_GL ^ (i.1 : ℤ) * genB_GL ^ ((rules[idx].p : ℤ) * k) *
       (genB_GL ^ rules[idx].alpha * genC_GL ^ (-((rules[idx].q : ℤ) * k))) *
       genC_GL ^ (-rules[idx].beta) * (genC_GL ^ mVal * genD_GL ^ (-(i.1 : ℤ))) *
       genB_GL ^ (-mVal):=by rw [h1,h2]
     _ = genA_GL ^ (i.1 : ℤ) *
       (genB_GL ^ ((rules[idx].p : ℤ) * k) * genB_GL ^ rules[idx].alpha) *
       (genC_GL ^ (-((rules[idx].q : ℤ) * k)) * genC_GL ^ (-rules[idx].beta) *
        genC_GL ^ mVal) * genD_GL ^ (-(i.1 : ℤ)) * genB_GL ^ (-mVal):=by group
     _ = genA_GL ^ (i.1 : ℤ) * genB_GL ^ (rules[idx].alpha + (rules[idx].p : ℤ) * k) *
       genD_GL ^ (-(i.1 : ℤ)) * genB_GL ^ (-mVal):=by
        rw [← zpow_add,← zpow_add,← zpow_add,
         show (rules[idx].p : ℤ) * k + rules[idx].alpha =
          rules[idx].alpha + (rules[idx].p : ℤ) * k by ring,
         show -((rules[idx].q : ℤ) * k) + -rules[idx].beta + mVal=0 by dsimp [mVal];ring,
         zpow_zero,mul_one]
     _ = genB_GL ^ (rules[idx].alpha + (rules[idx].p : ℤ) * k) *
       (genA_GL ^ (i.1 : ℤ) * genD_GL ^ (-(i.1 : ℤ))) * genB_GL ^ (-mVal):=by
        rw [h3];group
   refine ⟨(zi ^ k * wi * z0 ^ (-mVal))⁻¹,hu_mem,
    genA_GL ^ (i.1 : ℤ) * genD_GL ^ (-(i.1 : ℤ)),hℓ_mem,?_⟩
   rw [hmain,zpow_neg]
   group
def ReachesIn (rules : List ProgRule) : ℕ → ℤ → ℤ → Prop
 | 0,a,b=>a=b
 | k + 1,a,b=>∃ mid,ProgStep rules a mid ∧ ReachesIn rules k mid b
lemma reflTransGen_iff_reachesIn (rules : List ProgRule) (a b : ℤ) :
  Relation.ReflTransGen (ProgStep rules) a b ↔ ∃ k,ReachesIn rules k a b:=by
 constructor
 ·intro h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl=>exact ⟨0,rfl⟩
  | head hst _ ih =>
   rcases ih with ⟨k,hk⟩
   exact ⟨k + 1,_,hst,hk⟩
 ·rintro ⟨k,hk⟩
  induction k generalizing a with
  | zero=>exact hk ▸ Relation.ReflTransGen.refl
  | succ k ih =>
   rcases hk with ⟨mid,hst,hrest⟩
   exact Relation.ReflTransGen.head hst (ih mid hrest)
lemma reachesIn_tau_unique {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℤ} (hτ : ∀ r ∈ rules,∀ k : ℤ,τ ≠ r.alpha + (r.p : ℤ) * k)
  {k₁ k₂ : ℕ} {a : ℤ} (h₁ : ReachesIn rules k₁ a τ) (h₂ : ReachesIn rules k₂ a τ) :
  k₁ = k₂ := by
 induction k₁ generalizing k₂ a with
 | zero =>
  subst h₁
  cases k₂ with
  | zero=>rfl
  | succ k₂' =>
   rcases h₂ with ⟨_,⟨r,hr,k,heq,_⟩,_⟩
   exact (hτ r hr k heq).elim
 | succ k₁' ih =>
  rcases h₁ with ⟨m₁,hst₁,hr₁⟩
  cases k₂ with
  | zero =>
   subst h₂
   rcases hst₁ with ⟨r,hr,k,heq,_⟩
   exact (hτ r hr k heq).elim
  | succ k₂' =>
   rcases h₂ with ⟨m₂,hst₂,hr₂⟩
   have hm : m₁ = m₂ := progStep_det hdisj hst₁ hst₂
   subst hm
   exact congrArg Nat.succ (ih hr₁ hr₂)
noncomputable def hitTime {rules : List ProgRule} (_hdisj : ProgRulesDisjoint rules)
  {τ : ℤ} (_hτ : ∀ r ∈ rules,∀ k : ℤ,τ ≠ r.alpha + (r.p : ℤ) * k)
  (j : ℤ) : ℕ :=
 if h : ∃ k,ReachesIn rules k j τ then Nat.find h else 0
lemma reachesIn_hitTime {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℤ} (hτ : ∀ r ∈ rules,∀ k : ℤ,τ ≠ r.alpha + (r.p : ℤ) * k)
  {j : ℤ} (hj : ProgEquiv rules j τ) :
  ReachesIn rules (hitTime hdisj hτ j) j τ := by
 have hex : ∃ k,ReachesIn rules k j τ :=
  (reflTransGen_iff_reachesIn rules j τ).mp ((progEquiv_tau_iff_reaches hdisj hτ j).mp hj)
 unfold hitTime
 rw [dif_pos hex]
 exact Nat.find_spec hex
lemma hitTime_of_progStep {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℤ} (hτ : ∀ r ∈ rules,∀ k : ℤ,τ ≠ r.alpha + (r.p : ℤ) * k)
  {n m : ℤ} (hst : ProgStep rules n m) (hn : ProgEquiv rules n τ) :
  hitTime hdisj hτ n=hitTime hdisj hτ m + 1:=by
 have hm : ProgEquiv rules m τ :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hst)) hn
 have h1 : ReachesIn rules (hitTime hdisj hτ n) n τ := reachesIn_hitTime hdisj hτ hn
 have h2 : ReachesIn rules (hitTime hdisj hτ m + 1) n τ := ⟨m,hst,reachesIn_hitTime hdisj hτ hm⟩
 exact reachesIn_tau_unique hdisj hτ h1 h2
noncomputable def lineDepth {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℤ} (hτ : ∀ r ∈ rules,∀ k : ℤ,τ ≠ r.alpha + (r.p : ℤ) * k)
  (L : Bool × ℤ) : ℕ :=
 if L.1 then 2 * hitTime hdisj hτ L.2 else 2 * hitTime hdisj hτ L.2 + 1
def onLine (rules : List ProgRule) (L : Bool × ℤ) (v : YVert rules) : Prop :=
 if L.1 then ∃ y,v=embA rules L.2 y else ∃ x,v=embD rules x L.2
lemma unique_lower_intersection {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℤ} (hτ : ∀ r ∈ rules,∀ k : ℤ,τ ≠ r.alpha + (r.p : ℤ) * k)
  {L M₁ M₂ : Bool × ℤ} {p₁ p₂ : YVert rules}
  (hL_eqv : ProgEquiv rules L.2 τ)
  (h1_alt : M₁.1 = !L.1) (h2_alt : M₂.1 = !L.1)
  (hp₁L : onLine rules L p₁) (hp₁M : onLine rules M₁ p₁)
  (hp₂L : onLine rules L p₂) (hp₂M : onLine rules M₂ p₂)
  (hd₁ : lineDepth hdisj hτ M₁ < lineDepth hdisj hτ L)
  (hd₂ : lineDepth hdisj hτ M₂ < lineDepth hdisj hτ L) :
  p₁ = p₂ := by
 rcases L with ⟨isA,coord⟩
 rcases M₁ with ⟨m1b,m1c⟩
 rcases M₂ with ⟨m2b,m2c⟩
 dsimp at h1_alt h2_alt hL_eqv
 subst h1_alt;subst h2_alt
 cases isA
 ·
  simp only [onLine,Bool.false_eq_true,↓reduceIte,Bool.not_false] at hp₁L hp₁M hp₂L hp₂M
  simp only [lineDepth,Bool.false_eq_true,↓reduceIte,Bool.not_false] at hd₁ hd₂
  rcases hp₁L with ⟨x₁,hp₁D⟩;rcases hp₁M with ⟨y₁,hp₁A⟩
  rcases hp₂L with ⟨x₂,hp₂D⟩;rcases hp₂M with ⟨y₂,hp₂A⟩
  have hmeet₁ : embA rules m1c y₁ = embD rules x₁ coord:=hp₁A.symm.trans hp₁D
  have hmeet₂ : embA rules m2c y₂ = embD rules x₂ coord:=hp₂A.symm.trans hp₂D
  obtain ⟨i₁,k₁,_,hx₁,hm1,hc1⟩:=embA_eq_embD_iff.mp hmeet₁
  obtain ⟨i₂,k₂,_,hx₂,hm2,hc2⟩:=embA_eq_embD_iff.mp hmeet₂
  have hi₁0 : i₁.1=0:=by
   cases h : i₁.1 with
   | zero=>rfl
   | succ idx =>
    have hidx : idx < rules.length:=by have:=i₁.2;omega
    have hi_eq : i₁ = ⟨idx + 1,Nat.succ_lt_succ hidx⟩:=Fin.ext h
    subst hi_eq;rw [extRule_succ rules idx hidx] at hm1 hc1
    have hst : ProgStep rules m1c coord:=⟨rules[idx],List.getElem_mem hidx,k₁,hm1,hc1⟩
    have hm1_eqv : ProgEquiv rules m1c τ :=
     Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hst) hL_eqv
    have hht:=hitTime_of_progStep hdisj hτ hst hm1_eqv
    omega
  have hi₂0 : i₂.1=0:=by
   cases h : i₂.1 with
   | zero=>rfl
   | succ idx =>
    have hidx : idx < rules.length:=by have:=i₂.2;omega
    have hi_eq : i₂ = ⟨idx + 1,Nat.succ_lt_succ hidx⟩:=Fin.ext h
    subst hi_eq;rw [extRule_succ rules idx hidx] at hm2 hc2
    have hst : ProgStep rules m2c coord:=⟨rules[idx],List.getElem_mem hidx,k₂,hm2,hc2⟩
    have hm2_eqv : ProgEquiv rules m2c τ :=
     Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hst) hL_eqv
    have hht:=hitTime_of_progStep hdisj hτ hst hm2_eqv
    omega
  rw [hp₁D,hp₂D,hx₁,hx₂,hi₁0,hi₂0]
 ·
  simp only [onLine,↓reduceIte,Bool.not_true,Bool.false_eq_true] at hp₁L hp₁M hp₂L hp₂M
  simp only [lineDepth,↓reduceIte,Bool.not_true,Bool.false_eq_true] at hd₁ hd₂
  rcases hp₁L with ⟨y₁,hp₁A⟩;rcases hp₁M with ⟨x₁,hp₁D⟩
  rcases hp₂L with ⟨y₂,hp₂A⟩;rcases hp₂M with ⟨x₂,hp₂D⟩
  have hmeet₁ : embA rules coord y₁ = embD rules x₁ m1c:=hp₁A.symm.trans hp₁D
  have hmeet₂ : embA rules coord y₂ = embD rules x₂ m2c:=hp₂A.symm.trans hp₂D
  obtain ⟨i₁,k₁,hy₁,_,hn1,hm1⟩:=embA_eq_embD_iff.mp hmeet₁
  obtain ⟨i₂,k₂,hy₂,_,hn2,hm2⟩:=embA_eq_embD_iff.mp hmeet₂
  have hi₁_pos : 0 < i₁.1:=by
   by_contra h0
   have hi0 : i₁ = ⟨0,Nat.zero_lt_succ _⟩:=Fin.ext (by dsimp;omega)
   subst hi0;simp only [extRule_zero,zero_add,Nat.cast_one,one_mul] at hn1 hm1
   rw [hm1,hn1] at hd₁;omega
  have hi₂_pos : 0 < i₂.1:=by
   by_contra h0
   have hi0 : i₂ = ⟨0,Nat.zero_lt_succ _⟩:=Fin.ext (by dsimp;omega)
   subst hi0;simp only [extRule_zero,zero_add,Nat.cast_one,one_mul] at hn2 hm2
   rw [hm2,hn2] at hd₂;omega
  set j₁ := i₁.1 - 1
  set j₂ := i₂.1 - 1
  have hj₁ : j₁ < rules.length:=by have:=i₁.2;dsimp [j₁];omega
  have hj₂ : j₂ < rules.length:=by have:=i₂.2;dsimp [j₂];omega
  have hi₁_eq : i₁ = ⟨j₁ + 1,Nat.succ_lt_succ hj₁⟩:=Fin.ext (by dsimp [j₁];omega)
  have hi₂_eq : i₂ = ⟨j₂ + 1,Nat.succ_lt_succ hj₂⟩:=Fin.ext (by dsimp [j₂];omega)
  rw [hi₁_eq] at hn1 hy₁
  rw [hi₂_eq] at hn2 hy₂
  rw [extRule_succ rules j₁ hj₁] at hn1
  rw [extRule_succ rules j₂ hj₂] at hn2
  have hjeq : j₁ = j₂ := hdisj j₁ j₂ hj₁ hj₂ k₁ k₂ (hn1.symm.trans hn2)
  simp only at hy₁ hy₂
  rw [hp₁A,hp₂A,hy₁,hy₂,hjeq]
lemma runY_monochromatic_ne {rules : List ProgRule} {v w : YVert rules} {g : ArtinGen}
  (hg : g=genA ∨ g=genD) {u : List ArtinLit} (hne : u ≠ [])
  (hall : ∀ l ∈ u,l.1=g) (hred : ArtinReduced u) (hrun : runY rules v u=some w) :
  v ≠ w ∧
  (g=genA → ∃ x y₁ y₂,v=embA rules x y₁ ∧ w=embA rules x y₂ ∧ y₁ ≠ y₂) ∧
  (g=genD → ∃ x₁ x₂ y,v=embD rules x₁ y ∧ w=embD rules x₂ y ∧ x₁ ≠ x₂):=by
 cases u with
 | nil=>exact (hne rfl).elim
 | cons l0 rest =>
  have hl0g : l0.1=g:=hall l0 (List.mem_cons_self ..)
  have hsame_sign : ∀ l ∈ l0 :: rest,l=l0:=by
   have haux : ∀ (w' : List ArtinLit) (x : ArtinLit),
     ArtinReduced (x :: w') → (∀ z ∈ x :: w',z.1=x.1) → ∀ z ∈ x :: w',z=x:=by
    intro w'
    induction w' with
    | nil=>intro x _ _ z hz;simpa using hz
    | cons y ys ih =>
     intro x hr hsame z hz
     have hyx : y.1=x.1:=hsame y (List.mem_cons_of_mem x (List.mem_cons_self ..))
     have hy_eq : y=x:=by
      rcases x with ⟨xg,xb⟩;rcases y with ⟨yg,yb⟩;dsimp at hyx;subst hyx
      by_cases hbe : yb=xb
      ·rw [hbe]
      ·exfalso;apply hr.1
       refine ⟨[],ys,?_,fun _ h=>by cases h⟩
       have : yb = !xb:=by cases xb <;> cases yb <;> simp at hbe ⊢
       simp [litInv,this]
     rw [hy_eq] at hr hsame
     rcases List.mem_cons.mp hz with rfl | hz'
     ·rfl
     ·rw [hy_eq] at hz'
      exact ih x hr.2 (fun a ha=>hsame a (List.mem_cons_of_mem x ha)) z hz'
   exact haux rest l0 hred (fun z hz=>(hall z hz).trans hl0g.symm)
  have hrep : l0 :: rest=List.replicate (rest.length + 1) l0:=by
   apply List.ext_getElem (by simp)
   intro idx hi1 _
   rw [List.getElem_replicate]
   exact hsame_sign _ (List.getElem_mem hi1)
  rw [hrep] at hrun
  rcases l0 with ⟨g0,b0⟩
  dsimp at hl0g;subst hl0g
  rcases hg with rfl | rfl
  ·cases v with
   | A x y =>
    have hstep_n : ∀ (n : ℕ) (y0 : ℤ),
      runY rules (embA rules x y0) (List.replicate n (genA,b0)) =
       some (embA rules x (y0 + (n : ℤ) * if b0 then 1 else -1)):=by
     intro n;induction n with
     | zero=>intro y0;simp [runY]
     | succ n ihn =>
      intro y0;rw [List.replicate_succ];simp only [runY,stepY_A_embA,Option.bind_some]
      rw [ihn];congr 2;push_cast;ring
    have hr:=hstep_n (rest.length + 1) y
    change runY rules (embA rules x y) _=some w at hrun
    rw [hr,Option.some.injEq] at hrun
    subst hrun
    have hne_y : y ≠ y + ((rest.length + 1 : ℕ) : ℤ) * (if b0 then 1 else -1):=by
     cases b0 <;> simp <;> omega
    refine ⟨fun heq=>hne_y (embA_inj heq).2,
     fun _=>⟨x,y,_,rfl,rfl,hne_y⟩,
     fun hbad=>by cases hbad⟩
   | C _ _ _ _ _=>rw [List.replicate_succ] at hrun;simp [runY,stepY,genA] at hrun
   | D _ _ _=>rw [List.replicate_succ] at hrun;simp [runY,stepY,genA] at hrun
  ·rw [List.replicate_succ] at hrun
   simp only [runY] at hrun
   cases hst : stepY rules v (genD,b0) with
   | none=>rw [hst] at hrun;cases hrun
   | some v1 =>
    rw [hst,Option.bind_some] at hrun
    simp only [stepY,genD,Option.map_eq_some_iff] at hst
    rcases hst with ⟨⟨x,y⟩,hin,rfl⟩
    have hv : v=embD rules x y:=inD?_eq_some_iff.mp hin
    have hstep_n : ∀ (n : ℕ) (x0 : ℤ),
      runY rules (embD rules x0 y) (List.replicate n (genD,b0)) =
       some (embD rules (x0 + (n : ℤ) * if b0 then 1 else -1) y):=by
     intro n;induction n with
     | zero=>intro x0;simp [runY]
     | succ n ihn =>
      intro x0;rw [List.replicate_succ];simp only [runY,stepY_D_embD,Option.bind_some]
      rw [ihn];congr 2;push_cast;ring
    rw [hstep_n,Option.some.injEq] at hrun
    subst hrun;rw [hv]
    have hne_x : x ≠ x + (if b0 then 1 else -1) + (rest.length : ℤ) * (if b0 then 1 else -1):=by
     cases b0 <;> simp <;> omega
    refine ⟨fun heq=>hne_x (embD_inj heq).1,
     (fun hbad=>by cases hbad),
     fun _=>⟨x,_,y,rfl,rfl,hne_x⟩⟩
lemma mem_takeWhile_imp {α : Type*} {p : α → Bool} {l : List α} {x : α}
  (hx : x ∈ l.takeWhile p) : p x=true:=by
 induction l with
 | nil=>simp at hx
 | cons a as ih =>
  simp only [List.takeWhile_cons] at hx
  cases hpa : p a with
  | false=>rw [hpa] at hx;simp at hx
  | true =>
   rw [hpa] at hx
   rcases List.mem_cons.mp hx with rfl | hx'
   ·exact hpa
   ·exact ih hx'
lemma no_nonempty_AD_loop {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℤ} (hτ : ∀ r ∈ rules,∀ k : ℤ,τ ≠ r.alpha + (r.p : ℤ) * k)
  (w : List ArtinLit) (v : YVert rules)
  (hv_eqv : (∃ x y,v=embA rules x y ∧ ProgEquiv rules x τ) ∨
   (∃ x y,v=embD rules x y ∧ ProgEquiv rules y τ))
  (hAD : ∀ l ∈ w,l.1=genA ∨ l.1=genD)
  (hred : ArtinReduced w) (hloop : runY rules v w=some v) : w=[]:=by
 have hstep_eqv : ∀ {v1 v2 : YVert rules} {l : ArtinLit},
   (l.1=genA ∨ l.1=genD) → stepY rules v1 l=some v2 →
   ((∃ x y,v1=embA rules x y ∧ ProgEquiv rules x τ) ∨
    (∃ x y,v1=embD rules x y ∧ ProgEquiv rules y τ)) →
   ((∃ x y,v2=embA rules x y ∧ ProgEquiv rules x τ) ∨
    (∃ x y,v2=embD rules x y ∧ ProgEquiv rules y τ)):=by
  intro v1 v2 l hl hst hinv
  have hAD_eqv : ∀ {n yA xD m : ℤ},embA rules n yA=embD rules xD m →
    ProgEquiv rules n m:=by
   intro n yA xD m hmeet
   obtain ⟨i,k,_,_,rfl,rfl⟩:=embA_eq_embD_iff.mp hmeet
   cases hi : i.1 with
   | zero =>
    have hi0 : i=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hi
    subst hi0;simp;exact Relation.EqvGen.refl _
   | succ idx =>
    have hidx : idx < rules.length:=by have:=i.2;omega
    have hi_eq : i=⟨idx + 1,Nat.succ_lt_succ hidx⟩:=Fin.ext hi
    subst hi_eq;rw [extRule_succ rules idx hidx]
    exact Relation.EqvGen.rel _ _ ⟨rules[idx],List.getElem_mem hidx,k,rfl,rfl⟩
  rcases hl with hlA | hlD
  ·rcases l with ⟨g,b⟩;dsimp at hlA;subst hlA
   cases v1 with
   | A x y =>
    simp only [stepY,genA,Option.some.injEq] at hst;subst hst
    left;refine ⟨x,y + if b then 1 else -1,rfl,?_⟩
    rcases hinv with ⟨x1,y1,heq1,hp1⟩ | ⟨xD,yD,heq1,hp1⟩
    ·obtain ⟨rfl,_⟩:=embA_inj heq1;exact hp1
    ·exact Relation.EqvGen.trans _ _ _ (hAD_eqv heq1) hp1
   | C _ _ _ _ _=>simp [stepY,genA] at hst
   | D _ _ _=>simp [stepY,genA] at hst
  ·rcases l with ⟨g,b⟩;dsimp at hlD;subst hlD
   simp only [stepY,genD,Option.map_eq_some_iff] at hst
   rcases hst with ⟨⟨xD,yD⟩,hin,rfl⟩
   have hv1 : v1=embD rules xD yD:=inD?_eq_some_iff.mp hin
   right;refine ⟨xD + if b then 1 else -1,yD,rfl,?_⟩
   rcases hinv with ⟨xA,yA,heq1,hp1⟩ | ⟨xD',yD',heq1,hp1⟩
   ·have hmeet : embA rules xA yA=embD rules xD yD:=heq1.symm.trans hv1
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hAD_eqv hmeet)) hp1
   ·obtain ⟨_,rfl⟩:=embD_inj (heq1.symm.trans hv1);exact hp1
 have hrun_eqv : ∀ (u : List ArtinLit) (v1 v2 : YVert rules),
   (∀ l ∈ u,l.1=genA ∨ l.1=genD) → runY rules v1 u=some v2 →
   ((∃ x y,v1=embA rules x y ∧ ProgEquiv rules x τ) ∨
    (∃ x y,v1=embD rules x y ∧ ProgEquiv rules y τ)) →
   ((∃ x y,v2=embA rules x y ∧ ProgEquiv rules x τ) ∨
    (∃ x y,v2=embD rules x y ∧ ProgEquiv rules y τ)):=by
  intro u;induction u with
  | nil=>intro v1 v2 _ hr h0;simp only [runY,Option.some.injEq] at hr;subst hr;exact h0
  | cons l us ih =>
   intro v1 v2 hAD' hr h0
   simp only [runY] at hr
   cases hst : stepY rules v1 l with
   | none=>rw [hst] at hr;cases hr
   | some vm =>
    rw [hst,Option.bind_some] at hr
    exact ih vm v2 (fun z hz=>hAD' z (List.mem_cons_of_mem l hz)) hr
     (hstep_eqv (hAD' l (List.mem_cons_self ..)) hst h0)
 suffices ∀ (n : ℕ) (w : List ArtinLit) (v : YVert rules),
   w.length=n →
   ((∃ x y,v=embA rules x y ∧ ProgEquiv rules x τ) ∨
    (∃ x y,v=embD rules x y ∧ ProgEquiv rules y τ)) →
   (∀ l ∈ w,l.1=genA ∨ l.1=genD) →
   ArtinReduced w → runY rules v w=some v → w=[] by
  exact this w.length w v rfl hv_eqv hAD hred hloop
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro w v hlen hv_eqv hAD hred hloop
  by_contra hne
  have had_red_iff : ∀ u : List ArtinLit,(∀ l ∈ u,l.1=genA ∨ l.1=genD) →
    (ArtinReduced u ↔ ∀ i (hi : i + 1 < u.length),u[i + 1] ≠ litInv u[i]):=by
   intro u hu
   have hno : ∀ x ∈ u,∀ y ∈ u,artinAdj x.1 y.1=false:=by
    intro x hx y hy
    rcases hu x hx with h | h <;> rcases hu y hy with h' | h' <;>
     simp [h,h',genA,genD,artinAdj]
   constructor
   ·intro hr i hi hinv
    apply not_artinReduced_iff.mpr _ hr
    exact ⟨i,i + 1,by omega,hi,by omega,hinv,fun k _ h1 h2=>by omega⟩
   ·intro hno_adj
    by_contra hnred
    obtain ⟨p,q,hp,hq,hpq,hinv,hcomm⟩:=not_artinReduced_iff.mp hnred
    by_cases hq1 : q=p + 1
    ·subst hq1;exact hno_adj p hq hinv
    ·have hc:=hcomm (p + 1) (by omega) (by omega) (by omega)
     rw [hno _ (List.getElem_mem hp) _ (List.getElem_mem (by omega))] at hc
     cases hc
  rcases (List.eq_nil_or_concat w).resolve_left hne with ⟨w_init,l_last,hw_snoc⟩
  rw [List.concat_eq_append] at hw_snoc
  cases w with
  | nil=>exact hne rfl
  | cons l0 rest =>
   by_cases hcyc : l_last=litInv l0
   ·cases rest with
    | nil =>
     have h1 : l0=l_last:=by
      have:=congrArg List.length hw_snoc;simp at this
      subst this;simpa using hw_snoc
     rw [hcyc] at h1
     exact litInv_ne_self l0 h1.symm
    | cons r0 rs =>
     have hrest_ne : r0 :: rs ≠ []:=List.cons_ne_nil r0 rs
     rcases (List.eq_nil_or_concat (r0 :: rs)).resolve_left hrest_ne with ⟨mid,l_end,hrest_snoc⟩
     rw [List.concat_eq_append] at hrest_snoc
     have hlend_eq : l_end=litInv l0:=by
      have h1 : (l0 :: mid) ++ [l_end]=w_init ++ [l_last]:=by
       rw [List.cons_append,← hrest_snoc,hw_snoc]
      have h2:=congrArg (fun z=>z.reverse.head?) h1
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
       List.head?_cons,Option.some.injEq] at h2
      exact h2.trans hcyc
     subst hlend_eq
     have hw_eq : l0 :: r0 :: rs=[l0] ++ mid ++ [litInv l0]:=by
      rw [hrest_snoc];simp
     rw [hw_eq,runY_append,runY_append] at hloop
     simp only [runY] at hloop
     cases hst0 : stepY rules v l0 with
     | none=>rw [hst0] at hloop;cases hloop
     | some v1 =>
      rw [hst0,Option.bind_some,Option.bind_some] at hloop
      cases hmid_run : runY rules v1 mid with
      | none=>rw [hmid_run] at hloop;cases hloop
      | some v2 =>
       rw [hmid_run,Option.bind_some] at hloop
       cases hst_end : stepY rules v2 (litInv l0) with
       | none=>rw [hst_end] at hloop;cases hloop
       | some v3 =>
        rw [hst_end,Option.bind_some,Option.some.injEq] at hloop
        subst hloop
        have hv2_eq : v2=v1:=by
         have hback:=stepY_inv hst_end
         rw [litInv_inv,hst0] at hback
         exact (Option.some.inj hback).symm
        rw [hv2_eq] at hmid_run
        have hmid_AD : ∀ l ∈ mid,l.1=genA ∨ l.1=genD:=fun l hl =>
         hAD l (by rw [hw_eq];simp [hl])
        have hmid_red : ArtinReduced mid:=by
         rw [hw_eq] at hred
         have hsub : ∀ a b : List ArtinLit,ArtinReduced (a ++ b) → ArtinReduced a:=by
          intro a b hab;induction a with
          | nil=>trivial
          | cons x xs iha =>
           refine ⟨fun ⟨pr,sf,hxs,hpc⟩=>hab.1 ⟨pr,sf ++ b,by simp [hxs],hpc⟩,
            iha hab.2⟩
         exact hsub mid [litInv l0] (by simpa using hred.2)
        have hmid_lt : mid.length < n:=by
         have hlen_w:=congrArg List.length hw_eq
         simp only [List.length_cons,List.length_append] at hlen_w hlen
         omega
        have hv1_eqv:=hstep_eqv (hAD l0 (List.mem_cons_self ..)) hst0 hv_eqv
        have hmid_nil : mid=[]:=ih mid.length hmid_lt mid v1 rfl hv1_eqv hmid_AD hmid_red hmid_run
        subst hmid_nil
        rw [hw_eq] at hred
        simp only [List.append_nil,List.singleton_append] at hred
        exact hred.1 ⟨[],[],rfl,fun _ h=>by cases h⟩
   ·
    by_cases hall_same : ∀ l ∈ l0 :: rest,l.1=l0.1
    ·have hne_v:=(runY_monochromatic_ne (hAD l0 (List.mem_cons_self ..))
      (List.cons_ne_nil l0 rest) hall_same hred hloop).1
     exact hne_v rfl
    ·
     have hex_rot : ∃ (w' : List ArtinLit) (v' : YVert rules) (hw'_ne : w' ≠ []),
       ((∃ x y,v'=embA rules x y ∧ ProgEquiv rules x τ) ∨
        (∃ x y,v'=embD rules x y ∧ ProgEquiv rules y τ)) ∧
       (∀ l ∈ w',l.1=genA ∨ l.1=genD) ∧
       ArtinReduced w' ∧
       runY rules v' w'=some v' ∧
       (w'.head hw'_ne).1 ≠ (w'.getLast hw'_ne).1:=by
      by_cases hdiff : l0.1 ≠ l_last.1
      ·refine ⟨l0 :: rest,v,List.cons_ne_nil l0 rest,hv_eqv,hAD,hred,hloop,?_⟩
       have hgl : (l0 :: rest).getLast (List.cons_ne_nil l0 rest)=l_last:=by
        have:=congrArg (fun z=>z.reverse.head?) hw_snoc
        have hrev : (l0 :: rest).reverse.head? = some ((l0 :: rest).getLast (List.cons_ne_nil l0 rest)):=by
         rw [List.head?_reverse,List.getLast?_eq_some_getLast]
        rw [hrev] at this;simpa using this
       simpa [hgl] using hdiff
      ·
       push Not at hdiff
       have hex_diff : ∃ l ∈ l0 :: rest,l.1 ≠ l0.1:=by
        by_contra hnone;push Not at hnone;exact hall_same hnone
       have hsplit_first : ∀ u : List ArtinLit,(∃ l ∈ u,l.1 ≠ l0.1) →
         ∃ pref x suff,u=pref ++ x :: suff ∧ (∀ z ∈ pref,z.1=l0.1) ∧ x.1 ≠ l0.1:=by
        intro u;induction u with
        | nil=>rintro ⟨_,h,_⟩;cases h
        | cons a as iha =>
         intro hex
         by_cases ha : a.1=l0.1
         ·rcases hex with ⟨l,hl,hne_l⟩
          rcases List.mem_cons.mp hl with rfl | hl'
          ·exact (hne_l ha).elim
          ·obtain ⟨p,x,s,heq,hp,hx⟩:=iha ⟨l,hl',hne_l⟩
           refine ⟨a :: p,x,s,by simp [heq],fun z hz => ?_,hx⟩
           rcases List.mem_cons.mp hz with rfl | hz'
           ·exact ha
           ·exact hp z hz'
         ·exact ⟨[],a,as,rfl,(fun _ h=>by cases h),ha⟩
       obtain ⟨pref,x,suff,hsp,hpref_g,hx_g⟩:=hsplit_first (l0 :: rest) hex_diff
       have hpref_ne : pref ≠ []:=by
        intro h0;subst h0;simp only [List.nil_append,List.cons.injEq] at hsp
        exact hx_g (congrArg Prod.fst hsp.1.symm)
       rw [hsp,runY_append] at hloop
       cases hprun : runY rules v pref with
       | none=>rw [hprun] at hloop;cases hloop
       | some v' =>
        rw [hprun,Option.bind_some] at hloop
        set w':=(x :: suff) ++ pref
        have hw'_AD : ∀ l ∈ w',l.1=genA ∨ l.1=genD:=fun l hl=>by
         apply hAD l;rw [hsp]
         rcases List.mem_append.mp hl with h1 | h2
         ·exact List.mem_append_right _ h1
         ·exact List.mem_append_left _ h2
        have hw'_loop : runY rules v' w'=some v':=by
         rw [runY_append,hloop,Option.bind_some,hprun]
        have hv'_eqv : (∃ xa ya,v'=embA rules xa ya ∧ ProgEquiv rules xa τ) ∨
          (∃ xd yd,v'=embD rules xd yd ∧ ProgEquiv rules yd τ) :=
         hrun_eqv pref v v' (fun l hl=>hAD l (by rw [hsp];exact List.mem_append_left _ hl))
          hprun hv_eqv
        have hw'_red : ArtinReduced w':=by
         rw [had_red_iff w' hw'_AD]
         have hred_orig:=(had_red_iff (l0 :: rest) hAD).mp hred
         have hw'_len : w'.length=(x :: suff).length + pref.length:=List.length_append
         have horig_len : (l0 :: rest).length=pref.length + (x :: suff).length:=by
          rw [hsp,List.length_append]
         intro idx hidx hinv
         by_cases hlt : idx + 1 < (x :: suff).length
         ·have h1 : w'[idx]=(x :: suff)[idx]:=List.getElem_append_left (by omega)
          have h2 : w'[idx + 1]=(x :: suff)[idx + 1]:=List.getElem_append_left hlt
          rw [h1,h2] at hinv
          have horig:=hred_orig (pref.length + idx) (by omega)
          have hg1 : (l0 :: rest)[pref.length + idx]'(by omega)=(x :: suff)[idx]'(by omega):=by
           simp only [hsp,List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
          have hg2 : (l0 :: rest)[pref.length + idx + 1]'(by omega)=(x :: suff)[idx + 1]'hlt:=by
           have hge : pref.length ≤ pref.length + idx + 1:=by omega
           simp only [hsp,List.getElem_append_right hge]
           congr 1;omega
          rw [hg1,hg2] at horig
          exact horig hinv
         ·by_cases heq_j : idx + 1=(x :: suff).length
          ·
           have hlast : w'[idx]=l_last:=by
            have h1 : w'[idx]=(x :: suff)[idx]'(by omega):=List.getElem_append_left (by omega)
            rw [h1]
            have hrev1 : (l0 :: rest)[(l0 :: rest).length - 1]'(by simp)=l_last:=by
             have hlen_snoc : (l0 :: rest).length=w_init.length + 1:=by
              rw [hw_snoc];simp
             have : (l0 :: rest)[w_init.length]'(by omega)=l_last:=by
              simp [hw_snoc]
             simpa [hlen_snoc] using this
            have hrev2 : (l0 :: rest)[(l0 :: rest).length - 1]'(by simp)=(x :: suff)[idx]'(by omega):=by
             have hge : pref.length ≤ (l0 :: rest).length - 1:=by omega
             have hlen_app : (l0 :: rest).length - 1 < (pref ++ x :: suff).length:=by
              rw [List.length_append];omega
             have hget : (pref ++ x :: suff)[(l0 :: rest).length - 1]'hlen_app =
               (x :: suff)[(l0 :: rest).length - 1 - pref.length]'(by omega) :=
              List.getElem_append_right hge
             have hleft : (l0 :: rest)[(l0 :: rest).length - 1]'(by simp) =
               (pref ++ x :: suff)[(l0 :: rest).length - 1]'hlen_app:=by
              simp only [hsp]
             rw [hleft,hget]
             congr 1;omega
            exact hrev2.symm.trans hrev1
           have hfirst : w'[idx + 1]=l0:=by
            have hge : (x :: suff).length ≤ idx + 1:=by omega
            have hplen : 0 < pref.length:=List.length_pos_of_ne_nil hpref_ne
            have hlt_p : idx + 1 - (x :: suff).length < pref.length:=by
             rw [heq_j,Nat.sub_self];exact hplen
            have hstep : w'[idx + 1]=pref[idx + 1 - (x :: suff).length]'hlt_p :=
             List.getElem_append_right hge
            rw [hstep]
            have hz0 : idx + 1 - (x :: suff).length=0:=by omega
            have hp0 : pref[idx + 1 - (x :: suff).length]'hlt_p=pref[0]'hplen:=by
             congr 1
            rw [hp0]
            cases pref with
            | nil=>exact (hpref_ne rfl).elim
            | cons p0 ps =>
             simp only [List.cons_append,List.cons.injEq] at hsp
             exact hsp.1.symm
           rw [hlast,hfirst] at hinv
           have hinv' : l_last=litInv l0:=by rw [hinv,litInv_inv]
           exact hcyc hinv'
          ·
           have hge : (x :: suff).length ≤ idx:=by omega
           have h1 : w'[idx]=pref[idx - (x :: suff).length]'(by omega) :=
            List.getElem_append_right hge
           have h2 : w'[idx + 1]=pref[idx + 1 - (x :: suff).length]'(by omega) :=
            List.getElem_append_right (by omega)
           rw [h1,h2] at hinv
           have horig:=hred_orig (idx - (x :: suff).length) (by omega)
           have hg1 : (l0 :: rest)[idx - (x :: suff).length]'(by omega) =
             pref[idx - (x :: suff).length]'(by omega):=by
            simp only [hsp];exact List.getElem_append_left (by omega)
           have hg2 : (l0 :: rest)[idx - (x :: suff).length + 1]'(by omega) =
             pref[idx + 1 - (x :: suff).length]'(by omega):=by
            have heq_idx : idx - (x :: suff).length + 1=idx + 1 - (x :: suff).length:=by omega
            simp only [hsp]
            rw [List.getElem_append_left (by omega)]
            congr 1
           rw [hg1,hg2] at horig
           exact horig hinv
        have hw'_ne : w' ≠ []:=List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil x suff) pref
        refine ⟨w',v',hw'_ne,hv'_eqv,hw'_AD,hw'_red,hw'_loop,?_⟩
        have hhd : w'.head hw'_ne=x:=rfl
        have hgl : w'.getLast hw'_ne=pref.getLast hpref_ne :=
         List.getLast_append_of_ne_nil hw'_ne hpref_ne
        rw [hhd,hgl,hpref_g _ (List.getLast_mem hpref_ne)]
        exact hx_g
     rcases hex_rot with ⟨w',v',hw'_ne,hv'_eqv,hw'_AD,hw'_red,hw'_loop,hw'_opp⟩
     have hsplit_runs : ∀ (u : List ArtinLit) (vstart vend : YVert rules)
       (hu_ne : u ≠ []),
       ((∃ x y,vstart=embA rules x y ∧ ProgEquiv rules x τ) ∨
        (∃ x y,vstart=embD rules x y ∧ ProgEquiv rules y τ)) →
       (∀ l ∈ u,l.1=genA ∨ l.1=genD) →
       ArtinReduced u → runY rules vstart u=some vend →
       ∃ (runs : List (Bool × ℤ × YVert rules × YVert rules)) (hruns : runs ≠ []),
        (runs.head hruns).1=decide ((u.head hu_ne).1=genA) ∧
        (runs.getLast hruns).1=decide ((u.getLast hu_ne).1=genA) ∧
        (runs.head hruns).2.2.1=vstart ∧
        (runs.getLast hruns).2.2.2=vend ∧
        (∀ r ∈ runs,ProgEquiv rules r.2.1 τ ∧
         onLine rules (r.1,r.2.1) r.2.2.1 ∧
         onLine rules (r.1,r.2.1) r.2.2.2 ∧
         r.2.2.1 ≠ r.2.2.2) ∧
        (∀ idx (hidx : idx + 1 < runs.length),
         runs[idx].1 ≠ runs[idx + 1].1 ∧
         runs[idx].2.2.2=runs[idx + 1].2.2.1):=by
      intro u
      induction hn_u : u.length using Nat.strong_induction_on generalizing u with
      | h len_u ih_u =>
       intro vstart vend hu_ne hv_st hu_AD hu_red hu_run
       set g0:=(u.head hu_ne).1
       let pref:=u.takeWhile (fun l=>decide (l.1=g0))
       let suff:=u.dropWhile (fun l=>decide (l.1=g0))
       have hsp : pref ++ suff=u:=List.takeWhile_append_dropWhile
       have hpref_ne : pref ≠ []:=by
        cases u with
        | nil=>exact (hu_ne rfl).elim
        | cons a as=>simp [pref,g0]
       have hpref_all : ∀ l ∈ pref,l.1=g0:=fun l hl=>by
        have:=mem_takeWhile_imp hl;simpa using this
       have hg0_AD : g0=genA ∨ g0=genD:=hu_AD _ (List.head_mem hu_ne)
       have hpref_red : ArtinReduced pref:=by
        have hsub : ∀ a b : List ArtinLit,ArtinReduced (a ++ b) → ArtinReduced a:=by
         intro a b hab;induction a with
         | nil=>trivial
         | cons x xs iha =>
          refine ⟨fun ⟨pr,sf,hxs,hpc⟩=>hab.1 ⟨pr,sf ++ b,by simp [hxs],hpc⟩,
           iha hab.2⟩
        exact hsub pref suff (hsp ▸ hu_red)
       rw [← hsp,runY_append] at hu_run
       cases hpr : runY rules vstart pref with
       | none=>rw [hpr] at hu_run;cases hu_run
       | some vmid =>
        rw [hpr,Option.bind_some] at hu_run
        obtain ⟨hne_mid,hA_mid,hD_mid⟩ :=
         runY_monochromatic_ne hg0_AD hpref_ne hpref_all hpref_red hpr
        have hrun_info : ∃ coord : ℤ,
          ProgEquiv rules coord τ ∧
          onLine rules (decide (g0=genA),coord) vstart ∧
          onLine rules (decide (g0=genA),coord) vmid:=by
         have hAD_eqv : ∀ {n yA xD m : ℤ},embA rules n yA=embD rules xD m →
           ProgEquiv rules n m:=by
          intro n yA xD m hmeet
          obtain ⟨i,k,_,_,rfl,rfl⟩:=embA_eq_embD_iff.mp hmeet
          cases hi : i.1 with
          | zero =>
           have hi0 : i=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hi
           subst hi0;simp;exact Relation.EqvGen.refl _
          | succ idx =>
           have hidx : idx < rules.length:=by have:=i.2;omega
           have hi_eq : i=⟨idx + 1,Nat.succ_lt_succ hidx⟩:=Fin.ext hi
           subst hi_eq;rw [extRule_succ rules idx hidx]
           exact Relation.EqvGen.rel _ _ ⟨rules[idx],List.getElem_mem hidx,k,rfl,rfl⟩
         rcases hg0_AD with hgA | hgD
         ·obtain ⟨x,y₁,y₂,hv1,hv2,_⟩:=hA_mid hgA
          refine ⟨x,?_,by simp [onLine,hgA];exact ⟨y₁,hv1⟩,
           by simp [onLine,hgA];exact ⟨y₂,hv2⟩⟩
          rcases hv_st with ⟨xa,ya,heqa,hpa⟩ | ⟨xd,yd,heqd,hpd⟩
          ·obtain ⟨rfl,_⟩:=embA_inj (hv1.symm.trans heqa);exact hpa
          ·exact Relation.EqvGen.trans _ _ _ (hAD_eqv (hv1.symm.trans heqd)) hpd
         ·obtain ⟨x₁,x₂,y,hv1,hv2,_⟩:=hD_mid hgD
          have hne_gA : g0 ≠ genA:=by rw [hgD];decide
          refine ⟨y,?_,by simp [onLine,hne_gA];exact ⟨x₁,hv1⟩,
           by simp [onLine,hne_gA];exact ⟨x₂,hv2⟩⟩
          rcases hv_st with ⟨xa,ya,heqa,hpa⟩ | ⟨xd,yd,heqd,hpd⟩
          ·exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (hAD_eqv (heqa.symm.trans hv1))) hpa
          ·obtain ⟨_,rfl⟩:=embD_inj (hv1.symm.trans heqd);exact hpd
        rcases hrun_info with ⟨coord,hcoord_eqv,hon_st,hon_mid⟩
        let firstRun : Bool × ℤ × YVert rules × YVert rules :=
         (decide (g0=genA),coord,vstart,vmid)
        cases hsuff : suff with
        | nil =>
         rw [hsuff] at hu_run hsp
         simp only [runY,Option.some.injEq] at hu_run;subst hu_run
         rw [List.append_nil] at hsp
         refine ⟨[firstRun],List.cons_ne_nil firstRun [],rfl,?_,rfl,rfl,?_,?_⟩
         ·have hgl_mem : u.getLast hu_ne ∈ pref:=by
           rw [hsp];exact List.getLast_mem hu_ne
          simp [firstRun,hpref_all _ hgl_mem]
         ·intro r hr;simp only [List.mem_singleton] at hr;subst hr
          exact ⟨hcoord_eqv,hon_st,hon_mid,hne_mid⟩
         ·intro idx hidx;simp at hidx
        | cons s0 ss =>
         have hsuff_ne : s0 :: ss ≠ []:=List.cons_ne_nil s0 ss
         have hs0_ne : s0.1 ≠ g0:=by
          have hdw : ∀ (l : List ArtinLit) (p : ArtinLit → Bool) (a : ArtinLit) (as : List ArtinLit),
            l.dropWhile p=a :: as → p a=false:=by
           intro l p a as;induction l with
           | nil=>intro h;simp at h
           | cons b bs ihl =>
            intro h;simp only [List.dropWhile_cons] at h
            cases hpb : p b with
            | true=>rw [hpb] at h;exact ihl h
            | false=>rw [hpb] at h;injection h with hba;rw [← hba,hpb]
          have hnot : decide (s0.1=g0)=false:=hdw u _ s0 ss hsuff
          simpa using hnot
         have hsuff_lt : (s0 :: ss).length < len_u:=by
          have:=congrArg List.length hsp
          rw [List.length_append,hsuff] at this
          have hpos : 0 < pref.length:=List.length_pos_of_ne_nil hpref_ne
          omega
         have hsuff_AD : ∀ l ∈ s0 :: ss,l.1=genA ∨ l.1=genD:=fun l hl =>
          hu_AD l (by rw [← hsp,hsuff];exact List.mem_append_right _ hl)
         have hsuff_red : ArtinReduced (s0 :: ss):=by
          have hdrop : ∀ a b : List ArtinLit,ArtinReduced (a ++ b) → ArtinReduced b:=by
           intro a b hab;induction a with
           | nil=>exact hab
           | cons x xs iha=>exact iha hab.2
          exact hdrop pref (s0 :: ss) (by rw [← hsuff,hsp];exact hu_red)
         have hvmid_eqv:=hrun_eqv pref vstart vmid
          (fun l hl=>hu_AD l (by rw [← hsp];exact List.mem_append_left _ hl)) hpr hv_st
         rw [hsuff] at hu_run
         obtain ⟨tailRuns,htr_ne,htr_hd,htr_last,htr_vst,htr_vend,htr_all,htr_adj⟩ :=
          ih_u (s0 :: ss).length hsuff_lt (s0 :: ss) rfl vmid vend hsuff_ne hvmid_eqv
           hsuff_AD hsuff_red hu_run
         refine ⟨firstRun :: tailRuns,List.cons_ne_nil firstRun tailRuns,rfl,?_,rfl,?_,?_,?_⟩
         ·rw [List.getLast_cons htr_ne,htr_last]
          have hgl : u.getLast hu_ne=(s0 :: ss).getLast hsuff_ne:=by
           have hcongr : ∀ {a b : List ArtinLit} (hab : a=b) (ha : a ≠ []) (hb : b ≠ []),
             a.getLast ha=b.getLast hb:=by rintro a _ rfl _ _;rfl
           have h1:=hcongr (hsp.symm.trans (by rw [hsuff])) hu_ne
            (List.append_ne_nil_of_right_ne_nil pref hsuff_ne)
           exact h1.trans (List.getLast_append_of_ne_nil
            (List.append_ne_nil_of_right_ne_nil pref hsuff_ne) hsuff_ne)
          rw [hgl]
         ·rw [List.getLast_cons htr_ne];exact htr_vend
         ·intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          ·exact ⟨hcoord_eqv,hon_st,hon_mid,hne_mid⟩
          ·exact htr_all r hr'
         ·intro idx hidx
          cases idx with
          | zero =>
           simp only [List.getElem_cons_zero,List.getElem_cons_succ]
           have h0 : tailRuns[0]'(by simp at hidx;omega)=tailRuns.head htr_ne:=by
            cases tailRuns with
            | nil=>exact (htr_ne rfl).elim
            | cons _ _=>rfl
           rw [h0,htr_hd,htr_vst]
           refine ⟨?_,rfl⟩
           rcases hg0_AD with hgA | hgD <;>
           rcases hsuff_AD s0 (List.mem_cons_self ..) with hsA | hsD
           ·exact (hs0_ne (hsA.trans hgA.symm)).elim
           ·simp [firstRun,hgA,hsD,genA,genD]
           ·simp [firstRun,hgD,hsA,genA,genD]
           ·exact (hs0_ne (hsD.trans hgD.symm)).elim
          | succ idx' =>
           exact htr_adj idx' (Nat.lt_of_succ_lt_succ hidx)
     obtain ⟨runs,hruns_ne,hruns_hd,hruns_last,hruns_vst,hruns_vend,hruns_all,hruns_adj⟩ :=
      hsplit_runs w' v' v' hw'_ne hv'_eqv hw'_AD hw'_red hw'_loop
     have hcyc_alt : (runs.getLast hruns_ne).1 ≠ (runs.head hruns_ne).1:=by
      rw [hruns_last,hruns_hd]
      rcases hw'_AD _ (List.head_mem hw'_ne) with h1 | h1 <;>
      rcases hw'_AD _ (List.getLast_mem hw'_ne) with h2 | h2
      ·exact (hw'_opp (h1.trans h2.symm)).elim
      ·simp [h1,h2,genA,genD]
      ·simp [h1,h2,genA,genD]
      ·exact (hw'_opp (h1.trans h2.symm)).elim
     have hruns_len_ge2 : 2 ≤ runs.length:=by
      cases runs with
      | nil=>exact (hruns_ne rfl).elim
      | cons r0 rs =>
       cases rs with
       | nil=>simp at hcyc_alt
       | cons _ _=>simp
     have hne_fin : (Finset.univ : Finset (Fin runs.length)).Nonempty :=
      ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
     obtain ⟨k₀,_,hk₀_max⟩:=Finset.exists_max_image Finset.univ
      (fun k : Fin runs.length=>lineDepth hdisj hτ ((runs[k.1]'k.2).1,(runs[k.1]'k.2).2.1)) hne_fin
     let k_prev : Fin runs.length:=⟨(k₀.1 + runs.length - 1) % runs.length,Nat.mod_lt _ (by omega)⟩
     let k_next : Fin runs.length:=⟨(k₀.1 + 1) % runs.length,Nat.mod_lt _ (by omega)⟩
     have hpair_prop : ∀ (a : Fin runs.length),
       let b : Fin runs.length:=⟨(a.1 + 1) % runs.length,Nat.mod_lt _ (by omega)⟩
       (runs[a.1]'a.2).1 ≠ (runs[b.1]'b.2).1 ∧ (runs[a.1]'a.2).2.2.2=(runs[b.1]'b.2).2.2.1:=by
      intro a b
      by_cases hlt : a.1 + 1 < runs.length
      ·have hb : b.1=a.1 + 1:=Nat.mod_eq_of_lt hlt
       have hr_b : runs[b.1]'b.2=runs[a.1 + 1]'hlt:=by congr 1
       rw [hr_b];exact hruns_adj a.1 hlt
      ·have ha_last : a.1=runs.length - 1:=by have:=a.2;omega
       have hb0 : b.1=0:=by simp [b,ha_last,show runs.length - 1 + 1=runs.length by omega]
       have hget_last : runs[a.1]'a.2=runs.getLast hruns_ne:=by
        rw [List.getLast_eq_getElem];congr 1
       have hget_head : runs[b.1]'b.2=runs.head hruns_ne:=by
        rw [List.head_eq_getElem_zero];congr 1
       rw [hget_last,hget_head]
       exact ⟨hcyc_alt,hruns_vend.trans hruns_vst.symm⟩
     have hprev_succ : (k_prev.1 + 1) % runs.length=k₀.1:=by
      have hk0_lt : k₀.1 < runs.length:=k₀.2
      dsimp only [k_prev]
      by_cases h0 : k₀.1=0
      ·rw [h0];simp [show runs.length - 1 + 1=runs.length by omega]
      ·have hsub_lt : k₀.1 - 1 < runs.length:=by omega
       rw [show k₀.1 + runs.length - 1=(k₀.1 - 1) + runs.length by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt hsub_lt,show k₀.1 - 1 + 1=k₀.1 by omega,
        Nat.mod_eq_of_lt hk0_lt]
     obtain ⟨hprev_alt,hprev_eq⟩:=hpair_prop k_prev
     obtain ⟨hnext_alt,hnext_eq⟩:=hpair_prop k₀
     have hr_ps : runs[(k_prev.1 + 1) % runs.length]'(Nat.mod_lt _ (by omega))=runs[k₀.1]'k₀.2:=by
      congr 1
     rw [hr_ps] at hprev_alt hprev_eq
     let r₀ := runs[k₀.1]'k₀.2
     let r_prev:=runs[k_prev.1]'k_prev.2
     let r_next:=runs[k_next.1]'k_next.2
     have hprev_alt' : r_prev.1 = !r₀.1:=by
      change r_prev.1 ≠ r₀.1 at hprev_alt
      cases h1 : r_prev.1 <;> cases h2 : r₀.1
      ·rw [h1,h2] at hprev_alt;exact (hprev_alt rfl).elim
      ·rfl
      ·rfl
      ·rw [h1,h2] at hprev_alt;exact (hprev_alt rfl).elim
     have hnext_alt' : r_next.1 = !r₀.1:=by
      change r₀.1 ≠ r_next.1 at hnext_alt
      cases h1 : r_next.1 <;> cases h2 : r₀.1
      ·rw [h1,h2] at hnext_alt;exact (hnext_alt rfl).elim
      ·rfl
      ·rfl
      ·rw [h1,h2] at hnext_alt;exact (hnext_alt rfl).elim
     have hd_prev_lt : lineDepth hdisj hτ (r_prev.1,r_prev.2.1) <
       lineDepth hdisj hτ (r₀.1,r₀.2.1):=by
      have hle:=hk₀_max k_prev (Finset.mem_univ _)
      have hne_d : lineDepth hdisj hτ (r_prev.1,r_prev.2.1) ≠
        lineDepth hdisj hτ (r₀.1,r₀.2.1):=by
       unfold lineDepth
       rw [hprev_alt']
       cases r₀.1 <;> simp <;> omega
      exact Nat.lt_of_le_of_ne hle hne_d
     have hd_next_lt : lineDepth hdisj hτ (r_next.1,r_next.2.1) <
       lineDepth hdisj hτ (r₀.1,r₀.2.1):=by
      have hle:=hk₀_max k_next (Finset.mem_univ _)
      have hne_d : lineDepth hdisj hτ (r_next.1,r_next.2.1) ≠
        lineDepth hdisj hτ (r₀.1,r₀.2.1):=by
       unfold lineDepth
       rw [hnext_alt']
       cases r₀.1 <;> simp <;> omega
      exact Nat.lt_of_le_of_ne hle hne_d
     obtain ⟨hk0_eqv,hk0_on1,hk0_on2,hk0_ne⟩:=hruns_all r₀ (List.getElem_mem k₀.2)
     obtain ⟨_,_,hprev_on2,_⟩:=hruns_all r_prev (List.getElem_mem k_prev.2)
     obtain ⟨_,hnext_on1,_,_⟩:=hruns_all r_next (List.getElem_mem k_next.2)
     change r_prev.2.2.2=r₀.2.2.1 at hprev_eq
     change r₀.2.2.2=r_next.2.2.1 at hnext_eq
     rw [hprev_eq] at hprev_on2
     rw [← hnext_eq] at hnext_on1
     have hsame_pt : r₀.2.2.1=r₀.2.2.2 :=
      unique_lower_intersection hdisj hτ hk0_eqv hprev_alt' hnext_alt'
       hk0_on1 hprev_on2 hk0_on2 hnext_on1 hd_prev_lt hd_next_lt
     exact hk0_ne hsame_pt
def vBasisGL (rules : List ProgRule) (τ : ℕ) (k : Fin (2 * rules.length + 1)) : IntegralGL 12 :=
 genB_GL ^ (-(τ : ℤ)) * uBasisGL rules k * genB_GL ^ (τ : ℤ)
def subgroupV (rules : List ProgRule) (τ : ℕ) : Subgroup (IntegralGL 12) :=
 Subgroup.closure (Set.range (vBasisGL rules τ))
lemma mem_subgroupV_iff (rules : List ProgRule) (τ : ℕ) (x : IntegralGL 12) :
  x ∈ subgroupV rules τ ↔
   ∃ u ∈ subgroupU rules,x=genB_GL ^ (-(τ : ℤ)) * u * genB_GL ^ (τ : ℤ):=by
 constructor
 ·intro hx
  refine Subgroup.closure_induction (p:=fun y _ =>
   ∃ u ∈ subgroupU rules,y=genB_GL ^ (-(τ : ℤ)) * u * genB_GL ^ (τ : ℤ)) ?_ ?_ ?_ ?_ hx
  ·rintro _ ⟨k,rfl⟩
   exact ⟨uBasisGL rules k,Subgroup.subset_closure ⟨k,rfl⟩,rfl⟩
  ·exact ⟨1,one_mem _,by simp⟩
  ·rintro a b _ _ ⟨ua,hua,rfl⟩ ⟨ub,hub,rfl⟩
   exact ⟨ua * ub,mul_mem hua hub,by simp [zpow_neg];group⟩
  ·rintro a _ ⟨ua,hua,rfl⟩
   exact ⟨ua⁻¹,inv_mem hua,by simp [zpow_neg];group⟩
 ·rintro ⟨u,hu,rfl⟩
  refine Subgroup.closure_induction (p:=fun y _ =>
   genB_GL ^ (-(τ : ℤ)) * y * genB_GL ^ (τ : ℤ) ∈ subgroupV rules τ) ?_ ?_ ?_ ?_ hu
  ·rintro _ ⟨k,rfl⟩
   exact Subgroup.subset_closure ⟨k,rfl⟩
  ·simp only [mul_one,zpow_neg,inv_mul_cancel];exact one_mem _
  ·rintro a b _ _ ha hb
   have hmul : genB_GL ^ (-(τ : ℤ)) * (a * b) * genB_GL ^ (τ : ℤ) =
     (genB_GL ^ (-(τ : ℤ)) * a * genB_GL ^ (τ : ℤ)) *
     (genB_GL ^ (-(τ : ℤ)) * b * genB_GL ^ (τ : ℤ)):=by simp [zpow_neg];group
   rw [hmul];exact mul_mem ha hb
  ·rintro a _ ha
   have hinv : genB_GL ^ (-(τ : ℤ)) * a⁻¹ * genB_GL ^ (τ : ℤ) =
     (genB_GL ^ (-(τ : ℤ)) * a * genB_GL ^ (τ : ℤ))⁻¹ := by simp [zpow_neg];group
   rw [hinv];exact inv_mem ha
lemma subgroupV_le_subgroupJ (rules : List ProgRule) (τ : ℕ) :
  subgroupV rules τ ≤ subgroupJ:=by
 intro x hx
 obtain ⟨u,hu,rfl⟩:=(mem_subgroupV_iff rules τ x).mp hx
 have hb : genB_GL ∈ subgroupJ:=Subgroup.subset_closure ⟨genB,by simp,rfl⟩
 exact mul_mem (mul_mem (zpow_mem hb _) (subgroupU_le_subgroupJ rules hu)) (zpow_mem hb _)
theorem subgroupV_inf_L_eq_bot {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℕ} (hτ : ∀ r ∈ rules,∀ k : ℤ,(τ : ℤ) ≠ r.alpha + (r.p : ℤ) * k)
  {x : IntegralGL 12} (hxV : x ∈ subgroupV rules τ) (hxL : x ∈ subgroupL) : x=1:=by
 obtain ⟨u,hu,rfl⟩:=(mem_subgroupV_iff rules τ x).mp hxV
 obtain ⟨w_u,hw_u_eval,hw_u_run⟩:=exists_loop_of_mem_subgroupU hu
 obtain ⟨w_ℓ,hw_ℓ_red,hw_ℓ_AD,hw_ℓ_eval⟩:=exists_AD_reduced_word hxL
 set W:=powLit genB (-(τ : ℤ)) ++ w_u ++ powLit genB (τ : ℤ)
 have hW_eval : evalArtin W=evalArtin w_ℓ := by
  simp only [W,evalArtin_append,evalArtin_powLit,hw_u_eval,hw_ℓ_eval];rfl
 have hW_run : runY rules (embA rules (τ : ℤ) 0) W=some (embA rules (τ : ℤ) 0):=by
  have h1:=(runY_powB_embA rules (τ : ℤ) 0 (-(τ : ℤ))).1
  rw [add_neg_cancel] at h1
  have h3:=(runY_powB_embA rules 0 0 (τ : ℤ)).1
  rw [zero_add] at h3
  simp only [W,runY_append,h1,Option.bind_some,hw_u_run,h3]
 have hred_eq : artinReduce W=w_ℓ := artinReduce_eq_of_AD_word hw_ℓ_AD hw_ℓ_red hW_eval
 have hrun_ℓ : runY rules (embA rules (τ : ℤ) 0) w_ℓ = some (embA rules (τ : ℤ) 0) :=
  (runY_and_cocycle_of_artinReduces (hred_eq ▸ artinReduces_artinReduce W) hW_run).1
 have hnil : w_ℓ = [] :=
  no_nonempty_AD_loop hdisj hτ w_ℓ (embA rules (τ : ℤ) 0)
   (Or.inl ⟨(τ : ℤ),0,rfl,Relation.EqvGen.refl _⟩) hw_ℓ_AD hw_ℓ_red hrun_ℓ
 rw [← hw_ℓ_eval,hnil];rfl
def hBasisGL (rules : List ProgRule) (τ : ℕ) (k : Fin (2 * rules.length + 2)) : IntegralGL 12 :=
 if h : k.1 < 2 * rules.length + 1 then
  vBasisGL rules τ ⟨k.1,h⟩
 else
  genE_GL
def subgroupH (rules : List ProgRule) (τ : ℕ) : Subgroup (IntegralGL 12) :=
 Subgroup.closure (Set.range (hBasisGL rules τ))
lemma subgroupH_le_subgroupG (rules : List ProgRule) (τ : ℕ) :
  subgroupH rules τ ≤ subgroupG:=by
 rw [subgroupH,Subgroup.closure_le]
 rintro _ ⟨k,rfl⟩
 have hJ_le_G : subgroupJ ≤ subgroupG:=Subgroup.closure_mono (Set.image_mono (by
  intro x hx;rcases hx with rfl | rfl | rfl | rfl <;> simp))
 unfold hBasisGL
 split_ifs with h
 ·exact hJ_le_G (subgroupV_le_subgroupJ rules τ (Subgroup.subset_closure ⟨_,rfl⟩))
 ·exact Subgroup.subset_closure ⟨genE,by simp,rfl⟩
lemma vBasis_free (rules : List ProgRule) (τ : ℕ) :
  Function.Injective (FreeGroup.lift (vBasisGL rules τ)):=by
 rw [injective_iff_map_eq_one]
 intro x hx
 have hconj : FreeGroup.lift (vBasisGL rules τ) x =
   genB_GL ^ (-(τ : ℤ)) * FreeGroup.lift (uBasisGL rules) x * genB_GL ^ (τ : ℤ):=by
  let φ : IntegralGL 12 →* IntegralGL 12 :=
   { toFun:=fun z=>genB_GL ^ (-(τ : ℤ)) * z * genB_GL ^ (τ : ℤ),map_one':=by simp [zpow_neg],map_mul':=fun a b=>by simp [zpow_neg];group }
  have hcomp : FreeGroup.lift (vBasisGL rules τ) = φ.comp (FreeGroup.lift (uBasisGL rules)):=by
   apply FreeGroup.ext_hom;intro k
   simp [φ,vBasisGL]
  rw [hcomp]
  rfl
 rw [hconj] at hx
 have hu1 : FreeGroup.lift (uBasisGL rules) x=1:=by
  have:=congrArg (fun z=>genB_GL ^ (τ : ℤ) * z * genB_GL ^ (-(τ : ℤ))) hx
  simp only [zpow_neg,mul_one] at this
  simpa [mul_assoc] using this
 exact uBasis_free rules (hu1.trans (map_one _).symm)
lemma hWord_to_HNN {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℕ} (hτ : ∀ r ∈ rules,∀ k : ℤ,(τ : ℤ) ≠ r.alpha + (r.p : ℤ) * k)
  (w : List (Fin (2 * rules.length + 2) × Bool)) (hred : FreeGroup.IsReduced w) :
  ∃ (v0 : IntegralGL 12) (steps : List (Bool × IntegralGL 12)),
   v0 ∈ subgroupV rules τ ∧
   (∀ st ∈ steps,st.2 ∈ subgroupV rules τ) ∧
   HNNReduced v0 steps ∧
   evalHNN v0 steps=FreeGroup.lift (hBasisGL rules τ) (FreeGroup.mk w) ∧
   (steps=[] → FreeGroup.mk w=1 ∨ v0 ≠ 1) ∧
   (∀ st2 steps2,steps=st2 :: steps2 → v0=1 →
    ∃ rest',w=(⟨2 * rules.length + 1,by omega⟩,st2.1) :: rest'):=by
 set eIdx : Fin (2 * rules.length + 2):=⟨2 * rules.length + 1,by omega⟩
 have he_val : hBasisGL rules τ eIdx=genE_GL:=by
  unfold hBasisGL;rw [dif_neg (by simp [eIdx])]
 have hnonE_eval : ∀ (u : List (Fin (2 * rules.length + 2) × Bool)),
   FreeGroup.IsReduced u → (∀ l ∈ u,l.1 ≠ eIdx) →
   FreeGroup.lift (hBasisGL rules τ) (FreeGroup.mk u) ∈ subgroupV rules τ ∧
   (u ≠ [] → FreeGroup.lift (hBasisGL rules τ) (FreeGroup.mk u) ≠ 1):=by
  intro u hu_red hu_ne
  let u' : List (Fin (2 * rules.length + 1) × Bool) :=
   u.pmap (fun l hl=>(⟨l.1.1,by
    have h1 : l.1.1 < 2 * rules.length + 2:=l.1.2
    have h2 : l.1.1 ≠ 2 * rules.length + 1:=fun heq=>hu_ne l hl (Fin.ext heq)
    omega⟩,l.2)) (fun _ hl=>hl)
  have hu'_red : FreeGroup.IsReduced u':=by
   change List.IsChain (fun a b=>a.1=b.1 → a.2=b.2) u'
   change List.IsChain (fun a b=>a.1=b.1 → a.2=b.2) u at hu_red
   have hch : ∀ (l : List (Fin (2 * rules.length + 2) × Bool))
     (hl : ∀ x ∈ l,x.1 ≠ eIdx),
     List.IsChain (fun a b=>a.1=b.1 → a.2=b.2) l →
     List.IsChain (fun a b=>a.1=b.1 → a.2=b.2)
      (l.pmap (fun x hx=>((⟨x.1.1,by
       have h1:=x.1.2;have h2 : x.1.1 ≠ 2 * rules.length + 1:=fun h=>hl x hx (Fin.ext h)
       omega⟩ : Fin (2 * rules.length + 1)),x.2)) (fun _ hx=>hx)):=by
    intro l;induction l with
    | nil=>intro _ _;simp
    | cons a as ihl =>
     intro hl hch'
     cases as with
     | nil=>simp
     | cons b bs =>
      simp only [List.pmap,List.isChain_cons_cons] at hch' ⊢
      refine ⟨fun h1=>hch'.1 (Fin.ext (congrArg (Fin.val : Fin (2 * rules.length + 1) → ℕ) h1)),?_⟩
      have hrec:=ihl (fun z hz=>hl z (List.mem_cons_of_mem a hz)) hch'.2
      simp only [List.pmap] at hrec
      convert hrec using 2
      apply List.pmap_congr_left
      intro _ _ _ _;rfl
   exact hch u hu_ne hu_red
  have heq_eval : FreeGroup.lift (hBasisGL rules τ) (FreeGroup.mk u) =
    FreeGroup.lift (vBasisGL rules τ) (FreeGroup.mk u'):=by
   have haux : ∀ (l : List (Fin (2 * rules.length + 2) × Bool)) (hl : ∀ x ∈ l,x.1 ≠ eIdx),
     FreeGroup.lift (hBasisGL rules τ) (FreeGroup.mk l) =
     FreeGroup.lift (vBasisGL rules τ) (FreeGroup.mk (l.pmap (fun x hx=>((⟨x.1.1,by
      have h1:=x.1.2;have h2 : x.1.1 ≠ 2 * rules.length + 1:=fun h=>hl x hx (Fin.ext h)
      omega⟩ : Fin (2 * rules.length + 1)),x.2)) (fun _ hx=>hx))):=by
    intro l;induction l with
    | nil=>intro _;rfl
    | cons a as ihl =>
     intro hl
     have ha_lt : a.1.1 < 2 * rules.length + 1:=by
      have h1:=a.1.2;have h2 : a.1.1 ≠ 2 * rules.length + 1:=fun h=>hl a (List.mem_cons_self ..) (Fin.ext h)
      omega
     have hcons : FreeGroup.mk (a :: as)=FreeGroup.mk [a] * FreeGroup.mk as:=by
      rw [FreeGroup.mul_mk];rfl
     have hcons' : ∀ (hd : Fin (2 * rules.length + 1) × Bool) (tl : List (Fin (2 * rules.length + 1) × Bool)),
       FreeGroup.mk (hd :: tl)=FreeGroup.mk [hd] * FreeGroup.mk tl:=fun _ _=>by
      rw [FreeGroup.mul_mk];rfl
     simp only [List.pmap]
     rw [hcons,hcons',map_mul,map_mul,ihl (fun z hz=>hl z (List.mem_cons_of_mem a hz))]
     congr 1
     ·rcases a with ⟨ag,ab⟩
      cases ab
      ·have h1 : FreeGroup.mk [(ag,false)]=(FreeGroup.of ag)⁻¹ := by
        rw [FreeGroup.of,FreeGroup.inv_mk];rfl
       have h2 : FreeGroup.mk [((⟨ag.1,ha_lt⟩ : Fin (2 * rules.length + 1)),false)] =
         (FreeGroup.of (⟨ag.1,ha_lt⟩ : Fin (2 * rules.length + 1)))⁻¹ := by
        rw [FreeGroup.of,FreeGroup.inv_mk];rfl
       rw [h1,h2,map_inv,map_inv]
       simp [hBasisGL,ha_lt]
      ·change FreeGroup.lift (hBasisGL rules τ) (FreeGroup.of ag) =
        FreeGroup.lift (vBasisGL rules τ) (FreeGroup.of ⟨ag.1,ha_lt⟩)
       simp [hBasisGL,ha_lt]
     ·congr 2
      apply List.pmap_congr_left
      intro _ _ _ _;rfl
   exact haux u hu_ne
  refine ⟨?_,?_⟩
  ·rw [heq_eval]
   have hle : (FreeGroup.lift (vBasisGL rules τ)).range ≤ subgroupV rules τ := by
    rintro _ ⟨y,rfl⟩
    induction y using FreeGroup.induction_on with
    | C1=>simp
    | of k=>simp;exact Subgroup.subset_closure (Set.mem_range_self k)
    | inv_of k=>simp;exact Subgroup.subset_closure (Set.mem_range_self k)
    | mul a b iha ihb=>rw [map_mul];exact mul_mem iha ihb
   exact hle ⟨FreeGroup.mk u',rfl⟩
  ·intro hne_u h1
   rw [heq_eval] at h1
   have hu'_1 : FreeGroup.mk u'=1:=vBasis_free rules τ (h1.trans (map_one _).symm)
   have hu'_nil : u'=[]:=by
    have:=congrArg FreeGroup.toWord hu'_1
    rw [FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp hu'_red,FreeGroup.toWord_one] at this
    exact this
   have hlen:=congrArg List.length hu'_nil
   simp only [u',List.length_pmap,List.length_nil] at hlen
   exact hne_u (List.eq_nil_of_length_eq_zero hlen)
 induction hn : w.length using Nat.strong_induction_on generalizing w with
 | h len ih =>
  let pref:=w.takeWhile (fun l=>decide (l.1 ≠ eIdx))
  let suff:=w.dropWhile (fun l=>decide (l.1 ≠ eIdx))
  have hsp : pref ++ suff=w:=List.takeWhile_append_dropWhile
  have hpref_ne : ∀ l ∈ pref,l.1 ≠ eIdx:=fun l hl=>by
   have:=mem_takeWhile_imp hl;simpa using this
  have hred_split : ∀ (a b : List (Fin (2 * rules.length + 2) × Bool)),
    FreeGroup.IsReduced (a ++ b) → FreeGroup.IsReduced a ∧ FreeGroup.IsReduced b:=by
   intro a b hab
   change List.IsChain _ (a ++ b) at hab
   change List.IsChain _ a ∧ List.IsChain _ b
   constructor
   ·induction a with
    | nil=>simp
    | cons x xs iha =>
     cases xs with
     | nil=>simp
     | cons y ys =>
      simp only [List.cons_append,List.isChain_cons_cons] at hab ⊢
      exact ⟨hab.1,iha hab.2⟩
   ·induction a with
    | nil=>exact hab
    | cons x xs iha =>
     rw [List.cons_append] at hab
     exact iha (List.isChain_cons.mp hab).2
  obtain ⟨hpref_red,hsuff_red⟩:=hred_split pref suff (hsp ▸ hred)
  obtain ⟨hv0_mem,hv0_ne_of_ne⟩:=hnonE_eval pref hpref_red hpref_ne
  set v0:=FreeGroup.lift (hBasisGL rules τ) (FreeGroup.mk pref)
  cases hs : suff with
  | nil =>
   rw [hs,List.append_nil] at hsp
   have hw_eq : w=pref:=hsp.symm
   rw [hw_eq]
   refine ⟨v0,[],hv0_mem,(fun _ h=>by cases h),
    ⟨subgroupV_le_subgroupJ rules τ hv0_mem,(fun _ h=>by cases h),(fun _ hi=>by simp at hi)⟩,
    rfl,?_,(fun _ _ h=>by cases h)⟩
   intro _
   by_cases hp0 : pref=[]
   ·left;rw [hp0];rfl
   ·right;exact hv0_ne_of_ne hp0
  | cons e0 rest =>
   have he0_eq : e0.1=eIdx:=by
    have hdw : ∀ (l : List (Fin (2 * rules.length + 2) × Bool))
      (p : Fin (2 * rules.length + 2) × Bool → Bool) a as,
      l.dropWhile p=a :: as → p a=false:=by
     intro l p a as;induction l with
     | nil=>intro h;simp at h
     | cons b bs ihl =>
      intro h;simp only [List.dropWhile_cons] at h
      cases hpb : p b with
      | true=>rw [hpb] at h;exact ihl h
      | false=>rw [hpb] at h;injection h with hba;rw [← hba,hpb]
    have hfalse:=hdw w _ e0 rest hs
    simpa using hfalse
   have hrest_red : FreeGroup.IsReduced rest:=by
    rw [hs] at hsuff_red
    exact (List.isChain_cons.mp hsuff_red).2
   have hrest_lt : rest.length < len:=by
    have:=congrArg List.length hsp;rw [List.length_append,hs] at this;simp at this;omega
   obtain ⟨v1,steps1,hv1_mem,hst1_V,hnn1,heval1,_,hstart1⟩ :=
    ih rest.length hrest_lt rest hrest_red rfl
   have hnopinch0 : ∀ (st2 : Bool × IntegralGL 12) (steps2 : List (Bool × IntegralGL 12)),
     steps1=st2 :: steps2 → e0.2 = !st2.1 → v1 ∉ subgroupL:=by
    intro st2 steps2 hsteps1 hsign hv1L
    have hv1_one : v1=1:=subgroupV_inf_L_eq_bot hdisj hτ hv1_mem hv1L
    obtain ⟨rest',hrest'⟩:=hstart1 st2 steps2 hsteps1 hv1_one
    rw [hs,hrest'] at hsuff_red
    have hbad:=(List.isChain_cons_cons.mp hsuff_red).1 he0_eq
    cases h2 : st2.1 <;> simp [hsign,h2] at hbad
   refine ⟨v0,(e0.2,v1) :: steps1,hv0_mem,?_,?_,?_,(fun h=>by cases h),?_⟩
   ·intro st hst
    rcases List.mem_cons.mp hst with rfl | hst'
    ·exact hv1_mem
    ·exact hst1_V st hst'
   ·refine ⟨subgroupV_le_subgroupJ rules τ hv0_mem,?_,?_⟩
    ·intro st hst
     rcases List.mem_cons.mp hst with rfl | hst'
     ·exact subgroupV_le_subgroupJ rules τ hv1_mem
     ·exact hnn1.2.1 st hst'
    ·intro i hi
     cases i with
     | zero =>
      revert hi hnopinch0
      cases steps1 with
      | nil=>intro _ hi;simp at hi
      | cons st2 steps2 =>
       intro hnp _
       simp only [List.getElem_cons_zero,List.getElem_cons_succ]
       exact hnp st2 steps2 rfl
     | succ i' =>
      exact hnn1.2.2 i' (Nat.lt_of_succ_lt_succ hi)
   ·rw [← hsp,hs,evalHNN,heval1]
    have hmk : FreeGroup.mk (pref ++ e0 :: rest) =
      FreeGroup.mk pref * FreeGroup.mk [e0] * FreeGroup.mk rest:=by
     rw [FreeGroup.mul_mk,FreeGroup.mul_mk];simp
    rw [hmk,map_mul,map_mul]
    have he0_eval : FreeGroup.lift (hBasisGL rules τ) (FreeGroup.mk [e0])=evalLit (genE,e0.2):=by
     rcases e0 with ⟨g0,b0⟩;dsimp at he0_eq;subst he0_eq
     cases b0
     ·have h1 : FreeGroup.mk [(eIdx,false)]=(FreeGroup.of eIdx)⁻¹ := by
       rw [FreeGroup.of,FreeGroup.inv_mk];rfl
      rw [h1,map_inv];simp [he_val];rfl
     ·change FreeGroup.lift (hBasisGL rules τ) (FreeGroup.of eIdx)=evalLit (genE,true)
      simp [he_val];rfl
    rw [he0_eval]
   ·intro st2 steps2 hst hv0_1
    injection hst with heq_st _
    have hp_nil : pref=[]:=by
     by_contra hpne;exact hv0_ne_of_ne hpne hv0_1
    rw [hp_nil,List.nil_append,hs] at hsp
    refine ⟨rest,?_⟩
    rw [← hsp]
    rcases e0 with ⟨g0,b0⟩;dsimp at he0_eq;subst he0_eq
    have hb : b0=st2.1:=congrArg Prod.fst heq_st
    subst hb;rfl
theorem hBasis_free {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℕ} (hτ : ∀ r ∈ rules,∀ k : ℤ,(τ : ℤ) ≠ r.alpha + (r.p : ℤ) * k) :
  Function.Injective (FreeGroup.lift (hBasisGL rules τ)):=by
 rw [injective_iff_map_eq_one]
 intro x hx
 obtain ⟨v0,steps,_,_,hnn,heval,hnil,_⟩ :=
  hWord_to_HNN hdisj hτ x.toWord FreeGroup.isReduced_toWord
 rw [FreeGroup.mk_toWord,hx] at heval
 cases steps with
 | nil =>
  simp only [evalHNN] at heval
  rcases hnil rfl with h1 | hne
  ·rwa [FreeGroup.mk_toWord] at h1
  ·exact (hne heval).elim
 | cons st rest =>
  obtain ⟨w,_,_,hw_red,hw_eval,hw_cnt,_,_,_⟩ :=
   britton_normal_form v0 (st :: rest) hnn (List.cons_ne_nil st rest)
  have hw_ne : w ≠ []:=by
   intro h0;subst h0;simp [genCount] at hw_cnt
  exact (evalArtin_ne_one_of_reduced hw_red hw_ne (hw_eval.trans heval)).elim
theorem conjE_mem_subgroupH_iff {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℕ} (hτ : ∀ r ∈ rules,∀ k : ℤ,(τ : ℤ) ≠ r.alpha + (r.p : ℤ) * k) (j : ℤ) :
  genB_GL ^ (j - (τ : ℤ)) * genE_GL * genB_GL ^ ((τ : ℤ) - j) ∈ subgroupH rules τ ↔
   ProgEquiv rules j (τ : ℤ):=by
 have he_mem : genE_GL ∈ subgroupH rules τ := by
  refine Subgroup.subset_closure ⟨⟨2 * rules.length + 1,by omega⟩,?_⟩
  unfold hBasisGL;rw [dif_neg (by dsimp;omega)]
 have hV_le_H : subgroupV rules τ ≤ subgroupH rules τ := by
  rw [subgroupV,Subgroup.closure_le]
  rintro _ ⟨k,rfl⟩
  refine Subgroup.subset_closure ⟨⟨k.1,by omega⟩,?_⟩
  unfold hBasisGL;rw [dif_pos k.2]
 have hL_comm_E : ∀ ℓ ∈ subgroupL,ℓ * genE_GL=genE_GL * ℓ := by
  intro ℓ hℓ
  refine Subgroup.closure_induction (p:=fun y _=>y * genE_GL=genE_GL * y) ?_ ?_ ?_ ?_ hℓ
  ·rintro _ ⟨g,hg,rfl⟩
   have hadj : artinAdj g genE=true:=by
    rcases hg with rfl | rfl <;> rfl
   simpa [genE_GL,evalLit] using evalLit_comm (l₁ := (g,true)) (l₂ := (genE,true)) hadj
  ·simp
  ·rintro a b _ _ ha hb
   calc a * b * genE_GL=a * (b * genE_GL):=by group
    _ = a * (genE_GL * b):=by rw [hb]
    _ = (a * genE_GL) * b:=by group
    _ = (genE_GL * a) * b:=by rw [ha]
    _ = genE_GL * (a * b):=by group
  ·rintro a _ ha
   calc a⁻¹ * genE_GL=a⁻¹ * (genE_GL * a) * a⁻¹ := by group
    _ = a⁻¹ * (a * genE_GL) * a⁻¹ := by rw [← ha]
    _ = genE_GL * a⁻¹ := by group
 constructor
 ·intro hmem
  have hrange : subgroupH rules τ = (FreeGroup.lift (hBasisGL rules τ)).range:=by
   ext y;constructor
   ·intro hy
    refine Subgroup.closure_induction (p:=fun z _=>z ∈ (FreeGroup.lift (hBasisGL rules τ)).range)
     ?_ ?_ ?_ ?_ hy
    ·rintro _ ⟨k,rfl⟩;exact ⟨FreeGroup.of k,by simp⟩
    ·exact ⟨1,map_one _⟩
    ·rintro a b _ _ ⟨xa,rfl⟩ ⟨xb,rfl⟩;exact ⟨xa * xb,map_mul _ _ _⟩
    ·rintro a _ ⟨xa,rfl⟩;exact ⟨xa⁻¹,map_inv _ _⟩
   ·rintro ⟨x,rfl⟩
    induction x using FreeGroup.induction_on with
    | C1=>simp
    | of k=>simp;exact Subgroup.subset_closure (Set.mem_range_self k)
    | inv_of k=>simp;exact Subgroup.subset_closure (Set.mem_range_self k)
    | mul a b iha ihb=>rw [map_mul];exact mul_mem iha ihb
  rw [hrange] at hmem
  rcases hmem with ⟨x,hx⟩
  obtain ⟨v0,steps,hv0_V,hst_V,hnn,heval,_,_⟩ :=
   hWord_to_HNN hdisj hτ x.toWord FreeGroup.isReduced_toWord
  rw [FreeGroup.mk_toWord,hx] at heval
  set g:=genB_GL ^ (j - (τ : ℤ))
  have hginv : genB_GL ^ ((τ : ℤ) - j)=g⁻¹ := by
   rw [← zpow_neg];congr 1;omega
  rw [hginv] at heval
  have hgJ : g ∈ subgroupJ:=zpow_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ (by simp))) _
  have hginvJ : g⁻¹ ∈ subgroupJ:=inv_mem hgJ
  have hg_hnn : HNNReduced g [(true,g⁻¹)] :=
   ⟨hgJ,by simp [hginvJ],fun _ hi=>by simp at hi⟩
  obtain ⟨wg,_,_,hwg_red,hwg_eval,hwg_cnt,_,_,_⟩ :=
   britton_normal_form g [(true,g⁻¹)] hg_hnn (List.cons_ne_nil (true,g⁻¹) [])
  have hwg_eq : evalArtin wg=g * genE_GL * g⁻¹ := by
   simpa [evalHNN,evalLit,genE_GL] using hwg_eval
  cases hst_cases : steps with
  | nil =>
   rw [hst_cases,evalHNN] at heval
   obtain ⟨w0,hw0_J,hw0_eval⟩:=exists_J_word (subgroupV_le_subgroupJ rules τ hv0_V)
   have hcnt0 : genCount genE (artinReduce w0)=0:=by
    simp only [genCount,List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro l hl
    have hmemJ : evalArtin (artinReduce w0) ∈ subgroupJ:=by
     rw [evalArtin_artinReduce,hw0_eval];exact subgroupV_le_subgroupJ rules τ hv0_V
    have hlJ:=(evalArtin_mem_closure_iff (artinReduced_artinReduce w0)).mp hmemJ l hl
    have : l.1 ≠ genE:=by rcases hlJ with h | h | h | h <;> rw [h] <;> decide
    simp [this]
   have hce:=genCount_eq_of_eval_eq (g:=genE) (artinReduced_artinReduce w0) hwg_red
    (by rw [evalArtin_artinReduce,hw0_eval,heval,hwg_eq])
   rw [hcnt0,hwg_cnt] at hce;simp at hce
  | cons st1 rest1 =>
   rw [hst_cases] at hnn heval hst_V
   obtain ⟨ws,_,_,hws_red,hws_eval,hws_cnt,_,_,_⟩ :=
    britton_normal_form v0 (st1 :: rest1) hnn (List.cons_ne_nil st1 rest1)
   have hce:=genCount_eq_of_eval_eq (g:=genE) hws_red hwg_red
    (by rw [hws_eval,heval,hwg_eq])
   rw [hws_cnt,hwg_cnt] at hce
   simp only [List.length_cons,List.length_nil,Nat.succ.injEq,List.length_eq_zero_iff] at hce
   subst hce
   rcases st1 with ⟨ε,v1⟩
   have hv1_V : v1 ∈ subgroupV rules τ := hst_V (ε,v1) (List.mem_cons_self ..)
   have hε : ε = true:=by
    obtain ⟨wv0,hwv0_J,hwv0_eval⟩:=exists_J_word (subgroupV_le_subgroupJ rules τ hv0_V)
    obtain ⟨wv1,hwv1_J,hwv1_eval⟩:=exists_J_word (subgroupV_le_subgroupJ rules τ hv1_V)
    obtain ⟨wgb,hwgb_J,hwgb_eval⟩:=exists_J_word hgJ
    have hsum_J : ∀ u : List ArtinLit,
      (∀ l ∈ u,l.1 ∈ ({genA,genB,genC,genD} : Set ArtinGen)) → genExpSum genE u=0:=by
     intro u hu;induction u with
     | nil=>rfl
     | cons l ls ihu =>
      have hlne : l.1 ≠ genE:=by
       rcases hu l (List.mem_cons_self ..) with h | h | h | h <;> rw [h] <;> decide
      simp [genExpSum,hlne,ihu (fun z hz=>hu z (List.mem_cons_of_mem l hz))]
    have hword_eq : evalArtin (wv0 ++ [(genE,ε)] ++ wv1) =
      evalArtin (wgb ++ [(genE,true)] ++ wordInv wgb):=by
     simp only [evalArtin_append,hwv0_eval,hwv1_eval,hwgb_eval,evalArtin_wordInv]
     simpa [evalArtin,evalLit,evalHNN,genE_GL,mul_assoc] using heval
    have hsum_eq:=genExpSum_eq_of_eval_eq (g:=genE) hword_eq
    simp only [genExpSum_append,hsum_J wv0 hwv0_J,hsum_J wv1 hwv1_J,hsum_J wgb hwgb_J,
     hsum_J (wordInv wgb) (fun l hl=>by
      simp only [wordInv,List.mem_reverse,List.mem_map] at hl
      rcases hl with ⟨l0,hl0,rfl⟩;exact hwgb_J l0 hl0)] at hsum_eq
    cases ε <;> simp [genExpSum] at hsum_eq
    rfl
   subst hε
   simp only [evalHNN,evalLit,↓reduceIte] at heval
   have hv0g_L : v0⁻¹ * g ∈ subgroupL:=by
    by_contra hnotL
    have h2_red : HNNReduced 1 [(false,v0⁻¹ * g),(true,g⁻¹ * v1⁻¹)]:=by
     refine ⟨one_mem _,?_,?_⟩
     ·intro st hst
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hst
      rcases hst with rfl | rfl
      ·exact mul_mem (inv_mem (subgroupV_le_subgroupJ rules τ hv0_V)) hgJ
      ·exact mul_mem hginvJ (inv_mem (subgroupV_le_subgroupJ rules τ hv1_V))
     ·intro idx hidx _
      have hi0 : idx=0:=by simp at hidx;omega
      subst hi0;exact hnotL
    obtain ⟨w2,_,_,hw2_red,hw2_eval,hw2_cnt,_,_,_⟩ :=
     britton_normal_form 1 [(false,v0⁻¹ * g),(true,g⁻¹ * v1⁻¹)] h2_red
      (List.cons_ne_nil (false,v0⁻¹ * g) [(true,g⁻¹ * v1⁻¹)])
    have hw2_ne : w2 ≠ []:=by intro h0;subst h0;simp [genCount] at hw2_cnt
    have hw2_one : evalArtin w2=1:=by
     rw [hw2_eval]
     have hE_eq : artinGenGL genE=genE_GL:=rfl
     simp only [evalHNN,evalLit,Bool.false_eq_true,↓reduceIte,one_mul,hE_eq]
     have h1 : g * genE_GL * g⁻¹ = v0 * genE_GL * v1:=heval.symm
     calc genE_GL⁻¹ * (v0⁻¹ * g * genE_GL * (g⁻¹ * v1⁻¹))
       = genE_GL⁻¹ * v0⁻¹ * (g * genE_GL * g⁻¹) * v1⁻¹ := by group
      _ = genE_GL⁻¹ * v0⁻¹ * (v0 * genE_GL * v1) * v1⁻¹ := by rw [h1]
      _ = 1:=by group
    exact evalArtin_ne_one_of_reduced hw2_red hw2_ne hw2_one
   obtain ⟨u,hu,rfl⟩:=(mem_subgroupV_iff rules τ v0).mp hv0_V
   rw [← doubleCoset_iff_progEquiv]
   refine ⟨u⁻¹,inv_mem hu,((genB_GL ^ (-(τ : ℤ)) * u * genB_GL ^ (τ : ℤ))⁻¹ * g)⁻¹,
    inv_mem hv0g_L,?_⟩
   have hgj : genB_GL ^ j=genB_GL ^ (τ : ℤ) * g:=by
    simp only [g,← zpow_add];congr 1;omega
   rw [hgj,zpow_neg];group
 ·intro heqv
  obtain ⟨u,hu,ℓ,hℓ,heq⟩:=(doubleCoset_iff_progEquiv rules j (τ : ℤ)).mpr heqv
  set v:=genB_GL ^ (-(τ : ℤ)) * u⁻¹ * genB_GL ^ (τ : ℤ)
  have hv_V : v ∈ subgroupV rules τ := (mem_subgroupV_iff rules τ v).mpr ⟨u⁻¹,inv_mem hu,rfl⟩
  have hg_eq : genB_GL ^ (j - (τ : ℤ))=v * ℓ⁻¹ := by
   have hbj : genB_GL ^ j=u⁻¹ * genB_GL ^ (τ : ℤ) * ℓ⁻¹ := by rw [← heq];group
   rw [show j - (τ : ℤ) = -(τ : ℤ) + j by omega,zpow_add,hbj]
   simp only [v];group
  have hginv_eq : genB_GL ^ ((τ : ℤ) - j) = ℓ * v⁻¹ := by
   have : genB_GL ^ ((τ : ℤ) - j)=(genB_GL ^ (j - (τ : ℤ)))⁻¹ := by
    rw [← zpow_neg];congr 1;omega
   rw [this,hg_eq,mul_inv_rev,inv_inv]
  rw [hg_eq,hginv_eq]
  have hcomm_inv : ℓ⁻¹ * genE_GL * ℓ = genE_GL:=by
   rw [mul_assoc,← hL_comm_E ℓ hℓ];group
  have hval : v * ℓ⁻¹ * genE_GL * (ℓ * v⁻¹)=v * genE_GL * v⁻¹ := by
   calc v * ℓ⁻¹ * genE_GL * (ℓ * v⁻¹)
     = v * (ℓ⁻¹ * genE_GL * ℓ) * v⁻¹ := by group
    _ = v * genE_GL * v⁻¹ := by rw [hcomm_inv]
  rw [hval]
  exact mul_mem (mul_mem (hV_le_H hv_V) he_mem) (inv_mem (hV_le_H hv_V))
def tupleGL (rules : List ProgRule) (τ : ℕ) (x : IntegralGL 12)
  (k : Fin (2 * rules.length + 4)) : IntegralGL 12 :=
 if h1 : k.1 < 2 * rules.length + 2 then
  hBasisGL rules τ ⟨k.1,h1⟩
 else if k.1=2 * rules.length + 2 then
  genT_GL
 else
  x * genU_GL * x⁻¹
lemma tupleGL_mem_ambient {rules : List ProgRule} {τ : ℕ} {x : IntegralGL 12}
  (hxG : x ∈ subgroupG) (k : Fin (2 * rules.length + 4)) :
  tupleGL rules τ x k ∈ Subgroup.closure (Set.range artinGenGL):=by
 have hG_le : subgroupG ≤ Subgroup.closure (Set.range artinGenGL) :=
  Subgroup.closure_mono (by rintro _ ⟨g,_,rfl⟩;exact ⟨g,rfl⟩)
 have ha : genA_GL ∈ Subgroup.closure (Set.range artinGenGL):=Subgroup.subset_closure ⟨genA,rfl⟩
 have hb : genB_GL ∈ Subgroup.closure (Set.range artinGenGL):=Subgroup.subset_closure ⟨genB,rfl⟩
 have hv : genV_GL ∈ Subgroup.closure (Set.range artinGenGL):=Subgroup.subset_closure ⟨genV,rfl⟩
 have ht : genT_GL ∈ Subgroup.closure (Set.range artinGenGL):=mul_mem (mul_mem hv ha) (inv_mem hv)
 have hu : genU_GL ∈ Subgroup.closure (Set.range artinGenGL):=mul_mem (mul_mem hv hb) (inv_mem hv)
 unfold tupleGL
 split_ifs with h1 h2
 ·exact hG_le (subgroupH_le_subgroupG rules τ (Subgroup.subset_closure ⟨⟨k.1,h1⟩,rfl⟩))
 ·exact ht
 ·exact mul_mem (mul_mem (hG_le hxG) hu) (inv_mem (hG_le hxG))
lemma lemma3_3_mem {rules : List ProgRule} {τ : ℕ} {x : IntegralGL 12}
  (hxG : x ∈ subgroupG) (hxH : x ∈ subgroupH rules τ) :
  let Δ := Subgroup.closure (Set.range (tupleGL rules τ x))
  genT_GL ∈ Δ ∧ genU_GL ∈ Δ ∧
  (∀ d ∈ Δ,∀ n : ℕ,0 < n → d ^ n=1 → d=1):=by
 intro Δ
 have hH_le : subgroupH rules τ ≤ Δ := by
  rw [subgroupH,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  refine Subgroup.subset_closure ⟨⟨i.1,by omega⟩,?_⟩
  unfold tupleGL;rw [dif_pos i.2]
 have ht_mem : genT_GL ∈ Δ := by
  refine Subgroup.subset_closure ⟨⟨2 * rules.length + 2,by omega⟩,?_⟩
  unfold tupleGL;rw [dif_neg (by dsimp;omega),if_pos rfl]
 have hxux_mem : x * genU_GL * x⁻¹ ∈ Δ := by
  refine Subgroup.subset_closure ⟨⟨2 * rules.length + 3,by omega⟩,?_⟩
  unfold tupleGL;rw [dif_neg (by dsimp;omega),if_neg (by dsimp;omega)]
 have hu_mem : genU_GL ∈ Δ := by
  have hx_mem : x ∈ Δ := hH_le hxH
  have heq : x⁻¹ * (x * genU_GL * x⁻¹) * x=genU_GL:=by group
  rw [← heq]
  exact mul_mem (mul_mem (inv_mem hx_mem) hxux_mem) hx_mem
 have hΔ_le : Δ ≤ Subgroup.closure (Set.range artinGenGL):=by
  rw [Subgroup.closure_le]
  rintro _ ⟨k,rfl⟩
  exact tupleGL_mem_ambient hxG k
 exact ⟨ht_mem,hu_mem,fun d hd n hn hpow=>artin_torsion_free (hΔ_le hd) hn hpow⟩
theorem lemma3_3_free {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℕ} (hτ : ∀ r ∈ rules,∀ k : ℤ,(τ : ℤ) ≠ r.alpha + (r.p : ℤ) * k)
  {x : IntegralGL 12} (hxG : x ∈ subgroupG) (hxH : x ∉ subgroupH rules τ) :
  Function.Injective (FreeGroup.lift (tupleGL rules τ x)):=by
 set m:=2 * rules.length + 4
 set s:=2 * rules.length + 2
 set tIdx : Fin m:=⟨s,by omega⟩
 set uIdx : Fin m:=⟨s + 1,by omega⟩
 have ht_val : tupleGL rules τ x tIdx=genT_GL:=by
  unfold tupleGL;rw [dif_neg (by simp [tIdx,s]),if_pos (by simp [tIdx,s])]
 have hu_val : tupleGL rules τ x uIdx=x * genU_GL * x⁻¹ := by
  unfold tupleGL;rw [dif_neg (by simp [uIdx,s]),if_neg (by simp [uIdx,s])]
 have hH_eval : ∀ (u : List (Fin m × Bool)),
   FreeGroup.IsReduced u → (∀ l ∈ u,l.1.1 < s) →
   FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk u) ∈ subgroupH rules τ ∧
   (u ≠ [] → FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk u) ≠ 1):=by
  intro u hu_red hu_lt
  let u' : List (Fin s × Bool):=u.pmap (fun l hl=>(⟨l.1.1,hl⟩,l.2)) (fun _ hl=>hu_lt _ hl)
  have hu'_red : FreeGroup.IsReduced u':=by
   change List.IsChain (fun a b=>a.1=b.1 → a.2=b.2) u'
   change List.IsChain (fun a b=>a.1=b.1 → a.2=b.2) u at hu_red
   have hch : ∀ (l : List (Fin m × Bool)) (hl : ∀ z ∈ l,z.1.1 < s),
     List.IsChain (fun a b=>a.1=b.1 → a.2=b.2) l →
     List.IsChain (fun a b=>a.1=b.1 → a.2=b.2)
      (l.pmap (fun z hz=>((⟨z.1.1,hz⟩ : Fin s),z.2)) (fun _ hz=>hl _ hz)):=by
    intro l;induction l with
    | nil=>intro _ _;simp
    | cons a as iha =>
     intro hl hch'
     cases as with
     | nil=>simp
     | cons b bs =>
      simp only [List.pmap,List.isChain_cons_cons] at hch' ⊢
      refine ⟨fun h1=>hch'.1 (Fin.ext (congrArg (Fin.val : Fin s → ℕ) h1)),?_⟩
      have hrec:=iha (fun z hz=>hl z (List.mem_cons_of_mem a hz)) hch'.2
      simp only [List.pmap] at hrec
      convert hrec using 2
   exact hch u hu_lt hu_red
  have heq_eval : FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk u) =
    FreeGroup.lift (hBasisGL rules τ) (FreeGroup.mk u'):=by
   have haux : ∀ (l : List (Fin m × Bool)) (hl : ∀ z ∈ l,z.1.1 < s),
     FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk l) =
     FreeGroup.lift (hBasisGL rules τ) (FreeGroup.mk (l.pmap (fun z hz=>((⟨z.1.1,hz⟩ : Fin s),z.2))
      (fun _ hz=>hl _ hz))):=by
    intro l;induction l with
    | nil=>intro _;rfl
    | cons a as iha =>
     intro hl
     have ha_lt : a.1.1 < s:=hl a (List.mem_cons_self ..)
     have hcons : FreeGroup.mk (a :: as)=FreeGroup.mk [a] * FreeGroup.mk as:=by
      rw [FreeGroup.mul_mk];rfl
     have hcons' : ∀ (hd : Fin s × Bool) (tl : List (Fin s × Bool)),
       FreeGroup.mk (hd :: tl)=FreeGroup.mk [hd] * FreeGroup.mk tl:=fun _ _=>by
      rw [FreeGroup.mul_mk];rfl
     simp only [List.pmap]
     rw [hcons,hcons',map_mul,map_mul,iha (fun z hz=>hl z (List.mem_cons_of_mem a hz))]
     congr 1
     rcases a with ⟨ag,ab⟩
     have ha_lt' : ag.1 < 2 * rules.length + 2:=ha_lt
     cases ab
     ·have h1 : FreeGroup.mk [(ag,false)]=(FreeGroup.of ag)⁻¹ := by
       rw [FreeGroup.of,FreeGroup.inv_mk];rfl
      have h2 : FreeGroup.mk [((⟨ag.1,ha_lt⟩ : Fin s),false)] =
        (FreeGroup.of (⟨ag.1,ha_lt⟩ : Fin s))⁻¹ := by
       rw [FreeGroup.of,FreeGroup.inv_mk];rfl
      rw [h1,h2,map_inv,map_inv]
      simp [tupleGL,ha_lt']
     ·change FreeGroup.lift (tupleGL rules τ x) (FreeGroup.of ag) =
       FreeGroup.lift (hBasisGL rules τ) (FreeGroup.of ⟨ag.1,ha_lt⟩)
      simp [tupleGL,ha_lt']
   exact haux u hu_lt
  refine ⟨?_,?_⟩
  ·rw [heq_eval]
   have hle : (FreeGroup.lift (hBasisGL rules τ)).range ≤ subgroupH rules τ := by
    rintro _ ⟨y,rfl⟩
    induction y using FreeGroup.induction_on with
    | C1=>simp
    | of k=>simp;exact Subgroup.subset_closure (Set.mem_range_self k)
    | inv_of k=>simp;exact Subgroup.subset_closure (Set.mem_range_self k)
    | mul a b iha ihb=>rw [map_mul];exact mul_mem iha ihb
   exact hle ⟨FreeGroup.mk u',rfl⟩
  ·intro hne_u h1
   rw [heq_eval] at h1
   have hu'_1 : FreeGroup.mk u'=1:=hBasis_free hdisj hτ (h1.trans (map_one _).symm)
   have hu'_nil : u'=[]:=by
    have:=congrArg FreeGroup.toWord hu'_1
    rw [FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp hu'_red,FreeGroup.toWord_one] at this
    exact this
   have hlen:=congrArg List.length hu'_nil
   simp only [u',List.length_pmap,List.length_nil] at hlen
   exact hne_u (List.eq_nil_of_length_eq_zero hlen)
 have hdecomp : ∀ (w : List (Fin m × Bool)),FreeGroup.IsReduced w →
   ∃ (h0 : IntegralGL 12) (blocks : List (Bool × ℤ × IntegralGL 12)),
    h0 ∈ subgroupH rules τ ∧
    (∀ blk ∈ blocks,blk.2.1 ≠ 0 ∧ blk.2.2 ∈ subgroupH rules τ) ∧
    (∀ i (hi : i + 1 < blocks.length),blocks[i].1=blocks[i + 1].1 → blocks[i].2.2 ≠ 1) ∧
    FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk w) =
     h0 * (blocks.map fun blk =>
      (if blk.1 then genT_GL ^ blk.2.1 else x * genU_GL ^ blk.2.1 * x⁻¹) * blk.2.2).prod ∧
    (blocks=[] → w=[] ∨ h0 ≠ 1) ∧
    (∀ b0 rest_b,blocks=b0 :: rest_b → h0=1 →
     ∃ g0 rest',w=g0 :: rest' ∧ g0.1=if b0.1 then tIdx else uIdx):=by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h len ih =>
   intro hred
   have hred_split : ∀ (a b : List (Fin m × Bool)),
     FreeGroup.IsReduced (a ++ b) → FreeGroup.IsReduced a ∧ FreeGroup.IsReduced b:=by
    intro a b hab
    change List.IsChain _ (a ++ b) at hab
    change List.IsChain _ a ∧ List.IsChain _ b
    constructor
    ·induction a with
     | nil=>simp
     | cons y ys iha =>
      cases ys with
      | nil=>simp
      | cons z zs =>
       simp only [List.cons_append,List.isChain_cons_cons] at hab ⊢
       exact ⟨hab.1,iha hab.2⟩
    ·induction a with
     | nil=>exact hab
     | cons y ys iha =>
      rw [List.cons_append] at hab;exact iha (List.isChain_cons.mp hab).2
   have hdw : ∀ (l : List (Fin m × Bool)) (p : Fin m × Bool → Bool) a as,
     l.dropWhile p=a :: as → p a=false:=by
    intro l p a as;induction l with
    | nil=>intro h;simp at h
    | cons b bs ihl =>
     intro h;simp only [List.dropWhile_cons] at h
     cases hpb : p b with
     | true=>rw [hpb] at h;exact ihl h
     | false=>rw [hpb] at h;injection h with hba;rw [← hba,hpb]
   let pref:=w.takeWhile (fun l=>decide (l.1.1 < s))
   let suff:=w.dropWhile (fun l=>decide (l.1.1 < s))
   have hsp : pref ++ suff=w:=List.takeWhile_append_dropWhile
   have hpref_lt : ∀ l ∈ pref,l.1.1 < s:=fun l hl=>by
    have:=mem_takeWhile_imp hl;simpa using this
   obtain ⟨hpref_red,hsuff_red⟩:=hred_split pref suff (hsp ▸ hred)
   obtain ⟨hh0_mem,hh0_ne⟩:=hH_eval pref hpref_red hpref_lt
   set h0:=FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk pref)
   cases hs : suff with
   | nil =>
    rw [hs,List.append_nil] at hsp
    have hw_eq : w=pref:=hsp.symm
    rw [hw_eq]
    refine ⟨h0,[],hh0_mem,(fun _ h=>by cases h),(fun _ hi=>by simp at hi),
     by simp [h0],?_,(fun _ _ h=>by cases h)⟩
    intro _
    by_cases hp0 : pref=[]
    ·exact Or.inl hp0
    ·exact Or.inr (hh0_ne hp0)
   | cons g0 rest0 =>
    have hg0_ge : ¬ g0.1.1 < s:=by
     have hfalse:=hdw w _ g0 rest0 hs
     simpa using hfalse
    have hg0_tu : g0.1=tIdx ∨ g0.1=uIdx:=by
     have hlt:=g0.1.2
     by_cases h1 : g0.1.1=s
     ·left;exact Fin.ext h1
     ·right;exact Fin.ext (by dsimp [m,s,uIdx] at hlt ⊢;omega)
    let run:=(g0 :: rest0).takeWhile (fun l=>decide (l.1=g0.1))
    let tail:=(g0 :: rest0).dropWhile (fun l=>decide (l.1=g0.1))
    have hrsp : run ++ tail=g0 :: rest0:=List.takeWhile_append_dropWhile
    have hrun_ne : run ≠ []:=by simp [run]
    have hrun_all : ∀ l ∈ run,l.1=g0.1:=fun l hl=>by
     have:=mem_takeWhile_imp hl;simpa using this
    obtain ⟨hrun_red,htail_red⟩:=hred_split run tail (by rw [hrsp,← hs];exact hsuff_red)
    have hrun_eq_rep : run=List.replicate run.length g0:=by
     have hsame : ∀ (u : List (Fin m × Bool)) (a : Fin m × Bool),
       FreeGroup.IsReduced (a :: u) → (∀ z ∈ a :: u,z.1=a.1) → ∀ z ∈ a :: u,z=a:=by
      intro u;induction u with
      | nil=>intro a _ _ z hz;simpa using hz
      | cons b bs ihu =>
       intro a hr ha z hz
       have hba : b.1=a.1:=ha b (List.mem_cons_of_mem a (List.mem_cons_self ..))
       have hbe : b=a:=by
        have h2:=(List.isChain_cons_cons.mp hr).1 hba.symm
        exact Prod.ext hba h2.symm
       rw [hbe] at hr ha
       rcases List.mem_cons.mp hz with rfl | hz'
       ·rfl
       ·rw [hbe] at hz'
        exact ihu a (List.isChain_cons_cons.mp hr).2
         (fun c hc=>ha c (List.mem_cons_of_mem a hc)) z hz'
     cases hrc : run with
     | nil=>exact (hrun_ne hrc).elim
     | cons r0 rs =>
      have hr0_eq : r0=g0:=by
       have:=congrArg List.head? (hrc ▸ hrsp)
       simp at this;exact this
      subst hr0_eq
      apply List.ext_getElem (by simp)
      intro i hi _
      rw [List.getElem_replicate]
      exact hsame rs r0 (hrc ▸ hrun_red) (fun z hz=>hrun_all z (hrc ▸ hz)) _ (List.getElem_mem hi)
    set exp : ℤ := if g0.2 then (run.length : ℤ) else -(run.length : ℤ)
    have hexp_ne : exp ≠ 0:=by
     have hpos : 0 < run.length:=List.length_pos_of_ne_nil hrun_ne
     cases g0.2 <;> simp [exp] <;> omega
    have hrun_eval : FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk run) =
      if decide (g0.1=tIdx) then genT_GL ^ exp else x * genU_GL ^ exp * x⁻¹ := by
     have hrep_eval : ∀ (a : Fin m × Bool) (n : ℕ),
       FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk (List.replicate n a)) =
        (tupleGL rules τ x a.1) ^ (if a.2 then (n : ℤ) else -(n : ℤ)):=by
      intro a n
      have hnat : ∀ k : ℕ,FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk (List.replicate k a)) =
        (FreeGroup.lift (tupleGL rules τ x) (FreeGroup.mk [a])) ^ k:=by
       intro k;induction k with
       | zero=>rfl
       | succ k ihk =>
        rw [List.replicate_succ,show a :: List.replicate k a=[a] ++ List.replicate k a from rfl,
         ← FreeGroup.mul_mk,map_mul,ihk,pow_succ']
      rw [hnat]
      rcases a with ⟨ag,ab⟩
      cases ab
      ·have h1 : FreeGroup.mk [(ag,false)]=(FreeGroup.of ag)⁻¹ := by
        rw [FreeGroup.of,FreeGroup.inv_mk];rfl
       rw [h1,map_inv];simp [zpow_neg]
      ·change (FreeGroup.lift (tupleGL rules τ x) (FreeGroup.of ag)) ^ n=_
       simp
     rw [hrun_eq_rep,hrep_eval]
     have hconj_zpow : ∀ (k : ℤ),(x * genU_GL * x⁻¹) ^ k=x * genU_GL ^ k * x⁻¹ := by
      intro k
      have hnat : ∀ n : ℕ,(x * genU_GL * x⁻¹) ^ n=x * genU_GL ^ n * x⁻¹ := by
       intro n;induction n with
       | zero=>simp
       | succ n ihn=>rw [pow_succ,ihn,pow_succ];group
      cases k with
      | ofNat n=>exact hnat n
      | negSucc n=>simp only [zpow_negSucc];rw [hnat (n + 1)];group
     rcases hg0_tu with hgt | hgu
     ·simp [hgt,ht_val,exp]
     ·have hne_tu : uIdx ≠ tIdx:=by intro h;have:=congrArg Fin.val h;simp [uIdx,tIdx] at this
      simp [hgu,hne_tu,hu_val,exp,hconj_zpow]
    have htail_lt : tail.length < len:=by
     have h1:=congrArg List.length hsp
     have h2:=congrArg List.length hrsp
     rw [List.length_append,hs] at h1
     rw [List.length_append] at h2
     have hpos : 0 < run.length:=List.length_pos_of_ne_nil hrun_ne
     omega
    obtain ⟨h1,blocks1,hh1_mem,hblk1_all,hblk1_adj,heval1,_,hstart1⟩ :=
     ih tail.length htail_lt tail rfl htail_red
    set isT : Bool:=decide (g0.1=tIdx)
    refine ⟨h0,(isT,exp,h1) :: blocks1,hh0_mem,?_,?_,?_,(fun h=>by cases h),?_⟩
    ·intro blk hblk
     rcases List.mem_cons.mp hblk with rfl | hblk'
     ·exact ⟨hexp_ne,hh1_mem⟩
     ·exact hblk1_all blk hblk'
    ·intro i hi hsame
     cases i with
     | zero =>
      revert hi hsame hstart1
      cases blocks1 with
      | nil=>intro _ hi _;simp at hi
      | cons b2 rest_b =>
       intro hst1 _ hsame
       simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hsame ⊢
       intro hh1_one
       obtain ⟨gtail,rest',htail_eq,hgtail_g⟩:=hst1 b2 rest_b rfl hh1_one
       have hne_g0 : gtail.1 ≠ g0.1:=by
        have hfalse:=hdw (g0 :: rest0) _ gtail rest' htail_eq
        simpa using hfalse
       apply hne_g0
       rw [hgtail_g,← hsame]
       rcases hg0_tu with hgt | hgu
       ·simp [isT,hgt]
       ·have hne_tu : uIdx ≠ tIdx:=by intro h;have:=congrArg Fin.val h;simp [uIdx,tIdx] at this
        simp [isT,hgu,hne_tu]
     | succ i' =>
      exact hblk1_adj i' (Nat.lt_of_succ_lt_succ hi) hsame
    ·rw [← hsp,hs,← hrsp]
     have hmk : FreeGroup.mk (pref ++ (run ++ tail)) =
       FreeGroup.mk pref * FreeGroup.mk run * FreeGroup.mk tail:=by
      rw [FreeGroup.mul_mk,FreeGroup.mul_mk,List.append_assoc]
     rw [hmk,map_mul,map_mul,hrun_eval,heval1]
     simp only [List.map_cons,List.prod_cons,isT]
     by_cases hgt : g0.1=tIdx <;> simp [hgt,h0] <;> group
    ·intro b0 rest_b hbeq hh0_one
     injection hbeq with hb0 _
     have hp0 : pref=[]:=by by_contra hpne;exact hh0_ne hpne hh0_one
     rw [hp0,List.nil_append,hs] at hsp
     refine ⟨g0,rest0,hsp.symm,?_⟩
     have hb0_isT : isT=b0.1:=congrArg Prod.fst hb0
     rw [← hb0_isT]
     rcases hg0_tu with hgt | hgu
     ·simp [isT,hgt]
     ·have hne_tu : uIdx ≠ tIdx:=by intro h;have:=congrArg Fin.val h;simp [uIdx,tIdx] at this
      simp [isT,hgu,hne_tu]
 rw [injective_iff_map_eq_one]
 intro y hy
 obtain ⟨h0,blocks,hh0_H,hblk_all,hblk_adj,heval,hnil,_⟩ :=
  hdecomp y.toWord FreeGroup.isReduced_toWord
 rw [FreeGroup.mk_toWord,hy] at heval
 cases blocks with
 | nil =>
  simp only [List.map_nil,List.prod_nil,mul_one] at heval
  rcases hnil rfl with h0w | hne
  ·rw [← FreeGroup.mk_toWord (x:=y),h0w];rfl
  ·exact (hne heval.symm).elim
 | cons b1 rest_b =>
  let cOf (isT : Bool) : IntegralGL 12:=if isT then 1 else x
  let bOf (isT : Bool) (e : ℤ) : IntegralGL 12:=if isT then genT_GL ^ e else genU_GL ^ e
  have hbuild : ∀ (cur : Bool × ℤ × IntegralGL 12) (tl : List (Bool × ℤ × IntegralGL 12)),
    (∀ blk ∈ cur :: tl,blk.2.1 ≠ 0 ∧ blk.2.2 ∈ subgroupH rules τ) →
    (∀ i (hi : i + 1 < (cur :: tl).length),
     (cur :: tl)[i].1=(cur :: tl)[i + 1].1 → (cur :: tl)[i].2.2 ≠ 1) →
    ∃ steps : List (IntegralGL 12 × IntegralGL 12),
     steps ≠ [] ∧
     (∀ st ∈ steps,st.1 ∈ subgroupB ∧ st.1 ≠ 1) ∧
     (∀ st ∈ steps,st.2 ∈ subgroupG) ∧
     (∀ i (hi : i + 1 < steps.length),steps[i].2 ≠ 1) ∧
     (cOf cur.1) * evalGB 1 steps =
      ((cur :: tl).map fun blk =>
       (if blk.1 then genT_GL ^ blk.2.1 else x * genU_GL ^ blk.2.1 * x⁻¹) * blk.2.2).prod:=by
   intro cur tl
   induction tl generalizing cur with
   | nil =>
    intro hall _
    obtain ⟨he_ne,hh_H⟩:=hall cur (List.mem_cons_self ..)
    refine ⟨[(bOf cur.1 cur.2.1,(cOf cur.1)⁻¹ * cur.2.2)],
     List.cons_ne_nil (bOf cur.1 cur.2.1,(cOf cur.1)⁻¹ * cur.2.2) [],?_,?_,?_,?_⟩
    ·intro st hst;simp only [List.mem_singleton] at hst;subst hst
     cases h1 : cur.1
     ·refine ⟨mem_subgroupB_iff.mpr ⟨0,cur.2.1,by simp [bOf]⟩,fun h0 => ?_⟩
      have:=genT_genU_indep (p:=0) (q:=cur.2.1) (by simpa [bOf,h1] using h0)
      exact he_ne this.2
     ·refine ⟨mem_subgroupB_iff.mpr ⟨cur.2.1,0,by simp [bOf]⟩,fun h0 => ?_⟩
      have:=genT_genU_indep (p:=cur.2.1) (q:=0) (by simpa [bOf,h1] using h0)
      exact he_ne this.1
    ·intro st hst;simp only [List.mem_singleton] at hst;subst hst
     have hcG : cOf cur.1 ∈ subgroupG:=by
      cases cur.1 <;> simp [cOf,hxG,one_mem]
     exact mul_mem (inv_mem hcG) (subgroupH_le_subgroupG rules τ hh_H)
    ·intro i hi;simp at hi
    ·cases h1 : cur.1
     ·simp [h1,cOf,bOf,evalGB];group
     ·simp [h1,cOf,bOf,evalGB]
   | cons nxt rest' iht =>
    intro hall hadj
    obtain ⟨he_ne,hh_H⟩:=hall cur (List.mem_cons_self ..)
    obtain ⟨steps',hst'_ne,hst'_B,hst'_G,hst'_mid,hst'_eval⟩ :=
     iht nxt (fun z hz=>hall z (List.mem_cons_of_mem cur hz))
      (fun i hi=>hadj (i + 1) (Nat.succ_lt_succ hi))
    set midG:=(cOf cur.1)⁻¹ * cur.2.2 * cOf nxt.1
    have hmid_ne : midG ≠ 1:=by
     intro h1
     by_cases hsame : cur.1=nxt.1
     ·have hh_ne : cur.2.2 ≠ 1:=hadj 0 (by simp) hsame
      simp only [midG] at h1
      rw [hsame] at h1
      have : cur.2.2=1:=by
       have:=congrArg (fun z=>cOf nxt.1 * z * (cOf nxt.1)⁻¹) h1
       simpa [mul_assoc] using this
      exact hh_ne this
     ·cases h1c : cur.1 <;> cases h2c : nxt.1
      ·exact hsame (h1c.trans h2c.symm)
      ·simp only [midG,cOf,h1c,h2c,Bool.false_eq_true,↓reduceIte,mul_one] at h1
       have : x=cur.2.2:=by
        have:=congrArg (fun z=>x * z) h1
        exact (by simpa [mul_assoc] using this : cur.2.2=x).symm
       exact hxH (this ▸ hh_H)
      ·simp only [midG,cOf,h1c,h2c,Bool.false_eq_true,↓reduceIte,inv_one,one_mul] at h1
       have : x=cur.2.2⁻¹ := by
        have:=congrArg (fun z=>cur.2.2⁻¹ * z) h1;simpa [mul_assoc] using this
       exact hxH (this ▸ inv_mem hh_H)
      ·exact hsame (h1c.trans h2c.symm)
    have hmid_G : midG ∈ subgroupG:=by
     have hc1 : cOf cur.1 ∈ subgroupG:=by cases cur.1 <;> simp [cOf,hxG,one_mem]
     have hc2 : cOf nxt.1 ∈ subgroupG:=by cases nxt.1 <;> simp [cOf,hxG,one_mem]
     exact mul_mem (mul_mem (inv_mem hc1) (subgroupH_le_subgroupG rules τ hh_H)) hc2
    have heval_shift : ∀ (g : IntegralGL 12) (l : List (IntegralGL 12 × IntegralGL 12)),
      evalGB g l=g * evalGB 1 l:=by
     intro g l;cases l with
     | nil=>simp [evalGB]
     | cons st lr=>simp [evalGB,mul_assoc]
    refine ⟨(bOf cur.1 cur.2.1,midG) :: steps',List.cons_ne_nil (bOf cur.1 cur.2.1,midG) steps',
     ?_,?_,?_,?_⟩
    ·intro st hst
     rcases List.mem_cons.mp hst with rfl | hst'
     ·cases h1 : cur.1
      ·refine ⟨mem_subgroupB_iff.mpr ⟨0,cur.2.1,by simp [bOf]⟩,fun h0 => ?_⟩
       exact he_ne (genT_genU_indep (p:=0) (q:=cur.2.1) (by simpa [bOf,h1] using h0)).2
      ·refine ⟨mem_subgroupB_iff.mpr ⟨cur.2.1,0,by simp [bOf]⟩,fun h0 => ?_⟩
       exact he_ne (genT_genU_indep (p:=cur.2.1) (q:=0) (by simpa [bOf,h1] using h0)).1
     ·exact hst'_B st hst'
    ·intro st hst
     rcases List.mem_cons.mp hst with rfl | hst'
     ·exact hmid_G
     ·exact hst'_G st hst'
    ·intro i hi
     cases i with
     | zero=>exact hmid_ne
     | succ i'=>exact hst'_mid i' (Nat.lt_of_succ_lt_succ hi)
    ·simp only [evalGB,one_mul,List.map_cons,List.prod_cons]
     rw [heval_shift midG steps',
      show midG * evalGB 1 steps'=((cOf cur.1)⁻¹ * cur.2.2) * (cOf nxt.1 * evalGB 1 steps') by
       simp only [midG,mul_assoc],
      hst'_eval]
     cases cur.1 <;> simp [cOf,bOf] <;> group
  obtain ⟨steps,hst_ne,hst_B,hst_G,hst_mid,hst_eval⟩:=hbuild b1 rest_b hblk_all hblk_adj
  have hshift : evalGB (h0 * cOf b1.1) steps=h0 * (cOf b1.1 * evalGB 1 steps):=by
   cases steps with
   | nil=>exact (hst_ne rfl).elim
   | cons st lr=>simp [evalGB,mul_assoc]
  have hg0_G : h0 * cOf b1.1 ∈ subgroupG:=by
   have hc : cOf b1.1 ∈ subgroupG:=by cases b1.1 <;> simp [cOf,hxG,one_mem]
   exact mul_mem (subgroupH_le_subgroupG rules τ hh0_H) hc
  have hne1:=evalGB_ne_one (h0 * cOf b1.1) steps hg0_G hst_ne hst_B hst_G hst_mid
  rw [hshift,hst_eval] at hne1
  exact (hne1 heval.symm).elim
theorem lemma3_6_subdirect {Δ : Type*} [Group Δ] {k : ℕ} (hk : 0 < k)
  (htf : ∀ d : Δ,∀ n : ℕ,0 < n → d ^ n=1 → d=1)
  (s₁ s₂ : Δ) (hcomm : s₁ * s₂ = s₂ * s₁)
  (hindep : ∀ a b : ℤ,s₁ ^ a * s₂ ^ b=1 → a=0 ∧ b=0)
  (S : Subgroup (Fin k → Δ))
  (hsurj : ∀ (i : Fin k) (d : Δ),∃ s ∈ S,s i=d) :
  ∃ a₁ a₂ : S,a₁ * a₂ = a₂ * a₁ ∧ ∀ u v : ℤ,a₁ ^ u * a₂ ^ v=1 → u=0 ∧ v=0:=by
 have htf_zpow : ∀ (d : Δ) (z : ℤ),d ≠ 1 → d ^ z=1 → z=0:=by
  intro d z hd hz
  cases z with
  | ofNat n =>
   cases n with
   | zero=>rfl
   | succ n' =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at hz
    exact (hd (htf d (n' + 1) (Nat.succ_pos _) hz)).elim
  | negSucc n =>
   have hpos : d ^ (n + 1)=1:=by
    have:=congrArg Inv.inv hz;simpa [zpow_negSucc] using this
   exact (hd (htf d (n + 1) (Nat.succ_pos _) hpos)).elim
 let InjOn (I : Finset (Fin k)) : Prop:=∀ s ∈ S,(∀ i ∈ I,s i=1) → s=1
 have hex_I : ∃ n : ℕ,∃ I : Finset (Fin k),I.card=n ∧ InjOn I :=
  ⟨k,Finset.univ,by simp,fun s _ h=>funext fun i=>h i (Finset.mem_univ i)⟩
 obtain ⟨I,hI_card,hI_inj⟩:=Nat.find_spec hex_I
 have hI_nonempty : I.Nonempty:=by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨s,hsS,hsi⟩:=hsurj ⟨0,hk⟩ s₁
  have hs1 : s=1:=hI_inj s hsS (fun i hi=>by rw [hemp] at hi;cases hi)
  have : s₁ = 1:=by rw [← hsi,hs1];rfl
  have hbad:=hindep 1 0 (by simp [this])
  omega
 by_cases hcard1 : I.card=1
 ·obtain ⟨i₀,rfl⟩:=Finset.card_eq_one.mp hcard1
  obtain ⟨a₁,ha₁S,ha₁_val⟩:=hsurj i₀ s₁
  obtain ⟨a₂,ha₂S,ha₂_val⟩:=hsurj i₀ s₂
  refine ⟨⟨a₁,ha₁S⟩,⟨a₂,ha₂S⟩,?_,?_⟩
  ·apply Subtype.ext
   have hcomm_mem : a₁ * a₂ * a₁⁻¹ * a₂⁻¹ ∈ S :=
    mul_mem (mul_mem (mul_mem ha₁S ha₂S) (inv_mem ha₁S)) (inv_mem ha₂S)
   have hcomm1 : a₁ * a₂ * a₁⁻¹ * a₂⁻¹ = 1:=by
    apply hI_inj _ hcomm_mem
    intro i hi
    simp only [Finset.mem_singleton] at hi
    rw [hi]
    change a₁ i₀ * a₂ i₀ * (a₁ i₀)⁻¹ * (a₂ i₀)⁻¹ = 1
    rw [ha₁_val,ha₂_val,hcomm];group
   calc a₁ * a₂ = (a₁ * a₂ * a₁⁻¹ * a₂⁻¹) * (a₂ * a₁):=by group
    _ = a₂ * a₁ := by rw [hcomm1,one_mul]
  ·intro u v hrel
   have hval:=congrArg (fun (z : S)=>z.1 i₀) hrel
   change a₁ i₀ ^ u * a₂ i₀ ^ v=1 at hval
   rw [ha₁_val,ha₂_val] at hval
   exact hindep u v hval
 ·have hgt1 : 1 < I.card:=by
   have hpos : 0 < I.card:=Finset.card_pos.mpr hI_nonempty
   omega
  obtain ⟨i₁,hi₁,i₂,hi₂,hne12⟩:=Finset.one_lt_card.mp hgt1
  have hex_supp : ∀ i ∈ I,∃ a ∈ S,a i ≠ 1 ∧ ∀ j ∈ I,j ≠ i → a j=1:=by
   intro i hi
   have hlt : (I.erase i).card < Nat.find hex_I:=by
    rw [Finset.card_erase_of_mem hi,hI_card];omega
   have hninj : ¬ InjOn (I.erase i):=fun h =>
    Nat.find_min hex_I hlt ⟨I.erase i,rfl,h⟩
   simp only [InjOn,not_forall] at hninj
   rcases hninj with ⟨a,haS,ha_zero,ha_ne1⟩
   refine ⟨a,haS,fun hai=>ha_ne1 (hI_inj a haS fun j hj => ?_),
    fun j hj hji=>ha_zero j (Finset.mem_erase.mpr ⟨hji,hj⟩)⟩
   by_cases hji : j=i
   ·subst hji;exact hai
   ·exact ha_zero j (Finset.mem_erase.mpr ⟨hji,hj⟩)
  obtain ⟨a₁,ha₁S,ha₁_i₁,ha₁_zero⟩:=hex_supp i₁ hi₁
  obtain ⟨a₂,ha₂S,ha₂_i₂,ha₂_zero⟩:=hex_supp i₂ hi₂
  refine ⟨⟨a₁,ha₁S⟩,⟨a₂,ha₂S⟩,?_,?_⟩
  ·apply Subtype.ext
   have hcomm_mem : a₁ * a₂ * a₁⁻¹ * a₂⁻¹ ∈ S :=
    mul_mem (mul_mem (mul_mem ha₁S ha₂S) (inv_mem ha₁S)) (inv_mem ha₂S)
   have hcomm1 : a₁ * a₂ * a₁⁻¹ * a₂⁻¹ = 1:=by
    apply hI_inj _ hcomm_mem
    intro j hj
    change a₁ j * a₂ j * (a₁ j)⁻¹ * (a₂ j)⁻¹ = 1
    by_cases hji1 : j=i₁
    ·rw [hji1,ha₂_zero i₁ hi₁ hne12];simp
    ·rw [ha₁_zero j hj hji1];simp
   calc a₁ * a₂ = (a₁ * a₂ * a₁⁻¹ * a₂⁻¹) * (a₂ * a₁):=by group
    _ = a₂ * a₁ := by rw [hcomm1,one_mul]
  ·intro u v hrel
   have h1:=congrArg (fun (z : S)=>z.1 i₁) hrel
   have h2:=congrArg (fun (z : S)=>z.1 i₂) hrel
   change a₁ i₁ ^ u * a₂ i₁ ^ v=1 at h1
   change a₁ i₂ ^ u * a₂ i₂ ^ v=1 at h2
   rw [ha₂_zero i₁ hi₁ hne12,one_zpow,mul_one] at h1
   rw [ha₁_zero i₂ hi₂ hne12.symm,one_zpow,one_mul] at h2
   exact ⟨htf_zpow _ u ha₁_i₁ h1,htf_zpow _ v ha₂_i₂ h2⟩
def blockDiagMat {k : ℕ} (B : Fin k → IntegralGL 12) : Matrix (Fin (12 * k)) (Fin (12 * k)) ℤ :=
 Matrix.of fun r c =>
  if r.1 / 12=c.1 / 12 then
   (B ⟨r.1 / 12,by omega⟩).val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
    ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
  else 0
lemma blockDiagMat_mul {k : ℕ} (B₁ B₂ : Fin k → IntegralGL 12) :
  blockDiagMat B₁ * blockDiagMat B₂ = blockDiagMat (fun j=>B₁ j * B₂ j):=by
 ext r c
 simp only [Matrix.mul_apply,blockDiagMat,Matrix.of_apply]
 by_cases hrc : r.1 / 12=c.1 / 12
 ·simp only [hrc,↓reduceIte]
  set br : Fin k:=⟨r.1 / 12,by omega⟩
  have hsum : ∑ x : Fin (12 * k),
    (if r.1 / 12=x.1 / 12 then (B₁ br).val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
      ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩ else 0) *
    (if x.1 / 12=c.1 / 12 then (B₂ ⟨x.1 / 12,by omega⟩).val ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩
      ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩ else 0) =
   ∑ t : Fin 12,(B₁ br).val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ t *
    (B₂ br).val t ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩:=by
   let emb : Fin 12 → Fin (12 * k):=fun t=>⟨12 * br.1 + t.1,by have:=br.2;have:=t.2;omega⟩
   have hemb_inj : Function.Injective emb:=by
    intro t₁ t₂ heq;have:=congrArg Fin.val heq;simp only [emb] at this;exact Fin.ext (by omega)
   rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
   ·rw [Finset.sum_image (fun a _ b _ h=>hemb_inj h)]
    apply Finset.sum_congr rfl
    intro t _
    have hdiv : (emb t).1 / 12=br.1:=by simp [emb];omega
    have hmod : (emb t).1 % 12=t.1:=by simp [emb]
    have hbr_eq : (⟨(emb t).1 / 12,by omega⟩ : Fin k)=br:=Fin.ext hdiv
    have ht_eq : (⟨(emb t).1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12)=t:=Fin.ext hmod
    simp [hdiv,hrc,br,ht_eq]
   ·intro x _ hnot
    by_cases hx : r.1 / 12=x.1 / 12
    ·exfalso;apply hnot
     refine Finset.mem_image.mpr ⟨⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩,Finset.mem_univ _,?_⟩
     apply Fin.ext;simp only [emb,br];omega
    ·simp [hx]
  simp only [hrc,br] at hsum
  rw [hsum]
  simp only [Matrix.mul_apply,Units.val_mul]
 ·simp only [hrc,↓reduceIte]
  apply Finset.sum_eq_zero
  intro x _
  by_cases h1 : r.1 / 12=x.1 / 12
  ·have h2 : x.1 / 12 ≠ c.1 / 12:=by omega
   simp [h2]
  ·simp [h1]
lemma blockDiagMat_one (k : ℕ) : blockDiagMat (fun _ : Fin k=>(1 : IntegralGL 12))=1:=by
 ext r c
 simp only [blockDiagMat,Matrix.of_apply,Units.val_one,Matrix.one_apply]
 by_cases hrc : r=c
 ·subst hrc;simp
 ·by_cases hd : r.1 / 12=c.1 / 12
  ·have hm : (⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12) ≠ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩:=by
    intro h;apply hrc;apply Fin.ext
    have:=congrArg Fin.val h;dsimp at this;omega
   simp [hrc,hd,hm]
  ·simp [hrc,hd]
def blockDiag {k : ℕ} (B : Fin k → IntegralGL 12) : IntegralGL (12 * k) :=
 ⟨blockDiagMat B,blockDiagMat (fun j=>(B j)⁻¹),
  by rw [blockDiagMat_mul];simp [blockDiagMat_one],
  by rw [blockDiagMat_mul];simp [blockDiagMat_one]⟩
lemma blockDiag_mul {k : ℕ} (B₁ B₂ : Fin k → IntegralGL 12) :
  blockDiag B₁ * blockDiag B₂ = blockDiag (fun j=>B₁ j * B₂ j):=by
 apply Units.ext;exact blockDiagMat_mul B₁ B₂
lemma blockDiag_one (k : ℕ) : blockDiag (fun _ : Fin k=>(1 : IntegralGL 12))=1:=by
 apply Units.ext;exact blockDiagMat_one k
lemma blockDiag_inv {k : ℕ} (B : Fin k → IntegralGL 12) :
  (blockDiag B)⁻¹ = blockDiag (fun j=>(B j)⁻¹):=rfl
lemma blockDiag_inj {k : ℕ} {B₁ B₂ : Fin k → IntegralGL 12} (h : blockDiag B₁ = blockDiag B₂) :
  B₁ = B₂ := by
 funext j
 apply Units.ext;ext a b
 have hv:=congrArg (fun (M : IntegralGL (12 * k)) =>
  M.val ⟨12 * j.1 + a.1,by have:=j.2;have:=a.2;omega⟩
   ⟨12 * j.1 + b.1,by have:=j.2;have:=b.2;omega⟩) h
 have hd1 : (12 * j.1 + a.1) / 12=j.1:=by omega
 have hd2 : (12 * j.1 + b.1) / 12=j.1:=by omega
 have hm1 : (12 * j.1 + a.1) % 12=a.1:=by omega
 have hm2 : (12 * j.1 + b.1) % 12=b.1:=by omega
 have hj1 : (⟨(12 * j.1 + a.1) / 12,by omega⟩ : Fin k)=j:=Fin.ext hd1
 have ha1 : (⟨a.1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12)=a:=Fin.ext (Nat.mod_eq_of_lt a.2)
 have hb1 : (⟨b.1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12)=b:=Fin.ext (Nat.mod_eq_of_lt b.2)
 simpa [blockDiag,blockDiagMat,Matrix.of_apply,hd1,hd2,hj1,ha1,hb1] using hv
def blockPMat {k : ℕ} (_hk : 0 < k) (C : IntegralGL 12) : Matrix (Fin (12 * k)) (Fin (12 * k)) ℤ :=
 Matrix.of fun r c =>
  if r.1 / 12=(c.1 / 12 + 1) % k then
   if c.1 / 12 + 1=k then
    C.val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
   else
    if r.1 % 12=c.1 % 12 then 1 else 0
  else 0
def blockPInvMat {k : ℕ} (_hk : 0 < k) (C : IntegralGL 12) : Matrix (Fin (12 * k)) (Fin (12 * k)) ℤ :=
 Matrix.of fun r c =>
  if c.1 / 12=(r.1 / 12 + 1) % k then
   if r.1 / 12 + 1=k then
    (C⁻¹).val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
   else
    if r.1 % 12=c.1 % 12 then 1 else 0
  else 0
lemma blockPMat_mul_inv {k : ℕ} (hk : 0 < k) (C : IntegralGL 12) :
  blockPMat hk C * blockPInvMat hk C=1:=by
 ext r c
 simp only [Matrix.mul_apply,blockPMat,blockPInvMat,Matrix.of_apply,Matrix.one_apply]
 set br:=r.1 / 12
 set bc:=c.1 / 12
 set bx:=(br + k - 1) % k
 have hbx_lt : bx < k:=Nat.mod_lt _ hk
 have hbx_succ : (bx + 1) % k=br:=by
  have hbr_lt : br < k:=by dsimp [br];omega
  by_cases h0 : br=0
  ·simp [bx,h0,show k - 1 + 1=k by omega]
  ·simp only [bx]
   have hsub_lt : br - 1 < k:=by omega
   rw [show br + k - 1=(br - 1) + k by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt hsub_lt,show br - 1 + 1=br by omega,Nat.mod_eq_of_lt hbr_lt]
 have huniq : ∀ x : Fin (12 * k),br=(x.1 / 12 + 1) % k ↔ x.1 / 12=bx:=by
  intro x
  have hx_lt : x.1 / 12 < k:=by omega
  constructor
  ·intro h
   by_cases htop : x.1 / 12 + 1=k
   ·rw [htop,Nat.mod_self] at h
    have hbr0 : br=0:=h
    simp [bx,hbr0,Nat.mod_eq_of_lt (show k - 1 < k by omega)];omega
   ·rw [Nat.mod_eq_of_lt (by omega)] at h
    simp only [bx,h]
    rw [show x.1 / 12 + 1 + k - 1=x.1 / 12 + k by omega,Nat.add_mod_right,
     Nat.mod_eq_of_lt hx_lt]
  ·intro h;rw [h,hbx_succ]
 by_cases hrc : br=bc
 ·let emb : Fin 12 → Fin (12 * k):=fun t=>⟨12 * bx + t.1,by have:=t.2;omega⟩
  have hemb_inj : Function.Injective emb:=by
   intro t₁ t₂ h;have:=congrArg Fin.val h;simp only [emb] at this;exact Fin.ext (by omega)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  ·rw [Finset.sum_image (fun a _ b _ h=>hemb_inj h)]
   by_cases htop : bx + 1=k
   ·have hsum : ∑ t : Fin 12,
      C.val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ t *
      (C⁻¹).val t ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩ =
      (if r=c then 1 else 0):=by
     have hm : (C.val * (C⁻¹).val) ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
       ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩ =
       (1 : Matrix (Fin 12) (Fin 12) ℤ) ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
       ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩:=by
      rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
     simp only [Matrix.mul_apply,Matrix.one_apply] at hm
     rw [hm]
     by_cases heq : r=c
     ·subst heq;simp
     ·have hm_ne : (⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12) ≠
        ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩:=by
       intro h;apply heq;apply Fin.ext;have:=congrArg Fin.val h;dsimp at this;omega
      simp [heq,hm_ne]
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro t _
    have hd : (emb t).1 / 12=bx:=by simp [emb];omega
    have hm : (emb t).1 % 12=t.1:=by simp [emb]
    have ht_eq : (⟨(emb t).1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12)=t:=Fin.ext hm
    have hbr0 : br=0:=by rw [← hbx_succ,htop,Nat.mod_self]
    have hbc0 : bc=0:=hrc.symm.trans hbr0
    simp only [hd,htop,Nat.mod_self,hbr0,hbc0,ht_eq,↓reduceIte]
   ·rw [Finset.sum_eq_single ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩]
    ·set t0 : Fin 12:=⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
     have hd : (emb t0).1 / 12=bx:=by simp [emb];omega
     have hm : (emb t0).1 % 12=r.1 % 12:=by simp [emb,t0]
     simp only [hd,hm,hbx_succ,hrc,htop,↓reduceIte,br,bc]
     by_cases heq : r=c
     ·subst heq;simp
     ·have hm_ne : r.1 % 12 ≠ c.1 % 12:=by intro h;apply heq;apply Fin.ext;omega
      simp [heq,hm_ne]
    ·intro t _ hne
     have hd : (emb t).1 / 12=bx:=by simp [emb];omega
     have hm : (emb t).1 % 12=t.1:=by simp [emb]
     have hne_val : r.1 % 12 ≠ t.1:=fun h=>hne (Fin.ext h.symm)
     simp [hd,hm,hbx_succ,htop,hne_val,br]
    ·intro h;exact (h (Finset.mem_univ _)).elim
  ·intro x _ hnot
   have hne_bx : x.1 / 12 ≠ bx:=by
    intro h;apply hnot
    refine Finset.mem_image.mpr ⟨⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext;simp only [emb];omega
   have hne_br : br ≠ (x.1 / 12 + 1) % k:=fun h=>hne_bx ((huniq x).mp h)
   simp [hne_br,br]
 ·have hrc_ne : r ≠ c:=fun h=>hrc (congrArg (fun z : Fin (12 * k)=>z.1 / 12) h)
  simp only [hrc_ne,↓reduceIte]
  apply Finset.sum_eq_zero
  intro x _
  by_cases h1 : br=(x.1 / 12 + 1) % k
  ·have h2 : bc ≠ (x.1 / 12 + 1) % k:=by omega
   simp [h2,bc]
  ·have h1' : r.1 / 12 ≠ (x.1 / 12 + 1) % k:=h1
   rw [if_neg h1',zero_mul]
lemma blockPInvMat_mul {k : ℕ} (hk : 0 < k) (C : IntegralGL 12) :
  blockPInvMat hk C * blockPMat hk C=1:=by
 ext r c
 simp only [Matrix.mul_apply,blockPInvMat,blockPMat,Matrix.of_apply,Matrix.one_apply]
 set br:=r.1 / 12
 set bc:=c.1 / 12
 set bx:=(br + 1) % k
 have hbx_lt : bx < k:=Nat.mod_lt _ hk
 by_cases hrc : br=bc
 ·let emb : Fin 12 → Fin (12 * k):=fun t=>⟨12 * bx + t.1,by have:=t.2;omega⟩
  have hemb_inj : Function.Injective emb:=by
   intro t₁ t₂ h;have:=congrArg Fin.val h;simp only [emb] at this;exact Fin.ext (by omega)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  ·rw [Finset.sum_image (fun a _ b _ h=>hemb_inj h)]
   by_cases htop : br + 1=k
   ·have hsum : ∑ t : Fin 12,
      (C⁻¹).val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ t *
      C.val t ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩ =
      (if r=c then 1 else 0):=by
     have hm : ((C⁻¹).val * C.val) ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
       ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩ =
       (1 : Matrix (Fin 12) (Fin 12) ℤ) ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
       ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩:=by
      rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
     simp only [Matrix.mul_apply,Matrix.one_apply] at hm
     rw [hm]
     by_cases heq : r=c
     ·subst heq;simp
     ·have hm_ne : (⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12) ≠
        ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩:=by
       intro h;apply heq;apply Fin.ext;have:=congrArg Fin.val h;dsimp at this;omega
      simp [heq,hm_ne]
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro t _
    have hd : (emb t).1 / 12=bx:=by simp [emb];omega
    have hm : (emb t).1 % 12=t.1:=by simp [emb]
    have ht_eq : (⟨(emb t).1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12)=t:=Fin.ext hm
    have hbx0 : bx=0:=by simp [bx,htop]
    have hbc_top : bc + 1=k:=by omega
    simp only [hd,hbx0,htop,hbc_top,Nat.mod_self,ht_eq,↓reduceIte]
   ·rw [Finset.sum_eq_single ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩]
    ·set t0 : Fin 12:=⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
     have hd : (emb t0).1 / 12=bx:=by simp [emb];omega
     have hm : (emb t0).1 % 12=r.1 % 12:=by simp [emb,t0]
     have hbc_top : bc + 1 ≠ k:=by omega
     simp only [hd,hm,hrc,hbc_top,↓reduceIte,bx]
     by_cases heq : r=c
     ·subst heq;simp
     ·have hm_ne : r.1 % 12 ≠ c.1 % 12:=by intro h;apply heq;apply Fin.ext;omega
      simp [heq,hm_ne]
    ·intro t _ hne
     have hd : (emb t).1 / 12=bx:=by simp [emb];omega
     have hm : (emb t).1 % 12=t.1:=by simp [emb]
     have hne_val : r.1 % 12 ≠ t.1:=fun h=>hne (Fin.ext h.symm)
     simp [hd,hm,htop,hne_val,br,bx]
    ·intro h;exact (h (Finset.mem_univ _)).elim
  ·intro x _ hnot
   have hne_bx : x.1 / 12 ≠ bx:=by
    intro h;apply hnot
    refine Finset.mem_image.mpr ⟨⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext;simp only [emb];omega
   simp [hne_bx,br,bx]
 ·have hrc_ne : r ≠ c:=fun h=>hrc (congrArg (fun z : Fin (12 * k)=>z.1 / 12) h)
  simp only [hrc_ne,↓reduceIte]
  apply Finset.sum_eq_zero
  intro x _
  by_cases h1 : x.1 / 12=(br + 1) % k
  ·have h2 : x.1 / 12 ≠ (bc + 1) % k:=by
    intro heq
    have hbr_lt : br < k:=by dsimp [br];omega
    have hbc_lt : bc < k:=by dsimp [bc];omega
    by_cases ht1 : br + 1=k <;> by_cases ht2 : bc + 1=k
    ·exact hrc (by omega)
    ·rw [ht1,Nat.mod_self] at h1
     rw [Nat.mod_eq_of_lt (by omega)] at heq
     omega
    ·rw [ht2,Nat.mod_self] at heq
     rw [Nat.mod_eq_of_lt (by omega)] at h1
     omega
    ·rw [Nat.mod_eq_of_lt (by omega)] at h1
     rw [Nat.mod_eq_of_lt (by omega)] at heq
     omega
   simp [h2,bc]
  ·have h1' : x.1 / 12 ≠ (r.1 / 12 + 1) % k:=h1
   rw [if_neg h1',zero_mul]
def blockP {k : ℕ} (hk : 0 < k) (C : IntegralGL 12) : IntegralGL (12 * k) :=
 ⟨blockPMat hk C,blockPInvMat hk C,blockPMat_mul_inv hk C,blockPInvMat_mul hk C⟩
lemma blockP_inv_conj_blockDiag {k : ℕ} (hk : 0 < k) (C : IntegralGL 12) (M : Fin k → IntegralGL 12) :
  (blockP hk C)⁻¹ * blockDiag M * blockP hk C =
   blockDiag (fun i : Fin k =>
    if h : i.1 + 1=k then C⁻¹ * M ⟨0,hk⟩ * C
    else M ⟨i.1 + 1,by omega⟩):=by
 set M' : Fin k → IntegralGL 12:=fun i =>
  if h : i.1 + 1=k then C⁻¹ * M ⟨0,hk⟩ * C else M ⟨i.1 + 1,by omega⟩
 have heq : blockDiag M * blockP hk C=blockP hk C * blockDiag M':=by
  apply Units.ext;ext r c
  change (blockDiagMat M * blockPMat hk C) r c=(blockPMat hk C * blockDiagMat M') r c
  simp only [Matrix.mul_apply,blockDiagMat,blockPMat,Matrix.of_apply]
  set br:=r.1 / 12
  set bc:=c.1 / 12
  by_cases hsh : br=(bc + 1) % k
  ·
   let embL : Fin 12 → Fin (12 * k):=fun t=>⟨12 * br + t.1,by omega⟩
   let embR : Fin 12 → Fin (12 * k):=fun t=>⟨12 * bc + t.1,by omega⟩
   have hL_inj : Function.Injective embL:=fun a b h=>Fin.ext (by have:=congrArg Fin.val h;simp [embL] at this;omega)
   have hR_inj : Function.Injective embR:=fun a b h=>Fin.ext (by have:=congrArg Fin.val h;simp [embR] at this;omega)
   have hL : ∑ x : Fin (12 * k),
     (if br=x.1 / 12 then (M ⟨br,by omega⟩).val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
       ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩ else 0) *
     (if x.1 / 12=(bc + 1) % k then
       if bc + 1=k then C.val ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
       else if x.1 % 12=c.1 % 12 then 1 else 0 else 0) =
    if bc + 1=k then
     ((M ⟨br,by omega⟩).val * C.val) ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
    else (M ⟨br,by omega⟩).val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩:=by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embL))]
    ·rw [Finset.sum_image (fun a _ b _ h=>hL_inj h)]
     by_cases htop : bc + 1=k
     ·simp only [htop,↓reduceIte,Matrix.mul_apply]
      apply Finset.sum_congr rfl;intro t _
      have hd : (embL t).1 / 12=br:=by simp [embL];omega
      have hm : (embL t).1 % 12=t.1:=by simp [embL]
      have ht : (⟨(embL t).1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12)=t:=Fin.ext hm
      simp [hd,hsh,htop,ht]
     ·simp only [htop,↓reduceIte]
      rw [Finset.sum_eq_single ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩]
      ·have hd : (embL ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩).1 / 12=br:=by simp [embL];omega
       have hm : (embL ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩).1 % 12=c.1 % 12:=by simp [embL]
       simp [hd,hm,hsh]
      ·intro t _ hne
       have hd : (embL t).1 / 12=br:=by simp [embL];omega
       have hm : (embL t).1 % 12=t.1:=by simp [embL]
       have hne_v : t.1 ≠ c.1 % 12:=fun h=>hne (Fin.ext h)
       simp [hd,hm,hsh,hne_v]
      ·intro h;exact (h (Finset.mem_univ _)).elim
    ·intro x _ hnot
     have hne : br ≠ x.1 / 12:=by
      intro h;apply hnot
      refine Finset.mem_image.mpr ⟨⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext;simp only [embL];omega
     simp [hne]
   have hR : ∑ x : Fin (12 * k),
     (if br=(x.1 / 12 + 1) % k then
       if x.1 / 12 + 1=k then C.val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩
       else if r.1 % 12=x.1 % 12 then 1 else 0 else 0) *
     (if x.1 / 12=bc then (M' ⟨x.1 / 12,by omega⟩).val ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩
       ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩ else 0) =
    if bc + 1=k then
     (C.val * (M' ⟨bc,by omega⟩).val) ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
    else (M' ⟨bc,by omega⟩).val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩:=by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embR))]
    ·rw [Finset.sum_image (fun a _ b _ h=>hR_inj h)]
     by_cases htop : bc + 1=k
     ·simp only [htop,↓reduceIte,Matrix.mul_apply]
      apply Finset.sum_congr rfl;intro t _
      have hd : (embR t).1 / 12=bc:=by simp [embR];omega
      have hm : (embR t).1 % 12=t.1:=by simp [embR]
      have ht : (⟨(embR t).1 % 12,Nat.mod_lt _ (by decide)⟩ : Fin 12)=t:=Fin.ext hm
      have hbc_eq : (⟨(embR t).1 / 12,by omega⟩ : Fin k)=⟨bc,by omega⟩:=Fin.ext hd
      simp [hd,hsh,htop,ht]
     ·simp only [htop,↓reduceIte]
      rw [Finset.sum_eq_single ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩]
      ·have hd : (embR ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩).1 / 12=bc:=by simp [embR];omega
       have hm : (embR ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩).1 % 12=r.1 % 12:=by simp [embR]
       have hbc_eq : (⟨(embR ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩).1 / 12,by omega⟩ : Fin k)=⟨bc,by omega⟩:=Fin.ext hd
       simp [hd,hm,hsh,htop]
      ·intro t _ hne
       have hd : (embR t).1 / 12=bc:=by simp [embR];omega
       have hm : (embR t).1 % 12=t.1:=by simp [embR]
       have hne_v : r.1 % 12 ≠ t.1:=fun h=>hne (Fin.ext h.symm)
       simp [hd,hm,hsh,htop,hne_v]
      ·intro h;exact (h (Finset.mem_univ _)).elim
    ·intro x _ hnot
     have hne : x.1 / 12 ≠ bc:=by
      intro h;apply hnot
      refine Finset.mem_image.mpr ⟨⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext;simp only [embR];omega
     simp [hne]
   rw [hL,hR]
   by_cases htop : bc + 1=k
   ·simp only [htop,↓reduceIte]
    have hbr0 : br=0:=by rw [hsh,htop,Nat.mod_self]
    have hbr_fin : (⟨br,by omega⟩ : Fin k)=⟨0,hk⟩:=Fin.ext hbr0
    have hm'_val : M' ⟨bc,by omega⟩=C⁻¹ * M ⟨0,hk⟩ * C:=by simp [M',htop]
    rw [hbr_fin,hm'_val]
    have hmul : C * (C⁻¹ * M ⟨0,hk⟩ * C)=M ⟨0,hk⟩ * C:=by group
    have hval:=congrArg Units.val hmul
    simpa using congrArg (fun (A : Matrix (Fin 12) (Fin 12) ℤ) =>
     A ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩) hval.symm
   ·simp only [htop,↓reduceIte]
    have hbr_eq : br=bc + 1:=by rw [hsh,Nat.mod_eq_of_lt (by omega)]
    have hbr_fin : (⟨br,by omega⟩ : Fin k)=⟨bc + 1,by omega⟩:=Fin.ext hbr_eq
    have hm'_val : M' ⟨bc,by omega⟩=M ⟨bc + 1,by omega⟩:=by simp [M',htop]
    rw [hbr_fin,hm'_val]
  ·have hL0 : ∑ x : Fin (12 * k),
     (if br=x.1 / 12 then (M ⟨br,by omega⟩).val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩
       ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩ else 0) *
     (if x.1 / 12=(bc + 1) % k then
       if bc + 1=k then C.val ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
       else if x.1 % 12=c.1 % 12 then 1 else 0 else 0)=0:=by
    apply Finset.sum_eq_zero;intro x _
    by_cases h1 : br=x.1 / 12
    ·have h2 : x.1 / 12 ≠ (bc + 1) % k:=by omega
     simp [h2]
    ·simp [h1]
   have hR0 : ∑ x : Fin (12 * k),
     (if br=(x.1 / 12 + 1) % k then
       if x.1 / 12 + 1=k then C.val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩
       else if r.1 % 12=x.1 % 12 then 1 else 0 else 0) *
     (if x.1 / 12=bc then (M' ⟨x.1 / 12,by omega⟩).val ⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩
       ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩ else 0)=0:=by
    apply Finset.sum_eq_zero;intro x _
    by_cases h2 : x.1 / 12=bc
    ·simp only [h2,hsh,↓reduceIte,zero_mul]
    ·simp [h2]
   rw [hL0,hR0]
 calc (blockP hk C)⁻¹ * blockDiag M * blockP hk C
   = (blockP hk C)⁻¹ * (blockDiag M * blockP hk C):=by group
  _ = (blockP hk C)⁻¹ * (blockP hk C * blockDiag M'):=by rw [heq]
  _ = blockDiag M':=by group
lemma blockP_pow_apply {k : ℕ} (hk : 0 < k) (C : IntegralGL 12) (t : ℕ) (ht : t ≤ k) :
  ((blockP hk C) ^ t).val=Matrix.of fun r c : Fin (12 * k) =>
   if r.1 / 12=(c.1 / 12 + t) % k then
    if k ≤ c.1 / 12 + t then
     C.val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
    else
     if r.1 % 12=c.1 % 12 then 1 else 0
   else 0:=by
 induction t with
 | zero =>
  ext r c
  simp only [pow_zero,Units.val_one,Matrix.one_apply,Matrix.of_apply,Nat.add_zero]
  have hclt : c.1 / 12 < k:=by omega
  rw [Nat.mod_eq_of_lt hclt]
  by_cases hrc : r=c
  ·subst hrc;simp [show ¬ k ≤ r.1 / 12 by omega]
  ·by_cases hd : r.1 / 12=c.1 / 12
   ·have hm : r.1 % 12 ≠ c.1 % 12:=fun h=>hrc (Fin.ext (by omega))
    simp [hrc,hd,hm,show ¬ k ≤ c.1 / 12 by omega]
   ·simp [hrc,hd]
 | succ t iht =>
  rw [pow_succ,Units.val_mul,iht (Nat.le_of_succ_le ht)]
  ext r c
  change (Matrix.of (fun r c : Fin (12 * k) =>
   if r.1 / 12=(c.1 / 12 + t) % k then
    if k ≤ c.1 / 12 + t then
     C.val ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
    else if r.1 % 12=c.1 % 12 then 1 else 0
   else 0) * blockPMat hk C) r c=_
  simp only [Matrix.mul_apply,blockPMat,Matrix.of_apply]
  set br:=r.1 / 12
  set bc:=c.1 / 12
  set bx:=(bc + 1) % k
  have hbx_lt : bx < k:=Nat.mod_lt _ hk
  let emb : Fin 12 → Fin (12 * k):=fun a=>⟨12 * bx + a.1,by have:=a.2;omega⟩
  have hemb_inj : Function.Injective emb:=fun a b h =>
   Fin.ext (by have:=congrArg Fin.val h;simp [emb] at this;omega)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  ·rw [Finset.sum_image (fun a _ b _ h=>hemb_inj h)]
   have hmod_eq : (bx + t) % k=(bc + (t + 1)) % k:=by
    simp only [bx]
    rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod,Nat.add_assoc,Nat.add_comm 1 t]
   by_cases hsh : br=(bc + (t + 1)) % k
   ·simp only [hsh,↓reduceIte]
    by_cases htop : bc + 1=k
    ·
     have hbx0 : bx=0:=by simp [bx,htop]
     have hlt_k : ¬ k ≤ bx + t:=by omega
     have hge_k : k ≤ bc + (t + 1):=by omega
     simp only [hge_k,↓reduceIte]
     rw [Finset.sum_eq_single ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩]
     ·have hd : (emb ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩).1 / 12=bx:=by simp [emb];omega
      have hm : (emb ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩).1 % 12=r.1 % 12:=by simp [emb]
      simp [hd,hm,hmod_eq,hlt_k,htop]
     ·intro a _ hne
      have hd : (emb a).1 / 12=bx:=by simp [emb];omega
      have hm : (emb a).1 % 12=a.1:=by simp [emb]
      have hne_v : r.1 % 12 ≠ a.1:=fun h=>hne (Fin.ext h.symm)
      simp [hd,hm,hmod_eq,hlt_k,hne_v]
     ·intro h;exact (h (Finset.mem_univ _)).elim
    ·
     have hbx_eq : bx=bc + 1:=Nat.mod_eq_of_lt (by omega)
     have hsum_eq : bx + t=bc + (t + 1):=by omega
     rw [Finset.sum_eq_single ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩]
     ·have hd : (emb ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩).1 / 12=bx:=by simp [emb];omega
      have hm : (emb ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩).1 % 12=c.1 % 12:=by simp [emb]
      simp [hd,hm,htop,hsum_eq]
     ·intro a _ hne
      have hd : (emb a).1 / 12=bx:=by simp [emb];omega
      have hm : (emb a).1 % 12=a.1:=by simp [emb]
      have hne_v : a.1 ≠ c.1 % 12:=fun h=>hne (Fin.ext h)
      simp [hd,hm,htop,hne_v]
     ·intro h;exact (h (Finset.mem_univ _)).elim
   ·simp only [hsh,↓reduceIte]
    apply Finset.sum_eq_zero;intro a _
    have hd : (emb a).1 / 12=bx:=by simp [emb];omega
    simp [hd,hmod_eq,hsh]
  ·intro x _ hnot
   have hne_bx : x.1 / 12 ≠ bx:=by
    intro h;apply hnot
    refine Finset.mem_image.mpr ⟨⟨x.1 % 12,Nat.mod_lt _ (by decide)⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext;simp only [emb];omega
   simp [hne_bx,bx]
lemma blockP_pow_k {k : ℕ} (hk : 0 < k) (C : IntegralGL 12) :
  (blockP hk C) ^ k=blockDiag (fun _ : Fin k=>C):=by
 apply Units.ext
 rw [blockP_pow_apply hk C k le_rfl]
 ext r c
 simp only [blockDiag,blockDiagMat,Matrix.of_apply,Nat.add_mod_right,
  Nat.mod_eq_of_lt (show c.1 / 12 < k by omega)]
 have hge : k ≤ c.1 / 12 + k:=by omega
 simp [hge]
lemma blockP_conj_iter {k : ℕ} (hk : 0 < k) (C : IntegralGL 12) (B : Fin k → IntegralGL 12) (j : ℕ) :
  ∃ M : Fin k → IntegralGL 12,
   (blockP hk C) ^ (-(j : ℤ)) * blockDiag B * (blockP hk C) ^ (j : ℤ)=blockDiag M ∧
   (∀ (i : Fin k) (hi : i.1 + j < k),M i=B ⟨i.1 + j,hi⟩) ∧
   (∀ (i : Fin k),M i ∈ Subgroup.closure (Set.insert C (Set.range B))):=by
 induction j with
 | zero =>
  refine ⟨B,by simp,fun i _=>rfl,
   fun i=>Subgroup.subset_closure (Or.inr ⟨i,rfl⟩)⟩
 | succ j ih =>
  obtain ⟨M,hMeq,hMshift,hMmem⟩:=ih
  let M' : Fin k → IntegralGL 12:=fun i =>
   if h : i.1 + 1=k then C⁻¹ * M ⟨0,hk⟩ * C else M ⟨i.1 + 1,by omega⟩
  refine ⟨M',?_,?_,?_⟩
  ·have h1 : (blockP hk C) ^ (-((j + 1 : ℕ) : ℤ))=(blockP hk C)⁻¹ * (blockP hk C) ^ (-(j : ℤ)):=by
    rw [show -((j + 1 : ℕ) : ℤ)=(-1 : ℤ) + -(j : ℤ) by omega,zpow_add,zpow_neg_one]
   have h2 : (blockP hk C) ^ ((j + 1 : ℕ) : ℤ)=(blockP hk C) ^ (j : ℤ) * blockP hk C:=by
    rw [show ((j + 1 : ℕ) : ℤ)=(j : ℤ) + 1 by omega,zpow_add,zpow_one]
   rw [h1,h2]
   calc (blockP hk C)⁻¹ * (blockP hk C) ^ (-(j : ℤ)) * blockDiag B *
      ((blockP hk C) ^ (j : ℤ) * blockP hk C)
     = (blockP hk C)⁻¹ * ((blockP hk C) ^ (-(j : ℤ)) * blockDiag B * (blockP hk C) ^ (j : ℤ)) *
       blockP hk C:=by group
    _ = (blockP hk C)⁻¹ * blockDiag M * blockP hk C:=by rw [hMeq]
    _ = blockDiag M':=blockP_inv_conj_blockDiag hk C M
  ·intro i hi
   simp only [M',show i.1 + 1 ≠ k by omega,↓reduceDIte]
   have hsh:=hMshift ⟨i.1 + 1,by omega⟩ (by dsimp;omega)
   rw [hsh];congr 1;ext;dsimp;omega
  ·intro i
   simp only [M']
   split_ifs with h
   ·have hC : C ∈ Subgroup.closure (Set.insert C (Set.range B)) :=
     Subgroup.subset_closure (Or.inl rfl)
    exact mul_mem (mul_mem (inv_mem hC) (hMmem ⟨0,hk⟩)) hC
   ·exact hMmem ⟨i.1 + 1,by omega⟩
lemma blockP_pos_conj_blockDiag {k : ℕ} (hk : 0 < k) (C : IntegralGL 12) (M : Fin k → IntegralGL 12) :
  blockP hk C * blockDiag M * (blockP hk C)⁻¹ =
   blockDiag (fun i : Fin k =>
    if _h : i.1=0 then C * M ⟨k - 1,by omega⟩ * C⁻¹
    else M ⟨i.1 - 1,by omega⟩):=by
 let M' : Fin k → IntegralGL 12:=fun i =>
  if _h : i.1=0 then C * M ⟨k - 1,by omega⟩ * C⁻¹ else M ⟨i.1 - 1,by omega⟩
 have hinv:=blockP_inv_conj_blockDiag hk C M'
 have hback : (fun i : Fin k =>
   if h : i.1 + 1=k then C⁻¹ * M' ⟨0,hk⟩ * C else M' ⟨i.1 + 1,by omega⟩)=M:=by
  funext i
  split_ifs with h1
  ·simp only [M',↓reduceDIte]
   have : (⟨k - 1,by omega⟩ : Fin k)=i:=Fin.ext (by dsimp;omega)
   rw [this];group
  ·simp only [M',show i.1 + 1 ≠ 0 by omega,↓reduceDIte]
   rfl
 rw [hback] at hinv
 calc blockP hk C * blockDiag M * (blockP hk C)⁻¹
   = blockP hk C * ((blockP hk C)⁻¹ * blockDiag M' * blockP hk C) * (blockP hk C)⁻¹ := by rw [← hinv]
  _ = blockDiag M':=by group
lemma blockP_pos_conj_iter {k : ℕ} (hk : 0 < k) (C : IntegralGL 12) (M : Fin k → IntegralGL 12)
  (Δ : Subgroup (IntegralGL 12)) (hC : C ∈ Δ) (hM : ∀ i,M i ∈ Δ) (j : ℕ) :
  ∃ M' : Fin k → IntegralGL 12,
   (blockP hk C) ^ (j : ℤ) * blockDiag M * (blockP hk C) ^ (-(j : ℤ))=blockDiag M' ∧
   (∀ (i : Fin k),j ≤ i.1 → M' i=M ⟨i.1 - j,by omega⟩) ∧
   (∀ i,M' i ∈ Δ):=by
 induction j with
 | zero=>exact ⟨M,by simp,fun i _=>by simp,hM⟩
 | succ j ih =>
  obtain ⟨M1,hM1eq,hM1sh,hM1mem⟩:=ih
  let M2 : Fin k → IntegralGL 12:=fun i =>
   if h : i.1=0 then C * M1 ⟨k - 1,by omega⟩ * C⁻¹ else M1 ⟨i.1 - 1,by omega⟩
  refine ⟨M2,?_,?_,?_⟩
  ·have h1 : (blockP hk C) ^ ((j + 1 : ℕ) : ℤ)=blockP hk C * (blockP hk C) ^ (j : ℤ):=by
    rw [show ((j + 1 : ℕ) : ℤ)=1 + (j : ℤ) by omega,zpow_add,zpow_one]
   have h2 : (blockP hk C) ^ (-((j + 1 : ℕ) : ℤ))=(blockP hk C) ^ (-(j : ℤ)) * (blockP hk C)⁻¹ := by
    rw [show -((j + 1 : ℕ) : ℤ) = -(j : ℤ) + (-1 : ℤ) by omega,zpow_add,zpow_neg_one]
   rw [h1,h2]
   calc blockP hk C * (blockP hk C) ^ (j : ℤ) * blockDiag M *
      ((blockP hk C) ^ (-(j : ℤ)) * (blockP hk C)⁻¹)
     = blockP hk C * ((blockP hk C) ^ (j : ℤ) * blockDiag M * (blockP hk C) ^ (-(j : ℤ))) *
       (blockP hk C)⁻¹ := by group
    _ = blockP hk C * blockDiag M1 * (blockP hk C)⁻¹ := by rw [hM1eq]
    _ = blockDiag M2:=blockP_pos_conj_blockDiag hk C M1
  ·intro i hi
   simp only [M2,show i.1 ≠ 0 by omega,↓reduceDIte]
   have:=hM1sh ⟨i.1 - 1,by omega⟩ (by dsimp;omega)
   rw [this];congr 1;ext;dsimp;omega
  ·intro i;simp only [M2];split_ifs
   ·exact mul_mem (mul_mem hC (hM1mem _)) (inv_mem hC)
   ·exact hM1mem _
lemma freeGroup2_rs_decomp {k : ℕ} (hk : 0 < k) (w : FreeGroup (Fin 2)) :
  let p:=FreeGroup.of (0 : Fin 2)
  let q:=FreeGroup.of (1 : Fin 2)
  let ψ : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin 2) :=
   FreeGroup.lift fun idx : Fin (k + 1) =>
    if idx.1=0 then p ^ (k : ℤ)
    else p ^ (-((idx.1 - 1 : ℕ) : ℤ)) * q * p ^ ((idx.1 - 1 : ℕ) : ℤ)
  ∃ (u : FreeGroup (Fin (k + 1))) (s : Fin k),w = ψ u * p ^ (-(s.1 : ℤ)):=by
 intro p q ψ
 have hstep : ∀ (u : FreeGroup (Fin (k + 1))) (s : Fin k) (l : Fin 2 × Bool),
   ∃ (u' : FreeGroup (Fin (k + 1))) (s' : Fin k),
    ψ u * p ^ (-(s.1 : ℤ)) * FreeGroup.mk [l] = ψ u' * p ^ (-(s'.1 : ℤ)):=by
  intro u s l
  rcases l with ⟨g,b⟩
  fin_cases g
  ·cases b
   ·
    have hmk : FreeGroup.mk [((0 : Fin 2),false)]=p⁻¹ := by
     rw [show p=FreeGroup.mk [((0 : Fin 2),true)] from rfl,FreeGroup.inv_mk];rfl
    change ∃ (u' : FreeGroup (Fin (k + 1))) (s' : Fin k),
     ψ u * p ^ (-(s.1 : ℤ)) * FreeGroup.mk [((0 : Fin 2),false)] = ψ u' * p ^ (-(s'.1 : ℤ))
    rw [hmk]
    by_cases htop : s.1 + 1=k
    ·refine ⟨u * (FreeGroup.of ⟨0,Nat.zero_lt_succ k⟩)⁻¹,⟨0,hk⟩,?_⟩
     have hval : ψ (FreeGroup.of ⟨0,Nat.zero_lt_succ k⟩)=p ^ (k : ℤ):=by simp [ψ]
     rw [map_mul,map_inv,hval]
     simp only [Nat.cast_zero,neg_zero,zpow_zero,mul_one]
     rw [mul_assoc,← zpow_sub_one,show -(s.1 : ℤ) - 1 = -(k : ℤ) by omega,zpow_neg]
    ·refine ⟨u,⟨s.1 + 1,by omega⟩,?_⟩
     rw [mul_assoc,← zpow_sub_one];congr 2;dsimp;omega
   ·
    have hmk : FreeGroup.mk [((0 : Fin 2),true)]=p:=rfl
    change ∃ (u' : FreeGroup (Fin (k + 1))) (s' : Fin k),
     ψ u * p ^ (-(s.1 : ℤ)) * FreeGroup.mk [((0 : Fin 2),true)] = ψ u' * p ^ (-(s'.1 : ℤ))
    rw [hmk]
    by_cases h0 : s.1=0
    ·refine ⟨u * FreeGroup.of ⟨0,Nat.zero_lt_succ k⟩,⟨k - 1,by omega⟩,?_⟩
     have hval : ψ (FreeGroup.of ⟨0,Nat.zero_lt_succ k⟩)=p ^ (k : ℤ):=by simp [ψ]
     rw [map_mul,hval,h0]
     simp only [Nat.cast_zero,neg_zero,zpow_zero,mul_one]
     rw [mul_assoc,← zpow_add,show (k : ℤ) + -((k - 1 : ℕ) : ℤ)=1 by omega,zpow_one]
    ·refine ⟨u,⟨s.1 - 1,by omega⟩,?_⟩
     rw [mul_assoc,← zpow_add_one];congr 2;dsimp;omega
  ·cases b
   ·
    have hmk : FreeGroup.mk [((1 : Fin 2),false)]=q⁻¹ := by
     rw [show q=FreeGroup.mk [((1 : Fin 2),true)] from rfl,FreeGroup.inv_mk];rfl
    change ∃ (u' : FreeGroup (Fin (k + 1))) (s' : Fin k),
     ψ u * p ^ (-(s.1 : ℤ)) * FreeGroup.mk [((1 : Fin 2),false)] = ψ u' * p ^ (-(s'.1 : ℤ))
    rw [hmk]
    refine ⟨u * (FreeGroup.of ⟨s.1 + 1,Nat.succ_lt_succ s.2⟩)⁻¹,s,?_⟩
    rw [map_mul,map_inv]
    have hval : ψ (FreeGroup.of ⟨s.1 + 1,Nat.succ_lt_succ s.2⟩) =
      p ^ (-(s.1 : ℤ)) * q * p ^ (s.1 : ℤ):=by simp [ψ]
    rw [hval]
    simp only [zpow_neg];group
   ·
    have hmk : FreeGroup.mk [((1 : Fin 2),true)]=q:=rfl
    change ∃ (u' : FreeGroup (Fin (k + 1))) (s' : Fin k),
     ψ u * p ^ (-(s.1 : ℤ)) * FreeGroup.mk [((1 : Fin 2),true)] = ψ u' * p ^ (-(s'.1 : ℤ))
    rw [hmk]
    refine ⟨u * FreeGroup.of ⟨s.1 + 1,Nat.succ_lt_succ s.2⟩,s,?_⟩
    rw [map_mul]
    have hval : ψ (FreeGroup.of ⟨s.1 + 1,Nat.succ_lt_succ s.2⟩) =
      p ^ (-(s.1 : ℤ)) * q * p ^ (s.1 : ℤ):=by simp [ψ]
    rw [hval]
    simp only [zpow_neg];group
 have hlist : ∀ L : List (Fin 2 × Bool),
   ∃ (u : FreeGroup (Fin (k + 1))) (s : Fin k),FreeGroup.mk L = ψ u * p ^ (-(s.1 : ℤ)):=by
  intro L
  induction L using List.reverseRecOn with
  | nil=>exact ⟨1,⟨0,hk⟩,by simp;rfl⟩
  | append_singleton pref l ih =>
   rcases ih with ⟨u,s,hu⟩
   rw [← FreeGroup.mul_mk,hu]
   exact hstep u s l
 rcases hlist w.toWord with ⟨u,s,hu⟩
 rw [FreeGroup.mk_toWord] at hu
 exact ⟨u,s,hu⟩
theorem generatesFreeGroup_blockPQ_iff {rules : List ProgRule} (hdisj : ProgRulesDisjoint rules)
  {τ : ℕ} (hτ : ∀ r ∈ rules,∀ k : ℤ,(τ : ℤ) ≠ r.alpha + (r.p : ℤ) * k)
  {x : IntegralGL 12} (hxG : x ∈ subgroupG) :
  let k:=2 * rules.length + 3
  let hk : 0 < k:=by omega
  let C : IntegralGL 12:=tupleGL rules τ x ⟨0,by omega⟩
  let B : Fin k → IntegralGL 12:=fun j=>tupleGL rules τ x ⟨j.1 + 1,by omega⟩
  GeneratesFreeGroup (blockP hk C) (blockDiag B) ↔ x ∉ subgroupH rules τ := by
 intro k hk C B
 set P:=blockP hk C
 set Q:=blockDiag B
 constructor
 ·
  intro ⟨e⟩ hxH
  obtain ⟨ht_Δ,hu_Δ,hΔ_tf⟩:=lemma3_3_mem hxG hxH
  set Δ := Subgroup.closure (Set.range (tupleGL rules τ x))
  have hC_Δ : C ∈ Δ := Subgroup.subset_closure ⟨⟨0,by omega⟩,rfl⟩
  have hB_Δ : ∀ j : Fin k,B j ∈ Δ := fun j=>Subgroup.subset_closure ⟨⟨j.1 + 1,by omega⟩,rfl⟩
  have hP_mem : P ∈ Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k))) :=
   Subgroup.subset_closure (by simp)
  have hQ_mem : Q ∈ Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k))) :=
   Subgroup.subset_closure (by simp)
  let S : Subgroup (Fin k → Δ) :=
   {
    carrier := { f | blockDiag (fun j=>(f j).1) ∈ Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k))) }
    one_mem':=by
     show blockDiag (fun j=>((1 : Fin k → Δ) j).1) ∈ Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k)))
     simp only [Pi.one_apply,OneMemClass.coe_one,blockDiag_one]
     exact one_mem _
    mul_mem':=fun {f g} hf hg=>by
     show blockDiag (fun j=>((f * g) j).1) ∈ Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k)))
     simp only [Pi.mul_apply,Subgroup.coe_mul]
     rw [← blockDiag_mul];exact mul_mem hf hg
    inv_mem':=fun {f} hf=>by
     show blockDiag (fun j=>(f⁻¹ j).1) ∈ Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k)))
     simp only [Pi.inv_apply,Subgroup.coe_inv]
     rw [← blockDiag_inv];exact inv_mem hf }
  have hsurj0 : ∀ d : Δ,∃ s ∈ S,s ⟨0,hk⟩=d:=by
   rintro ⟨d,hd⟩
   refine Subgroup.closure_induction (p:=fun y hy=>∃ s ∈ S,s ⟨0,hk⟩=⟨y,hy⟩) ?_ ?_ ?_ ?_ hd
   ·rintro _ ⟨idx,rfl⟩
    cases hi : idx.1 with
    | zero =>
     have hi0 : idx=⟨0,by omega⟩:=Fin.ext hi
     refine ⟨fun _=>⟨C,hC_Δ⟩,?_,Subtype.ext (by rw [hi0])⟩
     show blockDiag (fun _=>C) ∈ Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k)))
     rw [← blockP_pow_k hk C];exact pow_mem hP_mem k
    | succ j =>
     have hj : j < k:=by have:=idx.2;omega
     have hij : idx=⟨j + 1,by omega⟩:=Fin.ext hi
     obtain ⟨M,hMeq,hMsh,hMmem⟩:=blockP_conj_iter hk C B j
     have hM_Δ : ∀ i,M i ∈ Δ := fun i=>by
      have hle : Subgroup.closure (Set.insert C (Set.range B)) ≤ Δ := by
       rw [Subgroup.closure_le]
       rintro _ (rfl | ⟨r,rfl⟩)
       ·exact hC_Δ
       ·exact hB_Δ r
      exact hle (hMmem i)
     refine ⟨fun i=>⟨M i,hM_Δ i⟩,?_,?_⟩
     ·show blockDiag M ∈ Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k)))
      rw [← hMeq]
      exact mul_mem (mul_mem (zpow_mem hP_mem _) hQ_mem) (zpow_mem hP_mem _)
     ·apply Subtype.ext
      rw [hij]
      simpa [B] using hMsh ⟨0,hk⟩ (by dsimp;omega)
   ·exact ⟨1,one_mem S,rfl⟩
   ·rintro a b ha hb ⟨sa,hsa,h0a⟩ ⟨sb,hsb,h0b⟩
    exact ⟨sa * sb,mul_mem hsa hsb,Subtype.ext (by
     change (sa ⟨0,hk⟩).1 * (sb ⟨0,hk⟩).1=a * b
     rw [h0a,h0b])⟩
   ·rintro a ha ⟨sa,hsa,h0a⟩
    exact ⟨sa⁻¹,inv_mem hsa,Subtype.ext (by
     change ((sa ⟨0,hk⟩).1)⁻¹ = a⁻¹
     rw [h0a])⟩
  have hsurj : ∀ (i : Fin k) (d : Δ),∃ s ∈ S,s i=d:=by
   intro i d
   obtain ⟨s0,hs0S,hs0_val⟩:=hsurj0 d
   obtain ⟨M',hM'eq,hM'sh,hM'Δ⟩ :=
    blockP_pos_conj_iter hk C (fun j=>(s0 j).1) Δ hC_Δ (fun j=>(s0 j).2) i.1
   refine ⟨fun j=>⟨M' j,hM'Δ j⟩,?_,?_⟩
   ·show blockDiag M' ∈ Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k)))
    rw [← hM'eq]
    exact mul_mem (mul_mem (zpow_mem hP_mem _) hs0S) (zpow_mem hP_mem _)
   ·apply Subtype.ext
    have h1:=hM'sh i le_rfl
    have h2 : (⟨i.1 - i.1,by omega⟩ : Fin k)=⟨0,hk⟩:=Fin.ext (Nat.sub_self _)
    change M' i=d.1
    rw [h1,h2]
    exact congrArg Subtype.val hs0_val
  obtain ⟨a₁,a₂,ha_comm,ha_indep⟩:=lemma3_6_subdirect hk
   (fun d n hn hp=>Subtype.ext (hΔ_tf d.1 d.2 n hn (congrArg Subtype.val hp)))
   ⟨genT_GL,ht_Δ⟩ ⟨genU_GL,hu_Δ⟩ (Subtype.ext genT_genU_comm)
   (fun u v h=>genT_genU_indep (congrArg Subtype.val h)) S hsurj
  let embed : S →* Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k))) :=
   {
    toFun:=fun f=>⟨blockDiag (fun j=>(f.1 j).1),f.2⟩
    map_one':=Subtype.ext (by
     show blockDiag (fun j=>((1 : Fin k → Δ) j).1)=1
     simp only [Pi.one_apply,OneMemClass.coe_one,blockDiag_one])
    map_mul':=fun f g=>Subtype.ext (by
     show blockDiag (fun j=>((f.1 * g.1) j).1)=blockDiag (fun j=>(f.1 j).1) * blockDiag (fun j=>(g.1 j).1)
     simp only [Pi.mul_apply,Subgroup.coe_mul,blockDiag_mul]) }
  have hembed_inj : Function.Injective embed:=by
   intro f g h
   have hbd : blockDiag (fun j=>(f.1 j).1)=blockDiag (fun j=>(g.1 j).1) :=
    congrArg Subtype.val h
   have hfun:=blockDiag_inj hbd
   apply Subtype.ext;funext j;apply Subtype.ext
   exact congrFun hfun j
  have hempty:=not_mulEquiv_freeGroup_of_Z2 (embed a₁) (embed a₂)
   (by rw [← map_mul,ha_comm,map_mul])
   (fun u v h=>ha_indep u v (hembed_inj (by rw [map_mul,map_zpow,map_zpow,map_one];exact h)))
  exact hempty.false e
 ·
  intro hxH
  let ρ : FreeGroup (Fin 2) →* IntegralGL (12 * k) :=
   FreeGroup.lift (fun i : Fin 2=>if i=0 then P else Q)
  have hρ_inj : Function.Injective ρ := by
   rw [injective_iff_map_eq_one]
   intro w hw
   let p:=FreeGroup.of (0 : Fin 2)
   let q:=FreeGroup.of (1 : Fin 2)
   let ψ : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun idx : Fin (k + 1) =>
     if idx.1=0 then p ^ (k : ℤ)
     else p ^ (-((idx.1 - 1 : ℕ) : ℤ)) * q * p ^ ((idx.1 - 1 : ℕ) : ℤ)
   obtain ⟨u,s,hw_eq⟩:=freeGroup2_rs_decomp hk w
   have hρψ_all : ∀ v : FreeGroup (Fin (k + 1)),∃ M : Fin k → IntegralGL 12,
     ρ (ψ v)=blockDiag M ∧ M ⟨0,hk⟩=FreeGroup.lift (tupleGL rules τ x) v:=by
    intro v
    induction v using FreeGroup.induction_on with
    | C1=>exact ⟨fun _=>1,by simp [blockDiag_one],by simp⟩
    | of idx =>
     cases hi : idx.1 with
     | zero =>
      have hi0 : idx=⟨0,by omega⟩:=Fin.ext hi
      refine ⟨fun _=>C,?_,?_⟩
      ·rw [hi0]
       have hval : ψ (FreeGroup.of ⟨0,by omega⟩)=p ^ (k : ℤ):=by simp [ψ]
       rw [hval,map_zpow,zpow_natCast]
       have hp : ρ p=P:=by simp [ρ,p]
       rw [hp];exact blockP_pow_k hk C
      ·rw [hi0];simp [C]
     | succ j =>
      have hj : j < k:=by have:=idx.2;omega
      have hij : idx=⟨j + 1,by omega⟩:=Fin.ext hi
      obtain ⟨M,hMeq,hMsh,_⟩:=blockP_conj_iter hk C B j
      refine ⟨M,?_,?_⟩
      ·rw [hij]
       have hval : ψ (FreeGroup.of ⟨j + 1,by omega⟩) =
         p ^ (-(j : ℤ)) * q * p ^ (j : ℤ):=by simp [ψ]
       rw [hval,map_mul,map_mul,map_zpow,map_zpow]
       have hp : ρ p=P:=by simp [ρ,p]
       have hq : ρ q=Q:=by simp [ρ,q]
       rw [hp,hq];exact hMeq
      ·rw [hij];simpa [B] using hMsh ⟨0,hk⟩ (by dsimp;omega)
    | inv_of idx =>
     have hof : ∃ M : Fin k → IntegralGL 12,
       ρ (ψ (FreeGroup.of idx))=blockDiag M ∧ M ⟨0,hk⟩=tupleGL rules τ x idx:=by
      cases hi : idx.1 with
      | zero =>
       have hi0 : idx=⟨0,by omega⟩:=Fin.ext hi
       refine ⟨fun _=>C,?_,by rw [hi0]⟩
       rw [hi0]
       have hval : ψ (FreeGroup.of ⟨0,by omega⟩)=p ^ (k : ℤ):=by simp [ψ]
       rw [hval,map_zpow,zpow_natCast]
       have hp : ρ p=P:=by simp [ρ,p]
       rw [hp];exact blockP_pow_k hk C
      | succ j =>
       have hj : j < k:=by have:=idx.2;omega
       have hij : idx=⟨j + 1,by omega⟩:=Fin.ext hi
       obtain ⟨M,hMeq,hMsh,_⟩:=blockP_conj_iter hk C B j
       refine ⟨M,?_,?_⟩
       ·rw [hij]
        have hval : ψ (FreeGroup.of ⟨j + 1,by omega⟩) =
          p ^ (-(j : ℤ)) * q * p ^ (j : ℤ):=by simp [ψ]
        rw [hval,map_mul,map_mul,map_zpow,map_zpow]
        have hp : ρ p=P:=by simp [ρ,p]
        have hq : ρ q=Q:=by simp [ρ,q]
        rw [hp,hq];exact hMeq
       ·rw [hij];simpa [B] using hMsh ⟨0,hk⟩ (by dsimp;omega)
     rcases hof with ⟨M,hMeq,hM0⟩
     refine ⟨fun j=>(M j)⁻¹,?_,?_⟩
     ·rw [map_inv,map_inv,hMeq,blockDiag_inv]
     ·dsimp only
      have hlift : FreeGroup.lift (tupleGL rules τ x) (FreeGroup.of idx)=tupleGL rules τ x idx:=by simp
      rw [map_inv,hlift,hM0]
    | mul a b iha ihb =>
     rcases iha with ⟨Ma,hMa,hMa0⟩
     rcases ihb with ⟨Mb,hMb,hMb0⟩
     refine ⟨fun j=>Ma j * Mb j,?_,?_⟩
     ·rw [map_mul,map_mul,hMa,hMb,blockDiag_mul]
     ·dsimp only;rw [map_mul,hMa0,hMb0]
   rcases hρψ_all u with ⟨M,hM_eq,hM0⟩
   have hPs : blockDiag M=P ^ s.1:=by
    have h1 : blockDiag M * P ^ (-(s.1 : ℤ))=1:=by
     have hw' : w = ψ u * p ^ (-(s.1 : ℤ)):=hw_eq
     rw [← hM_eq,← hw,hw',map_mul,map_zpow]
     have hp : ρ p=P:=by simp [ρ,p]
     rw [hp]
    calc blockDiag M=(blockDiag M * P ^ (-(s.1 : ℤ))) * P ^ (s.1 : ℤ):=by group
     _ = P ^ (s.1 : ℤ):=by rw [h1,one_mul]
     _ = P ^ s.1:=zpow_natCast P s.1
   have hs0 : s.1=0:=by
    by_contra hne0
    have hval:=congrArg (fun (A : IntegralGL (12 * k)) =>
     A.val ⟨12 * s.1,by have:=s.2;omega⟩ ⟨0,by omega⟩) hPs
    rw [blockP_pow_apply hk C s.1 (Nat.le_of_lt s.2)] at hval
    simp only [blockDiag,blockDiagMat,Matrix.of_apply] at hval
    have hd1 : (12 * s.1) / 12=s.1:=by omega
    have hd0 : (0 : ℕ) / 12=0:=rfl
    have hm1 : (12 * s.1) % 12=0:=by omega
    have hm0 : (0 : ℕ) % 12=0:=rfl
    simp only [hd1,hd0,zero_add,Nat.mod_eq_of_lt s.2,hm1,hm0,hne0,↓reduceIte,
     show ¬ k ≤ s.1 by omega] at hval
    omega
   have hs_zero : s=⟨0,hk⟩:=Fin.ext hs0
   subst hs_zero
   simp only [pow_zero] at hPs
   have hM_one : M=fun _=>1:=blockDiag_inj (hPs.trans (blockDiag_one k).symm)
   have hu1 : FreeGroup.lift (tupleGL rules τ x) u=1:=by
    rw [← hM0,hM_one]
   have hu_eq1 : u=1:=lemma3_3_free hdisj hτ hxG hxH (hu1.trans (map_one _).symm)
   rw [hw_eq,hu_eq1];simp
  have hrange : ρ.range=Subgroup.closure ({P,Q} : Set (IntegralGL (12 * k))):=by
   ext y;constructor
   ·rintro ⟨w,rfl⟩
    induction w using FreeGroup.induction_on with
    | C1=>simp
    | of i =>
     fin_cases i
     ·simp [ρ];exact Subgroup.subset_closure (by simp)
     ·simp [ρ];exact Subgroup.subset_closure (by simp)
    | inv_of i =>
     fin_cases i
     ·simp [ρ];exact Subgroup.subset_closure (by simp)
     ·simp [ρ];exact Subgroup.subset_closure (by simp)
    | mul a b iha ihb=>rw [map_mul];exact mul_mem iha ihb
   ·intro hy
    refine Subgroup.closure_induction (p:=fun z _=>z ∈ ρ.range) ?_ ?_ ?_ ?_ hy
    ·rintro _ (rfl | rfl)
     ·exact ⟨FreeGroup.of 0,by simp [ρ]⟩
     ·exact ⟨FreeGroup.of 1,by simp [ρ]⟩
    ·exact ⟨1,map_one ρ⟩
    ·rintro a b _ _ ⟨wa,rfl⟩ ⟨wb,rfl⟩;exact ⟨wa * wb,map_mul ρ wa wb⟩
    ·rintro a _ ⟨wa,rfl⟩;exact ⟨wa⁻¹,map_inv ρ wa⟩
  exact ⟨((MulEquiv.ofBijective (ρ.rangeRestrict) ⟨fun a b h=>hρ_inj (congrArg Subtype.val h),
   ρ.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hrange)).symm⟩
lemma primrec_int_toBoolNat : Primrec (fun z : ℤ => (decide (z < 0),z.natAbs)):=by
 have henc : Primrec (Encodable.encode : ℤ → ℕ):=Primrec.encode
 have hodd : Primrec (fun z : ℤ => decide (Encodable.encode z % 2=1)) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp henc (Primrec.const 2)) (Primrec.const 1))
   (Primrec.const true) (Primrec.const false)
 have hmag : Primrec (fun z : ℤ =>
   if Encodable.encode z % 2=1 then Encodable.encode z / 2 + 1 else Encodable.encode z / 2) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp henc (Primrec.const 2)) (Primrec.const 1))
   (Primrec.nat_add.comp (Primrec.nat_div.comp henc (Primrec.const 2)) (Primrec.const 1))
   (Primrec.nat_div.comp henc (Primrec.const 2))
 exact (hodd.pair hmag).of_eq fun z=>by
  cases z with
  | ofNat n =>
   have h0 : Encodable.encode (Int.ofNat n)=2 * n:=rfl
   rw [h0]
   have hdiv : (2 * n) / 2=n:=by omega
   have hmod : (2 * n) % 2=0:=by omega
   simp [hmod,hdiv]
  | negSucc n =>
   have h0 : Encodable.encode (Int.negSucc n)=2 * n + 1:=rfl
   have hlt : Int.negSucc n < 0:=Int.negSucc_lt_zero n
   have h1 : (2 * n + 1) % 2=1:=by omega
   have hdiv : (2 * n + 1) / 2=n:=by omega
   rw [h0,h1,hdiv]
   simp [hlt]
lemma primrec_int_ofBoolNat :
  Primrec (fun p : Bool × ℕ => if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)):=by
 have hcode : Primrec (fun p : Bool × ℕ =>
   if p.1=true ∧ 0 < p.2 then 2 * (p.2 - 1) + 1 else 2 * p.2) :=
  Primrec.ite
   (PrimrecPred.and (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd))
   (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
    (Primrec.const 1))
   (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
 have hdec:=Primrec.option_casesOn ((Primrec.decode (α := ℤ)).comp hcode) (Primrec.const (0 : ℤ))
   (show Primrec₂ (fun (_ : Bool × ℕ) (z : ℤ)=>z) from Primrec.snd)
 exact hdec.of_eq fun ⟨b,m⟩=>by
  dsimp only
  cases b
  ·have hc : Encodable.encode (Int.ofNat m)=2 * m:=rfl
   have hd : Encodable.decode (α := ℤ) (2 * m)=some (Int.ofNat m):=by
    rw [← hc,Encodable.encodek]
   simp only [Bool.false_eq_true,false_and,↓reduceIte]
   rw [hd];rfl
  ·cases m with
   | zero =>
    have hd : Encodable.decode (α := ℤ) 0=some (Int.ofNat 0):=by
     change Encodable.decode (α := ℤ) (Encodable.encode (Int.ofNat 0))=some (Int.ofNat 0)
     exact Encodable.encodek (Int.ofNat 0)
    rw [if_neg (show ¬ (true=true ∧ 0 < 0) by omega),mul_zero,hd]
    simp
   | succ k =>
    have hc : Encodable.encode (Int.negSucc k)=2 * k + 1:=rfl
    have hd : Encodable.decode (α := ℤ) (2 * k + 1)=some (Int.negSucc k):=by
     rw [← hc,Encodable.encodek]
    rw [if_pos (show true=true ∧ 0 < k + 1 from ⟨rfl,Nat.succ_pos k⟩),
     Nat.add_sub_cancel,hd]
    simp [Int.negSucc_eq]
lemma primrec₂_int_add : Primrec₂ (fun a b : ℤ => a + b):=by
 let addBN : (Bool × ℕ) × (Bool × ℕ) → Bool × ℕ := fun ⟨⟨s1,m1⟩,⟨s2,m2⟩⟩ =>
  if s1=s2 then (s1,m1 + m2)
  else if m2 ≤ m1 then (s1,m1 - m2)
  else (s2,m2 - m1)
 have hbn : Primrec addBN:=by
  have s1 : Primrec (fun x : (Bool × ℕ) × (Bool × ℕ)=>x.1.1):=Primrec.fst.comp Primrec.fst
  have m1 : Primrec (fun x : (Bool × ℕ) × (Bool × ℕ)=>x.1.2):=Primrec.snd.comp Primrec.fst
  have s2 : Primrec (fun x : (Bool × ℕ) × (Bool × ℕ)=>x.2.1):=Primrec.fst.comp Primrec.snd
  have m2 : Primrec (fun x : (Bool × ℕ) × (Bool × ℕ)=>x.2.2):=Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp s1 s2)
   (s1.pair (Primrec.nat_add.comp m1 m2))
   (Primrec.ite (Primrec.nat_le.comp m2 m1)
    (s1.pair (Primrec.nat_sub.comp m1 m2))
    (s2.pair (Primrec.nat_sub.comp m2 m1)))
 have hcomp:=primrec_int_ofBoolNat.comp (hbn.comp
  ((primrec_int_toBoolNat.comp Primrec.fst).pair (primrec_int_toBoolNat.comp Primrec.snd)))
 exact hcomp.of_eq fun ⟨a,b⟩=>by
  dsimp [addBN]
  cases a with
  | ofNat m =>
   have hm0 : ¬ ((m : ℤ) < 0):=by omega
   cases b with
   | ofNat n =>
    have hn0 : ¬ ((n : ℤ) < 0):=by omega
    simp [hm0,hn0]
   | negSucc n =>
    have hnlt : Int.negSucc n < 0:=Int.negSucc_lt_zero n
    simp only [Int.ofNat_eq_natCast,hm0,hnlt,decide_false,decide_true,
     Int.natAbs_natCast,Int.natAbs_negSucc,Bool.false_eq_true,↓reduceIte]
    by_cases hle : n.succ ≤ m
    ·simp only [hle,↓reduceIte,Bool.false_eq_true,Int.negSucc_eq,Nat.cast_sub hle]
     push_cast;ring
    ·have hle' : m ≤ n.succ:=by omega
     simp only [hle,↓reduceIte,Int.negSucc_eq,Nat.cast_sub hle']
     push_cast;ring
  | negSucc m =>
   have hmlt : Int.negSucc m < 0:=Int.negSucc_lt_zero m
   cases b with
   | ofNat n =>
    have hn0 : ¬ ((n : ℤ) < 0):=by omega
    simp only [Int.ofNat_eq_natCast,hmlt,hn0,decide_false,decide_true,
     Int.natAbs_natCast,Int.natAbs_negSucc,Bool.true_eq_false,↓reduceIte]
    by_cases hle : n ≤ m.succ
    ·simp only [hle,↓reduceIte,Int.negSucc_eq,Nat.cast_sub hle]
     push_cast;ring
    ·have hle' : m.succ ≤ n:=by omega
     simp only [hle,↓reduceIte,Bool.false_eq_true,Int.negSucc_eq,Nat.cast_sub hle']
     push_cast;ring
   | negSucc n =>
    have hnlt : Int.negSucc n < 0:=Int.negSucc_lt_zero n
    simp only [hmlt,hnlt,decide_true,Int.natAbs_negSucc,↓reduceIte]
    rw [Int.negSucc_eq,Int.negSucc_eq];omega
lemma primrec₂_int_mul : Primrec₂ (fun a b : ℤ => a * b):=by
 let mulBN : (Bool × ℕ) × (Bool × ℕ) → Bool × ℕ := fun ⟨⟨s1,m1⟩,⟨s2,m2⟩⟩ =>
  (xor s1 s2,m1 * m2)
 have hbn : Primrec mulBN:=by
  have s1 : Primrec (fun x : (Bool × ℕ) × (Bool × ℕ)=>x.1.1):=Primrec.fst.comp Primrec.fst
  have m1 : Primrec (fun x : (Bool × ℕ) × (Bool × ℕ)=>x.1.2):=Primrec.snd.comp Primrec.fst
  have s2 : Primrec (fun x : (Bool × ℕ) × (Bool × ℕ)=>x.2.1):=Primrec.fst.comp Primrec.snd
  have m2 : Primrec (fun x : (Bool × ℕ) × (Bool × ℕ)=>x.2.2):=Primrec.snd.comp Primrec.snd
  have hxor : Primrec (fun x : (Bool × ℕ) × (Bool × ℕ)=>xor x.1.1 x.2.1) :=
   (Primrec.ite (Primrec.eq.comp s1 s2) (Primrec.const false) (Primrec.const true)).of_eq fun x=>by
    cases x.1.1 <;> cases x.2.1 <;> rfl
  exact hxor.pair (Primrec.nat_mul.comp m1 m2)
 have hcomp:=primrec_int_ofBoolNat.comp (hbn.comp
  ((primrec_int_toBoolNat.comp Primrec.fst).pair (primrec_int_toBoolNat.comp Primrec.snd)))
 exact hcomp.of_eq fun ⟨a,b⟩=>by
  dsimp [mulBN]
  cases a with
  | ofNat m =>
   have hm0 : ¬ ((m : ℤ) < 0):=by omega
   cases b with
   | ofNat n =>
    have hn0 : ¬ ((n : ℤ) < 0):=by omega
    simp [hm0,hn0]
   | negSucc n =>
    have hnlt : Int.negSucc n < 0:=Int.negSucc_lt_zero n
    simp only [Int.ofNat_eq_natCast,hm0,hnlt,decide_false,decide_true,
     Int.natAbs_natCast,Int.natAbs_negSucc,Bool.false_xor,↓reduceIte]
    rw [Int.negSucc_eq];push_cast;ring
  | negSucc m =>
   have hmlt : Int.negSucc m < 0:=Int.negSucc_lt_zero m
   cases b with
   | ofNat n =>
    have hn0 : ¬ ((n : ℤ) < 0):=by omega
    simp only [Int.ofNat_eq_natCast,hmlt,hn0,decide_false,decide_true,
     Int.natAbs_natCast,Int.natAbs_negSucc,Bool.xor_false,↓reduceIte]
    rw [Int.negSucc_eq];push_cast;ring
   | negSucc n =>
    have hnlt : Int.negSucc n < 0:=Int.negSucc_lt_zero n
    simp only [hmlt,hnlt,decide_true,Int.natAbs_negSucc,Bool.xor_self,
     Bool.false_eq_true,↓reduceIte]
    rw [Int.negSucc_eq,Int.negSucc_eq];push_cast;ring
lemma primrec_encodeInt_toNat_int : Primrec (fun z : ℤ => (encodeInt z).map gammaToNat) :=
 (primrec_encodeInt_toNat.comp primrec_int_toBoolNat).of_eq fun z=>by
  have hz : (if decide (z < 0) then -(z.natAbs : ℤ) else (z.natAbs : ℤ))=z:=by
   cases z with
   | ofNat n =>
    have hn0 : ¬ ((n : ℤ) < 0):=by omega
    simp [hn0]
   | negSucc n =>
    have hlt : Int.negSucc n < 0:=Int.negSucc_lt_zero n
    simp only [hlt,decide_true,↓reduceIte,Int.natAbs_negSucc]
    rw [Int.negSucc_eq];push_cast;ring
  rw [hz]
lemma primrec_list_ofFn {α β : Type*} [Primcodable α] [Primcodable β] :
  ∀ {m : ℕ} (f : Fin m → α → β),(∀ i,Primrec (f i)) →
   Primrec (fun a=>List.ofFn fun i=>f i a)
 | 0,_,_=>by
  simpa [List.ofFn_zero] using (Primrec.const ([] : List β))
 | m + 1,f,hf=>by
  have htl:=primrec_list_ofFn (fun i : Fin m=>f i.succ) (fun i=>hf i.succ)
  exact (Primrec.list_cons.comp (hf 0) htl).of_eq fun a=>by
   rw [List.ofFn_succ]
lemma primrec_list_flatten_ofFn {α β : Type*} [Primcodable α] [Primcodable β] :
  ∀ {m : ℕ} (f : Fin m → α → List β),(∀ i,Primrec (f i)) →
   Primrec (fun a=>(List.ofFn fun i=>f i a).flatten)
 | 0,_,_=>by
  simpa [List.ofFn_zero] using (Primrec.const ([] : List β))
 | m + 1,f,hf=>by
  have htl:=primrec_list_flatten_ofFn (fun i : Fin m=>f i.succ) (fun i=>hf i.succ)
  exact (Primrec.list_append.comp (hf 0) htl).of_eq fun a=>by
   rw [List.ofFn_succ,List.flatten_cons]
lemma primrec_list_getD_int (idx : ℕ) : Primrec (fun L : List ℤ => L.getD idx 0):=by
 induction idx with
 | zero =>
  exact (Primrec.option_casesOn Primrec.list_head? (Primrec.const (0 : ℤ))
   (show Primrec₂ (fun (_ : List ℤ) (z : ℤ)=>z) from Primrec.snd)).of_eq fun L=>by
   cases L <;> rfl
 | succ k ih =>
  exact (ih.comp Primrec.list_tail).of_eq fun L=>by
   cases L <;> simp
lemma primrec_fin_sum_int {α : Type*} [Primcodable α] :
  ∀ {m : ℕ} (f : Fin m → α → ℤ),(∀ i,Primrec (f i)) →
   Primrec (fun a=>∑ i : Fin m,f i a)
 | 0,_,_=>by simpa using (Primrec.const (0 : ℤ))
 | m + 1,f,hf=>by
  have htl:=primrec_fin_sum_int (fun i : Fin m=>f i.succ) (fun i=>hf i.succ)
  exact (primrec₂_int_add.comp (hf 0) htl).of_eq fun a=>by
   rw [Fin.sum_univ_succ]
lemma primrec_mat_pow_entry (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
  Primrec (fun k : ℕ => (A ^ k) i j):=by
 let matToList (M : Matrix (Fin d) (Fin d) ℤ) : List ℤ :=
  (List.ofFn fun r : Fin d=>List.ofFn fun c : Fin d=>M r c).flatten
 have hgetD : ∀ (M : Matrix (Fin d) (Fin d) ℤ) (r c : Fin d),
   (matToList M).getD (d * r.1 + c.1) 0=M r c:=by
  intro M r c
  have hflat_len : ∀ (n : ℕ) (g : Fin n → List ℤ),
    (∀ x,(g x).length=d) →
    ∀ (a : Fin n) (b : Fin d),
     ((List.ofFn g).flatten).getD (d * a.1 + b.1) 0=(g a).getD b.1 0:=by
   intro n
   induction n with
   | zero=>intro _ _ a;exact Fin.elim0 a
   | succ n ihn =>
    intro g hg a b
    rw [List.ofFn_succ,List.flatten_cons]
    cases a using Fin.cases with
    | zero =>
     simp only [Fin.val_zero,mul_zero,zero_add,List.getD_eq_getElem?_getD]
     rw [List.getElem?_append_left (by rw [hg 0];exact b.2)]
    | succ a' =>
     simp only [Fin.val_succ,List.getD_eq_getElem?_getD]
     have hge : d ≤ d * (a'.1 + 1) + b.1:=by
      calc d=d * 1:=(mul_one d).symm
       _ ≤ d * (a'.1 + 1):=Nat.mul_le_mul_left d (Nat.succ_pos _)
       _ ≤ d * (a'.1 + 1) + b.1:=Nat.le_add_right _ _
     rw [List.getElem?_append_right (by rw [hg 0];exact hge),hg 0]
     have hsub : d * (a'.1 + 1) + b.1 - d=d * a'.1 + b.1:=by
      rw [mul_add,mul_one];omega
     rw [hsub]
     exact ihn (fun x=>g x.succ) (fun x=>hg x.succ) a' b
  have h1:=hflat_len d (fun r'=>List.ofFn fun c'=>M r' c') (fun _=>by simp) r c
  rw [h1,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
 let mulStep (L : List ℤ) : List ℤ :=
  (List.ofFn fun r : Fin d =>
   List.ofFn fun c : Fin d =>
    ∑ t : Fin d,A r t * L.getD (d * t.1 + c.1) 0).flatten
 have hstep_prim : Primrec mulStep :=
  primrec_list_flatten_ofFn
   (fun r (L : List ℤ)=>List.ofFn fun c : Fin d=>∑ t : Fin d,A r t * L.getD (d * t.1 + c.1) 0)
   (fun r=>primrec_list_ofFn
    (fun c (L : List ℤ)=>∑ t : Fin d,A r t * L.getD (d * t.1 + c.1) 0)
    (fun c=>primrec_fin_sum_int
     (fun t (L : List ℤ)=>A r t * L.getD (d * t.1 + c.1) 0)
     (fun t=>primrec₂_int_mul.comp (Primrec.const (A r t)) (primrec_list_getD_int (d * t.1 + c.1)))))
 have hstep_eq : ∀ M : Matrix (Fin d) (Fin d) ℤ,mulStep (matToList M)=matToList (A * M):=by
  intro M
  unfold mulStep matToList
  congr 1;apply congrArg List.ofFn;funext r;apply congrArg List.ofFn;funext c
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [hgetD M t c]
 have hiter_eq : ∀ k : ℕ,mulStep^[k] (matToList 1)=matToList (A ^ k):=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>rw [Function.iterate_succ_apply',ih,hstep_eq,pow_succ']
 have hiter_prim : Primrec (fun k : ℕ => matToList (A ^ k)) :=
  (Primrec.nat_iterate Primrec.id (Primrec.const (matToList 1))
   (show Primrec₂ (fun (_ : ℕ) (L : List ℤ)=>mulStep L) from hstep_prim.comp Primrec.snd)).of_eq
   fun k=>hiter_eq k
 exact ((primrec_list_getD_int (d * i.1 + j.1)).comp hiter_prim).of_eq fun k =>
  hgetD (A ^ k) i j
lemma primrec_mat12_pow_entry (A : Matrix (Fin 12) (Fin 12) ℤ) (i j : Fin 12) :
  Primrec (fun k : ℕ => (A ^ k) i j) :=
 primrec_mat_pow_entry 12 A i j
lemma primrec_mat12_mul_entry {f g : ℕ → Matrix (Fin 12) (Fin 12) ℤ}
  (hf : ∀ i j,Primrec (fun n=>f n i j)) (hg : ∀ i j,Primrec (fun n=>g n i j))
  (i j : Fin 12) : Primrec (fun n=>(f n * g n) i j):=by
 exact (primrec_fin_sum_int (fun t n=>f n i t * g n t j)
  (fun t=>primrec₂_int_mul.comp (hf i t) (hg t j))).of_eq fun n=>by
  simp [Matrix.mul_apply]
lemma primrec_encodeMatrix_toNat {D : ℕ} {M : ℕ → IntegralGL D}
  (hM : ∀ i j : Fin D,Primrec (fun n=>(M n).val i j)) :
  Primrec (fun n=>(encodeMatrix (M n)).map gammaToNat):=by
 have h1 : ∀ n,(encodeMatrix (M n)).map gammaToNat =
   (List.ofFn fun i : Fin D =>
    (List.ofFn fun j : Fin D=>(encodeInt ((M n).val i j)).map gammaToNat).flatten).flatten:=by
  intro n
  simp only [encodeMatrix,List.map_flatten,List.map_ofFn,Function.comp_def]
 exact (primrec_list_flatten_ofFn
  (fun i n=>(List.ofFn fun j : Fin D=>(encodeInt ((M n).val i j)).map gammaToNat).flatten)
  (fun i=>primrec_list_flatten_ofFn
   (fun j n=>(encodeInt ((M n).val i j)).map gammaToNat)
   (fun j=>primrec_encodeInt_toNat_int.comp (hM i j)))).of_eq fun n=>(h1 n).symm
theorem disproof_mo_328165 : ¬ (type_of% @OMA.S_mo_328165.main):=by
 rintro ⟨machine,answer,hspec⟩
 obtain ⟨rules,τ,Nnat,hdisj,hτ,hN_prim,hN_gt,hundec⟩:=exists_undecidable_prog_rules
 apply hundec
 set k:=2 * rules.length + 3
 have hk : 0 < k:=by omega
 set D:=12 * k
 let xSeq : ℕ → IntegralGL 12:=fun n =>
  genB_GL ^ ((Nnat n : ℤ) - (τ : ℤ)) * genE_GL * genB_GL ^ ((τ : ℤ) - (Nnat n : ℤ))
 have hxG : ∀ n,xSeq n ∈ subgroupG:=fun n=>by
  have hb : genB_GL ∈ subgroupG:=Subgroup.subset_closure (Set.mem_image_of_mem _ (by simp))
  have he : genE_GL ∈ subgroupG:=Subgroup.subset_closure (Set.mem_image_of_mem _ (by simp))
  exact mul_mem (mul_mem (zpow_mem hb _) he) (zpow_mem hb _)
 let C : IntegralGL 12:=tupleGL rules τ (xSeq 0) ⟨0,by omega⟩
 have hC_const : ∀ n,tupleGL rules τ (xSeq n) ⟨0,by omega⟩=C:=fun n=>by
  simp [C,tupleGL]
 let BSeq : ℕ → Fin k → IntegralGL 12:=fun n j=>tupleGL rules τ (xSeq n) ⟨j.1 + 1,by omega⟩
 let P : IntegralGL D:=blockP hk C
 let QSeq : ℕ → IntegralGL D:=fun n=>blockDiag (BSeq n)
 have hd_prim : Primrec (fun n=>Nnat n - τ) :=
  Primrec.nat_sub.comp hN_prim (Primrec.const τ)
 have hx_entries : ∀ i j : Fin 12,Primrec (fun n=>(xSeq n).val i j):=by
  have hpow_pos : ∀ i j : Fin 12,Primrec (fun n=>((genB_GL ^ (Nnat n - τ)).val) i j):=fun i j=>by
   have h1 : ∀ n,(genB_GL ^ (Nnat n - τ)).val i j=(genB_GL.val ^ (Nnat n - τ)) i j:=fun n=>by
    rw [Units.val_pow_eq_pow_val]
   exact ((primrec_mat12_pow_entry genB_GL.val i j).comp hd_prim).of_eq fun n=>(h1 n).symm
  have hpow_neg : ∀ i j : Fin 12,Primrec (fun n=>(((genB_GL⁻¹) ^ (Nnat n - τ)).val) i j):=fun i j=>by
   have h1 : ∀ n,((genB_GL⁻¹) ^ (Nnat n - τ)).val i j=((genB_GL⁻¹).val ^ (Nnat n - τ)) i j:=fun n=>by
    rw [Units.val_pow_eq_pow_val]
   exact ((primrec_mat12_pow_entry (genB_GL⁻¹).val i j).comp hd_prim).of_eq fun n=>(h1 n).symm
  have hx_eq : ∀ n,(xSeq n).val =
    (genB_GL ^ (Nnat n - τ)).val * genE_GL.val * ((genB_GL⁻¹) ^ (Nnat n - τ)).val:=fun n=>by
   have hgt:=hN_gt n
   have h1 : genB_GL ^ ((Nnat n : ℤ) - (τ : ℤ))=genB_GL ^ (Nnat n - τ):=by
    rw [← zpow_natCast];congr 1;omega
   have h2 : genB_GL ^ ((τ : ℤ) - (Nnat n : ℤ))=(genB_GL⁻¹) ^ (Nnat n - τ):=by
    rw [← zpow_natCast,inv_zpow,← zpow_neg];congr 1;omega
   simp only [xSeq,h1,h2,Units.val_mul]
  intro i j
  have h12:=primrec_mat12_mul_entry hpow_pos (fun r c=>Primrec.const (genE_GL.val r c))
  exact (primrec_mat12_mul_entry h12 hpow_neg i j).of_eq fun n=>by rw [hx_eq n]
 have hxinv_entries : ∀ i j : Fin 12,Primrec (fun n=>((xSeq n)⁻¹).val i j):=by
  have hpow_pos : ∀ i j : Fin 12,Primrec (fun n=>((genB_GL ^ (Nnat n - τ)).val) i j):=fun i j=>by
   have h1 : ∀ n,(genB_GL ^ (Nnat n - τ)).val i j=(genB_GL.val ^ (Nnat n - τ)) i j:=fun n=>by
    rw [Units.val_pow_eq_pow_val]
   exact ((primrec_mat12_pow_entry genB_GL.val i j).comp hd_prim).of_eq fun n=>(h1 n).symm
  have hpow_neg : ∀ i j : Fin 12,Primrec (fun n=>(((genB_GL⁻¹) ^ (Nnat n - τ)).val) i j):=fun i j=>by
   have h1 : ∀ n,((genB_GL⁻¹) ^ (Nnat n - τ)).val i j=((genB_GL⁻¹).val ^ (Nnat n - τ)) i j:=fun n=>by
    rw [Units.val_pow_eq_pow_val]
   exact ((primrec_mat12_pow_entry (genB_GL⁻¹).val i j).comp hd_prim).of_eq fun n=>(h1 n).symm
  have hxinv_eq : ∀ n,((xSeq n)⁻¹).val =
    (genB_GL ^ (Nnat n - τ)).val * (genE_GL⁻¹).val * ((genB_GL⁻¹) ^ (Nnat n - τ)).val:=fun n=>by
   have hgt:=hN_gt n
   have h1 : genB_GL ^ ((Nnat n : ℤ) - (τ : ℤ))=genB_GL ^ (Nnat n - τ):=by
    rw [← zpow_natCast];congr 1;omega
   have h2 : genB_GL ^ ((τ : ℤ) - (Nnat n : ℤ))=(genB_GL⁻¹) ^ (Nnat n - τ):=by
    rw [← zpow_natCast,inv_zpow,← zpow_neg];congr 1;omega
   have hinv : (xSeq n)⁻¹ = genB_GL ^ (Nnat n - τ) * genE_GL⁻¹ * (genB_GL⁻¹) ^ (Nnat n - τ):=by
    simp only [xSeq,h1,h2,mul_inv_rev,inv_pow,inv_inv,mul_assoc]
   rw [hinv];simp only [Units.val_mul]
  intro i j
  have h12:=primrec_mat12_mul_entry hpow_pos (fun r c=>Primrec.const ((genE_GL⁻¹).val r c))
  exact (primrec_mat12_mul_entry h12 hpow_neg i j).of_eq fun n=>by rw [hxinv_eq n]
 have hQ_entries : ∀ r c : Fin D,Primrec (fun n=>(QSeq n).val r c):=by
  intro r c
  by_cases hrc : r.1 / 12=c.1 / 12
  ·by_cases hlast : r.1 / 12 + 1=k
   ·
    have h12:=primrec_mat12_mul_entry hx_entries (fun a b=>Primrec.const (genU_GL.val a b))
    have h123:=primrec_mat12_mul_entry h12 hxinv_entries
     ⟨r.1 % 12,Nat.mod_lt _ (by decide)⟩ ⟨c.1 % 12,Nat.mod_lt _ (by decide)⟩
    refine h123.of_eq fun n => ?_
    simp only [QSeq,blockDiag,blockDiagMat,Matrix.of_apply,hrc,↓reduceIte,BSeq,tupleGL,
     show ¬ (c.1 / 12 + 1 < 2 * rules.length + 2) by dsimp [k] at hlast;omega,
     show c.1 / 12 + 1 ≠ 2 * rules.length + 2 by dsimp [k] at hlast;omega,
     ↓reduceDIte,Units.val_mul]
   ·
    refine (Primrec.const ((QSeq 0).val r c)).of_eq fun n => ?_
    simp only [QSeq,blockDiag,blockDiagMat,Matrix.of_apply,hrc,↓reduceIte,BSeq,tupleGL]
    split_ifs with h1 h2
    ·rfl
    ·rfl
    ·have hrl : r.1 / 12 < k:=by have:=r.2;dsimp [D] at this;omega
     dsimp [k] at hrl hlast;omega
  ·refine (Primrec.const (0 : ℤ)).of_eq fun n => ?_
   simp [QSeq,blockDiag,blockDiagMat,hrc]
 let wordFn : ℕ → List Alphabet:=fun n=>encodeNat D ++ encodeMatrix P ++ encodeMatrix (QSeq n)
 have hword_prim : Primrec (fun n=>(wordFn n).map gammaToNat):=by
  have hconst : Primrec (fun _ : ℕ => (encodeNat D ++ encodeMatrix P).map gammaToNat) :=
   Primrec.const _
  exact (Primrec.list_append.comp hconst (primrec_encodeMatrix_toNat hQ_entries)).of_eq fun n=>by
   simp [wordFn,List.map_append]
 let ansFn : ℕ → Bool:=fun n=>answer D P (QSeq n)
 have hans_comp : Computable ansFn :=
  tm2_decider_computable machine wordFn hword_prim ansFn (fun n=>(hspec D P (QSeq n)).2)
 have hiff : ∀ n : ℕ,(!(ansFn n))=true ↔ ProgEquiv rules (Nnat n : ℤ) (τ : ℤ):=by
  intro n
  have h1 : ansFn n=true ↔ GeneratesFreeGroup P (QSeq n):=(hspec D P (QSeq n)).1
  have h2 : GeneratesFreeGroup P (QSeq n) ↔ xSeq n ∉ subgroupH rules τ := by
   have:=generatesFreeGroup_blockPQ_iff hdisj hτ (hxG n)
   simpa only [P,QSeq,BSeq,hC_const n] using this
  have h3 : xSeq n ∈ subgroupH rules τ ↔ ProgEquiv rules (Nnat n : ℤ) (τ : ℤ) :=
   conjE_mem_subgroupH_iff hdisj hτ (Nnat n : ℤ)
  cases h : ansFn n <;> simp_all
 have hnot_comp : Computable (fun n => !(ansFn n)) :=
  Primrec.not.to_comp.comp hans_comp
 refine ⟨fun n=>decidable_of_iff ((!(ansFn n))=true) (hiff n),hnot_comp.of_eq fun n => ?_⟩
 by_cases hp : ProgEquiv rules (Nnat n : ℤ) (τ : ℤ)
 ·have ht : (!(ansFn n))=true:=(hiff n).mpr hp
  simp [hp,ht]
 ·have hf : (!(ansFn n))=false:=by
   cases h : !(ansFn n)
   ·rfl
   ·exact (hp ((hiff n).mp h)).elim
  simp [hp,hf]
end Mo328165
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328165.main) :=
 Mo328165.disproof_mo_328165
