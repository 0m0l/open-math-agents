import OMAStatements.S_mo_107357
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.Reduce
import Mathlib.Computability.StateTransition
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.MinMax
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

-- Problem: mo-107357
-- Credit: @apullin

-- Construction and reused Lean lemmas adapted from Kegel, Li, and Ren,
-- Small undecidable groups and unrecognizable 4-manifolds, arXiv:2609.10461v1, Proposition 2.3.
-- Lean source: https://github.com/32805433/Adian-Rabin (MIT).
-- Uses only the first HNN compression and checks the Borisov test in its semantic model.

/-
MIT License

Copyright (c) 2026 Qiuyu Ren

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- GroupUndecidability.Machine.FixedTuringMachine
section
namespace UU

open Turing
open Encodable Denumerable

def fixUE (n:ℕ):Part ℕ :=
  Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code n) 0

theorem fixUEP:Partrec fixUE :=
  Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp Computable.id)
    (Computable.const 0)

theorem exiFUC :
    ∃ c:ToPartrec.Code, ∀ n,
      (c.eval [n]).Dom ↔ (fixUE n).Dom:=by
  obtain ⟨c, hc⟩:=ToPartrec.Code.exists_code
    (Nat.Partrec'.part_iff₁.mpr fixUEP)
  refine ⟨c, fun n=>?_⟩
  have h:=hc (n ::ᵥ List.Vector.nil)
  have hv:(n ::ᵥ List.Vector.nil).1 = [n]:=by rfl
  rw [hv] at h
  simpa using congrArg Part.Dom h

namespace FM

abbrev State:=PartrecToTM2.Λ'
abbrev Sym:=PartrecToTM2.Γ'
abbrev Stack:=PartrecToTM2.K'

instance:Fintype PartrecToTM2.K' where
  elems:={.main, .rev, .aux, .stack}
  complete k:=by cases k <;> simp

noncomputable instance symP:Primcodable Sym :=
  Primcodable.ofEquiv (Fin (Fintype.card Sym)) (Fintype.equivFin Sym)

theorem tm2EDI (c:ToPartrec.Code) (n:ℕ) :
    letI:Inhabited State :=
      ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
    (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
      (PartrecToTM2.trList [n])).Dom ↔
      (c.eval [n]).Dom:=by
  let:Inhabited State :=
    ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  have hinit :
      TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [n]) =
        PartrecToTM2.init c [n]:=by
    unfold TM2.init PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  unfold TM2.eval
  rw [hinit, PartrecToTM2.tr_eval]
  rfl

abbrev TapS :=
  TM2to1.Γ' Stack (fun _:Stack=>Sym)

abbrev StaC:=Stack → Option Sym

noncomputable instance staCP:Primcodable StaC :=
  Primcodable.ofEquiv (Fin (Fintype.card StaC)) (Fintype.equivFin StaC)

noncomputable instance tapSP:Primcodable TapS:=by
  change Primcodable (Bool × StaC)
  infer_instance

abbrev OneTS :=
  TM2to1.Λ' Stack (fun _:Stack=>Sym) State (Option Sym)

def oneTP :
    OneTS → TM1.Stmt TapS OneTS (Option Sym) :=
  TM2to1.tr PartrecToTM2.tr

abbrev PosS:=TM1to0.Λ' oneTP

abbrev staI (c:ToPartrec.Code):Inhabited State :=
  ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩

abbrev oneTSI (c:ToPartrec.Code):Inhabited OneTS :=
  @TM2to1.Λ'.inhabited Stack (fun _:Stack=>Sym) State
    (Option Sym) (staI c)

abbrev posSI (c:ToPartrec.Code):Inhabited PosS :=
  @TM1to0.instInhabitedΛ' TapS OneTS
    (oneTSI c) (Option Sym) inferInstance oneTP

def posM (c:ToPartrec.Code) :
    @TM0.Machine TapS PosS (posSI c) :=
  @TM1to0.tr TapS OneTS (oneTSI c)
    (Option Sym) inferInstance oneTP

def posI (n:ℕ):List TapS :=
  TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])

private theorem trNum_bit (b:Bool) (n:Num)
    (h:b = true ∨ n ≠ 0) :
    PartrecToTM2.trNum (Num.bit b n) =
      (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) ::
        PartrecToTM2.trNum n:=by
  cases b
  · simp only [Bool.false_eq_true, false_or] at h
    cases n with
    | zero=>exact (h rfl).elim
    | pos p=>rfl
  · cases n <;> rfl

private theorem trNB (b:Bool) (n:ℕ)
    (h:b = true ∨ n ≠ 0) :
    PartrecToTM2.trNat (Nat.bit b n) =
      (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) ::
        PartrecToTM2.trNat n:=by
  unfold PartrecToTM2.trNat
  change PartrecToTM2.trNum (Num.ofNat' (Nat.bit b n)) =
    _ :: PartrecToTM2.trNum (Num.ofNat' n)
  rw [Num.ofNat'_bit]
  exact trNum_bit b n <| h.imp_right fun hn hcast=>hn <| by
    simpa using congrArg (fun x:Num=>(x:ℕ)) hcast

theorem trNC:Computable PartrecToTM2.trNat:=by
  let g:Unit → List (List Sym) → Option (List Sym):=fun _ ih =>
    ih.length.casesOn (some []) fun k =>
      some ((if (k + 1).bodd then PartrecToTM2.Γ'.bit1
        else PartrecToTM2.Γ'.bit0) :: ih.getI (k + 1).div2)
  have hsym:Computable₂ fun (_:Unit × List (List Sym)) (k:ℕ) =>
      if (k + 1).bodd then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0:=by
    unfold Computable₂
    exact (Computable.cond
      (Computable.nat_bodd.comp (Computable.succ.comp
        (Computable.snd:Computable (fun p :
          (Unit × List (List Sym)) × ℕ=>p.2))))
      (Computable.const PartrecToTM2.Γ'.bit1)
      (Computable.const PartrecToTM2.Γ'.bit0)).of_eq fun p=>by
        simp only [Nat.add_one, Nat.bodd_succ]
        cases p.2.bodd <;> rfl
  have hget:Computable₂ fun (p:Unit × List (List Sym)) (k:ℕ) =>
      p.2.getI (k + 1).div2 :=
    (Primrec.list_getI.to_comp.comp
      (Computable.snd.comp Computable.fst)
      (Computable.nat_div2.comp (Computable.succ.comp Computable.snd))).to₂
  have htail:Computable₂ fun (p:Unit × List (List Sym)) (k:ℕ) =>
      some ((if (k + 1).bodd then PartrecToTM2.Γ'.bit1
        else PartrecToTM2.Γ'.bit0) ::
          p.2.getI (k + 1).div2) :=
    Computable.option_some.comp₂ (Computable.list_cons.comp₂ hsym hget)
  have hg:Computable₂ g:=by
    unfold Computable₂
    dsimp only [g]
    apply Computable.nat_casesOn
    · exact Computable.list_length.comp Computable.snd
    · exact Computable.const (some [])
    · exact htail
  have hrec:=Computable.nat_strong_rec
    (fun _ n=>PartrecToTM2.trNat n) hg
  have hspec:∀ (_:Unit) n,
      g Unit.unit ((List.range n).map PartrecToTM2.trNat) =
        some (PartrecToTM2.trNat n):=by
    intro _ n
    cases n with
    | zero=>simp [g, PartrecToTM2.trNat_zero]
    | succ n =>
      have hlt:(n + 1).div2 < n + 1 :=
        Nat.div_lt_self (by omega) (by decide)
      have hb:(n + 1).bodd = true ∨ (n + 1).div2 ≠ 0:=by
        by_cases hzero:(n + 1).div2 = 0
        · left
          have hn:n = 0:=by
            rw [Nat.div2_val] at hzero
            omega
          subst n
          rfl
        · exact Or.inr hzero
      simp only [g, List.length_map, List.length_range]
      rw [List.getI_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hlt]
      simp only [Option.map_some, Option.getD_some]
      rw [← trNB (n + 1).bodd (n + 1).div2 hb,
        Nat.bit_bodd_div2]
  exact (hrec hspec).comp (Computable.const Unit.unit) Computable.id

theorem trSC :
    Computable fun n=>PartrecToTM2.trList [n] :=
  (Computable.list_append.comp trNC
    (Computable.const [PartrecToTM2.Γ'.cons])).of_eq fun n=>by
      simp

theorem trIMC :
    Computable (fun L:List Sym =>
      @TM2to1.trInit Stack (fun _:Stack=>Sym)
        inferInstance PartrecToTM2.K'.main L):=by
  let putMain:Sym → TapS:=fun a =>
    (false, Function.update (fun _:Stack=>none)
      PartrecToTM2.K'.main (some a))
  have hputMain:Computable putMain :=
    (Primrec.dom_finite putMain).to_comp
  have hencoded:Computable fun L:List Sym =>
      L.reverse.map putMain :=
    (Primrec.list_map Primrec.id
      ((Primrec.dom_finite putMain).comp₂ Primrec₂.right)).to_comp.comp
        Computable.list_reverse
  have hhead:Computable fun L:List Sym =>
      (L.reverse.map putMain).headI.2 :=
    Computable.snd.comp (Primrec.list_headI.to_comp.comp hencoded)
  have hfirst:Computable fun L:List Sym =>
      (true, (L.reverse.map putMain).headI.2) :=
    (Computable.const true).pair hhead
  have htail:Computable fun L:List Sym =>
      (L.reverse.map putMain).tail :=
    Primrec.list_tail.to_comp.comp hencoded
  exact (Computable.list_cons.comp hfirst htail).of_eq fun L=>by
    rfl

theorem posIC:Computable posI :=
  trIMC.comp trSC

theorem posIEC :
    Computable fun p:Nat.Partrec.Code=>posI (Encodable.encode p) :=
  posIC.comp Computable.encode

theorem posEDI (c:ToPartrec.Code) (n:ℕ) :
    @Part.Dom (ListBlank TapS)
      (@TM0.eval TapS PosS (posSI c) inferInstance
        (posM c) (posI n)) ↔ (c.eval [n]).Dom:=by
  let:Inhabited State:=staI c
  let:Inhabited OneTS:=oneTSI c
  let:Inhabited PosS:=posSI c
  rw [posM, TM1to0.tr_eval]
  exact (TM2to1.tr_eval_dom PartrecToTM2.tr
    PartrecToTM2.K'.main (PartrecToTM2.trList [n])).trans
      (tm2EDI c n)

noncomputable def oneTS (c:ToPartrec.Code):Finset OneTS :=
  letI:Inhabited State:=staI c
  TM2to1.trSupp PartrecToTM2.tr <|
    PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt

theorem oneTPS (c:ToPartrec.Code) :
    @TM1.Supports TapS OneTS (Option Sym)
      (oneTSI c) oneTP (oneTS c):=by
  let:Inhabited State:=staI c
  let:Inhabited OneTS:=oneTSI c
  apply TM2to1.tr_supports
  exact PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt

theorem posHNC (c:ToPartrec.Code)
    (hc:∀ n, (c.eval [n]).Dom ↔ (fixUE n).Dom) :
    ¬ ComputablePred fun input:List TapS =>
      (@TM0.eval TapS PosS (posSI c) inferInstance
        (posM c) input).Dom:=by
  intro hhalting
  have hencoded:ComputablePred fun p:Nat.Partrec.Code =>
      (@TM0.eval TapS PosS (posSI c) inferInstance
        (posM c) (posI (Encodable.encode p))).Dom :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun p=>posI (Encodable.encode p), posIEC,
        fun _=>Iff.rfl⟩ hhalting
  apply ComputablePred.halting_problem 0
  exact hencoded.of_eq fun p=>by
    rw [posEDI, hc]
    simp [fixUE]

theorem oneTHNC (c:ToPartrec.Code)
    (hc:∀ n, (c.eval [n]).Dom ↔ (fixUE n).Dom) :
    ¬ ComputablePred fun input:List TapS =>
      (@TM1.eval TapS OneTS (Option Sym)
        (oneTSI c) inferInstance inferInstance
        oneTP input).Dom:=by
  intro hhalting
  apply posHNC c hc
  exact hhalting.of_eq fun input=>by
    let:Inhabited OneTS:=oneTSI c
    let:Inhabited PosS:=posSI c
    rw [posM, TM1to0.tr_eval]

end FM

end UU
end

-- GroupUndecidability.Machine.TM1BinaryAdapter
section
namespace UU

open Turing

namespace TR

variable {Gamma Q:Type*} [Inhabited Gamma] [Inhabited Q]

abbrev supI (M:TM0.Machine Gamma Q) (S:Finset Q)
    (hS:TM0.Supports M (S:Set Q)):Inhabited S :=
  ⟨⟨default, hS.1⟩⟩

noncomputable def lifS (M:TM0.Machine Gamma Q) (S:Finset Q)
    (hS:TM0.Supports M (S:Set Q)) (q:Q):S:=by
  classical
  letI:Inhabited S:=supI M S hS
  exact if hq:q ∈ S then ⟨q, hq⟩ else default

omit [Inhabited Gamma] in
@[simp]
theorem lifSC (M:TM0.Machine Gamma Q) (S:Finset Q)
    (hS:TM0.Supports M (S:Set Q)) {q:Q} (hq:q ∈ S) :
    (lifS M S hS q:Q) = q:=by
  classical
  simp [lifS, hq]

noncomputable def mac (M:TM0.Machine Gamma Q) (S:Finset Q)
    (hS:TM0.Supports M (S:Set Q)) :
    @TM0.Machine Gamma S (supI M S hS) :=
  fun q a=>(M q.1 a).map fun (q', stmt) =>
    (lifS M S hS q', stmt)

def incC (S:Finset Q):TM0.Cfg Gamma S → TM0.Cfg Gamma Q
  | ⟨q, tape⟩=>⟨q.1, tape⟩

theorem steM (M:TM0.Machine Gamma Q) (S:Finset Q)
    (hS:TM0.Supports M (S:Set Q)) (c:TM0.Cfg Gamma S) :
    Option.map (incC S)
        (@TM0.step Gamma S (supI M S hS) inferInstance
          (mac M S hS) c) =
      TM0.step M (incC S c):=by
  classical
  rcases c with ⟨q, tape⟩
  simp only [TM0.step, incC]
  cases h:M q.1 tape.head with
  | none=>simp [mac, h]
  | some cmd =>
      rcases cmd with ⟨q', stmt⟩
      have hq':q' ∈ S:=hS.2 h q.2
      cases stmt <;>
        simp [mac, h, incC, lifSC M S hS hq']

theorem res (M:TM0.Machine Gamma Q) (S:Finset Q)
    (hS:TM0.Supports M (S:Set Q)) :
    StateTransition.Respects
      (@TM0.step Gamma S (supI M S hS) inferInstance
        (mac M S hS))
      (TM0.step M)
      (fun c d=>incC S c = d):=by
  rw [StateTransition.fun_respects]
  intro c
  cases h:@TM0.step Gamma S (supI M S hS) inferInstance
      (mac M S hS) c with
  | none =>
      have hm:=steM M S hS c
      simp [h] at hm
      exact hm.symm
  | some d =>
      have hm:=steM M S hS c
      rw [h] at hm
      exact Relation.TransGen.single (by simpa using hm.symm)

theorem iniI (M:TM0.Machine Gamma Q) (S:Finset Q)
    (hS:TM0.Supports M (S:Set Q)) (input:List Gamma) :
    incC S
        (@TM0.init Gamma S (supI M S hS) inferInstance input) =
      TM0.init input:=rfl

theorem evaDI (M:TM0.Machine Gamma Q) (S:Finset Q)
    (hS:TM0.Supports M (S:Set Q)) (input:List Gamma) :
    (@TM0.eval Gamma S (supI M S hS) inferInstance
        (mac M S hS) input).Dom ↔
      (TM0.eval M input).Dom:=by
  unfold TM0.eval
  simpa using (StateTransition.tr_eval_dom (res M S hS)
    (iniI M S hS input)).symm

end TR

end UU

namespace UU

open Turing

namespace TA

variable {Γ Λ σ:Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]

structure Code (Γ:Type*) [Inhabited Γ] where
  width:ℕ
  enc:Γ → List.Vector Bool width
  dec:List.Vector Bool width → Γ
  enc_blank:enc default = List.Vector.replicate width false
  dec_enc:∀ a, dec (enc a) = a

theorem exists_code (Γ:Type*) [Inhabited Γ] [Finite Γ]:Nonempty (Code Γ):=by
  obtain ⟨n, enc, dec, hblank, hinv⟩:=TM1to1.exists_enc_dec (Γ:=Γ)
  exact ⟨⟨n, enc, dec, hblank, hinv⟩⟩

noncomputable def canC (Γ:Type*) [Inhabited Γ] [Finite Γ]:Code Γ :=
  Classical.choice (exists_code Γ)

def pro (B:Code Γ) (M:Λ → TM1.Stmt Γ Λ σ) :
    TM1to1.Λ' Γ Λ σ → TM1.Stmt Bool (TM1to1.Λ' Γ Λ σ) σ :=
  TM1to1.tr B.enc B.dec M

def mac (B:Code Γ) (M:Λ → TM1.Stmt Γ Λ σ) :
    TM0.Machine Bool (TM1to0.Λ' (pro B M)) :=
  TM1to0.tr (pro B M)

def encI (B:Code Γ) (input:List Γ):List Bool :=
  input.flatMap fun a=>(B.enc a).toList

theorem encIC [Primcodable Γ] [Finite Γ] (B:Code Γ) :
    Computable (encI B) :=
  (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite (fun a:Γ=>(B.enc a).toList)).comp₂
      Primrec₂.right)).to_comp

private theorem trCI (B:Code Γ) (input:List Γ) :
    TM1to1.trCfg B.enc B.enc_blank (TM1.init input:TM1.Cfg Γ Λ σ) =
      TM1.init (encI B input):=by
  simp [TM1to1.trCfg, TM1.init, TM1to1.trTape, TM1to1.trTape',
    Turing.Tape.mk₁, Turing.Tape.mk₂, encI]
  rfl

theorem proEDI (B:Code Γ) (M:Λ → TM1.Stmt Γ Λ σ)
    (input:List Γ) :
    (TM1.eval (pro B M) (encI B input)).Dom ↔
      (TM1.eval M input).Dom:=by
  unfold TM1.eval
  simpa [pro, trCI (Λ:=Λ) (σ:=σ) B input] using
    StateTransition.tr_eval_dom
      (TM1to1.tr_respects (enc:=B.enc) B.dec M
        (enc0:=B.enc_blank) B.dec_enc)
      (show TM1to1.trCfg B.enc B.enc_blank
          (TM1.init input:TM1.Cfg Γ Λ σ) =
          TM1.init (encI B input) from
            trCI (Λ:=Λ) (σ:=σ) B input)

theorem evaDI (B:Code Γ) (M:Λ → TM1.Stmt Γ Λ σ)
    (input:List Γ) :
    (TM0.eval (mac B M) (encI B input)).Dom ↔
      (TM1.eval M input).Dom:=by
  rw [mac, TM1to0.tr_eval]
  exact proEDI B M input

noncomputable def sup [Fintype Γ] [Fintype σ]
    (B:Code Γ) (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ) :
    Finset (TM1to0.Λ' (pro B M)) :=
  TM1to0.trStmts (pro B M) (TM1to1.trSupp M S)

theorem macS [Fintype Γ] [Fintype σ]
    (B:Code Γ) (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ)
    (hS:TM1.Supports M S) :
    TM0.Supports (mac B M) (sup B M S:Set _):=by
  apply TM1to0.tr_supports
  exact TM1to1.tr_supports B.enc B.dec M hS

noncomputable def finSI [Fintype Γ] [Fintype σ]
    (B:Code Γ) (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ)
    (hS:TM1.Supports M S):Inhabited (sup B M S) :=
  TR.supI (mac B M) (sup B M S)
    (macS B M S hS)

noncomputable def finM [Fintype Γ] [Fintype σ]
    (B:Code Γ) (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ)
    (hS:TM1.Supports M S) :
    @TM0.Machine Bool (sup B M S) (finSI B M S hS) :=
  TR.mac (mac B M) (sup B M S)
    (macS B M S hS)

theorem finEDI [Fintype Γ] [Fintype σ]
    (B:Code Γ) (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ)
    (hS:TM1.Supports M S) (input:List Γ) :
    (@TM0.eval Bool (sup B M S) (finSI B M S hS)
        inferInstance (finM B M S hS) (encI B input)).Dom ↔
      (TM1.eval M input).Dom :=
  (TR.evaDI
    (mac B M) (sup B M S) (macS B M S hS)
    (encI B input)).trans (evaDI B M input)

end TA

end UU
end

-- GroupUndecidability.Presentation
section
namespace UU

abbrev SigG (n:ℕ):=Fin n × Bool

abbrev Word (n:ℕ):=List (SigG n)

namespace Word

def gen1 (i:Fin n):Word n :=
  [(i, true)]

def inverse (w:Word n):Word n :=
  (w.reverse.map fun x=>(x.1, !x.2))

def mul (u v:Word n):Word n :=
  u ++ v

def product (ws:List (Word n)):Word n :=
  ws.flatten

def pow (w:Word n) (k:ℕ):Word n :=
  (List.replicate k w).flatten

def subP (s₁ s₂:Word n) (w:List (Fin 2)):Word n :=
  w.flatMap fun i=>if i = 0 then s₁ else s₂

def substitute {A:Type*} (s:A → Word n) (w:List (A × Bool)):Word n :=
  w.flatMap fun x=>if x.2 then s x.1 else inverse (s x.1)

def relation (lhs rhs:Word n):Word n :=
  mul lhs (inverse rhs)

def commutator (u v:Word n):Word n :=
  mul (inverse u) (mul (inverse v) (mul u v))

def eval {G:Type*} [Group G] (x:Fin n → G) (w:Word n):G :=
  FreeGroup.lift x (FreeGroup.mk w)

@[simp]
theorem evaG {G:Type*} [Group G]
    (x:Fin n → G) (i:Fin n) :
    eval x (gen1 i) = x i:=by
  simp [eval, gen1]

@[simp]
theorem evaM {G:Type*} [Group G]
    (x:Fin n → G) (u v:Word n) :
    eval x (mul u v) = eval x u * eval x v :=
  map_mul (FreeGroup.lift x) (FreeGroup.mk u) (FreeGroup.mk v)

@[simp]
theorem evaA {G:Type*} [Group G]
    (x:Fin n → G) (u v:Word n) :
    eval x (u ++ v) = eval x u * eval x v :=
  evaM x u v

theorem mkI (w:Word n) :
    FreeGroup.mk (inverse w) = (FreeGroup.mk w)⁻¹:=by
  rw [FreeGroup.inv_mk]
  simp only [inverse, FreeGroup.invRev, List.map_reverse]

@[simp]
theorem evaI {G:Type*} [Group G]
    (x:Fin n → G) (w:Word n) :
    eval x (inverse w) = (eval x w)⁻¹:=by
  rw [eval, mkI]
  exact map_inv (FreeGroup.lift x) (FreeGroup.mk w)

@[simp]
theorem eval_pow {G:Type*} [Group G]
    (x:Fin n → G) (w:Word n) (k:ℕ) :
    eval x (pow w k) = eval x w ^ k:=by
  rw [eval, pow, ← FreeGroup.pow_mk]
  exact map_pow (FreeGroup.lift x) (FreeGroup.mk w) k

@[simp]
theorem evaP1 {G:Type*} [Group G]
    (x:Fin n → G) (ws:List (Word n)) :
    eval x (product ws) = (ws.map (eval x)).prod:=by
  induction ws with
  | nil=>rfl
  | cons w ws ih =>
      change eval x (mul w (product ws)) = _
      simp [ih]

theorem mapE1 {G H:Type*} [Group G] [Group H]
    (f:G →* H) (x:Fin n → G) (w:Word n) :
    f (eval x w) = eval (f ∘ x) w:=by
  change (f.comp (FreeGroup.lift x)) (FreeGroup.mk w) =
    (FreeGroup.lift (f ∘ x)) (FreeGroup.mk w)
  congr 1
  apply FreeGroup.ext_hom
  intro i
  simp [Function.comp_def]

@[simp]
theorem evaSP {G:Type*} [Group G]
    (x:Fin n → G) (s₁ s₂:Word n) (w:List (Fin 2)) :
    eval x (subP s₁ s₂ w) =
      (w.map fun i=>if i = 0 then eval x s₁ else eval x s₂).prod:=by
  induction w with
  | nil=>rfl
  | cons i w ih =>
      change eval x
          ((if i = 0 then s₁ else s₂) ++ subP s₁ s₂ w) =
        (if i = 0 then eval x s₁ else eval x s₂) *
          (w.map fun j=>if j = 0 then eval x s₁ else eval x s₂).prod
      rw [evaA, ih]
      split <;> rfl

@[simp]
theorem evaS {G:Type*} [Group G]
    (x:Fin k → G) (s:Fin n → Word k) (w:Word n) :
    eval x (substitute s w) = eval (fun i=>eval x (s i)) w:=by
  induction w with
  | nil=>rfl
  | cons a w ih =>
      rcases a with ⟨i, sign⟩
      change eval x
          (mul (if sign then s i else inverse (s i)) (substitute s w)) =
        eval (fun i=>eval x (s i)) ([(i, sign)] ++ w)
      rw [evaM, ih]
      cases sign
      · simp only [Bool.false_eq_true, if_false]
        rw [evaI]
        simp [eval, FreeGroup.lift_mk]
      · simp only [if_true]
        simp [eval, FreeGroup.lift_mk]

@[simp]
theorem evaR {G:Type*} [Group G]
    (x:Fin n → G) (lhs rhs:Word n) :
    eval x (relation lhs rhs) = eval x lhs * (eval x rhs)⁻¹:=by
  simp [relation]

theorem evaREOI {G:Type*} [Group G]
    (x:Fin n → G) (lhs rhs:Word n) :
    eval x (relation lhs rhs) = 1 ↔ eval x lhs = eval x rhs:=by
  rw [evaR]
  exact mul_inv_eq_one

@[simp]
theorem evaC {G:Type*} [Group G]
    (x:Fin n → G) (u v:Word n) :
    eval x (commutator u v) =
      (eval x u)⁻¹ * (eval x v)⁻¹ * eval x u * eval x v:=by
  simp [commutator, mul_assoc]

end Word

structure FP (n m:ℕ) where
  relator:Fin m → Word n

namespace FP

def relS (P:FP n m):Set (FreeGroup (Fin n)) :=
  Set.range fun i=>FreeGroup.mk (P.relator i)

abbrev Group (P:FP n m) :=
  PresentedGroup P.relS

def wordProblem (P:FP n m) (w:Word n):Prop :=
  PresentedGroup.mk P.relS (FreeGroup.mk w) = 1

def evalWord (P:FP n m) (w:Word n):P.Group :=
  Word.eval (fun i=>PresentedGroup.of i) w

theorem evaWEM (P:FP n m) (w:Word n) :
    P.evalWord w = PresentedGroup.mk P.relS (FreeGroup.mk w):=by
  change (FreeGroup.lift (fun i=>PresentedGroup.of i)) (FreeGroup.mk w) = _
  congr 1
  apply FreeGroup.ext_hom
  intro i
  rfl

theorem worPIEWEO (P:FP n m) (w:Word n) :
    P.wordProblem w ↔ P.evalWord w = 1:=by
  rw [evaWEM]
  rfl

theorem relator_eq_one (P:FP n m) (i:Fin m) :
    P.evalWord (P.relator i) = 1:=by
  rw [evaWEM]
  apply PresentedGroup.one_of_mem
  exact ⟨i, rfl⟩

def homOR {G:Type*} [_root_.Group G] (P:FP n m) (x:Fin n → G)
    (h:∀ i, Word.eval x (P.relator i) = 1):P.Group →* G :=
  PresentedGroup.toGroup fun r hr=>by
    obtain ⟨i, rfl⟩:=hr
    exact h i

@[simp]
theorem homORO {G:Type*} [_root_.Group G] (P:FP n m)
    (x:Fin n → G) (h:∀ i, Word.eval x (P.relator i) = 1) (i:Fin n) :
    P.homOR x h (PresentedGroup.of i) = x i :=
  PresentedGroup.toGroup.of _

@[simp]
theorem homOREW {G:Type*} [_root_.Group G] (P:FP n m)
    (x:Fin n → G) (h:∀ i, Word.eval x (P.relator i) = 1) (w:Word n) :
    P.homOR x h (P.evalWord w) = Word.eval x w:=by
  rw [evalWord, Word.mapE1]
  congr 1
  funext i
  exact P.homORO x h i

end FP

end UU
end

-- GroupUndecidability.Computability
section
namespace UU

theorem notCPOMOR
    {α β:Type*} [Primcodable α] [Primcodable β]
    {p:α → Prop} {q:β → Prop}
    (hp:¬ ComputablePred p) (hred:p ≤₀ q) :
    ¬ ComputablePred q:=by
  intro hq
  exact hp (ComputablePred.computable_of_manyOneReducible hred hq)

end UU
end

-- GroupUndecidability.Thue.Core
section
namespace UU

abbrev ThuS (α:Type*) :=
  Set (List α × List α)

def ThuS1 {α:Type*}
    (T:ThuS α) (u v:List α):Prop :=
  ∃ l r x y:List α,
    (x, y) ∈ T ∧
      ((u = l ++ x ++ r ∧ v = l ++ y ++ r) ∨
       (u = l ++ y ++ r ∧ v = l ++ x ++ r))

def ThuE {α:Type*} (T:ThuS α) :=
  Relation.ReflTransGen (ThuS1 T)

namespace Thue

theorem thuSS {T:ThuS α} {X Y:List α}
    (h:ThuS1 T X Y):ThuS1 T Y X:=by
  rcases h with ⟨l, r, x, y, hxy, hwords⟩
  rcases hwords with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact ⟨l, r, x, y, hxy, Or.inr ⟨hY, hX⟩⟩
  · exact ⟨l, r, x, y, hxy, Or.inl ⟨hY, hX⟩⟩

theorem thuES {T:ThuS α} {X Y:List α}
    (h:ThuE T X Y):ThuE T Y X:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (thuSS hstep)).trans ih

theorem thuSC1 {T:ThuS α} (l r:List α)
    {X Y:List α} (h:ThuS1 T X Y) :
    ThuS1 T (l ++ X ++ r) (l ++ Y ++ r):=by
  rcases h with ⟨l', r', x, y, hxy, hwords⟩
  rcases hwords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨l ++ l', r' ++ r, x, y, hxy,
      Or.inl ⟨by simp only [List.append_assoc], by simp only [List.append_assoc]⟩⟩
  · exact ⟨l ++ l', r' ++ r, x, y, hxy,
      Or.inr ⟨by simp only [List.append_assoc], by simp only [List.append_assoc]⟩⟩

theorem thuEC {T:ThuS α} (l r:List α)
    {X Y:List α} (h:ThuE T X Y) :
    ThuE T (l ++ X ++ r) (l ++ Y ++ r) :=
  h.lift (fun W ↦ l ++ W ++ r)
    (fun _ _ hstep ↦ thuSC1 l r hstep)

def baseF (U₃:List (Fin 2)):Fin 3 → List (Fin 2) :=
  ![
    [(0:Fin 2), 0, 1, 0, 1],
    [(0:Fin 2), 0, 1, 1],
    U₃
  ]

def baseE (V₃:List (Fin 2)):Fin 3 → List (Fin 2) :=
  ![
    [(1:Fin 2), 0, 0],
    [(1:Fin 2), 0, 0],
    V₃
  ]

def basS (U₃ V₃:List (Fin 2)):ThuS (Fin 2) :=
  Set.range fun i=>(baseF U₃ i, baseE V₃ i)

end Thue
end UU
end

-- GroupUndecidability.Machine.ThueBridge
section
namespace UU

namespace MT

def ite {C:Type*} (step:C → Option C):ℕ → C → Option C
  | 0, c=>some c
  | n + 1, c=>(step c).bind (ite step n)

def Ter {C:Type*} (step:C → Option C) (c:C):Prop :=
  ∃ n, ite step n c = none

theorem terOH {C:Type*} {step:C → Option C} {c:C}
    (h:step c = none):Ter step c :=
  ⟨1, by simp [ite, h]⟩

theorem terOS {C:Type*} {step:C → Option C} {c d:C}
    (hcd:step c = some d) (hd:Ter step d):Ter step c:=by
  obtain ⟨n, hn⟩:=hd
  exact ⟨n + 1, by simp [ite, hcd, hn]⟩

theorem terAS {C:Type*} {step:C → Option C} {c d:C}
    (hcd:step c = some d) (hc:Ter step c):Ter step d:=by
  obtain ⟨n, hn⟩:=hc
  cases n with
  | zero=>simp [ite] at hn
  | succ n =>
      exact ⟨n, by simpa [ite, hcd] using hn⟩

theorem terIRH {C:Type*} {step:C → Option C} {c:C} :
    Ter step c ↔
      ∃ h, StateTransition.Reaches step c h ∧ step h = none:=by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing c with
    | zero=>simp [ite] at hn
    | succ n ih =>
        cases hc:step c with
        | none=>exact ⟨c, Relation.ReflTransGen.refl, hc⟩
        | some d =>
            have hd:ite step n d = none:=by
              simpa [ite, hc] using hn
            obtain ⟨h, hdh, hh⟩:=ih hd
            exact ⟨h, Relation.ReflTransGen.head hc hdh, hh⟩
  · rintro ⟨h, hch, hh⟩
    induction hch using Relation.ReflTransGen.head_induction_on with
    | refl=>exact terOH hh
    | head hcd _ ih=>exact terOS hcd ih

theorem terIED {C:Type*} {step:C → Option C} {c:C} :
    Ter step c ↔ (StateTransition.eval step c).Dom:=by
  rw [terIRH, Part.dom_iff_mem]
  constructor
  · rintro ⟨h, hreach, hhalt⟩
    exact ⟨h, StateTransition.mem_eval.mpr ⟨hreach, hhalt⟩⟩
  · rintro ⟨h, heval⟩
    obtain ⟨hreach, hhalt⟩:=StateTransition.mem_eval.mp heval
    exact ⟨h, hreach, hhalt⟩

structure CC1 (C α:Type*) where
  step:C → Option C
  sys:ThuS α
  encode:C → List α
  tar:List α
  tarNE:∀ c, tar ≠ encode c
  simS :
    ∀ {c d}, step c = some d → ThuS1 sys (encode c) (encode d)
  simulate_halt :
    ∀ {c}, step c = none → ThuE sys (encode c) tar
  classify :
    ∀ {c d w}, step c = some d → ThuS1 sys (encode c) w →
      w = encode d ∨ ∃ p, w = encode p ∧ step p = some c

namespace CC1

variable {C α:Type*} (K:CC1 C α)

theorem simulation {c:C} :
    Ter K.step c → ThuE K.sys (K.encode c) K.tar:=by
  rintro ⟨n, hn⟩
  induction n generalizing c with
  | zero=>simp [ite] at hn
  | succ n ih =>
      cases hstep:K.step c with
      | none=>exact K.simulate_halt hstep
      | some d =>
          have hd:ite K.step n d = none:=by
            simpa [ite, hstep] using hn
          exact (Relation.ReflTransGen.single (K.simS hstep)).trans
            (ih hd)

theorem invS {c:C} :
    ThuE K.sys (K.encode c) K.tar → Ter K.step c:=by
  intro h
  let motive:=fun (w:List α) (_:ThuE K.sys w K.tar) =>
    ∀ c, w = K.encode c → Ter K.step c
  have hall:motive (K.encode c) h:=by
    apply Relation.ReflTransGen.head_induction_on (motive:=motive) h
    · intro c hc
      exact (K.tarNE c hc).elim
    · intro x y hxy hyz ih c hc
      subst x
      cases hstep:K.step c with
      | none=>exact terOH hstep
      | some d =>
          rcases K.classify hstep hxy with hforward | ⟨p, hback, hp⟩
          · subst hforward
            exact terOS hstep (ih d rfl)
          · subst hback
            exact terAS hp (ih p rfl)
  exact hall c rfl

theorem terI {c:C} :
    Ter K.step c ↔ ThuE K.sys (K.encode c) K.tar :=
  ⟨K.simulation, K.invS⟩

end CC1

end MT

end UU
end

-- GroupUndecidability.Machine.PostMachineThue
section
namespace UU

namespace PM

inductive Dir1
  | left
  | right

structure Command (Q:Type*) where
  next:Q
  write:Bool
  move:Dir1

abbrev Machine (Q:Type*):=Q → Bool → Option (Command Q)

structure Con (Q:Type*) where
  state:Q
  left:List Bool
  head:Bool
  right:List Bool

def step {Q:Type*} (M:Machine Q) (c:Con Q):Option (Con Q) :=
  match M c.state c.head with
  | none=>none
  | some cmd =>
      some <| match cmd.move with
      | .left =>
          match c.left with
          | []=>⟨cmd.next, [], false, cmd.write :: c.right⟩
          | b :: left=>⟨cmd.next, left, b, cmd.write :: c.right⟩
      | .right =>
          match c.right with
          | []=>⟨cmd.next, cmd.write :: c.left, false, []⟩
          | b :: right=>⟨cmd.next, cmd.write :: c.left, b, right⟩

inductive Sym (Q:Type*)
  | leftMarker
  | rightMarker
  | tape (b:Bool)
  | state (q:Q)

instance {Q:Type*} [Finite Q]:Finite (Sym Q) :=
  Finite.of_injective
    (fun s=>match s with
      | Sym.leftMarker=>Sum.inl false
      | Sym.rightMarker=>Sum.inl true
      | Sym.tape b=>Sum.inr (Sum.inl b)
      | Sym.state q=>Sum.inr (Sum.inr q))
    (by intro a b h; cases a <;> cases b <;> simp_all)

def encT {Q:Type*} (w:List Bool):List (Sym Q) :=
  w.map Sym.tape

def encode {Q:Type*} (c:Con Q):List (Sym Q) :=
  [Sym.leftMarker] ++ encT c.left.reverse ++
    [Sym.tape c.head, Sym.state c.state] ++
    encT c.right ++ [Sym.rightMarker]

def tar {Q:Type*}:List (Sym Q) :=
  [Sym.rightMarker, Sym.leftMarker]

inductive Rule {Q:Type*} (M:Machine Q) :
    List (Sym Q) → List (Sym Q) → Prop
  | halt {q a} (h:M q a = none) :
      Rule M
        [Sym.leftMarker, Sym.tape a, Sym.state q, Sym.rightMarker]
        [Sym.rightMarker, Sym.leftMarker]
  | eraseLeft {q a} (h:M q a = none) (b:Bool) :
      Rule M
        [Sym.tape b, Sym.tape a, Sym.state q]
        [Sym.tape a, Sym.state q]
  | eraseRight {q a} (h:M q a = none) (b:Bool) :
      Rule M
        [Sym.tape a, Sym.state q, Sym.tape b]
        [Sym.tape a, Sym.state q]
  | moveLeftBoundary {q a q' a'}
      (h:M q a = some ⟨q', a', Dir1.left⟩) :
      Rule M
        [Sym.leftMarker, Sym.tape a, Sym.state q]
        [Sym.leftMarker, Sym.tape false, Sym.state q', Sym.tape a']
  | moveLeft {q a q' a'}
      (h:M q a = some ⟨q', a', Dir1.left⟩) (b:Bool) :
      Rule M
        [Sym.tape b, Sym.tape a, Sym.state q]
        [Sym.tape b, Sym.state q', Sym.tape a']
  | moveRightBoundary {q a q' a'}
      (h:M q a = some ⟨q', a', Dir1.right⟩) :
      Rule M
        [Sym.tape a, Sym.state q, Sym.rightMarker]
        [Sym.tape a', Sym.tape false, Sym.state q', Sym.rightMarker]
  | moveRight {q a q' a'}
      (h:M q a = some ⟨q', a', Dir1.right⟩) (b:Bool) :
      Rule M
        [Sym.tape a, Sym.state q, Sym.tape b]
        [Sym.tape a', Sym.tape b, Sym.state q']

def sys {Q:Type*} (M:Machine Q):ThuS (Sym Q) :=
  { p | Rule M p.1 p.2 }

private def haltPair {Q:Type*} (i:Q × Bool) :
    List (Sym Q) × List (Sym Q) :=
  let ⟨q, a⟩:=i
  ([Sym.leftMarker, Sym.tape a, Sym.state q, Sym.rightMarker],
    [Sym.rightMarker, Sym.leftMarker])

private def eraLP {Q:Type*} (i:Q × Bool × Bool) :
    List (Sym Q) × List (Sym Q) :=
  let ⟨q, a, b⟩:=i
  ([Sym.tape b, Sym.tape a, Sym.state q],
    [Sym.tape a, Sym.state q])

private def eraRP {Q:Type*} (i:Q × Bool × Bool) :
    List (Sym Q) × List (Sym Q) :=
  let ⟨q, a, b⟩:=i
  ([Sym.tape a, Sym.state q, Sym.tape b],
    [Sym.tape a, Sym.state q])

private def movLBP {Q:Type*}
    (i:Q × Bool × Q × Bool) :
    List (Sym Q) × List (Sym Q) :=
  let ⟨q, a, q', a'⟩:=i
  ([Sym.leftMarker, Sym.tape a, Sym.state q],
    [Sym.leftMarker, Sym.tape false, Sym.state q', Sym.tape a'])

private def movLP {Q:Type*}
    (i:Q × Bool × Q × Bool × Bool) :
    List (Sym Q) × List (Sym Q) :=
  let ⟨q, a, q', a', b⟩:=i
  ([Sym.tape b, Sym.tape a, Sym.state q],
    [Sym.tape b, Sym.state q', Sym.tape a'])

private def movRBP {Q:Type*}
    (i:Q × Bool × Q × Bool) :
    List (Sym Q) × List (Sym Q) :=
  let ⟨q, a, q', a'⟩:=i
  ([Sym.tape a, Sym.state q, Sym.rightMarker],
    [Sym.tape a', Sym.tape false, Sym.state q', Sym.rightMarker])

private def movRP {Q:Type*}
    (i:Q × Bool × Q × Bool × Bool) :
    List (Sym Q) × List (Sym Q) :=
  let ⟨q, a, q', a', b⟩:=i
  ([Sym.tape a, Sym.state q, Sym.tape b],
    [Sym.tape a', Sym.tape b, Sym.state q'])

theorem sysF {Q:Type*} [Finite Q] (M:Machine Q) :
    Set.Finite (sys M):=by
  let S₀:=Set.range (@haltPair Q)
  let S₁:=Set.range (@eraLP Q)
  let S₂:=Set.range (@eraRP Q)
  let S₃:=Set.range (@movLBP Q)
  let S₄:=Set.range (@movLP Q)
  let S₅:=Set.range (@movRBP Q)
  let S₆:=Set.range (@movRP Q)
  have hf:Set.Finite (S₀ ∪ S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆) :=
    ((((((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  refine hf.subset ?_
  intro p hp
  rcases p with ⟨x, y⟩
  change Rule M x y at hp
  cases hp with
  | @halt q a h =>
      have hs :
          ([Sym.leftMarker, Sym.tape a, Sym.state q, Sym.rightMarker],
            [Sym.rightMarker, Sym.leftMarker]) ∈ S₀ :=
        ⟨(q, a), rfl⟩
      simp only [Set.mem_union, hs, true_or]
  | @eraseLeft q a h b =>
      have hs :
          ([Sym.tape b, Sym.tape a, Sym.state q],
            [Sym.tape a, Sym.state q]) ∈ S₁ :=
        ⟨(q, a, b), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @eraseRight q a h b =>
      have hs :
          ([Sym.tape a, Sym.state q, Sym.tape b],
            [Sym.tape a, Sym.state q]) ∈ S₂ :=
        ⟨(q, a, b), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @moveLeftBoundary q a q' a' h =>
      have hs :
          ([Sym.leftMarker, Sym.tape a, Sym.state q],
            [Sym.leftMarker, Sym.tape false, Sym.state q', Sym.tape a']) ∈ S₃ :=
        ⟨(q, a, q', a'), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @moveLeft q a q' a' h b =>
      have hs :
          ([Sym.tape b, Sym.tape a, Sym.state q],
            [Sym.tape b, Sym.state q', Sym.tape a']) ∈ S₄ :=
        ⟨(q, a, q', a', b), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @moveRightBoundary q a q' a' h =>
      have hs :
          ([Sym.tape a, Sym.state q, Sym.rightMarker],
            [Sym.tape a', Sym.tape false, Sym.state q', Sym.rightMarker]) ∈ S₅ :=
        ⟨(q, a, q', a'), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @moveRight q a q' a' h b =>
      have hs :
          ([Sym.tape a, Sym.state q, Sym.tape b],
            [Sym.tape a', Sym.tape b, Sym.state q']) ∈ S₆ :=
        ⟨(q, a, q', a', b), rfl⟩
      simp only [Set.mem_union, hs, or_true]

theorem rulS {Q:Type*} {M:Machine Q}
    {x y:List (Sym Q)} (hxy:Rule M x y) (l r:List (Sym Q)) :
    ThuS1 (sys M) (l ++ x ++ r) (l ++ y ++ r) :=
  ⟨l, r, x, y, hxy, Or.inl ⟨rfl, rfl⟩⟩

theorem simS1 {Q:Type*} {M:Machine Q} {c d:Con Q}
    (hcd:step M c = some d) :
    ThuS1 (sys M) (encode c) (encode d):=by
  rcases c with ⟨q, left, a, right⟩
  simp only [step] at hcd
  split at hcd
  next h=>contradiction
  next cmd hcmd =>
    rcases cmd with ⟨q', a', move⟩
    cases move with
    | left =>
        cases left with
        | nil =>
            simp only at hcd
            injection hcd with hd
            subst d
            simpa [encode, encT, List.map_reverse] using
              rulS (Rule.moveLeftBoundary hcmd) ([]:List (Sym Q))
                (encT right ++ [Sym.rightMarker])
        | cons b left =>
            simp only at hcd
            injection hcd with hd
            subst d
            simpa [encode, encT, List.map_reverse, List.reverse_cons,
              List.map_append, List.append_assoc] using
              rulS (Rule.moveLeft hcmd b)
                (Sym.leftMarker :: encT left.reverse)
                (encT right ++ [Sym.rightMarker])
    | right =>
        cases right with
        | nil =>
            simp only at hcd
            injection hcd with hd
            subst d
            simpa [encode, encT, List.map_reverse, List.append_assoc] using
              rulS (Rule.moveRightBoundary hcmd)
                (Sym.leftMarker :: encT left.reverse)
                ([]:List (Sym Q))
        | cons b right =>
            simp only at hcd
            injection hcd with hd
            subst d
            simpa [encode, encT, List.map_reverse, List.append_assoc] using
              rulS (Rule.moveRight hcmd b)
                (Sym.leftMarker :: encT left.reverse)
                (encT right ++ [Sym.rightMarker])

private theorem eraL {Q:Type*} (M:Machine Q)
    (q:Q) (a:Bool) (right left:List Bool) (hhalt:M q a = none) :
    ThuE (sys M) (encode ⟨q, left, a, right⟩)
      (encode ⟨q, [], a, right⟩):=by
  induction left with
  | nil=>exact Relation.ReflTransGen.refl
  | cons b left ih =>
      have hs:=rulS (Rule.eraseLeft hhalt b)
        (Sym.leftMarker :: encT left.reverse)
        (encT right ++ [Sym.rightMarker])
      have hs':ThuS1 (sys M) (encode ⟨q, b :: left, a, right⟩)
          (encode ⟨q, left, a, right⟩):=by
        simpa [encode, encT, List.map_reverse, List.reverse_cons,
          List.map_append, List.append_assoc] using hs
      exact (Relation.ReflTransGen.single hs').trans ih

private theorem eraR {Q:Type*} (M:Machine Q)
    (q:Q) (a:Bool) (left right:List Bool) (hhalt:M q a = none) :
    ThuE (sys M) (encode ⟨q, left, a, right⟩)
      (encode ⟨q, left, a, []⟩):=by
  induction right with
  | nil=>exact Relation.ReflTransGen.refl
  | cons b right ih =>
      have hs:=rulS (Rule.eraseRight hhalt b)
        (Sym.leftMarker :: encT left.reverse)
        (encT right ++ [Sym.rightMarker])
      have hs':ThuS1 (sys M) (encode ⟨q, left, a, b :: right⟩)
          (encode ⟨q, left, a, right⟩):=by
        simpa [encode, encT, List.map_reverse, List.append_assoc] using hs
      exact (Relation.ReflTransGen.single hs').trans ih

theorem simH {Q:Type*} {M:Machine Q} {c:Con Q}
    (hc:step M c = none) :
    ThuE (sys M) (encode c) (tar:List (Sym Q)):=by
  rcases c with ⟨q, left, a, right⟩
  have hhalt:M q a = none:=by
    cases h:M q a with
    | none=>rfl
    | some cmd=>simp [step, h] at hc
  refine (eraL M q a right left hhalt).trans
    ((eraR M q a [] right hhalt).trans ?_)
  exact Relation.ReflTransGen.single <| by
    simpa [encode, encT, tar] using
      rulS (Rule.halt hhalt) ([]:List (Sym Q)) []

theorem tarNE {Q:Type*} (c:Con Q) :
    (tar:List (Sym Q)) ≠ encode c:=by
  intro h
  have:=congrArg List.head? h
  simp [tar, encode] at this

private theorem staNMET {Q:Type*} (q:Q) (w:List Bool) :
    Sym.state q ∉ (encT w:List (Sym Q)):=by
  simp [encT]

private def isS {Q:Type*}:Sym Q → Bool
  | Sym.state _=>true
  | _=>false

private def staC2 {Q:Type*} (w:List (Sym Q)):ℕ :=
  w.countP isS

@[simp] private theorem staCTC {Q:Type*}
    (b:Bool) (w:List (Sym Q)) :
    staC2 (Sym.tape b :: w) = staC2 w:=by
  simp [staC2, isS]

@[simp] private theorem staCLMC {Q:Type*}
    (w:List (Sym Q)) :
    staC2 (Sym.leftMarker :: w) = staC2 w:=by
  simp [staC2, isS]

@[simp] private theorem staCRMC {Q:Type*}
    (w:List (Sym Q)) :
    staC2 (Sym.rightMarker :: w) = staC2 w:=by
  simp [staC2, isS]

@[simp] private theorem staCSC {Q:Type*}
    (q:Q) (w:List (Sym Q)) :
    staC2 (Sym.state q :: w) = staC2 w + 1:=by
  simp [staC2, List.countP_cons, isS]

@[simp]
private theorem staCET {Q:Type*} (w:List Bool) :
    staC2 (encT w:List (Sym Q)) = 0:=by
  induction w with
  | nil=>rfl
  | cons b w ih =>
      change staC2 (Sym.tape b :: encT w) = 0
      simpa only [staCTC] using ih

@[simp]
private theorem staCA {Q:Type*} (u v:List (Sym Q)) :
    staC2 (u ++ v) = staC2 u + staC2 v:=by
  simp [staC2, List.countP_append]

@[simp]
private theorem staCE {Q:Type*} (c:Con Q) :
    staC2 (encode c) = 1:=by
  have stateCount_nil:staC2 ([]:List (Sym Q)) = 0:=rfl
  simp only [encode, staCA, staCET,
    staCLMC, staCTC, staCSC,
    staCRMC, stateCount_nil]

private theorem appSU {Q:Type*}
    {A B R S:List (Sym Q)} {q q':Q}
    (hA:∀ p, Sym.state p ∉ A)
    (hB:∀ p, Sym.state p ∉ B)
    (h:A ++ Sym.state q :: R = B ++ Sym.state q' :: S) :
    A = B ∧ q = q' ∧ R = S:=by
  induction A generalizing B with
  | nil =>
      cases B with
      | nil =>
          simp only [List.nil_append] at h
          injection h with hq hRS
          injection hq with hqq
          exact ⟨rfl, hqq, hRS⟩
      | cons b B =>
          simp only [List.nil_append, List.cons_append] at h
          injection h with hb _
          have hm:Sym.state q ∈ b :: B:=by simp [← hb]
          exact (hB q hm).elim
  | cons a A ih =>
      cases B with
      | nil =>
          simp only [List.cons_append, List.nil_append] at h
          injection h with ha _
          have hm:Sym.state q' ∈ a :: A:=by simp [ha]
          exact (hA q' hm).elim
      | cons b B =>
          simp only [List.cons_append] at h
          injection h with hab htail
          subst b
          have hAt:∀ p, Sym.state p ∉ A:=by
            intro p hp
            exact hA p (by simp [hp])
          have hBt:∀ p, Sym.state p ∉ B:=by
            intro p hp
            exact hB p (by simp [hp])
          obtain ⟨hAB, hqq, hRS⟩:=ih hAt hBt htail
          exact ⟨by simp [hAB], hqq, hRS⟩

private theorem encETS {Q:Type*} (c:Con Q)
    (u v:List (Sym Q)) (a:Bool) (q:Q)
    (h:encode c = u ++ [Sym.tape a, Sym.state q] ++ v) :
    c.head = a ∧ c.state = q ∧
      u = Sym.leftMarker :: encT c.left.reverse ∧
      v = encT c.right ++ [Sym.rightMarker]:=by
  let A:List (Sym Q) :=
    Sym.leftMarker :: encT c.left.reverse ++ [Sym.tape c.head]
  let B:List (Sym Q):=u ++ [Sym.tape a]
  have h':A ++ Sym.state c.state ::
      (encT c.right ++ [Sym.rightMarker]) =
      B ++ Sym.state q :: v:=by
    calc
      _ = encode c:=by simp [A, encode, List.append_assoc]
      _ = u ++ [Sym.tape a, Sym.state q] ++ v:=h
      _ = _:=by simp [B, List.append_assoc]
  have hA:∀ p, Sym.state p ∉ A:=by
    intro p
    simp [A, staNMET]
  have hcount:=congrArg staC2 h
  have hu0:staC2 u = 0:=by
    have stateCount_nil:staC2 ([]:List (Sym Q)) = 0:=rfl
    simp only [staCE, staCA, staCTC,
      staCSC, stateCount_nil] at hcount
    omega
  have hB:∀ p, Sym.state p ∉ B:=by
    intro p
    simp only [B, List.mem_append, List.mem_singleton]
    rintro (hp | hp)
    · have hz:=(List.countP_eq_zero.mp hu0) (Sym.state p) hp
      simp [isS] at hz
    · simp at hp
  obtain ⟨hAB, hstate, hv⟩:=appSU hA hB h'
  have htail :
      (Sym.leftMarker :: encT c.left.reverse) ++
          [Sym.tape c.head] = u ++ [Sym.tape a]:=by
    simpa [A, B, List.append_assoc] using hAB
  have hlast:=congrArg List.reverse htail
  have hhead:c.head = a:=by
    simp only [List.reverse_append, List.reverse_singleton] at hlast
    injection hlast with htape _
    injection htape
  subst a
  have hu:u = Sym.leftMarker :: encT c.left.reverse:=by
    apply List.append_cancel_right
    exact htail.symm
  exact ⟨rfl, hstate, hu, hv.symm⟩

private theorem appLMNET {Q:Type*}
    (u:List (Sym Q)) (w:List Bool) :
    u ++ [Sym.leftMarker] ≠ (encT w:List (Sym Q)):=by
  induction w generalizing u with
  | nil=>simp [encT]
  | cons b w ih =>
      cases u with
      | nil=>simp [encT]
      | cons x u =>
          simp only [encT, List.map_cons, List.cons_append]
          intro h
          injection h with _ ht
          exact ih u ht

private theorem appLME {Q:Type*}
    (u:List (Sym Q)) (w:List Bool)
    (h:u ++ [Sym.leftMarker] =
      Sym.leftMarker :: (encT w:List (Sym Q))) :
    u = [] ∧ w = []:=by
  cases w with
  | nil =>
      simp [encT] at h
      exact ⟨h, rfl⟩
  | cons b w =>
      cases u with
      | nil=>simp [encT] at h
      | cons x u =>
          simp only [List.cons_append] at h
          injection h with _ ht
          exact (appLMNET u (b :: w) ht).elim

private theorem appTEL {Q:Type*}
    (u:List (Sym Q)) (left:List Bool) (b:Bool)
    (h:u ++ [Sym.tape b] =
      Sym.leftMarker :: (encT left.reverse:List (Sym Q))) :
    ∃ rest, left = b :: rest ∧
      u = Sym.leftMarker :: encT rest.reverse:=by
  cases left with
  | nil =>
      cases u <;> simp [encT] at h
  | cons b' rest =>
      have htail:u ++ [Sym.tape b] =
          (Sym.leftMarker :: encT rest.reverse) ++
            [Sym.tape b']:=by
        simpa [encT, List.reverse_cons, List.map_append,
          List.append_assoc] using h
      have hlast:=congrArg List.reverse htail
      have hb:b = b':=by
        simp only [List.reverse_append, List.reverse_singleton] at hlast
        injection hlast with htape _
        injection htape
      subst b'
      refine ⟨rest, rfl, ?_⟩
      apply List.append_cancel_right
      exact htail

private theorem rigMCE {Q:Type*}
    (r:List (Sym Q)) (w:List Bool)
    (h:Sym.rightMarker :: r =
      (encT w:List (Sym Q)) ++ [Sym.rightMarker]) :
    r = [] ∧ w = []:=by
  cases w with
  | nil =>
      simp [encT] at h
      exact ⟨h, rfl⟩
  | cons b w=>simp [encT] at h

private theorem tapCER {Q:Type*}
    (r:List (Sym Q)) (right:List Bool) (b:Bool)
    (h:Sym.tape b :: r =
      (encT right:List (Sym Q)) ++ [Sym.rightMarker]) :
    ∃ rest, right = b :: rest ∧
      r = encT rest ++ [Sym.rightMarker]:=by
  cases right with
  | nil=>simp [encT] at h
  | cons b' rest =>
      simp only [encT, List.map_cons, List.cons_append] at h
      injection h with hb hr
      injection hb with hbb
      exact ⟨rest, by simp [hbb], hr⟩

private def marker {Q:Type*}:Sym Q → List Bool
  | Sym.leftMarker=>[false]
  | Sym.rightMarker=>[true]
  | _=>[]

private def mar {Q:Type*} (w:List (Sym Q)):List Bool :=
  w.flatMap marker

@[simp] private theorem marTC {Q:Type*}
    (b:Bool) (w:List (Sym Q)) :
    mar (Sym.tape b :: w) = mar w:=rfl

@[simp] private theorem marSC {Q:Type*}
    (q:Q) (w:List (Sym Q)) :
    mar (Sym.state q :: w) = mar w:=rfl

@[simp] private theorem marLMC {Q:Type*}
    (w:List (Sym Q)) :
    mar (Sym.leftMarker :: w) = false :: mar w:=rfl

@[simp] private theorem marRMC {Q:Type*}
    (w:List (Sym Q)) :
    mar (Sym.rightMarker :: w) = true :: mar w:=rfl

@[simp]
private theorem marA {Q:Type*} (u v:List (Sym Q)) :
    mar (u ++ v) = mar u ++ mar v:=by
  simp [mar, List.flatMap_append]

@[simp]
private theorem marET {Q:Type*} (w:List Bool) :
    mar (encT w:List (Sym Q)) = []:=by
  induction w with
  | nil=>rfl
  | cons b w ih =>
      change mar (Sym.tape b :: encT w) = []
      simpa only [marTC] using ih

@[simp]
private theorem marE {Q:Type*} (c:Con Q) :
    mar (encode c) = [false, true]:=by
  have markers_nil:mar ([]:List (Sym Q)) = []:=rfl
  simp only [encode, marA, marET,
    marLMC, marTC, marSC,
    marRMC, markers_nil, List.append_nil]
  rfl

@[simp]
private theorem marT {Q:Type*} :
    mar (tar:List (Sym Q)) = [true, false]:=rfl

private theorem tarNO {Q:Type*} (c:Con Q)
    (l r:List (Sym Q)) :
    encode c ≠ l ++ (tar:List (Sym Q)) ++ r:=by
  intro h
  have hm:[false, true] = mar l ++ [true, false] ++ mar r:=by
    simpa only [marE, marA, marT] using
      congrArg mar h
  have hlen:=congrArg List.length hm
  have hl:(mar l).length = 0:=by
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    omega
  have hr:(mar r).length = 0:=by
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    omega
  have hlnil:mar l = []:=List.length_eq_zero_iff.mp hl
  have hrnil:mar r = []:=List.length_eq_zero_iff.mp hr
  simp [hlnil, hrnil] at hm

private theorem forROS {Q:Type*} {M:Machine Q}
    {c d:Con Q} {l r x y:List (Sym Q)}
    (hrule:Rule M x y) (hsource:encode c = l ++ x ++ r)
    (hstep:step M c = some d) :
    l ++ y ++ r = encode d:=by
  cases hrule with
  | @halt q a hhalt =>
      have ho:encode c = (l ++ [Sym.leftMarker]) ++
          [Sym.tape a, Sym.state q] ++
          (Sym.rightMarker :: r):=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, -, -⟩:=encETS c _ _ a q ho
      have hc:M c.state c.head = none:=by simpa [ha, hq] using hhalt
      simp [step, hc] at hstep
  | @eraseLeft q a hhalt b =>
      have ho:encode c = (l ++ [Sym.tape b]) ++
          [Sym.tape a, Sym.state q] ++ r:=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, -, -⟩:=encETS c _ _ a q ho
      have hc:M c.state c.head = none:=by simpa [ha, hq] using hhalt
      simp [step, hc] at hstep
  | @eraseRight q a hhalt b =>
      have ho:encode c = l ++ [Sym.tape a, Sym.state q] ++
          (Sym.tape b :: r):=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, -, -⟩:=encETS c _ _ a q ho
      have hc:M c.state c.head = none:=by simpa [ha, hq] using hhalt
      simp [step, hc] at hstep
  | @moveLeftBoundary q a q' a' hcmd =>
      have ho:encode c = (l ++ [Sym.leftMarker]) ++
          [Sym.tape a, Sym.state q] ++ r:=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩:=encETS c _ _ a q ho
      obtain ⟨hl, hleftrev⟩:=appLME l c.left.reverse hp
      have hleft:c.left = []:=by simpa using hleftrev
      have hc:M c.state c.head = some ⟨q', a', Dir1.left⟩:=by
        simpa [ha, hq] using hcmd
      have hd:d = ⟨q', [], false, a' :: c.right⟩:=by
        simpa [step, hc, hleft] using hstep.symm
      subst d
      rw [hl, hs]
      simp [encode, encT]
  | @moveLeft q a q' a' hcmd b =>
      have ho:encode c = (l ++ [Sym.tape b]) ++
          [Sym.tape a, Sym.state q] ++ r:=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩:=encETS c _ _ a q ho
      obtain ⟨left, hleft, hl⟩:=appTEL l c.left b hp
      have hc:M c.state c.head = some ⟨q', a', Dir1.left⟩:=by
        simpa [ha, hq] using hcmd
      have hd:d = ⟨q', left, b, a' :: c.right⟩:=by
        simpa [step, hc, hleft] using hstep.symm
      subst d
      rw [hl, hs]
      simp [encode, encT, List.append_assoc]
  | @moveRightBoundary q a q' a' hcmd =>
      have ho:encode c = l ++ [Sym.tape a, Sym.state q] ++
          (Sym.rightMarker :: r):=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩:=encETS c _ _ a q ho
      obtain ⟨hr, hright⟩:=rigMCE r c.right hs
      have hc:M c.state c.head = some ⟨q', a', Dir1.right⟩:=by
        simpa [ha, hq] using hcmd
      have hd:d = ⟨q', a' :: c.left, false, []⟩:=by
        simpa [step, hc, hright] using hstep.symm
      subst d
      rw [hp, hr]
      simp [encode, encT, List.append_assoc]
  | @moveRight q a q' a' hcmd b =>
      have ho:encode c = l ++ [Sym.tape a, Sym.state q] ++
          (Sym.tape b :: r):=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩:=encETS c _ _ a q ho
      obtain ⟨right, hright, hr⟩:=tapCER r c.right b hs
      have hc:M c.state c.head = some ⟨q', a', Dir1.right⟩:=by
        simpa [ha, hq] using hcmd
      have hd:d = ⟨q', a' :: c.left, b, right⟩:=by
        simpa [step, hc, hright] using hstep.symm
      subst d
      rw [hp, hr]
      simp [encode, encT, List.append_assoc]
private theorem bacROS {Q:Type*} {M:Machine Q}
    {c d:Con Q} {l r x y:List (Sym Q)}
    (hrule:Rule M x y) (hsource:encode c = l ++ y ++ r)
    (hstep:step M c = some d) :
    ∃ p, l ++ x ++ r = encode p ∧ step M p = some c:=by
  rcases c with ⟨qc, left₀, a₀, right₀⟩
  cases hrule with
  | @halt q a hhalt =>
      have ht:encode (⟨qc, left₀, a₀, right₀⟩:Con Q) =
          l ++ (tar:List (Sym Q)) ++ r:=by
        simpa [tar, List.append_assoc] using hsource
      exact (tarNO ⟨qc, left₀, a₀, right₀⟩ l r ht).elim
  | @eraseLeft q a hhalt b =>
      obtain ⟨ha, hq, -, -⟩ :=
        encETS (⟨qc, left₀, a₀, right₀⟩:Con Q)
          l r a q (by simpa [List.append_assoc] using hsource)
      change a₀ = a at ha
      change qc = q at hq
      have hc:M qc a₀ = none:=by simpa [ha, hq] using hhalt
      simp [step, hc] at hstep
  | @eraseRight q a hhalt b =>
      obtain ⟨ha, hq, -, -⟩ :=
        encETS (⟨qc, left₀, a₀, right₀⟩:Con Q)
          l r a q (by simpa [List.append_assoc] using hsource)
      change a₀ = a at ha
      change qc = q at hq
      have hc:M qc a₀ = none:=by simpa [ha, hq] using hhalt
      simp [step, hc] at hstep
  | @moveLeftBoundary q a q' a' hcmd =>
      have ho:encode (⟨qc, left₀, a₀, right₀⟩:Con Q) =
          (l ++ [Sym.leftMarker]) ++
            [Sym.tape false, Sym.state q'] ++
            (Sym.tape a' :: r):=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ :=
        encETS
          (⟨qc, left₀, a₀, right₀⟩:Con Q)
          _ _ false q' ho
      change a₀ = false at ha
      change qc = q' at hq
      obtain ⟨hl, hleftrev⟩:=appLME l left₀.reverse hp
      have hleft:left₀ = []:=by simpa using hleftrev
      obtain ⟨right, hright, hr⟩ :=
        tapCER r right₀ a' hs
      subst qc
      subst a₀
      subst left₀
      subst right₀
      refine ⟨⟨q, [], a, right⟩, ?_, ?_⟩
      · rw [hl, hr]
        simp [encode, encT]
      · simp [step, hcmd]
  | @moveLeft q a q' a' hcmd b =>
      have ho:encode (⟨qc, left₀, a₀, right₀⟩:Con Q) =
          l ++ [Sym.tape b, Sym.state q'] ++
            (Sym.tape a' :: r):=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ :=
        encETS
          (⟨qc, left₀, a₀, right₀⟩:Con Q)
          _ _ b q' ho
      change a₀ = b at ha
      change qc = q' at hq
      obtain ⟨right, hright, hr⟩ :=
        tapCER r right₀ a' hs
      subst qc
      subst a₀
      subst right₀
      refine ⟨⟨q, b :: left₀, a, right⟩, ?_, ?_⟩
      · rw [hp, hr]
        simp [encode, encT, List.append_assoc]
      · simp [step, hcmd]
  | @moveRightBoundary q a q' a' hcmd =>
      have ho:encode (⟨qc, left₀, a₀, right₀⟩:Con Q) =
          (l ++ [Sym.tape a']) ++
            [Sym.tape false, Sym.state q'] ++
            (Sym.rightMarker :: r):=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ :=
        encETS
          (⟨qc, left₀, a₀, right₀⟩:Con Q)
          _ _ false q' ho
      change a₀ = false at ha
      change qc = q' at hq
      obtain ⟨left, hleft, hl⟩:=appTEL l left₀ a' hp
      obtain ⟨hr, hright⟩:=rigMCE r right₀ hs
      subst qc
      subst a₀
      subst left₀
      subst right₀
      refine ⟨⟨q, left, a, []⟩, ?_, ?_⟩
      · rw [hl, hr]
        simp [encode, encT, List.append_assoc]
      · simp [step, hcmd]
  | @moveRight q a q' a' hcmd b =>
      have ho:encode (⟨qc, left₀, a₀, right₀⟩:Con Q) =
          (l ++ [Sym.tape a']) ++
            [Sym.tape b, Sym.state q'] ++ r:=by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ :=
        encETS
          (⟨qc, left₀, a₀, right₀⟩:Con Q)
          _ _ b q' ho
      change a₀ = b at ha
      change qc = q' at hq
      obtain ⟨left, hleft, hl⟩:=appTEL l left₀ a' hp
      subst qc
      subst a₀
      subst left₀
      refine ⟨⟨q, left, a, b :: right₀⟩, ?_, ?_⟩
      · rw [hl, hs]
        simp [encode, encT, List.append_assoc]
      · simp [step, hcmd]

theorem claS {Q:Type*} {M:Machine Q} {c d:Con Q}
    (hstep:step M c = some d) {w:List (Sym Q)}
    (hrew:ThuS1 (sys M) (encode c) w) :
    w = encode d ∨ ∃ p, w = encode p ∧ step M p = some c:=by
  rcases hrew with ⟨l, r, x, y, hrule, h⟩
  change Rule M x y at hrule
  rcases h with ⟨hsource, htarget⟩ | ⟨hsource, htarget⟩
  · exact Or.inl <| htarget.trans (forROS hrule hsource hstep)
  · right
    obtain ⟨p, hpword, hpstep⟩ :=
      bacROS hrule hsource hstep
    exact ⟨p, htarget.trans hpword, hpstep⟩

def coding {Q:Type*} (M:Machine Q) :
    MT.CC1 (Con Q) (Sym Q) where
  step:=step M
  sys:=sys M
  encode:=encode
  tar:=tar
  tarNE:=tarNE
  simS:=simS1
  simulate_halt:=simH
  classify:=fun hstep hrew=>claS hstep hrew

theorem terI {Q:Type*} (M:Machine Q) (c:Con Q) :
    MT.Ter (step M) c ↔
      ThuE (sys M) (encode c) (tar:List (Sym Q)) :=
  @MT.CC1.terI (Con Q) (Sym Q) (coding M) c

end PM

end UU
end

-- GroupUndecidability.Machine.TM0PostAdapter
section
namespace UU

open Turing

namespace TA1

inductive Phase (Q:Type*)
  | normal (q:Q)
  | returnLeft (q:Q)

instance {Q:Type*} [Finite Q]:Finite (Phase Q) :=
  Finite.of_injective
    (fun s=>match s with
      | Phase.normal q=>(false, q)
      | Phase.returnLeft q=>(true, q))
    (by intro a b h; cases a <;> cases b <;> simp_all)

def mac {Q:Type*} [Inhabited Q] (M:TM0.Machine Bool Q) :
    PM.Machine (Phase Q)
  | Phase.normal q, a =>
      match M q a with
      | none=>none
      | some (q', TM0.Stmt.move d) =>
          some ⟨Phase.normal q', a,
            match d with
            | Turing.Dir.left=>PM.Dir1.left
            | Turing.Dir.right=>PM.Dir1.right⟩
      | some (q', TM0.Stmt.write b) =>
          some ⟨Phase.returnLeft q', b, PM.Dir1.right⟩
  | Phase.returnLeft q, a =>
      some ⟨Phase.normal q, a, PM.Dir1.left⟩

def init {Q:Type*} [Inhabited Q] (input:List Bool) :
    PM.Con (Phase Q) :=
  match input with
  | []=>⟨Phase.normal default, [], false, []⟩
  | a :: right=>⟨Phase.normal default, [], a, right⟩

def Rep {Q:Type*} [Inhabited Q]
    (c:TM0.Cfg Bool Q) (d:PM.Con (Phase Q)):Prop :=
  ∃ q, d.state = Phase.normal q ∧ c.q = q ∧
    c.Tape = Turing.Tape.mk₂ d.left (d.head :: d.right)

private theorem iniR {Q:Type*} [Inhabited Q] (input:List Bool) :
    Rep (TM0.init input) (init input:PM.Con (Phase Q)):=by
  cases input with
  | nil =>
      exact ⟨default, rfl, rfl, rfl⟩
  | cons a right =>
      exact ⟨default, rfl, rfl, rfl⟩

theorem res {Q:Type*} [Inhabited Q] (M:TM0.Machine Bool Q) :
    StateTransition.Respects (TM0.step M) (PM.step (mac M))
      Rep:=by
  intro c d hcd
  rcases hcd with ⟨q, hdq, hcq, htape⟩
  rcases c with ⟨qc, tape⟩
  rcases d with ⟨phase, left, a, right⟩
  change phase = Phase.normal q at hdq
  change qc = q at hcq
  subst phase
  subst qc
  change tape = Turing.Tape.mk₂ left (a :: right) at htape
  subst tape
  cases htrans:M q a with
  | none =>
      simp [TM0.step, Turing.Tape.mk₂, Turing.Tape.mk',
        PM.step, mac, htrans]
  | some cmd =>
      rcases cmd with ⟨q', stmt⟩
      cases stmt with
      | move dir =>
          simp only [TM0.step, Turing.Tape.mk₂, Turing.Tape.mk',
            Turing.ListBlank.head_mk, List.headI_cons, htrans, Option.map_some]
          cases dir with
          | left =>
              cases left with
              | nil =>
                  refine ⟨⟨Phase.normal q', [], false, a :: right⟩, ?_, ?_⟩
                  · exact ⟨q', rfl, rfl, by
                      simp [Turing.Tape.mk₂, Turing.Tape.move, Turing.Tape.mk']⟩
                  · exact Relation.TransGen.single (by
                      simp [PM.step, mac, htrans])
              | cons b left =>
                  refine ⟨⟨Phase.normal q', left, b, a :: right⟩, ?_, ?_⟩
                  · exact ⟨q', rfl, rfl, by
                      simp [Turing.Tape.mk₂, Turing.Tape.move, Turing.Tape.mk']⟩
                  · exact Relation.TransGen.single (by
                      simp [PM.step, mac, htrans])
          | right =>
              cases right with
              | nil =>
                  refine ⟨⟨Phase.normal q', a :: left, false, []⟩, ?_, ?_⟩
                  · exact ⟨q', rfl, rfl, by
                      simp [Turing.Tape.mk₂, Turing.Tape.move, Turing.Tape.mk']⟩
                  · exact Relation.TransGen.single (by
                      simp [PM.step, mac, htrans])
              | cons b right =>
                  refine ⟨⟨Phase.normal q', a :: left, b, right⟩, ?_, ?_⟩
                  · exact ⟨q', rfl, rfl, by
                      simp [Turing.Tape.mk₂, Turing.Tape.move, Turing.Tape.mk']⟩
                  · exact Relation.TransGen.single (by
                      simp [PM.step, mac, htrans])
      | write b =>
          simp only [TM0.step, Turing.Tape.mk₂, Turing.Tape.mk',
            Turing.ListBlank.head_mk, List.headI_cons, htrans, Option.map_some]
          cases right with
          | nil =>
              refine ⟨⟨Phase.normal q', left, b, [false]⟩, ?_, ?_⟩
              · exact ⟨q', rfl, rfl, by
                  simp only [Turing.Tape.write, Turing.Tape.mk₂,
                    Turing.Tape.mk', Turing.ListBlank.head_mk,
                    Turing.ListBlank.tail_mk, List.headI_cons,
                    List.tail_cons]
                  congr 1
                  exact Quotient.sound' (Or.inl ⟨1, rfl⟩)⟩
              ·
                have h₁ :
                    ⟨Phase.returnLeft q', b :: left, false, []⟩ ∈
                      PM.step (mac M)
                        ⟨Phase.normal q, left, a, []⟩:=by
                  simp [PM.step, mac, htrans]
                have h₂ :
                    ⟨Phase.normal q', left, b, [false]⟩ ∈
                      PM.step (mac M)
                        ⟨Phase.returnLeft q', b :: left, false, []⟩:=by
                  simp [PM.step, mac]
                have path₁:StateTransition.Reaches₁
                    (PM.step (mac M))
                    ⟨Phase.normal q, left, a, []⟩
                    ⟨Phase.returnLeft q', b :: left, false, []⟩ :=
                  Relation.TransGen.single h₁
                exact path₁.tail h₂
          | cons x right =>
              refine ⟨⟨Phase.normal q', left, b, x :: right⟩, ?_, ?_⟩
              · exact ⟨q', rfl, rfl, by
                  simp [Turing.Tape.mk₂, Turing.Tape.write, Turing.Tape.mk']⟩
              ·
                have h₁ :
                    ⟨Phase.returnLeft q', b :: left, x, right⟩ ∈
                      PM.step (mac M)
                        ⟨Phase.normal q, left, a, x :: right⟩:=by
                  simp [PM.step, mac, htrans]
                have h₂ :
                    ⟨Phase.normal q', left, b, x :: right⟩ ∈
                      PM.step (mac M)
                        ⟨Phase.returnLeft q', b :: left, x, right⟩:=by
                  simp [PM.step, mac]
                have path₁:StateTransition.Reaches₁
                    (PM.step (mac M))
                    ⟨Phase.normal q, left, a, x :: right⟩
                    ⟨Phase.returnLeft q', b :: left, x, right⟩ :=
                  Relation.TransGen.single h₁
                exact path₁.tail h₂

theorem evaDI {Q:Type*} [Inhabited Q]
    (M:TM0.Machine Bool Q) (input:List Bool) :
    (StateTransition.eval (PM.step (mac M)) (init input)).Dom ↔
      (TM0.eval M input).Dom:=by
  rw [TM0.eval]
  simpa using StateTransition.tr_eval_dom (res M) (iniR input)

theorem terITED {Q:Type*} [Inhabited Q]
    (M:TM0.Machine Bool Q) (input:List Bool) :
    MT.Ter (PM.step (mac M)) (init input) ↔
      (TM0.eval M input).Dom :=
  MT.terIED.trans (evaDI M input)

theorem thuITED {Q:Type*} [Inhabited Q]
    (M:TM0.Machine Bool Q) (input:List Bool) :
    ThuE (PM.sys (mac M))
        (PM.encode (init input))
        (PM.tar:List (PM.Sym (Phase Q))) ↔
      (TM0.eval M input).Dom :=
  (PM.terI (mac M) (init input)).symm.trans
    (terITED M input)

theorem thuSF {Q:Type*} [Inhabited Q] [Finite Q]
    (M:TM0.Machine Bool Q) :
    Set.Finite (PM.sys (mac M)) :=
  PM.sysF _

end TA1

end UU
end

-- GroupUndecidability.Machine.SupportedTM1Thue
section
namespace UU

open Turing

namespace ST

variable {Γ Λ σ:Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
variable [Fintype Γ] [Fintype σ]

noncomputable abbrev State (B:TA.Code Γ)
    (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ) :=
  TA.sup B M S

noncomputable abbrev Alp (B:TA.Code Γ)
    (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ) :=
  PM.Sym (TA1.Phase (State B M S))

noncomputable def posM (B:TA.Code Γ)
    (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ) (hS:TM1.Supports M S) :
    PM.Machine (TA1.Phase (State B M S)) :=
  @TA1.mac (State B M S)
    (TA.finSI B M S hS)
    (TA.finM B M S hS)

noncomputable def start (B:TA.Code Γ)
    (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ) (hS:TM1.Supports M S)
    (input:List Γ):List (Alp B M S) :=
  PM.encode <|
    @TA1.init (State B M S)
      (TA.finSI B M S hS)
      (TA.encI B input)

private def binS1 {Q:Type*} [Inhabited Q] (input:List Bool) :
    List (PM.Sym (TA1.Phase Q)) :=
  PM.encode (TA1.init input :
    PM.Con (TA1.Phase Q))

private theorem binSC {Q:Type*} [Inhabited Q] [Finite Q]
    [Primcodable (PM.Sym (TA1.Phase Q))] :
    Computable (@binS1 Q inferInstance):=by
  let tape:Bool → PM.Sym (TA1.Phase Q) :=
    PM.Sym.tape
  have htape:Computable tape :=
    (Primrec.dom_finite tape).to_comp
  have hhead:Computable fun input:List Bool=>tape input.headI :=
    htape.comp Primrec.list_headI.to_comp
  have htail:Computable fun input:List Bool =>
      input.tail.map tape :=
    (Primrec.list_map Primrec.list_tail
      ((Primrec.dom_finite tape).comp₂ Primrec₂.right)).to_comp
  have hprefix:Computable fun input:List Bool =>
      [PM.Sym.leftMarker, tape input.headI,
        PM.Sym.state (TA1.Phase.normal (default:Q))] :=
    Computable.list_cons.comp
      (Computable.const PM.Sym.leftMarker)
      (Computable.list_cons.comp hhead
        (Computable.const
          [PM.Sym.state
            (TA1.Phase.normal (default:Q))]))
  have hsuffix:Computable fun input:List Bool =>
      input.tail.map tape ++ [PM.Sym.rightMarker] :=
    Computable.list_append.comp htail
      (Computable.const [PM.Sym.rightMarker])
  exact (Computable.list_append.comp hprefix hsuffix).of_eq fun input=>by
    cases input <;>
      simp [binS1, TA1.init, PM.encode,
        PM.encT, tape]

theorem staC3 (B:TA.Code Γ)
    (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ) (hS:TM1.Supports M S)
    [Primcodable Γ] [Primcodable (Alp B M S)] :
    Computable (start B M S hS):=by
  let:Inhabited (State B M S) :=
    TA.finSI B M S hS
  exact (binSC (Q:=State B M S)).comp
    (TA.encIC B)

theorem thuIED (B:TA.Code Γ)
    (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ) (hS:TM1.Supports M S)
    (input:List Γ) :
    ThuE (PM.sys (posM B M S hS))
        (start B M S hS input)
        (PM.tar:List (Alp B M S)) ↔
      (TM1.eval M input).Dom:=by
  let:Inhabited (State B M S) :=
    TA.finSI B M S hS
  exact (TA1.thuITED
    (TA.finM B M S hS)
    (TA.encI B input)).trans
      (TA.finEDI B M S hS input)

theorem sysF (B:TA.Code Γ)
    (M:Λ → TM1.Stmt Γ Λ σ) (S:Finset Λ) (hS:TM1.Supports M S) :
    Set.Finite (PM.sys (posM B M S hS)):=by
  let:Inhabited (State B M S) :=
    TA.finSI B M S hS
  exact TA1.thuSF
    (TA.finM B M S hS)

end ST

end UU
end

-- GroupUndecidability.Thue.Matiyasevich.Reduction
section
namespace UU

namespace Thue

namespace MM

def finS {α:Type*} {r:ℕ}
    (F E:Fin r → List α):ThuS α :=
  Set.range fun i=>(F i, E i)

structure EE {α β:Type*} [Primcodable α] [Primcodable β]
    (S:ThuS α) (T:ThuS β) where
  encode:List α → List β
  encC:Computable encode
  thuEI:∀ X Y, ThuE S X Y ↔ ThuE T (encode X) (encode Y)

namespace EE

def comp {α β γ:Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {S:ThuS α} {T:ThuS β} {U:ThuS γ}
    (g:EE T U) (f:EE S T):EE S U where
  encode:=g.encode ∘ f.encode
  encC:=g.encC.comp f.encC
  thuEI:=fun X Y=>(f.thuEI X Y).trans
    (g.thuEI (f.encode X) (f.encode Y))

theorem tarU {α β:Type*}
    [Primcodable α] [Primcodable β]
    {S:ThuS α} {T:ThuS β}
    (f:EE S T) (P:List α)
    (h:¬ ComputablePred fun Q:List α=>ThuE S Q P) :
    ¬ ComputablePred fun Q:List β=>ThuE T Q (f.encode P):=by
  apply notCPOMOR h
  exact ⟨f.encode, f.encC, fun Q=>f.thuEI Q P⟩

end EE

structure FinFTS where
  alphabetSize:ℕ
  relC:ℕ
  alphabetSize_pos:0 < alphabetSize
  relCP:0 < relC
  F:Fin relC → List (Fin alphabetSize)
  E:Fin relC → List (Fin alphabetSize)
  P:List (Fin alphabetSize)
  undecidable :
    ¬ ComputablePred fun Q:List (Fin alphabetSize) =>
      ThuE (finS F E) Q P

def HasUTRS:Prop :=
  ∃ U₃ V₃ P₀:List (Fin 2),
    U₃ ≠ [] ∧
    V₃ ≠ [] ∧
    P₀ ≠ [] ∧
    ¬ ComputablePred fun Q:List (Fin 2) =>
      ThuE (basS U₃ V₃) Q P₀

def ComT:Prop :=
  ∀ (n r:ℕ), 0 < n → 0 < r →
    (F E:Fin r → List (Fin n)) →
    ∃ U₃ V₃:List (Fin 2),
      U₃ ≠ [] ∧ V₃ ≠ [] ∧
      ∃ reduction:EE (finS F E) (basS U₃ V₃),
        ∀ W, reduction.encode W ≠ []

theorem hasUTRSOC
    (hcompression:ComT)
    (seed:FinFTS):HasUTRS:=by
  obtain ⟨U₃, V₃, hU₃, hV₃, reduction, hnonempty⟩ :=
    hcompression seed.alphabetSize seed.relC
      seed.alphabetSize_pos seed.relCP seed.F seed.E
  refine ⟨U₃, V₃, reduction.encode seed.P, hU₃, hV₃,
    hnonempty seed.P, ?_⟩
  exact reduction.tarU seed.P seed.undecidable

end MM

end Thue

end UU
end

-- GroupUndecidability.Thue.FiniteReindex
section
namespace UU
namespace Thue
namespace MM
namespace FR

noncomputable section

variable {α β:Type*}

def rulC (T:ThuS α) (hT:T.Finite):ℕ :=
  @Fintype.card T hT.fintype

def rulE (T:ThuS α) (hT:T.Finite) :
    T ≃ Fin (rulC T hT):=by
  letI:Fintype T:=hT.fintype
  exact Fintype.equivFin T

def enuF (T:ThuS α) (hT:T.Finite) :
    Fin (rulC T hT + 1) → List α :=
  Fin.cases [] fun i=>(rulE T hT).symm i |>.1.1

def enuE (T:ThuS α) (hT:T.Finite) :
    Fin (rulC T hT + 1) → List α :=
  Fin.cases [] fun i=>(rulE T hT).symm i |>.1.2

theorem enuSE (T:ThuS α) (hT:T.Finite) :
    finS (enuF T hT) (enuE T hT) =
      insert ([], []) T:=by
  ext pair
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j=>?_) i
    · exact Set.mem_insert_iff.mpr (Or.inl rfl)
    · exact Set.mem_insert_iff.mpr (Or.inr ((rulE T hT).symm j).2)
  · intro hp
    rcases Set.mem_insert_iff.mp hp with hid | hTpair
    · subst pair
      exact ⟨0, rfl⟩
    · let z:T:=⟨pair, hTpair⟩
      refine ⟨Fin.succ (rulE T hT z), ?_⟩
      have hz:(rulE T hT).symm (rulE T hT z) = z :=
        (rulE T hT).symm_apply_apply z
      exact Prod.ext (congrArg (fun w=>w.1.1) hz)
        (congrArg (fun w=>w.1.2) hz)

private theorem steII {T:ThuS α}
    {X Y:List α} (h:ThuS1 (insert ([], []) T) X Y) :
    X = Y ∨ ThuS1 T X Y:=by
  rcases h with ⟨l, r, x, y, hxy, hwords⟩
  rcases Set.mem_insert_iff.mp hxy with hid | hT
  · injection hid with hx hy
    subst x
    subst y
    rcases hwords with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · exact Or.inl (hX.trans hY.symm)
    · exact Or.inl (hX.trans hY.symm)
  · exact Or.inr ⟨l, r, x, y, hT, hwords⟩

theorem insII (T:ThuS α) (X Y:List α) :
    ThuE (insert ([], []) T) X Y ↔ ThuE T X Y:=by
  constructor
  · intro h
    induction h with
    | refl=>exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        rcases steII hstep with heq | hT
        · subst heq
          exact ih
        · exact ih.tail hT
  · intro h
    exact h.lift id fun _ _ hstep=>by
      rcases hstep with ⟨l, r, x, y, hxy, hwords⟩
      exact ⟨l, r, x, y, Set.mem_insert_iff.mpr (Or.inr hxy), hwords⟩

theorem enuI (T:ThuS α) (hT:T.Finite)
    (X Y:List α) :
    ThuE (finS (enuF T hT) (enuE T hT)) X Y ↔
      ThuE T X Y:=by
  rw [enuSE, insII]

def mapW (e:α ≃ β) (W:List α):List β:=W.map e

@[simp] theorem mapWA (e:α ≃ β) (X Y:List α) :
    mapW e (X ++ Y) = mapW e X ++ mapW e Y:=by
  simp [mapW]

@[simp] theorem mapWSMW (e:α ≃ β) (W:List α) :
    mapW e.symm (mapW e W) = W:=by
  simp [mapW]

theorem mapWC [Primcodable α] [Primcodable β] [Finite α]
    (e:α ≃ β):Computable (mapW e) :=
  (Primrec.list_map Primrec.id
    ((Primrec.dom_finite e).comp₂ Primrec₂.right)).to_comp

def mapF {s:ℕ} (e:α ≃ β) (F:Fin s → List α) :
    Fin s → List β:=fun i=>mapW e (F i)

def mapE2 {s:ℕ} (e:α ≃ β) (E:Fin s → List α) :
    Fin s → List β:=fun i=>mapW e (E i)

private theorem mapS {s:ℕ} (e:α ≃ β)
    (F E:Fin s → List α) {X Y:List α}
    (h:ThuS1 (finS F E) X Y) :
    ThuS1 (finS (mapF e F) (mapE2 e E))
      (mapW e X) (mapW e Y):=by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, hwords⟩
  injection hxy with hx hy
  subst x
  subst y
  refine ⟨mapW e l, mapW e r, mapF e F i, mapE2 e E i,
    ⟨i, rfl⟩, ?_⟩
  rcases hwords with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact Or.inl ⟨by simpa [mapF, mapWA] using congrArg (mapW e) hX,
      by simpa [mapE2, mapWA] using congrArg (mapW e) hY⟩
  · exact Or.inr ⟨by simpa [mapE2, mapWA] using congrArg (mapW e) hX,
      by simpa [mapF, mapWA] using congrArg (mapW e) hY⟩

private theorem decS1 {s:ℕ} (e:α ≃ β)
    (F E:Fin s → List α) {X Y:List β}
    (h:ThuS1 (finS (mapF e F) (mapE2 e E)) X Y) :
    ThuS1 (finS F E) (mapW e.symm X) (mapW e.symm Y):=by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, hwords⟩
  injection hxy with hx hy
  subst x
  subst y
  refine ⟨mapW e.symm l, mapW e.symm r, F i, E i,
    ⟨i, rfl⟩, ?_⟩
  rcases hwords with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · left
    constructor
    · simpa [mapF, mapWA] using congrArg (mapW e.symm) hX
    · simpa [mapE2, mapWA] using congrArg (mapW e.symm) hY
  · right
    constructor
    · simpa [mapE2, mapWA] using congrArg (mapW e.symm) hX
    · simpa [mapF, mapWA] using congrArg (mapW e.symm) hY

def alpE {s:ℕ} [Primcodable α] [Primcodable β] [Finite α]
    (e:α ≃ β) (F E:Fin s → List α) :
    EE (finS F E)
      (finS (mapF e F) (mapE2 e E)) where
  encode:=mapW e
  encC:=mapWC e
  thuEI:=fun X Y=>by
    constructor
    · intro h
      exact h.lift (mapW e) fun _ _ hstep=>mapS e F E hstep
    · intro h
      have hd:=h.lift (mapW e.symm)
        fun _ _ hstep=>decS1 e F E hstep
      change Relation.ReflTransGen (ThuS1 (finS F E))
        (mapW e.symm (mapW e X)) (mapW e.symm (mapW e Y)) at hd
      change Relation.ReflTransGen (ThuS1 (finS F E)) X Y
      simpa using hd

theorem seeOFS [Fintype α] [Nonempty α] [Primcodable α]
    (T:ThuS α) (hT:T.Finite) (P:List α)
    (hund:¬ ComputablePred fun Q:List α=>ThuE T Q P) :
    ∃ seed:FinFTS,
      seed.alphabetSize = Fintype.card α ∧
      seed.relC = rulC T hT + 1:=by
  let e:=Fintype.equivFin α
  let Fα:=enuF T hT
  let Eα:=enuE T hT
  let Ffin:=mapF e Fα
  let Efin:=mapE2 e Eα
  have henum:¬ ComputablePred fun Q:List α =>
      ThuE (finS Fα Eα) Q P:=by
    intro hdec
    apply hund
    exact hdec.of_eq fun Q=>enuI T hT Q P
  have hmapped:¬ ComputablePred fun Q:List (Fin (Fintype.card α)) =>
      ThuE (finS Ffin Efin) Q (mapW e P) :=
    (alpE e Fα Eα).tarU P henum
  refine ⟨{
    alphabetSize:=Fintype.card α
    relC:=rulC T hT + 1
    alphabetSize_pos:=Fintype.card_pos
    relCP:=by omega
    F:=Ffin
    E:=Efin
    P:=mapW e P
    undecidable:=hmapped
  }, rfl, rfl⟩

end
end FR
end MM
end Thue
end UU
end

-- GroupUndecidability.Thue.FixedSeed
section
namespace UU
namespace FM

open Turing

noncomputable def thuBC:TA.Code TapS :=
  TA.canC TapS

noncomputable abbrev ThuA (c:ToPartrec.Code) :=
  ST.Alp thuBC oneTP (oneTS c)

noncomputable def thuPM (c:ToPartrec.Code) :
    PM.Machine
      (TA1.Phase
        (ST.State thuBC oneTP
          (oneTS c))):=by
  letI:Inhabited OneTS:=oneTSI c
  exact ST.posM thuBC oneTP
    (oneTS c) (oneTPS c)

noncomputable def thuS (c:ToPartrec.Code) :
    ThuS (ThuA c) :=
  PM.sys (thuPM c)

noncomputable def thuS1 (c:ToPartrec.Code) (input:List TapS) :
    List (ThuA c):=by
  letI:Inhabited OneTS:=oneTSI c
  exact ST.start thuBC oneTP
    (oneTS c) (oneTPS c) input

theorem thuIOTED (c:ToPartrec.Code)
    (input:List TapS) :
    ThuE (thuS c) (thuS1 c input)
        (PM.tar:List (ThuA c)) ↔
      letI:Inhabited OneTS:=oneTSI c
      (TM1.eval oneTP input).Dom:=by
  let:Inhabited OneTS:=oneTSI c
  exact ST.thuIED thuBC oneTP
    (oneTS c) (oneTPS c) input

theorem thuSF1 (c:ToPartrec.Code):(thuS c).Finite:=by
  let:Inhabited OneTS:=oneTSI c
  exact ST.sysF thuBC oneTP
    (oneTS c) (oneTPS c)

noncomputable instance thuAF (c:ToPartrec.Code) :
    Fintype (ThuA c):=Fintype.ofFinite _

instance thuAN (c:ToPartrec.Code) :
    Nonempty (ThuA c):=⟨PM.Sym.leftMarker⟩

noncomputable instance thuAP (c:ToPartrec.Code) :
    Primcodable (ThuA c) :=
  Primcodable.ofEquiv (Fin (Fintype.card (ThuA c)))
    (Fintype.equivFin (ThuA c))

theorem thuSC (c:ToPartrec.Code) :
    Computable (thuS1 c):=by
  let:Inhabited OneTS:=oneTSI c
  exact ST.staC3 thuBC oneTP
    (oneTS c) (oneTPS c)

theorem thuTNC (c:ToPartrec.Code)
    (hc:∀ n, (c.eval [n]).Dom ↔ (fixUE n).Dom) :
    ¬ ComputablePred fun Q:List (ThuA c) =>
      ThuE (thuS c) Q
        (PM.tar:List (ThuA c)):=by
  apply notCPOMOR
    (oneTHNC c hc)
  exact ⟨thuS1 c, thuSC c,
    fun input=>(thuIOTED c input).symm⟩

theorem exiFFTS :
    Nonempty Thue.MM.FinFTS:=by
  obtain ⟨c, hc⟩:=exiFUC
  obtain ⟨seed, _, _⟩ :=
    Thue.MM.FR.seeOFS
      (thuS c) (thuSF1 c)
      (PM.tar:List (ThuA c))
      (thuTNC c hc)
  exact ⟨seed⟩

end FM
end UU
end

-- GroupUndecidability.Thue.Matiyasevich.FinalStage
section
namespace UU

namespace Thue

namespace MM

abbrev A₂:=Fin 3

private abbrev stageA:A₂:=0
private abbrev stageB:A₂:=1
private abbrev stageE:A₂:=2

def rho1:A₂ → List (Fin 2):=![
  [(1:Fin 2)],
  [(1:Fin 2), 0],
  [(0:Fin 2), 0]
]

def rho₂ (W:List A₂):List (Fin 2) :=
  W.flatMap rho1

@[simp] theorem rho₂_cons (x:A₂) (W:List A₂) :
    rho₂ (x :: W) = rho1 x ++ rho₂ W:=by
  simp [rho₂]

@[simp] theorem rhoA2 (X Y:List A₂) :
    rho₂ (X ++ Y) = rho₂ X ++ rho₂ Y:=by
  simp [rho₂]

theorem rhoC2:Computable rho₂ :=
  (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite rho1).comp₂ Primrec₂.right)).to_comp

def phi2:List (Fin 2) → List A₂
  | []=>[]
  | x :: xs =>
      if x = 1 then
        stageA :: phi2 xs
      else
        match xs with
        | []=>[]
        | y :: ys =>
            if y = 1 then stageB :: phi2 ys else stageE :: phi2 ys

def phi₂ (W:List (Fin 2)):List A₂ :=
  (phi2 (W.reverse)).reverse

private theorem phiRRA (W:List A₂)
    (Z:List (Fin 2)) :
    phi2 ((rho₂ W).reverse ++ Z) = W.reverse ++ phi2 Z:=by
  induction W generalizing Z with
  | nil=>simp [rho₂]
  | cons x W ih =>
      rw [rho₂_cons, List.reverse_append, List.append_assoc, ih]
      fin_cases x
      · simp only [rho1]
        rw [phi2.eq_def]
        simp [stageA]
      · simp only [rho1]
        rw [phi2.eq_def]
        simp [stageB]
      · simp only [rho1]
        rw [phi2.eq_def]
        simp [stageE]

@[simp] theorem phiR1 (W:List A₂):phi₂ (rho₂ W) = W:=by
  have h:=phiRRA W []
  simp only [List.append_nil] at h
  rw [phi₂, h]
  simp [phi2]

theorem phiAR (X:List (Fin 2)) (W:List A₂) :
    phi₂ (X ++ rho₂ W) = phi₂ X ++ W:=by
  have h:=phiRRA W X.reverse
  have h':=congrArg List.reverse h
  simpa [phi₂, List.reverse_append] using h'

theorem phiCR (l:List (Fin 2)) (X Y:List A₂) :
    phi₂ (l ++ rho₂ X ++ rho₂ Y) = phi₂ l ++ X ++ Y:=by
  calc
    phi₂ (l ++ rho₂ X ++ rho₂ Y) =
        phi₂ (l ++ (rho₂ X ++ rho₂ Y)):=by rw [List.append_assoc]
    _ = phi₂ (l ++ rho₂ (X ++ Y)):=by rw [rhoA2]
    _ = phi₂ l ++ (X ++ Y):=phiAR l (X ++ Y)
    _ = phi₂ l ++ X ++ Y:=by rw [List.append_assoc]

private theorem phiCOEB (l block:List (Fin 2))
    (X Y:List A₂) (hblock:block = rho₂ X) :
    phi₂ (l ++ block ++ rho₂ Y) = phi₂ l ++ X ++ Y:=by
  subst block
  exact phiCR l X Y

private def rho2 (W:List A₂):List (Fin 2) :=
  (rho₂ W.reverse).reverse

private theorem rhoC (x:A₂) (W:List A₂) :
    rho2 (x :: W) = (rho1 x).reverse ++ rho2 W:=by
  simp [rho2, rho₂]

private theorem finC1 (x:Fin 2):x = 0 ∨ x = 1:=by
  omega

private theorem finC (x:Fin 3):x = 0 ∨ x = 1 ∨ x = 2:=by
  omega

@[simp] private theorem phiC (Z:List (Fin 2)) :
    phi2 ((1:Fin 2) :: Z) = stageA :: phi2 Z:=by
  rw [phi2.eq_def]
  simp

@[simp] private theorem phiD (Z:List (Fin 2)) :
    phi2 ((0:Fin 2) :: 0 :: Z) = stageE :: phi2 Z:=by
  rw [phi2.eq_def]
  simp

@[simp] private theorem phiD1 (Z:List (Fin 2)) :
    phi2 ((0:Fin 2) :: 1 :: Z) = stageB :: phi2 Z:=by
  rw [phi2.eq_def]
  simp

@[simp] private theorem rhoA1 (W:List A₂) :
    rho2 (stageA :: W) = (1:Fin 2) :: rho2 W:=by
  simpa [rho1, stageA] using rhoC stageA W

@[simp] private theorem rhoB (W:List A₂) :
    rho2 (stageB :: W) = (0:Fin 2) :: 1 :: rho2 W:=by
  simpa [rho1, stageB] using rhoC stageB W

@[simp] private theorem rhoE (W:List A₂) :
    rho2 (stageE :: W) = (0:Fin 2) :: 0 :: rho2 W:=by
  simpa [rho1, stageE] using rhoC stageE W

private theorem phiR (Z:List (Fin 2)) :
    Z = rho2 (phi2 Z) ∨
      Z = rho2 (phi2 Z) ++ [(0:Fin 2)]:=by
  induction Z using List.twoStepInduction with
  | nil=>exact Or.inl (by simp [phi2, rho2, rho₂])
  | singleton x =>
      rcases finC1 x with rfl | rfl
      · exact Or.inr (by simp [phi2.eq_def, rho2, rho₂])
      · exact Or.inl (by
          rw [phiC, rhoA1]
          simp [phi2, rho2, rho₂])
  | cons_cons x y xs ih ih₁ =>
      rcases finC1 x with rfl | rfl
      · rcases finC1 y with rfl | rfl
        · rcases ih with h | h
          · exact Or.inl (by
              rw [phiD, rhoE]
              exact congrArg ((0:Fin 2) :: 0 :: ·) h)
          · exact Or.inr (by
              rw [phiD, rhoE]
              simpa only [List.cons_append] using
                congrArg ((0:Fin 2) :: 0 :: ·) h)
        · rcases ih with h | h
          · exact Or.inl (by
              rw [phiD1, rhoB]
              exact congrArg ((0:Fin 2) :: 1 :: ·) h)
          · exact Or.inr (by
              rw [phiD1, rhoB]
              simpa only [List.cons_append] using
                congrArg ((0:Fin 2) :: 1 :: ·) h)
      · have htail:=ih₁ y
        rcases htail with h | h
        · exact Or.inl (by
            rw [phiC, rhoA1]
            exact congrArg ((1:Fin 2) :: ·) h)
        · exact Or.inr (by
            rw [phiC, rhoA1]
            simpa only [List.cons_append] using congrArg ((1:Fin 2) :: ·) h)

theorem rhoPR (W:List (Fin 2)) :
    rho₂ (phi₂ W) = W ∨ (0:Fin 2) :: rho₂ (phi₂ W) = W:=by
  have h:=phiR W.reverse
  rcases h with h | h
  · left
    have:=congrArg List.reverse h
    simpa [phi₂, rho2] using this.symm
  · right
    have:=congrArg List.reverse h
    simpa [phi₂, rho2] using this.symm

def sta2 (L:List A₂):Fin 5 → List A₂:=![
  [stageE, stageA, stageA],
  [stageE, stageA, stageB],
  [stageE, stageB, stageA],
  [stageE, stageB, stageB],
  L
]

def sta3 (M:List A₂):Fin 5 → List A₂:=![
  [stageA, stageE],
  [stageB, stageE],
  [stageA, stageE],
  [stageB, stageE],
  M
]

def sta1 (L M:List A₂):ThuS A₂ :=
  finS (sta2 L) (sta3 M)

private theorem basRS (U V:List (Fin 2)) (i:Fin 3)
    (l r:List (Fin 2)) :
    ThuS1 (basS U V)
      (l ++ baseF U i ++ r) (l ++ baseE V i ++ r) :=
  ⟨l, r, baseF U i, baseE V i, ⟨i, rfl⟩,
    Or.inl ⟨rfl, rfl⟩⟩

theorem rhoR (L M:List A₂) (i:Fin 5) :
    ThuE (basS (rho₂ L) (rho₂ M))
      (rho₂ (sta2 L i)) (rho₂ (sta3 M i)):=by
  fin_cases i
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho1, sta2, sta3, baseF, baseE, stageA, stageB, stageE] using
        basRS (rho₂ L) (rho₂ M) 1 [] [])
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho1, sta2, sta3, baseF, baseE, stageA, stageB, stageE] using
        basRS (rho₂ L) (rho₂ M) 1 [] [(0:Fin 2)])
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho1, sta2, sta3, baseF, baseE, stageA, stageB, stageE] using
        basRS (rho₂ L) (rho₂ M) 0 [] [])
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho1, sta2, sta3, baseF, baseE, stageA, stageB, stageE] using
        basRS (rho₂ L) (rho₂ M) 0 [] [(0:Fin 2)])
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho1, sta2, sta3, baseF, baseE, stageA, stageB, stageE] using
        basRS (rho₂ L) (rho₂ M) 2 [] [])

theorem rhoS (L M:List A₂) {X Y:List A₂}
    (h:ThuS1 (sta1 L M) X Y) :
    ThuE (basS (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y):=by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, h⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [rhoA2] using
      thuEC (rho₂ l) (rho₂ r) (rhoR L M i)
  · simpa only [rhoA2] using
      thuEC (rho₂ l) (rho₂ r) (thuES (rhoR L M i))

theorem rhoF (L M:List A₂) {X Y:List A₂}
    (h:ThuE (sta1 L M) X Y) :
    ThuE (basS (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y):=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hbc ih=>exact ih.trans (rhoS L M hbc)

theorem rhoNN {W:List A₂} (hW:W ≠ []):rho₂ W ≠ []:=by
  cases W with
  | nil=>contradiction
  | cons x W =>
      fin_cases x <;> simp [rho₂, rho1]

private theorem staRS (L M:List A₂) (i:Fin 5)
    (l r:List A₂) :
    ThuS1 (sta1 L M)
      (l ++ sta2 L i ++ r) (l ++ sta3 M i ++ r) :=
  ⟨l, r, sta2 L i, sta3 M i, ⟨i, rfl⟩,
    Or.inl ⟨rfl, rfl⟩⟩

theorem phiSR (L M:List A₂) (i:Fin 3) (hi:i ≠ 2)
    (l r:List (Fin 2)) :
    ThuE (sta1 L M)
      (phi₂ (l ++ baseF (rho₂ L) i ++ r))
      (phi₂ (l ++ baseE (rho₂ M) i ++ r)):=by
  rcases rhoPR r with hr | hr
  · rcases finC i with hi0 | hi1 | hi2
    · have hF:baseF (rho₂ L) 0 = rho₂ [stageE, stageB, stageA]:=by
        simp [baseF, rho₂, rho1, stageA, stageB, stageE]
      have hE:baseE (rho₂ M) 0 = rho₂ [stageA, stageE]:=by
        simp [baseE, rho₂, rho1, stageA, stageE]
      subst i
      have hleft:=phiCOEB l
        (baseF (rho₂ L) 0) [stageE, stageB, stageA] (phi₂ r) hF
      have hright:=phiCOEB l
        (baseE (rho₂ M) 0) [stageA, stageE] (phi₂ r) hE
      rw [hr] at hleft hright
      rw [hleft, hright]
      exact Relation.ReflTransGen.single
        (staRS L M 2 (phi₂ l) (phi₂ r))
    · have hF:baseF (rho₂ L) 1 = rho₂ [stageE, stageA, stageA]:=by
        simp [baseF, rho₂, rho1, stageA, stageE]
      have hE:baseE (rho₂ M) 1 = rho₂ [stageA, stageE]:=by
        simp [baseE, rho₂, rho1, stageA, stageE]
      subst i
      have hleft:=phiCOEB l
        (baseF (rho₂ L) 1) [stageE, stageA, stageA] (phi₂ r) hF
      have hright:=phiCOEB l
        (baseE (rho₂ M) 1) [stageA, stageE] (phi₂ r) hE
      rw [hr] at hleft hright
      rw [hleft, hright]
      exact Relation.ReflTransGen.single
        (staRS L M 0 (phi₂ l) (phi₂ r))
    · subst i
      exact (hi rfl).elim

  · rcases finC i with hi0 | hi1 | hi2
    · have hF:baseF (rho₂ L) 0 ++ [(0:Fin 2)] = rho₂ [stageE, stageB, stageB]:=by
        simp [baseF, rho₂, rho1, stageB, stageE]
      have hE:baseE (rho₂ M) 0 ++ [(0:Fin 2)] = rho₂ [stageB, stageE]:=by
        simp [baseE, rho₂, rho1, stageB, stageE]
      subst i
      have hleft:=phiCOEB l
        (baseF (rho₂ L) 0 ++ [(0:Fin 2)]) [stageE, stageB, stageB] (phi₂ r) hF
      have hright:=phiCOEB l
        (baseE (rho₂ M) 0 ++ [(0:Fin 2)]) [stageB, stageE] (phi₂ r) hE
      have hleft' :
          phi₂ (l ++ baseF (rho₂ L) 0 ++ r) =
            phi₂ l ++ [stageE, stageB, stageB] ++ phi₂ r:=by
        calc
          phi₂ (l ++ baseF (rho₂ L) 0 ++ r) =
              phi₂ (l ++ baseF (rho₂ L) 0 ++
                ((0:Fin 2) :: rho₂ (phi₂ r))):=by rw [hr]
          _ = phi₂ (l ++ (baseF (rho₂ L) 0 ++ [(0:Fin 2)]) ++
                rho₂ (phi₂ r)):=by simp only [List.append_assoc,
              List.singleton_append]
          _ = phi₂ l ++ [stageE, stageB, stageB] ++ phi₂ r:=hleft
      have hright' :
          phi₂ (l ++ baseE (rho₂ M) 0 ++ r) =
            phi₂ l ++ [stageB, stageE] ++ phi₂ r:=by
        calc
          phi₂ (l ++ baseE (rho₂ M) 0 ++ r) =
              phi₂ (l ++ baseE (rho₂ M) 0 ++
                ((0:Fin 2) :: rho₂ (phi₂ r))):=by rw [hr]
          _ = phi₂ (l ++ (baseE (rho₂ M) 0 ++ [(0:Fin 2)]) ++
                rho₂ (phi₂ r)):=by simp only [List.append_assoc,
              List.singleton_append]
          _ = phi₂ l ++ [stageB, stageE] ++ phi₂ r:=hright
      rw [hleft', hright']
      exact Relation.ReflTransGen.single
        (staRS L M 3 (phi₂ l) (phi₂ r))
    · have hF:baseF (rho₂ L) 1 ++ [(0:Fin 2)] = rho₂ [stageE, stageA, stageB]:=by
        simp [baseF, rho₂, rho1, stageA, stageB, stageE]
      have hE:baseE (rho₂ M) 1 ++ [(0:Fin 2)] = rho₂ [stageB, stageE]:=by
        simp [baseE, rho₂, rho1, stageB, stageE]
      subst i
      have hleft:=phiCOEB l
        (baseF (rho₂ L) 1 ++ [(0:Fin 2)]) [stageE, stageA, stageB] (phi₂ r) hF
      have hright:=phiCOEB l
        (baseE (rho₂ M) 1 ++ [(0:Fin 2)]) [stageB, stageE] (phi₂ r) hE
      have hleft' :
          phi₂ (l ++ baseF (rho₂ L) 1 ++ r) =
            phi₂ l ++ [stageE, stageA, stageB] ++ phi₂ r:=by
        calc
          phi₂ (l ++ baseF (rho₂ L) 1 ++ r) =
              phi₂ (l ++ baseF (rho₂ L) 1 ++
                ((0:Fin 2) :: rho₂ (phi₂ r))):=by rw [hr]
          _ = phi₂ (l ++ (baseF (rho₂ L) 1 ++ [(0:Fin 2)]) ++
                rho₂ (phi₂ r)):=by simp only [List.append_assoc,
              List.singleton_append]
          _ = phi₂ l ++ [stageE, stageA, stageB] ++ phi₂ r:=hleft
      have hright' :
          phi₂ (l ++ baseE (rho₂ M) 1 ++ r) =
            phi₂ l ++ [stageB, stageE] ++ phi₂ r:=by
        calc
          phi₂ (l ++ baseE (rho₂ M) 1 ++ r) =
              phi₂ (l ++ baseE (rho₂ M) 1 ++
                ((0:Fin 2) :: rho₂ (phi₂ r))):=by rw [hr]
          _ = phi₂ (l ++ (baseE (rho₂ M) 1 ++ [(0:Fin 2)]) ++
                rho₂ (phi₂ r)):=by simp only [List.append_assoc,
              List.singleton_append]
          _ = phi₂ l ++ [stageB, stageE] ++ phi₂ r:=hright
      rw [hleft', hright']
      exact Relation.ReflTransGen.single
        (staRS L M 1 (phi₂ l) (phi₂ r))
    · subst i
      exact (hi rfl).elim

theorem phiLRA (L M:List A₂)
    (l r:List (Fin 2)) (hr:rho₂ (phi₂ r) = r) :
    ThuE (sta1 L M)
      (phi₂ (l ++ baseF (rho₂ L) 2 ++ r))
      (phi₂ (l ++ baseE (rho₂ M) 2 ++ r)):=by
  have hleft:=phiCOEB l
    (baseF (rho₂ L) 2) L (phi₂ r) (by simp [baseF])
  have hright:=phiCOEB l
    (baseE (rho₂ M) 2) M (phi₂ r) (by simp [baseE])
  rw [hr] at hleft hright
  rw [hleft, hright]
  exact Relation.ReflTransGen.single
    (staRS L M 4 (phi₂ l) (phi₂ r))

def LonRAF (L M X:List A₂):Prop :=
  ∀ W, ThuE (basS (rho₂ L) (rho₂ M)) (rho₂ X) W →
    ∀ l r,
      (W = l ++ rho₂ L ++ r ∨ W = l ++ rho₂ M ++ r) →
      rho₂ (phi₂ r) = r

theorem phiSOLA (L M:List A₂)
    {X Y:List (Fin 2)}
    (haligned:∀ l r,
      (X = l ++ rho₂ L ++ r ∨ X = l ++ rho₂ M ++ r) →
      rho₂ (phi₂ r) = r)
    (h:ThuS1 (basS (rho₂ L) (rho₂ M)) X Y) :
    ThuE (sta1 L M) (phi₂ X) (phi₂ Y):=by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, hXY⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases finC i with hi0 | hi1 | hi2
  · subst i
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact phiSR L M 0 (by decide) l r
    · exact thuES (phiSR L M 0 (by decide) l r)
  · subst i
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact phiSR L M 1 (by decide) l r
    · exact thuES (phiSR L M 1 (by decide) l r)
  · subst i
    rcases hXY with ⟨hX, rfl⟩ | ⟨hX, rfl⟩
    · have hr:=haligned l r (Or.inl (by simpa [baseF] using hX))
      rw [hX]
      simpa [baseF, baseE] using phiLRA L M l r hr
    · have hr:=haligned l r (Or.inr (by simpa [baseE] using hX))
      rw [hX]
      simpa [baseF, baseE] using
        thuES (phiLRA L M l r hr)

theorem rhoROLRA (L M X Y:List A₂)
    (hsafe:LonRAF L M X)
    (h:ThuE (basS (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y)) :
    ThuE (sta1 L M) X Y:=by
  have aux:∀ {W:List (Fin 2)},
      ThuE (basS (rho₂ L) (rho₂ M)) (rho₂ X) W →
      ThuE (sta1 L M) X (phi₂ W):=by
    intro W hW
    induction hW with
    | refl =>
        rw [phiR1]
        exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
        exact ih.trans (phiSOLA L M
          (fun l r hocc=>hsafe _ hab l r hocc) hbc)
  simpa using aux h

theorem rhoIOLRA (L M X:List A₂)
    (hsafe:LonRAF L M X) (Y:List A₂) :
    ThuE (sta1 L M) X Y ↔
      ThuE (basS (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y) :=
  ⟨rhoF L M,
    rhoROLRA L M X Y hsafe⟩

end MM

end Thue

end UU
end

-- GroupUndecidability.Thue.Matiyasevich.PriorityStage
section
namespace UU
namespace Thue
namespace MM
namespace PP2

abbrev A₂:=Fin 3

def a:A₂:=0
def b:A₂:=1
def e:A₂:=2

def exp (r:ℕ):ℕ:=Nat.clog 2 r

def powC (r:ℕ):ℕ:=2 ^ exp r

theorem relCLPC (r:ℕ):r ≤ powC r :=
  (Nat.clog_le_iff_le_pow (b:=2) (by omega)).mp le_rfl

theorem powCP (r:ℕ):0 < powC r :=
  pow_pos (by omega) _

def padI {r:ℕ} (hr:0 < r) (i:Fin (powC r)):Fin r :=
  if h:i.val < r then ⟨i.val, h⟩ else ⟨0, hr⟩

def padS {r:ℕ} (hr:0 < r) {α:Type*}
    (W:Fin r → List α) (i:Fin (powC r)):List α :=
  W (padI hr i)

def col1 {t:ℕ} (rows:Fin t → List (Fin 2)) (j:ℕ):List (Fin 2) :=
  List.ofFn fun i=>(rows i).getD j 0

def colF {t:ℕ} (rows:Fin t → List (Fin 2)):ℕ → ℕ → List (Fin 2)
  | _, 0=>[]
  | j, k + 1=>col1 rows j ++ colF rows (j + 1) k

def tra {t:ℕ} (width:ℕ)
    (rows:Fin t → List (Fin 2)):List (Fin 2) :=
  colF rows 0 width

@[simp] theorem colFS {t:ℕ} (rows:Fin t → List (Fin 2))
    (j k:ℕ) :
    colF rows j (k + 1) =
      col1 rows j ++ colF rows (j + 1) k:=rfl

theorem colL {t:ℕ} (rows:Fin t → List (Fin 2)) (j:ℕ) :
    (col1 rows j).length = t:=by
  simp [col1]

theorem colFL {t width:ℕ}
    (rows:Fin t → List (Fin 2)) (start:ℕ) :
    (colF rows start width).length = width * t:=by
  induction width generalizing start with
  | zero=>simp [colF]
  | succ width ih =>
      simp [colF, colL, ih, Nat.succ_mul, Nat.add_comm]

theorem traL {t width:ℕ}
    (rows:Fin t → List (Fin 2)) :
    (tra width rows).length = width * t :=
  colFL rows 0

theorem colZOSA {t:ℕ}
    (rows:Fin t → List (Fin 2))
    (hrows:∀ i, ∃ tail, rows i = (0:Fin 2) :: 0 :: tail) :
    col1 rows 0 = List.replicate t 0:=by
  unfold col1
  have hfun :
      (fun i:Fin t=>(rows i).getD 0 0) = fun _=>(0:Fin 2):=by
    funext i
    obtain ⟨tail, hi⟩:=hrows i
    simp [hi]
  rw [hfun, List.ofFn_const]

theorem colOOSA {t:ℕ}
    (rows:Fin t → List (Fin 2))
    (hrows:∀ i, ∃ tail, rows i = (0:Fin 2) :: 0 :: tail) :
    col1 rows 1 = List.replicate t 0:=by
  unfold col1
  have hfun :
      (fun i:Fin t=>(rows i).getD 1 0) = fun _=>(0:Fin 2):=by
    funext i
    obtain ⟨tail, hi⟩:=hrows i
    simp [hi]
  rw [hfun, List.ofFn_const]

theorem traSTC {t width:ℕ}
    (rows:Fin t → List (Fin 2)) (hwidth:2 ≤ width)
    (hrows:∀ i, ∃ tail, rows i = (0:Fin 2) :: 0 :: tail) :
    ∃ tail,
      tra width rows = List.replicate (2 * t) 0 ++ tail:=by
  obtain ⟨k, rfl⟩:=Nat.exists_eq_add_of_le hwidth
  refine ⟨colF rows 2 k, ?_⟩
  simp only [tra, Nat.add_comm 2 k, colF]
  rw [colZOSA rows hrows,
    colOOSA rows hrows]
  change List.replicate t 0 ++
      (List.replicate t 0 ++ colF rows 2 k) =
    List.replicate (2 * t) 0 ++ colF rows 2 k
  rw [← List.append_assoc]
  rw [← List.replicate_add]
  congr 2
  omega

def pushE:List A₂ → List A₂
  | x :: y :: rest =>
      if x ≠ e ∧ y ≠ e then y :: pushE rest else e :: x :: y :: rest
  | rest=>e :: rest

def firN:List A₂ → List A₂
  | []=>[]
  | x :: rest =>
      if x = e then pushE (firN rest)
      else x :: firN rest

@[simp] theorem firNAC (W:List A₂) :
    firN (a :: W) = a :: firN W:=by
  simp [firN, a, e]

@[simp] theorem firNBC (W:List A₂) :
    firN (b :: W) = b :: firN W:=by
  simp [firN, b, e]

@[simp] theorem firNEC (W:List A₂) :
    firN (e :: W) = pushE (firN W):=by
  simp [firN]

@[simp] theorem pushE_aa (W:List A₂) :
    pushE (a :: a :: W) = a :: pushE W:=by
  simp [pushE, a, e]

@[simp] theorem pushE_ab (W:List A₂) :
    pushE (a :: b :: W) = b :: pushE W:=by
  simp [pushE, a, b, e]

@[simp] theorem pushE_ba (W:List A₂) :
    pushE (b :: a :: W) = a :: pushE W:=by
  simp [pushE, a, b, e]

@[simp] theorem pushE_bb (W:List A₂) :
    pushE (b :: b :: W) = b :: pushE W:=by
  simp [pushE, b, e]

theorem firNPC (l:List A₂) {X Y:List A₂}
    (h:firN X = firN Y) :
    firN (l ++ X) = firN (l ++ Y):=by
  induction l with
  | nil=>simpa
  | cons x l ih =>
      rw [List.cons_append, List.cons_append]
      unfold firN
      split <;> simp_all

def houF:Fin 4 → List A₂:=![
  [e, a, a], [e, a, b], [e, b, a], [e, b, b]
]

def houE:Fin 4 → List A₂:=![
  [a, e], [b, e], [a, e], [b, e]
]

theorem firNH
    (l r:List A₂) (i:Fin 4) :
    firN (l ++ houF i ++ r) =
      firN (l ++ houE i ++ r):=by
  rw [List.append_assoc, List.append_assoc]
  apply firNPC l
  fin_cases i <;> simp [houF, houE]

def FirS (X Y:List A₂):Prop :=
  ∃ l r i,
    X = l ++ houF i ++ r ∧
    Y = l ++ houE i ++ r

abbrev FirE:=Relation.ReflTransGen FirS

private theorem firSR (i:Fin 4) (l r:List A₂) :
    FirS (l ++ houF i ++ r) (l ++ houE i ++ r) :=
  ⟨l, r, i, rfl, rfl⟩

theorem firSP (l:List A₂) {X Y:List A₂}
    (h:FirS X Y):FirS (l ++ X) (l ++ Y):=by
  rcases h with ⟨l', r, i, rfl, rfl⟩
  refine ⟨l ++ l', r, i, ?_, ?_⟩ <;> simp [List.append_assoc]

theorem firEP (l:List A₂) {X Y:List A₂}
    (h:FirE X Y):FirE (l ++ X) (l ++ Y) :=
  h.lift (l ++ ·) (fun _ _ hstep=>firSP l hstep)

theorem pusER (W:List A₂):FirE (e :: W) (pushE W):=by
  induction W using List.twoStepInduction with
  | nil=>exact Relation.ReflTransGen.refl
  | singleton x=>exact Relation.ReflTransGen.refl
  | cons_cons x y rest ih _ =>
      fin_cases x <;> fin_cases y
      · exact (Relation.ReflTransGen.single
          (firSR 0 [] rest)).trans (firEP [a] ih)
      · exact (Relation.ReflTransGen.single
          (firSR 1 [] rest)).trans (firEP [b] ih)
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single
          (firSR 2 [] rest)).trans (firEP [a] ih)
      · exact (Relation.ReflTransGen.single
          (firSR 3 [] rest)).trans (firEP [b] ih)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.refl

theorem firNR (W:List A₂):FirE W (firN W):=by
  induction W with
  | nil=>exact Relation.ReflTransGen.refl
  | cons x W ih =>
      have htail:FirE (x :: W) (x :: firN W):=by
        simpa only [List.singleton_append] using firEP [x] ih
      by_cases hx:x = e
      · subst x
        exact htail.trans (by simpa using pusER (firN W))
      · simpa [firN, hx] using htail

def eC1 (W:List A₂):ℕ:=W.count e

@[simp] theorem eCN:eC1 [] = 0:=rfl

@[simp] theorem eCA (X Y:List A₂) :
    eC1 (X ++ Y) = eC1 X + eC1 Y:=by
  simp [eC1]

@[simp] theorem eCRA (n:ℕ) :
    eC1 (List.replicate n a) = 0:=by
  unfold eC1
  rw [List.count_eq_zero]
  simp [a, e]

@[simp] theorem eCA1:eC1 [a, e] = 1:=by decide

theorem firSEC {X Y:List A₂} (h:FirS X Y) :
    eC1 X = eC1 Y:=by
  rcases h with ⟨l, r, i, rfl, rfl⟩
  fin_cases i <;> simp [houF, houE, eC1, a, b, e]

theorem firEEC {X Y:List A₂} (h:FirE X Y) :
    eC1 X = eC1 Y:=by
  induction h with
  | refl=>rfl
  | tail _ hstep ih=>exact ih.trans (firSEC hstep)

theorem firNEC1 (W:List A₂) :
    eC1 (firN W) = eC1 W :=
  (firEEC (firNR W)).symm

def lifB1 (x:Fin 2):A₂:=Fin.castLE (by omega) x

def lifB (W:List (Fin 2)):List A₂:=W.map lifB1

@[simp] theorem lifBC (x:Fin 2) (W:List (Fin 2)) :
    lifB (x :: W) = lifB1 x :: lifB W:=rfl

@[simp] theorem lifBA (X Y:List (Fin 2)) :
    lifB (X ++ Y) = lifB X ++ lifB Y:=by
  simp [lifB]

@[simp] theorem eCLB (W:List (Fin 2)) :
    eC1 (lifB W) = 0:=by
  unfold eC1
  rw [List.count_eq_zero]
  simp [lifB, lifB1, e]

theorem lifBI1:Function.Injective lifB1:=by
  intro x y h
  apply Fin.ext
  exact congrArg (fun z:A₂=>z.val) h

theorem lifBI:Function.Injective lifB :=
  lifBI1.list_map

def encode (u:ℕ) (W:List (Fin 2)):List A₂ :=
  lifB W ++ [a] ++ List.replicate u e

theorem encC (u:ℕ):Computable (encode u):=by
  have hlift:Primrec lifB :=
    Primrec.list_map Primrec.id
      ((Primrec.dom_finite lifB1).comp₂ Primrec₂.right)
  have hwithA:Primrec fun W:List (Fin 2)=>lifB W ++ [a] :=
    Primrec.list_append.comp hlift (Primrec.const [a])
  exact (Primrec.list_append.comp hwithA
    (Primrec.const (List.replicate u e))).to_comp

theorem encNN (u:ℕ) (W:List (Fin 2)):encode u W ≠ []:=by
  simp [encode]

@[simp] theorem encEC (u:ℕ) (W:List (Fin 2)) :
    eC1 (encode u W) = u:=by
  rw [show encode u W =
    lifB W ++ ([a] ++ List.replicate u e) by simp [encode]]
  rw [eCA, eCLB]
  simp [eC1, a, e]

@[simp] theorem pusERE1 (u:ℕ) :
    pushE (List.replicate u e) = e :: List.replicate u e:=by
  cases u with
  | zero=>rfl
  | succ u =>
      cases u with
      | zero=>rfl
      | succ u =>
          rw [List.replicate_succ, List.replicate_succ]
          simp [pushE, e]

theorem firNRE (u:ℕ) :
    firN (List.replicate u e) = List.replicate u e:=by
  induction u with
  | zero=>rfl
  | succ u ih =>
      rw [List.replicate_succ, firNEC, ih]
      exact pusERE1 u

theorem firNLBA (W:List (Fin 2)) (T:List A₂) :
    firN (lifB W ++ T) =
      lifB W ++ firN T:=by
  induction W with
  | nil=>rfl
  | cons x W ih =>
      rw [lifBC, List.cons_append]
      fin_cases x
      · change firN (a :: (lifB W ++ T)) =
          a :: (lifB W ++ firN T)
        rw [firNAC, ih]
      · change firN (b :: (lifB W ++ T)) =
          b :: (lifB W ++ firN T)
        rw [firNBC, ih]

@[simp] theorem firNE (u:ℕ) (W:List (Fin 2)) :
    firN (encode u W) = encode u W:=by
  unfold encode
  rw [List.append_assoc]
  rw [firNLBA]
  simp only [List.singleton_append, firNAC,
    firNRE]

theorem staSEC (L M:List A₂)
    (hLM:eC1 L = eC1 M) (i:Fin 5) :
    eC1 (sta2 L i) = eC1 (sta3 M i):=by
  fin_cases i
  · change List.count (2:Fin 3) [2, 0, 0] = List.count 2 [0, 2]
    decide
  · change List.count (2:Fin 3) [2, 0, 1] = List.count 2 [1, 2]
    decide
  · change List.count (2:Fin 3) [2, 1, 0] = List.count 2 [0, 2]
    decide
  · change List.count (2:Fin 3) [2, 1, 1] = List.count 2 [1, 2]
    decide
  · change eC1 L = eC1 M
    exact hLM

theorem staEC (L M:List A₂)
    (hLM:eC1 L = eC1 M) {X Y:List A₂}
    (h:ThuS1 (sta1 L M) X Y):eC1 X = eC1 Y:=by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, hwords⟩
  injection hxy with hx hy
  subst x
  subst y
  have hsides:=staSEC L M hLM i
  rcases hwords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [eC1, Nat.add_assoc] using
      congrArg (fun n=>eC1 l + n + eC1 r) hsides
  · simpa [eC1, Nat.add_assoc] using
      (congrArg (fun n=>eC1 l + n + eC1 r) hsides).symm

theorem staEC1 (L M:List A₂)
    (hLM:eC1 L = eC1 M) {X Y:List A₂}
    (h:ThuE (sta1 L M) X Y):eC1 X = eC1 Y:=by
  induction h with
  | refl=>rfl
  | tail _ hstep ih=>exact ih.trans (staEC L M hLM hstep)

def NoAAA (W:List A₂):Prop :=
  ¬ ∃ l r, W = l ++ [a, a, a] ++ r

def HasA (k:ℕ) (W:List A₂):Prop :=
  ∃ l r, W = l ++ List.replicate k a ++ r

theorem hasAP (p:List A₂) {k:ℕ} {W:List A₂}
    (h:HasA k W):HasA k (p ++ W):=by
  obtain ⟨l, r, rfl⟩:=h
  refine ⟨p ++ l, r, ?_⟩
  simp only [List.append_assoc]

theorem hasAOL {m n:ℕ} {W:List A₂} (hmn:m ≤ n)
    (h:HasA n W):HasA m W:=by
  obtain ⟨l, r, rfl⟩:=h
  refine ⟨l, List.replicate (n - m) a ++ r, ?_⟩
  calc
    l ++ List.replicate n a ++ r =
        l ++ List.replicate (m + (n - m)) a ++ r:=by
          rw [Nat.add_sub_of_le hmn]
    _ = l ++ List.replicate m a ++
        (List.replicate (n - m) a ++ r):=by
          simp only [List.replicate_add, List.append_assoc]

theorem pusERE (k:ℕ) (W:List A₂) :
    pushE (List.replicate (2 * k) a ++ W) =
      List.replicate k a ++ pushE W:=by
  induction k with
  | zero=>simp
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega,
        List.replicate_add]
      change pushE (a :: a :: (List.replicate (2 * k) a ++ W)) =
        a :: (List.replicate k a ++ pushE W)
      rw [pushE_aa, ih]

theorem pusESHA (x:A₂) (k:ℕ) (W:List A₂) :
    HasA k (pushE (x :: List.replicate (2 * k) a ++ W)):=by
  cases k with
  | zero =>
      exact ⟨[], pushE (x :: W), by simp⟩
  | succ k =>
      have hrep :
          List.replicate (2 * (k + 1)) a ++ W =
            a :: (List.replicate (2 * k) a ++ (a :: W)):=by
        rw [show 2 * (k + 1) = 1 + 2 * k + 1 by omega,
          List.replicate_add, List.replicate_add]
        simp only [List.replicate_one,
          List.append_assoc, List.cons_append, List.nil_append]
      change HasA (k + 1)
        (pushE (x :: (List.replicate (2 * (k + 1)) a ++ W)))
      by_cases hx:x = e
      · subst x
        apply hasAOL (by omega:k + 1 ≤ 2 * (k + 1))
        refine ⟨[e, e], W, ?_⟩
        calc
          pushE (e :: (List.replicate (2 * (k + 1)) a ++ W)) =
              e :: e :: (List.replicate (2 * (k + 1)) a ++ W):=by
                rw [hrep]
                simp [pushE, a, e]
          _ = [e, e] ++ List.replicate (2 * (k + 1)) a ++ W:=by
                simp
      · rw [hrep]
        have hpush:∀ Z:List A₂,
            pushE (x :: a :: Z) = a :: pushE Z:=by
          intro Z
          have hxe:x ≠ (2:A₂):=by simpa [e] using hx
          simp [pushE, hxe, a, e]
        rw [hpush, pusERE]
        refine ⟨[], pushE (a :: W), ?_⟩
        simp only [List.nil_append]
        rw [show k + 1 = Nat.succ k by omega, List.replicate_succ]
        simp only [List.cons_append]

theorem pusEHAH {k:ℕ} {W:List A₂}
    (h:HasA (2 * k) W):HasA k (pushE W):=by
  obtain ⟨l, r, rfl⟩:=h
  induction l using List.twoStepInduction with
  | nil =>
      simp only [List.nil_append]
      rw [pusERE]
      exact ⟨[], pushE r, by simp⟩
  | singleton x =>
      exact pusESHA x k r
  | cons_cons x y l ih _ =>
      by_cases hxy:x ≠ e ∧ y ≠ e
      · rw [show x :: y :: l ++ List.replicate (2 * k) a ++ r =
            x :: y :: (l ++ List.replicate (2 * k) a ++ r) by simp]
        change HasA k (if x ≠ e ∧ y ≠ e then
          y :: pushE (l ++ List.replicate (2 * k) a ++ r)
          else e :: x :: y :: (l ++ List.replicate (2 * k) a ++ r))
        rw [if_pos hxy]
        exact hasAP [y] ih
      · rw [show x :: y :: l ++ List.replicate (2 * k) a ++ r =
            x :: y :: (l ++ List.replicate (2 * k) a ++ r) by simp]
        change HasA k (if x ≠ e ∧ y ≠ e then
          y :: pushE (l ++ List.replicate (2 * k) a ++ r)
          else e :: x :: y :: (l ++ List.replicate (2 * k) a ++ r))
        rw [if_neg hxy]
        apply hasAOL (by omega:k ≤ 2 * k)
        exact ⟨[e, x, y] ++ l, r, by simp [List.append_assoc]⟩

theorem firNRAA (n:ℕ) (W:List A₂) :
    firN (List.replicate n a ++ W) =
      List.replicate n a ++ firN W:=by
  induction n with
  | zero=>simp
  | succ n ih =>
      rw [List.replicate_succ]
      simp only [List.cons_append, firNAC, ih]

theorem firNHAS (X Y:List A₂) (k:ℕ) :
    HasA k (firN
      (X ++ List.replicate (2 ^ eC1 X * k) a ++ Y)):=by
  induction X generalizing k with
  | nil =>
      rw [eCN, pow_zero, one_mul, List.nil_append,
        firNRAA]
      exact ⟨[], firN Y, by simp⟩
  | cons x X ih =>
      by_cases hx:x = e
      · subst x
        change HasA k (pushE (firN
          (X ++ List.replicate (2 ^ eC1 (e :: X) * k) a ++ Y)))
        simpa [eC1, pow_succ, Nat.mul_assoc, Nat.mul_comm,
          Nat.mul_left_comm] using
            (pusEHAH (ih (k:=2 * k)))
      · have hi:=hasAP [x] (ih (k:=k))
        simpa [eC1, hx, firN] using hi

theorem noANHAT {W:List A₂} (h:NoAAA W) :
    ¬ HasA 3 W:=by
  simpa [NoAAA, HasA] using h

def LonRR (u run:ℕ):Prop :=
  ∀ X Y,
    NoAAA (firN (X ++ List.replicate run a ++ Y)) →
    u ≤ eC1 X

theorem lonRRTP (u:ℕ) :
    LonRR u (2 * 2 ^ u):=by
  intro X Y hnormal
  by_contra hbound
  have hlt:eC1 X < u:=Nat.lt_of_not_ge hbound
  have hpow:2 ^ (eC1 X + 2) ≤ 2 ^ (u + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hscale:2 ^ eC1 X * 4 ≤ 2 * 2 ^ u:=by
    calc
      2 ^ eC1 X * 4 = 2 ^ (eC1 X + 2):=by
        rw [pow_add]
        congr
      _ ≤ 2 ^ (u + 1):=hpow
      _ = 2 * 2 ^ u:=by simp [pow_succ, Nat.mul_comm]
  have hrep :
      List.replicate (2 * 2 ^ u) a ++ Y =
        List.replicate (2 ^ eC1 X * 4) a ++
          (List.replicate (2 * 2 ^ u - 2 ^ eC1 X * 4) a ++ Y):=by
    calc
      List.replicate (2 * 2 ^ u) a ++ Y =
          List.replicate
            (2 ^ eC1 X * 4 + (2 * 2 ^ u - 2 ^ eC1 X * 4)) a ++ Y:=by
              rw [Nat.add_sub_of_le hscale]
      _ = List.replicate (2 ^ eC1 X * 4) a ++
          (List.replicate (2 * 2 ^ u - 2 ^ eC1 X * 4) a ++ Y):=by
            simp only [List.replicate_add, List.append_assoc]
  have hfour:HasA 4
      (firN (X ++ List.replicate (2 * 2 ^ u) a ++ Y)):=by
    rw [List.append_assoc, hrep, ← List.append_assoc]
    exact firNHAS X
      (List.replicate (2 * 2 ^ u - 2 ^ eC1 X * 4) a ++ Y) 4
  exact noANHAT hnormal
    (hasAOL (by omega:3 ≤ 4) hfour)

def ReaNA (L M X:List A₂):Prop :=
  ∀ W, ThuE (sta1 L M) X W → NoAAA (firN W)

def LonS (run:ℕ) (W:List A₂):Prop :=
  ∃ middle, W = List.replicate run a ++ middle ++ [b]

theorem phiRLC {run:ℕ} {W:List A₂}
    (hshape:LonS run W) (l:List (Fin 2)) (R:List A₂) :
    ∃ middle,
      phi₂ (l ++ rho₂ W ++ (0:Fin 2) :: rho₂ R) =
        phi₂ l ++ List.replicate run a ++ middle ++ [a, e] ++ R:=by
  obtain ⟨middle, rfl⟩:=hshape
  refine ⟨middle, ?_⟩
  have hblock :
      rho₂ (List.replicate run a ++ middle ++ [b]) ++ [(0:Fin 2)] =
      rho₂ (List.replicate run a ++ middle ++ [a, e]):=by
    simp [rho₂, rho1, a, b, e, List.append_assoc]
  calc
    phi₂ (l ++ rho₂ (List.replicate run a ++ middle ++ [b]) ++
        (0:Fin 2) :: rho₂ R) =
        phi₂ (l ++ (rho₂ (List.replicate run a ++ middle ++ [b]) ++
          [(0:Fin 2)]) ++ rho₂ R):=by
          simp only [List.append_assoc, List.singleton_append]
    _ = phi₂ (l ++ rho₂ (List.replicate run a ++ middle ++ [a, e]) ++
          rho₂ R):=by rw [hblock]
    _ = phi₂ l ++ (List.replicate run a ++ middle ++ [a, e]) ++ R :=
      phiCR l _ R
    _ = phi₂ l ++ List.replicate run a ++ middle ++ [a, e] ++ R:=by
      simp only [List.append_assoc]

theorem lonAODR {u run:ℕ}
    {L M X:List A₂} {W:List (Fin 2)}
    (hLM:eC1 L = eC1 M)
    (hX:eC1 X = u)
    (hNoAAA:ReaNA L M X)
    (hRun:LonRR u run)
    (hshapeL:LonS run L)
    (hshapeM:LonS run M)
    (hdecode:ThuE (sta1 L M) X (phi₂ W)) :
    ∀ l r,
      (W = l ++ rho₂ L ++ r ∨ W = l ++ rho₂ M ++ r) →
      rho₂ (phi₂ r) = r:=by
  intro l r hocc
  rcases rhoPR r with hexact | hresidual
  · exact hexact
  · have hnormal:NoAAA (firN (phi₂ W)) :=
      hNoAAA (phi₂ W) hdecode
    have hform:∃ middle,
        phi₂ W = phi₂ l ++ List.replicate run a ++
          middle ++ [a, e] ++ phi₂ r:=by
      rcases hocc with hocc | hocc
      · obtain ⟨middle, hmiddle⟩ :=
          phiRLC hshapeL l (phi₂ r)
        refine ⟨middle, ?_⟩
        calc
          phi₂ W = phi₂ (l ++ rho₂ L ++ r):=congrArg phi₂ hocc
          _ = phi₂ (l ++ rho₂ L ++
              (0:Fin 2) :: rho₂ (phi₂ r)):=by rw [hresidual]
          _ = _:=hmiddle
      · obtain ⟨middle, hmiddle⟩ :=
          phiRLC hshapeM l (phi₂ r)
        refine ⟨middle, ?_⟩
        calc
          phi₂ W = phi₂ (l ++ rho₂ M ++ r):=congrArg phi₂ hocc
          _ = phi₂ (l ++ rho₂ M ++
              (0:Fin 2) :: rho₂ (phi₂ r)):=by rw [hresidual]
          _ = _:=hmiddle
    obtain ⟨middle, hform⟩:=hform
    rw [hform] at hnormal
    have hleft:u ≤ eC1 (phi₂ l):=by
      apply hRun (phi₂ l) (middle ++ [a, e] ++ phi₂ r)
      simpa only [List.append_assoc] using hnormal
    have hcount:=staEC1 L M hLM hdecode
    rw [hX, hform] at hcount
    simp only [eCA, eCRA, eCA1,
      Nat.add_zero] at hcount
    omega

theorem finDAA {u run:ℕ}
    {L M X:List A₂} {W:List (Fin 2)}
    (hLM:eC1 L = eC1 M)
    (hX:eC1 X = u)
    (hNoAAA:ReaNA L M X)
    (hRun:LonRR u run)
    (hshapeL:LonS run L)
    (hshapeM:LonS run M)
    (hfinal:ThuE (basS (rho₂ L) (rho₂ M)) (rho₂ X) W) :
    ThuE (sta1 L M) X (phi₂ W) ∧
      ∀ l r,
        (W = l ++ rho₂ L ++ r ∨ W = l ++ rho₂ M ++ r) →
        rho₂ (phi₂ r) = r:=by
  induction hfinal with
  | refl =>
      have hdecode :
          ThuE (sta1 L M) X (phi₂ (rho₂ X)):=by
        rw [phiR1]
        exact Relation.ReflTransGen.refl
      exact ⟨hdecode, lonAODR hLM hX hNoAAA
        hRun hshapeL hshapeM hdecode⟩
  | tail hab hbc ih =>
      have hstep:ThuE (sta1 L M) (phi₂ _) (phi₂ _) :=
        phiSOLA L M ih.2 hbc
      have hdecode:=ih.1.trans hstep
      exact ⟨hdecode, lonAODR hLM hX hNoAAA
        hRun hshapeL hshapeM hdecode⟩

theorem lonRAFOI {u run:ℕ}
    {L M X:List A₂}
    (hLM:eC1 L = eC1 M)
    (hX:eC1 X = u)
    (hNoAAA:ReaNA L M X)
    (hRun:LonRR u run)
    (hshapeL:LonS run L)
    (hshapeM:LonS run M) :
    LonRAF L M X:=by
  intro W hfinal
  exact (finDAA hLM hX hNoAAA hRun
    hshapeL hshapeM hfinal).2

theorem rhoIOPI {u run:ℕ}
    {L M X:List A₂}
    (hLM:eC1 L = eC1 M)
    (hX:eC1 X = u)
    (hNoAAA:ReaNA L M X)
    (hRun:LonRR u run)
    (hshapeL:LonS run L)
    (hshapeM:LonS run M) (Y:List A₂) :
    ThuE (sta1 L M) X Y ↔
      ThuE (basS (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y):=by
  apply rhoIOLRA
  exact lonRAFOI hLM hX hNoAAA hRun
    hshapeL hshapeM

end PP2
end MM
end Thue
end UU
end

-- GroupUndecidability.Thue.Matiyasevich.Padding
section
namespace UU
namespace Thue
namespace MM
namespace PP3

variable {n r:ℕ}

def pad:Fin (n + 1):=Fin.last n

def lifL (x:Fin n):Fin (n + 1):=x.castSucc

def lifW (W:List (Fin n)):List (Fin (n + 1)) :=
  W.map lifL

@[simp] theorem lifWA (X Y:List (Fin n)) :
    lifW (X ++ Y) = lifW X ++ lifW Y:=by
  simp [lifW]

@[simp] theorem lifWL (W:List (Fin n)) :
    (lifW W).length = W.length:=by
  simp [lifW]

def proL (x:Fin (n + 1)):Option (Fin n) :=
  Fin.lastCases none some x

def decode (W:List (Fin (n + 1))):List (Fin n) :=
  W.filterMap proL

@[simp] theorem proLP:proL (pad (n:=n)) = none:=by
  simp [proL, pad]

@[simp] theorem proLL (x:Fin n) :
    proL (lifL x) = some x:=by
  simp [proL, lifL]

@[simp] theorem decA (X Y:List (Fin (n + 1))) :
    decode (X ++ Y) = decode X ++ decode Y:=by
  simp [decode]

@[simp] theorem decLW (W:List (Fin n)) :
    decode (lifW W) = W:=by
  induction W with
  | nil=>rfl
  | cons x W ih=>simp [lifW, decode]

@[simp] theorem decRP (k:ℕ) :
    decode (List.replicate k (pad (n:=n))) = []:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [decode]

def sidB (F E:Fin r → List (Fin n)):ℕ :=
  (List.ofFn fun i=>max (F i).length (E i).length).foldr max 0

def p (F E:Fin r → List (Fin n)):ℕ:=sidB F E + 1

def q (F E:Fin r → List (Fin n)):ℕ:=p F E + 1

theorem FLLP (F E:Fin r → List (Fin n)) (i:Fin r) :
    (F i).length < p F E:=by
  have hmem:max (F i).length (E i).length ∈
      List.ofFn (fun j=>max (F j).length (E j).length) :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  have hle:(F i).length ≤ sidB F E :=
    List.le_max_of_le hmem (Nat.le_max_left _ _)
  simp only [p]
  omega

theorem ELLP (F E:Fin r → List (Fin n)) (i:Fin r) :
    (E i).length < p F E:=by
  have hmem:max (F i).length (E i).length ∈
      List.ofFn (fun j=>max (F j).length (E j).length) :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  have hle:(E i).length ≤ sidB F E :=
    List.le_max_of_le hmem (Nat.le_max_right _ _)
  simp only [p]
  omega

theorem p_pos (F E:Fin r → List (Fin n)):0 < p F E:=by
  simp [p]

theorem p_le_q (F E:Fin r → List (Fin n)):p F E ≤ q F E:=by
  simp [q]

def sta5 (F E:Fin r → List (Fin n)) :
    Fin (r + (n + 1)) → List (Fin (n + 1)) :=
  Fin.addCases
    (fun i=>lifW (F i) ++
      List.replicate (p F E - (F i).length) pad)
    (fun j=>[j] ++ List.replicate (p F E - 1) pad)

def sta4 (F E:Fin r → List (Fin n)) :
    Fin (r + (n + 1)) → List (Fin (n + 1)) :=
  Fin.addCases
    (fun i=>lifW (E i) ++
      List.replicate (q F E - (E i).length) pad)
    (fun j=>[pad, j] ++ List.replicate (q F E - 2) pad)

def sta (F E:Fin r → List (Fin n)) :
    ThuS (Fin (n + 1)) :=
  finS (sta5 F E) (sta4 F E)

def encode (F E:Fin r → List (Fin n)) (W:List (Fin n)) :
    List (Fin (n + 1)) :=
  lifW W ++ List.replicate (q F E) pad

@[simp] theorem decode_encode (F E:Fin r → List (Fin n))
    (W:List (Fin n)):decode (encode F E W) = W:=by
  simp [encode]

theorem encC (F E:Fin r → List (Fin n)) :
    Computable (encode F E):=by
  have hlift:Primrec (lifW:List (Fin n) → List (Fin (n + 1))) :=
    Primrec.list_map Primrec.id
      ((Primrec.dom_finite lifL).comp₂ Primrec₂.right)
  exact (Primrec.list_append.comp hlift
    (Primrec.const (List.replicate (q F E) (pad (n:=n))))).to_comp

@[simp] theorem staP4 (F E:Fin r → List (Fin n)) (i:Fin r) :
    sta5 F E (Fin.castAdd (n + 1) i) =
      lifW (F i) ++ List.replicate (p F E - (F i).length) pad:=by
  simp [sta5]

@[simp] theorem staP3 (F E:Fin r → List (Fin n)) (i:Fin r) :
    sta4 F E (Fin.castAdd (n + 1) i) =
      lifW (E i) ++ List.replicate (q F E - (E i).length) pad:=by
  simp [sta4]

@[simp] theorem staS1 (F E:Fin r → List (Fin n))
    (j:Fin (n + 1)) :
    sta5 F E (Fin.natAdd r j) =
      [j] ++ List.replicate (p F E - 1) pad:=by
  simp [sta5]

@[simp] theorem staS2 (F E:Fin r → List (Fin n))
    (j:Fin (n + 1)) :
    sta4 F E (Fin.natAdd r j) =
      [pad, j] ++ List.replicate (q F E - 2) pad:=by
  simp [sta4]

theorem staL2 (F E:Fin r → List (Fin n))
    (i:Fin (r + (n + 1))):(sta5 F E i).length = p F E:=by
  induction i using Fin.addCases with
  | left i =>
      simp only [staP4, List.length_append, lifWL,
        List.length_replicate]
      have:=FLLP F E i
      omega
  | right j =>
      simp only [staS1, List.length_append, List.length_cons,
        List.length_nil, List.length_replicate]
      have:=p_pos F E
      omega

theorem staL3 (F E:Fin r → List (Fin n))
    (i:Fin (r + (n + 1))):(sta4 F E i).length = q F E:=by
  induction i using Fin.addCases with
  | left i =>
      simp only [staP3, List.length_append, lifWL,
        List.length_replicate]
      have:=ELLP F E i
      simp only [q]
      omega
  | right j =>
      simp only [staS2, List.length_append, List.length_cons,
        List.length_nil, List.length_replicate]
      have:=p_pos F E
      simp only [q]
      omega

@[simp] private theorem staP6 (F E:Fin r → List (Fin n)) :
    sta5 F E (Fin.natAdd r (pad (n:=n))) =
      List.replicate (p F E) pad:=by
  rw [staS1]
  simp only [List.singleton_append]
  rw [← List.replicate_succ]
  congr 1

@[simp] private theorem staP5 (F E:Fin r → List (Fin n)) :
    sta4 F E (Fin.natAdd r (pad (n:=n))) =
      List.replicate (q F E) pad:=by
  rw [staS2]
  simp only [List.cons_append, List.nil_append]
  rw [← List.replicate_succ, ← List.replicate_succ]
  congr 1

private theorem padRS (F E:Fin r → List (Fin n)) (k:ℕ)
    (hk:p F E ≤ k) :
    ThuS1 (sta F E)
      (List.replicate k pad) (List.replicate (k + 1) pad):=by
  let rest:=k - p F E
  refine ⟨[], List.replicate rest pad,
    sta5 F E (Fin.natAdd r (pad (n:=n))),
    sta4 F E (Fin.natAdd r (pad (n:=n))),
    ⟨Fin.natAdd r (pad (n:=n)), rfl⟩, Or.inl ⟨?_, ?_⟩⟩
  · simp only [List.nil_append, staP6, ← List.replicate_add]
    congr 1
    simp only [rest]
    omega
  · simp only [List.nil_append, staP5, ← List.replicate_add]
    congr 1
    simp only [rest, q]
    omega

private theorem padG (F E:Fin r → List (Fin n)) (k t:ℕ)
    (hk:p F E ≤ k) :
    ThuE (sta F E)
      (List.replicate k pad) (List.replicate (k + t) pad):=by
  change Relation.ReflTransGen (ThuS1 (sta F E)) _ _
  induction t with
  | zero=>simp only [Nat.add_zero]; exact Relation.ReflTransGen.refl
  | succ t ih =>
      have hkt:p F E ≤ k + t:=hk.trans (Nat.le_add_right k t)
      have hs:=padRS F E (k + t) hkt
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using ih.tail hs

private theorem priS (F E:Fin r → List (Fin n)) (i:Fin r)
    (s:List (Fin (n + 1))) :
    ThuS1 (sta F E)
      (sta5 F E (Fin.castAdd (n + 1) i) ++ s)
      (sta4 F E (Fin.castAdd (n + 1) i) ++ s) :=
  ⟨[], s,
    sta5 F E (Fin.castAdd (n + 1) i),
    sta4 F E (Fin.castAdd (n + 1) i),
    ⟨Fin.castAdd (n + 1) i, rfl⟩,
    Or.inl ⟨by simp, by simp⟩⟩

private theorem souRAS (F E:Fin r → List (Fin n))
    (i:Fin r) :
    ThuE (sta F E)
      (lifW (F i) ++ List.replicate (q F E) pad)
      (lifW (E i) ++ List.replicate (q F E) pad):=by
  let N:=q F E + (E i).length
  let K:=q F E + ((F i).length + 1)
  have hpq:p F E ≤ q F E:=p_le_q F E
  have h₁raw:=thuEC (lifW (F i)) []
    (padG F E (q F E) (E i).length hpq)
  have h₁:ThuE (sta F E)
      (lifW (F i) ++ List.replicate (q F E) pad)
      (lifW (F i) ++ List.replicate N pad):=by
    simpa only [List.append_nil, N] using h₁raw
  let rest:=N - (p F E - (F i).length)
  have hrest:p F E - (F i).length ≤ N:=by
    have:=FLLP F E i
    dsimp only [N]
    omega
  have hleft :
      sta5 F E (Fin.castAdd (n + 1) i) ++
          List.replicate rest pad =
        lifW (F i) ++ List.replicate N pad:=by
    rw [staP4, List.append_assoc, ← List.replicate_add]
    congr 2
    dsimp only [rest]
    omega
  have hright :
      sta4 F E (Fin.castAdd (n + 1) i) ++
          List.replicate rest pad =
        lifW (E i) ++ List.replicate K pad:=by
    rw [staP3, List.append_assoc, ← List.replicate_add]
    congr 2
    have hF:=FLLP F E i
    have hE:=ELLP F E i
    dsimp only [rest, N, K, q]
    omega
  have h₂:ThuE (sta F E)
      (lifW (F i) ++ List.replicate N pad)
      (lifW (E i) ++ List.replicate K pad):=by
    change Relation.ReflTransGen (ThuS1 (sta F E)) _ _
    exact Relation.ReflTransGen.single
      (hleft ▸ hright ▸ priS F E i (List.replicate rest pad))
  have hgrowK:=padG F E (q F E) ((F i).length + 1) hpq
  have h₃raw:=thuEC (lifW (E i)) [] (thuES hgrowK)
  have h₃:ThuE (sta F E)
      (lifW (E i) ++ List.replicate K pad)
      (lifW (E i) ++ List.replicate (q F E) pad):=by
    simpa only [List.append_nil, K] using h₃raw
  exact (h₁.trans h₂).trans h₃

private theorem shiS (F E:Fin r → List (Fin n))
    (j:Fin (n + 1)) (k:ℕ) :
    ThuS1 (sta F E)
      (List.replicate k pad ++ [j] ++ List.replicate (q F E) pad)
      (List.replicate (k + 1) pad ++ [j] ++
        List.replicate (q F E) pad):=by
  have hleftTail :
      List.replicate (p F E - 1) (pad (n:=n)) ++
          List.replicate 2 (pad (n:=n)) =
        List.replicate (q F E) (pad (n:=n)):=by
    rw [← List.replicate_add]
    congr 1
  have hrightTail :
      List.replicate (q F E - 2) (pad (n:=n)) ++
          List.replicate 2 (pad (n:=n)) =
        List.replicate (q F E) (pad (n:=n)):=by
    rw [← List.replicate_add]
    congr 1
  have hprefix :
      List.replicate k (pad (n:=n)) ++ [pad (n:=n), j] =
        List.replicate (k + 1) (pad (n:=n)) ++ [j]:=by
    rw [List.replicate_add]
    simp only [List.replicate_one, List.singleton_append,
      List.append_assoc]
  let idx:=Fin.natAdd r j
  refine ⟨List.replicate k (pad (n:=n)),
    List.replicate 2 (pad (n:=n)),
    sta5 F E idx, sta4 F E idx, ⟨idx, rfl⟩,
    Or.inl ⟨?_, ?_⟩⟩
  · dsimp only [idx]
    rw [staS1]
    simp only [List.append_assoc]
    rw [hleftTail]
  · dsimp only [idx]
    rw [staS2]
    simp only [List.append_assoc]
    rw [hrightTail]
    simpa only [List.append_assoc] using congrArg
      (fun z=>z ++ List.replicate (q F E) (pad (n:=n))) hprefix.symm

private theorem shiLA (F E:Fin r → List (Fin n))
    (j:Fin (n + 1)) (t:ℕ) :
    ThuE (sta F E)
      ([j] ++ List.replicate (q F E) pad)
      (List.replicate t pad ++ [j] ++ List.replicate (q F E) pad):=by
  change Relation.ReflTransGen (ThuS1 (sta F E)) _ _
  induction t with
  | zero=>simpa using
      (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (ThuS1 (sta F E))
          ([j] ++ List.replicate (q F E) pad)
          ([j] ++ List.replicate (q F E) pad))
  | succ t ih =>
      have hs:=shiS F E j t
      simpa only [Nat.succ_eq_add_one] using ih.tail hs

private theorem shiL (F E:Fin r → List (Fin n))
    (j:Fin (n + 1)) :
    ThuE (sta F E)
      ([j] ++ List.replicate (q F E) pad)
      (List.replicate (q F E) pad ++ [j] ++
        List.replicate (q F E) pad) :=
  shiLA F E j (q F E)

private theorem expS (F E:Fin r → List (Fin n))
    (W:List (Fin (n + 1))) :
    ∃ W':List (Fin (n + 1)),
      ThuE (sta F E)
        (W ++ List.replicate (q F E) pad)
        (List.replicate (q F E) pad ++ W' ++
          List.replicate (q F E) pad):=by
  induction W with
  | nil =>
      refine ⟨[], ?_⟩
      have hg:=padG F E (q F E) (q F E) (p_le_q F E)
      simpa only [List.nil_append, List.append_nil, ← List.replicate_add] using hg
  | cons j W ih =>
      obtain ⟨W', hW⟩:=ih
      refine ⟨[j] ++ List.replicate (q F E) pad ++ W', ?_⟩
      have h₁raw:=thuEC [j] [] hW
      have h₁:ThuE (sta F E)
          ((j :: W) ++ List.replicate (q F E) pad)
          ([j] ++ List.replicate (q F E) pad ++ W' ++
            List.replicate (q F E) pad):=by
        simpa only [List.cons_append, List.singleton_append, List.append_nil,
          List.nil_append, List.append_assoc] using h₁raw
      have h₂raw:=thuEC []
        (W' ++ List.replicate (q F E) pad) (shiL F E j)
      have h₂:ThuE (sta F E)
          ([j] ++ List.replicate (q F E) pad ++ W' ++
            List.replicate (q F E) pad)
          (List.replicate (q F E) pad ++
            ([j] ++ List.replicate (q F E) pad ++ W') ++
            List.replicate (q F E) pad):=by
        simpa only [List.nil_append, List.append_assoc] using h₂raw
      exact h₁.trans h₂

private theorem simR1 (F E:Fin r → List (Fin n))
    (i:Fin r) (l s:List (Fin n)) :
    ThuE (sta F E)
      (encode F E (l ++ F i ++ s))
      (encode F E (l ++ E i ++ s)):=by
  obtain ⟨W', hW⟩:=expS F E (lifW s)
  have h₁raw:=thuEC (lifW l ++ lifW (F i)) [] hW
  have h₁:ThuE (sta F E)
      (encode F E (l ++ F i ++ s))
      (lifW l ++ lifW (F i) ++ List.replicate (q F E) pad ++
        W' ++ List.replicate (q F E) pad):=by
    simpa only [encode, lifWA, List.append_nil,
      List.append_assoc] using h₁raw
  have h₂raw:=thuEC (lifW l)
    (W' ++ List.replicate (q F E) pad) (souRAS F E i)
  have h₂:ThuE (sta F E)
      (lifW l ++ lifW (F i) ++ List.replicate (q F E) pad ++
        W' ++ List.replicate (q F E) pad)
      (lifW l ++ lifW (E i) ++ List.replicate (q F E) pad ++
        W' ++ List.replicate (q F E) pad):=by
    simpa only [List.append_assoc] using h₂raw
  have h₃raw:=thuEC (lifW l ++ lifW (E i)) []
    (thuES hW)
  have h₃:ThuE (sta F E)
      (lifW l ++ lifW (E i) ++ List.replicate (q F E) pad ++
        W' ++ List.replicate (q F E) pad)
      (encode F E (l ++ E i ++ s)):=by
    simpa only [encode, lifWA, List.append_nil,
      List.append_assoc] using h₃raw
  exact (h₁.trans h₂).trans h₃

theorem simS (F E:Fin r → List (Fin n))
    {X Y:List (Fin n)} (h:ThuS1 (finS F E) X Y) :
    ThuE (sta F E) (encode F E X) (encode F E Y):=by
  rcases h with ⟨l, s, x, y, ⟨i, hxy⟩, hwords⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases hwords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact simR1 F E i l s
  · exact thuES (simR1 F E i l s)

theorem sim (F E:Fin r → List (Fin n)) {X Y:List (Fin n)}
    (h:ThuE (finS F E) X Y) :
    ThuE (sta F E) (encode F E X) (encode F E Y):=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hstep ih=>exact ih.trans (simS F E hstep)

private theorem souRS (F E:Fin r → List (Fin n)) (i:Fin r)
    (l s:List (Fin n)) :
    ThuS1 (finS F E)
      (l ++ F i ++ s) (l ++ E i ++ s) :=
  ⟨l, s, F i, E i, ⟨i, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem decSS (F E:Fin r → List (Fin n))
    (j:Fin (n + 1)) :
    decode (sta5 F E (Fin.natAdd r j)) =
      decode (sta4 F E (Fin.natAdd r j)):=by
  rw [staS1, staS2, decA, decA,
    decRP, decRP]
  simp [decode]

theorem decS (F E:Fin r → List (Fin n))
    {X Y:List (Fin (n + 1))}
    (h:ThuS1 (sta F E) X Y) :
    ThuE (finS F E) (decode X) (decode Y):=by
  rcases h with ⟨l, s, x, y, ⟨i, hxy⟩, hwords⟩
  injection hxy with hx hy
  subst x
  subst y
  induction i using Fin.addCases with
  | left i =>
      rcases hwords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Relation.ReflTransGen (ThuS1 (finS F E))
          (decode (l ++ sta5 F E (Fin.castAdd (n + 1) i) ++ s))
          (decode (l ++ sta4 F E (Fin.castAdd (n + 1) i) ++ s))
        simpa only [decA, staP4, staP3,
          decLW, decRP, List.append_nil,
          List.nil_append, List.append_assoc] using Relation.ReflTransGen.single
            (souRS F E i (decode l) (decode s))
      · change Relation.ReflTransGen (ThuS1 (finS F E))
          (decode (l ++ sta4 F E (Fin.castAdd (n + 1) i) ++ s))
          (decode (l ++ sta5 F E (Fin.castAdd (n + 1) i) ++ s))
        have hstep:ThuS1 (finS F E)
            (decode l ++ E i ++ decode s)
            (decode l ++ F i ++ decode s) :=
          ⟨decode l, decode s, F i, E i, ⟨i, rfl⟩,
            Or.inr ⟨rfl, rfl⟩⟩
        have hpath:=Relation.ReflTransGen.single hstep
        simpa only [decA, staP4, staP3,
          decLW, decRP, List.append_nil,
          List.nil_append, List.append_assoc] using hpath
  | right j =>
      rcases hwords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Relation.ReflTransGen (ThuS1 (finS F E)) _ _
        have heq:=decSS F E j
        rw [decA, decA, decA, decA, heq]
      · change Relation.ReflTransGen (ThuS1 (finS F E)) _ _
        have heq:=decSS F E j
        rw [decA, decA, decA, decA, heq]

theorem decTE (F E:Fin r → List (Fin n))
    {X Y:List (Fin (n + 1))}
    (h:ThuE (sta F E) X Y) :
    ThuE (finS F E) (decode X) (decode Y):=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hstep ih=>exact ih.trans (decS F E hstep)

theorem reflect (F E:Fin r → List (Fin n)) {X Y:List (Fin n)}
    (h:ThuE (sta F E) (encode F E X) (encode F E Y)) :
    ThuE (finS F E) X Y:=by
  simpa using decTE F E h

def emb (F E:Fin r → List (Fin n)) :
    EE (finS F E) (sta F E) where
  encode:=encode F E
  encC:=encC F E
  thuEI:=fun _ _=>⟨sim F E, reflect F E⟩

end PP3
end MM
end Thue
end UU
end

-- GroupUndecidability.Thue.Matiyasevich.BinaryStage
section
namespace UU
namespace Thue
namespace MM
namespace BB

variable {N r:ℕ}

private abbrev bitA:Fin 2:=0
private abbrev bitB:Fin 2:=1

def rho (N:ℕ) (j:Fin N):List (Fin 2) :=
  [bitA, bitA] ++ List.replicate (j.val + 1) bitB ++
    [bitA] ++ List.replicate (N - j.val) bitB

def rho₁ (N:ℕ) (W:List (Fin N)):List (Fin 2) :=
  W.flatMap (rho N)

@[simp] theorem rhoC3 (j:Fin N) (W:List (Fin N)) :
    rho₁ N (j :: W) = rho N j ++ rho₁ N W:=by
  simp [rho₁]

@[simp] theorem rhoA (X Y:List (Fin N)) :
    rho₁ N (X ++ Y) = rho₁ N X ++ rho₁ N Y:=by
  simp [rho₁]

@[simp] theorem rhoL (j:Fin N) :
    (rho N j).length = N + 4:=by
  simp only [rho, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate]
  omega

@[simp] theorem rhoL1 (W:List (Fin N)) :
    (rho₁ N W).length = W.length * (N + 4):=by
  induction W with
  | nil =>
      unfold rho₁
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons j W ih=>simp [ih, Nat.add_mul, Nat.add_comm]

theorem rhoC1 (N:ℕ):Computable (rho₁ N) :=
  (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite (rho N)).comp₂ Primrec₂.right)).to_comp

def indR (W:List (Fin 2)):ℕ :=
  ((W.drop 2).takeWhile fun x=>x == bitB).length

@[simp] theorem indRR (j:Fin N) :
    indR (rho N j) = j.val + 1:=by
  simp [indR, rho, bitA, bitB]

theorem rhoI:Function.Injective (rho N):=by
  intro i j h
  have hrun:=congrArg indR h
  simp only [indRR] at hrun
  exact Fin.ext (by omega)

theorem rhoEB (j:Fin N) :
    ∃ init, rho N j = init ++ [(1:Fin 2)]:=by
  let k:=N - j.val - 1
  refine ⟨[bitA, bitA] ++ List.replicate (j.val + 1) bitB ++
    [bitA] ++ List.replicate k bitB, ?_⟩
  have hm:N - j.val = k + 1:=by dsimp [k]; omega
  rw [rho, hm]
  simp only [List.append_assoc, List.append_cancel_left_eq]
  exact List.replicate_succ'

private theorem rhoTC (j:Fin N) :
    (rho N j).tail.IsChain
      (fun x y:Fin 2=>x ≠ bitA ∨ y ≠ bitA):=by
  have hba:∀ k:ℕ,
      (bitB :: List.replicate k bitB ++ [bitA]).IsChain
        (fun x y:Fin 2=>x ≠ bitA ∨ y ≠ bitA):=by
    intro k
    induction k with
    | zero=>simp [bitA, bitB]
    | succ k ih=>simpa [List.replicate_succ, bitA, bitB] using ih
  have hbb:∀ k:ℕ,
      (bitB :: List.replicate k bitB).IsChain
        (fun x y:Fin 2=>x ≠ bitA ∨ y ≠ bitA):=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>simpa [List.replicate_succ, bitA, bitB] using ih
  have hm:N - j.val = Nat.succ (N - j.val - 1):=by omega
  simp only [rho]
  rw [show j.val + 1 = Nat.succ j.val by omega, hm]
  simpa [List.replicate_succ, bitA, bitB] using
    And.intro (hba j.val) (hbb (N - j.val - 1))

private theorem rhoGL (j:Fin N) :
    (rho N j).getLast? = some bitB:=by
  have hm:N - j.val ≠ 0:=by omega
  have hrep:List.replicate (N - j.val) bitB ≠ []:=by simpa using hm
  rw [rho, List.getLast?_append_of_ne_nil _ hrep]
  simp [List.getLast?_replicate, hm, bitB]

private theorem rhoBE
    (j:Fin N) (l bs tail:List (Fin 2)) (W:List (Fin N))
    (hc:rho N j = l ++ bs)
    (heq:[bitA, bitA] ++ tail = bs ++ rho₁ N W) :
    l = [] ∨ bs = []:=by
  cases l with
  | nil=>exact Or.inl rfl
  | cons z l =>
      cases bs with
      | nil=>exact Or.inr rfl
      | cons x bs =>
          cases bs with
          | nil =>
              exfalso
              have hlast:(rho N j).getLast? = some x:=by
                rw [hc, List.getLast?_append_of_ne_nil (z :: l) (by simp)]
                simp
              rw [rhoGL] at hlast
              injection hlast with hbx
              have heq':bitA :: bitA :: tail = x :: rho₁ N W:=by
                simpa only [List.cons_append, List.nil_append] using heq
              injection heq' with hx _
              exact (by decide:bitB ≠ bitA) (hbx.trans hx.symm)
          | cons y bs =>
              exfalso
              have htail:(rho N j).tail = l ++ x :: y :: bs:=by
                simpa only [List.cons_append, List.tail_cons] using
                  congrArg List.tail hc
              have hchain:=rhoTC j
              rw [htail, List.isChain_append_cons_cons] at hchain
              have hxy:=hchain.2.1
              have heq':bitA :: bitA :: tail = x :: y :: (bs ++ rho₁ N W):=by
                simpa only [List.cons_append, List.nil_append, List.append_assoc]
                  using heq
              injection heq' with hx hrest
              injection hrest with hy _
              subst x
              subst y
              simp at hxy

private theorem rhoMB {W:List (Fin N)}
    {l tail:List (Fin 2)}
    (h:rho₁ N W = l ++ [bitA, bitA] ++ tail) :
    ∃ L R, W = L ++ R ∧ l = rho₁ N L:=by
  induction W generalizing l tail with
  | nil=>simp [rho₁] at h
  | cons j W ih =>
      rw [rhoC3] at h
      have h':rho N j ++ rho₁ N W =
          l ++ ([bitA, bitA] ++ tail):=by
        simpa only [List.append_assoc] using h
      rcases List.append_eq_append_iff.mp h' with
        ⟨as, hl, hs⟩ | ⟨bs, hc, ht⟩
      · obtain ⟨L, R, hW, has⟩:=ih (by
          simpa only [List.append_assoc] using hs)
        refine ⟨j :: L, R, ?_, ?_⟩
        · simp [hW]
        · simp [hl, has]
      · have hedge:l = [] ∨ bs = [] :=
          rhoBE j l bs tail W hc ht
        rcases hedge with rfl | rfl
        · exact ⟨[], j :: W, by simp, by simp [rho₁]⟩
        · exact ⟨[j], W, by simp, by simpa [rho₁] using hc.symm⟩

private theorem rhoP {X W:List (Fin N)} {s:List (Fin 2)}
    (h:rho₁ N W = rho₁ N X ++ s) :
    ∃ R, W = X ++ R ∧ s = rho₁ N R:=by
  induction X generalizing W s with
  | nil=>exact ⟨W, by simp, by simpa [rho₁] using h.symm⟩
  | cons j X ih =>
      cases W with
      | nil =>
          have hlen:=congrArg List.length h
          simp at hlen
          omega
      | cons k W =>
          rw [rhoC3, rhoC3, List.append_assoc] at h
          have hparts:=List.append_inj h
            (show (rho N k).length = (rho N j).length by simp)
          have hkj:k = j:=rhoI hparts.1
          subst k
          obtain ⟨R, hW, hs⟩:=ih hparts.2
          exact ⟨R, by simp [hW], hs⟩

theorem rhoI1:Function.Injective (rho₁ N):=by
  intro X Y h
  obtain ⟨R, hY, hR⟩ :=
    rhoP (W:=Y) (X:=X) (s:=[]) (by simpa using h.symm)
  have hRnil:R = []:=by
    have hlen:=congrArg List.length hR
    simp only [List.length_nil, rhoL1] at hlen
    have hmul:R.length * (N + 4) = 0:=hlen.symm
    rcases Nat.mul_eq_zero.mp hmul with hzero | hzero
    · exact List.eq_nil_of_length_eq_zero hzero
    · omega
  subst R
  simpa using hY.symm

theorem rhoSA {W:List (Fin N)} (hW:W ≠ []) :
    ∃ tail, rho₁ N W = (0:Fin 2) :: 0 :: tail:=by
  cases W with
  | nil=>contradiction
  | cons j W =>
      refine ⟨List.replicate (j.val + 1) bitB ++ [bitA] ++
        List.replicate (N - j.val) bitB ++ rho₁ N W, ?_⟩
      simp [rho, bitA, List.append_assoc]

theorem rhoNA (W:List (Fin N)) :
    ¬ ∃ l s, rho₁ N W = l ++ [(0:Fin 2), 0, 0] ++ s:=by
  rintro ⟨l, s, h⟩
  have hm:rho₁ N W = l ++ [bitA, bitA] ++ (bitA :: s):=by
    simpa [bitA, List.append_assoc] using h
  obtain ⟨L, R, hW, hl⟩:=rhoMB hm
  subst W
  rw [rhoA, hl] at h
  have hR:rho₁ N R = [bitA, bitA, bitA] ++ s:=by
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h
  cases R with
  | nil=>simp [rho₁] at hR
  | cons j R =>
      rw [rhoC3] at hR
      have hk:j.val + 1 = Nat.succ j.val:=by omega
      rw [rho, hk, List.replicate_succ] at hR
      simp [bitA, bitB] at hR

private theorem rhoO {W X:List (Fin N)} {l s:List (Fin 2)}
    (hX:X ≠ []) (h:rho₁ N W = l ++ rho₁ N X ++ s) :
    ∃ L R, W = L ++ X ++ R ∧ l = rho₁ N L ∧ s = rho₁ N R:=by
  cases X with
  | nil=>contradiction
  | cons j X =>
      rw [rhoC3, ← List.append_assoc] at h
      have hm:rho₁ N W = l ++ [bitA, bitA] ++
          ((rho N j).drop 2 ++ rho₁ N X ++ s):=by
        simpa [rho, List.drop, List.append_assoc] using h
      obtain ⟨L, W', hW, hl⟩:=rhoMB hm
      subst W
      rw [hl] at h
      have hp:rho₁ N W' = rho₁ N (j :: X) ++ s:=by
        simpa only [rhoC3, rhoA, List.append_assoc,
          List.append_cancel_left_eq] using h
      obtain ⟨R, hW', hs⟩:=rhoP hp
      exact ⟨L, R, by simp [hW'], hl, hs⟩

def staF (F:Fin r → List (Fin N)) (i:Fin r):List (Fin 2) :=
  rho₁ N (F i)

def staE (E:Fin r → List (Fin N)) (i:Fin r):List (Fin 2) :=
  rho₁ N (E i)

def staS (F E:Fin r → List (Fin N)):ThuS (Fin 2) :=
  finS (staF F) (staE E)

@[simp] theorem staFL (F:Fin r → List (Fin N)) (i:Fin r) :
    (staF F i).length = (F i).length * (N + 4):=by
  simp [staF]

@[simp] theorem staEL (E:Fin r → List (Fin N)) (i:Fin r) :
    (staE E i).length = (E i).length * (N + 4):=by
  simp [staE]

theorem staFCL (F:Fin r → List (Fin N)) (p:ℕ)
    (hF:∀ i, (F i).length = p) (i:Fin r) :
    (staF F i).length = p * (N + 4):=by
  simp [hF]

theorem staECL (E:Fin r → List (Fin N)) (q:ℕ)
    (hE:∀ i, (E i).length = q) (i:Fin r) :
    (staE E i).length = q * (N + 4):=by
  simp [hE]

private theorem thuSE (F E:Fin r → List (Fin N))
    {X Y:List (Fin N)}
    (h:ThuS1 (finS F E) X Y) :
    ThuS1 (staS F E) (rho₁ N X) (rho₁ N Y):=by
  rcases h with ⟨l, s, x, y, ⟨i, hxy⟩, hwords⟩
  injection hxy with hx hy
  subst x
  subst y
  refine ⟨rho₁ N l, rho₁ N s, staF F i,
    staE E i, ⟨i, rfl⟩, ?_⟩
  rcases hwords with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact Or.inl ⟨by
      simpa [staF, rhoA] using congrArg (rho₁ N) hX,
    by simpa [staE, rhoA] using congrArg (rho₁ N) hY⟩
  · exact Or.inr ⟨by
      simpa [staE, rhoA] using congrArg (rho₁ N) hX,
    by simpa [staF, rhoA] using congrArg (rho₁ N) hY⟩

theorem decS (F E:Fin r → List (Fin N))
    (hF:∀ i, F i ≠ []) (hE:∀ i, E i ≠ []) {X:List (Fin N)}
    {W:List (Fin 2)}
    (h:ThuS1 (staS F E) (rho₁ N X) W) :
    ∃ Y, W = rho₁ N Y ∧ ThuS1 (finS F E) X Y:=by
  rcases h with ⟨l, s, x, y, ⟨i, hxy⟩, hwords⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases hwords with ⟨hX, hW⟩ | ⟨hX, hW⟩
  · obtain ⟨L, R, hX', hl, hs⟩ :=
      rhoO (hF i) hX
    refine ⟨L ++ E i ++ R, ?_, ?_⟩
    · calc
        W = l ++ staE E i ++ s:=hW
        _ = rho₁ N (L ++ E i ++ R):=by
          simp [staE, rhoA, hl, hs]
    · exact ⟨L, R, F i, E i, ⟨i, rfl⟩, Or.inl ⟨hX', rfl⟩⟩
  · obtain ⟨L, R, hX', hl, hs⟩ :=
      rhoO (hE i) hX
    refine ⟨L ++ F i ++ R, ?_, ?_⟩
    · calc
        W = l ++ staF F i ++ s:=hW
        _ = rho₁ N (L ++ F i ++ R):=by
          simp [staF, rhoA, hl, hs]
    · exact ⟨L, R, F i, E i, ⟨i, rfl⟩, Or.inr ⟨hX', rfl⟩⟩

theorem decTE (F E:Fin r → List (Fin N))
    (hF:∀ i, F i ≠ []) (hE:∀ i, E i ≠ []) {X:List (Fin N)}
    {W:List (Fin 2)}
    (h:ThuE (staS F E) (rho₁ N X) W) :
    ∃ Y, W = rho₁ N Y ∧ ThuE (finS F E) X Y:=by
  induction h with
  | refl=>exact ⟨X, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
      obtain ⟨Y, rfl, hXY⟩:=ih
      obtain ⟨Z, rfl, hYZ⟩:=decS F E hF hE hstep
      exact ⟨Z, rfl, hXY.tail hYZ⟩

theorem thuEI (F E:Fin r → List (Fin N))
    (hF:∀ i, F i ≠ []) (hE:∀ i, E i ≠ []) (X Y:List (Fin N)) :
    ThuE (finS F E) X Y ↔
      ThuE (staS F E) (rho₁ N X) (rho₁ N Y):=by
  constructor
  · intro h
    exact h.lift (rho₁ N) (fun _ _ hstep=>thuSE F E hstep)
  · intro h
    obtain ⟨Z, hYZ, hXZ⟩:=decTE F E hF hE h
    have:Y = Z:=rhoI1 hYZ
    simpa [this] using hXZ

def emb (F E:Fin r → List (Fin N)) (p q:ℕ)
    (hp:0 < p) (hq:0 < q)
    (hF:∀ i, (F i).length = p) (hE:∀ i, (E i).length = q) :
    EE (finS F E) (staS F E) where
  encode:=rho₁ N
  encC:=rhoC1 N
  thuEI:=fun X Y=>thuEI F E
    (fun i hnil=>by have:=hF i; simp [hnil] at this; omega)
    (fun i hnil=>by have:=hE i; simp [hnil] at this; omega) X Y

end BB
end MM
end Thue
end UU
end

-- GroupUndecidability.Thue.Matiyasevich.Compression
section
namespace UU
namespace Thue
namespace MM
namespace PP1

open PP2

variable {r:ℕ} {A:Type*}

def incI (i:Fin r):Fin (powC r) :=
  Fin.castLE (relCLPC r) i

@[simp] theorem padII (hr:0 < r) (i:Fin r) :
    padI hr (incI i) = i:=by
  apply Fin.ext
  simp [padI, incI, i.isLt]

theorem finSPS (hr:0 < r)
    (F E:Fin r → List A) :
    finS (padS hr F) (padS hr E) =
      finS F E:=by
  ext relation
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨padI hr i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨incI i, ?_⟩
    simp only [padS, padII]

end PP1
end MM
end Thue
end UU

namespace UU
namespace Thue
namespace MM
namespace PP

open PP3 BB PP2

variable {n r:ℕ}

def relC (n r:ℕ):ℕ:=r + (n + 1)

def lefR (F E:Fin r → List (Fin n)) :
    Fin (relC n r) → List (Fin 2) :=
  BB.staF (PP3.sta5 F E)

def rigR (F E:Fin r → List (Fin n)) :
    Fin (relC n r) → List (Fin 2) :=
  BB.staE (PP3.sta4 F E)

def lefW (F E:Fin r → List (Fin n)):ℕ :=
  PP3.p F E * (n + 5)

def rigW (F E:Fin r → List (Fin n)):ℕ :=
  PP3.q F E * (n + 5)

theorem relCP (n r:ℕ):0 < relC n r:=by
  simp [relC]

private theorem scaWP (k:ℕ) (hk:0 < k) :
    0 < k * (n + 5) :=
  Nat.mul_pos hk (by omega)

theorem lefWP (F E:Fin r → List (Fin n)) :
    0 < lefW F E :=
  scaWP _ (PP3.p_pos F E)

theorem rigWP (F E:Fin r → List (Fin n)) :
    0 < rigW F E:=by
  unfold rigW PP3.q
  exact scaWP _ (Nat.succ_pos _)

@[simp] theorem lefRL (F E:Fin r → List (Fin n))
    (i:Fin (relC n r)) :
    (lefR F E i).length = lefW F E:=by
  simpa [lefR, lefW, relC, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using
    BB.staFCL (PP3.sta5 F E)
      (PP3.p F E) (PP3.staL2 F E) i

@[simp] theorem rigRL (F E:Fin r → List (Fin n))
    (i:Fin (relC n r)) :
    (rigR F E i).length = rigW F E:=by
  simpa [rigR, rigW, relC, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using
    BB.staECL (PP3.sta4 F E)
      (PP3.q F E) (PP3.staL3 F E) i

theorem staN (F E:Fin r → List (Fin n))
    (i:Fin (relC n r)):PP3.sta5 F E i ≠ []:=by
  rw [← List.length_pos_iff, PP3.staL2 F E i]
  exact PP3.p_pos F E

theorem staN1 (F E:Fin r → List (Fin n))
    (i:Fin (relC n r)):PP3.sta4 F E i ≠ []:=by
  rw [← List.length_pos_iff, PP3.staL3 F E i]
  simp [PP3.q]

theorem lefRSA (F E:Fin r → List (Fin n))
    (i:Fin (relC n r)) :
    ∃ tail, lefR F E i = (0:Fin 2) :: 0 :: tail :=
  BB.rhoSA (staN F E i)

theorem rigRSA (F E:Fin r → List (Fin n))
    (i:Fin (relC n r)) :
    ∃ tail, rigR F E i = (0:Fin 2) :: 0 :: tail :=
  BB.rhoSA (staN1 F E i)

theorem rhoEB1 {N:ℕ} (W:List (Fin N)) (hW:W ≠ []) :
    ∃ init, BB.rho₁ N W = init ++ [(1:Fin 2)]:=by
  induction W with
  | nil=>exact (hW rfl).elim
  | cons j W ih =>
      cases W with
      | nil =>
          simpa [BB.rho₁] using BB.rhoEB j
      | cons k W =>
          obtain ⟨init, hinit⟩:=ih (by simp)
          refine ⟨BB.rho N j ++ init, ?_⟩
          rw [BB.rhoC3, hinit, List.append_assoc]

theorem lefREB (F E:Fin r → List (Fin n))
    (i:Fin (relC n r)) :
    ∃ init, lefR F E i = init ++ [(1:Fin 2)] :=
  rhoEB1 (PP3.sta5 F E i) (staN F E i)

theorem rigREB (F E:Fin r → List (Fin n))
    (i:Fin (relC n r)) :
    ∃ init, rigR F E i = init ++ [(1:Fin 2)] :=
  rhoEB1 (PP3.sta4 F E i) (staN1 F E i)

def emb (F E:Fin r → List (Fin n)) :
    EE (finS F E)
      (finS (lefR F E) (rigR F E)) :=
  EE.comp
    (BB.emb (PP3.sta5 F E) (PP3.sta4 F E)
      (PP3.p F E) (PP3.q F E)
      (PP3.p_pos F E)
      (by simp [PP3.q])
      (PP3.staL2 F E)
      (PP3.staL3 F E))
    (PP3.emb F E)

end PP
end MM
end Thue
end UU

namespace UU
namespace Thue
namespace MM
namespace CC

open PP3 BB PP2 PP

theorem noAINI {W:List PP2.A₂} :
    NoAAA W ↔ ¬ [a, a, a] <:+: W:=by
  constructor
  · intro h hinfix
    obtain ⟨l, r, hword⟩:=hinfix
    exact h ⟨l, r, hword.symm⟩
  · intro h ⟨l, r, hword⟩
    exact h ⟨l, r, hword.symm⟩

theorem noALB {W:List (Fin 2)}
    (h:¬ ∃ l r, W = l ++ [(0:Fin 2), 0, 0] ++ r) :
    NoAAA (lifB W):=by
  rw [noAINI]
  intro hinfix
  obtain ⟨Z, hZW, hmap⟩:=(List.infix_map_iff).mp hinfix
  have hZ:Z = [(0:Fin 2), 0, 0]:=by
    apply lifBI
    simpa [lifB, lifB1, a] using hmap.symm
  subst Z
  obtain ⟨l, r, hword⟩:=hZW
  exact h ⟨l, r, hword.symm⟩

private theorem triNIM (u:ℕ) :
    ¬ [a, a, a] <:+: ([a] ++ List.replicate u e):=by
  intro hinfix
  have hcount:=List.IsInfix.count_le a hinfix
  simp [a, e] at hcount
  have hzero:List.count a (List.replicate u e) = 0:=by
    rw [List.count_eq_zero]
    simp [a, e]
  have hzero':List.count (0:PP2.A₂)
      (List.replicate u 2) = 0:=by
    simpa [a, e] using hzero
  rw [hzero'] at hcount
  omega

theorem noAAM {W:List PP2.A₂}
    (hno:NoAAA W)
    (hend:W = [] ∨ ∃ init, W = init ++ [b]) (u:ℕ) :
    NoAAA (W ++ [a] ++ List.replicate u e):=by
  rw [noAINI] at hno ⊢
  rw [List.append_assoc, List.infix_append_iff]
  rintro (hinW | hinMarker | ⟨l₁, l₂, hsplit, hl₁, hl₂⟩)
  · exact hno hinW
  · exact triNIM u hinMarker
  · by_cases hl₁nil:l₁ = []
    · subst l₁
      simp only [List.nil_append] at hsplit
      subst l₂
      exact triNIM u hl₂.isInfix
    · have hl₁prefix:l₁ <+: List.replicate 3 a:=by
        refine ⟨l₂, ?_⟩
        simpa using hsplit.symm
      have hl₁rep:l₁ = List.replicate l₁.length a :=
        (List.prefix_replicate_iff.mp hl₁prefix).2
      have hl₁pos:1 ≤ l₁.length :=
        List.length_pos_iff.mpr hl₁nil
      have haSuffix:[a] <:+ l₁:=by
        rw [hl₁rep]
        exact List.suffix_replicate_iff.mpr
          ⟨by simpa using hl₁pos, by simp⟩
      have haW:[a] <:+ W:=haSuffix.trans hl₁
      rcases hend with rfl | ⟨init, rfl⟩
      · simp at haW
      · have hab:a = b :=
          List.singleton_suffix_append_singleton_iff.mp haW
        exact (by decide:a ≠ b) hab

theorem noAER {N u:ℕ} (W:List (Fin N)) :
    NoAAA (PP2.encode u (BB.rho₁ N W)):=by
  apply noAAM
  · exact noALB (BB.rhoNA W)
  · cases W with
    | nil=>exact Or.inl rfl
    | cons x W =>
        right
        obtain ⟨init, hinit⟩:=PP.rhoEB1 (x :: W) (by simp)
        refine ⟨lifB init, ?_⟩
        rw [hinit, lifBA]
        simp [lifB, lifB1, b]

variable {n r:ℕ}

def u (n r:ℕ):ℕ:=exp (PP.relC n r)

def t (n r:ℕ):ℕ:=powC (PP.relC n r)

theorem t_pos (n r:ℕ):0 < t n r :=
  powCP (PP.relC n r)

def padLR (F E:Fin r → List (Fin n)) :
    Fin (t n r) → List (Fin 2) :=
  padS (PP.relCP n r)
    (PP.lefR F E)

def padRR (F E:Fin r → List (Fin n)) :
    Fin (t n r) → List (Fin 2) :=
  padS (PP.relCP n r)
    (PP.rigR F E)

def binS (F E:Fin r → List (Fin n)):ThuS (Fin 2) :=
  finS (padLR F E) (padRR F E)

theorem binSEU (F E:Fin r → List (Fin n)) :
    binS F E =
      finS (PP.lefR F E)
        (PP.rigR F E):=by
  unfold binS padLR padRR
  exact PP1.finSPS
    (PP.relCP n r)
    (PP.lefR F E) (PP.rigR F E)

@[simp] theorem padLRL (F E:Fin r → List (Fin n))
    (i:Fin (t n r)) :
    (padLR F E i).length = PP.lefW F E :=
  PP.lefRL F E _

@[simp] theorem padRRL (F E:Fin r → List (Fin n))
    (i:Fin (t n r)) :
    (padRR F E i).length = PP.rigW F E :=
  PP.rigRL F E _

theorem padLRSA (F E:Fin r → List (Fin n))
    (i:Fin (t n r)) :
    ∃ tail, padLR F E i = (0:Fin 2) :: 0 :: tail :=
  PP.lefRSA F E _

theorem padRRSA (F E:Fin r → List (Fin n))
    (i:Fin (t n r)) :
    ∃ tail, padRR F E i = (0:Fin 2) :: 0 :: tail :=
  PP.rigRSA F E _

theorem padLREB (F E:Fin r → List (Fin n))
    (i:Fin (t n r)) :
    ∃ init, padLR F E i = init ++ [(1:Fin 2)] :=
  PP.lefREB F E _

theorem padRREB (F E:Fin r → List (Fin n))
    (i:Fin (t n r)) :
    ∃ init, padRR F E i = init ++ [(1:Fin 2)] :=
  PP.rigREB F E _

theorem decBR (F E:Fin r → List (Fin n))
    (X:List (Fin n)) {W:List (Fin 2)}
    (h:ThuE (binS F E)
      ((PP.emb F E).encode X) W) :
    ∃ Z:List (Fin (n + 1)),
      W = BB.rho₁ (n + 1) Z ∧
      ThuE (PP3.sta F E) (PP3.encode F E X) Z:=by
  have h':ThuE
      (finS (PP.lefR F E)
        (PP.rigR F E))
      (BB.rho₁ (n + 1) (PP3.encode F E X)) W:=by
    rw [binSEU] at h
    have hencode :
        (PP.emb F E).encode X =
          BB.rho₁ (n + 1) (PP3.encode F E X):=rfl
    simpa only [hencode] using h
  simpa [PP.lefR, PP.rigR,
    BB.staS, PP3.sta] using
    (BB.decTE (PP3.sta5 F E) (PP3.sta4 F E)
      (PP.staN F E)
      (PP.staN1 F E) h')

theorem noAOBR (F E:Fin r → List (Fin n))
    (X:List (Fin n)) {W:List (Fin 2)}
    (h:ThuE (binS F E)
      ((PP.emb F E).encode X) W) :
    NoAAA (PP2.encode (u n r) W):=by
  obtain ⟨Z, rfl, _⟩:=decBR F E X h
  exact noAER Z

def lefL (F E:Fin r → List (Fin n)):List PP2.A₂ :=
  lifB (tra (PP.lefW F E)
    (padLR F E))

def rigL (F E:Fin r → List (Fin n)):List PP2.A₂ :=
  lifB (tra (PP.rigW F E)
    (padRR F E))

@[simp] theorem lefLEC (F E:Fin r → List (Fin n)) :
    eC1 (lefL F E) = 0:=by
  simp [lefL]

@[simp] theorem rigLEC (F E:Fin r → List (Fin n)) :
    eC1 (rigL F E) = 0:=by
  simp [rigL]

theorem lefLL (F E:Fin r → List (Fin n)) :
    (lefL F E).length = PP.lefW F E * t n r:=by
  simp [lefL, lifB, traL]

theorem rigLL (F E:Fin r → List (Fin n)) :
    (rigL F E).length = PP.rigW F E * t n r:=by
  simp [rigL, lifB, traL]

theorem lefLNN (F E:Fin r → List (Fin n)) :
    lefL F E ≠ []:=by
  rw [← List.length_pos_iff, lefLL]
  exact Nat.mul_pos (PP.lefWP F E) (t_pos n r)

theorem rigLNN (F E:Fin r → List (Fin n)) :
    rigL F E ≠ []:=by
  rw [← List.length_pos_iff, rigLL]
  exact Nat.mul_pos (PP.rigWP F E) (t_pos n r)

def U₃ (F E:Fin r → List (Fin n)):List (Fin 2):=rho₂ (lefL F E)

def V₃ (F E:Fin r → List (Fin n)):List (Fin 2):=rho₂ (rigL F E)

theorem U₃NN (F E:Fin r → List (Fin n)):U₃ F E ≠ [] :=
  rhoNN (lefLNN F E)

theorem V₃NN (F E:Fin r → List (Fin n)):V₃ F E ≠ [] :=
  rhoNN (rigLNN F E)

def priE (F E:Fin r → List (Fin n))
    (W:List (Fin n)):List PP2.A₂ :=
  PP2.encode (u n r) ((PP.emb F E).encode W)

def fulE (F E:Fin r → List (Fin n))
    (W:List (Fin n)):List (Fin 2) :=
  rho₂ (priE F E W)

theorem fulEC (F E:Fin r → List (Fin n)) :
    Computable (fulE F E) :=
  rhoC2.comp
    ((PP2.encC (u n r)).comp
      (PP.emb F E).encC)

theorem fulENN (F E:Fin r → List (Fin n))
    (W:List (Fin n)):fulE F E W ≠ []:=by
  apply rhoNN
  exact PP2.encNN _ _

structure PriB (F E:Fin r → List (Fin n)):Prop where
  lefS:LonS (2 * t n r) (lefL F E)
  rigS:LonS (2 * t n r) (rigL F E)
  thuEI:∀ X Y:List (Fin n),
    ThuE (finS F E) X Y ↔
      ThuE (sta1 (lefL F E) (rigL F E))
        (priE F E X) (priE F E Y)
  reachableNoAAA:∀ X:List (Fin n),
    ReaNA (lefL F E) (rigL F E)
      (priE F E X)

def embOB (F E:Fin r → List (Fin n))
    (bridge:PriB F E) :
    EE (finS F E) (basS (U₃ F E) (V₃ F E)) where
  encode:=fulE F E
  encC:=fulEC F E
  thuEI:=by
    intro X Y
    apply (bridge.thuEI X Y).trans
    have hcount:eC1 (priE F E X) = u n r :=
      PP2.encEC _ _
    have hrun:LonRR (u n r) (2 * t n r):=by
      simpa [t, u, powC] using lonRRTP (u n r)
    have hfinal:=rhoIOPI
      (u:=u n r) (run:=2 * t n r)
      (L:=lefL F E) (M:=rigL F E)
      (X:=priE F E X)
      (hLM:=by simp)
      (hX:=hcount)
      (bridge.reachableNoAAA X)
      hrun
      bridge.lefS bridge.rigS (priE F E Y)
    simpa [U₃, V₃, fulE] using hfinal

theorem comTOPB
    (bridges:∀ (n r:ℕ), 0 < n → 0 < r →
      (F E:Fin r → List (Fin n)) → PriB F E) :
    ComT:=by
  intro n r hn hr F E
  refine ⟨U₃ F E, V₃ F E, U₃NN F E, V₃NN F E,
    embOB F E (bridges n r hn hr F E), ?_⟩
  exact fulENN F E

end CC
end MM
end Thue
end UU
end

-- GroupUndecidability.Thue.Matiyasevich.RowSelection
section
namespace UU
namespace Thue
namespace MM
namespace PP2
namespace RS

def selO {α:Type*}:List α → List α
  | _ :: y :: rest=>y :: selO rest
  | _=>[]

def thin {α:Type*}:ℕ → List α → List α
  | 0, W=>W
  | u + 1, W=>selO (thin u W)

@[simp] theorem selON {α:Type*}:selO ([]:List α) = []:=rfl

@[simp] theorem selOCC {α:Type*} (x y:α) (W:List α) :
    selO (x :: y :: W) = y :: selO W:=rfl

@[simp] theorem thiS {α:Type*} (u:ℕ) (W:List α) :
    thin (u + 1) W = selO (thin u W):=rfl

@[simp] theorem thin_nil {α:Type*} (u:ℕ):thin u ([]:List α) = []:=by
  induction u with
  | zero=>rfl
  | succ u ih=>rw [thiS, ih, selON]

theorem selOL {α:Type*} (W:List α) :
    (selO W).length = W.length / 2:=by
  induction W using List.twoStepInduction with
  | nil=>simp [selO]
  | singleton x=>simp [selO]
  | cons_cons x y W ih _ =>
      simp only [selOCC, List.length_cons, ih]
      omega

theorem selOGD {α:Type*} (W:List α) (i:ℕ) (d:α) :
    (selO W).getD i d = W.getD (2 * i + 1) d:=by
  induction W using List.twoStepInduction generalizing i with
  | nil=>simp [selO]
  | singleton x =>
      cases i <;> simp [selO]
  | cons_cons x y W ih _ =>
      cases i with
      | zero=>simp [selO]
      | succ i =>
          simpa [selO, Nat.mul_succ, Nat.add_assoc] using ih (i:=i)

theorem thiL {α:Type*} (u:ℕ) (W:List α) :
    (thin u W).length = W.length / 2 ^ u:=by
  induction u with
  | zero=>simp [thin]
  | succ u ih =>
      rw [thiS, selOL, ih, Nat.div_div_eq_div_mul]
      simp [pow_succ, Nat.mul_comm]

theorem thiGD {α:Type*} (u:ℕ) (W:List α) (i:ℕ) (d:α) :
    (thin u W).getD i d = W.getD (2 ^ u * (i + 1) - 1) d:=by
  induction u generalizing i with
  | zero=>simp [thin]
  | succ u ih =>
      rw [thiS, selOGD, ih]
      congr 1
      simp only [pow_succ]
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      simp [Nat.mul_assoc]

theorem selOAOE {α:Type*} (X Y:List α)
    (heven:2 ∣ X.length) :
    selO (X ++ Y) = selO X ++ selO Y:=by
  induction X using List.twoStepInduction with
  | nil=>rfl
  | singleton x =>
      obtain ⟨k, hk⟩:=heven
      simp at hk
      omega
  | cons_cons x y X ih _ =>
      have htail:2 ∣ X.length:=by
        obtain ⟨k, hk⟩:=heven
        refine ⟨k - 1, ?_⟩
        simp only [List.length_cons] at hk
        omega
      simp [selO, ih htail]

theorem thiAOD {α:Type*} (u:ℕ) (X Y:List α)
    (hdiv:2 ^ u ∣ X.length) :
    thin u (X ++ Y) = thin u X ++ thin u Y:=by
  induction u generalizing X with
  | zero=>rfl
  | succ u ih =>
      obtain ⟨k, hk⟩:=hdiv
      have hdiv':2 ^ u ∣ X.length:=by
        refine ⟨2 * k, ?_⟩
        rw [hk, pow_succ]
        simp [Nat.mul_assoc]
      have heven:2 ∣ (thin u X).length:=by
        refine ⟨k, ?_⟩
        rw [thiL, hk, pow_succ]
        simp [Nat.mul_assoc]
      simp only [thiS]
      rw [ih X hdiv']
      exact selOAOE (thin u X) (thin u Y) heven

theorem thiSC {α:Type*} (u:ℕ) (W:List α) :
    thin (u + 1) W = thin u (selO W):=by
  induction u with
  | zero=>rfl
  | succ u ih =>
      rw [thiS, ih, thiS]

def exp1 (u:ℕ):List (Fin 2) → List (Fin 2)
  | []=>[]
  | x :: W=>List.replicate (2 ^ u - 1) 0 ++ x :: exp1 u W

@[simp] theorem expC (u:ℕ) (x:Fin 2) (W:List (Fin 2)) :
    exp1 u (x :: W) =
      List.replicate (2 ^ u - 1) 0 ++ x :: exp1 u W:=rfl

theorem expL (u:ℕ) (W:List (Fin 2)) :
    (exp1 u W).length = W.length * 2 ^ u:=by
  induction W with
  | nil=>simp [exp1]
  | cons x W ih =>
      simp only [expC, List.length_append, List.length_replicate,
        List.length_cons, ih]
      have hpow:0 < 2 ^ u:=pow_pos (by omega) u
      rw [Nat.succ_mul]
      omega

theorem expLD (u:ℕ) (W:List (Fin 2)) :
    2 ^ u ∣ (exp1 u W).length:=by
  refine ⟨W.length, ?_⟩
  rw [expL, Nat.mul_comm]

theorem selOEB (k:ℕ) (x:Fin 2) :
    selO (List.replicate (2 * k + 1) 0 ++ [x]) =
      List.replicate k 0 ++ [x]:=by
  induction k with
  | zero=>rfl
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega,
        List.replicate_add]
      change selO
          ((0:Fin 2) :: 0 :: (List.replicate (2 * k + 1) 0 ++ [x])) =
        0 :: (List.replicate k 0 ++ [x])
      rw [selOCC, ih]

theorem thiEB (u:ℕ) (x:Fin 2) :
    thin u (List.replicate (2 ^ u - 1) 0 ++ [x]) = [x]:=by
  induction u with
  | zero=>rfl
  | succ u ih =>
      rw [thiSC]
      have hpow:0 < 2 ^ u:=pow_pos (by omega) u
      rw [show 2 ^ (u + 1) - 1 = 2 * (2 ^ u - 1) + 1 by
        rw [pow_succ]
        omega]
      rw [selOEB, ih]

@[simp] theorem thiE (u:ℕ) (W:List (Fin 2)) :
    thin u (exp1 u W) = W:=by
  induction W with
  | nil=>exact thin_nil u
  | cons x W ih =>
      rw [expC]
      change thin u
        (List.replicate (2 ^ u - 1) 0 ++ ([x] ++ exp1 u W)) = x :: W
      rw [← List.append_assoc]
      rw [thiAOD]
      · rw [thiEB, ih]
        rfl
      · simp only [List.length_append, List.length_replicate,
          List.length_singleton]
        rw [Nat.sub_add_cancel (by
          exact pow_pos (by decide:0 < (2:ℕ)) u)]

theorem colGD {t:ℕ} (rows:Fin t → List (Fin 2))
    (col:ℕ) (i:Fin t) :
    (col1 rows col).getD i.val 0 = (rows i).getD col 0:=by
  simp [col1, i.isLt]

theorem colFGD {t:ℕ} (rows:Fin t → List (Fin 2))
    (start width col:ℕ) (i:Fin t) (hcol:col < width) :
    (colF rows start width).getD (col * t + i.val) 0 =
      (rows i).getD (start + col) 0:=by
  induction width generalizing start col with
  | zero=>omega
  | succ width ih =>
      cases col with
      | zero =>
          rw [colFS]
          simp only [zero_mul, zero_add]
          rw [List.getD_append (col1 rows start)
            (colF rows (start + 1) width) 0 i.val]
          · simpa using colGD rows start i
          · rw [colL]
            exact i.isLt
      | succ col =>
          rw [colFS]
          rw [List.getD_append_right (col1 rows start)
            (colF rows (start + 1) width) 0
            ((col + 1) * t + i.val)]
          · have hcol':col < width:=by omega
            have h:=ih (start:=start + 1) (col:=col) hcol'
            simpa [colL, Nat.succ_mul, Nat.add_assoc,
              Nat.add_comm, Nat.add_left_comm] using h
          · rw [colL]
            rw [Nat.succ_mul]
            omega

theorem traGD {t width:ℕ}
    (rows:Fin t → List (Fin 2)) (col:ℕ) (i:Fin t)
    (hcol:col < width) :
    (tra width rows).getD (col * t + i.val) 0 =
      (rows i).getD col 0:=by
  simpa [tra] using colFGD rows 0 width col i hcol

def padTL {t:ℕ} (width:ℕ)
    (rows:Fin t → List (Fin 2)) (j:Fin t) (z:Fin 2):List (Fin 2) :=
  List.replicate (t - 1 - j.val) 0 ++
    tra width rows ++ List.replicate j.val 0 ++ [z]

theorem padTLL {t width:ℕ}
    (rows:Fin t → List (Fin 2)) (j:Fin t) (z:Fin 2) :
    (padTL width rows j z).length = (width + 1) * t:=by
  simp only [padTL, List.length_append, List.length_replicate,
    List.length_singleton, traL]
  have hj:j.val < t:=j.isLt
  rw [Nat.add_mul]
  omega

theorem padTLGDR {t width:ℕ}
    (rows:Fin t → List (Fin 2)) (j:Fin t) (z:Fin 2) (ht:0 < t)
    (col:ℕ) (hcol:col < width) :
    (padTL width rows j z).getD (t * (col + 1) - 1) 0 =
      (rows j).getD col 0:=by
  have hmul:t * (col + 1) = t * col + t:=by
    simp [Nat.mul_add]
  have hleft:t - 1 - j.val ≤ t * (col + 1) - 1:=by
    rw [hmul]
    omega
  have hshift :
      t * (col + 1) - 1 - (t - 1 - j.val) = col * t + j.val:=by
    rw [hmul, Nat.mul_comm t col]
    omega
  rw [show padTL width rows j z =
      List.replicate (t - 1 - j.val) 0 ++
        (tra width rows ++ (List.replicate j.val 0 ++ [z])) by
    simp [padTL, List.append_assoc]]
  rw [List.getD_append_right
    (List.replicate (t - 1 - j.val) 0)
    (tra width rows ++ (List.replicate j.val 0 ++ [z])) 0
    (t * (col + 1) - 1)]
  · rw [List.length_replicate, hshift]
    rw [List.getD_append (tra width rows)
      (List.replicate j.val 0 ++ [z]) 0 (col * t + j.val)]
    · exact traGD rows col j hcol
    · rw [traL]
      have hstep:col * t + j.val < (col + 1) * t:=by
        rw [Nat.succ_mul]
        omega
      have hbound:(col + 1) * t ≤ width * t :=
        Nat.mul_le_mul_right t (Nat.succ_le_iff.mpr hcol)
      exact hstep.trans_le hbound
  · simpa using hleft

theorem padTLGDL {t width:ℕ}
    (rows:Fin t → List (Fin 2)) (j:Fin t) (z:Fin 2) (ht:0 < t) :
    (padTL width rows j z).getD
      (t * (width + 1) - 1) 0 = z:=by
  have hmul:t * (width + 1) = t * width + t:=by
    simp [Nat.mul_add]
  have hleft:t - 1 - j.val ≤ t * (width + 1) - 1:=by
    rw [hmul]
    omega
  have hshift :
      t * (width + 1) - 1 - (t - 1 - j.val) = width * t + j.val:=by
    rw [hmul, Nat.mul_comm t width]
    omega
  rw [show padTL width rows j z =
      List.replicate (t - 1 - j.val) 0 ++
        (tra width rows ++ (List.replicate j.val 0 ++ [z])) by
    simp [padTL, List.append_assoc]]
  rw [List.getD_append_right
    (List.replicate (t - 1 - j.val) 0)
    (tra width rows ++ (List.replicate j.val 0 ++ [z])) 0
    (t * (width + 1) - 1)]
  · rw [List.length_replicate, hshift]
    rw [List.getD_append_right (tra width rows)
      (List.replicate j.val 0 ++ [z]) 0 (width * t + j.val)]
    · rw [traL, Nat.add_sub_cancel_left]
      rw [List.getD_append_right (List.replicate j.val 0) [z] 0 j.val]
      · simp
      · simp
    · rw [traL]
      omega
  · simpa using hleft

theorem thiPTL (u width:ℕ)
    (rows:Fin (2 ^ u) → List (Fin 2)) (j:Fin (2 ^ u))
    (z:Fin 2) (hlen:∀ i, (rows i).length = width) :
    thin u (padTL width rows j z) = rows j ++ [z]:=by
  apply List.ext_getElem
  · rw [thiL, padTLL]
    simp [hlen j]
  · intro n hthin htarget
    have hgetD :
        (thin u (padTL width rows j z)).getD n 0 =
          (rows j ++ [z]).getD n 0:=by
      rw [thiGD]
      by_cases hn:n < width
      · calc
          (padTL width rows j z).getD
              (2 ^ u * (n + 1) - 1) 0 =
              (rows j).getD n 0 :=
            padTLGDR rows j z
              (pow_pos (by omega) u) n hn
          _ = (rows j ++ [z]).getD n 0:=by
            rw [List.getD_append (rows j) [z] 0 n (by
              simpa [hlen j] using hn)]
      · have hnle:n ≤ width:=by
          have:n < width + 1:=by simpa [hlen j] using htarget
          omega
        have hnwidth:n = width:=by omega
        subst n
        calc
          (padTL width rows j z).getD
              (2 ^ u * (width + 1) - 1) 0 = z :=
            padTLGDL rows j z (pow_pos (by omega) u)
          _ = (rows j ++ [z]).getD width 0:=by
            rw [List.getD_append_right (rows j) [z] 0 width (by
              simp [hlen j])]
            simp [hlen j]
    exact (List.getD_eq_getElem _ _ hthin).symm.trans
      (hgetD.trans (List.getD_eq_getElem _ _ htarget))

theorem pusELBE (W:List (Fin 2)) (v:ℕ)
    (heven:2 ∣ W.length) :
    pushE (lifB W ++ List.replicate v e) =
      lifB (selO W) ++ List.replicate (v + 1) e:=by
  induction W using List.twoStepInduction with
  | nil =>
      simp [lifB, selO, List.replicate_succ]
  | singleton x =>
      obtain ⟨k, hk⟩:=heven
      simp at hk
      omega
  | cons_cons x y W ih _ =>
      have htail:2 ∣ W.length:=by
        obtain ⟨k, hk⟩:=heven
        refine ⟨k - 1, ?_⟩
        simp only [List.length_cons] at hk
        omega
      have hih:=ih htail
      fin_cases x <;> fin_cases y
      · change pushE (a :: a ::
            (lifB W ++ List.replicate v e)) =
          a :: (lifB (selO W) ++ List.replicate (v + 1) e)
        rw [pushE_aa, hih]
      · change pushE (a :: b ::
            (lifB W ++ List.replicate v e)) =
          b :: (lifB (selO W) ++ List.replicate (v + 1) e)
        rw [pushE_ab, hih]
      · change pushE (b :: a ::
            (lifB W ++ List.replicate v e)) =
          a :: (lifB (selO W) ++ List.replicate (v + 1) e)
        rw [pushE_ba, hih]
      · change pushE (b :: b ::
            (lifB W ++ List.replicate v e)) =
          b :: (lifB (selO W) ++ List.replicate (v + 1) e)
        rw [pushE_bb, hih]

theorem firNRELB (u:ℕ) (W:List (Fin 2))
    (hdiv:2 ^ u ∣ W.length) :
    firN (List.replicate u e ++ lifB W) =
      lifB (thin u W) ++ List.replicate u e:=by
  induction u generalizing W with
  | zero =>
      simpa [thin, firN] using firNLBA W []
  | succ u ih =>
      obtain ⟨k, hk⟩:=hdiv
      have hdiv':2 ^ u ∣ W.length:=by
        refine ⟨2 * k, ?_⟩
        rw [hk, pow_succ]
        simp [Nat.mul_assoc]
      have heven:2 ∣ (thin u W).length:=by
        refine ⟨k, ?_⟩
        rw [thiL, hk, pow_succ]
        simp [Nat.mul_assoc]
      rw [List.replicate_succ, List.cons_append, firNEC,
        ih W hdiv', thiS]
      exact pusELBE (thin u W) u heven

theorem colFL1 {t:ℕ}
    (rows:Fin t → List (Fin 2)) (start k:ℕ) :
    colF rows start (k + 1) =
      colF rows start k ++ col1 rows (start + k):=by
  induction k generalizing start with
  | zero=>simp [colF]
  | succ k ih =>
      change col1 rows start ++ colF rows (start + 1) (k + 1) =
        (col1 rows start ++ colF rows (start + 1) k) ++
          col1 rows (start + (k + 1))
      rw [ih, List.append_assoc]
      congr 2
      congr 1
      omega

theorem colL1 {t width:ℕ}
    (rows:Fin t → List (Fin 2))
    (hwidth:0 < width)
    (hlen:∀ i, (rows i).length = width)
    (hend:∀ i, ∃ init, rows i = init ++ [(1:Fin 2)]) :
    col1 rows (width - 1) = List.replicate t 1:=by
  unfold col1
  have hfun :
      (fun i:Fin t=>(rows i).getD (width - 1) 0) =
        fun _=>(1:Fin 2):=by
    funext i
    obtain ⟨init, hi⟩:=hend i
    have hinit:init.length = width - 1:=by
      have h:=hlen i
      rw [hi] at h
      simp only [List.length_append, List.length_singleton] at h
      omega
    rw [hi, ← hinit]
    simp
  rw [hfun, List.ofFn_const]

theorem traEB {t width:ℕ}
    (rows:Fin t → List (Fin 2))
    (ht:0 < t) (hwidth:0 < width)
    (hlen:∀ i, (rows i).length = width)
    (hend:∀ i, ∃ init, rows i = init ++ [(1:Fin 2)]) :
    ∃ init, tra width rows = init ++ [(1:Fin 2)]:=by
  obtain ⟨t, rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  obtain ⟨width, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hwidth)
  rw [tra, colFL1]
  have hcol:col1 rows width = List.replicate (t + 1) 1:=by
    simpa using colL1 rows (by omega) hlen hend
  simp only [Nat.zero_add]
  rw [hcol, List.replicate_succ']
  refine ⟨colF rows 0 width ++ List.replicate t 1, ?_⟩
  simp only [List.append_assoc]

theorem lifBTEB {t width:ℕ}
    (rows:Fin t → List (Fin 2))
    (ht:0 < t) (hwidth:0 < width)
    (hlen:∀ i, (rows i).length = width)
    (hend:∀ i, ∃ init, rows i = init ++ [(1:Fin 2)]) :
    ∃ init, lifB (tra width rows) = init ++ [b]:=by
  obtain ⟨init, hinit⟩:=traEB rows ht hwidth hlen hend
  refine ⟨lifB init, ?_⟩
  rw [hinit, lifBA]
  simp [lifB, lifB1, b]

end RS
end PP2
end MM
end Thue
end UU

namespace UU
namespace Thue
namespace MM
namespace PP2
namespace RS

def affS (u:ℕ) (j:Fin (2 ^ u)) (W:List (Fin 2)) :
    List (Fin 2) :=
  thin u (List.replicate (2 ^ u - 1 - j.val) 0 ++ W)

theorem affSL (u:ℕ) (j:Fin (2 ^ u))
    (W:List (Fin 2)) :
    (affS u j W).length =
      (2 ^ u - 1 - j.val + W.length) / 2 ^ u:=by
  rw [affS, thiL]
  simp only [List.length_append, List.length_replicate]

theorem affSGD (u:ℕ) (j:Fin (2 ^ u))
    (W:List (Fin 2)) (k:ℕ) :
    (affS u j W).getD k 0 =
      W.getD (2 ^ u * k + j.val) 0:=by
  rw [affS, thiGD]
  have hpow:0 < 2 ^ u:=pow_pos (by omega) u
  have hj:j.val < 2 ^ u:=j.isLt
  have hjle:j.val ≤ 2 ^ u - 1:=by omega
  have hprefix_le:2 ^ u - 1 - j.val ≤ 2 ^ u - 1 :=
    Nat.sub_le _ _
  have hperiod_le:2 ^ u ≤ 2 ^ u * (k + 1):=by
    calc
      2 ^ u = 2 ^ u * 1:=by simp
      _ ≤ 2 ^ u * (k + 1):=Nat.mul_le_mul_left _ (by omega)
  have hprefix :
      2 ^ u - 1 - j.val ≤ 2 ^ u * (k + 1) - 1 :=
    hprefix_le.trans (Nat.sub_le_sub_right hperiod_le 1)
  rw [List.getD_append_right
    (List.replicate (2 ^ u - 1 - j.val) 0) W 0
    (2 ^ u * (k + 1) - 1)]
  · simp only [List.length_replicate]
    rw [show 2 ^ u * (k + 1) - 1 - (2 ^ u - 1 - j.val) =
        2 ^ u * k + j.val by
      rw [Nat.mul_succ]
      have hcancel:2 ^ u - 1 - j.val + j.val = 2 ^ u - 1 :=
        Nat.sub_add_cancel hjle
      omega]
  · simpa using hprefix

theorem affSTA
    (u width:ℕ) (rows:Fin (2 ^ u) → List (Fin 2))
    (j:Fin (2 ^ u)) (R:List (Fin 2))
    (hlen:∀ i, (rows i).length = width) :
    affS u j (tra width rows ++ R) =
      rows j ++ affS u j R:=by
  apply List.ext_getElem
  · rw [affSL, List.length_append, traL,
      List.length_append, hlen, affSL]
    have hpow:0 < 2 ^ u:=pow_pos (by omega) u
    have harith :
        2 ^ u - 1 - j.val + (width * 2 ^ u + R.length) =
          (2 ^ u - 1 - j.val + R.length) + width * 2 ^ u:=by
      omega
    rw [harith, Nat.add_mul_div_right _ _ hpow]
    omega
  · intro k hkLeft hkRight
    have hgetD :
        (affS u j (tra width rows ++ R)).getD k 0 =
          (rows j ++ affS u j R).getD k 0:=by
      rw [affSGD]
      by_cases hk:k < width
      · rw [List.getD_append (tra width rows) R 0
            (2 ^ u * k + j.val)]
        · rw [show 2 ^ u * k + j.val = k * 2 ^ u + j.val by
              rw [Nat.mul_comm]]
          rw [traGD rows k j hk]
          rw [List.getD_append (rows j) (affS u j R) 0 k
            (by simpa [hlen j] using hk)]
        · rw [traL]
          calc
            2 ^ u * k + j.val < 2 ^ u * k + 2 ^ u :=
              Nat.add_lt_add_left j.isLt _
            _ = (k + 1) * 2 ^ u:=by
              rw [Nat.add_mul, one_mul, Nat.mul_comm (2 ^ u) k]
            _ ≤ width * 2 ^ u :=
              Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr hk)
      · have hwidth:width ≤ k:=by omega
        rw [List.getD_append_right (tra width rows) R 0
            (2 ^ u * k + j.val)]
        · rw [traL]
          have hshift :
              2 ^ u * k + j.val - width * 2 ^ u =
                2 ^ u * (k - width) + j.val:=by
            have hkdecomp:width + (k - width) = k :=
              Nat.add_sub_of_le hwidth
            have hmul :
                2 ^ u * k =
                  2 ^ u * width + 2 ^ u * (k - width):=by
              calc
                2 ^ u * k = 2 ^ u * (width + (k - width)):=by
                  rw [hkdecomp]
                _ = 2 ^ u * width + 2 ^ u * (k - width) :=
                  Nat.mul_add _ _ _
            calc
              2 ^ u * k + j.val - width * 2 ^ u =
                  (width * 2 ^ u +
                    (2 ^ u * (k - width) + j.val)) - width * 2 ^ u:=by
                      rw [hmul, Nat.mul_comm (2 ^ u) width]
                      omega
              _ = 2 ^ u * (k - width) + j.val:=by
                omega
          rw [hshift, ← affSGD]
          rw [List.getD_append_right (rows j) (affS u j R) 0 k
            (by simpa [hlen j] using hwidth)]
          congr 2
          rw [hlen j]
        · rw [traL]
          calc
            width * 2 ^ u ≤ k * 2 ^ u :=
              Nat.mul_le_mul_right _ hwidth
            _ = 2 ^ u * k:=Nat.mul_comm _ _
            _ ≤ 2 ^ u * k + j.val:=Nat.le_add_right _ _
    exact (List.getD_eq_getElem _ _ hkLeft).symm.trans
      (hgetD.trans (List.getD_eq_getElem _ _ hkRight))

private def higP (u:ℕ) (j:Fin (2 ^ u)):Fin (2 ^ (u + 1)) :=
  ⟨j.val + 2 ^ u, by
    rw [pow_succ]
    have:=j.isLt
    omega⟩

private def lowP (u:ℕ) (j:Fin (2 ^ u)):Fin (2 ^ (u + 1)) :=
  ⟨j.val, by
    rw [pow_succ]
    have:=j.isLt
    have hpow:0 < 2 ^ u:=pow_pos (by omega) u
    omega⟩

private theorem selOASH
    (u:ℕ) (j:Fin (2 ^ u)) (W:List (Fin 2)) :
    selO (affS u j W) =
      affS (u + 1) (higP u j) W:=by
  have hprefix :
      2 ^ (u + 1) - 1 - (higP u j).val =
        2 ^ u - 1 - j.val:=by
    change 2 ^ (u + 1) - 1 - (j.val + 2 ^ u) =
      2 ^ u - 1 - j.val
    rw [pow_succ]
    have:=j.isLt
    omega
  unfold affS
  rw [hprefix, thiS]

private theorem selOCASL
    (u:ℕ) (x:Fin 2) (j:Fin (2 ^ u)) (W:List (Fin 2)) :
    selO (x :: affS u j W) =
      affS (u + 1) (lowP u j) W:=by
  have hprefix :
      2 ^ (u + 1) - 1 - (lowP u j).val =
        2 ^ u + (2 ^ u - 1 - j.val):=by
    change 2 ^ (u + 1) - 1 - j.val =
      2 ^ u + (2 ^ u - 1 - j.val)
    rw [pow_succ]
    have:=j.isLt
    omega
  have hreplicate :
      List.replicate
          (2 ^ (u + 1) - 1 - (lowP u j).val) (0:Fin 2) =
        List.replicate (2 ^ u) 0 ++
          List.replicate (2 ^ u - 1 - j.val) 0:=by
    rw [hprefix, List.replicate_add]
  have hperiod :
      thin u (List.replicate (2 ^ u) (0:Fin 2)) = [0]:=by
    have hword :
        List.replicate (2 ^ u) (0:Fin 2) =
          List.replicate (2 ^ u - 1) 0 ++ [0]:=by
      have hpow:0 < 2 ^ u:=pow_pos (by omega) u
      calc
        List.replicate (2 ^ u) (0:Fin 2) =
            List.replicate ((2 ^ u - 1) + 1) 0:=by
              congr 2
              omega
        _ = List.replicate (2 ^ u - 1) 0 ++ [0]:=by
          rw [List.replicate_add]
          rfl
    rw [hword]
    exact thiEB u 0
  unfold affS
  rw [thiS, hreplicate, List.append_assoc,
    thiAOD u (List.replicate (2 ^ u) 0)
      (List.replicate (2 ^ u - 1 - j.val) 0 ++ W) (by simp),
    hperiod]
  change selO
      (x :: thin u (List.replicate (2 ^ u - 1 - j.val) 0 ++ W)) =
    selO
      (0 :: thin u (List.replicate (2 ^ u - 1 - j.val) 0 ++ W))
  cases thin u (List.replicate (2 ^ u - 1 - j.val) 0 ++ W) <;> rfl

theorem selOPAS (u:ℕ)
    (P:List (Fin 2)) (j:Fin (2 ^ u)) :
    ∃ P':List (Fin 2), ∃ j':Fin (2 ^ (u + 1)), ∀ W,
      selO (P ++ affS u j W) =
        P' ++ affS (u + 1) j' W:=by
  induction P using List.twoStepInduction with
  | nil =>
      refine ⟨[], higP u j, ?_⟩
      intro W
      simpa using selOASH u j W
  | singleton x =>
      refine ⟨[], lowP u j, ?_⟩
      intro W
      simpa using selOCASL u x j W
  | cons_cons x y P ih _ =>
      obtain ⟨P', j', hP'⟩:=ih
      refine ⟨y :: P', j', ?_⟩
      intro W
      rw [show (x :: y :: P) ++ affS u j W =
          x :: y :: (P ++ affS u j W) by rfl,
        selOCC, hP' W]
      rfl

end RS
end PP2
end MM
end Thue
end UU
end

-- GroupUndecidability.Thue.Matiyasevich.PriorityForward
section
namespace UU
namespace Thue
namespace MM
namespace CC

open PP2 PP2.RS PP

variable {n r:ℕ}

private theorem widGT (F E:Fin r → List (Fin n)) :
    2 < PP.lefW F E ∧
      2 < PP.rigW F E:=by
  have hp:=PP3.p_pos F E
  have hmul (k:ℕ) (hk:0 < k):2 < k * (n + 5):=by
    calc
      2 < n + 5:=by omega
      _ = 1 * (n + 5):=by simp
      _ ≤ k * (n + 5):=Nat.mul_le_mul_right _ hk
  constructor
  · exact hmul _ hp
  · simpa [PP.rigW, PP3.q] using
      hmul (PP3.p F E + 1) (Nat.succ_pos _)

private theorem lonSOPAL
    {W:List PP2.A₂} {run:ℕ}
    (hprefix:∃ tail, W = List.replicate run a ++ tail)
    (hlength:run < W.length)
    (hlast:∃ init, W = init ++ [b]):LonS run W:=by
  obtain ⟨tail, htail⟩:=hprefix
  have htail_ne:tail ≠ []:=by
    intro hempty
    subst tail
    rw [htail] at hlength
    simp at hlength
  have hlastW:W.getLast? = some b:=by
    obtain ⟨init, rfl⟩:=hlast
    simp
  have hlastTail:tail.getLast? = some b:=by
    calc
      tail.getLast? = (List.replicate run a ++ tail).getLast? :=
        (List.getLast?_append_of_ne_nil _ htail_ne).symm
      _ = W.getLast?:=congrArg List.getLast? htail.symm
      _ = some b:=hlastW
  obtain ⟨middle, hmiddle⟩:=List.getLast?_eq_some_iff.mp hlastTail
  exact ⟨middle, by rw [htail, hmiddle, List.append_assoc]⟩

private theorem traS
    (rows:Fin (t n r) → List (Fin 2)) (width:ℕ)
    (hwidth:2 < width)
    (hlength:∀ i, (rows i).length = width)
    (hstarts:∀ i, ∃ tail, rows i = (0:Fin 2) :: 0 :: tail)
    (hends:∀ i, ∃ init, rows i = init ++ [(1:Fin 2)]) :
    LonS (2 * t n r) (lifB (tra width rows)):=by
  apply lonSOPAL
  · obtain ⟨tail, htail⟩:=traSTC rows
      (Nat.le_of_lt hwidth) hstarts
    refine ⟨lifB tail, ?_⟩
    rw [htail, lifBA]
    simp [lifB, lifB1, a]
  · simp only [lifB, List.length_map, traL]
    exact Nat.mul_lt_mul_of_pos_right hwidth (t_pos n r)
  · exact lifBTEB rows (t_pos n r) (by omega)
      hlength hends

theorem lefS (F E:Fin r → List (Fin n)) :
    LonS (2 * t n r) (lefL F E):=by
  simpa [lefL] using traS (padLR F E)
    (PP.lefW F E) (widGT F E).1
    (padLRL F E) (padLRSA F E)
    (padLREB F E)

theorem rigS (F E:Fin r → List (Fin n)) :
    LonS (2 * t n r) (rigL F E):=by
  simpa [rigL] using traS (padRR F E)
    (PP.rigW F E) (widGT F E).2
    (padRRL F E) (padRRSA F E)
    (padRREB F E)

def houI (i:Fin 4):Fin 5:=Fin.castLE (by omega) i

@[simp] theorem staHI1 (L:List PP2.A₂)
    (i:Fin 4) :
    sta2 L (houI i) = houF i:=by
  fin_cases i <;> simp [sta2, houF, houI] <;> decide

@[simp] theorem staHI (M:List PP2.A₂)
    (i:Fin 4) :
    sta3 M (houI i) = houE i:=by
  fin_cases i <;> simp [sta3, houE, houI] <;> decide

theorem firSTTS (L M:List PP2.A₂)
    {X Y:List PP2.A₂} (h:FirS X Y) :
    ThuS1 (sta1 L M) X Y:=by
  rcases h with ⟨l, s, i, rfl, rfl⟩
  exact ⟨l, s, houF i, houE i,
    ⟨houI i, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩

theorem firETS (L M:List PP2.A₂)
    {X Y:List PP2.A₂} (h:FirE X Y) :
    ThuE (sta1 L M) X Y:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hstep ih=>exact ih.tail (firSTTS L M hstep)

end CC
end MM
end Thue
end UU

namespace UU
namespace Thue
namespace MM
namespace CC

open PP2 PP2.RS PP

variable {n r:ℕ}

private theorem firEPTLE
    (u width:ℕ) (rows:Fin (2 ^ u) → List (Fin 2))
    (j:Fin (2 ^ u)) (z:Fin 2) (tail:List (Fin 2))
    (hlen:∀ i, (rows i).length = width) :
    FirE
      (List.replicate u e ++
        lifB (padTL width rows j z ++ exp1 u tail))
      (lifB (rows j ++ z :: tail) ++ List.replicate u e):=by
  have hpad:2 ^ u ∣ (padTL width rows j z).length:=by
    refine ⟨width + 1, ?_⟩
    simpa [Nat.mul_comm] using padTLL rows j z
  have htotal:2 ^ u ∣
      (padTL width rows j z ++ exp1 u tail).length:=by
    rw [List.length_append]
    exact Nat.dvd_add hpad (expLD u tail)
  have hthin :
      thin u (padTL width rows j z ++ exp1 u tail) =
        rows j ++ z :: tail:=by
    rw [thiAOD u _ _ hpad,
      thiPTL u width rows j z hlen, thiE]
    simp
  have h:=firNR
    (List.replicate u e ++
      lifB (padTL width rows j z ++ exp1 u tail))
  rw [firNRELB u _ htotal, hthin] at h
  exact h

private theorem appZEC (right:List (Fin 2)) :
    ∃ z tail, right ++ [0] = z :: tail:=by
  cases right with
  | nil=>exact ⟨0, [], rfl⟩
  | cons z tail=>exact ⟨z, tail ++ [0], rfl⟩

private theorem encAE (u:ℕ) (X Y:List (Fin 2)) :
    encode u (X ++ Y) = lifB X ++ encode u Y:=by
  simp [encode, List.append_assoc]

private theorem simR2 (F E:Fin r → List (Fin n))
    (j:Fin (t n r)) (left right:List (Fin 2)) :
    ThuE (sta1 (lefL F E) (rigL F E))
      (encode (u n r) (left ++ padLR F E j ++ right))
      (encode (u n r) (left ++ padRR F E j ++ right)):=by
  obtain ⟨z, tail, hright⟩:=appZEC right
  let leftBlock:=padTL
    (PP.lefW F E) (padLR F E) j z ++
      exp1 (u n r) tail
  let rightBlock:=padTL
    (PP.rigW F E) (padRR F E) j z ++
      exp1 (u n r) tail
  have liftBinary_nil:lifB [] = []:=rfl
  have hleft:FirE
      (List.replicate (u n r) e ++ lifB leftBlock)
      (encode (u n r) (padLR F E j ++ right)):=by
    have h:=firEPTLE
      (u n r) (PP.lefW F E)
      (padLR F E) j z tail (padLRL F E)
    have hrow:padLR F E j ++ z :: tail =
        (padLR F E j ++ right) ++ [0]:=by
      rw [← hright]
      simp
    rw [hrow] at h
    convert h using 1 <;>
      (simp [leftBlock, encode, lifBA, lifB1, a,
        liftBinary_nil, List.append_assoc]; try rfl)
  have hright':FirE
      (List.replicate (u n r) e ++ lifB rightBlock)
      (encode (u n r) (padRR F E j ++ right)):=by
    have h:=firEPTLE
      (u n r) (PP.rigW F E)
      (padRR F E) j z tail (padRRL F E)
    have hrow:padRR F E j ++ z :: tail =
        (padRR F E j ++ right) ++ [0]:=by
      rw [← hright]
      simp
    rw [hrow] at h
    convert h using 1 <;>
      (simp [rightBlock, encode, lifBA, lifB1, a,
        liftBinary_nil, List.append_assoc]; try rfl)
  have hlong:ThuE (sta1 (lefL F E) (rigL F E))
      (List.replicate (u n r) e ++ lifB leftBlock)
      (List.replicate (u n r) e ++ lifB rightBlock):=by
    apply Relation.ReflTransGen.single
    refine ⟨List.replicate (u n r) e ++
        lifB (List.replicate (t n r - 1 - j.val) 0),
      lifB (List.replicate j.val 0 ++ [z] ++ exp1 (u n r) tail),
      lefL F E, rigL F E, ⟨4, by simp [sta2, sta3]⟩, ?_⟩
    left
    constructor <;>
      simp [leftBlock, rightBlock, padTL,
        lefL, rigL, lifBA, List.append_assoc]
  have hinner:ThuE (sta1 (lefL F E) (rigL F E))
      (encode (u n r) (padLR F E j ++ right))
      (encode (u n r) (padRR F E j ++ right)) :=
    (thuES (firETS _ _ hleft)).trans
      (hlong.trans (firETS _ _ hright'))
  simpa [encAE, List.append_assoc] using
    thuEC (lifB left) [] hinner

theorem simB (F E:Fin r → List (Fin n))
    {X Y:List (Fin 2)} (h:ThuE (binS F E) X Y) :
    ThuE (sta1 (lefL F E) (rigL F E))
      (encode (u n r) X) (encode (u n r) Y):=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      rcases hstep with ⟨left, right, x, y, ⟨j, hrow⟩, hwords⟩
      injection hrow with hx hy
      subst x
      subst y
      rcases hwords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans (simR2 F E j left right)
      · exact ih.trans (thuES (simR2 F E j left right))

end CC
end MM
end Thue
end UU
end

-- GroupUndecidability.Thue.Matiyasevich.ContextualSelection
section
namespace UU
namespace Thue
namespace MM
namespace PP2
namespace CS

open RS

def lowB (x:A₂):Fin 2 :=
  if x = a then 0 else 1

theorem lifBLB {x:A₂} (hx:x ≠ e) :
    lifB1 (lowB x) = x:=by
  fin_cases x
  · rfl
  · rfl
  · exact (hx rfl).elim

theorem lowBLB (x:Fin 2):lowB (lifB1 x) = x:=by
  fin_cases x <;> simp [lowB, lifB1, a]

theorem pusECI (W:List A₂) (B:List (Fin 2)) (v:ℕ)
    (hcount:eC1 W = v)
    (hclean:pushE W = lifB B ++ List.replicate (v + 1) e) :
    ∃ C:List (Fin 2),
      W = lifB C ++ List.replicate v e ∧
      2 ∣ C.length ∧ selO C = B:=by
  induction W using List.twoStepInduction generalizing B v with
  | nil =>
      simp [pushE, eC1] at hcount hclean
      subst v
      have hB:B = []:=by
        cases B with
        | nil=>rfl
        | cons x B =>
            fin_cases x <;> simp [lifB, lifB1, e] at hclean
      subst B
      exact ⟨[], by simp [lifB], by simp, rfl⟩
  | singleton x =>
      have hB:B = []:=by
        cases B with
        | nil=>rfl
        | cons z B =>
            have hz:=congrArg List.head? hclean
            fin_cases z <;> simp [pushE, lifB, lifB1, e] at hz
      subst B
      fin_cases x
      · have hv:v = 0:=by simpa [eC1, e] using hcount.symm
        rw [hv] at hclean
        simp [pushE, lifB, e] at hclean
      · have hv:v = 0:=by simpa [eC1, e] using hcount.symm
        rw [hv] at hclean
        simp [pushE, lifB, e] at hclean
      · have hv:v = 1:=by simpa [eC1, e] using hcount.symm
        refine ⟨[], ?_, by simp, rfl⟩
        rw [hv]
        simp [lifB, e]
  | cons_cons x y W ih _ =>
      by_cases hxy:x ≠ e ∧ y ≠ e
      · let xb:Fin 2:=lowB x
        let yb:Fin 2:=lowB y
        have hx:lifB1 xb = x:=lifBLB hxy.1
        have hy:lifB1 yb = y:=lifBLB hxy.2
        have hcountW:eC1 W = v:=by
          simpa [eC1, hxy.1, hxy.2] using hcount
        rw [pushE, if_pos hxy] at hclean
        cases B with
        | nil =>
            have:y = e:=by
              simpa [lifB, List.replicate_succ, e] using
                congrArg List.head? hclean
            exact (hxy.2 this).elim
        | cons z B =>
            have hz:lifB1 z = y:=by
              simpa [lifB] using (congrArg List.head? hclean).symm
            have htail :
                pushE W = lifB B ++ List.replicate (v + 1) e:=by
              simpa [lifB, hz] using hclean
            obtain ⟨C, hW, heven, hselect⟩:=ih B v hcountW htail
            have hzy:z = yb:=by
              apply lifBI1
              rw [hz, hy]
            subst z
            refine ⟨xb :: yb :: C, ?_, ?_, ?_⟩
            · simp only [lifBC, List.cons_append]
              rw [hx, hy, hW]
            · obtain ⟨k, hk⟩:=heven
              refine ⟨k + 1, ?_⟩
              simp [hk, Nat.mul_add]
            · simp [selO, hselect]
      · rw [pushE, if_neg hxy] at hclean
        have hB:B = []:=by
          cases B with
          | nil=>rfl
          | cons z B =>
              have:e = lifB1 z:=by
                simpa [lifB] using congrArg List.head? hclean
              fin_cases z <;> simp [lifB1, e] at this
        subst B
        have hW:x :: y :: W = List.replicate v e:=by
          simpa using List.cons.inj hclean |>.2
        exact ⟨[], by simpa [lifB] using hW, by simp, rfl⟩

def pro1:List A₂ → List (Fin 2) → List (Fin 2)
  | [], W=>W
  | x :: l, W =>
      if x = e then selO (pro1 l W)
      else lowB x :: pro1 l W

def Pro:List A₂ → List (Fin 2) → Prop
  | [], _=>True
  | x :: l, W =>
      Pro l W ∧ (x = e → 2 ∣ (pro1 l W).length)

@[simp] theorem proCE (l:List A₂) (W:List (Fin 2)) :
    pro1 (e :: l) W = selO (pro1 l W):=by
  simp [pro1]

theorem proCN (x:A₂) (l:List A₂) (W:List (Fin 2))
    (hx:x ≠ e) :
    pro1 (x :: l) W = lowB x :: pro1 l W:=by
  simp [pro1, hx]

theorem proCEI (l:List A₂) (W:List (Fin 2)) :
    Pro (e :: l) W ↔
      Pro l W ∧ 2 ∣ (pro1 l W).length:=by
  simp [Pro]

theorem proCNI (x:A₂) (l:List A₂)
    (W:List (Fin 2)) (hx:x ≠ e) :
    Pro (x :: l) W ↔ Pro l W:=by
  simp [Pro, hx]

@[simp] theorem eCEC (l:List A₂) :
    eC1 (e :: l) = eC1 l + 1:=by
  simp [eC1]

theorem eCCN (x:A₂) (l:List A₂) (hx:x ≠ e) :
    eC1 (x :: l) = eC1 l:=by
  simp [eC1, hx]

theorem firNEP (l:List A₂) (W:List (Fin 2))
    (hvalid:Pro l W) :
    firN (l ++ lifB W) =
      lifB (pro1 l W) ++ List.replicate (eC1 l) e:=by
  induction l with
  | nil =>
      simpa [pro1, firN] using firNLBA W []
  | cons x l ih =>
      by_cases hx:x = e
      · subst x
        have hv:=(proCEI l W).mp hvalid
        rw [List.cons_append, firNEC, ih hv.1]
        rw [pusELBE (pro1 l W) (eC1 l) hv.2]
        simp [pro1, eC1, List.replicate_succ]
      · have hv:=(proCNI x l W hx).mp hvalid
        rw [List.cons_append]
        unfold firN
        rw [if_neg hx, ih hv]
        have hxlift:lifB1 (lowB x) = x:=lifBLB hx
        simp [pro1, hx, eC1, hxlift]

theorem proOFNC (l:List A₂) (W B:List (Fin 2))
    (hclean:firN (l ++ lifB W) =
      lifB B ++ List.replicate (eC1 l) e) :
    Pro l W ∧ pro1 l W = B:=by
  induction l generalizing B with
  | nil =>
      simp only [List.nil_append, eCN, List.replicate_zero,
        List.append_nil] at hclean
      have hnormal:firN (lifB W) = lifB W:=by
        simpa [firN] using firNLBA W []
      rw [hnormal] at hclean
      have hBW:W = B:=lifBI hclean
      exact ⟨trivial, hBW⟩
  | cons x l ih =>
      by_cases hx:x = e
      · subst x
        have hcount:eC1 (firN (l ++ lifB W)) = eC1 l:=by
          rw [firNEC1]
          simp
        have hpush:pushE (firN (l ++ lifB W)) =
            lifB B ++ List.replicate (eC1 l + 1) e:=by
          simpa [eC1, List.replicate_succ] using hclean
        obtain ⟨C, htail, heven, hselect⟩ :=
          pusECI (firN (l ++ lifB W)) B
            (eC1 l) hcount hpush
        obtain ⟨hvalid, hprocess⟩:=ih C htail
        constructor
        · exact (proCEI l W).mpr ⟨hvalid, by
            simpa [hprocess] using heven⟩
        · rw [proCE, hprocess, hselect]
      · have hform :
            x :: firN (l ++ lifB W) =
              lifB B ++ List.replicate (eC1 l) e:=by
          simpa [firN, hx, eC1] using hclean
        cases B with
        | nil =>
            cases hcount:eC1 l with
            | zero=>simp [hcount, lifB] at hform
            | succ v =>
                have hxe:x = e:=by
                  simpa [hcount, List.replicate_succ, lifB, e] using
                    congrArg List.head? hform
                exact (hx hxe).elim
        | cons z B =>
            have hxz:x = lifB1 z:=by
              simpa [lifB] using congrArg List.head? hform
            have htail:firN (l ++ lifB W) =
                lifB B ++ List.replicate (eC1 l) e:=by
              simpa [lifB, hxz] using hform
            obtain ⟨hvalid, hprocess⟩:=ih B htail
            constructor
            · exact (proCNI x l W hx).mpr hvalid
            · rw [proCN x l W hx, hprocess, hxz,
                lowBLB]

theorem proPS (l:List A₂)
    (W₁ W₂:List (Fin 2)) (k:ℕ)
    (hlen:W₂.length = W₁.length + k * 2 ^ eC1 l) :
    (Pro l W₁ ↔ Pro l W₂) ∧
      (pro1 l W₂).length = (pro1 l W₁).length + k:=by
  induction l generalizing W₁ W₂ k with
  | nil =>
      constructor
      · simp [Pro]
      · simpa [pro1] using hlen
  | cons x l ih =>
      by_cases hx:x = e
      · subst x
        have hlen':W₂.length =
            W₁.length + (2 * k) * 2 ^ eC1 l:=by
          rw [show eC1 (e :: l) = eC1 l + 1 by simp [eC1],
            pow_succ] at hlen
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hlen
        obtain ⟨hvalid, hout⟩:=ih W₁ W₂ (2 * k) hlen'
        constructor
        · rw [proCEI, proCEI, hvalid]
          constructor
          · rintro ⟨hproc, m, hm⟩
            refine ⟨hproc, m + k, ?_⟩
            rw [hout, hm]
            omega
          · rintro ⟨hproc, m, hm⟩
            have hle:2 * k ≤ (pro1 l W₂).length:=by
              rw [hout]
              omega
            refine ⟨hproc, m - k, ?_⟩
            rw [hout] at hm
            omega
        · rw [proCE, proCE,
            selOL, selOL, hout]
          omega
      · have hrec:=ih W₁ W₂ k (by
            simpa [eC1, hx] using hlen)
        constructor
        · simpa [Pro, hx] using hrec.1
        · rw [proCN x l W₂ hx,
            proCN x l W₁ hx]
          simp only [List.length_cons]
          omega

theorem proA (l:List A₂) :
    ∃ P:List (Fin 2), ∃ j:Fin (2 ^ eC1 l), ∀ W,
      pro1 l W = P ++ affS (eC1 l) j W:=by
  induction l with
  | nil =>
      refine ⟨[], ⟨0, by simp⟩, ?_⟩
      intro W
      simp [pro1, affS, thin]
  | cons x l ih =>
      obtain ⟨P, j, hprocess⟩:=ih
      by_cases hx:x = e
      · subst x
        rw [eCEC]
        obtain ⟨P', j', hsample⟩ :=
          selOPAS (eC1 l) P j
        refine ⟨P', j', ?_⟩
        intro W
        rw [proCE, hprocess]
        exact hsample W
      · rw [eCCN x l hx]
        refine ⟨lowB x :: P, j, ?_⟩
        intro W
        rw [proCN x l W hx, hprocess]
        rfl

theorem proRT1 (l:List A₂) (p q:ℕ)
    (lefR rigR:Fin (2 ^ eC1 l) → List (Fin 2))
    (R:List (Fin 2))
    (hp:∀ i, (lefR i).length = p)
    (hq:∀ i, (rigR i).length = q) :
    ∃ P:List (Fin 2), ∃ j:Fin (2 ^ eC1 l), ∃ S:List (Fin 2),
      pro1 l (tra p lefR ++ R) =
          P ++ lefR j ++ S ∧
        pro1 l (tra q rigR ++ R) =
          P ++ rigR j ++ S:=by
  obtain ⟨P, j, hprocess⟩:=proA l
  refine ⟨P, j, affS (eC1 l) j R, ?_, ?_⟩
  · rw [hprocess, affSTA _ p lefR j R hp]
    simp only [List.append_assoc]
  · rw [hprocess, affSTA _ q rigR j R hq]
    simp only [List.append_assoc]

theorem proRT (l:List A₂) (p q:ℕ)
    (lefR:Fin (2 ^ eC1 l) → List (Fin 2))
    (rigR:Fin (2 ^ eC1 l) → List (Fin 2))
    (R:List (Fin 2)) :
    Pro l (tra p lefR ++ R) ↔
      Pro l (tra q rigR ++ R):=by
  by_cases hpq:p ≤ q
  · obtain ⟨d, rfl⟩:=Nat.exists_eq_add_of_le hpq
    apply (proPS l
      (tra p lefR ++ R)
      (tra (p + d) rigR ++ R) d ?_).1
    simp [traL, Nat.add_mul, Nat.add_assoc, Nat.add_comm]
  · have hqp:q ≤ p:=by omega
    obtain ⟨d, rfl⟩:=Nat.exists_eq_add_of_le hqp
    exact (proPS l
      (tra q rigR ++ R)
      (tra (q + d) lefR ++ R) d (by
        simp [traL, Nat.add_mul, Nat.add_assoc,
          Nat.add_comm])).1.symm

theorem exiLBOECZ {W:List A₂}
    (hW:eC1 W = 0) :
    ∃ B:List (Fin 2), W = lifB B:=by
  induction W with
  | nil=>exact ⟨[], rfl⟩
  | cons x W ih =>
      have hx:x ≠ e:=by
        intro hx
        subst x
        simp [eC1] at hW
      have ht:eC1 W = 0:=by
        simpa [eC1, hx] using hW
      obtain ⟨B, rfl⟩:=ih ht
      refine ⟨lowB x :: B, ?_⟩
      simp [lifBLB hx]

theorem splBTZ
    {P L S B:List (Fin 2)}
    (hend:∃ init, L = init ++ [(1:Fin 2)])
    (hword:P ++ L ++ S = B ++ [(0:Fin 2)]) :
    ∃ S₀:List (Fin 2),
      S = S₀ ++ [(0:Fin 2)] ∧ B = P ++ L ++ S₀:=by
  have hS:S ≠ []:=by
    intro hnil
    subst S
    obtain ⟨init, rfl⟩:=hend
    have hlast:=congrArg List.getLast? hword
    simp at hlast
  have hlastS:S.getLast? = some (0:Fin 2):=by
    calc
      S.getLast? = (P ++ L ++ S).getLast? :=
        (List.getLast?_append_of_ne_nil (P ++ L) hS).symm
      _ = (B ++ [(0:Fin 2)]).getLast?:=congrArg List.getLast? hword
      _ = some 0:=by simp
  obtain ⟨S₀, hS₀⟩:=List.getLast?_eq_some_iff.mp hlastS
  refine ⟨S₀, hS₀, ?_⟩
  have hcancel:(P ++ L ++ S₀) ++ [(0:Fin 2)] =
      B ++ [(0:Fin 2)]:=by
    simpa [hS₀, List.append_assoc] using hword
  exact (List.append_cancel_right hcancel).symm

theorem repTC (u p q:ℕ)
    (lefR rigR:Fin (2 ^ u) → List (Fin 2))
    (hp:∀ i, (lefR i).length = p)
    (hq:∀ i, (rigR i).length = q)
    (hleftEnd:∀ i, ∃ init, lefR i = init ++ [(1:Fin 2)])
    (_hrightEnd:∀ i, ∃ init, rigR i = init ++ [(1:Fin 2)])
    {l r:List A₂} {B:List (Fin 2)}
    (hl:eC1 l = u) (hr:eC1 r = 0)
    (hclean:firN
      (l ++ lifB (tra p lefR) ++ r) = encode u B) :
    ∃ j:Fin (2 ^ u), ∃ left right:List (Fin 2),
      B = left ++ lefR j ++ right ∧
        firN (l ++ lifB (tra q rigR) ++ r) =
          encode u (left ++ rigR j ++ right):=by
  subst u
  obtain ⟨R, hr⟩:=exiLBOECZ hr
  subst r
  have hclean' :
      firN
          (l ++ lifB (tra p lefR ++ R)) =
        lifB (B ++ [(0:Fin 2)]) ++
          List.replicate (eC1 l) e:=by
    simpa [encode, lifB, lifB1, a, List.append_assoc] using hclean
  obtain ⟨hvalidLeft, hprocessLeft⟩ :=
    proOFNC l
      (tra p lefR ++ R) (B ++ [(0:Fin 2)]) hclean'
  obtain ⟨P, j, S, hleft, hright⟩ :=
    proRT1 l p q lefR rigR R hp hq
  have hword:P ++ lefR j ++ S = B ++ [(0:Fin 2)] :=
    hleft.symm.trans hprocessLeft
  obtain ⟨S₀, hS₀, hB⟩ :=
    splBTZ (hleftEnd j) hword
  have hvalidRight :
      Pro l (tra q rigR ++ R) :=
    (proRT l p q lefR rigR R).mp hvalidLeft
  have hnormalRight:=firNEP l
    (tra q rigR ++ R) hvalidRight
  refine ⟨j, P, S₀, hB, ?_⟩
  rw [hright, hS₀] at hnormalRight
  simpa [encode, lifB, lifB1, a, List.append_assoc] using hnormalRight

end CS
end PP2
end MM
end Thue
end UU
end

-- GroupUndecidability.Thue.Matiyasevich.PriorityReflection
section
namespace UU
namespace Thue
namespace MM
namespace CC

open PP3 BB PP2 PP

variable {n r:ℕ}

theorem priEI (u₀:ℕ) :
    Function.Injective (PP2.encode u₀):=by
  intro X Y h
  have hmarker:lifB X ++ [a] = lifB Y ++ [a] :=
    List.append_left_injective (List.replicate u₀ e)
      (by simpa [PP2.encode, List.append_assoc] using h)
  exact lifBI
    (List.append_left_injective [a] hmarker)

theorem souBI (F E:Fin r → List (Fin n))
    (X Y:List (Fin n)) :
    ThuE (finS F E) X Y ↔
      ThuE (binS F E)
        ((PP.emb F E).encode X)
        ((PP.emb F E).encode Y):=by
  rw [binSEU]
  exact (PP.emb F E).thuEI X Y

private theorem conCOL
    {u₀ run:ℕ} {L W left right:List PP2.A₂}
    (hshape:LonS run L)
    (hrequire:LonRR u₀ run)
    (hnormal:NoAAA (firN W))
    (hcount:eC1 W = u₀)
    (hword:W = left ++ L ++ right)
    (hL:eC1 L = 0) :
    eC1 left = u₀ ∧ eC1 right = 0:=by
  obtain ⟨middle, hshape⟩:=hshape
  have hnormal':NoAAA (firN
      (left ++ List.replicate run a ++ (middle ++ [b] ++ right))):=by
    simpa only [hword, hshape, List.append_assoc] using hnormal
  have hleft:u₀ ≤ eC1 left:=hrequire left _ hnormal'
  have hsum:eC1 left + eC1 right = u₀:=by
    calc
      eC1 left + eC1 right = eC1 W:=by
        rw [hword, eCA, eCA, hL]
        omega
      _ = u₀:=hcount
  omega

def ConR:Prop :=
  ∀ (u₀ p q:ℕ)
    (lefR rigR:Fin (2 ^ u₀) → List (Fin 2))
    (_hp:∀ i, (lefR i).length = p)
    (_hq:∀ i, (rigR i).length = q)
    (_hleftEnd:∀ i, ∃ init, lefR i = init ++ [(1:Fin 2)])
    (_hrightEnd:∀ i, ∃ init, rigR i = init ++ [(1:Fin 2)])
    {left right:List PP2.A₂} {B:List (Fin 2)},
    eC1 left = u₀ →
    eC1 right = 0 →
    firN
        (left ++ lifB (tra p lefR) ++ right) =
      encode u₀ B →
    ∃ j before after,
      B = before ++ lefR j ++ after ∧
      firN
          (left ++ lifB (tra q rigR) ++ right) =
        encode u₀ (before ++ rigR j ++ after)

private theorem norAH
    (left right:List PP2.A₂) (i:Fin 4)
    {W W' N:List PP2.A₂}
    (hwords :
      (W = left ++ houF i ++ right ∧
        W' = left ++ houE i ++ right) ∨
      (W = left ++ houE i ++ right ∧
        W' = left ++ houF i ++ right))
    (hnormal:firN W = N) :
    firN W' = N:=by
  rcases hwords with ⟨hW, hW'⟩ | ⟨hW, hW'⟩
  · calc
      firN W' =
          firN (left ++ houE i ++ right) :=
        congrArg firN hW'
      _ = firN (left ++ houF i ++ right) :=
        (firNH left right i).symm
      _ = firN W:=congrArg firN hW.symm
      _ = N:=hnormal

  · calc
      firN W' =
          firN (left ++ houF i ++ right) :=
        congrArg firN hW'
      _ = firN (left ++ houE i ++ right) :=
        firNH left right i
      _ = firN W:=congrArg firN hW.symm
      _ = N:=hnormal

private theorem binRS (F E:Fin r → List (Fin n))
    (j:Fin (t n r)) (before after:List (Fin 2)) :
    ThuS1 (binS F E)
      (before ++ padLR F E j ++ after)
      (before ++ padRR F E j ++ after) :=
  ⟨before, after, padLR F E j, padRR F E j,
    ⟨j, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem decLF
    (hselect:ConR)
    (F E:Fin r → List (Fin n)) (X:List (Fin n))
    (B:List (Fin 2))
    {W W' left right:List PP2.A₂}
    (hreachable:ThuE (binS F E)
      ((PP.emb F E).encode X) B)
    (hnormal:firN W = encode (u n r) B)
    (hno:NoAAA (firN W))
    (hcount:eC1 W = u n r)
    (hW:W = left ++ lefL F E ++ right)
    (hW':W' = left ++ rigL F E ++ right) :
    ∃ B',
      ThuE (binS F E)
        ((PP.emb F E).encode X) B' ∧
      firN W' = encode (u n r) B':=by
  have hrequire:LonRR (u n r) (2 * t n r):=by
    simpa [t, u, powC] using
      lonRRTP (u n r)
  obtain ⟨hleft, hright⟩:=conCOL
    (lefS F E) hrequire hno hcount hW (lefLEC F E)
  have hclean :
      firN
          (left ++ lifB (tra (PP.lefW F E)
            (padLR F E)) ++ right) =
        encode (u n r) B:=by
    rw [← lefL, ← hW]
    exact hnormal
  obtain ⟨j, before, after, hB, hnew⟩ :=
    hselect (u n r)
      (PP.lefW F E) (PP.rigW F E)
      (padLR F E) (padRR F E)
      (padLRL F E) (padRRL F E)
      (padLREB F E) (padRREB F E)
      hleft hright hclean
  let B':=before ++ padRR F E j ++ after
  have hbinaryStep:ThuS1 (binS F E) B B':=by
    rw [hB]
    exact binRS F E j before after
  refine ⟨B', hreachable.tail hbinaryStep, ?_⟩
  rw [hW']
  exact hnew

private theorem decLR
    (hselect:ConR)
    (F E:Fin r → List (Fin n)) (X:List (Fin n))
    (B:List (Fin 2))
    {W W' left right:List PP2.A₂}
    (hreachable:ThuE (binS F E)
      ((PP.emb F E).encode X) B)
    (hnormal:firN W = encode (u n r) B)
    (hno:NoAAA (firN W))
    (hcount:eC1 W = u n r)
    (hW:W = left ++ rigL F E ++ right)
    (hW':W' = left ++ lefL F E ++ right) :
    ∃ B',
      ThuE (binS F E)
        ((PP.emb F E).encode X) B' ∧
      firN W' = encode (u n r) B':=by
  have hrequire:LonRR (u n r) (2 * t n r):=by
    simpa [t, u, powC] using
      lonRRTP (u n r)
  obtain ⟨hleft, hright⟩:=conCOL
    (rigS F E) hrequire hno hcount hW (rigLEC F E)
  have hclean :
      firN
          (left ++ lifB (tra (PP.rigW F E)
            (padRR F E)) ++ right) =
        encode (u n r) B:=by
    rw [← rigL, ← hW]
    exact hnormal
  obtain ⟨j, before, after, hB, hnew⟩ :=
    hselect (u n r)
      (PP.rigW F E) (PP.lefW F E)
      (padRR F E) (padLR F E)
      (padRRL F E) (padLRL F E)
      (padRREB F E) (padLREB F E)
      hleft hright hclean
  let B':=before ++ padLR F E j ++ after
  have hbinaryStep:ThuS1 (binS F E) B B':=by
    rw [hB]
    exact thuSS (binRS F E j before after)
  refine ⟨B', hreachable.tail hbinaryStep, ?_⟩
  rw [hW']
  exact hnew

private theorem decSOC
    (hselect:ConR)
    (F E:Fin r → List (Fin n)) (X:List (Fin n))
    {W W':List PP2.A₂}
    (hdecode:∃ B,
      ThuE (binS F E)
          ((PP.emb F E).encode X) B ∧
        firN W = encode (u n r) B)
    (hstep:ThuS1
      (sta1 (lefL F E) (rigL F E)) W W') :
    ∃ B,
      ThuE (binS F E)
          ((PP.emb F E).encode X) B ∧
        firN W' = encode (u n r) B:=by
  obtain ⟨B, hreachable, hnormal⟩:=hdecode
  have hno:NoAAA (firN W):=by
    rw [hnormal]
    exact noAOBR F E X hreachable
  have hcount:eC1 W = u n r:=by
    have h:=congrArg eC1 hnormal
    simpa only [firNEC1, encEC] using h
  rcases hstep with ⟨left, right, x, y, ⟨i, hi⟩, hwords⟩
  injection hi with hx hy
  subst x
  subst y
  fin_cases i
  · refine ⟨B, hreachable, norAH left right 0 ?_ hnormal⟩
    change
      (W = left ++ houF 0 ++ right ∧
        W' = left ++ houE 0 ++ right) ∨
      (W = left ++ houE 0 ++ right ∧
        W' = left ++ houF 0 ++ right) at hwords
    exact hwords
  · refine ⟨B, hreachable, norAH left right 1 ?_ hnormal⟩
    change
      (W = left ++ houF 1 ++ right ∧
        W' = left ++ houE 1 ++ right) ∨
      (W = left ++ houE 1 ++ right ∧
        W' = left ++ houF 1 ++ right) at hwords
    exact hwords
  · refine ⟨B, hreachable, norAH left right 2 ?_ hnormal⟩
    change
      (W = left ++ houF 2 ++ right ∧
        W' = left ++ houE 2 ++ right) ∨
      (W = left ++ houE 2 ++ right ∧
        W' = left ++ houF 2 ++ right) at hwords
    exact hwords
  · refine ⟨B, hreachable, norAH left right 3 ?_ hnormal⟩
    change
      (W = left ++ houF 3 ++ right ∧
        W' = left ++ houE 3 ++ right) ∨
      (W = left ++ houE 3 ++ right ∧
        W' = left ++ houF 3 ++ right) at hwords
    exact hwords
  · simp only [sta2, sta3] at hwords
    rcases hwords with ⟨hW, hW'⟩ | ⟨hW, hW'⟩
    · exact decLF hselect F E X B hreachable hnormal hno
        hcount hW hW'
    · exact decLR hselect F E X B hreachable hnormal hno
        hcount hW hW'

theorem decROC
    (hselect:ConR)
    (F E:Fin r → List (Fin n)) (X:List (Fin n))
    {W:List PP2.A₂}
    (h:ThuE (sta1 (lefL F E) (rigL F E))
      (priE F E X) W) :
    ∃ B,
      ThuE (binS F E)
          ((PP.emb F E).encode X) B ∧
        firN W = encode (u n r) B:=by
  induction h with
  | refl =>
      exact ⟨(PP.emb F E).encode X,
        Relation.ReflTransGen.refl,
        by simp [priE]⟩
  | tail _ hstep ih =>
      exact decSOC hselect F E X ih hstep

theorem reaNAOC
    (hselect:ConR)
    (F E:Fin r → List (Fin n)) (X:List (Fin n)) :
    ReaNA (lefL F E) (rigL F E)
      (priE F E X):=by
  intro W hW
  obtain ⟨B, hbinary, hnormal⟩ :=
    decROC hselect F E X hW
  rw [hnormal]
  exact noAOBR F E X hbinary

theorem priTEIOC
    (hselect:ConR)
    (F E:Fin r → List (Fin n)) (X Y:List (Fin n)) :
    ThuE (finS F E) X Y ↔
      ThuE (sta1 (lefL F E) (rigL F E))
        (priE F E X) (priE F E Y):=by
  constructor
  · intro hXY
    have hbinary:=(souBI F E X Y).mp hXY
    simpa [priE] using simB F E hbinary
  · intro hXY
    obtain ⟨B, hbinary, hnormal⟩ :=
      decROC hselect F E X hXY
    have hencoded :
        encode (u n r) ((PP.emb F E).encode Y) =
          encode (u n r) B:=by
      simpa [priE] using hnormal
    have hB:(PP.emb F E).encode Y = B :=
      priEI (u n r) hencoded
    rw [← hB] at hbinary
    exact (souBI F E X Y).mpr hbinary

theorem priBOC
    (hselect:ConR)
    (F E:Fin r → List (Fin n)):PriB F E where
  lefS:=lefS F E
  rigS:=rigS F E
  thuEI:=priTEIOC hselect F E
  reachableNoAAA:=reaNAOC hselect F E

theorem comTOC
    (hselect:ConR):ComT:=by
  apply comTOPB
  intro n r _hn _hr F E
  exact priBOC hselect F E

theorem conR:ConR:=by
  intro u p q lefR rigR hp hq hleftEnd hrightEnd
    left right B hleft hright hclean
  exact PP2.CS.repTC
    u p q lefR rigR hp hq hleftEnd hrightEnd
      hleft hright hclean

theorem comT:ComT :=
  comTOC conR

end CC
end MM
end Thue
end UU
end

-- GroupUndecidability.Thue.StandingDatum
section
namespace UU
namespace Thue

theorem hasUTRS :
    MM.HasUTRS:=by
  obtain ⟨seed⟩:=FM.exiFFTS
  exact MM.hasUTRSOC
    MM.CC.comT seed

end Thue
end UU

namespace UU

namespace Thue

def etaL (a:Fin 2):List (Fin 2) :=
  if a = 0 then
    [(0:Fin 2), 1, 1, 0]
  else
    [(0:Fin 2), 1, 1, 1, 0]

def eta (w:List (Fin 2)):List (Fin 2) :=
  w.flatMap etaL

def encF (U₃:List (Fin 2)):Fin 3 → List (Fin 2) :=
  fun i=>eta (baseF U₃ i)

def encE (V₃:List (Fin 2)):Fin 3 → List (Fin 2) :=
  fun i=>eta (baseE V₃ i)

def sysO
    (F E:Fin 3 → List (Fin 2)):ThuS (Fin 2) :=
  Set.range fun i=>(F i, E i)

def encS (U₃ V₃:List (Fin 2)):ThuS (Fin 2) :=
  sysO (encF U₃) (encE V₃)

def ConB (w:List (Fin 2)):Prop :=
  (0:Fin 2) ∈ w ∧ (1:Fin 2) ∈ w

theorem conBNN {w:List (Fin 2)} (h:ConB w) :
    w ≠ []:=by
  intro hw
  subst w
  simp [ConB] at h

def evaP {G:Type*} [Group G]
    (s₁ s₂:G) (w:List (Fin 2)):G :=
  (w.map fun i=>if i = 0 then s₁ else s₂).prod

structure StandingDatum where
  F:Fin 3 → List (Fin 2)
  E:Fin 3 → List (Fin 2)
  P:List (Fin 2)
  F_nonempty:∀ i, F i ≠ []
  E_nonempty:∀ i, E i ≠ []
  F_support:∀ i, ConB (F i)
  E_support:∀ i, ConB (E i)
  P_support:ConB P
  undecidable :
    ¬ ComputablePred fun Q:List (Fin 2) =>
      ThuE (sysO F E) Q P
  kill :
    ∀ {G:Type} [Group G] (s₁ s₂:G),
      s₂ = s₁⁻¹ →
      evaP s₁ s₂ (F 1) = evaP s₁ s₂ (E 1) →
      s₁ = 1 ∧ s₂ = 1

theorem etaC:Computable eta :=
  (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite etaL).comp₂ Primrec₂.right)).to_comp

@[simp]
theorem etaC1 (a:Fin 2) (w:List (Fin 2)) :
    eta (a :: w) = etaL a ++ eta w:=by
  simp [eta]

private theorem etaBE
    (a:Fin 2) (l bs tail w:List (Fin 2))
    (hc:etaL a = l ++ bs)
    (heq:[(0:Fin 2), 1, 1] ++ tail = bs ++ eta w) :
    l = [] ∨ bs = []:=by
  fin_cases a
  · rcases l with _ | ⟨x, l⟩
    · simp
    · rcases l with _ | ⟨y, l⟩
      · simp [etaL] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp at heq
      · rcases l with _ | ⟨z, l⟩
        · simp [etaL] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          simp at heq
        · rcases l with _ | ⟨q, l⟩
          · simp [etaL] at hc
            rcases hc with ⟨rfl, rfl, rfl, rfl⟩
            cases w with
            | nil=>simp [eta] at heq
            | cons b w=>fin_cases b <;> simp [eta, etaL] at heq
          · rcases l with _ | ⟨p, l⟩
            · simp [etaL] at hc
              exact Or.inr hc.2.2.2.2
            · simp [etaL] at hc
  · rcases l with _ | ⟨x, l⟩
    · simp
    · rcases l with _ | ⟨y, l⟩
      · simp [etaL] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp at heq
      · rcases l with _ | ⟨z, l⟩
        · simp [etaL] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          simp at heq
        · rcases l with _ | ⟨q, l⟩
          · simp [etaL] at hc
            rcases hc with ⟨rfl, rfl, rfl, rfl⟩
            simp at heq
          · rcases l with _ | ⟨p, l⟩
            · simp [etaL] at hc
              rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩
              cases w with
              | nil=>simp [eta] at heq
              | cons b w=>fin_cases b <;> simp [eta, etaL] at heq
            · rcases l with _ | ⟨r, l⟩
              · simp [etaL] at hc
                exact Or.inr hc.2.2.2.2.2
              · simp [etaL] at hc

private theorem etaMB {W l tail:List (Fin 2)}
    (h:eta W = l ++ [(0:Fin 2), 1, 1] ++ tail) :
    ∃ L R, W = L ++ R ∧ l = eta L:=by
  induction W generalizing l tail with
  | nil=>simp [eta] at h
  | cons a W ih =>
      rw [etaC1] at h
      have h':etaL a ++ eta W =
          l ++ ([(0:Fin 2), 1, 1] ++ tail):=by
        simpa only [List.append_assoc] using h
      rcases List.append_eq_append_iff.mp h' with
        ⟨as, hl, hs⟩ | ⟨bs, hc, ht⟩
      · obtain ⟨L, R, hW, has⟩:=ih (by
          simpa only [List.append_assoc] using hs)
        refine ⟨a :: L, R, ?_, ?_⟩
        · simp [hW]
        · simp [hl, has]
      · have hedge:l = [] ∨ bs = [] :=
          etaBE a l bs tail W hc ht
        rcases hedge with rfl | rfl
        · exact ⟨[], a :: W, by simp, by simp [eta]⟩
        · exact ⟨[a], W, by simp, by simpa [eta] using hc.symm⟩

private theorem etaP {X W r:List (Fin 2)}
    (h:eta W = eta X ++ r) :
    ∃ R, W = X ++ R ∧ r = eta R:=by
  induction X generalizing W r with
  | nil=>exact ⟨W, by simp, by simpa [eta] using h.symm⟩
  | cons a X ih =>
      cases W with
      | nil =>
          fin_cases a <;> simp [eta, etaL] at h
      | cons b W =>
          rw [etaC1, etaC1, List.append_assoc] at h
          fin_cases a <;> fin_cases b <;> simp [etaL] at h
          · obtain ⟨R, hW, hr⟩:=ih h
            exact ⟨R, by simp [hW], hr⟩
          · obtain ⟨R, hW, hr⟩:=ih h
            exact ⟨R, by simp [hW], hr⟩

private theorem etaO {W X l r:List (Fin 2)} (hX:X ≠ [])
    (h:eta W = l ++ eta X ++ r) :
    ∃ L R, W = L ++ X ++ R ∧ l = eta L ∧ r = eta R:=by
  cases X with
  | nil=>contradiction
  | cons a X =>
      rw [etaC1, ← List.append_assoc] at h
      have hm:eta W = l ++ [(0:Fin 2), 1, 1] ++
          ((etaL a).drop 3 ++ eta X ++ r):=by
        fin_cases a <;> simpa [etaL, List.drop] using h
      obtain ⟨L, W', hW, hl⟩:=etaMB hm
      subst W
      rw [hl] at h
      have hp:eta W' = eta (a :: X) ++ r:=by
        simpa only [eta, List.flatMap_cons, List.flatMap_append,
          List.append_assoc, List.append_cancel_left_eq] using h
      obtain ⟨R, hW', hr⟩:=etaP hp
      exact ⟨L, R, by simp [hW'], hl, hr⟩

private theorem etaI:Function.Injective eta:=by
  intro X Y h
  obtain ⟨R, hY, hR⟩ :=
    etaP (W:=Y) (X:=X) (r:=[]) (by simpa using h.symm)
  have:R = []:=by
    cases R with
    | nil=>rfl
    | cons a R=>fin_cases a <;> simp [eta, etaL] at hR
  subst R
  simpa using hY.symm

private theorem basFN (U₃:List (Fin 2)) (hU₃:U₃ ≠ []) :
    ∀ i, baseF U₃ i ≠ []:=by
  intro i
  fin_cases i <;> simp [baseF, hU₃]

private theorem basEN (V₃:List (Fin 2)) (hV₃:V₃ ≠ []) :
    ∀ i, baseE V₃ i ≠ []:=by
  intro i
  fin_cases i <;> simp [baseE, hV₃]

private theorem thuSE (U₃ V₃:List (Fin 2))
    {X Y:List (Fin 2)} :
    ThuS1 (basS U₃ V₃) X Y →
      ThuS1 (encS U₃ V₃) (eta X) (eta Y):=by
  rintro ⟨l, r, x, y, ⟨i, hxy⟩, h⟩
  injection hxy with hx hy
  subst x
  subst y
  refine ⟨eta l, eta r, eta (baseF U₃ i), eta (baseE V₃ i), ?_, ?_⟩
  · exact ⟨i, rfl⟩
  · rcases h with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · exact Or.inl ⟨by simpa [eta] using congrArg eta hX,
        by simpa [eta] using congrArg eta hY⟩
    · exact Or.inr ⟨by simpa [eta] using congrArg eta hX,
        by simpa [eta] using congrArg eta hY⟩

private theorem thuSD (U₃ V₃:List (Fin 2))
    (hU₃:U₃ ≠ []) (hV₃:V₃ ≠ []) {X W:List (Fin 2)}
    (h:ThuS1 (encS U₃ V₃) (eta X) W) :
    ∃ Y, W = eta Y ∧ ThuS1 (basS U₃ V₃) X Y:=by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, h⟩
  simp only [encF, encE] at hxy
  injection hxy with hx hy
  subst x
  subst y
  rcases h with ⟨hX, hW⟩ | ⟨hX, hW⟩
  · obtain ⟨L, R, hX', hl, hr⟩ :=
      etaO (basFN U₃ hU₃ i) hX
    refine ⟨L ++ baseE V₃ i ++ R, ?_, ?_⟩
    · calc
        W = l ++ eta (baseE V₃ i) ++ r:=hW
        _ = eta (L ++ baseE V₃ i ++ R):=by simp [eta, hl, hr]
    · exact ⟨L, R, baseF U₃ i, baseE V₃ i, ⟨i, rfl⟩,
        Or.inl ⟨hX', rfl⟩⟩
  · obtain ⟨L, R, hX', hl, hr⟩ :=
      etaO (basEN V₃ hV₃ i) hX
    refine ⟨L ++ baseF U₃ i ++ R, ?_, ?_⟩
    · calc
        W = l ++ eta (baseF U₃ i) ++ r:=hW
        _ = eta (L ++ baseF U₃ i ++ R):=by simp [eta, hl, hr]
    · exact ⟨L, R, baseF U₃ i, baseE V₃ i, ⟨i, rfl⟩,
        Or.inr ⟨hX', rfl⟩⟩

private theorem thuED (U₃ V₃:List (Fin 2))
    (hU₃:U₃ ≠ []) (hV₃:V₃ ≠ []) {X W:List (Fin 2)}
    (h:ThuE (encS U₃ V₃) (eta X) W) :
    ∃ Y, W = eta Y ∧ ThuE (basS U₃ V₃) X Y:=by
  induction h with
  | refl=>exact ⟨X, rfl, Relation.ReflTransGen.refl⟩
  | tail hab hbc ih =>
      obtain ⟨Y, rfl, hXY⟩:=ih
      obtain ⟨Z, rfl, hYZ⟩:=thuSD U₃ V₃ hU₃ hV₃ hbc
      exact ⟨Z, rfl, hXY.tail hYZ⟩

theorem syn (U₃ V₃ X Y:List (Fin 2))
    (hU₃:U₃ ≠ []) (hV₃:V₃ ≠ []) :
    ThuE (basS U₃ V₃) X Y ↔
      ThuE (encS U₃ V₃) (eta X) (eta Y):=by
  constructor
  · intro h
    exact h.lift eta (fun _ _ hstep=>thuSE U₃ V₃ hstep)
  · intro h
    obtain ⟨Z, hYZ, hXZ⟩:=thuED U₃ V₃ hU₃ hV₃ h
    have:Y = Z:=etaI hYZ
    simpa [this] using hXZ

theorem etaCB {w:List (Fin 2)} (hw:w ≠ []) :
    ConB (eta w):=by
  cases w with
  | nil=>exact (hw rfl).elim
  | cons a w =>
      fin_cases a <;> simp [eta, etaL, ConB]

theorem encSRK
    (U₃ V₃:List (Fin 2))
    {G:Type} [Group G] (s₁ s₂:G)
    (hinv:s₂ = s₁⁻¹)
    (hrel :
      evaP s₁ s₂ (encF U₃ 1) =
        evaP s₁ s₂ (encE V₃ 1)) :
    s₁ = 1 ∧ s₂ = 1:=by
  subst s₂
  simp [encF, encE, baseF, baseE, eta, etaL,
    evaP] at hrel
  exact ⟨hrel, by simp [hrel]⟩

theorem encU
    {U₃ V₃ P₀:List (Fin 2)}
    (hU₃:U₃ ≠ []) (hV₃:V₃ ≠ [])
    (h:¬ ComputablePred fun Q:List (Fin 2) =>
      ThuE (basS U₃ V₃) Q P₀) :
    ¬ ComputablePred fun Q:List (Fin 2) =>
      ThuE (encS U₃ V₃) Q (eta P₀):=by
  apply notCPOMOR h
  exact ⟨eta, etaC, fun Q =>
    syn U₃ V₃ Q P₀ hU₃ hV₃⟩

noncomputable def encD
    (U₃ V₃ P₀:List (Fin 2))
    (hU₃:U₃ ≠ []) (hV₃:V₃ ≠ []) (hP₀:P₀ ≠ [])
    (hund:¬ ComputablePred fun Q:List (Fin 2) =>
      ThuE (basS U₃ V₃) Q P₀) :
    StandingDatum:=by
  have hbaseF:=basFN U₃ hU₃
  have hbaseE:=basEN V₃ hV₃
  refine
    { F:=encF U₃
      E:=encE V₃
      P:=eta P₀
      F_nonempty:=fun i =>
        conBNN (by
          simpa [encF] using etaCB (hbaseF i))
      E_nonempty:=fun i =>
        conBNN (by
          simpa [encE] using etaCB (hbaseE i))
      F_support:=fun i=>by
        simpa [encF] using etaCB (hbaseF i)
      E_support:=fun i=>by
        simpa [encE] using etaCB (hbaseE i)
      P_support:=etaCB hP₀
      undecidable:=by
        simpa [encS] using encU hU₃ hV₃ hund
      kill:=fun s₁ s₂ hinv hrel =>
        encSRK U₃ V₃ s₁ s₂ hinv hrel }

theorem exists_standingDatum:Nonempty StandingDatum:=by
  obtain ⟨U₃, V₃, P₀, hU₃, hV₃, hP₀, hund⟩ :=
    hasUTRS
  exact ⟨encD U₃ V₃ P₀ hU₃ hV₃ hP₀ hund⟩

end Thue

end UU
end

-- GroupUndecidability.GroupTheory.MultipleHNN
section
open Function

namespace UU
namespace MH

noncomputable section

variable {G:Type*} [Group G]
variable (A B:Subgroup G) (phi:A ≃* B)

abbrev StaO:=HNNExtension G A B phi

def staOO:G →* StaO A B phi :=
  HNNExtension.of

abbrev MapA:Subgroup (StaO A B phi) :=
  A.map (staOO A B phi)

abbrev MapB:Subgroup (StaO A B phi) :=
  B.map (staOO A B phi)

def mapE:MapA A B phi ≃* MapB A B phi :=
  (A.equivMapOfInjective (staOO A B phi)
      (HNNExtension.of_injective phi)).symm.trans
    (phi.trans
      (B.equivMapOfInjective (staOO A B phi)
        (HNNExtension.of_injective phi)))

abbrev Ext :=
  HNNExtension (StaO A B phi) (MapA A B phi) (MapB A B phi)
    (mapE A B phi)

def staTO:StaO A B phi →* Ext A B phi :=
  HNNExtension.of

def basE:G →* Ext A B phi :=
  (staTO A B phi).comp (staOO A B phi)

def firS:Ext A B phi :=
  staTO A B phi (HNNExtension.t:StaO A B phi)

def secS:Ext A B phi :=
  HNNExtension.t

abbrev InnRW:=HNNExtension.NormalWord.ReducedWord G A B

abbrev Syl:=ℤˣ × InnRW A B

structure ReducedWord where

  head:InnRW A B

  toList:List (Syl A B)

  chain :
    (toList.map (fun p ↦ (p.1, p.2.prod phi))).IsChain
      (fun a b ↦
        a.2 ∈ HNNExtension.toSubgroup
          (MapA A B phi) (MapB A B phi) a.1 → a.1 = b.1)

namespace ReducedWord

def toO (w:ReducedWord A B phi) :
    HNNExtension.NormalWord.ReducedWord
      (StaO A B phi) (MapA A B phi) (MapB A B phi) where
  head:=w.head.prod phi
  toList:=w.toList.map (fun p ↦ (p.1, p.2.prod phi))
  chain:=w.chain

def eval (w:ReducedWord A B phi):Ext A B phi :=
  w.toO.prod (mapE A B phi)

def ConS (w:ReducedWord A B phi):Prop :=
  w.toList ≠ []

def ConFIH (w:ReducedWord A B phi):Prop :=
  w.head.toList ≠ []

def ConS1 (w:ReducedWord A B phi):Prop :=
  w.ConS ∨ w.ConFIH

theorem evaNMSO (w:ReducedWord A B phi)
    (hsecond:w.ConS) :
    w.eval ∉ MonoidHom.range (staTO A B phi):=by
  intro hbase
  have hnil :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
      (mapE A B phi) w.toO hbase
  have:w.toList = []:=by
    simpa [toO] using hnil
  exact hsecond this

theorem evaNMB (w:ReducedWord A B phi)
    (hstable:w.ConS1) :
    w.eval ∉ MonoidHom.range (basE A B phi):=by
  intro hbase
  rcases hbase with ⟨g, hg⟩
  have hstageOne:w.eval ∈ MonoidHom.range (staTO A B phi) :=
    ⟨staOO A B phi g, by simpa [basE] using hg⟩
  by_cases hsecond:w.ConS
  · exact evaNMSO (A:=A) (B:=B) (phi:=phi) w
      hsecond hstageOne
  · have hfirst:w.ConFIH:=hstable.resolve_left hsecond
    have houterNil:w.toList = []:=not_ne_iff.mp hsecond
    have heq :
        staTO A B phi (w.head.prod phi) =
          staTO A B phi (staOO A B phi g):=by
      simpa [eval, toO, houterNil, basE,
        staTO, staOO,
        HNNExtension.NormalWord.ReducedWord.prod] using hg.symm
    have hinner:w.head.prod phi = staOO A B phi g :=
      (HNNExtension.of_injective (mapE A B phi)) heq
    have hinnerBase :
        w.head.prod phi ∈ MonoidHom.range (staOO A B phi) :=
      ⟨g, hinner.symm⟩
    have hnil :=
      HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
        phi w.head hinnerBase
    exact hfirst hnil

theorem evaNO (w:ReducedWord A B phi)
    (hstable:w.ConS1) :
    w.eval ≠ 1:=by
  intro hOne
  apply evaNMB (A:=A) (B:=B) (phi:=phi) w hstable
  refine ⟨1, ?_⟩
  simp [hOne]

end ReducedWord

end

end MH
end UU
end

-- GroupUndecidability.GroupTheory.MultipleHNN.Flat
section
namespace UU
namespace MH1

open Function

noncomputable section

variable {G:Type*} [Group G]
variable (A B:Subgroup G) (phi:A ≃* B)

structure Syl where
  color:Fin 2
  sign:ℤˣ
  coeff:G

def Rel (x y:Syl (G:=G)):Prop :=
  x.color = y.color →
    x.coeff ∈ HNNExtension.toSubgroup A B x.sign →
      x.sign = y.sign

structure ReducedWord where
  head:G
  toList:List (Syl (G:=G))
  chain:toList.IsChain (Rel A B)

def sig (w:ReducedWord A B):List (Fin 2 × ℤˣ) :=
  w.toList.map fun s ↦ (s.color, s.sign)

def nesS (w:MH.ReducedWord A B phi) :
    List (Fin 2 × ℤˣ) :=
  w.head.toList.map (fun p ↦ (0, p.1)) ++
    w.toList.flatMap fun p ↦
      (1, p.1) :: p.2.toList.map (fun q ↦ (0, q.1))

def staL1:Fin 2 → MH.Ext A B phi
  | 0=>MH.firS A B phi
  | 1=>MH.secS A B phi

def eval (w:ReducedWord A B):MH.Ext A B phi :=
  MH.basE A B phi w.head *
    (w.toList.map fun s ↦
      staL1 A B phi s.color ^ (s.sign:ℤ) *
        MH.basE A B phi s.coeff).prod

private def innE (g:G):MH.InnRW A B where
  head:=g
  toList:=[]
  chain:=List.isChain_nil

private def Front (l:List (Syl (G:=G)))
    (w:MH.ReducedWord A B phi):Prop :=
  match l with
  | []=>w.head.toList = [] ∧ w.toList = []
  | s :: _ =>
      if s.color = 0 then
        ∃ a tail, w.head.toList = (s.sign, a) :: tail
      else
        w.head.toList = [] ∧
          ∃ a tail, w.toList = (s.sign, a) :: tail

private structure Col (g:G) (l:List (Syl (G:=G))) where
  word:MH.ReducedWord A B phi
  head_head:word.head.head = g
  front:Front A B phi l word
  signature_eq:nesS A B phi word =
    l.map fun s ↦ (s.color, s.sign)
  eval_eq:word.eval =
    MH.basE A B phi g *
      (l.map fun s ↦
        staL1 A B phi s.color ^ (s.sign:ℤ) *
          MH.basE A B phi s.coeff).prod
  second_support :
    (∃ s ∈ l, s.color = 1) → word.ConS

private theorem mapTSMI (u:ℤˣ) (g:G) :
    MH.staOO A B phi g ∈
        HNNExtension.toSubgroup
          (MH.MapA A B phi) (MH.MapB A B phi) u ↔
      g ∈ HNNExtension.toSubgroup A B u:=by
  rcases Int.units_eq_one_or u with rfl | rfl
  · constructor
    · rintro ⟨x, hx, heq⟩
      have h:x = g:=HNNExtension.of_injective phi heq
      simpa [h] using hx
    · intro hg
      exact ⟨g, hg, rfl⟩
  · constructor
    · rintro ⟨x, hx, heq⟩
      have h:x = g:=HNNExtension.of_injective phi heq
      simpa [h] using hx
    · intro hg
      exact ⟨g, hg, rfl⟩

private theorem innPNMMON
    (w:MH.InnRW A B) (u:ℤˣ)
    (hne:w.toList ≠ []) :
    w.prod phi ∉ HNNExtension.toSubgroup
      (MH.MapA A B phi) (MH.MapB A B phi) u:=by
  intro hmem
  have hbase:w.prod phi ∈
      MonoidHom.range (MH.staOO A B phi):=by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rcases hmem with ⟨g, hg, heq⟩
      exact ⟨g, heq⟩
    · rcases hmem with ⟨g, hg, heq⟩
      exact ⟨g, heq⟩
  exact hne (HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
    phi w hbase)

private theorem colE (g:G) (l:List (Syl (G:=G)))
    (hchain:l.IsChain (Rel A B)) :
    Nonempty (Col (A:=A) (B:=B) (phi:=phi) g l):=by
  induction l generalizing g with
  | nil =>
      refine ⟨⟨⟨innE A B g, [], List.isChain_nil⟩, rfl, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩⟩
      · simp [nesS, innE]
      · simp [MH.ReducedWord.eval, MH.ReducedWord.toO,
          innE, MH.basE, MH.staTO,
          MH.staOO, HNNExtension.NormalWord.ReducedWord.prod]
      · rintro ⟨s, hs, _⟩
        simp at hs
  | cons s rest ih =>
      have hrest:rest.IsChain (Rel A B):=(List.isChain_cons.1 hchain).2
      rcases ih s.coeff hrest with ⟨c⟩
      by_cases hs:s.color = 0
      · have hinnerChain :
            ((s.sign, c.word.head.head) :: c.word.head.toList).IsChain
              (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup A B a.1 → a.1 = b.1):=by
          cases rest with
          | nil =>
              have hc:=c.front
              simp only [Front] at hc
              rw [hc.1]
              simp
          | cons t tail =>
              by_cases ht:t.color = 0
              · rcases (show ∃ a tail',
                    c.word.head.toList = (t.sign, a) :: tail' by
                    simpa [Front, ht] using c.front) with ⟨a, tail', ha⟩
                rw [ha]
                have hcchain :
                    ((t.sign, a) :: tail').IsChain
                      (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup A B a.1 →
                        a.1 = b.1):=by
                  simpa [ha] using c.word.head.chain
                apply List.IsChain.cons hcchain
                intro y hy hmem
                have hy':(t.sign, a) = y:=by simpa using hy
                subst y
                have hp:=(List.isChain_cons.1 hchain).1 t (by simp)
                apply hp
                · simp [hs, ht]
                · simpa [c.head_head] using hmem
              · have hc:=c.front
                simp only [Front, ht] at hc
                rw [hc.1]
                simp
        let iw:MH.InnRW A B :=
          { head:=g
            toList:=(s.sign, c.word.head.head) :: c.word.head.toList
            chain:=hinnerChain }
        let nw:MH.ReducedWord A B phi :=
          { head:=iw
            toList:=c.word.toList
            chain:=c.word.chain }
        refine ⟨⟨nw, rfl, ?_, ?_, ?_, ?_⟩⟩
        · simp [Front, hs, nw, iw]
        · simp only [nesS, nw, iw, List.map_cons]
          change (0, s.sign) :: nesS A B phi c.word =
            (s.color, s.sign) :: rest.map (fun z ↦ (z.color, z.sign))
          rw [c.signature_eq]
          simp [hs]
        · have hstable:staL1 A B phi s.color =
              MH.firS A B phi:=by
            rw [hs]
            rfl
          have hnweval:nw.eval =
              MH.basE A B phi g *
                MH.firS A B phi ^ (s.sign:ℤ) * c.word.eval:=by
            simp [MH.ReducedWord.eval,
              MH.ReducedWord.toO,
              HNNExtension.NormalWord.ReducedWord.prod, nw, iw,
              MH.basE, MH.firS,
              MH.staTO, MH.staOO, mul_assoc]
          rw [hnweval, c.eval_eq]
          simp only [List.map_cons, List.prod_cons, mul_assoc]
          congr 2
          exact congrArg (fun x ↦ x ^ (s.sign:ℤ)) hstable.symm
        · intro hex
          apply c.second_support
          rcases hex with ⟨z, hz, hzcolor⟩
          have hzrest:z ∈ rest:=by
            have hz':z = s ∨ z ∈ rest:=by simpa using hz
            rcases hz' with hzs | hz
            · subst z
              omega
            · exact hz
          exact ⟨z, hzrest, hzcolor⟩
      · have hs1:s.color = 1:=by
          omega
        have houterChain :
            (((s.sign, c.word.head) :: c.word.toList).map
              (fun p ↦ (p.1, p.2.prod phi))).IsChain
              (fun a b ↦
                a.2 ∈ HNNExtension.toSubgroup
                  (MH.MapA A B phi)
                  (MH.MapB A B phi) a.1 → a.1 = b.1):=by
          cases rest with
          | nil =>
              have hc:=c.front
              simp only [Front] at hc
              rw [hc.2]
              simp
          | cons t tail =>
              by_cases ht:t.color = 0
              · rcases (show ∃ a tail',
                    c.word.head.toList = (t.sign, a) :: tail' by
                    simpa [Front, ht] using c.front) with ⟨a, tail', ha⟩
                simp only [List.map_cons]
                apply List.IsChain.cons c.word.chain
                intro y hy hmem
                exact False.elim
                  (innPNMMON
                    (A:=A) (B:=B) (phi:=phi) c.word.head s.sign
                    (by simp [ha]) hmem)
              · have ht1:t.color = 1:=by
                  omega
                rcases (show c.word.head.toList = [] ∧
                    ∃ a tail', c.word.toList = (t.sign, a) :: tail' by
                    simpa [Front, ht] using c.front) with ⟨hhead, a, tail', htail⟩
                rw [htail]
                simp only [List.map_cons]
                have hcchain :
                    ((t.sign, a.prod phi) ::
                      tail'.map (fun p ↦ (p.1, p.2.prod phi))).IsChain
                      (fun a b ↦
                        a.2 ∈ HNNExtension.toSubgroup
                          (MH.MapA A B phi)
                          (MH.MapB A B phi) a.1 → a.1 = b.1):=by
                  simpa [htail] using c.word.chain
                apply List.IsChain.cons hcchain
                intro y hy hmem
                have hy':(t.sign, a.prod phi) = y:=by simpa using hy
                subst y
                have hp:=(List.isChain_cons.1 hchain).1 t (by simp)
                apply hp
                · simp [hs1, ht1]
                · have hcMem:=(mapTSMI
                      (A:=A) (B:=B) (phi:=phi)
                      s.sign c.word.head.head).1
                    (by simpa [hhead,
                        HNNExtension.NormalWord.ReducedWord.prod,
                        MH.staOO] using hmem)
                  simpa [c.head_head] using hcMem
        let iw:MH.InnRW A B:=innE A B g
        let nw:MH.ReducedWord A B phi :=
          { head:=iw
            toList:=(s.sign, c.word.head) :: c.word.toList
            chain:=houterChain }
        refine ⟨⟨nw, rfl, ?_, ?_, ?_, ?_⟩⟩
        · simp [Front, hs, nw, iw, innE]
        · simp only [nesS, nw, iw, innE, List.map_nil,
            List.nil_append, List.flatMap_cons]
          change (1, s.sign) :: nesS A B phi c.word =
            (s :: rest).map (fun z ↦ (z.color, z.sign))
          rw [c.signature_eq]
          simp [hs1]
        · have hnweval:nw.eval =
              MH.basE A B phi g *
                MH.secS A B phi ^ (s.sign:ℤ) * c.word.eval:=by
            simp [MH.ReducedWord.eval,
              MH.ReducedWord.toO,
              HNNExtension.NormalWord.ReducedWord.prod, nw, iw, innE,
              MH.basE, MH.secS,
              MH.staTO, MH.staOO, mul_assoc]
          rw [hnweval, c.eval_eq]
          simp only [List.map_cons, List.prod_cons, mul_assoc]
          congr 2
          have hstable:staL1 A B phi s.color =
              MH.secS A B phi:=by
            rw [hs1]
            rfl
          exact congrArg (fun x ↦ x ^ (s.sign:ℤ)) hstable.symm
        · intro _
          simp [nw, MH.ReducedWord.ConS]

theorem exiNWS (w:ReducedWord A B) :
    ∃ v:MH.ReducedWord A B phi,
      v.eval = eval A B phi w ∧
        nesS A B phi v = sig A B w:=by
  rcases colE (A:=A) (B:=B) (phi:=phi)
    w.head w.toList w.chain with ⟨c⟩
  exact ⟨c.word, by simpa [eval] using c.eval_eq, by
    simpa [sig] using c.signature_eq⟩

theorem evaNMSOOCCO
    (w:ReducedWord A B)
    (hcolor:∃ s ∈ w.toList, s.color = 1) :
    eval A B phi w ∉ MonoidHom.range (MH.staTO A B phi):=by
  rcases colE (A:=A) (B:=B) (phi:=phi)
    w.head w.toList w.chain with ⟨c⟩
  have hsecond:c.word.ConS:=c.second_support hcolor
  have heval:c.word.eval = eval A B phi w:=by
    simpa [eval] using c.eval_eq
  intro hmem
  exact MH.ReducedWord.evaNMSO
    (A:=A) (B:=B) (phi:=phi) c.word hsecond
      (by simpa [heval] using hmem)

theorem evaNO (w:ReducedWord A B) (hne:w.toList ≠ []) :
    eval A B phi w ≠ 1:=by
  rcases colE (A:=A) (B:=B) (phi:=phi)
    w.head w.toList w.chain with ⟨c⟩
  have hstable:c.word.ConS1:=by
    obtain ⟨s, rest, hl⟩:=List.exists_cons_of_ne_nil hne
    have hc:Front A B phi (s :: rest) c.word:=by
      simpa only [hl] using c.front
    by_cases hs:s.color = 0
    · right
      rcases (by simpa only [Front, hs, if_pos] using hc) with ⟨a, tail, ha⟩
      simp [MH.ReducedWord.ConFIH, ha]
    · left
      rcases (by simpa only [Front, hs, if_neg] using hc) with ⟨hhead, a, tail, ha⟩
      simp [MH.ReducedWord.ConS, ha]
  have hcne:=MH.ReducedWord.evaNO
    (A:=A) (B:=B) (phi:=phi) c.word hstable
  have heval:c.word.eval = eval A B phi w:=by
    simpa [eval] using c.eval_eq
  exact heval ▸ hcne

end

end MH1
end UU

namespace UU
namespace MH1

noncomputable section

variable {G:Type*} [Group G]
variable (A B:Subgroup G) (phi:A ≃* B)

theorem evaNMB (w:ReducedWord A B) (hne:w.toList ≠ []) :
    eval A B phi w ∉
      MonoidHom.range (MH.basE A B phi):=by
  rintro ⟨g, hg⟩
  let shifted:ReducedWord A B :=
    { head:=g⁻¹ * w.head
      toList:=w.toList
      chain:=w.chain }
  have hshifted:eval A B phi shifted =
      MH.basE A B phi g⁻¹ * eval A B phi w:=by
    simp only [shifted, eval, map_mul, mul_assoc]
  have hone:eval A B phi shifted = 1:=by
    rw [hshifted, ← hg]
    simp
  exact evaNO A B phi shifted hne hone

end

end MH1
end UU
end

-- GroupUndecidability.GroupTheory.MultipleHNN.FlatUniqueness
section
namespace UU
namespace MHU

open Function

noncomputable section

variable {G:Type*} [Group G]
variable (A B:Subgroup G) (phi:A ≃* B)

abbrev InnW:=HNNExtension.NormalWord.ReducedWord G A B

def rigML:List (ℤˣ × G) → G → List (ℤˣ × G)
  | [], _=>[]
  | [x], g=>[(x.1, x.2 * g)]
  | x :: y :: rest, g=>x :: rigML (y :: rest) g

theorem rigMLMF (l:List (ℤˣ × G)) (g:G) :
    (rigML l g).map Prod.fst = l.map Prod.fst:=by
  induction l with
  | nil=>rfl
  | cons x xs ih =>
      cases xs with
      | nil=>rfl
      | cons y ys =>
          simp only [rigML, List.map_cons]
          exact congrArg (List.cons x.1) ih

theorem rigMLC
    (l:List (ℤˣ × G))
    (hchain:l.IsChain
      (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup A B a.1 → a.1 = b.1))
    (g:G) :
    (rigML l g).IsChain
      (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup A B a.1 → a.1 = b.1):=by
  induction l with
  | nil =>
      change List.IsChain _ []
      exact List.isChain_nil
  | cons x xs ih =>
      cases xs with
      | nil=>simp [rigML]
      | cons y ys =>
          cases ys with
          | nil=>simpa [rigML] using hchain
          | cons z zs =>
              simp only [rigML]
              rw [List.isChain_cons_cons]
              refine ⟨?_, ih (List.IsChain.tail hchain)⟩
              exact (List.isChain_cons.1 hchain).1 y (by simp)

def rigM (w:InnW A B) (g:G):InnW A B where
  head:=if w.toList = [] then w.head * g else w.head
  toList:=rigML w.toList g
  chain:=rigMLC A B w.toList w.chain g

theorem rigMMF (w:InnW A B) (g:G) :
    (rigM A B w g).toList.map Prod.fst = w.toList.map Prod.fst :=
  rigMLMF w.toList g

theorem rigMLP
    (l:List (ℤˣ × G)) (g:G) (hne:l ≠ []) :
    ((rigML l g).map (fun x ↦
        (HNNExtension.t:HNNExtension G A B phi) ^ (x.1:ℤ) *
          HNNExtension.of x.2)).prod =
      (l.map (fun x ↦
        (HNNExtension.t:HNNExtension G A B phi) ^ (x.1:ℤ) *
          HNNExtension.of x.2)).prod * HNNExtension.of g:=by
  induction l with
  | nil=>exact (hne rfl).elim
  | cons x xs ih =>
      cases xs with
      | nil=>simp [rigML, map_mul, mul_assoc]
      | cons y ys =>
          simp only [rigML, List.map_cons, List.prod_cons]
          rw [ih (by simp)]
          simp [mul_assoc]

theorem rigMP (w:InnW A B) (g:G) :
    (rigM A B w g).prod phi =
      w.prod phi * HNNExtension.of g:=by
  unfold HNNExtension.NormalWord.ReducedWord.prod rigM
  by_cases hnil:w.toList = []
  · simp [hnil, rigML, map_mul]
  · simp only [hnil, ↓reduceIte]
    rw [rigMLP (A:=A) (B:=B) (phi:=phi)
      w.toList g hnil]
    simp [mul_assoc]

theorem innSEOIMMR
    (w₁ w₂:InnW A B)
    (hmem:(w₁.prod phi)⁻¹ * w₂.prod phi ∈
      MonoidHom.range (HNNExtension.of:G →* HNNExtension G A B phi)) :
    w₁.toList.map Prod.fst = w₂.toList.map Prod.fst:=by
  rcases hmem with ⟨g, hg⟩
  have heq:(rigM A B w₁ g).prod phi = w₂.prod phi:=by
    rw [rigMP]
    calc
      w₁.prod phi * HNNExtension.of g =
          w₁.prod phi * ((w₁.prod phi)⁻¹ * w₂.prod phi):=by rw [hg]
      _ = w₂.prod phi:=by group
  rw [← rigMMF A B w₁ g]
  exact (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq phi heq).1

def innLM (g:G) (w:InnW A B):InnW A B where
  head:=g * w.head
  toList:=w.toList
  chain:=w.chain

theorem mapTSLSOR (u:ℤˣ) :
    HNNExtension.toSubgroup
        (MH.MapA A B phi) (MH.MapB A B phi) u ≤
      MonoidHom.range (MH.staOO A B phi):=by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rintro x ⟨a, ha, rfl⟩
    exact ⟨a, rfl⟩
  · rintro x ⟨b, hb, rfl⟩
    exact ⟨b, rfl⟩

theorem ofSMTZ
    {K:Type*} [Group K] (C D:Subgroup K) (psi:C ≃* D)
    (u:ℤˣ) (a:HNNExtension.toSubgroup C D (-u)) :
    HNNExtension.of (a:K) *
        (HNNExtension.t:HNNExtension K C D psi) ^ (u:ℤ) =
      HNNExtension.t ^ (u:ℤ) *
        HNNExtension.of
          (HNNExtension.toSubgroupEquiv psi (-u) a:K):=by
  rcases Int.units_eq_one_or u with rfl | rfl
  · let b:D:=⟨a, a.property⟩
    have h:=HNNExtension.of_mul_t (φ:=psi) b
    change HNNExtension.of (b:K) * HNNExtension.t =
      HNNExtension.t * HNNExtension.of (psi.symm b:K)
    exact h
  · let c:C:=⟨a, a.property⟩
    have h:=HNNExtension.of_mul_inv_t (φ:=psi) c
    change HNNExtension.of (c:K) * HNNExtension.t⁻¹ =
      HNNExtension.t⁻¹ * HNNExtension.of (psi c:K)
    exact h

def outT (p:MH.Syl A B)
    (rest:List (MH.Syl A B))
    (hchain:((p :: rest).map (fun q ↦ (q.1, q.2.prod phi))).IsChain
      (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup
        (MH.MapA A B phi) (MH.MapB A B phi) a.1 →
          a.1 = b.1)):MH.ReducedWord A B phi where
  head:=p.2
  toList:=rest
  chain:=List.IsChain.tail hchain

def nesLB (g:G) (w:MH.ReducedWord A B phi) :
    MH.ReducedWord A B phi where
  head:=innLM A B g w.head
  toList:=w.toList
  chain:=w.chain

@[simp] theorem nesLBS
    (g:G) (w:MH.ReducedWord A B phi) :
    MH1.nesS A B phi
        (nesLB A B phi g w) =
      MH1.nesS A B phi w:=rfl

theorem nesLBE
    (g:G) (w:MH.ReducedWord A B phi) :
    MH.ReducedWord.eval A B phi
        (nesLB A B phi g w) =
      MH.basE A B phi g *
        MH.ReducedWord.eval A B phi w:=by
  simp [nesLB, MH.ReducedWord.eval,
    MH.ReducedWord.toO, innLM,
    HNNExtension.NormalWord.ReducedWord.prod,
    MH.basE, MH.staTO,
    MH.staOO, map_mul, mul_assoc]

theorem nesSEOEE
    (w₁ w₂:MH.ReducedWord A B phi)
    (heval:MH.ReducedWord.eval A B phi w₁ =
      MH.ReducedWord.eval A B phi w₂) :
    MH1.nesS A B phi w₁ =
      MH1.nesS A B phi w₂:=by
  induction hlist₁:w₁.toList generalizing w₁ w₂ with
  | nil =>
      have hout:=HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq
        (MH.mapE A B phi) heval
      have hlist₂:w₂.toList = []:=by
        have hs:=hout.1
        simpa [MH.ReducedWord.toO, hlist₁] using hs.symm
      have hheads:w₁.head.prod phi = w₂.head.prod phi:=by
        apply HNNExtension.of_injective (MH.mapE A B phi)
        simpa [MH.ReducedWord.eval,
          MH.ReducedWord.toO, hlist₁, hlist₂,
          HNNExtension.NormalWord.ReducedWord.prod] using heval
      have hinner :=
        (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq phi hheads).1
      simpa [MH1.nesS, hlist₁, hlist₂,
        List.map_map, Function.comp_def] using
        congrArg (List.map (fun u:ℤˣ ↦ ((0:Fin 2), u))) hinner
  | cons p₁ rest₁ ih =>
      rcases p₁ with ⟨u₁, c₁⟩
      have hout:=HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq
        (MH.mapE A B phi) heval
      cases hlist₂:w₂.toList with
      | nil =>
          have hs:=hout.1
          simp [MH.ReducedWord.toO, hlist₁, hlist₂] at hs
      | cons p₂ rest₂ =>
          rcases p₂ with ⟨u₂, c₂⟩
          have hsigns:=hout.1
          have hu:u₁ = u₂:=by
            simpa [MH.ReducedWord.toO, hlist₁, hlist₂] using
              congrArg List.head? hsigns
          subst u₂
          have hheadMem :
              (w₁.head.prod phi)⁻¹ * w₂.head.prod phi ∈
                HNNExtension.toSubgroup
                  (MH.MapA A B phi)
                  (MH.MapB A B phi) (-u₁):=by
            apply hout.2 u₁
            simp [MH.ReducedWord.toO, hlist₁]
          have hheadRange :
              (w₁.head.prod phi)⁻¹ * w₂.head.prod phi ∈
                MonoidHom.range (MH.staOO A B phi) :=
            mapTSLSOR A B phi (-u₁) hheadMem
          have hheadSigns:=innSEOIMMR
            A B phi w₁.head w₂.head hheadRange

          let k:HNNExtension.toSubgroup
              (MH.MapA A B phi)
              (MH.MapB A B phi) (-u₁) :=
            ⟨(w₁.head.prod phi)⁻¹ * w₂.head.prod phi, hheadMem⟩
          let k':=HNNExtension.toSubgroupEquiv
            (MH.mapE A B phi) (-u₁) k
          have hk'Mem:(k':MH.StaO A B phi) ∈
              HNNExtension.toSubgroup
                (MH.MapA A B phi)
                (MH.MapB A B phi) u₁:=by
            simpa using k'.property
          have hkRange:(k':MH.StaO A B phi) ∈
              MonoidHom.range (MH.staOO A B phi) :=
            mapTSLSOR A B phi u₁ hk'Mem
          rcases hkRange with ⟨g, hg⟩

          have hchain₁ :
              (((u₁, c₁) :: rest₁).map
                (fun q ↦ (q.1, q.2.prod phi))).IsChain
                (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup
                  (MH.MapA A B phi)
                  (MH.MapB A B phi) a.1 → a.1 = b.1):=by
            simpa [hlist₁] using w₁.chain
          have hchain₂ :
              (((u₁, c₂) :: rest₂).map
                (fun q ↦ (q.1, q.2.prod phi))).IsChain
                (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup
                  (MH.MapA A B phi)
                  (MH.MapB A B phi) a.1 → a.1 = b.1):=by
            simpa [hlist₂] using w₂.chain
          let t₁:=outT A B phi (u₁, c₁) rest₁ hchain₁
          let t₂:=outT A B phi (u₁, c₂) rest₂ hchain₂

          have hw₁eval:MH.ReducedWord.eval A B phi w₁ =
              MH.staTO A B phi (w₁.head.prod phi) *
                MH.secS A B phi ^ (u₁:ℤ) *
                  MH.ReducedWord.eval A B phi t₁:=by
            simp [MH.ReducedWord.eval,
              MH.ReducedWord.toO, hlist₁, t₁, outT,
              HNNExtension.NormalWord.ReducedWord.prod,
              MH.staTO, MH.secS, mul_assoc]
          have hw₂eval:MH.ReducedWord.eval A B phi w₂ =
              MH.staTO A B phi (w₂.head.prod phi) *
                MH.secS A B phi ^ (u₁:ℤ) *
                  MH.ReducedWord.eval A B phi t₂:=by
            simp [MH.ReducedWord.eval,
              MH.ReducedWord.toO, hlist₂, t₂, outT,
              HNNExtension.NormalWord.ReducedWord.prod,
              MH.staTO, MH.secS, mul_assoc]
          have hkhead:w₂.head.prod phi = w₁.head.prod phi * (k:_):=by
            change w₂.head.prod phi = w₁.head.prod phi *
              ((w₁.head.prod phi)⁻¹ * w₂.head.prod phi)
            group
          have hmove :
              MH.staTO A B phi (k:_) *
                  MH.secS A B phi ^ (u₁:ℤ) =
                MH.secS A B phi ^ (u₁:ℤ) *
                  MH.staTO A B phi (k':_) :=
            ofSMTZ
              (MH.MapA A B phi)
              (MH.MapB A B phi)
              (MH.mapE A B phi) u₁ k
          have htail :
              MH.ReducedWord.eval A B phi t₁ =
                MH.basE A B phi g *
                  MH.ReducedWord.eval A B phi t₂:=by
            change MH.ReducedWord.eval A B phi t₁ =
              MH.staTO A B phi
                  (MH.staOO A B phi g) *
                MH.ReducedWord.eval A B phi t₂
            rw [hg]
            have hall:=heval
            rw [hw₁eval, hw₂eval, hkhead, map_mul] at hall
            rw [mul_assoc
              (MH.staTO A B phi (w₁.head.prod phi))
              (MH.staTO A B phi (k:_))
              (MH.secS A B phi ^ (u₁:ℤ))] at hall
            rw [hmove] at hall
            have hcancel :
                (MH.staTO A B phi (w₁.head.prod phi) *
                    MH.secS A B phi ^ (u₁:ℤ)) *
                    MH.ReducedWord.eval A B phi t₁ =
                  (MH.staTO A B phi (w₁.head.prod phi) *
                    MH.secS A B phi ^ (u₁:ℤ)) *
                    (MH.staTO A B phi (k':_) *
                      MH.ReducedWord.eval A B phi t₂):=by
              simpa only [mul_assoc] using hall
            exact mul_left_cancel hcancel
          have htailShift :
              MH.ReducedWord.eval A B phi t₁ =
                MH.ReducedWord.eval A B phi
                  (nesLB A B phi g t₂):=by
            rw [nesLBE]
            exact htail
          have hsTail:=ih t₁ (nesLB A B phi g t₂)
            htailShift (by rfl)
          rw [nesLBS] at hsTail
          have hheadColored :
              w₁.head.toList.map (fun p ↦ ((0:Fin 2), p.1)) =
                w₂.head.toList.map (fun p ↦ ((0:Fin 2), p.1)):=by
            simpa [List.map_map, Function.comp_def] using
              congrArg (List.map (fun u:ℤˣ ↦ ((0:Fin 2), u)))
                hheadSigns
          simp only [MH1.nesS, hlist₁, hlist₂,
            List.flatMap_cons]
          rw [hheadColored]
          change _ ++ (1, u₁) ::
              MH1.nesS A B phi t₁ =
            _ ++ (1, u₁) ::
              MH1.nesS A B phi t₂
          rw [hsTail]

theorem sigEOEE
    (w₁ w₂:MH1.ReducedWord A B)
    (heval:MH1.eval A B phi w₁ =
      MH1.eval A B phi w₂) :
    MH1.sig A B w₁ =
      MH1.sig A B w₂:=by
  rcases MH1.exiNWS A B phi w₁ with
    ⟨v₁, hv₁eval, hv₁sig⟩
  rcases MH1.exiNWS A B phi w₂ with
    ⟨v₂, hv₂eval, hv₂sig⟩
  have hv:MH.ReducedWord.eval A B phi v₁ =
      MH.ReducedWord.eval A B phi v₂:=by
    rw [hv₁eval, hv₂eval, heval]
  calc
    MH1.sig A B w₁ =
        MH1.nesS A B phi v₁:=hv₁sig.symm
    _ = MH1.nesS A B phi v₂ :=
      nesSEOEE A B phi v₁ v₂ hv
    _ = MH1.sig A B w₂:=hv₂sig

end

end MHU
end UU
end

-- GroupUndecidability.GroupTheory.CoprodILemmas
section
open Function

namespace Monoid.CoprodI

variable {ι:Type*} {M N:ι → Type*}
variable [∀ i, Group (M i)] [∀ i, Group (N i)]

private def letterMap (f:∀ i, M i →* N i):(Σ i, M i) → (Σ i, N i)
  | ⟨i, x⟩=>⟨i, f i x⟩

private theorem letMI (f:∀ i, M i →* N i)
    (hf:∀ i, Injective (f i)):Injective (letterMap f):=by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hij:i = j:=congrArg Sigma.fst h
  subst j
  refine Sigma.ext (x:=⟨i, x⟩) (y:=⟨i, y⟩) rfl ?_
  exact heq_of_eq (hf i (eq_of_heq (Sigma.ext_iff.mp h).2))

private def worM (f:∀ i, M i →* N i) (hf:∀ i, Injective (f i))
    (w:Word M):Word N where
  toList:=w.toList.map (letterMap f)
  ne_one:=by
    intro l hl
    rcases List.mem_map.mp hl with ⟨l', hl', rfl⟩
    rcases l' with ⟨i, x⟩
    simp only [letterMap]
    intro hx
    exact w.ne_one ⟨i, x⟩ hl' (hf i (hx.trans (f i).map_one.symm))
  chain_ne:=by
    rw [List.isChain_map]
    exact w.chain_ne.imp fun a b hab h=>hab (by simpa [letterMap] using h)

private theorem worMI (f:∀ i, M i →* N i)
    (hf:∀ i, Injective (f i)):Injective (worM f hf):=by
  intro u v huv
  apply Word.ext
  have h:=congrArg Word.toList huv
  change u.toList.map (letterMap f) = v.toList.map (letterMap f) at h
  exact (List.map_injective_iff.mpr (letMI f hf))
    h

def famM (f:∀ i, M i →* N i):CoprodI M →* CoprodI N :=
  lift fun i=>(of:N i →* CoprodI N).comp (f i)

private theorem worMP (f:∀ i, M i →* N i)
    (hf:∀ i, Injective (f i)) (w:Word M) :
    (worM f hf w).prod = famM f w.prod:=by
  simp only [Word.prod, worM, List.map_map, map_list_prod]
  congr 1

theorem famMI (f:∀ i, M i →* N i)
    [DecidableEq ι] [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (N i)]
    (hf:∀ i, Injective (f i)):Injective (famM f):=by
  intro x y hxy
  apply Word.equiv.injective
  apply worMI f hf
  apply Word.equiv.symm.injective
  change (worM f hf (Word.equiv x)).prod =
    (worM f hf (Word.equiv y)).prod
  rw [worMP, worMP]
  have hx:(Word.equiv x).prod = x:=Word.equiv.symm_apply_apply x
  have hy:(Word.equiv y).prod = y:=Word.equiv.symm_apply_apply y
  simpa [hx, hy] using hxy

namespace NeWord

variable {I:Type*} {H:I → Type*} [∀ i, Group (H i)]

end NeWord

end Monoid.CoprodI

namespace FreeGroup

end FreeGroup
end

-- GroupUndecidability.Borisov.Model.HNNModel
section
open Function
open Monoid

namespace UU.BH

noncomputable section

abbrev Base:=FreeGroup (Fin 2)

def d:Base:=FreeGroup.of 0
def e:Base:=FreeGroup.of 1

private def intF:Multiplicative ℤ →* Multiplicative ℤ where
  toFun z:=Multiplicative.ofAdd (4 * Multiplicative.toAdd z)
  map_one':=by simp
  map_mul' x y:=by
    apply Multiplicative.toAdd.injective
    simp [mul_add]

private theorem intFI:Injective intF:=by
  intro x y h
  apply Multiplicative.toAdd.injective
  have h':=congrArg Multiplicative.toAdd h
  simp only [intF] at h'
  exact mul_left_cancel₀ (by norm_num:(4:ℤ) ≠ 0) h'

private def cycF:FreeGroup Unit →* FreeGroup Unit :=
  FreeGroup.mulEquivIntOfUnique.symm.toMonoidHom.comp
    (intF.comp FreeGroup.mulEquivIntOfUnique.toMonoidHom)

private theorem cycFI:Injective cycF :=
  FreeGroup.mulEquivIntOfUnique.symm.injective.comp
    (intFI.comp FreeGroup.mulEquivIntOfUnique.injective)

private theorem cycFG :
    cycF (FreeGroup.of ()) = FreeGroup.of () ^ 4:=by
  apply FreeGroup.mulEquivIntOfUnique.injective
  simp [cycF, intF, FreeGroup.mulEquivIntOfUnique,
    FreeGroup.equivIntOfUnique]

private def comA:(i:Fin 2) → FreeGroup Unit →* FreeGroup Unit
  | 0=>MonoidHom.id _
  | 1=>cycF

private def comB:(i:Fin 2) → FreeGroup Unit →* FreeGroup Unit
  | 0=>cycF
  | 1=>MonoidHom.id _

private theorem comAI (i:Fin 2):Injective (comA i):=by
  fin_cases i
  · exact Function.injective_id
  · exact cycFI

private theorem comBI (i:Fin 2):Injective (comB i):=by
  fin_cases i
  · exact cycFI
  · exact Function.injective_id

private def frePS
    (f:(i:Fin 2) → FreeGroup Unit →* FreeGroup Unit):Base →* Base :=
  freeGroupEquivCoprodI.symm.toMonoidHom.comp
    ((CoprodI.famM f).comp freeGroupEquivCoprodI.toMonoidHom)

def alpha:Base →* Base:=frePS comA
def beta:Base →* Base:=frePS comB

theorem alpI:Injective alpha :=
  freeGroupEquivCoprodI.symm.injective.comp
    ((CoprodI.famMI comA comAI).comp
      freeGroupEquivCoprodI.injective)

theorem betI:Injective beta :=
  freeGroupEquivCoprodI.symm.injective.comp
    ((CoprodI.famMI comB comBI).comp
      freeGroupEquivCoprodI.injective)

@[simp] theorem alpha_d:alpha d = d:=by
  simp [alpha, d, frePS, comA, CoprodI.famM]

@[simp] theorem alpha_e:alpha e = e ^ 4:=by
  simp [alpha, e, frePS, comA, cycFG,
    CoprodI.famM]

@[simp] theorem beta_d:beta d = d ^ 4:=by
  simp [beta, d, frePS, comB, cycFG,
    CoprodI.famM]

@[simp] theorem beta_e:beta e = e:=by
  simp [beta, e, frePS, comB, CoprodI.famM]

theorem alpEL:alpha = FreeGroup.lift ![d, e ^ 4]:=by
  ext i
  fin_cases i
  · simpa [d] using alpha_d
  · simpa [e] using alpha_e

theorem betEL:beta = FreeGroup.lift ![d ^ 4, e]:=by
  ext i
  fin_cases i
  · simpa [d] using beta_d
  · simpa [e] using beta_e

abbrev A0:Subgroup Base:=alpha.range
abbrev B0:Subgroup Base:=beta.range

noncomputable def inA0:Base ≃* A0:=MonoidHom.ofInjective alpI
noncomputable def inB0:Base ≃* B0:=MonoidHom.ofInjective betI

noncomputable def phi0:A0 ≃* B0 :=
  inA0.symm.trans inB0

@[simp] theorem phi0_inA0 (x:Base):phi0 (inA0 x) = inB0 x:=by
  simp [phi0]

@[simp] theorem coe_inA0 (x:Base):(inA0 x:Base) = alpha x :=
  MonoidHom.ofInjective_apply alpI

@[simp] theorem coe_inB0 (x:Base):(inB0 x:Base) = beta x :=
  MonoidHom.ofInjective_apply betI

abbrev Sta:=HNNExtension Base A0 B0 phi0

def of0:Base →* Sta:=HNNExtension.of
def s1:Sta:=HNNExtension.t

theorem of0I:Injective of0:=HNNExtension.of_injective phi0

theorem staSMD:s1 * of0 d = of0 (d ^ 4) * s1:=by
  simpa [s1, of0] using
    (HNNExtension.t_mul_of (φ:=phi0) (inA0 d))

theorem staSMEF:s1 * of0 (e ^ 4) = of0 e * s1:=by
  simpa [s1, of0] using
    (HNNExtension.t_mul_of (φ:=phi0) (inA0 e))

theorem staDFMS:of0 (d ^ 4) * s1 = s1 * of0 d :=
  staSMD.symm

theorem staEMS:of0 e * s1 = s1 * of0 (e ^ 4) :=
  staSMEF.symm

abbrev A1:Subgroup Sta:=A0.map of0
abbrev B1:Subgroup Sta:=B0.map of0

noncomputable def inA1:A0 ≃* A1 :=
  A0.equivMapOfInjective of0 of0I

noncomputable def inB1:B0 ≃* B1 :=
  B0.equivMapOfInjective of0 of0I

noncomputable def phi1:A1 ≃* B1 :=
  inA1.symm.trans (phi0.trans inB1)

@[simp] theorem phi1_inA1 (a:A0):phi1 (inA1 a) = inB1 (phi0 a):=by
  simp [phi1]

@[simp] theorem coe_inA1 (a:A0):(inA1 a:Sta) = of0 a :=
  Subgroup.coe_equivMapOfInjective_apply A0 of0 of0I a

@[simp] theorem coe_inB1 (b:B0):(inB1 b:Sta) = of0 b :=
  Subgroup.coe_equivMapOfInjective_apply B0 of0 of0I b

abbrev Gam1:=HNNExtension Sta A1 B1 phi1

def of1:Sta →* Gam1:=HNNExtension.of
def d3:Gam1:=of1 (of0 d)
def e3:Gam1:=of1 (of0 e)
def s1_3:Gam1:=of1 s1
def s2_3:Gam1:=HNNExtension.t

theorem gamDFMS:d3 ^ 4 * s1_3 = s1_3 * d3:=by
  simpa [d3, s1_3, map_pow] using congrArg of1 staDFMS

theorem gamEMS:e3 * s1_3 = s1_3 * e3 ^ 4:=by
  simpa [e3, s1_3, map_pow] using congrArg of1 staEMS

theorem gamSMD:s2_3 * d3 = d3 ^ 4 * s2_3:=by
  simpa [s2_3, d3, of1] using
    (HNNExtension.t_mul_of (φ:=phi1) (inA1 (inA0 d)))

theorem gamSMEF:s2_3 * e3 ^ 4 = e3 * s2_3:=by
  simpa [s2_3, e3, of1, map_pow] using
    (HNNExtension.t_mul_of (φ:=phi1) (inA1 (inA0 e)))

theorem gamDFMS1:d3 ^ 4 * s2_3 = s2_3 * d3 :=
  gamSMD.symm

theorem gamEMS1:e3 * s2_3 = s2_3 * e3 ^ 4 :=
  gamSMEF.symm

end
end UU.BH
end

-- GroupUndecidability.GroupTheory.HNNLemmas
section
open Set

namespace UU
namespace HH

variable {G:Type*} [Group G]
variable {A B:Subgroup G} {phi:A ≃* B}

noncomputable def equROI
    {H:Type*} [Group H] (f:H →* G) (hf:Function.Injective f) :
    H ≃* MonoidHom.range f :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hf,
      f.rangeRestrict_surjective⟩

noncomputable def ranE
    {H:Type*} [Group H] (f g:H →* G)
    (hf:Function.Injective f) (hg:Function.Injective g) :
    MonoidHom.range f ≃* MonoidHom.range g :=
  (equROI f hf).symm.trans (equROI g hg)

def genWS (H:Subgroup G) :
    Subgroup (HNNExtension G A B phi) :=
  Subgroup.closure
    ((↑(H.map (HNNExtension.of (A:=A) (B:=B) (φ:=phi))) :
        Set (HNNExtension G A B phi)) ∪
      {HNNExtension.t (A:=A) (B:=B) (φ:=phi)})

def conH
    {G':Type*} [Group G'] {A' B':Subgroup G'} {φ':A' ≃* B'}
    (e:G ≃* G') (eA:A ≃* A') (eB:B ≃* B')
    (hA:∀ a:A, (eA a:G') = e (a:G))
    (hB:∀ b:B, (eB b:G') = e (b:G))
    (hφ:∀ a:A, eB (phi a) = φ' (eA a)) :
    HNNExtension G A B phi →* HNNExtension G' A' B' φ' :=
  HNNExtension.lift
    ((HNNExtension.of (A:=A') (B:=B') (φ:=φ')).comp e.toMonoidHom)
    (HNNExtension.t (A:=A') (B:=B') (φ:=φ')) (by
      intro a
      have ht:=HNNExtension.t_mul_of (φ:=φ') (eA a)
      change
        HNNExtension.t * HNNExtension.of (e (a:G)) =
          HNNExtension.of (e (phi a:G)) * HNNExtension.t
      rw [← hA a, ← hB (phi a)]
      simpa [hφ a] using ht)

@[simp]
theorem congrHom_of
    {G':Type*} [Group G'] {A' B':Subgroup G'} {φ':A' ≃* B'}
    (e:G ≃* G') (eA:A ≃* A') (eB:B ≃* B')
    (hA:∀ a:A, (eA a:G') = e (a:G))
    (hB:∀ b:B, (eB b:G') = e (b:G))
    (hφ:∀ a:A, eB (phi a) = φ' (eA a)) (g:G) :
    conH e eA eB hA hB hφ
        (HNNExtension.of (A:=A) (B:=B) (φ:=phi) g) =
      HNNExtension.of (A:=A') (B:=B') (φ:=φ') (e g):=by
  simp [conH]

@[simp]
theorem congrHom_t
    {G':Type*} [Group G'] {A' B':Subgroup G'} {φ':A' ≃* B'}
    (e:G ≃* G') (eA:A ≃* A') (eB:B ≃* B')
    (hA:∀ a:A, (eA a:G') = e (a:G))
    (hB:∀ b:B, (eB b:G') = e (b:G))
    (hφ:∀ a:A, eB (phi a) = φ' (eA a)) :
    conH e eA eB hA hB hφ
        (HNNExtension.t (A:=A) (B:=B) (φ:=phi)) =
      HNNExtension.t (A:=A') (B:=B') (φ:=φ'):=by
  simp [conH]

noncomputable def congr
    {G':Type*} [Group G'] {A' B':Subgroup G'} {φ':A' ≃* B'}
    (e:G ≃* G') (eA:A ≃* A') (eB:B ≃* B')
    (hA:∀ a:A, (eA a:G') = e (a:G))
    (hB:∀ b:B, (eB b:G') = e (b:G))
    (hφ:∀ a:A, eB (phi a) = φ' (eA a)) :
    HNNExtension G A B phi ≃* HNNExtension G' A' B' φ':=by
  let hA':∀ a':A', (eA.symm a':G) = e.symm (a':G'):=by
    intro a'
    apply e.injective
    rw [e.apply_symm_apply, ← hA (eA.symm a'), eA.apply_symm_apply]
  let hB':∀ b':B', (eB.symm b':G) = e.symm (b':G'):=by
    intro b'
    apply e.injective
    rw [e.apply_symm_apply, ← hB (eB.symm b'), eB.apply_symm_apply]
  let hφ':∀ a':A', eB.symm (φ' a') = phi (eA.symm a'):=by
    intro a'
    apply eB.injective
    rw [eB.apply_symm_apply, hφ (eA.symm a'), eA.apply_symm_apply]
  let f:=conH e eA eB hA hB hφ
  let g:=conH e.symm eA.symm eB.symm hA' hB' hφ'
  refine
    { toFun:=f
      invFun:=g
      left_inv:=?_
      right_inv:=?_
      map_mul':=map_mul f }
  · intro x
    have hgf:g.comp f = MonoidHom.id _:=by
      apply HNNExtension.hom_ext
      · ext z
        simp [f, g]
      · simp [f, g]
    exact DFunLike.congr_fun hgf x
  · intro x
    have hfg:f.comp g = MonoidHom.id _:=by
      apply HNNExtension.hom_ext
      · ext z
        simp [f, g]
      · simp [f, g]
    exact DFunLike.congr_fun hfg x

def resA (H:Subgroup G):Subgroup H :=
  A.comap H.subtype

def resB (H:Subgroup G):Subgroup H :=
  B.comap H.subtype

def resP (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H) :
    resA (A:=A) H ≃* resB (B:=B) H where
  toFun a :=
    ⟨⟨phi ⟨((a:H):G), a.property⟩,
        (hphi ⟨((a:H):G), a.property⟩).mp (a:H).property⟩,
      (phi ⟨((a:H):G), a.property⟩).property⟩
  invFun b :=
    let bb:B:=⟨((b:H):G), b.property⟩
    let aa:A:=phi.symm bb
    ⟨⟨(aa:G), (hphi aa).mpr (by simp [bb, aa, (b:H).property])⟩,
      aa.property⟩
  left_inv a:=by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x:A ↦ (x:G)) (phi.symm_apply_apply ⟨((a:H):G), a.property⟩)
  right_inv b:=by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x:B ↦ (x:G)) (phi.apply_symm_apply ⟨((b:H):G), b.property⟩)
  map_mul' a b:=by
    refine Subtype.ext (Subtype.ext ?_)
    change
      (phi
          (⟨((a:H):G) * ((b:H):G),
            A.mul_mem a.property b.property⟩:A):G) = _
    let aa:A:=⟨((a:H):G), a.property⟩
    let bb:A:=⟨((b:H):G), b.property⟩
    exact congrArg (fun x:B ↦ (x:G)) (map_mul phi aa bb)

def resE (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H) :
    HNNExtension H (resA (A:=A) H) (resB (B:=B) H)
        (resP H hphi) →*
      HNNExtension G A B phi :=
  HNNExtension.lift
    ((HNNExtension.of (A:=A) (B:=B) (φ:=phi)).comp H.subtype)
    (HNNExtension.t (A:=A) (B:=B) (φ:=phi)) (by
      intro a
      change HNNExtension.t * HNNExtension.of (((a:H):G)) =
        HNNExtension.of
            ((((resP H hphi) a:resB (B:=B) H):H):G) *
          HNNExtension.t
      simpa [resP] using HNNExtension.t_mul_of
        (φ:=phi) (⟨((a:H):G), a.property⟩:A))

@[simp]
theorem resEO (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H) (h:H) :
    resE H hphi (HNNExtension.of h) =
      HNNExtension.of (h:G):=by
  simp [resE]

@[simp]
theorem resET (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H) :
    resE H hphi HNNExtension.t = HNNExtension.t:=by
  simp [resE]

theorem resER (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H) :
    MonoidHom.range (resE H hphi) =
      genWS (A:=A) (B:=B) (phi:=phi) H:=by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    induction y using HNNExtension.induction_on with
    | of h =>
        apply Subgroup.subset_closure
        left
        exact ⟨h, h.property, by simp⟩
    | t =>
        apply Subgroup.subset_closure
        exact Or.inr (Set.mem_singleton _)
    | mul x y hx hy=>simpa using Subgroup.mul_mem _ hx hy
    | inv x hx=>simpa using Subgroup.inv_mem _ hx
  · unfold genWS
    rw [Subgroup.closure_le]
    rintro x (hx | rfl)
    · rcases hx with ⟨h, hh, rfl⟩
      exact ⟨HNNExtension.of (⟨h, hh⟩:H), by simp⟩
    · exact ⟨HNNExtension.t, by simp⟩

private lemma memRTS (H:Subgroup G) (u:ℤˣ) (h:H)
    (hh:(h:G) ∈ HNNExtension.toSubgroup A B u) :
    h ∈ HNNExtension.toSubgroup
      (resA (A:=A) H) (resB (B:=B) H) u:=by
  rcases Int.units_eq_one_or u with rfl | rfl
  · change ((h:G) ∈ A)
    simpa using hh
  · change ((h:G) ∈ B)
    simpa using hh

private def mapRRW (H:Subgroup G)
    (w:HNNExtension.NormalWord.ReducedWord H
      (resA (A:=A) H) (resB (B:=B) H)) :
    HNNExtension.NormalWord.ReducedWord G A B where
  head:=(w.head:G)
  toList:=w.toList.map (fun x ↦ (x.1, (x.2:G)))
  chain:=by
    rw [List.isChain_map]
    apply w.chain.imp
    intro a b hab hmem
    exact hab (memRTS H a.1 a.2 hmem)

private lemma mapRRWP (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H)
    (w:HNNExtension.NormalWord.ReducedWord H
      (resA (A:=A) H) (resB (B:=B) H)) :
    (mapRRW (A:=A) (B:=B) H w).prod phi =
      resE H hphi (w.prod (resP H hphi)):=by
  simp only [HNNExtension.NormalWord.ReducedWord.prod,
    mapRRW, List.map_map, map_mul, map_list_prod]
  congr 1
  induction w.toList with
  | nil=>simp
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      simp [resE]

private theorem resEPB (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H)
    (y:HNNExtension H (resA (A:=A) H) (resB (B:=B) H)
      (resP H hphi))
    (hy:resE H hphi y ∈
      MonoidHom.range (HNNExtension.of (A:=A) (B:=B) (φ:=phi))) :
    ∃ h:H, y = HNNExtension.of h:=by
  let psi:=resP H hphi
  let:Nonempty (HNNExtension.NormalWord.TransversalPair H
      (resA (A:=A) H) (resB (B:=B) H)) :=
    HNNExtension.NormalWord.TransversalPair.nonempty _ _ _
  let d:HNNExtension.NormalWord.TransversalPair H
      (resA (A:=A) H) (resB (B:=B) H) :=
    Classical.choice inferInstance
  let w:HNNExtension.NormalWord d :=
    (HNNExtension.NormalWord.equiv psi d) y
  have hwy:w.toReducedWord.prod psi = y :=
    (HNNExtension.NormalWord.equiv psi d).symm_apply_apply y
  have hmapped :
      (mapRRW (A:=A) (B:=B) H w.toReducedWord).prod phi ∈
        MonoidHom.range (HNNExtension.of (A:=A) (B:=B) (φ:=phi)):=by
    rw [mapRRWP H hphi, hwy]
    exact hy
  have hnilmap :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range phi
      (mapRRW (A:=A) (B:=B) H w.toReducedWord) hmapped
  have hnil:w.toList = []:=by
    simpa [mapRRW] using hnilmap
  refine ⟨w.head, ?_⟩
  rw [← hwy]
  simp [HNNExtension.NormalWord.ReducedWord.prod, hnil]

theorem resEI (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H) :
    Function.Injective (resE H hphi):=by
  apply (injective_iff_map_eq_one (resE H hphi)).mpr
  intro y hy
  have hybase:resE H hphi y ∈
      MonoidHom.range
        (HNNExtension.of (A:=A) (B:=B) (φ:=phi)):=by
    refine ⟨1, ?_⟩
    simpa using hy.symm
  rcases resEPB H hphi y hybase with ⟨h, rfl⟩
  rw [resEO] at hy
  have hh:(h:G) = 1:=by
    apply HNNExtension.of_injective phi
    simpa using hy
  have hH:h = 1:=by
    apply Subtype.ext
    exact hh
  simp [hH]

noncomputable def resEGWS (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H) :
    HNNExtension H (resA (A:=A) H) (resB (B:=B) H)
        (resP H hphi) ≃*
      genWS (A:=A) (B:=B) (phi:=phi) H :=
  (MonoidHom.ofInjective (resEI H hphi)).trans
    (MulEquiv.subgroupCongr (resER H hphi))

@[simp]
theorem resEGWSC (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H)
    (x:HNNExtension H (resA (A:=A) H)
      (resB (B:=B) H) (resP H hphi)) :
    ((resEGWS H hphi x :
        genWS (A:=A) (B:=B) (phi:=phi) H) :
      HNNExtension G A B phi) = resE H hphi x:=by
  simp [resEGWS,
    MonoidHom.ofInjective_apply, MulEquiv.subgroupCongr_apply]

theorem exiRWOMGWS
    (H:Subgroup G)
    (hphi:∀ a:A, (a:G) ∈ H ↔ (phi a:G) ∈ H)
    {x:HNNExtension G A B phi}
    (hx:x ∈ genWS (A:=A) (B:=B) (phi:=phi) H) :
    ∃ w:HNNExtension.NormalWord.ReducedWord G A B,
      w.prod phi = x ∧ w.head ∈ H ∧ ∀ p ∈ w.toList, p.2 ∈ H:=by
  rw [← resER H hphi] at hx
  rcases hx with ⟨y, rfl⟩
  let psi:=resP H hphi
  let:Nonempty (HNNExtension.NormalWord.TransversalPair H
      (resA (A:=A) H) (resB (B:=B) H)) :=
    HNNExtension.NormalWord.TransversalPair.nonempty _ _ _
  let d:HNNExtension.NormalWord.TransversalPair H
      (resA (A:=A) H) (resB (B:=B) H) :=
    Classical.choice inferInstance
  let w:HNNExtension.NormalWord d :=
    (HNNExtension.NormalWord.equiv psi d) y
  let wm:=mapRRW (A:=A) (B:=B) H w.toReducedWord
  refine ⟨wm, ?_, ?_, ?_⟩
  · rw [mapRRWP H hphi]
    exact congrArg (resE H hphi)
      ((HNNExtension.NormalWord.equiv psi d).symm_apply_apply y)
  · exact w.head.property
  · intro p hp
    dsimp [wm, mapRRW] at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact q.2.property

abbrev CenH (G:Type*) [Group G] (C:Subgroup G) :=
  HNNExtension G C C (MulEquiv.refl C)

def cenO (C:Subgroup G):G →* CenH G C :=
  HNNExtension.of

def cenS (C:Subgroup G):CenH G C :=
  HNNExtension.t

theorem cenOCSI (C:Subgroup G) (g:G) :
    Commute (cenO C g) (cenS C) ↔ g ∈ C:=by
  constructor
  · intro hcomm
    let w₁:HNNExtension.NormalWord.ReducedWord G C C :=
      { head:=g
        toList:=[(1, 1)]
        chain:=List.isChain_singleton _ }
    let w₂:HNNExtension.NormalWord.ReducedWord G C C :=
      { head:=1
        toList:=[(1, g)]
        chain:=List.isChain_singleton _ }
    have hprod:w₁.prod (MulEquiv.refl C) = w₂.prod (MulEquiv.refl C):=by
      simpa [w₁, w₂, HNNExtension.NormalWord.ReducedWord.prod,
        cenO, cenS] using hcomm.eq
    have hcoset :=
      (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq
        (MulEquiv.refl C) hprod).2 (1:ℤˣ) (by simp [w₁])
    have hinv:g⁻¹ ∈ C:=by simpa [w₁, w₂] using hcoset
    simpa using C.inv_mem hinv
  · intro hg
    let c:C:=⟨g, hg⟩
    have h:=HNNExtension.t_mul_of (φ:=MulEquiv.refl C) c
    show cenO C g * cenS C =
      cenS C * cenO C g
    simpa [cenO, cenS, c] using h.symm

def conS (C:Subgroup G) (P:G):CenH G C :=
  cenO C P⁻¹ * cenS C * cenO C P

def genW
    {E:Type*} [Group E] (H:Subgroup E) (u:E):Subgroup E :=
  Subgroup.closure ((H:Set E) ∪ {u})

private def conP (A C:Subgroup G) (P:G):Subgroup A :=
  C.comap ((MulAut.conj P).toMonoidHom.comp A.subtype)

private def conE (A C:Subgroup G) (P:G) :
    CenH A (conP A C P) →* CenH G C :=
  HNNExtension.lift
    ((cenO C).comp A.subtype) (conS C P) (by
      intro a
      let c:C:=⟨P * ((a:conP A C P):A) * P⁻¹, a.property⟩
      have hc:(cenO C (c:G)) * cenS C =
          cenS C * cenO C (c:G):=by
        simpa [cenO, cenS] using
          HNNExtension.of_mul_t (φ:=MulEquiv.refl C) c
      let aG:G:=(((a:conP A C P):A):G)
      change
        (cenO C P⁻¹ * cenS C * cenO C P) *
            cenO C aG =
          cenO C aG *
            (cenO C P⁻¹ * cenS C * cenO C P)
      have hPa:P * aG = (c:G) * P:=by
        dsimp [aG, c]
        simp
      have hPinvc:P⁻¹ * (c:G) = aG * P⁻¹:=by
        dsimp [aG, c]
        simp [mul_assoc]
      calc
        _ = cenO C P⁻¹ * cenS C *
              (cenO C P * cenO C aG):=by simp [mul_assoc]
        _ = cenO C P⁻¹ * cenS C *
              cenO C (P * aG):=by
                rw [map_mul (cenO C) P aG]
        _ = cenO C P⁻¹ * cenS C *
              cenO C ((c:G) * P):=by rw [hPa]
        _ = cenO C P⁻¹ * cenS C *
              (cenO C (c:G) * cenO C P):=by
                rw [map_mul (cenO C) (c:G) P]
        _ = cenO C P⁻¹ *
              (cenS C * cenO C (c:G)) *
                cenO C P:=by simp [mul_assoc]
        _ = cenO C P⁻¹ *
              (cenO C (c:G) * cenS C) *
                cenO C P:=by rw [hc]
        _ = (cenO C P⁻¹ * cenO C (c:G)) *
              cenS C * cenO C P:=by simp [mul_assoc]
        _ = cenO C (P⁻¹ * (c:G)) *
              cenS C * cenO C P:=by
                rw [map_mul (cenO C) P⁻¹ (c:G)]
        _ = cenO C (aG * P⁻¹) *
              cenS C * cenO C P:=by rw [hPinvc]
        _ = (cenO C aG * cenO C P⁻¹) *
              cenS C * cenO C P:=by
                rw [map_mul (cenO C) aG P⁻¹]
        _ = cenO C aG *
              (cenO C P⁻¹ * cenS C *
                cenO C P):=by simp [mul_assoc])

@[simp]
private theorem conEO (A C:Subgroup G) (P:G) (a:A) :
    conE A C P (HNNExtension.of a) = cenO C (a:G):=by
  simp [conE]

@[simp]
private theorem conET (A C:Subgroup G) (P:G) :
    conE A C P HNNExtension.t = conS C P:=by
  simp [conE]

private theorem conER (A C:Subgroup G) (P:G) :
    MonoidHom.range (conE A C P) =
      genW (A.map (cenO C)) (conS C P):=by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    induction y using HNNExtension.induction_on with
    | of a =>
        apply Subgroup.subset_closure
        exact Or.inl ⟨a, a.property, by simp⟩
    | t =>
        apply Subgroup.subset_closure
        exact Or.inr (Set.mem_singleton _)
    | mul x y hx hy=>simpa using Subgroup.mul_mem _ hx hy
    | inv x hx=>simpa using Subgroup.inv_mem _ hx
  · unfold genW
    rw [Subgroup.closure_le]
    rintro x (hx | rfl)
    · rcases hx with ⟨a, ha, rfl⟩
      exact ⟨HNNExtension.of (⟨a, ha⟩:A), by simp⟩
    · exact ⟨HNNExtension.t, by simp⟩

private def conL (P:G):List (ℤˣ × A) → List (ℤˣ × G)
  | []=>[]
  | [x]=>[(x.1, P * (x.2:G))]
  | x :: y :: xs =>
      (x.1, P * (x.2:G) * P⁻¹) :: conL P (y :: xs)

private lemma conSZU (C:Subgroup G) (P:G) (u:ℤˣ) :
    conS C P ^ (u:ℤ) =
      cenO C P⁻¹ * cenS C ^ (u:ℤ) *
        cenO C P:=by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [conS, mul_assoc]

private lemma conLP (A C:Subgroup G) (P:G)
    (l:List (ℤˣ × A)) (hl:l ≠ []) :
    ((conL P l).map
        (fun p=>cenS C ^ (p.1:ℤ) * cenO C p.2)).prod =
      cenO C P * conE A C P
        ((l.map (fun p=>HNNExtension.t ^ (p.1:ℤ) * HNNExtension.of p.2)).prod):=by
  induction l with
  | nil=>simp at hl
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [conL, conE, conSZU,
            map_mul, mul_assoc]
      | cons y ys =>
          have htail:y :: ys ≠ []:=by simp
          simp only [conL, List.map_cons, List.prod_cons]
          rw [ih htail]
          simp [conE, conSZU, map_mul, mul_assoc]

private lemma conTSS {E:Type*} [Group E]
    (K:Subgroup E) (u:ℤˣ) :
    HNNExtension.toSubgroup K K u = K:=by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma conLC (A C:Subgroup G) (P:G)
    (l:List (ℤˣ × A))
    (hchain:l.IsChain (fun a b =>
      a.2 ∈ HNNExtension.toSubgroup (conP A C P)
        (conP A C P) a.1 → a.1 = b.1)) :
    (conL P l).IsChain (fun a b =>
      a.2 ∈ HNNExtension.toSubgroup C C a.1 → a.1 = b.1):=by
  induction l with
  | nil=>exact List.isChain_nil
  | cons x xs ih =>
      cases xs with
      | nil =>
          change [(x.1, P * (x.2:G))].IsChain (fun a b =>
            a.2 ∈ HNNExtension.toSubgroup C C a.1 → a.1 = b.1)
          exact List.isChain_singleton _
      | cons y ys =>
          apply List.IsChain.cons
          · exact ih (List.isChain_cons.1 hchain).2
          · intro z hz hmem
            have hzfst:z.1 = y.1:=by
              cases ys <;> simp [conL] at hz
              · exact (congrArg Prod.fst hz).symm
              · exact (congrArg Prod.fst hz).symm
            have hxmem:x.2 ∈ conP A C P:=by
              change P * (x.2:G) * P⁻¹ ∈ C
              rw [← conTSS C x.1]
              exact hmem
            have hxmem':x.2 ∈ HNNExtension.toSubgroup
                (conP A C P) (conP A C P) x.1:=by
              simpa [conTSS] using hxmem
            have hxy:=(List.isChain_cons.1 hchain).1 y (by simp) hxmem'
            exact hxy.trans hzfst.symm

private def conRW (A C:Subgroup G) (P:G)
    (w:HNNExtension.NormalWord.ReducedWord A
      (conP A C P) (conP A C P)) :
    HNNExtension.NormalWord.ReducedWord G C C where
  head:=((w.head:A):G) * P⁻¹
  toList:=conL P w.toList
  chain:=conLC A C P w.toList w.chain

private lemma conRWP (A C:Subgroup G) (P:G)
    (w:HNNExtension.NormalWord.ReducedWord A
      (conP A C P) (conP A C P))
    (hne:w.toList ≠ []) :
    (conRW A C P w).prod (MulEquiv.refl C) =
      conE A C P (w.prod (MulEquiv.refl (conP A C P))):=by
  change
    cenO C (((w.head:A):G) * P⁻¹) *
        ((conL P w.toList).map
          (fun p=>cenS C ^ (p.1:ℤ) * cenO C p.2)).prod =
      conE A C P
        (HNNExtension.of w.head *
          (w.toList.map
            (fun p=>HNNExtension.t ^ (p.1:ℤ) * HNNExtension.of p.2)).prod)
  rw [conLP A C P w.toList hne]
  simp [conE, cenO, map_mul, mul_assoc]

private theorem conEPB
    (A C:Subgroup G) (P:G)
    (y:CenH A (conP A C P))
    (hy:conE A C P y ∈
      MonoidHom.range (cenO C)) :
    ∃ a:A, y = HNNExtension.of a:=by
  let K:=conP A C P
  let:Nonempty (HNNExtension.NormalWord.TransversalPair A K K) :=
    HNNExtension.NormalWord.TransversalPair.nonempty _ _ _
  let d:HNNExtension.NormalWord.TransversalPair A K K :=
    Classical.choice inferInstance
  let w:HNNExtension.NormalWord d :=
    (HNNExtension.NormalWord.equiv (MulEquiv.refl K) d) y
  have hwy:w.toReducedWord.prod (MulEquiv.refl K) = y :=
    (HNNExtension.NormalWord.equiv (MulEquiv.refl K) d).symm_apply_apply y
  by_cases hnil:w.toList = []
  · refine ⟨w.head, ?_⟩
    rw [← hwy]
    simp [HNNExtension.NormalWord.ReducedWord.prod, hnil]
  · let wm:=conRW A C P w.toReducedWord
    have hwm:wm.prod (MulEquiv.refl C) = conE A C P y:=by
      dsimp [wm]
      rw [conRWP A C P w.toReducedWord hnil, hwy]
    have hwbase:wm.prod (MulEquiv.refl C) ∈
        MonoidHom.range (cenO C):=by
      rwa [hwm]
    have hwempty :=
      HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
        (MulEquiv.refl C) wm hwbase
    have:w.toList = []:=by
      cases hlist:w.toList with
      | nil=>rfl
      | cons q qs =>
          exfalso
          rcases q with ⟨u, a⟩
          dsimp [wm, conRW] at hwempty
          rw [hlist] at hwempty
          cases qs <;> simp [conL] at hwempty
    exact (hnil this).elim

theorem genWCSIB
    (A C:Subgroup G) (P:G) :
    genW (A.map (cenO C)) (conS C P) ⊓
        MonoidHom.range (cenO C) =
      A.map (cenO C):=by
  ext x
  constructor
  · intro hx
    have hxleft:=hx.1
    rw [← conER A C P] at hxleft
    rcases hxleft with ⟨y, hy⟩
    have hybase:conE A C P y ∈
        MonoidHom.range (cenO C):=by
      simpa [hy] using hx.2
    rcases conEPB A C P y hybase with ⟨a, rfl⟩
    rw [conEO] at hy
    exact ⟨a, a.property, hy⟩
  · rintro ⟨a, ha, rfl⟩
    constructor
    · apply Subgroup.subset_closure
      exact Or.inl ⟨a, ha, rfl⟩
    · exact ⟨a, rfl⟩

theorem conSNMB (C:Subgroup G) (q:G) :
    conS C q ∉ MonoidHom.range (cenO C):=by
  intro hbase
  let w:HNNExtension.NormalWord.ReducedWord G C C :=
    { head:=q⁻¹
      toList:=[(1, q)]
      chain:=List.isChain_singleton _ }
  have hwprod:w.prod (MulEquiv.refl C) = conS C q:=by
    simp [w, HNNExtension.NormalWord.ReducedWord.prod, conS,
      cenO, cenS, mul_assoc]
  have hwbase:w.prod (MulEquiv.refl C) ∈
      MonoidHom.range (cenO C):=by
    rwa [hwprod]
  have hnil :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
      (MulEquiv.refl C) w hwbase
  simp [w] at hnil

theorem conSMGWIDC
    (A C:Subgroup G) (P Q:G)
    (hQ:conS C Q ∈
      genW (A.map (cenO C)) (conS C P)) :
    ∃ c:C, ∃ a:A, P = (c:G) * Q * (a:G):=by
  rw [← conER A C P] at hQ
  rcases hQ with ⟨y, hy⟩
  let K:=conP A C P
  let:Nonempty (HNNExtension.NormalWord.TransversalPair A K K) :=
    HNNExtension.NormalWord.TransversalPair.nonempty _ _ _
  let d:HNNExtension.NormalWord.TransversalPair A K K :=
    Classical.choice inferInstance
  let w:HNNExtension.NormalWord d :=
    (HNNExtension.NormalWord.equiv (MulEquiv.refl K) d) y
  have hwy:w.toReducedWord.prod (MulEquiv.refl K) = y :=
    (HNNExtension.NormalWord.equiv (MulEquiv.refl K) d).symm_apply_apply y
  have hne:w.toList ≠ []:=by
    intro hnil
    have hybase:conE A C P y ∈
        MonoidHom.range (cenO C):=by
      refine ⟨(w.head:A), ?_⟩
      rw [← hwy]
      simp only [HNNExtension.NormalWord.ReducedWord.prod, hnil,
        List.map_nil, List.prod_nil, mul_one]
      exact (conEO A C P w.head).symm
    exact conSNMB C Q (hy ▸ hybase)
  let wm:=conRW A C P w.toReducedWord
  let qword:HNNExtension.NormalWord.ReducedWord G C C :=
    { head:=Q⁻¹
      toList:=[(1, Q)]
      chain:=List.isChain_singleton _ }
  have hwm:wm.prod (MulEquiv.refl C) =
      conE A C P y:=by
    dsimp [wm]
    rw [conRWP A C P w.toReducedWord hne, hwy]
  have hqword:qword.prod (MulEquiv.refl C) = conS C Q:=by
    simp [qword, HNNExtension.NormalWord.ReducedWord.prod,
      conS, cenO, cenS, mul_assoc]
  have hprod:wm.prod (MulEquiv.refl C) =
      qword.prod (MulEquiv.refl C):=hwm.trans (hy.trans hqword.symm)
  have hcompare:=HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq
    (MulEquiv.refl C) hprod
  cases hlist:w.toList with
  | nil=>exact (hne hlist).elim
  | cons p xs =>
      rcases p with ⟨u, aTail⟩
      have hu:u ∈ Option.map Prod.fst wm.toList.head?:=by
        dsimp [wm, conRW]
        rw [hlist]
        cases xs <;> simp [conL]
      have hdelta':=hcompare.2 u hu
      have hdelta:(((w.head:A):G) * P⁻¹)⁻¹ * Q⁻¹ ∈ C:=by
        simpa [qword, wm, conRW, conTSS]
          using hdelta'
      let c:C:=⟨(((w.head:A):G) * P⁻¹)⁻¹ * Q⁻¹, hdelta⟩
      refine ⟨c, w.head, ?_⟩
      dsimp [c]
      simp [mul_assoc]

end HH
end UU
end

-- GroupUndecidability.Thue
section
end

-- GroupUndecidability.Borisov.Model.CStage
section
open Function

namespace UU
namespace BC

noncomputable section

open BH
open HH

abbrev RulB:=Fin 2 ⊕ Fin 3

def sta7 (beta:Fin 2):Gam1 :=
  if beta = 0 then s1_3 else s2_3

def pos1 (w:List (Fin 2)):Gam1 :=
  Thue.evaP s1_3 s2_3 w

def a3 (datum:Thue.StandingDatum) (i:Fin 3):Gam1 :=
  d3 ^ (i.val + 1) * pos1 (datum.F i) * e3 ^ (i.val + 1)

def b3 (datum:Thue.StandingDatum) (i:Fin 3):Gam1 :=
  d3 ^ (i.val + 1) * pos1 (datum.E i) * e3 ^ (i.val + 1)

def uB (datum:Thue.StandingDatum):RulB → Gam1
  | .inl beta=>sta7 beta
  | .inr i=>a3 datum i

def vB (datum:Thue.StandingDatum):RulB → Gam1
  | .inl beta=>sta7 beta
  | .inr i=>b3 datum i

def uLift (datum:Thue.StandingDatum):FreeGroup RulB →* Gam1 :=
  FreeGroup.lift (uB datum)

def vLift (datum:Thue.StandingDatum):FreeGroup RulB →* Gam1 :=
  FreeGroup.lift (vB datum)

structure RanFF (datum:Thue.StandingDatum):Prop where
  u_injective:Function.Injective (uLift datum)
  v_injective:Function.Injective (vLift datum)

abbrev U (datum:Thue.StandingDatum):Subgroup Gam1 :=
  MonoidHom.range (uLift datum)

abbrev V (datum:Thue.StandingDatum):Subgroup Gam1 :=
  MonoidHom.range (vLift datum)

def cE (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    U datum ≃* V datum :=
  ranE (uLift datum) (vLift datum)
    hfree.u_injective hfree.v_injective

@[simp]
theorem cEOB (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (q:RulB) :
    ((cE datum hfree
        ⟨uB datum q, ⟨FreeGroup.of q, by simp [uLift]⟩⟩:V datum):Gam1) =
      vB datum q:=by
  let source:U datum :=
    ⟨uB datum q, ⟨FreeGroup.of q, by simp [uLift]⟩⟩
  let canonical:U datum :=
    ⟨uLift datum (FreeGroup.of q), ⟨FreeGroup.of q, rfl⟩⟩
  have hsource:source = canonical:=by
    apply Subtype.ext
    simp [source, canonical, uLift]
  change ((cE datum hfree source:V datum):Gam1) = _
  rw [hsource]
  change vLift datum
      ((equROI (uLift datum) hfree.u_injective).symm canonical) =
    vB datum q
  have hy :
      (equROI (uLift datum) hfree.u_injective).symm canonical =
        FreeGroup.of q:=by
    apply hfree.u_injective
    exact congrArg Subtype.val
      ((equROI (uLift datum) hfree.u_injective).apply_symm_apply
        canonical)
  rw [hy]
  simp [vLift]

abbrev Gam (datum:Thue.StandingDatum) (hfree:RanFF datum) :=
  HNNExtension Gam1 (U datum) (V datum) (cE datum hfree)

def of3 (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    Gam1 →* Gam datum hfree :=
  HNNExtension.of

def c (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    Gam datum hfree :=
  (HNNExtension.t:Gam datum hfree)⁻¹

theorem of3I (datum:Thue.StandingDatum)
    (hfree:RanFF datum) :
    Function.Injective (of3 datum hfree) :=
  HNNExtension.of_injective (cE datum hfree)

theorem cCB (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (q:RulB) :
    (c datum hfree)⁻¹ * of3 datum hfree (uB datum q) * c datum hfree =
      of3 datum hfree (vB datum q):=by
  let uq:U datum :=
    ⟨uB datum q, ⟨FreeGroup.of q, by simp [uLift]⟩⟩
  have ht:=HNNExtension.t_mul_of (φ:=cE datum hfree) uq
  change HNNExtension.t * HNNExtension.of (uB datum q) * HNNExtension.t⁻¹ =
    HNNExtension.of (vB datum q)
  rw [ht]
  simp [uq, cEOB]

theorem cCS (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (beta:Fin 2) :
    Commute (of3 datum hfree (sta7 beta)) (c datum hfree):=by
  rw [commute_iff_eq]
  have h:=cCB datum hfree (Sum.inl beta)
  change (c datum hfree)⁻¹ * of3 datum hfree (sta7 beta) * c datum hfree =
    of3 datum hfree (sta7 beta) at h
  have hc:=congrArg (fun x=>c datum hfree * x) h
  simpa [mul_assoc] using hc

theorem cS (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (i:Fin 3) :
    (c datum hfree)⁻¹ * of3 datum hfree (a3 datum i) * c datum hfree =
      of3 datum hfree (b3 datum i):=by
  simpa [uB, vB] using
    cCB datum hfree (Sum.inr i)

def staP2:Sta →* FreeGroup (Fin 2) :=
  HNNExtension.lift (1:Base →* FreeGroup (Fin 2)) (FreeGroup.of 0) (by
    intro a
    simp)

@[simp]
theorem staPO1 (x:Base) :
    staP2 (of0 x) = 1:=by
  simp [staP2, of0]

@[simp]
theorem staPS2 :
    staP2 s1 = FreeGroup.of (0:Fin 2):=by
  simp [staP2, s1]

def staP:Gam1 →* FreeGroup (Fin 2) :=
  HNNExtension.lift staP2 (FreeGroup.of 1) (by
    intro a
    let a0:A0:=inA1.symm a
    have ha:a = inA1 a0:=(inA1.apply_symm_apply a).symm
    rw [ha, phi1_inA1]
    simp [staP2, of0, coe_inA1, coe_inB1])

@[simp]
theorem staPD:staP d3 = 1:=by
  simp [staP, d3, of1]

@[simp]
theorem staPE:staP e3 = 1:=by
  simp [staP, e3, of1]

@[simp]
theorem staPS :
    staP s1_3 = FreeGroup.of (0:Fin 2):=by
  simp [staP, s1_3, of1]

@[simp]
theorem staPS1 :
    staP s2_3 = FreeGroup.of (1:Fin 2):=by
  simp [staP, s2_3]

def posF (w:List (Fin 2)):FreeGroup (Fin 2) :=
  FreeGroup.mk (w.map fun i=>(i, true))

theorem posFEE (w:List (Fin 2)) :
    posF w =
      Thue.evaP (FreeGroup.of 0) (FreeGroup.of 1) w:=by
  induction w with
  | nil=>rfl
  | cons i w ih =>
      calc
        posF (i :: w) = FreeGroup.of i * posF w:=by
          simp only [posF, List.map_cons]
          change FreeGroup.mk ((i, true) :: w.map fun k=>(k, true)) =
            FreeGroup.mk [(i, true)] * FreeGroup.mk (w.map fun k=>(k, true))
          rw [FreeGroup.mul_mk]
          rfl
        _ = FreeGroup.of i *
              Thue.evaP (FreeGroup.of 0) (FreeGroup.of 1) w:=by
          rw [ih]
        _ = Thue.evaP (FreeGroup.of 0) (FreeGroup.of 1) (i :: w):=by
          fin_cases i <;> simp [Thue.evaP]

theorem staPP (w:List (Fin 2)) :
    staP (pos1 w) = posF w:=by
  induction w with
  | nil=>exact FreeGroup.one_eq_mk
  | cons i w ih =>
      have hcons:pos1 (i :: w) =
          (if i = 0 then s1_3 else s2_3) * pos1 w:=by
        simp [pos1, Thue.evaP]
      rw [hcons, map_mul, ih]
      rw [posFEE, posFEE]
      fin_cases i <;> simp [Thue.evaP]

private theorem posLR (w:List (Fin 2)) :
    FreeGroup.IsReduced (w.map fun i=>(i, true)):=by
  induction w with
  | nil=>simp [FreeGroup.IsReduced]
  | cons i w ih =>
      cases w with
      | nil=>simp [FreeGroup.IsReduced]
      | cons j w =>
          change List.IsChain (fun a b:Fin 2 × Bool =>
            a.1 = b.1 → a.2 = b.2)
              ((i, true) :: (j, true) :: w.map fun k=>(k, true))
          rw [List.isChain_cons]
          exact ⟨by simp, ih⟩

theorem posFI:Function.Injective posF:=by
  intro u v huv
  have hreduce:=FreeGroup.reduce.sound huv
  have hu:=(posLR u).reduce_eq
  have hv:=(posLR v).reduce_eq
  rw [hu, hv] at hreduce
  have hinj:Function.Injective (fun i:Fin 2=>(i, true)):=by
    intro i j h
    exact congrArg Prod.fst h
  exact hinj.list_map hreduce

def DE3:Subgroup Gam1 :=
  Subgroup.closure ({d3, e3}:Set Gam1)

theorem DE3LPK :
    DE3 ≤ MonoidHom.ker staP:=by
  rw [DE3, Subgroup.closure_le]
  intro x hx
  rcases hx with (rfl | hx)
  · simp
  · simpa only [Set.mem_singleton_iff] using hx ▸ staPE

theorem lemZC
    (P Q:List (Fin 2)) (L R:Gam1)
    (hL:L ∈ DE3) (hR:R ∈ DE3)
    (heq:(pos1 P)⁻¹ * L * pos1 Q * R = 1) :
    P = Q:=by
  have hmap:=congrArg staP heq
  have hL1:staP L = 1:=DE3LPK hL
  have hR1:staP R = 1:=DE3LPK hR
  simp only [map_mul, map_inv, map_one, staPP,
    hL1, hR1, mul_one] at hmap
  have hpq:posF P = posF Q :=
    inv_mul_eq_one.mp hmap
  exact posFI hpq

def dC:Subgroup Gam1 :=
  Subgroup.closure ({d3}:Set Gam1)

def eC:Subgroup Gam1 :=
  Subgroup.closure ({e3}:Set Gam1)

theorem dCLD:dC ≤ DE3:=by
  rw [dC, Subgroup.closure_le, Set.singleton_subset_iff]
  exact Subgroup.subset_closure (by simp)

theorem eCLD:eC ≤ DE3:=by
  rw [eC, Subgroup.closure_le, Set.singleton_subset_iff]
  exact Subgroup.subset_closure (by simp)

abbrev CReW (datum:Thue.StandingDatum)
    (_hfree:RanFF datum) :=
  HNNExtension.NormalWord.ReducedWord Gam1 (U datum) (V datum)

structure LefC (datum:Thue.StandingDatum)
    (hfree:RanFF datum) where
  word:CReW datum hfree
  head_mem:word.head ∈ dC
  coeff_mem:∀ p ∈ word.toList, p.2 ∈ dC

structure RigC (datum:Thue.StandingDatum)
    (hfree:RanFF datum) where
  word:CReW datum hfree
  head_mem:word.head ∈ eC
  coeff_mem:∀ p ∈ word.toList, p.2 ∈ eC

def lefV (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (L:LefC datum hfree):Gam datum hfree :=
  L.word.prod (cE datum hfree)

def rigV (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (R:RigC datum hfree):Gam datum hfree :=
  R.word.prod (cE datum hfree)

def pos2 (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (w:List (Fin 2)):Gam datum hfree :=
  of3 datum hfree (pos1 w)

def Lem (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (P Q:List (Fin 2))
    (L:LefC datum hfree) (R:RigC datum hfree):Prop :=
  (pos2 datum hfree P)⁻¹ * lefV datum hfree L *
      pos2 datum hfree Q * rigV datum hfree R = 1

def BorL (datum:Thue.StandingDatum)
    (hfree:RanFF datum):Prop :=
  ∀ (P Q:List (Fin 2))
    (L:LefC datum hfree) (R:RigC datum hfree),
    Lem datum hfree P Q L R →
      ThuE (Thue.sysO datum.F datum.E) Q P

theorem lemOCLN
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (P Q:List (Fin 2))
    (L:LefC datum hfree) (R:RigC datum hfree)
    (hLnil:L.word.toList = []) (hRnil:R.word.toList = [])
    (heq:Lem datum hfree P Q L R) :
    ThuE (Thue.sysO datum.F datum.E) Q P:=by
  have hbase :
      (pos1 P)⁻¹ * L.word.head * pos1 Q * R.word.head = 1:=by
    apply of3I datum hfree
    simpa [Lem, pos2, lefV, rigV,
      HNNExtension.NormalWord.ReducedWord.prod, hLnil, hRnil,
      map_mul, map_inv, of3] using heq
  have hPQ:P = Q :=
    lemZC P Q L.word.head R.word.head
      (dCLD L.head_mem) (eCLD R.head_mem) hbase
  subst P
  exact Relation.ReflTransGen.refl

def CD (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    Subgroup (Gam datum hfree) :=
  Subgroup.closure
    ({c datum hfree, of3 datum hfree d3}:Set (Gam datum hfree))

def CE (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    Subgroup (Gam datum hfree) :=
  Subgroup.closure
    ({c datum hfree, of3 datum hfree e3}:Set (Gam datum hfree))

theorem equIF
    {G:Type*} [Group G] (P L Q R:G) :
    P⁻¹ * L * Q * R = 1 ↔ P = L * Q * R:=by
  constructor
  · intro h
    apply inv_mul_eq_one.mp
    simpa only [mul_assoc] using h
  · intro h
    rw [h]
    group

theorem thuSRF
    (datum:Thue.StandingDatum) (l r:List (Fin 2)) (i:Fin 3) :
    ThuS1 (Thue.sysO datum.F datum.E)
      (l ++ datum.F i ++ r) (l ++ datum.E i ++ r):=by
  refine ⟨l, r, datum.F i, datum.E i, ⟨i, rfl⟩, ?_⟩
  exact Or.inl ⟨rfl, rfl⟩

theorem thuSRB
    (datum:Thue.StandingDatum) (l r:List (Fin 2)) (i:Fin 3) :
    ThuS1 (Thue.sysO datum.F datum.E)
      (l ++ datum.E i ++ r) (l ++ datum.F i ++ r):=by
  refine ⟨l, r, datum.F i, datum.E i, ⟨i, rfl⟩, ?_⟩
  exact Or.inr ⟨rfl, rfl⟩

def conC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (L:LefC datum hfree) (R:RigC datum hfree):ℕ :=
  L.word.toList.length + R.word.toList.length

def PinR (datum:Thue.StandingDatum)
    (hfree:RanFF datum):Prop :=
  ∀ (P Q:List (Fin 2))
    (L:LefC datum hfree) (R:RigC datum hfree),
    Lem datum hfree P Q L R →
      conC datum hfree L R = 0 ∨
        ∃ (Q':List (Fin 2))
          (L':LefC datum hfree) (R':RigC datum hfree),
          ThuE (Thue.sysO datum.F datum.E) Q Q' ∧
          Lem datum hfree P Q' L' R' ∧
          conC datum hfree L' R' <
            conC datum hfree L R

theorem borLOPR
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hpinch:PinR datum hfree) :
    BorL datum hfree:=by
  intro P Q L R heq
  generalize hn:conC datum hfree L R = n
  induction n using Nat.strong_induction_on generalizing Q L R with
  | h n ih =>
      rcases hpinch P Q L R heq with hzero | hstep
      · have hsum:L.word.toList.length + R.word.toList.length = 0:=by
          simpa [conC] using hzero
        have hlens:=Nat.add_eq_zero_iff.mp hsum
        have hLnil:L.word.toList = [] :=
          List.eq_nil_of_length_eq_zero hlens.1
        have hRnil:R.word.toList = [] :=
          List.eq_nil_of_length_eq_zero hlens.2
        exact lemOCLN datum hfree P Q L R hLnil hRnil heq
      · rcases hstep with ⟨Q', L', R', hQQ', heq', hlt⟩
        apply hQQ'.trans
        have hlt':conC datum hfree L' R' < n:=by
          simpa [hn] using hlt
        exact ih (conC datum hfree L' R') hlt'
          Q' L' R' heq' rfl

end

end BC
end UU
end

-- GroupUndecidability.Borisov.Assertions.Lemma4Pinch
section
namespace UU
namespace BL

open BC

noncomputable section

private abbrev ChaR (datum:Thue.StandingDatum)
    (_hfree:RanFF datum) :=
  fun a b:ℤˣ × BH.Gam1 =>
    a.2 ∈ HNNExtension.toSubgroup (U datum) (V datum) a.1 → a.1 = b.1

private theorem chaRLC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (pre:List (ℤˣ × BH.Gam1))
    (u:ℤˣ) (a x:BH.Gam1)
    (hchain:(pre ++ [(u, a)]).IsChain (ChaR datum hfree)) :
    (pre ++ [(u, x)]).IsChain (ChaR datum hfree):=by
  rw [List.isChain_append] at hchain ⊢
  refine ⟨hchain.1, by simp, ?_⟩
  intro p hp q hq
  have hq':q = (u, x):=by simpa using hq.symm
  subst q
  have hold:=hchain.2.2 p hp (u, a) (by simp)
  exact hold

private theorem comC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (pre:List (ℤˣ × BH.Gam1))
    (u:ℤˣ) (a x:BH.Gam1)
    (v:ℤˣ) (b:BH.Gam1)
    (tail:List (ℤˣ × BH.Gam1))
    (hleft:(pre ++ [(u, a)]).IsChain (ChaR datum hfree))
    (hright:((v, b) :: tail).IsChain (ChaR datum hfree))
    (hboundary:x ∈ HNNExtension.toSubgroup (U datum) (V datum) u → u = v) :
    (pre ++ (u, x) :: (v, b) :: tail).IsChain (ChaR datum hfree):=by
  rw [show pre ++ (u, x) :: (v, b) :: tail =
      (pre ++ [(u, x)]) ++ ((v, b) :: tail) by simp]
  apply List.IsChain.append
  · exact chaRLC datum hfree pre u a x hleft
  · exact hright
  · intro p hp q hq
    have hp':p = (u, x):=by simpa using hp.symm
    have hq':q = (v, b):=by simpa using hq.symm
    subst p
    subst q
    exact hboundary

theorem lemBP
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (P Q:List (Fin 2))
    (L:LefC datum hfree) (R:RigC datum hfree)
    (heq:Lem datum hfree P Q L R)
    (hpositive:conC datum hfree L R ≠ 0) :
    ∃ (pre:List (ℤˣ × BH.Gam1))
      (u:ℤˣ) (a:BH.Gam1)
      (v:ℤˣ) (b:BH.Gam1)
      (tail:List (ℤˣ × BH.Gam1)),
      L.word.toList = pre ++ [(u, a)] ∧
      R.word.toList = (v, b) :: tail ∧
      a * pos1 Q * R.word.head ∈
        HNNExtension.toSubgroup (U datum) (V datum) u ∧
      v = -u:=by
  have hLne:L.word.toList ≠ []:=by
    intro hLnil
    by_cases hRnil:R.word.toList = []
    · apply hpositive
      simp [conC, hLnil, hRnil]
    · let combined:CReW datum hfree :=
        { head:=(pos1 P)⁻¹ * L.word.head * pos1 Q * R.word.head
          toList:=R.word.toList
          chain:=R.word.chain }
      have hprod:combined.prod (cE datum hfree) = 1:=by
        simpa [combined, Lem, pos2, lefV, rigV,
          HNNExtension.NormalWord.ReducedWord.prod, hLnil, of3, map_mul,
          map_inv, mul_assoc] using heq
      have hbase:combined.prod (cE datum hfree) ∈
          MonoidHom.range (of3 datum hfree):=⟨1, by simp [hprod, of3]⟩
      have hnil:=HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
        (cE datum hfree) combined hbase
      exact hRnil (by simpa [combined] using hnil)
  have hRne:R.word.toList ≠ []:=by
    intro hRnil
    cases hrev:L.word.toList.reverse with
    | nil =>
      apply hLne
      exact List.reverse_eq_nil_iff.mp hrev
    | cons last revPre =>
      let pre:=revPre.reverse
      have hLlist:L.word.toList = pre ++ [last]:=by
        dsimp [pre]
        rw [← List.reverse_inj]
        simp [hrev]
      let combined:CReW datum hfree :=
        { head:=(pos1 P)⁻¹ * L.word.head
          toList:=pre ++
            [(last.1, last.2 * pos1 Q * R.word.head)]
          chain:=chaRLC datum hfree pre last.1
            last.2 (last.2 * pos1 Q * R.word.head) (by
              simpa [hLlist] using L.word.chain) }
      have hprod:combined.prod (cE datum hfree) = 1:=by
        simpa [combined, pre, Lem, pos2, lefV, rigV,
          HNNExtension.NormalWord.ReducedWord.prod, hLlist, hRnil, of3,
          List.map_append, map_mul, map_inv, mul_assoc] using heq
      have hbase:combined.prod (cE datum hfree) ∈
          MonoidHom.range (of3 datum hfree):=⟨1, by simp [hprod, of3]⟩
      have hnil:=HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
        (cE datum hfree) combined hbase
      have:combined.toList ≠ []:=by simp [combined]
      exact this hnil
  cases hLrev:L.word.toList.reverse with
  | nil =>
    apply (hLne ?_).elim
    exact List.reverse_eq_nil_iff.mp hLrev
  | cons last revPre =>
    rcases last with ⟨u, a⟩
    let pre:=revPre.reverse
    have hLlist:L.word.toList = pre ++ [(u, a)]:=by
      dsimp [pre]
      rw [← List.reverse_inj]
      simp [hLrev]
    cases hRlist:R.word.toList with
    | nil=>exact (hRne hRlist).elim
    | cons first tail =>
      rcases first with ⟨v, b⟩
      let middle:=a * pos1 Q * R.word.head
      have hcontra
          (hboundary:middle ∈ HNNExtension.toSubgroup
            (U datum) (V datum) u → u = v):False:=by
        let combined:CReW datum hfree :=
          { head:=(pos1 P)⁻¹ * L.word.head
            toList:=pre ++ (u, middle) :: (v, b) :: tail
            chain:=comC datum hfree pre u a middle v b tail
              (by simpa [hLlist] using L.word.chain)
              (by simpa [hRlist] using R.word.chain) hboundary }
        have hprod:combined.prod (cE datum hfree) = 1:=by
          simpa [combined, middle, Lem, pos2, lefV,
            rigV, HNNExtension.NormalWord.ReducedWord.prod, hLlist,
            hRlist, of3, List.map_append, map_mul, map_inv, mul_assoc] using heq
        have hbase:combined.prod (cE datum hfree) ∈
            MonoidHom.range (of3 datum hfree):=⟨1, by simp [hprod, of3]⟩
        have hnil:=HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
          (cE datum hfree) combined hbase
        have:combined.toList ≠ []:=by simp [combined]
        exact this hnil
      have hmem:middle ∈
          HNNExtension.toSubgroup (U datum) (V datum) u:=by
        by_contra hm
        exact hcontra (fun hx=>(hm hx).elim)
      have hne:u ≠ v:=by
        intro huv
        exact hcontra (fun _=>huv)
      refine ⟨pre, u, a, v, b, tail, hLlist, by simp, hmem, ?_⟩
      exact Int.units_ne_iff_eq_neg.mp hne.symm

theorem lemBPPF
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (P Q:List (Fin 2))
    (L:LefC datum hfree) (R:RigC datum hfree)
    (heq:Lem datum hfree P Q L R)
    (hpositive:conC datum hfree L R ≠ 0) :
    ∃ (f r:ℤ)
      (pre:List (ℤˣ × BH.Gam1))
      (b:BH.Gam1)
      (tail:List (ℤˣ × BH.Gam1)),
      (L.word.toList = pre ++ [(1, BH.d3 ^ f)] ∧
        R.word.toList = (-1, b) :: tail ∧
        R.word.head = BH.e3 ^ r ∧
        BH.d3 ^ f * pos1 Q *
            BH.e3 ^ r ∈ U datum) ∨
      (L.word.toList = pre ++ [(-1, BH.d3 ^ f)] ∧
        R.word.toList = (1, b) :: tail ∧
        R.word.head = BH.e3 ^ r ∧
        BH.d3 ^ f * pos1 Q *
            BH.e3 ^ r ∈ V datum):=by
  rcases lemBP datum hfree P Q L R heq hpositive with
    ⟨pre, u, a, v, b, tail, hL, hR, hmem, hv⟩
  have ha:a ∈ dC:=L.coeff_mem (u, a) (by simp [hL])
  have hr:R.word.head ∈ eC:=R.head_mem
  rcases Subgroup.mem_closure_singleton.mp ha with ⟨f, hf⟩
  rcases Subgroup.mem_closure_singleton.mp hr with ⟨r, hr⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine ⟨f, r, pre, b, tail, Or.inl ⟨?_, ?_, hr.symm, ?_⟩⟩
    · simpa [hf] using hL
    · simpa [hv] using hR
    · simpa [hf, hr, HNNExtension.toSubgroup_one] using hmem
  · refine ⟨f, r, pre, b, tail, Or.inr ⟨?_, ?_, hr.symm, ?_⟩⟩
    · simpa [hf] using hL
    · simpa [hv] using hR
    · simpa [hf, hr, HNNExtension.toSubgroup_neg_one] using hmem

private def lisV
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (l:List (ℤˣ × BH.Gam1)) :
    Gam datum hfree :=
  (l.map fun p =>
    (HNNExtension.t:Gam datum hfree) ^ (p.1:ℤ) *
      of3 datum hfree p.2).prod

private def preV
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (head:BH.Gam1)
    (l:List (ℤˣ × BH.Gam1)) :
    Gam datum hfree :=
  of3 datum hfree head * lisV datum hfree l

private theorem preC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (L:LefC datum hfree)
    (pre:List (ℤˣ × BH.Gam1))
    (u:ℤˣ) (a:BH.Gam1)
    (hlist:L.word.toList = pre ++ [(u, a)]) :
    pre.IsChain (ChaR datum hfree):=by
  have hchain:(pre ++ [(u, a)]).IsChain (ChaR datum hfree):=by
    simpa [hlist] using L.word.chain
  exact (List.isChain_append.mp hchain).1

private theorem preCM
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (L:LefC datum hfree)
    (pre:List (ℤˣ × BH.Gam1))
    (u:ℤˣ) (a:BH.Gam1)
    (hlist:L.word.toList = pre ++ [(u, a)]) :
    ∀ p ∈ pre, p.2 ∈ dC:=by
  intro p hp
  exact L.coeff_mem p (by rw [hlist]; exact List.mem_append_left _ hp)

private theorem exiLA
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (L:LefC datum hfree)
    (pre:List (ℤˣ × BH.Gam1))
    (u:ℤˣ) (a x:BH.Gam1)
    (hlist:L.word.toList = pre ++ [(u, a)]) (hx:x ∈ dC) :
    ∃ L':LefC datum hfree,
      L'.word.toList.length = pre.length ∧
      lefV datum hfree L' =
        preV datum hfree L.word.head pre * of3 datum hfree x:=by
  have hprechain:=preC datum hfree L pre u a hlist
  have hpremem:=preCM datum hfree L pre u a hlist
  cases hrev:pre.reverse with
  | nil =>
      have hpre:pre = []:=List.reverse_eq_nil_iff.mp hrev
      subst pre
      let L':LefC datum hfree :=
        { word :=
            { head:=L.word.head * x
              toList:=[]
              chain:=List.isChain_nil }
          head_mem:=dC.mul_mem L.head_mem hx
          coeff_mem:=by simp }
      refine ⟨L', by simp [L'], ?_⟩
      simp [L', lefV, preV, lisV,
        HNNExtension.NormalWord.ReducedWord.prod, of3, map_mul]
  | cons last revRest =>
      rcases last with ⟨w, z⟩
      let rest:=revRest.reverse
      have hpre:pre = rest ++ [(w, z)]:=by
        dsimp [rest]
        rw [← List.reverse_inj]
        simp [hrev]
      have hrestchain:(rest ++ [(w, z)]).IsChain
          (ChaR datum hfree):=by simpa [hpre] using hprechain
      let L':LefC datum hfree :=
        { word :=
            { head:=L.word.head
              toList:=rest ++ [(w, z * x)]
              chain:=chaRLC datum hfree rest w z
                (z * x) hrestchain }
          head_mem:=L.head_mem
          coeff_mem:=by
            intro p hp
            rw [List.mem_append] at hp
            rcases hp with hp | hp
            · exact hpremem p (by rw [hpre]; exact List.mem_append_left _ hp)
            · have hp':p = (w, z * x):=by simpa using hp
              subst p
              apply dC.mul_mem
              · exact hpremem (w, z) (by simp [hpre])
              · exact hx }
      refine ⟨L', by simp [L', hpre], ?_⟩
      simp [L', lefV, preV, lisV,
        HNNExtension.NormalWord.ReducedWord.prod, hpre, List.map_append,
        of3, map_mul, mul_assoc]

private theorem exiRA
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (R:RigC datum hfree)
    (v:ℤˣ) (b y:BH.Gam1)
    (tail:List (ℤˣ × BH.Gam1))
    (hlist:R.word.toList = (v, b) :: tail) (hy:y ∈ eC) :
    ∃ R':RigC datum hfree,
      R'.word.toList.length = tail.length ∧
      rigV datum hfree R' =
        of3 datum hfree y * of3 datum hfree b *
          lisV datum hfree tail:=by
  have htailchain:tail.IsChain (ChaR datum hfree):=by
    have:=R.word.chain
    rw [hlist, List.isChain_cons] at this
    exact this.2
  let R':RigC datum hfree :=
    { word :=
        { head:=y * b
          toList:=tail
          chain:=htailchain }
      head_mem:=eC.mul_mem hy
        (R.coeff_mem (v, b) (by simp [hlist]))
      coeff_mem:=by
        intro p hp
        exact R.coeff_mem p (by rw [hlist]; exact List.mem_cons_of_mem _ hp) }
  refine ⟨R', rfl, ?_⟩
  simp [R', rigV, lisV,
    HNNExtension.NormalWord.ReducedWord.prod, of3, map_mul, mul_assoc]

structure PinC (datum:Thue.StandingDatum)
    (hfree:RanFF datum):Prop where
  source:∀ (Q:List (Fin 2)) (f r:ℤ)
      (hmem:BH.d3 ^ f * pos1 Q *
        BH.e3 ^ r ∈ U datum),
    ∃ (Q':List (Fin 2)) (f' r':ℤ),
      ThuE (Thue.sysO datum.F datum.E) Q Q' ∧
      ((cE datum hfree
        ⟨BH.d3 ^ f * pos1 Q *
          BH.e3 ^ r, hmem⟩:V datum) :
            BH.Gam1) =
        BH.d3 ^ f' * pos1 Q' *
          BH.e3 ^ r'
  tar:∀ (Q:List (Fin 2)) (f r:ℤ)
      (hmem:BH.d3 ^ f * pos1 Q *
        BH.e3 ^ r ∈ V datum),
    ∃ (Q':List (Fin 2)) (f' r':ℤ),
      ThuE (Thue.sysO datum.F datum.E) Q Q' ∧
      (((cE datum hfree).symm
        ⟨BH.d3 ^ f * pos1 Q *
          BH.e3 ^ r, hmem⟩:U datum) :
            BH.Gam1) =
        BH.d3 ^ f' * pos1 Q' *
          BH.e3 ^ r'

private theorem souPR
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (P Q Q':List (Fin 2)) (f r f' r':ℤ)
    (L:LefC datum hfree) (R:RigC datum hfree)
    (pre:List (ℤˣ × BH.Gam1))
    (b:BH.Gam1)
    (tail:List (ℤˣ × BH.Gam1))
    (hL:L.word.toList =
      pre ++ [(1, BH.d3 ^ f)])
    (hR:R.word.toList = (-1, b) :: tail)
    (hRhead:R.word.head = BH.e3 ^ r)
    (hmem:BH.d3 ^ f * pos1 Q *
      BH.e3 ^ r ∈ U datum)
    (htransport :
      ((cE datum hfree
        ⟨BH.d3 ^ f * pos1 Q *
          BH.e3 ^ r, hmem⟩:V datum) :
            BH.Gam1) =
        BH.d3 ^ f' * pos1 Q' *
          BH.e3 ^ r')
    (heq:Lem datum hfree P Q L R) :
    ∃ (L':LefC datum hfree) (R':RigC datum hfree),
      Lem datum hfree P Q' L' R' ∧
      conC datum hfree L' R' <
        conC datum hfree L R:=by
  have hdf:BH.d3 ^ f' ∈ dC:=by
    rw [dC, Subgroup.mem_closure_singleton]
    exact ⟨f', rfl⟩
  have her:BH.e3 ^ r' ∈ eC:=by
    rw [eC, Subgroup.mem_closure_singleton]
    exact ⟨r', rfl⟩
  rcases exiLA datum hfree L pre 1
      (BH.d3 ^ f)
      (BH.d3 ^ f') hL hdf with
    ⟨L', hLlen, hLval⟩
  rcases exiRA datum hfree R (-1) b
      (BH.e3 ^ r') tail hR her with
    ⟨R', hRlen, hRval⟩
  refine ⟨L', R', ?_, ?_⟩
  · let middle:=BH.d3 ^ f * pos1 Q *
        BH.e3 ^ r
    have hconj :
        (HNNExtension.t:Gam datum hfree) *
            of3 datum hfree middle * HNNExtension.t⁻¹ =
          of3 datum hfree
            (BH.d3 ^ f' * pos1 Q' *
              BH.e3 ^ r'):=by
      have h:=(HNNExtension.equiv_eq_conj
        (φ:=cE datum hfree) ⟨middle, hmem⟩).symm
      simpa [middle, htransport, of3] using h
    have hnorm :
        (pos2 datum hfree P)⁻¹ *
            preV datum hfree L.word.head pre *
            ((HNNExtension.t:Gam datum hfree) *
              of3 datum hfree middle * HNNExtension.t⁻¹) *
            of3 datum hfree b * lisV datum hfree tail = 1:=by
      simpa [middle, Lem, pos2, lefV, rigV, preV,
        lisV, HNNExtension.NormalWord.ReducedWord.prod, hL, hR,
        List.map_append, hRhead, of3, map_mul, map_inv, mul_assoc] using heq
    rw [hconj] at hnorm
    change (pos2 datum hfree P)⁻¹ * lefV datum hfree L' *
      pos2 datum hfree Q' * rigV datum hfree R' = 1
    rw [hLval, hRval]
    simpa [Lem, pos2, of3, map_mul, mul_assoc] using hnorm
  · simp only [conC, hLlen, hRlen]
    have hLlength:L.word.toList.length = pre.length + 1:=by simp [hL]
    have hRlength:R.word.toList.length = tail.length + 1:=by simp [hR]
    omega

private theorem tarPR
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (P Q Q':List (Fin 2)) (f r f' r':ℤ)
    (L:LefC datum hfree) (R:RigC datum hfree)
    (pre:List (ℤˣ × BH.Gam1))
    (b:BH.Gam1)
    (tail:List (ℤˣ × BH.Gam1))
    (hL:L.word.toList =
      pre ++ [(-1, BH.d3 ^ f)])
    (hR:R.word.toList = (1, b) :: tail)
    (hRhead:R.word.head = BH.e3 ^ r)
    (hmem:BH.d3 ^ f * pos1 Q *
      BH.e3 ^ r ∈ V datum)
    (htransport :
      (((cE datum hfree).symm
        ⟨BH.d3 ^ f * pos1 Q *
          BH.e3 ^ r, hmem⟩:U datum) :
            BH.Gam1) =
        BH.d3 ^ f' * pos1 Q' *
          BH.e3 ^ r')
    (heq:Lem datum hfree P Q L R) :
    ∃ (L':LefC datum hfree) (R':RigC datum hfree),
      Lem datum hfree P Q' L' R' ∧
      conC datum hfree L' R' <
        conC datum hfree L R:=by
  have hdf:BH.d3 ^ f' ∈ dC:=by
    rw [dC, Subgroup.mem_closure_singleton]
    exact ⟨f', rfl⟩
  have her:BH.e3 ^ r' ∈ eC:=by
    rw [eC, Subgroup.mem_closure_singleton]
    exact ⟨r', rfl⟩
  rcases exiLA datum hfree L pre (-1)
      (BH.d3 ^ f)
      (BH.d3 ^ f') hL hdf with
    ⟨L', hLlen, hLval⟩
  rcases exiRA datum hfree R 1 b
      (BH.e3 ^ r') tail hR her with
    ⟨R', hRlen, hRval⟩
  refine ⟨L', R', ?_, ?_⟩
  · let middle:=BH.d3 ^ f * pos1 Q *
        BH.e3 ^ r
    have hconj :
        (HNNExtension.t:Gam datum hfree)⁻¹ *
            of3 datum hfree middle * HNNExtension.t =
          of3 datum hfree
            (BH.d3 ^ f' * pos1 Q' *
              BH.e3 ^ r'):=by
      have h:=(HNNExtension.equiv_symm_eq_conj
        (φ:=cE datum hfree) ⟨middle, hmem⟩).symm
      simpa [middle, htransport, of3] using h
    have hnorm :
        (pos2 datum hfree P)⁻¹ *
            preV datum hfree L.word.head pre *
            ((HNNExtension.t:Gam datum hfree)⁻¹ *
              of3 datum hfree middle * HNNExtension.t) *
            of3 datum hfree b * lisV datum hfree tail = 1:=by
      simpa [middle, Lem, pos2, lefV, rigV,
        preV, lisV, HNNExtension.NormalWord.ReducedWord.prod,
        hL, hR, List.map_append, hRhead, of3, map_mul, map_inv,
        mul_assoc] using heq
    rw [hconj] at hnorm
    change (pos2 datum hfree P)⁻¹ * lefV datum hfree L' *
      pos2 datum hfree Q' * rigV datum hfree R' = 1
    rw [hLval, hRval]
    simpa [Lem, pos2, of3, map_mul, mul_assoc] using hnorm
  · simp only [conC, hLlen, hRlen]
    have hLlength:L.word.toList.length = pre.length + 1:=by simp [hL]
    have hRlength:R.word.toList.length = tail.length + 1:=by simp [hR]
    omega

theorem pinROC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hclass:PinC datum hfree) :
    PinR datum hfree:=by
  intro P Q L R heq
  by_cases hzero:conC datum hfree L R = 0
  · exact Or.inl hzero
  · right
    rcases lemBPPF datum hfree P Q L R heq hzero with
      ⟨f, r, pre, b, tail, hsource | htarget⟩
    · rcases hsource with ⟨hL, hR, hRhead, hmem⟩
      rcases hclass.source Q f r hmem with
        ⟨Q', f', r', hQQ', htransport⟩
      rcases souPR datum hfree P Q Q' f r f' r' L R
          pre b tail hL hR hRhead hmem htransport heq with
        ⟨L', R', heq', hlt⟩
      exact ⟨Q', L', R', hQQ', heq', hlt⟩
    · rcases htarget with ⟨hL, hR, hRhead, hmem⟩
      rcases hclass.tar Q f r hmem with
        ⟨Q', f', r', hQQ', htransport⟩
      rcases tarPR datum hfree P Q Q' f r f' r' L R
          pre b tail hL hR hRhead hmem htransport heq with
        ⟨L', R', heq', hlt⟩
      exact ⟨Q', L', R', hQQ', heq', hlt⟩

theorem borLOC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hclass:PinC datum hfree) :
    BorL datum hfree :=
  borLOPR datum hfree
    (pinROC datum hfree hclass)

end

end BL
end UU
end

-- GroupUndecidability.Borisov.Model.Intersections
section
namespace UU
namespace BI

abbrev G0W:=Word 4

def dWord:G0W:=Word.gen1 0
def eWord:G0W:=Word.gen1 1
def s1W:G0W:=Word.gen1 2
def s2W:G0W:=Word.gen1 3

def staW1 (beta:Fin 2):G0W :=
  if beta = 0 then s1W else s2W

def posW (w:List (Fin 2)):G0W :=
  Word.subP s1W s2W w

def sD (s:G0W):G0W :=
  Word.relation (Word.product [Word.inverse s, Word.pow dWord 4, s]) dWord

def sE (s:G0W):G0W :=
  Word.relation (Word.product [Word.inverse s, eWord, s]) (Word.pow eWord 4)

def presentation:FP 4 4 where
  relator:=![
    sD s1W,
    sE s1W,
    sD s2W,
    sE s2W
  ]

abbrev G0:=presentation.Group

def evalWord (w:G0W):G0:=presentation.evalWord w

def d:G0:=evalWord dWord
def e:G0:=evalWord eWord
def sta6 (beta:Fin 2):G0:=evalWord (staW1 beta)

def aWord (datum:Thue.StandingDatum) (i:Fin 3):G0W :=
  let exp:=i.val + 1
  Word.product
    [Word.pow dWord exp, posW (datum.F i), Word.pow eWord exp]

def bWord (datum:Thue.StandingDatum) (i:Fin 3):G0W :=
  let exp:=i.val + 1
  Word.product
    [Word.pow dWord exp, posW (datum.E i), Word.pow eWord exp]

def a (datum:Thue.StandingDatum) (i:Fin 3):G0 :=
  evalWord (aWord datum i)

def b (datum:Thue.StandingDatum) (i:Fin 3):G0 :=
  evalWord (bWord datum i)

abbrev Basis:=Fin 2 ⊕ Fin 3

def uB (datum:Thue.StandingDatum):Basis → G0
  | .inl beta=>sta6 beta
  | .inr i=>a datum i

def vB (datum:Thue.StandingDatum):Basis → G0
  | .inl beta=>sta6 beta
  | .inr i=>b datum i

def DE:Subgroup G0 :=
  Subgroup.closure ({d, e}:Set G0)

def J (beta:Fin 2):Subgroup G0 :=
  Subgroup.closure ({d, e, sta6 beta}:Set G0)

def staC1 (beta:Fin 2):Subgroup G0 :=
  Subgroup.closure ({sta6 beta}:Set G0)

def Uc (datum:Thue.StandingDatum):Subgroup G0 :=
  Subgroup.closure (Set.range (uB datum))

def Vc (datum:Thue.StandingDatum):Subgroup G0 :=
  Subgroup.closure (Set.range (vB datum))

theorem uBMU (datum:Thue.StandingDatum) (q:Basis) :
    uB datum q ∈ Uc datum :=
  Subgroup.subset_closure ⟨q, rfl⟩

theorem vBMV (datum:Thue.StandingDatum) (q:Basis) :
    vB datum q ∈ Vc datum :=
  Subgroup.subset_closure ⟨q, rfl⟩

theorem staMJ1 (beta:Fin 2):sta6 beta ∈ J beta:=by
  apply Subgroup.subset_closure
  simp

structure AssI (datum:Thue.StandingDatum):Prop where
  u_free:Function.Injective (FreeGroup.lift (uB datum))
  v_free:Function.Injective (FreeGroup.lift (vB datum))
  correspondence:∃ equiv:Uc datum ≃* Vc datum,
    ∀ q:Basis,
      (equiv ⟨uB datum q, uBMU datum q⟩:G0) = vB datum q

def UseS (w:FreeGroup Basis) (gamma:Fin 2):Prop :=
  ∃ letter ∈ w.toWord,
    match letter.1 with
    | .inl beta=>beta = gamma
    | .inr _=>True

structure AssV (datum:Thue.StandingDatum)
    (_hIV:AssI datum):Prop where
  u_mem_J:∀ (w:FreeGroup Basis) (beta gamma:Fin 2),
    FreeGroup.lift (uB datum) w ∈ J beta → gamma ≠ beta →
      ¬ UseS w gamma
  v_mem_J:∀ (w:FreeGroup Basis) (beta gamma:Fin 2),
    FreeGroup.lift (vB datum) w ∈ J beta → gamma ≠ beta →
      ¬ UseS w gamma
  u_mem_DE:∀ w:FreeGroup Basis,
    FreeGroup.lift (uB datum) w ∈ DE →
      ∀ gamma:Fin 2, ¬ UseS w gamma
  v_mem_DE:∀ w:FreeGroup Basis,
    FreeGroup.lift (vB datum) w ∈ DE →
      ∀ gamma:Fin 2, ¬ UseS w gamma

private def other (beta:Fin 2):Fin 2 :=
  if beta = 0 then 1 else 0

private theorem other_ne (beta:Fin 2):other beta ≠ beta:=by
  fin_cases beta <;> decide

private theorem letISONO
    (w:FreeGroup Basis) (beta:Fin 2)
    (h:∀ gamma:Fin 2, gamma ≠ beta → ¬ UseS w gamma)
    (letter:Basis × Bool) (hletter:letter ∈ w.toWord) :
    letter.1 = Sum.inl beta:=by
  cases hq:letter.1 with
  | inl gamma =>
      by_cases hgb:gamma = beta
      · simp [hgb]
      · exact (h gamma hgb ⟨letter, hletter, by simp [hq]⟩).elim
  | inr i =>
      exact
        (h (other beta) (other_ne beta)
          ⟨letter, hletter, by simp [hq]⟩).elim

private theorem toWENONS
    (w:FreeGroup Basis)
    (h:∀ gamma:Fin 2, ¬ UseS w gamma) :
    w.toWord = []:=by
  cases hw:w.toWord with
  | nil=>rfl
  | cons letter tail =>
      have hletter:letter ∈ w.toWord:=by simp [hw]
      cases hq:letter.1 with
      | inl gamma=>exact (h gamma ⟨letter, hletter, by simp [hq]⟩).elim
      | inr i=>exact (h 0 ⟨letter, hletter, by simp [hq]⟩).elim

private theorem freGEOONS
    (w:FreeGroup Basis)
    (h:∀ gamma:Fin 2, ¬ UseS w gamma):w = 1:=by
  rw [← FreeGroup.mk_toWord (x:=w), toWENONS w h]
  rfl

private theorem lifMMSC
    (basis:Basis → G0) (beta:Fin 2) (letters:List (Basis × Bool))
    (hletters:∀ letter ∈ letters, letter.1 = Sum.inl beta) :
    FreeGroup.lift basis (FreeGroup.mk letters) ∈
      Subgroup.closure ({basis (Sum.inl beta)}:Set G0):=by
  let C:=Subgroup.closure ({basis (Sum.inl beta)}:Set G0)
  have hgen:basis (Sum.inl beta) ∈ C:=by
    apply Subgroup.subset_closure
    simp
  induction letters with
  | nil=>exact C.one_mem
  | cons letter tail ih =>
      rcases letter with ⟨q, sign⟩
      have hq:q = Sum.inl beta:=hletters (q, sign) (by simp)
      subst q
      have iht:FreeGroup.lift basis (FreeGroup.mk tail) ∈ C :=
        ih (by
          intro letter hletter
          exact hletters letter (List.mem_cons_of_mem _ hletter))
      cases sign
      · simpa [C] using C.mul_mem (C.inv_mem hgen) iht
      · simpa [C] using C.mul_mem hgen iht

private theorem lifMSC
    (basis:Basis → G0) (w:FreeGroup Basis) (beta:Fin 2)
    (h:∀ gamma:Fin 2, gamma ≠ beta → ¬ UseS w gamma) :
    FreeGroup.lift basis w ∈
      Subgroup.closure ({basis (Sum.inl beta)}:Set G0):=by
  rw [← FreeGroup.mk_toWord (x:=w)]
  apply lifMMSC basis beta w.toWord
  intro letter hletter
  exact letISONO w beta h letter hletter

private theorem staCLU1 (datum:Thue.StandingDatum)
    (beta:Fin 2):staC1 beta ≤ Uc datum:=by
  unfold staC1
  rw [Subgroup.closure_le]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst g
  exact uBMU datum (Sum.inl beta)

private theorem staCLV1 (datum:Thue.StandingDatum)
    (beta:Fin 2):staC1 beta ≤ Vc datum:=by
  unfold staC1
  rw [Subgroup.closure_le]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst g
  exact vBMV datum (Sum.inl beta)

private theorem staCLJ1 (beta:Fin 2) :
    staC1 beta ≤ J beta:=by
  unfold staC1
  rw [Subgroup.closure_le]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst g
  exact staMJ1 beta

theorem Uc_inf_J (datum:Thue.StandingDatum) (beta:Fin 2)
    (hIV:AssI datum) (hV:AssV datum hIV) :
    Uc datum ⊓ J beta = staC1 beta:=by
  apply le_antisymm
  · intro g hg
    have hgU:=hg.1
    change g ∈ Subgroup.closure (Set.range (uB datum)) at hgU
    rw [← FreeGroup.range_lift_eq_closure] at hgU
    rcases hgU with ⟨w, rfl⟩
    exact lifMSC (uB datum) w beta
      (fun gamma hne=>hV.u_mem_J w beta gamma hg.2 hne)
  · intro g hg
    exact ⟨staCLU1 datum beta hg, staCLJ1 beta hg⟩

theorem Vc_inf_J (datum:Thue.StandingDatum) (beta:Fin 2)
    (hIV:AssI datum) (hV:AssV datum hIV) :
    Vc datum ⊓ J beta = staC1 beta:=by
  apply le_antisymm
  · intro g hg
    have hgV:=hg.1
    change g ∈ Subgroup.closure (Set.range (vB datum)) at hgV
    rw [← FreeGroup.range_lift_eq_closure] at hgV
    rcases hgV with ⟨w, rfl⟩
    exact lifMSC (vB datum) w beta
      (fun gamma hne=>hV.v_mem_J w beta gamma hg.2 hne)
  · intro g hg
    exact ⟨staCLV1 datum beta hg, staCLJ1 beta hg⟩

theorem UcID (datum:Thue.StandingDatum)
    (hIV:AssI datum) (hV:AssV datum hIV) :
    Uc datum ⊓ DE = ⊥:=by
  apply le_antisymm
  · intro g hg
    have hgU:=hg.1
    change g ∈ Subgroup.closure (Set.range (uB datum)) at hgU
    rw [← FreeGroup.range_lift_eq_closure] at hgU
    rcases hgU with ⟨w, rfl⟩
    have hw:w = 1:=freGEOONS w (hV.u_mem_DE w hg.2)
    subst w
    simp
  · exact bot_le

theorem VcID (datum:Thue.StandingDatum)
    (hIV:AssI datum) (hV:AssV datum hIV) :
    Vc datum ⊓ DE = ⊥:=by
  apply le_antisymm
  · intro g hg
    have hgV:=hg.1
    change g ∈ Subgroup.closure (Set.range (vB datum)) at hgV
    rw [← FreeGroup.range_lift_eq_closure] at hgV
    rcases hgV with ⟨w, rfl⟩
    have hw:w = 1:=freGEOONS w (hV.v_mem_DE w hg.2)
    subst w
    simp
  · exact bot_le

theorem lem2 (datum:Thue.StandingDatum)
    (hIV:AssI datum) (hV:AssV datum hIV) :
    (∀ beta:Fin 2,
      Uc datum ⊓ J beta = staC1 beta ∧
      Vc datum ⊓ J beta = staC1 beta) ∧
    Uc datum ⊓ DE = ⊥ ∧ Vc datum ⊓ DE = ⊥:=by
  refine ⟨?_, UcID datum hIV hV, VcID datum hIV hV⟩
  intro beta
  exact ⟨Uc_inf_J datum beta hIV hV, Vc_inf_J datum beta hIV hV⟩

end BI
end UU
end

-- GroupUndecidability.Borisov.Assertions.AssertionIVBoundary
section
namespace UU
namespace BPA

open Function
open BH

noncomputable section

def dE:Base →* Multiplicative ℤ :=
  FreeGroup.lift ![Multiplicative.ofAdd 1, 1]

def eE:Base →* Multiplicative ℤ :=
  FreeGroup.lift ![1, Multiplicative.ofAdd 1]

@[simp] theorem dExponent_d :
    Multiplicative.toAdd (dE d) = 1:=by
  simp [dE, d]

@[simp] theorem eExponent_e :
    Multiplicative.toAdd (eE e) = 1:=by
  simp [eE, e]

private def scaF:Multiplicative ℤ →* Multiplicative ℤ where
  toFun z:=Multiplicative.ofAdd (4 * Multiplicative.toAdd z)
  map_one':=by simp
  map_mul' x y:=by
    apply Multiplicative.toAdd.injective
    simp [mul_add]

@[simp] theorem eEA (x:Base) :
    Multiplicative.toAdd (eE (alpha x)) =
      4 * Multiplicative.toAdd (eE x):=by
  have hhom:eE.comp alpha = scaF.comp eE:=by
    rw [alpEL]
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [scaF, eE, d, e]
    all_goals apply Multiplicative.toAdd.injective
    all_goals norm_num
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom x)

@[simp] theorem dEB (x:Base) :
    Multiplicative.toAdd (dE (beta x)) =
      4 * Multiplicative.toAdd (dE x):=by
  have hhom:dE.comp beta = scaF.comp dE:=by
    rw [betEL]
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [scaF, dE, d, e]
    all_goals apply Multiplicative.toAdd.injective
    all_goals norm_num
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom x)

theorem ePMAD (n:ℤ) (h:e ^ n ∈ A0):(4:ℤ) ∣ n:=by
  rcases h with ⟨x, hx⟩
  have hm:=congrArg (fun z=>Multiplicative.toAdd (eE z)) hx
  refine ⟨Multiplicative.toAdd (eE x), ?_⟩
  simpa using hm.symm

theorem dPMBD (n:ℤ) (h:d ^ n ∈ B0):(4:ℤ) ∣ n:=by
  rcases h with ⟨x, hx⟩
  have hm:=congrArg (fun z=>Multiplicative.toAdd (dE z)) hx
  refine ⟨Multiplicative.toAdd (dE x), ?_⟩
  simpa using hm.symm

theorem finSSEZOAL
    (i j:Fin 3)
    (hdiv:(4:ℤ) ∣ ((i.val:ℤ) + 1 - ((j.val:ℤ) + 1))) :
    i = j:=by
  rcases hdiv with ⟨k, hk⟩
  apply Fin.ext
  omega

theorem eRDMAIE (i j:Fin 3)
    (hmem:e ^ ((i.val:ℤ) + 1 - ((j.val:ℤ) + 1)) ∈ A0) :
    i = j :=
  finSSEZOAL i j (ePMAD _ hmem)

theorem dRDMBIE (i j:Fin 3)
    (hmem:d ^ ((i.val:ℤ) + 1 - ((j.val:ℤ) + 1)) ∈ B0) :
    i = j :=
  finSSEZOAL i j (dPMBD _ hmem)

theorem eRPNMA (i:Fin 3) :
    e ^ ((i.val:ℤ) + 1) ∉ A0:=by
  intro hmem
  rcases ePMAD _ hmem with ⟨k, hk⟩
  omega

theorem dRPNMB (i:Fin 3) :
    d ^ ((i.val:ℤ) + 1) ∉ B0:=by
  intro hmem
  rcases dPMBD _ hmem with ⟨k, hk⟩
  omega

end

end BPA
end UU

namespace UU
namespace BAI

open BH
open BI
open BPA

noncomputable section

def rulP (i:Fin 3):ℤ:=(i.val:ℤ) + 1

def rulF (rules:Fin 3 → List (Fin 2))
    (hne:∀ i, rules i ≠ []) (i:Fin 3):Fin 2 :=
  (rules i).head (hne i)

def rulL (rules:Fin 3 → List (Fin 2))
    (hne:∀ i, rules i ≠ []) (i:Fin 3):Fin 2 :=
  (rules i).getLast (hne i)

def firS (rules:Fin 3 → List (Fin 2))
    (hne:∀ i, rules i ≠ []):Basis × Bool → Fin 2
  | (.inl beta, _)=>beta
  | (.inr i, true)=>rulF rules hne i
  | (.inr i, false)=>rulL rules hne i

def lasS (rules:Fin 3 → List (Fin 2))
    (hne:∀ i, rules i ≠ []):Basis × Bool → Fin 2
  | (.inl beta, _)=>beta
  | (.inr i, true)=>rulL rules hne i
  | (.inr i, false)=>rulF rules hne i

def facP:Basis × Bool → Base
  | (.inl _, _)=>1
  | (.inr i, true)=>BH.d ^ rulP i
  | (.inr i, false)=>BH.e ^ (-rulP i)

def suf:Basis × Bool → Base
  | (.inl _, _)=>1
  | (.inr i, true)=>BH.e ^ rulP i
  | (.inr i, false)=>BH.d ^ (-rulP i)

def bouC (x y:Basis × Bool):Base :=
  suf x * facP y

def assFS (positive:Bool):Subgroup Base :=
  if positive then A0 else B0

private theorem posNFE
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (qx qy:Basis)
    (hstable:lasS rules hne (qx, true) = firS rules hne (qy, false))
    (hmem:bouC (qx, true) (qy, false) ∈ A0):qx = qy:=by
  have hd (k:ℤ) (he:bouC (qx, true) (qy, false) =
      BH.e ^ k):(4:ℤ) ∣ k :=
    ePMAD k (he ▸ hmem)
  rcases qx with i | i <;> rcases qy with j | j
  · exact congrArg Sum.inl hstable
  · obtain ⟨k, hk⟩:=hd (-rulP j) (one_mul _)
    unfold rulP at hk
    omega
  · obtain ⟨k, hk⟩:=hd (rulP i) (mul_one _)
    unfold rulP at hk
    omega
  · have hi:=hd (rulP i - rulP j) (by
      change BH.e ^ rulP i * BH.e ^ (-rulP j) =
        BH.e ^ (rulP i - rulP j)
      rw [← zpow_add, sub_eq_add_neg])
    exact congrArg Sum.inr (finSSEZOAL i j hi)

private theorem negPFE
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (qx qy:Basis)
    (hstable:lasS rules hne (qx, false) = firS rules hne (qy, true))
    (hmem:bouC (qx, false) (qy, true) ∈ B0):qx = qy:=by
  have hd (k:ℤ) (he:bouC (qx, false) (qy, true) =
      BH.d ^ k):(4:ℤ) ∣ k :=
    dPMBD k (he ▸ hmem)
  rcases qx with i | i <;> rcases qy with j | j
  · exact congrArg Sum.inl hstable
  · obtain ⟨k, hk⟩:=hd (rulP j) (one_mul _)
    unfold rulP at hk
    omega
  · obtain ⟨k, hk⟩:=hd (-rulP i) (mul_one _)
    unfold rulP at hk
    omega
  · have hi:=hd (rulP j - rulP i) (by
      change BH.d ^ (-rulP i) * BH.d ^ rulP j =
        BH.d ^ (rulP j - rulP i)
      rw [← zpow_add, sub_eq_add_neg, add_comm])
    exact congrArg Sum.inr (finSSEZOAL j i hi).symm

theorem bouPFSF
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x y:Basis × Bool)
    (hsign:x.2 ≠ y.2)
    (hstable:lasS rules hne x = firS rules hne y)
    (hmem:bouC x y ∈ assFS x.2) :
    x.1 = y.1:=by
  rcases x with ⟨qx, sx⟩
  rcases y with ⟨qy, sy⟩
  cases sx <;> cases sy
  · exact (hsign rfl).elim
  · exact negPFE rules hne qx qy hstable hmem
  · exact posNFE rules hne qx qy hstable hmem
  · exact (hsign rfl).elim

theorem noBPORP
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x y:Basis × Bool)
    (hreduced:x.1 = y.1 → x.2 = y.2)
    (hsign:x.2 ≠ y.2)
    (hstable:lasS rules hne x = firS rules hne y) :
    bouC x y ∉ assFS x.2:=by
  intro hmem
  exact hsign (hreduced
    (bouPFSF rules hne x y hsign hstable hmem))

end

end BAI
end UU
end

-- GroupUndecidability.Borisov.Assertions.PinchCoefficientClassification
section
namespace UU
namespace BPCC

open BC
open BH

noncomputable section

private theorem staMD (beta:Fin 2) :
    sta7 beta * d3 = d3 ^ 4 * sta7 beta:=by
  fin_cases beta
  · simpa [sta7] using gamDFMS.symm
  · simpa [sta7] using gamSMD

private theorem eMS (beta:Fin 2) :
    e3 * sta7 beta = sta7 beta * e3 ^ 4:=by
  fin_cases beta
  · simpa [sta7] using gamEMS
  · simpa [sta7] using gamEMS1

theorem staMDZ (beta:Fin 2) (n:ℤ) :
    sta7 beta * d3 ^ n = d3 ^ (4 * n) * sta7 beta:=by
  have hconj :
      sta7 beta * d3 * (sta7 beta)⁻¹ = d3 ^ 4:=by
    calc
      sta7 beta * d3 * (sta7 beta)⁻¹ =
          (d3 ^ 4 * sta7 beta) * (sta7 beta)⁻¹:=by
            rw [staMD]
      _ = d3 ^ 4:=by simp
  have hzpow :
      sta7 beta * d3 ^ n * (sta7 beta)⁻¹ =
        (sta7 beta * d3 * (sta7 beta)⁻¹) ^ n:=by
    simp
  calc
    sta7 beta * d3 ^ n =
        (sta7 beta * d3 ^ n * (sta7 beta)⁻¹) * sta7 beta:=by
          group
    _ = (sta7 beta * d3 * (sta7 beta)⁻¹) ^ n * sta7 beta:=by
          rw [hzpow]
    _ = (d3 ^ 4) ^ n * sta7 beta:=by rw [hconj]
    _ = d3 ^ (4 * n) * sta7 beta :=
      congrArg (fun x=>x * sta7 beta) (zpow_mul d3 4 n).symm

theorem eZMS (beta:Fin 2) (n:ℤ) :
    e3 ^ n * sta7 beta = sta7 beta * e3 ^ (4 * n):=by
  have hconj :
      (sta7 beta)⁻¹ * e3 * sta7 beta = e3 ^ 4:=by
    calc
      (sta7 beta)⁻¹ * e3 * sta7 beta =
          (sta7 beta)⁻¹ * (sta7 beta * e3 ^ 4):=by
            simp only [mul_assoc]
            rw [← eMS]
      _ = e3 ^ 4:=by simp
  have hzpow :
      (sta7 beta)⁻¹ * e3 ^ n * sta7 beta =
        ((sta7 beta)⁻¹ * e3 * sta7 beta) ^ n:=by
    simpa [MulAut.conj_apply] using
      (map_zpow (MulAut.conj (sta7 beta)⁻¹) e3 n)
  calc
    e3 ^ n * sta7 beta = sta7 beta *
        ((sta7 beta)⁻¹ * e3 ^ n * sta7 beta):=by
          group
    _ = sta7 beta *
        (((sta7 beta)⁻¹ * e3 * sta7 beta) ^ n):=by
          rw [hzpow]
    _ = sta7 beta * (e3 ^ 4) ^ n:=by rw [hconj]
    _ = sta7 beta * e3 ^ (4 * n) :=
      congrArg (fun x=>sta7 beta * x) (zpow_mul e3 4 n).symm

theorem posMDZ (w:List (Fin 2)) (n:ℤ) :
    pos1 w * d3 ^ n =
      d3 ^ ((4:ℤ) ^ w.length * n) * pos1 w:=by
  induction w generalizing n with
  | nil=>simp [pos1, Thue.evaP]
  | cons beta w ih =>
      have hcons:pos1 (beta :: w) = sta7 beta * pos1 w:=by
        fin_cases beta <;> simp [pos1, sta7, Thue.evaP]
      rw [hcons, mul_assoc, ih, ← mul_assoc,
        staMDZ, mul_assoc]
      congr 2
      simp only [List.length_cons, pow_succ]
      ring

theorem eZMP (w:List (Fin 2)) (n:ℤ) :
    e3 ^ n * pos1 w =
      pos1 w * e3 ^ ((4:ℤ) ^ w.length * n):=by
  induction w generalizing n with
  | nil=>simp [pos1, Thue.evaP]
  | cons beta w ih =>
      have hcons:pos1 (beta :: w) = sta7 beta * pos1 w:=by
        fin_cases beta <;> simp [pos1, sta7, Thue.evaP]
      rw [hcons, ← mul_assoc, eZMS, mul_assoc, ih (4 * n),
        ← mul_assoc]
      congr 2
      simp only [List.length_cons, pow_succ]
      ring

theorem posMDP (w:List (Fin 2)) (n:ℕ) :
    pos1 w * d3 ^ n =
      d3 ^ ((4:ℤ) ^ w.length * (n:ℤ)) * pos1 w:=by
  simpa only [zpow_natCast] using
    posMDZ w (n:ℤ)

theorem ePMP (w:List (Fin 2)) (n:ℕ) :
    e3 ^ n * pos1 w =
      pos1 w * e3 ^ ((4:ℤ) ^ w.length * (n:ℤ)):=by
  simpa only [zpow_natCast] using
    eZMP w (n:ℤ)

def souB (datum:Thue.StandingDatum) (q:RulB):U datum :=
  ⟨uB datum q, ⟨FreeGroup.of q, by simp [uLift]⟩⟩

def tarB (datum:Thue.StandingDatum) (q:RulB):V datum :=
  ⟨vB datum q, ⟨FreeGroup.of q, by simp [vLift]⟩⟩

def souP (datum:Thue.StandingDatum) (w:List (Fin 2)) :
    U datum :=
  Thue.evaP (souB datum (.inl 0))
    (souB datum (.inl 1)) w

def tarP (datum:Thue.StandingDatum) (w:List (Fin 2)) :
    V datum :=
  Thue.evaP (tarB datum (.inl 0))
    (tarB datum (.inl 1)) w

@[simp] theorem coeSB (datum:Thue.StandingDatum)
    (q:RulB) :
    ((souB datum q:U datum):Gam1) = uB datum q:=rfl

@[simp] theorem coeTB (datum:Thue.StandingDatum)
    (q:RulB) :
    ((tarB datum q:V datum):Gam1) = vB datum q:=rfl

@[simp] theorem coeSP (datum:Thue.StandingDatum)
    (w:List (Fin 2)) :
    ((souP datum w:U datum):Gam1) = pos1 w:=by
  induction w with
  | nil=>rfl
  | cons beta w ih =>
      change
        (((if beta = 0 then souB datum (.inl 0)
            else souB datum (.inl 1)) * souP datum w:U datum) :
          Gam1) =
        (if beta = 0 then s1_3 else s2_3) * pos1 w
      rw [Subgroup.coe_mul, ih]
      fin_cases beta <;> simp [souB, uB, sta7]

@[simp] theorem coeTP (datum:Thue.StandingDatum)
    (w:List (Fin 2)) :
    ((tarP datum w:V datum):Gam1) = pos1 w:=by
  induction w with
  | nil=>rfl
  | cons beta w ih =>
      change
        (((if beta = 0 then tarB datum (.inl 0)
            else tarB datum (.inl 1)) * tarP datum w:V datum) :
          Gam1) =
        (if beta = 0 then s1_3 else s2_3) * pos1 w
      rw [Subgroup.coe_mul, ih]
      fin_cases beta <;> simp [tarB, vB, sta7]

theorem cESB (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (q:RulB) :
    cE datum hfree (souB datum q) = tarB datum q:=by
  apply Subtype.ext
  simp [souB, tarB]

theorem cESP (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (w:List (Fin 2)) :
    cE datum hfree (souP datum w) = tarP datum w:=by
  induction w with
  | nil=>simp [souP, tarP, Thue.evaP]
  | cons beta w ih =>
      change cE datum hfree
          ((if beta = 0 then souB datum (.inl 0)
            else souB datum (.inl 1)) * souP datum w) =
        (if beta = 0 then tarB datum (.inl 0)
          else tarB datum (.inl 1)) * tarP datum w
      rw [map_mul, ih]
      fin_cases beta <;> simp [cESB]

theorem cESTP (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (w:List (Fin 2)) :
    (cE datum hfree).symm (tarP datum w) =
      souP datum w:=by
  rw [← cESP datum hfree w]
  simp

theorem cESTB (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (q:RulB) :
    (cE datum hfree).symm (tarB datum q) =
      souB datum q:=by
  rw [← cESB datum hfree q]
  simp

@[simp] theorem posA (u v:List (Fin 2)) :
    pos1 (u ++ v) = pos1 u * pos1 v:=by
  simp [pos1, Thue.evaP, List.map_append]

@[simp] theorem posFA (u v:List (Fin 2)) :
    posF (u ++ v) = posF u * posF v:=by
  simp [posF, List.map_append, FreeGroup.mul_mk]

theorem posWEOSOR
    (datum:Thue.StandingDatum) (Q left right:List (Fin 2))
    (f r:ℤ) (i:Fin 3)
    (hshape :
      d3 ^ f * pos1 Q * e3 ^ r =
        pos1 left * a3 datum i * pos1 right) :
    Q = left ++ datum.F i ++ right:=by
  have hproj:=congrArg staP hshape
  have hfree:posF Q =
      posF (left ++ datum.F i ++ right):=by
    simpa [a3, posFA, staPP,
      mul_assoc] using hproj
  exact posFI hfree

theorem posWEOTOR
    (datum:Thue.StandingDatum) (Q left right:List (Fin 2))
    (f r:ℤ) (i:Fin 3)
    (hshape :
      d3 ^ f * pos1 Q * e3 ^ r =
        pos1 left * b3 datum i * pos1 right) :
    Q = left ++ datum.E i ++ right:=by
  have hproj:=congrArg staP hshape
  have hfree:posF Q =
      posF (left ++ datum.E i ++ right):=by
    simpa [b3, posFA, staPP,
      mul_assoc] using hproj
  exact posFI hfree

theorem souORTV
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (left right:List (Fin 2)) (i:Fin 3) :
    ((cE datum hfree
      (souP datum left * souB datum (.inr i) *
        souP datum right):V datum):Gam1) =
      d3 ^ ((4:ℤ) ^ left.length * ((i.val:ℤ) + 1)) *
        pos1 (left ++ datum.E i ++ right) *
          e3 ^ ((4:ℤ) ^ right.length * ((i.val:ℤ) + 1)):=by
  rw [map_mul, map_mul, cESP, cESB,
    cESP]
  simp only [Subgroup.coe_mul, coeTP, coeTB]
  simp only [vB]
  rw [b3]
  calc
    pos1 left *
          (d3 ^ (i.val + 1) * pos1 (datum.E i) * e3 ^ (i.val + 1)) *
        pos1 right =
      (pos1 left * d3 ^ (i.val + 1)) * pos1 (datum.E i) *
        (e3 ^ (i.val + 1) * pos1 right):=by group
    _ =
      (d3 ^ ((4:ℤ) ^ left.length * ((i.val + 1:ℕ):ℤ)) *
          pos1 left) * pos1 (datum.E i) *
        (pos1 right *
          e3 ^ ((4:ℤ) ^ right.length * ((i.val + 1:ℕ):ℤ))):=by
            rw [posMDP, ePMP]
    _ = _:=by
      simp only [posA, Int.natCast_add, Int.natCast_one]
      group

theorem tarORTV
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (left right:List (Fin 2)) (i:Fin 3) :
    (((cE datum hfree).symm
      (tarP datum left * tarB datum (.inr i) *
        tarP datum right):U datum):Gam1) =
      d3 ^ ((4:ℤ) ^ left.length * ((i.val:ℤ) + 1)) *
        pos1 (left ++ datum.F i ++ right) *
          e3 ^ ((4:ℤ) ^ right.length * ((i.val:ℤ) + 1)):=by
  rw [map_mul, map_mul, cESTP,
    cESTB, cESTP]
  simp only [Subgroup.coe_mul, coeSP, coeSB]
  simp only [uB]
  rw [a3]
  calc
    pos1 left *
          (d3 ^ (i.val + 1) * pos1 (datum.F i) * e3 ^ (i.val + 1)) *
        pos1 right =
      (pos1 left * d3 ^ (i.val + 1)) * pos1 (datum.F i) *
        (e3 ^ (i.val + 1) * pos1 right):=by group
    _ =
      (d3 ^ ((4:ℤ) ^ left.length * ((i.val + 1:ℕ):ℤ)) *
          pos1 left) * pos1 (datum.F i) *
        (pos1 right *
          e3 ^ ((4:ℤ) ^ right.length * ((i.val + 1:ℕ):ℤ))):=by
            rw [posMDP, ePMP]
    _ = _:=by
      simp only [posA, Int.natCast_add, Int.natCast_one]
      group

theorem souCOR
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (Q:List (Fin 2)) (f r:ℤ)
    (left right:List (Fin 2)) (i:Fin 3)
    (hmem:d3 ^ f * pos1 Q * e3 ^ r ∈ U datum)
    (hshape :
      d3 ^ f * pos1 Q * e3 ^ r =
        pos1 left * a3 datum i * pos1 right) :
    ∃ (Q':List (Fin 2)) (f' r':ℤ),
      ThuE (Thue.sysO datum.F datum.E) Q Q' ∧
      ((cE datum hfree
        ⟨d3 ^ f * pos1 Q * e3 ^ r, hmem⟩:V datum):Gam1) =
        d3 ^ f' * pos1 Q' * e3 ^ r':=by
  have hQ:Q = left ++ datum.F i ++ right :=
    posWEOSOR datum Q left right f r i hshape
  let f':ℤ:=(4:ℤ) ^ left.length * ((i.val:ℤ) + 1)
  let r':ℤ:=(4:ℤ) ^ right.length * ((i.val:ℤ) + 1)
  refine ⟨left ++ datum.E i ++ right, f', r', ?_, ?_⟩
  · rw [hQ]
    exact Relation.ReflTransGen.single
      (thuSRF datum left right i)
  · let coefficient:U datum :=
      ⟨d3 ^ f * pos1 Q * e3 ^ r, hmem⟩
    have hcoefficient:coefficient =
        souP datum left * souB datum (.inr i) *
          souP datum right:=by
      apply Subtype.ext
      simpa [coefficient, uB] using hshape
    change ((cE datum hfree coefficient:V datum):Gam1) = _
    rw [hcoefficient]
    exact souORTV datum hfree left right i

theorem tarCOR
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (Q:List (Fin 2)) (f r:ℤ)
    (left right:List (Fin 2)) (i:Fin 3)
    (hmem:d3 ^ f * pos1 Q * e3 ^ r ∈ V datum)
    (hshape :
      d3 ^ f * pos1 Q * e3 ^ r =
        pos1 left * b3 datum i * pos1 right) :
    ∃ (Q':List (Fin 2)) (f' r':ℤ),
      ThuE (Thue.sysO datum.F datum.E) Q Q' ∧
      (((cE datum hfree).symm
        ⟨d3 ^ f * pos1 Q * e3 ^ r, hmem⟩:U datum):Gam1) =
        d3 ^ f' * pos1 Q' * e3 ^ r':=by
  have hQ:Q = left ++ datum.E i ++ right :=
    posWEOTOR datum Q left right f r i hshape
  let f':ℤ:=(4:ℤ) ^ left.length * ((i.val:ℤ) + 1)
  let r':ℤ:=(4:ℤ) ^ right.length * ((i.val:ℤ) + 1)
  refine ⟨left ++ datum.F i ++ right, f', r', ?_, ?_⟩
  · rw [hQ]
    exact Relation.ReflTransGen.single
      (thuSRB datum left right i)
  · let coefficient:V datum :=
      ⟨d3 ^ f * pos1 Q * e3 ^ r, hmem⟩
    have hcoefficient:coefficient =
        tarP datum left * tarB datum (.inr i) *
          tarP datum right:=by
      apply Subtype.ext
      simpa [coefficient, vB] using hshape
    change (((cE datum hfree).symm coefficient:U datum):Gam1) = _
    rw [hcoefficient]
    exact tarORTV datum hfree left right i

theorem souCSS
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (Q:List (Fin 2)) (f r:ℤ) (w:List (Fin 2))
    (hmem:d3 ^ f * pos1 Q * e3 ^ r ∈ U datum)
    (hshape:d3 ^ f * pos1 Q * e3 ^ r = pos1 w) :
    ∃ (Q':List (Fin 2)) (f' r':ℤ),
      ThuE (Thue.sysO datum.F datum.E) Q Q' ∧
      ((cE datum hfree
        ⟨d3 ^ f * pos1 Q * e3 ^ r, hmem⟩:V datum):Gam1) =
        d3 ^ f' * pos1 Q' * e3 ^ r':=by
  have hproj:=congrArg staP hshape
  have hQ:Q = w:=posFI (by
    simpa [staPP] using hproj)
  refine ⟨w, 0, 0, ?_, ?_⟩
  · rw [hQ]
    exact Relation.ReflTransGen.refl
  · let coefficient:U datum :=
      ⟨d3 ^ f * pos1 Q * e3 ^ r, hmem⟩
    have hcoefficient:coefficient = souP datum w:=by
      apply Subtype.ext
      simpa [coefficient] using hshape
    change ((cE datum hfree coefficient:V datum):Gam1) = _
    rw [hcoefficient, cESP]
    simp

theorem tarCSS
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (Q:List (Fin 2)) (f r:ℤ) (w:List (Fin 2))
    (hmem:d3 ^ f * pos1 Q * e3 ^ r ∈ V datum)
    (hshape:d3 ^ f * pos1 Q * e3 ^ r = pos1 w) :
    ∃ (Q':List (Fin 2)) (f' r':ℤ),
      ThuE (Thue.sysO datum.F datum.E) Q Q' ∧
      (((cE datum hfree).symm
        ⟨d3 ^ f * pos1 Q * e3 ^ r, hmem⟩:U datum):Gam1) =
        d3 ^ f' * pos1 Q' * e3 ^ r':=by
  have hproj:=congrArg staP hshape
  have hQ:Q = w:=posFI (by
    simpa [staPP] using hproj)
  refine ⟨w, 0, 0, ?_, ?_⟩
  · rw [hQ]
    exact Relation.ReflTransGen.refl
  · let coefficient:V datum :=
      ⟨d3 ^ f * pos1 Q * e3 ^ r, hmem⟩
    have hcoefficient:coefficient = tarP datum w:=by
      apply Subtype.ext
      simpa [coefficient] using hshape
    change (((cE datum hfree).symm coefficient:U datum):Gam1) = _
    rw [hcoefficient, cESTP]
    simp

def SouCS (datum:Thue.StandingDatum)
    (Q:List (Fin 2)) (f r:ℤ):Prop :=
  (∃ w:List (Fin 2),
      d3 ^ f * pos1 Q * e3 ^ r = pos1 w) ∨
    ∃ (left right:List (Fin 2)) (i:Fin 3),
      d3 ^ f * pos1 Q * e3 ^ r =
        pos1 left * a3 datum i * pos1 right

def TarCS (datum:Thue.StandingDatum)
    (Q:List (Fin 2)) (f r:ℤ):Prop :=
  (∃ w:List (Fin 2),
      d3 ^ f * pos1 Q * e3 ^ r = pos1 w) ∨
    ∃ (left right:List (Fin 2)) (i:Fin 3),
      d3 ^ f * pos1 Q * e3 ^ r =
        pos1 left * b3 datum i * pos1 right

theorem pinCOS
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hsource:∀ (Q:List (Fin 2)) (f r:ℤ),
      d3 ^ f * pos1 Q * e3 ^ r ∈ U datum →
        SouCS datum Q f r)
    (htarget:∀ (Q:List (Fin 2)) (f r:ℤ),
      d3 ^ f * pos1 Q * e3 ^ r ∈ V datum →
        TarCS datum Q f r) :
    BL.PinC datum hfree:=by
  constructor
  · intro Q f r hmem
    rcases hsource Q f r hmem with ⟨w, hshape⟩ | ⟨left, right, i, hshape⟩
    · exact souCSS
        datum hfree Q f r w hmem hshape
    · exact souCOR
        datum hfree Q f r left right i hmem hshape
  · intro Q f r hmem
    rcases htarget Q f r hmem with ⟨w, hshape⟩ | ⟨left, right, i, hshape⟩
    · exact tarCSS
        datum hfree Q f r w hmem hshape
    · exact tarCOR
        datum hfree Q f r left right i hmem hshape

end

end BPCC
end UU
end

-- GroupUndecidability.Borisov.Assertions.CoefficientShapes
section
namespace UU
namespace BCS

open BC
open BH
open BPCC

noncomputable section

abbrev Basis:=BC.RulB

def staL (w:List (Fin 2)):List (Basis × Bool) :=
  w.map fun beta ↦ (.inl beta, true)

def oneRL (left right:List (Fin 2)) (i:Fin 3) :
    List (Basis × Bool) :=
  staL left ++ [(.inr i, true)] ++ staL right

def AllP:List (Basis × Bool) → Prop
  | []=>True
  | (_, sign) :: rest=>sign = true ∧ AllP rest

def rulC:List (Basis × Bool) → ℕ
  | []=>0
  | (.inl _, _) :: rest=>rulC rest
  | (.inr _, _) :: rest=>rulC rest + 1

theorem eqSLORCZ
    (letters:List (Basis × Bool))
    (hpositive:AllP letters) (hzero:rulC letters = 0) :
    ∃ sta6:List (Fin 2), letters = staL sta6:=by
  induction letters with
  | nil=>exact ⟨[], rfl⟩
  | cons x rest ih =>
      rcases x with ⟨q, sign⟩
      have hsign:sign = true:=hpositive.1
      subst sign
      cases q with
      | inl beta =>
          rcases ih hpositive.2 (by simpa [rulC] using hzero) with
            ⟨sta6, rfl⟩
          exact ⟨beta :: sta6, rfl⟩
      | inr i=>simp [rulC] at hzero

theorem letESOOR
    (letters:List (Basis × Bool))
    (hpositive:AllP letters) (hsparse:rulC letters ≤ 1) :
    (∃ sta6:List (Fin 2), letters = staL sta6) ∨
      ∃ (left right:List (Fin 2)) (i:Fin 3),
        letters = oneRL left right i:=by
  induction letters with
  | nil=>exact Or.inl ⟨[], rfl⟩
  | cons x rest ih =>
      rcases x with ⟨q, sign⟩
      have hsign:sign = true:=hpositive.1
      subst sign
      cases q with
      | inl beta =>
          have hsparseRest:rulC rest ≤ 1:=by
            simpa [rulC] using hsparse
          rcases ih hpositive.2 hsparseRest with
            ⟨sta6, rfl⟩ | ⟨left, right, i, rfl⟩
          · exact Or.inl ⟨beta :: sta6, rfl⟩
          · exact Or.inr ⟨beta :: left, right, i, by
              simp [oneRL, staL]⟩
      | inr i =>
          have hzero:rulC rest = 0:=by
            simp only [rulC] at hsparse
            omega
          rcases eqSLORCZ rest hpositive.2 hzero with
            ⟨right, rfl⟩
          exact Or.inr ⟨[], right, i, rfl⟩

@[simp] theorem uLMSL
    (datum:Thue.StandingDatum) (w:List (Fin 2)) :
    uLift datum (FreeGroup.mk (staL w)) = pos1 w:=by
  rw [uLift, FreeGroup.lift_mk]
  unfold pos1 Thue.evaP staL
  rw [List.map_map]
  congr 1

@[simp] theorem vLMSL
    (datum:Thue.StandingDatum) (w:List (Fin 2)) :
    vLift datum (FreeGroup.mk (staL w)) = pos1 w:=by
  rw [vLift, FreeGroup.lift_mk]
  unfold pos1 Thue.evaP staL
  rw [List.map_map]
  congr 1

@[simp] theorem uLMORL
    (datum:Thue.StandingDatum) (left right:List (Fin 2)) (i:Fin 3) :
    uLift datum (FreeGroup.mk (oneRL left right i)) =
      pos1 left * a3 datum i * pos1 right:=by
  rw [show oneRL left right i =
      staL left ++ ((.inr i, true) :: staL right) by
        simp [oneRL]]
  rw [← FreeGroup.mul_mk, map_mul, uLMSL]
  rw [show ((.inr i, true) :: staL right) =
      [(.inr i, true)] ++ staL right by rfl]
  rw [← FreeGroup.mul_mk, map_mul, uLMSL]
  simp [uLift, uB, mul_assoc]

@[simp] theorem vLMORL
    (datum:Thue.StandingDatum) (left right:List (Fin 2)) (i:Fin 3) :
    vLift datum (FreeGroup.mk (oneRL left right i)) =
      pos1 left * b3 datum i * pos1 right:=by
  rw [show oneRL left right i =
      staL left ++ ((.inr i, true) :: staL right) by
        simp [oneRL]]
  rw [← FreeGroup.mul_mk, map_mul, vLMSL]
  rw [show ((.inr i, true) :: staL right) =
      [(.inr i, true)] ++ staL right by rfl]
  rw [← FreeGroup.mul_mk, map_mul, vLMSL]
  simp [vLift, vB, mul_assoc]

def CanCWS (w:FreeGroup Basis):Prop :=
  (∃ sta6:List (Fin 2), w.toWord = staL sta6) ∨
    ∃ (left right:List (Fin 2)) (i:Fin 3),
      w.toWord = oneRL left right i

theorem canCWSOPS
    (w:FreeGroup Basis) (hpositive:AllP w.toWord)
    (hsparse:rulC w.toWord ≤ 1) :
    CanCWS w :=
  letESOOR w.toWord hpositive hsparse

theorem souCSOP
    (datum:Thue.StandingDatum) (Q:List (Fin 2)) (f r:ℤ)
    (w:FreeGroup Basis)
    (heval:uLift datum w = d3 ^ f * pos1 Q * e3 ^ r)
    (hshape:CanCWS w) :
    SouCS datum Q f r:=by
  have hmk:FreeGroup.mk w.toWord = w:=FreeGroup.mk_toWord
  rcases hshape with ⟨sta6, hword⟩ | ⟨left, right, i, hword⟩
  · left
    refine ⟨sta6, ?_⟩
    calc
      d3 ^ f * pos1 Q * e3 ^ r = uLift datum w:=heval.symm
      _ = uLift datum (FreeGroup.mk w.toWord):=by rw [hmk]
      _ = uLift datum (FreeGroup.mk (staL sta6)):=by rw [hword]
      _ = pos1 sta6:=uLMSL datum sta6
  · right
    refine ⟨left, right, i, ?_⟩
    calc
      d3 ^ f * pos1 Q * e3 ^ r = uLift datum w:=heval.symm
      _ = uLift datum (FreeGroup.mk w.toWord):=by rw [hmk]
      _ = uLift datum (FreeGroup.mk (oneRL left right i)):=by
        rw [hword]
      _ = pos1 left * a3 datum i * pos1 right :=
        uLMORL datum left right i

theorem tarCSOP
    (datum:Thue.StandingDatum) (Q:List (Fin 2)) (f r:ℤ)
    (w:FreeGroup Basis)
    (heval:vLift datum w = d3 ^ f * pos1 Q * e3 ^ r)
    (hshape:CanCWS w) :
    TarCS datum Q f r:=by
  have hmk:FreeGroup.mk w.toWord = w:=FreeGroup.mk_toWord
  rcases hshape with ⟨sta6, hword⟩ | ⟨left, right, i, hword⟩
  · left
    refine ⟨sta6, ?_⟩
    calc
      d3 ^ f * pos1 Q * e3 ^ r = vLift datum w:=heval.symm
      _ = vLift datum (FreeGroup.mk w.toWord):=by rw [hmk]
      _ = vLift datum (FreeGroup.mk (staL sta6)):=by rw [hword]
      _ = pos1 sta6:=vLMSL datum sta6
  · right
    refine ⟨left, right, i, ?_⟩
    calc
      d3 ^ f * pos1 Q * e3 ^ r = vLift datum w:=heval.symm
      _ = vLift datum (FreeGroup.mk w.toWord):=by rw [hmk]
      _ = vLift datum (FreeGroup.mk (oneRL left right i)):=by
        rw [hword]
      _ = pos1 left * b3 datum i * pos1 right :=
        vLMORL datum left right i

theorem souCSOP1
    (datum:Thue.StandingDatum)
    (hparse:∀ (Q:List (Fin 2)) (f r:ℤ) (w:FreeGroup Basis),
      uLift datum w = d3 ^ f * pos1 Q * e3 ^ r →
        CanCWS w) :
    ∀ (Q:List (Fin 2)) (f r:ℤ),
      d3 ^ f * pos1 Q * e3 ^ r ∈ U datum →
        SouCS datum Q f r:=by
  intro Q f r hmem
  rcases hmem with ⟨w, heval⟩
  exact souCSOP datum Q f r w heval
    (hparse Q f r w heval)

theorem tarCSOP1
    (datum:Thue.StandingDatum)
    (hparse:∀ (Q:List (Fin 2)) (f r:ℤ) (w:FreeGroup Basis),
      vLift datum w = d3 ^ f * pos1 Q * e3 ^ r →
        CanCWS w) :
    ∀ (Q:List (Fin 2)) (f r:ℤ),
      d3 ^ f * pos1 Q * e3 ^ r ∈ V datum →
        TarCS datum Q f r:=by
  intro Q f r hmem
  rcases hmem with ⟨w, heval⟩
  exact tarCSOP datum Q f r w heval
    (hparse Q f r w heval)

theorem souCSOPSP
    (datum:Thue.StandingDatum)
    (hpositive:∀ (Q:List (Fin 2)) (f r:ℤ) (w:FreeGroup Basis),
      uLift datum w = d3 ^ f * pos1 Q * e3 ^ r →
        AllP w.toWord)
    (hsparse:∀ (Q:List (Fin 2)) (f r:ℤ) (w:FreeGroup Basis),
      uLift datum w = d3 ^ f * pos1 Q * e3 ^ r →
        rulC w.toWord ≤ 1) :
    ∀ (Q:List (Fin 2)) (f r:ℤ),
      d3 ^ f * pos1 Q * e3 ^ r ∈ U datum →
        SouCS datum Q f r:=by
  apply souCSOP1 datum
  intro Q f r w heval
  exact canCWSOPS w
    (hpositive Q f r w heval) (hsparse Q f r w heval)

theorem tarCSOPSP
    (datum:Thue.StandingDatum)
    (hpositive:∀ (Q:List (Fin 2)) (f r:ℤ) (w:FreeGroup Basis),
      vLift datum w = d3 ^ f * pos1 Q * e3 ^ r →
        AllP w.toWord)
    (hsparse:∀ (Q:List (Fin 2)) (f r:ℤ) (w:FreeGroup Basis),
      vLift datum w = d3 ^ f * pos1 Q * e3 ^ r →
        rulC w.toWord ≤ 1) :
    ∀ (Q:List (Fin 2)) (f r:ℤ),
      d3 ^ f * pos1 Q * e3 ^ r ∈ V datum →
        TarCS datum Q f r:=by
  apply tarCSOP1 datum
  intro Q f r w heval
  exact canCWSOPS w
    (hpositive Q f r w heval) (hsparse Q f r w heval)

end

end BCS
end UU
end

-- GroupUndecidability.Borisov.Model.G0HNN
section
namespace UU
namespace BG

open Function
noncomputable section

abbrev Base:=BH.Base

def baseD:Base:=BH.d
def baseE:Base:=BH.e

def rigPM:Base →* Base:=BH.alpha
def lefPM:Base →* Base:=BH.beta

abbrev G1:=BH.Sta
abbrev G0HNN:=BH.Gam1

def basTG1:Base →* G1:=BH.of0
def g1TG:G1 →* G0HNN:=BH.of1
def basTG:Base →* G0HNN:=g1TG.comp basTG1

def hnnD:G0HNN:=BH.d3
def hnnE:G0HNN:=BH.e3
def hnnS1:G0HNN:=BH.s1_3
def hnnS2:G0HNN:=BH.s2_3

theorem hnnDFMS1:hnnD ^ 4 * hnnS1 = hnnS1 * hnnD :=
  BH.gamDFMS

theorem hnnEMS:hnnE * hnnS1 = hnnS1 * hnnE ^ 4 :=
  BH.gamEMS

theorem hnnDFMS:hnnD ^ 4 * hnnS2 = hnnS2 * hnnD :=
  BH.gamDFMS1

theorem hnnEMS1:hnnE * hnnS2 = hnnS2 * hnnE ^ 4 :=
  BH.gamEMS1

def hnnG:Fin 4 → G0HNN:=![hnnD, hnnE, hnnS1, hnnS2]

private theorem hnnSDR (s:G0HNN)
    (h:hnnD ^ 4 * s = s * hnnD) :
    s⁻¹ * hnnD ^ 4 * s = hnnD:=by
  calc
    s⁻¹ * hnnD ^ 4 * s = s⁻¹ * (hnnD ^ 4 * s):=by
      simp only [mul_assoc]
    _ = s⁻¹ * (s * hnnD):=by rw [h]
    _ = hnnD:=by simp

private theorem hnnSER (s:G0HNN)
    (h:hnnE * s = s * hnnE ^ 4) :
    s⁻¹ * hnnE * s = hnnE ^ 4:=by
  calc
    s⁻¹ * hnnE * s = s⁻¹ * (hnnE * s):=by
      simp only [mul_assoc]
    _ = s⁻¹ * (s * hnnE ^ 4):=by rw [h]
    _ = hnnE ^ 4:=by simp

private theorem hnnR :
    ∀ r ∈ BI.presentation.relS,
      FreeGroup.lift hnnG r = 1:=by
  rintro r ⟨i, rfl⟩
  fin_cases i
  · apply (Word.evaREOI hnnG _ _).2
    simpa [BI.presentation,
      BI.sD, BI.dWord,
      BI.s1W, hnnG, mul_assoc] using
      hnnSDR hnnS1 hnnDFMS1
  · apply (Word.evaREOI hnnG _ _).2
    simpa [BI.presentation,
      BI.sE, BI.eWord,
      BI.s1W, hnnG, mul_assoc] using
      hnnSER hnnS1 hnnEMS
  · apply (Word.evaREOI hnnG _ _).2
    simpa [BI.presentation,
      BI.sD, BI.dWord,
      BI.s2W, hnnG, mul_assoc] using
      hnnSDR hnnS2 hnnDFMS
  · apply (Word.evaREOI hnnG _ _).2
    simpa [BI.presentation,
      BI.sE, BI.eWord,
      BI.s2W, hnnG, mul_assoc] using
      hnnSER hnnS2 hnnEMS1

def toHNN:BI.G0 →* G0HNN :=
  PresentedGroup.toGroup hnnR

@[simp] theorem toHO (i:Fin 4) :
    toHNN (PresentedGroup.of i) = hnnG i :=
  PresentedGroup.toGroup.of hnnR

def preD:BI.G0:=BI.d
def preE:BI.G0:=BI.e
def preS:BI.G0 :=
  BI.evalWord BI.s1W
def preS1:BI.G0 :=
  BI.evalWord BI.s2W

@[simp] theorem preDEO :
    preD = PresentedGroup.of (0:Fin 4):=by
  simp [preD, BI.d, BI.evalWord,
    BI.dWord, FP.evalWord]

@[simp] theorem preEEO :
    preE = PresentedGroup.of (1:Fin 4):=by
  simp [preE, BI.e, BI.evalWord,
    BI.eWord, FP.evalWord]

@[simp] theorem preSEO1 :
    preS = PresentedGroup.of (2:Fin 4):=by
  simp [preS, BI.evalWord,
    BI.s1W, FP.evalWord]

@[simp] theorem preSEO :
    preS1 = PresentedGroup.of (3:Fin 4):=by
  simp [preS1, BI.evalWord,
    BI.s2W, FP.evalWord]

private theorem preS2 :
    preS⁻¹ * preD ^ 4 * preS = preD:=by
  have h:=BI.presentation.relator_eq_one (0:Fin 4)
  change Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
    (BI.presentation.relator 0) = 1 at h
  have h':Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
      (BI.sD BI.s1W) = 1:=by
    simpa [BI.presentation] using h
  change Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
      (Word.relation
        (Word.product [Word.inverse BI.s1W,
          Word.pow BI.dWord 4,
          BI.s1W])
        BI.dWord) = 1 at h'
  rw [Word.evaREOI] at h'
  rw [preDEO, preSEO1]
  simpa [BI.dWord, BI.s1W,
    mul_assoc] using h'

private theorem preS4 :
    preS⁻¹ * preE * preS = preE ^ 4:=by
  have h:=BI.presentation.relator_eq_one (1:Fin 4)
  change Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
    (BI.presentation.relator 1) = 1 at h
  have h':Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
      (BI.sE BI.s1W) = 1:=by
    simpa [BI.presentation] using h
  change Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
      (Word.relation
        (Word.product [Word.inverse BI.s1W,
          BI.eWord, BI.s1W])
        (Word.pow BI.eWord 4)) = 1 at h'
  rw [Word.evaREOI] at h'
  rw [preEEO, preSEO1]
  simpa [BI.eWord, BI.s1W,
    mul_assoc] using h'

private theorem preS3 :
    preS1⁻¹ * preD ^ 4 * preS1 = preD:=by
  have h:=BI.presentation.relator_eq_one (2:Fin 4)
  change Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
    (BI.presentation.relator 2) = 1 at h
  have h':Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
      (BI.sD BI.s2W) = 1:=by
    simpa [BI.presentation] using h
  change Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
      (Word.relation
        (Word.product [Word.inverse BI.s2W,
          Word.pow BI.dWord 4,
          BI.s2W])
        BI.dWord) = 1 at h'
  rw [Word.evaREOI] at h'
  rw [preDEO, preSEO]
  simpa [BI.dWord, BI.s2W,
    mul_assoc] using h'

private theorem preS5 :
    preS1⁻¹ * preE * preS1 = preE ^ 4:=by
  have h:=BI.presentation.relator_eq_one (3:Fin 4)
  change Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
    (BI.presentation.relator 3) = 1 at h
  have h':Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
      (BI.sE BI.s2W) = 1:=by
    simpa [BI.presentation] using h
  change Word.eval (fun i:Fin 4 =>
      (PresentedGroup.of i:BI.G0))
      (Word.relation
        (Word.product [Word.inverse BI.s2W,
          BI.eWord, BI.s2W])
        (Word.pow BI.eWord 4)) = 1 at h'
  rw [Word.evaREOI] at h'
  rw [preEEO, preSEO]
  simpa [BI.eWord, BI.s2W,
    mul_assoc] using h'

private theorem preSMD :
    preS * preD = preD ^ 4 * preS:=by
  calc
    preS * preD =
        preS * (preS⁻¹ * preD ^ 4 * preS):=by
          rw [preS2]
    _ = preD ^ 4 * preS:=by group

private theorem preSMEF :
    preS * preE ^ 4 = preE * preS:=by
  calc
    preS * preE ^ 4 =
        preS * (preS⁻¹ * preE * preS):=by
          rw [preS4]
    _ = preE * preS:=by group

private theorem preSMD1 :
    preS1 * preD = preD ^ 4 * preS1:=by
  calc
    preS1 * preD =
        preS1 * (preS1⁻¹ * preD ^ 4 * preS1):=by
          rw [preS3]
    _ = preD ^ 4 * preS1:=by group

private theorem preSMEF1 :
    preS1 * preE ^ 4 = preE * preS1:=by
  calc
    preS1 * preE ^ 4 =
        preS1 * (preS1⁻¹ * preE * preS1):=by
          rw [preS5]
    _ = preE * preS1:=by group

def basTP:Base →* BI.G0 :=
  FreeGroup.lift ![preD, preE]

@[simp] theorem basTPBD :
    basTP baseD = preD:=by
  simp [basTP, baseD, BH.d]

@[simp] theorem basTPBE :
    basTP baseE = preE:=by
  simp [basTP, baseE, BH.e]

private theorem powER
    (s:BI.G0)
    (hd:s * preD = preD ^ 4 * s)
    (he:s * preE ^ 4 = preE * s) (x:Base) :
    s * basTP (rigPM x) =
      basTP (lefPM x) * s:=by
  have hconj :
      (MulAut.conj s).toMonoidHom.comp
          (basTP.comp rigPM) =
        basTP.comp lefPM:=by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change s * preD * s⁻¹ = preD ^ 4
      calc
        s * preD * s⁻¹ = (preD ^ 4 * s) * s⁻¹:=by
          rw [hd]
        _ = preD ^ 4:=by simp
    · change s * preE ^ 4 * s⁻¹ = preE
      calc
        s * preE ^ 4 * s⁻¹ = (preE * s) * s⁻¹:=by
          rw [he]
        _ = preE:=by simp
  have hx:=DFunLike.congr_fun hconj x
  change s * basTP (rigPM x) * s⁻¹ =
    basTP (lefPM x) at hx
  calc
    s * basTP (rigPM x) =
        (s * basTP (rigPM x) * s⁻¹) * s:=by
          group
    _ = basTP (lefPM x) * s:=by rw [hx]

private theorem firLC
    (a:BH.A0) :
    preS * basTP (a:Base) =
      basTP (BH.phi0 a:Base) * preS:=by
  obtain ⟨x, rfl⟩:=BH.inA0.surjective a
  simpa [rigPM, lefPM] using
    powER preS preSMD
    preSMEF x

def g1TP:G1 →* BI.G0 :=
  HNNExtension.lift basTP preS firLC

@[simp] theorem g1TPO (x:Base) :
    g1TP (basTG1 x) = basTP x:=by
  simp [g1TP, basTG1, BH.of0]

@[simp] theorem g1TPS :
    g1TP BH.s1 = preS:=by
  simp [g1TP, BH.s1]

private theorem secLC
    (a:BH.A1) :
    preS1 * g1TP (a:G1) =
      g1TP (BH.phi1 a:G1) * preS1:=by
  obtain ⟨a0, rfl⟩:=BH.inA1.surjective a
  obtain ⟨x, rfl⟩:=BH.inA0.surjective a0
  simpa [rigPM, lefPM, g1TP,
    BH.of0] using
    powER preS1 preSMD1
    preSMEF1 x

def froH:G0HNN →* BI.G0 :=
  HNNExtension.lift g1TP preS1 secLC

@[simp] theorem froHO (x:G1) :
    froH (g1TG x) = g1TP x:=by
  simp [froH, g1TG, BH.of1]

@[simp] theorem froHHD:froH hnnD = preD:=by
  change froH (g1TG (basTG1 baseD)) = preD
  rw [froHO, g1TPO, basTPBD]

@[simp] theorem froHHE:froH hnnE = preE:=by
  change froH (g1TG (basTG1 baseE)) = preE
  rw [froHO, g1TPO, basTPBE]

@[simp] theorem froHHS1:froH hnnS1 = preS:=by
  change froH (g1TG BH.s1) = preS
  rw [froHO, g1TPS]

@[simp] theorem froHHS:froH hnnS2 = preS1:=by
  simp [froH, hnnS2, BH.s2_3]

@[simp] theorem toHPD:toHNN preD = hnnD:=by
  rw [preDEO, toHO]
  rfl

@[simp] theorem toHPE:toHNN preE = hnnE:=by
  rw [preEEO, toHO]
  rfl

@[simp] theorem toHPS1:toHNN preS = hnnS1:=by
  rw [preSEO1, toHO]
  rfl

@[simp] theorem toHPS:toHNN preS1 = hnnS2:=by
  rw [preSEO, toHO]
  rfl

theorem froHCTH :
    froH.comp toHNN = MonoidHom.id BI.G0:=by
  apply PresentedGroup.ext
  intro i
  fin_cases i <;> simp [hnnG]

private theorem toHCGP :
    toHNN.comp g1TP = g1TG:=by
  apply HNNExtension.hom_ext
  · apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change toHNN (g1TP (basTG1 baseD)) =
        g1TG (basTG1 baseD)
      rw [g1TPO, basTPBD, toHPD]
      rfl
    · change toHNN (g1TP (basTG1 baseE)) =
        g1TG (basTG1 baseE)
      rw [g1TPO, basTPBE, toHPE]
      rfl
  · change toHNN (g1TP BH.s1) =
      g1TG BH.s1
    rw [g1TPS, toHPS1]
    rfl

theorem toHCFH :
    toHNN.comp froH = MonoidHom.id G0HNN:=by
  apply HNNExtension.hom_ext
  · apply MonoidHom.ext
    intro x
    change toHNN (froH (g1TG x)) = g1TG x
    rw [froHO]
    exact DFunLike.congr_fun toHCGP x
  · change toHNN (froH hnnS2) = hnnS2
    rw [froHHS, toHPS]

noncomputable def g0E:BI.G0 ≃* G0HNN :=
  MonoidHom.toMulEquiv toHNN froH
    froHCTH toHCFH

@[simp] theorem g0EA (x:BI.G0) :
    g0E x = toHNN x:=rfl

end
end BG
end UU
end

-- GroupUndecidability.Borisov.Model.G0NormalForm
section
namespace UU
namespace BGF

open Function
open BG
open BI

noncomputable section

def swaG:Fin 4 → G0HNN:=![hnnD, hnnE, hnnS2, hnnS1]

private theorem swaR :
    ∀ r ∈ presentation.relS, FreeGroup.lift swaG r = 1:=by
  rintro r ⟨i, rfl⟩
  fin_cases i
  · apply (Word.evaREOI swaG _ _).2
    have h:hnnS2⁻¹ * hnnD ^ 4 * hnnS2 = hnnD:=by
      calc
        _ = hnnS2⁻¹ * (hnnD ^ 4 * hnnS2):=by simp [mul_assoc]
        _ = hnnS2⁻¹ * (hnnS2 * hnnD):=by rw [hnnDFMS]
        _ = hnnD:=by simp
    simpa [presentation, sD, dWord, s1W, swaG,
      mul_assoc] using h
  · apply (Word.evaREOI swaG _ _).2
    have h:hnnS2⁻¹ * hnnE * hnnS2 = hnnE ^ 4:=by
      calc
        _ = hnnS2⁻¹ * (hnnE * hnnS2):=by simp [mul_assoc]
        _ = hnnS2⁻¹ * (hnnS2 * hnnE ^ 4):=by rw [hnnEMS1]
        _ = hnnE ^ 4:=by simp
    simpa [presentation, sE, eWord, s1W, swaG,
      mul_assoc] using h
  · apply (Word.evaREOI swaG _ _).2
    have h:hnnS1⁻¹ * hnnD ^ 4 * hnnS1 = hnnD:=by
      calc
        _ = hnnS1⁻¹ * (hnnD ^ 4 * hnnS1):=by simp [mul_assoc]
        _ = hnnS1⁻¹ * (hnnS1 * hnnD):=by rw [hnnDFMS1]
        _ = hnnD:=by simp
    simpa [presentation, sD, dWord, s2W, swaG,
      mul_assoc] using h
  · apply (Word.evaREOI swaG _ _).2
    have h:hnnS1⁻¹ * hnnE * hnnS1 = hnnE ^ 4:=by
      calc
        _ = hnnS1⁻¹ * (hnnE * hnnS1):=by simp [mul_assoc]
        _ = hnnS1⁻¹ * (hnnS1 * hnnE ^ 4):=by rw [hnnEMS]
        _ = hnnE ^ 4:=by simp
    simpa [presentation, sE, eWord, s2W, swaG,
      mul_assoc] using h

def swaTH:G0 →* G0HNN :=
  PresentedGroup.toGroup swaR

@[simp] theorem swaTHO (i:Fin 4) :
    swaTH (PresentedGroup.of i) = swaG i:=by
  simp [swaTH]

@[simp] theorem swaTHSO :
    swaTH (sta6 1) = hnnS1:=by
  simp [sta6, BI.evalWord, staW1, s2W,
    FP.evalWord, swaG]

def modP (w:List (Fin 2)):G0HNN :=
  Thue.evaP hnnS1 hnnS2 w

@[simp] theorem toHPW (w:List (Fin 2)) :
    toHNN (evalWord (posW w)) = modP w:=by
  simp only [BI.evalWord, FP.evalWord, posW,
    Word.evaSP, modP, Thue.evaP]
  rw [map_list_prod]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  fin_cases i <;> simp [hnnG, s1W, s2W]

@[simp] theorem toHNN_d:toHNN BI.d = hnnD:=by
  simpa [preD] using toHPD

@[simp] theorem toHNN_e:toHNN BI.e = hnnE:=by
  simpa [preE] using toHPE

@[simp] theorem toHSZ:toHNN (sta6 0) = hnnS1:=by
  simpa [preS, sta6, staW1] using toHPS1

@[simp] theorem toHSO:toHNN (sta6 1) = hnnS2:=by
  simpa [preS1, sta6, staW1] using toHPS

private theorem aEP (datum:Thue.StandingDatum) (i:Fin 3) :
    a datum i = BI.d ^ (i.val + 1) *
      evalWord (posW (datum.F i)) *
        BI.e ^ (i.val + 1):=by
  simp [a, aWord, evalWord, FP.evalWord, Word.evaP1,
    BI.d, BI.e, dWord, eWord, mul_assoc]

private theorem bEP (datum:Thue.StandingDatum) (i:Fin 3) :
    b datum i = BI.d ^ (i.val + 1) *
      evalWord (posW (datum.E i)) *
        BI.e ^ (i.val + 1):=by
  simp [b, bWord, evalWord, FP.evalWord, Word.evaP1,
    BI.d, BI.e, dWord, eWord, mul_assoc]

@[simp] theorem toHNN_a (datum:Thue.StandingDatum) (i:Fin 3) :
    toHNN (a datum i) =
      hnnD ^ (i.val + 1) * modP (datum.F i) *
        hnnE ^ (i.val + 1):=by
  rw [aEP, map_mul, map_mul, map_pow, map_pow,
    toHNN_d, toHNN_e, toHPW]

@[simp] theorem toHNN_b (datum:Thue.StandingDatum) (i:Fin 3) :
    toHNN (b datum i) =
      hnnD ^ (i.val + 1) * modP (datum.E i) *
        hnnE ^ (i.val + 1):=by
  rw [bEP, map_mul, map_mul, map_pow, map_pow,
    toHNN_d, toHNN_e, toHPW]

private theorem hnnDMSO :
    hnnD ∈ MonoidHom.range g1TG:=by
  refine ⟨basTG1 baseD, ?_⟩
  rfl

private theorem hnnEMSO :
    hnnE ∈ MonoidHom.range g1TG:=by
  refine ⟨basTG1 baseE, ?_⟩
  rfl

private theorem hnnSMSO :
    hnnS1 ∈ MonoidHom.range g1TG:=by
  refine ⟨BH.s1, ?_⟩
  rfl

theorem toHMSOOMJZ {x:G0}
    (hx:x ∈ J 0) :
    toHNN x ∈ MonoidHom.range g1TG:=by
  let H:=(MonoidHom.range g1TG).comap toHNN
  have hle:J 0 ≤ H:=by
    unfold J
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact hnnDMSO
    · exact hnnEMSO
    · change toHNN (sta6 0) ∈ MonoidHom.range g1TG
      simpa using hnnSMSO
  exact hle hx

theorem swaTHMSOOMJO {x:G0}
    (hx:x ∈ J 1) :
    swaTH x ∈ MonoidHom.range g1TG:=by
  let H:=(MonoidHom.range g1TG).comap swaTH
  have hle:J 1 ≤ H:=by
    unfold J
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact hnnDMSO
    · exact hnnEMSO
    · change swaTH (sta6 1) ∈ MonoidHom.range g1TG
      simpa using hnnSMSO
  exact hle hx

end

end BGF
end UU
end

-- GroupUndecidability.Borisov.Assertions.AssertionIV
section
namespace UU
namespace BBR

open BC
open BH

noncomputable section

theorem basEEL :
    of1.comp of0 = FreeGroup.lift ![d3, e3]:=by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> rfl

theorem DE3ERBE :
    DE3 = MonoidHom.range (of1.comp of0):=by
  have hset:Set.range ![d3, e3] = ({d3, e3}:Set Gam1):=by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hx
      rcases hx with rfl | hx
      · exact ⟨0, rfl⟩
      · have hx':x = e3:=by simpa using hx
        exact ⟨1, hx'.symm⟩
  rw [DE3, basEEL, FreeGroup.range_lift_eq_closure, hset]

end

end BBR
end UU

namespace UU
namespace BAI1

open BH
open BI
open BG
open BGF
open BAI

noncomputable section

abbrev FlaS :=
  MH1.Syl (G:=BH.Base)
abbrev FlaW:=MH1.ReducedWord A0 B0

def sigU:Bool → ℤˣ
  | true=>1
  | false=>-1

@[simp] theorem sigUT:sigU true = 1:=rfl
def facC (rules:Fin 3 → List (Fin 2)):Basis × Bool → List (Fin 2)
  | (.inl beta, _)=>[beta]
  | (.inr i, true)=>rules i
  | (.inr i, false)=>(rules i).reverse

theorem facCNN
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool):facC rules x ≠ []:=by
  rcases x with ⟨q, sign⟩
  cases q with
  | inl beta=>simp [facC]
  | inr i =>
      cases sign <;> simp [facC, hne i]

def run (colors:List (Fin 2)) (hne:colors ≠ [])
    (u:ℤˣ) (lastCoeff:BH.Base):List FlaS :=
  colors.dropLast.map (fun color ↦
      { color:=color, sign:=u, coeff:=1 }) ++
    [{ color:=colors.getLast hne, sign:=u, coeff:=lastCoeff }]

@[simp] theorem runNN (colors:List (Fin 2)) (hne:colors ≠ [])
    (u:ℤˣ) (lastCoeff:BH.Base) :
    run colors hne u lastCoeff ≠ []:=by
  simp [run]

private theorem isCOCS
    (u:ℤˣ) (l:List FlaS)
    (hsign:∀ s ∈ l, s.sign = u) :
    l.IsChain (MH1.Rel A0 B0):=by
  induction l with
  | nil=>simp
  | cons x xs ih =>
      cases xs with
      | nil=>simp
      | cons y ys =>
          rw [List.isChain_cons_cons]
          constructor
          · intro _ _
            rw [hsign x (by simp), hsign y (by simp)]
          · apply ih
            intro z hz
            exact hsign z (by simp [hz])

theorem runC (colors:List (Fin 2)) (hne:colors ≠ [])
    (u:ℤˣ) (lastCoeff:BH.Base) :
    (run colors hne u lastCoeff).IsChain (MH1.Rel A0 B0):=by
  apply isCOCS u
  intro s hs
  simp only [run, List.mem_append, List.mem_map, List.mem_singleton] at hs
  rcases hs with ⟨color, hcolor, rfl⟩ | rfl <;> rfl

@[simp] theorem run_getLast (colors:List (Fin 2)) (hne:colors ≠ [])
    (u:ℤˣ) (lastCoeff:BH.Base) :
    (run colors hne u lastCoeff).getLast (runNN colors hne u lastCoeff) =
      { color:=colors.getLast hne, sign:=u, coeff:=lastCoeff }:=by
  simp [run]

@[simp] theorem run_head_color (colors:List (Fin 2)) (hne:colors ≠ [])
    (u:ℤˣ) (lastCoeff:BH.Base) :
    ((run colors hne u lastCoeff).head
      (runNN colors hne u lastCoeff)).color = colors.head hne:=by
  cases colors with
  | nil=>exact (hne rfl).elim
  | cons c cs =>
      cases cs with
      | nil=>simp [run]
      | cons d ds=>simp [run]

@[simp] theorem run_head_sign (colors:List (Fin 2)) (hne:colors ≠ [])
    (u:ℤˣ) (lastCoeff:BH.Base) :
    ((run colors hne u lastCoeff).head
      (runNN colors hne u lastCoeff)).sign = u:=by
  cases colors with
  | nil=>exact (hne rfl).elim
  | cons c cs =>
      cases cs with
      | nil=>simp [run]
      | cons d ds=>simp [run]

def facR (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base) :
    List FlaS :=
  run (facC rules x) (facCNN rules hne x)
    (sigU x.2) lastCoeff

@[simp] theorem facRNN
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base) :
    facR rules hne x lastCoeff ≠ [] :=
  runNN _ _ _ _

theorem facRC
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base) :
    (facR rules hne x lastCoeff).IsChain
      (MH1.Rel A0 B0) :=
  runC _ _ _ _

theorem facCH
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) :
    (facC rules x).head (facCNN rules hne x) =
      firS rules hne x:=by
  rcases x with ⟨q, sign⟩
  cases q with
  | inl beta=>cases sign <;> simp [facC, firS]
  | inr i =>
      cases sign
      · simp [facC, firS, rulL]
      · simp [facC, firS, rulF]

theorem facCGL
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) :
    (facC rules x).getLast (facCNN rules hne x) =
      lasS rules hne x:=by
  rcases x with ⟨q, sign⟩
  cases q with
  | inl beta=>cases sign <;> simp [facC, lasS]
  | inr i =>
      cases sign
      · simp [facC, lasS, rulF]
      · simp [facC, lasS, rulL]

theorem facRHC
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base) :
    ((facR rules hne x lastCoeff).head
      (facRNN rules hne x lastCoeff)).color =
        firS rules hne x:=by
  simp [facR, facCH rules hne x]

theorem facRHS
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base) :
    ((facR rules hne x lastCoeff).head
      (facRNN rules hne x lastCoeff)).sign = sigU x.2:=by
  simp [facR]

theorem facRGLC1
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base) :
    ((facR rules hne x lastCoeff).getLast
      (facRNN rules hne x lastCoeff)).color =
        lasS rules hne x:=by
  simp [facR, facCGL rules hne x]

theorem facRGLS
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base) :
    ((facR rules hne x lastCoeff).getLast
      (facRNN rules hne x lastCoeff)).sign = sigU x.2:=by
  simp [facR]

theorem facRGLC
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base) :
    ((facR rules hne x lastCoeff).getLast
      (facRNN rules hne x lastCoeff)).coeff = lastCoeff:=by
  simp [facR]

def nexP:List (Basis × Bool) → BH.Base
  | []=>1
  | y :: _=>facP y

def expT (rules:Fin 3 → List (Fin 2))
    (hne:∀ i, rules i ≠ []):List (Basis × Bool) → List FlaS
  | []=>[]
  | x :: xs =>
      facR rules hne x (suf x * nexP xs) ++
        expT rules hne xs

def expH:List (Basis × Bool) → BH.Base
  | []=>1
  | x :: _=>facP x

private theorem facBR
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x y:Basis × Bool)
    (hreduced:x.1 = y.1 → x.2 = y.2)
    (nextLastCoeff:BH.Base) :
    MH1.Rel A0 B0
      ((facR rules hne x (bouC x y)).getLast
        (facRNN rules hne x (bouC x y)))
      ((facR rules hne y nextLastCoeff).head
        (facRNN rules hne y nextLastCoeff)):=by
  intro hcolor hmem
  rw [facRGLS, facRHS]
  by_cases hsign:x.2 = y.2
  · rw [hsign]
  · exfalso
    have hstable:lasS rules hne x = firS rules hne y:=by
      rw [← facRGLC1 rules hne x (bouC x y),
        ← facRHC rules hne y nextLastCoeff]
      exact hcolor
    have hnot:=noBPORP
      rules hne x y hreduced hsign hstable
    apply hnot
    have hmem':bouC x y ∈
        HNNExtension.toSubgroup A0 B0 (sigU x.2):=by
      simpa only [facRGLC, facRGLS] using hmem
    cases hx:x.2 <;>
      simpa [assFS, sigU, hx] using hmem'

theorem expTC
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (letters:List (Basis × Bool))
    (hreduced:letters.IsChain (fun x y ↦ x.1 = y.1 → x.2 = y.2)) :
    (expT rules hne letters).IsChain
      (MH1.Rel A0 B0):=by
  induction letters with
  | nil=>simp [expT]
  | cons x xs ih =>
      have hxs:xs.IsChain (fun x y ↦ x.1 = y.1 → x.2 = y.2) :=
        (List.isChain_cons.1 hreduced).2
      apply List.IsChain.append
        (facRC rules hne x (suf x * nexP xs))
        (ih hxs)
      cases xs with
      | nil=>simp [expT]
      | cons y ys =>
          intro a ha b hb
          have haeq:a =
              (facR rules hne x (bouC x y)).getLast
                (facRNN rules hne x (bouC x y)):=by
            rw [List.getLast?_eq_getLast_of_ne_nil
              (facRNN rules hne x (suf x * nexP (y :: ys)))] at ha
            simpa [nexP, bouC] using ha.symm
          have hbeq:b =
              (facR rules hne y (suf y * nexP ys)).head
                (facRNN rules hne y (suf y * nexP ys)):=by
            rw [expT] at hb
            rw [List.head?_append_of_ne_nil
              (facR rules hne y (suf y * nexP ys))
              (facRNN rules hne y (suf y * nexP ys))] at hb
            rw [List.head?_eq_some_head
              (facRNN rules hne y (suf y * nexP ys))] at hb
            simpa using hb.symm
          subst a
          subst b
          apply facBR rules hne x y
          exact (List.isChain_cons.1 hreduced).1 y (by simp)

def staP1 (colors:List (Fin 2)) (u:ℤˣ) :
    MH.Ext A0 B0 phi0 :=
  (colors.map fun color ↦
    MH1.staL1 A0 B0 phi0 color ^ (u:ℤ)).prod

@[simp] theorem flaBE (g:BH.Base) :
    MH.basE A0 B0 phi0 g = basTG g:=rfl

@[simp] theorem flaBEO :
    MH.basE A0 B0 phi0
      (1:BH.Base) = 1 :=
  map_one _

@[simp] theorem basTGD :
    basTG BH.d = hnnD:=rfl

@[simp] theorem basTGE :
    basTG BH.e = hnnE:=rfl

theorem flaDRP (i:Fin 3) :
    MH.basE A0 B0 phi0
        (BH.d ^ rulP i) = hnnD ^ (i.val + 1):=by
  rw [flaBE, map_zpow, basTGD]
  change hnnD ^ rulP i = hnnD ^ (i.val + 1)
  rw [show rulP i = ((i.val + 1:ℕ):ℤ) by simp [rulP]]
  exact zpow_natCast _ _

theorem flaERP (i:Fin 3) :
    MH.basE A0 B0 phi0
        (BH.e ^ rulP i) = hnnE ^ (i.val + 1):=by
  rw [flaBE, map_zpow, basTGE]
  change hnnE ^ rulP i = hnnE ^ (i.val + 1)
  rw [show rulP i = ((i.val + 1:ℕ):ℤ) by simp [rulP]]
  exact zpow_natCast _ _

theorem runE (colors:List (Fin 2)) (hne:colors ≠ [])
    (u:ℤˣ) (lastCoeff:BH.Base) :
    ((run colors hne u lastCoeff).map fun s ↦
      MH1.staL1 A0 B0 phi0 s.color ^ (s.sign:ℤ) *
        MH.basE A0 B0 phi0 s.coeff).prod =
      staP1 colors u *
        MH.basE A0 B0 phi0 lastCoeff:=by
  let letter:Fin 2 → MH.Ext A0 B0 phi0:=fun color ↦
    MH1.staL1 A0 B0 phi0 color ^ (u:ℤ)
  have hletters :
      (colors.dropLast.map letter).prod * letter (colors.getLast hne) =
        staP1 colors u:=by
    unfold staP1
    change (colors.dropLast.map letter).prod * letter (colors.getLast hne) =
      (colors.map letter).prod
    calc
      _ = (colors.dropLast.map letter ++
          [letter (colors.getLast hne)]).prod:=by
        rw [List.prod_append]
        simp
      _ = (colors.map letter).prod:=by
        apply congrArg List.prod
        rw [← List.map_singleton, ← List.map_append,
          List.dropLast_append_getLast hne]
  rw [show run colors hne u lastCoeff =
      colors.dropLast.map (fun color ↦
        { color:=color, sign:=u, coeff:=1 }) ++
      [{ color:=colors.getLast hne, sign:=u, coeff:=lastCoeff }] from rfl]
  rw [List.map_append, List.prod_append]
  simp only [List.map_map, List.map_singleton, List.prod_singleton]
  have hdrop :
      colors.dropLast.map
          ((fun s ↦
            MH1.staL1 A0 B0 phi0 s.color ^ (s.sign:ℤ) *
              MH.basE A0 B0 phi0 s.coeff) ∘
            fun color ↦ ({ color:=color, sign:=u, coeff:=1 }:FlaS)) =
        colors.dropLast.map letter:=by
    apply List.map_congr_left
    intro color _
    change MH1.staL1 A0 B0 phi0 color ^ (u:ℤ) *
        MH.basE A0 B0 phi0 1 = letter color
    rw [flaBEO, mul_one]
  rw [hdrop]
  change (colors.dropLast.map letter).prod *
      (letter (colors.getLast hne) *
        MH.basE A0 B0 phi0 lastCoeff) =
    staP1 colors u *
      MH.basE A0 B0 phi0 lastCoeff
  rw [← mul_assoc, hletters]

theorem staPO (colors:List (Fin 2)) :
    staP1 colors 1 = modP colors:=by
  simp only [staP1, modP, Thue.evaP]
  congr 1
  apply List.map_congr_left
  intro color hcolor
  fin_cases color <;> rfl

theorem staPRNO (colors:List (Fin 2)) :
    staP1 colors.reverse (-1) = (staP1 colors 1)⁻¹:=by
  have hneg:((-1:ℤˣ):ℤ) = -1:=by norm_num
  have hone:((1:ℤˣ):ℤ) = 1:=by norm_num
  simp only [staP1, hneg, hone, zpow_neg, zpow_one]
  rw [List.prod_inv_reverse]
  rw [List.map_reverse]
  have hmap :
      colors.map (fun color ↦
          (MH1.staL1 A0 B0 phi0 color)⁻¹) =
        (colors.map fun color ↦
          MH1.staL1 A0 B0 phi0 color).map (fun x ↦ x⁻¹):=by
    rw [List.map_map]
    rfl
  rw [hmap]

theorem staPSO (color:Fin 2) :
    staP1 [color] 1 =
      MH1.staL1 A0 B0 phi0 color:=by
  simp [staP1]

theorem staPSNO (color:Fin 2) :
    staP1 [color] (-1) =
      (MH1.staL1 A0 B0 phi0 color)⁻¹:=by
  have hneg:((-1:ℤˣ):ℤ) = -1:=by norm_num
  simp [staP1, hneg]

theorem toHSF (beta:Fin 2) :
    toHNN (sta6 beta) =
      MH1.staL1 A0 B0 phi0 beta:=by
  fin_cases beta <;> rfl

def facM (rules:Fin 3 → List (Fin 2)) (x:Basis × Bool) :
    MH.Ext A0 B0 phi0 :=
  MH.basE A0 B0 phi0 (facP x) *
    staP1 (facC rules x) (sigU x.2) *
      MH.basE A0 B0 phi0 (suf x)

theorem facMPU (datum:Thue.StandingDatum) (q:Basis) :
    facM datum.F (q, true) = toHNN (uB datum q):=by
  cases q with
  | inl beta =>
      rw [facM, facP, suf, facC, sigUT,
        staPSO, uB, toHSF]
      simp only [flaBEO, one_mul, mul_one]
  | inr i =>
      rw [facM, facP, suf, facC, sigUT,
        staPO, flaDRP, flaERP]
      change _ = toHNN (a datum i)
      exact (toHNN_a datum i).symm

theorem facMPV (datum:Thue.StandingDatum) (q:Basis) :
    facM datum.E (q, true) = toHNN (vB datum q):=by
  cases q with
  | inl beta =>
      rw [facM, facP, suf, facC, sigUT,
        staPSO, vB, toHSF]
      simp only [flaBEO, one_mul, mul_one]
  | inr i =>
      rw [facM, facP, suf, facC, sigUT,
        staPO, flaDRP, flaERP]
      change _ = toHNN (b datum i)
      exact (toHNN_b datum i).symm

theorem facMN
    (rules:Fin 3 → List (Fin 2)) (q:Basis) :
    facM rules (q, false) = (facM rules (q, true))⁻¹:=by
  cases q with
  | inl beta =>
      change
        MH.basE A0 B0 phi0 1 *
            staP1 [beta] (-1) *
              MH.basE A0 B0 phi0 1 =
          (MH.basE A0 B0 phi0 1 *
              staP1 [beta] 1 *
                MH.basE A0 B0 phi0 1)⁻¹
      rw [staPSNO, staPSO]
      simp only [flaBEO]
      group
  | inr i =>
      change
        MH.basE A0 B0 phi0
              (BH.e ^ (-rulP i)) *
            staP1 (rules i).reverse (-1) *
              MH.basE A0 B0 phi0
                (BH.d ^ (-rulP i)) =
          (MH.basE A0 B0 phi0
                (BH.d ^ rulP i) *
              staP1 (rules i) 1 *
                MH.basE A0 B0 phi0
                  (BH.e ^ rulP i))⁻¹
      rw [staPRNO]
      simp only [map_zpow, zpow_neg, map_inv]
      group

theorem facMU (datum:Thue.StandingDatum) (x:Basis × Bool) :
    facM datum.F x =
      if x.2 then toHNN (uB datum x.1)
      else (toHNN (uB datum x.1))⁻¹:=by
  rcases x with ⟨q, sign⟩
  cases sign
  · rw [facMN, facMPU]
    rfl
  · simpa using facMPU datum q

theorem facMV (datum:Thue.StandingDatum) (x:Basis × Bool) :
    facM datum.E x =
      if x.2 then toHNN (vB datum x.1)
      else (toHNN (vB datum x.1))⁻¹:=by
  rcases x with ⟨q, sign⟩
  cases sign
  · rw [facMN, facMPV]
    rfl
  · simpa using facMPV datum q

theorem facRE
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base) :
    ((facR rules hne x lastCoeff).map fun s ↦
      MH1.staL1 A0 B0 phi0 s.color ^ (s.sign:ℤ) *
        MH.basE A0 B0 phi0 s.coeff).prod =
      staP1 (facC rules x) (sigU x.2) *
        MH.basE A0 B0 phi0 lastCoeff :=
  runE _ _ _ _

theorem expE
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (letters:List (Basis × Bool)) :
    MH.basE A0 B0 phi0 (expH letters) *
        ((expT rules hne letters).map fun s ↦
          MH1.staL1 A0 B0 phi0 s.color ^ (s.sign:ℤ) *
            MH.basE A0 B0 phi0 s.coeff).prod =
      (letters.map (facM rules)).prod:=by
  induction letters with
  | nil =>
      simp only [expH, expT, List.map_nil, List.prod_nil,
        flaBEO, one_mul]
  | cons x xs ih =>
      rw [expH, expT, List.map_append, List.prod_append,
        facRE]
      cases xs with
      | nil =>
          simp only [nexP, facM, expT, List.map_nil,
            List.prod_nil, List.map_singleton, List.prod_singleton, mul_one]
          exact (mul_assoc _ _ _).symm
      | cons y ys =>
          simp only [expH, List.map_cons, List.prod_cons] at ih ⊢
          rw [map_mul]
          rw [← ih]
          simp only [nexP, facM]
          group

theorem expTNN
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (letters:List (Basis × Bool)) (hletters:letters ≠ []) :
    expT rules hne letters ≠ []:=by
  cases letters with
  | nil=>exact (hletters rfl).elim
  | cons x xs =>
      intro happ
      have hfirst:=(List.append_eq_nil_iff.mp happ).1
      exact facRNN rules hne x _ hfirst

def expW
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (letters:List (Basis × Bool))
    (hreduced:letters.IsChain (fun x y ↦ x.1 = y.1 → x.2 = y.2)) :
    FlaW where
  head:=expH letters
  toList:=expT rules hne letters
  chain:=expTC rules hne letters hreduced

theorem expWE
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (letters:List (Basis × Bool))
    (hreduced:letters.IsChain (fun x y ↦ x.1 = y.1 → x.2 = y.2)) :
    MH1.eval A0 B0 phi0
        (expW rules hne letters hreduced) =
      (letters.map (facM rules)).prod:=by
  simpa [MH1.eval, expW] using
    expE rules hne letters

theorem facPU (datum:Thue.StandingDatum)
    (letters:List (Basis × Bool)) :
    (letters.map (facM datum.F)).prod =
      toHNN (FreeGroup.lift (uB datum) (FreeGroup.mk letters)):=by
  rw [FreeGroup.lift_mk, map_list_prod]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨q, sign⟩ _
  rw [facMU]
  cases sign <;> simp <;> rfl

theorem facPV (datum:Thue.StandingDatum)
    (letters:List (Basis × Bool)) :
    (letters.map (facM datum.E)).prod =
      toHNN (FreeGroup.lift (vB datum) (FreeGroup.mk letters)):=by
  rw [FreeGroup.lift_mk, map_list_prod]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨q, sign⟩ _
  rw [facMV]
  cases sign <;> simp <;> rfl

def uE (datum:Thue.StandingDatum) (w:FreeGroup Basis):FlaW :=
  expW datum.F datum.F_nonempty w.toWord
    (FreeGroup.isReduced_toWord (x:=w))

def vE (datum:Thue.StandingDatum) (w:FreeGroup Basis):FlaW :=
  expW datum.E datum.E_nonempty w.toWord
    (FreeGroup.isReduced_toWord (x:=w))

theorem uEE (datum:Thue.StandingDatum) (w:FreeGroup Basis) :
    MH1.eval A0 B0 phi0 (uE datum w) =
      toHNN (FreeGroup.lift (uB datum) w):=by
  unfold uE
  rw [expWE datum.F datum.F_nonempty w.toWord
    (FreeGroup.isReduced_toWord (x:=w)), facPU, FreeGroup.mk_toWord]

theorem vEE (datum:Thue.StandingDatum) (w:FreeGroup Basis) :
    MH1.eval A0 B0 phi0 (vE datum w) =
      toHNN (FreeGroup.lift (vB datum) w):=by
  unfold vE
  rw [expWE datum.E datum.E_nonempty w.toWord
    (FreeGroup.isReduced_toWord (x:=w)), facPV, FreeGroup.mk_toWord]

private theorem toWNNONO {w:FreeGroup Basis} (hw:w ≠ 1) :
    w.toWord ≠ []:=by
  intro hnil
  apply hw
  rw [← FreeGroup.mk_toWord (x:=w), hnil]
  rfl

theorem uETLNN (datum:Thue.StandingDatum)
    {w:FreeGroup Basis} (hw:w ≠ 1) :
    (uE datum w).toList ≠ [] :=
  expTNN datum.F datum.F_nonempty w.toWord
    (toWNNONO hw)

theorem vETLNN (datum:Thue.StandingDatum)
    {w:FreeGroup Basis} (hw:w ≠ 1) :
    (vE datum w).toList ≠ [] :=
  expTNN datum.E datum.E_nonempty w.toWord
    (toWNNONO hw)

theorem uLNO (datum:Thue.StandingDatum) {w:FreeGroup Basis}
    (hw:w ≠ 1):FreeGroup.lift (uB datum) w ≠ 1:=by
  have hflat:=MH1.evaNO A0 B0 phi0
    (uE datum w) (uETLNN datum hw)
  intro hOne
  apply hflat
  rw [uEE, hOne, map_one]
  rfl

theorem vLNO (datum:Thue.StandingDatum) {w:FreeGroup Basis}
    (hw:w ≠ 1):FreeGroup.lift (vB datum) w ≠ 1:=by
  have hflat:=MH1.evaNO A0 B0 phi0
    (vE datum w) (vETLNN datum hw)
  intro hOne
  apply hflat
  rw [vEE, hOne, map_one]
  rfl

theorem uLI (datum:Thue.StandingDatum) :
    Function.Injective (FreeGroup.lift (uB datum)):=by
  apply (injective_iff_map_eq_one _).2
  intro w hw
  by_contra hne
  exact uLNO datum hne hw

theorem vLI (datum:Thue.StandingDatum) :
    Function.Injective (FreeGroup.lift (vB datum)):=by
  apply (injective_iff_map_eq_one _).2
  intro w hw
  by_contra hne
  exact vLNO datum hne hw

theorem uLNMDONO (datum:Thue.StandingDatum)
    {w:FreeGroup Basis} (hw:w ≠ 1) :
    toHNN (FreeGroup.lift (uB datum) w) ∉
      BC.DE3:=by
  intro hmem
  have hflat:=MH1.evaNMB A0 B0 phi0
    (uE datum w) (uETLNN datum hw)
  apply hflat
  rw [uEE]
  rw [BBR.DE3ERBE] at hmem
  exact hmem

theorem vLNMDONO (datum:Thue.StandingDatum)
    {w:FreeGroup Basis} (hw:w ≠ 1) :
    toHNN (FreeGroup.lift (vB datum) w) ∉
      BC.DE3:=by
  intro hmem
  have hflat:=MH1.evaNMB A0 B0 phi0
    (vE datum w) (vETLNN datum hw)
  apply hflat
  rw [vEE]
  rw [BBR.DE3ERBE] at hmem
  exact hmem

theorem UcEULR (datum:Thue.StandingDatum) :
    Uc datum = MonoidHom.range (FreeGroup.lift (uB datum)):=by
  unfold Uc
  rw [FreeGroup.range_lift_eq_closure]

theorem VcEVLR (datum:Thue.StandingDatum) :
    Vc datum = MonoidHom.range (FreeGroup.lift (vB datum)):=by
  unfold Vc
  rw [FreeGroup.range_lift_eq_closure]

theorem assI (datum:Thue.StandingDatum):AssI datum:=by
  refine
    { u_free:=uLI datum
      v_free:=vLI datum
      correspondence:=?_ }
  let uEquiv:FreeGroup Basis ≃*
      MonoidHom.range (FreeGroup.lift (uB datum)) :=
    MonoidHom.ofInjective (uLI datum)
  let vEquiv:FreeGroup Basis ≃*
      MonoidHom.range (FreeGroup.lift (vB datum)) :=
    MonoidHom.ofInjective (vLI datum)
  let uCast:Uc datum ≃*
      MonoidHom.range (FreeGroup.lift (uB datum)) :=
    MulEquiv.subgroupCongr (UcEULR datum)
  let vCast:Vc datum ≃*
      MonoidHom.range (FreeGroup.lift (vB datum)) :=
    MulEquiv.subgroupCongr (VcEVLR datum)
  let equiv:Uc datum ≃* Vc datum :=
    uCast.trans (uEquiv.symm.trans (vEquiv.trans vCast.symm))
  refine ⟨equiv, ?_⟩
  intro q
  have hu:uCast ⟨uB datum q, uBMU datum q⟩ =
      uEquiv (FreeGroup.of q):=by
    ext
    rw [MonoidHom.ofInjective_apply]
    simp [uCast]
  have hv:vCast ⟨vB datum q, vBMV datum q⟩ =
      vEquiv (FreeGroup.of q):=by
    ext
    rw [MonoidHom.ofInjective_apply]
    simp [vCast]
  change ((equiv ⟨uB datum q, uBMU datum q⟩:Vc datum):G0) =
    vB datum q
  simp only [equiv, MulEquiv.trans_apply, hu, uEquiv.symm_apply_apply,
    ← hv, vCast.symm_apply_apply]

end

end BAI1
end UU
end

-- GroupUndecidability.Borisov.Model.ContextNormalForm
section
namespace UU
namespace BCNF

open HH
open BC
open BH

noncomputable section

structure BasI (datum:Thue.StandingDatum):Prop where
  u_inf_DE:U datum ⊓ DE3 = ⊥
  v_inf_DE:V datum ⊓ DE3 = ⊥

private theorem eleEOOMIB
    {G:Type*} [Group G] {H K:Subgroup G}
    (hinter:H ⊓ K = ⊥) {x:G} (hxH:x ∈ H) (hxK:x ∈ K) :
    x = 1:=by
  have hx:x ∈ (⊥:Subgroup G):=by
    rw [← hinter]
    exact ⟨hxH, hxK⟩
  simpa using hx

private theorem cEPDC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hinter:BasI datum) (a:U datum) :
    (a:Gam1) ∈ dC ↔
      (cE datum hfree a:Gam1) ∈ dC:=by
  constructor
  · intro ha
    have ha1:(a:Gam1) = 1 :=
      eleEOOMIB hinter.u_inf_DE a.property
        (dCLD ha)
    have ha':a = 1:=Subtype.ext ha1
    subst a
    simp
  · intro hpa
    have hpa1:(cE datum hfree a:Gam1) = 1 :=
      eleEOOMIB hinter.v_inf_DE
        (cE datum hfree a).property (dCLD hpa)
    have hpa':cE datum hfree a = 1:=Subtype.ext hpa1
    have ha':a = 1:=(cE datum hfree).injective (by simpa using hpa')
    subst a
    simp

private theorem cEPEC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hinter:BasI datum) (a:U datum) :
    (a:Gam1) ∈ eC ↔
      (cE datum hfree a:Gam1) ∈ eC:=by
  constructor
  · intro ha
    have ha1:(a:Gam1) = 1 :=
      eleEOOMIB hinter.u_inf_DE a.property
        (eCLD ha)
    have ha':a = 1:=Subtype.ext ha1
    subst a
    simp
  · intro hpa
    have hpa1:(cE datum hfree a:Gam1) = 1 :=
      eleEOOMIB hinter.v_inf_DE
        (cE datum hfree a).property (eCLD hpa)
    have hpa':cE datum hfree a = 1:=Subtype.ext hpa1
    have ha':a = 1:=(cE datum hfree).injective (by simpa using hpa')
    subst a
    simp

private theorem CDLGWSD
    (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    CD datum hfree ≤
      genWS
        (A:=U datum) (B:=V datum) (phi:=cE datum hfree) dC:=by
  rw [CD, Subgroup.closure_le]
  intro x hx
  rcases hx with hx | hx
  · have hc:x = c datum hfree:=by simpa using hx
    subst x
    have ht:(HNNExtension.t:Gam datum hfree) ∈
        genWS
          (A:=U datum) (B:=V datum) (phi:=cE datum hfree) dC:=by
      apply Subgroup.subset_closure
      exact Or.inr rfl
    simpa [c] using
      (genWS
        (A:=U datum) (B:=V datum) (phi:=cE datum hfree) dC).inv_mem ht
  · have hd:x = of3 datum hfree d3:=by simpa using hx
    subst x
    apply Subgroup.subset_closure
    apply Or.inl
    exact ⟨d3, Subgroup.subset_closure (by simp), rfl⟩

private theorem CELGWSE
    (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    CE datum hfree ≤
      genWS
        (A:=U datum) (B:=V datum) (phi:=cE datum hfree) eC:=by
  rw [CE, Subgroup.closure_le]
  intro x hx
  rcases hx with hx | hx
  · have hc:x = c datum hfree:=by simpa using hx
    subst x
    have ht:(HNNExtension.t:Gam datum hfree) ∈
        genWS
          (A:=U datum) (B:=V datum) (phi:=cE datum hfree) eC:=by
      apply Subgroup.subset_closure
      exact Or.inr rfl
    simpa [c] using
      (genWS
        (A:=U datum) (B:=V datum) (phi:=cE datum hfree) eC).inv_mem ht
  · have he:x = of3 datum hfree e3:=by simpa using hx
    subst x
    apply Subgroup.subset_closure
    apply Or.inl
    exact ⟨e3, Subgroup.subset_closure (by simp), rfl⟩

theorem exiLCOMC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hinter:BasI datum) {x:Gam datum hfree}
    (hx:x ∈ CD datum hfree) :
    ∃ L:LefC datum hfree, lefV datum hfree L = x:=by
  have hx':=CDLGWSD datum hfree hx
  rcases exiRWOMGWS dC
      (cEPDC datum hfree hinter) hx' with
    ⟨w, hw, hhead, hcoeff⟩
  exact ⟨⟨w, hhead, hcoeff⟩, hw⟩

theorem exiRCOMC
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hinter:BasI datum) {x:Gam datum hfree}
    (hx:x ∈ CE datum hfree) :
    ∃ R:RigC datum hfree, rigV datum hfree R = x:=by
  have hx':=CELGWSE datum hfree hx
  rcases exiRWOMGWS eC
      (cEPEC datum hfree hinter) hx' with
    ⟨w, hw, hhead, hcoeff⟩
  exact ⟨⟨w, hhead, hcoeff⟩, hw⟩

end

end BCNF
end UU
end

-- GroupUndecidability.Borisov.Assertions.AssertionV
section
namespace UU
namespace BAV

open BH
open BI
open BG
open BGF
open BAI1
open BAI

noncomputable section

theorem runCM (colors:List (Fin 2)) (hne:colors ≠ [])
    (u:ℤˣ) (lastCoeff:BH.Base) :
    (run colors hne u lastCoeff).map
        MH1.Syl.color = colors:=by
  unfold run
  rw [List.map_append, List.map_map, List.map_singleton]
  have hdrop:colors.dropLast.map
      (MH1.Syl.color ∘ fun color =>
        ({ color:=color, sign:=u, coeff:=1 }:FlaS)) =
      colors.dropLast:=by
    conv_rhs=>rw [← List.map_id' colors.dropLast]
    apply List.map_congr_left
    intro color _
    rfl
  rw [hdrop]
  exact List.dropLast_append_getLast hne

theorem runCC (colors:List (Fin 2)) (hne:colors ≠ [])
    (u:ℤˣ) (lastCoeff:BH.Base) {color:Fin 2}
    (hcolor:color ∈ colors) :
    ∃ s ∈ run colors hne u lastCoeff, s.color = color:=by
  have hmapped:color ∈
      (run colors hne u lastCoeff).map
        MH1.Syl.color:=by
    rw [runCM]
    exact hcolor
  simpa only [List.mem_map] using hmapped

theorem facRCC
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool) (lastCoeff:BH.Base)
    {color:Fin 2}
    (hcolor:color ∈ facC rules x) :
    ∃ s ∈ facR rules hne x lastCoeff, s.color = color :=
  runCC _ _ _ _ hcolor

theorem expTCC
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (letters:List (Basis × Bool)) (x:Basis × Bool)
    (hx:x ∈ letters) {color:Fin 2}
    (hcolor:color ∈ facC rules x) :
    ∃ s ∈ expT rules hne letters, s.color = color:=by
  induction letters with
  | nil=>simp at hx
  | cons y ys ih =>
      rw [List.mem_cons] at hx
      rw [expT]
      rcases hx with rfl | hx
      · rcases facRCC rules hne x
          (suf x * nexP ys) hcolor with ⟨s, hs, hc⟩
        exact ⟨s, List.mem_append_left _ hs, hc⟩
      · rcases ih hx with ⟨s, hs, hc⟩
        exact ⟨s, List.mem_append_right _ hs, hc⟩

theorem expTCOUS
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (hsupport:∀ i, Thue.ConB (rules i))
    (w:FreeGroup Basis) (gamma:Fin 2)
    (huses:UseS w gamma) :
    ∃ s ∈ expT rules hne w.toWord, s.color = gamma:=by
  rcases huses with ⟨⟨q, sign⟩, hletter, hq⟩
  apply expTCC rules hne w.toWord (q, sign) hletter
  cases q with
  | inl beta =>
      change beta = gamma at hq
      subst beta
      cases sign <;> simp [facC]
  | inr i =>
      have hgamma:gamma ∈ rules i:=by
        fin_cases gamma
        · exact (hsupport i).1
        · exact (hsupport i).2
      cases sign <;> simpa [facC] using hgamma

theorem uECOUS
    (datum:Thue.StandingDatum) (w:FreeGroup Basis) (gamma:Fin 2)
    (huses:UseS w gamma) :
    ∃ s ∈ (uE datum w).toList, s.color = gamma:=by
  simpa [uE, expW] using
    expTCOUS datum.F datum.F_nonempty
      datum.F_support w gamma huses

theorem vECOUS
    (datum:Thue.StandingDatum) (w:FreeGroup Basis) (gamma:Fin 2)
    (huses:UseS w gamma) :
    ∃ s ∈ (vE datum w).toList, s.color = gamma:=by
  simpa [vE, expW] using
    expTCOUS datum.E datum.E_nonempty
      datum.E_support w gamma huses

private structure ExpW where
  basis:Basis → G0
  word:FreeGroup Basis → FlaW
  contains:∀ w gamma, UseS w gamma →
    ∃ s ∈ (word w).toList, s.color = gamma
  eval:∀ w, MH1.eval A0 B0 phi0 (word w) =
    toHNN (FreeGroup.lift basis w)

private def uW (datum:Thue.StandingDatum):ExpW where
  basis:=uB datum
  word:=uE datum
  contains:=uECOUS datum
  eval:=uEE datum

private def vW (datum:Thue.StandingDatum):ExpW where
  basis:=vB datum
  word:=vE datum
  contains:=vECOUS datum
  eval:=vEE datum

theorem toHMBOMD {x:G0} (hx:x ∈ DE) :
    toHNN x ∈
      MonoidHom.range (MH.basE A0 B0 phi0):=by
  let H:=(MonoidHom.range
    (MH.basE A0 B0 phi0)).comap toHNN
  have hle:DE ≤ H:=by
    unfold DE
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨BH.d, rfl⟩
    · exact ⟨BH.e, rfl⟩
  exact hle hx

private theorem notUSOMD
    (M:ExpW) (w:FreeGroup Basis)
    (hmem:FreeGroup.lift M.basis w ∈ DE)
    (gamma:Fin 2):¬ UseS w gamma:=by
  intro huses
  have hnonempty:(M.word w).toList ≠ []:=by
    intro hempty
    rcases M.contains w gamma huses with ⟨s, hs, _⟩
    simp [hempty] at hs
  have hnot:=MH1.evaNMB A0 B0 phi0
    (M.word w) hnonempty
  apply hnot
  rw [M.eval]
  exact toHMBOMD hmem

private theorem notUOOMJZ
    (M:ExpW) (w:FreeGroup Basis)
    (hmem:FreeGroup.lift M.basis w ∈ J 0) :
    ¬ UseS w 1:=by
  intro huses
  have hcolor:=M.contains w 1 huses
  have hnot:=MH1.evaNMSOOCCO
    A0 B0 phi0 (M.word w) hcolor
  apply hnot
  rw [M.eval]
  exact toHMSOOMJZ hmem

def swaH:MH.Ext A0 B0 phi0 →*
    MH.Ext A0 B0 phi0 :=
  swaTH.comp froH

@[simp] theorem swaHTH (x:G0) :
    swaH (toHNN x) = swaTH x:=by
  have h:=DFunLike.congr_fun froHCTH x
  change froH (toHNN x) = x at h
  change swaTH (froH (toHNN x)) = swaTH x
  rw [h]

@[simp] theorem swaHHD:swaH hnnD = hnnD:=by
  change swaTH (froH hnnD) = hnnD
  rw [froHHD, preDEO, swaTHO]
  rfl

@[simp] theorem swaHHE:swaH hnnE = hnnE:=by
  change swaTH (froH hnnE) = hnnE
  rw [froHHE, preEEO, swaTHO]
  rfl

@[simp] theorem swaHHS:swaH hnnS1 = hnnS2:=by
  change swaTH (froH hnnS1) = hnnS2
  rw [froHHS1, preSEO1, swaTHO]
  rfl

@[simp] theorem swaHHS1:swaH hnnS2 = hnnS1:=by
  change swaTH (froH hnnS2) = hnnS1
  rw [froHHS, preSEO, swaTHO]
  rfl

private theorem swaHCBTG :
    swaH.comp basTG = basTG:=by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · change swaH hnnD = hnnD
    exact swaHHD
  · change swaH hnnE = hnnE
    exact swaHHE

@[simp] theorem swaHBE (g:BH.Base) :
    swaH (MH.basE A0 B0 phi0 g) =
      MH.basE A0 B0 phi0 g:=by
  change swaH (basTG g) = basTG g
  exact DFunLike.congr_fun swaHCBTG g

def swaC:Fin 2 → Fin 2
  | 0=>1
  | 1=>0

theorem swaCI:Function.Injective swaC:=by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [swaC] at h ⊢

@[simp] theorem swaHSL (color:Fin 2) :
    swaH (MH1.staL1 A0 B0 phi0 color) =
      MH1.staL1 A0 B0 phi0 (swaC color):=by
  fin_cases color
  · exact swaHHS
  · exact swaHHS1

def swaS (s:FlaS):FlaS where
  color:=swaC s.color
  sign:=s.sign
  coeff:=s.coeff

def swaFW (w:FlaW):FlaW where
  head:=w.head
  toList:=w.toList.map swaS
  chain:=by
    rw [List.isChain_map]
    apply w.chain.imp
    intro a b hab hcolor hmem
    exact hab (swaCI hcolor) hmem

theorem swaFWE (w:FlaW) :
    MH1.eval A0 B0 phi0 (swaFW w) =
      swaH (MH1.eval A0 B0 phi0 w):=by
  unfold MH1.eval
  simp only [swaFW]
  rw [map_mul, swaHBE, map_list_prod]
  simp only [List.map_map]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, swaS, map_mul, map_zpow,
    swaHSL, swaHBE]

theorem swaFWCOOCZ (w:FlaW)
    (hzero:∃ s ∈ w.toList, s.color = 0) :
    ∃ s ∈ (swaFW w).toList, s.color = 1:=by
  rcases hzero with ⟨s, hs, hcolor⟩
  refine ⟨swaS s, ?_, ?_⟩
  · change swaS s ∈ w.toList.map swaS
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  · simp [swaS, swaC, hcolor]

private theorem swaEE (M:ExpW)
    (w:FreeGroup Basis) :
    MH1.eval A0 B0 phi0
        (swaFW (M.word w)) =
      swaTH (FreeGroup.lift M.basis w):=by
  rw [swaFWE, M.eval, swaHTH]

private theorem notUZOMJO
    (M:ExpW) (w:FreeGroup Basis)
    (hmem:FreeGroup.lift M.basis w ∈ J 1) :
    ¬ UseS w 0:=by
  intro huses
  have hzero:=M.contains w 0 huses
  have hone:=swaFWCOOCZ
    (M.word w) hzero
  have hnot:=MH1.evaNMSOOCCO
    A0 B0 phi0 (swaFW (M.word w)) hone
  apply hnot
  rw [swaEE]
  exact swaTHMSOOMJO hmem

private theorem notUOMJ
    (M:ExpW) (w:FreeGroup Basis) (beta gamma:Fin 2)
    (hmem:FreeGroup.lift M.basis w ∈ J beta) (hne:gamma ≠ beta) :
    ¬ UseS w gamma:=by
  fin_cases beta <;> fin_cases gamma
  · exact (hne rfl).elim
  · exact notUOOMJZ M w hmem
  · exact notUZOMJO M w hmem
  · exact (hne rfl).elim

theorem assV (datum:Thue.StandingDatum) (hIV:AssI datum) :
    AssV datum hIV:=by
  exact
    { u_mem_J:=notUOMJ (uW datum)
      v_mem_J:=notUOMJ (vW datum)
      u_mem_DE:=notUSOMD (uW datum)
      v_mem_DE:=notUSOMD (vW datum) }

theorem assVC (datum:Thue.StandingDatum) :
    AssV datum (BAI1.assI datum) :=
  assV datum (BAI1.assI datum)

end

end BAV
end UU

namespace UU
namespace BLFT

open BI

theorem lem2 (datum:Thue.StandingDatum) :
    (∀ beta:Fin 2,
      Uc datum ⊓ J beta = staC1 beta ∧
      Vc datum ⊓ J beta = staC1 beta) ∧
    Uc datum ⊓ DE = ⊥ ∧ Vc datum ⊓ DE = ⊥ :=
  BI.lem2 datum
    (BAI1.assI datum)
    (BAV.assVC datum)

end BLFT
end UU
end

-- GroupUndecidability.Borisov.Assertions.InputsBridge
section
namespace UU
namespace BIB

open BI
open BG
open BGF
open BH
open BC
open BCNF
open BAI1

noncomputable section

@[simp] theorem g0ES
    (beta:Fin 2) :
    g0E (BI.sta6 beta) =
      BC.sta7 beta:=by
  rw [g0EA]
  fin_cases beta <;>
    simp [BC.sta7, BG.hnnS1,
      BG.hnnS2]

@[simp] theorem g0EUB
    (datum:Thue.StandingDatum) (q:Basis) :
    g0E (BI.uB datum q) =
      BC.uB datum q:=by
  cases q with
  | inl beta =>
      exact g0ES beta
  | inr i =>
      change g0E (BI.a datum i) =
        BC.a3 datum i
      rw [g0EA, toHNN_a]
      rfl

@[simp] theorem g0EVB
    (datum:Thue.StandingDatum) (q:Basis) :
    g0E (BI.vB datum q) =
      BC.vB datum q:=by
  cases q with
  | inl beta =>
      exact g0ES beta
  | inr i =>
      change g0E (BI.b datum i) =
        BC.b3 datum i
      rw [g0EA, toHNN_b]
      rfl

theorem g0EUL
    (datum:Thue.StandingDatum) (w:FreeGroup Basis) :
    g0E (FreeGroup.lift (BI.uB datum) w) =
      BC.uLift datum w:=by
  let f:FreeGroup Basis →* BH.Gam1 :=
    g0E.toMonoidHom.comp
      (FreeGroup.lift (BI.uB datum))
  have hf:f = BC.uLift datum:=by
    apply FreeGroup.ext_hom
    intro q
    simpa [f, BC.uLift] using g0EUB datum q
  exact DFunLike.congr_fun hf w

theorem g0EVL
    (datum:Thue.StandingDatum) (w:FreeGroup Basis) :
    g0E (FreeGroup.lift (BI.vB datum) w) =
      BC.vLift datum w:=by
  let f:FreeGroup Basis →* BH.Gam1 :=
    g0E.toMonoidHom.comp
      (FreeGroup.lift (BI.vB datum))
  have hf:f = BC.vLift datum:=by
    apply FreeGroup.ext_hom
    intro q
    simpa [f, BC.vLift] using g0EVB datum q
  exact DFunLike.congr_fun hf w

theorem ranFFOAI
    (datum:Thue.StandingDatum) (hIV:AssI datum) :
    RanFF datum where
  u_injective:=by
    intro x y hxy
    apply hIV.u_free
    apply g0E.injective
    rw [g0EUL, g0EUL]
    exact hxy

  v_injective:=by
    intro x y hxy
    apply hIV.v_free
    apply g0E.injective
    rw [g0EVL, g0EVL]
    exact hxy

theorem ranFF (datum:Thue.StandingDatum):RanFF datum :=
  ranFFOAI datum (assI datum)

theorem basI (datum:Thue.StandingDatum) :
    BasI datum where
  u_inf_DE:=by
    apply le_antisymm
    · intro x hx
      rcases hx.1 with ⟨w, rfl⟩
      by_cases hw:w = 1
      · subst w
        simp
      · exfalso
        apply uLNMDONO datum hw
        rw [← g0EA, g0EUL]
        exact hx.2
    · exact bot_le
  v_inf_DE:=by
    apply le_antisymm
    · intro x hx
      rcases hx.1 with ⟨w, rfl⟩
      by_cases hw:w = 1
      · subst w
        simp
      · exfalso
        apply vLNMDONO datum hw
        rw [← g0EA, g0EVL]
        exact hx.2
    · exact bot_le

def J3 (beta:Fin 2):Subgroup BH.Gam1 :=
  Subgroup.closure
    ({d3, e3, BC.sta7 beta} :
      Set BH.Gam1)

def staC (beta:Fin 2) :
    Subgroup BH.Gam1 :=
  Subgroup.closure
    ({BC.sta7 beta} :
      Set BH.Gam1)

@[simp] theorem g0ED :
    g0E BI.d = d3:=by
  change toHNN preD = hnnD
  exact toHPD

@[simp] theorem g0EE :
    g0E BI.e = e3:=by
  change toHNN preE = hnnE
  exact toHPE

private theorem g0ESMJOMJ
    (beta:Fin 2) {x:BH.Gam1}
    (hx:x ∈ J3 beta) :
    g0E.symm x ∈ BI.J beta:=by
  let K:Subgroup BH.Gam1 :=
    (BI.J beta).comap g0E.symm.toMonoidHom
  have hle:J3 beta ≤ K:=by
    rw [J3, Subgroup.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · change g0E.symm d3 ∈ BI.J beta
      rw [← g0ED]
      simp only [MulEquiv.symm_apply_apply]
      apply Subgroup.subset_closure
      simp
    · change g0E.symm e3 ∈ BI.J beta
      rw [← g0EE]
      simp only [MulEquiv.symm_apply_apply]
      apply Subgroup.subset_closure
      simp
    · change
        g0E.symm (BC.sta7 beta) ∈
          BI.J beta
      rw [← g0ES]
      simp only [MulEquiv.symm_apply_apply]
      exact BI.staMJ1 beta
  exact hle hx

private theorem g0EMSCOMSC
    (beta:Fin 2) {x:BI.G0}
    (hx:x ∈ BI.staC1 beta) :
    g0E x ∈ staC beta:=by
  let K:Subgroup BI.G0 :=
    (staC beta).comap g0E.toMonoidHom
  have hle:BI.staC1 beta ≤ K:=by
    rw [BI.staC1, Subgroup.closure_le,
      Set.singleton_subset_iff]
    change
      g0E (BI.sta6 beta) ∈ staC beta
    rw [g0ES]
    exact Subgroup.subset_closure (Set.mem_singleton _)
  exact hle hx

theorem staCLU (datum:Thue.StandingDatum) (beta:Fin 2) :
    staC beta ≤ U datum:=by
  rw [staC, Subgroup.closure_le, Set.singleton_subset_iff]
  exact ⟨FreeGroup.of (Sum.inl beta), by
    simp [BC.uLift, BC.uB]⟩

theorem staCLV (datum:Thue.StandingDatum) (beta:Fin 2) :
    staC beta ≤ V datum:=by
  rw [staC, Subgroup.closure_le, Set.singleton_subset_iff]
  exact ⟨FreeGroup.of (Sum.inl beta), by
    simp [BC.vLift, BC.vB]⟩

theorem staCLJ (beta:Fin 2) :
    staC beta ≤ J3 beta:=by
  rw [staC, Subgroup.closure_le, Set.singleton_subset_iff]
  apply Subgroup.subset_closure
  simp

private theorem g0ESMUOMU
    (datum:Thue.StandingDatum) {x:BH.Gam1}
    (hx:x ∈ U datum):g0E.symm x ∈ Uc datum:=by
  rcases hx with ⟨w, rfl⟩
  rw [← g0EUL]
  simp only [g0E.symm_apply_apply]
  change FreeGroup.lift (BI.uB datum) w ∈
    Subgroup.closure (Set.range (BI.uB datum))
  rw [← FreeGroup.range_lift_eq_closure]
  exact ⟨w, rfl⟩

private theorem g0ESMVOMV
    (datum:Thue.StandingDatum) {x:BH.Gam1}
    (hx:x ∈ V datum):g0E.symm x ∈ Vc datum:=by
  rcases hx with ⟨w, rfl⟩
  rw [← g0EVL]
  simp only [g0E.symm_apply_apply]
  change FreeGroup.lift (BI.vB datum) w ∈
    Subgroup.closure (Set.range (BI.vB datum))
  rw [← FreeGroup.range_lift_eq_closure]
  exact ⟨w, rfl⟩

theorem UIJ (datum:Thue.StandingDatum) (beta:Fin 2) :
    U datum ⊓ J3 beta = staC beta:=by
  apply le_antisymm
  · intro x hx
    have hyU:=g0ESMUOMU datum hx.1
    have hyJ:=g0ESMJOMJ beta hx.2
    have hy :
        g0E.symm x ∈ BI.staC1 beta:=by
      rw [← (BLFT.lem2 datum).1 beta |>.1]
      exact ⟨hyU, hyJ⟩
    have hx':=g0EMSCOMSC beta hy
    simpa only [MulEquiv.apply_symm_apply] using hx'
  · intro x hx
    exact ⟨staCLU datum beta hx, staCLJ beta hx⟩

theorem VIJ (datum:Thue.StandingDatum) (beta:Fin 2) :
    V datum ⊓ J3 beta = staC beta:=by
  apply le_antisymm
  · intro x hx
    have hyV:=g0ESMVOMV datum hx.1
    have hyJ:=g0ESMJOMJ beta hx.2
    have hy :
        g0E.symm x ∈ BI.staC1 beta:=by
      rw [← (BLFT.lem2 datum).1 beta |>.2]
      exact ⟨hyV, hyJ⟩
    have hx':=g0EMSCOMSC beta hy
    simpa only [MulEquiv.apply_symm_apply] using hx'
  · intro x hx
    exact ⟨staCLV datum beta hx, staCLJ beta hx⟩

def uS (datum:Thue.StandingDatum) (beta:Fin 2):U datum :=
  ⟨BC.sta7 beta,
    ⟨FreeGroup.of (Sum.inl beta), by
      simp [BC.uLift, BC.uB]⟩⟩

@[simp] theorem cEUS
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (beta:Fin 2) :
    ((cE datum hfree (uS datum beta):V datum) :
        BH.Gam1) =
      BC.sta7 beta:=by
  simpa [uS, BC.uB,
    BC.vB] using
    cEOB datum hfree (Sum.inl beta)

theorem cEMJI
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (beta:Fin 2) (a:U datum) :
    (a:BH.Gam1) ∈ J3 beta ↔
      (cE datum hfree a:BH.Gam1) ∈ J3 beta:=by
  constructor
  · intro haJ
    have haC :
        (a:BH.Gam1) ∈ staC beta:=by
      rw [← UIJ datum beta]
      exact ⟨a.property, haJ⟩
    rcases (Subgroup.mem_closure_singleton.mp haC) with ⟨n, hn⟩
    have ha:a = (uS datum beta) ^ n:=by
      apply Subtype.ext
      exact hn.symm
    rw [ha, map_zpow]
    change
      (cE datum hfree (uS datum beta) :
          BH.Gam1) ^ n ∈ J3 beta
    rw [cEUS]
    apply staCLJ beta
    exact Subgroup.mem_closure_singleton.mpr ⟨n, rfl⟩
  · intro hbJ
    have hbC :
        (cE datum hfree a:BH.Gam1) ∈
          staC beta:=by
      rw [← VIJ datum beta]
      exact ⟨(cE datum hfree a).property, hbJ⟩
    rcases (Subgroup.mem_closure_singleton.mp hbC) with ⟨n, hn⟩
    have ha:a = (uS datum beta) ^ n:=by
      apply (cE datum hfree).injective
      apply Subtype.ext
      rw [map_zpow]
      change
        (cE datum hfree a:BH.Gam1) =
          (cE datum hfree (uS datum beta) :
            BH.Gam1) ^ n
      rw [cEUS]
      exact hn.symm
    rw [ha]
    change
      BC.sta7 beta ^ n ∈ J3 beta
    apply staCLJ beta
    exact Subgroup.mem_closure_singleton.mpr ⟨n, rfl⟩

end

end BIB
end UU
end

-- GroupUndecidability.Borisov.Assertions.CoefficientSigns
section
namespace UU
namespace BCSC

open BH
open BC
open BAI1
open BAI
open BG
open BGF
open BIB
open MHU
open BCS

noncomputable section

abbrev FlaW:=MH1.ReducedWord A0 B0

def posCW (Q:List (Fin 2)) (f r:ℤ):FlaW :=
  if hQ:Q = [] then
    { head:=d ^ f * e ^ r
      toList:=[]
      chain:=List.isChain_nil }
  else
    { head:=d ^ f
      toList:=run Q hQ 1 (e ^ r)
      chain:=runC Q hQ 1 (e ^ r) }

@[simp] theorem posCWS
    (Q:List (Fin 2)) (f r:ℤ) :
    MH1.sig A0 B0 (posCW Q f r) =
      Q.map (fun beta ↦ (beta, (1:ℤˣ))):=by
  by_cases hQ:Q = []
  · simp [posCW, hQ, MH1.sig]
  · simp only [posCW, hQ, ↓reduceDIte,
      MH1.sig]
    unfold run
    rw [List.map_append, List.map_map, List.map_singleton]
    change Q.dropLast.map (fun beta ↦ (beta, (1:ℤˣ))) ++
        [(Q.getLast hQ, (1:ℤˣ))] =
      Q.map (fun beta ↦ (beta, (1:ℤˣ)))
    have hsplit:=congrArg
      (List.map (fun beta ↦ (beta, (1:ℤˣ))))
      (List.dropLast_append_getLast hQ)
    simpa [List.map_append] using hsplit

theorem posCWE
    (Q:List (Fin 2)) (f r:ℤ) :
    MH1.eval A0 B0 phi0 (posCW Q f r) =
      d3 ^ f * pos1 Q * e3 ^ r:=by
  change MH1.eval A0 B0 phi0
      (posCW Q f r) =
    hnnD ^ f * modP Q * hnnE ^ r
  by_cases hQ:Q = []
  · subst Q
    simp [posCW, MH1.eval, map_mul, map_zpow,
      modP, Thue.evaP]
    rfl
  · simp only [posCW, hQ, ↓reduceDIte,
      MH1.eval]
    rw [runE Q hQ 1 (e ^ r), staPO]
    simp [map_zpow, mul_assoc]
    rfl

theorem allPIFS (letters:List (Basis × Bool)) :
    AllP letters ↔ ∀ x ∈ letters, x.2 = true:=by
  induction letters with
  | nil=>simp [AllP]
  | cons x xs ih=>simp [AllP, ih]

theorem facRHOS
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (x:Basis × Bool)
    (lastCoeff:BH.Base) :
    ∃ s ∈ facR rules hne x lastCoeff,
      s.sign = sigU x.2:=by
  let s:=(facR rules hne x lastCoeff).head
    (facRNN rules hne x lastCoeff)
  refine ⟨s, List.head_mem (facRNN rules hne x lastCoeff), ?_⟩
  exact facRHS rules hne x lastCoeff

theorem expTHFS
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (letters:List (Basis × Bool))
    (x:Basis × Bool) (hx:x ∈ letters) :
    ∃ s ∈ expT rules hne letters,
      s.sign = sigU x.2:=by
  induction letters with
  | nil=>simp at hx
  | cons y ys ih =>
      rw [List.mem_cons] at hx
      rw [expT]
      rcases hx with rfl | hx
      · rcases facRHOS rules hne x
          (suf x * nexP ys) with ⟨s, hs, hsign⟩
        exact ⟨s, List.mem_append_left _ hs, hsign⟩
      · rcases ih hx with ⟨s, hs, hsign⟩
        exact ⟨s, List.mem_append_right _ hs, hsign⟩

theorem allPOES
    (rules:Fin 3 → List (Fin 2)) (hne:∀ i, rules i ≠ [])
    (letters:List (Basis × Bool))
    (hreduced:letters.IsChain
      (fun x y ↦ x.1 = y.1 → x.2 = y.2))
    (Q:List (Fin 2))
    (hsignature :
      MH1.sig A0 B0
          (expW rules hne letters hreduced) =
        Q.map (fun beta ↦ (beta, (1:ℤˣ)))) :
    AllP letters:=by
  rw [allPIFS]
  intro x hx
  rcases expTHFS rules hne letters x hx with
    ⟨s, hs, hsSign⟩
  have hpair:(s.color, s.sign) ∈
      MH1.sig A0 B0
        (expW rules hne letters hreduced) :=
    List.mem_map.2 ⟨s, by simpa [expW] using hs, rfl⟩
  rw [hsignature] at hpair
  rcases List.mem_map.1 hpair with ⟨beta, _, hp⟩
  have hsOne:s.sign = 1:=(congrArg Prod.snd hp).symm
  rw [hsSign] at hsOne
  cases hxsign:x.2
  · simp [sigU, hxsign] at hsOne
  · rfl

theorem uAPOCE
    (datum:Thue.StandingDatum) (Q:List (Fin 2)) (f r:ℤ)
    (w:FreeGroup Basis)
    (heval:uLift datum w = d3 ^ f * pos1 Q * e3 ^ r) :
    AllP w.toWord:=by
  have hflat:MH1.eval A0 B0 phi0 (uE datum w) =
      MH1.eval A0 B0 phi0 (posCW Q f r):=by
    rw [uEE, posCWE,
      ← g0EA, g0EUL, heval]
  have hsig:=sigEOEE A0 B0 phi0
    (uE datum w) (posCW Q f r) hflat
  rw [posCWS] at hsig
  exact allPOES datum.F datum.F_nonempty w.toWord
    (FreeGroup.isReduced_toWord (x:=w)) Q (by
      simpa [uE] using hsig)

theorem vAPOCE
    (datum:Thue.StandingDatum) (Q:List (Fin 2)) (f r:ℤ)
    (w:FreeGroup Basis)
    (heval:vLift datum w = d3 ^ f * pos1 Q * e3 ^ r) :
    AllP w.toWord:=by
  have hflat:MH1.eval A0 B0 phi0 (vE datum w) =
      MH1.eval A0 B0 phi0 (posCW Q f r):=by
    rw [vEE, posCWE,
      ← g0EA, g0EVL, heval]
  have hsig:=sigEOEE A0 B0 phi0
    (vE datum w) (posCW Q f r) hflat
  rw [posCWS] at hsig
  exact allPOES datum.E datum.E_nonempty w.toWord
    (FreeGroup.isReduced_toWord (x:=w)) Q (by
      simpa [vE] using hsig)

end

end BCSC
end UU
end

-- GroupUndecidability.Borisov.Mod5.Quotient
section
namespace UU
namespace BMFQ

open BH

noncomputable section

abbrev C5:=Multiplicative (ZMod 5)
abbrev ModFB:=Monoid.CoprodI (fun _:Fin 2 ↦ C5)

def c5G:C5:=Multiplicative.ofAdd 1

def modD:ModFB :=
  Monoid.CoprodI.of (i:=(0:Fin 2)) c5G

def modE:ModFB :=
  Monoid.CoprodI.of (i:=(1:Fin 2)) c5G

def c5I:C5 →* C5 where
  toFun x:=x⁻¹
  map_one':=inv_one
  map_mul' x y:=by simp [mul_comm]

def invFH:ModFB →* ModFB :=
  Monoid.CoprodI.lift fun i ↦
    ((Monoid.CoprodI.of (M:=fun _:Fin 2 ↦ C5) (i:=i)) :
      C5 →* ModFB).comp c5I

@[simp] theorem invFHO (i:Fin 2) (x:C5) :
    invFH (Monoid.CoprodI.of (i:=i) x) =
      Monoid.CoprodI.of (i:=i) x⁻¹:=by
  simp [invFH, c5I]

theorem invFHI (x:ModFB) :
    invFH (invFH x) = x:=by
  induction x using Monoid.CoprodI.induction_on with
  | one=>simp
  | of i x=>simp
  | mul x y hx hy=>simp [hx, hy]

def invF:MulAut ModFB where
  toFun:=invFH
  invFun:=invFH
  left_inv:=invFHI
  right_inv:=invFHI
  map_mul':=map_mul invFH

@[simp] theorem invFMD:invF modD = modD⁻¹:=by
  simp [invF, modD]

@[simp] theorem invFME:invF modE = modE⁻¹:=by
  simp [invF, modE]

def invA:Multiplicative ℤ →* MulAut ModFB where
  toFun n:=invF ^ Multiplicative.toAdd n
  map_one':=by simp
  map_mul' x y:=by simp [zpow_add]

abbrev QuoG :=
  ModFB ⋊[invA] Multiplicative ℤ

def quoB1:ModFB →* QuoG :=
  SemidirectProduct.inl

def quoS:QuoG :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

@[simp] theorem invAO :
    invA (Multiplicative.ofAdd 1) = invF:=by
  simp [invA]

@[simp] theorem quoSMB (x:ModFB) :
    quoS * quoB1 x =
      quoB1 (invF x) * quoS:=by
  apply SemidirectProduct.ext <;> simp [quoS, quoB1]

def basMF:Base →* ModFB :=
  FreeGroup.lift ![modD, modE]

@[simp] theorem baseModFive_d:basMF d = modD:=by
  simp [basMF, d]

@[simp] theorem baseModFive_e:basMF e = modE:=by
  simp [basMF, e]

theorem modDPF:modD ^ 4 = modD⁻¹:=by
  rw [show modD = Monoid.CoprodI.of (i:=(0:Fin 2)) c5G by rfl,
    ← map_pow, ← map_inv]
  apply congrArg (Monoid.CoprodI.of (i:=(0:Fin 2)))
  apply Multiplicative.toAdd.injective
  change (4:ZMod 5) = -1
  decide

theorem modEPF:modE ^ 4 = modE⁻¹:=by
  rw [show modE = Monoid.CoprodI.of (i:=(1:Fin 2)) c5G by rfl,
    ← map_pow, ← map_inv]
  apply congrArg (Monoid.CoprodI.of (i:=(1:Fin 2)))
  apply Multiplicative.toAdd.injective
  change (4:ZMod 5) = -1
  decide

theorem basMFBEIA (x:Base) :
    basMF (beta x) = invF (basMF (alpha x)):=by
  let lhs:Base →* ModFB:=basMF.comp beta
  let rhs:Base →* ModFB :=
    invF.toMonoidHom.comp (basMF.comp alpha)
  have h:lhs = rhs:=by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change modD ^ 4 = invF modD
      rw [modDPF, invFMD]
    · change modE = invF (modE ^ 4)
      rw [map_pow, invFME, inv_pow, modEPF, inv_inv]
  exact DFunLike.congr_fun h x

def basTQ:Base →* QuoG :=
  quoB1.comp basMF

theorem staPR (x:Base) :
    quoS * basTQ (alpha x) =
      basTQ (beta x) * quoS:=by
  change quoS * quoB1 (basMF (alpha x)) =
    quoB1 (basMF (beta x)) * quoS
  rw [quoSMB, basMFBEIA]

private theorem firLC1 (a:A0) :
    quoS * basTQ (a:Base) =
      basTQ (phi0 a:Base) * quoS:=by
  obtain ⟨x, rfl⟩:=inA0.surjective a
  simpa using staPR x

def staOTQ:Sta →* QuoG :=
  HNNExtension.lift basTQ quoS firLC1

@[simp] theorem staOTQO (x:Base) :
    staOTQ (of0 x) = basTQ x:=by
  simp [staOTQ, of0]

@[simp] theorem staOTQS :
    staOTQ s1 = quoS:=by
  simp [staOTQ, s1]

private theorem secLC1 (a:A1) :
    quoS * staOTQ (a:Sta) =
      staOTQ (phi1 a:Sta) * quoS:=by
  obtain ⟨a0, rfl⟩:=inA1.surjective a
  obtain ⟨x, rfl⟩:=inA0.surjective a0
  simpa [staOTQ, of0] using staPR x

def gamQ:Gam1 →* QuoG :=
  HNNExtension.lift staOTQ quoS secLC1

@[simp] theorem gamQO (x:Sta) :
    gamQ (of1 x) = staOTQ x:=by
  simp [gamQ, of1]

@[simp] theorem gamQD :
    gamQ d3 = quoB1 modD:=by
  simp [d3, basTQ, quoB1]

@[simp] theorem gamQE :
    gamQ e3 = quoB1 modE:=by
  simp [e3, basTQ, quoB1]

@[simp] theorem gamQS1 :
    gamQ s1_3 = quoS:=by
  simp [s1_3]

@[simp] theorem gamQS2 :
    gamQ s2_3 = quoS:=by
  simp [gamQ, s2_3]

end

end BMFQ
end UU

end

-- GroupUndecidability.Borisov.Mod5.BaseWords
section
namespace UU
namespace BMFBW

open Monoid
open BH
open BC
open BMFQ

noncomputable section

abbrev Basis:=BC.RulB
abbrev Fac (_:Fin 2):=C5
abbrev BasL:=Σ i:Fin 2, Fac i

def invC:MulAut C5 where
  toFun x:=x⁻¹
  invFun x:=x⁻¹
  left_inv x:=inv_inv x
  right_inv x:=inv_inv x
  map_mul' x y:=by simp [mul_comm]

@[simp] theorem invFPO (n:ℕ) (i:Fin 2) (x:C5) :
    (invF ^ n) (CoprodI.of (M:=Fac) (i:=i) x) =
      CoprodI.of (M:=Fac) (i:=i) ((invC ^ n) x):=by
  induction n generalizing x with
  | zero=>simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      change (invF ^ n)
          (invF (CoprodI.of (M:=Fac) (i:=i) x)) =
        CoprodI.of (M:=Fac) (i:=i) ((invC ^ n) (invC x))
      rw [show invF (CoprodI.of (M:=Fac) (i:=i) x) =
        CoprodI.of (M:=Fac) (i:=i) x⁻¹ by simp [invF]]
      rw [ih (x⁻¹)]
      rfl

def twiL (n:ℕ):BasL → BasL
  | ⟨i, x⟩=>⟨i, (invC ^ n) x⟩

@[simp] theorem twiLF (n:ℕ) (x:BasL) :
    (twiL n x).1 = x.1:=by cases x; rfl

theorem twiLNO (n:ℕ) (x:BasL) (hx:x.2 ≠ 1) :
    (twiL n x).2 ≠ 1:=by
  rcases x with ⟨i, x⟩
  change (invC ^ n) x ≠ 1
  intro h
  apply hx
  apply (invC ^ n).injective
  simpa using h

def letP (letters:List BasL):ModFB :=
  (letters.map fun x=>CoprodI.of (M:=Fac) (i:=x.1) x.2).prod

@[simp] theorem letPC (x:BasL) (xs:List BasL) :
    letP (x :: xs) =
      CoprodI.of (M:=Fac) (i:=x.1) x.2 * letP xs:=by
  simp [letP]

@[simp] theorem letPA (xs ys:List BasL) :
    letP (xs ++ ys) = letP xs * letP ys:=by
  simp [letP, List.map_append]

@[simp] theorem invFPLP (n:ℕ)
    (letters:List BasL) :
    (invF ^ n) (letP letters) =
      letP (letters.map (twiL n)):=by
  induction letters with
  | nil=>simp [letP]
  | cons x xs ih =>
      rcases x with ⟨i, x⟩
      rw [letPC, map_mul, invFPO, ih]
      simp [letP]
      rfl

def staW (rules:Fin 3 → List (Fin 2)):Basis → ℕ
  | .inl _=>1
  | .inr i=>(rules i).length

def basRC:List Basis → ℕ
  | []=>0
  | .inl _ :: rest=>basRC rest
  | .inr _ :: rest=>basRC rest + 1

def rulP1 (rules:Fin 3 → List (Fin 2)) (i:Fin 3) :
    List BasL :=
  [⟨0, c5G ^ (i.val + 1)⟩,
    ⟨1, (invC ^ (rules i).length) (c5G ^ (i.val + 1))⟩]

def basL (rules:Fin 3 → List (Fin 2)):List Basis → List BasL
  | []=>[]
  | .inl _ :: rest =>
      (basL rules rest).map (twiL 1)
  | .inr i :: rest =>
      rulP1 rules i ++
        (basL rules rest).map (twiL (rules i).length)

@[simp] theorem basLL (rules:Fin 3 → List (Fin 2))
    (letters:List Basis) :
    (basL rules letters).length = 2 * basRC letters:=by
  induction letters with
  | nil=>rfl
  | cons q rest ih =>
      cases q with
      | inl beta=>simp [basL, basRC, ih]
      | inr i=>simp [basL, basRC, rulP1, ih, Nat.mul_add]

def quoB (rules:Fin 3 → List (Fin 2)):Basis → QuoG
  | .inl _=>quoS
  | .inr i =>
      quoB1 (modD ^ (i.val + 1)) *
        quoS ^ (rules i).length *
        quoB1 (modE ^ (i.val + 1))

def quoE (rules:Fin 3 → List (Fin 2))
    (letters:List Basis):QuoG :=
  (letters.map (quoB rules)).prod

@[simp] theorem quoSPL (n:ℕ) :
    (quoS ^ n).left = 1:=by
  let g:Multiplicative ℤ:=Multiplicative.ofAdd 1
  have hp:(SemidirectProduct.inr g:QuoG) ^ n =
      SemidirectProduct.inr (g ^ n) :=
    (map_pow (SemidirectProduct.inr:Multiplicative ℤ →* QuoG) g n).symm
  change ((SemidirectProduct.inr g:QuoG) ^ n).left = 1
  rw [hp]
  rfl

@[simp] theorem quoSPR (n:ℕ) :
    (quoS ^ n).right = Multiplicative.ofAdd (n:ℤ):=by
  induction n with
  | zero=>rfl
  | succ n ih =>
      rw [pow_succ, SemidirectProduct.mul_right, ih]
      apply Multiplicative.toAdd.injective
      simp [quoS]

@[simp] theorem quoBL (x:ModFB) :
    (quoB1 x).left = x:=rfl

@[simp] theorem quoBR1 (x:ModFB) :
    (quoB1 x).right = 1:=rfl

@[simp] theorem quoBPR (x:ModFB) (n:ℕ) :
    (quoB1 x ^ n).right = 1:=by
  have hp:(SemidirectProduct.inl x:QuoG) ^ n =
      SemidirectProduct.inl (x ^ n) :=
    (map_pow (SemidirectProduct.inl:ModFB →* QuoG) x n).symm
  change ((SemidirectProduct.inl x:QuoG) ^ n).right = _
  rw [hp]
  rfl

@[simp] theorem invAN (n:ℕ) :
    invA (Multiplicative.ofAdd (n:ℤ)) = invF ^ n:=by
  simp [invA]

@[simp] theorem invFPME (n:ℕ) :
    (invF ^ n) modE =
      CoprodI.of (M:=Fac) (i:=(1:Fin 2))
        ((invC ^ n) c5G):=by
  simp [modE]

@[simp] theorem quoBR
    (rules:Fin 3 → List (Fin 2)) (q:Basis) :
    (quoB rules q).right =
      Multiplicative.ofAdd (staW rules q:ℤ):=by
  cases q with
  | inl beta=>simp [quoB, staW, quoS]
  | inr i =>
      simp only [quoB, SemidirectProduct.mul_right,
        quoBR1, quoSPR,
        one_mul, mul_one, staW]

@[simp] theorem quoBLS
    (rules:Fin 3 → List (Fin 2)) (beta:Fin 2) :
    (quoB rules (.inl beta)).left = 1:=by
  simp [quoB, quoS]

@[simp] theorem quoBLR
    (rules:Fin 3 → List (Fin 2)) (i:Fin 3) :
    (quoB rules (.inr i)).left = letP (rulP1 rules i):=by
  simp only [quoB, SemidirectProduct.mul_left,
    quoBL, quoBR1,
    quoSPL]
  simp [rulP1, letP, invFPME, modD, map_pow]

@[simp] theorem quoEL
    (rules:Fin 3 → List (Fin 2)) (letters:List Basis) :
    (quoE rules letters).left = letP (basL rules letters):=by
  induction letters with
  | nil=>rfl
  | cons q rest ih =>
      cases q with
      | inl beta =>
          change (quoB rules (.inl beta) *
            quoE rules rest).left = _
          rw [SemidirectProduct.mul_left, quoBLS,
            quoBR, ih, one_mul]
          simp only [staW, basL]
          simpa using (invFPLP 1 (basL rules rest))
      | inr i =>
          change (quoB rules (.inr i) *
            quoE rules rest).left = _
          rw [SemidirectProduct.mul_left, quoBLR,
            quoBR, ih]
          simp only [staW, invAN,
            basL, letPA]
          rw [invFPLP]

end

end BMFBW
end UU
end

-- GroupUndecidability.Borisov.Mod5.WordLength
section
namespace UU

open Monoid

namespace CIL

variable {ι:Type*} {M:ι → Type*} [∀ i, Monoid (M i)]
  [DecidableEq ι] [∀ i, DecidableEq (M i)]

private def sinW {i:ι} (m:M i) (hm:m ≠ 1) :
    CoprodI.Word M :=
  CoprodI.Word.cons m CoprodI.Word.empty
    (by simp [CoprodI.Word.fstIdx, CoprodI.Word.empty]) hm

omit [DecidableEq ι] [(i:ι) → DecidableEq (M i)] in
@[simp] private theorem sinWP {i:ι} (m:M i)
    (hm:m ≠ 1) :
    (sinW m hm:CoprodI.Word M).prod = CoprodI.of m:=by
  change CoprodI.of m * 1 = CoprodI.of m
  exact mul_one _

private def twoW {i j:ι} (hij:i ≠ j) (d:M i) (e:M j)
    (hd:d ≠ 1) (he:e ≠ 1):CoprodI.Word M :=
  CoprodI.Word.cons d (sinW e he) (by
    simpa [sinW, CoprodI.Word.fstIdx, CoprodI.Word.empty] using hij.symm) hd

omit [DecidableEq ι] [(i:ι) → DecidableEq (M i)] in
@[simp] private theorem twoWord_prod {i j:ι} (hij:i ≠ j)
    (d:M i) (e:M j) (hd:d ≠ 1) (he:e ≠ 1) :
    (twoW hij d e hd he:CoprodI.Word M).prod =
      CoprodI.of d * CoprodI.of e:=by
  simp [twoW, CoprodI.Word.prod_cons]

theorem norFLMOOLT {i j:ι} (hij:i ≠ j)
    (d:M i) (e:M j) :
    (CoprodI.Word.equiv (CoprodI.of d * CoprodI.of e)).toList.length ≤ 2:=by
  by_cases hd:d = 1
  · subst d
    by_cases he:e = 1
    · subst e
      simp [CoprodI.Word.equiv, CoprodI.Word.empty]
    · have hword :
          CoprodI.Word.equiv (CoprodI.of (1:M i) * CoprodI.of e) =
            sinW e he:=by
        apply CoprodI.Word.equiv.symm.injective
        change _ = (sinW e he).prod
        simp
      rw [hword]
      change 1 ≤ 2
      decide
  · by_cases he:e = 1
    · subst e
      have hword :
          CoprodI.Word.equiv (CoprodI.of d * CoprodI.of (1:M j)) =
            sinW d hd:=by
        apply CoprodI.Word.equiv.symm.injective
        change _ = (sinW d hd).prod
        simp
      rw [hword]
      change 1 ≤ 2
      decide
    · have hword :
          CoprodI.Word.equiv (CoprodI.of d * CoprodI.of e) =
            twoW hij d e hd he:=by
        apply CoprodI.Word.equiv.symm.injective
        change _ = (twoW hij d e hd he).prod
        simp
      rw [hword]
      change 2 ≤ 2
      exact le_rfl

end CIL

namespace BMFWL

open BMFBW
open BMFQ

noncomputable section

private theorem twiLC (n:ℕ) {letters:List BasL}
    (hletters:letters.IsChain fun x y ↦ x.1 ≠ y.1) :
    (letters.map (twiL n)).IsChain fun x y ↦ x.1 ≠ y.1:=by
  rw [List.isChain_map]
  exact hletters.imp fun x y hxy ↦ by simpa using hxy

private theorem c5RPNO (i:Fin 3) :
    BMFQ.c5G ^ (i.val + 1) ≠ 1:=by
  fin_cases i <;> decide

private theorem rulPNO (rules:Fin 3 → List (Fin 2)) (i:Fin 3) :
    ∀ x ∈ rulP1 rules i, x.2 ≠ 1:=by
  intro x hx
  simp only [rulP1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact c5RPNO i
  · exact twiLNO (rules i).length
      ⟨1, BMFQ.c5G ^ (i.val + 1)⟩
      (c5RPNO i)

theorem basLNO (rules:Fin 3 → List (Fin 2))
    (letters:List Basis) :
    ∀ x ∈ basL rules letters, x.2 ≠ 1:=by
  induction letters with
  | nil=>simp [basL]
  | cons q rest ih =>
      cases q with
      | inl beta =>
          simp only [basL, List.mem_map]
          rintro x ⟨y, hy, rfl⟩
          exact twiLNO 1 y (ih y hy)
      | inr i =>
          intro x hx
          rw [basL, List.mem_append] at hx
          rcases hx with hx | hx
          · exact rulPNO rules i x hx
          · rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
            exact twiLNO (rules i).length y (ih y hy)

private theorem basLHF (rules:Fin 3 → List (Fin 2))
    (letters:List Basis) :
    ∀ x ∈ (basL rules letters).head?, x.1 = 0:=by
  induction letters with
  | nil=>simp [basL]
  | cons q rest ih =>
      cases q with
      | inl beta =>
          rw [basL, List.head?_map]
          intro x hx
          rcases Option.mem_map.1 hx with ⟨y, hy, rfl⟩
          simpa using ih y hy
      | inr i=>simp [basL, rulP1]

theorem basLCN (rules:Fin 3 → List (Fin 2))
    (letters:List Basis) :
    (basL rules letters).IsChain fun x y ↦ x.1 ≠ y.1:=by
  induction letters with
  | nil=>simp [basL]
  | cons q rest ih =>
      cases q with
      | inl beta =>
          simpa [basL] using twiLC 1 ih
      | inr i =>
          rw [basL]
          apply List.IsChain.append
          · simp [rulP1]
          · exact twiLC (rules i).length ih
          · intro x hx y hy
            have hxeq :
                (⟨1, (invC ^ (rules i).length)
                  (BMFQ.c5G ^ (i.val + 1))⟩ :
                    BasL) = x:=by
              simpa [rulP1] using hx
            have hx1:x.1 = 1:=by
              rw [← hxeq]
            rw [List.head?_map] at hy
            rcases Option.mem_map.1 hy with ⟨z, hz, rfl⟩
            have hz0:z.1 = 0:=basLHF rules rest z hz
            simp only [twiLF, hx1, hz0]
            decide

def basW (rules:Fin 3 → List (Fin 2))
    (letters:List Basis):CoprodI.Word Fac where
  toList:=basL rules letters
  ne_one:=basLNO rules letters
  chain_ne:=basLCN rules letters

@[simp] theorem basWP (rules:Fin 3 → List (Fin 2))
    (letters:List Basis) :
    (basW rules letters).prod = letP (basL rules letters):=rfl

theorem norFLP (rules:Fin 3 → List (Fin 2))
    (letters:List Basis) :
    CoprodI.Word.equiv (letP (basL rules letters)) =
      basW rules letters:=by
  apply CoprodI.Word.equiv.symm.injective
  rw [Equiv.symm_apply_apply]
  change letP (basL rules letters) =
    (basW rules letters).prod
  exact (basWP rules letters).symm

theorem norFLPL (rules:Fin 3 → List (Fin 2))
    (letters:List Basis) :
    (CoprodI.Word.equiv
      (letP (basL rules letters))).toList.length =
        2 * basRC letters:=by
  rw [norFLP]
  exact basLL rules letters

theorem norFLFZOLT (d e:C5) :
    (CoprodI.Word.equiv
      (CoprodI.of (M:=Fac) (i:=(0:Fin 2)) d *
        CoprodI.of (M:=Fac) (i:=(1:Fin 2)) e)).toList.length ≤ 2 :=
  CIL.norFLMOOLT
    (M:=Fac) (i:=(0:Fin 2)) (j:=(1:Fin 2)) (by decide) d e

end

end BMFWL
end UU
end

-- GroupUndecidability.Borisov.Construction
section
namespace UU
namespace Borisov

private theorem invCEOI {G:Type*} [Group G]
    (a b:G) :
    a⁻¹ * b⁻¹ * a * b = 1 ↔ a * b = b * a:=by
  constructor
  · intro h
    have h':a⁻¹ * b⁻¹ = (a * b)⁻¹ :=
      mul_eq_one_iff_eq_inv.mp (by simpa [mul_assoc] using h)
    have hi:=congrArg Inv.inv h'
    simpa only [mul_inv_rev, inv_inv] using hi.symm
  · intro h
    rw [mul_assoc, mul_assoc, h]
    simp

private theorem comOICEO {G:Type*} [Group G]
    {a b:G} (h:a⁻¹ * b⁻¹ * a * b = 1) :
    Commute a b :=
  (invCEOI a b).mp h

private theorem powMEMPOME {G:Type*} [Group G]
    {a b c:G} (h:a * b = b * c) (n:ℕ) :
    a ^ n * b = b * c ^ n:=by
  induction n with
  | zero=>simp
  | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc, ← pow_succ']

private theorem evaPA {G:Type*} [Group G]
    (s₁ s₂:G) (u v:List (Fin 2)) :
    Thue.evaP s₁ s₂ (u ++ v) =
      Thue.evaP s₁ s₂ u * Thue.evaP s₁ s₂ v:=by
  simp [Thue.evaP]

private theorem evaPC {G:Type*} [Group G]
    (s₁ s₂ c:G) (h₁:Commute s₁ c) (h₂:Commute s₂ c)
    (w:List (Fin 2)) :
    Commute (Thue.evaP s₁ s₂ w) c:=by
  induction w with
  | nil=>simp [Thue.evaP]
  | cons a w ih =>
      change Commute
        ((if a = 0 then s₁ else s₂) * Thue.evaP s₁ s₂ w) c
      apply Commute.mul_left
      · by_cases ha:a = 0 <;> simp [ha, h₁, h₂]
      · exact ih

private theorem dT {G:Type*} [Group G]
    (d s₁ s₂:G)
    (hd:∀ s ∈ ({s₁, s₂}:Set G), d ^ 4 * s = s * d)
    (u:List (Fin 2)) (i:ℕ) :
    d ^ (i * 4 ^ u.length) * Thue.evaP s₁ s₂ u =
      Thue.evaP s₁ s₂ u * d ^ i:=by
  induction u with
  | nil=>simp [Thue.evaP]
  | cons a u ih =>
      have hs:d ^ 4 * (if a = 0 then s₁ else s₂) =
          (if a = 0 then s₁ else s₂) * d:=by
        by_cases ha:a = 0
        · simpa [ha] using hd s₁ (by simp)
        · simpa [ha] using hd s₂ (by simp)
      have hexp:i * 4 ^ (a :: u).length = 4 * (i * 4 ^ u.length):=by
        simp only [List.length_cons, pow_succ]
        ac_rfl
      calc
        d ^ (i * 4 ^ (a :: u).length) *
              Thue.evaP s₁ s₂ (a :: u) =
            (d ^ 4) ^ (i * 4 ^ u.length) *
              ((if a = 0 then s₁ else s₂) *
                Thue.evaP s₁ s₂ u):=by
          rw [hexp, pow_mul]
          rfl
        _ = ((d ^ 4) ^ (i * 4 ^ u.length) *
              (if a = 0 then s₁ else s₂)) *
                Thue.evaP s₁ s₂ u:=by rw [← mul_assoc]
        _ = ((if a = 0 then s₁ else s₂) *
              d ^ (i * 4 ^ u.length)) *
                Thue.evaP s₁ s₂ u:=by
          rw [powMEMPOME hs]
        _ = (if a = 0 then s₁ else s₂) *
              (d ^ (i * 4 ^ u.length) *
                Thue.evaP s₁ s₂ u):=by rw [mul_assoc]
        _ = (if a = 0 then s₁ else s₂) *
              (Thue.evaP s₁ s₂ u * d ^ i):=by rw [ih]
        _ = Thue.evaP s₁ s₂ (a :: u) * d ^ i:=by
          simp only [Thue.evaP, List.map_cons, List.prod_cons, mul_assoc]

private theorem eT {G:Type*} [Group G]
    (e s₁ s₂:G)
    (he:∀ s ∈ ({s₁, s₂}:Set G), e * s = s * e ^ 4)
    (u:List (Fin 2)) (i:ℕ) :
    e ^ i * Thue.evaP s₁ s₂ u =
      Thue.evaP s₁ s₂ u * e ^ (i * 4 ^ u.length):=by
  induction u generalizing i with
  | nil=>simp [Thue.evaP]
  | cons a u ih =>
      have hs:e * (if a = 0 then s₁ else s₂) =
          (if a = 0 then s₁ else s₂) * e ^ 4:=by
        by_cases ha:a = 0
        · simpa [ha] using he s₁ (by simp)
        · simpa [ha] using he s₂ (by simp)
      have hexp:4 * i * 4 ^ u.length = i * 4 ^ (a :: u).length:=by
        simp only [List.length_cons, pow_succ]
        ac_rfl
      calc
        e ^ i * Thue.evaP s₁ s₂ (a :: u) =
            (e ^ i * (if a = 0 then s₁ else s₂)) *
              Thue.evaP s₁ s₂ u:=by
          simp only [Thue.evaP, List.map_cons, List.prod_cons, mul_assoc]
        _ = ((if a = 0 then s₁ else s₂) * (e ^ 4) ^ i) *
              Thue.evaP s₁ s₂ u:=by
          rw [powMEMPOME hs]
        _ = (if a = 0 then s₁ else s₂) *
              (e ^ (4 * i) * Thue.evaP s₁ s₂ u):=by
          rw [pow_mul, mul_assoc]
        _ = (if a = 0 then s₁ else s₂) *
              (Thue.evaP s₁ s₂ u *
                e ^ (4 * i * 4 ^ u.length)):=by rw [ih]
        _ = Thue.evaP s₁ s₂ (a :: u) *
              e ^ (i * 4 ^ (a :: u).length):=by
          rw [hexp]
          simp only [Thue.evaP, List.map_cons, List.prod_cons, mul_assoc]

private theorem comCIOC {G:Type*} [Group G]
    {g x k:G} (hgk:Commute g k) :
    Commute (g * x * g⁻¹) k ↔ Commute x k:=by
  simpa only [hgk.mul_inv_cancel] using
    (Commute.conj_iff (a:=x) (b:=k) g)

private theorem tesCR {G:Type*} [Group G]
    (d e t q:G) (I J:ℕ) (htd:Commute t d) :
    e ^ J * ((d ^ I * q * e ^ J)⁻¹ * t * (d ^ I * q * e ^ J)) *
          (e ^ J)⁻¹ =
      q⁻¹ * t * q:=by
  have hdt:(d ^ I)⁻¹ * t * d ^ I = t :=
    (htd.pow_right I).symm.inv_mul_cancel
  simp [mul_inv_rev, mul_assoc]
  simpa only [mul_assoc] using congrArg (fun x=>x * q) hdt

private theorem tesRCI {G:Type*} [Group G]
    (d e t k q:G) (I J:ℕ) (htd:Commute t d)
    (hke:Commute k e) :
    Commute (q⁻¹ * t * q) k ↔
      Commute ((d ^ I * q * e ^ J)⁻¹ * t * (d ^ I * q * e ^ J)) k:=by
  rw [← tesCR d e t q I J htd]
  exact comCIOC (hke.symm.pow_left J)

private theorem simC {G:Type*} [Group G]
    (c t A B:G) (hAB:c⁻¹ * A * c = B) (htc:Commute t c) :
    B⁻¹ * t * B = c⁻¹ * (A⁻¹ * t * A) * c:=by
  rw [← hAB]
  have hct:c * t * c⁻¹ = t:=htc.symm.mul_inv_cancel
  have hh:=congrArg (fun x=>c⁻¹ * A⁻¹ * x * A * c) hct
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using hh

private theorem simPC {G:Type*} [Group G]
    (c t k A B:G) (hAB:c⁻¹ * A * c = B)
    (htc:Commute t c) (hkc:Commute k c) :
    Commute (A⁻¹ * t * A) k ↔ Commute (B⁻¹ * t * B) k:=by
  have hck:Commute c⁻¹ k:=Commute.inv_left_iff.mpr hkc.symm
  rw [simC c t A B hAB htc]
  simpa only [inv_inv] using
    (comCIOC
      (g:=c⁻¹) (x:=A⁻¹ * t * A) (k:=k) hck).symm

private theorem pacC {G:Type*} [Group G]
    (dI dn en L X R eJ:G) (hd:dI * L = L * dn)
    (he:en * R = R * eJ) :
    dI * (L * X * R) * eJ = L * (dn * X * en) * R:=by
  calc
    dI * (L * X * R) * eJ = (dI * L) * X * (R * eJ):=by
      simp only [mul_assoc]
    _ = (L * dn) * X * (en * R):=by rw [hd, ← he]
    _ = L * (dn * X * en) * R:=by simp only [mul_assoc]

private theorem conC1 {G:Type*} [Group G]
    (c L X Y R:G) (hL:Commute L c) (hR:Commute R c)
    (hXY:c⁻¹ * X * c = Y) :
    c⁻¹ * (L * X * R) * c = L * Y * R:=by
  have hcL:c⁻¹ * L = L * c⁻¹ :=
    (Commute.inv_left_iff.mpr hL.symm).eq
  calc
    c⁻¹ * (L * X * R) * c = (c⁻¹ * L) * X * (R * c):=by
      simp only [mul_assoc]
    _ = (L * c⁻¹) * X * (c * R):=by rw [hcL, hR.eq]
    _ = L * (c⁻¹ * X * c) * R:=by simp only [mul_assoc]
    _ = L * Y * R:=by rw [hXY]

abbrev BorW:=Word 7

def dWord:BorW:=Word.gen1 0
def eWord:BorW:=Word.gen1 1
def s1W:BorW:=Word.gen1 2
def s2W:BorW:=Word.gen1 3
def cWord:BorW:=Word.gen1 4
def tWord:BorW:=Word.gen1 5
def kWord:BorW:=Word.gen1 6

def posW (w:List (Fin 2)):BorW :=
  Word.subP s1W s2W w

def sDR (s:BorW):BorW :=
  Word.relation
    (Word.product [Word.inverse s, Word.pow dWord 4, s])
    dWord

def sER (s:BorW):BorW :=
  Word.relation
    (Word.product [Word.inverse s, eWord, s])
    (Word.pow eWord 4)

def simR
    (datum:Thue.StandingDatum) (i:Fin 3):BorW :=
  let exp:=i.val + 1
  Word.relation
    (Word.product
      [Word.inverse cWord, Word.pow dWord exp,
       posW (datum.F i), Word.pow eWord exp, cWord])
    (Word.product
      [Word.pow dWord exp, posW (datum.E i),
       Word.pow eWord exp])

def pWord (datum:Thue.StandingDatum):BorW :=
  let P:=posW datum.P
  Word.product [Word.inverse P, tWord, P]

def presentation (datum:Thue.StandingDatum):FP 7 14 where
  relator:=![
    sDR s1W,
    sER s1W,
    sDR s2W,
    sER s2W,
    Word.commutator s1W cWord,
    Word.commutator s2W cWord,
    simR datum 0,
    simR datum 1,
    simR datum 2,
    Word.commutator tWord cWord,
    Word.commutator tWord dWord,
    Word.commutator kWord cWord,
    Word.commutator kWord eWord,
    Word.commutator kWord (pWord datum)
  ]

def tesW (Q:List (Fin 2)):BorW :=
  let q:=posW Q
  Word.commutator
    (Word.product [Word.inverse q, tWord, q])
    kWord

private theorem relOR (P:FP n m) (i:Fin m)
    (lhs rhs:Word n) (hi:P.relator i = Word.relation lhs rhs) :
    P.evalWord lhs = P.evalWord rhs:=by
  have h:=P.relator_eq_one i
  rw [hi] at h
  change Word.eval (fun j=>PresentedGroup.of j) (Word.relation lhs rhs) = 1 at h
  exact (Word.evaREOI _ lhs rhs).mp h

@[simp]
private theorem evaPW {G:Type*} [Group G]
    (x:Fin 7 → G) (w:List (Fin 2)) :
    Word.eval x (posW w) = Thue.evaP (x 2) (x 3) w:=by
  simp [posW, Thue.evaP, s1W, s2W]

private abbrev gen (datum:Thue.StandingDatum) (i:Fin 7) :
    (presentation datum).Group :=
  PresentedGroup.of i

private theorem preR (datum:Thue.StandingDatum) (i:Fin 14)
    (lhs rhs:BorW)
    (hi:(presentation datum).relator i = Word.relation lhs rhs) :
    Word.eval (gen datum) lhs = Word.eval (gen datum) rhs:=by
  simpa [FP.evalWord] using
    relOR (presentation datum) i lhs rhs hi

private theorem dLR (datum:Thue.StandingDatum) :
    let d:=gen datum 0
    let s₁:=gen datum 2
    let s₂:=gen datum 3
    d ^ 4 * s₁ = s₁ * d ∧ d ^ 4 * s₂ = s₂ * d:=by
  dsimp only
  have h₁:=preR datum 0
    (Word.product [Word.inverse s1W, Word.pow dWord 4, s1W]) dWord
    (by simp [presentation, sDR])
  have h₂:=preR datum 2
    (Word.product [Word.inverse s2W, Word.pow dWord 4, s2W]) dWord
    (by simp [presentation, sDR])
  have h₁':(gen datum 2)⁻¹ * (gen datum 0) ^ 4 * gen datum 2 = gen datum 0:=by
    simpa [dWord, s1W, mul_assoc] using h₁
  have h₂':(gen datum 3)⁻¹ * (gen datum 0) ^ 4 * gen datum 3 = gen datum 0:=by
    simpa [dWord, s2W, mul_assoc] using h₂
  constructor
  · calc
      (gen datum 0) ^ 4 * gen datum 2 =
          gen datum 2 * ((gen datum 2)⁻¹ * (gen datum 0) ^ 4 * gen datum 2):=by
            simp [mul_assoc]
      _ = gen datum 2 * gen datum 0:=by rw [h₁']
  · calc
      (gen datum 0) ^ 4 * gen datum 3 =
          gen datum 3 * ((gen datum 3)⁻¹ * (gen datum 0) ^ 4 * gen datum 3):=by
            simp [mul_assoc]
      _ = gen datum 3 * gen datum 0:=by rw [h₂']

private theorem eLR (datum:Thue.StandingDatum) :
    let e:=gen datum 1
    let s₁:=gen datum 2
    let s₂:=gen datum 3
    e * s₁ = s₁ * e ^ 4 ∧ e * s₂ = s₂ * e ^ 4:=by
  dsimp only
  have h₁:=preR datum 1
    (Word.product [Word.inverse s1W, eWord, s1W]) (Word.pow eWord 4)
    (by simp [presentation, sER])
  have h₂:=preR datum 3
    (Word.product [Word.inverse s2W, eWord, s2W]) (Word.pow eWord 4)
    (by simp [presentation, sER])
  have h₁':(gen datum 2)⁻¹ * gen datum 1 * gen datum 2 =
      (gen datum 1) ^ 4:=by
    simpa [eWord, s1W, mul_assoc] using h₁
  have h₂':(gen datum 3)⁻¹ * gen datum 1 * gen datum 3 =
      (gen datum 1) ^ 4:=by
    simpa [eWord, s2W, mul_assoc] using h₂
  constructor
  · calc
      gen datum 1 * gen datum 2 =
          gen datum 2 * ((gen datum 2)⁻¹ * gen datum 1 * gen datum 2):=by
            simp [mul_assoc]
      _ = gen datum 2 * (gen datum 1) ^ 4:=by rw [h₁']
  · calc
      gen datum 1 * gen datum 3 =
          gen datum 3 * ((gen datum 3)⁻¹ * gen datum 1 * gen datum 3):=by
            simp [mul_assoc]
      _ = gen datum 3 * (gen datum 1) ^ 4:=by rw [h₂']

private theorem preREO (datum:Thue.StandingDatum)
    (i:Fin 14) :
    Word.eval (gen datum) ((presentation datum).relator i) = 1:=by
  simpa [FP.evalWord] using (presentation datum).relator_eq_one i

private theorem cLR (datum:Thue.StandingDatum) :
    Commute (gen datum 2) (gen datum 4) ∧
      Commute (gen datum 3) (gen datum 4):=by
  have h₁:=preREO datum 4
  have h₂:=preREO datum 5
  have hr₁:(presentation datum).relator 4 =
      Word.commutator s1W cWord:=by simp [presentation]
  have hr₂:(presentation datum).relator 5 =
      Word.commutator s2W cWord:=by simp [presentation]
  rw [hr₁] at h₁
  rw [hr₂] at h₂
  have h₁':(gen datum 2)⁻¹ * (gen datum 4)⁻¹ *
      gen datum 2 * gen datum 4 = 1:=by
    simpa only [Word.evaC, s1W, cWord,
      Word.evaG, ← mul_assoc] using h₁
  have h₂':(gen datum 3)⁻¹ * (gen datum 4)⁻¹ *
      gen datum 3 * gen datum 4 = 1:=by
    simpa only [Word.evaC, s2W, cWord,
      Word.evaG, ← mul_assoc] using h₂
  exact ⟨comOICEO h₁',
    comOICEO h₂'⟩

private theorem fixC (datum:Thue.StandingDatum) :
    Commute (gen datum 5) (gen datum 4) ∧
    Commute (gen datum 5) (gen datum 0) ∧
    Commute (gen datum 6) (gen datum 4) ∧
    Commute (gen datum 6) (gen datum 1):=by
  have htc:=preREO datum 9
  have htd:=preREO datum 10
  have hkc:=preREO datum 11
  have hke:=preREO datum 12
  simp only [presentation] at htc htd hkc hke
  simp only [tWord, cWord, dWord, kWord, eWord] at htc htd hkc hke
  exact ⟨comOICEO htc,
    comOICEO htd,
    comOICEO hkc,
    comOICEO hke⟩

private theorem simRS (datum:Thue.StandingDatum)
    (i:Fin 3) :
    let exp:=i.val + 1
    let d:=gen datum 0
    let e:=gen datum 1
    let s₁:=gen datum 2
    let s₂:=gen datum 3
    let c:=gen datum 4
    c⁻¹ * d ^ exp * Thue.evaP s₁ s₂ (datum.F i) *
        e ^ exp * c =
      d ^ exp * Thue.evaP s₁ s₂ (datum.E i) *
        e ^ exp:=by
  dsimp only
  fin_cases i
  · have h:=preR datum 6
      (Word.product [Word.inverse cWord, Word.pow dWord 1,
        posW (datum.F 0), Word.pow eWord 1, cWord])
      (Word.product [Word.pow dWord 1, posW (datum.E 0),
        Word.pow eWord 1])
      (by simp [presentation, simR])
    simpa [dWord, eWord, cWord, mul_assoc] using h
  · have h:=preR datum 7
      (Word.product [Word.inverse cWord, Word.pow dWord 2,
        posW (datum.F 1), Word.pow eWord 2, cWord])
      (Word.product [Word.pow dWord 2, posW (datum.E 1),
        Word.pow eWord 2])
      (by simp [presentation, simR])
    simpa [dWord, eWord, cWord, mul_assoc] using h
  · have h:=preR datum 8
      (Word.product [Word.inverse cWord, Word.pow dWord 3,
        posW (datum.F 2), Word.pow eWord 3, cWord])
      (Word.product [Word.pow dWord 3, posW (datum.E 2),
        Word.pow eWord 3])
      (by simp [presentation, simR])
    simpa [dWord, eWord, cWord, mul_assoc] using h

private theorem tarC (datum:Thue.StandingDatum) :
    Commute
      ((Thue.evaP (gen datum 2) (gen datum 3) datum.P)⁻¹ *
        gen datum 5 * Thue.evaP (gen datum 2) (gen datum 3) datum.P)
      (gen datum 6):=by
  have h:=preREO datum 13
  have hr:(presentation datum).relator 13 =
      Word.commutator kWord (pWord datum):=by simp [presentation]
  rw [hr] at h
  have h':(gen datum 6)⁻¹ *
      (Word.eval (gen datum) (pWord datum))⁻¹ * gen datum 6 *
      Word.eval (gen datum) (pWord datum) = 1:=by
    simpa only [Word.evaC, kWord, Word.evaG,
      ← mul_assoc] using h
  have hc:=(comOICEO h').symm
  simpa [pWord, tWord, mul_assoc] using hc

private def tesC (datum:Thue.StandingDatum)
    (Q:List (Fin 2)):Prop :=
  Commute
    ((Thue.evaP (gen datum 2) (gen datum 3) Q)⁻¹ *
      gen datum 5 * Thue.evaP (gen datum 2) (gen datum 3) Q)
    (gen datum 6)

private theorem rulPTC (datum:Thue.StandingDatum)
    (l r:List (Fin 2)) (i:Fin 3) :
    tesC datum (l ++ datum.F i ++ r) ↔
      tesC datum (l ++ datum.E i ++ r):=by
  let d:=gen datum 0
  let e:=gen datum 1
  let s₁:=gen datum 2
  let s₂:=gen datum 3
  let c:=gen datum 4
  let t:=gen datum 5
  let k:=gen datum 6
  let exp:=i.val + 1
  let L:=Thue.evaP s₁ s₂ l
  let R:=Thue.evaP s₁ s₂ r
  let F:=Thue.evaP s₁ s₂ (datum.F i)
  let E:=Thue.evaP s₁ s₂ (datum.E i)
  let qF:=L * F * R
  let qE:=L * E * R
  let I:=exp * 4 ^ l.length
  let J:=exp * 4 ^ r.length
  obtain ⟨hd₁, hd₂⟩:=dLR datum
  obtain ⟨he₁, he₂⟩:=eLR datum
  obtain ⟨hc₁, hc₂⟩:=cLR datum
  obtain ⟨htc, htd, hkc, hke⟩:=fixC datum
  have hd:∀ s ∈ ({s₁, s₂}:Set (presentation datum).Group),
      d ^ 4 * s = s * d:=by
    intro s hs
    rcases hs with (rfl | hs)
    · exact hd₁
    · simpa only [Set.mem_singleton_iff] using hs ▸ hd₂
  have he:∀ s ∈ ({s₁, s₂}:Set (presentation datum).Group),
      e * s = s * e ^ 4:=by
    intro s hs
    rcases hs with (rfl | hs)
    · exact he₁
    · simpa only [Set.mem_singleton_iff] using hs ▸ he₂
  have hDL:d ^ I * L = L * d ^ exp :=
    dT d s₁ s₂ hd l exp
  have hER:e ^ exp * R = R * e ^ J :=
    eT e s₁ s₂ he r exp
  have hpackF:d ^ I * qF * e ^ J =
      L * (d ^ exp * F * e ^ exp) * R :=
    pacC (d ^ I) (d ^ exp) (e ^ exp)
      L F R (e ^ J) hDL hER
  have hpackE:d ^ I * qE * e ^ J =
      L * (d ^ exp * E * e ^ exp) * R :=
    pacC (d ^ I) (d ^ exp) (e ^ exp)
      L E R (e ^ J) hDL hER
  have hsim:c⁻¹ * (d ^ exp * F * e ^ exp) * c =
      d ^ exp * E * e ^ exp:=by
    simpa [exp, d, e, s₁, s₂, c, F, E, mul_assoc] using
      simRS datum i
  have hAB:c⁻¹ * (d ^ I * qF * e ^ J) * c = d ^ I * qE * e ^ J:=by
    rw [hpackF, hpackE]
    exact conC1 c L
      (d ^ exp * F * e ^ exp)
      (d ^ exp * E * e ^ exp) R
      (evaPC s₁ s₂ c hc₁ hc₂ l)
      (evaPC s₁ s₂ c hc₁ hc₂ r) hsim
  have hqF:Thue.evaP s₁ s₂ (l ++ datum.F i ++ r) = qF:=by
    simp [qF, L, F, R, evaPA, mul_assoc]
  have hqE:Thue.evaP s₁ s₂ (l ++ datum.E i ++ r) = qE:=by
    simp [qE, L, E, R, evaPA, mul_assoc]
  change Commute
      ((Thue.evaP s₁ s₂ (l ++ datum.F i ++ r))⁻¹ * t *
        Thue.evaP s₁ s₂ (l ++ datum.F i ++ r)) k ↔
    Commute
      ((Thue.evaP s₁ s₂ (l ++ datum.E i ++ r))⁻¹ * t *
        Thue.evaP s₁ s₂ (l ++ datum.E i ++ r)) k
  rw [hqF, hqE]
  rw [tesRCI d e t k qF I J htd hke,
    tesRCI d e t k qE I J htd hke]
  exact simPC c t k
    (d ^ I * qF * e ^ J) (d ^ I * qE * e ^ J) hAB htc hkc

private theorem thuSPTC (datum:Thue.StandingDatum)
    {u v:List (Fin 2)}
    (h:ThuS1 (Thue.sysO datum.F datum.E) u v) :
    tesC datum u ↔ tesC datum v:=by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, huv⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rulPTC datum l r i
  · exact (rulPTC datum l r i).symm

private theorem thuEPTC (datum:Thue.StandingDatum)
    {u v:List (Fin 2)}
    (h:ThuE (Thue.sysO datum.F datum.E) u v) :
    tesC datum u ↔ tesC datum v:=by
  induction h with
  | refl=>rfl
  | tail _ hstep ih=>exact ih.trans (thuSPTC datum hstep)

theorem criF
    (datum:Thue.StandingDatum) (Q:List (Fin 2)) :
    ThuE (Thue.sysO datum.F datum.E) Q datum.P →
      (presentation datum).wordProblem (tesW Q):=by
  intro hQP
  have hcomm:tesC datum Q :=
    (thuEPTC datum hQP).mpr (tarC datum)
  let q:=Thue.evaP (gen datum 2) (gen datum 3) Q
  let a:=q⁻¹ * gen datum 5 * q
  have hcomm':Commute a (gen datum 6):=by
    simpa [tesC, q, a] using hcomm
  have hone:a⁻¹ * (gen datum 6)⁻¹ * a * gen datum 6 = 1 :=
    (invCEOI a (gen datum 6)).mpr hcomm'
  rw [(presentation datum).worPIEWEO]
  change Word.eval (gen datum) (tesW Q) = 1
  simpa [tesW, tWord, kWord, q, a, mul_assoc] using hone

end Borisov
end UU
end

-- GroupUndecidability.Borisov.Model.ConverseCore
section
namespace UU
namespace BDCB

open HH

variable {G:Type*} [Group G]

private theorem invCEOIC (a b:G) :
    a⁻¹ * b⁻¹ * a * b = 1 ↔ Commute a b:=by
  simpa only [commutatorElement_def, inv_inv, Commute.inv_inv_iff] using
    (commutatorElement_eq_one_iff_commute (g₁:=a⁻¹) (g₂:=b⁻¹))

theorem lasTSFDC
    (A C:Subgroup G) (P Q:G)
    (hcomm:Commute
      (cenO
        (genW (A.map (cenO C)) (conS C P))
        (conS C Q))
      (cenS
        (genW (A.map (cenO C)) (conS C P)))) :
    ∃ c:C, ∃ a:A, P = (c:G) * Q * (a:G):=by
  let K:Subgroup (CenH G C) :=
    genW (A.map (cenO C)) (conS C P)
  have hmem:conS C Q ∈ K :=
    (cenOCSI K (conS C Q)).mp (by
      simpa [K] using hcomm)
  exact conSMGWIDC A C P Q hmem

theorem lasTSFDCOC
    (A C:Subgroup G) (P Q:G)
    (hcommutator :
      (cenO
          (genW (A.map (cenO C)) (conS C P))
          (conS C Q))⁻¹ *
        (cenS
          (genW (A.map (cenO C)) (conS C P)))⁻¹ *
        cenO
          (genW (A.map (cenO C)) (conS C P))
          (conS C Q) *
        cenS
          (genW (A.map (cenO C)) (conS C P)) = 1) :
    ∃ c:C, ∃ a:A, P = (c:G) * Q * (a:G):=by
  apply lasTSFDC A C P Q
  exact (invCEOIC _ _).mp hcommutator

end BDCB
end UU

namespace UU
namespace BCC

open HH
open BC
open BCNF
open BDCB

noncomputable section

abbrev TSt (datum:Thue.StandingDatum) (hfree:RanFF datum) :=
  CenH (Gam datum hfree) (CD datum hfree)

def toT (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    Gam datum hfree →* TSt datum hfree :=
  cenO (CD datum hfree)

def tL (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    TSt datum hfree :=
  cenS (CD datum hfree)

def conT (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (w:List (Fin 2)):TSt datum hfree :=
  conS (CD datum hfree) (pos2 datum hfree w)

def KSu (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    Subgroup (TSt datum hfree) :=
  genW
    ((CE datum hfree).map (toT datum hfree))
    (conT datum hfree datum.P)

abbrev FinS (datum:Thue.StandingDatum) (hfree:RanFF datum) :=
  CenH (TSt datum hfree) (KSu datum hfree)

def toFS (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    TSt datum hfree →* FinS datum hfree :=
  cenO (KSu datum hfree)

def finCT (datum:Thue.StandingDatum)
    (hfree:RanFF datum) (w:List (Fin 2)) :
    FinS datum hfree :=
  toFS datum hfree (conT datum hfree w)

def kL (datum:Thue.StandingDatum) (hfree:RanFF datum) :
    FinS datum hfree :=
  cenS (KSu datum hfree)

theorem thuEOCF
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hinter:BasI datum)
    (hlemma4:BorL datum hfree)
    (Q:List (Fin 2))
    (hfactor:∃ l:CD datum hfree, ∃ r:CE datum hfree,
      pos2 datum hfree datum.P =
        (l:Gam datum hfree) * pos2 datum hfree Q *
          (r:Gam datum hfree)) :
    ThuE (Thue.sysO datum.F datum.E) Q datum.P:=by
  rcases hfactor with ⟨l, r, hfactor⟩
  rcases exiLCOMC datum hfree hinter l.property with
    ⟨L, hL⟩
  rcases exiRCOMC datum hfree hinter r.property with
    ⟨R, hR⟩
  apply hlemma4 datum.P Q L R
  apply (equIF _ _ _ _).mpr
  simpa [hL, hR] using hfactor

theorem modTEOITE
    (datum:Thue.StandingDatum) (hfree:RanFF datum)
    (hinter:BasI datum)
    (hlemma4:BorL datum hfree)
    (Q:List (Fin 2))
    (htest :
      (finCT datum hfree Q)⁻¹ *
          (kL datum hfree)⁻¹ *
          finCT datum hfree Q * kL datum hfree = 1) :
    ThuE (Thue.sysO datum.F datum.E) Q datum.P:=by
  apply thuEOCF datum hfree hinter hlemma4 Q
  exact lasTSFDCOC
    (CE datum hfree) (CD datum hfree)
    (pos2 datum hfree datum.P) (pos2 datum hfree Q) (by
      change
        (cenO (KSu datum hfree)
          (conS (CD datum hfree)
            (pos2 datum hfree Q)))⁻¹ *
          (cenS (KSu datum hfree))⁻¹ *
          cenO (KSu datum hfree)
            (conS (CD datum hfree)
              (pos2 datum hfree Q)) *
          cenS (KSu datum hfree) = 1 at htest
      exact htest)

end

end BCC
end UU
end

-- GroupUndecidability.Borisov.Model.FinalModel
section
namespace UU
namespace BFM

open BC
open BCNF
open BCC
open BH
open HH

noncomputable section

variable (datum:Thue.StandingDatum) (hfree:RanFF datum)

def cSTF:Gam datum hfree →* FinS datum hfree :=
  (toFS datum hfree).comp (toT datum hfree)

def modD1:FinS datum hfree :=
  cSTF datum hfree (of3 datum hfree d3)

def modE1:FinS datum hfree :=
  cSTF datum hfree (of3 datum hfree e3)

def modS1:FinS datum hfree :=
  cSTF datum hfree (of3 datum hfree s1_3)

def modS:FinS datum hfree :=
  cSTF datum hfree (of3 datum hfree s2_3)

def modC:FinS datum hfree :=
  cSTF datum hfree (c datum hfree)

def modT:FinS datum hfree :=
  toFS datum hfree (tL datum hfree)

def modK:FinS datum hfree :=
  kL datum hfree

def modG:Fin 7 → FinS datum hfree :=
  ![modD1 datum hfree, modE1 datum hfree,
    modS1 datum hfree, modS datum hfree,
    modC datum hfree, modT datum hfree, modK datum hfree]

@[simp] theorem eval_dWord :
    Word.eval (modG datum hfree) Borisov.dWord = modD1 datum hfree:=by
  simp [Borisov.dWord, modG]

@[simp] theorem eval_eWord :
    Word.eval (modG datum hfree) Borisov.eWord = modE1 datum hfree:=by
  simp [Borisov.eWord, modG]

@[simp] theorem evaS1 :
    Word.eval (modG datum hfree) Borisov.s1W = modS1 datum hfree:=by
  simp [Borisov.s1W, modG]

@[simp] theorem evaS2 :
    Word.eval (modG datum hfree) Borisov.s2W = modS datum hfree:=by
  simp [Borisov.s2W, modG]

@[simp] theorem eval_cWord :
    Word.eval (modG datum hfree) Borisov.cWord = modC datum hfree:=by
  simp [Borisov.cWord, modG]

@[simp] theorem evaTW1 :
    Word.eval (modG datum hfree) Borisov.tWord = modT datum hfree:=by
  simp [Borisov.tWord, modG]

@[simp] theorem evaKW :
    Word.eval (modG datum hfree) Borisov.kWord = modK datum hfree:=by
  simp [Borisov.kWord, modG]

@[simp] theorem evaPW (w:List (Fin 2)) :
    Word.eval (modG datum hfree) (Borisov.posW w) =
      cSTF datum hfree (pos2 datum hfree w):=by
  simp only [Borisov.posW, Word.evaSP,
    evaS1, evaS2]
  change
    (w.map fun i=>if i = 0 then modS1 datum hfree else modS datum hfree).prod =
      cSTF datum hfree
        (of3 datum hfree
          ((w.map fun i=>if i = 0 then s1_3 else s2_3).prod))
  induction w with
  | nil=>simp
  | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [ih]
      fin_cases i <;> rfl

private theorem invCEO {G:Type*} [Group G]
    {a b:G} (h:Commute a b):a⁻¹ * b⁻¹ * a * b = 1:=by
  rw [mul_assoc, mul_assoc, h.eq]
  simp

private theorem modDFMS1 :
    modD1 datum hfree ^ 4 * modS1 datum hfree =
      modS1 datum hfree * modD1 datum hfree:=by
  simpa [modD1, modS1, map_mul, map_pow] using
    congrArg (cSTF datum hfree)
      (congrArg (of3 datum hfree) gamDFMS)

private theorem modEMS1 :
    modE1 datum hfree * modS1 datum hfree =
      modS1 datum hfree * modE1 datum hfree ^ 4:=by
  simpa [modE1, modS1, map_mul, map_pow] using
    congrArg (cSTF datum hfree)
      (congrArg (of3 datum hfree) gamEMS)

private theorem modDFMS :
    modD1 datum hfree ^ 4 * modS datum hfree =
      modS datum hfree * modD1 datum hfree:=by
  simpa [modD1, modS, map_mul, map_pow] using
    congrArg (cSTF datum hfree)
      (congrArg (of3 datum hfree) gamDFMS1)

private theorem modEMS :
    modE1 datum hfree * modS datum hfree =
      modS datum hfree * modE1 datum hfree ^ 4:=by
  simpa [modE1, modS, map_mul, map_pow] using
    congrArg (cSTF datum hfree)
      (congrArg (of3 datum hfree) gamEMS1)

private theorem conOT {G:Type*} [Group G]
    (d s:G) (h:d ^ 4 * s = s * d) :
    s⁻¹ * d ^ 4 * s = d:=by
  calc
    s⁻¹ * d ^ 4 * s = s⁻¹ * (d ^ 4 * s):=by simp [mul_assoc]
    _ = s⁻¹ * (s * d):=by rw [h]
    _ = d:=by simp

private theorem conEOT {G:Type*} [Group G]
    (e s:G) (h:e * s = s * e ^ 4) :
    s⁻¹ * e * s = e ^ 4:=by
  calc
    s⁻¹ * e * s = s⁻¹ * (e * s):=by simp [mul_assoc]
    _ = s⁻¹ * (s * e ^ 4):=by rw [h]
    _ = e ^ 4:=by simp

private theorem modCCS :
    Commute (modS1 datum hfree) (modC datum hfree) :=
  (cCS datum hfree 0).map (cSTF datum hfree)

private theorem modCCS1 :
    Commute (modS datum hfree) (modC datum hfree) :=
  (cCS datum hfree 1).map (cSTF datum hfree)

private theorem modCS (i:Fin 3) :
    (modC datum hfree)⁻¹ *
        modD1 datum hfree ^ (i.val + 1) *
        Word.eval (modG datum hfree)
          (Borisov.posW (datum.F i)) *
        modE1 datum hfree ^ (i.val + 1) * modC datum hfree =
      modD1 datum hfree ^ (i.val + 1) *
        Word.eval (modG datum hfree)
          (Borisov.posW (datum.E i)) *
        modE1 datum hfree ^ (i.val + 1):=by
  have h:=congrArg (cSTF datum hfree)
    (cS datum hfree i)
  rw [evaPW, evaPW]
  simpa [a3, b3, pos2, modC, modD1, modE1,
    cSTF, map_mul, map_inv, map_pow, mul_assoc] using h

private theorem modTCC :
    Commute (modT datum hfree) (modC datum hfree):=by
  have hc:c datum hfree ∈ CD datum hfree :=
    Subgroup.subset_closure (by simp)
  have h:=(cenOCSI
    (CD datum hfree) (c datum hfree)).2 hc
  exact h.symm.map (toFS datum hfree)

private theorem modTCD :
    Commute (modT datum hfree) (modD1 datum hfree):=by
  have hd:of3 datum hfree d3 ∈ CD datum hfree :=
    Subgroup.subset_closure (by simp)
  have h:=(cenOCSI
    (CD datum hfree) (of3 datum hfree d3)).2 hd
  exact h.symm.map (toFS datum hfree)

private theorem mapCMK {x:Gam datum hfree}
    (hx:x ∈ CE datum hfree) :
    toT datum hfree x ∈ KSu datum hfree:=by
  apply Subgroup.subset_closure
  exact Or.inl ⟨x, hx, rfl⟩

private theorem modKCC :
    Commute (modK datum hfree) (modC datum hfree):=by
  have hc:c datum hfree ∈ CE datum hfree :=
    Subgroup.subset_closure (by simp)
  have hmem:=mapCMK datum hfree hc
  exact ((cenOCSI
    (KSu datum hfree) (toT datum hfree (c datum hfree))).2 hmem).symm

private theorem modKCE :
    Commute (modK datum hfree) (modE1 datum hfree):=by
  have he:of3 datum hfree e3 ∈ CE datum hfree :=
    Subgroup.subset_closure (by simp)
  have hmem:=mapCMK datum hfree he
  exact ((cenOCSI
    (KSu datum hfree)
      (toT datum hfree (of3 datum hfree e3))).2 hmem).symm

private theorem modKCP :
    Commute (modK datum hfree)
      (finCT datum hfree datum.P):=by
  have hmem:conT datum hfree datum.P ∈ KSu datum hfree:=by
    apply Subgroup.subset_closure
    exact Or.inr rfl
  exact ((cenOCSI
    (KSu datum hfree) (conT datum hfree datum.P)).2 hmem).symm

set_option maxHeartbeats 900000 in
private theorem model_relators :
    ∀ r ∈ (Borisov.presentation datum).relS,
      FreeGroup.lift (modG datum hfree) r = 1:=by
  rintro r ⟨i, rfl⟩
  change Word.eval (modG datum hfree)
    ((Borisov.presentation datum).relator i) = 1
  fin_cases i
  · change Word.eval (modG datum hfree)
      (Borisov.sDR Borisov.s1W) = 1
    rw [Borisov.sDR, Word.evaREOI]
    simpa [mul_assoc] using
      conOT _ _ (modDFMS1 datum hfree)
  · change Word.eval (modG datum hfree)
      (Borisov.sER Borisov.s1W) = 1
    rw [Borisov.sER, Word.evaREOI]
    simpa [mul_assoc] using
      conEOT _ _ (modEMS1 datum hfree)
  · change Word.eval (modG datum hfree)
      (Borisov.sDR Borisov.s2W) = 1
    rw [Borisov.sDR, Word.evaREOI]
    simpa [mul_assoc] using
      conOT _ _ (modDFMS datum hfree)
  · change Word.eval (modG datum hfree)
      (Borisov.sER Borisov.s2W) = 1
    rw [Borisov.sER, Word.evaREOI]
    simpa [mul_assoc] using
      conEOT _ _ (modEMS datum hfree)
  · change Word.eval (modG datum hfree)
      (Word.commutator Borisov.s1W Borisov.cWord) = 1
    simp only [Word.evaC]
    exact invCEO (modCCS datum hfree)
  · change Word.eval (modG datum hfree)
      (Word.commutator Borisov.s2W Borisov.cWord) = 1
    simp only [Word.evaC]
    exact invCEO (modCCS1 datum hfree)
  · change Word.eval (modG datum hfree)
      (Borisov.simR datum 0) = 1
    rw [Borisov.simR, Word.evaREOI]
    simpa [mul_assoc] using modCS datum hfree 0
  · change Word.eval (modG datum hfree)
      (Borisov.simR datum 1) = 1
    rw [Borisov.simR, Word.evaREOI]
    simpa [mul_assoc] using modCS datum hfree 1
  · change Word.eval (modG datum hfree)
      (Borisov.simR datum 2) = 1
    rw [Borisov.simR, Word.evaREOI]
    simpa [mul_assoc] using modCS datum hfree 2
  · change Word.eval (modG datum hfree)
      (Word.commutator Borisov.tWord Borisov.cWord) = 1
    simp only [Word.evaC]
    exact invCEO (modTCC datum hfree)
  · change Word.eval (modG datum hfree)
      (Word.commutator Borisov.tWord Borisov.dWord) = 1
    simp only [Word.evaC]
    exact invCEO (modTCD datum hfree)
  · change Word.eval (modG datum hfree)
      (Word.commutator Borisov.kWord Borisov.cWord) = 1
    simp only [Word.evaC]
    exact invCEO (modKCC datum hfree)
  · change Word.eval (modG datum hfree)
      (Word.commutator Borisov.kWord Borisov.eWord) = 1
    simp only [Word.evaC]
    exact invCEO (modKCE datum hfree)
  · change Word.eval (modG datum hfree)
      (Word.commutator Borisov.kWord (Borisov.pWord datum)) = 1
    simp only [Word.evaC]
    have hp:Word.eval (modG datum hfree) (Borisov.pWord datum) =
        finCT datum hfree datum.P:=by
      rw [Borisov.pWord, Word.evaP1]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Word.evaI, evaPW, evaTW1, mul_one]
      simp only [MonoidHom.coe_comp, Function.comp_apply, modT, finCT, conT, conS,
        cenO, toT, tL, cSTF, map_mul, map_inv,
        mul_assoc]
    simpa [hp] using invCEO (modKCP datum hfree)

def toFM:(Borisov.presentation datum).Group →* FinS datum hfree :=
  PresentedGroup.toGroup (model_relators datum hfree)

@[simp] theorem toFMO (i:Fin 7) :
    toFM datum hfree (PresentedGroup.of i) = modG datum hfree i:=by
  simp [toFM]

theorem toFMEW (w:Borisov.BorW) :
    toFM datum hfree ((Borisov.presentation datum).evalWord w) =
      Word.eval (modG datum hfree) w:=by
  rw [FP.evalWord, Word.mapE1]
  apply congrArg (fun q:Fin 7 → FinS datum hfree=>Word.eval q w)
  funext i
  exact toFMO datum hfree i

theorem evaTW :
    Word.eval (modG datum hfree) (Borisov.tesW Q) =
      (finCT datum hfree Q)⁻¹ * (modK datum hfree)⁻¹ *
        finCT datum hfree Q * modK datum hfree:=by
  rw [Borisov.tesW, Word.evaC]
  simp only [Word.evaP1, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Word.evaI, evaPW, evaTW1,
    evaKW, mul_one]
  simp [finCT, conT, conS, cenO,
    toT, tL, modT, modK, cSTF, map_mul, map_inv,
    mul_assoc]

end

end BFM
end UU
end

-- GroupUndecidability.Borisov.Assertions.ConditionalConverse
section
namespace UU
namespace BCC1

open BC
open BCNF
open BFM
open BL

noncomputable section

end

end BCC1
end UU

namespace UU
namespace BCC2

open BC
open BCC1
open BIB
open BI
open BL
open BH
open BPCC
open BCS
open BCSC

noncomputable section

end

end BCC2
end UU
end

-- GroupUndecidability.Borisov.Mod5.Sparsity
section
namespace UU
namespace BMFEB

open BH
open BC
open BCS
open BCSC
open BMFQ
open BMFBW

noncomputable section

abbrev Basis:=BC.RulB

@[simp] theorem gamQS (beta:Fin 2) :
    gamQ (sta7 beta) = quoS:=by
  fin_cases beta <;> simp [sta7]

@[simp] theorem gamQP (word:List (Fin 2)) :
    gamQ (pos1 word) = quoS ^ word.length:=by
  induction word with
  | nil=>simp [pos1, Thue.evaP]
  | cons beta word ih =>
      have hcons:pos1 (beta :: word) =
          sta7 beta * pos1 word:=by
        simp [pos1, Thue.evaP, sta7]
      rw [hcons, map_mul, gamQS, ih,
        List.length_cons, pow_succ']

@[simp] theorem gamQUB
    (datum:Thue.StandingDatum) (q:Basis) :
    gamQ (uB datum q) = quoB datum.F q:=by
  cases q with
  | inl beta=>simp [uB, quoB]
  | inr i =>
      simp [uB, a3, quoB, map_mul, map_pow]

@[simp] theorem gamQVB
    (datum:Thue.StandingDatum) (q:Basis) :
    gamQ (vB datum q) = quoB datum.E q:=by
  cases q with
  | inl beta=>simp [vB, quoB]
  | inr i =>
      simp [vB, b3, quoB, map_mul, map_pow]

theorem gamQULOAP
    (datum:Thue.StandingDatum) (w:FreeGroup Basis)
    (hpositive:AllP w.toWord) :
    gamQ (uLift datum w) =
      quoE datum.F (w.toWord.map Prod.fst):=by
  calc
    gamQ (uLift datum w) =
        gamQ (uLift datum (FreeGroup.mk w.toWord)):=by
      rw [FreeGroup.mk_toWord]
    _ = quoE datum.F (w.toWord.map Prod.fst):=by
      simp only [uLift, FreeGroup.lift_mk, map_list_prod, List.map_map,
        quoE]
      apply congrArg List.prod
      apply List.map_congr_left
      rintro ⟨q, sign⟩ hmem
      have hsign:sign = true :=
        (allPIFS w.toWord).mp hpositive
          (q, sign) hmem
      subst sign
      simp

theorem gamQVLOAP
    (datum:Thue.StandingDatum) (w:FreeGroup Basis)
    (hpositive:AllP w.toWord) :
    gamQ (vLift datum w) =
      quoE datum.E (w.toWord.map Prod.fst):=by
  calc
    gamQ (vLift datum w) =
        gamQ (vLift datum (FreeGroup.mk w.toWord)):=by
      rw [FreeGroup.mk_toWord]
    _ = quoE datum.E (w.toWord.map Prod.fst):=by
      simp only [vLift, FreeGroup.lift_mk, map_list_prod, List.map_map,
        quoE]
      apply congrArg List.prod
      apply List.map_congr_left
      rintro ⟨q, sign⟩ hmem
      have hsign:sign = true :=
        (allPIFS w.toWord).mp hpositive
          (q, sign) hmem
      subst sign
      simp

end

end BMFEB
end UU

namespace UU
namespace BMFS

open Monoid
open BH
open BC
open BCS
open BCSC
open BMFQ
open BMFBW
open BMFEB
open BMFWL
open CIL

noncomputable section

abbrev Basis:=BC.RulB

@[simp] theorem basRCMF
    (letters:List (Basis × Bool)) :
    basRC (letters.map Prod.fst) = rulC letters:=by
  induction letters with
  | nil=>rfl
  | cons x xs ih =>
      rcases x with ⟨q, sign⟩
      cases q <;> simp [basRC, rulC, ih]

@[simp] theorem quoBZL (x:ModFB) (n:ℤ) :
    (quoB1 x ^ n).left = x ^ n:=by
  rw [← map_zpow]
  rfl

@[simp] theorem quoBZR (x:ModFB) (n:ℤ) :
    (quoB1 x ^ n).right = 1:=by
  rw [← map_zpow]
  rfl

theorem quoCL
    (Q:List (Fin 2)) (f r:ℤ) :
    (gamQ (d3 ^ f * pos1 Q * e3 ^ r)).left =
      modD ^ f * (invF ^ Q.length) (modE ^ r):=by
  simp only [map_mul, map_zpow, gamQD,
    gamQP, gamQE,
    SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    quoBZL, quoBZR,
    quoSPL, quoSPR,
    invAN, one_mul]
  simp

theorem modDZAL (f:ℤ) :
    modD ^ f =
      CoprodI.of (M:=Fac) (i:=(0:Fin 2)) (c5G ^ f):=by
  change (CoprodI.of (M:=Fac) (i:=(0:Fin 2))
      c5G) ^ f = _
  rw [← map_zpow]

theorem twiMEZAL (n:ℕ) (r:ℤ) :
    (invF ^ n) (modE ^ r) =
      CoprodI.of (M:=Fac) (i:=(1:Fin 2))
        ((invC ^ n) (c5G ^ r)):=by
  rw [show modE = CoprodI.of (M:=Fac) (i:=(1:Fin 2))
    c5G by rfl, ← map_zpow]
  exact invFPO n (1:Fin 2) (c5G ^ r)

theorem coeNFLLT
    (Q:List (Fin 2)) (f r:ℤ) :
    (CoprodI.Word.equiv
      (modD ^ f * (invF ^ Q.length) (modE ^ r))).toList.length ≤ 2:=by
  rw [modDZAL, twiMEZAL]
  exact norFLFZOLT
    (c5G ^ f) ((invC ^ Q.length) (c5G ^ r))

theorem uRCLO
    (datum:Thue.StandingDatum)
    (Q:List (Fin 2)) (f r:ℤ) (w:FreeGroup Basis)
    (heval:uLift datum w = d3 ^ f * pos1 Q * e3 ^ r) :
    rulC w.toWord ≤ 1:=by
  have hpositive :=
    uAPOCE datum Q f r w heval
  have hquot:=congrArg gamQ heval
  rw [gamQULOAP datum w hpositive] at hquot
  have hleft:=congrArg SemidirectProduct.left hquot
  rw [quoEL, quoCL] at hleft
  have hlength:=congrArg
    (fun x:ModFB ↦
      (CoprodI.Word.equiv x).toList.length) hleft
  rw [norFLPL, basRCMF] at hlength
  have hright:=coeNFLLT Q f r
  omega

theorem vRCLO
    (datum:Thue.StandingDatum)
    (Q:List (Fin 2)) (f r:ℤ) (w:FreeGroup Basis)
    (heval:vLift datum w = d3 ^ f * pos1 Q * e3 ^ r) :
    rulC w.toWord ≤ 1:=by
  have hpositive :=
    vAPOCE datum Q f r w heval
  have hquot:=congrArg gamQ heval
  rw [gamQVLOAP datum w hpositive] at hquot
  have hleft:=congrArg SemidirectProduct.left hquot
  rw [quoEL, quoCL] at hleft
  have hlength:=congrArg
    (fun x:ModFB ↦
      (CoprodI.Word.equiv x).toList.length) hleft
  rw [norFLPL, basRCMF] at hlength
  have hright:=coeNFLLT Q f r
  omega

end

end BMFS
end UU
end

-- GroupUndecidability.Host.YStage
section
namespace UU
namespace HY

open BC
open BCC
open BFM
open BG
open BH
open BIB
open HH

noncomputable section

variable (datum:Thue.StandingDatum)

private def twiG:Fin 4 → Gam1 :=
  ![e3⁻¹, d3, s2_3⁻¹, s1_3⁻¹]

private def untG:Fin 4 → Gam1 :=
  ![e3, d3⁻¹, s2_3⁻¹, s1_3⁻¹]

private theorem staCD
    (s:Gam1) (hs:d3 ^ 4 * s = s * d3) :
    s * d3 * s⁻¹ = d3 ^ 4:=by
  rw [← hs]
  simp

private theorem staCEF
    (s:Gam1) (hs:e3 * s = s * e3 ^ 4) :
    s * e3 ^ 4 * s⁻¹ = e3:=by
  rw [← hs]
  simp

private theorem staCEIF
    (s:Gam1) (hs:e3 * s = s * e3 ^ 4) :
    s * (e3⁻¹) ^ 4 * s⁻¹ = e3⁻¹:=by
  simpa [mul_inv_rev, inv_pow, mul_assoc] using
    congrArg Inv.inv (staCEF s hs)

private theorem staCDI
    (s:Gam1) (hs:d3 ^ 4 * s = s * d3) :
    s * d3⁻¹ * s⁻¹ = (d3⁻¹) ^ 4:=by
  simpa [mul_inv_rev, inv_pow, mul_assoc] using
    congrArg Inv.inv (staCD s hs)

private theorem twiR :
    ∀ r ∈ BI.presentation.relS,
      FreeGroup.lift twiG r = 1:=by
  rintro r ⟨i, rfl⟩
  fin_cases i
  · apply (Word.evaREOI twiG _ _).2
    simpa [BI.presentation,
      BI.sD, BI.dWord,
      BI.s1W, twiG, mul_assoc] using
      staCEIF s2_3 gamEMS1
  · apply (Word.evaREOI twiG _ _).2
    simpa [BI.presentation,
      BI.sE, BI.eWord,
      BI.s1W, twiG, mul_assoc] using
      staCD s2_3 gamDFMS1
  · apply (Word.evaREOI twiG _ _).2
    simpa [BI.presentation,
      BI.sD, BI.dWord,
      BI.s2W, twiG, mul_assoc] using
      staCEIF s1_3 gamEMS
  · apply (Word.evaREOI twiG _ _).2
    simpa [BI.presentation,
      BI.sE, BI.eWord,
      BI.s2W, twiG, mul_assoc] using
      staCD s1_3 gamDFMS

private theorem untR :
    ∀ r ∈ BI.presentation.relS,
      FreeGroup.lift untG r = 1:=by
  rintro r ⟨i, rfl⟩
  fin_cases i
  · apply (Word.evaREOI untG _ _).2
    simpa [BI.presentation,
      BI.sD, BI.dWord,
      BI.s1W, untG, mul_assoc] using
      staCEF s2_3 gamEMS1
  · apply (Word.evaREOI untG _ _).2
    simpa [BI.presentation,
      BI.sE, BI.eWord,
      BI.s1W, untG, mul_assoc] using
      staCDI s2_3 gamDFMS1
  · apply (Word.evaREOI untG _ _).2
    simpa [BI.presentation,
      BI.sD, BI.dWord,
      BI.s2W, untG, mul_assoc] using
      staCEF s1_3 gamEMS
  · apply (Word.evaREOI untG _ _).2
    simpa [BI.presentation,
      BI.sE, BI.eWord,
      BI.s2W, untG, mul_assoc] using
      staCDI s1_3 gamDFMS

private def twiFG:BI.G0 →* Gam1 :=
  PresentedGroup.toGroup twiR

private def untFG:BI.G0 →* Gam1 :=
  PresentedGroup.toGroup untR

@[simp] private theorem twiFGO (i:Fin 4) :
    twiFG (PresentedGroup.of i) = twiG i :=
  PresentedGroup.toGroup.of twiR

@[simp] private theorem untFGO (i:Fin 4) :
    untFG (PresentedGroup.of i) = untG i :=
  PresentedGroup.toGroup.of untR

def twiH:Gam1 →* Gam1 :=
  twiFG.comp g0E.symm.toMonoidHom

def untH:Gam1 →* Gam1 :=
  untFG.comp g0E.symm.toMonoidHom

private theorem gamHE {Q:Type*} [Group Q]
    {f g:Gam1 →* Q}
    (hd:f d3 = g d3) (he:f e3 = g e3)
    (hs1:f s1_3 = g s1_3) (hs2:f s2_3 = g s2_3):f = g:=by
  apply HNNExtension.hom_ext
  · apply HNNExtension.hom_ext
    · apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · exact hd
      · exact he
    · exact hs1
  · exact hs2

@[simp] theorem twiHD:twiH d3 = e3⁻¹:=by
  change twiFG (froH hnnD) = _
  rw [froHHD, preDEO, twiFGO]
  rfl

@[simp] theorem twiHE:twiH e3 = d3:=by
  change twiFG (froH hnnE) = _
  rw [froHHE, preEEO, twiFGO]
  rfl

@[simp] theorem twiHS3:twiH s1_3 = s2_3⁻¹:=by
  change twiFG (froH hnnS1) = _
  rw [froHHS1, preSEO1, twiFGO]
  rfl

@[simp] theorem twistHom_s2_3:twiH s2_3 = s1_3⁻¹:=by
  change twiFG (froH hnnS2) = _
  rw [froHHS, preSEO, twiFGO]
  rfl

@[simp] theorem untHD:untH d3 = e3:=by
  change untFG (froH hnnD) = _
  rw [froHHD, preDEO, untFGO]
  rfl

@[simp] theorem untHE:untH e3 = d3⁻¹:=by
  change untFG (froH hnnE) = _
  rw [froHHE, preEEO, untFGO]
  rfl

@[simp] theorem untwistHom_s1_3:untH s1_3 = s2_3⁻¹:=by
  change untFG (froH hnnS1) = _
  rw [froHHS1, preSEO1, untFGO]
  rfl

@[simp] theorem untHS3:untH s2_3 = s1_3⁻¹:=by
  change untFG (froH hnnS2) = _
  rw [froHHS, preSEO, untFGO]
  rfl

private theorem untCT :
    untH.comp twiH = MonoidHom.id Gam1:=by
  apply gamHE <;> simp

private theorem twiCU :
    twiH.comp untH = MonoidHom.id Gam1:=by
  apply gamHE <;> simp

theorem twiMJ {x:Gam1} (hx:x ∈ J3 0) :
    twiH x ∈ J3 1:=by
  let K:Subgroup Gam1:=(J3 1).comap twiH
  have hle:J3 0 ≤ K:=by
    rw [J3, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · change twiH d3 ∈ J3 1
      rw [twiHD]
      exact (J3 1).inv_mem (Subgroup.subset_closure (by simp))
    · change twiH e3 ∈ J3 1
      rw [twiHE]
      exact Subgroup.subset_closure (by simp)
    · change twiH (sta7 0) ∈ J3 1
      rw [show sta7 0 = s1_3 by rfl, twiHS3]
      exact (J3 1).inv_mem (Subgroup.subset_closure (by simp [sta7]))
  exact hle hx

theorem untMJ {x:Gam1} (hx:x ∈ J3 1) :
    untH x ∈ J3 0:=by
  let K:Subgroup Gam1:=(J3 0).comap untH
  have hle:J3 1 ≤ K:=by
    rw [J3, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · change untH d3 ∈ J3 0
      rw [untHD]
      exact Subgroup.subset_closure (by simp)
    · change untH e3 ∈ J3 0
      rw [untHE]
      exact (J3 0).inv_mem (Subgroup.subset_closure (by simp))
    · change untH (sta7 1) ∈ J3 0
      rw [show sta7 1 = s2_3 by rfl, untHS3]
      exact (J3 0).inv_mem (Subgroup.subset_closure (by simp [sta7]))
  exact hle hx

def jE:J3 0 ≃* J3 1 where
  toFun x:=⟨twiH x, twiMJ x.property⟩
  invFun x:=⟨untH x, untMJ x.property⟩
  left_inv x:=Subtype.ext (DFunLike.congr_fun untCT (x:Gam1))
  right_inv x:=Subtype.ext (DFunLike.congr_fun twiCU (x:Gam1))
  map_mul' x y:=Subtype.ext (map_mul twiH (x:Gam1) (y:Gam1))

private theorem twiMSC {x:Gam1}
    (hx:x ∈ staC 0) :
    twiH x ∈ staC 1:=by
  rcases Subgroup.mem_closure_singleton.mp hx with ⟨n, hn⟩
  rw [← hn, map_zpow, show sta7 0 = s1_3 by rfl, twiHS3]
  exact (staC 1).zpow_mem
    ((staC 1).inv_mem
      (Subgroup.subset_closure (Set.mem_singleton (sta7 1)))) n

private theorem untMSC {x:Gam1}
    (hx:x ∈ staC 1) :
    untH x ∈ staC 0:=by
  rcases Subgroup.mem_closure_singleton.mp hx with ⟨n, hn⟩
  rw [← hn, map_zpow, show sta7 1 = s2_3 by rfl, untHS3]
  exact (staC 0).zpow_mem
    ((staC 0).inv_mem
      (Subgroup.subset_closure (Set.mem_singleton (sta7 0)))) n

private theorem twiMU {x:Gam1}
    (hxU:x ∈ U datum) (hxJ:x ∈ J3 0):twiH x ∈ U datum:=by
  apply staCLU datum 1
  apply twiMSC
  rw [← UIJ datum 0]
  exact ⟨hxU, hxJ⟩

private theorem untMU {x:Gam1}
    (hxU:x ∈ U datum) (hxJ:x ∈ J3 1):untH x ∈ U datum:=by
  apply staCLU datum 0
  apply untMSC
  rw [← UIJ datum 1]
  exact ⟨hxU, hxJ⟩

private theorem twiMV {x:Gam1}
    (hxV:x ∈ V datum) (hxJ:x ∈ J3 0):twiH x ∈ V datum:=by
  apply staCLV datum 1
  apply twiMSC
  rw [← VIJ datum 0]
  exact ⟨hxV, hxJ⟩

private theorem untMV {x:Gam1}
    (hxV:x ∈ V datum) (hxJ:x ∈ J3 1):untH x ∈ V datum:=by
  apply staCLV datum 0
  apply untMSC
  rw [← VIJ datum 1]
  exact ⟨hxV, hxJ⟩

private abbrev CReA (beta:Fin 2) :=
  resA (A:=U datum) (J3 beta)

private abbrev CReB (beta:Fin 2) :=
  resB (B:=V datum) (J3 beta)

private def cRP (beta:Fin 2) :
    CReA datum beta ≃* CReB datum beta :=
  resP (J3 beta)
    (cEMJI datum (ranFF datum) beta)

abbrev CRe (beta:Fin 2) :=
  HNNExtension (J3 beta) (CReA datum beta) (CReB datum beta)
    (cRP datum beta)

private def cRA :
    CReA datum 0 ≃* CReA datum 1 where
  toFun a :=
    ⟨jE (a:J3 0),
      twiMU datum a.property (a:J3 0).property⟩
  invFun a :=
    ⟨(jE).symm (a:J3 1),
      untMU datum a.property (a:J3 1).property⟩
  left_inv a:=Subtype.ext ((jE).symm_apply_apply (a:J3 0))
  right_inv a:=Subtype.ext ((jE).apply_symm_apply (a:J3 1))
  map_mul' a b:=Subtype.ext (map_mul jE (a:J3 0) (b:J3 0))

private def cRB :
    CReB datum 0 ≃* CReB datum 1 where
  toFun b :=
    ⟨jE (b:J3 0),
      twiMV datum b.property (b:J3 0).property⟩
  invFun b :=
    ⟨(jE).symm (b:J3 1),
      untMV datum b.property (b:J3 1).property⟩
  left_inv b:=Subtype.ext ((jE).symm_apply_apply (b:J3 0))
  right_inv b:=Subtype.ext ((jE).apply_symm_apply (b:J3 1))
  map_mul' a b:=Subtype.ext (map_mul jE (a:J3 0) (b:J3 0))

private theorem cEEOJ (beta:Fin 2) (a:U datum)
    (haJ:(a:Gam1) ∈ J3 beta) :
    (cE datum (ranFF datum) a:Gam1) = (a:Gam1):=by
  have haC:(a:Gam1) ∈ staC beta:=by
    rw [← UIJ datum beta]
    exact ⟨a.property, haJ⟩
  rcases Subgroup.mem_closure_singleton.mp haC with ⟨n, hn⟩
  have ha:a = (uS datum beta) ^ n:=Subtype.ext hn.symm
  rw [ha, map_zpow]
  change
    (cE datum (ranFF datum) (uS datum beta):Gam1) ^ n =
      (sta7 beta) ^ n
  rw [cEUS]

private theorem cRI (a:CReA datum 0) :
    cRB datum (cRP datum 0 a) =
      cRP datum 1 (cRA datum a):=by
  apply Subtype.ext
  apply Subtype.ext
  change
    twiH
        (cE datum (ranFF datum)
          (⟨((a:J3 0):Gam1), a.property⟩:U datum):Gam1) =
      (cE datum (ranFF datum)
          (⟨twiH ((a:J3 0):Gam1),
            twiMU datum a.property (a:J3 0).property⟩:U datum):Gam1)
  rw [cEEOJ datum 0 _ (a:J3 0).property]
  rw [cEEOJ datum 1 _
    (twiMJ (a:J3 0).property)]

def cRE:CRe datum 0 ≃* CRe datum 1 :=
  HH.congr jE (cRA datum) (cRB datum)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (cRI datum)

@[simp] private theorem cREO (x:J3 0) :
    cRE datum (HNNExtension.of x) =
      HNNExtension.of (jE x):=rfl

@[simp] private theorem cRET :
    cRE datum
        (HNNExtension.t:CRe datum 0) =
      (HNNExtension.t:CRe datum 1):=rfl

def CSu (beta:Fin 2):Subgroup (Gam datum (ranFF datum)) :=
  genWS (A:=U datum) (B:=V datum)
    (phi:=cE datum (ranFF datum)) (J3 beta)

private def cRRE (beta:Fin 2) :
    CRe datum beta ≃* CSu datum beta :=
  resEGWS (J3 beta)
    (cEMJI datum (ranFF datum) beta)

@[simp] private theorem cRREOC
    (beta:Fin 2) (x:J3 beta) :
    ((cRRE datum beta (HNNExtension.of x) :
        CSu datum beta):Gam datum (ranFF datum)) =
      of3 datum (ranFF datum) (x:Gam1):=by
  change _ = (HNNExtension.of (x:Gam1) :
    HNNExtension Gam1 (U datum) (V datum)
      (cE datum (ranFF datum)))
  exact resEGWSC (J3 beta)
    (cEMJI datum (ranFF datum) beta)
    (HNNExtension.of x)

@[simp] private theorem cRRETC (beta:Fin 2) :
    ((cRRE datum beta
        (HNNExtension.t:CRe datum beta):CSu datum beta) :
      Gam datum (ranFF datum)) = HNNExtension.t:=by
  change _ = (HNNExtension.t :
    HNNExtension Gam1 (U datum) (V datum)
      (cE datum (ranFF datum)))
  exact resEGWSC (J3 beta)
    (cEMJI datum (ranFF datum) beta)
    (HNNExtension.t:CRe datum beta)

private theorem cRREITC (beta:Fin 2) :
    ((cRRE datum beta
        ((HNNExtension.t:CRe datum beta)⁻¹) :
      CSu datum beta):Gam datum (ranFF datum)) =
      BC.c datum (ranFF datum):=by
  change
    ((cRRE datum beta
        ((HNNExtension.t:CRe datum beta)⁻¹) :
      CSu datum beta):Gam datum (ranFF datum)) =
      (HNNExtension.t:Gam datum (ranFF datum))⁻¹
  rw [map_inv]
  exact congrArg Inv.inv (cRRETC datum beta)

def cSE:CSu datum 0 ≃* CSu datum 1 :=
  (cRRE datum 0).symm.trans
    ((cRE datum).trans (cRRE datum 1))

private theorem d3MJ (beta:Fin 2):d3 ∈ J3 beta :=
  Subgroup.subset_closure (by simp)

private theorem e3MJ (beta:Fin 2):e3 ∈ J3 beta :=
  Subgroup.subset_closure (by simp)

private theorem staMJ (beta:Fin 2):sta7 beta ∈ J3 beta :=
  Subgroup.subset_closure (by simp)

def coreD (beta:Fin 2):CSu datum beta :=
  ⟨of3 datum (ranFF datum) d3,
    Subgroup.subset_closure (Or.inl ⟨d3, d3MJ beta, rfl⟩)⟩

def coreE (beta:Fin 2):CSu datum beta :=
  ⟨of3 datum (ranFF datum) e3,
    Subgroup.subset_closure (Or.inl ⟨e3, e3MJ beta, rfl⟩)⟩

def corS (beta:Fin 2):CSu datum beta :=
  ⟨of3 datum (ranFF datum) (sta7 beta),
    Subgroup.subset_closure
      (Or.inl ⟨sta7 beta, staMJ beta, rfl⟩)⟩

def coreC (beta:Fin 2):CSu datum beta :=
  ⟨BC.c datum (ranFF datum),
    (CSu datum beta).inv_mem
      (Subgroup.subset_closure (Or.inr (Set.mem_singleton _)))⟩

private theorem cRRESO (beta:Fin 2) (x:J3 beta) :
    (cRRE datum beta).symm
        ⟨of3 datum (ranFF datum) (x:Gam1),
          Subgroup.subset_closure (Or.inl ⟨x, x.property, rfl⟩)⟩ =
      HNNExtension.of x:=by
  apply (cRRE datum beta).injective
  rw [(cRRE datum beta).apply_symm_apply]
  apply Subtype.ext
  exact (resEGWSC (J3 beta)
    (cEMJI datum (ranFF datum) beta)
    (HNNExtension.of x)).symm

private theorem cRRESC (beta:Fin 2) :
    (cRRE datum beta).symm (coreC datum beta) =
      (HNNExtension.t:CRe datum beta)⁻¹:=by
  apply (cRRE datum beta).injective
  rw [(cRRE datum beta).apply_symm_apply]
  apply Subtype.ext
  change
    BC.c datum (ranFF datum) =
      ((cRRE datum beta
          ((HNNExtension.t:CRe datum beta)⁻¹) :
        CSu datum beta):Gam datum (ranFF datum))
  exact (cRREITC datum beta).symm

private theorem cRRESCD :
    (cRRE datum 0).symm (coreD datum 0) =
      HNNExtension.of (⟨d3, d3MJ 0⟩:J3 0):=by
  simpa [coreD] using cRRESO datum 0
    (⟨d3, d3MJ 0⟩:J3 0)

private theorem cRRESCE :
    (cRRE datum 0).symm (coreE datum 0) =
      HNNExtension.of (⟨e3, e3MJ 0⟩:J3 0):=by
  simpa [coreE] using cRRESO datum 0
    (⟨e3, e3MJ 0⟩:J3 0)

private theorem cRRESCS :
    (cRRE datum 0).symm (corS datum 0) =
      HNNExtension.of (⟨sta7 0, staMJ 0⟩:J3 0):=by
  simpa [corS] using cRRESO datum 0
    (⟨sta7 0, staMJ 0⟩:J3 0)

@[simp] theorem cSECD :
    cSE datum (coreD datum 0) = (coreE datum 1)⁻¹:=by
  simp only [cSE, MulEquiv.trans_apply]
  rw [cRRESCD]
  change
    cRRE datum 1
        (cRE datum (HNNExtension.of
          (⟨d3, d3MJ 0⟩:J3 0))) = _
  rw [cREO]
  apply Subtype.ext
  rw [cRREOC]
  simp [coreE, jE]

@[simp] theorem cSECE :
    cSE datum (coreE datum 0) = coreD datum 1:=by
  simp only [cSE, MulEquiv.trans_apply]
  rw [cRRESCE]
  change
    cRRE datum 1
        (cRE datum (HNNExtension.of
          (⟨e3, e3MJ 0⟩:J3 0))) = _
  rw [cREO]
  apply Subtype.ext
  rw [cRREOC]
  simp [coreD, jE]

@[simp] theorem cSECC :
    cSE datum (coreC datum 0) = coreC datum 1:=by
  simp only [cSE, MulEquiv.trans_apply]
  rw [cRRESC]
  rw [map_inv, cRET]
  apply Subtype.ext
  rw [map_inv]
  simp [coreC, BC.c]

@[simp] theorem cSECS :
    cSE datum (corS datum 0) = (corS datum 1)⁻¹:=by
  simp only [cSE, MulEquiv.trans_apply]
  rw [cRRESCS]
  change
    cRRE datum 1
        (cRE datum (HNNExtension.of
          (⟨sta7 0, staMJ 0⟩:J3 0))) = _
  rw [cREO]
  apply Subtype.ext
  rw [cRREOC]
  simp [corS, jE, sta7]

private theorem CDLC :
    CD datum (ranFF datum) ≤ CSu datum 0:=by
  rw [CD, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact (coreC datum 0).property
  · exact (coreD datum 0).property

private theorem CELC :
    CE datum (ranFF datum) ≤ CSu datum 1:=by
  rw [CE, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact (coreC datum 1).property
  · exact (coreE datum 1).property

private theorem cSEMCOMC (x:CSu datum 0)
    (hx:(x:Gam datum (ranFF datum)) ∈
      CD datum (ranFF datum)) :
    ((cSE datum x:CSu datum 1) :
      Gam datum (ranFF datum)) ∈ CE datum (ranFF datum):=by
  let p:(g:Gam datum (ranFF datum)) →
      g ∈ CD datum (ranFF datum) → Prop :=
    fun g hg ↦
      ((cSE datum
          (⟨g, CDLC datum hg⟩:CSu datum 0) :
        CSu datum 1):Gam datum (ranFF datum)) ∈
        CE datum (ranFF datum)
  have hp:p (x:Gam datum (ranFF datum)) hx:=by
    apply Subgroup.closure_induction
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · change
          ((cSE datum
              (⟨BC.c datum (ranFF datum), _⟩ :
                CSu datum 0):CSu datum 1) :
            Gam datum (ranFF datum)) ∈ CE datum (ranFF datum)
        rw [show
          (⟨BC.c datum (ranFF datum), _⟩ :
            CSu datum 0) = coreC datum 0 by apply Subtype.ext; rfl]
        rw [cSECC]
        change BC.c datum (ranFF datum) ∈
          CE datum (ranFF datum)
        apply Subgroup.subset_closure
        simp
      · change
          ((cSE datum
              (⟨of3 datum (ranFF datum) d3, _⟩ :
                CSu datum 0):CSu datum 1) :
            Gam datum (ranFF datum)) ∈ CE datum (ranFF datum)
        rw [show
          (⟨of3 datum (ranFF datum) d3, _⟩:CSu datum 0) =
            coreD datum 0 by apply Subtype.ext; rfl]
        rw [cSECD]
        apply (CE datum (ranFF datum)).inv_mem
        change of3 datum (ranFF datum) e3 ∈
          CE datum (ranFF datum)
        apply Subgroup.subset_closure
        simp
    · change
        ((cSE datum
            (⟨1, _⟩:CSu datum 0):CSu datum 1) :
          Gam datum (ranFF datum)) ∈ CE datum (ranFF datum)
      rw [show (⟨1, _⟩:CSu datum 0) = 1 by apply Subtype.ext; simp,
        map_one]
      exact (CE datum (ranFF datum)).one_mem
    · intro a b ha hb hpa hpb
      change
        ((cSE datum
            (⟨a * b, _⟩:CSu datum 0):CSu datum 1) :
          Gam datum (ranFF datum)) ∈ CE datum (ranFF datum)
      simpa only [show
          (⟨a * b, CDLC datum (Subgroup.mul_mem _ ha hb)⟩ :
            CSu datum 0) =
              (⟨a, CDLC datum ha⟩:CSu datum 0) *
                ⟨b, CDLC datum hb⟩ by rfl,
        map_mul, Subgroup.coe_mul] using
          (CE datum (ranFF datum)).mul_mem hpa hpb
    · intro a ha hpa
      change
        ((cSE datum
            (⟨a⁻¹, _⟩:CSu datum 0):CSu datum 1) :
          Gam datum (ranFF datum)) ∈ CE datum (ranFF datum)
      simpa only [show
          (⟨a⁻¹, CDLC datum (Subgroup.inv_mem _ ha)⟩ :
            CSu datum 0) =
              (⟨a, CDLC datum ha⟩:CSu datum 0)⁻¹ by rfl,
        map_inv, Subgroup.coe_inv] using
          (CE datum (ranFF datum)).inv_mem hpa
  exact hp

private theorem cSESCC :
    (cSE datum).symm (coreC datum 1) = coreC datum 0:=by
  apply (cSE datum).injective
  rw [(cSE datum).apply_symm_apply, cSECC]

private theorem cSESCE :
    (cSE datum).symm (coreE datum 1) = (coreD datum 0)⁻¹:=by
  apply (cSE datum).injective
  rw [(cSE datum).apply_symm_apply, map_inv,
    cSECD]
  simp

private theorem cSESMCOMC
    (x:CSu datum 1)
    (hx:(x:Gam datum (ranFF datum)) ∈
      CE datum (ranFF datum)) :
    (((cSE datum).symm x:CSu datum 0) :
      Gam datum (ranFF datum)) ∈ CD datum (ranFF datum):=by
  let p:(g:Gam datum (ranFF datum)) →
      g ∈ CE datum (ranFF datum) → Prop :=
    fun g hg ↦
      (((cSE datum).symm
          (⟨g, CELC datum hg⟩:CSu datum 1) :
        CSu datum 0):Gam datum (ranFF datum)) ∈
        CD datum (ranFF datum)
  have hp:p (x:Gam datum (ranFF datum)) hx:=by
    apply Subgroup.closure_induction
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · change
          (((cSE datum).symm
              (⟨BC.c datum (ranFF datum), _⟩ :
                CSu datum 1):CSu datum 0) :
            Gam datum (ranFF datum)) ∈ CD datum (ranFF datum)
        rw [show
          (⟨BC.c datum (ranFF datum), _⟩ :
            CSu datum 1) = coreC datum 1 by apply Subtype.ext; rfl]
        rw [cSESCC]
        change BC.c datum (ranFF datum) ∈
          CD datum (ranFF datum)
        apply Subgroup.subset_closure
        simp
      · change
          (((cSE datum).symm
              (⟨of3 datum (ranFF datum) e3, _⟩ :
                CSu datum 1):CSu datum 0) :
            Gam datum (ranFF datum)) ∈ CD datum (ranFF datum)
        rw [show
          (⟨of3 datum (ranFF datum) e3, _⟩:CSu datum 1) =
            coreE datum 1 by apply Subtype.ext; rfl]
        rw [cSESCE]
        apply (CD datum (ranFF datum)).inv_mem
        change of3 datum (ranFF datum) d3 ∈
          CD datum (ranFF datum)
        apply Subgroup.subset_closure
        simp
    · change
        (((cSE datum).symm
            (⟨1, _⟩:CSu datum 1):CSu datum 0) :
          Gam datum (ranFF datum)) ∈ CD datum (ranFF datum)
      rw [show (⟨1, _⟩:CSu datum 1) = 1 by apply Subtype.ext; simp,
        map_one]
      exact (CD datum (ranFF datum)).one_mem
    · intro a b ha hb hpa hpb
      change
        (((cSE datum).symm
            (⟨a * b, _⟩:CSu datum 1):CSu datum 0) :
          Gam datum (ranFF datum)) ∈ CD datum (ranFF datum)
      simpa only [show
          (⟨a * b, CELC datum (Subgroup.mul_mem _ ha hb)⟩ :
            CSu datum 1) =
              (⟨a, CELC datum ha⟩:CSu datum 1) *
                ⟨b, CELC datum hb⟩ by rfl,
        map_mul, Subgroup.coe_mul] using
          (CD datum (ranFF datum)).mul_mem hpa hpb
    · intro a ha hpa
      change
        (((cSE datum).symm
            (⟨a⁻¹, _⟩:CSu datum 1):CSu datum 0) :
          Gam datum (ranFF datum)) ∈ CD datum (ranFF datum)
      simpa only [show
          (⟨a⁻¹, CELC datum (Subgroup.inv_mem _ ha)⟩ :
            CSu datum 1) =
              (⟨a, CELC datum ha⟩:CSu datum 1)⁻¹ by rfl,
        map_inv, Subgroup.coe_inv] using
          (CD datum (ranFF datum)).inv_mem hpa
  exact hp

theorem cSEMCI (x:CSu datum 0) :
    (x:Gam datum (ranFF datum)) ∈ CD datum (ranFF datum) ↔
      ((cSE datum x:CSu datum 1) :
        Gam datum (ranFF datum)) ∈ CE datum (ranFF datum):=by
  constructor
  · exact cSEMCOMC datum x
  · intro hx
    have h:=cSESMCOMC datum
      (cSE datum x) hx
    rw [(cSE datum).symm_apply_apply] at h
    exact h

private theorem toTI :
    Function.Injective (toT datum (ranFF datum)) :=
  HNNExtension.of_injective (MulEquiv.refl (CD datum (ranFF datum)))

def PluB:Subgroup (TSt datum (ranFF datum)) :=
  (CSu datum 1).map (toT datum (ranFF datum))

private def cSTPB :
    CSu datum 1 ≃* PluB datum :=
  (CSu datum 1).equivMapOfInjective
    (toT datum (ranFF datum)) (toTI datum)

def outBE:CSu datum 0 ≃* PluB datum :=
  (cSE datum).trans (cSTPB datum)

@[simp] theorem outBEC (x:CSu datum 0) :
    ((outBE datum x:PluB datum) :
      TSt datum (ranFF datum)) =
      toT datum (ranFF datum)
        ((cSE datum x:CSu datum 1) :
          Gam datum (ranFF datum)):=rfl

private theorem mapCLK :
    (CE datum (ranFF datum)).map (toT datum (ranFF datum)) ≤
      KSu datum (ranFF datum) :=
  fun _ hx ↦ Subgroup.subset_closure (Or.inl hx)

private theorem toTMKI (x:CSu datum 1) :
    toT datum (ranFF datum)
        (x:Gam datum (ranFF datum)) ∈
          KSu datum (ranFF datum) ↔
      (x:Gam datum (ranFF datum)) ∈
        CE datum (ranFF datum):=by
  constructor
  · intro hxK
    change
      cenO (CD datum (ranFF datum))
          (x:Gam datum (ranFF datum)) ∈
        genW
          ((CE datum (ranFF datum)).map
            (cenO (CD datum (ranFF datum))))
          (conS (CD datum (ranFF datum))
            (pos2 datum (ranFF datum) datum.P)) at hxK
    have hxInter :
        cenO (CD datum (ranFF datum))
            (x:Gam datum (ranFF datum)) ∈
          (CE datum (ranFF datum)).map
            (cenO (CD datum (ranFF datum))):=by
      have h:=genWCSIB
        (CE datum (ranFF datum)) (CD datum (ranFF datum))
        (pos2 datum (ranFF datum) datum.P)
      rw [← h]
      constructor
      · exact hxK
      · exact ⟨(x:Gam datum (ranFF datum)), rfl⟩
    rcases hxInter with ⟨g, hg, hgx⟩
    have hgx':(g:Gam datum (ranFF datum)) =
        (x:Gam datum (ranFF datum)) :=
      toTI datum hgx
    exact hgx' ▸ hg
  · intro hxCE
    apply mapCLK datum
    exact ⟨(x:Gam datum (ranFF datum)), hxCE, rfl⟩

theorem outBEMAI (x:CSu datum 0) :
    (x:Gam datum (ranFF datum)) ∈
        CD datum (ranFF datum) ↔
      ((outBE datum x:PluB datum) :
        TSt datum (ranFF datum)) ∈
        KSu datum (ranFF datum):=by
  rw [outBEC, toTMKI,
    cSEMCI]

private theorem minC
    (a:CD datum (ranFF datum)) :
    (a:Gam datum (ranFF datum)) ∈ CSu datum 0 ↔
      ((MulEquiv.refl (CD datum (ranFF datum))) a :
        Gam datum (ranFF datum)) ∈ CSu datum 0 :=
  Iff.rfl

private theorem pluC
    (a:KSu datum (ranFF datum)) :
    (a:TSt datum (ranFF datum)) ∈ PluB datum ↔
      ((MulEquiv.refl (KSu datum (ranFF datum))) a :
        TSt datum (ranFF datum)) ∈ PluB datum :=
  Iff.rfl

private abbrev MinA :=
  resA (A:=CD datum (ranFF datum)) (CSu datum 0)

private abbrev MinusB :=
  resB (B:=CD datum (ranFF datum)) (CSu datum 0)

private def minP:MinA datum ≃* MinusB datum :=
  resP (CSu datum 0) (minC datum)

abbrev MinR :=
  HNNExtension (CSu datum 0) (MinA datum) (MinusB datum)
    (minP datum)

private abbrev PlusA :=
  resA (A:=KSu datum (ranFF datum)) (PluB datum)

private abbrev PlusB :=
  resB (B:=KSu datum (ranFF datum)) (PluB datum)

private def plusPhi:PlusA datum ≃* PlusB datum :=
  resP (PluB datum) (pluC datum)

abbrev PluR :=
  HNNExtension (PluB datum) (PlusA datum) (PlusB datum) (plusPhi datum)

private def outAE:MinA datum ≃* PlusA datum where
  toFun a :=
    ⟨outBE datum (a:CSu datum 0),
      (outBEMAI datum (a:CSu datum 0)).mp
        a.property⟩
  invFun b :=
    ⟨(outBE datum).symm (b:PluB datum),
      (outBEMAI datum
        ((outBE datum).symm (b:PluB datum))).mpr (by
          rw [(outBE datum).apply_symm_apply]
          exact b.property)⟩
  left_inv a :=
    Subtype.ext ((outBE datum).symm_apply_apply (a:CSu datum 0))
  right_inv b :=
    Subtype.ext ((outBE datum).apply_symm_apply (b:PluB datum))
  map_mul' a b :=
    Subtype.ext (map_mul (outBE datum) (a:CSu datum 0)
      (b:CSu datum 0))

private theorem outRI (a:MinA datum) :
    outAE datum (minP datum a) =
      plusPhi datum (outAE datum a):=rfl

def outRE:MinR datum ≃* PluR datum :=
  HH.congr (outBE datum)
    (outAE datum) (outAE datum)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (outRI datum)

@[simp] private theorem outREO (x:CSu datum 0) :
    outRE datum (HNNExtension.of x) =
      HNNExtension.of (outBE datum x):=rfl

@[simp] private theorem outRET :
    outRE datum
        (HNNExtension.t:MinR datum) =
      (HNNExtension.t:PluR datum):=rfl

def minETT :
    MinR datum →* TSt datum (ranFF datum) :=
  resE (CSu datum 0) (minC datum)

def pluE :
    PluR datum →* FinS datum (ranFF datum) :=
  resE (PluB datum) (pluC datum)

def minE :
    MinR datum →* FinS datum (ranFF datum) :=
  (toFS datum (ranFF datum)).comp (minETT datum)

abbrev FreI:RanFF datum:=ranFF datum

abbrev Gamma:=FinS datum (FreI datum)

def d:Gamma datum:=modD1 datum (FreI datum)
def e:Gamma datum:=modE1 datum (FreI datum)
def s1:Gamma datum:=modS1 datum (FreI datum)
def s2:Gamma datum:=modS datum (FreI datum)
def c:Gamma datum:=modC datum (FreI datum)
def t:Gamma datum:=modT datum (FreI datum)
def k:Gamma datum:=modK datum (FreI datum)

def HMi:Subgroup (Gamma datum) :=
  Subgroup.closure ({d datum, e datum, c datum, t datum, s1 datum}:Set (Gamma datum))

def HPlus:Subgroup (Gamma datum) :=
  Subgroup.closure ({d datum, e datum, c datum, k datum, s2 datum}:Set (Gamma datum))

@[simp] theorem dMH:d datum ∈ HMi datum :=
  Subgroup.subset_closure (Or.inl rfl)

@[simp] theorem eMH:e datum ∈ HMi datum :=
  Subgroup.subset_closure (Or.inr (Or.inl rfl))

@[simp] theorem cMH:c datum ∈ HMi datum :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))

@[simp] theorem tMH:t datum ∈ HMi datum :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

@[simp] theorem s1MH:s1 datum ∈ HMi datum :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

@[simp] theorem dMH1:d datum ∈ HPlus datum :=
  Subgroup.subset_closure (Or.inl rfl)

@[simp] theorem eMH1:e datum ∈ HPlus datum :=
  Subgroup.subset_closure (Or.inr (Or.inl rfl))

@[simp] theorem cMH1:c datum ∈ HPlus datum :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))

@[simp] theorem kMH:k datum ∈ HPlus datum :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

@[simp] theorem s2MH:s2 datum ∈ HPlus datum :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem J3ZTH {x:Gam1} (hx:x ∈ J3 0) :
    cSTF datum (ranFF datum)
        (of3 datum (ranFF datum) x) ∈ HMi datum:=by
  let L:Subgroup Gam1 :=
    (HMi datum).comap
      ((cSTF datum (ranFF datum)).comp
        (of3 datum (ranFF datum)))
  have hle:J3 0 ≤ L:=by
    rw [J3, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact dMH datum
    · exact eMH datum
    · exact s1MH datum
  exact hle hx

private theorem J3OTH {x:Gam1} (hx:x ∈ J3 1) :
    cSTF datum (ranFF datum)
        (of3 datum (ranFF datum) x) ∈ HPlus datum:=by
  let L:Subgroup Gam1 :=
    (HPlus datum).comap
      ((cSTF datum (ranFF datum)).comp
        (of3 datum (ranFF datum)))
  have hle:J3 1 ≤ L:=by
    rw [J3, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact dMH1 datum
    · exact eMH1 datum
    · exact s2MH datum
  exact hle hx

private theorem CSuZTH (x:CSu datum 0) :
    toFS datum (ranFF datum)
        (toT datum (ranFF datum)
          (x:Gam datum (ranFF datum))) ∈ HMi datum:=by
  let f:Gam datum (ranFF datum) →* Gamma datum :=
    (toFS datum (ranFF datum)).comp
      (toT datum (ranFF datum))
  let L:Subgroup (Gam datum (ranFF datum)) :=
    (HMi datum).comap f
  have hle:CSu datum 0 ≤ L:=by
    rw [CSu, genWS, Subgroup.closure_le]
    rintro _ (⟨g, hg, rfl⟩ | rfl)
    ·
      exact J3ZTH datum hg
    ·
      change
        toFS datum (ranFF datum)
            (toT datum (ranFF datum)
              (HNNExtension.t:Gam datum (ranFF datum))) ∈
          HMi datum
      have hc:=(HMi datum).inv_mem (cMH datum)
      simpa [c, modC, cSTF, BC.c,
        toT, toFS, map_inv] using hc
  exact hle x.property

private theorem CSuOTH (x:CSu datum 1) :
    toFS datum (ranFF datum)
        (toT datum (ranFF datum)
          (x:Gam datum (ranFF datum))) ∈ HPlus datum:=by
  let f:Gam datum (ranFF datum) →* Gamma datum :=
    (toFS datum (ranFF datum)).comp
      (toT datum (ranFF datum))
  let L:Subgroup (Gam datum (ranFF datum)) :=
    (HPlus datum).comap f
  have hle:CSu datum 1 ≤ L:=by
    rw [CSu, genWS, Subgroup.closure_le]
    rintro _ (⟨g, hg, rfl⟩ | rfl)
    ·
      exact J3OTH datum hg
    ·
      change
        toFS datum (ranFF datum)
            (toT datum (ranFF datum)
              (HNNExtension.t:Gam datum (ranFF datum))) ∈
          HPlus datum
      have hc:=(HPlus datum).inv_mem (cMH1 datum)
      simpa [c, modC, cSTF, BC.c,
        toT, toFS, map_inv] using hc
  exact hle x.property

def MinG:Subgroup (TSt datum (ranFF datum)) :=
  genWS
    (A:=CD datum (ranFF datum))
    (B:=CD datum (ranFF datum))
    (phi:=MulEquiv.refl (CD datum (ranFF datum)))
    (CSu datum 0)

def PluG:Subgroup (Gamma datum) :=
  genWS
    (A:=KSu datum (ranFF datum))
    (B:=KSu datum (ranFF datum))
    (phi:=MulEquiv.refl (KSu datum (ranFF datum)))
    (PluB datum)

private def minRRE :
    MinR datum ≃* MinG datum :=
  resEGWS (CSu datum 0)
    (minC datum)

private def pluRRE :
    PluR datum ≃* PluG datum :=
  resEGWS (PluB datum)
    (pluC datum)

private theorem MinGMEH :
    (MinG datum).map
        (toFS datum (ranFF datum)) = HMi datum:=by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    rw [MinG, genWS, Subgroup.closure_le]
    rintro _ (⟨x, hx, rfl⟩ | rfl)
    ·
      exact CSuZTH datum ⟨x, hx⟩
    ·
      exact tMH datum
  · rw [HMi, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨toT datum (ranFF datum) (coreD datum 0), ?_, ?_⟩
      · apply Subgroup.subset_closure
        exact Or.inl ⟨coreD datum 0, (coreD datum 0).property, rfl⟩
      · rfl
    · refine ⟨toT datum (ranFF datum) (coreE datum 0), ?_, ?_⟩
      · apply Subgroup.subset_closure
        exact Or.inl ⟨coreE datum 0, (coreE datum 0).property, rfl⟩
      · rfl
    · refine ⟨toT datum (ranFF datum) (coreC datum 0), ?_, ?_⟩
      · apply Subgroup.subset_closure
        exact Or.inl ⟨coreC datum 0, (coreC datum 0).property, rfl⟩
      · rfl
    · refine ⟨HNNExtension.t, Subgroup.subset_closure (Or.inr rfl), ?_⟩
      rfl
    · refine
        ⟨toT datum (ranFF datum) (corS datum 0), ?_, ?_⟩
      · apply Subgroup.subset_closure
        exact Or.inl
          ⟨corS datum 0, (corS datum 0).property, rfl⟩
      · rfl

private theorem PluGEH:PluG datum = HPlus datum:=by
  apply le_antisymm
  · rw [PluG, genWS, Subgroup.closure_le]
    rintro _ (⟨b, hb, rfl⟩ | rfl)
    ·
      rcases hb with ⟨x, hx, hxb⟩
      change toFS datum (ranFF datum) (b :
        TSt datum (ranFF datum)) ∈ HPlus datum
      rw [← hxb]
      exact CSuOTH datum ⟨x, hx⟩
    ·
      exact kMH datum
  · rw [HPlus, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · apply Subgroup.subset_closure
      left
      refine ⟨cSTPB datum (coreD datum 1), ?_, rfl⟩
      exact (cSTPB datum (coreD datum 1)).property
    · apply Subgroup.subset_closure
      left
      refine ⟨cSTPB datum (coreE datum 1), ?_, rfl⟩
      exact (cSTPB datum (coreE datum 1)).property
    · apply Subgroup.subset_closure
      left
      refine ⟨cSTPB datum (coreC datum 1), ?_, rfl⟩
      exact (cSTPB datum (coreC datum 1)).property
    · exact Subgroup.subset_closure (Or.inr rfl)
    · apply Subgroup.subset_closure
      left
      refine ⟨cSTPB datum (corS datum 1), ?_, rfl⟩
      exact (cSTPB datum (corS datum 1)).property

private def minGTI :
    MinG datum ≃*
      (MinG datum).map
        (toFS datum (ranFF datum)) :=
  (MinG datum).equivMapOfInjective
    (toFS datum (ranFF datum))
    (HNNExtension.of_injective
      (MulEquiv.refl (KSu datum (ranFF datum))))

def minPE:MinR datum ≃* HMi datum :=
  (minRRE datum).trans
    ((minGTI datum).trans
      (MulEquiv.subgroupCongr (MinGMEH datum)))

def pluPE:PluR datum ≃* HPlus datum :=
  (pluRRE datum).trans
    (MulEquiv.subgroupCongr (PluGEH datum))

@[simp] theorem minPEC (x:MinR datum) :
    ((minPE datum x:HMi datum):Gamma datum) =
      minE datum x:=by
  simp only [minPE, MulEquiv.trans_apply]
  change
    toFS datum (ranFF datum)
        (((minRRE datum x:MinG datum) :
          TSt datum (ranFF datum))) = minE datum x
  have h:=resEGWSC
    (CSu datum 0) (minC datum) x
  change
    ((minRRE datum x:MinG datum) :
      TSt datum (ranFF datum)) = minETT datum x at h
  exact congrArg (toFS datum (ranFF datum)) h

@[simp] theorem pluPEC (x:PluR datum) :
    ((pluPE datum x:HPlus datum):Gamma datum) =
      pluE datum x:=by
  simp only [pluPE, MulEquiv.trans_apply]
  change
    ((pluRRE datum x:PluG datum):Gamma datum) =
      pluE datum x
  exact resEGWSC
    (PluB datum) (pluC datum) x

private def minPD:MinR datum :=
  HNNExtension.of (coreD datum 0)
private def minPE1:MinR datum :=
  HNNExtension.of (coreE datum 0)
private def minPC:MinR datum :=
  HNNExtension.of (coreC datum 0)
private def minPS:MinR datum :=
  HNNExtension.of (corS datum 0)
private def minPT:MinR datum:=HNNExtension.t

private def pluPD:PluR datum :=
  HNNExtension.of (cSTPB datum (coreD datum 1))
private def pluPE1:PluR datum :=
  HNNExtension.of (cSTPB datum (coreE datum 1))
private def pluPC:PluR datum :=
  HNNExtension.of (cSTPB datum (coreC datum 1))
private def pluPS:PluR datum :=
  HNNExtension.of (cSTPB datum (corS datum 1))
private def pluPK:PluR datum:=HNNExtension.t

def minD:HMi datum:=⟨d datum, dMH datum⟩
def minusE:HMi datum:=⟨e datum, eMH datum⟩
def minusC:HMi datum:=⟨c datum, cMH datum⟩
def minT:HMi datum:=⟨t datum, tMH datum⟩
def minS:HMi datum:=⟨s1 datum, s1MH datum⟩

def plusD:HPlus datum:=⟨d datum, dMH1 datum⟩
def plusE:HPlus datum:=⟨e datum, eMH1 datum⟩
def plusC:HPlus datum:=⟨c datum, cMH1 datum⟩
def plusK:HPlus datum:=⟨k datum, kMH datum⟩
def plusS2:HPlus datum:=⟨s2 datum, s2MH datum⟩

@[simp] private theorem minPEPD :
    minPE datum (minPD datum) = minD datum:=by
  apply Subtype.ext
  rw [minPEC]
  rfl

@[simp] private theorem minPEPE :
    minPE datum (minPE1 datum) = minusE datum:=by
  apply Subtype.ext
  rw [minPEC]
  rfl

@[simp] private theorem minPEPC :
    minPE datum (minPC datum) = minusC datum:=by
  apply Subtype.ext
  rw [minPEC]
  rfl

@[simp] private theorem minPEPT :
    minPE datum (minPT datum) = minT datum:=by
  apply Subtype.ext
  rw [minPEC]
  rfl

@[simp] private theorem minPEPS :
    minPE datum (minPS datum) = minS datum:=by
  apply Subtype.ext
  rw [minPEC]
  rfl

@[simp] private theorem pluPEPD :
    pluPE datum (pluPD datum) = plusD datum:=by
  apply Subtype.ext
  rw [pluPEC]
  rfl

@[simp] private theorem pluPEPE :
    pluPE datum (pluPE1 datum) = plusE datum:=by
  apply Subtype.ext
  rw [pluPEC]
  rfl

@[simp] private theorem pluPEPC :
    pluPE datum (pluPC datum) = plusC datum:=by
  apply Subtype.ext
  rw [pluPEC]
  rfl

@[simp] private theorem pluPEPK :
    pluPE datum (pluPK datum) = plusK datum:=by
  apply Subtype.ext
  rw [pluPEC]
  rfl

@[simp] private theorem pluPEPS :
    pluPE datum (pluPS datum) = plusS2 datum:=by
  apply Subtype.ext
  rw [pluPEC]
  rfl

@[simp] private theorem outBECD :
    outBE datum (coreD datum 0) =
      (cSTPB datum (coreE datum 1))⁻¹:=by
  change cSTPB datum
      (cSE datum (coreD datum 0)) = _
  rw [cSECD, map_inv]

@[simp] private theorem outBECE :
    outBE datum (coreE datum 0) =
      cSTPB datum (coreD datum 1):=by
  change cSTPB datum
      (cSE datum (coreE datum 0)) = _
  rw [cSECE]

@[simp] private theorem outBECC :
    outBE datum (coreC datum 0) =
      cSTPB datum (coreC datum 1):=by
  change cSTPB datum
      (cSE datum (coreC datum 0)) = _
  rw [cSECC]

@[simp] private theorem outBECS :
    outBE datum (corS datum 0) =
      (cSTPB datum (corS datum 1))⁻¹:=by
  change cSTPB datum
      (cSE datum (corS datum 0)) = _
  rw [cSECS, map_inv]

@[simp] private theorem outREPD :
    outRE datum (minPD datum) = (pluPE1 datum)⁻¹:=by
  rw [minPD, pluPE1, outREO,
    outBECD, map_inv]

@[simp] private theorem outREPE :
    outRE datum (minPE1 datum) = pluPD datum:=by
  rw [minPE1, pluPD, outREO,
    outBECE]

@[simp] private theorem outREPC :
    outRE datum (minPC datum) = pluPC datum:=by
  rw [minPC, pluPC, outREO,
    outBECC]

@[simp] private theorem outREPT :
    outRE datum (minPT datum) = pluPK datum :=
  outRET datum

@[simp] private theorem outREPS :
    outRE datum (minPS datum) = (pluPS datum)⁻¹:=by
  rw [minPS, pluPS, outREO,
    outBECS, map_inv]

structure TheD where
  equiv:HMi datum ≃* HPlus datum
  map_d:equiv (minD datum) = (plusE datum)⁻¹
  map_e:equiv (minusE datum) = plusD datum
  map_c:equiv (minusC datum) = plusC datum
  map_t:equiv (minT datum) = plusK datum
  map_s1:equiv (minS datum) = (plusS2 datum)⁻¹

def theE:HMi datum ≃* HPlus datum :=
  (minPE datum).symm.trans
    ((outRE datum).trans (pluPE datum))

@[simp] theorem theEMD :
    theE datum (minD datum) = (plusE datum)⁻¹:=by
  change
    pluPE datum
        (outRE datum
          ((minPE datum).symm (minD datum))) = _
  rw [← minPEPD,
    (minPE datum).symm_apply_apply,
    outREPD, map_inv, pluPEPE]

@[simp] theorem theEME :
    theE datum (minusE datum) = plusD datum:=by
  change
    pluPE datum
        (outRE datum
          ((minPE datum).symm (minusE datum))) = _
  rw [← minPEPE,
    (minPE datum).symm_apply_apply,
    outREPE, pluPEPD]

@[simp] theorem theEMC :
    theE datum (minusC datum) = plusC datum:=by
  change
    pluPE datum
        (outRE datum
          ((minPE datum).symm (minusC datum))) = _
  rw [← minPEPC,
    (minPE datum).symm_apply_apply,
    outREPC, pluPEPC]

@[simp] theorem theEMT :
    theE datum (minT datum) = plusK datum:=by
  change
    pluPE datum
        (outRE datum
          ((minPE datum).symm (minT datum))) = _
  rw [← minPEPT,
    (minPE datum).symm_apply_apply,
    outREPT, pluPEPK]

@[simp] theorem theEMS :
    theE datum (minS datum) = (plusS2 datum)⁻¹:=by
  change
    pluPE datum
        (outRE datum
          ((minPE datum).symm (minS datum))) = _
  rw [← minPEPS,
    (minPE datum).symm_apply_apply,
    outREPS, map_inv, pluPEPS]

def theD:TheD datum where
  equiv:=theE datum
  map_d:=theEMD datum
  map_e:=theEME datum
  map_c:=theEMC datum
  map_t:=theEMT datum
  map_s1:=theEMS datum

variable (theta:TheD datum)

abbrev YSt:=HNNExtension (Gamma datum) (HMi datum) (HPlus datum) theta.equiv

def toY:Gamma datum →* YSt datum theta:=HNNExtension.of

def yL:YSt datum theta:=(HNNExtension.t:YSt datum theta)⁻¹

theorem toYI:Function.Injective (toY datum theta) :=
  HNNExtension.of_injective theta.equiv

private theorem yC (x:HMi datum) :
    (yL datum theta)⁻¹ * toY datum theta (x:Gamma datum) *
        yL datum theta =
      toY datum theta ((theta.equiv x:HPlus datum):Gamma datum):=by
  have h:=HNNExtension.t_mul_of (φ:=theta.equiv) x
  change HNNExtension.t * HNNExtension.of (x:Gamma datum) * HNNExtension.t⁻¹ = _
  rw [h]
  simp [toY]

theorem yCD :
    (yL datum theta)⁻¹ * toY datum theta (d datum) * yL datum theta =
      (toY datum theta (e datum))⁻¹:=by
  rw [show d datum = (minD datum:Gamma datum) by rfl]
  rw [yC, theta.map_d]
  rfl

theorem yCE :
    (yL datum theta)⁻¹ * toY datum theta (e datum) * yL datum theta =
      toY datum theta (d datum):=by
  rw [show e datum = (minusE datum:Gamma datum) by rfl]
  rw [yC, theta.map_e]
  rfl

theorem yCC :
    (yL datum theta)⁻¹ * toY datum theta (c datum) * yL datum theta =
      toY datum theta (c datum):=by
  rw [show c datum = (minusC datum:Gamma datum) by rfl]
  rw [yC, theta.map_c]
  rfl

theorem yCT :
    (yL datum theta)⁻¹ * toY datum theta (t datum) * yL datum theta =
      toY datum theta (k datum):=by
  rw [show t datum = (minT datum:Gamma datum) by rfl]
  rw [yC, theta.map_t]
  rfl

theorem yCS :
    (yL datum theta)⁻¹ * toY datum theta (s1 datum) * yL datum theta =
      (toY datum theta (s2 datum))⁻¹:=by
  rw [show s1 datum = (minS datum:Gamma datum) by rfl]
  rw [yC, theta.map_s1]
  rfl

end

end HY
end UU
end

-- The eleven-relator presentation and the reduction from the Thue problem.
namespace UU
namespace Eleven

open BIB (ranFF basI)
open BFM (modG toFM toFMEW evaTW)
open HY

private def conjWord (y w : Word n) : Word n :=
  Word.product [Word.inverse y, w, y]

@[simp] private theorem eval_conjWord {G : Type*} [Group G]
    (v : Fin n → G) (y w : Word n) :
    Word.eval v (conjWord y w) = (Word.eval v y)⁻¹ * Word.eval v w * Word.eval v y := by
  simp [conjWord, mul_assoc]

private abbrev D : Word 5 := Word.gen1 0
private abbrev S : Word 5 := Word.gen1 1
private abbrev C : Word 5 := Word.gen1 2
private abbrev T : Word 5 := Word.gen1 3
private abbrev Y : Word 5 := Word.gen1 4

private def sub : Fin 7 → Word 5 :=
  ![D, conjWord Y (Word.inverse D), S, conjWord Y (Word.inverse S), C, T, conjWord Y T]

private def keep : Fin 9 → Fin 14 := ![0, 1, 4, 6, 7, 8, 9, 10, 13]

def presentation (a : Thue.StandingDatum) : FP 5 11 where
  relator i :=
    if h : i.val < 9 then Word.substitute sub ((Borisov.presentation a).relator (keep ⟨i.val, h⟩))
    else if i = 9 then Word.relation (conjWord Y (sub 1)) D
    else Word.relation (conjWord Y C) C

private theorem comII {G : Type*} [Group G] (a b : G) :
    a⁻¹ * b⁻¹ * a * b = 1 ↔ Commute a b := by
  change a⁻¹ * b⁻¹ * a * b = 1 ↔ a * b = b * a
  rw [← mul_inv_rev, mul_assoc, inv_mul_eq_one, eq_comm]

private theorem survivors_imply_old {G : Type*} [Group G] (a : Thue.StandingDatum)
    (v : Fin 5 → G) (h : ∀ i, Word.eval v ((presentation a).relator i) = 1) :
    ∀ i, Word.eval v (Word.substitute sub ((Borisov.presentation a).relator i)) = 1 := by
  let x : Fin 7 → G := fun i => Word.eval v (sub i)
  let θ := MulAut.conj ((v 4)⁻¹)
  have θeq (z : G) : θ z = (v 4)⁻¹ * z * v 4 := by simp [θ]
  have hd : θ (x 0) = (x 1)⁻¹ := by
    change θ (Word.eval v D) = (Word.eval v (conjWord Y (Word.inverse D)))⁻¹
    rw [eval_conjWord, Word.evaI, Word.evaG, Word.evaG, θeq]
    group
  have hs : θ (x 2) = (x 3)⁻¹ := by
    change θ (Word.eval v S) = (Word.eval v (conjWord Y (Word.inverse S)))⁻¹
    rw [eval_conjWord, Word.evaI, Word.evaG, Word.evaG, θeq]
    group
  have ht : θ (x 5) = x 6 := by
    change θ (Word.eval v T) = Word.eval v (conjWord Y T)
    simp [θeq]
  have he : θ (x 1) = x 0 := by
    have h9 := h 9
    change Word.eval v (Word.relation (conjWord Y (sub 1)) D) = 1 at h9
    have heq := (Word.evaREOI v _ _).1 h9
    simpa [θeq, x, show sub 0 = D from rfl] using heq
  have hc : θ (x 4) = x 4 := by
    have h10 := h 10
    change Word.eval v (Word.relation (conjWord Y C) C) = 1 at h10
    have heq := (Word.evaREOI v _ _).1 h10
    simpa [θeq, x, show sub 4 = C from rfl] using heq
  have h0 := h 0
  have h1 := h 1
  have h4 := h 2
  have h9 := h 6
  have h10 := h 7
  change Word.eval v (Word.substitute sub (Borisov.sDR Borisov.s1W)) = 1 at h0
  change Word.eval v (Word.substitute sub (Borisov.sER Borisov.s1W)) = 1 at h1
  change Word.eval v (Word.substitute sub (Word.commutator Borisov.s1W Borisov.cWord)) = 1 at h4
  change Word.eval v (Word.substitute sub (Word.commutator Borisov.tWord Borisov.cWord)) = 1 at h9
  change Word.eval v (Word.substitute sub (Word.commutator Borisov.tWord Borisov.dWord)) = 1 at h10
  have hD : (x 2)⁻¹ * x 0 ^ 4 * x 2 = x 0 := by
    simpa [← mul_assoc, Borisov.sDR, Borisov.s1W, Borisov.dWord,
      mul_inv_eq_one] using h0
  have hE : (x 2)⁻¹ * x 1 * x 2 = x 1 ^ 4 := by
    simpa [← mul_assoc, Borisov.sER, Borisov.s1W, Borisov.eWord,
      mul_inv_eq_one] using h1
  have hD' : (x 3)⁻¹ * x 0 ^ 4 * x 3 = x 0 := by
    have hh : x 3 * x 0 * (x 3)⁻¹ = x 0 ^ 4 := by
      simpa only [map_mul, map_inv, map_pow, hs, he, inv_inv] using congrArg θ hE
    rw [← hh]
    group
  have hE' : (x 3)⁻¹ * x 1 * x 3 = x 1 ^ 4 := by
    have hh : x 3 * ((x 1)⁻¹) ^ 4 * (x 3)⁻¹ = (x 1)⁻¹ := by
      simpa only [map_mul, map_inv, map_pow, hs, hd, inv_inv] using congrArg θ hD
    have hi : x 1 = x 3 * x 1 ^ 4 * (x 3)⁻¹ := by
      simpa only [mul_inv_rev, inv_pow, inv_inv, mul_assoc] using (congrArg Inv.inv hh).symm
    calc
      (x 3)⁻¹ * x 1 * x 3 = (x 3)⁻¹ * (x 3 * x 1 ^ 4 * (x 3)⁻¹) * x 3 :=
        congrArg (fun q => (x 3)⁻¹ * q * x 3) hi
      _ = x 1 ^ 4 := by group
  have hsC : Commute (x 3) (x 4) := by
    have hh : Commute (x 2) (x 4) := (comII _ _).1 (by
      simpa only [Word.evaS, Word.evaC,
        Borisov.s1W, Borisov.cWord, Word.evaG] using h4)
    have hz : Commute (θ (x 2)) (θ (x 4)) := hh.map θ.toMonoidHom
    exact Commute.inv_left_iff.mp (by simpa only [hs, hc] using hz)
  have hkC : Commute (x 6) (x 4) := by
    have hh : Commute (x 5) (x 4) := (comII _ _).1 (by
      simpa only [Word.evaS, Word.evaC,
        Borisov.tWord, Borisov.cWord, Word.evaG] using h9)
    have hz : Commute (θ (x 5)) (θ (x 4)) := hh.map θ.toMonoidHom
    simpa only [ht, hc] using hz
  have hkE : Commute (x 6) (x 1) := by
    have hh : Commute (x 5) (x 0) := (comII _ _).1 (by
      simpa only [Word.evaS, Word.evaC,
        Borisov.tWord, Borisov.dWord, Word.evaG] using h10)
    have hz : Commute (θ (x 5)) (θ (x 0)) := hh.map θ.toMonoidHom
    exact Commute.inv_right_iff.mp (by simpa only [ht, hd] using hz)
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · change Word.eval v (Word.substitute sub (Borisov.sDR Borisov.s2W)) = 1
    simpa [← mul_assoc, Borisov.sDR, Borisov.s2W, Borisov.dWord,
      mul_inv_eq_one] using hD'
  · change Word.eval v (Word.substitute sub (Borisov.sER Borisov.s2W)) = 1
    simpa [← mul_assoc, Borisov.sER, Borisov.s2W, Borisov.eWord,
      mul_inv_eq_one] using hE'
  · exact h 2
  · change Word.eval v (Word.substitute sub (Word.commutator Borisov.s2W Borisov.cWord)) = 1
    simpa only [Word.evaS, Word.evaC,
      Borisov.s2W, Borisov.cWord, Word.evaG] using (comII _ _).2 hsC
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · exact h 7
  · change Word.eval v (Word.substitute sub (Word.commutator Borisov.kWord Borisov.cWord)) = 1
    simpa only [Word.evaS, Word.evaC,
      Borisov.kWord, Borisov.cWord, Word.evaG] using (comII _ _).2 hkC
  · change Word.eval v (Word.substitute sub (Word.commutator Borisov.kWord Borisov.eWord)) = 1
    simpa only [Word.evaS, Word.evaC,
      Borisov.kWord, Borisov.eWord, Word.evaG] using (comII _ _).2 hkE
  · exact h 8

noncomputable section
private def modelVal (a : Thue.StandingDatum) : Fin 5 → YSt a (theD a) :=
  ![toY a _ (d a), toY a _ (s1 a), toY a _ (c a),
    toY a _ (t a), yL a _]

private theorem oldVal (a : Thue.StandingDatum) :
    (fun i => Word.eval (modelVal a) (sub i)) =
      (toY a (theD a)) ∘ modG a (ranFF a) := by
  funext i
  have hd := yCD a (theD a)
  have hs := yCS a (theD a)
  fin_cases i
  · rfl
  · simpa [modelVal, sub, modG, Function.comp_def, e,
      mul_inv_rev, mul_assoc] using congrArg Inv.inv hd
  · rfl
  · simpa [modelVal, sub, modG, Function.comp_def, s2,
      mul_inv_rev, mul_assoc] using congrArg Inv.inv hs
  · rfl
  · rfl
  · simpa [modelVal, sub, modG, Function.comp_def, k, t] using
      yCT a (theD a)

set_option maxHeartbeats 900000 in
private theorem model_relators (a : Thue.StandingDatum) (i : Fin 11) :
    Word.eval (modelVal a) ((presentation a).relator i) = 1 := by
  have h (j : Fin 14) :
      Word.eval (modelVal a) (Word.substitute sub ((Borisov.presentation a).relator j)) = 1 := by
    rw [Word.evaS, oldVal, ← Word.mapE1, ← toFMEW,
      FP.relator_eq_one, map_one, map_one]
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 4
  · exact h 6
  · exact h 7
  · exact h 8
  · exact h 9
  · exact h 10
  · exact h 13
  · change Word.eval (modelVal a) (Word.relation (conjWord Y (sub 1)) D) = 1
    rw [Word.evaREOI, eval_conjWord]
    have he := congrFun (oldVal a) (1 : Fin 7)
    change Word.eval (modelVal a) (sub 1) = toY a _ (e a) at he
    rw [he]
    exact yCE a (theD a)
  · change Word.eval (modelVal a) (Word.relation (conjWord Y C) C) = 1
    rw [Word.evaREOI, eval_conjWord]
    exact yCC a (theD a)

private theorem simulation (a : Thue.StandingDatum) (q : List (Fin 2)) :
    ThuE (Thue.sysO a.F a.E) q a.P ↔
      (presentation a).wordProblem (Word.substitute sub (Borisov.tesW q)) := by
  let P := presentation a
  let B := Borisov.presentation a
  rw [FP.worPIEWEO]
  constructor
  · intro h
    let v : Fin 5 → P.Group := fun i => PresentedGroup.of i
    let x : Fin 7 → P.Group := fun i => Word.eval v (sub i)
    let f := B.homOR x (by
      intro i
      rw [← Word.evaS]
      exact survivors_imply_old a v P.relator_eq_one i)
    have hB := (B.worPIEWEO _).1 (Borisov.criF a q h)
    change Word.eval v (Word.substitute sub (Borisov.tesW q)) = 1
    rw [Word.evaS]
    simpa only [f, FP.homOREW, map_one] using congrArg f hB
  · intro h
    let f := P.homOR (modelVal a) (model_relators a)
    change P.evalWord (Word.substitute sub (Borisov.tesW q)) = 1 at h
    have hy : Word.eval (modelVal a) (Word.substitute sub (Borisov.tesW q)) = 1 := by
      simpa only [f, FP.homOREW, map_one] using congrArg f h
    rw [Word.evaS, oldVal, ← Word.mapE1, map_eq_one_iff _ (toYI a _),
      evaTW] at hy
    let free := ranFF a
    have hLemma : BC.BorL a free := by
      apply BL.borLOC
      exact BPCC.pinCOS a free
        (BCS.souCSOPSP a
          (BCSC.uAPOCE a)
          (BMFS.uRCLO a))
        (BCS.tarCSOPSP a
          (BCSC.vAPOCE a)
          (BMFS.vRCLO a))
    exact BCC.modTEOITE a free (basI a) hLemma q hy

end

private theorem testComputable : Computable (Word.substitute sub ∘ Borisov.tesW) := by
  have hsub : Primrec (Word.substitute sub) :=
    Primrec.list_flatMap Primrec.id
      ((Primrec.dom_finite (fun x : Fin 7 × Bool =>
        if x.2 then sub x.1 else Word.inverse (sub x.1))).comp Primrec.snd).to₂
  have hp : Primrec Borisov.posW :=
    Primrec.list_flatMap Primrec.id
      ((Primrec.dom_finite (fun i : Fin 2 =>
        if i = 0 then Borisov.s1W else Borisov.s2W)).comp Primrec.snd).to₂
  have hi : Primrec (@Word.inverse 7) :=
    Primrec.list_map Primrec.list_reverse
      ((Primrec.pair (Primrec.fst : Primrec (Prod.fst : Fin 7 × Bool → Fin 7))
        (Primrec.not.comp Primrec.snd)).comp Primrec.snd).to₂
  have hq := Primrec.list_append.comp (hi.comp hp)
    (Primrec.list_append.comp (Primrec.const Borisov.tWord) hp)
  have ht := Primrec.list_append.comp (hi.comp hq)
    (Primrec.list_append.comp (Primrec.const (Word.inverse Borisov.kWord))
      (Primrec.list_append.comp hq (Primrec.const Borisov.kWord)))
  exact (hsub.comp (ht.of_eq (by intro q; simp [Borisov.tesW, Word.commutator, Word.product, Word.mul]))).to_comp

theorem exists_bad :
    ∃ relators : Fin 11 → List (Fin 5 × Bool),
      ¬ ComputablePred (fun w : List (Fin 5 × Bool) =>
        PresentedGroup.mk (Set.range fun i => FreeGroup.mk (relators i)) (FreeGroup.mk w) = 1) := by
  obtain ⟨a⟩ := Thue.exists_standingDatum
  refine ⟨(presentation a).relator, ?_⟩
  change ¬ ComputablePred (presentation a).wordProblem
  exact notCPOMOR a.undecidable
    ⟨Word.substitute sub ∘ Borisov.tesW, testComputable, simulation a⟩

end Eleven
end UU

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107357.main) := by
  intro hall
  obtain ⟨relators, hbad⟩ := UU.Eleven.exists_bad
  exact hbad (hall 5 11 (by decide) (fun i => FreeGroup.mk (relators i)))
