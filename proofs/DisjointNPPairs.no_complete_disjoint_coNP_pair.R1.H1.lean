import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1
import Mathlib

/-!
Proof of `OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1.H1`:
Uniform computable enumeration of:
1. `coNP` verifiers `(R, c, d)` with `Computable R, c, d`, `∀ i, IsPolyTime (R (i, ·))`,
   and completeness for all `L ∈ coNP`.
2. Polynomial-time functions `(F, c, d)` with `Computable F, c, d`, `∀ k, IsPolyTime (F (k, ·))`,
   explicit output-length bound, and completeness for all `IsPolyTime` maps `List Bool → List Bool`.
-/

open ComplexityTheory DisjointNPPairs Computability Turing StateTransition

namespace DisjCoNPH1

/- ### Section 1: Flat universal `TM2` codes, `Primrec` interpreter, and Horner polynomials -/

/-- Encodable flat `TM2` specification:
`([nK0, nΓ0, nΛ0, nσ0, k1raw, outFlipBit], progRows)` with
`nK = nK0 + 1`, `nΓ = nΓ0 + 2`, `nΛ = nΛ0 + 1`, `nσ = nσ0 + 1`,
`k₀ = 0`, `k₁ = k1raw % nK`, `main = 0`, `initialState = 0`,
and each row `[tag, a, b, tbl...]` decoding to `(tag, a, b, tbl)`. -/
private abbrev SpecCode := List ℕ × List (List ℕ)

private abbrev SpecCode.nK (s : SpecCode) : ℕ := s.1.getD 0 0 + 1
private abbrev SpecCode.nΓ (s : SpecCode) : ℕ := s.1.getD 1 0 + 2
private abbrev SpecCode.nΛ (s : SpecCode) : ℕ := s.1.getD 2 0 + 1
private abbrev SpecCode.nσ (s : SpecCode) : ℕ := s.1.getD 3 0 + 1
private abbrev SpecCode.k₁ (s : SpecCode) : ℕ := s.1.getD 4 0 % s.nK
private abbrev SpecCode.outFlip (s : SpecCode) : Bool := decide (s.1.getD 5 0 ≠ 0)
private abbrev SpecCode.prog (s : SpecCode) : List (ℕ × ℕ × ℕ × List ℕ) :=
  s.2.map fun l => (l.getD 0 0, l.getD 1 0, l.getD 2 0, l.drop 3)

private def defaultSpec : SpecCode := ([], [])

private def encodeSpec (s : SpecCode) : ℕ :=
  @Encodable.encode SpecCode Primcodable.toEncodable s

private def decodeSpec (n : ℕ) : SpecCode :=
  (@Encodable.decode SpecCode Primcodable.toEncodable n).getD defaultSpec

private lemma decodeSpec_encode (s : SpecCode) : decodeSpec (encodeSpec s) = s := by
  dsimp only [decodeSpec, encodeSpec]
  rw [@Encodable.encodek SpecCode Primcodable.toEncodable s]
  rfl

private lemma primrec_decodeSpec : Primrec decodeSpec :=
  Primrec.option_getD.comp (Primrec.decode (α := SpecCode)) (Primrec.const defaultSpec)

private def setAt {α : Type*} (L : List α) (idx : ℕ) (val : α) : List α :=
  L.take idx ++ val :: L.drop (idx + 1)

private lemma primrec_setAt {α β : Type*} [Primcodable α] [Primcodable β]
    {fL : α → List β} {fi : α → ℕ} {fv : α → β}
    (hfL : Primrec fL) (hfi : Primrec fi) (hfv : Primrec fv) :
    Primrec (fun a => setAt (fL a) (fi a) (fv a)) := by
  have htake : Primrec (fun a => (fL a).take (fi a)) := by
    have h := Primrec.list_take.comp hfi hfL
    exact h
  have hdrop : Primrec (fun a => (fL a).drop (fi a + 1)) := by
    have h := Primrec.list_drop.comp (Primrec.succ.comp hfi) hfL
    exact h
  exact Primrec.list_append.comp htake (Primrec.list_cons.comp hfv hdrop)

private lemma length_setAt {α : Type*} (L : List α) {idx : ℕ} (hidx : idx < L.length) (val : α) :
    (setAt L idx val).length = L.length := by
  simp only [setAt, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

private lemma getElem?_setAt {α : Type*} (L : List α) {idx : ℕ} (hidx : idx < L.length)
    (val : α) (j : ℕ) :
    (setAt L idx val)[j]? = if j = idx then some val else L[j]? := by
  simp only [setAt]
  by_cases hlt : j < idx
  · have hne : j ≠ idx := by omega
    rw [if_neg hne, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hlt]
  · by_cases heq : j = idx
    · subst heq
      rw [if_pos rfl, List.getElem?_append_right (by simp [Nat.le_of_lt hidx])]
      simp [Nat.min_eq_left (Nat.le_of_lt hidx)]
    · have hgt : idx < j := by omega
      rw [if_neg heq, List.getElem?_append_right (by simp; omega)]
      have hlen : (L.take idx).length = idx := by simp [Nat.min_eq_left (Nat.le_of_lt hidx)]
      rw [hlen]
      obtain ⟨d, hd⟩ : ∃ d, j - idx = d + 1 := ⟨j - idx - 1, by omega⟩
      rw [hd, List.getElem?_cons_succ, List.getElem?_drop]
      congr 1
      omega

private lemma getD_setAt {α : Type*} (L : List α) {idx : ℕ} (hidx : idx < L.length)
    (val d : α) (j : ℕ) :
    (setAt L idx val).getD j d = if j = idx then val else L.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, getElem?_setAt L hidx]
  split_ifs <;> rfl

private def symCode (nΓ : ℕ) (o : Option ℕ) : ℕ :=
  Option.casesOn (motive := fun _ => ℕ) o 0 (fun x => if x < nΓ then x + 1 else 0)

private def rawStep (s : SpecCode) (cfg : Option ℕ × ℕ × List (List ℕ)) :
    Option ℕ × ℕ × List (List ℕ) :=
  match cfg.1 with
  | none => cfg
  | some l =>
    let instr := s.prog.getD l (6, 0, 0, [])
    let tag := instr.1
    let a := instr.2.1
    let b := instr.2.2.1
    let tbl := instr.2.2.2
    let v := cfg.2.1
    let stks := cfg.2.2
    if tag = 0 then
      let k := a % s.nK
      let sym := tbl.getD v 0 % s.nΓ
      (some (b % s.nΛ), v, setAt stks k (sym :: stks.getD k []))
    else if tag = 1 then
      let k := a % s.nK
      let rc := symCode s.nΓ (stks.getD k []).head?
      let v' := tbl.getD (v * (s.nΓ + 1) + rc) 0 % s.nσ
      (some (b % s.nΛ), v', stks)
    else if tag = 2 then
      let k := a % s.nK
      let stk := stks.getD k []
      let rc := symCode s.nΓ stk.head?
      let v' := tbl.getD (v * (s.nΓ + 1) + rc) 0 % s.nσ
      (some (b % s.nΛ), v', setAt stks k stk.tail)
    else if tag = 3 then
      let v' := tbl.getD v 0 % s.nσ
      (some (b % s.nΛ), v', stks)
    else if tag = 4 then
      let nxt := if tbl.getD v 0 = 0 then b % s.nΛ else a % s.nΛ
      (some nxt, v, stks)
    else if tag = 5 then
      (some (tbl.getD v 0 % s.nΛ), v, stks)
    else
      (none, v, stks)

private lemma primrec_rawStep :
    Primrec (fun p : SpecCode × (Option ℕ × ℕ × List (List ℕ)) => rawStep p.1 p.2) := by
  let P := (SpecCode × (Option ℕ × ℕ × List (List ℕ))) × ℕ
  have hs : Primrec (fun q : P => q.1.1) := Primrec.fst.comp Primrec.fst
  have hcfg : Primrec (fun q : P => q.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun q : P => q.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hcfg)
  have hstks : Primrec (fun q : P => q.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp hcfg)
  have hs1 : Primrec (fun q : P => q.1.1.1) := Primrec.fst.comp hs
  have hs2 : Primrec (fun q : P => q.1.1.2) := Primrec.snd.comp hs
  have hnK : Primrec (fun q : P => q.1.1.nK) :=
    Primrec.succ.comp ((Primrec.list_getD 0).comp hs1 (Primrec.const 0))
  have hnΓ : Primrec (fun q : P => q.1.1.nΓ) :=
    Primrec.nat_add.comp ((Primrec.list_getD 0).comp hs1 (Primrec.const 1)) (Primrec.const 2)
  have hnΛ : Primrec (fun q : P => q.1.1.nΛ) :=
    Primrec.succ.comp ((Primrec.list_getD 0).comp hs1 (Primrec.const 2))
  have hnσ : Primrec (fun q : P => q.1.1.nσ) :=
    Primrec.succ.comp ((Primrec.list_getD 0).comp hs1 (Primrec.const 3))
  have hprog : Primrec (fun q : P => q.1.1.prog) :=
    Primrec.list_map hs2
      (Primrec.pair ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0))
        (Primrec.pair ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 1))
          (Primrec.pair ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 2))
            (Primrec.list_drop.comp (Primrec.const 3) Primrec.snd)))).to₂
  have hinstr : Primrec (fun q : P => q.1.1.prog.getD q.2 (6, 0, 0, [])) :=
    (Primrec.list_getD (6, 0, 0, [])).comp hprog Primrec.snd
  have htag : Primrec (fun q : P => (q.1.1.prog.getD q.2 (6, 0, 0, [])).1) := Primrec.fst.comp hinstr
  have ha : Primrec (fun q : P => (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hinstr)
  have hb : Primrec (fun q : P => (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hinstr))
  have htbl : Primrec (fun q : P => (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hinstr))
  have hk : Primrec (fun q : P => (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) :=
    Primrec.nat_mod.comp ha hnK
  have hbnΛ : Primrec (fun q : P => (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ) :=
    Primrec.nat_mod.comp hb hnΛ
  have hanΛ : Primrec (fun q : P => (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nΛ) :=
    Primrec.nat_mod.comp ha hnΛ
  have hstk : Primrec (fun q : P => q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []) :=
    (Primrec.list_getD ([] : List ℕ)).comp hstks hk
  have hhead : Primrec (fun q : P => (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).head?) :=
    Primrec.list_head?.comp hstk
  have hrc : Primrec (fun q : P =>
      symCode q.1.1.nΓ (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).head?) := by
    refine Primrec.option_casesOn hhead (Primrec.const 0) ?_
    exact (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (hnΓ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) (Primrec.const 0)).to₂
  have hidx : Primrec (fun q : P =>
      q.1.2.2.1 * (q.1.1.nΓ + 1) +
        symCode q.1.1.nΓ (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).head?) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hv (Primrec.succ.comp hnΓ)) hrc
  have htblv : Primrec (fun q : P => (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD q.1.2.2.1 0) :=
    (Primrec.list_getD 0).comp htbl hv
  have hv_pp : Primrec (fun q : P =>
      (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD
        (q.1.2.2.1 * (q.1.1.nΓ + 1) +
          symCode q.1.1.nΓ (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).head?)
        0 % q.1.1.nσ) :=
    Primrec.nat_mod.comp ((Primrec.list_getD 0).comp htbl hidx) hnσ
  have hbr0 : Primrec (fun q : P =>
      (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ),
       q.1.2.2.1,
       setAt q.1.2.2.2 ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK)
         (((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD q.1.2.2.1 0 % q.1.1.nΓ) ::
           q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []))) :=
    Primrec.pair (Primrec.option_some.comp hbnΛ)
      (Primrec.pair hv (primrec_setAt hstks hk (Primrec.list_cons.comp (Primrec.nat_mod.comp htblv hnΓ) hstk)))
  have hbr1 : Primrec (fun q : P =>
      (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ),
       (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD
         (q.1.2.2.1 * (q.1.1.nΓ + 1) +
           symCode q.1.1.nΓ (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).head?)
         0 % q.1.1.nσ,
       q.1.2.2.2)) :=
    Primrec.pair (Primrec.option_some.comp hbnΛ) (Primrec.pair hv_pp hstks)
  have hbr2 : Primrec (fun q : P =>
      (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ),
       (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD
         (q.1.2.2.1 * (q.1.1.nΓ + 1) +
           symCode q.1.1.nΓ (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).head?)
         0 % q.1.1.nσ,
       setAt q.1.2.2.2 ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK)
         (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).tail)) :=
    Primrec.pair (Primrec.option_some.comp hbnΛ)
      (Primrec.pair hv_pp (primrec_setAt hstks hk (Primrec.list_tail.comp hstk)))
  have hbr3 : Primrec (fun q : P =>
      (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ),
       (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD q.1.2.2.1 0 % q.1.1.nσ,
       q.1.2.2.2)) :=
    Primrec.pair (Primrec.option_some.comp hbnΛ) (Primrec.pair (Primrec.nat_mod.comp htblv hnσ) hstks)
  have hbr4 : Primrec (fun q : P =>
      (some (if (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD q.1.2.2.1 0 = 0
         then (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ
         else (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nΛ),
       q.1.2.2.1, q.1.2.2.2)) :=
    Primrec.pair (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htblv (Primrec.const 0)) hbnΛ hanΛ))
      (Primrec.pair hv hstks)
  have hbr5 : Primrec (fun q : P =>
      (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD q.1.2.2.1 0 % q.1.1.nΛ),
       q.1.2.2.1, q.1.2.2.2)) :=
    Primrec.pair (Primrec.option_some.comp (Primrec.nat_mod.comp htblv hnΛ)) (Primrec.pair hv hstks)
  have hbr6 : Primrec (fun q : P => ((none : Option ℕ), q.1.2.2.1, q.1.2.2.2)) :=
    Primrec.pair (Primrec.const (none : Option ℕ)) (Primrec.pair hv hstks)
  have hsome : Primrec₂ (fun (p : SpecCode × (Option ℕ × ℕ × List (List ℕ))) (l : ℕ) =>
      let q : P := (p, l)
      let tag := (q.1.1.prog.getD q.2 (6, 0, 0, [])).1
      if tag = 0 then
        (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ),
         q.1.2.2.1,
         setAt q.1.2.2.2 ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK)
           (((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD q.1.2.2.1 0 % q.1.1.nΓ) ::
             q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []))
      else if tag = 1 then
        (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ),
         (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD
           (q.1.2.2.1 * (q.1.1.nΓ + 1) +
             symCode q.1.1.nΓ (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).head?)
           0 % q.1.1.nσ,
         q.1.2.2.2)
      else if tag = 2 then
        (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ),
         (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD
           (q.1.2.2.1 * (q.1.1.nΓ + 1) +
             symCode q.1.1.nΓ (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).head?)
           0 % q.1.1.nσ,
         setAt q.1.2.2.2 ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK)
           (q.1.2.2.2.getD ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nK) []).tail)
      else if tag = 3 then
        (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ),
         (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD q.1.2.2.1 0 % q.1.1.nσ,
         q.1.2.2.2)
      else if tag = 4 then
        (some (if (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD q.1.2.2.1 0 = 0
           then (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.1 % q.1.1.nΛ
           else (q.1.1.prog.getD q.2 (6, 0, 0, [])).2.1 % q.1.1.nΛ),
         q.1.2.2.1, q.1.2.2.2)
      else if tag = 5 then
        (some ((q.1.1.prog.getD q.2 (6, 0, 0, [])).2.2.2.getD q.1.2.2.1 0 % q.1.1.nΛ),
         q.1.2.2.1, q.1.2.2.2)
      else
        (none, q.1.2.2.1, q.1.2.2.2)) :=
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hbr0
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hbr1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hbr2
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hbr3
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hbr4
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) hbr5 hbr6)))))).to₂
  refine (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) Primrec.snd hsome).of_eq ?_
  rintro ⟨s, ⟨_ | l, v, stks⟩⟩ <;> rfl

private def specOutBit (s : SpecCode) (x : ℕ) : Bool :=
  if s.outFlip then decide (x = 0) else decide (x = 1)

private def rawInitCfg (s : SpecCode) (bits : List Bool) : Option ℕ × ℕ × List (List ℕ) :=
  (some 0, 0, setAt (List.replicate s.nK []) 0 (bits.map fun b => if b then 1 else 0))

private def runSpecBits (s : SpecCode) (T : ℕ) (bits : List Bool) : List Bool :=
  let fin := (rawStep s)^[T] (rawInitCfg s bits)
  (fin.2.2.getD s.k₁ []).map (specOutBit s)

private def decodeBitList : List Bool → List Bool
  | true :: b :: false :: rest => b :: decodeBitList rest
  | _ => []

private lemma decodeBitList_bitEncode (l : List Bool) :
    decodeBitList (BitstringEncoding.bitEncode l) = l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change decodeBitList (true :: b :: false :: BitstringEncoding.bitEncode t) = b :: t
    simp [decodeBitList, ih]

private lemma length_decodeBitList_le (l : List Bool) :
    (decodeBitList l).length ≤ l.length := by
  match l with
  | true :: b :: false :: rest =>
    simp only [decodeBitList, List.length_cons]
    have := length_decodeBitList_le rest
    omega
  | [] => simp [decodeBitList]
  | [a] => simp [decodeBitList]
  | [a, b] => simp [decodeBitList]
  | false :: b :: c :: rest => simp [decodeBitList]
  | true :: b :: true :: rest => simp [decodeBitList]

private def decodeBitListFuel : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, l =>
    match l with
    | true :: b :: false :: rest => b :: decodeBitListFuel n rest
    | _ => []

private lemma decodeBitListFuel_eq (n : ℕ) (l : List Bool) (hn : l.length ≤ n) :
    decodeBitListFuel n l = decodeBitList l := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ _ => simp at hn
  | succ n ih =>
    match l with
    | true :: b :: false :: rest =>
      simp only [decodeBitListFuel, decodeBitList]
      congr 1
      exact ih rest (by simp at hn; omega)
    | [] => rfl
    | [a] => cases a <;> rfl
    | [a, b] => cases a <;> cases b <;> rfl
    | false :: b :: c :: rest => rfl
    | true :: b :: true :: rest => rfl

private lemma primrec_decodeBitList : Primrec decodeBitList := by
  let step : List Bool × List Bool → List Bool × List Bool := fun p =>
    match p.1 with
    | true :: b :: false :: rest => (rest, b :: p.2)
    | _ => ([], p.2)
  have hstep_eq : ∀ (n : ℕ) (l acc : List Bool), l.length ≤ n →
      (step^[n] (l, acc)).2 = (decodeBitList l).reverse ++ acc := by
    intro n
    induction n with
    | zero =>
      intro l acc hl
      cases l with
      | nil => rfl
      | cons _ _ => simp at hl
    | succ n ih =>
      intro l acc hl
      have hnil : ∀ m u, (step^[m] ([], u)).2 = u := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro u; rw [Function.iterate_succ_apply]; exact ihm u
      rw [Function.iterate_succ_apply]
      match l with
      | true :: b :: false :: rest =>
        dsimp only [step, decodeBitList]
        rw [ih rest (b :: acc) (by simp at hl; omega)]
        simp [List.reverse_cons, List.append_assoc]
      | [] => dsimp only [step, decodeBitList]; rw [hnil]; rfl
      | [a] => cases a <;> (dsimp only [step, decodeBitList]; rw [hnil]; rfl)
      | [a, b] => cases a <;> cases b <;> (dsimp only [step, decodeBitList]; rw [hnil]; rfl)
      | false :: b :: c :: rest => dsimp only [step, decodeBitList]; rw [hnil]; rfl
      | true :: b :: true :: rest => dsimp only [step, decodeBitList]; rw [hnil]; rfl
  have hstep_prim : Primrec step := by
    have h1 : Primrec (fun p : List Bool × List Bool => p.1.head?) :=
      Primrec.list_head?.comp Primrec.fst
    have h2 : Primrec (fun p : List Bool × List Bool => p.1.tail.head?) :=
      Primrec.list_head?.comp (Primrec.list_tail.comp Primrec.fst)
    have h3 : Primrec (fun p : List Bool × List Bool => p.1.tail.tail.head?) :=
      Primrec.list_head?.comp (Primrec.list_tail.comp (Primrec.list_tail.comp Primrec.fst))
    have hrest : Primrec (fun p : List Bool × List Bool => p.1.tail.tail.tail) :=
      Primrec.list_tail.comp (Primrec.list_tail.comp (Primrec.list_tail.comp Primrec.fst))
    have hisSome : Primrec (fun p : List Bool × List Bool => p.1.tail.head?.isSome) :=
      (Primrec.option_casesOn h2 (Primrec.const false) (Primrec.const true).to₂).of_eq fun p => by
        cases p.1.tail.head? <;> rfl
    have hcond : PrimrecPred (fun p : List Bool × List Bool =>
        p.1.head? = some true ∧ p.1.tail.head?.isSome ∧ p.1.tail.tail.head? = some false) :=
      (Primrec.eq.comp h1 (Primrec.const (some true))).and
        ((Primrec.eq.comp hisSome (Primrec.const true)).and
          (Primrec.eq.comp h3 (Primrec.const (some false))))
    have hbval : Primrec (fun p : List Bool × List Bool => p.1.tail.head?.getD false) :=
      (Primrec.option_casesOn h2 (Primrec.const false) Primrec.snd.to₂).of_eq fun p => by
        cases p.1.tail.head? <;> rfl
    refine (Primrec.ite hcond
      (Primrec.pair hrest (Primrec.list_cons.comp hbval Primrec.snd))
      (Primrec.pair (Primrec.const ([] : List Bool)) Primrec.snd)).of_eq ?_
    rintro ⟨l, acc⟩
    match l with
    | true :: b :: false :: rest => simp [step]
    | [] => simp [step]
    | [a] => simp [step]
    | [a, b] => simp [step]
    | false :: b :: c :: rest => simp [step]
    | true :: b :: true :: rest => simp [step]
  have hiter : Primrec (fun l : List Bool => (step^[l.length] (l, ([] : List Bool))).2.reverse) :=
    Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.nat_iterate Primrec.list_length
        (Primrec.pair .id (Primrec.const ([] : List Bool)))
        (hstep_prim.comp Primrec.snd).to₂))
  refine hiter.of_eq fun l => ?_
  rw [hstep_eq l.length l [] le_rfl]
  simp

private lemma rawStep_len_le (s : SpecCode) (cfg : Option ℕ × ℕ × List (List ℕ)) (k : ℕ)
    (hL : cfg.2.2.length = s.nK) :
    (rawStep s cfg).2.2.length = s.nK ∧
    ((rawStep s cfg).2.2.getD k []).length ≤ (cfg.2.2.getD k []).length + 1 := by
  rcases cfg with ⟨_ | l, v, stks⟩
  · exact ⟨hL, Nat.le_succ _⟩
  · simp only at hL
    dsimp only [rawStep]
    split_ifs with h0 h1 h2 h3 h4 h5
    · have hklt : (s.prog.getD l (6, 0, 0, [])).2.1 % s.nK < stks.length := by
        rw [hL]; exact Nat.mod_lt _ (Nat.succ_pos _)
      refine ⟨length_setAt stks hklt _ |>.trans hL, ?_⟩
      rw [getD_setAt stks hklt]
      split_ifs with hk
      · subst hk; simp
      · omega
    · exact ⟨hL, Nat.le_succ _⟩
    · have hklt : (s.prog.getD l (6, 0, 0, [])).2.1 % s.nK < stks.length := by
        rw [hL]; exact Nat.mod_lt _ (Nat.succ_pos _)
      refine ⟨length_setAt stks hklt _ |>.trans hL, ?_⟩
      rw [getD_setAt stks hklt]
      split_ifs with hk
      · subst hk; simp; omega
      · omega
    · exact ⟨hL, Nat.le_succ _⟩
    · exact ⟨hL, Nat.le_succ _⟩
    · exact ⟨hL, Nat.le_succ _⟩
    · exact ⟨hL, Nat.le_succ _⟩
    · exact ⟨hL, Nat.le_succ _⟩

private lemma rawStep_iter_len_le (s : SpecCode) (T : ℕ) (cfg : Option ℕ × ℕ × List (List ℕ))
    (k : ℕ) (hL : cfg.2.2.length = s.nK) :
    ((rawStep s)^[T] cfg).2.2.length = s.nK ∧
    (((rawStep s)^[T] cfg).2.2.getD k []).length ≤ (cfg.2.2.getD k []).length + T := by
  induction T generalizing cfg with
  | zero => exact ⟨hL, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h1 := rawStep_len_le s cfg k hL
    have h2 := ih (rawStep s cfg) h1.1
    exact ⟨h2.1, by omega⟩

private lemma length_runSpecBits_le (s : SpecCode) (T : ℕ) (bits : List Bool) :
    (runSpecBits s T bits).length ≤ bits.length + T := by
  dsimp only [runSpecBits]
  rw [List.length_map]
  have hinitL : (rawInitCfg s bits).2.2.length = s.nK := by
    dsimp only [rawInitCfg]
    rw [length_setAt _ (by simp), List.length_replicate]
  have h1 := (rawStep_iter_len_le s T (rawInitCfg s bits) s.k₁ hinitL).2
  have h2 : ((rawInitCfg s bits).2.2.getD s.k₁ []).length ≤ bits.length := by
    dsimp only [rawInitCfg]
    rw [getD_setAt _ (by simp)]
    split_ifs
    · simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp
  omega

private def evalPolyCoeffs : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, n => c + n * evalPolyCoeffs cs n

private noncomputable def polyOfCoeffs : List ℕ → Polynomial ℕ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfCoeffs cs

private lemma eval_polyOfCoeffs (cs : List ℕ) (n : ℕ) :
    (polyOfCoeffs cs).eval n = evalPolyCoeffs cs n := by
  induction cs with
  | nil => simp [polyOfCoeffs, evalPolyCoeffs]
  | cons c t ih => simp [polyOfCoeffs, evalPolyCoeffs, ih]

private lemma evalPolyCoeffs_le (cs : List ℕ) (n : ℕ) :
    evalPolyCoeffs cs n ≤ cs.sum * (n + 1) ^ cs.length := by
  induction cs with
  | nil => simp [evalPolyCoeffs]
  | cons c t ih =>
    simp only [evalPolyCoeffs, List.sum_cons, List.length_cons, pow_succ']
    have h1 : n * evalPolyCoeffs t n ≤ (n + 1) * (t.sum * (n + 1) ^ t.length) :=
      Nat.mul_le_mul (Nat.le_succ n) ih
    have h2 : c ≤ c * ((n + 1) * (n + 1) ^ t.length) :=
      Nat.le_mul_of_pos_right c (Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos (Nat.succ_pos n)))
    have h3 : (c + t.sum) * ((n + 1) * (n + 1) ^ t.length) =
        c * ((n + 1) * (n + 1) ^ t.length) + (n + 1) * (t.sum * (n + 1) ^ t.length) := by ring
    omega

private lemma exists_polyOfCoeffs (p : Polynomial ℕ) : ∃ cs : List ℕ, polyOfCoeffs cs = p := by
  suffices h : ∀ k (q : Polynomial ℕ), (∀ j ≥ k, q.coeff j = 0) → ∃ cs, polyOfCoeffs cs = q by
    exact h (p.natDegree + 1) p (fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  intro k
  induction k with
  | zero =>
    intro q hq
    refine ⟨[], ?_⟩
    ext j
    simp [polyOfCoeffs, hq j (Nat.zero_le j)]
  | succ k ih =>
    intro q hq
    have hdiv : ∀ j ≥ k, q.divX.coeff j = 0 := by
      intro j hj
      rw [Polynomial.coeff_divX]
      exact hq (j + 1) (by omega)
    obtain ⟨cs, hcs⟩ := ih q.divX hdiv
    refine ⟨q.coeff 0 :: cs, ?_⟩
    simp only [polyOfCoeffs, hcs]
    rw [mul_comm Polynomial.X, add_comm]
    exact Polynomial.divX_mul_X_add q

private lemma primrec_evalPolyCoeffs :
    Primrec (fun p : List ℕ × ℕ => evalPolyCoeffs p.1 p.2) := by
  have heq : (fun p : List ℕ × ℕ => evalPolyCoeffs p.1 p.2) =
      fun p => p.1.foldr (fun c acc => c + p.2 * acc) 0 := by
    funext ⟨cs, n⟩
    induction cs with
    | nil => rfl
    | cons c t ih => simp [evalPolyCoeffs, ih]
  rw [heq]
  have hf : Primrec₂ (fun (p : List ℕ × ℕ) (q : ℕ × ℕ) => q.1 + p.2 * q.2) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
  exact Primrec.list_foldr Primrec.fst (Primrec.const 0) hf

private lemma primrec_delimit : Primrec BitstringEncoding.delimit := by
  have heq : BitstringEncoding.delimit =
      fun l => l.foldr (fun b acc => true :: b :: acc) [false] := by
    funext l
    induction l with
    | nil => rfl
    | cons b t ih => simp [BitstringEncoding.delimit, ih]
  rw [heq]
  have hf : Primrec₂ (fun (_ : List Bool) (p : Bool × List Bool) => true :: p.1 :: p.2) :=
    (Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  exact (Primrec.list_foldr (Primrec.id : Primrec (fun l : List Bool => l))
    (Primrec.const ([false] : List Bool)) hf).of_eq fun _ => rfl

private lemma primrec_bitEncode_listBool :
    Primrec (BitstringEncoding.bitEncode : List Bool → List Bool) := by
  have heq : (BitstringEncoding.bitEncode : List Bool → List Bool) =
      fun l => l.flatMap (fun b => [true, b, false]) := by
    funext l
    induction l with
    | nil => rfl
    | cons b t ih =>
      change BitstringEncoding.delimit [b] ++ BitstringEncoding.bitEncode t =
        [true, b, false] ++ t.flatMap (fun b => [true, b, false])
      rw [ih]; rfl
  rw [heq]
  refine Primrec.list_flatMap .id ?_
  exact (Primrec.list_cons.comp (Primrec.const true)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [false]))).to₂

private lemma primrec_bitEncode_pair :
    Primrec (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool) := by
  have heq : (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool) =
      fun p => BitstringEncoding.delimit (BitstringEncoding.bitEncode p.1) ++
        BitstringEncoding.bitEncode p.2 := funext fun _ => rfl
  rw [heq]
  exact Primrec.list_append.comp
    (primrec_delimit.comp (primrec_bitEncode_listBool.comp Primrec.fst))
    (primrec_bitEncode_listBool.comp Primrec.snd)

private lemma primrec_nat_pow : Primrec (fun p : ℕ × ℕ => p.1 ^ p.2) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma primrec_nat_ble : Primrec (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine (Primrec.nat_casesOn Primrec.nat_sub (Primrec.const true) (Primrec.const false).to₂).of_eq ?_
  intro p
  rcases e : p.1 - p.2 with - | n
  · simp [Nat.sub_eq_zero_iff_le.1 e]
  · simp [e, not_le.2 (Nat.lt_of_sub_eq_succ e)]

private lemma primrec_runSpecBits :
    Primrec (fun p : SpecCode × ℕ × List Bool => runSpecBits p.1 p.2.1 p.2.2) := by
  have hbits_elem : Primrec (fun p : List Bool × Bool => if p.2 then 1 else 0) :=
    (Primrec.cond (Primrec.snd : Primrec (fun p : List Bool × Bool => p.2))
      (Primrec.const 1) (Primrec.const 0)).of_eq fun p => by cases p.2 <;> rfl
  have hbits_map : Primrec (fun bits : List Bool => bits.map (fun b => if b then 1 else 0)) :=
    Primrec.list_map .id hbits_elem.to₂
  have hrep : Primrec (fun n : ℕ => List.replicate n ([] : List ℕ)) :=
    (Primrec.nat_iterate .id (Primrec.const ([] : List (List ℕ)))
      (Primrec.list_cons.comp (Primrec.const ([] : List ℕ)) Primrec.snd).to₂).of_eq fun n => by
        induction n with
        | zero => rfl
        | succ n ih => dsimp only [id_eq] at ih ⊢; rw [Function.iterate_succ_apply', ih]; rfl
  have hs1 : Primrec (fun p : SpecCode × ℕ × List Bool => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hnK : Primrec (fun p : SpecCode × ℕ × List Bool => p.1.nK) :=
    Primrec.succ.comp ((Primrec.list_getD 0).comp hs1 (Primrec.const 0))
  have hinit : Primrec (fun p : SpecCode × ℕ × List Bool => rawInitCfg p.1 p.2.2) :=
    Primrec.pair (Primrec.const (some 0))
      (Primrec.pair (Primrec.const 0)
        (primrec_setAt (hrep.comp hnK)
          (Primrec.const 0) (hbits_map.comp (Primrec.snd.comp Primrec.snd))))
  have hiter : Primrec (fun p : SpecCode × ℕ × List Bool =>
      (rawStep p.1)^[p.2.1] (rawInitCfg p.1 p.2.2)) :=
    Primrec.nat_iterate (Primrec.fst.comp Primrec.snd) hinit
      (primrec_rawStep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
  have hk1 : Primrec (fun p : SpecCode × ℕ × List Bool => p.1.k₁) :=
    Primrec.nat_mod.comp ((Primrec.list_getD 0).comp hs1 (Primrec.const 4)) hnK
  have houtRaw : Primrec (fun p : SpecCode × ℕ × List Bool =>
      ((rawStep p.1)^[p.2.1] (rawInitCfg p.1 p.2.2)).2.2.getD p.1.k₁ []) :=
    (Primrec.list_getD ([] : List ℕ)).comp (Primrec.snd.comp (Primrec.snd.comp hiter)) hk1
  have hflip : Primrec (fun p : SpecCode × ℕ × List Bool => p.1.outFlip) :=
    (Primrec.nat_casesOn ((Primrec.list_getD 0).comp hs1 (Primrec.const 5))
      (Primrec.const false) (Primrec.const true).to₂).of_eq fun p => by
        dsimp only [SpecCode.outFlip]
        cases p.1.1.getD 5 0 <;> rfl
  have houtBit : Primrec₂ (fun (p : SpecCode × ℕ × List Bool) (x : ℕ) => specOutBit p.1 x) := by
    refine (Primrec.cond (hflip.comp Primrec.fst)
      (Primrec.eq.comp Primrec.snd (Primrec.const 0) |> fun h =>
        Primrec.ite h (Primrec.const true) (Primrec.const false))
      (Primrec.eq.comp Primrec.snd (Primrec.const 1) |> fun h =>
        Primrec.ite h (Primrec.const true) (Primrec.const false))).to₂.of_eq ?_
    intro p x
    dsimp only [specOutBit]
    cases p.1.outFlip <;> simp
  exact Primrec.list_map houtRaw houtBit

/- Universal enumerator definitions for `H1` -/

private def evalSpecBool (s : SpecCode) (cT dT : ℕ) (p : List Bool × List Bool) : Bool :=
  let bits := BitstringEncoding.bitEncode p
  (runSpecBits s (cT * (bits.length + 1) ^ dT) bits).head?.getD false

private def evalSpecList (s : SpecCode) (cT dT : ℕ) (x : List Bool) : List Bool :=
  let bits := BitstringEncoding.bitEncode x
  decodeBitList (runSpecBits s (cT * (bits.length + 1) ^ dT) bits)

private lemma primrec_runSpecCode :
    Primrec (fun p : ℕ × ℕ × List Bool => runSpecBits (decodeSpec p.1) p.2.1 p.2.2) :=
  primrec_runSpecBits.comp (Primrec.pair (primrec_decodeSpec.comp Primrec.fst) Primrec.snd)

private def decodeCoeffs (n : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ) n).getD []

private lemma primrec_decodeCoeffs : Primrec decodeCoeffs :=
  Primrec.option_getD.comp (Primrec.decode (α := List ℕ)) (Primrec.const ([] : List ℕ))

/-- Universal `coNP` verifier `R (i, (x, w))`:
`i` unpacks to `(specCode, cT, dT, coeffsCode)`. -/
private def univR (z : ℕ × (List Bool × List Bool)) : Bool :=
  let i := z.1
  let s := decodeSpec i.unpair.1
  let cT := i.unpair.2.unpair.1
  let dT := i.unpair.2.unpair.2.unpair.1
  let cs := decodeCoeffs i.unpair.2.unpair.2.unpair.2
  decide (z.2.2.length ≤ evalPolyCoeffs cs z.2.1.length) && evalSpecBool s cT dT z.2

private def univCE (i : ℕ) : ℕ :=
  (decodeCoeffs i.unpair.2.unpair.2.unpair.2).sum

private def univDE (i : ℕ) : ℕ :=
  (decodeCoeffs i.unpair.2.unpair.2.unpair.2).length

/-- Universal poly-time map `F (k, x)`:
`k` unpacks to `(specCode, cT, dT)`. -/
private def univF (z : ℕ × List Bool) : List Bool :=
  let k := z.1
  let s := decodeSpec k.unpair.1
  let cT := k.unpair.2.unpair.1
  let dT := k.unpair.2.unpair.2
  evalSpecList s cT dT z.2

private def univCF (k : ℕ) : ℕ :=
  let cT := k.unpair.2.unpair.1
  let dT := k.unpair.2.unpair.2
  3 + cT * 3 ^ dT

private def univDF (k : ℕ) : ℕ :=
  k.unpair.2.unpair.2 + 1

private lemma bitEncode_listBool_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (BitstringEncoding.delimit [b] ++ BitstringEncoding.bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, ih]
    have h3 : (BitstringEncoding.delimit [b]).length = 3 := rfl
    omega

private lemma univF_length_le (k : ℕ) (x : List Bool) :
    (univF (k, x)).length ≤ univCF k * (x.length + 1) ^ univDF k := by
  dsimp only [univF, evalSpecList, univCF, univDF]
  set cT := k.unpair.2.unpair.1
  set dT := k.unpair.2.unpair.2
  have h1 := length_decodeBitList_le (runSpecBits (decodeSpec k.unpair.1)
    (cT * ((BitstringEncoding.bitEncode x).length + 1) ^ dT) (BitstringEncoding.bitEncode x))
  have h2 := length_runSpecBits_le (decodeSpec k.unpair.1)
    (cT * ((BitstringEncoding.bitEncode x).length + 1) ^ dT) (BitstringEncoding.bitEncode x)
  rw [bitEncode_listBool_length] at h1 h2 ⊢
  have h3 : 3 * x.length + 1 ≤ 3 * (x.length + 1) := by omega
  have hpow : (3 * x.length + 1) ^ dT ≤ 3 ^ dT * (x.length + 1) ^ dT := by
    calc (3 * x.length + 1) ^ dT
        ≤ (3 * (x.length + 1)) ^ dT := Nat.pow_le_pow_left h3 dT
      _ = 3 ^ dT * (x.length + 1) ^ dT := mul_pow 3 (x.length + 1) dT
  have hmul : cT * (3 * x.length + 1) ^ dT ≤ cT * 3 ^ dT * (x.length + 1) ^ dT := by
    have := Nat.mul_le_mul_left cT hpow
    rwa [← mul_assoc] at this
  have h1le : 1 ≤ (x.length + 1) ^ dT := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow1 : (x.length + 1) ^ dT ≤ (x.length + 1) ^ (dT + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dT)
  have hpow2 : x.length + 1 ≤ (x.length + 1) ^ (dT + 1) := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (pow_one _).symm
      _ ≤ (x.length + 1) ^ (dT + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le _))
  have hA : 3 * x.length ≤ 3 * (x.length + 1) ^ (dT + 1) := by
    have := Nat.mul_le_mul_left 3 hpow2; omega
  have hB : cT * 3 ^ dT * (x.length + 1) ^ dT ≤ cT * 3 ^ dT * (x.length + 1) ^ (dT + 1) :=
    Nat.mul_le_mul_left _ hpow1
  have hC : (3 + cT * 3 ^ dT) * (x.length + 1) ^ (dT + 1) =
      3 * (x.length + 1) ^ (dT + 1) + cT * 3 ^ dT * (x.length + 1) ^ (dT + 1) := by ring
  omega

private lemma computable_univCE : Computable univCE := by
  have hsum : Primrec (fun l : List ℕ => l.sum) := by
    have heq : (fun l : List ℕ => l.sum) = fun l => l.foldr (· + ·) 0 := by
      funext l; induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    rw [heq]
    exact Primrec.list_foldr (Primrec.id : Primrec (fun l : List ℕ => l)) (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hcs : Primrec (fun i : ℕ => decodeCoeffs i.unpair.2.unpair.2.unpair.2) :=
    primrec_decodeCoeffs.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))
  exact (hsum.comp hcs).to_comp

private lemma computable_univDE : Computable univDE := by
  have hcs : Primrec (fun i : ℕ => decodeCoeffs i.unpair.2.unpair.2.unpair.2) :=
    primrec_decodeCoeffs.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))
  exact (Primrec.list_length.comp hcs).to_comp

private lemma computable_univR : Computable univR := by
  have hi := (Primrec.fst : Primrec (fun z : ℕ × (List Bool × List Bool) => z.1))
  have hsnd := (Primrec.snd : Primrec (fun z : ℕ × (List Bool × List Bool) => z.2))
  have hsCode := Primrec.fst.comp (Primrec.unpair.comp hi)
  have hcT := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hi)))
  have hdT := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp hi)))))
  have hcs := primrec_decodeCoeffs.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
    (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hi))))))
  have hbits := primrec_bitEncode_pair.comp hsnd
  have hT := Primrec.nat_mul.comp hcT
    (primrec_nat_pow.comp (Primrec.pair (Primrec.succ.comp (Primrec.list_length.comp hbits)) hdT))
  have hrun := primrec_runSpecCode.comp (Primrec.pair hsCode (Primrec.pair hT hbits))
  have hbool := Primrec.option_getD.comp (Primrec.list_head?.comp hrun) (Primrec.const false)
  have hble := primrec_nat_ble.comp (Primrec.pair
    (Primrec.list_length.comp (Primrec.snd.comp hsnd))
    (primrec_evalPolyCoeffs.comp (Primrec.pair hcs (Primrec.list_length.comp (Primrec.fst.comp hsnd)))))
  have hfinal : Primrec univR :=
    (Primrec.cond hble hbool (Primrec.const false)).of_eq fun z => by
      dsimp only [univR, evalSpecBool]
      cases decide (z.2.2.length ≤ evalPolyCoeffs (decodeCoeffs z.1.unpair.2.unpair.2.unpair.2) z.2.1.length) <;> rfl
  exact hfinal.to_comp

private lemma computable_univCF : Computable univCF := by
  have hcT : Primrec (fun k : ℕ => k.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hdT : Primrec (fun k : ℕ => k.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  exact (Primrec.nat_add.comp (Primrec.const 3)
    (Primrec.nat_mul.comp hcT (primrec_nat_pow.comp (Primrec.pair (Primrec.const 3) hdT)))).to_comp

private lemma computable_univDF : Computable univDF :=
  (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).to_comp

private lemma computable_univF : Computable univF := by
  have hk := (Primrec.fst : Primrec (fun z : ℕ × List Bool => z.1))
  have hsCode := Primrec.fst.comp (Primrec.unpair.comp hk)
  have hcT := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hk)))
  have hdT := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hk)))
  have hbits := primrec_bitEncode_listBool.comp (Primrec.snd : Primrec (fun z : ℕ × List Bool => z.2))
  have hT := Primrec.nat_mul.comp hcT
    (primrec_nat_pow.comp (Primrec.pair (Primrec.succ.comp (Primrec.list_length.comp hbits)) hdT))
  have hrun := primrec_runSpecCode.comp (Primrec.pair hsCode (Primrec.pair hT hbits))
  have hfinal : Primrec univF :=
    (primrec_decodeBitList.comp hrun).of_eq fun _ => rfl
  exact hfinal.to_comp

/- ### Section 2: Generic `TM2` and polynomial helpers -/

private def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def evalsToInTime_step {tm : FinTM2} (c : tm.Cfg) (l : tm.Λ) (hl : c.l = some l) :
    EvalsToInTime tm.step c (some (TM2.stepAux (tm.m l) c.var c.stk)) 1 :=
  ⟨⟨1, by cases c; simp only at hl; subst hl; rfl⟩, le_rfl⟩

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private lemma poly_coeff_le_eval (p : Polynomial ℕ) (n i : ℕ) :
    p.coeff i * (n + 1) ^ i ≤ p.eval (n + 1) := by
  by_cases hi : i < p.natDegree + 1
  · rw [Polynomial.eval_eq_sum_range]
    exact Finset.single_le_sum (f := fun j => p.coeff j * (n + 1) ^ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  · have hc : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc, zero_mul]
    exact Nat.zero_le _

private def polyEvalBound (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  let D := p.natDegree + 1
  D * (D * (p.eval (n + 1) * (3 * n + 4) + 3) + 3)

private lemma poly_eval_succ_le_bound (p : Polynomial ℕ) (m : ℕ) :
    p.eval (m + 1) ≤ polyEvalBound p m := by
  dsimp only [polyEvalBound]
  have hD : 1 ≤ p.natDegree + 1 := Nat.succ_pos _
  have h1 : p.eval (m + 1) ≤ p.eval (m + 1) * (3 * m + 4) + 3 := by
    have := Nat.le_mul_of_pos_right (p.eval (m + 1)) (by omega : 0 < 3 * m + 4)
    omega
  have h2 : p.eval (m + 1) * (3 * m + 4) + 3 ≤
      (p.natDegree + 1) * (p.eval (m + 1) * (3 * m + 4) + 3) + 3 := by
    have := Nat.le_mul_of_pos_left (p.eval (m + 1) * (3 * m + 4) + 3) hD
    omega
  have h3 : (p.natDegree + 1) * (p.eval (m + 1) * (3 * m + 4) + 3) + 3 ≤
      (p.natDegree + 1) * ((p.natDegree + 1) * (p.eval (m + 1) * (3 * m + 4) + 3) + 3) :=
    Nat.le_mul_of_pos_left _ hD
  omega

private lemma bitEncode_cons_bool (b : Bool) (w : List Bool) :
    BitstringEncoding.bitEncode (b :: w) = true :: b :: false :: BitstringEncoding.bitEncode w := rfl

private lemma list_map_cast_rfl {α : Type} (h : α = α) (l : List α) :
    l.map (cast h) = l := by
  induction l <;> simp [*]

private lemma delimit_rev_step {β : Type*} (g : Bool → β) (xs : List Bool) (acc : List β) :
    xs.foldl (fun a b => g true :: g b :: a) (g false :: acc) =
      (BitstringEncoding.delimit xs.reverse).map g ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b t _ =>
    have hrec : ∀ (l : List Bool) (u : List β),
        l.foldl (fun a c => g true :: g c :: a) u =
          ((l.reverse.flatMap fun c => [true, c]).map g) ++ u := by
      intro l
      induction l with
      | nil => intro u; rfl
      | cons c r ihr =>
        intro u
        simp only [List.foldl_cons, ihr, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
          List.map_cons, List.map_nil, List.append_assoc]
        rfl
    have hdel : ∀ l : List Bool, BitstringEncoding.delimit l =
        (l.flatMap fun c => [true, c]) ++ [false] := by
      intro l; induction l with
      | nil => rfl
      | cons c r ihr => simp [BitstringEncoding.delimit, ihr]
    rw [hrec, hdel, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rfl

private def pushUnits {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (hk : Γ k = Unit) :
    ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | c + 1, q => .push k (fun _ => cast hk.symm ()) (pushUnits k hk c q)

private lemma stepAux_pushUnits {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (hk : Γ k = Unit) (c : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k', List (Γ k')) :
    TM2.stepAux (pushUnits k hk c q) v S =
      TM2.stepAux q v (Function.update S k (List.replicate c (cast hk.symm ()) ++ S k)) := by
  induction c generalizing S with
  | zero => simp [pushUnits]
  | succ c ih =>
    dsimp only [pushUnits, TM2.stepAux]
    rw [ih]
    congr 1
    funext k'
    by_cases heq : k' = k
    · subst heq
      simp only [Function.update_self, List.replicate_succ, List.cons_append]
      have hrep : List.replicate c (cast hk.symm ()) ++ [cast hk.symm ()] =
          cast hk.symm () :: List.replicate c (cast hk.symm ()) := by
        rw [← List.replicate_succ', List.replicate_succ]
      calc List.replicate c (cast hk.symm ()) ++ cast hk.symm () :: S k'
          = (List.replicate c (cast hk.symm ()) ++ [cast hk.symm ()]) ++ S k' := by simp
        _ = (cast hk.symm () :: List.replicate c (cast hk.symm ())) ++ S k' := by rw [hrep]
        _ = cast hk.symm () :: (List.replicate c (cast hk.symm ()) ++ S k') := rfl
    · simp [Function.update, heq]

private def clearStmt {K : Type} {Γ : K → Type} {Λ R : Type}
    (k : K) (lLoop lNext : Λ) : TM2.Stmt Γ Λ (Option Bool × R) :=
  .pop k (fun s o => (o.map fun _ => true, s.2))
    (.branch (fun s => s.1.isSome)
      (.load (fun s => (none, s.2)) (.goto fun _ => lLoop))
      (.load (fun s => (none, s.2)) (.goto fun _ => lNext)))

private def moveBoolStmt {K : Type} {Γ : K → Type} {Λ R : Type}
    (kSrc kDst : K) (hSrc : Γ kSrc = Bool) (g : Bool → Γ kDst)
    (lLoop lNext : Λ) : TM2.Stmt Γ Λ (Option Bool × R) :=
  .pop kSrc (fun s o => (o.map (cast hSrc), s.2))
    (.branch (fun s => s.1.isSome)
      (.push kDst (fun s => g (s.1.getD false))
        (.load (fun s => (none, s.2)) (.goto fun _ => lLoop)))
      (.load (fun s => (none, s.2)) (.goto fun _ => lNext)))

private def delimitBoolStmt {K : Type} {Γ : K → Type} {Λ R : Type}
    (kSrc kDst : K) (hSrc : Γ kSrc = Bool) (g : Bool → Γ kDst)
    (lLoop lNext : Λ) : TM2.Stmt Γ Λ (Option Bool × R) :=
  .pop kSrc (fun s o => (o.map (cast hSrc), s.2))
    (.branch (fun s => s.1.isSome)
      (.push kDst (fun s => g (s.1.getD false))
        (.push kDst (fun _ => g true)
          (.load (fun s => (none, s.2)) (.goto fun _ => lLoop))))
      (.load (fun s => (none, s.2)) (.goto fun _ => lNext)))

/- ### Section 3: Unified clocked `FinTM2` for `evalSpecList` and guarded `evalSpecBool` -/

private inductive OutMode
  | boolGuard | listOut
  deriving DecidableEq

private inductive AuxK
  | io | xRev | x | wRev | inRev | outRev | uN | uW | uAcc | uCur | uNext | uTmp
  deriving DecidableEq

private def auxKEquiv : AuxK ≃ Fin 12 where
  toFun
    | .io => 0 | .xRev => 1 | .x => 2 | .wRev => 3 | .inRev => 4 | .outRev => 5
    | .uN => 6 | .uW => 7 | .uAcc => 8 | .uCur => 9 | .uNext => 10 | .uTmp => 11
  invFun
    | ⟨0, _⟩ => .io | ⟨1, _⟩ => .xRev | ⟨2, _⟩ => .x | ⟨3, _⟩ => .wRev
    | ⟨4, _⟩ => .inRev | ⟨5, _⟩ => .outRev | ⟨6, _⟩ => .uN | ⟨7, _⟩ => .uW
    | ⟨8, _⟩ => .uAcc | ⟨9, _⟩ => .uCur | ⟨10, _⟩ => .uNext | ⟨11, _⟩ => .uTmp
    | ⟨_ + 12, h⟩ => absurd h (by omega)
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype AuxK := Fintype.ofEquiv (Fin 12) auxKEquiv.symm

private abbrev auxΓ : AuxK → Type
  | .io | .xRev | .x | .wRev | .inRev | .outRev => Bool
  | .uN | .uW | .uAcc | .uCur | .uNext | .uTmp => Unit

private inductive PolyPhase
  | termInit | mulPop | copyN | restoreN | mulBack | addAcc
  deriving DecidableEq

private def polyPhaseEquiv : PolyPhase ≃ Fin 6 where
  toFun
    | .termInit => 0 | .mulPop => 1 | .copyN => 2
    | .restoreN => 3 | .mulBack => 4 | .addAcc => 5
  invFun
    | ⟨0, _⟩ => .termInit | ⟨1, _⟩ => .mulPop | ⟨2, _⟩ => .copyN
    | ⟨3, _⟩ => .restoreN | ⟨4, _⟩ => .mulBack | ⟨5, _⟩ => .addAcc
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype PolyPhase := Fintype.ofEquiv (Fin 6) polyPhaseEquiv.symm

private abbrev PolyLab (D : ℕ) := Fin D × Fin D × PolyPhase

private inductive MainLab
  | parseX | copyW | countX | cmp | clearAcc0 | clearN0 | revX | reloadW | reloadX
  | failW | failN | failX | failWRev
  | readIn | loadSub | clearN1 | extract | writeOut
  deriving DecidableEq

private def mainLabEquiv : MainLab ≃ Fin 18 where
  toFun
    | .parseX => 0 | .copyW => 1 | .countX => 2 | .cmp => 3 | .clearAcc0 => 4
    | .clearN0 => 5 | .revX => 6 | .reloadW => 7 | .reloadX => 8 | .failW => 9
    | .failN => 10 | .failX => 11 | .failWRev => 12 | .readIn => 13 | .loadSub => 14
    | .clearN1 => 15 | .extract => 16 | .writeOut => 17
  invFun
    | ⟨0, _⟩ => .parseX | ⟨1, _⟩ => .copyW | ⟨2, _⟩ => .countX | ⟨3, _⟩ => .cmp
    | ⟨4, _⟩ => .clearAcc0 | ⟨5, _⟩ => .clearN0 | ⟨6, _⟩ => .revX | ⟨7, _⟩ => .reloadW
    | ⟨8, _⟩ => .reloadX | ⟨9, _⟩ => .failW | ⟨10, _⟩ => .failN | ⟨11, _⟩ => .failX
    | ⟨12, _⟩ => .failWRev | ⟨13, _⟩ => .readIn | ⟨14, _⟩ => .loadSub | ⟨15, _⟩ => .clearN1
    | ⟨16, _⟩ => .extract | ⟨17, _⟩ => .writeOut
    | ⟨_ + 18, h⟩ => absurd h (by omega)
  left_inv l := by cases l <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype MainLab := Fintype.ofEquiv (Fin 18) mainLabEquiv.symm

section ClockedMachine

variable (s : SpecCode) (cT dT : ℕ) (p : Polynomial ℕ) (mode : OutMode)

private noncomputable abbrev pClock (cT dT : ℕ) : Polynomial ℕ :=
  Polynomial.C cT * (Polynomial.X + 1) ^ dT

private lemma eval_pClock (cT dT n : ℕ) : (pClock cT dT).eval n = cT * (n + 1) ^ dT := by
  simp [pClock]

private abbrev CK := AuxK ⊕ Fin s.nK

private abbrev cΓ : CK s → Type
  | .inl k => auxΓ k
  | .inr _ => Fin s.nΓ

private abbrev CS := Option Bool × Option Bool × Fin s.nσ

private noncomputable abbrev DGuard := p.natDegree + 1
private noncomputable abbrev DClock := (pClock cT dT).natDegree + 1

private noncomputable abbrev CL :=
  MainLab ⊕ PolyLab (DGuard p) ⊕ PolyLab (DClock cT dT) ⊕ Option (Fin s.nΛ) ⊕ Fin s.nK

private abbrev initCS : CS s := (none, none, ⟨0, Nat.succ_pos _⟩)

private abbrev kIO : CK s := .inl .io
private abbrev kXRev : CK s := .inl .xRev
private abbrev kX : CK s := .inl .x
private abbrev kWRev : CK s := .inl .wRev
private abbrev kInRev : CK s := .inl .inRev
private abbrev kOutRev : CK s := .inl .outRev
private abbrev kUN : CK s := .inl .uN
private abbrev kUW : CK s := .inl .uW
private abbrev kUAcc : CK s := .inl .uAcc
private abbrev kUCur : CK s := .inl .uCur
private abbrev kUNext : CK s := .inl .uNext
private abbrev kUTmp : CK s := .inl .uTmp
private abbrev kSub (k : Fin s.nK) : CK s := .inr k

private abbrev lMain (ml : MainLab) : CL s cT dT p := .inl ml
private abbrev lPolyG (pl : PolyLab (DGuard p)) : CL s cT dT p := .inr (.inl pl)
private abbrev lPolyC (pl : PolyLab (DClock cT dT)) : CL s cT dT p := .inr (.inr (.inl pl))
private abbrev lSim (lo : Option (Fin s.nΛ)) : CL s cT dT p := .inr (.inr (.inr (.inl lo)))
private abbrev lClr (k : Fin s.nK) : CL s cT dT p := .inr (.inr (.inr (.inr k)))

private abbrev symOfBool (b : Bool) : Fin s.nΓ :=
  if b then ⟨1, by show 1 < s.1.getD 1 0 + 2; omega⟩ else ⟨0, by show 0 < s.1.getD 1 0 + 2; omega⟩

private def symCodeFin {nΓ : ℕ} (o : Option (Fin nΓ)) : ℕ :=
  Option.casesOn (motive := fun _ => ℕ) o 0 (fun x => x.val + 1)

private lemma symCodeFin_eq {nΓ : ℕ} (o : Option (Fin nΓ)) :
    symCodeFin o = symCode nΓ (o.map Fin.val) := by
  cases o with
  | none => rfl
  | some x => simp [symCodeFin, symCode, x.isLt]

private def polyStmt (qPoly : Polynomial ℕ) (D : ℕ)
    (wrap : PolyLab D → CL s cT dT p) (lExit : CL s cT dT p) :
    PolyLab D → TM2.Stmt (cΓ s) (CL s cT dT p) (CS s)
  | (i, _, .termInit) =>
    pushUnits (kUCur s) rfl (qPoly.coeff i.val)
      (if h0 : i.val = 0 then
        .goto (fun _ => wrap (i, ⟨0, i.pos⟩, .addAcc))
      else
        .goto (fun _ => wrap (i, ⟨i.val - 1, by omega⟩, .mulPop)))
  | (i, j, .mulPop) =>
    .pop (kUCur s) (fun r o => (o.map fun _ => true, r.2))
      (.branch (fun r => r.1.isSome)
        (.load (fun r => (none, r.2)) (.goto fun _ => wrap (i, j, .copyN)))
        (.load (fun r => (none, r.2)) (.goto fun _ => wrap (i, j, .mulBack))))
  | (i, j, .copyN) =>
    .pop (kUN s) (fun r o => (o.map fun _ => true, r.2))
      (.branch (fun r => r.1.isSome)
        (.push (kUNext s) (fun _ => ())
          (.push (kUTmp s) (fun _ => ())
            (.load (fun r => (none, r.2)) (.goto fun _ => wrap (i, j, .copyN)))))
        (.load (fun r => (none, r.2)) (.goto fun _ => wrap (i, j, .restoreN))))
  | (i, j, .restoreN) =>
    .pop (kUTmp s) (fun r o => (o.map fun _ => true, r.2))
      (.branch (fun r => r.1.isSome)
        (.push (kUN s) (fun _ => ())
          (.load (fun r => (none, r.2)) (.goto fun _ => wrap (i, j, .restoreN))))
        (.load (fun r => (none, r.2)) (.goto fun _ => wrap (i, j, .mulPop))))
  | (i, j, .mulBack) =>
    .pop (kUNext s) (fun r o => (o.map fun _ => true, r.2))
      (.branch (fun r => r.1.isSome)
        (.push (kUCur s) (fun _ => ())
          (.load (fun r => (none, r.2)) (.goto fun _ => wrap (i, j, .mulBack))))
        (.load (fun r => (none, r.2))
          (if h0 : j.val = 0 then
            .goto (fun _ => wrap (i, ⟨0, i.pos⟩, .addAcc))
          else
            .goto (fun _ => wrap (i, ⟨j.val - 1, by omega⟩, .mulPop)))))
  | (i, _, .addAcc) =>
    .pop (kUCur s) (fun r o => (o.map fun _ => true, r.2))
      (.branch (fun r => r.1.isSome)
        (.push (kUAcc s) (fun _ => ())
          (.load (fun r => (none, r.2)) (.goto fun _ => wrap (i, ⟨0, i.pos⟩, .addAcc))))
        (.load (fun r => (none, r.2))
          (if h : i.val + 1 < D then
            .goto (fun _ => wrap (⟨i.val + 1, h⟩, ⟨0, i.pos⟩, .termInit))
          else
            .goto (fun _ => lExit))))

private def simStepBody (l : Fin s.nΛ) : TM2.Stmt (cΓ s) (CL s cT dT p) (CS s) :=
  let instr := s.prog.getD l.val (6, 0, 0, [])
  let tag := instr.1
  let a := instr.2.1
  let b := instr.2.2.1
  let tbl := instr.2.2.2
  if tag = 0 then
    let k : Fin s.nK := ⟨a % s.nK, Nat.mod_lt _ (Nat.succ_pos _)⟩
    let nxt : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
    .push (kSub s k) (fun r => ⟨tbl.getD r.2.2.val 0 % s.nΓ, Nat.mod_lt _ (by show 0 < s.1.getD 1 0 + 2; omega)⟩)
      (.goto fun _ => lSim s cT dT p (some nxt))
  else if tag = 1 then
    let k : Fin s.nK := ⟨a % s.nK, Nat.mod_lt _ (Nat.succ_pos _)⟩
    let nxt : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
    .peek (kSub s k) (fun r o =>
      (none, r.2.1, ⟨tbl.getD (r.2.2.val * (s.nΓ + 1) + symCodeFin o) 0 % s.nσ,
        Nat.mod_lt _ (Nat.succ_pos _)⟩))
      (.goto fun _ => lSim s cT dT p (some nxt))
  else if tag = 2 then
    let k : Fin s.nK := ⟨a % s.nK, Nat.mod_lt _ (Nat.succ_pos _)⟩
    let nxt : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
    .pop (kSub s k) (fun r o =>
      (none, r.2.1, ⟨tbl.getD (r.2.2.val * (s.nΓ + 1) + symCodeFin o) 0 % s.nσ,
        Nat.mod_lt _ (Nat.succ_pos _)⟩))
      (.goto fun _ => lSim s cT dT p (some nxt))
  else if tag = 3 then
    let nxt : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
    .load (fun r => (none, r.2.1, ⟨tbl.getD r.2.2.val 0 % s.nσ, Nat.mod_lt _ (Nat.succ_pos _)⟩))
      (.goto fun _ => lSim s cT dT p (some nxt))
  else if tag = 4 then
    let lT : Fin s.nΛ := ⟨a % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
    let lF : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
    .branch (fun r => decide (tbl.getD r.2.2.val 0 = 0))
      (.goto fun _ => lSim s cT dT p (some lF))
      (.goto fun _ => lSim s cT dT p (some lT))
  else if tag = 5 then
    .goto (fun r => lSim s cT dT p (some ⟨tbl.getD r.2.2.val 0 % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩))
  else
    .goto (fun _ => lSim s cT dT p none)

private noncomputable def clockedProg :
    CL s cT dT p → TM2.Stmt (cΓ s) (CL s cT dT p) (CS s)
  | .inl .parseX =>
    .pop (kIO s) (fun r o => (o, r.2))
      (.branch (fun r => r.1 == some true)
        (.pop (kIO s) (fun r o => (o, r.2))
          (.push (kXRev s) (fun r => r.1.getD false)
            (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .parseX))))
        (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .copyW)))
  | .inl .copyW =>
    .pop (kIO s) (fun r o => (o.map id, r.2))
      (.branch (fun r => r.1.isSome)
        (.pop (kIO s) (fun r o => (o.map id, r.2))
          (.pop (kIO s) (fun r _ => r)
            (.push (kWRev s) (fun _ => true)
              (.push (kWRev s) (fun r => r.1.getD false)
                (.push (kWRev s) (fun _ => false)
                  (.push (kUW s) (fun _ => ())
                    (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .copyW))))))))
        (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .countX)))
  | .inl .countX =>
    .pop (kXRev s) (fun r o => (o, r.2))
      (.branch (fun r => r.1.isSome)
        (.pop (kXRev s) (fun r o => (o, r.2))
          (.pop (kXRev s) (fun r _ => r)
            (.push (kX s) (fun _ => false)
              (.push (kX s) (fun r => r.1.getD false)
                (.push (kX s) (fun _ => true)
                  (.push (kUN s) (fun _ => ())
                    (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .countX))))))))
        (.load (fun r => (none, r.2))
          (.goto fun _ => lPolyG s cT dT p (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit))))
  | .inl .cmp =>
    .pop (kUW s) (fun r o => (o.map fun _ => true, r.2))
      (.branch (fun r => r.1.isSome)
        (.pop (kUAcc s) (fun r o => (o.map fun _ => true, r.2))
          (.branch (fun r => r.1.isSome)
            (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .cmp))
            (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .failW))))
        (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .clearAcc0)))
  | .inl .clearAcc0 => clearStmt (kUAcc s) (lMain s cT dT p .clearAcc0) (lMain s cT dT p .clearN0)
  | .inl .clearN0 => clearStmt (kUN s) (lMain s cT dT p .clearN0) (lMain s cT dT p .revX)
  | .inl .revX => moveBoolStmt (kX s) (kXRev s) rfl id (lMain s cT dT p .revX) (lMain s cT dT p .reloadW)
  | .inl .reloadW =>
    .pop (kWRev s) (fun r o => (o, r.2))
      (.branch (fun r => r.1.isSome)
        (.push (kIO s) (fun r => r.1.getD false)
          (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .reloadW)))
        (.push (kIO s) (fun _ => false)
          (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .reloadX))))
  | .inl .reloadX =>
    delimitBoolStmt (kXRev s) (kIO s) rfl id (lMain s cT dT p .reloadX) (lMain s cT dT p .readIn)
  | .inl .failW => clearStmt (kUW s) (lMain s cT dT p .failW) (lMain s cT dT p .failN)
  | .inl .failN => clearStmt (kUN s) (lMain s cT dT p .failN) (lMain s cT dT p .failX)
  | .inl .failX => clearStmt (kX s) (lMain s cT dT p .failX) (lMain s cT dT p .failWRev)
  | .inl .failWRev =>
    .pop (kWRev s) (fun r o => (o, r.2))
      (.branch (fun r => r.1.isSome)
        (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .failWRev))
        (.push (kIO s) (fun _ => false)
          (.load (fun _ => initCS s) .halt)))
  | .inl .readIn =>
    .pop (kIO s) (fun r o => (o, r.2))
      (.branch (fun r => r.1.isSome)
        (.push (kInRev s) (fun r => r.1.getD false)
          (.push (kUN s) (fun _ => ())
            (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .readIn))))
        (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .loadSub)))
  | .inl .loadSub =>
    moveBoolStmt (kInRev s) (kSub s ⟨0, Nat.succ_pos _⟩) rfl (symOfBool s)
      (lMain s cT dT p .loadSub)
      (lPolyC s cT dT p (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit))
  | .inl .clearN1 =>
    clearStmt (kUN s) (lMain s cT dT p .clearN1) (lSim s cT dT p (some ⟨0, Nat.succ_pos _⟩))
  | .inl .extract =>
    let k1 : Fin s.nK := ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩
    match mode with
    | .boolGuard =>
      .pop (kSub s k1) (fun _ o =>
        (none, some (Option.casesOn (motive := fun _ => Bool) o false (fun sym => specOutBit s sym.val)),
          ⟨0, Nat.succ_pos _⟩))
        (.goto fun _ => lClr s cT dT p ⟨0, Nat.succ_pos _⟩)
    | .listOut =>
      .pop (kSub s k1) (fun r o => (o.map (fun sym => specOutBit s sym.val), r.2))
        (.branch (fun r => r.1 == some true)
          (.pop (kSub s k1) (fun r o => (none, o.map (fun sym => specOutBit s sym.val), r.2.2))
            (.branch (fun r => r.2.1.isSome)
              (.pop (kSub s k1) (fun r o => (o.map (fun sym => specOutBit s sym.val), r.2))
                (.branch (fun r => r.1 == some false)
                  (.push (kOutRev s) (fun _ => true)
                    (.push (kOutRev s) (fun r => r.2.1.getD false)
                      (.push (kOutRev s) (fun _ => false)
                        (.load (fun r => (none, none, r.2.2))
                          (.goto fun _ => lMain s cT dT p .extract)))))
                  (.load (fun _ => initCS s) (.goto fun _ => lClr s cT dT p ⟨0, Nat.succ_pos _⟩))))
              (.load (fun _ => initCS s) (.goto fun _ => lClr s cT dT p ⟨0, Nat.succ_pos _⟩))))
          (.load (fun _ => initCS s) (.goto fun _ => lClr s cT dT p ⟨0, Nat.succ_pos _⟩)))
  | .inl .writeOut =>
    match mode with
    | .boolGuard =>
      .push (kIO s) (fun r => r.2.1.getD false)
        (.load (fun _ => initCS s) .halt)
    | .listOut =>
      .pop (kOutRev s) (fun r o => (o, r.2))
        (.branch (fun r => r.1.isSome)
          (.push (kIO s) (fun r => r.1.getD false)
            (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .writeOut)))
          (.load (fun _ => initCS s) .halt))
  | .inr (.inl pl) =>
    polyStmt s cT dT p p (DGuard p) (lPolyG s cT dT p) (lMain s cT dT p .cmp) pl
  | .inr (.inr (.inl pl)) =>
    polyStmt s cT dT p (pClock cT dT) (DClock cT dT) (lPolyC s cT dT p) (lMain s cT dT p .clearN1) pl
  | .inr (.inr (.inr (.inl lo))) =>
    .pop (kUAcc s) (fun r o => (o.map fun _ => true, r.2))
      (.branch (fun r => r.1.isSome)
        (.load (fun r => (none, r.2))
          (match lo with
          | none => .goto fun _ => lSim s cT dT p none
          | some l => simStepBody s cT dT p l))
        (.load (fun r => (none, r.2)) (.goto fun _ => lMain s cT dT p .extract)))
  | .inr (.inr (.inr (.inr ki))) =>
    clearStmt (kSub s ki) (lClr s cT dT p ki)
      (if h : ki.val + 1 < s.nK then lClr s cT dT p ⟨ki.val + 1, h⟩
       else lMain s cT dT p .writeOut)

private noncomputable abbrev clockedTM : FinTM2 :=
  { K := CK s
    k₀ := kIO s
    k₁ := kIO s
    Γ := cΓ s
    Γk₀Fin := show Fintype Bool from inferInstance
    Λ := CL s cT dT p
    main := match mode with | .boolGuard => lMain s cT dT p .parseX | .listOut => lMain s cT dT p .readIn
    σ := CS s
    initialState := initCS s
    m := clockedProg s cT dT p mode }

/- Basic loop execution lemmas for `clockedTM` -/

private noncomputable def clear_loop_eval
    (k : CK s) (lLoop lNext : CL s cT dT p)
    (hm : (clockedTM s cT dT p mode).m lLoop = clearStmt k lLoop lNext)
    (r : Option Bool × Fin s.nσ) (S : ∀ k', List (cΓ s k')) :
    EvalsToInTime (clockedTM s cT dT p mode).step
      ⟨some lLoop, (none, r), S⟩
      (some ⟨some lNext, (none, r), Function.update S k []⟩)
      ((S k).length + 1) := by
  let tm := clockedTM s cT dT p mode
  generalize hL : S k = L
  induction L generalizing S with
  | nil =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    simp only [clearStmt, TM2.stepAux, hL, List.head?_nil, Option.map_none, Option.isSome_none,
      Bool.cond_false, List.tail_nil] at h1
    have hupd : Function.update S k [] = S := Function.update_eq_self_iff.mpr hL.symm
    simpa [hupd] using h1
  | cons a t ih =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    simp only [clearStmt, TM2.stepAux, hL, List.head?_cons, Option.map_some, Option.isSome_some,
      Bool.cond_true, List.tail_cons] at h1
    have h2 := ih (Function.update S k t) (by simp)
    have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
    simp only [Function.update_idem] at htr
    exact evalsToInTime_mono htr (by simp)

private noncomputable def moveBool_loop_eval
    (kSrc kDst : CK s) (hne : kSrc ≠ kDst) (hSrc : cΓ s kSrc = Bool)
    (g : Bool → cΓ s kDst) (lLoop lNext : CL s cT dT p)
    (hm : (clockedTM s cT dT p mode).m lLoop = moveBoolStmt kSrc kDst hSrc g lLoop lNext)
    (r : Option Bool × Fin s.nσ) (S : ∀ k', List (cΓ s k'))
    (xs : List Bool) (hS : S kSrc = xs.map (cast hSrc.symm)) :
    EvalsToInTime (clockedTM s cT dT p mode).step
      ⟨some lLoop, (none, r), S⟩
      (some ⟨some lNext, (none, r),
        Function.update (Function.update S kSrc []) kDst (xs.reverse.map g ++ S kDst)⟩)
      (xs.length + 1) := by
  let tm := clockedTM s cT dT p mode
  induction xs generalizing S with
  | nil =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    simp only [moveBoolStmt, TM2.stepAux, hS, List.map_nil, List.head?_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
    have hupd : Function.update (Function.update S kSrc []) kDst ([] ++ S kDst) =
        Function.update S kSrc [] := by
      funext k'
      by_cases h1' : k' = kDst
      · subst h1'; simp [Function.update_of_ne hne.symm]
      · simp [Function.update_of_ne h1']
    change EvalsToInTime tm.step _ (some ⟨some lNext, (none, r),
      Function.update (Function.update S kSrc []) kDst ([] ++ S kDst)⟩) 1
    rw [hupd]
    exact h1
  | cons b t ih =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    have hcast : cast hSrc (cast hSrc.symm b) = b := cast_cast _ _ _
    simp only [moveBoolStmt, TM2.stepAux, hS, List.map_cons, List.head?_cons, Option.map_some,
      hcast, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
      Function.update_of_ne hne.symm] at h1
    let S1 := Function.update (Function.update S kSrc (t.map (cast hSrc.symm))) kDst (g b :: S kDst)
    have hS1 : S1 kSrc = t.map (cast hSrc.symm) := by
      dsimp [S1]; rw [Function.update_of_ne hne, Function.update_self]
    have h2 := ih S1 hS1
    have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
    have hfin : Function.update (Function.update S1 kSrc []) kDst (t.reverse.map g ++ S1 kDst) =
        Function.update (Function.update S kSrc []) kDst ((b :: t).reverse.map g ++ S kDst) := by
      funext k'
      by_cases h1' : k' = kDst
      · subst h1'
        simp [S1, List.reverse_cons, List.map_append, List.append_assoc]
      · by_cases h2' : k' = kSrc
        · subst h2'; simp [Function.update_of_ne h1']
        · simp [S1, Function.update_of_ne h1', Function.update_of_ne h2']
    rw [hfin] at htr
    exact evalsToInTime_mono htr (by simp)

private noncomputable def delimitBool_loop_eval
    (kSrc kDst : CK s) (hne : kSrc ≠ kDst) (hSrc : cΓ s kSrc = Bool)
    (g : Bool → cΓ s kDst) (lLoop lNext : CL s cT dT p)
    (hm : (clockedTM s cT dT p mode).m lLoop = delimitBoolStmt kSrc kDst hSrc g lLoop lNext)
    (r : Option Bool × Fin s.nσ) (S : ∀ k', List (cΓ s k'))
    (xs : List Bool) (hS : S kSrc = xs.map (cast hSrc.symm)) :
    EvalsToInTime (clockedTM s cT dT p mode).step
      ⟨some lLoop, (none, r), S⟩
      (some ⟨some lNext, (none, r),
        Function.update (Function.update S kSrc []) kDst
          (xs.foldl (fun a b => g true :: g b :: a) (S kDst))⟩)
      (xs.length + 1) := by
  let tm := clockedTM s cT dT p mode
  induction xs generalizing S with
  | nil =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    simp only [delimitBoolStmt, TM2.stepAux, hS, List.map_nil, List.head?_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
    have hupd : Function.update (Function.update S kSrc []) kDst (S kDst) =
        Function.update S kSrc [] := by
      funext k'
      by_cases h1' : k' = kDst
      · subst h1'; simp [Function.update_of_ne hne.symm]
      · simp [Function.update_of_ne h1']
    change EvalsToInTime tm.step _ (some ⟨some lNext, (none, r),
      Function.update (Function.update S kSrc []) kDst (S kDst)⟩) 1
    rw [hupd]
    exact h1
  | cons b t ih =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some lLoop, (none, r), S⟩ lLoop rfl
    rw [hm] at h1
    have hcast : cast hSrc (cast hSrc.symm b) = b := cast_cast _ _ _
    simp only [delimitBoolStmt, TM2.stepAux, hS, List.map_cons, List.head?_cons, Option.map_some,
      hcast, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
      Function.update_of_ne hne.symm, Function.update_self, Function.update_idem] at h1
    let S1 := Function.update (Function.update S kSrc (t.map (cast hSrc.symm))) kDst
      (g true :: g b :: S kDst)
    have hS1 : S1 kSrc = t.map (cast hSrc.symm) := by
      dsimp [S1]; rw [Function.update_of_ne hne, Function.update_self]
    have h2 := ih S1 hS1
    have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
    have hfin : Function.update (Function.update S1 kSrc []) kDst
          (t.foldl (fun a c => g true :: g c :: a) (S1 kDst)) =
        Function.update (Function.update S kSrc []) kDst
          ((b :: t).foldl (fun a c => g true :: g c :: a) (S kDst)) := by
      funext k'
      by_cases h1' : k' = kDst
      · subst h1'; simp [S1]
      · by_cases h2' : k' = kSrc
        · subst h2'; simp [Function.update_of_ne h1']
        · simp [S1, Function.update_of_ne h1', Function.update_of_ne h2']
    rw [hfin] at htr
    exact evalsToInTime_mono htr (by simp)

private noncomputable def polyEval_eval
    (qPoly : Polynomial ℕ) (D : ℕ) (hD : D = qPoly.natDegree + 1)
    (wrap : PolyLab D → CL s cT dT p) (lExit : CL s cT dT p)
    (hm : ∀ pl, (clockedTM s cT dT p mode).m (wrap pl) =
      polyStmt s cT dT p qPoly D wrap lExit pl)
    (r : Option Bool × Fin s.nσ) (S : ∀ k, List (cΓ s k)) (n : ℕ)
    (hN : S (kUN s) = List.replicate n ())
    (hAcc : S (kUAcc s) = [])
    (hCur : S (kUCur s) = [])
    (hNext : S (kUNext s) = [])
    (hTmp : S (kUTmp s) = []) :
    EvalsToInTime (clockedTM s cT dT p mode).step
      ⟨some (wrap (⟨0, by omega⟩, ⟨0, by omega⟩, .termInit)), (none, r), S⟩
      (some ⟨some lExit, (none, r),
        Function.update S (kUAcc s) (List.replicate (qPoly.eval n) ())⟩)
      (polyEvalBound qPoly n) := by
  let tm := clockedTM s cT dT p mode
  have hcopyN : ∀ (i j : Fin D) (S₀ : ∀ k, List (cΓ s k)) (m a b : ℕ),
      S₀ (kUN s) = List.replicate m () →
      S₀ (kUNext s) = List.replicate a () →
      S₀ (kUTmp s) = List.replicate b () →
      EvalsToInTime tm.step
        ⟨some (wrap (i, j, .copyN)), (none, r), S₀⟩
        (some ⟨some (wrap (i, j, .restoreN)), (none, r),
          Function.update (Function.update (Function.update S₀ (kUN s) [])
            (kUNext s) (List.replicate (m + a) ()))
            (kUTmp s) (List.replicate (m + b) ())⟩)
        (m + 1) := by
    intro i j S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a b h0 ha hb
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .copyN)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update (Function.update S₀ (kUN s) [])
          (kUNext s) (List.replicate (0 + a) ()))
          (kUTmp s) (List.replicate (0 + b) ()) = Function.update S₀ (kUN s) [] := by
        funext k'
        by_cases hk1 : k' = kUTmp s
        · subst hk1; simp [hb]
        · by_cases hk2 : k' = kUNext s
          · subst hk2; simp [hk1, ha]
          · simp [hk1, hk2]
      rw [hupd]
      exact h1
    | succ m ih =>
      intro a b h0 ha hb
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .copyN)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update (Function.update (Function.update S₀ (kUN s) (List.replicate m ()))
        (kUNext s) (() :: S₀ (kUNext s)))
        (kUTmp s) (() :: S₀ (kUTmp s))
      have h1' : EvalsToInTime tm.step ⟨some (wrap (i, j, .copyN)), (none, r), S₀⟩
          (some ⟨some (wrap (i, j, .copyN)), (none, r), S1⟩) 1 := by
        convert h1 using 1
        congr 2
      have h2 := ih S1 (a + 1) (b + 1) (by simp [S1])
        (by simp [S1, ha, List.replicate_succ]) (by simp [S1, hb, List.replicate_succ])
      have htr := EvalsToInTime.trans tm.step 1 (m + 1) _ _ _ h1' h2
      have hfin : Function.update (Function.update (Function.update S1 (kUN s) [])
            (kUNext s) (List.replicate (m + (a + 1)) ()))
            (kUTmp s) (List.replicate (m + (b + 1)) ()) =
          Function.update (Function.update (Function.update S₀ (kUN s) [])
            (kUNext s) (List.replicate (m + 1 + a) ()))
            (kUTmp s) (List.replicate (m + 1 + b) ()) := by
        funext k'
        by_cases hk1 : k' = kUTmp s
        · subst hk1; simp [show m + (b + 1) = m + 1 + b by omega]
        · by_cases hk2 : k' = kUNext s
          · subst hk2; simp [hk1, show m + (a + 1) = m + 1 + a by omega]
          · by_cases hk3 : k' = kUN s
            · subst hk3; simp [hk1, hk2]
            · simp [S1, hk1, hk2, hk3]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by omega)
  have hrestoreN : ∀ (i j : Fin D) (S₀ : ∀ k, List (cΓ s k)) (m a : ℕ),
      S₀ (kUTmp s) = List.replicate m () →
      S₀ (kUN s) = List.replicate a () →
      EvalsToInTime tm.step
        ⟨some (wrap (i, j, .restoreN)), (none, r), S₀⟩
        (some ⟨some (wrap (i, j, .mulPop)), (none, r),
          Function.update (Function.update S₀ (kUTmp s) [])
            (kUN s) (List.replicate (m + a) ())⟩)
        (m + 1) := by
    intro i j S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .restoreN)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update S₀ (kUTmp s) [])
          (kUN s) (List.replicate (0 + a) ()) = Function.update S₀ (kUTmp s) [] := by
        funext k'
        by_cases hk1 : k' = kUN s
        · subst hk1; simp [ha]
        · simp [hk1]
      rw [hupd]
      exact h1
    | succ m ih =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .restoreN)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update (Function.update S₀ (kUTmp s) (List.replicate m ()))
        (kUN s) (() :: S₀ (kUN s))
      have h1' : EvalsToInTime tm.step ⟨some (wrap (i, j, .restoreN)), (none, r), S₀⟩
          (some ⟨some (wrap (i, j, .restoreN)), (none, r), S1⟩) 1 := by
        convert h1 using 1
        congr 2
      have h2 := ih S1 (a + 1) (by simp [S1]) (by simp [S1, ha, List.replicate_succ])
      have htr := EvalsToInTime.trans tm.step 1 (m + 1) _ _ _ h1' h2
      have hfin : Function.update (Function.update S1 (kUTmp s) [])
            (kUN s) (List.replicate (m + (a + 1)) ()) =
          Function.update (Function.update S₀ (kUTmp s) [])
            (kUN s) (List.replicate (m + 1 + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUN s
        · subst hk1; simp [show m + (a + 1) = m + 1 + a by omega]
        · by_cases hk2 : k' = kUTmp s
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by omega)
  have hmulPop : ∀ (i j : Fin D) (S₀ : ∀ k, List (cΓ s k)) (m a : ℕ),
      S₀ (kUCur s) = List.replicate m () →
      S₀ (kUN s) = List.replicate n () →
      S₀ (kUNext s) = List.replicate a () →
      S₀ (kUTmp s) = [] →
      EvalsToInTime tm.step
        ⟨some (wrap (i, j, .mulPop)), (none, r), S₀⟩
        (some ⟨some (wrap (i, j, .mulBack)), (none, r),
          Function.update (Function.update S₀ (kUCur s) [])
            (kUNext s) (List.replicate (m * n + a) ())⟩)
        (m * (2 * n + 3) + 1) := by
    intro i j S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a h0 _ ha _
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .mulPop)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update S₀ (kUCur s) [])
          (kUNext s) (List.replicate (0 * n + a) ()) = Function.update S₀ (kUCur s) [] := by
        funext k'
        by_cases hk1 : k' = kUNext s
        · subst hk1; simp [ha]
        · simp [hk1]
      rw [hupd]
      exact evalsToInTime_mono h1 (by omega)
    | succ m ih =>
      intro a h0 hN0 ha hTmp0
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .mulPop)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update S₀ (kUCur s) (List.replicate m ())
      have h2 := hcopyN i j S1 n a 0 (by simp [S1, hN0]) (by simp [S1, ha]) (by simp [S1, hTmp0])
      let S2 := Function.update (Function.update (Function.update S1 (kUN s) [])
        (kUNext s) (List.replicate (n + a) ())) (kUTmp s) (List.replicate (n + 0) ())
      have h3 := hrestoreN i j S2 n 0 (by simp [S2]) (by simp [S2])
      let S3 := Function.update (Function.update S2 (kUTmp s) [])
        (kUN s) (List.replicate (n + 0) ())
      have hS3_eq : S3 = Function.update S1 (kUNext s) (List.replicate (n + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUN s
        · subst hk1; simp [S3, S1, hN0]
        · by_cases hk2 : k' = kUTmp s
          · subst hk2; simp [S3, S1, hk1, hTmp0]
          · by_cases hk3 : k' = kUNext s
            · subst hk3; simp [S3, S2, hk1, hk2]
            · simp [S3, S2, hk1, hk2, hk3]
      have h4 := ih S3 (n + a) (by rw [hS3_eq]; simp [S1])
        (by rw [hS3_eq]; simp [S1, hN0]) (by rw [hS3_eq]; simp) (by rw [hS3_eq]; simp [S1, hTmp0])
      have h12 := EvalsToInTime.trans tm.step 1 (n + 1) _ _ _ h1 h2
      have h123 := EvalsToInTime.trans tm.step _ (n + 1) _ _ _ h12 h3
      have h1234 := EvalsToInTime.trans tm.step _ _ _ _ _ h123 h4
      have hfin : Function.update (Function.update S3 (kUCur s) [])
            (kUNext s) (List.replicate (m * n + (n + a)) ()) =
          Function.update (Function.update S₀ (kUCur s) [])
            (kUNext s) (List.replicate ((m + 1) * n + a) ()) := by
        rw [hS3_eq]
        funext k'
        by_cases hk1 : k' = kUNext s
        · subst hk1; simp [show m * n + (n + a) = (m + 1) * n + a by ring]
        · by_cases hk2 : k' = kUCur s
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at h1234
      exact evalsToInTime_mono h1234 (by ring_nf; omega)
  have hmulBack : ∀ (i j : Fin D) (S₀ : ∀ k, List (cΓ s k)) (m a : ℕ),
      S₀ (kUNext s) = List.replicate m () →
      S₀ (kUCur s) = List.replicate a () →
      EvalsToInTime tm.step
        ⟨some (wrap (i, j, .mulBack)), (none, r), S₀⟩
        (some ⟨some (if h0 : j.val = 0 then wrap (i, ⟨0, i.pos⟩, .addAcc)
          else wrap (i, ⟨j.val - 1, by omega⟩, .mulPop)), (none, r),
          Function.update (Function.update S₀ (kUNext s) [])
            (kUCur s) (List.replicate (m + a) ())⟩)
        (m + 1) := by
    intro i j S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .mulBack)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update S₀ (kUNext s) [])
          (kUCur s) (List.replicate (0 + a) ()) = Function.update S₀ (kUNext s) [] := by
        funext k'
        by_cases hk1 : k' = kUCur s
        · subst hk1; simp [ha]
        · simp [hk1]
      by_cases h0j : j.val = 0
      · simp only [dif_pos h0j, TM2.stepAux, hupd] at h1 ⊢; exact h1
      · simp only [dif_neg h0j, TM2.stepAux, hupd] at h1 ⊢; exact h1
    | succ m ih =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, j, .mulBack)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update (Function.update S₀ (kUNext s) (List.replicate m ()))
        (kUCur s) (() :: S₀ (kUCur s))
      have h1' : EvalsToInTime tm.step ⟨some (wrap (i, j, .mulBack)), (none, r), S₀⟩
          (some ⟨some (wrap (i, j, .mulBack)), (none, r), S1⟩) 1 := by
        convert h1 using 1
        congr 2
      have h2 := ih S1 (a + 1) (by simp [S1]) (by simp [S1, ha, List.replicate_succ])
      have htr := EvalsToInTime.trans tm.step 1 (m + 1) _ _ _ h1' h2
      have hfin : Function.update (Function.update S1 (kUNext s) [])
            (kUCur s) (List.replicate (m + (a + 1)) ()) =
          Function.update (Function.update S₀ (kUNext s) [])
            (kUCur s) (List.replicate (m + 1 + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUCur s
        · subst hk1; simp [show m + (a + 1) = m + 1 + a by omega]
        · by_cases hk2 : k' = kUNext s
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by omega)
  have hmulChain : ∀ (i : Fin D) (k : ℕ) (hk : k < D) (S₀ : ∀ k', List (cΓ s k')) (c : ℕ),
      S₀ (kUCur s) = List.replicate c () →
      S₀ (kUN s) = List.replicate n () →
      S₀ (kUNext s) = [] →
      S₀ (kUTmp s) = [] →
      EvalsToInTime tm.step
        ⟨some (wrap (i, ⟨k, hk⟩, .mulPop)), (none, r), S₀⟩
        (some ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r),
          Function.update S₀ (kUCur s) (List.replicate (c * n ^ (k + 1)) ())⟩)
        ((k + 1) * (c * (n + 1) ^ (k + 1) * (3 * n + 4) + 2)) := by
    intro i k
    induction k with
    | zero =>
      intro hk S₀ c hCur0 hN0 hNext0 hTmp0
      have h1 := hmulPop i ⟨0, hk⟩ S₀ c 0 hCur0 hN0 hNext0 hTmp0
      let S1 := Function.update (Function.update S₀ (kUCur s) [])
        (kUNext s) (List.replicate (c * n + 0) ())
      have h2 := hmulBack i ⟨0, hk⟩ S1 (c * n) 0 (by simp [S1]) (by simp [S1])
      simp only [↓reduceDIte] at h2
      have htr := EvalsToInTime.trans tm.step _ _ _ _ _ h1 h2
      have hfin : Function.update (Function.update S1 (kUNext s) [])
            (kUCur s) (List.replicate (c * n + 0) ()) =
          Function.update S₀ (kUCur s) (List.replicate (c * n ^ 1) ()) := by
        funext k'
        by_cases hk1 : k' = kUCur s
        · subst hk1; simp
        · by_cases hk2 : k' = kUNext s
          · subst hk2; simp [hk1, hNext0]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      have hbd : c * n + 1 + (c * (2 * n + 3) + 1) ≤
          (0 + 1) * (c * (n + 1) ^ (0 + 1) * (3 * n + 4) + 2) := by
        simp only [zero_add, pow_one, one_mul]
        have h1' : c * (3 * n + 4) ≤ c * (n + 1) * (3 * n + 4) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c (by omega))
        have h2' : c * (2 * n + 3) + c * n ≤ c * (3 * n + 4) := by
          have : c * (2 * n + 3) + c * n = c * (3 * n + 3) := by ring
          rw [this]
          exact Nat.mul_le_mul_left c (by omega)
        omega
      exact evalsToInTime_mono htr hbd
    | succ k ih =>
      intro hk S₀ c hCur0 hN0 hNext0 hTmp0
      have h1 := hmulPop i ⟨k + 1, hk⟩ S₀ c 0 hCur0 hN0 hNext0 hTmp0
      let S1 := Function.update (Function.update S₀ (kUCur s) [])
        (kUNext s) (List.replicate (c * n + 0) ())
      have h2 := hmulBack i ⟨k + 1, hk⟩ S1 (c * n) 0 (by simp [S1]) (by simp [S1])
      have hne0 : (⟨k + 1, hk⟩ : Fin D).val ≠ 0 := Nat.succ_ne_zero k
      simp only [dif_neg hne0, Nat.add_sub_cancel] at h2
      let S2 := Function.update (Function.update S1 (kUNext s) [])
        (kUCur s) (List.replicate (c * n + 0) ())
      have hS2_eq : S2 = Function.update S₀ (kUCur s) (List.replicate (c * n) ()) := by
        funext k'
        by_cases hk1 : k' = kUCur s
        · subst hk1; simp [S2]
        · by_cases hk2 : k' = kUNext s
          · subst hk2; simp [S2, hk1, hNext0]
          · simp [S2, S1, hk1, hk2]
      have h3 := ih (by omega) S2 (c * n) (by rw [hS2_eq]; simp)
        (by rw [hS2_eq]; simp [hN0]) (by rw [hS2_eq]; simp [hNext0]) (by rw [hS2_eq]; simp [hTmp0])
      have h12 := EvalsToInTime.trans tm.step _ _ _ _ _ h1 h2
      have h123 := EvalsToInTime.trans tm.step _ _ _ _ _ h12 h3
      have hfin : Function.update S2 (kUCur s) (List.replicate (c * n * n ^ (k + 1)) ()) =
          Function.update S₀ (kUCur s) (List.replicate (c * n ^ (k + 1 + 1)) ()) := by
        rw [hS2_eq]
        funext k'
        by_cases hk1 : k' = kUCur s
        · subst hk1; simp [show c * n * n ^ (k + 1) = c * n ^ (k + 1 + 1) by rw [pow_succ']; ring]
        · simp [hk1]
      rw [hfin] at h123
      have hstep_le : c * (2 * n + 3) + 1 + (c * n + 1) ≤
          c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2 := by
        have h1le : 1 ≤ (n + 1) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
        have hcle : c ≤ c * (n + 1) ^ (k + 2) := Nat.le_mul_of_pos_right c h1le
        have hA : c * (3 * n + 4) ≤ c * (n + 1) ^ (k + 2) * (3 * n + 4) :=
          Nat.mul_le_mul_right _ hcle
        have hB : c * (2 * n + 3) + c * n = c * (3 * n + 3) := by ring
        have hC : c * (3 * n + 3) ≤ c * (3 * n + 4) := Nat.mul_le_mul_left c (by omega)
        omega
      have hrec_le : (k + 1) * (c * n * (n + 1) ^ (k + 1) * (3 * n + 4) + 2) ≤
          (k + 1) * (c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2) := by
        apply Nat.mul_le_mul_left
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul_right
        have : n * (n + 1) ^ (k + 1) ≤ (n + 1) * (n + 1) ^ (k + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [← pow_succ'] at this
        have : c * (n * (n + 1) ^ (k + 1)) ≤ c * (n + 1) ^ (k + 2) :=
          Nat.mul_le_mul_left c this
        linarith [mul_assoc c n ((n + 1) ^ (k + 1))]
      have htot : (k + 1) * (c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2) +
          (c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2) =
          (k + 2) * (c * (n + 1) ^ (k + 2) * (3 * n + 4) + 2) := by ring
      exact evalsToInTime_mono h123 (by linarith [hstep_le, hrec_le, htot])
  have haddAcc : ∀ (i : Fin D) (S₀ : ∀ k, List (cΓ s k)) (m a : ℕ),
      S₀ (kUCur s) = List.replicate m () →
      S₀ (kUAcc s) = List.replicate a () →
      EvalsToInTime tm.step
        ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S₀⟩
        (some ⟨some (if h : i.val + 1 < D then wrap (⟨i.val + 1, h⟩, ⟨0, i.pos⟩, .termInit)
          else lExit), (none, r),
          Function.update (Function.update S₀ (kUCur s) [])
            (kUAcc s) (List.replicate (m + a) ())⟩)
        (m + 1) := by
    intro i S₀ m
    induction m generalizing S₀ with
    | zero =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_zero, List.head?_nil,
        Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
      have hupd : Function.update (Function.update S₀ (kUCur s) [])
          (kUAcc s) (List.replicate (0 + a) ()) = Function.update S₀ (kUCur s) [] := by
        funext k'
        by_cases hk1 : k' = kUAcc s
        · subst hk1; simp [ha]
        · simp [hk1]
      by_cases hi : i.val + 1 < D
      · simp only [dif_pos hi, TM2.stepAux, hupd] at h1 ⊢; exact h1
      · simp only [dif_neg hi, TM2.stepAux, hupd] at h1 ⊢; exact h1
    | succ m ih =>
      intro a h0 ha
      have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S₀⟩ _ rfl
      rw [hm] at h1
      simp only [polyStmt, TM2.stepAux, h0, List.replicate_succ, List.head?_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
      let S1 := Function.update (Function.update S₀ (kUCur s) (List.replicate m ()))
        (kUAcc s) (() :: S₀ (kUAcc s))
      have h1' : EvalsToInTime tm.step ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S₀⟩
          (some ⟨some (wrap (i, ⟨0, i.pos⟩, .addAcc)), (none, r), S1⟩) 1 := by
        convert h1 using 1
        congr 2
      have h2 := ih S1 (a + 1) (by simp [S1]) (by simp [S1, ha, List.replicate_succ])
      have htr := EvalsToInTime.trans tm.step 1 (m + 1) _ _ _ h1' h2
      have hfin : Function.update (Function.update S1 (kUCur s) [])
            (kUAcc s) (List.replicate (m + (a + 1)) ()) =
          Function.update (Function.update S₀ (kUCur s) [])
            (kUAcc s) (List.replicate (m + 1 + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUAcc s
        · subst hk1; simp [show m + (a + 1) = m + 1 + a by omega]
        · by_cases hk2 : k' = kUCur s
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by omega)
  have hterm : ∀ (i : Fin D) (S₀ : ∀ k, List (cΓ s k)) (a : ℕ),
      S₀ (kUN s) = List.replicate n () →
      S₀ (kUAcc s) = List.replicate a () →
      S₀ (kUCur s) = [] →
      S₀ (kUNext s) = [] →
      S₀ (kUTmp s) = [] →
      EvalsToInTime tm.step
        ⟨some (wrap (i, ⟨0, i.pos⟩, .termInit)), (none, r), S₀⟩
        (some ⟨some (if h : i.val + 1 < D then wrap (⟨i.val + 1, h⟩, ⟨0, i.pos⟩, .termInit)
          else lExit), (none, r),
          Function.update S₀ (kUAcc s) (List.replicate (qPoly.coeff i.val * n ^ i.val + a) ())⟩)
        (D * (qPoly.eval (n + 1) * (3 * n + 4) + 3) + 3) := by
    intro i S₀ a hN0 hAcc0 hCur0 hNext0 hTmp0
    have h1 := evalsToInTime_step (tm := tm) ⟨some (wrap (i, ⟨0, i.pos⟩, .termInit)), (none, r), S₀⟩ _ rfl
    rw [hm] at h1
    dsimp only [polyStmt] at h1
    rw [stepAux_pushUnits] at h1
    simp only [hCur0, List.append_nil, cast_eq] at h1
    let S1 := Function.update S₀ (kUCur s) (List.replicate (qPoly.coeff i.val) ())
    have hcle : qPoly.coeff i.val * (n + 1) ^ i.val ≤ qPoly.eval (n + 1) := poly_coeff_le_eval qPoly n i.val
    have hcle_n : qPoly.coeff i.val * n ^ i.val ≤ qPoly.eval (n + 1) :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans hcle
    by_cases h0 : i.val = 0
    · simp only [dif_pos h0, TM2.stepAux] at h1
      have h2 := haddAcc i S1 (qPoly.coeff i.val) a (by simp [S1]) (by simp [S1, hAcc0])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ h1 h2
      have hfin : Function.update (Function.update S1 (kUCur s) [])
            (kUAcc s) (List.replicate (qPoly.coeff i.val + a) ()) =
          Function.update S₀ (kUAcc s) (List.replicate (qPoly.coeff i.val * n ^ i.val + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUAcc s
        · subst hk1; simp [h0]
        · by_cases hk2 : k' = kUCur s
          · subst hk2; simp [hk1, hCur0]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      have hD1 : 1 ≤ D := by omega
      have hcoeff_le : qPoly.coeff i.val ≤ qPoly.eval (n + 1) := by simpa [h0] using hcle_n
      have hmul1 : qPoly.eval (n + 1) ≤ qPoly.eval (n + 1) * (3 * n + 4) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hmul2 : qPoly.eval (n + 1) * (3 * n + 4) + 3 ≤ D * (qPoly.eval (n + 1) * (3 * n + 4) + 3) :=
        Nat.le_mul_of_pos_left _ hD1
      exact evalsToInTime_mono htr (by omega)
    · simp only [dif_neg h0, TM2.stepAux] at h1
      have h2 := hmulChain i (i.val - 1) (by omega) S1 (qPoly.coeff i.val)
        (by simp [S1]) (by simp [S1, hN0]) (by simp [S1, hNext0]) (by simp [S1, hTmp0])
      have hi1 : i.val - 1 + 1 = i.val := by omega
      rw [hi1] at h2
      let S2 := Function.update S1 (kUCur s) (List.replicate (qPoly.coeff i.val * n ^ i.val) ())
      have h3 := haddAcc i S2 (qPoly.coeff i.val * n ^ i.val) a (by simp [S2]) (by simp [S2, S1, hAcc0])
      have h12 := EvalsToInTime.trans tm.step 1 _ _ _ _ h1 h2
      have h123 := EvalsToInTime.trans tm.step _ _ _ _ _ h12 h3
      have hfin : Function.update (Function.update S2 (kUCur s) [])
            (kUAcc s) (List.replicate (qPoly.coeff i.val * n ^ i.val + a) ()) =
          Function.update S₀ (kUAcc s) (List.replicate (qPoly.coeff i.val * n ^ i.val + a) ()) := by
        funext k'
        by_cases hk1 : k' = kUAcc s
        · subst hk1; simp
        · by_cases hk2 : k' = kUCur s
          · subst hk2; simp [hk1, hCur0]
          · simp [S2, S1, hk1, hk2]
      rw [hfin] at h123
      have hbd_clean : qPoly.coeff i.val * n ^ i.val + 1 +
          (i.val * (qPoly.coeff i.val * (n + 1) ^ i.val * (3 * n + 4) + 2) + 1) ≤
          D * (qPoly.eval (n + 1) * (3 * n + 4) + 3) + 3 := by
        have hstep1 : i.val * (qPoly.coeff i.val * (n + 1) ^ i.val * (3 * n + 4) + 2) ≤
            i.val * (qPoly.eval (n + 1) * (3 * n + 4) + 2) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcle) _)
        have hstep2 : qPoly.eval (n + 1) ≤ qPoly.eval (n + 1) * (3 * n + 4) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hstep3 : (i.val + 1) * (qPoly.eval (n + 1) * (3 * n + 4) + 2) ≤
            D * (qPoly.eval (n + 1) * (3 * n + 4) + 3) :=
          Nat.mul_le_mul i.isLt (by omega)
        have hstep4 : (i.val + 1) * (qPoly.eval (n + 1) * (3 * n + 4) + 2) =
            i.val * (qPoly.eval (n + 1) * (3 * n + 4) + 2) + (qPoly.eval (n + 1) * (3 * n + 4) + 2) := by ring
        omega
      exact evalsToInTime_mono h123 hbd_clean
  have hchain : ∀ (k : ℕ) (hk : k ≤ D),
      EvalsToInTime tm.step
        ⟨some (wrap (⟨0, by omega⟩, ⟨0, by omega⟩, .termInit)), (none, r), S⟩
        (some ⟨some (if h : k < D then wrap (⟨k, h⟩, ⟨0, by omega⟩, .termInit) else lExit),
          (none, r),
          Function.update S (kUAcc s)
            (List.replicate (∑ j ∈ Finset.range k, qPoly.coeff j * n ^ j) ())⟩)
        (k * (D * (qPoly.eval (n + 1) * (3 * n + 4) + 3) + 3)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : 0 < D := by omega
      simp only [dif_pos h0, Finset.range_zero, Finset.sum_empty, List.replicate_zero, zero_mul]
      have hupd : Function.update S (kUAcc s) [] = S := Function.update_eq_self_iff.mpr hAcc.symm
      rw [hupd]
      exact EvalsToInTime.refl _ _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hklt : k < D := by omega
      simp only [dif_pos hklt] at h1
      let Sk := Function.update S (kUAcc s)
        (List.replicate (∑ j ∈ Finset.range k, qPoly.coeff j * n ^ j) ())
      have h2 := hterm ⟨k, hklt⟩ Sk (∑ j ∈ Finset.range k, qPoly.coeff j * n ^ j)
        (by simp [Sk, hN]) (by simp [Sk]) (by simp [Sk, hCur])
        (by simp [Sk, hNext]) (by simp [Sk, hTmp])
      have htr := EvalsToInTime.trans tm.step _ _ _ _ _ h1 h2
      have hsum : qPoly.coeff k * n ^ k + ∑ j ∈ Finset.range k, qPoly.coeff j * n ^ j =
          ∑ j ∈ Finset.range (k + 1), qPoly.coeff j * n ^ j := by
        rw [Finset.sum_range_succ, add_comm]
      have hupd : Function.update Sk (kUAcc s)
            (List.replicate (qPoly.coeff k * n ^ k + ∑ j ∈ Finset.range k, qPoly.coeff j * n ^ j) ()) =
          Function.update S (kUAcc s)
            (List.replicate (∑ j ∈ Finset.range (k + 1), qPoly.coeff j * n ^ j) ()) := by
        rw [hsum]
        simp [Sk]
      rw [hupd] at htr
      exact evalsToInTime_mono htr (by ring_nf; omega)
  have hfull := hchain D le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at hfull
  have heval : ∑ j ∈ Finset.range D, qPoly.coeff j * n ^ j = qPoly.eval n := by
    rw [hD, Polynomial.eval_eq_sum_range]
  rw [heval] at hfull
  exact evalsToInTime_mono hfull (by dsimp [polyEvalBound]; rw [hD])

/- Execution lemmas for Phases 0, 1, 3, and 4 of `clockedTM` -/

private noncomputable def readIn_eval (r : Option Bool × Fin s.nσ)
    (S : ∀ k, List (cΓ s k)) (bits : List Bool)
    (hIO : S (kIO s) = bits) (hRev : S (kInRev s) = []) (hUN : S (kUN s) = []) :
    EvalsToInTime (clockedTM s cT dT p mode).step
      ⟨some (lMain s cT dT p .readIn), (none, r), S⟩
      (some ⟨some (lMain s cT dT p .loadSub), (none, r),
        Function.update (Function.update (Function.update S (kIO s) [])
          (kInRev s) bits.reverse) (kUN s) (List.replicate bits.length ())⟩)
      (bits.length + 1) := by
  let tm := clockedTM s cT dT p mode
  have hgen : ∀ (bs acc : List Bool) (u : ℕ) (S₀ : ∀ k, List (cΓ s k)),
      S₀ (kIO s) = bs → S₀ (kInRev s) = acc → S₀ (kUN s) = List.replicate u () →
      EvalsToInTime tm.step
        ⟨some (lMain s cT dT p .readIn), (none, r), S₀⟩
        (some ⟨some (lMain s cT dT p .loadSub), (none, r),
          Function.update (Function.update (Function.update S₀ (kIO s) [])
            (kInRev s) (bs.reverse ++ acc)) (kUN s) (List.replicate (bs.length + u) ())⟩)
        (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
      intro acc u S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .readIn), (none, r), S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil] at hst
      have hupd : Function.update (Function.update (Function.update S₀ (kIO s) [])
          (kInRev s) ([] ++ acc)) (kUN s) (List.replicate (0 + u) ()) =
          Function.update S₀ (kIO s) [] := by
        funext k'
        by_cases hk1 : k' = kUN s
        · subst hk1; simp [h2]
        · by_cases hk2 : k' = kInRev s
          · subst hk2; simp [hk1, h1]
          · simp [hk1, hk2]
      change EvalsToInTime tm.step _ (some ⟨some (lMain s cT dT p .loadSub), (none, r),
        Function.update (Function.update (Function.update S₀ (kIO s) [])
          (kInRev s) ([] ++ acc)) (kUN s) (List.replicate (0 + u) ())⟩) 1
      rw [hupd]
      exact hst
    | cons b t ih =>
      intro acc u S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .readIn), (none, r), S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, List.head?_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons] at hst
      let S1 := Function.update (Function.update (Function.update S₀ (kIO s) t)
        (kInRev s) (b :: acc)) (kUN s) (List.replicate (u + 1) ())
      have hst' : EvalsToInTime tm.step ⟨some (lMain s cT dT p .readIn), (none, r), S₀⟩
          (some ⟨some (lMain s cT dT p .readIn), (none, r), S1⟩) 1 := by
        convert hst using 1
        congr 2
        funext k'; dsimp [S1]
        by_cases hk1 : k' = kUN s
        · subst hk1; simp [h2, List.replicate_succ]
        · by_cases hk2 : k' = kInRev s
          · subst hk2; simp [hk1, h1]
          · by_cases hk3 : k' = kIO s
            · subst hk3; simp [hk1, hk2]
            · simp [hk1, hk2, hk3]
      have hrec := ih (b :: acc) (u + 1) S1 (by simp [S1]) (by simp [S1]) (by simp [S1])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ hst' hrec
      have hfin : Function.update (Function.update (Function.update S1 (kIO s) [])
            (kInRev s) (t.reverse ++ b :: acc)) (kUN s) (List.replicate (t.length + (u + 1)) ()) =
          Function.update (Function.update (Function.update S₀ (kIO s) [])
            (kInRev s) ((b :: t).reverse ++ acc)) (kUN s) (List.replicate ((b :: t).length + u) ()) := by
        funext k'
        by_cases hk1 : k' = kUN s
        · subst hk1; simp [show t.length + (u + 1) = t.length + 1 + u by omega]
        · by_cases hk2 : k' = kInRev s
          · subst hk2; simp [hk1, List.reverse_cons, List.append_assoc]
          · by_cases hk3 : k' = kIO s
            · subst hk3; simp [hk1, hk2]
            · simp [S1, hk1, hk2, hk3]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by simp)
  simpa using hgen bits [] 0 S hIO hRev hUN

private def stksMatch (stks : List (List ℕ)) (S : ∀ k, List (cΓ s k)) : Prop :=
  stks.length = s.nK ∧ ∀ k : Fin s.nK, stks.getD k.val [] = (S (kSub s k)).map Fin.val

private def subLenSum (S : ∀ k, List (cΓ s k)) : ℕ :=
  ∑ k : Fin s.nK, (S (kSub s k)).length

private lemma subLenSum_update_sub (S : ∀ k, List (cΓ s k)) (k₀ : Fin s.nK)
    (l : List (Fin s.nΓ)) :
    subLenSum s (Function.update S (kSub s k₀) l) + (S (kSub s k₀)).length =
      subLenSum s S + l.length := by
  dsimp only [subLenSum]
  have h1 := Finset.add_sum_erase Finset.univ (fun k : Fin s.nK =>
    (Function.update S (kSub s k₀) l (kSub s k)).length) (Finset.mem_univ k₀)
  have h2 := Finset.add_sum_erase Finset.univ (fun k : Fin s.nK => (S (kSub s k)).length)
    (Finset.mem_univ k₀)
  have hsum_eq : ∑ k ∈ Finset.univ.erase k₀, (Function.update S (kSub s k₀) l (kSub s k)).length =
      ∑ k ∈ Finset.univ.erase k₀, (S (kSub s k)).length := by
    apply Finset.sum_congr rfl
    intro k hk
    have hne : kSub s k ≠ kSub s k₀ := fun h => (Finset.mem_erase.mp hk).1 (by injection h)
    rw [Function.update_of_ne hne]
  simp only [Function.update_self] at h1
  omega

private lemma subLenSum_update_aux (S : ∀ k, List (cΓ s k)) (ka : AuxK) (l : List (auxΓ ka)) :
    subLenSum s (Function.update S (.inl ka) l) = subLenSum s S := by
  dsimp only [subLenSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Function.update_of_ne (fun h => by cases h)]

private lemma sim_step_one
    (lo : Option (Fin s.nΛ)) (v : Fin s.nσ) (stks : List (List ℕ))
    (S : ∀ k, List (cΓ s k)) (T : ℕ)
    (hAcc : S (kUAcc s) = List.replicate (T + 1) ())
    (hAux : ∀ ka : AuxK, ka ≠ .uAcc → S (.inl ka) = [])
    (hm : stksMatch s stks S) :
    ∃ (lo' : Option (Fin s.nΛ)) (v' : Fin s.nσ) (S' : ∀ k, List (cΓ s k)),
      (lo'.map Fin.val, v'.val, (rawStep s (lo.map Fin.val, v.val, stks)).2.2) =
        rawStep s (lo.map Fin.val, v.val, stks) ∧
      stksMatch s (rawStep s (lo.map Fin.val, v.val, stks)).2.2 S' ∧
      S' (kUAcc s) = List.replicate T () ∧
      (∀ ka : AuxK, ka ≠ .uAcc → S' (.inl ka) = []) ∧
      subLenSum s S' ≤ subLenSum s S + 1 ∧
      Nonempty (EvalsToInTime (clockedTM s cT dT p mode).step
        ⟨some (lSim s cT dT p lo), (none, none, v), S⟩
        (some ⟨some (lSim s cT dT p lo'), (none, none, v'), S'⟩) 1) := by
  let tm := clockedTM s cT dT p mode
  have h1 := evalsToInTime_step (tm := tm) ⟨some (lSim s cT dT p lo), (none, none, v), S⟩ _ rfl
  simp only [tm, clockedTM, clockedProg, TM2.stepAux, hAcc, List.replicate_succ, List.head?_cons,
    Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
  let S0 := Function.update S (kUAcc s) (List.replicate T ())
  have hS0_acc : S0 (kUAcc s) = List.replicate T () := by simp [S0]
  have hS0_aux : ∀ ka : AuxK, ka ≠ .uAcc → S0 (.inl ka) = [] := by
    intro ka hne
    have : (.inl ka : CK s) ≠ kUAcc s := fun h => hne (by injection h)
    simp [S0, this, hAux ka hne]
  have hS0_sub : ∀ k : Fin s.nK, S0 (kSub s k) = S (kSub s k) := by
    intro k; simp [S0]
  have hS0_m : stksMatch s stks S0 := ⟨hm.1, fun k => by rw [hS0_sub]; exact hm.2 k⟩
  have hS0_sum : subLenSum s S0 = subLenSum s S := subLenSum_update_aux s S .uAcc _
  cases lo with
  | none =>
    simp only [TM2.stepAux] at h1
    refine ⟨none, v, S0, rfl, hS0_m, hS0_acc, hS0_aux, by omega, ⟨h1⟩⟩
  | some l =>
    dsimp only [simStepBody] at h1
    set instr := s.prog.getD l.val (6, 0, 0, [])
    set tag := instr.1
    set a := instr.2.1
    set b := instr.2.2.1
    set tbl := instr.2.2.2
    have hraw_eq : rawStep s (some l.val, v.val, stks) =
        if tag = 0 then
          let k := a % s.nK
          let sym := tbl.getD v.val 0 % s.nΓ
          (some (b % s.nΛ), v.val, setAt stks k (sym :: stks.getD k []))
        else if tag = 1 then
          let k := a % s.nK
          let rc := symCode s.nΓ (stks.getD k []).head?
          let v' := tbl.getD (v.val * (s.nΓ + 1) + rc) 0 % s.nσ
          (some (b % s.nΛ), v', stks)
        else if tag = 2 then
          let k := a % s.nK
          let stk := stks.getD k []
          let rc := symCode s.nΓ stk.head?
          let v' := tbl.getD (v.val * (s.nΓ + 1) + rc) 0 % s.nσ
          (some (b % s.nΛ), v', setAt stks k stk.tail)
        else if tag = 3 then
          let v' := tbl.getD v.val 0 % s.nσ
          (some (b % s.nΛ), v', stks)
        else if tag = 4 then
          let nxt := if tbl.getD v.val 0 = 0 then b % s.nΛ else a % s.nΛ
          (some nxt, v.val, stks)
        else if tag = 5 then
          (some (tbl.getD v.val 0 % s.nΛ), v.val, stks)
        else
          (none, v.val, stks) := rfl
    by_cases ht0 : tag = 0
    · -- tag = 0: push
      simp only [if_pos ht0] at h1 hraw_eq
      simp only [TM2.stepAux] at h1
      let k : Fin s.nK := ⟨a % s.nK, Nat.mod_lt _ (Nat.succ_pos _)⟩
      let nxt : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
      let sym : Fin s.nΓ := ⟨tbl.getD v.val 0 % s.nΓ, Nat.mod_lt _ (by show 0 < s.1.getD 1 0 + 2; omega)⟩
      let S' := Function.update S0 (kSub s k) (sym :: S0 (kSub s k))
      have hm' : stksMatch s (setAt stks k.val (sym.val :: stks.getD k.val [])) S' := by
        have hklt : k.val < stks.length := by rw [hm.1]; exact k.isLt
        refine ⟨(length_setAt stks hklt _).trans hm.1, fun k' => ?_⟩
        rw [getD_setAt stks hklt]
        by_cases heq : k'.val = k.val
        · have hkf : k' = k := Fin.ext heq
          subst hkf
          simp only [↓reduceIte, S', Function.update_self, List.map_cons]
          rw [hS0_m.2 k]
        · have hne : kSub s k' ≠ kSub s k := fun h => heq (by cases h; rfl)
          simp only [heq, ↓reduceIte, S', Function.update_of_ne hne]
          exact hS0_m.2 k'
      have hsum' : subLenSum s S' ≤ subLenSum s S + 1 := by
        have := subLenSum_update_sub s S0 k (sym :: S0 (kSub s k))
        simp only [List.length_cons] at this
        dsimp only [S']
        omega
      refine ⟨some nxt, v, S', ?_, ?_, ?_, ?_, hsum', ⟨h1⟩⟩
      · simp [hraw_eq, nxt]
      · simpa [hraw_eq, k, sym] using hm'
      · simp [S', hS0_acc]
      · intro ka hne; simp [S', hS0_aux ka hne]
    · by_cases ht1 : tag = 1
      · -- tag = 1: peek
        simp only [if_neg ht0, if_pos ht1] at h1 hraw_eq
        simp only [TM2.stepAux] at h1
        let k : Fin s.nK := ⟨a % s.nK, Nat.mod_lt _ (Nat.succ_pos _)⟩
        let nxt : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
        let v' : Fin s.nσ := ⟨tbl.getD (v.val * (s.nΓ + 1) + symCodeFin (S0 (kSub s k)).head?) 0 % s.nσ,
          Nat.mod_lt _ (Nat.succ_pos _)⟩
        have hrc : symCodeFin (S0 (kSub s k)).head? = symCode s.nΓ (stks.getD k.val []).head? := by
          rw [symCodeFin_eq, hS0_m.2 k, List.head?_map]
        refine ⟨some nxt, v', S0, ?_, ?_, hS0_acc, hS0_aux, by omega, ⟨h1⟩⟩
        · simp [hraw_eq, nxt, v', k, hrc]
        · simpa [hraw_eq] using hS0_m
      · by_cases ht2 : tag = 2
        · -- tag = 2: pop
          simp only [if_neg ht0, if_neg ht1, if_pos ht2] at h1 hraw_eq
          simp only [TM2.stepAux] at h1
          let k : Fin s.nK := ⟨a % s.nK, Nat.mod_lt _ (Nat.succ_pos _)⟩
          let nxt : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
          let v' : Fin s.nσ := ⟨tbl.getD (v.val * (s.nΓ + 1) + symCodeFin (S0 (kSub s k)).head?) 0 % s.nσ,
            Nat.mod_lt _ (Nat.succ_pos _)⟩
          let S' := Function.update S0 (kSub s k) (S0 (kSub s k)).tail
          have hrc : symCodeFin (S0 (kSub s k)).head? = symCode s.nΓ (stks.getD k.val []).head? := by
            rw [symCodeFin_eq, hS0_m.2 k, List.head?_map]
          have hm' : stksMatch s (setAt stks k.val (stks.getD k.val []).tail) S' := by
            have hklt : k.val < stks.length := by rw [hm.1]; exact k.isLt
            refine ⟨(length_setAt stks hklt _).trans hm.1, fun k' => ?_⟩
            rw [getD_setAt stks hklt]
            by_cases heq : k'.val = k.val
            · have hkf : k' = k := Fin.ext heq
              subst hkf
              simp only [↓reduceIte, S', Function.update_self, List.map_tail]
              rw [hS0_m.2 k]
            · have hne : kSub s k' ≠ kSub s k := fun h => heq (by cases h; rfl)
              simp only [heq, ↓reduceIte, S', Function.update_of_ne hne]
              exact hS0_m.2 k'
          have hsum' : subLenSum s S' ≤ subLenSum s S + 1 := by
            have := subLenSum_update_sub s S0 k (S0 (kSub s k)).tail
            have htl : (S0 (kSub s k)).tail.length ≤ (S0 (kSub s k)).length := by
              cases S0 (kSub s k) <;> simp
            dsimp only [S']
            omega
          refine ⟨some nxt, v', S', ?_, ?_, ?_, ?_, hsum', ⟨h1⟩⟩
          · simp [hraw_eq, nxt, v', k, hrc]
          · simpa [hraw_eq, k] using hm'
          · simp [S', hS0_acc]
          · intro ka hne; simp [S', hS0_aux ka hne]
        · by_cases ht3 : tag = 3
          · -- tag = 3: load
            simp only [if_neg ht0, if_neg ht1, if_neg ht2, if_pos ht3] at h1 hraw_eq
            simp only [TM2.stepAux] at h1
            let nxt : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
            let v' : Fin s.nσ := ⟨tbl.getD v.val 0 % s.nσ, Nat.mod_lt _ (Nat.succ_pos _)⟩
            refine ⟨some nxt, v', S0, ?_, ?_, hS0_acc, hS0_aux, by omega, ⟨h1⟩⟩
            · simp [hraw_eq, nxt, v']
            · simpa [hraw_eq] using hS0_m
          · by_cases ht4 : tag = 4
            · -- tag = 4: branch
              simp only [if_neg ht0, if_neg ht1, if_neg ht2, if_neg ht3, if_pos ht4] at h1 hraw_eq
              simp only [TM2.stepAux] at h1
              by_cases hbr : tbl.getD v.val 0 = 0
              · have hbr' : (s.prog.getD l.val (6, 0, 0, [])).2.2.2.getD v.val 0 = 0 := hbr
                simp only [hbr', decide_true, Bool.cond_true] at h1
                let nxt : Fin s.nΛ := ⟨b % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
                refine ⟨some nxt, v, S0, ?_, ?_, hS0_acc, hS0_aux, by omega, ⟨h1⟩⟩
                · simp only [Option.map_some]; rw [hraw_eq, if_pos hbr]
                · simpa [hraw_eq] using hS0_m
              · have hbr' : (s.prog.getD l.val (6, 0, 0, [])).2.2.2.getD v.val 0 ≠ 0 := hbr
                simp only [hbr', decide_false, Bool.cond_false] at h1
                let nxt : Fin s.nΛ := ⟨a % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
                refine ⟨some nxt, v, S0, ?_, ?_, hS0_acc, hS0_aux, by omega, ⟨h1⟩⟩
                · simp only [Option.map_some]; rw [hraw_eq, if_neg hbr]
                · simpa [hraw_eq] using hS0_m
            · by_cases ht5 : tag = 5
              · -- tag = 5: goto
                simp only [if_neg ht0, if_neg ht1, if_neg ht2, if_neg ht3, if_neg ht4, if_pos ht5] at h1 hraw_eq
                simp only [TM2.stepAux] at h1
                let nxt : Fin s.nΛ := ⟨tbl.getD v.val 0 % s.nΛ, Nat.mod_lt _ (Nat.succ_pos _)⟩
                refine ⟨some nxt, v, S0, ?_, ?_, hS0_acc, hS0_aux, by omega, ⟨h1⟩⟩
                · simp [hraw_eq, nxt]
                · simpa [hraw_eq] using hS0_m
              · -- tag ≥ 6: halt
                simp only [if_neg ht0, if_neg ht1, if_neg ht2, if_neg ht3, if_neg ht4, if_neg ht5] at h1 hraw_eq
                simp only [TM2.stepAux] at h1
                refine ⟨none, v, S0, ?_, ?_, hS0_acc, hS0_aux, by omega, ⟨h1⟩⟩
                · simp [hraw_eq]
                · simpa [hraw_eq] using hS0_m

private lemma sim_eval (T : ℕ)
    (lo : Option (Fin s.nΛ)) (v : Fin s.nσ) (stks : List (List ℕ))
    (S : ∀ k, List (cΓ s k))
    (hAcc : S (kUAcc s) = List.replicate T ())
    (hAux : ∀ ka : AuxK, ka ≠ .uAcc → S (.inl ka) = [])
    (hm : stksMatch s stks S) :
    ∃ (vFin : Fin s.nσ) (SFin : ∀ k, List (cΓ s k)),
      stksMatch s ((rawStep s)^[T] (lo.map Fin.val, v.val, stks)).2.2 SFin ∧
      (∀ ka : AuxK, SFin (.inl ka) = []) ∧
      subLenSum s SFin ≤ subLenSum s S + T ∧
      Nonempty (EvalsToInTime (clockedTM s cT dT p mode).step
        ⟨some (lSim s cT dT p lo), (none, none, v), S⟩
        (some ⟨some (lMain s cT dT p .extract), (none, none, vFin), SFin⟩) (T + 1)) := by
  let tm := clockedTM s cT dT p mode
  induction T generalizing lo v stks S with
  | zero =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some (lSim s cT dT p lo), (none, none, v), S⟩ _ rfl
    simp only [tm, clockedTM, clockedProg, TM2.stepAux, hAcc, List.replicate_zero,
      List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
    have hupd : Function.update S (kUAcc s) [] = S := Function.update_eq_self_iff.mpr (by simpa using hAcc.symm)
    rw [hupd] at h1
    refine ⟨v, S, hm, fun ka => ?_, by omega, ⟨h1⟩⟩
    by_cases hka : ka = .uAcc
    · subst hka; simpa using hAcc
    · exact hAux ka hka
  | succ t ih =>
    obtain ⟨lo', v', S', hstep_eq, hm', hAcc', hAux', hsum', ⟨hev1⟩⟩ :=
      sim_step_one s cT dT p mode lo v stks S t hAcc hAux hm
    obtain ⟨vFin, SFin, hmFin, hAuxFin, hsumFin, ⟨hev2⟩⟩ :=
      ih lo' v' (rawStep s (lo.map Fin.val, v.val, stks)).2.2 S' hAcc' hAux' hm'
    rw [hstep_eq] at hmFin
    have htr := EvalsToInTime.trans tm.step 1 (t + 1) _ _ _ hev1 hev2
    refine ⟨vFin, SFin, ?_, hAuxFin, by omega, ⟨evalsToInTime_mono htr (by omega)⟩⟩
    rw [Function.iterate_succ_apply]
    exact hmFin

private abbrev clearSubStks (S : ∀ k, List (cΓ s k)) : ∀ k, List (cΓ s k) :=
  fun k => match k with | .inl ka => S (.inl ka) | .inr _ => []

private lemma clearSub_eval
    (r : Option Bool × Fin s.nσ) (S : ∀ k, List (cΓ s k)) :
    Nonempty (EvalsToInTime (clockedTM s cT dT p mode).step
      ⟨some (lClr s cT dT p ⟨0, Nat.succ_pos _⟩), (none, r), S⟩
      (some ⟨some (lMain s cT dT p .writeOut), (none, r), clearSubStks s S⟩)
      (subLenSum s S + s.nK)) := by
  let tm := clockedTM s cT dT p mode
  suffices h : ∀ (i : ℕ) (hi : i ≤ s.nK) (S₀ : ∀ k, List (cΓ s k)),
      (∀ k : Fin s.nK, k.val < i → S₀ (kSub s k) = []) →
      Nonempty (EvalsToInTime tm.step
        ⟨some (if hlt : i < s.nK then lClr s cT dT p ⟨i, hlt⟩ else lMain s cT dT p .writeOut),
          (none, r), S₀⟩
        (some ⟨some (lMain s cT dT p .writeOut), (none, r), clearSubStks s S₀⟩)
        (subLenSum s S₀ + (s.nK - i))) by
    have h0 := h 0 (Nat.zero_le _) S (fun _ hk => by omega)
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.sub_zero] at h0
    exact h0
  intro i hi
  induction hrem : s.nK - i generalizing i with
  | zero =>
    intro S₀ hclr
    have hieq : i = s.nK := by omega
    subst hieq
    simp only [lt_irrefl, ↓reduceDIte]
    have hSeq : clearSubStks s S₀ = S₀ := by
      funext k
      cases k with
      | inl ka => rfl
      | inr kf => exact (hclr kf kf.isLt).symm
    rw [hSeq]
    exact ⟨evalsToInTime_mono (EvalsToInTime.refl _ _) (Nat.zero_le _)⟩
  | succ rem ih =>
    intro S₀ hclr
    have hlt : i < s.nK := by omega
    simp only [hlt, ↓reduceDIte]
    let ki : Fin s.nK := ⟨i, hlt⟩
    let lNxt : CL s cT dT p := if h2 : i + 1 < s.nK then lClr s cT dT p ⟨i + 1, h2⟩ else lMain s cT dT p .writeOut
    have hcl := clear_loop_eval s cT dT p mode (kSub s ki) (lClr s cT dT p ki) lNxt rfl r S₀
    let S1 := Function.update S₀ (kSub s ki) []
    have hclr1 : ∀ k : Fin s.nK, k.val < i + 1 → S1 (kSub s k) = [] := by
      intro k hk
      by_cases heq : k = ki
      · subst heq; simp [S1]
      · have hne : kSub s k ≠ kSub s ki := fun h => heq (by injection h)
        dsimp only [S1]
        rw [Function.update_of_ne hne]
        exact hclr k (by have : k.val ≠ i := fun h => heq (Fin.ext h); omega)
    obtain ⟨hrec⟩ := ih (i + 1) (by omega) (by omega) S1 hclr1
    have htr := EvalsToInTime.trans tm.step _ _ _ _ _ hcl hrec
    have hfin_eq : clearSubStks s S1 = clearSubStks s S₀ := by
      funext k; cases k with
      | inl ka => simp [clearSubStks, S1]
      | inr _ => rfl
    rw [hfin_eq] at htr
    have hsum1 : subLenSum s S1 + (S₀ (kSub s ki)).length = subLenSum s S₀ := by
      have := subLenSum_update_sub s S₀ ki []
      simpa [S1] using this
    exact ⟨evalsToInTime_mono htr (by omega)⟩

private lemma extractList_eval (v : Fin s.nσ) (S : ∀ k, List (cΓ s k))
    (hAux : ∀ ka : AuxK, S (.inl ka) = []) :
    ∃ S' : ∀ k, List (cΓ s k),
      S' (kOutRev s) =
        (BitstringEncoding.bitEncode
          (decodeBitList ((S (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩)).map
            (fun sym => specOutBit s sym.val)))).reverse ∧
      (∀ ka : AuxK, ka ≠ .outRev → S' (.inl ka) = []) ∧
      subLenSum s S' ≤ subLenSum s S ∧
      Nonempty (EvalsToInTime (clockedTM s cT dT p .listOut).step
        ⟨some (lMain s cT dT p .extract), (none, none, v), S⟩
        (some ⟨some (lClr s cT dT p ⟨0, Nat.succ_pos _⟩), initCS s, S'⟩)
        ((S (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩)).length + 1)) := by
  let tm := clockedTM s cT dT p .listOut
  let k1 : Fin s.nK := ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩
  suffices h : ∀ (n : ℕ) (S₀ : ∀ k, List (cΓ s k)) (acc : List Bool),
      (S₀ (kSub s k1)).length ≤ n →
      S₀ (kOutRev s) = acc →
      (∀ ka : AuxK, ka ≠ .outRev → S₀ (.inl ka) = []) →
      ∃ S' : ∀ k, List (cΓ s k),
        S' (kOutRev s) =
          (BitstringEncoding.bitEncode
            (decodeBitList ((S₀ (kSub s k1)).map (fun sym => specOutBit s sym.val)))).reverse ++ acc ∧
        (∀ ka : AuxK, ka ≠ .outRev → S' (.inl ka) = []) ∧
        subLenSum s S' ≤ subLenSum s S₀ ∧
        Nonempty (EvalsToInTime tm.step
          ⟨some (lMain s cT dT p .extract), (none, none, v), S₀⟩
          (some ⟨some (lClr s cT dT p ⟨0, Nat.succ_pos _⟩), initCS s, S'⟩)
          ((S₀ (kSub s k1)).length + 1)) by
    obtain ⟨S', h1, h2, h3, h4⟩ := h (S (kSub s k1)).length S [] le_rfl (hAux .outRev) (fun ka _ => hAux ka)
    exact ⟨S', by simpa using h1, h2, h3, h4⟩
  intro n
  induction n with
  | zero =>
    intro S₀ acc hlen hOut hRest
    have hnil : S₀ (kSub s k1) = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hnil' : S₀ (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩) = [] := hnil
    have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .extract), (none, none, v), S₀⟩ _ rfl
    simp only [tm, clockedTM, clockedProg, TM2.stepAux, hnil', List.head?_nil, Option.map_none,
      show (none == some true) = false from rfl, Bool.cond_false, List.tail_nil] at h1
    have hS' : Function.update S₀ (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩) [] = S₀ :=
      Function.update_eq_self_iff.mpr hnil'.symm
    rw [hS'] at h1
    refine ⟨S₀, ?_, hRest, le_rfl, ⟨by simpa [hnil] using h1⟩⟩
    simp [hnil, decodeBitList, hOut, show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl]
  | succ n ih =>
    intro S₀ acc hlen hOut hRest
    cases hL : S₀ (kSub s k1) with
    | nil =>
      have hL' : S₀ (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩) = [] := hL
      have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .extract), (none, none, v), S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, hL', List.head?_nil, Option.map_none,
        show (none == some true) = false from rfl, Bool.cond_false, List.tail_nil] at h1
      have hS' : Function.update S₀ (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩) [] = S₀ :=
        Function.update_eq_self_iff.mpr hL'.symm
      rw [hS'] at h1
      refine ⟨S₀, ?_, hRest, le_rfl, ⟨by simpa [hL] using h1⟩⟩
      simp [decodeBitList, hOut, show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl]
    | cons a1 rest1 =>
      have hL' : S₀ (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩) = a1 :: rest1 := hL
      cases hba1 : specOutBit s a1.val with
      | false =>
        have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .extract), (none, none, v), S₀⟩ _ rfl
        simp only [tm, clockedTM, clockedProg, TM2.stepAux, hL', List.head?_cons, Option.map_some,
          hba1, show (some false == some true) = false from rfl, Bool.cond_false, List.tail_cons] at h1
        let S' := Function.update S₀ (kSub s k1) rest1
        have hsum' : subLenSum s S' ≤ subLenSum s S₀ := by
          have := subLenSum_update_sub s S₀ k1 rest1
          rw [hL, List.length_cons] at this; dsimp only [S']; omega
        refine ⟨S', ?_, fun ka hne => by simp [S', hRest ka hne], hsum', ⟨evalsToInTime_mono h1 (by simp)⟩⟩
        have hdec : decodeBitList (false :: rest1.map (fun sym => specOutBit s sym.val)) = [] := by
          cases rest1 with
          | nil => rfl
          | cons a2 rest2 =>
            cases rest2 with
            | nil => rfl
            | cons a3 rest3 => rfl
        simp [S', hOut, hba1, hdec, show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl]
      | true =>
        cases rest1 with
        | nil =>
          have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .extract), (none, none, v), S₀⟩ _ rfl
          simp only [tm, clockedTM, clockedProg, TM2.stepAux, hL', List.head?_cons, Option.map_some,
            hba1, beq_self_eq_true, Bool.cond_true, List.tail_cons, Function.update_self,
            Function.update_idem, List.head?_nil, Option.map_none, Option.isSome_none,
            Bool.cond_false, List.tail_nil] at h1
          let S' := Function.update S₀ (kSub s k1) []
          have hsum' : subLenSum s S' ≤ subLenSum s S₀ := by
            have := subLenSum_update_sub s S₀ k1 []
            rw [hL, List.length_cons, List.length_nil] at this; dsimp only [S']; omega
          refine ⟨S', ?_, fun ka hne => by simp [S', hRest ka hne], hsum', ⟨evalsToInTime_mono h1 (by simp)⟩⟩
          simp [S', hOut, hba1, decodeBitList, show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl]
        | cons a2 rest2 =>
          cases rest2 with
          | nil =>
            have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .extract), (none, none, v), S₀⟩ _ rfl
            simp only [tm, clockedTM, clockedProg, TM2.stepAux, hL', List.head?_cons, Option.map_some,
              hba1, beq_self_eq_true, Bool.cond_true, List.tail_cons, Function.update_self,
              Function.update_idem, Option.isSome_some, List.head?_nil, Option.map_none,
              show (none == some false) = false from rfl, Bool.cond_false, List.tail_nil] at h1
            let S' := Function.update S₀ (kSub s k1) []
            have hsum' : subLenSum s S' ≤ subLenSum s S₀ := by
              have := subLenSum_update_sub s S₀ k1 []
              rw [hL, List.length_cons, List.length_cons, List.length_nil] at this; dsimp only [S']; omega
            refine ⟨S', ?_, fun ka hne => by simp [S', hRest ka hne], hsum', ⟨evalsToInTime_mono h1 (by simp)⟩⟩
            simp [S', hOut, hba1, decodeBitList, show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl]
          | cons a3 rest3 =>
            cases hba3 : specOutBit s a3.val with
            | true =>
              have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .extract), (none, none, v), S₀⟩ _ rfl
              simp only [tm, clockedTM, clockedProg, TM2.stepAux, hL', List.head?_cons, Option.map_some,
                hba1, hba3, beq_self_eq_true, Bool.cond_true, List.tail_cons, Function.update_self,
                Function.update_idem, Option.isSome_some,
                show (some true == some false) = false from rfl, Bool.cond_false] at h1
              let S' := Function.update S₀ (kSub s k1) rest3
              have hsum' : subLenSum s S' ≤ subLenSum s S₀ := by
                have := subLenSum_update_sub s S₀ k1 rest3
                rw [hL] at this; simp only [List.length_cons] at this; dsimp only [S']; omega
              refine ⟨S', ?_, fun ka hne => by simp [S', hRest ka hne], hsum', ⟨evalsToInTime_mono h1 (by simp)⟩⟩
              simp [S', hOut, hba1, hba3, decodeBitList, show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl]
            | false =>
              have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .extract), (none, none, v), S₀⟩ _ rfl
              simp only [tm, clockedTM, clockedProg, TM2.stepAux, hL', List.head?_cons, Option.map_some,
                hba1, hba3, beq_self_eq_true, Bool.cond_true, List.tail_cons, Function.update_self,
                Function.update_idem, Option.isSome_some, Option.getD_some,
                Function.update_of_ne ((fun h => by cases h) : kOutRev s ≠ kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩), hOut] at h1
              let b2 := specOutBit s a2.val
              let S1 := Function.update (Function.update S₀ (kSub s k1) rest3) (kOutRev s) (false :: b2 :: true :: acc)
              have h1' : EvalsToInTime tm.step ⟨some (lMain s cT dT p .extract), (none, none, v), S₀⟩
                  (some ⟨some (lMain s cT dT p .extract), (none, none, v), S1⟩) 1 := h1
              have hS1_k1 : S1 (kSub s k1) = rest3 := by simp [S1]
              have hlen1 : (S1 (kSub s k1)).length ≤ n := by
                rw [hS1_k1]; rw [hL] at hlen; simp only [List.length_cons] at hlen; omega
              obtain ⟨S', hS'out, hS'rest, hS'sum, ⟨hrec⟩⟩ := ih S1 (false :: b2 :: true :: acc)
                hlen1 (by simp [S1]) (fun ka hne => by
                  have hne' : (.inl ka : CK s) ≠ kOutRev s := fun h => hne (by injection h)
                  simp [S1, hne', hRest ka hne])
              have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ h1' hrec
              have hsum1 : subLenSum s S1 ≤ subLenSum s S₀ := by
                dsimp only [S1]
                rw [subLenSum_update_aux]
                have := subLenSum_update_sub s S₀ k1 rest3
                rw [hL] at this; simp only [List.length_cons] at this; omega
              refine ⟨S', ?_, hS'rest, hS'sum.trans hsum1, ⟨evalsToInTime_mono htr ?_⟩⟩
              · rw [hS'out, hS1_k1]
                simp only [List.map_cons, hba1, hba3, decodeBitList, bitEncode_cons_bool,
                  List.reverse_cons, List.append_assoc]
                rfl
              · rw [hS1_k1]; simp only [List.length_cons]; omega

private noncomputable def writeList_eval (S : ∀ k, List (cΓ s k)) (out : List Bool)
    (hOut : S (kOutRev s) = out) (hAll : ∀ k, k ≠ kOutRev s → S k = []) :
    EvalsToInTime (clockedTM s cT dT p .listOut).step
      ⟨some (lMain s cT dT p .writeOut), initCS s, S⟩
      (some ⟨none, initCS s,
        Function.update (fun k => ([] : List (cΓ s k))) (kIO s) out.reverse⟩)
      (out.length + 1) := by
  let tm := clockedTM s cT dT p .listOut
  have hgen : ∀ (ys acc : List Bool) (S₀ : ∀ k, List (cΓ s k)),
      S₀ (kOutRev s) = ys → S₀ (kIO s) = acc →
      (∀ k, k ≠ kOutRev s → k ≠ kIO s → S₀ k = []) →
      EvalsToInTime tm.step
        ⟨some (lMain s cT dT p .writeOut), initCS s, S₀⟩
        (some ⟨none, initCS s,
          Function.update (fun k => ([] : List (cΓ s k))) (kIO s) (ys.reverse ++ acc)⟩)
        (ys.length + 1) := by
    intro ys
    induction ys with
    | nil =>
      intro acc S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .writeOut), initCS s, S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil] at hst
      have hupd : Function.update S₀ (kOutRev s) [] =
          Function.update (fun k => ([] : List (cΓ s k))) (kIO s) ([] ++ acc) := by
        funext k'
        by_cases hk1 : k' = kIO s
        · subst hk1; simp [h1]
        · by_cases hk2 : k' = kOutRev s
          · subst hk2; simp [hk1]
          · simp [hk1, hk2, h2 k' hk2 hk1]
      rw [hupd] at hst
      exact hst
    | cons b t ih =>
      intro acc S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .writeOut), initCS s, S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, List.head?_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
        Function.update_of_ne ((fun h => by cases h) : kIO s ≠ kOutRev s), h1] at hst
      let S1 := Function.update (Function.update S₀ (kOutRev s) t) (kIO s) (b :: acc)
      have hrec := ih (b :: acc) S1 (by simp [S1]) (by simp [S1])
        (fun k hk1 hk2 => by simp [S1, hk1, hk2, h2 k hk1 hk2])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ hst hrec
      have hrev : t.reverse ++ b :: acc = (b :: t).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at htr
      exact evalsToInTime_mono htr (by simp)
  simpa using hgen out [] S hOut (hAll (kIO s) (fun h => by cases h)) (fun k hk1 _ => hAll k hk1)

/- Shared core: Phases 1 + 2 + 3 of `clockedTM` -/
private lemma runClockedCore_eval (bits : List Bool) :
    let T := cT * (bits.length + 1) ^ dT
    ∃ (vFin : Fin s.nσ) (SFin : ∀ k, List (cΓ s k)),
      stksMatch s ((rawStep s)^[T] (rawInitCfg s bits)).2.2 SFin ∧
      (∀ ka : AuxK, SFin (.inl ka) = []) ∧
      subLenSum s SFin ≤ bits.length + T ∧
      Nonempty (EvalsToInTime (clockedTM s cT dT p mode).step
        ⟨some (lMain s cT dT p .readIn), initCS s,
          Function.update (fun k => ([] : List (cΓ s k))) (kIO s) bits⟩
        (some ⟨some (lMain s cT dT p .extract), (none, none, vFin), SFin⟩)
        (3 * bits.length + 3 + polyEvalBound (pClock cT dT) bits.length + (T + 1))) := by
  let tm := clockedTM s cT dT p mode
  let T := cT * (bits.length + 1) ^ dT
  let S0 : ∀ k, List (cΓ s k) := Function.update (fun k => ([] : List (cΓ s k))) (kIO s) bits
  let r0 : Option Bool × Fin s.nσ := (none, ⟨0, Nat.succ_pos _⟩)
  have hread := readIn_eval s cT dT p mode r0 S0 bits (by simp [S0]) (by simp [S0]) (by simp [S0])
  let S1 := Function.update (Function.update (Function.update S0 (kIO s) [])
    (kInRev s) bits.reverse) (kUN s) (List.replicate bits.length ())
  have hload := moveBool_loop_eval s cT dT p mode (kInRev s) (kSub s ⟨0, Nat.succ_pos _⟩)
    (fun h => by cases h) rfl (symOfBool s) (lMain s cT dT p .loadSub)
    (lPolyC s cT dT p (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit)) rfl r0 S1
    bits.reverse (by simp [S1, list_map_cast_rfl])
  let S2 := Function.update (Function.update S1 (kInRev s) []) (kSub s ⟨0, Nat.succ_pos _⟩)
    (bits.reverse.reverse.map (symOfBool s) ++ S1 (kSub s ⟨0, Nat.succ_pos _⟩))
  have hpoly := polyEval_eval s cT dT p mode (pClock cT dT) (DClock cT dT) rfl
    (lPolyC s cT dT p) (lMain s cT dT p .clearN1) (fun _ => rfl) r0 S2 bits.length
    (by simp [S2, S1]) (by simp [S2, S1, S0]) (by simp [S2, S1, S0])
    (by simp [S2, S1, S0]) (by simp [S2, S1, S0])
  let S3 := Function.update S2 (kUAcc s) (List.replicate ((pClock cT dT).eval bits.length) ())
  have hclN := clear_loop_eval s cT dT p mode (kUN s) (lMain s cT dT p .clearN1)
    (lSim s cT dT p (some ⟨0, Nat.succ_pos _⟩)) rfl r0 S3
  let S4 := Function.update S3 (kUN s) []
  have hS4_acc : S4 (kUAcc s) = List.replicate T () := by
    simp [S4, S3, T]
  have hS4_aux : ∀ ka : AuxK, ka ≠ .uAcc → S4 (.inl ka) = [] := by
    intro ka hne
    cases ka <;> try exact (hne rfl).elim
    all_goals simp [S4, S3, S2, S1, S0]
  have hS4_sub : ∀ k : Fin s.nK, S4 (kSub s k) =
      if k.val = 0 then bits.map (symOfBool s) else [] := by
    intro k
    by_cases hk0 : k.val = 0
    · have hkeq : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext hk0
      subst hkeq
      simp [S4, S3, S2, S1, S0]
    · have hne : k ≠ 0 := fun h => hk0 (by rw [h]; rfl)
      simp [S4, S3, S2, S1, S0, hne]
  have hS4_match : stksMatch s (rawInitCfg s bits).2.2 S4 := by
    dsimp only [rawInitCfg]
    refine ⟨(length_setAt _ (by simp) _).trans (List.length_replicate), fun k => ?_⟩
    rw [getD_setAt _ (by simp), hS4_sub k]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, List.map_map]
      apply List.map_congr_left
      intro b _; cases b <;> rfl
    · simp only [hk0, ↓reduceIte, List.map_nil]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
  have hS4_sum : subLenSum s S4 = bits.length := by
    dsimp only [subLenSum]
    have h1 := Finset.add_sum_erase Finset.univ (fun k : Fin s.nK => (S4 (kSub s k)).length)
      (Finset.mem_univ (⟨0, Nat.succ_pos _⟩ : Fin s.nK))
    have hrest : ∑ k ∈ Finset.univ.erase (⟨0, Nat.succ_pos _⟩ : Fin s.nK), (S4 (kSub s k)).length = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hne : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      simp [hS4_sub k, hne]
    rw [hrest, add_zero] at h1
    rw [← h1, hS4_sub ⟨0, Nat.succ_pos _⟩]
    simp
  obtain ⟨vFin, SFin, hmFin, hAuxFin, hsumFin, ⟨hsim⟩⟩ :=
    sim_eval s cT dT p mode T (some ⟨0, Nat.succ_pos _⟩) ⟨0, Nat.succ_pos _⟩
      (rawInitCfg s bits).2.2 S4 hS4_acc hS4_aux hS4_match
  have htr := EvalsToInTime.trans tm.step _ _ _ _ _
    (EvalsToInTime.trans tm.step _ _ _ _ _
      (EvalsToInTime.trans tm.step _ _ _ _ _
        (EvalsToInTime.trans tm.step _ _ _ _ _ hread hload) hpoly) hclN) hsim
  have hS3_uN : (S3 (kUN s)).length = bits.length := by simp [S3, S2, S1]
  refine ⟨vFin, SFin, hmFin, hAuxFin, by omega, ⟨evalsToInTime_mono htr ?_⟩⟩
  rw [hS3_uN, List.length_reverse]
  omega

private noncomputable def clockedListTimePoly (s : SpecCode) (cT dT : ℕ) : Polynomial ℕ :=
  let pc := pClock cT dT
  let polyC : Polynomial ℕ :=
    Polynomial.C (pc.natDegree + 1) *
      (Polynomial.C (pc.natDegree + 1) * (pc.comp (Polynomial.X + 1) * (3 * Polynomial.X + 4) + 3) + 3)
  20 + Polynomial.C s.nK + 15 * Polynomial.X + 10 * polyC

private lemma isPolyTime_evalSpecList (s : SpecCode) (cT dT : ℕ) :
    IsPolyTime (evalSpecList s cT dT) := by
  let tm := clockedTM s cT dT 0 .listOut
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := clockedListTimePoly s cT dT
    outputsFun := fun x => Classical.choice ?_ }⟩
  have hmap_refl : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := List.map_id
  simp only [TM2OutputsInTime, hmap_refl, Option.map_some]
  let bits := BitstringEncoding.bitEncode x
  let T := cT * (bits.length + 1) ^ dT
  have hSinit : initList tm bits =
      ⟨some (lMain s cT dT 0 .readIn), initCS s,
        Function.update (fun k => ([] : List (cΓ s k))) (kIO s) bits⟩ := by
    dsimp only [initList, tm, clockedTM]
    congr 1; funext k; by_cases hk : k = kIO s
    · subst hk; rfl
    · simp [hk]
  have hShalt : ∀ l : List Bool, haltList tm l =
      ⟨none, initCS s, Function.update (fun k => ([] : List (cΓ s k))) (kIO s) l⟩ := by
    intro l; dsimp only [haltList, tm, clockedTM]
    congr 1; funext k; by_cases hk : k = kIO s
    · subst hk; rfl
    · simp [hk]
  change Nonempty (EvalsToInTime tm.step (initList tm bits)
    (some (haltList tm (BitstringEncoding.bitEncode (evalSpecList s cT dT x))))
    ((clockedListTimePoly s cT dT).eval bits.length))
  rw [hSinit, hShalt]
  obtain ⟨vFin, SFin, hmFin, hAuxFin, hsumFin, ⟨hcore⟩⟩ :=
    runClockedCore_eval s cT dT 0 .listOut bits
  obtain ⟨SEx, hSEx_out, hSEx_aux, hSEx_sum, ⟨hex⟩⟩ :=
    extractList_eval s cT dT 0 vFin SFin hAuxFin
  obtain ⟨hclr⟩ := clearSub_eval s cT dT 0 .listOut (none, ⟨0, Nat.succ_pos _⟩) SEx
  let SClr : ∀ k, List (cΓ s k) := clearSubStks s SEx
  have hSClr_out : SClr (kOutRev s) = SEx (kOutRev s) := rfl
  have hSClr_all : ∀ k, k ≠ kOutRev s → SClr k = [] := by
    intro k hk
    cases k with
    | inl ka => exact hSEx_aux ka (fun h => hk (congrArg Sum.inl h))
    | inr _ => rfl
  have hwr := writeList_eval s cT dT 0 SClr (SEx (kOutRev s)) hSClr_out hSClr_all
  change EvalsToInTime tm.step _ (some ⟨some (lMain s cT dT 0 .writeOut), initCS s, SClr⟩) _ at hclr
  have htr := EvalsToInTime.trans tm.step _ _ _ _ _
    (EvalsToInTime.trans tm.step _ _ _ _ _
      (EvalsToInTime.trans tm.step _ _ _ _ _ hcore hex) hclr) hwr
  have hk1_bits : (SFin (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩)).map (fun sym => specOutBit s sym.val) =
      runSpecBits s T bits := by
    dsimp only [runSpecBits]
    rw [hmFin.2 ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩, List.map_map]
    rfl
  have hrev_eq : (SEx (kOutRev s)).reverse = BitstringEncoding.bitEncode (evalSpecList s cT dT x) := by
    rw [hSEx_out, hk1_bits, List.reverse_reverse]
    rfl
  rw [hrev_eq] at htr
  refine ⟨evalsToInTime_mono htr ?_⟩
  have hT_le : T ≤ polyEvalBound (pClock cT dT) bits.length := by
    have h1 : T = (pClock cT dT).eval bits.length := (eval_pClock cT dT bits.length).symm
    rw [h1]
    exact (poly_eval_mono (pClock cT dT) (Nat.le_succ _)).trans (poly_eval_succ_le_bound _ _)
  have hk1_le : (SFin (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩)).length ≤ subLenSum s SFin :=
    Finset.single_le_sum (f := fun k : Fin s.nK => (SFin (kSub s k)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hout_len : (SEx (kOutRev s)).length ≤ 3 * (bits.length + T) := by
    rw [hSEx_out, List.length_reverse, bitEncode_listBool_length]
    have h1 := length_decodeBitList_le ((SFin (kSub s ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩)).map
      (fun sym => specOutBit s sym.val))
    rw [List.length_map] at h1
    omega
  have htime_eval : (clockedListTimePoly s cT dT).eval bits.length =
      20 + s.nK + 15 * bits.length + 10 * polyEvalBound (pClock cT dT) bits.length := by
    dsimp only [clockedListTimePoly, polyEvalBound]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_ofNat, Polynomial.eval_one]
  rw [htime_eval]
  dsimp only [T] at hT_le hout_len
  linarith only [hsumFin, hSEx_sum, hk1_le, hout_len, hT_le]

/- Guard Phase 0 helpers for `boolGuard` mode -/

private noncomputable def parseX_eval (xs rest : List Bool)
    (r : Option Bool × Fin s.nσ) (S : ∀ k, List (cΓ s k))
    (hIO : S (kIO s) = BitstringEncoding.delimit xs ++ rest)
    (hXRev : S (kXRev s) = []) :
    EvalsToInTime (clockedTM s cT dT p .boolGuard).step
      ⟨some (lMain s cT dT p .parseX), (none, r), S⟩
      (some ⟨some (lMain s cT dT p .copyW), (none, r),
        Function.update (Function.update S (kIO s) rest) (kXRev s) xs.reverse⟩)
      (xs.length + 1) := by
  let tm := clockedTM s cT dT p .boolGuard
  have hgen : ∀ (xs' acc : List Bool) (S₀ : ∀ k, List (cΓ s k)),
      S₀ (kIO s) = BitstringEncoding.delimit xs' ++ rest →
      S₀ (kXRev s) = acc →
      EvalsToInTime tm.step
        ⟨some (lMain s cT dT p .parseX), (none, r), S₀⟩
        (some ⟨some (lMain s cT dT p .copyW), (none, r),
          Function.update (Function.update S₀ (kIO s) rest) (kXRev s) (xs'.reverse ++ acc)⟩)
        (xs'.length + 1) := by
    intro xs'
    induction xs' with
    | nil =>
      intro acc S₀ h0 h1
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .parseX), (none, r), S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, BitstringEncoding.delimit,
        List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
        show (some false == some true) = false from rfl, Bool.cond_false] at hst
      have hupd : Function.update (Function.update S₀ (kIO s) rest) (kXRev s) ([] ++ acc) =
          Function.update S₀ (kIO s) rest := by
        funext k'; by_cases hk : k' = kXRev s
        · subst hk; simp [h1]
        · simp [hk]
      change EvalsToInTime tm.step _ (some ⟨some (lMain s cT dT p .copyW), (none, r),
        Function.update (Function.update S₀ (kIO s) rest) (kXRev s) ([] ++ acc)⟩) 1
      rw [hupd]
      exact hst
    | cons b t ih =>
      intro acc S₀ h0 h1
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .parseX), (none, r), S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, BitstringEncoding.delimit,
        List.cons_append, List.head?_cons, List.tail_cons, Function.update_self,
        Function.update_idem, Option.getD_some, beq_self_eq_true, Bool.cond_true] at hst
      let S1 := Function.update (Function.update S₀ (kIO s) (BitstringEncoding.delimit t ++ rest))
        (kXRev s) (b :: acc)
      have hst' : EvalsToInTime tm.step ⟨some (lMain s cT dT p .parseX), (none, r), S₀⟩
          (some ⟨some (lMain s cT dT p .parseX), (none, r), S1⟩) 1 := by
        convert hst using 1
        congr 2
        funext k'; dsimp [S1]; by_cases hk : k' = kXRev s
        · subst hk; simp [h1]
        · simp [hk]
      have h2 := ih (b :: acc) S1 (by simp [S1]) (by simp [S1])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ hst' h2
      have hfin : Function.update (Function.update S1 (kIO s) rest) (kXRev s) (t.reverse ++ b :: acc) =
          Function.update (Function.update S₀ (kIO s) rest) (kXRev s) ((b :: t).reverse ++ acc) := by
        funext k'; by_cases hk1 : k' = kXRev s
        · subst hk1; simp [List.reverse_cons, List.append_assoc]
        · by_cases hk2 : k' = kIO s
          · subst hk2; simp [hk1]
          · simp [S1, hk1, hk2]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by simp)
  simpa using hgen xs [] S hIO hXRev

private noncomputable def copyW_eval (r : Option Bool × Fin s.nσ)
    (S : ∀ k, List (cΓ s k)) (ws : List Bool)
    (hIO : S (kIO s) = BitstringEncoding.bitEncode ws)
    (hWRev : S (kWRev s) = []) (hUW : S (kUW s) = []) :
    EvalsToInTime (clockedTM s cT dT p .boolGuard).step
      ⟨some (lMain s cT dT p .copyW), (none, r), S⟩
      (some ⟨some (lMain s cT dT p .countX), (none, r),
        Function.update (Function.update (Function.update S (kIO s) [])
          (kWRev s) (BitstringEncoding.bitEncode ws).reverse) (kUW s) (List.replicate ws.length ())⟩)
      (ws.length + 1) := by
  let tm := clockedTM s cT dT p .boolGuard
  have hgen : ∀ (ws' acc : List Bool) (u : ℕ) (S₀ : ∀ k, List (cΓ s k)),
      S₀ (kIO s) = BitstringEncoding.bitEncode ws' →
      S₀ (kWRev s) = acc →
      S₀ (kUW s) = List.replicate u () →
      EvalsToInTime tm.step
        ⟨some (lMain s cT dT p .copyW), (none, r), S₀⟩
        (some ⟨some (lMain s cT dT p .countX), (none, r),
          Function.update (Function.update (Function.update S₀ (kIO s) [])
            (kWRev s) ((BitstringEncoding.bitEncode ws').reverse ++ acc))
            (kUW s) (List.replicate (ws'.length + u) ())⟩)
        (ws'.length + 1) := by
    intro ws'
    induction ws' with
    | nil =>
      intro acc u S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .copyW), (none, r), S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0,
        show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl,
        List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at hst
      have hupd : Function.update (Function.update (Function.update S₀ (kIO s) [])
          (kWRev s) ([] ++ acc)) (kUW s) (List.replicate (0 + u) ()) = Function.update S₀ (kIO s) [] := by
        funext k'; by_cases hk1 : k' = kUW s
        · subst hk1; simp [h2]
        · by_cases hk2 : k' = kWRev s
          · subst hk2; simp [hk1, h1]
          · simp [hk1, hk2]
      change EvalsToInTime tm.step _ (some ⟨some (lMain s cT dT p .countX), (none, r),
        Function.update (Function.update (Function.update S₀ (kIO s) [])
          (kWRev s) ([] ++ acc)) (kUW s) (List.replicate (0 + u) ())⟩) 1
      rw [hupd]
      exact hst
    | cons b t ih =>
      intro acc u S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .copyW), (none, r), S₀⟩ _ rfl
      rw [bitEncode_cons_bool] at h0
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, List.head?_cons, Option.map_some,
        id_eq, Option.isSome_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Function.update_idem, Option.getD_some] at hst
      let S1 := Function.update (Function.update (Function.update S₀ (kIO s) (BitstringEncoding.bitEncode t))
        (kWRev s) (false :: b :: true :: acc)) (kUW s) (List.replicate (u + 1) ())
      have hst' : EvalsToInTime tm.step ⟨some (lMain s cT dT p .copyW), (none, r), S₀⟩
          (some ⟨some (lMain s cT dT p .copyW), (none, r), S1⟩) 1 := by
        convert hst using 1
        congr 2
        funext k'; dsimp [S1]; by_cases hk1 : k' = kUW s
        · subst hk1; simp [h2, List.replicate_succ]
        · by_cases hk2 : k' = kWRev s
          · subst hk2; simp [hk1, h1]
          · by_cases hk3 : k' = kIO s
            · subst hk3; simp [hk1, hk2]
            · simp [hk1, hk2, hk3]
      have hrec := ih (false :: b :: true :: acc) (u + 1) S1 (by simp [S1]) (by simp [S1]) (by simp [S1])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ hst' hrec
      have hfin : Function.update (Function.update (Function.update S1 (kIO s) [])
            (kWRev s) ((BitstringEncoding.bitEncode t).reverse ++ false :: b :: true :: acc))
            (kUW s) (List.replicate (t.length + (u + 1)) ()) =
          Function.update (Function.update (Function.update S₀ (kIO s) [])
            (kWRev s) ((BitstringEncoding.bitEncode (b :: t)).reverse ++ acc))
            (kUW s) (List.replicate ((b :: t).length + u) ()) := by
        funext k'; by_cases hk1 : k' = kUW s
        · subst hk1; simp [show t.length + (u + 1) = t.length + 1 + u by omega]
        · by_cases hk2 : k' = kWRev s
          · subst hk2; simp [hk1, bitEncode_cons_bool, List.reverse_cons, List.append_assoc]
          · by_cases hk3 : k' = kIO s
            · subst hk3; simp [hk1, hk2]
            · simp [S1, hk1, hk2, hk3]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by simp)
  simpa using hgen ws [] 0 S hIO hWRev hUW

private noncomputable def countX_eval (r : Option Bool × Fin s.nσ)
    (S : ∀ k, List (cΓ s k)) (xs : List Bool)
    (hXRev : S (kXRev s) = (BitstringEncoding.bitEncode xs).reverse)
    (hX : S (kX s) = []) (hUN : S (kUN s) = []) :
    EvalsToInTime (clockedTM s cT dT p .boolGuard).step
      ⟨some (lMain s cT dT p .countX), (none, r), S⟩
      (some ⟨some (lPolyG s cT dT p (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit)),
        (none, r),
        Function.update (Function.update (Function.update S (kXRev s) [])
          (kX s) (BitstringEncoding.bitEncode xs)) (kUN s) (List.replicate xs.length ())⟩)
      (xs.length + 1) := by
  let tm := clockedTM s cT dT p .boolGuard
  have hrev_append : ∀ (l₁ l₂ : List Bool),
      BitstringEncoding.bitEncode (l₁ ++ l₂) =
        BitstringEncoding.bitEncode l₁ ++ BitstringEncoding.bitEncode l₂ := by
    intro l₁ l₂; induction l₁ with
    | nil => rfl
    | cons b t ih => simp [bitEncode_cons_bool, ih]
  have hgen : ∀ (ys acc : List Bool) (u : ℕ) (S₀ : ∀ k, List (cΓ s k)),
      S₀ (kXRev s) = (BitstringEncoding.bitEncode ys).reverse →
      S₀ (kX s) = acc →
      S₀ (kUN s) = List.replicate u () →
      EvalsToInTime tm.step
        ⟨some (lMain s cT dT p .countX), (none, r), S₀⟩
        (some ⟨some (lPolyG s cT dT p (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit)),
          (none, r),
          Function.update (Function.update (Function.update S₀ (kXRev s) [])
            (kX s) (BitstringEncoding.bitEncode ys ++ acc))
            (kUN s) (List.replicate (ys.length + u) ())⟩)
        (ys.length + 1) := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil =>
      intro acc u S₀ h0 h1 h2
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .countX), (none, r), S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0,
        show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl,
        List.reverse_nil, List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil] at hst
      have hupd : Function.update (Function.update (Function.update S₀ (kXRev s) [])
          (kX s) ([] ++ acc)) (kUN s) (List.replicate (0 + u) ()) = Function.update S₀ (kXRev s) [] := by
        funext k'; by_cases hk1 : k' = kUN s
        · subst hk1; simp [h2]
        · by_cases hk2 : k' = kX s
          · subst hk2; simp [hk1, h1]
          · simp [hk1, hk2]
      change EvalsToInTime tm.step _ (some ⟨some (lPolyG s cT dT p (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, .termInit)),
        (none, r), Function.update (Function.update (Function.update S₀ (kXRev s) [])
          (kX s) ([] ++ acc)) (kUN s) (List.replicate (0 + u) ())⟩) 1
      rw [hupd]
      exact hst
    | append_singleton t b ih =>
      intro acc u S₀ h0 h1 h2
      have hrev : (BitstringEncoding.bitEncode (t ++ [b])).reverse =
          false :: b :: true :: (BitstringEncoding.bitEncode t).reverse := by
        rw [hrev_append, List.reverse_append]; rfl
      have hst := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .countX), (none, r), S₀⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, hrev, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Function.update_idem, Option.getD_some] at hst
      let S1 := Function.update (Function.update (Function.update S₀ (kXRev s) (BitstringEncoding.bitEncode t).reverse)
        (kX s) (true :: b :: false :: acc)) (kUN s) (List.replicate (u + 1) ())
      have hst' : EvalsToInTime tm.step ⟨some (lMain s cT dT p .countX), (none, r), S₀⟩
          (some ⟨some (lMain s cT dT p .countX), (none, r), S1⟩) 1 := by
        convert hst using 1
        congr 2
        funext k'; dsimp [S1]; by_cases hk1 : k' = kUN s
        · subst hk1; simp [h2, List.replicate_succ]
        · by_cases hk2 : k' = kX s
          · subst hk2; simp [hk1, h1]
          · by_cases hk3 : k' = kXRev s
            · subst hk3; simp [hk1, hk2]
            · simp [hk1, hk2, hk3]
      have hrec := ih (true :: b :: false :: acc) (u + 1) S1 (by simp [S1]) (by simp [S1]) (by simp [S1])
      have htr := EvalsToInTime.trans tm.step 1 _ _ _ _ hst' hrec
      have hfin : Function.update (Function.update (Function.update S1 (kXRev s) [])
            (kX s) (BitstringEncoding.bitEncode t ++ true :: b :: false :: acc))
            (kUN s) (List.replicate (t.length + (u + 1)) ()) =
          Function.update (Function.update (Function.update S₀ (kXRev s) [])
            (kX s) (BitstringEncoding.bitEncode (t ++ [b]) ++ acc))
            (kUN s) (List.replicate ((t ++ [b]).length + u) ()) := by
        funext k'; by_cases hk1 : k' = kUN s
        · subst hk1; simp [show t.length + (u + 1) = t.length + 1 + u by omega]
        · by_cases hk2 : k' = kX s
          · subst hk2; rw [hrev_append]
            simp [hk1, bitEncode_cons_bool, show BitstringEncoding.bitEncode ([] : List Bool) = [] from rfl,
              List.append_assoc]
          · by_cases hk3 : k' = kXRev s
            · subst hk3; simp [hk1, hk2]
            · simp [S1, hk1, hk2, hk3]
      rw [hfin] at htr
      exact evalsToInTime_mono htr (by simp)
  simpa using hgen xs [] 0 S hXRev hX hUN

private noncomputable def cmp_loop_eval
    (r : Option Bool × Fin s.nσ) (S : ∀ k, List (cΓ s k)) (a b : ℕ)
    (ha : S (kUW s) = List.replicate a ())
    (hb : S (kUAcc s) = List.replicate b ()) :
    if a ≤ b then
      EvalsToInTime (clockedTM s cT dT p .boolGuard).step
        ⟨some (lMain s cT dT p .cmp), (none, r), S⟩
        (some ⟨some (lMain s cT dT p .clearAcc0), (none, r),
          Function.update (Function.update S (kUW s) []) (kUAcc s) (List.replicate (b - a) ())⟩)
        (a + 1)
    else
      EvalsToInTime (clockedTM s cT dT p .boolGuard).step
        ⟨some (lMain s cT dT p .cmp), (none, r), S⟩
        (some ⟨some (lMain s cT dT p .failW), (none, r),
          Function.update (Function.update S (kUW s) (List.replicate (a - b - 1) ())) (kUAcc s) []⟩)
        (b + 1) := by
  let tm := clockedTM s cT dT p .boolGuard
  induction a generalizing b S with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .cmp), (none, r), S⟩ _ rfl
    simp only [tm, clockedTM, clockedProg, TM2.stepAux, ha, List.replicate_zero, List.head?_nil,
      Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil] at h1
    have hupd : Function.update (Function.update S (kUW s) []) (kUAcc s) (List.replicate b ()) =
        Function.update S (kUW s) [] := by
      funext k'; by_cases hk1 : k' = kUAcc s
      · subst hk1; simp [hb]
      · simp [hk1]
    rw [hupd]
    exact h1
  | succ a ih =>
    have hneUW : kUAcc s ≠ kUW s := fun h => by cases h
    cases b with
    | zero =>
      simp only [show ¬ a + 1 ≤ 0 by omega, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
      have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .cmp), (none, r), S⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, ha, hb, List.replicate_succ,
        List.replicate_zero, List.head?_cons, List.head?_nil, Option.map_some, Option.map_none,
        Option.isSome_some, Option.isSome_none, Bool.cond_true, Bool.cond_false,
        List.tail_cons, List.tail_nil, Function.update_of_ne hneUW] at h1
      exact h1
    | succ b =>
      have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .cmp), (none, r), S⟩ _ rfl
      simp only [tm, clockedTM, clockedProg, TM2.stepAux, ha, hb, List.replicate_succ,
        List.head?_cons, Option.map_some, Option.isSome_some, Bool.cond_true, List.tail_cons,
        Function.update_of_ne hneUW] at h1
      let S1 := Function.update (Function.update S (kUW s) (List.replicate a ()))
        (kUAcc s) (List.replicate b ())
      have hrec := ih S1 b (by simp [S1]) (by simp [S1])
      by_cases hab : a ≤ b
      · have hab' : a + 1 ≤ b + 1 := by omega
        simp only [hab, hab', ↓reduceIte] at hrec ⊢
        have htr := EvalsToInTime.trans tm.step 1 (a + 1) _ _ _ h1 hrec
        have hfin : Function.update (Function.update S1 (kUW s) []) (kUAcc s) (List.replicate (b - a) ()) =
            Function.update (Function.update S (kUW s) []) (kUAcc s) (List.replicate (b + 1 - (a + 1)) ()) := by
          funext k'; by_cases hk1 : k' = kUAcc s
          · subst hk1; simp
          · by_cases hk2 : k' = kUW s
            · subst hk2; simp [hk1]
            · simp [S1, hk1, hk2]
        rw [hfin] at htr
        exact evalsToInTime_mono htr (by omega)
      · have hab' : ¬ a + 1 ≤ b + 1 := by omega
        simp only [hab, hab', ↓reduceIte] at hrec ⊢
        have htr := EvalsToInTime.trans tm.step 1 (b + 1) _ _ _ h1 hrec
        have hfin : Function.update (Function.update S1 (kUW s) (List.replicate (a - b - 1) ())) (kUAcc s) [] =
            Function.update (Function.update S (kUW s) (List.replicate (a + 1 - (b + 1) - 1) ())) (kUAcc s) [] := by
          funext k'; by_cases hk1 : k' = kUAcc s
          · subst hk1; simp
          · by_cases hk2 : k' = kUW s
            · subst hk2; simp [hk1]
            · simp [S1, hk1, hk2]
        rw [hfin] at htr
        exact evalsToInTime_mono htr (by omega)

private noncomputable def failWRev_eval (S : ∀ k, List (cΓ s k))
    (hAll : ∀ k, k ≠ kWRev s → S k = []) :
    EvalsToInTime (clockedTM s cT dT p .boolGuard).step
      ⟨some (lMain s cT dT p .failWRev), initCS s, S⟩
      (some ⟨none, initCS s, Function.update (fun k => ([] : List (cΓ s k))) (kIO s) [false]⟩)
      ((S (kWRev s)).length + 1) := by
  let tm := clockedTM s cT dT p .boolGuard
  generalize hL : S (kWRev s) = L
  induction L generalizing S with
  | nil =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .failWRev), initCS s, S⟩ _ rfl
    simp only [tm, clockedTM, clockedProg, TM2.stepAux, hL, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil,
      Function.update_of_ne ((fun h => by cases h) : kIO s ≠ kWRev s)] at h1
    have hfin : Function.update (Function.update S (kWRev s) []) (kIO s) (false :: S (kIO s)) =
        Function.update (fun k => ([] : List (cΓ s k))) (kIO s) [false] := by
      funext k'; by_cases hk : k' = kIO s
      · subst hk; simp [hAll (kIO s) (fun h => by cases h)]
      · by_cases hk2 : k' = kWRev s
        · subst hk2; simp [hk]
        · simp [hk, hk2, hAll k' hk2]
    rw [hfin] at h1
    exact h1
  | cons b t ih =>
    have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .failWRev), initCS s, S⟩ _ rfl
    simp only [tm, clockedTM, clockedProg, TM2.stepAux, hL, List.head?_cons,
      Option.isSome_some, Bool.cond_true, List.tail_cons] at h1
    let S1 := Function.update S (kWRev s) t
    have h2 := ih S1 (fun k hk => by simp [S1, hk, hAll k hk]) (by simp [S1])
    have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
    exact evalsToInTime_mono htr (by simp)

private noncomputable def clockedGuardTimePoly (s : SpecCode) (cT dT : ℕ) (p : Polynomial ℕ) :
    Polynomial ℕ :=
  let pc := pClock cT dT
  let polyG : Polynomial ℕ :=
    Polynomial.C (p.natDegree + 1) *
      (Polynomial.C (p.natDegree + 1) * (p.comp (Polynomial.X + 1) * (3 * Polynomial.X + 4) + 3) + 3)
  let polyC : Polynomial ℕ :=
    Polynomial.C (pc.natDegree + 1) *
      (Polynomial.C (pc.natDegree + 1) * (pc.comp (Polynomial.X + 1) * (3 * Polynomial.X + 4) + 3) + 3)
  40 + Polynomial.C s.nK + 20 * Polynomial.X + 2 * polyG + 4 * polyC

private lemma isPolyTime_evalSpecBoolGuard (s : SpecCode) (cT dT : ℕ) (p : Polynomial ℕ) :
    IsPolyTime (fun q : List Bool × List Bool =>
      decide (q.2.length ≤ p.eval q.1.length) && evalSpecBool s cT dT q) := by
  let tm := clockedTM s cT dT p .boolGuard
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := clockedGuardTimePoly s cT dT p
    outputsFun := fun q => Classical.choice ?_ }⟩
  rcases q with ⟨x, w⟩
  have hmap_refl : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := List.map_id
  have hbool_enc : ∀ b : Bool, BitstringEncoding.instBool.encode b = [b] := fun _ => rfl
  simp only [TM2OutputsInTime, hmap_refl, hbool_enc, Option.map_some]
  let bits := BitstringEncoding.bitEncode (x, w)
  let inLen := bits.length
  let T := cT * (inLen + 1) ^ dT
  let r0 : Option Bool × Fin s.nσ := (none, ⟨0, Nat.succ_pos _⟩)
  have hinLen : inLen = 2 * (3 * x.length) + 1 + 3 * w.length := by
    change (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode w).length = _
    rw [List.length_append, BitstringEncoding.length_delimit,
      bitEncode_listBool_length, bitEncode_listBool_length]
  have hx_le : 3 * x.length ≤ inLen := by omega
  have hw_le : 3 * w.length ≤ inLen := by omega
  have hSinit : initList tm bits =
      ⟨some (lMain s cT dT p .parseX), initCS s,
        Function.update (fun k => ([] : List (cΓ s k))) (kIO s)
          (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode w)⟩ := by
    dsimp only [initList, tm, clockedTM]
    congr 1; funext k; by_cases hk : k = kIO s
    · subst hk; rfl
    · simp [hk]
  have hShalt : ∀ b : Bool, haltList tm [b] =
      ⟨none, initCS s, Function.update (fun k => ([] : List (cΓ s k))) (kIO s) [b]⟩ := by
    intro b; dsimp only [haltList, tm, clockedTM]
    congr 1; funext k; by_cases hk : k = kIO s
    · subst hk; rfl
    · simp [hk]
  have htime_eval : (clockedGuardTimePoly s cT dT p).eval inLen =
      40 + s.nK + 20 * inLen + 2 * polyEvalBound p inLen + 4 * polyEvalBound (pClock cT dT) inLen := by
    dsimp only [clockedGuardTimePoly, polyEvalBound]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_ofNat, Polynomial.eval_one]
  change Nonempty (EvalsToInTime tm.step (initList tm bits)
    (some (haltList tm [decide (w.length ≤ p.eval x.length) && evalSpecBool s cT dT (x, w)]))
    ((clockedGuardTimePoly s cT dT p).eval inLen))
  rw [hSinit]
  let S0 : ∀ k, List (cΓ s k) := Function.update (fun k => ([] : List (cΓ s k))) (kIO s)
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode w)
  have hpX := parseX_eval s cT dT p (BitstringEncoding.bitEncode x) (BitstringEncoding.bitEncode w)
    r0 S0 (by simp [S0]) (by simp [S0])
  let S1 := Function.update (Function.update S0 (kIO s) (BitstringEncoding.bitEncode w))
    (kXRev s) (BitstringEncoding.bitEncode x).reverse
  have hcpW := copyW_eval s cT dT p r0 S1 w (by simp [S1]) (by simp [S1, S0]) (by simp [S1, S0])
  let S2 := Function.update (Function.update (Function.update S1 (kIO s) [])
    (kWRev s) (BitstringEncoding.bitEncode w).reverse) (kUW s) (List.replicate w.length ())
  have hcntX := countX_eval s cT dT p r0 S2 x (by simp [S2, S1]) (by simp [S2, S1, S0]) (by simp [S2, S1, S0])
  let S3 := Function.update (Function.update (Function.update S2 (kXRev s) [])
    (kX s) (BitstringEncoding.bitEncode x)) (kUN s) (List.replicate x.length ())
  have hpolyG := polyEval_eval s cT dT p .boolGuard p (DGuard p) rfl
    (lPolyG s cT dT p) (lMain s cT dT p .cmp) (fun _ => rfl) r0 S3 x.length
    (by simp [S3]) (by simp [S3, S2, S1, S0]) (by simp [S3, S2, S1, S0])
    (by simp [S3, S2, S1, S0]) (by simp [S3, S2, S1, S0])
  let S4 := Function.update S3 (kUAcc s) (List.replicate (p.eval x.length) ())
  have hcmp := cmp_loop_eval s cT dT p r0 S4 w.length (p.eval x.length)
    (by simp [S4, S3, S2]) (by simp [S4])
  have hpre := EvalsToInTime.trans tm.step _ _ _ _ _
    (EvalsToInTime.trans tm.step _ _ _ _ _
      (EvalsToInTime.trans tm.step _ _ _ _ _ hpX hcpW) hcntX) hpolyG
  have hpG_le : polyEvalBound p x.length ≤ polyEvalBound p inLen := by
    dsimp [polyEvalBound]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul (poly_eval_mono p (by omega)) (by omega)) _)) _)
  have hpeG_le : p.eval x.length ≤ polyEvalBound p inLen :=
    (poly_eval_mono p (by omega)).trans (poly_eval_succ_le_bound p inLen)
  by_cases hle : w.length ≤ p.eval x.length
  · simp only [hle, decide_true, Bool.true_and, ↓reduceIte] at hcmp ⊢
    rw [hShalt (evalSpecBool s cT dT (x, w))]
    let S5 := Function.update (Function.update S4 (kUW s) [])
      (kUAcc s) (List.replicate (p.eval x.length - w.length) ())
    have hclAcc := clear_loop_eval s cT dT p .boolGuard (kUAcc s)
      (lMain s cT dT p .clearAcc0) (lMain s cT dT p .clearN0) rfl r0 S5
    let S6 := Function.update S5 (kUAcc s) []
    have hclN := clear_loop_eval s cT dT p .boolGuard (kUN s)
      (lMain s cT dT p .clearN0) (lMain s cT dT p .revX) rfl r0 S6
    let S7 := Function.update S6 (kUN s) []
    have hrevX := moveBool_loop_eval s cT dT p .boolGuard (kX s) (kXRev s)
      (fun h => by cases h) rfl id (lMain s cT dT p .revX) (lMain s cT dT p .reloadW) rfl r0 S7
      (BitstringEncoding.bitEncode x) (by simp [S7, S6, S5, S4, S3, list_map_cast_rfl])
    simp only [List.map_id] at hrevX
    let S8 := Function.update (Function.update S7 (kX s) []) (kXRev s)
      ((BitstringEncoding.bitEncode x).reverse ++ S7 (kXRev s))
    have hreloadW : ∀ (ws : List Bool) (S₀ : ∀ k, List (cΓ s k)),
        S₀ (kWRev s) = ws →
        EvalsToInTime tm.step ⟨some (lMain s cT dT p .reloadW), (none, r0), S₀⟩
          (some ⟨some (lMain s cT dT p .reloadX), (none, r0),
            Function.update (Function.update S₀ (kWRev s) []) (kIO s)
              (false :: (ws.reverse ++ S₀ (kIO s)))⟩) (ws.length + 1) := by
      intro ws; induction ws with
      | nil =>
        intro S₀ h0
        have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .reloadW), (none, r0), S₀⟩ _ rfl
        simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil,
          Function.update_of_ne ((fun h => by cases h) : kIO s ≠ kWRev s)] at h1
        simpa using h1
      | cons c t ih =>
        intro S₀ h0
        have h1 := evalsToInTime_step (tm := tm) ⟨some (lMain s cT dT p .reloadW), (none, r0), S₀⟩ _ rfl
        simp only [tm, clockedTM, clockedProg, TM2.stepAux, h0, List.head?_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
          Function.update_of_ne ((fun h => by cases h) : kIO s ≠ kWRev s)] at h1
        let Sa := Function.update (Function.update S₀ (kWRev s) t) (kIO s) (c :: S₀ (kIO s))
        have h2 := ih Sa (by simp [Sa])
        have htr := EvalsToInTime.trans tm.step 1 (t.length + 1) _ _ _ h1 h2
        have hfin : Function.update (Function.update Sa (kWRev s) []) (kIO s)
              (false :: (t.reverse ++ Sa (kIO s))) =
            Function.update (Function.update S₀ (kWRev s) []) (kIO s)
              (false :: ((c :: t).reverse ++ S₀ (kIO s))) := by
          funext k'; by_cases hk1 : k' = kIO s
          · subst hk1; simp [Sa, List.reverse_cons, List.append_assoc]
          · by_cases hk2 : k' = kWRev s
            · subst hk2; simp [hk1]
            · simp [Sa, hk1, hk2]
        rw [hfin] at htr
        exact evalsToInTime_mono htr (by simp)
    have hrW := hreloadW (BitstringEncoding.bitEncode w).reverse S8 (by simp [S8, S7, S6, S5, S4, S3, S2])
    let S9 := Function.update (Function.update S8 (kWRev s) []) (kIO s)
      (false :: ((BitstringEncoding.bitEncode w).reverse.reverse ++ S8 (kIO s)))
    have hS9_io : S9 (kIO s) = false :: BitstringEncoding.bitEncode w := by
      simp [S9, S8, S7, S6, S5, S4, S3, S2]
    have hrX := delimitBool_loop_eval s cT dT p .boolGuard (kXRev s) (kIO s)
      (fun h => by cases h) rfl id (lMain s cT dT p .reloadX) (lMain s cT dT p .readIn) rfl r0 S9
      (BitstringEncoding.bitEncode x).reverse (by simp [S9, S8, S7, S6, S5, S4, S3, list_map_cast_rfl])
    let S10 := Function.update (Function.update S9 (kXRev s) []) (kIO s)
      ((BitstringEncoding.bitEncode x).reverse.foldl (fun a c => true :: c :: a) (S9 (kIO s)))
    have hS10_eq : S10 = Function.update (fun k => ([] : List (cΓ s k))) (kIO s) bits := by
      funext k
      by_cases hk : k = kIO s
      · subst hk
        simp only [S10, Function.update_self, hS9_io]
        have hdel := delimit_rev_step id (BitstringEncoding.bitEncode x).reverse (BitstringEncoding.bitEncode w)
        change _ = BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode w
        simpa [List.reverse_reverse, List.map_id] using hdel
      · cases k with
        | inl ka =>
          cases ka <;> try exact (hk rfl).elim
          all_goals simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0]
        | inr kf => simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0]
    dsimp only [id_eq] at hrX
    change EvalsToInTime tm.step _ (some ⟨some (lMain s cT dT p .readIn), (none, r0), S10⟩) _ at hrX
    rw [hS10_eq] at hrX
    obtain ⟨vFin, SFin, hmFin, hAuxFin, hsumFin, ⟨hcore⟩⟩ :=
      runClockedCore_eval s cT dT p .boolGuard bits
    have hex := evalsToInTime_step (tm := tm)
      ⟨some (lMain s cT dT p .extract), (none, none, vFin), SFin⟩ _ rfl
    simp only [tm, clockedTM, clockedProg, TM2.stepAux] at hex
    let k1 : Fin s.nK := ⟨s.k₁, Nat.mod_lt _ (Nat.succ_pos _)⟩
    let resBool : Bool := Option.casesOn (motive := fun _ => Bool) (SFin (kSub s k1)).head? false
      (fun sym => specOutBit s sym.val)
    have hres_eq : resBool = evalSpecBool s cT dT (x, w) := by
      dsimp only [resBool, evalSpecBool, runSpecBits]
      have hhd := hmFin.2 k1
      cases hSk : SFin (kSub s k1) with
      | nil =>
        have hget : ((rawStep s)^[T] (rawInitCfg s bits)).2.2.getD s.k₁ [] = [] := by
          simpa [k1, hSk] using hhd
        dsimp only [T, inLen, bits] at hget
        rw [hget]; rfl
      | cons a rest =>
        have hget : ((rawStep s)^[T] (rawInitCfg s bits)).2.2.getD s.k₁ [] = a.val :: rest.map Fin.val := by
          simpa [k1, hSk] using hhd
        dsimp only [T, inLen, bits] at hget
        rw [hget]; rfl
    let SEx := Function.update SFin (kSub s k1) (SFin (kSub s k1)).tail
    obtain ⟨hclr⟩ := clearSub_eval s cT dT p .boolGuard (some resBool, ⟨0, Nat.succ_pos _⟩) SEx
    let SClr : ∀ k, List (cΓ s k) := clearSubStks s SEx
    have hwr := evalsToInTime_step (tm := tm)
      ⟨some (lMain s cT dT p .writeOut), (none, some resBool, ⟨0, Nat.succ_pos _⟩), SClr⟩ _ rfl
    simp only [tm, clockedTM, clockedProg, TM2.stepAux, Option.getD_some] at hwr
    have hwr_eq : Function.update SClr (kIO s) (resBool :: SClr (kIO s)) =
        Function.update (fun k => ([] : List (cΓ s k))) (kIO s) [evalSpecBool s cT dT (x, w)] := by
      funext k'; by_cases hk : k' = kIO s
      · subst hk; simp [SClr, SEx, hAuxFin .io, hres_eq]
      · cases k' with
        | inl ka => simp [SClr, SEx, hk, hAuxFin ka]
        | inr _ => simp [SClr, hk]
    rw [hwr_eq] at hwr
    have htot := EvalsToInTime.trans tm.step _ _ _ _ _
      (EvalsToInTime.trans tm.step _ _ _ _ _
        (EvalsToInTime.trans tm.step _ _ _ _ _
          (EvalsToInTime.trans tm.step _ _ _ _ _
            (EvalsToInTime.trans tm.step _ _ _ _ _
              (EvalsToInTime.trans tm.step _ _ _ _ _
                (EvalsToInTime.trans tm.step _ _ _ _ _
                  (EvalsToInTime.trans tm.step _ _ _ _ _
                    (EvalsToInTime.trans tm.step _ _ _ _ _ hpre hcmp)
                    hclAcc) hclN) hrevX) hrW) hrX) hcore) hex) hclr
    have htot' := EvalsToInTime.trans tm.step _ _ _ _ _ htot hwr
    have hS5len : (S5 (kUAcc s)).length = p.eval x.length - w.length := by simp [S5]
    have hS6len : (S6 (kUN s)).length = x.length := by simp [S6, S5, S4, S3]
    have hEx_sum : subLenSum s SEx ≤ subLenSum s SFin := by
      have := subLenSum_update_sub s SFin k1 (SFin (kSub s k1)).tail
      have htl : (SFin (kSub s k1)).tail.length ≤ (SFin (kSub s k1)).length := by
        cases SFin (kSub s k1) <;> simp
      dsimp only [SEx]
      omega
    have hT_le : T ≤ polyEvalBound (pClock cT dT) inLen := by
      have h1 : T = (pClock cT dT).eval inLen := (eval_pClock cT dT inLen).symm
      rw [h1]
      exact (poly_eval_mono (pClock cT dT) (Nat.le_succ _)).trans (poly_eval_succ_le_bound _ _)
    have hsub : p.eval x.length - w.length ≤ p.eval x.length := Nat.sub_le _ _
    refine ⟨evalsToInTime_mono htot' ?_⟩
    rw [hS5len, hS6len, htime_eval]
    simp only [List.length_reverse, bitEncode_listBool_length]
    dsimp only [T, inLen] at hx_le hw_le hpG_le hpeG_le hT_le ⊢
    linarith only [hx_le, hw_le, hpG_le, hpeG_le, hsub, hsumFin, hEx_sum, hT_le]
  · simp only [hle, decide_false, Bool.false_and, ↓reduceIte] at hcmp ⊢
    rw [hShalt false]
    let S5 := Function.update (Function.update S4 (kUW s) (List.replicate (w.length - p.eval x.length - 1) ()))
      (kUAcc s) []
    have hclW := clear_loop_eval s cT dT p .boolGuard (kUW s) (lMain s cT dT p .failW) (lMain s cT dT p .failN) rfl r0 S5
    let S6 := Function.update S5 (kUW s) []
    have hclN := clear_loop_eval s cT dT p .boolGuard (kUN s) (lMain s cT dT p .failN) (lMain s cT dT p .failX) rfl r0 S6
    let S7 := Function.update S6 (kUN s) []
    have hclX := clear_loop_eval s cT dT p .boolGuard (kX s) (lMain s cT dT p .failX) (lMain s cT dT p .failWRev) rfl r0 S7
    let S8 := Function.update S7 (kX s) []
    have hfail := failWRev_eval s cT dT p S8 (fun k hk => by
      cases k with
      | inl ka =>
        cases ka <;> try exact (hk rfl).elim
        all_goals simp [S8, S7, S6, S5, S4, S3, S2, S1, S0]
      | inr _ => simp [S8, S7, S6, S5, S4, S3, S2, S1, S0])
    have htot := EvalsToInTime.trans tm.step _ _ _ _ _
      (EvalsToInTime.trans tm.step _ _ _ _ _
        (EvalsToInTime.trans tm.step _ _ _ _ _
          (EvalsToInTime.trans tm.step _ _ _ _ _
            (EvalsToInTime.trans tm.step _ _ _ _ _ hpre hcmp)
            hclW) hclN) hclX) hfail
    have hS5w : (S5 (kUW s)).length = w.length - p.eval x.length - 1 := by simp [S5]
    have hS6n : (S6 (kUN s)).length = x.length := by simp [S6, S5, S4, S3]
    have hS7x : (S7 (kX s)).length = 3 * x.length := by simp [S7, S6, S5, S4, S3, bitEncode_listBool_length]
    have hS8w : (S8 (kWRev s)).length = 3 * w.length := by simp [S8, S7, S6, S5, S4, S3, S2, bitEncode_listBool_length]
    have hsub : w.length - p.eval x.length - 1 ≤ w.length := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    refine ⟨evalsToInTime_mono htot ?_⟩
    rw [hS5w, hS6n, hS7x, hS8w, htime_eval]
    simp only [bitEncode_listBool_length]
    linarith only [hx_le, hw_le, hpG_le, hpeG_le, hsub]

end ClockedMachine


/- ### Section 4: Completeness compiler from arbitrary `FinTM2` to `SpecCode` -/

private abbrev RawInstr := ℕ × ℕ × ℕ × List ℕ

private def stmtSize {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtSize q
  | .peek _ _ q => 1 + stmtSize q
  | .pop _ _ q => 1 + stmtSize q
  | .load _ q => 1 + stmtSize q
  | .branch _ q₁ q₂ => 1 + stmtSize q₁ + stmtSize q₂
  | .goto _ => 1
  | .halt => 1

private lemma stmtSize_pos {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ stmtSize q := by
  cases q <;> (simp only [stmtSize]; omega)

private noncomputable def stmtSyms {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} [Fintype σ] : TM2.Stmt Γ Λ σ → ∀ k, Finset (Γ k)
  | .push k' f q, k => by
      classical
      exact if h : k' = k then (h ▸ Finset.univ.image f) ∪ stmtSyms q k else stmtSyms q k
  | .peek _ _ q, k => stmtSyms q k
  | .pop _ _ q, k => stmtSyms q k
  | .load _ q, k => stmtSyms q k
  | .branch _ q₁ q₂, k => by
      classical
      exact stmtSyms q₁ k ∪ stmtSyms q₂ k
  | .goto _, _ => ∅
  | .halt, _ => ∅

private noncomputable def peekPopTbl {K : Type} {Γ : K → Type} {σ : Type}
    {nσ : ℕ} (nΓ : ℕ) (eσ : σ ≃ Fin nσ)
    (decSym : ∀ k : K, ℕ → Option (Γ k)) (k : K) (f : σ → Option (Γ k) → σ) : List ℕ :=
  List.ofFn fun idx : Fin (nσ * (nΓ + 1)) =>
    let vi := idx.val / (nΓ + 1)
    let rc := idx.val % (nΓ + 1)
    let o : Option (Γ k) := if rc = 0 then none else decSym k (rc - 1)
    if hv : vi < nσ then (eσ (f (eσ.symm ⟨vi, hv⟩) o)).val else 0

private lemma getD_peekPopTbl {K : Type} {Γ : K → Type} {σ : Type}
    {nσ : ℕ} (nΓ : ℕ) (eσ : σ ≃ Fin nσ)
    (decSym : ∀ k : K, ℕ → Option (Γ k)) (k : K) (f : σ → Option (Γ k) → σ)
    (v : σ) {rc : ℕ} (hrc : rc < nΓ + 1) :
    (peekPopTbl nΓ eσ decSym k f).getD ((eσ v).val * (nΓ + 1) + rc) 0 =
      (eσ (f v (if rc = 0 then none else decSym k (rc - 1)))).val := by
  have hvlt : (eσ v).val < nσ := (eσ v).isLt
  have hlt : (eσ v).val * (nΓ + 1) + rc < nσ * (nΓ + 1) := by
    have h1 : ((eσ v).val + 1) * (nΓ + 1) ≤ nσ * (nΓ + 1) := Nat.mul_le_mul_right _ hvlt
    have h2 : ((eσ v).val + 1) * (nΓ + 1) = (eσ v).val * (nΓ + 1) + (nΓ + 1) := by ring
    omega
  rw [List.getD_eq_getElem?_getD]
  dsimp only [peekPopTbl]
  rw [List.getElem?_ofFn, dif_pos hlt]
  simp only [Option.getD_some]
  have hdiv : ((eσ v).val * (nΓ + 1) + rc) / (nΓ + 1) = (eσ v).val := by
    rw [mul_comm (eσ v).val, Nat.mul_add_div (Nat.succ_pos nΓ), Nat.div_eq_of_lt hrc, add_zero]
  have hmod : ((eσ v).val * (nΓ + 1) + rc) % (nΓ + 1) = rc := by
    rw [mul_comm (eσ v).val, Nat.mul_add_mod, Nat.mod_eq_of_lt hrc]
  simp only [hdiv, hmod, hvlt, ↓reduceDIte]
  have hsym : eσ.symm ⟨(eσ v).val, hvlt⟩ = v := by
    have : (⟨(eσ v).val, hvlt⟩ : Fin nσ) = eσ v := rfl
    rw [this, Equiv.symm_apply_apply]
  rw [hsym]

private noncomputable def compileStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ : ℕ} (nΓ : ℕ) (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (encSym : ∀ k : K, Γ k → ℕ) (decSym : ∀ k : K, ℕ → Option (Γ k)) :
    ℕ → TM2.Stmt Γ Λ σ → List RawInstr
  | base, .push k f q =>
    (0, (eK k).val, base + 1, List.ofFn fun i : Fin nσ => encSym k (f (eσ.symm i))) ::
      compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q
  | base, .peek k f q =>
    (1, (eK k).val, base + 1, peekPopTbl nΓ eσ decSym k f) ::
      compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q
  | base, .pop k f q =>
    (2, (eK k).val, base + 1, peekPopTbl nΓ eσ decSym k f) ::
      compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q
  | base, .load a q =>
    (3, 0, base + 1, List.ofFn fun i : Fin nσ => (eσ (a (eσ.symm i))).val) ::
      compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q
  | base, .branch f q₁ q₂ =>
    let base₁ := base + 1
    let base₂ := base + 1 + stmtSize q₁
    (4, base₁, base₂, List.ofFn fun i : Fin nσ => if f (eσ.symm i) then 1 else 0) ::
      (compileStmt nΓ eK eΛ eσ encSym decSym base₁ q₁ ++
        compileStmt nΓ eK eΛ eσ encSym decSym base₂ q₂)
  | _, .goto f =>
    [(5, 0, 0, List.ofFn fun i : Fin nσ => (eΛ (f (eσ.symm i))).val)]
  | _, .halt =>
    [(6, 0, 0, [])]

private lemma length_compileStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ : ℕ} (nΓ : ℕ) (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (encSym : ∀ k : K, Γ k → ℕ) (decSym : ∀ k : K, ℕ → Option (Γ k))
    (base : ℕ) (q : TM2.Stmt Γ Λ σ) :
    (compileStmt nΓ eK eΛ eσ encSym decSym base q).length = stmtSize q := by
  induction q generalizing base with
  | push k f q ih => simp [compileStmt, stmtSize, ih]; omega
  | peek k f q ih => simp [compileStmt, stmtSize, ih]; omega
  | pop k f q ih => simp [compileStmt, stmtSize, ih]; omega
  | load a q ih => simp [compileStmt, stmtSize, ih]; omega
  | branch f q₁ q₂ ih₁ ih₂ => simp [compileStmt, stmtSize, ih₁, ih₂]; omega
  | goto f => rfl
  | halt => rfl

private noncomputable def compileList {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ : ℕ} (nΓ : ℕ) (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (encSym : ∀ k : K, Γ k → ℕ) (decSym : ∀ k : K, ℕ → Option (Γ k)) :
    ℕ → List (TM2.Stmt Γ Λ σ) → List RawInstr
  | _, [] => []
  | base, q :: qs =>
    compileStmt nΓ eK eΛ eσ encSym decSym base q ++
      compileList nΓ eK eΛ eσ encSym decSym (base + stmtSize q) qs

private def prefixSize {K : Type} {Γ : K → Type} {Λ σ : Type}
    (qs : List (TM2.Stmt Γ Λ σ)) (i : ℕ) : ℕ :=
  ((qs.take i).map stmtSize).sum

private lemma length_compileList {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ : ℕ} (nΓ : ℕ) (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (encSym : ∀ k : K, Γ k → ℕ) (decSym : ∀ k : K, ℕ → Option (Γ k))
    (base : ℕ) (qs : List (TM2.Stmt Γ Λ σ)) :
    (compileList nΓ eK eΛ eσ encSym decSym base qs).length = (qs.map stmtSize).sum := by
  induction qs generalizing base with
  | nil => rfl
  | cons q qs ih =>
    simp [compileList, length_compileStmt, ih]

private lemma prefixSize_add_le {K : Type} {Γ : K → Type} {Λ σ : Type}
    (qs : List (TM2.Stmt Γ Λ σ)) {i : ℕ} (hi : i < qs.length) :
    prefixSize qs i + stmtSize qs[i] ≤ (qs.map stmtSize).sum := by
  induction qs generalizing i with
  | nil => simp at hi
  | cons q qs ih =>
    cases i with
    | zero =>
      simp [prefixSize]
    | succ i' =>
      have h1 := ih (i := i') (by simp at hi; omega)
      simp only [prefixSize, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      simp only [prefixSize] at h1
      omega

private lemma getElem?_compileList {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ : ℕ} (nΓ : ℕ) (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (encSym : ∀ k : K, Γ k → ℕ) (decSym : ∀ k : K, ℕ → Option (Γ k))
    (base : ℕ) (qs : List (TM2.Stmt Γ Λ σ)) {i j : ℕ} (hi : i < qs.length)
    (hj : j < stmtSize qs[i]) :
    (compileList nΓ eK eΛ eσ encSym decSym base qs)[prefixSize qs i + j]? =
      (compileStmt nΓ eK eΛ eσ encSym decSym (base + prefixSize qs i) qs[i])[j]? := by
  induction qs generalizing base i with
  | nil => simp at hi
  | cons q qs ih =>
    cases i with
    | zero =>
      simp only [prefixSize, List.take_zero, List.map_nil, List.sum_nil, zero_add, add_zero,
        List.getElem_cons_zero, compileList]
      rw [List.getElem?_append_left (by rw [length_compileStmt]; exact hj)]
    | succ i' =>
      simp only [prefixSize, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ, compileList]
      have hlen : (compileStmt nΓ eK eΛ eσ encSym decSym base q).length = stmtSize q :=
        length_compileStmt nΓ eK eΛ eσ encSym decSym base q
      rw [List.getElem?_append_right (by rw [hlen]; omega)]
      have hsub : stmtSize q + ((qs.take i').map stmtSize).sum + j -
          (compileStmt nΓ eK eΛ eσ encSym decSym base q).length =
          prefixSize qs i' + j := by
        rw [hlen]; dsimp [prefixSize]; omega
      rw [hsub]
      have hrec := ih (base + stmtSize q) (i := i') (by simp at hi; omega) hj
      rw [hrec]
      congr 2
      dsimp [prefixSize]
      omega

private lemma compileFinTM2 {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (hf : IsPolyTime f) :
    ∃ (s : SpecCode) (cT dT : ℕ), ∀ a : α,
      runSpecBits s (cT * ((BitstringEncoding.bitEncode a).length + 1) ^ dT)
        (BitstringEncoding.bitEncode a) = BitstringEncoding.bitEncode (f a) := by
  classical
  obtain ⟨M⟩ := hf
  let tm := M.tm
  let : DecidableEq tm.K := tm.kDecidableEq
  let : Fintype tm.K := tm.kFin
  let : Fintype tm.Λ := tm.ΛFin
  let : Fintype tm.σ := tm.σFin
  let : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin
  let reachSyms : ∀ k : tm.K, Finset (tm.Γ k) := fun k =>
    (Finset.univ.biUnion fun l => stmtSyms (tm.m l) k) ∪
    (if h : k = tm.k₀ then h ▸ (Finset.univ : Finset (tm.Γ tm.k₀)) else ∅) ∪
    (if h : k = tm.k₁ then h ▸ ((Finset.univ : Finset Bool).image M.outputAlphabet.symm) else ∅)
  let InReach (S : ∀ k : tm.K, List (tm.Γ k)) : Prop :=
    ∀ k x, x ∈ S k → x ∈ reachSyms k
  have hstmt_sub : ∀ l k, stmtSyms (tm.m l) k ⊆ reachSyms k := by
    intro l k x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩))
  have hKpos : 0 < Fintype.card tm.K := Fintype.card_pos_iff.mpr ⟨tm.k₀⟩
  have hΛpos : 0 < Fintype.card tm.Λ := Fintype.card_pos_iff.mpr ⟨tm.main⟩
  have hσpos : 0 < Fintype.card tm.σ := Fintype.card_pos_iff.mpr ⟨tm.initialState⟩
  let nK0 := Fintype.card tm.K - 1
  let nK := nK0 + 1
  have hnK_eq : Fintype.card tm.K = nK := by omega
  let nΛOrig := Fintype.card tm.Λ
  let nσ0 := Fintype.card tm.σ - 1
  let nσ := nσ0 + 1
  have hnσ_eq : Fintype.card tm.σ = nσ := by omega
  let eK_raw : tm.K ≃ Fin nK := (Fintype.equivFin tm.K).trans (finCongr hnK_eq)
  let eK : tm.K ≃ Fin nK := eK_raw.trans (Equiv.swap (eK_raw tm.k₀) ⟨0, Nat.succ_pos _⟩)
  have heK0 : eK tm.k₀ = ⟨0, Nat.succ_pos _⟩ := Equiv.swap_apply_left _ _
  let eΛ_raw : tm.Λ ≃ Fin nΛOrig := Fintype.equivFin tm.Λ
  let eΛ : tm.Λ ≃ Fin nΛOrig := eΛ_raw.trans (Equiv.swap (eΛ_raw tm.main) ⟨0, hΛpos⟩)
  have heΛ0 : eΛ tm.main = ⟨0, hΛpos⟩ := Equiv.swap_apply_left _ _
  let eσ_raw : tm.σ ≃ Fin nσ := (Fintype.equivFin tm.σ).trans (finCongr hnσ_eq)
  let eσ : tm.σ ≃ Fin nσ := eσ_raw.trans (Equiv.swap (eσ_raw tm.initialState) ⟨0, Nat.succ_pos _⟩)
  have heσ0 : eσ tm.initialState = ⟨0, Nat.succ_pos _⟩ := Equiv.swap_apply_left _ _
  let nΓ0 : ℕ := Finset.univ.sup fun k : tm.K => (reachSyms k).card
  let nΓ : ℕ := nΓ0 + 2
  let nG : tm.K → ℕ := fun k => (reachSyms k).card
  let eΓ : ∀ k : tm.K, ↥(reachSyms k) ≃ Fin (nG k) := fun k =>
    (Fintype.equivFin ↥(reachSyms k)).trans (finCongr (Fintype.card_coe (reachSyms k)))
  let encSym : ∀ k : tm.K, tm.Γ k → ℕ := fun k x =>
    if h0 : k = tm.k₀ then
      if M.inputAlphabet (h0 ▸ x) then 1 else 0
    else if h1 : k = tm.k₁ then
      if M.outputAlphabet (h1 ▸ x) then 1 else 0
    else
      if h : x ∈ reachSyms k then (eΓ k ⟨x, h⟩).val else 0
  let decSym : ∀ k : tm.K, ℕ → Option (tm.Γ k) := fun k i =>
    if h0 : k = tm.k₀ then
      if i = 0 then some (h0.symm ▸ M.inputAlphabet.symm false)
      else if i = 1 then some (h0.symm ▸ M.inputAlphabet.symm true)
      else none
    else if h1 : k = tm.k₁ then
      if i = 0 then some (h1.symm ▸ M.outputAlphabet.symm false)
      else if i = 1 then some (h1.symm ▸ M.outputAlphabet.symm true)
      else none
    else
      if h : i < nG k then some ((eΓ k).symm ⟨i, h⟩).val else none
  have henc_lt : ∀ k x, encSym k x < nΓ := by
    intro k x
    dsimp only [encSym, nΓ]
    by_cases h0 : k = tm.k₀
    · rw [dif_pos h0]; split_ifs <;> omega
    · rw [dif_neg h0]
      by_cases h1 : k = tm.k₁
      · rw [dif_pos h1]; split_ifs <;> omega
      · rw [dif_neg h1]
        by_cases hm : x ∈ reachSyms k
        · rw [dif_pos hm]
          have hlt1 : (eΓ k ⟨x, hm⟩).val < nG k := (eΓ k ⟨x, hm⟩).isLt
          have hlt2 : nG k ≤ nΓ0 := Finset.le_sup (f := fun k => (reachSyms k).card) (Finset.mem_univ k)
          omega
        · rw [dif_neg hm]; omega
  have hdec_enc : ∀ k x, x ∈ reachSyms k → decSym k (encSym k x) = some x := by
    intro k x hx
    by_cases h0 : k = tm.k₀
    · subst h0
      dsimp only [encSym, decSym]
      rw [dif_pos rfl, dif_pos rfl]
      cases hb : M.inputAlphabet x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        rw [← hb]; exact M.inputAlphabet.symm_apply_apply x
      | true =>
        simp only [↓reduceIte, one_ne_zero, Option.some.injEq]
        rw [← hb]; exact M.inputAlphabet.symm_apply_apply x
    · by_cases h1 : k = tm.k₁
      · subst h1
        dsimp only [encSym, decSym]
        rw [dif_neg h0, dif_pos rfl, dif_neg h0, dif_pos rfl]
        cases hb : M.outputAlphabet x with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
          rw [← hb]; exact M.outputAlphabet.symm_apply_apply x
        | true =>
          simp only [↓reduceIte, one_ne_zero, Option.some.injEq]
          rw [← hb]; exact M.outputAlphabet.symm_apply_apply x
      · dsimp only [encSym, decSym]
        rw [dif_neg h0, dif_neg h1, dif_pos hx, dif_neg h0, dif_neg h1, dif_pos (eΓ k ⟨x, hx⟩).isLt]
        simp
  have henc_in : ∀ b : Bool, encSym tm.k₀ (M.inputAlphabet.symm b) = if b then 1 else 0 := by
    intro b
    dsimp only [encSym]
    rw [dif_pos rfl]
    simp
  let outFlip : Bool :=
    if h01 : tm.k₁ = tm.k₀ then !(M.inputAlphabet (h01 ▸ M.outputAlphabet.symm true))
    else false
  let qs : List (TM2.Stmt tm.Γ tm.Λ tm.σ) := List.ofFn fun i : Fin nΛOrig => tm.m (eΛ.symm i)
  have hqs_len : qs.length = nΛOrig := List.length_ofFn
  let dispatch : List RawInstr :=
    List.ofFn fun i : Fin nΛOrig => (3, 0, nΛOrig + prefixSize qs i.val, List.range nσ)
  let body : List RawInstr := compileList nΓ eK eΛ eσ encSym decSym nΛOrig qs
  let prog : List RawInstr := dispatch ++ body
  have hprog_pos : 0 < prog.length := by
    simp only [prog, dispatch, List.length_append, List.length_ofFn]
    omega
  let nΛ0_spec := prog.length - 1
  have hnΛ_eq : nΛ0_spec + 1 = prog.length := by omega
  let s : SpecCode :=
    ([nK0, nΓ0, nΛ0_spec, nσ0, (eK tm.k₁).val, if outFlip then 1 else 0],
     prog.map fun r => r.1 :: r.2.1 :: r.2.2.1 :: r.2.2.2)
  have hs_nK : s.nK = nK := rfl
  have hs_nΓ : s.nΓ = nΓ := rfl
  have hs_nΛ : s.nΛ = prog.length := hnΛ_eq
  have hs_nσ : s.nσ = nσ := rfl
  have hs_k1 : s.k₁ = (eK tm.k₁).val := Nat.mod_eq_of_lt (eK tm.k₁).isLt
  have hs_flip : s.outFlip = outFlip := by
    dsimp only [SpecCode.outFlip, s]
    cases outFlip <;> rfl
  have hs_prog : s.prog = prog := by
    dsimp only [SpecCode.prog, s]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id prog]
    apply List.map_congr_left
    rintro ⟨t, a, b, tbl⟩ _
    rfl
  have hout_bit : ∀ b : Bool, specOutBit s (encSym tm.k₁ (M.outputAlphabet.symm b)) = b := by
    intro b
    by_cases h01 : tm.k₁ = tm.k₀
    · have hcast_inj : ∀ {k₁ k₂ : tm.K} (heq : k₁ = k₂) {x y : tm.Γ k₁},
          (heq ▸ x) = (heq ▸ y) → x = y := by
        rintro _ _ rfl _ _ h; exact h
      have hinj : ∀ b₁ b₂ : Bool,
          M.inputAlphabet (h01 ▸ M.outputAlphabet.symm b₁) =
            M.inputAlphabet (h01 ▸ M.outputAlphabet.symm b₂) → b₁ = b₂ := by
        intro b₁ b₂ hEq
        exact M.outputAlphabet.symm.injective (hcast_inj h01 (M.inputAlphabet.injective hEq))
      dsimp only [specOutBit]
      rw [hs_flip]
      simp only [outFlip, encSym, dif_pos h01]
      cases ht : M.inputAlphabet (h01 ▸ M.outputAlphabet.symm true) <;>
        cases hf : M.inputAlphabet (h01 ▸ M.outputAlphabet.symm false)
      · exact absurd (hinj true false (by rw [ht, hf])) (by decide)
      · cases b <;> simp [ht, hf]
      · cases b <;> simp [ht, hf]
      · exact absurd (hinj true false (by rw [ht, hf])) (by decide)
    · dsimp only [specOutBit]
      rw [hs_flip]
      simp only [outFlip, encSym, dif_neg h01]
      cases b <;> simp
  let encStks : (∀ k : tm.K, List (tm.Γ k)) → List (List ℕ) := fun S =>
    List.ofFn (fun i : Fin nK => (S (eK.symm i)).map (encSym (eK.symm i)))
  let encCfg : tm.Cfg → Option ℕ × ℕ × List (List ℕ) := fun c =>
    (c.l.map (fun l => (eΛ l).val), (eσ c.var).val, encStks c.stk)
  have hencStks_getD : ∀ S k, (encStks S).getD (eK k).val [] = (S k).map (encSym k) := by
    intro S k
    rw [List.getD_eq_getElem?_getD]
    dsimp only [encStks]
    rw [List.getElem?_ofFn, dif_pos (eK k).isLt]
    simp only [Option.getD_some]
    have hdep : ∀ k' : tm.K, k' = k → (S k').map (encSym k') = (S k).map (encSym k) := by
      rintro _ rfl; rfl
    exact hdep _ (eK.symm_apply_apply k)
  have hencStks_update : ∀ S k xs,
      encStks (Function.update S k xs) = setAt (encStks S) (eK k).val (xs.map (encSym k)) := by
    intro S k xs
    apply List.ext_getElem?
    intro j
    rw [getElem?_setAt _ (by simp only [encStks, List.length_ofFn]; exact (eK k).isLt)]
    by_cases hj : j < nK
    · dsimp only [encStks]
      rw [List.getElem?_ofFn, dif_pos hj, List.getElem?_ofFn, dif_pos hj]
      by_cases hjk : j = (eK k).val
      · rw [if_pos hjk]
        have heqk : eK.symm ⟨j, hj⟩ = k := by
          have : (⟨j, hj⟩ : Fin nK) = eK k := Fin.ext hjk
          rw [this, Equiv.symm_apply_apply]
        subst heqk
        simp
      · rw [if_neg hjk]
        have hnek : eK.symm ⟨j, hj⟩ ≠ k := by
          intro h; apply hjk; simpa using congrArg Fin.val (congrArg eK h)
        simp [Function.update, hnek]
    · have hne : j ≠ (eK k).val := fun h => hj (h ▸ (eK k).isLt)
      rw [if_neg hne]
      dsimp only [encStks]
      rw [List.getElem?_ofFn, dif_neg hj, List.getElem?_ofFn, dif_neg hj]
  have hcompileStmt_sound : ∀ (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (base : ℕ),
      base + stmtSize q ≤ prog.length →
      (∀ j < stmtSize q, prog.getD (base + j) (6, 0, 0, []) =
        (compileStmt nΓ eK eΛ eσ encSym decSym base q).getD j (6, 0, 0, [])) →
      (∀ k, stmtSyms q k ⊆ reachSyms k) →
      ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)), InReach S →
      ∃ steps, 1 ≤ steps ∧ steps ≤ stmtSize q ∧
        (rawStep s)^[steps] (some base, (eσ v).val, encStks S) = encCfg (TM2.stepAux q v S) ∧
        InReach (TM2.stepAux q v S).stk := by
    intro q
    induction q with
    | push k f q ih =>
      intro base hhi hmatch hq v S hS
      have hq' : ∀ k', stmtSyms q k' ⊆ reachSyms k' := by
        intro k' x hx
        apply hq k'
        dsimp only [stmtSyms]
        split_ifs
        · exact Finset.mem_union_right _ hx
        · exact hx
      have hfv_reach : f v ∈ reachSyms k := by
        apply hq k
        dsimp only [stmtSyms]
        rw [dif_pos rfl]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      have hS' : InReach (Function.update S k (f v :: S k)) := by
        intro k' x hx
        by_cases hk : k' = k
        · subst hk
          simp only [Function.update_self, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hfv_reach
          · exact hS k' x hx
        · simp only [Function.update_of_ne hk] at hx
          exact hS k' x hx
      have h0 := hmatch 0 (stmtSize_pos _)
      rw [add_zero] at h0
      have hstep : rawStep s (some base, (eσ v).val, encStks S) =
          (some (base + 1), (eσ v).val, encStks (Function.update S k (f v :: S k))) := by
        dsimp only [rawStep]
        rw [hs_prog, h0]
        simp only [compileStmt, List.getD_cons_zero, ↓reduceIte, hs_nK, hs_nΓ, hs_nΛ]
        have hkmod : (eK k).val % nK = (eK k).val := Nat.mod_eq_of_lt (eK k).isLt
        have htbl : (List.ofFn fun i : Fin nσ => encSym k (f (eσ.symm i))).getD (eσ v).val 0 =
            encSym k (f v) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (eσ v).isLt]
          simp only [Option.getD_some]
          have : eσ.symm ⟨(eσ v).val, (eσ v).isLt⟩ = v := by
            have h1 : (⟨(eσ v).val, (eσ v).isLt⟩ : Fin nσ) = eσ v := rfl
            rw [h1, Equiv.symm_apply_apply]
          rw [this]
        have hsym_mod : encSym k (f v) % nΓ = encSym k (f v) := Nat.mod_eq_of_lt (henc_lt k (f v))
        have hqpos := stmtSize_pos q
        have hbase_mod : (base + 1) % prog.length = base + 1 :=
          Nat.mod_eq_of_lt (by simp only [stmtSize] at hhi; omega)
        rw [hkmod, htbl, hsym_mod, hbase_mod, hencStks_getD, ← List.map_cons, ← hencStks_update]
      have hmatch' : ∀ j < stmtSize q, prog.getD (base + 1 + j) (6, 0, 0, []) =
          (compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q).getD j (6, 0, 0, []) := by
        intro j hj
        have h1 := hmatch (j + 1) (by simp only [stmtSize]; omega)
        have hadd : base + (j + 1) = base + 1 + j := by omega
        rw [hadd] at h1
        simpa [compileStmt] using h1
      obtain ⟨steps', h1, h2, h3, h4⟩ :=
        ih (base + 1) (by simp only [stmtSize] at hhi; omega) hmatch' hq' v _ hS'
      refine ⟨steps' + 1, by omega, by simp only [stmtSize]; omega, ?_, h4⟩
      rw [Function.iterate_succ_apply, hstep]
      exact h3
    | peek k f q ih =>
      intro base hhi hmatch hq v S hS
      have h0 := hmatch 0 (stmtSize_pos _)
      rw [add_zero] at h0
      have hrc_eq : symCode nΓ ((encStks S).getD (eK k).val []).head? < nΓ + 1 ∧
          (if symCode nΓ ((encStks S).getD (eK k).val []).head? = 0 then none
            else decSym k (symCode nΓ ((encStks S).getD (eK k).val []).head? - 1)) = (S k).head? := by
        rw [hencStks_getD]
        cases hSk : S k with
        | nil => simp [symCode]
        | cons x xs =>
          have hlt := henc_lt k x
          have hsym : symCode nΓ (some (encSym k x)) = encSym k x + 1 := by
            simp [symCode, hlt]
          simp only [List.map_cons, List.head?_cons, hsym, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, Nat.add_sub_cancel]
          exact ⟨by omega, hdec_enc k x (hS k x (by simp [hSk]))⟩
      have hstep : rawStep s (some base, (eσ v).val, encStks S) =
          (some (base + 1), (eσ (f v (S k).head?)).val, encStks S) := by
        dsimp only [rawStep]
        rw [hs_prog, h0]
        simp only [compileStmt, List.getD_cons_zero, one_ne_zero, ↓reduceIte, hs_nK, hs_nΓ, hs_nΛ, hs_nσ]
        have hkmod : (eK k).val % nK = (eK k).val := Nat.mod_eq_of_lt (eK k).isLt
        rw [hkmod, getD_peekPopTbl nΓ eσ decSym k f v hrc_eq.1, hrc_eq.2,
          Nat.mod_eq_of_lt (eσ _).isLt]
        have hqpos := stmtSize_pos q
        rw [Nat.mod_eq_of_lt (show base + 1 < prog.length by simp only [stmtSize] at hhi; omega)]
      have hmatch' : ∀ j < stmtSize q, prog.getD (base + 1 + j) (6, 0, 0, []) =
          (compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q).getD j (6, 0, 0, []) := by
        intro j hj
        have h1 := hmatch (j + 1) (by simp only [stmtSize]; omega)
        have hadd : base + (j + 1) = base + 1 + j := by omega
        rw [hadd] at h1
        simpa [compileStmt] using h1
      obtain ⟨steps', h1, h2, h3, h4⟩ :=
        ih (base + 1) (by simp only [stmtSize] at hhi; omega) hmatch' hq (f v (S k).head?) S hS
      refine ⟨steps' + 1, by omega, by simp only [stmtSize]; omega, ?_, h4⟩
      rw [Function.iterate_succ_apply, hstep]
      exact h3
    | pop k f q ih =>
      intro base hhi hmatch hq v S hS
      have h0 := hmatch 0 (stmtSize_pos _)
      rw [add_zero] at h0
      have hS' : InReach (Function.update S k (S k).tail) := by
        intro k' x hx
        by_cases hk : k' = k
        · subst hk
          simp only [Function.update_self] at hx
          exact hS k' x (List.mem_of_mem_tail hx)
        · simp only [Function.update_of_ne hk] at hx
          exact hS k' x hx
      have hrc_eq : symCode nΓ ((encStks S).getD (eK k).val []).head? < nΓ + 1 ∧
          (if symCode nΓ ((encStks S).getD (eK k).val []).head? = 0 then none
            else decSym k (symCode nΓ ((encStks S).getD (eK k).val []).head? - 1)) = (S k).head? := by
        rw [hencStks_getD]
        cases hSk : S k with
        | nil => simp [symCode]
        | cons x xs =>
          have hlt := henc_lt k x
          have hsym : symCode nΓ (some (encSym k x)) = encSym k x + 1 := by
            simp [symCode, hlt]
          simp only [List.map_cons, List.head?_cons, hsym, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, Nat.add_sub_cancel]
          exact ⟨by omega, hdec_enc k x (hS k x (by simp [hSk]))⟩
      have hstep : rawStep s (some base, (eσ v).val, encStks S) =
          (some (base + 1), (eσ (f v (S k).head?)).val, encStks (Function.update S k (S k).tail)) := by
        dsimp only [rawStep]
        rw [hs_prog, h0]
        simp only [compileStmt, List.getD_cons_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          ↓reduceIte, hs_nK, hs_nΓ, hs_nΛ, hs_nσ]
        have hkmod : (eK k).val % nK = (eK k).val := Nat.mod_eq_of_lt (eK k).isLt
        rw [hkmod, getD_peekPopTbl nΓ eσ decSym k f v hrc_eq.1, hrc_eq.2,
          Nat.mod_eq_of_lt (eσ _).isLt, hencStks_getD, ← List.map_tail, ← hencStks_update]
        have hqpos := stmtSize_pos q
        rw [Nat.mod_eq_of_lt (show base + 1 < prog.length by simp only [stmtSize] at hhi; omega)]
      have hmatch' : ∀ j < stmtSize q, prog.getD (base + 1 + j) (6, 0, 0, []) =
          (compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q).getD j (6, 0, 0, []) := by
        intro j hj
        have h1 := hmatch (j + 1) (by simp only [stmtSize]; omega)
        have hadd : base + (j + 1) = base + 1 + j := by omega
        rw [hadd] at h1
        simpa [compileStmt] using h1
      obtain ⟨steps', h1, h2, h3, h4⟩ :=
        ih (base + 1) (by simp only [stmtSize] at hhi; omega) hmatch' hq (f v (S k).head?) _ hS'
      refine ⟨steps' + 1, by omega, by simp only [stmtSize]; omega, ?_, h4⟩
      rw [Function.iterate_succ_apply, hstep]
      exact h3
    | load a q ih =>
      intro base hhi hmatch hq v S hS
      have h0 := hmatch 0 (stmtSize_pos _)
      rw [add_zero] at h0
      have hstep : rawStep s (some base, (eσ v).val, encStks S) =
          (some (base + 1), (eσ (a v)).val, encStks S) := by
        dsimp only [rawStep]
        rw [hs_prog, h0]
        simp only [compileStmt, List.getD_cons_zero, hs_nΛ, hs_nσ]
        have h3ne0 : (3 : ℕ) ≠ 0 := by decide
        have h3ne1 : (3 : ℕ) ≠ 1 := by decide
        have h3ne2 : (3 : ℕ) ≠ 2 := by decide
        simp only [h3ne0, h3ne1, h3ne2, ↓reduceIte]
        have htbl : (List.ofFn fun i : Fin nσ => (eσ (a (eσ.symm i))).val).getD (eσ v).val 0 =
            (eσ (a v)).val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (eσ v).isLt]
          simp only [Option.getD_some]
          have : eσ.symm ⟨(eσ v).val, (eσ v).isLt⟩ = v := by
            have h1 : (⟨(eσ v).val, (eσ v).isLt⟩ : Fin nσ) = eσ v := rfl
            rw [h1, Equiv.symm_apply_apply]
          rw [this]
        have hqpos := stmtSize_pos q
        rw [htbl, Nat.mod_eq_of_lt (eσ _).isLt,
          Nat.mod_eq_of_lt (show base + 1 < prog.length by simp only [stmtSize] at hhi; omega)]
      have hmatch' : ∀ j < stmtSize q, prog.getD (base + 1 + j) (6, 0, 0, []) =
          (compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q).getD j (6, 0, 0, []) := by
        intro j hj
        have h1 := hmatch (j + 1) (by simp only [stmtSize]; omega)
        have hadd : base + (j + 1) = base + 1 + j := by omega
        rw [hadd] at h1
        simpa [compileStmt] using h1
      obtain ⟨steps', h1, h2, h3, h4⟩ :=
        ih (base + 1) (by simp only [stmtSize] at hhi; omega) hmatch' hq (a v) S hS
      refine ⟨steps' + 1, by omega, by simp only [stmtSize]; omega, ?_, h4⟩
      rw [Function.iterate_succ_apply, hstep]
      exact h3
    | branch f q₁ q₂ ih₁ ih₂ =>
      intro base hhi hmatch hq v S hS
      have hq₁ : ∀ k, stmtSyms q₁ k ⊆ reachSyms k :=
        fun k x hx => hq k (Finset.mem_union_left _ hx)
      have hq₂ : ∀ k, stmtSyms q₂ k ⊆ reachSyms k :=
        fun k x hx => hq k (Finset.mem_union_right _ hx)
      have h0 := hmatch 0 (stmtSize_pos _)
      rw [add_zero] at h0
      have htbl : (List.ofFn fun i : Fin nσ => if f (eσ.symm i) then 1 else 0).getD (eσ v).val 0 =
          if f v then 1 else 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (eσ v).isLt]
        simp only [Option.getD_some]
        have : eσ.symm ⟨(eσ v).val, (eσ v).isLt⟩ = v := by
          have h1 : (⟨(eσ v).val, (eσ v).isLt⟩ : Fin nσ) = eσ v := rfl
          rw [h1, Equiv.symm_apply_apply]
        rw [this]
      have hq1pos := stmtSize_pos q₁
      have hq2pos := stmtSize_pos q₂
      cases hfv : f v with
      | true =>
        have hstep : rawStep s (some base, (eσ v).val, encStks S) =
            (some (base + 1), (eσ v).val, encStks S) := by
          dsimp only [rawStep]
          rw [hs_prog, h0]
          simp only [compileStmt, List.getD_cons_zero, hs_nΛ]
          have h40 : (4 : ℕ) ≠ 0 := by decide
          have h41 : (4 : ℕ) ≠ 1 := by decide
          have h42 : (4 : ℕ) ≠ 2 := by decide
          have h43 : (4 : ℕ) ≠ 3 := by decide
          simp only [h40, h41, h42, h43, ↓reduceIte, htbl, hfv, one_ne_zero]
          rw [Nat.mod_eq_of_lt (show base + 1 < prog.length by simp only [stmtSize] at hhi; omega)]
        have hmatch₁ : ∀ j < stmtSize q₁, prog.getD (base + 1 + j) (6, 0, 0, []) =
            (compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q₁).getD j (6, 0, 0, []) := by
          intro j hj
          have h1 := hmatch (j + 1) (by simp only [stmtSize]; omega)
          have hadd : base + (j + 1) = base + 1 + j := by omega
          rw [hadd] at h1
          rw [h1]
          simp only [compileStmt, List.getD_cons_succ]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [length_compileStmt]; exact hj)]
        obtain ⟨steps₁, h1, h2, h3, h4⟩ :=
          ih₁ (base + 1) (by simp only [stmtSize] at hhi; omega) hmatch₁ hq₁ v S hS
        refine ⟨steps₁ + 1, by omega, by simp only [stmtSize]; omega, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, hstep]
          simpa [TM2.stepAux, hfv] using h3
        · simpa [TM2.stepAux, hfv] using h4
      | false =>
        have hstep : rawStep s (some base, (eσ v).val, encStks S) =
            (some (base + 1 + stmtSize q₁), (eσ v).val, encStks S) := by
          dsimp only [rawStep]
          rw [hs_prog, h0]
          simp only [compileStmt, List.getD_cons_zero, hs_nΛ]
          have h40 : (4 : ℕ) ≠ 0 := by decide
          have h41 : (4 : ℕ) ≠ 1 := by decide
          have h42 : (4 : ℕ) ≠ 2 := by decide
          have h43 : (4 : ℕ) ≠ 3 := by decide
          simp only [h40, h41, h42, h43, ↓reduceIte, htbl, hfv, Bool.false_eq_true]
          rw [Nat.mod_eq_of_lt (show base + 1 + stmtSize q₁ < prog.length by simp only [stmtSize] at hhi; omega)]
        have hmatch₂ : ∀ j < stmtSize q₂, prog.getD (base + 1 + stmtSize q₁ + j) (6, 0, 0, []) =
            (compileStmt nΓ eK eΛ eσ encSym decSym (base + 1 + stmtSize q₁) q₂).getD j (6, 0, 0, []) := by
          intro j hj
          have h1 := hmatch (stmtSize q₁ + j + 1) (by simp only [stmtSize]; omega)
          have hadd : base + (stmtSize q₁ + j + 1) = base + 1 + stmtSize q₁ + j := by omega
          rw [hadd] at h1
          rw [h1]
          simp only [compileStmt, List.getD_cons_succ]
          have hlen1 : (compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q₁).length = stmtSize q₁ :=
            length_compileStmt nΓ eK eΛ eσ encSym decSym (base + 1) q₁
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left]
        obtain ⟨steps₂, h1, h2, h3, h4⟩ :=
          ih₂ (base + 1 + stmtSize q₁) (by simp only [stmtSize] at hhi; omega) hmatch₂ hq₂ v S hS
        refine ⟨steps₂ + 1, by omega, by simp only [stmtSize]; omega, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, hstep]
          simpa [TM2.stepAux, hfv] using h3
        · simpa [TM2.stepAux, hfv] using h4
    | goto f =>
      intro base hhi hmatch _ v S hS
      have h0 := hmatch 0 (stmtSize_pos _)
      rw [add_zero] at h0
      refine ⟨1, le_rfl, le_rfl, ?_, hS⟩
      rw [Function.iterate_one]
      dsimp only [rawStep, encCfg, TM2.stepAux]
      rw [hs_prog, h0]
      simp only [compileStmt, List.getD_cons_zero, hs_nΛ]
      have h50 : (5 : ℕ) ≠ 0 := by decide
      have h51 : (5 : ℕ) ≠ 1 := by decide
      have h52 : (5 : ℕ) ≠ 2 := by decide
      have h53 : (5 : ℕ) ≠ 3 := by decide
      have h54 : (5 : ℕ) ≠ 4 := by decide
      simp only [h50, h51, h52, h53, h54, ↓reduceIte]
      have htbl : (List.ofFn fun i : Fin nσ => (eΛ (f (eσ.symm i))).val).getD (eσ v).val 0 =
          (eΛ (f v)).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (eσ v).isLt]
        simp only [Option.getD_some]
        have : eσ.symm ⟨(eσ v).val, (eσ v).isLt⟩ = v := by
          have h1 : (⟨(eσ v).val, (eσ v).isLt⟩ : Fin nσ) = eσ v := rfl
          rw [h1, Equiv.symm_apply_apply]
        rw [this]
      have hlt_prog : (eΛ (f v)).val < prog.length := by
        have h1 : (eΛ (f v)).val < nΛOrig := (eΛ (f v)).isLt
        simp only [prog, dispatch, List.length_append, List.length_ofFn]
        omega
      rw [htbl, Nat.mod_eq_of_lt hlt_prog]
      rfl
    | halt =>
      intro base hhi hmatch _ v S hS
      have h0 := hmatch 0 (stmtSize_pos _)
      rw [add_zero] at h0
      refine ⟨1, le_rfl, le_rfl, ?_, hS⟩
      rw [Function.iterate_one]
      dsimp only [rawStep, encCfg, TM2.stepAux]
      rw [hs_prog, h0]
      simp only [compileStmt, List.getD_cons_zero]
      have h60 : (6 : ℕ) ≠ 0 := by decide
      have h61 : (6 : ℕ) ≠ 1 := by decide
      have h62 : (6 : ℕ) ≠ 2 := by decide
      have h63 : (6 : ℕ) ≠ 3 := by decide
      have h64 : (6 : ℕ) ≠ 4 := by decide
      have h65 : (6 : ℕ) ≠ 5 := by decide
      simp only [h60, h61, h62, h63, h64, h65, ↓reduceIte]
      rfl
  let B : ℕ := 1 + Finset.univ.sup fun l : tm.Λ => stmtSize (tm.m l)
  have hstep_sim : ∀ (c c' : tm.Cfg), InReach c.stk → tm.step c = some c' →
      ∃ t, t ≤ B ∧ (rawStep s)^[t] (encCfg c) = encCfg c' ∧ InReach c'.stk := by
    intro c c' hS hstep
    cases hl : c.l with
    | none =>
      have : tm.step c = none := by cases c; simp only at hl; subst hl; rfl
      rw [this] at hstep; cases hstep
    | some l =>
      have hc' : c' = TM2.stepAux (tm.m l) c.var c.stk := by
        have : tm.step c = some (TM2.stepAux (tm.m l) c.var c.stk) := by
          cases c; simp only at hl; subst hl; rfl
        rw [this] at hstep
        exact (Option.some.inj hstep).symm
      subst hc'
      have hil : (eΛ l).val < nΛOrig := (eΛ l).isLt
      let root := nΛOrig + prefixSize qs (eΛ l).val
      have hqs_el : qs[(eΛ l).val]'(by omega) = tm.m l := by
        dsimp only [qs]
        rw [List.getElem_ofFn]
        have : eΛ.symm ⟨(eΛ l).val, hil⟩ = l := by
          have h1 : (⟨(eΛ l).val, hil⟩ : Fin nΛOrig) = eΛ l := rfl
          rw [h1, Equiv.symm_apply_apply]
        rw [this]
      have hroot_hi : root + stmtSize (tm.m l) ≤ prog.length := by
        have h1 := prefixSize_add_le qs (i := (eΛ l).val) (by omega)
        rw [hqs_el] at h1
        have h2 : prog.length = nΛOrig + (qs.map stmtSize).sum := by
          simp [prog, dispatch, body, length_compileList]
        omega
      have hdisp_get : prog.getD (eΛ l).val (6, 0, 0, []) = (3, 0, root, List.range nσ) := by
        rw [List.getD_eq_getElem?_getD]
        dsimp only [prog]
        rw [List.getElem?_append_left (by simp [dispatch, hil])]
        dsimp only [dispatch]
        rw [List.getElem?_ofFn, dif_pos hil]
        rfl
      have hdisp_step : rawStep s (encCfg c) = (some root, (eσ c.var).val, encStks c.stk) := by
        dsimp only [encCfg]
        rw [hl, Option.map_some]
        dsimp only [rawStep]
        rw [hs_prog, hdisp_get]
        simp only [hs_nΛ, hs_nσ]
        have h30 : (3 : ℕ) ≠ 0 := by decide
        have h31 : (3 : ℕ) ≠ 1 := by decide
        have h32 : (3 : ℕ) ≠ 2 := by decide
        simp only [h30, h31, h32, ↓reduceIte]
        have hrange : (List.range nσ).getD (eσ c.var).val 0 = (eσ c.var).val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_range (eσ c.var).isLt]
          rfl
        have hpos := stmtSize_pos (tm.m l)
        rw [hrange, Nat.mod_eq_of_lt (eσ c.var).isLt,
          Nat.mod_eq_of_lt (show root < prog.length by omega)]
      have hmatch : ∀ j < stmtSize (tm.m l), prog.getD (root + j) (6, 0, 0, []) =
          (compileStmt nΓ eK eΛ eσ encSym decSym root (tm.m l)).getD j (6, 0, 0, []) := by
        intro j hj
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        dsimp only [prog]
        rw [List.getElem?_append_right (by simp only [dispatch, List.length_ofFn]; omega)]
        have hsub : root + j - dispatch.length = prefixSize qs (eΛ l).val + j := by
          simp only [dispatch, List.length_ofFn, root]; omega
        rw [hsub]
        have hgl := getElem?_compileList nΓ eK eΛ eσ encSym decSym nΛOrig qs
          (i := (eΛ l).val) (j := j) (by omega) (by rw [hqs_el]; exact hj)
        rw [hqs_el] at hgl
        exact congrArg (fun o => o.getD (6, 0, 0, [])) hgl
      obtain ⟨steps, _, hle, heval, hS'⟩ :=
        hcompileStmt_sound (tm.m l) root hroot_hi hmatch (hstmt_sub l) c.var c.stk hS
      have hB : stmtSize (tm.m l) ≤ Finset.univ.sup (fun l' : tm.Λ => stmtSize (tm.m l')) :=
        Finset.le_sup (f := fun l' : tm.Λ => stmtSize (tm.m l')) (Finset.mem_univ l)
      refine ⟨steps + 1, by dsimp [B]; omega, ?_, hS'⟩
      rw [Function.iterate_succ_apply, hdisp_step]
      exact heval
  have hevals_sim : ∀ (m : ℕ) (c haltC : tm.Cfg), InReach c.stk → haltC.l = none →
      (flip Option.bind tm.step)^[m] (some c) = some haltC →
      ∃ t, t ≤ B * m ∧ (rawStep s)^[t] (encCfg c) = encCfg haltC := by
    intro m
    induction m with
    | zero =>
      intro c haltC _ _ heq
      simp only [Function.iterate_zero_apply, Option.some.injEq] at heq
      subst heq
      exact ⟨0, by simp, rfl⟩
    | succ m ih =>
      intro c haltC hS hhalt heq
      rw [Function.iterate_succ_apply] at heq
      change (flip Option.bind tm.step)^[m] (tm.step c) = some haltC at heq
      cases htc : tm.step c with
      | none =>
        rw [htc] at heq
        have hnone : ∀ k, (flip Option.bind tm.step)^[k] (none : Option tm.Cfg) = none := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply', ihk]; rfl
        rw [hnone] at heq; cases heq
      | some c' =>
        rw [htc] at heq
        obtain ⟨t₁, ht₁, hev₁, hS'⟩ := hstep_sim c c' hS htc
        obtain ⟨t₂, ht₂, hev₂⟩ := ih c' haltC hS' hhalt heq
        refine ⟨t₂ + t₁, ?_, ?_⟩
        · have : B * (m + 1) = B * m + B := by ring
          omega
        · rw [Function.iterate_add_apply, hev₁, hev₂]
  have hsticky_halt : ∀ (k : ℕ) (haltC : tm.Cfg), haltC.l = none →
      (rawStep s)^[k] (encCfg haltC) = encCfg haltC := by
    intro k haltC hhalt
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [rawStep, encCfg]
      rw [hhalt]
      rfl
  obtain ⟨cs, hcs⟩ := exists_polyOfCoeffs M.time
  refine ⟨s, B * cs.sum, cs.length, fun a => ?_⟩
  let bits := BitstringEncoding.bitEncode a
  let T := B * cs.sum * (bits.length + 1) ^ cs.length
  have hout := M.outputsFun a
  have hinit_eq : rawInitCfg s bits =
      encCfg (initList tm (bits.map M.inputAlphabet.symm)) := by
    dsimp only [rawInitCfg, encCfg, initList]
    simp only [Option.map_some, heΛ0, heσ0, Prod.mk.injEq, true_and]
    apply List.ext_getElem?
    intro j
    rw [getElem?_setAt _ (by simp only [List.length_replicate, hs_nK]; exact Nat.succ_pos _)]
    by_cases hj : j < nK
    · dsimp only [encStks]
      rw [List.getElem?_ofFn, dif_pos hj]
      by_cases hj0 : j = 0
      · subst hj0
        rw [if_pos rfl]
        have heqk : eK.symm ⟨0, hj⟩ = tm.k₀ := by
          have : (⟨0, hj⟩ : Fin nK) = eK tm.k₀ := by rw [heK0]
          rw [this, Equiv.symm_apply_apply]
        have hdep : ∀ k' : tm.K, k' = tm.k₀ →
            List.map (encSym k') ((initList tm (bits.map M.inputAlphabet.symm)).stk k') =
            bits.map (fun b => if b then 1 else 0) := by
          rintro _ rfl
          have hstk : (initList tm (bits.map M.inputAlphabet.symm)).stk tm.k₀ =
              bits.map M.inputAlphabet.symm := by
            simp [initList]
          rw [hstk, List.map_map]
          apply List.map_congr_left
          intro b _; exact henc_in b
        exact congrArg some (hdep _ heqk).symm
      · rw [if_neg hj0]
        have hnek : eK.symm ⟨j, hj⟩ ≠ tm.k₀ := by
          intro h; apply hj0
          have := congrArg Fin.val (congrArg eK h)
          simpa [heK0] using this
        simp [hs_nK, hj, hnek]
    · have hj0 : j ≠ 0 := fun h => hj (h ▸ Nat.succ_pos _)
      rw [if_neg hj0, List.getElem?_replicate, if_neg (by simpa [hs_nK] using hj)]
      dsimp only [encStks]
      rw [List.getElem?_ofFn, dif_neg hj]
  have hinit_reach : InReach (initList tm (bits.map M.inputAlphabet.symm)).stk := by
    intro k x hx
    dsimp only [initList] at hx
    split_ifs at hx with hk
    · subst hk
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
    · cases hx
  obtain ⟨t, ht_le, ht_ev⟩ := hevals_sim hout.steps
    (initList tm (bits.map M.inputAlphabet.symm))
    (haltList tm ((BitstringEncoding.bitEncode (f a)).map M.outputAlphabet.symm))
    hinit_reach rfl hout.evals_in_steps
  have hT_ge : t ≤ T := by
    have h1 : M.time.eval bits.length ≤ cs.sum * (bits.length + 1) ^ cs.length := by
      rw [← hcs, eval_polyOfCoeffs]
      exact evalPolyCoeffs_le cs bits.length
    have h2 : B * hout.steps ≤ B * M.time.eval bits.length :=
      Nat.mul_le_mul_left B hout.steps_le_m
    have h3 : B * M.time.eval bits.length ≤ B * (cs.sum * (bits.length + 1) ^ cs.length) :=
      Nat.mul_le_mul_left B h1
    dsimp only [T]
    rw [mul_assoc]
    exact ht_le.trans (h2.trans h3)
  have hrun_eq : (rawStep s)^[T] (rawInitCfg s bits) =
      encCfg (haltList tm ((BitstringEncoding.bitEncode (f a)).map M.outputAlphabet.symm)) := by
    rw [hinit_eq]
    have hTsplit : T = (T - t) + t := by omega
    rw [hTsplit, Function.iterate_add_apply, ht_ev]
    exact hsticky_halt (T - t) _ rfl
  dsimp only [runSpecBits]
  change (((rawStep s)^[T] (rawInitCfg s bits)).2.2.getD s.k₁ []).map (specOutBit s) = _
  rw [hrun_eq]
  dsimp only [encCfg]
  rw [hs_k1, hencStks_getD]
  have hhaltStk : (haltList tm ((BitstringEncoding.bitEncode (f a)).map M.outputAlphabet.symm)).stk tm.k₁ =
      (BitstringEncoding.bitEncode (f a)).map M.outputAlphabet.symm := by
    simp [haltList]
  rw [hhaltStk, List.map_map, List.map_map]
  conv_rhs => rw [← List.map_id (BitstringEncoding.bitEncode (f a))]
  apply List.map_congr_left
  intro b _
  exact hout_bit b

end DisjCoNPH1

/- ### Section 5: Final assembly of `OMA.solution` -/

theorem OMA.solution : OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1.H1 := by
  constructor
  · refine ⟨DisjCoNPH1.univR, DisjCoNPH1.univCE, DisjCoNPH1.univDE,
      DisjCoNPH1.computable_univR, DisjCoNPH1.computable_univCE, DisjCoNPH1.computable_univDE,
      ?_, ?_⟩
    · intro i
      let s := DisjCoNPH1.decodeSpec i.unpair.1
      let cT := i.unpair.2.unpair.1
      let dT := i.unpair.2.unpair.2.unpair.1
      let cs := DisjCoNPH1.decodeCoeffs i.unpair.2.unpair.2.unpair.2
      have hfn : (fun p => DisjCoNPH1.univR (i, p)) =
          (fun p : List Bool × List Bool =>
            decide (p.2.length ≤ (DisjCoNPH1.polyOfCoeffs cs).eval p.1.length) &&
              DisjCoNPH1.evalSpecBool s cT dT p) := by
        funext p
        dsimp only [DisjCoNPH1.univR]
        rw [DisjCoNPH1.eval_polyOfCoeffs]
      rw [hfn]
      exact DisjCoNPH1.isPolyTime_evalSpecBoolGuard s cT dT (DisjCoNPH1.polyOfCoeffs cs)
    · intro L hL
      obtain ⟨p, V, hV_poly, hV_spec⟩ := hL
      obtain ⟨s, cT, dT, hs⟩ := DisjCoNPH1.compileFinTM2 V hV_poly
      obtain ⟨cs, hcs⟩ := DisjCoNPH1.exists_polyOfCoeffs p
      let i : ℕ := Nat.pair (DisjCoNPH1.encodeSpec s) (Nat.pair cT (Nat.pair dT (Encodable.encode cs)))
      have hi1 : i.unpair.1 = DisjCoNPH1.encodeSpec s := by simp [i]
      have hi2 : i.unpair.2.unpair.1 = cT := by simp [i]
      have hi3 : i.unpair.2.unpair.2.unpair.1 = dT := by simp [i]
      have hi4 : i.unpair.2.unpair.2.unpair.2 = Encodable.encode cs := by simp [i]
      have hs_dec : DisjCoNPH1.decodeSpec i.unpair.1 = s := by
        rw [hi1]; exact DisjCoNPH1.decodeSpec_encode s
      have hcs_dec : DisjCoNPH1.decodeCoeffs i.unpair.2.unpair.2.unpair.2 = cs := by
        rw [hi4]; simp [DisjCoNPH1.decodeCoeffs]
      have hV_eq : ∀ q : List Bool × List Bool, DisjCoNPH1.evalSpecBool s cT dT q = V q := by
        intro q
        dsimp only [DisjCoNPH1.evalSpecBool]
        rw [hs q]
        rfl
      have hp_eq : ∀ n, DisjCoNPH1.evalPolyCoeffs cs n = p.eval n := by
        intro n
        rw [← DisjCoNPH1.eval_polyOfCoeffs, hcs]
      refine ⟨i, fun x => ?_⟩
      have hcomp : L x = false ↔ (Lᶜ) x = true := by
        cases hx : L x <;> simp [hx]
      rw [hcomp, hV_spec x]
      constructor
      · rintro ⟨w, hw_len, hw_V⟩
        refine ⟨w, ?_, ?_⟩
        · dsimp only [DisjCoNPH1.univCE, DisjCoNPH1.univDE]
          rw [hcs_dec]
          have hle := DisjCoNPH1.evalPolyCoeffs_le cs x.length
          rw [hp_eq] at hle
          exact hw_len.trans hle
        · dsimp only [DisjCoNPH1.univR]
          rw [hs_dec, hi2, hi3, hcs_dec, hp_eq, hV_eq]
          simp [hw_len, hw_V]
      · rintro ⟨w, _, hw_R⟩
        dsimp only [DisjCoNPH1.univR] at hw_R
        rw [hs_dec, hi2, hi3, hcs_dec, hp_eq, hV_eq] at hw_R
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw_R
        exact ⟨w, hw_R.1, hw_R.2⟩
  · refine ⟨DisjCoNPH1.univF, DisjCoNPH1.univCF, DisjCoNPH1.univDF,
      DisjCoNPH1.computable_univF, DisjCoNPH1.computable_univCF, DisjCoNPH1.computable_univDF,
      ?_, DisjCoNPH1.univF_length_le, ?_⟩
    · intro k
      exact DisjCoNPH1.isPolyTime_evalSpecList
        (DisjCoNPH1.decodeSpec k.unpair.1) k.unpair.2.unpair.1 k.unpair.2.unpair.2
    · intro f hf
      obtain ⟨s, cT, dT, hs⟩ := DisjCoNPH1.compileFinTM2 f hf
      let k : ℕ := Nat.pair (DisjCoNPH1.encodeSpec s) (Nat.pair cT dT)
      refine ⟨k, fun x => ?_⟩
      dsimp only [DisjCoNPH1.univF, DisjCoNPH1.evalSpecList]
      have hk1 : k.unpair.1 = DisjCoNPH1.encodeSpec s := by simp [k]
      have hk2 : k.unpair.2.unpair.1 = cT := by simp [k]
      have hk3 : k.unpair.2.unpair.2 = dT := by simp [k]
      rw [hk1, hk2, hk3, DisjCoNPH1.decodeSpec_encode, hs x, DisjCoNPH1.decodeBitList_bitEncode]
