import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1

/-!
Proof of `H1` for `DisjointNPPairs.no_complete_disjoint_coNP_pair.R1`:
Uniform computable enumerations of `coNP` verifiers and polynomial-time functions
`List Bool → List Bool` with computable polynomial bounds.
-/

namespace OMA_H1_Proof

open Computability ComplexityTheory BitstringEncoding StateTransition Turing Function

/- ### Section 1: Canonical Flat TM2 Model, `Primrec` Interpreter, and Output Bounds -/

section FlatModel

/-- A single flat TM2 instruction: `(hdr, tbl1, tbl2)` where `hdr = [tag, stk, nxt1, nxt2]`. -/
private abbrev Instr := List ℕ × List ℕ × List (List ℕ)

private def mkInstr (tag stk nxt1 nxt2 : ℕ) (tbl1 : List ℕ) (tbl2 : List (List ℕ)) : Instr :=
  ([tag, stk, nxt1, nxt2], tbl1, tbl2)

private def defaultInstr : Instr := ([0, 0, 0, 0], [], [])

/-- A clocked flat machine code: `(hdr, ts, prog)` where
`hdr = [numStacks, k0, k1, initLbl, initVar, inF, inT, outT]`. -/
private abbrev MachineCode := List ℕ × List ℕ × List Instr

private def mkMC (numStacks k0 k1 initLbl initVar inF inT outT : ℕ)
    (ts : List ℕ) (prog : List Instr) : MachineCode :=
  ([numStacks, k0, k1, initLbl, initVar, inF, inT, outT], ts, prog)

/-- A `coNP` verifier code: `(ws, mc)` where `ws` are Horner coefficients for the witness bound. -/
private abbrev VerifierCode := List ℕ × MachineCode

private abbrev FlatCfg := ℕ × ℕ × List (List ℕ)

private def mcNumStacks (mc : MachineCode) : ℕ := mc.1.getD 0 0
private def mcK0 (mc : MachineCode) : ℕ := mc.1.getD 1 0
private def mcK1 (mc : MachineCode) : ℕ := mc.1.getD 2 0
private def mcInitLbl (mc : MachineCode) : ℕ := mc.1.getD 3 0
private def mcInitVar (mc : MachineCode) : ℕ := mc.1.getD 4 0
private def mcInF (mc : MachineCode) : ℕ := mc.1.getD 5 0
private def mcInT (mc : MachineCode) : ℕ := mc.1.getD 6 0
private def mcOutT (mc : MachineCode) : ℕ := mc.1.getD 7 0
private def mcTs (mc : MachineCode) : List ℕ := mc.2.1
private def mcProg (mc : MachineCode) : List Instr := mc.2.2

private def hornVal (cs : List ℕ) (b A : ℕ) : ℕ :=
  cs.foldl (fun A a => A * b + a) A

private lemma hornVal_eq (cs : List ℕ) (b A : ℕ) :
    hornVal cs b A = A * b ^ cs.length + hornVal cs b 0 := by
  induction cs generalizing A with
  | nil => simp [hornVal]
  | cons a cs ih =>
    simp only [hornVal, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih (A * b + a), ih (0 * b + a)]; ring

private lemma hornVal_le (cs : List ℕ) (b A : ℕ) :
    hornVal cs b A ≤ (A + cs.sum) * (b + 1) ^ cs.length := by
  induction cs generalizing A with
  | nil => simp [hornVal]
  | cons a cs ih =>
    simp only [hornVal, List.foldl_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hstep : A * b + a + cs.sum ≤ (A + (a + cs.sum)) * (b + 1) := by
      have h1 : (A + (a + cs.sum)) * (b + 1) =
          A * b + A + (a + cs.sum) * b + (a + cs.sum) := by ring
      omega
    calc
      hornVal cs b (A * b + a) ≤ (A * b + a + cs.sum) * (b + 1) ^ cs.length := ih (A * b + a)
      _ ≤ ((A + (a + cs.sum)) * (b + 1)) * (b + 1) ^ cs.length :=
        Nat.mul_le_mul_right _ hstep
      _ = (A + (a + cs.sum)) * (b + 1) ^ (cs.length + 1) := by ring

private lemma hornVal_zero_le (cs : List ℕ) (b : ℕ) :
    hornVal cs b 0 ≤ cs.sum * (b + 1) ^ cs.length := by
  simpa using hornVal_le cs b 0

private lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := by
  change ((((b :: l).map bitEncode).map delimit).flatten) = _
  simp only [List.map_cons, List.flatten_cons]
  rfl

private lemma length_bitEncode_listBool (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [bitEncode_listBool_cons, ih]; omega

private def stepInstr (ins : Instr) (v : ℕ) (S : List (List ℕ)) : FlatCfg :=
  let tag := ins.1.getD 0 0
  let k := ins.1.getD 1 0
  let nxt1 := ins.1.getD 2 0
  let nxt2 := ins.1.getD 3 0
  let tbl1 := ins.2.1
  let tbl2 := ins.2.2
  match tag with
  | 0 => (0, v, S)
  | 1 => (tbl1.getD v 0, v, S)
  | 2 => (nxt1, tbl1.getD v 0, S)
  | 3 => (if tbl1.getD v 0 = 0 then nxt2 else nxt1, v, S)
  | 4 => (nxt1, v, S.set k (tbl1.getD v 0 :: S.getD k []))
  | 5 =>
    let c := (S.getD k []).head?.getD 0
    (nxt1, (tbl2.getD v []).getD c 0, S)
  | _ + 6 =>
    let st := S.getD k []
    let c := st.head?.getD 0
    (nxt1, (tbl2.getD v []).getD c 0, S.set k st.tail)

private def stepFlat (prog : List Instr) (cfg : FlatCfg) : FlatCfg :=
  match cfg.1 with
  | 0 => cfg
  | l + 1 => stepInstr (prog.getD l defaultInstr) cfg.2.1 cfg.2.2

private lemma stepFlat_zero (prog : List Instr) (v : ℕ) (S : List (List ℕ)) :
    stepFlat prog (0, v, S) = (0, v, S) := rfl

private lemma stepFlat_zero_iter (prog : List Instr) (n v : ℕ) (S : List (List ℕ)) :
    (stepFlat prog)^[n] (0, v, S) = (0, v, S) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, stepFlat_zero, ih]

private lemma list_getD_set_ne {α : Type*} (l : List α) {k j : ℕ} (hkj : k ≠ j) (x d : α) :
    (l.set k x).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hkj]

private lemma stepInstr_stack_len_le (ins : Instr) (v : ℕ) (S : List (List ℕ)) (j : ℕ) :
    ((stepInstr ins v S).2.2.getD j []).length ≤ (S.getD j []).length + 1 := by
  rcases ins with ⟨hdr, tbl1, tbl2⟩
  dsimp only [stepInstr]
  generalize hdr.getD 0 0 = tag
  generalize hdr.getD 1 0 = k
  match tag with
  | 0 | 1 | 2 | 3 | 5 => simp
  | 4 =>
    dsimp only
    by_cases hkj : k = j
    · subst hkj
      by_cases hk : k < S.length
      · simp [List.getD_eq_getElem?_getD, hk]
      · simp [List.set_eq_of_length_le (Nat.le_of_not_lt hk)]
    · rw [list_getD_set_ne S hkj]; omega
  | n + 6 =>
    dsimp only
    by_cases hkj : k = j
    · subst hkj
      by_cases hk : k < S.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some,
          List.length_tail]
        omega
      · simp [List.set_eq_of_length_le (Nat.le_of_not_lt hk)]
    · rw [list_getD_set_ne S hkj]; omega

private lemma stepFlat_stack_len_le (prog : List Instr) (cfg : FlatCfg) (j : ℕ) :
    ((stepFlat prog cfg).2.2.getD j []).length ≤ (cfg.2.2.getD j []).length + 1 := by
  rcases cfg with ⟨l, v, S⟩
  cases l with
  | zero => simp [stepFlat]
  | succ l => exact stepInstr_stack_len_le _ v S j

private lemma stepFlat_iter_stack_len_le (prog : List Instr) (t : ℕ) (cfg : FlatCfg) (j : ℕ) :
    (((stepFlat prog)^[t] cfg).2.2.getD j []).length ≤ (cfg.2.2.getD j []).length + t := by
  induction t generalizing cfg with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (stepFlat prog cfg)
    have h2 := stepFlat_stack_len_le prog cfg j
    omega

private def initFlat (mc : MachineCode) (bits : List Bool) : FlatCfg :=
  (mcInitLbl mc, mcInitVar mc,
    (List.range (mcNumStacks mc)).map fun j =>
      if j = mcK0 mc then bits.map (fun b => bif b then mcInT mc else mcInF mc) else [])

private lemma initFlat_stack_len_le (mc : MachineCode) (bits : List Bool) (j : ℕ) :
    ((initFlat mc bits).2.2.getD j []).length ≤ bits.length := by
  simp only [initFlat, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hj : j < mcNumStacks mc
  · simp only [List.getElem?_range hj, Option.map_some, Option.getD_some]
    split_ifs <;> simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp

private def runFlat (mc : MachineCode) (bits : List Bool) : FlatCfg :=
  (stepFlat (mcProg mc))^[hornVal (mcTs mc) bits.length 0] (initFlat mc bits)

private def decodeTriples (outT : ℕ) (l : List ℕ) : List Bool :=
  (List.range (l.length / 3)).map fun j => decide (l.getD (3 * j + 1) 0 = outT)

private def decodeTriplesRec (outT : ℕ) : List ℕ → List Bool
  | _ :: b :: _ :: rest => decide (b = outT) :: decodeTriplesRec outT rest
  | _ => []

private lemma decodeTriplesRec_eq (outT : ℕ) :
    ∀ l : List ℕ, decodeTriplesRec outT l = decodeTriples outT l
  | [] => by simp [decodeTriplesRec, decodeTriples]
  | [_] => by simp [decodeTriplesRec, decodeTriples]
  | [_, _] => by simp [decodeTriplesRec, decodeTriples]
  | a :: b :: c :: rest => by
    have ih := decodeTriplesRec_eq outT rest
    simp only [decodeTriplesRec, ih, decodeTriples, List.length_cons]
    have hdiv : (rest.length + 1 + 1 + 1) / 3 = rest.length / 3 + 1 := by omega
    rw [hdiv, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1

private lemma decodeTriples_length_le (outT : ℕ) (l : List ℕ) :
    (decodeTriples outT l).length ≤ l.length := by
  simp only [decodeTriples, List.length_map, List.length_range]
  exact Nat.div_le_self _ _

private lemma decodeTriples_bitEncode {outF outT : ℕ} (hne : outF ≠ outT) (y : List Bool) :
    decodeTriples outT ((bitEncode y).map fun b => if b then outT else outF) = y := by
  rw [← decodeTriplesRec_eq]
  induction y with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_listBool_cons]
    simp only [List.map_cons, ↓reduceIte, Bool.false_eq_true, decodeTriplesRec, ih]
    cases b <;> simp [hne]

private def decodeMC (k : ℕ) : MachineCode := (Encodable.decode k).getD default
private def decodeVC (i : ℕ) : VerifierCode := (Encodable.decode i).getD default

private def F_core (mc : MachineCode) (x : List Bool) : List Bool :=
  let res := runFlat mc (bitEncode x)
  if res.1 = 0 then decodeTriples (mcOutT mc) (res.2.2.getD (mcK1 mc) []) else []

private def F_fn (p : ℕ × List Bool) : List Bool := F_core (decodeMC p.1) p.2

private def cF_core (mc : MachineCode) : ℕ :=
  (mcTs mc).sum * 3 ^ (mcTs mc).length + 3

private def dF_core (mc : MachineCode) : ℕ :=
  (mcTs mc).length + 1

private def cF_fn (k : ℕ) : ℕ := cF_core (decodeMC k)
private def dF_fn (k : ℕ) : ℕ := dF_core (decodeMC k)

private def R_core (ws : List ℕ) (mc : MachineCode) (p : List Bool × List Bool) : Bool :=
  decide (p.2.length ≤ hornVal ws p.1.length 0) &&
    (let res := runFlat mc (bitEncode p)
     decide (res.1 = 0) && decide ((res.2.2.getD (mcK1 mc) []).head? = some (mcOutT mc)))

private def R_fn (p : ℕ × (List Bool × List Bool)) : Bool :=
  let vc := decodeVC p.1
  R_core vc.1 vc.2 p.2

private def cR_fn (i : ℕ) : ℕ := (decodeVC i).1.sum
private def dR_fn (i : ℕ) : ℕ := (decodeVC i).1.length

private lemma F_core_length_le (mc : MachineCode) (x : List Bool) :
    (F_core mc x).length ≤ cF_core mc * (x.length + 1) ^ dF_core mc := by
  dsimp only [F_core, cF_core, dF_core]
  split_ifs with h0
  · have h1 := decodeTriples_length_le (mcOutT mc) ((runFlat mc (bitEncode x)).2.2.getD (mcK1 mc) [])
    have h2 := stepFlat_iter_stack_len_le (mcProg mc) (hornVal (mcTs mc) (bitEncode x).length 0)
      (initFlat mc (bitEncode x)) (mcK1 mc)
    have h3 := initFlat_stack_len_le mc (bitEncode x) (mcK1 mc)
    have h4 := hornVal_zero_le (mcTs mc) (bitEncode x).length
    have hlen : (bitEncode x).length = 3 * x.length := length_bitEncode_listBool x
    rw [hlen] at h3 h4
    have hpow1 : (3 * x.length + 1) ^ (mcTs mc).length ≤
        3 ^ (mcTs mc).length * (x.length + 1) ^ (mcTs mc).length := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have hpow2 : (x.length + 1) ^ (mcTs mc).length ≤ (x.length + 1) ^ ((mcTs mc).length + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hpow3 : x.length + 1 ≤ (x.length + 1) ^ ((mcTs mc).length + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) (x.length + 1)
    have hT : hornVal (mcTs mc) (3 * x.length) 0 ≤
        (mcTs mc).sum * 3 ^ (mcTs mc).length * (x.length + 1) ^ ((mcTs mc).length + 1) := by
      calc
        hornVal (mcTs mc) (3 * x.length) 0 ≤ (mcTs mc).sum * (3 * x.length + 1) ^ (mcTs mc).length := h4
        _ ≤ (mcTs mc).sum * (3 ^ (mcTs mc).length * (x.length + 1) ^ (mcTs mc).length) :=
          Nat.mul_le_mul_left _ hpow1
        _ = (mcTs mc).sum * 3 ^ (mcTs mc).length * (x.length + 1) ^ (mcTs mc).length := by ring
        _ ≤ (mcTs mc).sum * 3 ^ (mcTs mc).length * (x.length + 1) ^ ((mcTs mc).length + 1) :=
          Nat.mul_le_mul_left _ hpow2
    have hsum : 3 * x.length ≤ 3 * (x.length + 1) ^ ((mcTs mc).length + 1) := by omega
    have hrun_len : ((runFlat mc (bitEncode x)).2.2.getD (mcK1 mc) []).length ≤
        3 * x.length + hornVal (mcTs mc) (3 * x.length) 0 := by
      unfold runFlat
      rw [hlen] at h2 ⊢
      omega
    calc
      (decodeTriples (mcOutT mc) ((runFlat mc (bitEncode x)).2.2.getD (mcK1 mc) [])).length
          ≤ ((runFlat mc (bitEncode x)).2.2.getD (mcK1 mc) []).length := h1
      _ ≤ 3 * x.length + hornVal (mcTs mc) (3 * x.length) 0 := hrun_len
      _ ≤ 3 * (x.length + 1) ^ ((mcTs mc).length + 1) +
          (mcTs mc).sum * 3 ^ (mcTs mc).length * (x.length + 1) ^ ((mcTs mc).length + 1) :=
        Nat.add_le_add hsum hT
      _ = ((mcTs mc).sum * 3 ^ (mcTs mc).length + 3) * (x.length + 1) ^ ((mcTs mc).length + 1) := by
        ring
  · simp

private lemma F_fn_length_le (k : ℕ) (x : List Bool) :
    (F_fn (k, x)).length ≤ cF_fn k * (x.length + 1) ^ dF_fn k :=
  F_core_length_le (decodeMC k) x

/- #### `Primrec` proofs for `F_fn`, `cF_fn`, `dF_fn`, `R_fn`, `cR_fn`, `dR_fn` -/

private lemma primrec_nat_beq : Primrec₂ (fun a b : ℕ => decide (a = b)) := by
  have hdiff : Primrec (fun p : ℕ × ℕ => (p.1 - p.2) + (p.2 - p.1)) :=
    Primrec.nat_add.comp Primrec.nat_sub (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
  refine (Primrec.nat_casesOn hdiff (Primrec.const true) (Primrec.const false).to₂).of_eq ?_
  rintro ⟨a, b⟩
  rcases h : (a - b) + (b - a) with _ | k
  · have hab : a = b := by omega
    simp [hab]
  · have hne : a ≠ b := by omega
    simp [hne]

private lemma primrec_nat_ble : Primrec₂ (fun a b : ℕ => decide (a ≤ b)) := by
  refine (Primrec.nat_casesOn Primrec.nat_sub (Primrec.const true) (Primrec.const false).to₂).of_eq ?_
  rintro ⟨a, b⟩
  rcases e : a - b with _ | n
  · simp [Nat.sub_eq_zero_iff_le.1 e]
  · simp [e, not_le.2 (Nat.lt_of_sub_eq_succ e)]

private lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma primrec_and {α : Type*} [Primcodable α] {c₁ c₂ : α → Bool}
    (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) : Primrec (fun a => c₁ a && c₂ a) := by
  refine (Primrec.cond hc₁ hc₂ (Primrec.const false)).of_eq ?_
  intro a; cases c₁ a <;> rfl

private lemma primrec_delimit : Primrec delimit := by
  have hfm : Primrec (fun l : List Bool => l.flatMap (fun b => [true, b]) ++ [false]) :=
    Primrec.list_append.comp
      (Primrec.list_flatMap Primrec.id
        ((Primrec.list_cons.comp (Primrec.const true)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂))
      (Primrec.const [false])
  refine hfm.of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons b t ih => simp [delimit, ← ih]

private lemma primrec_bitEncode_listBool : Primrec (bitEncode : List Bool → List Bool) := by
  have hfm : Primrec (fun l : List Bool => l.flatMap (fun b => [true, b, false])) :=
    Primrec.list_flatMap Primrec.id
      ((Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [false]))).to₂)
  refine hfm.of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons b t ih => simp [bitEncode_listBool_cons, ih]

private lemma primrec_bitEncode_pair : Primrec (bitEncode : List Bool × List Bool → List Bool) :=
  Primrec.list_append.comp
    (primrec_delimit.comp (primrec_bitEncode_listBool.comp Primrec.fst))
    (primrec_bitEncode_listBool.comp Primrec.snd)

private lemma primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + p.2) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have h : Primrec (fun l : List ℕ => l.foldl (fun a b => a + b) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0) hstep
  refine h.of_eq ?_
  intro l
  simp [List.sum_eq_foldl]

private lemma primrec_hornVal : Primrec (fun p : List ℕ × ℕ => hornVal p.1 p.2 0) := by
  have hstep : Primrec₂ (fun (p : List ℕ × ℕ) (q : ℕ × ℕ) => q.1 * p.2 + q.2) :=
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldl (Primrec.fst : Primrec (fun p : List ℕ × ℕ => p.1)) (Primrec.const 0) hstep

private lemma primrec_stepInstr :
    Primrec (fun p : Instr × ℕ × List (List ℕ) => stepInstr p.1 p.2.1 p.2.2) := by
  have hhdr : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have htag : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.1.1.getD 0 0) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 0)
  have hk : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.1.1.getD 1 0) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 1)
  have hnxt1 : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.1.1.getD 2 0) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 2)
  have hnxt2 : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.1.1.getD 3 0) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 3)
  have htbl1 : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have htbl2 : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hS : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have ht1v : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.1.2.1.getD p.2.1 0) :=
    (Primrec.list_getD 0).comp htbl1 hv
  have hSk : Primrec (fun p : Instr × ℕ × List (List ℕ) => p.2.2.getD (p.1.1.getD 1 0) []) :=
    (Primrec.list_getD []).comp hS hk
  have htop : Primrec (fun p : Instr × ℕ × List (List ℕ) =>
      (p.2.2.getD (p.1.1.getD 1 0) []).head?.getD 0) :=
    Primrec.option_getD.comp (Primrec.list_head?.comp hSk) (Primrec.const 0)
  have ht2vc : Primrec (fun p : Instr × ℕ × List (List ℕ) =>
      (p.1.2.2.getD p.2.1 []).getD ((p.2.2.getD (p.1.1.getD 1 0) []).head?.getD 0) 0) :=
    (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp htbl2 hv) htop
  have h0 : Primrec (fun p : Instr × ℕ × List (List ℕ) => (0, p.2.1, p.2.2)) :=
    Primrec.pair (Primrec.const 0) (Primrec.pair hv hS)
  have h1 : Primrec (fun p : Instr × ℕ × List (List ℕ) => (p.1.2.1.getD p.2.1 0, p.2.1, p.2.2)) :=
    Primrec.pair ht1v (Primrec.pair hv hS)
  have h2 : Primrec (fun p : Instr × ℕ × List (List ℕ) => (p.1.1.getD 2 0, p.1.2.1.getD p.2.1 0, p.2.2)) :=
    Primrec.pair hnxt1 (Primrec.pair ht1v hS)
  have h3 : Primrec (fun p : Instr × ℕ × List (List ℕ) =>
      (bif decide (p.1.2.1.getD p.2.1 0 = 0) then p.1.1.getD 3 0 else p.1.1.getD 2 0, p.2.1, p.2.2)) :=
    Primrec.pair (Primrec.cond (primrec_nat_beq.comp ht1v (Primrec.const 0)) hnxt2 hnxt1) (Primrec.pair hv hS)
  have h4 : Primrec (fun p : Instr × ℕ × List (List ℕ) =>
      (p.1.1.getD 2 0, p.2.1, p.2.2.set (p.1.1.getD 1 0) (p.1.2.1.getD p.2.1 0 :: p.2.2.getD (p.1.1.getD 1 0) []))) :=
    Primrec.pair hnxt1 (Primrec.pair hv
      (Primrec.list_set.comp hS (Primrec.pair hk (Primrec.list_cons.comp ht1v hSk))))
  have h5 : Primrec (fun p : Instr × ℕ × List (List ℕ) =>
      (p.1.1.getD 2 0, (p.1.2.2.getD p.2.1 []).getD ((p.2.2.getD (p.1.1.getD 1 0) []).head?.getD 0) 0, p.2.2)) :=
    Primrec.pair hnxt1 (Primrec.pair ht2vc hS)
  have h6 : Primrec (fun p : Instr × ℕ × List (List ℕ) =>
      (p.1.1.getD 2 0, (p.1.2.2.getD p.2.1 []).getD ((p.2.2.getD (p.1.1.getD 1 0) []).head?.getD 0) 0,
        p.2.2.set (p.1.1.getD 1 0) (p.2.2.getD (p.1.1.getD 1 0) []).tail)) :=
    Primrec.pair hnxt1 (Primrec.pair ht2vc
      (Primrec.list_set.comp hS (Primrec.pair hk (Primrec.list_tail.comp hSk))))
  have h56 := Primrec.cond (primrec_nat_beq.comp htag (Primrec.const 5)) h5 h6
  have h46 := Primrec.cond (primrec_nat_beq.comp htag (Primrec.const 4)) h4 h56
  have h36 := Primrec.cond (primrec_nat_beq.comp htag (Primrec.const 3)) h3 h46
  have h26 := Primrec.cond (primrec_nat_beq.comp htag (Primrec.const 2)) h2 h36
  have h16 := Primrec.cond (primrec_nat_beq.comp htag (Primrec.const 1)) h1 h26
  have h06 := Primrec.cond (primrec_nat_beq.comp htag (Primrec.const 0)) h0 h16
  refine h06.of_eq ?_
  rintro ⟨⟨hdr, t1, t2⟩, v, S⟩
  dsimp only [stepInstr]
  generalize hdr.getD 0 0 = tag
  match tag with
  | 0 | 1 | 2 | 4 | 5 => rfl
  | 3 =>
    by_cases hz : t1.getD v 0 = 0 <;> simp
  | n + 6 =>
    have hne : ∀ m < 6, n + 6 ≠ m := fun m hm => by omega
    simp [hne 1 (by omega), hne 2 (by omega), hne 3 (by omega), hne 4 (by omega), hne 5 (by omega)]

private lemma primrec_stepFlat : Primrec₂ stepFlat := by
  have hins : Primrec (fun p : (List Instr × FlatCfg) × ℕ => p.1.1.getD p.2 defaultInstr) :=
    (Primrec.list_getD defaultInstr).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hvS : Primrec (fun p : (List Instr × FlatCfg) × ℕ => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hsucc : Primrec₂ (fun (p : List Instr × FlatCfg) (l : ℕ) =>
      stepInstr (p.1.getD l defaultInstr) p.2.2.1 p.2.2.2) :=
    (primrec_stepInstr.comp (Primrec.pair hins hvS)).to₂
  have hcases := Primrec.nat_casesOn
    (Primrec.fst.comp (Primrec.snd : Primrec (fun p : List Instr × FlatCfg => p.2)))
    (Primrec.snd : Primrec (fun p : List Instr × FlatCfg => p.2))
    hsucc
  refine hcases.of_eq ?_
  rintro ⟨prog, l, v, S⟩
  cases l <;> rfl

private lemma primrec_initFlat : Primrec₂ initFlat := by
  have hhdr : Primrec (fun p : MachineCode × List Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have hnum : Primrec (fun p : MachineCode × List Bool => mcNumStacks p.1) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 0)
  have hk0 : Primrec (fun p : MachineCode × List Bool => mcK0 p.1) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 1)
  have hl0 : Primrec (fun p : MachineCode × List Bool => mcInitLbl p.1) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 3)
  have hv0 : Primrec (fun p : MachineCode × List Bool => mcInitVar p.1) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 4)
  have hinF : Primrec (fun p : MachineCode × List Bool => mcInF p.1) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 5)
  have hinT : Primrec (fun p : MachineCode × List Bool => mcInT p.1) :=
    (Primrec.list_getD 0).comp hhdr (Primrec.const 6)
  have hencBits : Primrec (fun p : MachineCode × List Bool =>
      p.2.map fun b => bif b then mcInT p.1 else mcInF p.1) :=
    Primrec.list_map Primrec.snd
      (Primrec.cond Primrec.snd (hinT.comp Primrec.fst) (hinF.comp Primrec.fst)).to₂
  have hstks : Primrec (fun p : MachineCode × List Bool =>
      (List.range (mcNumStacks p.1)).map fun j =>
        bif decide (j = mcK0 p.1) then p.2.map (fun b => bif b then mcInT p.1 else mcInF p.1) else []) :=
    Primrec.list_map (Primrec.list_range.comp hnum)
      (Primrec.cond (primrec_nat_beq.comp Primrec.snd (hk0.comp Primrec.fst))
        (hencBits.comp Primrec.fst) (Primrec.const [])).to₂
  refine (Primrec.pair hl0 (Primrec.pair hv0 hstks)).of_eq ?_
  rintro ⟨mc, bits⟩
  simp only [initFlat, Prod.mk.injEq, true_and]
  apply List.map_congr_left
  intro j _
  by_cases h : j = mcK0 mc <;> simp [h]

private lemma primrec_runFlat : Primrec₂ runFlat := by
  have hT : Primrec (fun p : MachineCode × List Bool => hornVal (mcTs p.1) p.2.length 0) :=
    primrec_hornVal.comp
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_length.comp Primrec.snd))
  have hprog : Primrec (fun q : (MachineCode × List Bool) × FlatCfg => mcProg q.1.1) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hstep : Primrec₂ (fun (p : MachineCode × List Bool) (cfg : FlatCfg) => stepFlat (mcProg p.1) cfg) :=
    (primrec_stepFlat.comp hprog Primrec.snd).to₂
  exact Primrec.nat_iterate hT primrec_initFlat hstep

private lemma primrec_decodeTriples : Primrec₂ decodeTriples := by
  have hlen : Primrec (fun p : ℕ × List ℕ => p.2.length / 3) :=
    Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 3)
  refine Primrec.list_map (Primrec.list_range.comp hlen) ?_
  have hidx : Primrec (fun q : (ℕ × List ℕ) × ℕ => 3 * q.2 + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd) (Primrec.const 1)
  have hget : Primrec (fun q : (ℕ × List ℕ) × ℕ => q.1.2.getD (3 * q.2 + 1) 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) hidx
  exact (primrec_nat_beq.comp hget (Primrec.fst.comp Primrec.fst)).to₂

private lemma primrec_decodeMC : Primrec decodeMC :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const default)

private lemma primrec_decodeVC : Primrec decodeVC :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const default)

private lemma computable_cF : Computable cF_fn := by
  refine Primrec.to_comp ?_
  have hts : Primrec (fun k : ℕ => mcTs (decodeMC k)) :=
    Primrec.fst.comp (Primrec.snd.comp primrec_decodeMC)
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (primrec_list_sum.comp hts)
      (primrec_nat_pow.comp (Primrec.const 3) (Primrec.list_length.comp hts)))
    (Primrec.const 3)

private lemma computable_dF : Computable dF_fn := by
  refine Primrec.to_comp ?_
  exact Primrec.succ.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp primrec_decodeMC)))

private lemma computable_F : Computable F_fn := by
  refine Primrec.to_comp ?_
  have hmc : Primrec (fun p : ℕ × List Bool => decodeMC p.1) := primrec_decodeMC.comp Primrec.fst
  have hbits : Primrec (fun p : ℕ × List Bool => bitEncode p.2) :=
    primrec_bitEncode_listBool.comp Primrec.snd
  have hres : Primrec (fun p : ℕ × List Bool => runFlat (decodeMC p.1) (bitEncode p.2)) :=
    primrec_runFlat.comp hmc hbits
  have hk1 : Primrec (fun p : ℕ × List Bool => mcK1 (decodeMC p.1)) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp hmc) (Primrec.const 2)
  have houtT : Primrec (fun p : ℕ × List Bool => mcOutT (decodeMC p.1)) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp hmc) (Primrec.const 7)
  have hstk : Primrec (fun p : ℕ × List Bool =>
      (runFlat (decodeMC p.1) (bitEncode p.2)).2.2.getD (mcK1 (decodeMC p.1)) []) :=
    (Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp hres)) hk1
  have hdec : Primrec (fun p : ℕ × List Bool =>
      decodeTriples (mcOutT (decodeMC p.1)) ((runFlat (decodeMC p.1) (bitEncode p.2)).2.2.getD (mcK1 (decodeMC p.1)) [])) :=
    primrec_decodeTriples.comp houtT hstk
  refine (Primrec.cond (primrec_nat_beq.comp (Primrec.fst.comp hres) (Primrec.const 0))
    hdec (Primrec.const [])).of_eq ?_
  intro p
  dsimp only [F_fn, F_core]
  by_cases h : (runFlat (decodeMC p.1) (bitEncode p.2)).1 = 0 <;> simp [h]

private lemma computable_cR : Computable cR_fn :=
  (primrec_list_sum.comp (Primrec.fst.comp primrec_decodeVC)).to_comp

private lemma computable_dR : Computable dR_fn :=
  (Primrec.list_length.comp (Primrec.fst.comp primrec_decodeVC)).to_comp

private lemma computable_R : Computable R_fn := by
  refine Primrec.to_comp ?_
  have hvc : Primrec (fun p : ℕ × (List Bool × List Bool) => decodeVC p.1) :=
    primrec_decodeVC.comp Primrec.fst
  have hws : Primrec (fun p : ℕ × (List Bool × List Bool) => (decodeVC p.1).1) :=
    Primrec.fst.comp hvc
  have hmc : Primrec (fun p : ℕ × (List Bool × List Bool) => (decodeVC p.1).2) :=
    Primrec.snd.comp hvc
  have hxlen : Primrec (fun p : ℕ × (List Bool × List Bool) => p.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hwlen : Primrec (fun p : ℕ × (List Bool × List Bool) => p.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have hbound : Primrec (fun p : ℕ × (List Bool × List Bool) =>
      decide (p.2.2.length ≤ hornVal (decodeVC p.1).1 p.2.1.length 0)) :=
    primrec_nat_ble.comp hwlen (primrec_hornVal.comp (Primrec.pair hws hxlen))
  have hbits : Primrec (fun p : ℕ × (List Bool × List Bool) => bitEncode p.2) :=
    primrec_bitEncode_pair.comp Primrec.snd
  have hres : Primrec (fun p : ℕ × (List Bool × List Bool) => runFlat (decodeVC p.1).2 (bitEncode p.2)) :=
    primrec_runFlat.comp hmc hbits
  have hk1 : Primrec (fun p : ℕ × (List Bool × List Bool) => mcK1 (decodeVC p.1).2) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp hmc) (Primrec.const 2)
  have houtT : Primrec (fun p : ℕ × (List Bool × List Bool) => mcOutT (decodeVC p.1).2) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp hmc) (Primrec.const 7)
  have hstk : Primrec (fun p : ℕ × (List Bool × List Bool) =>
      (runFlat (decodeVC p.1).2 (bitEncode p.2)).2.2.getD (mcK1 (decodeVC p.1).2) []) :=
    (Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp hres)) hk1
  have hheadEq : Primrec (fun p : ℕ × (List Bool × List Bool) =>
      decide (((runFlat (decodeVC p.1).2 (bitEncode p.2)).2.2.getD (mcK1 (decodeVC p.1).2) []).head? =
        some (mcOutT (decodeVC p.1).2))) := by
    refine (Primrec.option_casesOn (Primrec.list_head?.comp hstk) (Primrec.const false)
      (primrec_nat_beq.comp Primrec.snd (houtT.comp Primrec.fst)).to₂).of_eq ?_
    intro p
    cases ((runFlat (decodeVC p.1).2 (bitEncode p.2)).2.2.getD (mcK1 (decodeVC p.1).2) []).head? <;> simp
  exact primrec_and hbound (primrec_and (primrec_nat_beq.comp (Primrec.fst.comp hres) (Primrec.const 0)) hheadEq)

end FlatModel

/- ### Section 2: Compiling Arbitrary `FinTM2` to `MachineCode` (Completeness) -/

section CompileTM2

private def posOf {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = a then 0 else posOf a xs + 1

private lemma posOf_lt_length {α : Type*} [DecidableEq α] {l : List α} {a : α} (ha : a ∈ l) :
    posOf a l < l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [posOf, List.length_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa)))

private lemma getElem?_posOf {α : Type*} [DecidableEq α] {l : List α} {a : α} (ha : a ∈ l) :
    l[posOf a l]? = some a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [posOf]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp only [hxa, ↓reduceIte, List.getElem?_cons_succ]
      exact ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))

private lemma posOf_inj {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (h : posOf a l = posOf b l) : a = b := by
  have h1 := getElem?_posOf ha
  have h2 := getElem?_posOf hb
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

private lemma getD_map_posOf {α β : Type*} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∈ l) (f : α → β) (d : β) :
    (l.map f).getD (posOf a l) d = f a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_posOf ha]
  rfl

private lemma list_set_map_posOf {α β : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) (F : α → β) (y : β) :
    (l.map F).set (posOf a l) y = l.map (Function.update F a y) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_map] at hj2
    by_cases hja : j = posOf a l
    · subst hja
      have hlj : l[posOf a l] = a := by
        have hget := getElem?_posOf ha
        rw [List.getElem?_eq_getElem hj2] at hget
        exact Option.some.inj hget
      simp [List.getElem_set_self, hlj]
    · have hne : l[j] ≠ a := by
        intro heq
        have h1 : some l[j] = some a := by rw [heq]
        have h2 : l[posOf a l]? = some a := getElem?_posOf ha
        have hlt : posOf a l < l.length := posOf_lt_length ha
        rw [List.getElem?_eq_getElem hlt] at h2
        have hlj : l[j] = l[posOf a l] := Option.some.inj (h1.trans h2.symm)
        exact hja ((List.Nodup.getElem_inj_iff hnd).mp hlj)
      rw [List.getElem_set_ne (Ne.symm hja)]
      simp [hne]

private noncomputable def coeffs (p : Polynomial ℕ) : List ℕ :=
  (List.range (p.natDegree + 1)).reverse.map p.coeff

private lemma hornVal_range (f : ℕ → ℕ) (b D : ℕ) :
    hornVal ((List.range D).reverse.map f) b 0 = ∑ i ∈ Finset.range D, f i * b ^ i := by
  induction D with
  | zero => simp [hornVal]
  | succ D ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, Finset.sum_range_succ]
    have := hornVal_eq ((List.range D).reverse.map f) b (0 * b + f D)
    simp only [hornVal, List.foldl_cons, List.length_map, List.length_reverse,
      List.length_range] at this ih ⊢
    rw [this, ih]; ring

private lemma hornVal_coeffs (p : Polynomial ℕ) (b : ℕ) : hornVal (coeffs p) b 0 = p.eval b := by
  rw [coeffs, hornVal_range, Polynomial.eval_eq_sum_range]

open scoped Classical in
private noncomputable def stmtPushed {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} [Fintype σ] (k : K) : TM2.Stmt Γ Λ σ → Finset (Γ k)
  | .push k' f q =>
    (if h : k' = k then Finset.univ.image (fun s : σ => h ▸ f s) else ∅) ∪ stmtPushed k q
  | .peek _ _ q => stmtPushed k q
  | .pop _ _ q => stmtPushed k q
  | .load _ q => stmtPushed k q
  | .branch _ q₁ q₂ => stmtPushed k q₁ ∪ stmtPushed k q₂
  | .goto _ => ∅
  | .halt => ∅

open scoped Classical in
private lemma stepAux_preserves {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} [Fintype σ] (A : ∀ k, Finset (Γ k)) (q : TM2.Stmt Γ Λ σ) :
    (∀ k, stmtPushed k q ⊆ A k) →
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      (∀ k, ∀ a ∈ S k, a ∈ A k) →
      ∀ k, ∀ a ∈ (TM2.stepAux q v S).stk k, a ∈ A k := by
  induction q with
  | goto f => intro _ _ _ hS; exact hS
  | halt => intro _ _ _ hS; exact hS
  | load a q ih => intro hsub v S hS; exact ih hsub (a v) S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hsub v S hS
    simp only [TM2.stepAux]
    cases f v with
    | false => exact ih₂ (fun k => Finset.subset_union_right.trans (hsub k)) v S hS
    | true => exact ih₁ (fun k => Finset.subset_union_left.trans (hsub k)) v S hS
  | push k₀ f q ih =>
    intro hsub v S hS
    simp only [TM2.stepAux]
    refine ih (fun k => Finset.subset_union_right.trans (hsub k)) v
      (Function.update S k₀ (f v :: S k₀)) (fun k a ha => ?_)
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self, List.mem_cons] at ha
      rcases ha with rfl | ha
      · apply hsub k; simp [stmtPushed]
      · exact hS k a ha
    · simp only [Function.update_of_ne hk] at ha
      exact hS k a ha
  | peek k₀ f q ih => intro hsub v S hS; exact ih hsub (f v (S k₀).head?) S hS
  | pop k₀ f q ih =>
    intro hsub v S hS
    simp only [TM2.stepAux]
    refine ih hsub (f v (S k₀).head?) (Function.update S k₀ (S k₀).tail) (fun k a ha => ?_)
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self] at ha
      exact hS k a (List.mem_of_mem_tail ha)
    · simp only [Function.update_of_ne hk] at ha
      exact hS k a ha

private def stmtSize {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .halt => 1
  | .goto _ => 1
  | .load _ q => 1 + stmtSize q
  | .branch _ q₁ q₂ => 1 + stmtSize q₁ + stmtSize q₂
  | .push _ _ q => 1 + stmtSize q
  | .peek _ _ q => 1 + stmtSize q
  | .pop _ _ q => 1 + stmtSize q

private def stmtDepth {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .halt => 1
  | .goto _ => 1
  | .load _ q => 1 + stmtDepth q
  | .branch _ q₁ q₂ => 1 + max (stmtDepth q₁) (stmtDepth q₂)
  | .push _ _ q => 1 + stmtDepth q
  | .peek _ _ q => 1 + stmtDepth q
  | .pop _ _ q => 1 + stmtDepth q

open scoped Classical in
private noncomputable def flattenStmt {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (ks : List K) (lblStart : Λ → ℕ) (vs : List σ) (symList : ∀ k, List (Γ k))
    (base : ℕ) : TM2.Stmt Γ Λ σ → List Instr
  | .halt => [mkInstr 0 0 0 0 [] []]
  | .goto f => [mkInstr 1 0 0 0 (vs.map fun v => lblStart (f v)) []]
  | .load f q =>
      mkInstr 2 0 (base + 1) 0 (vs.map fun v => posOf (f v) vs) [] ::
        flattenStmt ks lblStart vs symList (base + 1) q
  | .branch f q₁ q₂ =>
      let c₁ := flattenStmt ks lblStart vs symList (base + 1) q₁
      let c₂ := flattenStmt ks lblStart vs symList (base + 1 + c₁.length) q₂
      mkInstr 3 0 (base + 1) (base + 1 + c₁.length)
        (vs.map fun v => if f v then 1 else 0) [] :: (c₁ ++ c₂)
  | .push k f q =>
      mkInstr 4 (posOf k ks) (base + 1) 0
        (vs.map fun v => posOf (f v) (symList k) + 1) [] ::
        flattenStmt ks lblStart vs symList (base + 1) q
  | .peek k f q =>
      mkInstr 5 (posOf k ks) (base + 1) 0 []
        (vs.map fun v => posOf (f v none) vs :: (symList k).map fun a => posOf (f v (some a)) vs) ::
        flattenStmt ks lblStart vs symList (base + 1) q
  | .pop k f q =>
      mkInstr 6 (posOf k ks) (base + 1) 0 []
        (vs.map fun v => posOf (f v none) vs :: (symList k).map fun a => posOf (f v (some a)) vs) ::
        flattenStmt ks lblStart vs symList (base + 1) q

open scoped Classical in
private lemma flattenStmt_length {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (ks : List K) (lblStart : Λ → ℕ) (vs : List σ) (symList : ∀ k, List (Γ k))
    (q : TM2.Stmt Γ Λ σ) :
    ∀ base, (flattenStmt ks lblStart vs symList base q).length = stmtSize q := by
  induction q with
  | halt => intro _; rfl
  | goto _ => intro _; rfl
  | load _ q ih => intro base; simp [flattenStmt, stmtSize, ih]; omega
  | branch _ q₁ q₂ ih₁ ih₂ =>
    intro base
    simp only [flattenStmt, List.length_cons, List.length_append, ih₁, ih₂, stmtSize]
    omega
  | push _ _ q ih => intro base; simp [flattenStmt, stmtSize, ih]; omega
  | peek _ _ q ih => intro base; simp [flattenStmt, stmtSize, ih]; omega
  | pop _ _ q ih => intro base; simp [flattenStmt, stmtSize, ih]; omega

private def ContainsAt (prog : List Instr) (idx : ℕ) (chunk : List Instr) : Prop :=
  ∀ j (hj : j < chunk.length), prog.getD (idx + j) defaultInstr = chunk[j]

private lemma containsAt_head {prog : List Instr} {idx : ℕ} {ins : Instr} {rest : List Instr}
    (h : ContainsAt prog idx (ins :: rest)) : prog.getD idx defaultInstr = ins := by
  simpa using h 0 (Nat.zero_lt_succ _)

private lemma containsAt_tail {prog : List Instr} {idx : ℕ} {ins : Instr} {rest : List Instr}
    (h : ContainsAt prog idx (ins :: rest)) : ContainsAt prog (idx + 1) rest := by
  intro j hj
  have h1 := h (j + 1) (Nat.succ_lt_succ hj)
  have heq : idx + (j + 1) = idx + 1 + j := by omega
  rw [heq] at h1
  simpa using h1

private lemma containsAt_append_left {prog : List Instr} {idx : ℕ} {c₁ c₂ : List Instr}
    (h : ContainsAt prog idx (c₁ ++ c₂)) : ContainsAt prog idx c₁ := by
  intro j hj
  have h1 := h j (Nat.lt_of_lt_of_le hj (by simp))
  simpa [List.getElem_append_left hj] using h1

private lemma containsAt_append_right {prog : List Instr} {idx : ℕ} {c₁ c₂ : List Instr}
    (h : ContainsAt prog idx (c₁ ++ c₂)) : ContainsAt prog (idx + c₁.length) c₂ := by
  intro j hj
  have h1 := h (c₁.length + j) (by simp; omega)
  have heq : idx + (c₁.length + j) = idx + c₁.length + j := by omega
  rw [heq] at h1
  simpa [List.getElem_append_right (Nat.le_add_right c₁.length j)] using h1

private lemma containsAt_self_left (c₁ c₂ : List Instr) : ContainsAt (c₁ ++ c₂) 0 c₁ := by
  intro j hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, hj]

private lemma containsAt_shift_append (pref prog chunk : List Instr) (idx : ℕ)
    (h : ContainsAt prog idx chunk) : ContainsAt (pref ++ prog) (pref.length + idx) chunk := by
  intro j hj
  have h1 := h j hj
  rw [List.getD_eq_getElem?_getD] at h1 ⊢
  have heq : pref.length + idx + j = pref.length + (idx + j) := by omega
  rw [heq, List.getElem?_append_right (Nat.le_add_right pref.length _)]
  simpa using h1

open scoped Classical in
private lemma flattenStmt_sim {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} [Fintype σ]
    (ks : List K) (hks_nd : ks.Nodup) (hks_mem : ∀ k, k ∈ ks)
    (lblStart : Λ → ℕ)
    (vs : List σ) (hvs_mem : ∀ v, v ∈ vs)
    (symFinset : ∀ k, Finset (Γ k))
    (symList : ∀ k, List (Γ k)) (hsym_iff : ∀ k a, a ∈ symList k ↔ a ∈ symFinset k)
    (prog : List Instr) (q : TM2.Stmt Γ Λ σ) :
    ∀ (base : ℕ), 1 ≤ base →
      ContainsAt prog (base - 1) (flattenStmt ks lblStart vs symList base q) →
      (∀ k, stmtPushed k q ⊆ symFinset k) →
      ∀ (v : σ) (S : ∀ k, List (Γ k)),
        (∀ k, ∀ a ∈ S k, a ∈ symList k) →
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ stmtDepth q ∧
          let res := TM2.stepAux q v S
          (stepFlat prog)^[d]
              (base, posOf v vs, ks.map (fun k => (S k).map (fun a => posOf a (symList k) + 1))) =
            (res.l.elim 0 lblStart,
             posOf res.var vs,
             ks.map (fun k => (res.stk k).map (fun a => posOf a (symList k) + 1))) := by
  induction q with
  | halt =>
    intro base hbase hcat _ v S _
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hbase
    have hget := containsAt_head hcat
    simp only [Nat.add_sub_cancel] at hget
    simp only [Function.iterate_one, stepFlat, hget, mkInstr, stepInstr, List.getD_cons_zero,
      TM2.stepAux, Option.elim]
  | goto f =>
    intro base hbase hcat _ v S _
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hbase
    have hget := containsAt_head hcat
    simp only [Nat.add_sub_cancel] at hget
    simp only [Function.iterate_one, stepFlat, hget, mkInstr, stepInstr, List.getD_cons_zero,
      TM2.stepAux, Option.elim, getD_map_posOf (hvs_mem v)]
  | load f q ih =>
    intro base hbase hcat hpush v S hS
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hbase
    have hget := containsAt_head hcat
    have htail := containsAt_tail hcat
    simp only [Nat.add_sub_cancel] at hget htail
    have hstep1 : stepFlat prog
        (b + 1, posOf v vs, ks.map (fun k => (S k).map (fun a => posOf a (symList k) + 1))) =
        (b + 1 + 1, posOf (f v) vs, ks.map (fun k => (S k).map (fun a => posOf a (symList k) + 1))) := by
      simp only [stepFlat, hget, mkInstr, stepInstr, List.getD_cons_zero, List.getD_cons_succ,
        getD_map_posOf (hvs_mem v)]
    obtain ⟨d, hd1, hd2, hsim⟩ := ih (b + 1 + 1) (by omega) (by simpa using htail) hpush (f v) S hS
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, hstep1]
    exact hsim
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro base hbase hcat hpush v S hS
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hbase
    have hget := containsAt_head hcat
    have htail := containsAt_tail hcat
    simp only [Nat.add_sub_cancel] at hget htail
    have hcat1 := containsAt_append_left htail
    have hcat2 := containsAt_append_right htail
    cases hfv : f v with
    | true =>
      have hstep1 : stepFlat prog
          (b + 1, posOf v vs, ks.map (fun k => (S k).map (fun a => posOf a (symList k) + 1))) =
          (b + 1 + 1, posOf v vs, ks.map (fun k => (S k).map (fun a => posOf a (symList k) + 1))) := by
        simp only [stepFlat, hget, mkInstr, stepInstr, List.getD_cons_zero, List.getD_cons_succ,
          getD_map_posOf (hvs_mem v), hfv, ↓reduceIte, one_ne_zero]
      obtain ⟨d, hd1, hd2, hsim⟩ := ih₁ (b + 1 + 1) (by omega) (by simpa using hcat1)
        (fun k => Finset.subset_union_left.trans (hpush k)) v S hS
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply, hstep1]
      simpa [TM2.stepAux, hfv] using hsim
    | false =>
      set c₁ := flattenStmt ks lblStart vs symList (b + 1 + 1) q₁
      have hstep1 : stepFlat prog
          (b + 1, posOf v vs, ks.map (fun k => (S k).map (fun a => posOf a (symList k) + 1))) =
          (b + 1 + 1 + c₁.length, posOf v vs, ks.map (fun k => (S k).map (fun a => posOf a (symList k) + 1))) := by
        simp only [stepFlat, hget, mkInstr, stepInstr, List.getD_cons_zero, List.getD_cons_succ,
          getD_map_posOf (hvs_mem v), hfv, Bool.false_eq_true, ↓reduceIte, c₁]
      have hcat2' : ContainsAt prog (b + 1 + 1 + c₁.length - 1)
          (flattenStmt ks lblStart vs symList (b + 1 + 1 + c₁.length) q₂) := by
        have heq : b + 1 + 1 + c₁.length - 1 = b + 1 + c₁.length := by omega
        rw [heq]; exact hcat2
      obtain ⟨d, hd1, hd2, hsim⟩ := ih₂ (b + 1 + 1 + c₁.length) (by omega) hcat2'
        (fun k => Finset.subset_union_right.trans (hpush k)) v S hS
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply, hstep1]
      simpa [TM2.stepAux, hfv] using hsim
  | push k f q ih =>
    intro base hbase hcat hpush v S hS
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hbase
    have hget := containsAt_head hcat
    have htail := containsAt_tail hcat
    simp only [Nat.add_sub_cancel] at hget htail
    have hset :
        (ks.map (fun k' => (S k').map (fun a => posOf a (symList k') + 1))).set (posOf k ks)
          ((posOf (f v) (symList k) + 1) :: (S k).map (fun a => posOf a (symList k) + 1)) =
        ks.map (fun k' => (Function.update S k (f v :: S k) k').map
          (fun a => posOf a (symList k') + 1)) := by
      rw [list_set_map_posOf hks_nd (hks_mem k)]
      apply List.map_congr_left
      intro k' _
      by_cases hk : k' = k
      · subst hk; simp
      · simp [hk]
    have hstep1 : stepFlat prog
        (b + 1, posOf v vs, ks.map (fun k' => (S k').map (fun a => posOf a (symList k') + 1))) =
        (b + 1 + 1, posOf v vs,
          ks.map (fun k' => (Function.update S k (f v :: S k) k').map (fun a => posOf a (symList k') + 1))) := by
      simp only [stepFlat, hget, mkInstr, stepInstr, List.getD_cons_zero, List.getD_cons_succ,
        getD_map_posOf (hvs_mem v), getD_map_posOf (hks_mem k)]
      rw [hset]
    have hS' : ∀ k', ∀ a ∈ Function.update S k (f v :: S k) k', a ∈ symList k' := by
      intro k' a ha
      by_cases hk : k' = k
      · subst hk
        simp only [Function.update_self, List.mem_cons] at ha
        rcases ha with rfl | ha
        · rw [hsym_iff]; apply hpush k'; simp [stmtPushed]
        · exact hS k' a ha
      · simp only [Function.update_of_ne hk] at ha; exact hS k' a ha
    obtain ⟨d, hd1, hd2, hsim⟩ := ih (b + 1 + 1) (by omega) (by simpa using htail)
      (fun k' => Finset.subset_union_right.trans (hpush k')) v (Function.update S k (f v :: S k)) hS'
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, hstep1]
    exact hsim
  | peek k f q ih =>
    intro base hbase hcat hpush v S hS
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hbase
    have hget := containsAt_head hcat
    have htail := containsAt_tail hcat
    simp only [Nat.add_sub_cancel] at hget htail
    have hlookup :
        (posOf (f v none) vs :: (symList k).map (fun a => posOf (f v (some a)) vs)).getD
            (((S k).map (fun a => posOf a (symList k) + 1)).head?.getD 0) 0 =
          posOf (f v (S k).head?) vs := by
      cases hSk : S k with
      | nil => rfl
      | cons a tl =>
        have ha : a ∈ symList k := hS k a (by simp [hSk])
        simp only [List.map_cons, List.head?_cons, Option.getD_some, List.getD_cons_succ]
        exact getD_map_posOf ha (fun x => posOf (f v (some x)) vs) 0
    have hstep1 : stepFlat prog
        (b + 1, posOf v vs, ks.map (fun k' => (S k').map (fun a => posOf a (symList k') + 1))) =
        (b + 1 + 1, posOf (f v (S k).head?) vs,
          ks.map (fun k' => (S k').map (fun a => posOf a (symList k') + 1))) := by
      simp only [stepFlat, hget, mkInstr, stepInstr, List.getD_cons_zero, List.getD_cons_succ,
        getD_map_posOf (hks_mem k), getD_map_posOf (hvs_mem v), hlookup]
    obtain ⟨d, hd1, hd2, hsim⟩ := ih (b + 1 + 1) (by omega) (by simpa using htail) hpush (f v (S k).head?) S hS
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, hstep1]
    exact hsim
  | pop k f q ih =>
    intro base hbase hcat hpush v S hS
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hbase
    have hget := containsAt_head hcat
    have htail := containsAt_tail hcat
    simp only [Nat.add_sub_cancel] at hget htail
    have hlookup :
        (posOf (f v none) vs :: (symList k).map (fun a => posOf (f v (some a)) vs)).getD
            (((S k).map (fun a => posOf a (symList k) + 1)).head?.getD 0) 0 =
          posOf (f v (S k).head?) vs := by
      cases hSk : S k with
      | nil => rfl
      | cons a tl =>
        have ha : a ∈ symList k := hS k a (by simp [hSk])
        simp only [List.map_cons, List.head?_cons, Option.getD_some, List.getD_cons_succ]
        exact getD_map_posOf ha (fun x => posOf (f v (some x)) vs) 0
    have hset :
        (ks.map (fun k' => (S k').map (fun a => posOf a (symList k') + 1))).set (posOf k ks)
          ((S k).map (fun a => posOf a (symList k) + 1)).tail =
        ks.map (fun k' => (Function.update S k (S k).tail k').map
          (fun a => posOf a (symList k') + 1)) := by
      rw [list_set_map_posOf hks_nd (hks_mem k)]
      apply List.map_congr_left
      intro k' _
      by_cases hk : k' = k
      · subst hk; simp [List.map_tail]
      · simp [hk]
    have hstep1 : stepFlat prog
        (b + 1, posOf v vs, ks.map (fun k' => (S k').map (fun a => posOf a (symList k') + 1))) =
        (b + 1 + 1, posOf (f v (S k).head?) vs,
          ks.map (fun k' => (Function.update S k (S k).tail k').map (fun a => posOf a (symList k') + 1))) := by
      simp only [stepFlat, hget, mkInstr, stepInstr, List.getD_cons_zero, List.getD_cons_succ,
        getD_map_posOf (hks_mem k), getD_map_posOf (hvs_mem v), hlookup, hset]
    have hS' : ∀ k', ∀ a ∈ Function.update S k (S k).tail k', a ∈ symList k' := by
      intro k' a ha
      by_cases hk : k' = k
      · subst hk; simp only [Function.update_self] at ha; exact hS k' a (List.mem_of_mem_tail ha)
      · simp only [Function.update_of_ne hk] at ha; exact hS k' a ha
    obtain ⟨d, hd1, hd2, hsim⟩ := ih (b + 1 + 1) (by omega) (by simpa using htail) hpush
      (f v (S k).head?) (Function.update S k (S k).tail) hS'
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, hstep1]
    exact hsim

private def lblStartAux {K : Type*} {Γ : K → Type*} {Λ σ : Type*} [DecidableEq Λ]
    (m : Λ → TM2.Stmt Γ Λ σ) (base : ℕ) (l : Λ) : List Λ → ℕ
  | [] => base
  | x :: rest => if x = l then base else lblStartAux m (base + stmtSize (m x)) l rest

private lemma le_lblStartAux {K : Type*} {Γ : K → Type*} {Λ σ : Type*} [DecidableEq Λ]
    (m : Λ → TM2.Stmt Γ Λ σ) (l : Λ) :
    ∀ (ls : List Λ) (base : ℕ), base ≤ lblStartAux m base l ls
  | [], _ => le_rfl
  | x :: rest, base => by
    simp only [lblStartAux]
    split_ifs
    · exact le_rfl
    · exact le_trans (Nat.le_add_right _ _) (le_lblStartAux m l rest _)

open scoped Classical in
private noncomputable def buildProg {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (ks : List K) (lblStart : Λ → ℕ) (vs : List σ) (symList : ∀ k, List (Γ k))
    (m : Λ → TM2.Stmt Γ Λ σ) (base : ℕ) : List Λ → List Instr
  | [] => []
  | x :: rest =>
      flattenStmt ks lblStart vs symList base (m x) ++
        buildProg ks lblStart vs symList m (base + stmtSize (m x)) rest

open scoped Classical in
private lemma buildProg_containsAt {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} [DecidableEq Λ] (ks : List K) (lblStart : Λ → ℕ) (vs : List σ)
    (symList : ∀ k, List (Γ k)) (m : Λ → TM2.Stmt Γ Λ σ) (l : Λ) :
    ∀ (ls : List Λ) (base : ℕ), l ∈ ls →
      ContainsAt (buildProg ks lblStart vs symList m base ls)
        (lblStartAux m base l ls - base)
        (flattenStmt ks lblStart vs symList (lblStartAux m base l ls) (m l))
  | [], _, hl => by cases hl
  | x :: rest, base, hl => by
    simp only [buildProg, lblStartAux]
    by_cases hxl : x = l
    · subst hxl
      simp only [↓reduceIte, Nat.sub_self]
      exact containsAt_self_left _ _
    · simp only [hxl, ↓reduceIte]
      have hmem : l ∈ rest := (List.mem_cons.mp hl).resolve_left (Ne.symm hxl)
      have ih := buildProg_containsAt ks lblStart vs symList m l rest (base + stmtSize (m x)) hmem
      have hle := le_lblStartAux m l rest (base + stmtSize (m x))
      have hshift := containsAt_shift_append (flattenStmt ks lblStart vs symList base (m x)) _ _ _ ih
      rw [flattenStmt_length] at hshift
      have heq : stmtSize (m x) + (lblStartAux m (base + stmtSize (m x)) l rest - (base + stmtSize (m x))) =
          lblStartAux m (base + stmtSize (m x)) l rest - base := by omega
      rwa [heq] at hshift

open scoped Classical in
private theorem compile_tm2_exists {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (M : TM2ComputableInPolyTime (bitEncode : α → List Bool) (bitEncode : β → List Bool) f) :
    ∃ (mc : MachineCode) (outF : ℕ),
      outF ≠ mcOutT mc ∧
      ∀ x : α,
        (runFlat mc (bitEncode x)).1 = 0 ∧
        (runFlat mc (bitEncode x)).2.2.getD (mcK1 mc) [] =
          (bitEncode (f x)).map (fun b => if b then mcOutT mc else outF) := by
  let _ : Fintype M.tm.K := M.tm.kFin
  let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
  let _ : Fintype M.tm.Λ := M.tm.ΛFin
  let _ : Fintype M.tm.σ := M.tm.σFin
  let ks : List M.tm.K := (Finset.univ : Finset M.tm.K).toList
  have hks_nd : ks.Nodup := Finset.nodup_toList _
  have hks_mem : ∀ k : M.tm.K, k ∈ ks := fun k => Finset.mem_toList.mpr (Finset.mem_univ k)
  let ls : List M.tm.Λ := (Finset.univ : Finset M.tm.Λ).toList
  have hls_mem : ∀ l : M.tm.Λ, l ∈ ls := fun l => Finset.mem_toList.mpr (Finset.mem_univ l)
  let vs : List M.tm.σ := (Finset.univ : Finset M.tm.σ).toList
  have hvs_mem : ∀ v : M.tm.σ, v ∈ vs := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
  let symFinset : ∀ k : M.tm.K, Finset (M.tm.Γ k) := fun k =>
    (Finset.univ.biUnion fun l : M.tm.Λ => stmtPushed k (M.tm.m l)) ∪
    (if hk : M.tm.k₀ = k then
      {hk ▸ M.inputAlphabet.invFun false, hk ▸ M.inputAlphabet.invFun true} else ∅) ∪
    (if hk : M.tm.k₁ = k then
      {hk ▸ M.outputAlphabet.invFun false, hk ▸ M.outputAlphabet.invFun true} else ∅)
  let symList : ∀ k : M.tm.K, List (M.tm.Γ k) := fun k => (symFinset k).toList
  have hsym_iff : ∀ k (a : M.tm.Γ k), a ∈ symList k ↔ a ∈ symFinset k := fun _ _ => Finset.mem_toList
  have hin_mem : ∀ b : Bool, M.inputAlphabet.invFun b ∈ symList M.tm.k₀ := fun b => by
    rw [hsym_iff]; apply Finset.mem_union_left; apply Finset.mem_union_right; cases b <;> simp
  have hout_mem : ∀ b : Bool, M.outputAlphabet.invFun b ∈ symList M.tm.k₁ := fun b => by
    rw [hsym_iff]; apply Finset.mem_union_right; cases b <;> simp
  let lblStart : M.tm.Λ → ℕ := fun l => lblStartAux M.tm.m 1 l ls
  let prog : List Instr := buildProg ks lblStart vs symList M.tm.m 1 ls
  let D : ℕ := 1 + (ls.map fun l => stmtDepth (M.tm.m l)).sum
  have hD_le : ∀ l : M.tm.Λ, stmtDepth (M.tm.m l) ≤ D := fun l => by
    have hmem : stmtDepth (M.tm.m l) ∈ ls.map (fun l' => stmtDepth (M.tm.m l')) :=
      List.mem_map.mpr ⟨l, hls_mem l, rfl⟩
    have hle := List.le_sum_of_mem hmem
    omega
  let encCfg : M.tm.Cfg → FlatCfg := fun c =>
    (c.l.elim 0 lblStart,
     posOf c.var vs,
     ks.map (fun k => (c.stk k).map (fun a => posOf a (symList k) + 1)))
  let good : M.tm.Cfg → Prop := fun c => ∀ k, ∀ a ∈ c.stk k, a ∈ symList k
  have hstep_sim : ∀ (s : ℕ) (c c' : M.tm.Cfg),
      good c → (flip bind M.tm.step)^[s] (some c) = some c' →
      ∃ t : ℕ, t ≤ D * s ∧ good c' ∧ (stepFlat prog)^[t] (encCfg c) = encCfg c' := by
    intro s
    induction s with
    | zero =>
      intro c c' hc h
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h
      exact ⟨0, by simp, hc, rfl⟩
    | succ s ih =>
      intro c c' hc h
      rw [Function.iterate_succ_apply] at h
      rcases c with ⟨ol, v, S⟩
      cases ol with
      | none =>
        have hnone : M.tm.step ⟨none, v, S⟩ = none := rfl
        have hnil : ∀ n, (flip bind M.tm.step)^[n] none = none := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
        change (flip bind M.tm.step)^[s] (M.tm.step ⟨none, v, S⟩) = some c' at h
        rw [hnone, hnil] at h; cases h
      | some l =>
        change (flip bind M.tm.step)^[s] (some (TM2.stepAux (M.tm.m l) v S)) = some c' at h
        have hpush : ∀ k, stmtPushed k (M.tm.m l) ⊆ symFinset k := fun k =>
          (Finset.subset_biUnion_of_mem (fun l' => stmtPushed k (M.tm.m l'))
            (Finset.mem_univ l)).trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have hgood' : good (TM2.stepAux (M.tm.m l) v S) := fun k a ha => by
          rw [hsym_iff]
          exact stepAux_preserves symFinset (M.tm.m l) hpush v S
            (fun k' b hb => (hsym_iff k' b).mp (hc k' b hb)) k a ha
        have hcat := buildProg_containsAt ks lblStart vs symList M.tm.m l ls 1 (hls_mem l)
        have hbase : 1 ≤ lblStart l := le_lblStartAux M.tm.m l ls 1
        obtain ⟨d, _, hd2, h1⟩ := flattenStmt_sim ks hks_nd hks_mem lblStart vs hvs_mem
          symFinset symList hsym_iff prog (M.tm.m l) (lblStart l) hbase hcat hpush v S hc
        obtain ⟨t', ht', hgood'', h2⟩ := ih (TM2.stepAux (M.tm.m l) v S) c' hgood' h
        refine ⟨t' + d, ?_, hgood'', ?_⟩
        · have hdD := hD_le l
          rw [Nat.mul_succ]; omega
        · rw [Function.iterate_add_apply]
          change (stepFlat prog)^[t'] ((stepFlat prog)^[d] (lblStart l, posOf v vs, _)) = _
          rw [h1]
          exact h2
  let inF := posOf (M.inputAlphabet.invFun false) (symList M.tm.k₀) + 1
  let inT := posOf (M.inputAlphabet.invFun true) (symList M.tm.k₀) + 1
  let outF := posOf (M.outputAlphabet.invFun false) (symList M.tm.k₁) + 1
  let outT := posOf (M.outputAlphabet.invFun true) (symList M.tm.k₁) + 1
  let Ptime : Polynomial ℕ := Polynomial.C D * M.time
  let mc : MachineCode :=
    mkMC ks.length (posOf M.tm.k₀ ks) (posOf M.tm.k₁ ks)
      (lblStart M.tm.main) (posOf M.tm.initialState vs) inF inT outT
      (coeffs Ptime) prog
  have hout_ne : outF ≠ outT := by
    intro heq
    have hpos := Nat.succ.inj heq
    have hsym := posOf_inj (hout_mem false) (hout_mem true) hpos
    have hbool : false = true := M.outputAlphabet.symm.injective hsym
    cases hbool
  refine ⟨mc, outF, hout_ne, fun x => ?_⟩
  let c0 := initList M.tm ((bitEncode x).map M.inputAlphabet.invFun)
  let c1 := haltList M.tm ((bitEncode (f x)).map M.outputAlphabet.invFun)
  have hgood0 : good c0 := fun k a ha => by
    by_cases hk : k = M.tm.k₀
    · subst hk
      have hstk : c0.stk M.tm.k₀ = (bitEncode x).map M.inputAlphabet.invFun := by simp [c0, initList]
      rw [hstk] at ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact hin_mem b
    · have hstk : c0.stk k = [] := by simp [c0, initList, hk]
      rw [hstk] at ha; cases ha
  have hinit_eq : initFlat mc (bitEncode x) = encCfg c0 := by
    simp only [initFlat, encCfg, mc, mkMC, mcNumStacks, mcK0, mcInitLbl, mcInitVar, mcInF, mcInT,
      c0, List.getD_cons_zero, List.getD_cons_succ, Option.elim, Prod.mk.injEq]
    refine ⟨rfl, rfl, ?_⟩
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hjk : j = posOf M.tm.k₀ ks
      · subst hjk
        have hksj : ks[posOf M.tm.k₀ ks] = M.tm.k₀ := by
          have hget := getElem?_posOf (hks_mem M.tm.k₀)
          rw [List.getElem?_eq_getElem hj1] at hget
          exact Option.some.inj hget
        rw [hksj]
        have hstk : (initList M.tm ((bitEncode x).map M.inputAlphabet.invFun)).stk M.tm.k₀ =
            (bitEncode x).map M.inputAlphabet.invFun := by simp [initList]
        rw [hstk]
        simp only [↓reduceIte, List.map_map]
        apply List.map_congr_left
        intro b _
        cases b <;> rfl
      · have hne : ks[j] ≠ M.tm.k₀ := by
          intro heq
          have h1 : some ks[j] = some M.tm.k₀ := by rw [heq]
          have h2 : ks[posOf M.tm.k₀ ks]? = some M.tm.k₀ := getElem?_posOf (hks_mem M.tm.k₀)
          have hlt := posOf_lt_length (hks_mem M.tm.k₀)
          rw [List.getElem?_eq_getElem hlt] at h2
          exact hjk ((List.Nodup.getElem_inj_iff hks_nd).mp (Option.some.inj (h1.trans h2.symm)))
        have hstk : (initList M.tm ((bitEncode x).map M.inputAlphabet.invFun)).stk ks[j] = [] := by
          simp [initList, hne]
        rw [hstk]
        simp [hjk]
  have hout := M.outputsFun x
  obtain ⟨t, ht_le, _, hsim⟩ := hstep_sim hout.steps c0 c1 hgood0 hout.evals_in_steps
  have hT_eq : hornVal (mcTs mc) (bitEncode x).length 0 = D * M.time.eval (bitEncode x).length := by
    simp only [mc, mkMC, mcTs, hornVal_coeffs, Ptime, Polynomial.eval_mul, Polynomial.eval_C]
  have ht_le_T : t ≤ hornVal (mcTs mc) (bitEncode x).length 0 := by
    rw [hT_eq]
    exact le_trans ht_le (Nat.mul_le_mul_left D hout.steps_le_m)
  have hrun_eq : runFlat mc (bitEncode x) = encCfg c1 := by
    dsimp only [runFlat]
    rw [hinit_eq]
    have hsplit : hornVal (mcTs mc) (bitEncode x).length 0 =
        (hornVal (mcTs mc) (bitEncode x).length 0 - t) + t := (Nat.sub_add_cancel ht_le_T).symm
    rw [hsplit, Function.iterate_add_apply]
    change (stepFlat prog)^[_] ((stepFlat prog)^[t] (encCfg c0)) = _
    rw [hsim]
    exact stepFlat_zero_iter prog _ _ _
  rw [hrun_eq]
  refine ⟨rfl, ?_⟩
  simp only [encCfg, mc, mkMC, mcK1, mcOutT, List.getD_cons_zero, List.getD_cons_succ]
  rw [getD_map_posOf (hks_mem M.tm.k₁)]
  have hstk1 : c1.stk M.tm.k₁ = (bitEncode (f x)).map M.outputAlphabet.invFun := by
    simp [c1, haltList]
  rw [hstk1, List.map_map]
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

private theorem F_complete :
    ∀ f : List Bool → List Bool, IsPolyTime f → ∃ k, ∀ x, F_fn (k, x) = f x := by
  intro f ⟨M⟩
  obtain ⟨mc, outF, hout_ne, hspec⟩ := compile_tm2_exists M
  refine ⟨Encodable.encode mc, fun x => ?_⟩
  have hdec : decodeMC (Encodable.encode mc) = mc := by
    simp only [decodeMC, Encodable.encodek, Option.getD_some]
  dsimp only [F_fn, F_core]
  rw [hdec]
  obtain ⟨h0, hstk⟩ := hspec x
  rw [h0, if_pos rfl, hstk]
  exact decodeTriples_bitEncode hout_ne (f x)

private theorem R_complete :
    ∀ L ∈ coNP, ∃ i, ∀ x, L x = false ↔
      ∃ w : List Bool, w.length ≤ cR_fn i * (x.length + 1) ^ dR_fn i ∧ R_fn (i, (x, w)) = true := by
  intro L hL
  obtain ⟨p, V, ⟨M⟩, hV⟩ := hL
  obtain ⟨mc, outF, hout_ne, hspec⟩ := compile_tm2_exists M
  let vc : VerifierCode := (coeffs p, mc)
  refine ⟨Encodable.encode vc, fun x => ?_⟩
  have hdec : decodeVC (Encodable.encode vc) = vc := by
    simp only [decodeVC, Encodable.encodek, Option.getD_some]
  have hLiff : L x = false ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true := by
    simpa [Bool.not_eq_true'] using hV x
  rw [hLiff]
  have hVeq : ∀ w : List Bool,
      R_fn (Encodable.encode vc, (x, w)) =
        (decide (w.length ≤ p.eval x.length) && V (x, w)) := by
    intro w
    dsimp only [R_fn, R_core]
    rw [hdec]
    simp only [vc, hornVal_coeffs]
    obtain ⟨h0, hstk⟩ := hspec (x, w)
    rw [h0, hstk]
    have hbe : bitEncode (V (x, w)) = [V (x, w)] := rfl
    rw [hbe]
    cases hVw : V (x, w) with
    | true => simp
    | false => simp [hout_ne]
  have hp_le : p.eval x.length ≤ cR_fn (Encodable.encode vc) * (x.length + 1) ^ dR_fn (Encodable.encode vc) := by
    dsimp only [cR_fn, dR_fn]
    rw [hdec]
    simpa [vc, hornVal_coeffs] using hornVal_zero_le (coeffs p) x.length
  constructor
  · rintro ⟨w, hwp, hVw⟩
    refine ⟨w, le_trans hwp hp_le, ?_⟩
    rw [hVeq w]
    simp [hwp, hVw]
  · rintro ⟨w, _, hR⟩
    rw [hVeq w] at hR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
    exact ⟨w, hR.1, hR.2⟩

end CompileTM2

/- ### Section 3: Fixed-Code Clocked `FinTM2` (`F_poly` and `R_poly`) -/

section ClockedFinTM2

private def Run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (c d : TM2.Cfg Γ Λ σ) : Prop :=
  (flip bind (TM2.step M))^[n] (some c) = some d

private lemma Run.zero {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} (c : TM2.Cfg Γ Λ σ) : Run M 0 c c := rfl

private lemma Run.head {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {n : ℕ} {c d e : TM2.Cfg Γ Λ σ}
    (h₁ : TM2.step M c = some d) (h₂ : Run M n d e) : Run M (n + 1) c e := by
  unfold Run; rw [iterate_succ_apply]; exact (congrArg _ h₁).trans h₂

private lemma Run.trans {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {n m : ℕ} {c d e : TM2.Cfg Γ Λ σ}
    (h₁ : Run M n c d) (h₂ : Run M m d e) : Run M (n + m) c e := by
  unfold Run at *; rw [add_comm, iterate_add_apply, h₁, h₂]

private lemma Run.of_eq {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {n m : ℕ} {c d : TM2.Cfg Γ Λ σ}
    (h : Run M n c d) (hn : n = m) : Run M m c d := hn ▸ h

private lemma Run.single {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {l : Λ} {v : σ} {S : ∀ k, List (Γ k)} {d : TM2.Cfg Γ Λ σ}
    (h : TM2.stepAux (M l) v S = d) : Run M 1 ⟨some l, v, S⟩ d :=
  Run.head (by simp [TM2.step, h]) (Run.zero _)

private abbrev cnt {α : Type} (u : α) (n : ℕ) : List α := List.replicate n u

private lemma cnt_succ {α : Type} (u : α) (n : ℕ) : cnt u (n + 1) = u :: cnt u n := rfl
private lemma cnt_zero {α : Type} (u : α) : cnt u 0 = [] := rfl
private lemma cnt_add {α : Type} (u : α) (m n : ℕ) : cnt u m ++ cnt u n = cnt u (m + n) :=
  (List.replicate_add m n u).symm

private def pushAll {K : Type} {Γ : K → Type} {Λ σ : Type}
    (ps : List (Σ k, Γ k)) (q : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ :=
  ps.foldr (fun p q => .push p.1 (fun _ => p.2) q) q

private def addU {K : Type} [DecidableEq K] {Γ : K → Type}
    (ps : List (Σ k, Γ k)) (i : ℕ) (S : ∀ k, List (Γ k)) : ∀ k, List (Γ k) :=
  fun k => (List.dlookup k ps).elim (S k) (fun x => cnt x i ++ S k)

private lemma addU_zero {K : Type} [DecidableEq K] {Γ : K → Type}
    (ps : List (Σ k, Γ k)) (S : ∀ k, List (Γ k)) : addU ps 0 S = S := by
  funext k; unfold addU; cases List.dlookup k ps <;> rfl

private lemma addU_addU {K : Type} [DecidableEq K] {Γ : K → Type}
    (ps : List (Σ k, Γ k)) (i j : ℕ) (S : ∀ k, List (Γ k)) :
    addU ps i (addU ps j S) = addU ps (i + j) S := by
  funext k; unfold addU
  cases List.dlookup k ps <;> simp [← List.append_assoc]

private lemma addU_of_not_mem {K : Type} [DecidableEq K] {Γ : K → Type}
    {ps : List (Σ k, Γ k)} {k : K} (hk : k ∉ ps.keys) (i : ℕ) (S : ∀ k, List (Γ k)) :
    addU ps i S k = S k := by simp [addU, List.dlookup_eq_none.2 hk]

private lemma addU_update {K : Type} [DecidableEq K] {Γ : K → Type}
    {ps : List (Σ k, Γ k)} {k : K} (hk : k ∉ ps.keys) (i : ℕ)
    (S : ∀ k, List (Γ k)) (l : List (Γ k)) :
    addU ps i (update S k l) = update (addU ps i S) k l := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [addU_of_not_mem hk]
  · simp only [addU, update_of_ne h]

private lemma stepAux_pushAll {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {ps : List (Σ k, Γ k)} (hps : ps.NodupKeys) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushAll ps q) v S = TM2.stepAux q v (addU ps 1 S) := by
  induction ps generalizing S with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, x⟩ := p
    rw [List.nodupKeys_cons] at hps
    simp only [pushAll, List.foldr_cons, TM2.stepAux] at ih ⊢
    rw [ih hps.2]
    congr 1; funext k
    by_cases h : k = a
    · subst h; simp [addU, List.dlookup_eq_none.2 hps.1, List.dlookup_cons_eq]
    · simp only [addU, update_of_ne h, List.dlookup_cons_ne ps ⟨a, x⟩ h]

private def xfer {K : Type} {Γ : K → Type} {Λ α : Type}
    (k : K) (ps : List (Σ k, Γ k)) (self next : Λ) : TM2.Stmt Γ Λ (Bool × α) :=
  .pop k (fun v o => (o.isSome, v.2))
    (.branch Prod.fst (pushAll ps (.goto fun _ => self)) (.goto fun _ => next))

private lemma xfer_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ α : Type}
    {M : Λ → TM2.Stmt Γ Λ (Bool × α)} {self next : Λ} {k : K} {ps : List (Σ k, Γ k)}
    (hp : M self = xfer k ps self next) (hps : ps.NodupKeys) (hk : k ∉ ps.keys) (u : Γ k) :
    ∀ (n : ℕ) (v : Bool × α) (S : ∀ k, List (Γ k)), S k = cnt u n →
      Run M (n + 1) ⟨some self, v, S⟩ ⟨some next, (false, v.2), addU ps n (update S k [])⟩ := by
  intro n
  induction n with
  | zero =>
    intro v S hS
    have hu : update S k [] = S := by rw [← cnt_zero u, ← hS, update_eq_self]
    refine Run.single ?_
    simp only [hp, xfer, TM2.stepAux, hS, cnt_zero, List.head?_nil, Option.isSome_none,
      List.tail_nil, cond_false, addU_zero, hu]
  | succ n ih =>
    intro v S hS
    set S₁ := addU ps 1 (update S k (cnt u n)) with hS₁
    have h₁ : S₁ k = cnt u n := by rw [hS₁, addU_of_not_mem hk, update_self]
    have hstep : TM2.step M ⟨some self, v, S⟩ = some ⟨some self, (true, v.2), S₁⟩ := by
      simp only [TM2.step, hp, xfer, TM2.stepAux, hS, cnt_succ, List.head?_cons,
        Option.isSome_some, List.tail_cons, cond_true, stepAux_pushAll hps, hS₁]
    have key := Run.head hstep (ih (true, v.2) S₁ h₁)
    have : addU ps n (update S₁ k []) = addU ps (n + 1) (update S k []) := by
      rw [hS₁, ← addU_update hk, update_idem, addU_addU, add_comm]
    rw [this] at key
    exact key

private lemma xfer_drain_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ α : Type}
    {M : Λ → TM2.Stmt Γ Λ (Bool × α)} {self next : Λ} {k : K}
    (hp : M self = xfer k [] self next) :
    ∀ (l : List (Γ k)) (v : Bool × α) (S : ∀ k, List (Γ k)), S k = l →
      Run M (l.length + 1) ⟨some self, v, S⟩ ⟨some next, (false, v.2), update S k []⟩ := by
  intro l
  induction l with
  | nil =>
    intro v S hS
    have hu : update S k [] = S := by rw [← hS, update_eq_self]
    refine Run.single ?_
    simp only [hp, xfer, TM2.stepAux, hS, List.head?_nil, Option.isSome_none,
      List.tail_nil, cond_false, hu]
  | cons x xs ih =>
    intro v S hS
    have hstep : TM2.step M ⟨some self, v, S⟩ =
        some ⟨some self, (true, v.2), update S k xs⟩ := by
      simp only [TM2.step, hp, xfer, TM2.stepAux, hS, List.head?_cons, Option.isSome_some,
        List.tail_cons, cond_true, pushAll, List.foldr_nil]
    have key := Run.head hstep (ih (true, v.2) (update S k xs) (update_self k xs S))
    rw [update_idem] at key
    exact key

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k : K) (xs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ :=
  xs.foldr (fun x q => .push k (fun _ => x) q) q

private lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (xs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushList k xs q) v S = TM2.stepAux q v (update S k (xs.reverse ++ S k)) := by
  induction xs generalizing S with
  | nil => simp [pushList]
  | cons x xs ih =>
    simp only [pushList, List.foldr_cons, TM2.stepAux] at ih ⊢
    rw [ih, update_self, update_idem]; simp

private def emitR {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k : K) (ys : List (Γ k)) (next : Λ) : TM2.Stmt Γ Λ σ :=
  pushList k ys.reverse (.goto fun _ => next)

private lemma emitR_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {self next : Λ} {k : K} {ys : List (Γ k)}
    (hp : M self = emitR k ys next) (v : σ) (S : ∀ k, List (Γ k)) :
    Run M 1 ⟨some self, v, S⟩ ⟨some next, v, update S k (ys ++ S k)⟩ :=
  Run.single (by rw [hp, emitR, stepAux_pushList, List.reverse_reverse]; rfl)

private def sumFrom (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => f i + sumFrom f (i + 1) j

private lemma sumFrom_const (c i j : ℕ) : sumFrom (fun _ => c) i j = j * c := by
  induction j generalizing i with
  | zero => simp [sumFrom]
  | succ j ih => rw [sumFrom, ih, Nat.succ_mul, Nat.add_comm]

private def forHead {K : Type} {Γ : K → Type} {Λ α : Type}
    (c cd : K) (ucd : Γ cd) (body rest : Λ) : TM2.Stmt Γ Λ (Bool × α) :=
  .pop c (fun v o => (o.isSome, v.2)) <| .branch Prod.fst
    (.push cd (fun _ => ucd) <| .goto fun _ => body) (.goto fun _ => rest)

private lemma forLoop_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ α : Type}
    {M : Λ → TM2.Stmt Γ Λ (Bool × α)} {c cd : K} {uc : Γ c} {ucd : Γ cd} {head body rest next : Λ}
    (hHead : M head = forHead c cd ucd body rest)
    (hRest : M rest = xfer cd [⟨c, uc⟩] rest next) (hc : c ≠ cd) (n : ℕ)
    (P : ℕ → (∀ k, List (Γ k)) → Prop)
    (hP : ∀ i S S', (∀ k, k ≠ c → k ≠ cd → S' k = S k) → P i S → P i S')
    (cost : ℕ → ℕ) (a : α)
    (hbody : ∀ i < n, ∀ S : ∀ k, List (Γ k), S c = cnt uc (n - 1 - i) → S cd = cnt ucd (i + 1) →
      P i S → ∃ (b' : Bool) (S' : ∀ k, List (Γ k)),
        Run M (cost i) ⟨some body, (true, a), S⟩ ⟨some head, (b', a), S'⟩ ∧
        S' c = S c ∧ S' cd = S cd ∧ P (i + 1) S')
    (b0 : Bool) (S : ∀ k, List (Γ k)) (hSc : S c = cnt uc n) (hScd : S cd = []) (h0 : P 0 S) :
    ∃ S' : ∀ k, List (Γ k),
      Run M (sumFrom (fun i => cost i + 1) 0 n + n + 2) ⟨some head, (b0, a), S⟩
        ⟨some next, (false, a), S'⟩ ∧
      S' c = cnt uc n ∧ S' cd = [] ∧ P n S' := by
  have loop : ∀ j i, i + j = n → ∀ (b : Bool) (S : ∀ k, List (Γ k)), S c = cnt uc j →
      S cd = cnt ucd i → P i S → ∃ S' : ∀ k, List (Γ k),
        Run M (sumFrom (fun i => cost i + 1) i j + 1) ⟨some head, (b, a), S⟩
          ⟨some rest, (false, a), S'⟩ ∧ S' c = [] ∧ S' cd = cnt ucd n ∧ P n S' := by
    intro j
    induction j with
    | zero =>
      intro i hi b S h1 h2 h3
      obtain rfl : i = n := by omega
      refine ⟨S, Run.single ?_, h1, h2, h3⟩
      have hu : update S c [] = S := by rw [← cnt_zero uc, ← h1, update_eq_self]
      simp only [hHead, forHead, TM2.stepAux, h1, cnt_zero, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond_false, hu]
    | succ j ih =>
      intro i hi b S h1 h2 h3
      set S₁ := update (update S c (cnt uc j)) cd (ucd :: cnt ucd i) with hS₁
      have h₁c : S₁ c = cnt uc (n - 1 - i) := by
        rw [hS₁, update_of_ne hc, update_self]; congr 1; omega
      have h₁cd : S₁ cd = cnt ucd (i + 1) := by rw [hS₁, update_self]; rfl
      have h₁P : P i S₁ := hP i S S₁ (fun k hk1 hk2 => by
        rw [hS₁, update_of_ne hk2, update_of_ne hk1]) h3
      obtain ⟨b', S₂, hrun, h₂c, h₂cd, h₂P⟩ := hbody i (by omega) S₁ h₁c h₁cd h₁P
      obtain ⟨S', hrun', h'c, h'cd, h'P⟩ := ih (i + 1) (by omega) b' S₂
        (by rw [h₂c, h₁c]; congr 1; omega) (by rw [h₂cd, h₁cd]) h₂P
      refine ⟨S', ?_, h'c, h'cd, h'P⟩
      have hstep : TM2.step M ⟨some head, (b, a), S⟩ = some ⟨some body, (true, a), S₁⟩ := by
        simp only [TM2.step, hHead, forHead, TM2.stepAux, h1, cnt_succ, List.head?_cons,
          List.tail_cons, Option.isSome_some, cond_true, update_of_ne (Ne.symm hc), h2, hS₁]
      refine (Run.head hstep (hrun.trans hrun')).of_eq ?_
      simp only [sumFrom]; omega
  obtain ⟨S', hrun, h'c, h'cd, h'P⟩ := loop n 0 (by omega) b0 S hSc hScd h0
  have hx := xfer_run hRest (by simp [List.NodupKeys]) (by simpa using hc.symm) ucd n (false, a) S' h'cd
  refine ⟨_, (hrun.trans hx).of_eq (by omega), ?_, ?_, ?_⟩
  · simp [addU, List.dlookup_cons_eq, update_of_ne hc, h'c]
  · simp [addU, List.dlookup_cons_ne [] ⟨c, uc⟩ (Ne.symm hc), update_self]
  · exact hP n S' _ (fun k hk1 hk2 => by
      simp [addU, List.dlookup_cons_ne [] ⟨c, uc⟩ hk1, update_of_ne hk2]) h'P

private lemma copy_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ α : Type}
    {M : Λ → TM2.Stmt Γ Λ (Bool × α)} {a c t : K} {ua : Γ a} {uc : Γ c} {ut : Γ t} {l₁ l₂ next : Λ}
    (h₁ : M l₁ = xfer a [⟨c, uc⟩, ⟨t, ut⟩] l₁ l₂) (h₂ : M l₂ = xfer t [⟨a, ua⟩] l₂ next)
    (hac : a ≠ c) (hat : a ≠ t) (hct : c ≠ t) (m p : ℕ) (v : Bool × α) (S : ∀ k, List (Γ k))
    (ha : S a = cnt ua m) (hc : S c = cnt uc p) (ht : S t = []) :
    Run M (2 * m + 2) ⟨some l₁, v, S⟩ ⟨some next, (false, v.2), update S c (cnt uc (m + p))⟩ := by
  have r₁ := xfer_run h₁ (by simp [List.NodupKeys, hct]) (by simp [hac, hat]) ua m v S ha
  set S₁ := addU [⟨c, uc⟩, ⟨t, ut⟩] m (update S a []) with hS₁
  have h₁t : S₁ t = cnt ut m := by
    simp [hS₁, addU, List.dlookup_cons_ne [⟨t, ut⟩] ⟨c, uc⟩ hct.symm, List.dlookup_cons_eq,
      update_of_ne hat.symm, ht]
  have r₂ := xfer_run h₂ (by simp [List.NodupKeys]) (by simp [hat.symm]) ut m (false, v.2) S₁ h₁t
  have hfin : addU [⟨a, ua⟩] m (update S₁ t []) = update S c (cnt uc (m + p)) := by
    funext k
    by_cases hka : k = a
    · subst hka
      simp [addU, List.dlookup_cons_eq, update_of_ne hat, hS₁,
        List.dlookup_cons_ne [⟨t, ut⟩] ⟨c, uc⟩ hac, List.dlookup_cons_ne [] ⟨t, ut⟩ hat,
        update_of_ne hac, ha]
    simp only [addU, List.dlookup_cons_ne [] ⟨a, ua⟩ hka, List.dlookup_nil, Option.elim_none]
    by_cases hkt : k = t
    · subst hkt; rw [update_self, update_of_ne hct.symm, ht]
    rw [update_of_ne hkt]
    by_cases hkc : k = c
    · subst hkc
      simp [hS₁, addU, List.dlookup_cons_eq, update_of_ne (Ne.symm hac), hc]
    simp [hS₁, addU, List.dlookup_cons_ne [⟨t, ut⟩] ⟨c, uc⟩ hkc,
      List.dlookup_cons_ne [] ⟨t, ut⟩ hkt, update_of_ne hka, update_of_ne hkc]
  rw [hfin] at r₂
  exact (r₁.trans r₂).of_eq (by omega)

private lemma mul_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ α : Type}
    {M : Λ → TM2.Stmt Γ Λ (Bool × α)} {a ad b c t : K}
    {ua : Γ a} {uad : Γ ad} {ub : Γ b} {uc : Γ c} {ut : Γ t}
    {head body l₂ rest next : Λ}
    (hHead : M head = forHead a ad uad body rest)
    (hBody : M body = xfer b [⟨c, uc⟩, ⟨t, ut⟩] body l₂)
    (hL₂ : M l₂ = xfer t [⟨b, ub⟩] l₂ head)
    (hRest : M rest = xfer ad [⟨a, ua⟩] rest next)
    (hnd : [a, ad, b, c, t].Nodup) (m n p : ℕ) (v : Bool × α) (S : ∀ k, List (Γ k))
    (ha : S a = cnt ua m) (had : S ad = []) (hb : S b = cnt ub n) (hc : S c = cnt uc p)
    (ht : S t = []) :
    Run M (m * (2 * n + 3) + m + 2) ⟨some head, v, S⟩
      ⟨some next, (false, v.2), update S c (cnt uc (m * n + p))⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨haad, hab, hac, hat⟩, ⟨hadb, hadc, hadt⟩, ⟨hbc, hbt⟩, hct, -⟩ := hnd
  let P : ℕ → (∀ k, List (Γ k)) → Prop := fun i S' =>
    ∀ k, k ≠ a → k ≠ ad → S' k = update S c (cnt uc (i * n + p)) k
  have h0 : P 0 S := fun k _ _ => by
    by_cases hkc : k = c
    · subst hkc; rw [update_self, hc]; simp
    · rw [update_of_ne hkc]
  obtain ⟨S', hrun, h'a, h'ad, h'P⟩ := forLoop_run (c := a) (cd := ad) (uc := ua) (ucd := uad)
    hHead hRest haad m P (fun i S₁ S₂ h hP k h1 h2 => by rw [h k h1 h2, hP k h1 h2])
    (fun _ => 2 * n + 2) v.2
    (fun i _ S₁ h₁a h₁ad hP => by
      have hb₁ : S₁ b = cnt ub n := by rw [hP b (Ne.symm hab) (Ne.symm hadb), update_of_ne hbc, hb]
      have hc₁ : S₁ c = cnt uc (i * n + p) := by rw [hP c (Ne.symm hac) (Ne.symm hadc), update_self]
      have ht₁ : S₁ t = [] := by rw [hP t (Ne.symm hat) (Ne.symm hadt), update_of_ne (Ne.symm hct), ht]
      refine ⟨false, _, copy_run hBody hL₂ hbc hbt hct n (i * n + p) (true, v.2) S₁ hb₁ hc₁ ht₁,
        by rw [update_of_ne hac], by rw [update_of_ne hadc], fun k h1 h2 => ?_⟩
      by_cases hkc : k = c
      · subst hkc; rw [update_self, update_self]; congr 1; rw [Nat.succ_mul]; omega
      · rw [update_of_ne hkc, hP k h1 h2, update_of_ne hkc, update_of_ne hkc])
    v.1 S ha had h0
  have hS' : S' = update S c (cnt uc (m * n + p)) := by
    funext k
    by_cases hka : k = a
    · subst hka; rw [h'a, update_of_ne hac, ha]
    by_cases hkad : k = ad
    · subst hkad; rw [h'ad, update_of_ne hadc, had]
    exact h'P k hka hkad
  rw [hS', sumFrom_const] at hrun
  exact hrun

private inductive MS | head | body | l2 | rest deriving DecidableEq
private instance : Fintype MS where
  elems := ⟨↑[MS.head, MS.body, MS.l2, MS.rest], by decide⟩
  complete := fun x => by cases x <;> decide

private inductive HW | mul (s : MS) | drn | mv | add deriving DecidableEq, Fintype

private inductive Cnt | N | W | A | Q | AD | TMP deriving DecidableEq
private instance : Fintype Cnt where
  elems := ⟨↑[Cnt.N, Cnt.W, Cnt.A, Cnt.Q, Cnt.AD, Cnt.TMP], by decide⟩
  complete := fun c => by cases c <;> decide

private inductive SStack (ns : ℕ)
  | inp | out | work | c (x : Cnt) | sim (j : Fin ns)
  deriving DecidableEq, Fintype

private abbrev SGamma (ns B : ℕ) : SStack ns → Type
  | .inp => Bool
  | .out => Bool
  | .work => Bool
  | .c _ => Unit
  | .sim _ => Fin (B + 1)

private def sview {ns B : ℕ} (F : Cnt → ℕ) (i o w : List Bool)
    (simS : Fin ns → List (Fin (B + 1))) : ∀ k, List (SGamma ns B k)
  | .inp => i
  | .out => o
  | .work => w
  | .c x => cnt () (F x)
  | .sim j => simS j

private lemma update_sview_inp {ns B : ℕ} (F : Cnt → ℕ) (i o w l : List Bool)
    (simS : Fin ns → List (Fin (B + 1))) :
    update (sview F i o w simS) .inp l = sview F l o w simS := by
  funext k; cases k <;> simp [sview]

private lemma update_sview_out {ns B : ℕ} (F : Cnt → ℕ) (i o w l : List Bool)
    (simS : Fin ns → List (Fin (B + 1))) :
    update (sview F i o w simS) .out l = sview F i l w simS := by
  funext k; cases k <;> simp [sview]

private lemma update_sview_work {ns B : ℕ} (F : Cnt → ℕ) (i o w l : List Bool)
    (simS : Fin ns → List (Fin (B + 1))) :
    update (sview F i o w simS) .work l = sview F i o l simS := by
  funext k; cases k <;> simp [sview]

private lemma update_sview_c {ns B : ℕ} (F : Cnt → ℕ) (i o w : List Bool)
    (simS : Fin ns → List (Fin (B + 1))) (x : Cnt) (n : ℕ) :
    update (sview F i o w simS) (.c x) (cnt () n) = sview (update F x n) i o w simS := by
  funext k; cases k with
  | inp | out | work | sim _ => simp [sview]
  | c y =>
    by_cases h : y = x
    · subst h; simp [sview]
    · simp [sview, h]

private lemma update_sview_c_nil {ns B : ℕ} (F : Cnt → ℕ) (i o w : List Bool)
    (simS : Fin ns → List (Fin (B + 1))) (x : Cnt) :
    update (sview F i o w simS) (.c x) [] = sview (update F x 0) i o w simS :=
  update_sview_c F i o w simS x 0

private lemma update_sview_sim {ns B : ℕ} (F : Cnt → ℕ) (i o w : List Bool)
    (simS : Fin ns → List (Fin (B + 1))) (j : Fin ns) (l : List (Fin (B + 1))) :
    update (sview F i o w simS) (.sim j) l = sview F i o w (update simS j l) := by
  funext k; cases k with
  | inp | out | work | c _ => simp [sview]
  | sim j' =>
    by_cases h : j' = j
    · subst h; simp [sview]
    · simp [sview, h]

private def mulS {ns B : ℕ} {Λ α : Type} (a ad b c t : Cnt) (mk : MS → Λ) (next : Λ) :
    MS → TM2.Stmt (SGamma ns B) Λ (Bool × α)
  | .head => forHead (.c a) (.c ad) () (mk .body) (mk .rest)
  | .body => xfer (.c b) [⟨.c c, ()⟩, ⟨.c t, ()⟩] (mk .body) (mk .l2)
  | .l2 => xfer (.c t) [⟨.c b, ()⟩] (mk .l2) (mk .head)
  | .rest => xfer (.c ad) [⟨.c a, ()⟩] (mk .rest) next

private def hornS {ns B : ℕ} {Λ α : Type} (b acc q ad t : Cnt) (a : ℕ) (mk : HW → Λ) (next : Λ) :
    HW → TM2.Stmt (SGamma ns B) Λ (Bool × α)
  | .mul s => mulS acc ad b q t (fun s => mk (.mul s)) (mk .drn) s
  | .drn => xfer (.c acc) [] (mk .drn) (mk .mv)
  | .mv => xfer (.c q) [⟨.c acc, ()⟩] (mk .mv) (mk .add)
  | .add => emitR (.c acc) (List.replicate a ()) next

private def hornStep (A b : ℕ) : ℕ := A * (2 * b + 3) + A + 2 + (A + 1) + (A * b + 1) + 1

private lemma horn_round {ns B : ℕ} {Λ α : Type} {M : Λ → TM2.Stmt (SGamma ns B) Λ (Bool × α)}
    {b acc q ad t : Cnt} {a : ℕ} {mk : HW → Λ} {next : Λ}
    (hp : ∀ s, M (mk s) = hornS b acc q ad t a mk next s)
    (hnd : [b, acc, q, ad, t].Nodup) (F : Cnt → ℕ) (hq : F q = 0) (had : F ad = 0)
    (ht : F t = 0) (v : Bool × α) (i o w : List Bool) (simS : Fin ns → List (Fin (B + 1))) :
    Run M (hornStep (F acc) (F b)) ⟨some (mk (.mul .head)), v, sview F i o w simS⟩
      ⟨some next, (false, v.2), sview (update F acc (F acc * F b + a)) i o w simS⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hba, hbq, hbad, hbt⟩, ⟨haq, haad, hat⟩, ⟨hqad, hqt⟩, hadt, -⟩ := hnd
  have r1 := mul_run (M := M) (a := .c acc) (ad := .c ad) (b := .c b) (c := .c q) (t := .c t)
    (ua := ()) (uad := ()) (ub := ()) (uc := ()) (ut := ())
    (hp (.mul .head)) (hp (.mul .body)) (hp (.mul .l2)) (hp (.mul .rest))
    (by simp [haad, Ne.symm hba, haq, hat, Ne.symm hbad, Ne.symm hqad, hadt, hbq, hbt, hqt])
    (F acc) (F b) (F q) v (sview F i o w simS) rfl (by simp [sview, had]) rfl rfl (by simp [sview, ht])
  rw [update_sview_c] at r1
  set F1 := update F q (F acc * F b + F q) with hF1
  have r2 := xfer_run (M := M) (hp .drn) (by simp [List.NodupKeys]) (by simp) () (F1 acc)
    (false, v.2) (sview F1 i o w simS) rfl
  rw [show addU [] (F1 acc) (update (sview F1 i o w simS) (.c acc) []) =
    sview (update F1 acc 0) i o w simS from update_sview_c_nil F1 i o w simS acc] at r2
  set F2 := update F1 acc 0 with hF2
  have r3 := xfer_run (M := M) (hp .mv) (by simp [List.NodupKeys]) (by simpa using Ne.symm haq)
    () (F2 q) (false, v.2) (sview F2 i o w simS) rfl
  have hF1a : F1 acc = F acc := by rw [hF1, update_of_ne haq]
  have hF2q : F2 q = F acc * F b := by
    rw [hF2, update_of_ne (Ne.symm haq), hF1, update_self, hq, add_zero]
  set F3 := update (update F2 q 0) acc (F2 q) with hF3
  have h3eq : addU [⟨.c acc, ()⟩] (F2 q) (update (sview F2 i o w simS) (.c q) []) =
      sview F3 i o w simS := by
    funext k; cases k with
    | inp | out | work | sim _ => simp [addU, sview]
    | c z =>
      by_cases hz : z = acc
      · subst hz
        have hneq : (SStack.c z : SStack ns) ≠ SStack.c q := by simpa using haq
        simp [addU, List.dlookup_cons_eq, update_of_ne hneq, sview, hF2, hF3]
      · have hne : (SStack.c z : SStack ns) ≠ SStack.c acc := by simpa using hz
        simp only [addU, List.dlookup_cons_ne [] (⟨SStack.c acc, ()⟩ : Σ k, SGamma ns B k) hne,
          List.dlookup_nil, Option.elim_none]
        by_cases hzq : z = q
        · subst hzq; simp [sview, hF3, hz]
        · simp [sview, hF3, hz, hzq]
  rw [h3eq] at r3
  have r4 := emitR_run (M := M) (hp .add) (false, v.2) (sview F3 i o w simS)
  have h4eq : update (sview F3 i o w simS) (.c acc) (List.replicate a () ++ sview F3 i o w simS (.c acc)) =
      sview (update F acc (F acc * F b + a)) i o w simS := by
    have hF3a : F3 acc = F acc * F b := by rw [hF3, update_self, hF2q]
    rw [show sview F3 i o w simS (.c acc) = cnt () (F3 acc) from rfl,
      show List.replicate a () = cnt () a from rfl, cnt_add, update_sview_c]
    congr 1; funext z
    by_cases h1 : z = acc
    · subst h1; rw [update_self, update_self, hF3a, add_comm]
    rw [update_of_ne h1, update_of_ne h1]
    by_cases h2 : z = q
    · subst h2; simp [hF3, h1, hq]
    simp [hF3, hF2, hF1, h1, h2]
  rw [h4eq] at r4
  rw [hF1a] at r2
  rw [hF2q] at r3
  exact (r1.trans (r2.trans (r3.trans r4))).of_eq (by unfold hornStep; ring)

private def hornT : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: cs, b, A => hornStep A b + hornT cs b (A * b + a)

private lemma horner_run {ns B : ℕ} {Λ α : Type} {M : Λ → TM2.Stmt (SGamma ns B) Λ (Bool × α)}
    {b acc q ad t : Cnt} (cs : List ℕ) {mk : ℕ → HW → Λ} {exit : Λ}
    (hp : ∀ i (hi : i < cs.length) s, M (mk i s) = hornS b acc q ad t cs[i] (mk i)
      (if i + 1 < cs.length then mk (i + 1) (.mul .head) else exit) s)
    (hnd : [b, acc, q, ad, t].Nodup) :
    ∀ (j i : ℕ), i + j = cs.length → ∀ (F : Cnt → ℕ), F q = 0 → F ad = 0 → F t = 0 →
      ∀ (v : Bool × α) (inp out work : List Bool) (simS : Fin ns → List (Fin (B + 1))),
      Run M (hornT (cs.drop i) (F b) (F acc))
        ⟨some (if i < cs.length then mk i (.mul .head) else exit), v, sview F inp out work simS⟩
        ⟨some exit, (if j = 0 then v.1 else false, v.2),
          sview (update F acc (hornVal (cs.drop i) (F b) (F acc))) inp out work simS⟩ := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨hba, hbq, hbad, hbt⟩, ⟨haq, haad, hat⟩, ⟨hqad, hqt⟩, hadt, -⟩ := hnd'
  intro j
  induction j with
  | zero =>
    intro i hi F _ _ _ v inp out work simS
    have hd : cs.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, if_neg (by omega), if_pos rfl]
    simp only [hornT, hornVal, List.foldl_nil, update_eq_self]
    exact Run.zero _
  | succ j ih =>
    intro i hi F hq had ht v inp out work simS
    have hlt : i < cs.length := by omega
    have hd : cs.drop i = cs[i] :: cs.drop (i + 1) := List.drop_eq_getElem_cons hlt
    have r1 := horn_round (a := cs[i]) (mk := mk i) (hp i hlt) hnd F hq had ht v inp out work simS
    set F1 := update F acc (F acc * F b + cs[i]) with hF1
    have r2 := ih (i + 1) (by omega) F1 (by rw [hF1, update_of_ne (Ne.symm haq), hq])
      (by rw [hF1, update_of_ne (Ne.symm haad), had])
      (by rw [hF1, update_of_ne (Ne.symm hat), ht]) (false, v.2) inp out work simS
    have hF1b : F1 b = F b := by rw [hF1, update_of_ne hba]
    have hF1a : F1 acc = F acc * F b + cs[i] := by rw [hF1, update_self]
    rw [hF1b, hF1a] at r2
    have hupd : update F1 acc (hornVal (cs.drop (i + 1)) (F b) (F acc * F b + cs[i])) =
        update F acc (hornVal (cs.drop (i + 1)) (F b) (F acc * F b + cs[i])) := by
      rw [hF1, update_idem]
    rw [hupd] at r2
    have hfalse : (if j = 0 then false else false) = false := by split_ifs <;> rfl
    rw [hfalse] at r2
    rw [if_pos hlt, hd, if_neg (Nat.succ_ne_zero j)]
    exact r1.trans r2

private def NatPoly (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ n, f n = p.eval n

private lemma NatPoly.const (a : ℕ) : NatPoly fun _ => a := ⟨Polynomial.C a, fun _ => by simp⟩
private lemma NatPoly.id : NatPoly fun n => n := ⟨Polynomial.X, fun _ => by simp⟩
private lemma NatPoly.add {f g : ℕ → ℕ} (hf : NatPoly f) (hg : NatPoly g) :
    NatPoly fun n => f n + g n := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p + q, fun n => by simp [hp, hq]⟩
private lemma NatPoly.mul {f g : ℕ → ℕ} (hf : NatPoly f) (hg : NatPoly g) :
    NatPoly fun n => f n * g n := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p * q, fun n => by simp [hp, hq]⟩

private lemma NatPoly.hornT (cs : List ℕ) :
    ∀ {A : ℕ → ℕ}, NatPoly A → NatPoly fun n => hornT cs n (A n) := by
  induction cs with
  | nil => intro A _; exact NatPoly.const 0
  | cons a cs ih =>
    intro A hA
    have hstep : NatPoly fun n => hornStep (A n) n := by
      unfold hornStep
      exact ((((((hA.mul ((NatPoly.const 2).mul NatPoly.id |>.add (NatPoly.const 3))).add hA).add
        (NatPoly.const 2)).add (hA.add (NatPoly.const 1))).add
        ((hA.mul NatPoly.id).add (NatPoly.const 1))).add (NatPoly.const 1))
    exact hstep.add (ih ((hA.mul NatPoly.id).add (NatPoly.const a)))

private lemma NatPoly.hornVal (cs : List ℕ) :
    ∀ {A : ℕ → ℕ}, NatPoly A → NatPoly fun n => hornVal cs n (A n) := by
  induction cs with
  | nil => intro A hA; exact hA
  | cons a cs ih =>
    intro A hA
    exact ih ((hA.mul NatPoly.id).add (NatPoly.const a))

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private def counts (n w a : ℕ) : Cnt → ℕ
  | .N => n
  | .W => w
  | .A => a
  | _ => 0

private lemma update_counts_N (n w a m : ℕ) : update (counts n w a) .N m = counts m w a := by
  funext c; cases c <;> simp [counts]
private lemma update_counts_W (n w a m : ℕ) : update (counts n w a) .W m = counts n m a := by
  funext c; cases c <;> simp [counts]
private lemma update_counts_A (n w a m : ℕ) : update (counts n w a) .A m = counts n w m := by
  funext c; cases c <;> simp [counts]

private def listMax (l : List ℕ) : ℕ := l.foldl max 0

private lemma foldl_max_le_init {l : List ℕ} {a : ℕ} : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (le_max_left a x) ih

private lemma le_foldl_max {l : List ℕ} {x a : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right a x) foldl_max_le_init
    · exact ih hx

private lemma getD_le_listMax (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ listMax l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some x => exact le_foldl_max (List.mem_of_getElem? h)

private def instrMax (ins : Instr) : ℕ :=
  max (listMax ins.2.1) (listMax (ins.2.2.map listMax))

private def valBound (mc : MachineCode) : ℕ :=
  max 1 (max (mcInitVar mc) (max (mcInF mc) (max (mcInT mc) (max (mcOutT mc)
    (listMax ((mcProg mc).map instrMax))))))

private lemma one_le_valBound (mc : MachineCode) : 1 ≤ valBound mc := le_max_left _ _
private lemma initVar_le_valBound (mc : MachineCode) : mcInitVar mc ≤ valBound mc :=
  le_trans (le_max_left _ _) (le_max_right _ _)
private lemma inF_le_valBound (mc : MachineCode) : mcInF mc ≤ valBound mc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
private lemma inT_le_valBound (mc : MachineCode) : mcInT mc ≤ valBound mc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
private lemma prog_instrMax_le_valBound (mc : MachineCode) (l : ℕ) :
    instrMax ((mcProg mc).getD l defaultInstr) ≤ valBound mc := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (mcProg mc)[l]? with
  | none => simp [defaultInstr, instrMax, listMax]
  | some ins =>
    have hmem : instrMax ins ∈ (mcProg mc).map instrMax :=
      List.mem_map.mpr ⟨ins, List.mem_of_getElem? h, rfl⟩
    have hle : instrMax ins ≤ listMax ((mcProg mc).map instrMax) := le_foldl_max hmem
    exact le_trans hle (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma tbl1_getD_le_valBound (mc : MachineCode) (l v : ℕ) :
    ((mcProg mc).getD l defaultInstr).2.1.getD v 0 ≤ valBound mc :=
  le_trans (getD_le_listMax _ v)
    (le_trans (le_max_left _ _) (prog_instrMax_le_valBound mc l))

private lemma tbl2_getD_le_valBound (mc : MachineCode) (l v c : ℕ) :
    (((mcProg mc).getD l defaultInstr).2.2.getD v []).getD c 0 ≤ valBound mc := by
  have h1 : (((mcProg mc).getD l defaultInstr).2.2.getD v []).getD c 0 ≤
      listMax (((mcProg mc).getD l defaultInstr).2.2.getD v []) :=
    getD_le_listMax _ c
  have h2 : listMax (((mcProg mc).getD l defaultInstr).2.2.getD v []) ≤
      listMax (((mcProg mc).getD l defaultInstr).2.2.map listMax) := by
    rw [List.getD_eq_getElem?_getD]
    cases h : ((mcProg mc).getD l defaultInstr).2.2[v]? with
    | none => simp [listMax]
    | some row =>
      exact le_foldl_max (List.mem_map.mpr ⟨row, List.mem_of_getElem? h, rfl⟩)
  exact le_trans h1 (le_trans h2 (le_trans (le_max_right _ _) (prog_instrMax_le_valBound mc l)))

private def clampLbl (L l : ℕ) : Fin (L + 2) :=
  if h : l ≤ L then ⟨l, by omega⟩ else ⟨L + 1, by omega⟩

private lemma clampLbl_zero (L : ℕ) : clampLbl L 0 = ⟨0, Nat.zero_lt_succ _⟩ := by
  simp [clampLbl]

private lemma clampLbl_val_eq_zero_iff (L l : ℕ) : (clampLbl L l).val = 0 ↔ l = 0 := by
  unfold clampLbl
  split_ifs with h
  · simp
  · simp; omega

private abbrev wsLen (mode : Option (List ℕ)) : ℕ :=
  match mode with
  | none => 0
  | some ws => ws.length

private inductive SLabel (mc : MachineCode) (mode : Option (List ℕ))
  | start
  | scanW
  | hornW (i : Fin (wsLen mode)) (s : HW)
  | drainNW
  | cmp
  | drainA_pass
  | drainW_fail
  | drainWork_fail
  | loadSim
  | hornT (i : Fin (mcTs mc).length) (s : HW)
  | drainNT
  | enterSim
  | simStep (l : Fin ((mcProg mc).length + 2))
  | haltedDrainA
  | haltedOut
  | dec1
  | dec2
  | dec3
  | decRev
  | timeoutOut
  | drainSim (j : Fin (mcNumStacks mc))
  | finish
  deriving DecidableEq, Fintype

private def hornWLabel (mc : MachineCode) (mode : Option (List ℕ)) (i : ℕ) (s : HW) :
    SLabel mc mode :=
  if h : i < wsLen mode then .hornW ⟨i, h⟩ s else .drainNW

private def hornTLabel (mc : MachineCode) (mode : Option (List ℕ)) (i : ℕ) (s : HW) :
    SLabel mc mode :=
  if h : i < (mcTs mc).length then .hornT ⟨i, h⟩ s else .drainNT

private def drainSimLabel (mc : MachineCode) (mode : Option (List ℕ)) (i : ℕ) :
    SLabel mc mode :=
  if h : i < mcNumStacks mc then .drainSim ⟨i, h⟩ else .finish

private def simInstrStmtTag (mc : MachineCode) (mode : Option (List ℕ)) (lIdx tag : ℕ) :
    TM2.Stmt (SGamma (mcNumStacks mc) (valBound mc)) (SLabel mc mode)
      (Bool × Fin (valBound mc + 1)) :=
  let ins := (mcProg mc).getD lIdx defaultInstr
  let k := ins.1.getD 1 0
  let nxt1 := ins.1.getD 2 0
  let nxt2 := ins.1.getD 3 0
  let tbl1 := ins.2.1
  let tbl2 := ins.2.2
  let L := (mcProg mc).length
  match tag with
  | 0 => .goto fun _ => .simStep ⟨0, Nat.zero_lt_succ _⟩
  | 1 => .goto fun v => .simStep (clampLbl L (tbl1.getD v.2.val 0))
  | 2 =>
      .load (fun v => (v.1, ⟨tbl1.getD v.2.val 0, Nat.lt_succ_of_le (tbl1_getD_le_valBound mc lIdx v.2.val)⟩)) <|
      .goto fun _ => .simStep (clampLbl L nxt1)
  | 3 =>
      .goto fun v => .simStep (clampLbl L (if tbl1.getD v.2.val 0 = 0 then nxt2 else nxt1))
  | 4 =>
      if hk : k < mcNumStacks mc then
        .push (.sim ⟨k, hk⟩)
          (fun v => ⟨tbl1.getD v.2.val 0, Nat.lt_succ_of_le (tbl1_getD_le_valBound mc lIdx v.2.val)⟩) <|
        .goto fun _ => .simStep (clampLbl L nxt1)
      else
        .goto fun _ => .simStep (clampLbl L nxt1)
  | 5 =>
      if hk : k < mcNumStacks mc then
        .peek (.sim ⟨k, hk⟩)
          (fun v o => (v.1, ⟨(tbl2.getD v.2.val []).getD (o.elim 0 Fin.val) 0,
            Nat.lt_succ_of_le (tbl2_getD_le_valBound mc lIdx v.2.val (o.elim 0 Fin.val))⟩)) <|
        .goto fun _ => .simStep (clampLbl L nxt1)
      else
        .load (fun v => (v.1, ⟨(tbl2.getD v.2.val []).getD 0 0,
            Nat.lt_succ_of_le (tbl2_getD_le_valBound mc lIdx v.2.val 0)⟩)) <|
        .goto fun _ => .simStep (clampLbl L nxt1)
  | _ + 6 =>
      if hk : k < mcNumStacks mc then
        .pop (.sim ⟨k, hk⟩)
          (fun v o => (v.1, ⟨(tbl2.getD v.2.val []).getD (o.elim 0 Fin.val) 0,
            Nat.lt_succ_of_le (tbl2_getD_le_valBound mc lIdx v.2.val (o.elim 0 Fin.val))⟩)) <|
        .goto fun _ => .simStep (clampLbl L nxt1)
      else
        .load (fun v => (v.1, ⟨(tbl2.getD v.2.val []).getD 0 0,
            Nat.lt_succ_of_le (tbl2_getD_le_valBound mc lIdx v.2.val 0)⟩)) <|
        .goto fun _ => .simStep (clampLbl L nxt1)

private def simInstrStmt (mc : MachineCode) (mode : Option (List ℕ)) (lIdx : ℕ) :
    TM2.Stmt (SGamma (mcNumStacks mc) (valBound mc)) (SLabel mc mode)
      (Bool × Fin (valBound mc + 1)) :=
  simInstrStmtTag mc mode lIdx (((mcProg mc).getD lIdx defaultInstr).1.getD 0 0)

private def sprog (mc : MachineCode) (mode : Option (List ℕ)) :
    SLabel mc mode →
      TM2.Stmt (SGamma (mcNumStacks mc) (valBound mc)) (SLabel mc mode)
        (Bool × Fin (valBound mc + 1))
  | .start =>
      match mode with
      | none =>
          .pop .inp (fun _ o => match o with
            | none => (false, ⟨0, Nat.zero_lt_succ _⟩)
            | some b => (true, if b then ⟨1, Nat.lt_succ_of_le (one_le_valBound mc)⟩
                               else ⟨0, Nat.zero_lt_succ _⟩)) <|
          .branch Prod.fst
            (.push .work (fun v => decide (v.2.val = 1)) <| .goto fun _ => .start)
            (.goto fun _ => .loadSim)
      | some _ =>
          .pop .inp (fun v o => (o.getD false, v.2)) <|
          .push .work Prod.fst <|
          .branch Prod.fst
            (.pop .inp (fun v o => (o.getD false, v.2)) <| .push .work Prod.fst <|
             .pop .inp (fun v o => (o.getD false, v.2)) <| .push .work Prod.fst <|
             .pop .inp (fun v o => (o.getD false, v.2)) <| .push .work Prod.fst <|
             .pop .inp (fun v o => (o.getD false, v.2)) <| .push .work Prod.fst <|
             .pop .inp (fun v o => (o.getD false, v.2)) <| .push .work Prod.fst <|
             .push (.c .N) (fun _ => ()) <| .goto fun _ => .start)
            (.goto fun _ => .scanW)
  | .scanW =>
      .pop .inp (fun v o => (o.isSome, v.2)) <|
      .branch Prod.fst
        (.push .work (fun _ => true) <|
         .pop .inp (fun v o => (o.getD false, v.2)) <| .push .work Prod.fst <|
         .pop .inp (fun v o => (o.getD false, v.2)) <| .push .work Prod.fst <|
         .push (.c .W) (fun _ => ()) <| .goto fun _ => .scanW)
        (.goto fun _ => hornWLabel mc mode 0 (.mul .head))
  | .hornW i s =>
      let a := match mode with | none => 0 | some ws => ws.getD i.val 0
      hornS .N .A .Q .AD .TMP a (hornWLabel mc mode i.val)
        (hornWLabel mc mode (i.val + 1) (.mul .head)) s
  | .drainNW => xfer (.c .N) [] .drainNW .cmp
  | .cmp =>
      .pop (.c .W) (fun v o => (o.isSome, v.2)) <| .branch Prod.fst
        (.pop (.c .A) (fun v o => (o.isSome, v.2)) <| .branch Prod.fst
          (.goto fun _ => .cmp)
          (.goto fun _ => .drainW_fail))
        (.goto fun _ => .drainA_pass)
  | .drainA_pass => xfer (.c .A) [] .drainA_pass .loadSim
  | .drainW_fail => xfer (.c .W) [] .drainW_fail .drainWork_fail
  | .drainWork_fail => xfer .work [] .drainWork_fail .timeoutOut
  | .loadSim =>
      .pop .work (fun _ o => match o with
        | none => (false, ⟨0, Nat.zero_lt_succ _⟩)
        | some b => (true, if b then ⟨1, Nat.lt_succ_of_le (one_le_valBound mc)⟩
                           else ⟨0, Nat.zero_lt_succ _⟩)) <|
      .branch Prod.fst
        (.push (.c .N) (fun _ => ()) <|
         if hk0 : mcK0 mc < mcNumStacks mc then
           .push (.sim ⟨mcK0 mc, hk0⟩)
             (fun v => if v.2.val = 1 then ⟨mcInT mc, Nat.lt_succ_of_le (inT_le_valBound mc)⟩
                       else ⟨mcInF mc, Nat.lt_succ_of_le (inF_le_valBound mc)⟩) <|
           .goto fun _ => .loadSim
         else
           .goto fun _ => .loadSim)
        (.goto fun _ => hornTLabel mc mode 0 (.mul .head))
  | .hornT i s =>
      hornS .N .A .Q .AD .TMP ((mcTs mc)[i.val]) (hornTLabel mc mode i.val)
        (hornTLabel mc mode (i.val + 1) (.mul .head)) s
  | .drainNT => xfer (.c .N) [] .drainNT .enterSim
  | .enterSim =>
      .load (fun _ => (false, ⟨mcInitVar mc, Nat.lt_succ_of_le (initVar_le_valBound mc)⟩)) <|
      .goto fun _ => .simStep (clampLbl (mcProg mc).length (mcInitLbl mc))
  | .simStep l =>
      if l.val = 0 then
        .goto fun _ => .haltedDrainA
      else
        .pop (.c .A) (fun v o => (o.isSome, v.2)) <|
        .branch Prod.fst
          (simInstrStmt mc mode (l.val - 1))
          (.goto fun _ => .timeoutOut)
  | .haltedDrainA => xfer (.c .A) [] .haltedDrainA .haltedOut
  | .haltedOut =>
      match mode with
      | none =>
          if mcK1 mc < mcNumStacks mc then
            .goto fun _ => .dec1
          else
            .goto fun _ => drainSimLabel mc none 0
      | some ws =>
          if hk1 : mcK1 mc < mcNumStacks mc then
            .peek (.sim ⟨mcK1 mc, hk1⟩)
              (fun v o => (o.elim false (fun s => decide (s.val = mcOutT mc)), v.2)) <|
            .push .out Prod.fst <|
            .goto fun _ => drainSimLabel mc (some ws) 0
          else
            .push .out (fun _ => false) <|
            .goto fun _ => drainSimLabel mc (some ws) 0
  | .dec1 =>
      if hk1 : mcK1 mc < mcNumStacks mc then
        .pop (.sim ⟨mcK1 mc, hk1⟩) (fun v o => (o.isSome, v.2)) <|
        .branch Prod.fst (.goto fun _ => .dec2) (.goto fun _ => .decRev)
      else
        .goto fun _ => .decRev
  | .dec2 =>
      if hk1 : mcK1 mc < mcNumStacks mc then
        .pop (.sim ⟨mcK1 mc, hk1⟩) (fun _ o => match o with
          | none => (false, ⟨0, Nat.zero_lt_succ _⟩)
          | some s => (true, s)) <|
        .branch Prod.fst (.goto fun _ => .dec3) (.goto fun _ => .decRev)
      else
        .goto fun _ => .decRev
  | .dec3 =>
      if hk1 : mcK1 mc < mcNumStacks mc then
        .pop (.sim ⟨mcK1 mc, hk1⟩) (fun v o => (o.isSome, v.2)) <|
        .branch Prod.fst
          (.push .work (fun v => decide (v.2.val = mcOutT mc)) <| .goto fun _ => .dec1)
          (.goto fun _ => .decRev)
      else
        .goto fun _ => .decRev
  | .decRev =>
      .pop .work (fun _ o => match o with
        | none => (false, ⟨0, Nat.zero_lt_succ _⟩)
        | some b => (true, if b then ⟨1, Nat.lt_succ_of_le (one_le_valBound mc)⟩
                           else ⟨0, Nat.zero_lt_succ _⟩)) <|
      .branch Prod.fst
        (.push .out (fun _ => false) <|
         .push .out (fun v => decide (v.2.val = 1)) <|
         .push .out (fun _ => true) <|
         .goto fun _ => .decRev)
        (.goto fun _ => drainSimLabel mc mode 0)
  | .timeoutOut =>
      match mode with
      | none => .goto fun _ => drainSimLabel mc none 0
      | some ws => .push .out (fun _ => false) <| .goto fun _ => drainSimLabel mc (some ws) 0
  | .drainSim j => xfer (.sim j) [] (.drainSim j) (drainSimLabel mc mode (j.val + 1))
  | .finish => .load (fun _ => (false, ⟨0, Nat.zero_lt_succ _⟩)) .halt

/- #### Shared Phase Lemmas for `sprog` -/

private def emptySim (mc : MachineCode) : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1)) :=
  fun _ => []

private def initSimS (mc : MachineCode) (bits : List Bool) :
    Fin (mcNumStacks mc) → List (Fin (valBound mc + 1)) :=
  fun j => if j.val = mcK0 mc then
    bits.map fun b => if b then ⟨mcInT mc, Nat.lt_succ_of_le (inT_le_valBound mc)⟩
                      else ⟨mcInF mc, Nat.lt_succ_of_le (inF_le_valBound mc)⟩
  else []

private def SimMatch (mc : MachineCode) (S : List (List ℕ))
    (simS : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1))) : Prop :=
  S.length = mcNumStacks mc ∧ ∀ j : Fin (mcNumStacks mc), S.getD j.val [] = (simS j).map Fin.val

private lemma initSimS_match (mc : MachineCode) (bits : List Bool) :
    SimMatch mc (initFlat mc bits).2.2 (initSimS mc bits) := by
  refine ⟨by simp [initFlat], fun j => ?_⟩
  simp only [initFlat, initSimS, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  split_ifs
  · rw [List.map_map]
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  · rfl

private lemma initSimS_len_le (mc : MachineCode) (bits : List Bool) (j : Fin (mcNumStacks mc)) :
    (initSimS mc bits j).length ≤ bits.length := by
  dsimp only [initSimS]; split_ifs <;> simp

private lemma loadSim_run (mc : MachineCode) (mode : Option (List ℕ)) :
    ∀ (w acc : List Bool) (n : ℕ) (v : Bool × Fin (valBound mc + 1)),
      Run (sprog mc mode) (w.length + 1)
        ⟨some .loadSim, v, sview (counts n 0 0) [] [] w (initSimS mc acc)⟩
        ⟨some (hornTLabel mc mode 0 (.mul .head)), (false, ⟨0, Nat.zero_lt_succ _⟩),
          sview (counts (n + w.length) 0 0) [] [] [] (initSimS mc (w.reverse ++ acc))⟩ := by
  intro w
  induction w with
  | nil =>
    intro acc n v
    refine Run.single ?_
    simp [sprog, TM2.stepAux, sview, update_sview_work]
  | cons b w ih =>
    intro acc n v
    let vb : Bool × Fin (valBound mc + 1) :=
      (true, if b then ⟨1, Nat.lt_succ_of_le (one_le_valBound mc)⟩
             else ⟨0, Nat.zero_lt_succ _⟩)
    have hstep : TM2.step (sprog mc mode)
        ⟨some .loadSim, v, sview (counts n 0 0) [] [] (b :: w) (initSimS mc acc)⟩ =
        some ⟨some .loadSim, vb,
          sview (counts (n + 1) 0 0) [] [] w (initSimS mc (b :: acc))⟩ := by
      have hcnt : update (sview (counts n 0 0) [] [] w (initSimS mc acc)) (.c .N)
          (() :: cnt () n) = sview (counts (n + 1) 0 0) [] [] w (initSimS mc acc) := by
        rw [← cnt_succ, update_sview_c, update_counts_N]
      by_cases hk0 : mcK0 mc < mcNumStacks mc
      · simp only [TM2.step, sprog, TM2.stepAux, sview, counts, List.head?_cons, List.tail_cons,
          cond_true, update_sview_work, dif_pos hk0, hcnt, update_sview_sim]
        congr 3; funext j
        by_cases hj : j = ⟨mcK0 mc, hk0⟩
        · subst hj
          simp only [update_self, initSimS, ↓reduceIte, List.map_cons]
          cases b <;> simp
        · have hjv : j.val ≠ mcK0 mc := fun h => hj (Fin.ext h)
          simp [update_of_ne hj, initSimS, hjv]
      · simp only [TM2.step, sprog, TM2.stepAux, sview, counts, List.head?_cons, List.tail_cons,
          cond_true, update_sview_work, dif_neg hk0, hcnt]
        congr 3; funext j
        have hjv : j.val ≠ mcK0 mc := fun h => hk0 (h ▸ j.isLt)
        simp [initSimS, hjv]
    have r2 := ih (b :: acc) (n + 1) vb
    have hfin := Run.head hstep r2
    have heq1 : n + 1 + w.length = n + (b :: w).length := by simp; omega
    have heq2 : w.reverse ++ b :: acc = (b :: w).reverse ++ acc := by simp
    rwa [heq1, heq2] at hfin

private lemma hornT_phase_run (mc : MachineCode) (mode : Option (List ℕ))
    (N : ℕ) (v : Bool × Fin (valBound mc + 1)) (simS : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1))) :
    Run (sprog mc mode) (hornT (mcTs mc) N 0 + (N + 1) + 1)
      ⟨some (hornTLabel mc mode 0 (.mul .head)), v, sview (counts N 0 0) [] [] [] simS⟩
      ⟨some (.simStep (clampLbl (mcProg mc).length (mcInitLbl mc))),
        (false, ⟨mcInitVar mc, Nat.lt_succ_of_le (initVar_le_valBound mc)⟩),
        sview (counts 0 0 (hornVal (mcTs mc) N 0)) [] [] [] simS⟩ := by
  have hr := horner_run (M := sprog mc mode) (b := .N) (acc := .A) (q := .Q) (ad := .AD) (t := .TMP)
    (mcTs mc) (mk := hornTLabel mc mode) (exit := .drainNT)
    (fun i hi s => by
      simp only [hornTLabel, dif_pos hi, sprog]
      by_cases h1 : i + 1 < (mcTs mc).length
      · simp [h1]
      · simp [h1])
    (by decide) (mcTs mc).length 0 (by omega) (counts N 0 0) rfl rfl rfl v [] [] [] simS
  simp only [List.drop_zero, counts, update_counts_A] at hr
  have hlbl : (if 0 < (mcTs mc).length then hornTLabel mc mode 0 (.mul .head) else .drainNT) =
      hornTLabel mc mode 0 (.mul .head) := by
    unfold hornTLabel; split_ifs <;> rfl
  rw [hlbl] at hr
  have hdr := xfer_run (M := sprog mc mode) (self := .drainNT) (next := .enterSim)
    (k := .c .N) (ps := []) rfl (by simp [List.NodupKeys]) (by simp) () N
    (if (mcTs mc).length = 0 then v.1 else false, v.2)
    (sview (counts N 0 (hornVal (mcTs mc) N 0)) [] [] [] simS) rfl
  rw [show addU [] N (update (sview (counts N 0 (hornVal (mcTs mc) N 0)) [] [] [] simS) (.c .N) []) =
    sview (counts 0 0 (hornVal (mcTs mc) N 0)) [] [] [] simS by
    rw [update_sview_c_nil, update_counts_N]; rfl] at hdr
  have hent : Run (sprog mc mode) 1
      ⟨some .enterSim, (false, v.2), sview (counts 0 0 (hornVal (mcTs mc) N 0)) [] [] [] simS⟩
      ⟨some (.simStep (clampLbl (mcProg mc).length (mcInitLbl mc))),
        (false, ⟨mcInitVar mc, Nat.lt_succ_of_le (initVar_le_valBound mc)⟩),
        sview (counts 0 0 (hornVal (mcTs mc) N 0)) [] [] [] simS⟩ :=
    Run.single rfl
  exact ((hr.trans hdr).trans hent).of_eq (by omega)

private lemma stepInstr_var_le (mc : MachineCode) (lIdx v : ℕ) (S : List (List ℕ))
    (hv : v ≤ valBound mc) :
    (stepInstr ((mcProg mc).getD lIdx defaultInstr) v S).2.1 ≤ valBound mc := by
  dsimp only [stepInstr]
  split
  · exact hv
  · exact hv
  · exact tbl1_getD_le_valBound mc lIdx v
  · exact hv
  · exact hv
  · exact tbl2_getD_le_valBound mc lIdx v _
  · exact tbl2_getD_le_valBound mc lIdx v _

private lemma simStep_one (mc : MachineCode) (mode : Option (List ℕ))
    (l v : ℕ) (S : List (List ℕ)) (hl : l ≠ 0) (hv : v ≤ valBound mc)
    (t : ℕ) (b : Bool) (simS : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1)))
    (hS : SimMatch mc S simS) :
    let cfg' := stepFlat (mcProg mc) (l, v, S)
    ∃ (hv' : cfg'.2.1 ≤ valBound mc) (simS' : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1))),
      SimMatch mc cfg'.2.2 simS' ∧
      (∀ j, (simS' j).length ≤ (simS j).length + 1) ∧
      TM2.step (sprog mc mode)
        ⟨some (.simStep (clampLbl (mcProg mc).length l)),
          (b, ⟨v, Nat.lt_succ_of_le hv⟩), sview (counts 0 0 (t + 1)) [] [] [] simS⟩ =
        some ⟨some (.simStep (clampLbl (mcProg mc).length cfg'.1)),
          (true, ⟨cfg'.2.1, Nat.lt_succ_of_le hv'⟩), sview (counts 0 0 t) [] [] [] simS'⟩ := by
  obtain ⟨l0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  have hcl_ne : (clampLbl (mcProg mc).length (l0 + 1)).val ≠ 0 := by
    rw [ne_eq, clampLbl_val_eq_zero_iff]; omega
  have hins_eq : (mcProg mc).getD ((clampLbl (mcProg mc).length (l0 + 1)).val - 1) defaultInstr =
      (mcProg mc).getD l0 defaultInstr := by
    unfold clampLbl
    split_ifs with hle
    · simp
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp), List.getElem?_eq_none (by omega)]
  set lIdx := (clampLbl (mcProg mc).length (l0 + 1)).val - 1 with hlIdx
  have hclk : update (sview (counts 0 0 (t + 1)) [] [] [] simS) (.c .A)
      (sview (counts 0 0 (t + 1)) [] [] [] simS (.c .A)).tail =
      sview (counts 0 0 t) [] [] [] simS := by
    have ht : (sview (counts 0 0 (t + 1)) [] [] [] simS (.c .A)).tail = cnt () t := rfl
    rw [ht, update_sview_c, update_counts_A]
  have hhead : (sview (counts 0 0 (t + 1)) [] [] [] simS (.c .A)).head?.isSome = true := rfl
  have hpre : TM2.step (sprog mc mode)
      ⟨some (.simStep (clampLbl (mcProg mc).length (l0 + 1))),
        (b, ⟨v, Nat.lt_succ_of_le hv⟩), sview (counts 0 0 (t + 1)) [] [] [] simS⟩ =
      some (TM2.stepAux (simInstrStmt mc mode lIdx)
        (true, ⟨v, Nat.lt_succ_of_le hv⟩) (sview (counts 0 0 t) [] [] [] simS)) := by
    simp only [TM2.step, sprog, if_neg hcl_ne, TM2.stepAux, hhead, cond_true, hclk, hlIdx]
  rw [hpre]
  dsimp only [stepFlat]
  rw [← hins_eq]
  have hv' : (stepInstr ((mcProg mc).getD lIdx defaultInstr) v S).2.1 ≤ valBound mc :=
    stepInstr_var_le mc lIdx v S hv
  refine ⟨hv', ?_⟩
  have hcore :
      ∀ (ins : Instr) (hins : ins = (mcProg mc).getD lIdx defaultInstr)
        (hvb : (stepInstr ins v S).2.1 ≤ valBound mc) (tag : ℕ)
        (htag : ((mcProg mc).getD lIdx defaultInstr).1.getD 0 0 = tag),
        ∃ simS' : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1)),
          SimMatch mc (stepInstr ins v S).2.2 simS' ∧
          (∀ j, (simS' j).length ≤ (simS j).length + 1) ∧
          TM2.stepAux (simInstrStmtTag mc mode lIdx tag)
            (true, ⟨v, Nat.lt_succ_of_le hv⟩) (sview (counts 0 0 t) [] [] [] simS) =
          ⟨some (.simStep (clampLbl (mcProg mc).length (stepInstr ins v S).1)),
            (true, ⟨(stepInstr ins v S).2.1, Nat.lt_succ_of_le hvb⟩),
            sview (counts 0 0 t) [] [] [] simS'⟩ := by
    intro ins hins hvb tag htag
    have htag' : ins.1.getD 0 0 = tag := by rw [hins]; exact htag
    match tag with
    | 0 =>
      have hst : stepInstr ins v S = (0, v, S) := by dsimp only [stepInstr]; rw [htag']
      refine ⟨simS, by rw [hst]; exact hS, fun _ => Nat.le_succ _, ?_⟩
      simp only [hst]
      simp only [simInstrStmtTag, TM2.stepAux, clampLbl_zero]
    | 1 =>
      have hst : stepInstr ins v S = (ins.2.1.getD v 0, v, S) := by dsimp only [stepInstr]; rw [htag']
      refine ⟨simS, by rw [hst]; exact hS, fun _ => Nat.le_succ _, ?_⟩
      simp only [hst]
      simp only [hins, simInstrStmtTag, TM2.stepAux]
    | 2 =>
      have hst : stepInstr ins v S = (ins.1.getD 2 0, ins.2.1.getD v 0, S) := by
        dsimp only [stepInstr]; rw [htag']
      refine ⟨simS, by rw [hst]; exact hS, fun _ => Nat.le_succ _, ?_⟩
      simp only [hst]
      simp only [hins, simInstrStmtTag, TM2.stepAux]
    | 3 =>
      have hst : stepInstr ins v S =
          (if ins.2.1.getD v 0 = 0 then ins.1.getD 3 0 else ins.1.getD 2 0, v, S) := by
        dsimp only [stepInstr]; rw [htag']
      refine ⟨simS, by rw [hst]; exact hS, fun _ => Nat.le_succ _, ?_⟩
      simp only [hst]
      simp only [hins, simInstrStmtTag, TM2.stepAux]
    | 4 =>
      set k := ((mcProg mc).getD lIdx defaultInstr).1.getD 1 0
      have hk_eq : ins.1.getD 1 0 = k := by rw [hins]
      have hst : stepInstr ins v S =
          (ins.1.getD 2 0, v, S.set k (ins.2.1.getD v 0 :: S.getD k [])) := by
        dsimp only [stepInstr]; rw [htag', hk_eq]
      by_cases hk : k < mcNumStacks mc
      · let valFin : Fin (valBound mc + 1) :=
          ⟨((mcProg mc).getD lIdx defaultInstr).2.1.getD v 0,
           Nat.lt_succ_of_le (tbl1_getD_le_valBound mc lIdx v)⟩
        let simS' := update simS ⟨k, hk⟩ (valFin :: simS ⟨k, hk⟩)
        refine ⟨simS', ?_, ?_, ?_⟩
        · rw [hst]
          refine ⟨by simp [hS.1], fun j => ?_⟩
          by_cases hjk : j = ⟨k, hk⟩
          · subst hjk
            have hkS : k < S.length := by rw [hS.1]; exact hk
            simp only [simS', update_self, List.map_cons, List.getD_eq_getElem?_getD,
              List.getElem?_set_self hkS, Option.getD_some, valFin, hins]
            exact congrArg (_ :: ·) (by rw [← List.getD_eq_getElem?_getD]; exact hS.2 ⟨k, hk⟩)
          · have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
            rw [list_getD_set_ne S hne]
            simp only [simS', update_of_ne hjk, hS.2 j]
        · intro j
          by_cases hjk : j = ⟨k, hk⟩
          · subst hjk; simp [simS']
          · simp [simS', update_of_ne hjk]
        · simp only [hst]
          have hk' : ((mcProg mc).getD lIdx defaultInstr).1.getD 1 0 < mcNumStacks mc := hk
          simp only [hins, simInstrStmtTag, dif_pos hk', TM2.stepAux, update_sview_sim,
            simS', valFin, sview, k]
      · have hset : S.set k (ins.2.1.getD v 0 :: S.getD k []) = S :=
          List.set_eq_of_length_le (by rw [hS.1]; omega)
        refine ⟨simS, by rw [hst, hset]; exact hS, fun _ => Nat.le_succ _, ?_⟩
        simp only [hst]
        have hk' : ¬((mcProg mc).getD lIdx defaultInstr).1.getD 1 0 < mcNumStacks mc := hk
        simp only [hins, simInstrStmtTag, dif_neg hk', TM2.stepAux]
    | 5 =>
      set k := ((mcProg mc).getD lIdx defaultInstr).1.getD 1 0
      have hk_eq : ins.1.getD 1 0 = k := by rw [hins]
      have hst : stepInstr ins v S =
          (ins.1.getD 2 0, (ins.2.2.getD v []).getD ((S.getD k []).head?.getD 0) 0, S) := by
        dsimp only [stepInstr]; rw [htag', hk_eq]
      by_cases hk : k < mcNumStacks mc
      · have htop : (S.getD k []).head?.getD 0 = (simS ⟨k, hk⟩).head?.elim 0 Fin.val := by
          rw [hS.2 ⟨k, hk⟩]
          cases simS ⟨k, hk⟩ <;> rfl
        refine ⟨simS, by rw [hst]; exact hS, fun _ => Nat.le_succ _, ?_⟩
        simp only [hst, htop]
        have hk' : ((mcProg mc).getD lIdx defaultInstr).1.getD 1 0 < mcNumStacks mc := hk
        simp only [hins, simInstrStmtTag, dif_pos hk', TM2.stepAux, sview, k]
      · have htop : (S.getD k []).head?.getD 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hS.1]; omega)]
          rfl
        refine ⟨simS, by rw [hst]; exact hS, fun _ => Nat.le_succ _, ?_⟩
        simp only [hst, htop]
        have hk' : ¬((mcProg mc).getD lIdx defaultInstr).1.getD 1 0 < mcNumStacks mc := hk
        simp only [hins, simInstrStmtTag, dif_neg hk', TM2.stepAux]
    | n + 6 =>
      set k := ((mcProg mc).getD lIdx defaultInstr).1.getD 1 0
      have hk_eq : ins.1.getD 1 0 = k := by rw [hins]
      have hst : stepInstr ins v S =
          (ins.1.getD 2 0, (ins.2.2.getD v []).getD ((S.getD k []).head?.getD 0) 0,
            S.set k (S.getD k []).tail) := by
        dsimp only [stepInstr]; rw [htag', hk_eq]
      by_cases hk : k < mcNumStacks mc
      · have htop : (S.getD k []).head?.getD 0 = (simS ⟨k, hk⟩).head?.elim 0 Fin.val := by
          rw [hS.2 ⟨k, hk⟩]
          cases simS ⟨k, hk⟩ <;> rfl
        let simS' := update simS ⟨k, hk⟩ (simS ⟨k, hk⟩).tail
        refine ⟨simS', ?_, ?_, ?_⟩
        · rw [hst]
          refine ⟨by simp [hS.1], fun j => ?_⟩
          by_cases hjk : j = ⟨k, hk⟩
          · subst hjk
            have hkS : k < S.length := by rw [hS.1]; exact hk
            simp only [simS', update_self, List.getD_eq_getElem?_getD, List.getElem?_set_self hkS,
              Option.getD_some]
            rw [← List.getD_eq_getElem?_getD, hS.2 ⟨k, hk⟩, List.map_tail]
          · have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
            rw [list_getD_set_ne S hne]
            simp only [simS', update_of_ne hjk, hS.2 j]
        · intro j
          by_cases hjk : j = ⟨k, hk⟩
          · subst hjk; simp [simS']; omega
          · simp [simS', update_of_ne hjk]
        · simp only [hst, htop]
          have hk' : ((mcProg mc).getD lIdx defaultInstr).1.getD 1 0 < mcNumStacks mc := hk
          simp only [hins, simInstrStmtTag, dif_pos hk', TM2.stepAux, sview,
            update_sview_sim, simS', k]
      · have htop : (S.getD k []).head?.getD 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hS.1]; omega)]
          rfl
        have hset : S.set k (S.getD k []).tail = S :=
          List.set_eq_of_length_le (by rw [hS.1]; omega)
        refine ⟨simS, by rw [hst, hset]; exact hS, fun _ => Nat.le_succ _, ?_⟩
        simp only [hst, htop]
        have hk' : ¬((mcProg mc).getD lIdx defaultInstr).1.getD 1 0 < mcNumStacks mc := hk
        simp only [hins, simInstrStmtTag, dif_neg hk', TM2.stepAux]
  obtain ⟨simS', hSm, hlen', heq⟩ :=
    hcore ((mcProg mc).getD lIdx defaultInstr) rfl hv'
      (((mcProg mc).getD lIdx defaultInstr).1.getD 0 0) rfl
  exact ⟨simS', hSm, hlen', congrArg some heq⟩

private lemma simLoop_run (mc : MachineCode) (mode : Option (List ℕ)) :
    ∀ (t : ℕ) (cfg : FlatCfg) (hv : cfg.2.1 ≤ valBound mc) (b : Bool)
      (simS : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1))),
      SimMatch mc cfg.2.2 simS →
      let fin := (stepFlat (mcProg mc))^[t] cfg
      ∃ (steps rem : ℕ) (v' : Bool × Fin (valBound mc + 1))
        (simS' : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1))),
        steps ≤ t + 1 ∧ rem ≤ t ∧
        SimMatch mc fin.2.2 simS' ∧
        (∀ j, (simS' j).length ≤ (simS j).length + t) ∧
        Run (sprog mc mode) steps
          ⟨some (.simStep (clampLbl (mcProg mc).length cfg.1)),
            (b, ⟨cfg.2.1, Nat.lt_succ_of_le hv⟩), sview (counts 0 0 t) [] [] [] simS⟩
          ⟨some (if fin.1 = 0 then .haltedDrainA else .timeoutOut), v',
            sview (counts 0 0 (if fin.1 = 0 then rem else 0)) [] [] [] simS'⟩ := by
  intro t
  induction t with
  | zero =>
    intro ⟨l, v, S⟩ hv b simS hS
    simp only [Function.iterate_zero_apply]
    by_cases hl : l = 0
    · subst hl
      refine ⟨1, 0, (b, ⟨v, Nat.lt_succ_of_le hv⟩), simS, le_rfl, le_rfl, hS,
        fun _ => le_rfl, ?_⟩
      simp only [↓reduceIte, clampLbl_zero]
      exact Run.single (by simp [sprog, TM2.stepAux])
    · have hcl : (clampLbl (mcProg mc).length l).val ≠ 0 := by
        rw [ne_eq, clampLbl_val_eq_zero_iff]; exact hl
      refine ⟨1, 0, (false, ⟨v, Nat.lt_succ_of_le hv⟩), simS, le_rfl, le_rfl, hS,
        fun _ => le_rfl, ?_⟩
      simp only [hl, ↓reduceIte]
      refine Run.single ?_
      simp only [sprog, if_neg hcl, TM2.stepAux, sview, counts, cnt_zero, List.head?_nil,
        Option.isSome_none, List.tail_nil, cond_false]
      rw [update_sview_c_nil, update_counts_A]
  | succ t ih =>
    intro ⟨l, v, S⟩ hv b simS hS
    by_cases hl : l = 0
    · subst hl
      have hfin : (stepFlat (mcProg mc))^[t + 1] (0, v, S) = (0, v, S) :=
        stepFlat_zero_iter (mcProg mc) (t + 1) v S
      simp only [hfin, ↓reduceIte, clampLbl_zero]
      refine ⟨1, t + 1, (b, ⟨v, Nat.lt_succ_of_le hv⟩), simS, by omega, le_rfl, hS,
        fun _ => Nat.le_add_right _ _, ?_⟩
      exact Run.single (by simp [sprog, TM2.stepAux])
    · obtain ⟨hv', simS₁, hS₁, hlen₁, hstep⟩ := simStep_one mc mode l v S hl hv t b simS hS
      set cfg' := stepFlat (mcProg mc) (l, v, S)
      obtain ⟨steps', rem', v', simS', hst', hrem', hS', hlen', hrun'⟩ :=
        ih cfg' hv' true simS₁ hS₁
      have hfin_eq : (stepFlat (mcProg mc))^[t + 1] (l, v, S) = (stepFlat (mcProg mc))^[t] cfg' :=
        Function.iterate_succ_apply (stepFlat (mcProg mc)) t (l, v, S)
      refine ⟨steps' + 1, rem', v', simS', by omega, by omega, ?_, ?_, ?_⟩
      · simpa [hfin_eq] using hS'
      · intro j; have := hlen' j; have := hlen₁ j; omega
      · simpa [hfin_eq] using Run.head hstep hrun'

private lemma drainSim_run (mc : MachineCode) (mode : Option (List ℕ)) (M : ℕ) :
    ∀ (j i : ℕ), i + j = mcNumStacks mc →
      ∀ (v : Bool × Fin (valBound mc + 1)) (o : List Bool)
        (simS : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1))),
      (∀ k : Fin (mcNumStacks mc), k.val < i → simS k = []) →
      (∀ k : Fin (mcNumStacks mc), (simS k).length ≤ M) →
      ∃ (steps : ℕ) (v' : Bool × Fin (valBound mc + 1)),
        steps ≤ j * (M + 1) ∧
        Run (sprog mc mode) steps
          ⟨some (drainSimLabel mc mode i), v, sview (counts 0 0 0) [] o [] simS⟩
          ⟨some .finish, v', sview (counts 0 0 0) [] o [] (emptySim mc)⟩ := by
  intro j
  induction j with
  | zero =>
    intro i hi v o simS hempty _
    have hlab : drainSimLabel mc mode i = .finish := by
      unfold drainSimLabel; rw [dif_neg (by omega)]
    have hsim : simS = emptySim mc := by
      funext k; exact hempty k (by omega)
    rw [hlab, hsim]
    exact ⟨0, v, by simp, Run.zero _⟩
  | succ j ih =>
    intro i hi v o simS hempty hlen
    have hlt : i < mcNumStacks mc := by omega
    have hlab : drainSimLabel mc mode i = .drainSim ⟨i, hlt⟩ := by
      unfold drainSimLabel; rw [dif_pos hlt]
    rw [hlab]
    have r1 := xfer_drain_run (M := sprog mc mode) (self := .drainSim ⟨i, hlt⟩)
      (next := drainSimLabel mc mode (i + 1)) (k := .sim ⟨i, hlt⟩) rfl
      (simS ⟨i, hlt⟩) v (sview (counts 0 0 0) [] o [] simS) rfl
    rw [update_sview_sim] at r1
    set simS' := update simS ⟨i, hlt⟩ []
    have hempty' : ∀ k : Fin (mcNumStacks mc), k.val < i + 1 → simS' k = [] := by
      intro k hk
      by_cases hki : k = ⟨i, hlt⟩
      · subst hki; simp [simS']
      · have hlti : k.val < i := by
          have hne : k.val ≠ i := fun h => hki (Fin.ext h)
          omega
        simp [simS', update_of_ne hki, hempty k hlti]
    have hlen' : ∀ k : Fin (mcNumStacks mc), (simS' k).length ≤ M := by
      intro k
      by_cases hki : k = ⟨i, hlt⟩
      · subst hki; simp [simS']
      · simp [simS', update_of_ne hki, hlen k]
    obtain ⟨steps', v', hst', r2⟩ := ih (i + 1) (by omega) (false, v.2) o simS' hempty' hlen'
    refine ⟨(simS ⟨i, hlt⟩).length + 1 + steps', v', ?_, r1.trans r2⟩
    have h1 := hlen ⟨i, hlt⟩
    rw [Nat.succ_mul]; omega

private lemma decTriples_run (mc : MachineCode) (hk1 : mcK1 mc < mcNumStacks mc) :
    ∀ (l : List (Fin (valBound mc + 1))) (acc : List Bool) (v : Bool × Fin (valBound mc + 1))
      (simS : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1))),
      simS ⟨mcK1 mc, hk1⟩ = l →
      ∃ v', Run (sprog mc none) (l.length + 1)
        ⟨some .dec1, v, sview (counts 0 0 0) [] [] acc simS⟩
        ⟨some .decRev, v',
          sview (counts 0 0 0) [] []
            ((decodeTriplesRec (mcOutT mc) (l.map Fin.val)).reverse ++ acc)
            (update simS ⟨mcK1 mc, hk1⟩ [])⟩ := by
  intro l
  match l with
  | [] =>
    intro acc v simS hSk
    refine ⟨(false, v.2), Run.single ?_⟩
    have hu : update simS ⟨mcK1 mc, hk1⟩ [] = simS := by rw [← hSk, update_eq_self]
    simp [sprog, dif_pos hk1, TM2.stepAux, sview, hSk, update_sview_sim, hu, decodeTriplesRec]
  | [a] =>
    intro acc v simS hSk
    have r1 : Run (sprog mc none) 1
        ⟨some .dec1, v, sview (counts 0 0 0) [] [] acc simS⟩
        ⟨some .dec2, (true, v.2), sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ [])⟩ :=
      Run.single (by simp [sprog, dif_pos hk1, TM2.stepAux, sview, hSk, update_sview_sim])
    have r2 : Run (sprog mc none) 1
        ⟨some .dec2, (true, v.2), sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ [])⟩
        ⟨some .decRev, (false, ⟨0, Nat.zero_lt_succ _⟩),
          sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ [])⟩ :=
      Run.single (by simp [sprog, dif_pos hk1, TM2.stepAux, sview, update_sview_sim])
    exact ⟨_, (r1.trans r2).of_eq (by simp)⟩
  | [a, b] =>
    intro acc v simS hSk
    have r1 : Run (sprog mc none) 1
        ⟨some .dec1, v, sview (counts 0 0 0) [] [] acc simS⟩
        ⟨some .dec2, (true, v.2), sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ [b])⟩ :=
      Run.single (by simp [sprog, dif_pos hk1, TM2.stepAux, sview, hSk, update_sview_sim])
    have r2 : Run (sprog mc none) 1
        ⟨some .dec2, (true, v.2), sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ [b])⟩
        ⟨some .dec3, (true, b), sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ [])⟩ :=
      Run.single (by simp [sprog, dif_pos hk1, TM2.stepAux, sview, update_sview_sim])
    have r3 : Run (sprog mc none) 1
        ⟨some .dec3, (true, b), sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ [])⟩
        ⟨some .decRev, (false, b), sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ [])⟩ :=
      Run.single (by simp [sprog, dif_pos hk1, TM2.stepAux, sview, update_sview_sim])
    exact ⟨_, ((r1.trans r2).trans r3).of_eq (by simp)⟩
  | a :: b :: c :: rest =>
    intro acc v simS hSk
    have r1 : Run (sprog mc none) 1
        ⟨some .dec1, v, sview (counts 0 0 0) [] [] acc simS⟩
        ⟨some .dec2, (true, v.2),
          sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ (b :: c :: rest))⟩ :=
      Run.single (by simp [sprog, dif_pos hk1, TM2.stepAux, sview, hSk, update_sview_sim])
    have r2 : Run (sprog mc none) 1
        ⟨some .dec2, (true, v.2),
          sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ (b :: c :: rest))⟩
        ⟨some .dec3, (true, b),
          sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ (c :: rest))⟩ :=
      Run.single (by simp [sprog, dif_pos hk1, TM2.stepAux, sview, update_sview_sim])
    have r3 : Run (sprog mc none) 1
        ⟨some .dec3, (true, b),
          sview (counts 0 0 0) [] [] acc (update simS ⟨mcK1 mc, hk1⟩ (c :: rest))⟩
        ⟨some .dec1, (true, b),
          sview (counts 0 0 0) [] [] (decide (b.val = mcOutT mc) :: acc)
            (update simS ⟨mcK1 mc, hk1⟩ rest)⟩ :=
      Run.single (by
        simp [sprog, dif_pos hk1, TM2.stepAux, sview, update_sview_sim, update_sview_work])
    obtain ⟨v', r4⟩ := decTriples_run mc hk1 rest (decide (b.val = mcOutT mc) :: acc) (true, b)
      (update simS ⟨mcK1 mc, hk1⟩ rest) (update_self _ _ _)
    rw [update_idem] at r4
    have hrun := (((r1.trans r2).trans r3).trans r4).of_eq
      (show 1 + 1 + 1 + (rest.length + 1) = (a :: b :: c :: rest).length + 1 by simp; omega)
    have hacc : (decodeTriplesRec (mcOutT mc) (rest.map Fin.val)).reverse ++
        decide (b.val = mcOutT mc) :: acc =
        (decodeTriplesRec (mcOutT mc) ((a :: b :: c :: rest).map Fin.val)).reverse ++ acc := by
      simp [decodeTriplesRec, List.append_assoc]
    rw [hacc] at hrun
    exact ⟨v', hrun⟩

private lemma decRev_run (mc : MachineCode) :
    ∀ (w o : List Bool) (v : Bool × Fin (valBound mc + 1))
      (simS : Fin (mcNumStacks mc) → List (Fin (valBound mc + 1))),
      Run (sprog mc none) (w.length + 1)
        ⟨some .decRev, v, sview (counts 0 0 0) [] o w simS⟩
        ⟨some (drainSimLabel mc none 0), (false, ⟨0, Nat.zero_lt_succ _⟩),
          sview (counts 0 0 0) [] (bitEncode w.reverse ++ o) [] simS⟩ := by
  intro w
  induction w with
  | nil =>
    intro o v simS
    refine Run.single ?_
    simp [sprog, TM2.stepAux, sview, update_sview_work]
    rfl
  | cons b w ih =>
    intro o v simS
    let vb : Bool × Fin (valBound mc + 1) :=
      (true, if b then ⟨1, Nat.lt_succ_of_le (one_le_valBound mc)⟩
             else ⟨0, Nat.zero_lt_succ _⟩)
    have hstep : TM2.step (sprog mc none)
        ⟨some .decRev, v, sview (counts 0 0 0) [] o (b :: w) simS⟩ =
        some ⟨some .decRev, vb,
          sview (counts 0 0 0) [] (true :: b :: false :: o) w simS⟩ := by
      simp only [TM2.step, sprog, TM2.stepAux, sview, List.head?_cons, List.tail_cons, cond_true,
        update_sview_work, update_sview_out, vb]
      cases b <;> simp
    have r2 := ih (true :: b :: false :: o) vb simS
    have hfin := Run.head hstep r2
    have heq : bitEncode w.reverse ++ true :: b :: false :: o =
        bitEncode (b :: w).reverse ++ o := by
      have hbe : ∀ l₁ l₂ : List Bool, bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
        intro l₁ l₂
        induction l₁ with
        | nil => rfl
        | cons x xs ihx => simp [bitEncode_listBool_cons, ihx]
      rw [List.reverse_cons, hbe, List.append_assoc]
      congr 1
    rwa [heq] at hfin

private lemma startF_run (mc : MachineCode) :
    ∀ (inp work : List Bool) (v : Bool × Fin (valBound mc + 1)),
      Run (sprog mc none) (inp.length + 1)
        ⟨some .start, v, sview (counts 0 0 0) inp [] work (emptySim mc)⟩
        ⟨some .loadSim, (false, ⟨0, Nat.zero_lt_succ _⟩),
          sview (counts 0 0 0) [] [] (inp.reverse ++ work) (emptySim mc)⟩ := by
  intro inp
  induction inp with
  | nil =>
    intro work v
    refine Run.single ?_
    simp [sprog, TM2.stepAux, sview, update_sview_inp]
  | cons b inp ih =>
    intro work v
    let vb : Bool × Fin (valBound mc + 1) :=
      (true, if b then ⟨1, Nat.lt_succ_of_le (one_le_valBound mc)⟩
             else ⟨0, Nat.zero_lt_succ _⟩)
    have hstep : TM2.step (sprog mc none)
        ⟨some .start, v, sview (counts 0 0 0) (b :: inp) [] work (emptySim mc)⟩ =
        some ⟨some .start, vb,
          sview (counts 0 0 0) inp [] (b :: work) (emptySim mc)⟩ := by
      simp only [TM2.step, sprog, TM2.stepAux, sview, List.head?_cons, List.tail_cons, cond_true,
        update_sview_inp, update_sview_work, vb]
      cases b <;> simp
    have r2 := ih (b :: work) vb
    have hfin := Run.head hstep r2
    have heq : inp.reverse ++ b :: work = (b :: inp).reverse ++ work := by
      simp [List.append_assoc]
    rwa [heq] at hfin

private theorem isPolyTime_F_core (mc : MachineCode) : IsPolyTime (F_core mc) := by
  obtain ⟨PT, hPT⟩ := NatPoly.hornT (mcTs mc) (NatPoly.const 0)
  obtain ⟨QT, hQT⟩ := NatPoly.hornVal (mcTs mc) (NatPoly.const 0)
  let Bpoly : Polynomial ℕ :=
    Polynomial.C 20 + Polynomial.C (mcNumStacks mc + 6) * Polynomial.X +
      PT + Polynomial.C (mcNumStacks mc + 5) * QT + Polynomial.C (mcNumStacks mc)
  let tm : FinTM2 := {
    K := SStack (mcNumStacks mc)
    k₀ := .inp
    k₁ := .out
    Γ := SGamma (mcNumStacks mc) (valBound mc)
    Λ := SLabel mc none
    main := .start
    σ := Bool × Fin (valBound mc + 1)
    initialState := (false, ⟨0, Nat.zero_lt_succ _⟩)
    m := sprog mc none
  }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Bpoly
    outputsFun := fun x => by
      have hExists : ∃ steps : ℕ,
          steps ≤ Bpoly.eval (bitEncode x).length ∧
          Run (sprog mc none) steps
            (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode x)))
            (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (F_core mc x)))) := by
        set bits := bitEncode x
        set N := bits.length
        set T := hornVal (mcTs mc) N 0
        set fin := runFlat mc bits
        have hinit : initList tm (List.map (Equiv.refl Bool).invFun bits) =
            ⟨some .start, (false, ⟨0, Nat.zero_lt_succ _⟩),
              sview (counts 0 0 0) bits [] [] (emptySim mc)⟩ := by
          change initList tm (List.map id bits) = _
          simp only [List.map_id]; unfold initList; congr 1; funext k
          cases k with
          | inp | out | work | sim _ => simp [tm, sview, emptySim]
          | c z => cases z <;> simp [tm, sview, counts]
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (F_core mc x))) =
            ⟨none, (false, ⟨0, Nat.zero_lt_succ _⟩),
              sview (counts 0 0 0) [] (bitEncode (F_core mc x)) [] (emptySim mc)⟩ := by
          change haltList tm (List.map id (bitEncode (F_core mc x))) = _
          simp only [List.map_id]; unfold haltList; congr 1; funext k
          cases k with
          | inp | out | work | sim _ => simp [tm, sview, emptySim]
          | c z => cases z <;> simp [tm, sview, counts]
        rw [hinit, hhalt]
        have r1 := startF_run mc bits [] (false, ⟨0, Nat.zero_lt_succ _⟩)
        simp only [List.append_nil] at r1
        have r2 := loadSim_run mc none bits.reverse [] 0 (false, ⟨0, Nat.zero_lt_succ _⟩)
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Nat.zero_add] at r2
        have hinit_empty : initSimS mc [] = emptySim mc := by
          funext j; simp [initSimS, emptySim]
        rw [hinit_empty] at r2
        have r3 := hornT_phase_run mc none N (false, ⟨0, Nat.zero_lt_succ _⟩) (initSimS mc bits)
        obtain ⟨steps4, rem4, v4, simS4, hst4, hrem4, hmatch4, hlen4, r4⟩ :=
          simLoop_run mc none T (initFlat mc bits) (initVar_le_valBound mc) false
            (initSimS mc bits) (initSimS_match mc bits)
        have hlen4_bound : ∀ j : Fin (mcNumStacks mc), (simS4 j).length ≤ N + T := fun j => by
          have := hlen4 j; have := initSimS_len_le mc bits j; omega
        have hfin_def : (stepFlat (mcProg mc))^[T] (initFlat mc bits) = fin := rfl
        rw [hfin_def] at hmatch4 r4
        have hpost : ∃ (steps5 : ℕ) (v5 : Bool × Fin (valBound mc + 1)),
            steps5 ≤ T + 1 + 2 * (N + T) + 5 + mcNumStacks mc * (N + T + 1) ∧
            Run (sprog mc none) steps5
              ⟨some (if fin.1 = 0 then .haltedDrainA else .timeoutOut), v4,
                sview (counts 0 0 (if fin.1 = 0 then rem4 else 0)) [] [] [] simS4⟩
              ⟨some .finish, v5, sview (counts 0 0 0) [] (bitEncode (F_core mc x)) [] (emptySim mc)⟩ := by
          by_cases h0 : fin.1 = 0
          · simp only [if_pos h0]
            have hF : F_core mc x = decodeTriples (mcOutT mc) (fin.2.2.getD (mcK1 mc) []) := by
              simp [F_core, fin, bits, h0]
            rw [hF]
            have rA := xfer_run (M := sprog mc none) (self := .haltedDrainA) (next := .haltedOut)
              (k := .c .A) (ps := []) rfl (by simp [List.NodupKeys]) (by simp) () rem4 v4
              (sview (counts 0 0 rem4) [] [] [] simS4) rfl
            rw [show addU [] rem4 (update (sview (counts 0 0 rem4) [] [] [] simS4) (.c .A) []) =
              sview (counts 0 0 0) [] [] [] simS4 by
              rw [update_sview_c_nil, update_counts_A]; rfl] at rA
            by_cases hk1 : mcK1 mc < mcNumStacks mc
            · have rOut : Run (sprog mc none) 1
                  ⟨some .haltedOut, (false, v4.2), sview (counts 0 0 0) [] [] [] simS4⟩
                  ⟨some .dec1, (false, v4.2), sview (counts 0 0 0) [] [] [] simS4⟩ :=
                Run.single (by simp [sprog, if_pos hk1, TM2.stepAux])
              obtain ⟨vDec, rDec⟩ := decTriples_run mc hk1 (simS4 ⟨mcK1 mc, hk1⟩) [] (false, v4.2) simS4 rfl
              simp only [List.append_nil] at rDec
              have hdec_eq : decodeTriplesRec (mcOutT mc) ((simS4 ⟨mcK1 mc, hk1⟩).map Fin.val) =
                  decodeTriples (mcOutT mc) (fin.2.2.getD (mcK1 mc) []) := by
                rw [decodeTriplesRec_eq, hmatch4.2 ⟨mcK1 mc, hk1⟩]
              rw [hdec_eq] at rDec
              have rRev := decRev_run mc
                (decodeTriples (mcOutT mc) (fin.2.2.getD (mcK1 mc) [])).reverse [] vDec
                (update simS4 ⟨mcK1 mc, hk1⟩ [])
              simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at rRev
              have hlen_upd : ∀ k : Fin (mcNumStacks mc),
                  (update simS4 ⟨mcK1 mc, hk1⟩ [] k).length ≤ N + T := fun k => by
                by_cases hkk : k = ⟨mcK1 mc, hk1⟩
                · subst hkk; simp
                · simp [update_of_ne hkk, hlen4_bound k]
              obtain ⟨stepsD, vD, hstD, rD⟩ := drainSim_run mc none (N + T) (mcNumStacks mc) 0
                (by omega) _ (bitEncode (decodeTriples (mcOutT mc) (fin.2.2.getD (mcK1 mc) [])))
                (update simS4 ⟨mcK1 mc, hk1⟩ []) (fun _ h => by omega) hlen_upd
              have hlen_dec : (decodeTriples (mcOutT mc) (fin.2.2.getD (mcK1 mc) [])).length ≤ N + T := by
                have h1 := decodeTriples_length_le (mcOutT mc) (fin.2.2.getD (mcK1 mc) [])
                have h2 : (fin.2.2.getD (mcK1 mc) []).length = (simS4 ⟨mcK1 mc, hk1⟩).length := by
                  rw [hmatch4.2 ⟨mcK1 mc, hk1⟩, List.length_map]
                have h3 := hlen4_bound ⟨mcK1 mc, hk1⟩
                omega
              have hlen_k1 : (simS4 ⟨mcK1 mc, hk1⟩).length ≤ N + T := hlen4_bound ⟨mcK1 mc, hk1⟩
              refine ⟨_, vD, ?_, ((((rA.trans rOut).trans rDec).trans rRev).trans rD)⟩
              omega
            · have rOut : Run (sprog mc none) 1
                  ⟨some .haltedOut, (false, v4.2), sview (counts 0 0 0) [] [] [] simS4⟩
                  ⟨some (drainSimLabel mc none 0), (false, v4.2), sview (counts 0 0 0) [] [] [] simS4⟩ :=
                Run.single (by simp [sprog, if_neg hk1, TM2.stepAux])
              have hnil : fin.2.2.getD (mcK1 mc) [] = [] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hmatch4.1]; omega)]
                rfl
              have hdec_nil : bitEncode (decodeTriples (mcOutT mc) (fin.2.2.getD (mcK1 mc) [])) = [] := by
                rw [hnil]; rfl
              rw [hdec_nil]
              obtain ⟨stepsD, vD, hstD, rD⟩ := drainSim_run mc none (N + T) (mcNumStacks mc) 0
                (by omega) (false, v4.2) [] simS4 (fun _ h => by omega) hlen4_bound
              refine ⟨_, vD, by omega, (rA.trans rOut).trans rD⟩
          · simp only [if_neg h0]
            have hF : F_core mc x = [] := by simp [F_core, fin, bits, h0]
            rw [hF]
            have hbe : bitEncode ([] : List Bool) = [] := rfl
            rw [hbe]
            have rOut : Run (sprog mc none) 1
                ⟨some .timeoutOut, v4, sview (counts 0 0 0) [] [] [] simS4⟩
                ⟨some (drainSimLabel mc none 0), v4, sview (counts 0 0 0) [] [] [] simS4⟩ :=
              Run.single rfl
            obtain ⟨stepsD, vD, hstD, rD⟩ := drainSim_run mc none (N + T) (mcNumStacks mc) 0
              (by omega) v4 [] simS4 (fun _ h => by omega) hlen4_bound
            refine ⟨_, vD, by omega, rOut.trans rD⟩
        obtain ⟨steps5, v5, hst5, r5⟩ := hpost
        have r6 : Run (sprog mc none) 1
            ⟨some .finish, v5, sview (counts 0 0 0) [] (bitEncode (F_core mc x)) [] (emptySim mc)⟩
            ⟨none, (false, ⟨0, Nat.zero_lt_succ _⟩),
              sview (counts 0 0 0) [] (bitEncode (F_core mc x)) [] (emptySim mc)⟩ :=
          Run.single rfl
        have hfull := ((((r1.trans r2).trans r3).trans r4).trans r5).trans r6
        refine ⟨_, ?_, hfull⟩
        have hPTN : hornT (mcTs mc) N 0 = PT.eval N := hPT N
        have hQTN : T = QT.eval N := hQT N
        simp only [Bpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, ← hPTN, ← hQTN]
        have hmul1 : mcNumStacks mc * (N + T + 1) =
            mcNumStacks mc * N + mcNumStacks mc * T + mcNumStacks mc := by ring
        have hmul2 : (mcNumStacks mc + 6) * N = mcNumStacks mc * N + 6 * N := by ring
        have hmul3 : (mcNumStacks mc + 5) * T = mcNumStacks mc * T + 5 * T := by ring
        omega
      exact {
        steps := Classical.choose hExists
        evals_in_steps := (Classical.choose_spec hExists).2
        steps_le_m := (Classical.choose_spec hExists).1
      } }⟩

private def cmpSteps : ℕ → ℕ → ℕ
  | 0, a => a + 2
  | w + 1, 0 => w + 2
  | w + 1, a + 1 => cmpSteps w a + 1

private lemma cmpSteps_le : ∀ w a : ℕ, cmpSteps w a ≤ w + a + 2
  | 0, a => by simp [cmpSteps]
  | w + 1, 0 => by simp [cmpSteps]
  | w + 1, a + 1 => by
    have ih := cmpSteps_le w a
    simp only [cmpSteps]
    omega

private lemma scanX_run (mc : MachineCode) (ws : List ℕ) :
    ∀ (x rest work : List Bool) (n : ℕ) (v : Bool × Fin (valBound mc + 1)),
      ∃ v', Run (sprog mc (some ws)) (x.length + 1)
        ⟨some .start, v, sview (counts n 0 0) (delimit (bitEncode x) ++ rest) [] work (emptySim mc)⟩
        ⟨some .scanW, v',
          sview (counts (n + x.length) 0 0) rest []
            ((delimit (bitEncode x)).reverse ++ work) (emptySim mc)⟩ := by
  intro x
  induction x with
  | nil =>
    intro rest work n v
    refine ⟨(false, v.2), Run.single ?_⟩
    simp only [sprog, TM2.stepAux, bitEncode, BitstringEncoding.toEncoding, List.map_nil,
      List.flatten_nil, delimit, List.singleton_append, sview, List.head?_cons, Option.getD_some,
      List.tail_cons, cond_false, update_sview_inp, update_sview_work, List.reverse_singleton,
      List.length_nil, Nat.add_zero]
  | cons b x ih =>
    intro rest work n v
    have hdel : delimit (bitEncode (b :: x)) =
        true :: true :: true :: b :: true :: false :: delimit (bitEncode x) := by
      rw [bitEncode_listBool_cons]; rfl
    have hstep : TM2.step (sprog mc (some ws))
        ⟨some .start, v, sview (counts n 0 0) (delimit (bitEncode (b :: x)) ++ rest) [] work (emptySim mc)⟩ =
        some ⟨some .start, (false, v.2),
          sview (counts (n + 1) 0 0) (delimit (bitEncode x) ++ rest) []
            (false :: true :: b :: true :: true :: true :: work) (emptySim mc)⟩ := by
      rw [hdel]
      simp only [TM2.step, sprog, TM2.stepAux, List.cons_append, sview, counts, List.head?_cons,
        Option.getD_some, List.tail_cons, cond_true, update_sview_inp, update_sview_work]
      rw [← cnt_succ, update_sview_c, update_counts_N]
    obtain ⟨v', r2⟩ := ih rest (false :: true :: b :: true :: true :: true :: work) (n + 1) (false, v.2)
    have hfin := Run.head hstep r2
    have heq1 : n + 1 + x.length = n + (b :: x).length := by simp; omega
    have heq2 : (delimit (bitEncode x)).reverse ++ false :: true :: b :: true :: true :: true :: work =
        (delimit (bitEncode (b :: x))).reverse ++ work := by
      rw [hdel]; simp [List.append_assoc]
    rw [heq1, heq2] at hfin
    exact ⟨v', hfin⟩

private lemma scanW_run (mc : MachineCode) (ws : List ℕ) :
    ∀ (w work : List Bool) (n m : ℕ) (v : Bool × Fin (valBound mc + 1)),
      Run (sprog mc (some ws)) (w.length + 1)
        ⟨some .scanW, v, sview (counts n m 0) (bitEncode w) [] work (emptySim mc)⟩
        ⟨some (hornWLabel mc (some ws) 0 (.mul .head)), (false, v.2),
          sview (counts n (m + w.length) 0) [] [] ((bitEncode w).reverse ++ work) (emptySim mc)⟩ := by
  intro w
  induction w with
  | nil =>
    intro work n m v
    refine Run.single ?_
    simp [sprog, TM2.stepAux, sview, update_sview_inp, bitEncode, BitstringEncoding.toEncoding]
  | cons b w ih =>
    intro work n m v
    have hstep : TM2.step (sprog mc (some ws))
        ⟨some .scanW, v, sview (counts n m 0) (bitEncode (b :: w)) [] work (emptySim mc)⟩ =
        some ⟨some .scanW, (false, v.2),
          sview (counts n (m + 1) 0) (bitEncode w) [] (false :: b :: true :: work) (emptySim mc)⟩ := by
      rw [bitEncode_listBool_cons]
      simp only [TM2.step, sprog, TM2.stepAux, sview, counts, List.head?_cons, Option.isSome_some,
        Option.getD_some, List.tail_cons, cond_true, update_sview_inp, update_sview_work]
      rw [← cnt_succ, update_sview_c, update_counts_W]
    have r2 := ih (false :: b :: true :: work) n (m + 1) (false, v.2)
    have hfin := Run.head hstep r2
    have heq1 : m + 1 + w.length = m + (b :: w).length := by simp; omega
    have heq2 : (bitEncode w).reverse ++ false :: b :: true :: work =
        (bitEncode (b :: w)).reverse ++ work := by
      rw [bitEncode_listBool_cons]; simp [List.append_assoc]
    rwa [heq1, heq2] at hfin

private lemma cmp_run (mc : MachineCode) (ws : List ℕ) :
    ∀ (w a : ℕ) (work : List Bool) (v : Bool × Fin (valBound mc + 1)),
      Run (sprog mc (some ws)) (cmpSteps w a)
        ⟨some .cmp, v, sview (counts 0 w a) [] [] work (emptySim mc)⟩
        ⟨some (if w ≤ a then .loadSim else .drainWork_fail), (false, v.2),
          sview (counts 0 0 0) [] [] work (emptySim mc)⟩ := by
  intro w
  induction w with
  | zero =>
    intro a work v
    have r1 : Run (sprog mc (some ws)) 1
        ⟨some .cmp, v, sview (counts 0 0 a) [] [] work (emptySim mc)⟩
        ⟨some .drainA_pass, (false, v.2), sview (counts 0 0 a) [] [] work (emptySim mc)⟩ :=
      Run.single (by simp [sprog, TM2.stepAux, sview, counts])
    have r2 := xfer_run (M := sprog mc (some ws)) (self := .drainA_pass) (next := .loadSim)
      (k := .c .A) (ps := []) rfl (by simp [List.NodupKeys]) (by simp) () a (false, v.2)
      (sview (counts 0 0 a) [] [] work (emptySim mc)) rfl
    rw [show addU [] a (update (sview (counts 0 0 a) [] [] work (emptySim mc)) (.c .A) []) =
      sview (counts 0 0 0) [] [] work (emptySim mc) by
      rw [update_sview_c_nil, update_counts_A]; rfl] at r2
    simpa [cmpSteps] using (r1.trans r2).of_eq (by omega)
  | succ w ih =>
    intro a work v
    cases a with
    | zero =>
      have r1 : Run (sprog mc (some ws)) 1
          ⟨some .cmp, v, sview (counts 0 (w + 1) 0) [] [] work (emptySim mc)⟩
          ⟨some .drainW_fail, (false, v.2), sview (counts 0 w 0) [] [] work (emptySim mc)⟩ := by
        refine Run.single ?_
        have hW : update (sview (counts 0 (w + 1) 0) [] [] work (emptySim mc)) (.c .W) (cnt () w) =
            sview (counts 0 w 0) [] [] work (emptySim mc) := by
          rw [update_sview_c, update_counts_W]
        simp only [sprog, TM2.stepAux, sview, counts, cnt_succ, List.head?_cons, Option.isSome_some,
          List.tail_cons, cond_true, hW, cnt_zero, List.head?_nil, Option.isSome_none,
          List.tail_nil, cond_false]
        rw [update_sview_c_nil, update_counts_A]
      have r2 := xfer_run (M := sprog mc (some ws)) (self := .drainW_fail) (next := .drainWork_fail)
        (k := .c .W) (ps := []) rfl (by simp [List.NodupKeys]) (by simp) () w (false, v.2)
        (sview (counts 0 w 0) [] [] work (emptySim mc)) rfl
      rw [show addU [] w (update (sview (counts 0 w 0) [] [] work (emptySim mc)) (.c .W) []) =
        sview (counts 0 0 0) [] [] work (emptySim mc) by
        rw [update_sview_c_nil, update_counts_W]; rfl] at r2
      simpa [cmpSteps] using (r1.trans r2).of_eq (by omega)
    | succ a =>
      have hstep : TM2.step (sprog mc (some ws))
          ⟨some .cmp, v, sview (counts 0 (w + 1) (a + 1)) [] [] work (emptySim mc)⟩ =
          some ⟨some .cmp, (true, v.2), sview (counts 0 w a) [] [] work (emptySim mc)⟩ := by
        have hW : update (sview (counts 0 (w + 1) (a + 1)) [] [] work (emptySim mc)) (.c .W) (cnt () w) =
            sview (counts 0 w (a + 1)) [] [] work (emptySim mc) := by
          rw [update_sview_c, update_counts_W]
        have hA : update (sview (counts 0 w (a + 1)) [] [] work (emptySim mc)) (.c .A) (cnt () a) =
            sview (counts 0 w a) [] [] work (emptySim mc) := by
          rw [update_sview_c, update_counts_A]
        simp only [TM2.step, sprog, TM2.stepAux, sview, counts, cnt_succ, List.head?_cons,
          Option.isSome_some, List.tail_cons, cond_true, hW, hA]
      have r2 := ih a work (true, v.2)
      have hiff : (w + 1 ≤ a + 1) ↔ (w ≤ a) := Nat.succ_le_succ_iff
      simpa [cmpSteps, hiff] using Run.head hstep r2

private theorem isPolyTime_R_core (ws : List ℕ) (mc : MachineCode) : IsPolyTime (R_core ws mc) := by
  obtain ⟨PW, hPW⟩ := NatPoly.hornT ws (NatPoly.const 0)
  obtain ⟨QW, hQW⟩ := NatPoly.hornVal ws (NatPoly.const 0)
  obtain ⟨PT, hPT⟩ := NatPoly.hornT (mcTs mc) (NatPoly.const 0)
  obtain ⟨QT, hQT⟩ := NatPoly.hornVal (mcTs mc) (NatPoly.const 0)
  let Bpoly : Polynomial ℕ :=
    Polynomial.C 30 + Polynomial.C (mcNumStacks mc + 10) * Polynomial.X +
      PW + QW + PT + Polynomial.C (mcNumStacks mc + 4) * QT + Polynomial.C (mcNumStacks mc)
  let tm : FinTM2 := {
    K := SStack (mcNumStacks mc)
    k₀ := .inp
    k₁ := .out
    Γ := SGamma (mcNumStacks mc) (valBound mc)
    Λ := SLabel mc (some ws)
    main := .start
    σ := Bool × Fin (valBound mc + 1)
    initialState := (false, ⟨0, Nat.zero_lt_succ _⟩)
    m := sprog mc (some ws)
  }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Bpoly
    outputsFun := fun p => by
      have hExists : ∃ steps : ℕ,
          steps ≤ Bpoly.eval (bitEncode p).length ∧
          Run (sprog mc (some ws)) steps
            (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)))
            (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (R_core ws mc p)))) := by
        rcases p with ⟨x, w⟩
        set bits := bitEncode (x, w)
        set N := bits.length
        set T := hornVal (mcTs mc) N 0
        set fin := runFlat mc bits
        have hbits_eq : bits = delimit (bitEncode x) ++ bitEncode w := rfl
        have hN : N = 6 * x.length + 1 + 3 * w.length := by
          dsimp only [N]
          rw [hbits_eq, List.length_append, length_delimit, length_bitEncode_listBool,
            length_bitEncode_listBool]
          omega
        have hxN : x.length ≤ N := by omega
        have hwN : w.length ≤ N := by omega
        have hinit : initList tm (List.map (Equiv.refl Bool).invFun bits) =
            ⟨some .start, (false, ⟨0, Nat.zero_lt_succ _⟩),
              sview (counts 0 0 0) (delimit (bitEncode x) ++ bitEncode w) [] [] (emptySim mc)⟩ := by
          change initList tm (List.map id bits) = _
          simp only [List.map_id]; unfold initList; congr 1; funext k
          cases k with
          | inp | out | work | sim _ => simp [tm, sview, emptySim, hbits_eq]
          | c z => cases z <;> simp [tm, sview, counts]
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (R_core ws mc (x, w)))) =
            ⟨none, (false, ⟨0, Nat.zero_lt_succ _⟩),
              sview (counts 0 0 0) [] [R_core ws mc (x, w)] [] (emptySim mc)⟩ := by
          change haltList tm (List.map id [R_core ws mc (x, w)]) = _
          simp only [List.map_id]; unfold haltList; congr 1; funext k
          cases k with
          | inp | out | work | sim _ => simp [tm, sview, emptySim]
          | c z => cases z <;> simp [tm, sview, counts]
        rw [hinit, hhalt]
        obtain ⟨v1, r1⟩ := scanX_run mc ws x (bitEncode w) [] 0 (false, ⟨0, Nat.zero_lt_succ _⟩)
        simp only [Nat.zero_add, List.append_nil] at r1
        have r2 := scanW_run mc ws w (delimit (bitEncode x)).reverse x.length 0 v1
        simp only [Nat.zero_add] at r2
        have hwork_rev : (bitEncode w).reverse ++ (delimit (bitEncode x)).reverse = bits.reverse := by
          rw [hbits_eq, List.reverse_append]
        rw [hwork_rev] at r2
        have r3 := horner_run (M := sprog mc (some ws)) (b := .N) (acc := .A) (q := .Q)
          (ad := .AD) (t := .TMP) ws (mk := hornWLabel mc (some ws)) (exit := .drainNW)
          (fun i hi s => by
            simp only [hornWLabel, wsLen, dif_pos hi, sprog, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hi, Option.getD_some]
            by_cases h1 : i + 1 < ws.length
            · simp [h1]
            · simp [h1])
          (by decide) ws.length 0 (by omega) (counts x.length w.length 0) rfl rfl rfl
          (false, v1.2) [] [] bits.reverse (emptySim mc)
        simp only [List.drop_zero, counts, update_counts_A] at r3
        have hlblW : (if 0 < ws.length then hornWLabel mc (some ws) 0 (.mul .head) else .drainNW) =
            hornWLabel mc (some ws) 0 (.mul .head) := by
          unfold hornWLabel wsLen; split_ifs <;> rfl
        rw [hlblW] at r3
        have r4 := xfer_run (M := sprog mc (some ws)) (self := .drainNW) (next := .cmp)
          (k := .c .N) (ps := []) rfl (by simp [List.NodupKeys]) (by simp) () x.length
          (if ws.length = 0 then false else false, v1.2)
          (sview (counts x.length w.length (hornVal ws x.length 0)) [] [] bits.reverse (emptySim mc)) rfl
        rw [show addU [] x.length
            (update (sview (counts x.length w.length (hornVal ws x.length 0)) [] [] bits.reverse (emptySim mc)) (.c .N) []) =
          sview (counts 0 w.length (hornVal ws x.length 0)) [] [] bits.reverse (emptySim mc) by
          rw [update_sview_c_nil, update_counts_N]; rfl] at r4
        have r5 := cmp_run mc ws w.length (hornVal ws x.length 0) bits.reverse (false, v1.2)
        have hpre := (((r1.trans r2).trans r3).trans r4).trans r5
        have hPWN : hornT ws x.length 0 ≤ PW.eval N := by
          have h1 : hornT ws x.length 0 = PW.eval x.length := hPW x.length
          rw [h1]; exact poly_eval_mono PW hxN
        have hQWN : hornVal ws x.length 0 ≤ QW.eval N := by
          have h1 : hornVal ws x.length 0 = QW.eval x.length := hQW x.length
          rw [h1]; exact poly_eval_mono QW hxN
        have hcmp_le := cmpSteps_le w.length (hornVal ws x.length 0)
        have hrest : ∃ (stepsR : ℕ),
            stepsR ≤ 4 * N + 2 * T + hornT (mcTs mc) N 0 + mcNumStacks mc * (N + T + 1) + 12 ∧
            Run (sprog mc (some ws)) stepsR
              ⟨some (if w.length ≤ hornVal ws x.length 0 then .loadSim else .drainWork_fail),
                (false, v1.2), sview (counts 0 0 0) [] [] bits.reverse (emptySim mc)⟩
              ⟨none, (false, ⟨0, Nat.zero_lt_succ _⟩),
                sview (counts 0 0 0) [] [R_core ws mc (x, w)] [] (emptySim mc)⟩ := by
          by_cases hwb : w.length ≤ hornVal ws x.length 0
          · simp only [if_pos hwb]
            have hRc : R_core ws mc (x, w) =
                (decide (fin.1 = 0) && decide ((fin.2.2.getD (mcK1 mc) []).head? = some (mcOutT mc))) := by
              simp [R_core, hwb, fin, bits]
            rw [hRc]
            have rL := loadSim_run mc (some ws) bits.reverse [] 0 (false, v1.2)
            simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Nat.zero_add] at rL
            have hinit_empty : initSimS mc [] = emptySim mc := by funext j; simp [initSimS, emptySim]
            rw [hinit_empty] at rL
            have rH := hornT_phase_run mc (some ws) N (false, ⟨0, Nat.zero_lt_succ _⟩)
              (initSimS mc bits)
            obtain ⟨stepsS, remS, vS, simS, hstS, hremS, hmatchS, hlenS, rS⟩ :=
              simLoop_run mc (some ws) T (initFlat mc bits) (initVar_le_valBound mc) false
                (initSimS mc bits) (initSimS_match mc bits)
            have hlenS_bound : ∀ j : Fin (mcNumStacks mc), (simS j).length ≤ N + T := fun j => by
              have := hlenS j; have := initSimS_len_le mc bits j; omega
            have hfin_def : (stepFlat (mcProg mc))^[T] (initFlat mc bits) = fin := rfl
            rw [hfin_def] at hmatchS rS
            by_cases h0 : fin.1 = 0
            · simp only [h0, ↓reduceIte, decide_true, Bool.true_and] at rS ⊢
              have rA := xfer_run (M := sprog mc (some ws)) (self := .haltedDrainA) (next := .haltedOut)
                (k := .c .A) (ps := []) rfl (by simp [List.NodupKeys]) (by simp) () remS vS
                (sview (counts 0 0 remS) [] [] [] simS) rfl
              rw [show addU [] remS (update (sview (counts 0 0 remS) [] [] [] simS) (.c .A) []) =
                sview (counts 0 0 0) [] [] [] simS by
                rw [update_sview_c_nil, update_counts_A]; rfl] at rA
              have rOut : ∃ vO, Run (sprog mc (some ws)) 1
                  ⟨some .haltedOut, (false, vS.2), sview (counts 0 0 0) [] [] [] simS⟩
                  ⟨some (drainSimLabel mc (some ws) 0), vO,
                    sview (counts 0 0 0) [] [decide ((fin.2.2.getD (mcK1 mc) []).head? = some (mcOutT mc))]
                      [] simS⟩ := by
                by_cases hk1 : mcK1 mc < mcNumStacks mc
                · have hhd : (simS ⟨mcK1 mc, hk1⟩).head?.elim false (fun s => decide (s.val = mcOutT mc)) =
                      decide ((fin.2.2.getD (mcK1 mc) []).head? = some (mcOutT mc)) := by
                    rw [hmatchS.2 ⟨mcK1 mc, hk1⟩]
                    cases simS ⟨mcK1 mc, hk1⟩ <;> simp
                  refine ⟨(decide ((fin.2.2.getD (mcK1 mc) []).head? = some (mcOutT mc)), vS.2),
                    Run.single ?_⟩
                  simp [sprog, dif_pos hk1, TM2.stepAux, sview, update_sview_out, hhd]
                · have hnil : fin.2.2.getD (mcK1 mc) [] = [] := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hmatchS.1]; omega)]
                    rfl
                  refine ⟨(false, vS.2), Run.single ?_⟩
                  rw [hnil]
                  simp [sprog, dif_neg hk1, TM2.stepAux, sview, update_sview_out]
              obtain ⟨vO, rOut⟩ := rOut
              obtain ⟨stepsD, vD, hstD, rD⟩ := drainSim_run mc (some ws) (N + T) (mcNumStacks mc) 0
                (by omega) vO [decide ((fin.2.2.getD (mcK1 mc) []).head? = some (mcOutT mc))] simS
                (fun _ h => by omega) hlenS_bound
              have rF : Run (sprog mc (some ws)) 1
                  ⟨some .finish, vD,
                    sview (counts 0 0 0) [] [decide ((fin.2.2.getD (mcK1 mc) []).head? = some (mcOutT mc))]
                      [] (emptySim mc)⟩
                  ⟨none, (false, ⟨0, Nat.zero_lt_succ _⟩),
                    sview (counts 0 0 0) [] [decide ((fin.2.2.getD (mcK1 mc) []).head? = some (mcOutT mc))]
                      [] (emptySim mc)⟩ := Run.single rfl
              refine ⟨_, ?_, ((((((rL.trans rH).trans rS).trans rA).trans rOut).trans rD).trans rF)⟩
              omega
            · simp only [h0, ↓reduceIte, decide_false, Bool.false_and] at rS ⊢
              have rOut : Run (sprog mc (some ws)) 1
                  ⟨some .timeoutOut, vS, sview (counts 0 0 0) [] [] [] simS⟩
                  ⟨some (drainSimLabel mc (some ws) 0), vS, sview (counts 0 0 0) [] [false] [] simS⟩ :=
                Run.single (by simp [sprog, TM2.stepAux, sview, update_sview_out])
              obtain ⟨stepsD, vD, hstD, rD⟩ := drainSim_run mc (some ws) (N + T) (mcNumStacks mc) 0
                (by omega) vS [false] simS (fun _ h => by omega) hlenS_bound
              have rF : Run (sprog mc (some ws)) 1
                  ⟨some .finish, vD, sview (counts 0 0 0) [] [false] [] (emptySim mc)⟩
                  ⟨none, (false, ⟨0, Nat.zero_lt_succ _⟩), sview (counts 0 0 0) [] [false] [] (emptySim mc)⟩ :=
                Run.single rfl
              refine ⟨_, ?_, (((((rL.trans rH).trans rS).trans rOut).trans rD).trans rF)⟩
              omega
          · simp only [if_neg hwb]
            have hRc : R_core ws mc (x, w) = false := by simp [R_core, hwb]
            rw [hRc]
            have rW := xfer_drain_run (M := sprog mc (some ws)) (self := .drainWork_fail)
              (next := .timeoutOut) (k := .work) rfl bits.reverse (false, v1.2)
              (sview (counts 0 0 0) [] [] bits.reverse (emptySim mc)) rfl
            rw [update_sview_work] at rW
            have rOut : Run (sprog mc (some ws)) 1
                ⟨some .timeoutOut, (false, v1.2), sview (counts 0 0 0) [] [] [] (emptySim mc)⟩
                ⟨some (drainSimLabel mc (some ws) 0), (false, v1.2),
                  sview (counts 0 0 0) [] [false] [] (emptySim mc)⟩ :=
              Run.single (by simp [sprog, TM2.stepAux, sview, update_sview_out])
            obtain ⟨stepsD, vD, hstD, rD⟩ := drainSim_run mc (some ws) (N + T) (mcNumStacks mc) 0
              (by omega) (false, v1.2) [false] (emptySim mc) (fun _ _ => rfl) (fun _ => by simp [emptySim])
            have rF : Run (sprog mc (some ws)) 1
                ⟨some .finish, vD, sview (counts 0 0 0) [] [false] [] (emptySim mc)⟩
                ⟨none, (false, ⟨0, Nat.zero_lt_succ _⟩), sview (counts 0 0 0) [] [false] [] (emptySim mc)⟩ :=
              Run.single rfl
            refine ⟨_, ?_, ((rW.trans rOut).trans rD).trans rF⟩
            simp only [List.length_reverse]
            omega
        obtain ⟨stepsR, hstR, rRest⟩ := hrest
        have hfull := hpre.trans rRest
        refine ⟨_, ?_, hfull⟩
        have hPTN : hornT (mcTs mc) N 0 = PT.eval N := hPT N
        have hQTN : T = QT.eval N := hQT N
        simp only [Bpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, ← hPTN, ← hQTN]
        have hmul1 : mcNumStacks mc * (N + T + 1) =
            mcNumStacks mc * N + mcNumStacks mc * T + mcNumStacks mc := by ring
        have hmul2 : (mcNumStacks mc + 10) * N = mcNumStacks mc * N + 10 * N := by ring
        have hmul3 : (mcNumStacks mc + 4) * T = mcNumStacks mc * T + 4 * T := by ring
        omega
      exact {
        steps := Classical.choose hExists
        evals_in_steps := (Classical.choose_spec hExists).2
        steps_le_m := (Classical.choose_spec hExists).1
      } }⟩

private theorem F_poly : ∀ k, IsPolyTime (fun x => F_fn (k, x)) :=
  fun k => isPolyTime_F_core (decodeMC k)

private theorem R_poly : ∀ i, IsPolyTime (fun p => R_fn (i, p)) :=
  fun i => isPolyTime_R_core (decodeVC i).1 (decodeVC i).2

end ClockedFinTM2

theorem h1 : OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1.H1 :=
  ⟨⟨R_fn, cR_fn, dR_fn, computable_R, computable_cR, computable_dR, R_poly, R_complete⟩,
   ⟨F_fn, cF_fn, dF_fn, computable_F, computable_cF, computable_dF, F_poly, F_fn_length_le, F_complete⟩⟩

end OMA_H1_Proof

theorem OMA.solution : OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1.H1 :=
  OMA_H1_Proof.h1
